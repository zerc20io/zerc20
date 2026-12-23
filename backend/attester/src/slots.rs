//! How much of the enclave its clients may take at once. One enclave of little memory serves every chain, gives each
//! request a thread, and makes its signing key as it starts: a flood that runs it out of memory leaves every chain
//! without an attester until someone registers the new key by hand. So a request past what the enclave holds is refused
//! here, and the client tries again.
use axum::http::{HeaderMap, StatusCode};
use parking_lot::Mutex;
use std::sync::Arc;
use std::time::Duration;
use tokio::sync::{Notify, OwnedSemaphorePermit, Semaphore};

/// Requests from outside that the enclave checks at once.
const OUTSIDE: usize = 8;
/// Of those, one client's, so that no single one takes them all.
const PER_CLIENT: usize = 2;
/// How long a request from outside waits for a slot: most are free again within a fraction of a second, and a wallet
/// told to come back waits a minute.
const WAIT: Duration = Duration::from_secs(3);
/// Requests from outside that wait at once, each with its witness in this process's memory.
const WAITING: usize = 64;

/// Who asks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Client {
    /// A process beside this one, as the root prover is.
    Local,
    /// The address a proxy names.
    Outside(String),
}

impl Client {
    /// Caddy, the only way in from outside, adds the client's address last, whatever the client sent.
    pub fn of(headers: &HeaderMap) -> Self {
        match headers.get_all("x-forwarded-for").iter().next_back() {
            None => Client::Local,
            Some(v) => {
                let last = v.as_bytes().rsplit(|b| *b == b',').next();
                Client::Outside(
                    String::from_utf8_lossy(last.unwrap_or_default().trim_ascii()).into(),
                )
            }
        }
    }
}

pub struct Slots {
    /// The client of each request from outside that the enclave is checking.
    outside: Mutex<Vec<String>>,
    /// Told whenever one of those is done.
    freed: Notify,
    waiting: Semaphore,
    /// One slot that no client from outside can take, so that roots are attested whatever the load.
    local: Arc<Semaphore>,
}

impl Default for Slots {
    fn default() -> Self {
        Self {
            outside: Mutex::default(),
            freed: Notify::new(),
            waiting: Semaphore::new(WAITING),
            local: Arc::new(Semaphore::new(1)),
        }
    }
}

/// A share of the enclave, given back when dropped. Whoever asks the enclave holds it until the enclave answers, even
/// if the client has hung up: the enclave works on.
pub enum Slot {
    Outside(Arc<Slots>, String),
    Local { _permit: OwnedSemaphorePermit },
}

impl Drop for Slot {
    fn drop(&mut self) {
        if let Slot::Outside(slots, client) = self {
            let mut taken = slots.outside.lock();
            if let Some(i) = taken.iter().position(|c| c == client) {
                taken.swap_remove(i);
            }
            drop(taken);
            slots.freed.notify_waiters();
        }
    }
}

impl Slots {
    /// A slot to have a statement checked in. A local client waits for its turn; one from outside waits a moment, and is
    /// then told to come back.
    pub async fn check(self: &Arc<Self>, client: Client) -> Result<Slot, (StatusCode, String)> {
        let client = match client {
            Client::Local => {
                let permit = self.local.clone().acquire_owned().await;
                return permit
                    .map(|_permit| Slot::Local { _permit })
                    .map_err(|_| busy());
            }
            Client::Outside(client) => client,
        };
        if let Some(slot) = self.take(&client) {
            return Ok(slot);
        }
        let _waiting = self.waiting.try_acquire().map_err(|_| busy())?;
        let turn = async {
            loop {
                // listening before looking, so that a slot freed in between is not missed
                let mut freed = std::pin::pin!(self.freed.notified());
                freed.as_mut().enable();
                if let Some(slot) = self.take(&client) {
                    return slot;
                }
                freed.await;
            }
        };
        tokio::time::timeout(WAIT, turn).await.map_err(|_| busy())
    }

    /// A slot for a client from outside, if one is free and the client has its share left.
    fn take(self: &Arc<Self>, client: &str) -> Option<Slot> {
        let mut taken = self.outside.lock();
        let own = taken.iter().filter(|c| *c == client).count();
        if taken.len() >= OUTSIDE || own >= PER_CLIENT {
            return None;
        }
        taken.push(client.to_owned());
        Some(Slot::Outside(self.clone(), client.to_owned()))
    }
}

fn busy() -> (StatusCode, String) {
    (
        StatusCode::SERVICE_UNAVAILABLE,
        "the attester is busy: try again later".into(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use axum::http::HeaderValue;

    fn outside(n: usize) -> Client {
        Client::Outside(format!("192.0.2.{n}"))
    }

    #[test]
    fn a_client_is_the_address_the_proxy_adds_and_not_one_the_client_sends() {
        let mut headers = HeaderMap::new();
        assert_eq!(Client::of(&headers), Client::Local);
        headers.append(
            "x-forwarded-for",
            HeaderValue::from_static("1.1.1.1, 192.0.2.1"),
        );
        assert_eq!(Client::of(&headers), outside(1));
        headers.append("x-forwarded-for", HeaderValue::from_static("192.0.2.2"));
        assert_eq!(Client::of(&headers), outside(2));
        // one that is no text is still from outside
        headers.append("x-forwarded-for", HeaderValue::from_bytes(b"\xff").unwrap());
        assert_ne!(Client::of(&headers), Client::Local);
    }

    #[tokio::test(start_paused = true)]
    async fn clients_from_outside_share_the_slots_and_leave_the_local_one_free() {
        let slots = Arc::new(Slots::default());
        let mut held = Vec::new();
        for _ in 0..PER_CLIENT {
            held.push(slots.check(outside(0)).await.unwrap());
        }
        // one client's share is taken, and others still get in
        assert!(slots.check(outside(0)).await.is_err());
        for n in PER_CLIENT..OUTSIDE {
            held.push(slots.check(outside(n)).await.unwrap());
        }
        let refused = slots.check(outside(99)).await.err().unwrap();
        assert_eq!(refused.0, StatusCode::SERVICE_UNAVAILABLE);
        // one that frees up within the wait goes to whoever waits for it
        let (last, waited) = (held.pop(), slots.check(outside(98)));
        let free = async {
            tokio::time::sleep(WAIT / 2).await;
            drop(last);
        };
        held.push(tokio::join!(waited, free).0.unwrap());
        // the root prover gets its own, and a second local request waits for it
        let local = slots.check(Client::Local).await.unwrap();
        let wait = Duration::from_millis(20);
        let second = tokio::time::timeout(wait, slots.check(Client::Local)).await;
        assert!(second.is_err());
        drop(local);
        assert!(slots.check(Client::Local).await.is_ok());
        // a slot given back is another's to take
        held.pop();
        assert!(slots.check(outside(99)).await.is_ok());
    }
}
