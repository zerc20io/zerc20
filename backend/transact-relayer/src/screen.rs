//! Screens the recipient of a withdrawal the relayer is asked to send, with Chainalysis. The relayer answers for what
//! it sends, so the screening is its own; a withdrawal sent to the chain by another account meets the protocol's
//! Blocklist alone.
use crate::App;
use alloy::primitives::{Address, U256};
use axum::http::StatusCode;
use parking_lot::Mutex;
use std::collections::HashMap;
use std::time::{Duration, Instant};
use tracing::warn;
use zerc20_common::contracts::IBlocklist;

/// The relayer's share of the Chainalysis key, which the ASP screens deposits with too: 10 screenings a second of the
/// 40 Chainalysis allows, for every chain together.
const EVERY: Duration = Duration::from_millis(100);
/// How long a screening may wait for its turn before the client gets 429 instead.
const QUEUE: Duration = Duration::from_secs(2);
/// A note's screenings: `NOTE_BURST` at once, then one per `NOTE_EVERY`, whatever the recipients. A client with one
/// note cannot take the relayer's share; to take it for good it has to hold `NOTE_EVERY / EVERY` notes.
const NOTE_EVERY: Duration = Duration::from_secs(300);
const NOTE_BURST: u32 = 3;

/// What a wallet reads a refused recipient by: the body of the 400 starts with it.
const REFUSED: &str = "RecipientRefused";

/// Turns at Chainalysis: the relayer's, and each note's within them. A turn is taken only for a request the chain
/// would take, so junk takes none.
pub struct Quota(Mutex<Turns>);

struct Turns {
    /// When the next screening may start.
    next: Instant,
    /// When each recently screened nullifier has all its turns back, one per `NOTE_EVERY`; it takes another while fewer
    /// than `NOTE_BURST` are out.
    notes: HashMap<U256, Instant>,
}

impl Quota {
    pub fn new() -> Self {
        Self(Mutex::new(Turns {
            next: Instant::now(),
            notes: HashMap::new(),
        }))
    }

    /// Books a screening at `now` for a request that spends `nullifiers`: when it may start, or the 429 to answer.
    /// Every nullifier counts, so a transact's dummy `in1`, which is free to pick, cannot stand in for its real `in0`.
    fn book(&self, nullifiers: &[U256], now: Instant) -> Result<Instant, (StatusCode, String)> {
        let busy = |m: &str| Err((StatusCode::TOO_MANY_REQUESTS, m.into()));
        let mut t = self.0.lock();
        let ahead = now + NOTE_EVERY * (NOTE_BURST - 1);
        if nullifiers
            .iter()
            .any(|n| t.notes.get(n).is_some_and(|&due| due > ahead))
        {
            return busy("these notes were screened too often; retry in a few minutes");
        }
        let start = t.next.max(now);
        if start > now + QUEUE {
            return busy("the relayer is screening too many withdrawals; retry shortly");
        }
        t.next = start + EVERY;
        t.notes.retain(|_, due| *due > now);
        for &n in nullifiers {
            let due = t.notes.entry(n).or_insert(now);
            *due += NOTE_EVERY;
        }
        Ok(start)
    }
}

/// Chainalysis decides whether `to` may receive a withdrawal. Once Chainalysis has been down for `FALLBACK_SECS`, a
/// screening it fails is decided by the protocol's Blocklist alone, at once, so that an outage holds withdrawals back
/// only that long. Down is what its probe finds, on a schedule no client sets: a client chooses when its own screenings
/// fail, flooding them into the rate limit or retrying until one hits a blip, so those count for nothing.
pub async fn recipient(
    app: &App,
    to: Address,
    nullifiers: &[U256],
) -> Result<(), (StatusCode, String)> {
    let start = app.quota.book(nullifiers, Instant::now())?;
    tokio::time::sleep_until(start.into()).await;
    let retry = || {
        (
            StatusCode::SERVICE_UNAVAILABLE,
            "screening the recipient failed; retry later".into(),
        )
    };
    let passes = match app.chainalysis.passes(to).await {
        Ok(passes) => passes,
        Err(e) => {
            let down = app.chainalysis.down_for();
            if down < app.fallback_after {
                warn!("screening {to} failed: {e:#}");
                return Err(retry());
            }
            warn!(
                "screening {to} failed with Chainalysis down for {}s, deciding by the Blocklist alone: {e:#}",
                down.as_secs()
            );
            let blocked = IBlocklist::new(app.blocklist, &app.provider)
                .isBlocked(to)
                .call()
                .await
                .map_err(|e| {
                    warn!("isBlocked({to}) failed: {e:#}");
                    retry()
                })?;
            !blocked
        }
    };
    if !passes {
        warn!("refused a withdrawal to {to}");
        return Err((
            StatusCode::BAD_REQUEST,
            format!("{REFUSED}: the withdrawal recipient fails screening"),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_note_and_the_relayer_take_their_turns() {
        let (quota, queue) = (Quota::new(), Quota::new());
        let t0 = Instant::now();
        let [a, b] = [U256::from(1), U256::from(2)];
        // a note's first turns come at once, paced by the relayer's
        for k in 0..NOTE_BURST {
            assert_eq!(quota.book(&[a], t0), Ok(t0 + EVERY * k));
        }
        let refused = quota.book(&[a], t0).unwrap_err();
        assert_eq!(refused.0, StatusCode::TOO_MANY_REQUESTS);
        // nor with a fresh nullifier beside it, which takes no turn
        assert!(quota.book(&[b, a], t0).is_err());
        assert_eq!(quota.book(&[b], t0), Ok(t0 + EVERY * NOTE_BURST));
        assert!(quota.book(&[a], t0 + NOTE_EVERY).is_ok());

        // fresh notes at one instant wait their turn until the queue is full
        let mut fresh = (10u64..).map(|n| [U256::from(n)]);
        let queued = fresh
            .by_ref()
            .take_while(|n| queue.book(n, t0).is_ok())
            .count() as u128;
        assert_eq!(queued, QUEUE.as_millis() / EVERY.as_millis() + 1);
        assert!(queue.book(&fresh.next().unwrap(), t0 + EVERY).is_ok());
    }
}
