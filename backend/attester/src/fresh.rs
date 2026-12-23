//! An answer every client gets alike, asked for once and kept a moment, so that no number of clients asks for it more
//! often.
use std::sync::Arc;
use std::time::Duration;
use tokio::sync::Mutex;
use tokio::time::Instant;
use tracing::Instrument;

/// Shorter than an enclave takes to start again, so that a client told that the enclave has a new key gets it when it
/// asks for the key again.
const KEEP: Duration = Duration::from_secs(5);

pub struct Fresh<T>(Arc<Mutex<Option<(Instant, T)>>>);

impl<T> Default for Fresh<T> {
    fn default() -> Self {
        Self(Arc::default())
    }
}

impl<T> Clone for Fresh<T> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<T: Clone + Send + 'static> Fresh<T> {
    /// The answer kept, or `ask`'s, for which everyone who comes meanwhile waits too. It is asked for on a task of its
    /// own: a client that hangs up leaves the answer to the others. `None` if that task panics.
    pub async fn get(&self, ask: impl Future<Output = T> + Send + 'static) -> Option<T> {
        let kept = self.0.clone();
        let task = async move {
            let mut kept = kept.lock().await;
            if let Some((at, answer)) = &*kept
                && at.elapsed() < KEEP
            {
                return answer.clone();
            }
            let answer = ask.await;
            *kept = Some((Instant::now(), answer.clone()));
            answer
        };
        tokio::spawn(task.in_current_span()).await.ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[tokio::test(start_paused = true)]
    async fn clients_share_one_answer_until_it_is_old() {
        let (fresh, asked) = (Fresh::default(), Arc::new(AtomicUsize::new(0)));
        let get = || {
            let asked = asked.clone();
            fresh.get(async move {
                tokio::time::sleep(Duration::from_secs(1)).await;
                asked.fetch_add(1, Ordering::SeqCst)
            })
        };
        // one that hangs up does not have it asked again
        assert!(
            tokio::time::timeout(Duration::from_millis(1), get())
                .await
                .is_err()
        );
        assert_eq!(tokio::join!(get(), get()), (Some(0), Some(0)));
        tokio::time::sleep(KEEP).await;
        assert_eq!(get().await, Some(1));
    }
}
