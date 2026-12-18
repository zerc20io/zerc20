//! A host's end of the line to its Nitro Enclave.
use anyhow::{Context, Result};
use serde::Serialize;
use serde::de::DeserializeOwned;
use std::io::{self, Read};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::time::Duration;
use zerc20_enclave::{Handler, Reply, call, serve};

/// Where a host reaches its enclave.
#[derive(Clone, Copy, Debug)]
pub enum Target {
    /// Development: the enclave's logic, in the host's own process.
    Tcp(SocketAddr),
    /// The Nitro Enclave's CID and vsock port.
    Vsock(u32, u32),
}

impl Target {
    /// Development: answers with `handler` on a loopback socket, in this process.
    pub fn local<R: DeserializeOwned + 'static>(handler: Handler<R>) -> io::Result<Self> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let target = Target::Tcp(listener.local_addr()?);
        std::thread::spawn(move || serve(listener.incoming(), handler));
        Ok(target)
    }

    /// One request over a fresh connection, waiting at most `timeout` for the reply.
    pub async fn ask<R: Serialize + Send + 'static>(
        self,
        request: R,
        timeout: Duration,
    ) -> Result<Reply> {
        self.exchange(request, None::<io::Empty>, timeout).await
    }

    /// Like [`Target::ask`], followed by `body`.
    pub async fn ask_with<R: Serialize + Send + 'static, B: Read + Send + 'static>(
        self,
        request: R,
        body: B,
        timeout: Duration,
    ) -> Result<Reply> {
        self.exchange(request, Some(body), timeout).await
    }

    async fn exchange<R: Serialize + Send + 'static, B: Read + Send + 'static>(
        self,
        request: R,
        mut body: Option<B>,
        timeout: Duration,
    ) -> Result<Reply> {
        let reply = tokio::task::spawn_blocking(move || {
            let body = body.as_mut().map(|b| b as &mut dyn Read);
            match self {
                Target::Tcp(a) => {
                    let s = TcpStream::connect(a)?;
                    s.set_read_timeout(Some(timeout))?;
                    call(s, &request, body)
                }
                Target::Vsock(cid, port) => {
                    let s = vsock::VsockStream::connect_with_cid_port(cid, port)?;
                    s.set_read_timeout(Some(timeout))?;
                    call(s, &request, body)
                }
            }
        })
        .await?;
        reply.context("the enclave is unreachable")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde::{Deserialize, Serialize};
    use serde_json::json;
    use std::io;
    use std::sync::Arc;
    use zerc20_enclave::Handler;

    #[derive(Serialize, Deserialize)]
    enum Request {
        Echo(String),
        /// A body of this many bytes follows.
        Count(u64),
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn answers_lines_and_bodies() {
        let handler: Handler<Request> = Arc::new(|r, body| match r {
            Request::Echo(s) => Ok(json!(s)),
            Request::Count(len) => {
                let n =
                    io::copy(&mut body.take(len), &mut io::sink()).map_err(|e| e.to_string())?;
                Ok(json!(n))
            }
        });
        let target = Target::local(handler).unwrap();
        let t = Duration::from_secs(5);
        let echo = target.ask(Request::Echo("hi".into()), t).await.unwrap();
        assert_eq!(echo, Ok(json!("hi")));
        let body = io::repeat(7).take(100_000);
        let count = target
            .ask_with(Request::Count(100_000), body, t)
            .await
            .unwrap();
        assert_eq!(count, Ok(json!(100_000)));
    }
}
