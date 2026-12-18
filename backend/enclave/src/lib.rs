//! What a host and its Nitro Enclave share, for every node with one (attester, merge-prover): one JSON
//! line in and one out per connection, over vsock or, in development, a loopback socket. What only the enclave runs is
//! in [`nitro`], and the host's end is with the nodes, so that an enclave is built from nothing a host alone needs.
#[cfg(feature = "nitro")]
pub mod nitro;

use serde::Serialize;
use serde::de::DeserializeOwned;
use serde_json::Value;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::sync::Arc;

pub type Reply = Result<Value, String>;

/// Answers a request. The reader holds whatever the client sent after the request's line, for requests that carry a
/// body (a key too large for one line). The connection stays open for the reply, so the request must say how long its
/// body is.
pub type Handler<R> = Arc<dyn Fn(R, &mut dyn Read) -> Reply + Send + Sync>;

/// Answers each connection on its own thread: one JSON line in, an optional body, one line out.
pub fn serve<R: DeserializeOwned + 'static, S: Read + Write + Send + 'static>(
    incoming: impl Iterator<Item = io::Result<S>>,
    handler: Handler<R>,
) {
    for stream in incoming.flatten() {
        let handler = handler.clone();
        std::thread::spawn(move || answer(stream, &*handler));
    }
}

fn answer<R: DeserializeOwned, S: Read + Write>(
    mut stream: S,
    handler: &dyn Fn(R, &mut dyn Read) -> Reply,
) -> io::Result<()> {
    let mut reader = BufReader::new(&mut stream);
    let mut line = String::new();
    reader.read_line(&mut line)?;
    let reply = match serde_json::from_str(&line) {
        Ok(request) => handler(request, &mut reader),
        Err(_) => Err("malformed request".into()),
    };
    drop(reader);
    writeln!(stream, "{}", serde_json::to_string(&reply)?)
}

/// Sends one request, then `body` if any, over a fresh connection, and reads the reply.
pub fn call<R: Serialize, S: Read + Write>(
    mut stream: S,
    request: &R,
    body: Option<&mut dyn Read>,
) -> io::Result<Reply> {
    writeln!(stream, "{}", serde_json::to_string(request)?)?;
    if let Some(body) = body {
        io::copy(body, &mut stream)?;
    }
    let mut line = String::new();
    BufReader::new(stream).read_line(&mut line)?;
    Ok(serde_json::from_str(&line)?)
}
