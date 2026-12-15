//! The out-of-process fold prover daemon (`specie-proverd`) and its wire protocol.
//!
//! Fold witness generation is corrupted by process state that the node's mining leaves behind, so
//! proving runs in a separate process. The daemon bakes the fold circuit once at startup and serves
//! many proves over a UNIX socket; `verify` is stateless and may use a second, verify-only socket.
//!
//! Frames are `[u32 len][payload]`, little-endian. A request payload is `[u8 op][args]`; a response
//! payload is `[i32 rc][u32 data_len][data]`. The ops are PROVE, VK, SHUTDOWN, VERIFY, STATUS,
//! SCREEN_RELEASE, PROVE_BUNDLE and PROTO_VERSION; ops 2 (RESET) and 7 (REGENESIS) are reserved.
//! STATUS reports the baked VK digest so a node can refuse a daemon built for another network.
//! The socket is unauthenticated: access control is filesystem permissions on its directory.

use std::io::{Read, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Duration;
use std::os::unix::net::{UnixListener, UnixStream};

const BODY_READ_TIMEOUT: Duration = Duration::from_secs(30);

const MAX_VERIFY_THREADS: usize = 32;

use crate::abi::{specie_fold_prove, specie_fold_prove_bundle, specie_fold_prover_free, specie_fold_prover_new_with_ring_depth, specie_verify_aggregate};
use crate::fold_rc::{live_opcode_rc, FoldFailReason};
use crate::bundle::BundleDecodeError;
use crate::prove::FoldProver;
use specie_prover::tx_wire::{word_from_bytes_checked_12, word_to_bytes_12};

/// Request op: prove a block against the daemon's held state.
pub const OP_PROVE: u8 = 1;
/// Reserved op number of the removed stateful reorg rollback; it has no handler.
pub const OP_RESET: u8 = 2;
/// Request op: return the baked fold verifying key bytes.
pub const OP_VK: u8 = 3;
/// Request op: reply, then exit the daemon.
pub const OP_SHUTDOWN: u8 = 4;
/// Request op: verify an aggregate with the daemon's own baked key.
pub const OP_VERIFY: u8 = 5;
/// Request op: report height, latest roots, VK digest, ring depth, FRI mode and poison flag.
pub const OP_STATUS: u8 = 6;
/// Reserved op number of the removed stateful reset to genesis; it has no handler.
pub const OP_REGENESIS: u8 = 7;
/// Request op: advisory screen of a bridge-in release before proving.
pub const OP_SCREEN_RELEASE: u8 = 8;
/// Request op: stateless fold fed by a node-supplied witness bundle; rc is signed.
pub const OP_PROVE_BUNDLE: u8 = 9;
/// Request op: return the fold protocol version, served on both sockets.
pub const OP_PROTO_VERSION: u8 = 10;

/// The wire-protocol version, bumped whenever the framing or served opcode set changes.
pub const FOLD_PROTOCOL_VERSION: u32 = 3;

/// Splits a verify rc into (operation status, verdict data): proof verdicts ride in the data.
pub fn verify_frame(rc: i32) -> (i32, Vec<u8>) {
    match rc {
        0 | 3 | 4 | 5 => (0, rc.to_le_bytes().to_vec()),
        _ => (rc, Vec::new()),
    }
}

/// Byte length of the STATUS response payload.
pub const STATUS_LEN: usize = 145;

const OUT_CAP: usize = 512 * 1024;

const MAX_FRAME: usize = 128 * 1024 * 1024;

fn read_exact_frame(s: &mut UnixStream) -> std::io::Result<Vec<u8>> {
    read_frame_bounded(s, BODY_READ_TIMEOUT)
}

fn read_frame_bounded(s: &mut UnixStream, body_timeout: Duration) -> std::io::Result<Vec<u8>> {
    let mut len = [0u8; 4];
    s.read_exact(&mut len)?;
    let n = u32::from_le_bytes(len) as usize;
    if n > MAX_FRAME {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("frame length {n} exceeds MAX_FRAME {MAX_FRAME} (framing desync)"),
        ));
    }
    let _ = s.set_read_timeout(Some(body_timeout));
    let mut buf = vec![0u8; n];
    let r = s.read_exact(&mut buf);
    let _ = s.set_read_timeout(None);
    r?;
    Ok(buf)
}

fn write_response(s: &mut UnixStream, rc: i32, data: &[u8]) -> std::io::Result<()> {
    let mut payload = Vec::with_capacity(8 + data.len());
    payload.extend_from_slice(&rc.to_le_bytes());
    payload.extend_from_slice(&(data.len() as u32).to_le_bytes());
    payload.extend_from_slice(data);
    s.write_all(&(payload.len() as u32).to_le_bytes())?;
    s.write_all(&payload)?;
    s.flush()
}

struct Rd<'a> {
    b: &'a [u8],
    i: usize,
}
impl<'a> Rd<'a> {
    fn new(b: &'a [u8]) -> Self {
        Self { b, i: 1 }
    }
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let s = self.b.get(self.i..self.i + n)?;
        self.i += n;
        Some(s)
    }
    fn u32(&mut self) -> Option<usize> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?) as usize)
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
}

fn serve_verify(mut s: UnixStream, vk: Arc<Vec<u8>>) -> std::io::Result<()> {
    loop {
        let req = match read_exact_frame(&mut s) {
            Ok(r) => r,
            Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => return Ok(()),
            Err(e) => return Err(e),
        };
        if req.is_empty() {
            write_response(&mut s, 2, &[])?;
            continue;
        }
        match req[0] {
            OP_VERIFY => {
                let mut r = Rd::new(&req);
                let parsed = (|| {
                    let _rules_version = r.u32()?;
                    let header = r.take(specie_prover::header::HEADER_LEN)?.to_vec();
                    let height = r.u64()?;
                    let cum = r.take(32)?.to_vec();
                    let groot = r.take(48)?.to_vec();
                    let gid = r.take(32)?.to_vec();
                    let agg_len = r.u32()?;
                    let agg = r.take(agg_len)?.to_vec();
                    Some((header, height, cum, groot, gid, agg))
                })();
                let Some((header, height, cum, groot, gid, agg)) = parsed else {
                    write_response(&mut s, 2, &[])?;
                    continue;
                };
                // SAFETY: identical call to the main loop's, but against the CACHED vk — no prover deref,
                let rc = unsafe {
                    specie_verify_aggregate(
                        vk.as_ptr(), vk.len(),
                        header.as_ptr(), height,
                        cum.as_ptr(), groot.as_ptr(), gid.as_ptr(),
                        agg.as_ptr(), agg.len(),
                    )
                };
                let (op, verdict) = verify_frame(rc);
                write_response(&mut s, op, &verdict)?;
            }
            OP_VK => write_response(&mut s, 0, &vk)?,
            OP_PROTO_VERSION => write_response(&mut s, 0, &FOLD_PROTOCOL_VERSION.to_le_bytes())?,
            _ => write_response(&mut s, 2, &[])?,
        }
    }
}

fn serve(mut s: UnixStream, prover: *mut FoldProver, fri_mode: u32) -> std::io::Result<bool> {
    loop {
        let req = match read_exact_frame(&mut s) {
            Ok(r) => r,
            Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => return Ok(false),
            Err(e) => return Err(e),
        };
        if req.is_empty() {
            write_response(&mut s, 2, &[])?;
            continue;
        }
        match req[0] {
            OP_PROVE => {
                let mut r = Rd::new(&req);
                let parsed = (|| {
                    let prev_len = r.u32()?;
                    let prev = r.take(prev_len)?.to_vec();
                    let header = r.take(specie_prover::header::HEADER_LEN)?.to_vec();
                    let body_len = r.u32()?;
                    let body = r.take(body_len)?.to_vec();
                    let class = r.u64()?;
                    let groot = r.take(48)?.to_vec();
                    let gid = r.take(32)?.to_vec();
                    Some((prev, header, body, class, groot, gid))
                })();
                let Some((prev, header, body, class, groot, gid)) = parsed else {
                    write_response(&mut s, 2, &[])?;
                    continue;
                };
                let mut out = vec![0u8; OUT_CAP];
                let mut outlen = out.len();
                let rc = unsafe {
                    specie_fold_prove(
                        prover,
                        if prev.is_empty() { std::ptr::null() } else { prev.as_ptr() },
                        prev.len(),
                        header.as_ptr(),
                        body.as_ptr(),
                        body.len(),
                        class,
                        groot.as_ptr(),
                        gid.as_ptr(),
                        out.as_mut_ptr(),
                        &mut outlen,
                    )
                };
                if rc != 0 {
                    let why = match rc {
                        2 => "malformed body / spend-count != class",
                        3 => "load_class not a SIG_CLASSES member",
                        4 => "prove_step failed — caught panic/typed Err (handle POISONED)",
                        5 => "precondition weld mismatch: a header root (stateRoot/ringRoot/executionRoot/hashPrev) or entry-weld != proven (handle POISONED) — rerun with SPECIE_FOLD_DEBUG=1 to see which root",
                        6 => "output buffer too small",
                        7 => "handle already poisoned — restart the daemon (stateful reorg reset is retired; the node folds via OP_PROVE_BUNDLE)",
                        _ => "unknown",
                    };
                    eprintln!("specie-proverd: OP_PROVE rc={rc} (prev_len={} class={class}) — {why}", prev.len());
                }
                let data: &[u8] = if rc == 0 { &out[..outlen] } else { &[] };
                write_response(&mut s, rc, data)?;
            }
            OP_PROVE_BUNDLE => {
                let mut r = Rd::new(&req);
                let parsed = (|| {
                    let prev_len = r.u32()?;
                    let prev = r.take(prev_len)?.to_vec();
                    let header = r.take(specie_prover::header::HEADER_LEN)?.to_vec();
                    let body_len = r.u32()?;
                    let body = r.take(body_len)?.to_vec();
                    let bundle_len = r.u32()?;
                    let bundle = r.take(bundle_len)?.to_vec();
                    let class = r.u64()?;
                    Some((prev, header, body, bundle, class))
                })();
                let Some((prev, header, body, bundle, class)) = parsed else {
                    write_response(&mut s, FoldFailReason::BundleDecode(BundleDecodeError::Truncated).signed_rc(), &[])?;
                    continue;
                };
                let mut out = vec![0u8; OUT_CAP];
                let mut outlen = out.len();
                // SAFETY: `specie_fold_prove_bundle` is panic-contained + guards a null/empty prev itself (returns
                let rc = unsafe {
                    specie_fold_prove_bundle(
                        prover,
                        if prev.is_empty() { std::ptr::null() } else { prev.as_ptr() },
                        prev.len(),
                        header.as_ptr(),
                        body.as_ptr(), body.len(),
                        bundle.as_ptr(), bundle.len(),
                        class,
                        out.as_mut_ptr(), &mut outlen,
                    )
                };
                let data: Vec<u8> = match rc {
                    0 => out[..outlen].to_vec(),
                    x if x == live_opcode_rc::OUTPUT_BUFFER_SMALL => (outlen as u64).to_le_bytes().to_vec(),
                    _ => Vec::new(),
                };
                if rc != 0 {
                    eprintln!("specie-proverd: OP_PROVE_BUNDLE rc={rc} (prev_len={} class={class}) — signed 6.1", prev.len());
                }
                write_response(&mut s, rc, &data)?;
            }
            OP_PROTO_VERSION => write_response(&mut s, 0, &FOLD_PROTOCOL_VERSION.to_le_bytes())?,
            OP_VK => {
                // SAFETY: single-threaded serve loop holds the only reference to the handle.
                let vk = unsafe { (*prover).vk_bytes() };
                write_response(&mut s, 0, &vk)?;
            }
            OP_VERIFY => {
                let mut r = Rd::new(&req);
                let parsed = (|| {
                    let _rules_version = r.u32()?;
                    let header = r.take(specie_prover::header::HEADER_LEN)?.to_vec();
                    let height = r.u64()?;
                    let cum = r.take(32)?.to_vec();
                    let groot = r.take(48)?.to_vec();
                    let gid = r.take(32)?.to_vec();
                    let agg_len = r.u32()?;
                    let agg = r.take(agg_len)?.to_vec();
                    Some((header, height, cum, groot, gid, agg))
                })();
                let Some((header, height, cum, groot, gid, agg)) = parsed else {
                    write_response(&mut s, 2, &[])?;
                    continue;
                };
                let vk = unsafe { (*prover).vk_bytes() };
                let rc = unsafe {
                    specie_verify_aggregate(
                        vk.as_ptr(), vk.len(),
                        header.as_ptr(), height,
                        cum.as_ptr(), groot.as_ptr(), gid.as_ptr(),
                        agg.as_ptr(), agg.len(),
                    )
                };
                let (op, verdict) = verify_frame(rc);
                write_response(&mut s, op, &verdict)?;
            }
            OP_STATUS => {
                // no mutation. SAFETY: single-threaded serve loop holds the only reference to the handle.
                let (h, r, q, vkd, rd, pois) = unsafe {
                    (
                        (*prover).height(),
                        (*prover).tree_root(),
                        (*prover).ring_root(),
                        (*prover).vk_digest(),
                        (*prover).ring_depth(),
                        (*prover).is_poisoned(),
                    )
                };
                let mut d = Vec::with_capacity(STATUS_LEN);
                d.extend_from_slice(&h.to_le_bytes());
                d.extend_from_slice(&word_to_bytes_12(&r));
                d.extend_from_slice(&word_to_bytes_12(&q));
                d.extend_from_slice(&vkd);
                d.extend_from_slice(&rd.to_le_bytes());
                d.extend_from_slice(&fri_mode.to_le_bytes());
                d.push(u8::from(pois));
                debug_assert_eq!(d.len(), STATUS_LEN);
                write_response(&mut s, 0, &d)?;
            }
            OP_SHUTDOWN => {
                write_response(&mut s, 0, &[])?;
                return Ok(true);
            }
            _ => {
                write_response(&mut s, 2, &[])?;
            }
        }
    }
}

/// Bakes the fold once, binds the socket, prints READY and serves until shutdown or disconnect.
pub fn run(sock_path: &str, network_id: u32, fri_mode: u32, ring_depth: u32) -> std::io::Result<()> {
    eprintln!(
        "specie-proverd: baking fold (network_id={network_id}, fri_mode={fri_mode}, ring_depth={ring_depth}) …"
    );
    let prover = specie_fold_prover_new_with_ring_depth(network_id, fri_mode, ring_depth);
    if prover.is_null() {
        eprintln!(
            "specie-proverd: FATAL — prover bake failed (network_id {network_id} not 1/2/3, or ring_depth {ring_depth}?)"
        );
        std::process::exit(1);
    }
    // SAFETY: exclusive owner of the just-created handle.
    let _genesis_root = unsafe { (*prover).seed_genesis(&[]) };
    eprintln!("specie-proverd: genesis seeded (empty regtest state)");

    let _ = std::fs::remove_file(sock_path);
    let listener = UnixListener::bind(sock_path)?;

    let vk_cached = Arc::new(unsafe { (*prover).vk_bytes() });
    let vsock = format!("{sock_path}.verify");
    let _ = std::fs::remove_file(&vsock);
    match UnixListener::bind(&vsock) {
        Ok(vl) => {
            eprintln!("specie-proverd: verify socket (concurrent, verify-only) on {vsock}");
            let vk_for_acceptor = Arc::clone(&vk_cached);
            let live_verify = Arc::new(AtomicUsize::new(0));
            thread::spawn(move || {
                for vs in vl.incoming() {
                    match vs {
                        Ok(vs) => {
                            if live_verify.fetch_add(1, Ordering::Relaxed) >= MAX_VERIFY_THREADS {
                                live_verify.fetch_sub(1, Ordering::Relaxed);
                                eprintln!("specie-proverd: verify socket at capacity ({MAX_VERIFY_THREADS}); dropping connection");
                                drop(vs);
                                continue;
                            }
                            let vk = Arc::clone(&vk_for_acceptor);
                            let live = Arc::clone(&live_verify);
                            thread::spawn(move || {
                                let _ = vs.set_read_timeout(Some(BODY_READ_TIMEOUT));
                                if let Err(e) = serve_verify(vs, vk) {
                                    eprintln!("specie-proverd: verify connection I/O error: {e}");
                                }
                                live.fetch_sub(1, Ordering::Relaxed);
                            });
                        }
                        Err(e) => eprintln!("specie-proverd: verify accept error: {e}"),
                    }
                }
            });
        }
        Err(e) => eprintln!("specie-proverd: WARN could not bind verify socket {vsock}: {e}"),
    }
    println!("READY");
    let _ = std::io::stdout().flush();
    eprintln!("specie-proverd: baked; listening on {sock_path}");

    for stream in listener.incoming() {
        match stream {
            Ok(s) => match serve(s, prover, fri_mode) {
                Ok(true) => break,
                Ok(false) => {
                    eprintln!("specie-proverd: node disconnected; awaiting reconnect");
                    continue;
                }
                Err(e) => {
                    eprintln!("specie-proverd: connection I/O error: {e}; awaiting reconnect");
                    continue;
                }
            },
            Err(e) => {
                eprintln!("specie-proverd: accept error: {e}");
                break;
            }
        }
    }

    unsafe { specie_fold_prover_free(prover) };
    let _ = std::fs::remove_file(sock_path);
    Ok(())
}

#[cfg(test)]
mod frame_tests {
    use super::{read_exact_frame, MAX_FRAME};
    use std::io::Write;
    use std::os::unix::net::UnixStream;

    #[test]
    fn proto_version_and_bundle_framing_are_prover_free_and_signed() {
        use super::{serve, FoldProver, OP_PROTO_VERSION, OP_PROVE_BUNDLE, FOLD_PROTOCOL_VERSION};
        use std::io::Read;

        struct P(*mut FoldProver);
        unsafe impl Send for P {}
        let p = P(std::ptr::null_mut());

        let (mut c, server) = UnixStream::pair().unwrap();
        let h = std::thread::spawn(move || {
            let p = p;
            let _ = serve(server, p.0, 0);
        });

        let send = |c: &mut UnixStream, payload: &[u8]| {
            c.write_all(&(payload.len() as u32).to_le_bytes()).unwrap();
            c.write_all(payload).unwrap();
        };
        let recv = |c: &mut UnixStream| -> (i32, Vec<u8>) {
            let mut len = [0u8; 4];
            c.read_exact(&mut len).unwrap();
            let mut buf = vec![0u8; u32::from_le_bytes(len) as usize];
            c.read_exact(&mut buf).unwrap();
            let rc = i32::from_le_bytes(buf[0..4].try_into().unwrap());
            let dl = u32::from_le_bytes(buf[4..8].try_into().unwrap()) as usize;
            (rc, buf[8..8 + dl].to_vec())
        };

        send(&mut c, &[OP_PROTO_VERSION]);
        let (rc, data) = recv(&mut c);
        assert_eq!(rc, 0, "OP_PROTO_VERSION rc");
        assert_eq!(data, FOLD_PROTOCOL_VERSION.to_le_bytes(), "version payload");

        let mut f = vec![OP_PROVE_BUNDLE];
        f.extend_from_slice(&4u32.to_le_bytes());
        f.extend_from_slice(&[1, 2, 3, 4]);
        f.extend_from_slice(&[0u8; specie_prover::header::HEADER_LEN]);
        f.extend_from_slice(&2u32.to_le_bytes());
        f.extend_from_slice(&[9, 9]);
        f.extend_from_slice(&2u32.to_le_bytes());
        f.extend_from_slice(&[7, 7]);
        f.extend_from_slice(&0u64.to_le_bytes());
        send(&mut c, &f);
        let (rc, data) = recv(&mut c);
        assert!(rc < 0, "null-prover bundle fold ⇒ signed retry rc, got {rc}");
        assert!(data.is_empty(), "no aggregate on a retry rc");

        send(&mut c, &[OP_PROVE_BUNDLE, 0xff]);
        let (rc, _) = recv(&mut c);
        assert!(rc < 0, "malformed bundle framing ⇒ signed retry rc, got {rc}");

        drop(c);
        h.join().unwrap();
    }

    #[test]
    fn oversize_frame_len_is_rejected_not_allocated() {
        let (mut a, mut b) = UnixStream::pair().unwrap();
        a.write_all(&u32::MAX.to_le_bytes()).unwrap();
        drop(a);
        let e = read_exact_frame(&mut b).unwrap_err();
        assert_eq!(e.kind(), std::io::ErrorKind::InvalidData, "an oversize frame length must be rejected");
    }

    #[test]
    fn stalled_body_after_length_times_out_not_hangs() {
        use super::read_frame_bounded;
        use std::time::Duration;
        {
            let (_p, q) = UnixStream::pair().unwrap();
            if q.set_read_timeout(Some(Duration::from_millis(50))).is_err() {
                eprintln!("skip stalled-body test: set_read_timeout unsupported on this platform's AF_UNIX socket");
                return;
            }
        }
        let (mut a, mut b) = UnixStream::pair().unwrap();
        a.write_all(&16u32.to_le_bytes()).unwrap();
        let e = read_frame_bounded(&mut b, Duration::from_millis(150)).unwrap_err();
        assert!(
            matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut),
            "a stalled body must return a timeout (WouldBlock/TimedOut), got {:?}", e.kind()
        );
        drop(a);
        let (mut a, mut b) = UnixStream::pair().unwrap();
        let payload = b"\x0aworldbody".to_vec();
        a.write_all(&(payload.len() as u32).to_le_bytes()).unwrap();
        a.write_all(&payload).unwrap();
        drop(a);
        assert_eq!(read_frame_bounded(&mut b, Duration::from_secs(5)).unwrap(), payload);
    }

    #[test]
    fn cap_boundary_rejects_over_but_passes_honest() {
        let (mut a, mut b) = UnixStream::pair().unwrap();
        a.write_all(&((MAX_FRAME as u32) + 1).to_le_bytes()).unwrap();
        drop(a);
        assert_eq!(read_exact_frame(&mut b).unwrap_err().kind(), std::io::ErrorKind::InvalidData);

        let (mut a, mut b) = UnixStream::pair().unwrap();
        let payload = b"\x05hello".to_vec();
        a.write_all(&(payload.len() as u32).to_le_bytes()).unwrap();
        a.write_all(&payload).unwrap();
        drop(a);
        assert_eq!(read_exact_frame(&mut b).unwrap(), payload, "an honest small frame still round-trips");
    }
}
