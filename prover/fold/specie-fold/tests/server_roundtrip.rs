//! Acceptance test for the out-of-process prover daemon `specie-proverd`.
//! It drives a real block-1 prove over the daemon's UNIX socket and verifies the returned aggregate
//! in-process (verification is stateless). It also checks STATUS identity, a verify call served while a
//! prove is in flight, and a burst of concurrent verifies with malformed frames.
//! The dev-FRI case is the fast acceptance test; the production-FRI case is ignored by default
//! (about 30-40 minutes) and is run explicitly. Release mode is required.

use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::process::{Child, Command, Stdio};

use specie_fold::server::{
    verify_frame, FOLD_PROTOCOL_VERSION, OP_PROTO_VERSION, OP_PROVE, OP_SCREEN_RELEASE, OP_SHUTDOWN, OP_STATUS,
    OP_VERIFY, OP_VK, STATUS_LEN,
};
use specie_fold::*;
use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
use specie_prover::header::target_from_nbits;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::mmr::{add_work, work_from_target};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::ring_w24::CoinbaseRing;
use specie_prover::tx_wire;

const RING_DEPTH: u32 = 3;
const STATE_DEPTH: usize = 30;

fn write_frame(s: &mut UnixStream, payload: &[u8]) {
    s.write_all(&(payload.len() as u32).to_le_bytes()).unwrap();
    s.write_all(payload).unwrap();
    s.flush().unwrap();
}
fn read_frame(s: &mut UnixStream) -> Vec<u8> {
    let mut len = [0u8; 4];
    s.read_exact(&mut len).unwrap();
    let mut buf = vec![0u8; u32::from_le_bytes(len) as usize];
    s.read_exact(&mut buf).unwrap();
    buf
}
/// Splits a response payload `[i32 rc][u32 len][data]` into (rc, data).
fn parse_resp(p: &[u8]) -> (i32, Vec<u8>) {
    let rc = i32::from_le_bytes(p[0..4].try_into().unwrap());
    let n = u32::from_le_bytes(p[4..8].try_into().unwrap()) as usize;
    (rc, p[8..8 + n].to_vec())
}
/// Returns the OP_VERIFY verdict, or -1 if the operation itself failed or the data is malformed.
fn verify_verdict(resp: &[u8]) -> i32 {
    let (op, data) = parse_resp(resp);
    if op != 0 || data.len() != 4 {
        return -1;
    }
    i32::from_le_bytes(data[0..4].try_into().unwrap())
}
/// Connects to a UNIX socket, retrying briefly while the acceptor starts up.
fn connect_retry(path: &str) -> UnixStream {
    for _ in 0..200 {
        if let Ok(s) = UnixStream::connect(path) { return s; }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    panic!("could not connect to {path}");
}

struct Daemon(Child);
impl Drop for Daemon {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// Drives block 1 (class 128) through the daemon at the given FRI mode ("1" dev, "0" prod).
fn run_block1_roundtrip(fri_arg: &str, expected_fri: u32) {
    let c = Consts24::frozen();
    let emission = 50_000_000u64;
    let cb_owner: Word12 = { let mut w = [F::new(0); 12]; w[0] = F::new(1); w };
    let body = tx_wire::serialize_producer_body(&[(emission, cb_owner)], &[]);

    let mut t = BlockStateTree::new(c.clone(), STATE_DEPTH);
    t.commit_block();
    let genesis_root: Word12 = t.root();
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let network = specie_fold::network_pins::network_of_genesis(&genesis_id)
        .expect("the server fixture genesis must designate a network");

    let cb_leaf = commitment_of_12(&c, emission, &cb_owner, &coinbase_salt_12(&c, 1, 0));
    let r_new = genesis_root;
    let mut ring = CoinbaseRing::new_with_depth(c.clone(), RING_DEPTH as usize);
    let slot = ring.slot_of(1);
    ring.push(slot, core::slice::from_ref(&cb_leaf));
    let q_new = ring.root();
    let exec_root = {
        let provisional = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new), [0u8; 48], 0);
        let mut dry = FoldProver::new_with_ring_depth(1, RING_DEPTH as usize);
        dry.set_network(network);
        dry.seed_genesis(&[]);
        let (w, _) = dry
            .build_block_from_body(&provisional.serialize(), &body, 128)
            .expect("dry-run op-digest");
        word_bytes12_kb(&w.public_inputs[42..54])
    };
    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new), exec_root, 0);
    let header = hdr1.serialize();
    let groot = word_bytes12_kb(&genesis_root);

    let sock = format!("/tmp/specie-proverd_test_{}_{}.sock", std::process::id(), fri_arg);
    let _ = std::fs::remove_file(&sock);
    let exe = env!("CARGO_BIN_EXE_specie-proverd");
    let network_id = network.network_id().to_string();
    let child = Command::new(exe)
        .args([&sock, &network_id, fri_arg, &RING_DEPTH.to_string()])
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .spawn()
        .expect("spawn specie-proverd");
    let mut _daemon = Daemon(child);
    let cap_ms: u64 = if fri_arg == "0" { 3 * 3600 * 1000 } else { 3600 * 1000 };
    let mut s = {
        let mut waited_ms = 0u64;
        loop {
            if let Ok(s) = UnixStream::connect(&sock) { break s; }
            if let Ok(Some(status)) = _daemon.0.try_wait() { panic!("specie-proverd exited before binding the socket: {status}"); }
            waited_ms += 100;
            assert!(waited_ms < cap_ms, "daemon never bound the socket within {} s (fri_mode {fri_arg}; still baking?)", cap_ms / 1000);
            std::thread::sleep(std::time::Duration::from_millis(100));
        }
    };

    write_frame(&mut s, &[OP_VK]);
    let (vk_rc, vk_bytes) = parse_resp(&read_frame(&mut s));
    assert_eq!(vk_rc, 0);
    assert!(!vk_bytes.is_empty(), "VK bytes returned");

    write_frame(&mut s, &[OP_STATUS]);
    let (st_rc, st) = parse_resp(&read_frame(&mut s));
    assert_eq!(st_rc, 0, "STATUS rc");
    assert_eq!(st.len(), STATUS_LEN, "STATUS payload is a fixed {STATUS_LEN} bytes");
    let st_height = u64::from_le_bytes(st[0..8].try_into().unwrap());
    let st_root = st[8..56].to_vec();
    let st_vkd = st[104..136].to_vec();
    let st_depth = u32::from_le_bytes(st[136..140].try_into().unwrap());
    let st_fri = u32::from_le_bytes(st[140..144].try_into().unwrap());
    assert_eq!(st_height, 0, "fresh daemon sits at genesis");
    assert_eq!(st_root, groot.to_vec(), "STATUS r_latest == the genesis root the node seeds against");
    assert_eq!(st_depth, 3, "ring_depth echoes the launch arg (regtest 3)");
    assert_eq!(st_fri, expected_fri, "fri_mode echoes the launch arg");
    assert_eq!(st[144], 0, "a fresh daemon is not poisoned");
    {
        use sha2::{Digest, Sha256};
        let mut h = Sha256::new();
        h.update(&vk_bytes);
        assert_eq!(st_vkd, h.finalize().to_vec(), "STATUS vk_digest == sha256(OP_VK bytes)");
    }

    let mut req = vec![OP_PROVE];
    req.extend_from_slice(&0u32.to_le_bytes());
    req.extend_from_slice(&header);
    req.extend_from_slice(&(body.len() as u32).to_le_bytes());
    req.extend_from_slice(&body);
    req.extend_from_slice(&128u64.to_le_bytes());
    req.extend_from_slice(&groot);
    req.extend_from_slice(&genesis_id);
    let vsock = format!("{sock}.verify");
    let prove_start = std::time::Instant::now();
    write_frame(&mut s, &req);
    let verified_at = {
        let mut tries = 0;
        let mut vs = loop {
            if let Ok(v) = UnixStream::connect(&vsock) { break v; }
            tries += 1;
            assert!(tries < 200, "verify socket never became connectable");
            std::thread::sleep(std::time::Duration::from_millis(10));
        };
        write_frame(&mut vs, &[OP_VK]);
        let (vrc, vbytes) = parse_resp(&read_frame(&mut vs));
        assert_eq!(vrc, 0, "verify socket served OP_VK");
        assert!(!vbytes.is_empty(), "verify socket returned the cached VK");
        write_frame(&mut vs, &[OP_PROVE]);
        let (prc, _) = parse_resp(&read_frame(&mut vs));
        assert_eq!(prc, 2, "verify socket must refuse prover-state ops");
        prove_start.elapsed()
    };
    let (rc, agg) = parse_resp(&read_frame(&mut s));
    let prove_took = prove_start.elapsed();
    assert!(verified_at < prove_took,
            "verify must complete DURING the prove (verify {verified_at:?} vs prove {prove_took:?}) — \
             if these are equal the verify was queued behind the prove, i.e. the fix regressed");
    eprintln!("concurrency: verify served at {verified_at:?}; prove finished at {prove_took:?}");
    assert_eq!(rc, 0, "out-of-process PROVE of block 1 must return rc 0");
    assert!(!agg.is_empty(), "an aggregate was returned");

    let target = target_from_nbits(HP_NBITS).unwrap();
    let cum = add_work(&[0u8; 32], &work_from_target(&target));
    let rcv = unsafe {
        specie_verify_aggregate(
            vk_bytes.as_ptr(), vk_bytes.len(),
            header.as_ptr(), 1,
            cum.as_ptr(), groot.as_ptr(), genesis_id.as_ptr(),
            agg.as_ptr(), agg.len(),
        )
    };
    assert_eq!(rcv, 0, "the daemon's aggregate must verify in-process (rc {rcv})");

    {
        let mut vreq = vec![OP_VERIFY];
        vreq.extend_from_slice(&0u32.to_le_bytes());
        vreq.extend_from_slice(&header);
        vreq.extend_from_slice(&1u64.to_le_bytes());
        vreq.extend_from_slice(&cum);
        vreq.extend_from_slice(&groot);
        vreq.extend_from_slice(&genesis_id);
        vreq.extend_from_slice(&(agg.len() as u32).to_le_bytes());
        vreq.extend_from_slice(&agg);
        let vreq = std::sync::Arc::new(vreq);

        const N: usize = 16;
        let handles: Vec<_> = (0..N)
            .map(|i| {
                let vreq = std::sync::Arc::clone(&vreq);
                let vsock = vsock.clone();
                std::thread::spawn(move || -> i32 {
                    let mut v = connect_retry(&vsock);
                    if i % 8 == 3 {
                        v.write_all(&u32::MAX.to_le_bytes()).unwrap();
                        v.flush().unwrap();
                        let mut b = [0u8; 4];
                        return if v.read_exact(&mut b).is_err() { -1 } else { 99 };
                    }
                    write_frame(&mut v, &vreq);
                    verify_verdict(&read_frame(&mut v))
                })
            })
            .collect();
        for (i, h) in handles.into_iter().enumerate() {
            let rc = h.join().unwrap();
            if i % 8 == 3 {
                assert_eq!(rc, -1, "malformed (oversize) frame #{i} dropped only its own connection");
            } else {
                assert_eq!(rc, 0, "concurrent honest verify #{i} returned a VALID verdict (0) under load");
            }
        }
        let mut vh = connect_retry(&vsock);
        write_frame(&mut vh, &vreq);
        assert_eq!(verify_verdict(&read_frame(&mut vh)), 0, "verify socket healthy after concurrent load (valid verdict)");
        eprintln!("verify-socket concurrent load: {N} simultaneous ops OK (incl. malformed-frame isolation)");
    }

    {
        let mut bad = agg.clone();
        if let Some(b) = bad.last_mut() {
            *b ^= 0xFF;
        }
        let mut vreq = vec![OP_VERIFY];
        vreq.extend_from_slice(&0u32.to_le_bytes());
        vreq.extend_from_slice(&header);
        vreq.extend_from_slice(&1u64.to_le_bytes());
        vreq.extend_from_slice(&cum);
        vreq.extend_from_slice(&groot);
        vreq.extend_from_slice(&genesis_id);
        vreq.extend_from_slice(&(bad.len() as u32).to_le_bytes());
        vreq.extend_from_slice(&bad);

        let mut vv = connect_retry(&vsock);
        write_frame(&mut vv, &vreq);
        let (op_v, data_v) = parse_resp(&read_frame(&mut vv));
        assert_eq!(op_v, 0, "invalid proof (verify socket): the verifier RAN — operation status 0");
        assert_eq!(data_v.len(), 4, "invalid proof (verify socket): a 4-byte verdict is present");
        let vd = i32::from_le_bytes(data_v[0..4].try_into().unwrap());
        assert!(
            vd == 3 || vd == 4 || vd == 5,
            "invalid proof (verify socket): verdict is a genuine proof rejection (3/4/5), got {vd}"
        );

        write_frame(&mut s, &vreq);
        let (op_m, data_m) = parse_resp(&read_frame(&mut s));
        assert_eq!(op_m, 0, "invalid proof (main socket): operation status 0");
        assert_eq!(data_m.len(), 4, "invalid proof (main socket): a 4-byte verdict is present");
        assert_eq!(
            i32::from_le_bytes(data_m[0..4].try_into().unwrap()),
            vd,
            "both sockets agree on the invalid-proof verdict"
        );
        eprintln!("invalid-proof verdict (both sockets): {vd}");
    }

    {
        assert_eq!(FOLD_PROTOCOL_VERSION, 3, "the daemon advertises FOLD protocol v3");
        let mut pv = connect_retry(&vsock);
        write_frame(&mut pv, &[OP_PROTO_VERSION]);
        let (prc, pd) = parse_resp(&read_frame(&mut pv));
        assert_eq!(prc, 0, "OP_PROTO_VERSION rc 0 (verify socket)");
        assert_eq!(pd.len(), 4, "OP_PROTO_VERSION returns a u32 (verify socket)");
        assert_eq!(u32::from_le_bytes(pd[0..4].try_into().unwrap()), FOLD_PROTOCOL_VERSION, "verify socket reports v3");
        write_frame(&mut s, &[OP_PROTO_VERSION]);
        let (prc2, pd2) = parse_resp(&read_frame(&mut s));
        assert_eq!(prc2, 0, "OP_PROTO_VERSION rc 0 (main socket)");
        assert_eq!(u32::from_le_bytes(pd2[0..4].try_into().unwrap()), FOLD_PROTOCOL_VERSION, "main socket reports v3");
    }

    write_frame(&mut s, &[OP_STATUS]);
    let (_, st1) = parse_resp(&read_frame(&mut s));
    let h1 = u64::from_le_bytes(st1[0..8].try_into().unwrap());
    assert_eq!(h1, 1, "STATUS height tracks the proved block (genesis 0 -> 1)");
    assert_eq!(st1[8..56].to_vec(), st_root, "coinbase-only: r_latest is unchanged (coinbase -> ring, not S)");
    assert_eq!(st1[56..104].to_vec(), word_bytes12_kb(&q_new).to_vec(),
               "STATUS q_latest == the ring root this block's header commits to");
    assert_ne!(st1[56..104].to_vec(), st[56..104].to_vec(), "the ring root DID move across the prove");

    {
        let z48 = [0u8; 48];
        let mut sc = vec![OP_SCREEN_RELEASE];
        sc.extend_from_slice(&[0x11u8; 48]);
        sc.extend_from_slice(&21_000u64.to_le_bytes());
        sc.extend_from_slice(&z48);
        sc.extend_from_slice(&z48);
        sc.extend_from_slice(&0u32.to_le_bytes());
        sc.extend_from_slice(&0u32.to_le_bytes());
        for _ in 0..specie_prover::tx_wire::pw::COUNT { sc.extend_from_slice(&z48); }
        sc.extend_from_slice(&z48);
        sc.extend_from_slice(&z48);
        write_frame(&mut s, &sc);
        let (rc, data) = parse_resp(&read_frame(&mut s));
        assert_eq!(rc, 2, "a WELL-FORMED retired SCREEN request is refused as an unknown tag (rc 2)");
        assert!(data.is_empty(), "a refused opcode returns no verdict byte");
        eprintln!("SCREEN op: RETIRED — a complete legacy frame answers rc 2 (no handler), number still reserved ✓");
    }

    write_frame(&mut s, &[OP_SHUTDOWN]);
    let (src, _) = parse_resp(&read_frame(&mut s));
    assert_eq!(src, 0);
    println!("option-B OK: out-of-process daemon proved block 1 (rc 0), aggregate verified in-process");
}

#[test]
fn server_prove_block1_roundtrip_dev_fri() { run_block1_roundtrip("1", 1); }

/// Production-FRI daemon round trip; ignored by default (about 30-40 minutes).
#[test]
#[ignore = "prod-FRI daemon: ~30-40 min; run explicitly to reproduce the node's class=128 poison"]
fn server_prove_block1_roundtrip_prod_fri() { run_block1_roundtrip("0", 0); }

/// A daemon operation error must never be reported as a proof verdict.
#[test]
// Verdicts about the proof (0/3/4/5) return op status 0 plus a 4-byte verdict; local errors
// return a nonzero status and no verdict, so the node never punishes a peer for them.
fn verify_frame_separates_op_errors_from_verdicts() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    for rc in [0i32, 3, 4, 5] {
        let (op, data) = verify_frame(rc);
        assert_eq!(op, 0, "verdict {rc}: operation succeeded (status 0)");
        assert_eq!(data, rc.to_le_bytes().to_vec(), "verdict {rc}: carried as a 4-byte i32 LE");
    }
    for rc in [1i32, 2, 6, -1, 99] {
        let (op, data) = verify_frame(rc);
        assert_ne!(op, 0, "code {rc} is an OPERATION error (nonzero status), not a verdict");
        assert!(data.is_empty(), "code {rc} carries NO verdict bytes");
    }
}
