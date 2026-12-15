//! Poison-pill fuzzer for the fold prover, run in isolated child processes.
//!
//! It hunts inputs that pass every native gate and then abort the process inside proving (a panic in a
//! rayon worker). A sequential panic is caught by the prover and becomes a graceful rejection; a worker
//! abort cannot be caught in-process, so each case runs in a persistent child that streams verdicts.
//! A child that dies without a verdict marks its last case as a poison pill; the parent respawns it,
//! skips that case and continues. At most one worker is alive at a time and every child is reaped.
//! `executor_detects_abort_panic_ok` checks this machinery with synthetic cases and no prover; the real
//! sweep `poison_pill_fuzz_block_seam` builds a FoldProver and is ignored outside the full tier.

use std::collections::VecDeque;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, Command, Stdio};


#[derive(Debug, Clone, PartialEq)]
enum Outcome {
    Proved,
    Rejected,
    PanicCaught,
    Poison(String),
}

fn parse_verdict(line: &str) -> Option<(u64, Outcome)> {
    let idx = line.find("VERDICT ")?;
    let mut it = line[idx + "VERDICT ".len()..].split_whitespace();
    let id: u64 = it.next()?.parse().ok()?;
    let o = match it.next()? {
        "proved" => Outcome::Proved,
        "rejected" => Outcome::Rejected,
        "panic_caught" => Outcome::PanicCaught,
        _ => return None,
    };
    Some((id, o))
}


fn spawn_worker(synthetic: bool) -> Child {
    let exe = std::env::current_exe().expect("current_exe");
    let mem_kb: u64 = std::env::var("POISON_MEM_KB").ok().and_then(|s| s.parse().ok()).unwrap_or(128 * 1024 * 1024);
    let inner = format!(
        "ulimit -v {mem_kb} 2>/dev/null; exec \"{}\" --exact poison_pill_worker_entry --ignored --nocapture --test-threads=1",
        exe.display()
    );
    let mut cmd = Command::new("bash");
    cmd.arg("-c")
        .arg(inner)
        .env("POISON_WORKER", "1")
        .env("RUST_BACKTRACE", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    let stderr_path = std::env::var("POISON_STDERR").unwrap_or_else(|_| "/tmp/poison_worker_stderr.log".into());
    match std::fs::OpenOptions::new().create(true).append(true).open(&stderr_path) {
        Ok(f) => { cmd.stderr(Stdio::from(f)); }
        Err(_) => { cmd.stderr(Stdio::null()); }
    }
    if synthetic {
        cmd.env("POISON_SYNTHETIC", "1");
    }
    cmd.spawn().expect("spawn worker")
}

/// Runs each case id in an isolated worker, marking a worker death as poison and resuming the rest.
fn run_corpus(ids: &[u64], synthetic: bool) -> Vec<(u64, Outcome)> {
    run_corpus_with_spawner(ids, || spawn_worker(synthetic))
}

fn run_corpus_with_spawner(ids: &[u64], mut spawn: impl FnMut() -> Child) -> Vec<(u64, Outcome)> {
    let mut results: Vec<(u64, Outcome)> = Vec::new();
    let mut pending: VecDeque<u64> = ids.iter().copied().collect();

    while !pending.is_empty() {
        let mut child = spawn();
        let mut stdin = child.stdin.take().unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        loop {
            let mut line = String::new();
            match stdout.read_line(&mut line) {
                Ok(0) => {
                    drop(stdin);
                    let status = child.wait().expect("reap worker that failed during startup");
                    panic!("poison worker failed before READY ({status}); no input was sent; check POISON_STDERR and POISON_MEM_KB");
                }
                Ok(_) if line.trim_end().ends_with("POISON_WORKER_READY") => break,
                Ok(_) => {}
                Err(e) => {
                    drop(stdin);
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("cannot read poison worker readiness: {e}");
                }
            }
        }
        let mut clean_drain = false;

        loop {
            let Some(&id) = pending.front() else {
                clean_drain = true;
                break;
            };
            if writeln!(stdin, "{id}").is_err() || stdin.flush().is_err() {
                results.push((id, Outcome::Poison("ready worker died before accepting input".into())));
                pending.pop_front();
                break;
            }
            let mut verdict: Option<Outcome> = None;
            let mut died = false;
            loop {
                let mut line = String::new();
                match stdout.read_line(&mut line) {
                    Ok(0) => { died = true; break; }
                    Ok(_) => {
                        if let Some((vid, o)) = parse_verdict(&line) {
                            assert_eq!(vid, id, "verdict id must match the sent id (lock-step protocol)");
                            verdict = Some(o);
                            break;
                        }
                    }
                    Err(_) => { died = true; break; }
                }
            }
            if died {
                eprintln!("[poison-fuzz] case {id} -> POISON (worker died — see /tmp/poison_worker_stderr.log)");
                let _ = std::io::Write::flush(&mut std::io::stderr());
                results.push((id, Outcome::Poison("child died (abort/hang) — no verdict".into())));
                pending.pop_front();
                break;
            }
            let o = verdict.unwrap();
            eprintln!("[poison-fuzz] case {id} -> {o:?}");
            let _ = std::io::Write::flush(&mut std::io::stderr());
            results.push((id, o));
            pending.pop_front();
        }

        drop(stdin);
        let _ = child.wait();
        if clean_drain {
            break;
        }
    }
    results
}


#[test]
#[ignore = "worker re-exec target (spawned by the executor via POISON_WORKER); not a standalone test"]
fn poison_pill_worker_entry() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    if std::env::var("POISON_WORKER").is_err() {
        return;
    }
    let synthetic = std::env::var("POISON_SYNTHETIC").is_ok();

    let mut prover = if synthetic { None } else { Some(specie_fold::FoldProver::new(1)) };
    println!("POISON_WORKER_READY");
    std::io::stdout().flush().expect("announce worker readiness");

    let stdin = std::io::stdin();
    for line in stdin.lock().lines() {
        let line = match line {
            Ok(l) => l,
            Err(_) => break,
        };
        let id: u64 = match line.trim().parse() {
            Ok(n) => n,
            Err(_) => continue,
        };
        let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            run_case(id, prover.as_mut(), synthetic)
        }))
        .unwrap_or("panic_caught");
        println!("VERDICT {id} {verdict}");
        std::io::stdout().flush().ok();
    }
}

/// Runs one case in the worker and returns its verdict string; a real poison pill kills the process.
fn run_case(id: u64, prover: Option<&mut specie_fold::FoldProver>, synthetic: bool) -> &'static str {
    if synthetic {
        return match id {
            1 => std::process::abort(),
            2 => panic!("synthetic sequential panic"),
            _ => "rejected",
        };
    }

    let prover = prover.expect("real mode has a prover");
    let (body, load_class) = block_seam_corpus(id);
    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());
    let tip0 = prover.tree_root();

    match prover.build_block_from_body(&hdr, &body, load_class) {
        Some(_) => "proved",
        None => {
            assert_eq!(prover.tree_root(), tip0, "case {id}: a rejected body moved the tip (half-advance)");
            assert!(!prover.is_poisoned(), "case {id}: a rejected body poisoned the handle");
            "rejected"
        }
    }
}

/// Returns the hostile and boundary block body plus load class for a case id.
fn block_seam_corpus(id: u64) -> (Vec<u8>, usize) {
    use specie_prover::poseidon2::F;
    use specie_prover::state_machine::EMISSION_INITIAL;
    let body = |coinbase: &[(u64, specie_prover::poseidon2_w24::Word12)]| specie_prover::tx_wire::serialize_producer_body_full_v2(coinbase, &[], &[], &[], &[]);
    let owner: specie_prover::poseidon2_w24::Word12 = core::array::from_fn(|i| F::new(0x1000 + i as u32));
    match id {
        0 => (vec![], 128),
        1 => (vec![0u8; 10], 128),
        2 => (vec![0xABu8; 4096], 128),
        3 => (vec![0xFFu8; 1 << 16], 128),
        4 => (body(&[(EMISSION_INITIAL, owner)]), 128),
        5 => (body(&[(1, owner)]), 128),
        6 => (body(&[(u32::MAX as u64, owner)]), 128),
        7 => (body(&[(EMISSION_INITIAL, owner)]), 0),
        8 => (body(&[(EMISSION_INITIAL, owner)]), 999_999),
        9 => (body(&[(EMISSION_INITIAL, owner)]), usize::MAX),
        10 => (body(&[(10, owner), (20, owner), (30, owner)]), 128),
        _ => (vec![], 128),
    }
}

const BLOCK_SEAM_CORPUS_LEN: u64 = 11;


/// A worker that fails before READY fails the sweep at once, without rebuilding for later cases.
#[test]
fn executor_stops_after_a_worker_startup_failure() {
    let mut starts = 0;
    let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run_corpus_with_spawner(&[0, 1, 2], || {
            starts += 1;
            Command::new("sh").args(["-c", "exit 23"])
                .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap()
        })
    }));
    let failure = failed.expect_err("startup failure must fail the sweep, never pass or skip its cases");
    let message = failure.downcast_ref::<String>().expect("startup diagnostic");
    assert!(message.contains("before READY"), "{message}");
    assert_eq!(starts, 1, "startup failure must not trigger another expensive construction");
}

/// The executor classifies an abort as poison, a panic as caught, and respawns after a death.
#[test]
fn executor_detects_abort_panic_ok() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let ids = [0u64, 2, 3, 1, 4];
    let out = run_corpus(&ids, true);
    let map: std::collections::HashMap<u64, Outcome> = out.into_iter().collect();

    assert_eq!(map.get(&0), Some(&Outcome::Rejected), "id0: benign case ⇒ handled");
    assert_eq!(map.get(&2), Some(&Outcome::PanicCaught), "id2: a SEQUENTIAL panic must be CAUGHT (not poison)");
    assert_eq!(map.get(&3), Some(&Outcome::Rejected), "id3: the worker must SURVIVE the caught panic and keep serving");
    assert!(matches!(map.get(&1), Some(Outcome::Poison(_))), "id1: a real process abort must be classified POISON");
    assert_eq!(map.get(&4), Some(&Outcome::Rejected), "id4: the executor must RESPAWN after the abort and finish the rest");
}

/// No block-body corpus case may abort or panic, and each case's outcome is pinned exactly.
#[test]
#[ignore = "builds a FoldProver + runs isolated proves (~minutes); full-tier poison-pill sweep"]
fn poison_pill_fuzz_block_seam() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let ids: Vec<u64> = vec![4, 5, 6, 10, 0, 1, 2, 3, 7, 8, 9];
    let out = run_corpus(&ids, false);
    let got: std::collections::HashMap<u64, Outcome> = out.iter().cloned().collect();

    let bad: Vec<_> = out
        .iter()
        .filter(|(_, o)| matches!(o, Outcome::Poison(_) | Outcome::PanicCaught))
        .collect();
    assert!(bad.is_empty(), "POISON/PANIC in the block-body sweep (chain-halt / unexpected-panic risk): {bad:?}");

    let expected: &[(u64, Outcome)] = &[
        (4, Outcome::Proved), (5, Outcome::Rejected), (6, Outcome::Rejected),
        (0, Outcome::Rejected), (1, Outcome::Rejected), (2, Outcome::Rejected), (3, Outcome::Rejected),
        (7, Outcome::Rejected), (8, Outcome::Rejected), (9, Outcome::Rejected), (10, Outcome::Rejected),
    ];
    let mut drift: Vec<String> = Vec::new();
    for (id, exp) in expected {
        match got.get(id) {
            Some(o) if o == exp => {}
            other => drift.push(format!("case {id}: expected {exp:?}, got {other:?}")),
        }
    }
    assert!(
        drift.is_empty(),
        "block-seam outcome drift (a positive control stopped proving):\n {}",
        drift.join("\n  ")
    );

    eprintln!("poison-pill block seam: {} cases — 1 proved, 10 rejected, 0 poison/panic, all outcomes pinned ✓", out.len());
}
