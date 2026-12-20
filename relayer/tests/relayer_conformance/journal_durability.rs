//! Exercise journal publication failures before and after rename, including a relayer restart.

use super::*;
use std::{cell::Cell, fs, path::Path};

thread_local! {
    static DIRECTORY_ERRNO: Cell<i32> = const { Cell::new(0) };
}

struct FailDirectorySync;

impl FailDirectorySync {
    fn with_errno(error: i32) -> Self {
        DIRECTORY_ERRNO.set(error);
        Self
    }
}

impl Drop for FailDirectorySync {
    fn drop(&mut self) {
        DIRECTORY_ERRNO.set(0);
    }
}

// Only directory syncs on the calling test thread fail. File contents still reach the kernel.
#[unsafe(no_mangle)]
extern "C" fn fsync(fd: libc::c_int) -> libc::c_int {
    let error = DIRECTORY_ERRNO.try_with(Cell::get).unwrap_or(0);
    if error != 0 && fs::metadata(format!("/proc/self/fd/{fd}")).is_ok_and(|m| m.is_dir()) {
        if error == libc::EINTR {
            DIRECTORY_ERRNO.set(0);
        }
        // SAFETY: libc provides this thread's errno location on Linux.
        unsafe { *libc::__errno_location() = error };
        return -1;
    }
    // SAFETY: forward the descriptor to the same kernel operation as libc::fsync.
    unsafe { libc::syscall(libc::SYS_fsync, fd) as libc::c_int }
}

#[test]
fn cached_send_waits_for_journal_on_retry_and_restart() {
    let dir = temp_dir("journal_send");
    let path = dir.join("journal.json");
    let pw = [w(12), w(22), w(32), w(42), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let chain = word_to_hex(&cid);
    let rpc = make_sim_node(pw, 10_000_000);
    let calls = Arc::new(AtomicUsize::new(0));
    let open = || {
        let config = RelayerConfig {
            network: Network::Regtest,
            immediate: true,
            ..Default::default()
        };
        let journal = RelayerJournal::load_or_create(&path).unwrap();
        let mut engine = RelayerEngine::new(config, rpc.clone(), journal);
        engine
            .register_backend(Box::new(CountingMockBackend::new(pw, calls.clone())))
            .unwrap();
        engine
    };
    let mut engine = open();
    engine
        .ingest_burn(&make_valid_burn(&pw, &cid, 1, 100_000), 1000)
        .unwrap();

    let tmp = dir.join("journal.json.tmp");
    fs::create_dir(&tmp).unwrap();
    assert!(engine.tick_chain(&cid, 1001, false).is_err());
    let raw = engine
        .journal()
        .cached_batch(&chain)
        .unwrap()
        .raw_bytes()
        .unwrap();
    assert!(engine.tick_chain(&cid, 1002, false).is_err());
    assert!(rpc.0.borrow().send_calls.is_empty());
    assert!(RelayerJournal::load_or_create(&path)
        .unwrap()
        .cached_batch(&chain)
        .is_none());
    fs::remove_dir(tmp).unwrap();

    let fault = FailDirectorySync::with_errno(libc::EIO);
    assert!(engine.tick_chain(&cid, 1003, false).is_err());
    drop(engine);
    let mut engine = open();
    assert_eq!(
        engine
            .journal()
            .cached_batch(&chain)
            .unwrap()
            .raw_bytes()
            .unwrap(),
        raw
    );
    assert!(engine.tick_chain(&cid, 1004, true).is_err());
    assert!(rpc.0.borrow().send_calls.is_empty());
    drop(fault);

    let outcome = engine.tick_chain(&cid, 1005, false).unwrap();
    assert!(matches!(
        outcome,
        TickOutcome::CachedBatchHeld {
            rebroadcasted: true,
            ..
        }
    ));
    assert_eq!(rpc.0.borrow().send_calls.as_slice(), &[raw]);
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn intake_waits_for_directory_sync_before_acknowledging_or_archiving() {
    let dir = temp_dir("journal_intake");
    let path = dir.join("journal.json");
    let spool = dir.join("spool");
    fs::create_dir(&spool).unwrap();
    let pw = [w(12), w(22), w(32), w(42), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let burn = make_valid_burn(&pw, &cid, 1, 100_000);
    let journal = RelayerJournal::load_or_create(&path).unwrap();
    let mut engine = RelayerEngine::new(RelayerConfig::default(), make_sim_node(pw, 0), journal);
    let incoming = spool.join("burn.json");
    let archived = spool.join("processed/burn.json");
    fs::write(
        &incoming,
        serde_json::to_vec(&StoredBurnRecord::from_record(&burn)).unwrap(),
    )
    .unwrap();

    let fault = FailDirectorySync::with_errno(libc::EIO);
    assert!(engine.ingest_burn(&burn, 1000).is_err());
    assert!(engine.ingest_burn(&burn, 1001).is_err());
    assert!(ingest_spool_dir(&spool, engine.journal_mut(), 1002).is_err());
    assert!(incoming.is_file() && !archived.exists());
    drop(fault);
    assert!(!engine.ingest_burn(&burn, 1003).unwrap());
    ingest_spool_dir(&spool, engine.journal_mut(), 1004).unwrap();
    assert!(archived.is_file() && !incoming.exists());
    assert_eq!(
        RelayerJournal::load_or_create(path)
            .unwrap()
            .burn_count(&word_to_hex(&cid)),
        1
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn bare_journal_name_syncs_the_current_directory() {
    // Isolate cwd from the other tests and keep all journal files in the temp directory.
    const CHILD: &str = "SPECIE_TEST_JOURNAL_CWD";
    if std::env::var_os(CHILD).is_none() {
        let dir = temp_dir("journal_cwd");
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "journal_durability::bare_journal_name_syncs_the_current_directory",
            ])
            .env(CHILD, "1")
            .current_dir(&dir)
            .status()
            .unwrap();
        let wrote_journal = dir.join("journal.json").is_file();
        fs::remove_dir_all(dir).unwrap();
        assert!(status.success() && wrote_journal);
        return;
    }

    let journal = RelayerJournal::load_or_create("journal.json").unwrap();
    let fault = FailDirectorySync::with_errno(libc::EIO);
    let err = journal.save_atomic().unwrap_err();
    assert!(err.contains("sync journal dir .:"), "{err}");
    assert!(Path::new("journal.json").is_file());
    drop(fault);
    for errno in [libc::EINTR, libc::EINVAL, libc::EBADF] {
        let _fault = FailDirectorySync::with_errno(errno);
        journal.save_atomic().unwrap();
    }
    assert!(RelayerJournal::load_or_create("journal.json/child").is_err());
}
