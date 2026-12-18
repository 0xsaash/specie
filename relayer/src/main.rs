//! specie-relayer: permissionless Bridge-IN relayer daemon (BRIDGE-IN-RELAYER.md section 8).
//! Parses flags, loads the journal, optionally registers MockChainBackend, and runs the poll loop.
//! Each tick ingests BurnRecord files from --spool-dir and reconciles every registered chain.
//! Mock backends, --print-mock-vk-commit, and dev FRI are refused on mainnet.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::Deserialize;
use specie_prover::poseidon2_w24::Word12;

use specie_relayer::backend::{mock_translator_vk_commit, MockChainBackend, Network};
use specie_relayer::engine::{RelayerConfig, RelayerEngine};
use specie_relayer::journal::{ingest_spool_dir, RelayerJournal};
use specie_relayer::rpc::{HttpNodeRpc, RpcEndpoint};
use specie_relayer::wire::{hex_to_word, word_to_hex};

#[derive(Debug, Deserialize)]
struct MockParamsConfig {
    param_words: [String; 5],
}

struct CliArgs {
    config: RelayerConfig,
    rpc_urls: Vec<String>,
    rpc_cookie: Option<PathBuf>,
    rpc_userpass: Option<String>,
    journal_path: PathBuf,
    spool_dir: Option<PathBuf>,
    mock_params_json: Option<PathBuf>,
    prove_fri: u32,
    print_mock_vk_commit: bool,
    once: bool,
}

fn unix_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn parse_args() -> Result<CliArgs, String> {
    let mut cfg = RelayerConfig::default();
    let mut min_batch_fee_override: Option<u64> = None;
    let mut rpc_urls = Vec::new();
    let mut rpc_cookie = None;
    let mut rpc_userpass = None;
    let mut journal_path = PathBuf::from("./specie-relayer-journal.json");
    let mut spool_dir = None;
    let mut mock_params_json = None;
    let mut prove_fri: u32 = 0;
    let mut print_mock_vk_commit = false;
    let mut once = false;

    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        let (flag, inline_val) = match arg.split_once('=') {
            Some((k, v)) => (k, Some(v.to_string())),
            None => (arg.as_str(), None),
        };
        let mut take_val = |name: &str| -> Result<String, String> {
            if let Some(v) = inline_val.clone() {
                Ok(v)
            } else {
                args.next().ok_or_else(|| format!("missing value for {name}"))
            }
        };

        match flag {
            "-h" | "--help" => {
                print_usage();
                std::process::exit(0);
            }
            "--network" => cfg.network = Network::parse(&take_val("--network")?)?,
            "--rpc-url" => rpc_urls.push(take_val("--rpc-url")?),
            "--rpc-cookie" => rpc_cookie = Some(PathBuf::from(take_val("--rpc-cookie")?)),
            "--rpc-auth" => rpc_userpass = Some(take_val("--rpc-auth")?),
            "--journal" => journal_path = PathBuf::from(take_val("--journal")?),
            "--spool-dir" => spool_dir = Some(PathBuf::from(take_val("--spool-dir")?)),
            "--mock-params-json" => mock_params_json = Some(PathBuf::from(take_val("--mock-params-json")?)),
            "--retention-secs" => {
                cfg.retention_secs = take_val("--retention-secs")?
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --retention-secs: {e}"))?;
            }
            "--retention-blocks" => {
                cfg.retention_blocks = take_val("--retention-blocks")?
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --retention-blocks: {e}"))?;
            }
            "--poll-interval-ms" => {
                cfg.poll_interval_ms = take_val("--poll-interval-ms")?
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --poll-interval-ms: {e}"))?;
            }
            "--batch-window-secs" => {
                cfg.batch_window_secs = take_val("--batch-window-secs")?
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --batch-window-secs: {e}"))?;
            }
            "--rebroadcast-interval-secs" => {
                cfg.rebroadcast_interval_secs = take_val("--rebroadcast-interval-secs")?
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --rebroadcast-interval-secs: {e}"))?;
            }
            "--min-batch-fee" => {
                min_batch_fee_override = Some(
                    take_val("--min-batch-fee")?
                        .parse::<u64>()
                        .map_err(|e| format!("invalid --min-batch-fee: {e}"))?,
                );
            }
            "--prove-fri" => {
                prove_fri = take_val("--prove-fri")?
                    .parse::<u32>()
                    .map_err(|e| format!("invalid --prove-fri: {e}"))?;
                if prove_fri > 1 {
                    return Err(format!("invalid --prove-fri={prove_fri} (expected 0=prod or 1=dev)"));
                }
            }
            "--print-mock-vk-commit" => print_mock_vk_commit = true,
            "--immediate" => cfg.immediate = true,
            "--once" => once = true,
            other => return Err(format!("unknown argument '{other}' (use --help)")),
        }
    }

    cfg.min_batch_fee = min_batch_fee_override.unwrap_or_else(|| {
        if cfg.network == Network::Regtest {
            0
        } else {
            specie_relayer::engine::DEFAULT_MIN_BATCH_FEE
        }
    });

    if rpc_urls.is_empty() {
        rpc_urls.push("http://127.0.0.1:18443".to_string());
    }

    Ok(CliArgs {
        config: cfg,
        rpc_urls,
        rpc_cookie,
        rpc_userpass,
        journal_path,
        spool_dir,
        mock_params_json,
        prove_fri,
        print_mock_vk_commit,
        once,
    })
}

fn print_usage() {
    eprintln!(
        "specie-relayer — Permissionless Bridge-IN relayer daemon (BRIDGE-IN-RELAYER.md §8)\n\
         \n\
         FLAGS:\n\
           --network=<main|test|regtest>       Target network (default: main)\n\
           --rpc-url=<http://host:port>        specied JSON-RPC URL (repeatable for failover)\n\
           --rpc-cookie=<path>                 Path to specied .cookie auth file\n\
           --rpc-auth=<user:pass>              Basic auth credentials (alternative to --rpc-cookie)\n\
           --journal=<path>                    Path to 2-map atomic JSON journal\n\
           --spool-dir=<dir>                   Watched directory of .json/.jsonl BurnRecord files\n\
           --mock-params-json=<path>           REGTEST/TEST ONLY: register MockChainBackend from param_words JSON\n\
           --prove-fri=<0|1>                   FRI mode: 0=production (default), 1=dev (regtest only)\n\
           --print-mock-vk-commit              REGTEST/TEST ONLY: print mock translator VK commit (96 hex) and exit\n\
           --retention-secs=<u64>              Operational spent-burn retention in secs (default: 86400)\n\
           --retention-blocks=<u64>            Min blocks before unanchored spent-burn GC (default: 144)\n\
           --poll-interval-ms=<u64>            Poll cadence in ms (default: 2000)\n\
           --batch-window-secs=<u64>           Max wait for partial batch flush (default: 120)\n\
           --rebroadcast-interval-secs=<u64>   Cached batch rebroadcast interval (default: 60)\n\
           --min-batch-fee=<u64>               Min Σ release_fee for timed/partial flush (default: 100 on main/test, 0 on regtest)\n\
           --immediate                         Flush as soon as >= 1 eligible burn is available\n\
           --once                              Run a single reconciliation tick and exit\n"
    );
}

fn run() -> Result<(), String> {
    let cli = parse_args()?;

    if cli.prove_fri != 0 && cli.config.network != Network::Regtest {
        return Err(format!(
            "--prove-fri={} (dev FRI) is REGTEST-ONLY (network={})",
            cli.prove_fri,
            cli.config.network.as_rpc_str()
        ));
    }
    specie_fold::config::set_fri_mode(cli.prove_fri).map_err(|existing| {
        format!(
            "--prove-fri={} conflicts with already-frozen FRI mode {}",
            cli.prove_fri, existing
        )
    })?;

    if cli.print_mock_vk_commit {
        if cli.config.network == Network::Main {
            return Err("--print-mock-vk-commit is REFUSED on mainnet".to_string());
        }
        println!("{}", word_to_hex(&mock_translator_vk_commit()));
        return Ok(());
    }

    let mut endpoints = Vec::with_capacity(cli.rpc_urls.len());
    for url in &cli.rpc_urls {
        endpoints.push(RpcEndpoint::from_url(
            url,
            cli.rpc_cookie.clone(),
            cli.rpc_userpass.clone(),
        )?);
    }
    let rpc = HttpNodeRpc::new(endpoints, Duration::from_secs(60))?;
    let journal = RelayerJournal::load_or_create(&cli.journal_path)?;
    let poll_ms = cli.config.poll_interval_ms;
    let network = cli.config.network;

    let mut engine = RelayerEngine::new(cli.config, rpc, journal);

    if let Some(ref mock_path) = cli.mock_params_json {
        if network == Network::Main {
            return Err("--mock-params-json is REFUSED on mainnet (MockChainBackend is regtest/test only)".to_string());
        }
        let raw = std::fs::read_to_string(mock_path)
            .map_err(|e| format!("read {}: {e}", mock_path.display()))?;
        let parsed: MockParamsConfig = serde_json::from_str(&raw)
            .map_err(|e| format!("parse {}: {e}", mock_path.display()))?;
        let mut pw: [Word12; 5] = [[specie_prover::poseidon2::F::new(0); 12]; 5];
        for i in 0..5 {
            pw[i] = hex_to_word(&parsed.param_words[i])?;
        }
        let backend = MockChainBackend::new(network, pw)?;
        engine.register_backend(Box::new(backend))?;
    }

    let start_mono = Instant::now();
    let mut is_startup = true;
    loop {
        let now = unix_now();
        let mono_secs = start_mono.elapsed().as_secs();
        if let Some(ref spool) = cli.spool_dir {
            match ingest_spool_dir(spool, engine.journal_mut(), now) {
                Ok(n) if n > 0 => eprintln!("specie-relayer: ingested {n} burn(s) from {}", spool.display()),
                Ok(_) => {}
                Err(e) => eprintln!("specie-relayer: spool ingest error: {e}"),
            }
        }

        for (cid, res) in engine.tick_all_at(now, mono_secs, is_startup) {
            match res {
                Ok(outcome) => {
                    eprintln!("specie-relayer: chain={} outcome={:?}", &cid[..16], outcome);
                }
                Err(e) => {
                    return Err(format!("fatal relayer error on chain {}: {e}", &cid[..16]));
                }
            }
        }
        is_startup = false;

        if cli.once {
            return Ok(());
        }
        std::thread::sleep(Duration::from_millis(poll_ms));
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("specie-relayer: ERROR: {e}");
            ExitCode::FAILURE
        }
    }
}
