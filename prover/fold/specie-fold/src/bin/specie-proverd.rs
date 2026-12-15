//! Out-of-process fold prover; see `specie_fold::server` for the wire protocol.
//!
//! Usage: `specie-proverd <socket_path> <network_id> <fri_mode> <ring_depth>`
//!    or: `specie-proverd --build-info` (prints CPU profile and field packing as JSON)
//!   network_id: 1 = mainnet, 2 = testnet, 3 = regtest. Required; it is the signing domain of every
//!               attested digest, so there is no default.
//!   fri_mode:   0 = production FRI (the pinned VK), 1 = dev FRI
//!   ring_depth: per-network coinbase-ring depth (mainnet 7, regtest 3); a separate axis from
//!               network_id (two networks may share a depth)
//! Bakes the fold circuit once, prints `READY` when the socket is bound, then serves PROVE, RESET,
//! VK and SHUTDOWN requests. The node spawns one per network, outside its own address space.

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--build-info" {
        use p3_field::{Field, PackedValue};
        type Packing = <p3_koala_bear::KoalaBear as Field>::Packing;
        let profile = if Packing::WIDTH == 16 {
            "avx512"
        } else if cfg!(target_feature = "avx512f") {
            "custom"
        } else if cfg!(all(target_arch = "x86_64", target_feature = "avx2")) {
            "avx2"
        } else {
            "baseline"
        };
        println!(
            "{{\"cpu_profile\":\"{}\",\"arch\":\"{}\",\"avx2\":{},\"avx512f\":{},\"packing_width\":{},\"koala_bear_packing\":\"{}\"}}",
            profile, std::env::consts::ARCH, cfg!(target_feature = "avx2"),
            cfg!(target_feature = "avx512f"), Packing::WIDTH,
            std::any::type_name::<Packing>(),
        );
        return;
    }
    if args.len() != 5 {
        eprintln!("usage: {} <socket_path> <network_id> <fri_mode> <ring_depth> | --build-info", args[0]);
        std::process::exit(2);
    }
    let sock_path = &args[1];
    let network_id: u32 = args[2].parse().unwrap_or_else(|_| {
        eprintln!("bad network_id '{}' (1 = mainnet, 2 = testnet, 3 = regtest)", args[2]);
        std::process::exit(2);
    });
    let fri_mode: u32 = args[3].parse().unwrap_or_else(|_| {
        eprintln!("bad fri_mode '{}' (0 or 1)", args[3]);
        std::process::exit(2);
    });
    let ring_depth: u32 = args[4].parse().unwrap_or_else(|_| {
        eprintln!("bad ring_depth '{}'", args[4]);
        std::process::exit(2);
    });

    if let Err(e) = specie_fold::server::run(sock_path, network_id, fri_mode, ring_depth) {
        eprintln!("specie-proverd: I/O error: {e}");
        std::process::exit(1);
    }
}
