// Copyright (c) 2009-present The Bitcoin Core developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Specie daemon init. The phase functions, signal handling and -daemon fork mirror Bitcoin's
// init.cpp and bitcoind.cpp, with function names kept so the code can be compared with upstream.
// Only AppInitMain's body is Specie-specific: it assembles the NodeContext, PeerStack and RPC
// server, with no coins engine, wallet or indexes. See node/init.hpp.
// It installs the fold release verifier on a value-bearing or proving node and sets the
// release-mempool fee floor (-minreleasebatchfee).
// See rule:aggproof.

#include <bitcoin-build-config.h> // IWYU pragma: keep — CLIENT_VERSION_* (the single version source)

#include <node/init.hpp>

#include <node/node_context.hpp>
#include <anchor/bitcoin_spv.h>
#include <anchor/spv_chain.h>
#include <consensus/fold/aggregate_verifier.hpp>   // spec: rule:aggproof
#include <consensus/fold/release_verifier.hpp>
#include <consensus/fold/fold_vk.hpp>
#include <consensus/fold/prover_client.hpp>
#include <node/node_fold_client.hpp>
#include <node/peer_stack.hpp>
#include <mempool/mempool.hpp>
#include <rpc/rpc_server_init.hpp>
#include <rpc/rpc_blockchain.h>
#include <chainstate/chainparams.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chain.h>
#include <sync.h>
#include <kernel/cs_main.h>

#include <common/args.h>
#include <chainparamsbase.h>
#include <util/specie_networks.h>
#include <logging.h>
#include <scheduler.h>
#include <util/chaintype.h>
#include <util/exception.h>
#include <util/fs.h>
#include <util/fs_helpers.h>
#include <util/signalinterrupt.h>
#include <util/tokenpipe.h>
#include <tinyformat.h>
#include <consensus/fold/history_receipt_verifier.hpp>
#include <tx/transaction.hpp>

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <memory>
#include <optional>
#include <string>
#include <thread>
#include <vector>

#ifndef _WIN32
#include <csignal>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

namespace specie::node {
namespace {

constexpr int SPECIE_VERSION_MAJOR = CLIENT_VERSION_MAJOR;
constexpr int SPECIE_VERSION_MINOR = CLIENT_VERSION_MINOR;
constexpr int SPECIE_VERSION_PATCH = CLIENT_VERSION_BUILD;

std::string VersionString()
{
    return "specied " + std::to_string(SPECIE_VERSION_MAJOR) + "." +
           std::to_string(SPECIE_VERSION_MINOR) + "." +
           std::to_string(SPECIE_VERSION_PATCH) + " (Specie node)";
}

struct NodeInitState {
    std::unique_ptr<specie::chainstate::ChainParams> chainparams;
    std::unique_ptr<NodeContext> node;
    std::unique_ptr<PeerStack> peer_stack;
    std::unique_ptr<CScheduler> log_scheduler;
    std::thread log_scheduler_thread;
    bool rpc_started{false};
    bool daemonized{false};
};

std::optional<util::SignalInterrupt> g_shutdown;

bool ShutdownRequested() { return g_shutdown && static_cast<bool>(*g_shutdown); }
void WaitForShutdown() { if (g_shutdown) (void)g_shutdown->wait(); }

bool g_init_error = false;

bool InitError(const std::string& msg)
{
    g_init_error = true;
    // Until logging is configured the logger only buffers, and a startup refusal would be lost.
    if (LogInstance().m_print_to_file || LogInstance().m_print_to_console) { LogError("%s", msg); }
    else { std::fprintf(stderr, "specied: %s\n", msg.c_str()); }
    return false;
}

#ifndef _WIN32
void HandleSIGTERM(int) { if (g_shutdown) (void)(*g_shutdown)(); }
void HandleSIGHUP(int) { LogInstance().m_reopen_file = true; }
void registerSignalHandler(int signal_, void (*handler)(int))
{
    struct sigaction sa {};
    sa.sa_handler = handler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(signal_, &sa, nullptr);
}

int fork_daemon(bool nochdir, bool noclose, TokenPipeEnd& endpoint)
{
    std::optional<TokenPipe> umbilical = TokenPipe::Make();
    if (!umbilical) return -1;

    int pid = fork();
    if (pid < 0) return -1;
    if (pid != 0) {
        endpoint = umbilical->TakeReadEnd();
        umbilical->TakeWriteEnd().Close();
        int status = endpoint.TokenRead();
        if (status != 0) { endpoint.Close(); return -1; }
        return pid;
    }
    endpoint = umbilical->TakeWriteEnd();
    umbilical->TakeReadEnd().Close();
    if (setsid() < 0) _exit(1);
    if (!nochdir && chdir("/") != 0) _exit(1);
    if (!noclose) {
        int fd = open("/dev/null", O_RDWR);
        if (fd >= 0) {
            dup2(fd, STDIN_FILENO);
            dup2(fd, STDOUT_FILENO);
            dup2(fd, STDERR_FILENO);
            if (fd > STDERR_FILENO) close(fd);
        }
    }
    return 0;
}
#endif

void SetupNodeArgs(ArgsManager& args)
{
    SetupHelpOptions(args);
    args.AddArg("-version", "Print version and exit", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-datadir=<dir>", "Specify data directory (default: ./specie-data)", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-conf=<file>", "Specify configuration file, relative to datadir (default: specie.conf)", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-daemon", "Run in the background as a daemon and accept commands", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-chain=<chain>", "Use the chain <main|test|regtest>", ArgsManager::ALLOW_ANY, OptionsCategory::CHAINPARAMS);
    args.AddArg("-regtest", "Use the regression test chain", ArgsManager::ALLOW_ANY, OptionsCategory::CHAINPARAMS);
    args.AddArg("-testnet", "Use the test chain", ArgsManager::ALLOW_ANY, OptionsCategory::CHAINPARAMS);
    args.AddArg("-debug=<category>", "Enable a debug logging category (e.g. net; repeatable). Logs to <datadir>/debug.log", ArgsManager::ALLOW_ANY, OptionsCategory::DEBUG_TEST);
    args.AddArg("-logratelimit", strprintf("Apply rate limiting to unconditional logging to mitigate disk-filling attacks (default: %u)", BCLog::DEFAULT_LOGRATELIMIT), ArgsManager::ALLOW_ANY, OptionsCategory::DEBUG_TEST);
    args.AddArg("-rpc", "Start the HTTP JSON-RPC server (cookie auth: <datadir>/.cookie)", ArgsManager::ALLOW_ANY, OptionsCategory::RPC);
    args.AddArg("-rpcport=<port>", "Listen for JSON-RPC connections on <port>", ArgsManager::ALLOW_ANY, OptionsCategory::RPC);
    args.AddArg("-lightserve", "Enable the read-only, NO-AUTH, CORS-enabled /light/ REST surface for browser light clients (blockcount/bestblockhash/blockhash/header/headers/aggregate; membership?commitment= when -servemembership is also set). Opt-in; the admin JSON-RPC at / stays cookie-gated. The listener is loopback-only and NOT configurable (-rpcbind/-rpcallowip are not accepted by specied), so serving browsers publicly means fronting it with a reverse proxy. Expensive endpoints (aggregate/headers) are rate-limited to 8/min per DIRECT peer IP; behind a reverse proxy or CDN all users share one budget (X-Forwarded-For is not trusted), so rate-limit at the proxy instead. (default: off)", ArgsManager::ALLOW_ANY, OptionsCategory::RPC);
    args.AddArg("-listen", "Accept incoming P2P connections", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-port=<port>", "Listen for P2P connections on <port> (default: the chain's port)", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-bind=<addr>", "Bind the P2P listen socket to <addr> (default 127.0.0.1; set 0.0.0.0 to accept public inbound connections, e.g. a real multi-host node)", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-connect=<ip:port>", "Connect ONLY to the specified peer(s) (repeatable). Disables automatic peer discovery (addrman outbound + seeds) — manual-only.", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-addnode=<ip:port>", "Add a peer to connect to, IN ADDITION to automatic peer discovery (repeatable)", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-seednode=<ip:port>", "Bootstrap peer discovery from this seed (connect, fetch its addresses, disconnect), in addition to the chain's fixed seeds (repeatable)", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-discover", "Run automatic addrman-driven outbound peer discovery for an open network (default: on for mainnet/testnet, off for regtest; forced off by -connect). Bootstraps from the chain's fixed seeds + -seednode, then learns peers via ADDR gossip.", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-fixedseeds", "Use the chain's hardcoded fixed-seed addresses to bootstrap discovery (default: on)", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-dnsseed", "Query the chain's DNS seeds to bootstrap discovery (default: off — no Specie DNS seed infrastructure exists yet, so fixed seeds + gossip bootstrap)", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-maxconnections=<n>", "Maximum number of automatic peer connections (default: 64)", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-whitelist=<[permissions@]IP[/mask]>", "Grant NetPermissions to peers connecting from the given address/subnet (repeatable). Permissions (comma-separated before '@'): noban, mempool (answer their BIP35 MEMPOOL request with a pool dump), bloomfilter, forcerelay, relay, download, addr, in, out. Default permissions (bare address) include mempool+noban. e.g. -whitelist=mempool@127.0.0.1. Nothing is whitelisted by default — the MEMPOOL dump is off unless a peer is granted the permission here, matching the fingerprinting-safe default. NOTE: bloomfilter is INERT — BIP37 bloom serving is unsupported on Specie's opaque block bodies (there are no per-tx hashes to filter), so this node never advertises NODE_BLOOM and granting the permission does nothing.", ArgsManager::ALLOW_ANY, OptionsCategory::CONNECTION);
    args.AddArg("-mine=<height>", "Built-in CPU miner (regtest/testnet dev chains): mine real Blake3 blocks until the chain reaches <height>. On testnet difficulty retargets via ASERT.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-aggpulltimeout=<n>", "Seconds a GETAGGTIP may go unanswered before the acquisition slot is freed and the pull rotates (default 60, per the proof-handling spec 5). Lower values are for tests that must outlive the timeout.", ArgsManager::ALLOW_ANY, OptionsCategory::DEBUG_TEST);
    args.AddArg("-aggunsolicitedwindow=<n>", "Seconds over which unsolicited aggproof messages are counted before a peer is discouraged (default 600). Lower values are for tests that must observe the count decay.", ArgsManager::ALLOW_ANY, OptionsCategory::DEBUG_TEST);
    args.AddArg("-coinbaseowner=<n>", "Node id <n> stamped into the built-in miner's coinbase owner (default 1). The owner is <n>|<height>, unique per block (an owner is an XMSS root over one-time leaves and must never repeat). Give each node on a dev chain a distinct <n> to attribute blocks. These synthetic owners have no key, so the rewards are unspendable. Requires -mine.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-coinbaseownerhex=<hex>", "TESTNET/REGTEST FUNDING: mine every coinbase to this FIXED owner — a 48-byte width-24 XMSS-root Word (96 hex), e.g. walletd's getnewaddress `owner_root_hex`. Unlike -coinbaseowner (synthetic, unspendable), the holder of this owner's seed can SPEND the rewards, so it funds a wallet / tx harness. Overrides -coinbaseowner; refused on mainnet. Requires -mine.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-checkblockindex", "Run the block-index invariant sweep after every chain activation/invalidation (debug). O(n) per activation. Default: on for regtest, off for mainnet/testnet. Set explicitly to force on/off on any chain.", ArgsManager::ALLOW_ANY, OptionsCategory::DEBUG_TEST);
    args.AddArg("-checkstatedb", "Run the DEEP O(live) coin-state fsck at startup (deep_audit: re-derives every SMT node hash, the only check that catches a lying device's silent internal-node corruption). Runs automatically when startup recovery repairs coin state ahead of or behind the committed tip; set this to force it when no repair is needed, e.g. after suspected power loss on questionable hardware. On failure the node refuses to serve and prompts a rebuild (delete the derived stores and resync). Default: off.", ArgsManager::ALLOW_ANY, OptionsCategory::DEBUG_TEST);
    args.AddArg("-maxmempool=<n>", strprintf("Keep the transaction memory pool below <n> megabytes (default: %u)", specie::mempool::Mempool::DEFAULT_MAX_MEMPOOL_SIZE_MB), ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-mempoolexpiry=<n>", strprintf("Do not keep transactions in the mempool longer than <n> hours (default: %u)", specie::mempool::Mempool::DEFAULT_MEMPOOL_EXPIRY_HOURS), ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-minreleasebatchfee=<units>", strprintf("Minimum total release fee (in base units) required for admission to the Bridge-IN release mempool (default: %llu on mainnet/testnet, 0 on regtest; set 0 to disable)", (unsigned long long)specie::mempool::DEFAULT_MIN_RELEASE_BATCH_FEE), ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-aggproof", "ENFORCE rule:aggproof at connect: reject blocks above AGG_LAG without a held+valid aggregate (default: ON for mainnet/testnet, off = observe-and-log for regtest). With no aggregate producer this halts the chain at AGG_LAG (the k-deferred halt, not a fork).", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-prove", "Run the aggregate PRODUCER: after connecting a block, produce the aggregate its descendant AGG_LAG blocks later need (off the critical path), so the node can mine THROUGH the -aggproof gate. Requires a fold build; inert otherwise (default: off = validator, no production).", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-servemembership", "Run the membership follower: maintain a durable trailing coin state at max(0, tip - AGG_LAG) so light clients can be served inclusion proofs along with the frontier blockhash. Light clients MUST fetch and verify the aggregate for that blockhash and fold proofs to the aggregate's state-root public input (never to an unauthenticated header stateRoot). Adds a second (small) state DB and a per-connect update. Off by default; independent of -lightserve.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-servehistory", "Run the history accumulator: maintain a durable Poseidon2 MMR over block ids so clients can be served position-derived history receipts (gethistoryproof). Recovery/reorg I/O runs on a dedicated worker thread, off cs_main; works on validators and producers alike. Adds a small state DB. Off by default.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-provefri=<n>", "FRI parameter set the producer proves under: 0 = production (the pinned VK, what a mainnet -prove node must emit), 1 = dev (fast, DIFFERENT VK — vertical-slice testing only). Only meaningful with -prove (default: 0).", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-provemock", "REGTEST ONLY: satisfy the -aggproof gate with a cheap MOCK aggregate (no proving) so functional/regtest tests can mine THROUGH the gate instantly. Installs a mock producer+verifier and implies -prove. Rejected off regtest (the mock is NOT a proof).", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-btcanchorcheckpoint=<hex|none>", "Bitcoin-anchoring: the 80-byte Bitcoin checkpoint block header (160 hex) the node's own SPV header chain is anchored at — the trust ROOT it validates all Bitcoin headers forward from. Mainnet ships a release-authenticated default (a buried retarget-boundary header), so anchoring works out of the box; set this (with -btcanchorcheckpointheight) to OVERRIDE it (on mainnet/testnet the header must still meet real Bitcoin mainnet difficulty), or set it to \"none\" to DISABLE anchoring. Point the specie-anchord sidecar at the SAME checkpoint. When active, the node tracks Bitcoin headers fed via submitbtcheaders and submitanchor DERIVES confirmation depth from that chain instead of trusting the caller's btc_depth.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-btcanchorcheckpointheight=<n>", "Bitcoin-anchoring: the height of a -btcanchorcheckpoint override. MUST be a Bitcoin retarget-boundary height (a multiple of the retarget interval, 2016 on mainnet/testnet). Required when -btcanchorcheckpoint is given as a header.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-btcanchorpowlimit=<hex>", "REGTEST ONLY: 32-byte Bitcoin powLimit for the node's SPV chain (default Bitcoin mainnet). Refused on mainnet and testnet.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-btcanchorretarget=<n>", "REGTEST ONLY: Bitcoin difficulty retarget interval for the node's SPV chain (default 2016). Refused on mainnet and testnet.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-btcanchornoretarget", "REGTEST ONLY: disable Bitcoin difficulty retargeting on the node's SPV chain (default false). Refused on mainnet and testnet.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-verifymock", "REGTEST ONLY: install the mock aggregate VERIFIER only (verify + P2P-relay aggregates, but do not produce them) — the enforcing/relaying validator role for relay tests. Rejected off regtest.", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
    args.AddArg("-getblockchaininfo", "Print getblockchaininfo and exit", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
}

specie::chainstate::ChainType NetworkFor(ChainType chain)
{
    using UCT = specie::chainstate::ChainType;
    if (chain == ChainType::REGTEST) return UCT::REGTEST;
    if (chain == ChainType::TESTNET || chain == ChainType::TESTNET4) return UCT::TESTNET;
    return UCT::MAIN;
}

std::unique_ptr<specie::chainstate::ChainParams> ChainParamsFor(specie::chainstate::ChainType net)
{
    using CP = specie::chainstate::ChainParams;
    using UCT = specie::chainstate::ChainType;
#ifdef SPECIE_FEE_TEST_NODE
    struct FeeTestParams final : specie::chainstate::CRegTestParams {
        FeeTestParams() { consensus.nBaseFeeTargetPayload = 2048; }
    };
    if (net == UCT::REGTEST) return std::make_unique<FeeTestParams>();
#else
    if (net == UCT::REGTEST) return CP::CreateRegTest();
#endif
    if (net == UCT::TESTNET) return CP::CreateTestNet();
    return CP::CreateMainNet();
}

const char* ChainTypeStr(specie::chainstate::ChainType net)
{
    using UCT = specie::chainstate::ChainType;
    if (net == UCT::REGTEST) return "regtest";
    if (net == UCT::TESTNET) return "testnet";
    return "mainnet";
}


bool AppInitBasicSetup(const ArgsManager& )
{
    g_shutdown.emplace();
#ifndef _WIN32
    umask(077);
    registerSignalHandler(SIGTERM, HandleSIGTERM);
    registerSignalHandler(SIGINT, HandleSIGTERM);
    signal(SIGPIPE, SIG_IGN);
    registerSignalHandler(SIGHUP, HandleSIGHUP);
#endif
    return true;
}

bool AppInitParameterInteraction(const ArgsManager& args)
{
#ifdef SPECIE_FEE_TEST_NODE
    if (args.GetChainType() != ChainType::REGTEST || !args.IsArgSet("-datadir") ||
        args.GetBoolArg("-prove", false) || args.GetBoolArg("-aggproof", false) ||
        args.GetBoolArg("-provemock", false) || args.GetBoolArg("-verifymock", false)) {
        return InitError("the node-only fee fixture requires regtest, an explicit test datadir, and proving disabled");
    }
#endif
    // Mainnet has not launched: its genesis is provisional. The launch commit removes this check.
    if (args.GetChainType() == ChainType::MAIN) {
        return InitError("Specie mainnet has not launched yet; use -testnet or -regtest");
    }
    if (args.GetIntArg("-mine", -1) >= 0 && args.GetChainType() == ChainType::MAIN) {
        return InitError("-mine (built-in CPU miner) is for regtest/testnet dev chains, not mainnet");
    }
    if (args.GetChainType() != ChainType::REGTEST &&
        (args.IsArgSet("-btcanchorpowlimit") || args.IsArgSet("-btcanchorretarget") ||
         args.IsArgSet("-btcanchornoretarget"))) {
        return InitError("-btcanchorpowlimit / -btcanchorretarget / -btcanchornoretarget are REGTEST-ONLY: weakening "
                         "Bitcoin PoW validation on a value-bearing network (mainnet or testnet) allows fabricating "
                         "Bitcoin-finality confirmations cheaply. Anchor mainnet and testnet against real Bitcoin "
                         "mainnet with the built-in mainnet parameters.");
    }
    return true;
}

bool AppInitSanityChecks() { return true; }

bool AppInitLockDataDirectory(const fs::path& datadir)
{
    std::error_code ec;
    fs::create_directories(datadir, ec);
    if (util::LockDirectory(datadir, ".lock") != util::LockResult::Success) {
        return InitError("cannot lock data directory " + fs::PathToString(datadir) +
                         " — is another specied already running?");
    }
    return true;
}

bool InitLogging(const fs::path& datadir, bool to_console, const std::vector<std::string>& debug_cats)
{
    LogInstance().m_print_to_file = true;
    LogInstance().m_file_path = datadir / "debug.log";
    LogInstance().m_print_to_console = to_console;
    LogInstance().m_log_timestamps = true;
    for (const auto& c : debug_cats) {
        if (!LogInstance().EnableCategory(c)) {
            std::fprintf(stderr, "specied: unknown -debug category '%s'\n", c.c_str());
        }
    }
    return LogInstance().StartLogging();
}

void Shutdown(NodeInitState& state)
{
    if (state.rpc_started) { LogInfo("stopping RPC server"); specie::rpc::StopNodeRpcServer(); state.rpc_started = false; }
    if (state.node) state.node->StopProducerThread();
    if (state.peer_stack) { LogInfo("stopping P2P stack"); state.peer_stack->Stop(); }
    state.peer_stack.reset();
    state.node.reset();
    LogInfo("clean shutdown");
    LogInstance().SetRateLimiting(nullptr);
    if (state.log_scheduler) state.log_scheduler->stop();
    if (state.log_scheduler_thread.joinable()) state.log_scheduler_thread.join();
    state.log_scheduler.reset();
}

bool AppInitMain(NodeInitState& state, const ArgsManager& args, const fs::path& datadir, specie::chainstate::ChainType net)
{
    if (args.GetBoolArg("-logratelimit", BCLog::DEFAULT_LOGRATELIMIT)) {
        state.log_scheduler = std::make_unique<CScheduler>();
        state.log_scheduler_thread = std::thread([s = state.log_scheduler.get()] { s->serviceQueue(); });
        auto limiter = BCLog::LogRateLimiter::Create(
            [s = state.log_scheduler.get()](auto func, auto window) { s->scheduleEvery(std::move(func), window); },
            BCLog::RATELIMIT_MAX_BYTES,
            BCLog::RATELIMIT_WINDOW);
        LogInstance().SetRateLimiting(std::move(limiter));
    }
    LogInfo("specied %d.%d.%d starting on chain '%s' (datadir %s)",
            SPECIE_VERSION_MAJOR, SPECIE_VERSION_MINOR, SPECIE_VERSION_PATCH,
            ChainTypeStr(net), fs::PathToString(datadir));

    const std::string datadir_str = fs::PathToString(datadir);
    state.chainparams = ChainParamsFor(net);
    state.node = std::make_unique<NodeContext>(*state.chainparams, std::filesystem::path(datadir_str));
    if (args.IsArgSet("-checkblockindex")) state.node->SetCheckBlockIndex(args.GetBoolArg("-checkblockindex", false));
    if (args.GetBoolArg("-checkstatedb", false)) state.node->SetCheckStateDb(true);
    if (auto mb = args.GetIntArg("-maxmempool")) {
        constexpr int MAX_32BIT_MEMPOOL_MB{500};
        constexpr bool is_32bit{sizeof(void*) == 4};
        if (is_32bit && *mb > MAX_32BIT_MEMPOOL_MB)
            return InitError(strprintf("-maxmempool is set to %i but can't be over %i MB on 32-bit systems", *mb, MAX_32BIT_MEMPOOL_MB));
        state.node->SetMempoolMaxBytes(static_cast<size_t>(*mb * 1'000'000));
    }
    {
        std::chrono::seconds expiry = specie::mempool::Mempool::DEFAULT_EXPIRY;
        if (auto hours = args.GetIntArg("-mempoolexpiry")) expiry = std::chrono::hours{*hours};
        state.node->SetMempoolExpiry(expiry);
    }
    // spec: rule:aggproof
    const bool value_bearing = (state.chainparams->GetChainType() != specie::chainstate::ChainType::REGTEST);
    if (auto min_rel_fee = args.GetIntArg("-minreleasebatchfee")) {
        if (*min_rel_fee < 0)
            return InitError(strprintf("-minreleasebatchfee must be >= 0 (got %lld)", (long long)*min_rel_fee));
        state.node->SetMinReleaseBatchFee(static_cast<uint64_t>(*min_rel_fee));
    } else {
        state.node->SetMinReleaseBatchFee(value_bearing ? specie::mempool::DEFAULT_MIN_RELEASE_BATCH_FEE : 0);
    }
    const bool aggproof_enforce = args.GetBoolArg("-aggproof", value_bearing);
    if (value_bearing && !aggproof_enforce) {
        return InitError("-aggproof=0 is REGTEST-ONLY: disabling Rule-aggproof enforcement on a value-bearing "
                         "network makes this node follow aggregate-less branches the rest of the network "
                         "withholds (a self-inflicted partition that feeds a wrong chain view to wallets and "
                         "explorers). Under a prover outage the safe behavior is to halt uniformly with the "
                         "network, not to diverge locally. Use regtest for enforcement-off testing.");
    }
    state.node->SetAggproofEnforce(aggproof_enforce);
    const bool prove = args.GetBoolArg("-prove", false);
    const uint32_t prove_fri = static_cast<uint32_t>(args.GetIntArg("-provefri", 0));
    if (prove_fri != 0 && value_bearing)
        return InitError(strprintf("-provefri=%u (dev FRI) is REGTEST-ONLY: it bakes a different circuit and "
                                   "VK, so every aggregate this node produced would be rejected by peers (and "
                                   "relaying them would get this node banned). Use -provefri=0 (production "
                                   "FRI) on %s.", prove_fri, state.chainparams->GetChainTypeString()));
    state.node->SetProve(prove);
    state.node->SetProveFriMode(prove_fri);

    {
        const bool arg_set = args.IsArgSet("-btcanchorcheckpoint");
        const std::string arg_cp = arg_set ? args.GetArg("-btcanchorcheckpoint", "") : "";
        std::string cp_hex;
        int64_t cp_height = 0;
        bool from_args = false;
        if (arg_set && arg_cp == "none") {
        } else if (arg_set) {
            if (arg_cp.empty())
                return InitError("-btcanchorcheckpoint is empty: provide an 80-byte header (160 hex), or set it to \"none\" to disable anchoring. An empty value is rejected so anchoring is never silently off.");
            if (!args.IsArgSet("-btcanchorcheckpointheight"))
                return InitError("-btcanchorcheckpoint requires -btcanchorcheckpointheight (its Bitcoin height, a retarget boundary)");
            cp_hex = arg_cp;
            cp_height = args.GetIntArg("-btcanchorcheckpointheight", 0);
            from_args = true;
        } else {
            cp_hex = state.chainparams->BtcAnchorCheckpointHex();
            cp_height = state.chainparams->BtcAnchorCheckpointHeight();
        }
        if (!cp_hex.empty()) {
            const std::vector<uint8_t> cpb = ParseHex(cp_hex);
            const auto cp = specie::spv::BtcHeaderFromBytes(std::span<const uint8_t>(cpb.data(), cpb.size()));
            if (!cp) return InitError("-btcanchorcheckpoint must be exactly 80 bytes (160 hex)");
            if (value_bearing && from_args) {
                if (cp_height <= 0)
                    return InitError("-btcanchorcheckpointheight must be > 0 on a value-bearing network");
                if (specie::spv::GetBlockProof(cp->bits) < specie::spv::MinBitcoinMainnetCheckpointWork())
                    return InitError("-btcanchorcheckpoint header difficulty is below real Bitcoin mainnet difficulty "
                                     "(requires >= 2^64 work per block on mainnet/testnet)");
            }
            specie::spv::SpvChainParams params;
            if (args.IsArgSet("-btcanchorpowlimit")) {
                const std::vector<uint8_t> pb = ParseHex(args.GetArg("-btcanchorpowlimit", ""));
                if (pb.size() != 32) return InitError("-btcanchorpowlimit must be exactly 32 bytes");
                std::memcpy(params.pow_limit.begin(), pb.data(), 32);
            }
            if (args.IsArgSet("-btcanchorretarget")) params.retarget_interval = args.GetIntArg("-btcanchorretarget", 2016);
            params.no_retargeting = args.GetBoolArg("-btcanchornoretarget", false);
            try {
                state.node->ConfigureBtcAnchorChain(*cp, cp_height, params);
            } catch (const std::exception& e) {
                return InitError(std::string("-btcanchorcheckpoint: ") + e.what());
            }
            LogInfo("Bitcoin-anchoring: tracking own SPV chain from checkpoint height %lld (%s) — submitanchor "
                    "derives confirmation depth (feed headers via submitbtcheaders)\n",
                    (long long)cp_height, from_args ? "operator-configured" : "release default");
        }
    }
    state.node->SetServeMembership(args.GetBoolArg("-servemembership", false));
    state.node->SetServeHistory(args.GetBoolArg("-servehistory", false));
#ifdef SPECIE_HAVE_FOLD
    const bool mock_agg = args.GetBoolArg("-provemock", false) || args.GetBoolArg("-verifymock", false);
    const bool want_verify = (value_bearing || args.GetBoolArg("-aggproof", false)) && !mock_agg;
    const bool want_release_verify = prove || want_verify || mock_agg;
    if (want_release_verify) {
        std::string fri_err;
        if (!specie::consensus::fold::SelectAndAssertReleaseFriMode(prove_fri, fri_err))
            return InitError(strprintf("fold FRI mode: %s. Refusing to start.", fri_err));
        LogInfo("fold FRI: mode %u selected + asserted via the fold ABI (deterministic, not env)", prove_fri);
        if ((want_verify || prove) && prove_fri == 0) {
            std::string pin_err;
            if (!specie::consensus::fold::CheckReleaseProfilePin(pin_err))
                return InitError(strprintf("release verifier profile pin FAILED: %s. Refusing to start.", pin_err));
            LogInfo("release verifier profile pin: common-data sha256 (%s) and D_release verified",
                    std::string(specie::consensus::fold::RELEASE_COMMON_SHA256).substr(0, 16));
        }
    }
    if ((want_verify || prove) && !specie::consensus::fold::CheckFoldVkDigest())
        return InitError("fold VK self-check FAILED: an embedded verification key does not match its pinned "
                         "digest (fold_vk.gen.h has drifted from conformance/). This build would reject every "
                         "valid aggregate. Regenerate the VK header and rebuild.");
    std::shared_ptr<specie::consensus::fold::ProverClient> daemon_client;
    if (prove && !args.GetBoolArg("-provemock", false)) {
        // spec: rule:aggproof
        {
            auto is_off = [](const char* v) {
                if (!v) return false;
                std::string s(v);
                for (char& c : s) if (c >= 'A' && c <= 'Z') c = char(c + 32);
                return s == "0" || s == "false" || s == "off" || s == "no";
            };
            if (is_off(std::getenv("SPECIE_FOLD_SAMPLE_CACHE"))) {
                LogInfo("rule:aggproof: fold startup cache DISABLED (SPECIE_FOLD_SAMPLE_CACHE opt-out)");
            } else {
                ::setenv("SPECIE_FOLD_SAMPLE_CACHE", "1", 1);
                if (!std::getenv("SPECIE_FOLD_CACHE_DIR")) {
                    const std::string cache_dir = fs::PathToString(args.GetDataDirNet() / "foldcache");
                    ::setenv("SPECIE_FOLD_CACHE_DIR", cache_dir.c_str(), 0);
                    LogInfo("rule:aggproof: fold startup cache ON by default — SPECIE_FOLD_CACHE_DIR=%s", cache_dir);
                }
            }
        }
        daemon_client = specie::consensus::fold::MakeProverDaemonClient(state.node->SigningNetworkId(), prove_fri, state.node->RingDepth());
        if (!daemon_client->ok()) {
            if (std::getenv("SPECIE_PROVERD_SOCKET"))
                return InitError("-prove: specie-proverd is not reachable at SPECIE_PROVERD_SOCKET. A standalone "
                                 "daemon must already be running and listening there; the node will NOT spawn a "
                                 "private one in connect-mode (that would leave two unowned daemons). Start the "
                                 "daemon, or unset SPECIE_PROVERD_SOCKET to spawn one.");
            return InitError("-prove: could not start specie-proverd (the aggregate prover daemon) — see the "
                             "ProverClient line above for the specific cause");
        }
        if (prove_fri == 0) {
            std::string got, want;
            if (!daemon_client->PreflightVkDigest(got, want))
                return InitError(strprintf(
                    "-prove (production FRI): specie-proverd baked vk_digest %s, but this node pins %s for "
                    "ring_depth %u. A daemon built at a different circuit emits aggregates the chain will "
                    "reject. Rebuild specie-proverd at the pinned VK (or use -provefri=1 for dev-FRI "
                    "vertical-slice testing only).",
                    got.empty() ? "<unavailable>" : got, want.empty() ? "<no pinned VK>" : want,
                    state.node->RingDepth()));
        }
        {
            uint32_t got = 0, want = 0;
            if (!daemon_client->PreflightProtoVersion(got, want))
                return InitError(strprintf(
                    "-prove: specie-proverd speaks FOLD protocol version %u, but this node needs %u "
                    "(the P2.b node-fed bundle fold, OP_PROVE_BUNDLE). A pre-P2.b daemon answers the version "
                    "handshake with an error. Rebuild specie-proverd at the P2.b protocol.",
                    got, want));
        }
        if (!daemon_client->owns_daemon())
            return InitError("-prove with SPECIE_PROVERD_SOCKET (connect-mode) is not supported: the node spawns "
                             "and owns its own specie-proverd. Unset SPECIE_PROVERD_SOCKET to spawn a private one.");
        state.node->SetOwnedAggregateVerifier(specie::consensus::fold::MakeVerifierClient(daemon_client));
        LogInfo("rule:aggproof: aggregate verifier installed via specie-proverd (fri=%u, ring depth %u); producer "
                "built after startup", prove_fri, state.node->RingDepth());
    } else if (want_verify) {
        state.node->SetOwnedAggregateVerifier(
            specie::consensus::fold::MakeFoldVerifier(state.node->RingDepth()));
        LogInfo("rule:aggproof: real fold verifier installed (ring depth %u)", state.node->RingDepth());
    }
    if (want_release_verify) {
        state.node->SetOwnedReleaseVerifier(specie::consensus::fold::MakeFoldReleaseVerifier());
        LogInfo("hand-off B: tip release accept screen installed (fri=%u)", prove_fri);
    }
    if (!args.GetBoolArg("-provemock", false) && !args.GetBoolArg("-verifymock", false)) {
        state.node->SetOwnedHistoryReceiptVerifier(specie::consensus::fold::MakeFoldHistoryReceiptVerifier());
    }
#else
    // spec: rule:aggproof
    if (value_bearing
        && !args.GetBoolArg("-provemock", false) && !args.GetBoolArg("-verifymock", false))
        return InitError("this build links no fold verifier (SPECIE_HAVE_FOLD is off) on a value-bearing "
                         "network — it can verify neither aggregates (rule:aggproof) nor bridge releases "
                         "(hand-off B). -aggproof=0 does NOT rescue it: that disables the coverage gate but not "
                         "the release accept screen, which still requires a verifier, so the first release block "
                         "past AGG_LAG would halt the node into a boot-loop. Use the fold build (specied), or run "
                         "on regtest.");
#endif
    if (args.GetBoolArg("-provemock", false)) {
        if (!state.node->EnableMockVerifier())
            return InitError("-provemock is regtest-only (a value-bearing node must run the real verifier)");
        state.node->SetProve(true);
        LogInfo("-provemock: mock aggregate verifier installed (regtest testing; NOT a proof); producer after startup");
    }
    if (args.GetBoolArg("-verifymock", false)) {
        if (!state.node->EnableMockVerifier())
            return InitError("-verifymock is regtest-only");
        LogInfo("-verifymock: mock aggregate verifier installed (regtest testing; verify + relay, no produce)");
    }
    state.node->SetShutdownRequest([] { if (g_shutdown) (void)(*g_shutdown)(); });
    state.node->SetShutdownCheck([] { return ShutdownRequested(); });
    if (!state.node->Startup()) return InitError("node startup failed (datadir=" + datadir_str + ")");
    LogInfo("node started; chain height = %d", state.node->Height());
    {
        LOCK(::cs_main);
        if (const auto* tip = state.node->Chainstate().GetTip()) {
            LogInfo("tip %s @ height %d; stateRoot %s",
                    tip->GetBlockHash().ToString().substr(0, 16), tip->nHeight,
                    tip->stateRoot.ToString().substr(0, 16));
        }
    }

#ifdef SPECIE_HAVE_FOLD
    if (prove && !args.GetBoolArg("-provemock", false)) {
        state.node->BuildProducerEnv();
        state.node->SetFoldClient(std::make_unique<specie::node::NodeFoldClient>(daemon_client));
        LogInfo("rule:aggproof: aggregate producer built (fri=%u, ring depth %u)", prove_fri,
                state.node->RingDepth());
    }
#endif
    if (args.GetBoolArg("-provemock", false)) {
        if (!state.node->EnableMockProducer())
            return InitError("-provemock: mock producer install failed (regtest-only)");
        LogInfo("-provemock: mock aggregate producer built (regtest testing; NOT a proof)");
    }
    state.node->KickProducerToTip();

    const std::vector<std::string> add_nodes = args.GetArgs("-addnode");
    const std::vector<std::string> connect_nodes = args.GetArgs("-connect");
    const bool want_listen = args.GetBoolArg("-listen", false);
    const bool want_rpc = args.GetBoolArg("-rpc", false) || args.GetIntArg("-rpcport", 0) != 0;

    std::vector<std::string> seed_nodes;
    if (args.GetBoolArg("-fixedseeds", true)) {
        for (const auto& s : state.chainparams->FixedSeeds()) seed_nodes.push_back(s);
    }
    for (const auto& s : args.GetArgs("-seednode")) seed_nodes.push_back(s);
    const bool discover = args.GetBoolArg("-discover", true) && connect_nodes.empty() && !seed_nodes.empty();

    if (want_listen || !add_nodes.empty() || !connect_nodes.empty() || discover || want_rpc) {
        state.peer_stack = std::make_unique<PeerStack>(*state.node);
        PeerStack::StartOptions popts{};
        if (want_listen) {
            const int64_t raw_port = args.GetIntArg("-port", 0);
            if (raw_port != 0 && (raw_port < 1 || raw_port > 65535))
                return InitError("-port must be in [1, 65535] (got " + std::to_string(raw_port) + ")");
            popts.listen_port = raw_port ? static_cast<uint16_t>(raw_port) : state.chainparams->GetDefaultPort();
            popts.bind_address = args.GetArg("-bind", "127.0.0.1");
        }
        popts.add_nodes = add_nodes;
        popts.connect_nodes = connect_nodes;
        popts.seed_nodes = seed_nodes;
        popts.discover = discover;
        popts.max_connections = static_cast<int>(args.GetIntArg("-maxconnections", 0));
        if (!state.peer_stack->Start(popts)) return InitError("P2P stack failed to start (listen port in use?)");
        if (popts.listen_port) LogInfo("P2P listening on port %d", static_cast<int>(*popts.listen_port));
        if (discover) LogInfo("P2P peer discovery ON: bootstrapping from %d seed(s)", static_cast<int>(seed_nodes.size()));
        if (!connect_nodes.empty()) LogInfo("P2P -connect: manual-only to %d peer(s) (discovery off)", static_cast<int>(connect_nodes.size()));
        if (!add_nodes.empty()) LogInfo("P2P -addnode: %d peer(s)", static_cast<int>(add_nodes.size()));
        if (!want_listen && !discover && add_nodes.empty() && connect_nodes.empty()) LogInfo("P2P stack idle (RPC net context; not listening)");
    }

    if (want_rpc) {
        specie::rpc::RpcServerOptions opts;
        opts.datadir = datadir_str;
        opts.chaintype = ChainTypeStr(net);
{
            const int64_t raw_rpcport = args.GetIntArg("-rpcport", 0);
            if (raw_rpcport != 0 && (raw_rpcport < 1 || raw_rpcport > 65535))
                return InitError("-rpcport must be in [1, 65535] (got " + std::to_string(raw_rpcport) + ")");
            opts.port = static_cast<int>(raw_rpcport);
        }
        if (!specie::rpc::StartNodeRpcServer(*state.node, opts, state.peer_stack.get()))
            return InitError("HTTP RPC server failed to start");
        state.rpc_started = true;
        LogInfo("HTTP JSON-RPC server listening (cookie auth: %s/.cookie)", datadir_str);
    }

    const int mine_to = static_cast<int>(args.GetIntArg("-mine", -1));
    if (mine_to >= 0) {
        const std::string owner_hex = args.GetArg("-coinbaseownerhex", "");
        if (!owner_hex.empty()) {
            if (args.GetChainType() == ChainType::MAIN) {
                return InitError("-coinbaseownerhex is a dev/test funding option and is refused on mainnet");
            }
            const std::vector<uint8_t> ob = ParseHex(owner_hex);
            if (ob.size() != 48) {
                return InitError("-coinbaseownerhex must be exactly 96 hex chars (a 48-byte width-24 owner Word)");
            }
            specie::tx::Word owner{};
            std::copy(ob.begin(), ob.end(), owner.begin());
            if (!specie::tx::IsCanonicalWord(owner)) {
                return InitError("-coinbaseownerhex is not a canonical Word (each 4-byte LE limb must be < FIELD_MODULUS)");
            }
            state.node->SetMiningOwnerFixed(owner);
            LogInfo("mining coinbase to FIXED spendable owner (testnet funding): %s", owner_hex.c_str());
        } else {
        const int64_t owner_id = args.GetIntArg("-coinbaseowner", 1);
        if (owner_id <= 0 || static_cast<uint64_t>(owner_id) >= specie::tx::FIELD_MODULUS) {
            return InitError(strprintf("-coinbaseowner must be in [1, %u) (KoalaBear limb must be canonical)",
                                       specie::tx::FIELD_MODULUS));
        }
        specie::tx::Word owner{};
        const uint32_t n = static_cast<uint32_t>(owner_id);
        owner[0] = static_cast<uint8_t>(n & 0xff);
        owner[1] = static_cast<uint8_t>((n >> 8) & 0xff);
        owner[2] = static_cast<uint8_t>((n >> 16) & 0xff);
        owner[3] = static_cast<uint8_t>((n >> 24) & 0xff);
        if (!specie::tx::IsCanonicalWord(owner)) {
            return InitError(strprintf("-coinbaseowner=%d does not form a canonical Word", (int)owner_id));
        }
        state.node->SetMiningOwner(owner);
        LogInfo("mining coinbase owner id = %d", (int)owner_id);
        }
        LogInfo("mining (Blake3) to height %d ...", mine_to);
        if (!state.node->MineTo(mine_to)) LogWarning("mining did not reach target");
        LogInfo("chain height now %d", state.node->Height());
    }

    if (!want_rpc && !state.peer_stack) {
        LogInfo("no services requested (-rpc / -listen / -addnode); nothing to serve");
        return false;
    }
    return true;
}

}

// Runs the Specie node: parse arguments, init, serve, shut down; returns the exit code.
int NodeMain(int argc, char** argv)
{
    ArgsManager& args = gArgs;
    SetupNodeArgs(args);

    std::string error;
    if (!args.ParseParameters(argc, argv, error)) {
        std::fprintf(stderr, "specied: error parsing command line: %s\n", error.c_str());
        return 1;
    }
    if (HelpRequested(args)) { std::printf("%s\n\n%s\n", VersionString().c_str(), args.GetHelpMessage().c_str()); return 0; }
    if (args.GetBoolArg("-version", false)) { std::printf("%s\n", VersionString().c_str()); return 0; }

    const bool datadir_explicit = args.IsArgSet("-datadir");
    args.SoftSetArg("-datadir", "./specie-data");
    if (datadir_explicit && !CheckDataDirOption(args)) {
        std::fprintf(stderr, "specied: specified data directory \"%s\" does not exist\n",
                     args.GetArg("-datadir", "").c_str());
        return 1;
    }
    {
        std::error_code ec;
        fs::create_directories(fs::absolute(args.GetPathArg("-datadir")), ec);
    }
    const bool conf_explicit = args.IsArgSet("-conf");
    if (!conf_explicit) args.SoftSetArg("-conf", "specie.conf");
    if (!args.ReadConfigFiles(error, false)) {
        if (conf_explicit || fs::exists(args.GetConfigFilePath())) {
            std::fprintf(stderr, "specied: error reading configuration file: %s\n", error.c_str());
            return 1;
        }
    }

    const ChainType chain = args.GetChainType();
    if (!specie::IsSpecieNetwork(chain)) {
        tfm::format(std::cerr, "Error: %s\n", specie::kUnsupportedNetworkError);
        return EXIT_FAILURE;
    }
    const specie::chainstate::ChainType net = NetworkFor(chain);
    SelectBaseParams(chain);

    if (args.GetBoolArg("-getblockchaininfo", false)) {
        std::printf("%s\n", specie::RpcGetBlockchainInfo(*ChainParamsFor(net)).c_str());
        return 0;
    }

    const fs::path datadir = fs::absolute(args.GetDataDirNet());
    { std::error_code ec; fs::create_directories(datadir, ec); }

    if (!AppInitBasicSetup(args)) return 1;
    if (!AppInitParameterInteraction(args)) return 1;

    NodeInitState state;
#ifndef _WIN32
    TokenPipeEnd daemon_ep;
    if (args.GetBoolArg("-daemon", false)) {
        std::printf("specied starting; running in the background\n");
        const int r = fork_daemon(1, 0, daemon_ep);
        if (r > 0) return 0;
        if (r < 0) return InitError("fork_daemon() failed") ? 1 : 1;
        state.daemonized = true;
        daemon_ep.TokenWrite(0);
        daemon_ep.Close();
    }
#else
    if (args.GetBoolArg("-daemon", false)) { std::fprintf(stderr, "specied: -daemon is not supported on this OS\n"); return 1; }
#endif

    if (!InitLogging(datadir, !state.daemonized, args.GetArgs("-debug"))) {
        return InitError("failed to start logging to " + fs::PathToString(datadir) + "/debug.log") ? 1 : 1;
    }

    if (!AppInitSanityChecks()) { Shutdown(state); return 1; }
    if (!AppInitLockDataDirectory(datadir)) { Shutdown(state); return 1; }

    bool ok = false;
    bool caught = false;
    try {
        ok = AppInitMain(state, args, datadir, net);
        if (ok) {
            LogInfo("node running; SIGINT (Ctrl-C) or SIGTERM to stop");
            WaitForShutdown();
            LogInfo("shutdown signal received");
        }
    } catch (const std::exception& e) {
        PrintExceptionContinue(&e, "NodeMain()");
        caught = true;
    } catch (...) {
        PrintExceptionContinue(nullptr, "NodeMain()");
        caught = true;
    }
    Shutdown(state);
    return (caught || g_init_error) ? 1 : 0;
}

}
