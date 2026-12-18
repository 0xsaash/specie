// Copyright (c) 2024-present The Bitcoin Core developers
// Distributed under the MIT software license, see the accompanying
// file COPYING or https://www.opensource.org/licenses/mit-license.php.

#include <chain.h>
#include <chainparams.h>
#include <chainstate/aggregate_relay.h>
#include <chainstate/block.hpp>
#include <chainstate/release_batch_relay.h>
#include <consensus/consensus_constants.h>
#include <consensus/fold/aggregate_verifier.hpp>
#include <consensus/params.h>
#include <crypto/sha256.h>
#include <interfaces/mining.h>
#include <net_processing.h>
#include <pow.h>
#include <primitives/block.h>
#include <protocol.h>
#include <sync.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/specie_net_testing_setup.h>
#include <tx/release_batch.hpp>
#include <util/check.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <memory>
#include <vector>

BOOST_FIXTURE_TEST_SUITE(peerman_tests, RegTestingSetup)

static constexpr int64_t NODE_NETWORK_LIMITED_ALLOW_CONN_BLOCKS = 144;

static void mineBlock(node::NodeContext& node, std::chrono::seconds block_time)
{
    auto curr_time = GetTime<std::chrono::seconds>();
    SetMockTime(block_time);
    auto mining{interfaces::MakeMining(node)};
    auto block_template{mining->createNewBlock({}, false)};
    BOOST_REQUIRE(block_template);
    CBlock block{block_template->getBlock()};
    while (!CheckProofOfWork(block.GetHash(), block.nBits, node.chainman->GetConsensus())) ++block.nNonce;
    block.fChecked = true;
    SetMockTime(curr_time);
    Assert(node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(block), true, true, nullptr));
    node.validation_signals->SyncWithValidationInterfaceQueue();
}

BOOST_AUTO_TEST_CASE(connections_desirable_service_flags)
{
    std::unique_ptr<PeerManager> peerman = PeerManager::make(*m_node.connman, *m_node.addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, {});
    auto consensus = m_node.chainman->GetParams().GetConsensus();

    BOOST_CHECK(peerman->GetDesirableServiceFlags(ServiceFlags(NODE_NETWORK)) == ServiceFlags(NODE_NETWORK));
    BOOST_CHECK(peerman->GetDesirableServiceFlags(ServiceFlags(NODE_NETWORK | NODE_WITNESS)) == ServiceFlags(NODE_NETWORK));

    ServiceFlags peer_flags{NODE_NETWORK_LIMITED};
    BOOST_CHECK(peerman->GetDesirableServiceFlags(peer_flags) == ServiceFlags(NODE_NETWORK));

    auto tip = WITH_LOCK(::cs_main, return m_node.chainman->ActiveChain().Tip());
    uint64_t tip_block_time = tip->GetBlockTime();
    int tip_block_height = tip->nHeight;
    peerman->SetBestBlock(tip_block_height, std::chrono::seconds{tip_block_time});

    SetMockTime(std::chrono::seconds{tip_block_time + 1});
    BOOST_CHECK(peerman->GetDesirableServiceFlags(peer_flags) == ServiceFlags(NODE_NETWORK_LIMITED));

    SetMockTime(GetTime<std::chrono::seconds>() + std::chrono::seconds{consensus.nPowTargetSpacing * (NODE_NETWORK_LIMITED_ALLOW_CONN_BLOCKS - 1)});
    BOOST_CHECK(peerman->GetDesirableServiceFlags(peer_flags) == ServiceFlags(NODE_NETWORK_LIMITED));

    SetMockTime(GetTime<std::chrono::seconds>() + std::chrono::seconds{consensus.nPowTargetSpacing * 2});
    BOOST_CHECK(peerman->GetDesirableServiceFlags(peer_flags) == ServiceFlags(NODE_NETWORK));

    m_node.validation_signals->RegisterValidationInterface(peerman.get());

    mineBlock(m_node, std::chrono::seconds{tip_block_time + 1});
    BOOST_CHECK(peerman->GetDesirableServiceFlags(peer_flags) == ServiceFlags(NODE_NETWORK));

    mineBlock(m_node, GetTime<std::chrono::seconds>());
    BOOST_CHECK(peerman->GetDesirableServiceFlags(peer_flags) == ServiceFlags(NODE_NETWORK_LIMITED));

    SetMockTime(GetTime<std::chrono::seconds>() + std::chrono::seconds{consensus.nPowTargetSpacing * NODE_NETWORK_LIMITED_ALLOW_CONN_BLOCKS + 1});
    BOOST_CHECK(peerman->GetDesirableServiceFlags(peer_flags) == ServiceFlags(NODE_NETWORK));
}

BOOST_AUTO_TEST_CASE(relbatch_handler_oversized_unsolicited_phase_a_refund)
{
    struct StubReleaseRelay final : specie::chainstate::IReleaseBatchRelay {
        bool submit_return{false};
        int submit_calls{0};
        std::vector<uint256> submitted_ids;

        bool ReleaseRelayEnabled() const override { return true; }
        bool ShouldSkipReleaseBatch(const uint256&) const override { return false; }
        bool ReadReleaseBatch(const uint256&, std::vector<uint8_t>&) const override { return false; }
        bool SubmitRelayedReleaseBatch(int64_t, std::span<const uint8_t> raw) override
        {
            ++submit_calls;
            uint256 id;
            CSHA256().Write(raw.data(), raw.size()).Finalize(id.begin());
            submitted_ids.push_back(id);
            return submit_return;
        }
    };

    StubReleaseRelay stub;
    auto connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *m_node.addrman, *m_node.netgroupman, Params());
    PeerManager::Options opts{};
    opts.release_batch_relay = &stub;
    auto peerman = PeerManager::make(*connman, *m_node.addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);

    CConnman::Options copts;
    copts.m_msgproc = peerman.get();
    copts.m_local_services = ServiceFlags(NODE_NETWORK | NODE_RELEASE_RELAY);
    copts.nSendBufferMaxSize = 16 * 1024 * 1024;
    copts.nReceiveFloodSize = 16 * 1024 * 1024;
    connman->Init(copts);

    NodeId next_id{0};
    auto add_peer = [&](ServiceFlags svcs) -> CNode& {
        const NodeId id = next_id++;
        CAddress addr{LookupNumeric("127.0.0.1", static_cast<uint16_t>(10000 + id)), NODE_NONE};
        CNode* n = new CNode(
            id, nullptr, addr, id, 0,
            CAddress{}, "", ConnectionType::INBOUND, false, 0);
        connman->AddTestNode(*n);
        LOCK(NetEventsInterface::g_msgproc_mutex);
        connman->Handshake(*n, true, svcs,
                           ServiceFlags(NODE_NETWORK | NODE_RELEASE_RELAY), PROTOCOL_VERSION, true);
        connman->FlushSendBuffer(*n);
        return *n;
    };

    auto push_raw_relbatch = [&](CNode& n, std::vector<uint8_t> raw) {
        CSerializedNetMsg msg;
        msg.m_type = NetMsgType::RELBATCH;
        msg.data = std::move(raw);
        BOOST_REQUIRE(connman->ReceiveMsgFrom(n, std::move(msg)));
        LOCK(NetEventsInterface::g_msgproc_mutex);
        connman->ProcessMessagesOnce(n);
    };

    {
        // Each oversized relbatch costs 20 and the peer is discouraged at 100: four keep it, the fifth drops it.
        CNode& p_over = add_peer(ServiceFlags(NODE_NETWORK | NODE_RELEASE_RELAY));
        std::vector<uint8_t> big(specie::tx::MAX_RELEASE_BATCH_WIRE_BYTES + 1, 0x42);
        for (int i = 0; i < 4; ++i) {
            push_raw_relbatch(p_over, big);
        }
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(p_over);
        }
        BOOST_CHECK_MESSAGE(!p_over.fDisconnect, "four oversized relbatches (score 80) must not disconnect");
        push_raw_relbatch(p_over, big);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(p_over);
        }
        BOOST_CHECK(p_over.fDisconnect);
        BOOST_CHECK_EQUAL(stub.submit_calls, 0);
    }

    {
        CNode& p_unsol = add_peer(ServiceFlags(NODE_NETWORK | NODE_RELEASE_RELAY));
        for (int i = 0; i < 4; ++i) {
            std::vector<uint8_t> small_raw(32, static_cast<uint8_t>(0x10 + i));
            push_raw_relbatch(p_unsol, std::move(small_raw));
        }
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(p_unsol);
        }
        BOOST_CHECK_MESSAGE(!p_unsol.fDisconnect, "four unsolicited relbatches (score 80) must not disconnect");
        push_raw_relbatch(p_unsol, std::vector<uint8_t>(32, 0x14));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(p_unsol);
        }
        BOOST_CHECK(p_unsol.fDisconnect);
        BOOST_CHECK_EQUAL(stub.submit_calls, 0);
    }

    {
        stub.submit_return = false;
        std::vector<CNode*> peers;
        for (int p = 0; p < 4; ++p) {
            peers.push_back(&add_peer(ServiceFlags(NODE_NETWORK | NODE_RELEASE_RELAY)));
        }
        for (int k = 0; k < 33; ++k) {
            CNode& peer = *peers[k % 4];
            std::vector<uint8_t> raw(64, 0);
            raw[0] = static_cast<uint8_t>(k & 0xFF);
            raw[1] = static_cast<uint8_t>((k >> 8) & 0xFF);
            raw[2] = 0xAA;
            uint256 bid;
            CSHA256().Write(raw.data(), raw.size()).Finalize(bid.begin());

            BOOST_REQUIRE(connman->ReceiveMsgFrom(peer, NetMsg::Make(NetMsgType::INV, std::vector<CInv>{CInv(MSG_RELEASE_BATCH, bid)})));
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                connman->ProcessMessagesOnce(peer);
            }
            connman->FlushSendBuffer(peer);

            push_raw_relbatch(peer, std::move(raw));
            BOOST_CHECK(!peer.fDisconnect);
        }
        BOOST_CHECK_EQUAL(stub.submit_calls, 33);
    }

    {
        stub.submit_return = true;
        std::vector<uint256> filler_ids;
        for (int p = 0; p < 8; ++p) {
            CNode& pf = add_peer(ServiceFlags(NODE_NETWORK | NODE_RELEASE_RELAY));
            for (int j = 0; j < 4; ++j) {
                std::vector<uint8_t> fraw(64, 0);
                fraw[0] = static_cast<uint8_t>(0xF0 + p);
                fraw[1] = static_cast<uint8_t>(j);
                uint256 fid;
                CSHA256().Write(fraw.data(), fraw.size()).Finalize(fid.begin());
                filler_ids.push_back(fid);

                BOOST_REQUIRE(connman->ReceiveMsgFrom(pf, NetMsg::Make(NetMsgType::INV, std::vector<CInv>{CInv(MSG_RELEASE_BATCH, fid)})));
                {
                    LOCK(NetEventsInterface::g_msgproc_mutex);
                    connman->ProcessMessagesOnce(pf);
                }
                connman->FlushSendBuffer(pf);
                push_raw_relbatch(pf, std::move(fraw));
            }
        }
        BOOST_REQUIRE_EQUAL(filler_ids.size(), 32u);

        CNode& p_drop = add_peer(ServiceFlags(NODE_NETWORK | NODE_RELEASE_RELAY));
        CNode& p_bak  = add_peer(ServiceFlags(NODE_NETWORK | NODE_RELEASE_RELAY));
        std::vector<uint8_t> raw(64, 0x77);
        uint256 bid;
        CSHA256().Write(raw.data(), raw.size()).Finalize(bid.begin());

        BOOST_REQUIRE(connman->ReceiveMsgFrom(p_drop, NetMsg::Make(NetMsgType::INV, std::vector<CInv>{CInv(MSG_RELEASE_BATCH, bid)})));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->ProcessMessagesOnce(p_drop);
        }
        BOOST_REQUIRE(connman->ReceiveMsgFrom(p_bak, NetMsg::Make(NetMsgType::INV, std::vector<CInv>{CInv(MSG_RELEASE_BATCH, bid)})));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->ProcessMessagesOnce(p_bak);
        }
        connman->FlushSendBuffer(p_drop);
        connman->FlushSendBuffer(p_bak);

        p_drop.fDisconnect = true;
        peerman->OnReleaseBatchP2pFinished(filler_ids[0]);
        connman->FlushSendBuffer(p_bak);

        const int before = stub.submit_calls;
        push_raw_relbatch(p_bak, std::move(raw));
        BOOST_CHECK(!p_bak.fDisconnect);
        BOOST_CHECK_EQUAL(stub.submit_calls, before + 1);
    }

    connman->ClearTestNodes();
}

BOOST_AUTO_TEST_CASE(aggproof_unsolicited_flood_and_solicited_verdicts)
{
    struct StubAggRelay final : specie::chainstate::IAggregateRelay {
        bool pull{false};
        int32_t verify_rc{0};
        int verify_calls{0};
        size_t last_size{0};

        bool AggregateRelayEnabled() const override { return true; }
        bool HasAggregate(const uint256&) const override { return false; }
        bool ReadAggregate(const uint256&, std::vector<uint8_t>&) const override { return false; }
        bool ActiveAggregate(uint256&, std::vector<uint8_t>&) const override { return false; }
        int64_t CoverageHeight() const override { return -1; }
        int64_t CoverageForAnnouncement(const uint256&) const override { return -1; }
        bool AggPullTarget(uint256& out_target, int64_t& out_coverage) const override
        {
            out_target = uint256::ONE;
            out_coverage = -1;
            return pull;
        }
        int32_t VerifyAndStoreAggregate(const uint256&, std::span<const uint8_t>) override { return verify_rc; }
        int32_t VerifyStoreAndNoteAggRound(const uint256&, std::span<const uint8_t> agg, uint64_t,
                                           const uint256&, int64_t) override
        {
            ++verify_calls;
            last_size = agg.size();
            return verify_rc;
        }
        uint64_t CurrentAggEpoch() const override { return 1; }
        void NoteAggRoundOutcome(uint64_t, specie::chainstate::AggRoundOutcome) override {}
    };

    StubAggRelay stub;
    auto connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *m_node.addrman, *m_node.netgroupman, Params());
    PeerManager::Options opts{};
    opts.aggregate_relay = &stub;
    auto peerman = PeerManager::make(*connman, *m_node.addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);

    CConnman::Options copts;
    copts.m_msgproc = peerman.get();
    copts.m_local_services = ServiceFlags(NODE_NETWORK);
    copts.nSendBufferMaxSize = 16 * 1024 * 1024;
    copts.nReceiveFloodSize = 16 * 1024 * 1024;
    connman->Init(copts);

    NodeId next_id{0};
    auto add_peer = [&]() -> CNode& {
        const NodeId id = next_id++;
        CAddress addr{LookupNumeric("127.0.0.1", static_cast<uint16_t>(20000 + id)), NODE_NONE};
        CNode* n = new CNode(id, nullptr, addr, id, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0);
        connman->AddTestNode(*n);
        LOCK(NetEventsInterface::g_msgproc_mutex);
        connman->Handshake(*n, true, ServiceFlags(NODE_NETWORK), ServiceFlags(NODE_NETWORK), PROTOCOL_VERSION, true);
        connman->FlushSendBuffer(*n);
        return *n;
    };
    auto push_agg = [&](CNode& n, size_t size) {
        BOOST_REQUIRE(connman->ReceiveMsgFrom(n, NetMsg::Make(NetMsgType::AGGPROOF, uint256::ONE, std::vector<uint8_t>(size, 0x5a))));
        LOCK(NetEventsInterface::g_msgproc_mutex);
        connman->ProcessMessagesOnce(n);
        peerman->SendMessages(n);
    };

    // Unsolicited aggregates are discarded unverified; the eighth in one window discourages the peer.
    {
        stub.pull = false;
        CNode& p = add_peer();
        for (int i = 0; i < 7; ++i) push_agg(p, 64);
        BOOST_CHECK_MESSAGE(!p.fDisconnect, "seven unsolicited aggregates must not disconnect");
        push_agg(p, 64);
        BOOST_CHECK_MESSAGE(p.fDisconnect, "the eighth unsolicited aggregate must disconnect");
        BOOST_CHECK_EQUAL(stub.verify_calls, 0);
    }

    stub.pull = true;

    // A solicited reply over MAX_AGG_SIZE (524,288 B) is dropped unverified without blame;
    // exactly MAX_AGG_SIZE is verified.
    {
        constexpr size_t kCap = static_cast<size_t>(specie::consensus::MAX_AGG_SIZE);
        static_assert(kCap == 524288u);

        CNode& p = add_peer();
        push_agg(p, kCap + 1);
        BOOST_CHECK(!p.fDisconnect);
        BOOST_CHECK_EQUAL(stub.verify_calls, 0);

        CNode& q = add_peer();
        stub.verify_rc = 0;
        push_agg(q, kCap);
        BOOST_CHECK(!q.fDisconnect);
        BOOST_CHECK_EQUAL(stub.verify_calls, 1);
        BOOST_CHECK_EQUAL(stub.last_size, kCap);
    }

    // A missing local verifying key is not the sender's fault.
    {
        CNode& p = add_peer();
        stub.verify_rc = specie::consensus::fold::VK_UNAVAILABLE;
        push_agg(p, 64);
        BOOST_CHECK_EQUAL(stub.verify_calls, 2);
        BOOST_CHECK_MESSAGE(!p.fDisconnect, "VK_UNAVAILABLE must not punish the peer");
    }

    // Any other positive verdict is an invalid aggregate and disconnects on the first offence.
    {
        CNode& p = add_peer();
        stub.verify_rc = 1;
        push_agg(p, 64);
        BOOST_CHECK_EQUAL(stub.verify_calls, 3);
        BOOST_CHECK_MESSAGE(p.fDisconnect, "an invalid solicited aggregate must disconnect");
    }

    // Already held, local verifier/storage faults, and one unknown-ancestor reply do not ban.
    for (const int32_t rc : {specie::chainstate::AGG_ALREADY_HELD,
                             specie::consensus::fold::VERIFIER_UNAVAILABLE,
                             specie::chainstate::AGG_STORAGE_ERROR,
                             specie::chainstate::AGG_UNKNOWN_ANCESTOR}) {
        CNode& p = add_peer();
        stub.verify_rc = rc;
        const int before = stub.verify_calls;
        push_agg(p, 64);
        BOOST_CHECK_EQUAL(stub.verify_calls, before + 1);
        BOOST_CHECK_MESSAGE(!p.fDisconnect, "rc " << rc << " must not disconnect once");
    }

    const uint256 genesis_hash = WITH_LOCK(::cs_main, return m_node.chainman->ActiveChain().Tip()->GetBlockHash());
    auto solicit_agg = [&](CNode& n) {
        BOOST_REQUIRE(connman->ReceiveMsgFrom(
            n, NetMsg::Make(NetMsgType::INV, std::vector<CInv>{CInv(MSG_AGGPROOF, genesis_hash)})));
        LOCK(NetEventsInterface::g_msgproc_mutex);
        connman->ProcessMessagesOnce(n);
        peerman->SendMessages(n);
        connman->FlushSendBuffer(n);
    };

    // Repeated local verifier outages must never ban an honest peer.
    {
        CNode& p = add_peer();
        stub.verify_rc = specie::consensus::fold::VERIFIER_UNAVAILABLE;
        const int before = stub.verify_calls;
        for (int i = 0; i < 10; ++i) {
            if (i > 0) solicit_agg(p);
            push_agg(p, 64);
        }
        BOOST_CHECK_EQUAL(stub.verify_calls, before + 10);
        BOOST_CHECK_MESSAGE(!p.fDisconnect, "repeated VERIFIER_UNAVAILABLE must not punish peer");
    }

    // Repeated unknown-ancestor replies still disconnect after MAX_USELESS_AGGPROOF (8).
    {
        CNode& p = add_peer();
        stub.verify_rc = specie::chainstate::AGG_UNKNOWN_ANCESTOR;
        const int before = stub.verify_calls;
        for (int i = 0; i < 8; ++i) {
            if (i > 0) solicit_agg(p);
            push_agg(p, 64);
        }
        BOOST_CHECK_EQUAL(stub.verify_calls, before + 8);
        BOOST_CHECK_MESSAGE(p.fDisconnect, "repeated AGG_UNKNOWN_ANCESTOR must disconnect");
    }

    connman->ClearTestNodes();
}

// Regression test: peer GETDATA (and direct shim ActivateBestChain) must route through
// NodeContext::ActivateBestChain so UpdateForReorg runs whenever the tip moves.
BOOST_AUTO_TEST_CASE(getdata_and_shim_activation_run_reorg_effects)
{
    struct AcceptingVerifier final : specie::consensus::fold::AggregateVerifier {
        int32_t Verify(uint32_t, std::span<const uint8_t>, uint64_t,
                       std::span<const uint8_t>, std::span<const uint8_t>,
                       std::span<const uint8_t>, std::span<const uint8_t>) override { return 0; }
    };
    struct CleanupGuard {
        specie::node::NodeContext& node;
        ConnmanTestMsg& connman;
        ~CleanupGuard() {
            connman.ClearTestNodes();
            node.SetAggregateVerifier(nullptr);
        }
    };

    AcceptingVerifier verifier;
    auto& node = *m_specie->node;
    CleanupGuard guard{node, *m_specie->connman};
    WITH_LOCK(::cs_main, node.Chainstate().TestSetSkipPoWChecks(true));
    node.SetAggregateVerifier(&verifier);
    node.SetAggproofEnforce(true);

    const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
    BOOST_REQUIRE(node.MineTo(LAG));
    BOOST_REQUIRE_EQUAL(node.Height(), LAG);

    specie::tx::Word owner{};
    owner[0] = 0x22;
    const std::vector<uint8_t> dummy_agg{0xAA};

    CAddress addr{LookupNumeric("127.0.0.1", 10042), NODE_NONE};
    CNode* peer = new CNode(0, nullptr, addr, 0, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0);
    m_specie->connman->AddTestNode(*peer);
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        m_specie->connman->Handshake(*peer, true, ServiceFlags(NODE_NETWORK), ServiceFlags(NODE_NETWORK), PROTOCOL_VERSION, true);
        m_specie->connman->FlushSendBuffer(*peer);
    }

    auto commit_agg_and_reconsider = [&](int h) {
        const uint256 id = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetAncestor(h)->GetBlockHash());
        BOOST_REQUIRE(node.CommitAggregate(id, dummy_agg));
        WITH_LOCK(::cs_main, node.Chainstate().ReconsiderCoverage());
    };

    // Case 1: peer GETDATA triggers ActivateBestChain for a coverage-withheld block (LAG + 1).
    {
        auto b1 = node.AssembleTemplateBlockBytes(owner);
        BOOST_REQUIRE(b1.has_value());
        CBlockHeader h1;
        BOOST_REQUIRE(h1.Deserialize(b1->data(), CBlockHeader::HEADER_SIZE));
        BOOST_REQUIRE(node.SubmitBlock(*b1) == specie::chainstate::BlockSubmitOutcome::AGG_PENDING);
        BOOST_REQUIRE_EQUAL(node.Height(), LAG);

        const std::size_t indexed_before = node.IndexedBlockCount();
        commit_agg_and_reconsider(1);
        BOOST_REQUIRE_EQUAL(node.Height(), LAG);

        BOOST_REQUIRE(m_specie->connman->ReceiveMsgFrom(
            *peer, NetMsg::Make(NetMsgType::GETDATA, std::vector<CInv>{CInv(MSG_BLOCK, h1.GetHash())})));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            m_specie->connman->ProcessMessagesOnce(*peer);
            m_specie->peerman->SendMessages(*peer);
        }

        BOOST_CHECK_EQUAL(node.Height(), LAG + 1);
        BOOST_CHECK_MESSAGE(node.IndexedBlockCount() == indexed_before + 1,
                            "GETDATA-driven activation must run UpdateForReorg (session index "
                                << indexed_before << " -> " << node.IndexedBlockCount() << ")");
    }

    // Case 2: direct shim Chainstate::ActivateBestChain triggers UpdateForReorg (LAG + 2).
    {
        auto b2 = node.AssembleTemplateBlockBytes(owner);
        BOOST_REQUIRE(b2.has_value());
        BOOST_REQUIRE(node.SubmitBlock(*b2) == specie::chainstate::BlockSubmitOutcome::AGG_PENDING);
        BOOST_REQUIRE_EQUAL(node.Height(), LAG + 1);

        const std::size_t indexed_before = node.IndexedBlockCount();
        commit_agg_and_reconsider(2);
        BOOST_REQUIRE_EQUAL(node.Height(), LAG + 1);

        BlockValidationState state;
        BOOST_CHECK(m_specie->chainman->ActiveChainstate().ActivateBestChain(state));

        BOOST_CHECK_EQUAL(node.Height(), LAG + 2);
        BOOST_CHECK_MESSAGE(node.IndexedBlockCount() == indexed_before + 1,
                            "shim ActivateBestChain must run UpdateForReorg (session index "
                                << indexed_before << " -> " << node.IndexedBlockCount() << ")");
    }
}

BOOST_AUTO_TEST_SUITE_END()
