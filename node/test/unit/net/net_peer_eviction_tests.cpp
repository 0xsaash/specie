// Copyright (c) 2021-present The Bitcoin Core developers
// Distributed under the MIT software license, see the accompanying
// file COPYING or http://www.opensource.org/licenses/mit-license.php.

#include <netaddress.h>
#include <net.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <functional>
#include <optional>
#include <unordered_set>
#include <vector>

BOOST_FIXTURE_TEST_SUITE(net_peer_eviction_tests, BasicTestingSetup)

bool IsProtected(int num_peers,
                 std::function<void(NodeEvictionCandidate&)> candidate_setup_fn,
                 const std::unordered_set<NodeId>& protected_peer_ids,
                 const std::unordered_set<NodeId>& unprotected_peer_ids,
                 FastRandomContext& random_context)
{
    std::vector<NodeEvictionCandidate> candidates{GetRandomNodeEvictionCandidates(num_peers, random_context)};
    for (NodeEvictionCandidate& candidate : candidates) {
        candidate_setup_fn(candidate);
    }
    std::shuffle(candidates.begin(), candidates.end(), random_context);

    const size_t size{candidates.size()};
    const size_t expected{size - size / 2};
    ProtectEvictionCandidatesByRatio(candidates);
    BOOST_CHECK_EQUAL(candidates.size(), expected);

    size_t unprotected_count{0};
    for (const NodeEvictionCandidate& candidate : candidates) {
        if (protected_peer_ids.contains(candidate.id)) {
            BOOST_TEST_MESSAGE(strprintf("expected candidate to be protected: %d", candidate.id));
            return false;
        }
        if (unprotected_peer_ids.contains(candidate.id)) {
            ++unprotected_count;
        }
    }

    const bool is_protected{unprotected_count == unprotected_peer_ids.size()};
    if (!is_protected) {
        BOOST_TEST_MESSAGE(strprintf("unprotected: expected %d, actual %d",
                                     unprotected_peer_ids.size(), unprotected_count));
    }
    return is_protected;
}

BOOST_AUTO_TEST_CASE(peer_protection_test)
{
    FastRandomContext random_context{true};
    int num_peers{12};

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = false;
            c.m_network = NET_IPV4;
        },
        {0, 1, 2, 3, 4, 5},
        {6, 7, 8, 9, 10, 11},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [num_peers](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{num_peers - c.id}};
            c.m_is_local = false;
            c.m_network = NET_IPV6;
        },
        {6, 7, 8, 9, 10, 11},
        {0, 1, 2, 3, 4, 5},
        random_context));


    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_is_local = false;
            c.m_network = (c.id == 3 || c.id == 8 || c.id == 9) ? NET_ONION : NET_IPV4;
        },
        {3, 8, 9},
        {},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = false;
            c.m_network = (c.id == 3 || c.id > 7) ? NET_ONION : NET_IPV6;
        },
        {0, 1, 2, 3, 8, 9},
        {4, 5, 6, 7, 10, 11},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_is_local = (c.id == 1 || c.id == 9 || c.id == 11);
            c.m_network = NET_IPV4;
        },
        {1, 9, 11},
        {},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id > 6);
            c.m_network = NET_IPV6;
        },
        {0, 1, 2, 7, 8, 9},
        {3, 4, 5, 6, 10, 11},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_is_local = false;
            c.m_network = (c.id == 2 || c.id == 7 || c.id == 10) ? NET_I2P : NET_IPV4;
        },
        {2, 7, 10},
        {},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = false;
            c.m_network = (c.id == 4 || c.id > 8) ? NET_I2P : NET_IPV6;
        },
        {0, 1, 2, 4, 9, 10},
        {3, 5, 6, 7, 8, 11},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_is_local = false;
            c.m_network = (c.id == 2 || c.id == 7 || c.id == 10) ? NET_CJDNS : NET_IPV4;
        },
        {2, 7, 10},
        {},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = false;
            c.m_network = (c.id == 4 || c.id > 8) ? NET_CJDNS : NET_IPV6;
        },
        {0, 1, 2, 4, 9, 10},
        {3, 5, 6, 7, 8, 11},
        random_context));


    BOOST_CHECK(IsProtected(
        4, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 4);
            c.m_network = (c.id == 3) ? NET_ONION : NET_IPV4;
        },
        {0, 4},
        {1, 2},
        random_context));

    BOOST_CHECK(IsProtected(
        7, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 6);
            c.m_network = (c.id == 5) ? NET_ONION : NET_IPV4;
        },
        {0, 1, 6},
        {2, 3, 4, 5},
        random_context));

    BOOST_CHECK(IsProtected(
        8, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 6);
            c.m_network = (c.id == 5) ? NET_ONION : NET_IPV4;
        },
        {0, 1, 5, 6},
        {2, 3, 4, 7},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 6 || c.id == 9 || c.id == 11);
            c.m_network = (c.id == 7 || c.id == 8 || c.id == 10) ? NET_ONION : NET_IPV6;
        },
        {0, 1, 2, 6, 7, 9},
        {3, 4, 5, 8, 10, 11},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id > 4 && c.id < 9);
            c.m_network = (c.id == 10) ? NET_ONION : NET_IPV4;
        },
        {0, 1, 2, 5, 6, 10},
        {3, 4, 7, 8, 9, 11},
        random_context));

    BOOST_CHECK(IsProtected(
        16, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 6 || c.id == 9 || c.id == 11 || c.id == 12);
            c.m_network = (c.id == 8 || c.id == 10) ? NET_ONION : NET_IPV6;
        },
        {0, 1, 2, 3, 6, 8, 9, 10},
        {4, 5, 7, 11, 12, 13, 14, 15},
        random_context));

    BOOST_CHECK(IsProtected(
        16, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id > 10);
            c.m_network = (c.id == 10) ? NET_ONION : NET_IPV4;
        },
        {0, 1, 2, 3, 10, 11, 12, 13},
        {4, 5, 6, 7, 8, 9, 14, 15},
        random_context));

    BOOST_CHECK(IsProtected(
        16, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 15);
            c.m_network = (c.id > 6 && c.id < 11) ? NET_ONION : NET_IPV6;
        },
        {0, 1, 2, 3, 7, 8, 9, 15},
        {5, 6, 10, 11, 12, 13, 14},
        random_context));

    BOOST_CHECK(IsProtected(
        num_peers, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = false;
            if (c.id == 8 || c.id == 10) {
                c.m_network = NET_ONION;
            } else if (c.id == 6 || c.id == 9 || c.id == 11 || c.id == 12) {
                c.m_network = NET_I2P;
            } else {
                c.m_network = NET_IPV4;
            }
        },
        {0, 1, 2, 6, 8, 10},
        {3, 4, 5, 7, 9, 11},
        random_context));


    BOOST_CHECK(IsProtected(
        4, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 2);
            if (c.id == 3) {
                c.m_network = NET_I2P;
            } else if (c.id == 1) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV6;
            }
        },
        {0, 3},
        {1, 2},
        random_context));

    BOOST_CHECK(IsProtected(
        7, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 4);
            if (c.id == 6) {
                c.m_network = NET_I2P;
            } else if (c.id == 5) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV6;
            }
        },
        {0, 1, 6},
        {2, 3, 4, 5},
        random_context));

    BOOST_CHECK(IsProtected(
        8, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 6);
            if (c.id == 5) {
                c.m_network = NET_I2P;
            } else if (c.id == 4) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV6;
            }
        },
        {0, 1, 5, 6},
        {2, 3, 4, 7},
        random_context));

    BOOST_CHECK(IsProtected(
        16, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 6 || c.id > 11);
            if (c.id == 7 || c.id == 11) {
                c.m_network = NET_I2P;
            } else if (c.id == 9 || c.id == 10) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV4;
            }
        },
        {0, 1, 2, 3, 6, 7, 9, 11},
        {4, 5, 8, 10, 12, 13, 14, 15},
        random_context));

    BOOST_CHECK(IsProtected(
        24, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 12);
            if (c.id > 14 && c.id < 23) {
                c.m_network = NET_I2P;
            } else if (c.id == 23) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV6;
            }
        },
        {0, 1, 2, 3, 4, 5, 12, 15, 16, 17, 18, 23},
        {6, 7, 8, 9, 10, 11, 13, 14, 19, 20, 21, 22},
        random_context));

    BOOST_CHECK(IsProtected(
        24, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 15);
            if (c.id == 12 || c.id == 14 || c.id == 17) {
                c.m_network = NET_I2P;
            } else if (c.id > 17) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV4;
            }
        },
        {0, 1, 2, 3, 4, 5, 12, 14, 15, 17, 18, 19},
        {6, 7, 8, 9, 10, 11, 13, 16, 20, 21, 22, 23},
        random_context));

    BOOST_CHECK(IsProtected(
        24, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 13);
            if (c.id > 16) {
                c.m_network = NET_I2P;
            } else if (c.id == 12 || c.id == 14 || c.id == 15 || c.id == 16) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV6;
            }
        },
        {0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 17, 18},
        {6, 7, 8, 9, 10, 11, 16, 19, 20, 21, 22, 23},
        random_context));

    BOOST_CHECK(IsProtected(
        24, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id > 15);
            if (c.id > 10 && c.id < 15) {
                c.m_network = NET_CJDNS;
            } else if (c.id > 6 && c.id < 10) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV4;
            }
        },
        {0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 16, 17},
        {6, 9, 10, 13, 14, 15, 18, 19, 20, 21, 22, 23},
        random_context));


    BOOST_CHECK(IsProtected(
        5, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 3);
            if (c.id == 4) {
                c.m_network = NET_CJDNS;
            } else if (c.id == 1) {
                c.m_network = NET_I2P;
            } else if (c.id == 2) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV6;
            }
        },
        {0, 4},
        {1, 2, 3},
        random_context));

    BOOST_CHECK(IsProtected(
        7, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 4);
            if (c.id == 6) {
                c.m_network = NET_CJDNS;
            } else if (c.id == 5) {
                c.m_network = NET_I2P;
            } else if (c.id == 3) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV4;
            }
        },
        {0, 1, 6},
        {2, 3, 4, 5},
        random_context));

    BOOST_CHECK(IsProtected(
        8, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 3);
            if (c.id == 5) {
                c.m_network = NET_CJDNS;
            } else if (c.id == 6) {
                c.m_network = NET_I2P;
            } else if (c.id == 3) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV6;
            }
        },
        {0, 1, 5, 6},
        {2, 3, 4, 7},
        random_context));

    BOOST_CHECK(IsProtected(
        16, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id > 5);
            if (c.id == 11 || c.id == 15) {
                c.m_network = NET_CJDNS;
            } else if (c.id == 10 || c.id == 14) {
                c.m_network = NET_I2P;
            } else if (c.id == 8 || c.id == 9) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV4;
            }
        },
        {0, 1, 2, 3, 6, 8, 10, 11},
        {4, 5, 7, 9, 12, 13, 14, 15},
        random_context));

    BOOST_CHECK(IsProtected(
        24, [](NodeEvictionCandidate& c) {
            c.m_connected = NodeSeconds{std::chrono::seconds{c.id}};
            c.m_is_local = (c.id == 13);
            if (c.id > 17) {
                c.m_network = NET_CJDNS;
            } else if (c.id == 17) {
                c.m_network = NET_I2P;
            } else if (c.id == 12 || c.id == 14 || c.id == 15 || c.id == 16) {
                c.m_network = NET_ONION;
            } else {
                c.m_network = NET_IPV6;
            }
        },
        {0, 1, 2, 3, 4, 5, 12, 13, 14, 17, 18, 19},
        {6, 7, 8, 9, 10, 11, 15, 16, 20, 21, 22, 23},
        random_context));
}

bool IsEvicted(std::vector<NodeEvictionCandidate> candidates, const std::unordered_set<NodeId>& node_ids, FastRandomContext& random_context)
{
    std::shuffle(candidates.begin(), candidates.end(), random_context);
    const std::optional<NodeId> evicted_node_id = SelectNodeToEvict(std::move(candidates));
    if (!evicted_node_id) {
        return false;
    }
    return node_ids.contains(*evicted_node_id);
}

bool IsEvicted(const int number_of_nodes, std::function<void(NodeEvictionCandidate&)> candidate_setup_fn, const std::unordered_set<NodeId>& node_ids, FastRandomContext& random_context)
{
    std::vector<NodeEvictionCandidate> candidates = GetRandomNodeEvictionCandidates(number_of_nodes, random_context);
    for (NodeEvictionCandidate& candidate : candidates) {
        candidate_setup_fn(candidate);
    }
    return IsEvicted(candidates, node_ids, random_context);
}

BOOST_AUTO_TEST_CASE(peer_eviction_test)
{
    FastRandomContext random_context{true};

    for (int number_of_nodes = 0; number_of_nodes < 200; ++number_of_nodes) {
        BOOST_CHECK(!IsEvicted(
                        number_of_nodes, [number_of_nodes](NodeEvictionCandidate& candidate) {
                            candidate.nKeyedNetGroup = number_of_nodes - candidate.id;
                        },
                        {0, 1, 2, 3}, random_context));

        BOOST_CHECK(!IsEvicted(
                        number_of_nodes, [](NodeEvictionCandidate& candidate) {
                            candidate.m_min_ping_time = std::chrono::microseconds{candidate.id};
                        },
                        {0, 1, 2, 3, 4, 5, 6, 7}, random_context));

        BOOST_CHECK(!IsEvicted(
                        number_of_nodes, [number_of_nodes](NodeEvictionCandidate& candidate) {
                            candidate.m_last_tx_time = std::chrono::seconds{number_of_nodes - candidate.id};
                        },
                        {0, 1, 2, 3}, random_context));

        BOOST_CHECK(!IsEvicted(
                        number_of_nodes, [number_of_nodes](NodeEvictionCandidate& candidate) {
                            candidate.m_last_block_time = std::chrono::seconds{number_of_nodes - candidate.id};
                            if (candidate.id <= 7) {
                                candidate.m_relay_txs = false;
                                candidate.fRelevantServices = true;
                            }
                        },
                        {0, 1, 2, 3, 4, 5, 6, 7}, random_context));

        BOOST_CHECK(!IsEvicted(
                        number_of_nodes, [number_of_nodes](NodeEvictionCandidate& candidate) {
                            candidate.m_last_block_time = std::chrono::seconds{number_of_nodes - candidate.id};
                        },
                        {0, 1, 2, 3}, random_context));

        BOOST_CHECK(!IsEvicted(
                        number_of_nodes, [number_of_nodes](NodeEvictionCandidate& candidate) {
                            candidate.m_last_block_time = std::chrono::seconds{number_of_nodes - candidate.id};
                            if (candidate.id <= 7) {
                                candidate.m_relay_txs = false;
                                candidate.fRelevantServices = true;
                            }
                        },
                        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, random_context));

        BOOST_CHECK(!IsEvicted(
                        number_of_nodes, [number_of_nodes](NodeEvictionCandidate& candidate) {
                            candidate.nKeyedNetGroup = number_of_nodes - candidate.id;
                            candidate.m_min_ping_time = std::chrono::microseconds{candidate.id};
                            candidate.m_last_tx_time = std::chrono::seconds{number_of_nodes - candidate.id};
                            candidate.m_last_block_time = std::chrono::seconds{number_of_nodes - candidate.id};
                        },
                        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19}, random_context));

        if (number_of_nodes >= 29) {
            BOOST_CHECK(SelectNodeToEvict(GetRandomNodeEvictionCandidates(number_of_nodes, random_context)));
        }

        if (number_of_nodes <= 20) {
            BOOST_CHECK(!SelectNodeToEvict(GetRandomNodeEvictionCandidates(number_of_nodes, random_context)));
        }

    }
}

BOOST_AUTO_TEST_CASE(noban_outbound_and_prefer_evict)
{
    FastRandomContext random_context{true};
    constexpr int n{100};

    {
        auto c = GetRandomNodeEvictionCandidates(n, random_context);
        for (auto& x : c) x.m_noban = true;
        BOOST_CHECK_MESSAGE(!SelectNodeToEvict(std::move(c)), "noban peers are never evicted");
    }
    {
        auto c = GetRandomNodeEvictionCandidates(n, random_context);
        for (auto& x : c) x.m_conn_type = ConnectionType::OUTBOUND_FULL_RELAY;
        BOOST_CHECK_MESSAGE(!SelectNodeToEvict(std::move(c)), "outbound peers are never evicted");
    }
    for (int round = 0; round < 20; ++round) {
        auto c = GetRandomNodeEvictionCandidates(n, random_context);
        for (auto& x : c) {
            if (x.id < n / 2) x.m_noban = true;
            if (x.id >= n / 2 && x.id < n / 2 + 4) x.m_conn_type = ConnectionType::BLOCK_RELAY;
        }
        const auto evicted = SelectNodeToEvict(std::move(c));
        BOOST_REQUIRE(evicted);
        BOOST_CHECK_MESSAGE(*evicted >= n / 2 + 4, "evicted a protected peer: " << *evicted);
    }

    // A prefer_evict peer that no protection covers is the one evicted.
    for (int round = 0; round < 20; ++round) {
        auto c = GetRandomNodeEvictionCandidates(n, random_context);
        for (auto& x : c) {
            x.prefer_evict = false;
            x.nKeyedNetGroup = 1 + random_context.randrange(100u);
        }
        NodeEvictionCandidate& w = c.back();
        w.prefer_evict = true;
        w.nKeyedNetGroup = 0;
        w.m_connected = NodeSeconds{std::chrono::seconds{1000}};
        w.m_min_ping_time = std::chrono::microseconds{1000};
        w.m_last_block_time = 0s;
        w.m_last_tx_time = 0s;
        w.m_relay_txs = true;
        w.m_is_local = false;
        w.m_network = NET_IPV4;
        const NodeId wid = w.id;
        std::shuffle(c.begin(), c.end(), random_context);
        const auto evicted = SelectNodeToEvict(std::move(c));
        BOOST_REQUIRE(evicted);
        BOOST_CHECK_EQUAL(*evicted, wid);
    }
}

BOOST_AUTO_TEST_SUITE_END()
