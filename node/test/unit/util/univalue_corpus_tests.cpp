// Copyright 2014 BitPay Inc.
// Copyright (c) 2015-present The Bitcoin Core developers
// Distributed under the MIT software license, see the accompanying
// file COPYING or https://opensource.org/licenses/mit-license.php.


#include <univalue.h>

#include <univalue/test/fail1.json.h>
#include <univalue/test/fail10.json.h>
#include <univalue/test/fail11.json.h>
#include <univalue/test/fail12.json.h>
#include <univalue/test/fail13.json.h>
#include <univalue/test/fail14.json.h>
#include <univalue/test/fail15.json.h>
#include <univalue/test/fail16.json.h>
#include <univalue/test/fail17.json.h>
#include <univalue/test/fail18.json.h>
#include <univalue/test/fail19.json.h>
#include <univalue/test/fail2.json.h>
#include <univalue/test/fail20.json.h>
#include <univalue/test/fail21.json.h>
#include <univalue/test/fail22.json.h>
#include <univalue/test/fail23.json.h>
#include <univalue/test/fail24.json.h>
#include <univalue/test/fail25.json.h>
#include <univalue/test/fail26.json.h>
#include <univalue/test/fail27.json.h>
#include <univalue/test/fail28.json.h>
#include <univalue/test/fail29.json.h>
#include <univalue/test/fail3.json.h>
#include <univalue/test/fail30.json.h>
#include <univalue/test/fail31.json.h>
#include <univalue/test/fail32.json.h>
#include <univalue/test/fail33.json.h>
#include <univalue/test/fail34.json.h>
#include <univalue/test/fail35.json.h>
#include <univalue/test/fail36.json.h>
#include <univalue/test/fail37.json.h>
#include <univalue/test/fail38.json.h>
#include <univalue/test/fail39.json.h>
#include <univalue/test/fail4.json.h>
#include <univalue/test/fail40.json.h>
#include <univalue/test/fail41.json.h>
#include <univalue/test/fail42.json.h>
#include <univalue/test/fail44.json.h>
#include <univalue/test/fail45.json.h>
#include <univalue/test/fail5.json.h>
#include <univalue/test/fail6.json.h>
#include <univalue/test/fail7.json.h>
#include <univalue/test/fail8.json.h>
#include <univalue/test/fail9.json.h>
#include <univalue/test/pass1.json.h>
#include <univalue/test/pass2.json.h>
#include <univalue/test/pass3.json.h>
#include <univalue/test/pass4.json.h>
#include <univalue/test/round1.json.h>
#include <univalue/test/round2.json.h>
#include <univalue/test/round3.json.h>
#include <univalue/test/round4.json.h>
#include <univalue/test/round5.json.h>
#include <univalue/test/round6.json.h>
#include <univalue/test/round7.json.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <string>
#include <string_view>
#include <tuple>

BOOST_AUTO_TEST_SUITE(univalue_corpus_tests)

static std::string rtrim(std::string s)
{
    s.erase(s.find_last_not_of(" \n\r\t") + 1);
    return s;
}

static void runtest(std::string filename, const std::string& jdata)
{
    std::string prefix = filename.substr(0, 4);

    bool wantPass = (prefix == "pass") || (prefix == "roun");
    bool wantFail = (prefix == "fail");
    bool wantRoundTrip = (prefix == "roun");
    BOOST_CHECK(wantPass || wantFail);

    UniValue val;
    bool testResult = val.read(jdata);

    if (wantPass) {
        BOOST_CHECK_MESSAGE(testResult == true, filename << ": expected to parse");
    } else {
        BOOST_CHECK_MESSAGE(testResult == false, filename << ": expected to be rejected");
    }

    if (wantRoundTrip) {
        std::string odata = val.write(0, 0);
        BOOST_CHECK_MESSAGE(odata == rtrim(jdata), filename << ": round-trip mismatch");
    }
}

#define TEST_FILE(name) {#name, json_tests::name}
inline constexpr std::array tests{std::to_array<std::tuple<std::string_view, std::string_view>>({
    TEST_FILE(fail1),
    TEST_FILE(fail10),
    TEST_FILE(fail11),
    TEST_FILE(fail12),
    TEST_FILE(fail13),
    TEST_FILE(fail14),
    TEST_FILE(fail15),
    TEST_FILE(fail16),
    TEST_FILE(fail17),
    TEST_FILE(fail18),
    TEST_FILE(fail19),
    TEST_FILE(fail2),
    TEST_FILE(fail20),
    TEST_FILE(fail21),
    TEST_FILE(fail22),
    TEST_FILE(fail23),
    TEST_FILE(fail24),
    TEST_FILE(fail25),
    TEST_FILE(fail26),
    TEST_FILE(fail27),
    TEST_FILE(fail28),
    TEST_FILE(fail29),
    TEST_FILE(fail3),
    TEST_FILE(fail30),
    TEST_FILE(fail31),
    TEST_FILE(fail32),
    TEST_FILE(fail33),
    TEST_FILE(fail34),
    TEST_FILE(fail35),
    TEST_FILE(fail36),
    TEST_FILE(fail37),
    TEST_FILE(fail38),
    TEST_FILE(fail39),
    TEST_FILE(fail4),
    TEST_FILE(fail40),
    TEST_FILE(fail41),
    TEST_FILE(fail42),
    TEST_FILE(fail44),
    TEST_FILE(fail45),
    TEST_FILE(fail5),
    TEST_FILE(fail6),
    TEST_FILE(fail7),
    TEST_FILE(fail8),
    TEST_FILE(fail9),
    TEST_FILE(pass1),
    TEST_FILE(pass2),
    TEST_FILE(pass3),
    TEST_FILE(pass4),
    TEST_FILE(round1),
    TEST_FILE(round2),
    TEST_FILE(round3),
    TEST_FILE(round4),
    TEST_FILE(round5),
    TEST_FILE(round6),
    TEST_FILE(round7),
})};

BOOST_AUTO_TEST_CASE(univalue_json_corpus)
{
    for (const auto& [file, json] : tests) {
        runtest(std::string{file}, std::string{json});
    }
}

BOOST_AUTO_TEST_CASE(univalue_unescape_unicode)
{
    UniValue val;
    bool testResult;
    testResult = val.read("[\"\\u0022\"]");
    BOOST_CHECK(testResult);
    BOOST_CHECK(val[0].get_str() == "\"");
    testResult = val.read("[\"\\u0191\"]");
    BOOST_CHECK(testResult);
    BOOST_CHECK(val[0].get_str() == "\xc6\x91");
    testResult = val.read("[\"\\u2191\"]");
    BOOST_CHECK(testResult);
    BOOST_CHECK(val[0].get_str() == "\xe2\x86\x91");
    testResult = val.read("[\"\\ud834\\udd61\"]");
    BOOST_CHECK(testResult);
    BOOST_CHECK(val[0].get_str() == "\xf0\x9d\x85\xa1");
}

BOOST_AUTO_TEST_CASE(univalue_no_nul)
{
    char buf[] = "___[1,2,3]___";
    UniValue val;
    BOOST_CHECK(val.read({buf + 3, 7}));
}

BOOST_AUTO_TEST_SUITE_END()
