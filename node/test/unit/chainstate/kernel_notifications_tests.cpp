// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the production fatalError halt mechanism, specie::node::KernelNotifications.
// A fatalError latches HadFatalError(), records the message, and requests exactly one clean
// shutdown when a shutdown hook is injected. With no hook it only latches and logs, never crashes.
// The csm_notifications_tests suite uses a test double, so this suite pins the real class directly.

#include <chainstate/kernel_notifications.hpp>

#include <util/translation.h>

#include <boost/test/unit_test.hpp>

using specie::node::KernelNotifications;

BOOST_AUTO_TEST_SUITE(kernel_notifications)

BOOST_AUTO_TEST_CASE(fatal_latches_and_requests_shutdown) {
  KernelNotifications n;
  int shutdowns = 0;
  n.SetShutdownRequest([&] { ++shutdowns; });

  BOOST_CHECK_MESSAGE(!n.HadFatalError(), "no fatal error before the fact");
  BOOST_CHECK_MESSAGE(shutdowns == 0, "no shutdown requested before the fact");

  n.fatalError(Untranslated("state commit failed at height 42"));

  BOOST_CHECK_MESSAGE(n.HadFatalError(), "fatalError latches HadFatalError()");
  BOOST_CHECK_MESSAGE(n.FatalMessage() == "state commit failed at height 42", "the message is recorded");
  BOOST_CHECK_MESSAGE(shutdowns == 1, "fatalError requested exactly one clean shutdown via the hook");
}

BOOST_AUTO_TEST_CASE(fatal_without_hook_latches_only) {
  KernelNotifications n;
  n.fatalError(Untranslated("boom"));
  BOOST_CHECK_MESSAGE(n.HadFatalError(), "latched even with no shutdown hook");
  BOOST_CHECK_MESSAGE(n.FatalMessage() == "boom", "message recorded with no hook");
}

BOOST_AUTO_TEST_SUITE_END()
