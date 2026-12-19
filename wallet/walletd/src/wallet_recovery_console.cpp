// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Present the daemon's own recovery quote and collect one decision outside the RPC channel.
#include "wallet_recovery_review.hpp"
#include "real_chain_client.hpp"
#include "specie/wallet/leaf_cursor.h"

#include <crypto/hex_base.h>
#include <sodium.h>
#include <univalue.h>

#include <array>
#include <cerrno>
#include <chrono>
#include <csignal>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <stdexcept>
#include <string_view>
#include <termios.h>
#include <unistd.h>

namespace specie::walletd {
namespace {
bool foreground_terminal(int fd) {
  termios settings{};
  return tcgetpgrp(fd) == getpgrp() && tcgetattr(fd, &settings) == 0 && (settings.c_lflag & ICANON);
}

// Losing the foreground during a read or a flush must not suspend the wallet daemon.
class JobControlMask {
  sigset_t previous_;

public:
  JobControlMask() {
    sigset_t blocked;
    sigemptyset(&blocked);
    sigaddset(&blocked, SIGTTIN);
    sigaddset(&blocked, SIGTTOU);
    if (pthread_sigmask(SIG_BLOCK, &blocked, &previous_) != 0)
      throw std::runtime_error("RECOVERY_CONSOLE_REQUIRED: cannot read the operator terminal");
  }
  ~JobControlMask() { pthread_sigmask(SIG_SETMASK, &previous_, nullptr); }
};
}

RecoveryConsole::RecoveryConsole() : fd_(open("/dev/tty", O_RDWR | O_CLOEXEC | O_NOCTTY | O_NONBLOCK)) {
  if (fd_ >= 0 && foreground_terminal(fd_))
    return;
  if (fd_ >= 0)
    close(fd_);
  throw std::runtime_error("RECOVERY_CONSOLE_REQUIRED: start walletd in the foreground on the operator's terminal");
}

RecoveryConsole::~RecoveryConsole() {
  close(fd_);
}

void RecoveryConsole::require_current(uint64_t session) const {
  if (session != this->session() || node_io_abort_requested())
    throw std::runtime_error("RECOVERY_REVIEW_CANCELLED: the wallet session ended");
}

std::string RecoveryConsole::prompt(const std::string& message,
                                    const std::string& first,
                                    const std::string& second,
                                    uint64_t session) {
  std::unique_lock lock(prompt_, std::try_to_lock);
  if (!lock.owns_lock())
    throw std::runtime_error("RECOVERY_REVIEW_BUSY: another recovery review is on the operator terminal");
  JobControlMask mask;
  const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(90);
  auto wait_ready = [&](short events) {
    for (;;) {
      require_current(session);
      if (!foreground_terminal(fd_))
        throw std::runtime_error("RECOVERY_CONSOLE_REQUIRED: the operator terminal is no longer in the foreground");
      if (std::chrono::steady_clock::now() >= deadline)
        throw std::runtime_error("RECOVERY_REVIEW_CANCELLED: the terminal review timed out");
      pollfd descriptor{fd_, events, 0};
      const auto n = poll(&descriptor, 1, 150);
      if (n < 0 && errno == EINTR)
        continue;
      if (n < 0 || descriptor.revents & (POLLERR | POLLHUP | POLLNVAL))
        throw std::runtime_error("RECOVERY_REVIEW_CANCELLED: the operator terminal disconnected");
      if (descriptor.revents & events)
        return;
    }
  };
  auto display = [&](std::string_view text) {
    while (!text.empty()) {
      wait_ready(POLLOUT);
      const auto n = write(fd_, text.data(), text.size());
      if (n < 0 && (errno == EINTR || errno == EAGAIN))
        continue;
      if (n <= 0)
        throw std::runtime_error("RECOVERY_REVIEW_CANCELLED: could not display the full quote");
      text.remove_prefix(size_t(n));
    }
  };

  if (sodium_init() < 0)
    throw std::runtime_error("RECOVERY_CONSOLE_REQUIRED: cannot initialize the terminal challenge");
  const auto discard_input = [&] {
    int rc;
    do {
      rc = tcflush(fd_, TCIFLUSH);
    } while (rc < 0 && errno == EINTR);
    if (rc < 0)
      throw std::runtime_error("RECOVERY_REVIEW_CANCELLED: could not clear queued terminal input");
  };
  display(message);
  // Discard queued input and use a new code even when repeating the same quote.
  std::array<unsigned char, 4> nonce;
  randombytes_buf(nonce.data(), nonce.size());
  const auto code = HexStr(nonce);
  wait_ready(POLLOUT);
  discard_input();
  const std::string choices = first + " " + code + (second.empty() ? "" : " or " + second + " " + code);
  display("Enter " + choices + "\nDecision> ");
  std::array<char, 64> reply;
  ssize_t n;
  do {
    wait_ready(POLLIN);
    n = read(fd_, reply.data(), reply.size());
  } while (n < 0 && (errno == EINTR || errno == EAGAIN));
  const int read_error = errno;
  require_current(session);
  if (n < 0 && read_error == EIO)
    throw std::runtime_error("RECOVERY_CONSOLE_REQUIRED: the operator terminal is unavailable");
  if (n <= 0)
    throw std::runtime_error("RECOVERY_REVIEW_CANCELLED: the terminal input ended");
  const std::string_view line(reply.data(), size_t(n));
  if (size_t(n) == reply.size() && !line.ends_with('\n'))
    discard_input();
  if (line == first + " " + code + "\n")
    return first;
  if (!second.empty() && line == second + " " + code + "\n")
    return second;
  throw std::runtime_error("RECOVERY_REVIEW_DECLINED: the operator did not confirm this quote");
}
std::string RecoveryConsole::review(const UniValue& quote, uint64_t session) {
  const bool prior = quote["account_recovery_observed"].get_bool();
  std::string message = "\nRecovery sweep review\n" + quote.write(2) + "\n";
  message += "Verify independent control of every receiving address and check each minimum amount and the fee.\n"
             "Review the recorded payments first. Cancel to replay an eligible original payment with rebroadcast.\n"
             "A lost device may have reserved a recovery leaf that the chain and backup cannot show. "
             "A blind repeat can reuse that leaf and put funds at risk.\n";
  message += prior ? "This account has evidence of earlier recovery. Only a warned repeat can be reviewed here.\n"
                   : "Choose FIRST only if you know this seed has had no previous or concurrent recovery.\n";
  message += "Choose REPEAT to acknowledge the risk after losing a recovery device. Any other answer cancels.\n";
  return prompt(message, prior ? "REPEAT" : "FIRST", prior ? "" : "REPEAT", session) == "FIRST" ? "first_recovery"
                                                                                                : "blind_repeat";
}

wallet::RecoveryApproval RecoveryConsole::confirm_spend(const wallet::BindOnceSigner* signer,
                                                        wallet::RecoveryUse use,
                                                        const UniValue& quote,
                                                        const wallet::Tx& tx,
                                                        const wallet::Hash& digest,
                                                        uint64_t tip,
                                                        const wallet::RecoveryHash& request,
                                                        uint64_t session) {
  if (use == wallet::RecoveryUse::Unverified)
    throw std::runtime_error(
        "RECOVERY_JOURNAL_UNVERIFIED: replay recorded batches or restore an intact recovery journal");
  const bool blind = use == wallet::RecoveryUse::BlindRepeat;
  const auto action = blind ? "REPEAT" : (use == wallet::RecoveryUse::First ? "FIRST" : "RESUME");
  const int64_t known = quote["known_recovery_leaves"].isNum() ? quote["known_recovery_leaves"].getInt<int64_t>() : 0;
  const int64_t band = int64_t(wallet::LEAF_CAPACITY - wallet::DISASTER_LEAF_BEGIN);
  const int64_t remaining = std::max<int64_t>(0, band - known);
  std::string message =
      "\nSign and broadcast this recovery sweep\n" + quote.write(2) + "\nTransaction " + HexStr(digest) + "\n";
  message += "Verify each destination and amount on the independent receiving wallet.\n";
  if (blind) {
    message += "WARNING: prior disaster-recovery evidence exists without a matching local recovery journal.\n"
               "Review recorded payments first and cancel to replay any eligible batch with rebroadcast.\n"
               "Drawing a fresh random leaf from the remaining " +
               std::to_string(remaining) +
               " disaster leaves carries collision risk against any unpublished leaf from a lost recovery device.\n"
               "Choose REPEAT only to acknowledge that risk and sign a fresh batch; any other answer cancels.\n";
  } else {
    message +=
        use == wallet::RecoveryUse::First
            ? "Confirm FIRST only if this seed has had no previous or concurrent disaster recovery.\n"
            : "RESUME continues this installation's verified reservation journal. Review the recorded payments first.\n";
    message += "If a prior recovery device was lost mid-sweep, choose REPEAT to acknowledge unseen-leaf collision risk "
               "(drawing uniformly from " +
               std::to_string(remaining) + " remaining disaster leaves).\n";
  }
  const auto chosen = prompt(message, action, blind ? "" : "REPEAT", session);
  const auto approved = chosen == "REPEAT" ? wallet::RecoveryUse::BlindRepeat : use;
  return confirmed(signer, approved, tx, digest, tip, request);
}

void RecoveryConsole::confirm_destination(const std::string& network,
                                          uint32_t account,
                                          const std::string& address,
                                          uint64_t session) {
  const auto message =
      "\nPrepare a recovery-only installation on " + network + ", account " + std::to_string(account) +
      ".\nFixed destination for every evacuation batch and account of this seed:\n" + address +
      "\nVerify this full address on the independently backed-up receiving wallet. "
      "Ordinary signing for this seed will be disabled here. Each spending batch needs a separate review.\n";
  prompt(message, "PIN", "", session);
}

}
