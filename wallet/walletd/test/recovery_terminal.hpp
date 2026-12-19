// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A real foreground terminal for the recovery RPC tests.
#pragma once
#include <algorithm>
#include <cstdlib>
#include <fcntl.h>
#include <poll.h>
#include <stdexcept>
#include <string>
#include <sys/ioctl.h>
#include <termios.h>
#include <unistd.h>

struct Terminal {
  int master = posix_openpt(O_RDWR | O_NOCTTY);
  int slave = -1;
  Terminal() {
    if (master < 0 || grantpt(master) < 0 || unlockpt(master) < 0 || !ptsname(master))
      throw std::runtime_error("could not create the test terminal");
    slave = open(ptsname(master), O_RDWR | O_NOCTTY);
    if (slave < 0 || ioctl(slave, TIOCSCTTY, 0) < 0 || tcsetpgrp(slave, getpgrp()) < 0)
      throw std::runtime_error("could not acquire the test terminal");
  }
  ~Terminal() {
    close(slave);
    close(master);
  }
  std::string prompt() const {
    std::string text;
    while (!text.ends_with("Decision> ")) {
      pollfd fd{master, POLLIN, 0};
      if (poll(&fd, 1, 4000) <= 0)
        throw std::runtime_error("timed out waiting for the terminal review");
      char buf[4096];
      auto n = read(master, buf, sizeof(buf));
      if (n <= 0)
        throw std::runtime_error("could not read the terminal review");
      text.append(buf, size_t(n));
    }
    std::erase(text, '\r');
    return text;
  }
  void answer(const std::string& line) const {
    if (write(master, line.data(), line.size()) != ssize_t(line.size()))
      throw std::runtime_error("could not answer terminal review");
  }
};
