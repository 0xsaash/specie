// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implements CurlGet: an HTTP(S) GET that runs curl as a subprocess, used for the Esplora source.
// Public Esplora is HTTPS, which the plain-HTTP client cannot do.
// curl is started with fork and execvp on an argv array, never through a shell, because the URL
// embeds values taken from a possibly malicious Esplora response.

#include "anchor/curl_fetch.h"

#include <cerrno>
#include <cstddef>
#include <stdexcept>
#include <string>
#include <sys/wait.h>
#include <unistd.h>

namespace specie::anchor {

std::string CurlGet(const std::string& url) {
  int fds[2];
  if (pipe(fds) != 0)
    throw std::runtime_error("pipe() failed");
  const pid_t pid = fork();
  if (pid < 0) {
    close(fds[0]);
    close(fds[1]);
    throw std::runtime_error("fork() failed");
  }
  if (pid == 0) {
    close(fds[0]);
    if (dup2(fds[1], STDOUT_FILENO) < 0)
      _exit(127);
    close(fds[1]);
    // No shell is involved, so URL contents cannot inject commands; '--' stops a URL starting
    // with '-' from being read as an option.
    const char* args[] = {"curl", "-sf", "--max-time", "30", "--", url.c_str(), nullptr};
    execvp("curl", const_cast<char* const*>(args));
    _exit(127);
  }
  close(fds[1]);
  // Caps the body: --max-time bounds duration, not size. Keep draining past the cap so curl
  // does not block on write; then reap it and fail.
  constexpr size_t kMaxResponse = 16u << 20;
  std::string out;
  char buf[8192];
  ssize_t n;
  bool overflowed = false;
  while ((n = read(fds[0], buf, sizeof(buf))) > 0) {
    if (!overflowed && out.size() + static_cast<size_t>(n) > kMaxResponse)
      overflowed = true;
    if (!overflowed)
      out.append(buf, static_cast<size_t>(n));
  }
  close(fds[0]);
  int status = 0;
  while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {
  }
  if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
    throw std::runtime_error("curl GET failed: " + url);
  if (overflowed)
    throw std::runtime_error("curl GET response exceeded " + std::to_string(kMaxResponse) +
                             " bytes (source is not serving what we asked for): " + url);
  return out;
}

}
