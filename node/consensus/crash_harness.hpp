// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Crash-injection helper shared by the disk and crash tests of the coin-state engines.
// fork_then_kill runs body(die) in a forked child; body calls die() as its last statement, so the
// SIGKILL lands while the engine and its leveldb handle are still open, modelling power loss with no
// destructor or DB close. A body that returns without calling die() is a harness failure.
// leveldb is not fork-safe: the child has no background compaction thread and can inherit a locked
// mutex, so it can hang. A watchdog kills a child that outlives its deadline and forks again. The
// killed child may have run any prefix of the body, including durable commits, so a retry runs
// against that store; a body whose retry from such a prefix cannot reach the expected state makes
// the caller's postcondition check fail rather than pass.
// After max_attempts failures it returns false, so a hang becomes a bounded test failure.
#pragma once

#include <sys/wait.h>
#include <unistd.h>

#include <csignal>
#include <cstdio>
#include <ctime>

[[noreturn]] inline void crash_harness_die() {
  raise(SIGKILL);
  _exit(4);
}

// Runs body(die) in a child; true if the child died by SIGKILL, false otherwise or after bounded retries.
template <class F> static bool fork_then_kill(F&& body, int timeout_s = 15, int max_attempts = 10) {
  for (int attempt = 0; attempt < max_attempts; attempt++) {
    fflush(nullptr);
    pid_t pid = fork();
    if (pid == 0) {
      body(crash_harness_die);
      _exit(3);
    }
    time_t deadline = time(nullptr) + timeout_s;
    int st = 0;
    for (;;) {
      pid_t r = waitpid(pid, &st, WNOHANG);
      if (r == pid) {
        if (WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL)
          return true;
        fprintf(stderr,
                "  [crash-harness] child did not die by SIGKILL (exit %d, signal %d)\n",
                WIFEXITED(st) ? WEXITSTATUS(st) : -1,
                WIFSIGNALED(st) ? WTERMSIG(st) : 0);
        return false;
      }
      if (time(nullptr) >= deadline) {
        kill(pid, SIGKILL);
        waitpid(pid, &st, 0);
        fprintf(stderr,
                "  [crash-harness] child hung past %ds; re-forking (attempt %d/%d)\n",
                timeout_s,
                attempt + 1,
                max_attempts);
        break;
      }
      struct timespec ts{0, 5'000'000};
      nanosleep(&ts, nullptr);
    }
  }
  fprintf(stderr, "  [crash-harness] child kept hanging after %d attempts\n", max_attempts);
  return false;
}
