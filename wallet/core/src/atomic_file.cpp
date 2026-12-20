// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Crash-safe file writes and symlink-refusing reads for wallet state files.
// atomic_write writes a uniquely named temp file, fsyncs it, renames it over the target and fsyncs
// the directory, so a reader sees either the old or the new contents, even across power loss.
// A crash hook lets tests stop the process between the durable steps.

#include "specie/wallet/atomic_file.h"

#include <fcntl.h>
#include <unistd.h>

#include <atomic>
#include <cerrno>
#include <cstring>
#include <stdexcept>

namespace specie::wallet {

namespace {
CrashHook g_hook;

std::string dirname_of(const std::string& path) {
  auto slash = path.find_last_of('/');
  return slash == std::string::npos ? std::string(".") : path.substr(0, slash);
}

void fire(const char* point) {
  if (g_hook)
    g_hook(point);
}

[[noreturn]] void fail(const char* what) {
  throw std::runtime_error(std::string("atomic_file: ") + what + ": " + std::strerror(errno));
}

// macOS fsync can return while the write is still in the device cache.
void flush_and_close(int fd, const char* operation) {
  int rc;
  do {
#ifdef __APPLE__
    rc = ::fcntl(fd, F_FULLFSYNC);
#else
    rc = ::fsync(fd);
#endif
  } while (rc < 0 && errno == EINTR);
  const int sync_error = errno;
  const int closed = ::close(fd);
  if (rc < 0) {
    errno = sync_error;
    fail(operation);
  }
  if (closed != 0)
    fail("close");
}
}

// Installs a test hook called at named points inside atomic_write.
void set_crash_hook(CrashHook h) {
  g_hook = std::move(h);
}
void clear_crash_hook() {
  g_hook = nullptr;
}

// Durably replaces the file at path with bytes; throws on any I/O failure.
void atomic_write(const std::string& path, const std::vector<uint8_t>& bytes) {
  static std::atomic<uint64_t> seq{0};
  const std::string tmp = path + ".tmp." + std::to_string(uint64_t(::getpid())) + "." + std::to_string(++seq);

  // The temp file is created fresh with O_EXCL|O_NOFOLLOW so a planted symlink is never followed.
  ::unlink(tmp.c_str());
  int fd = ::open(tmp.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0600);
  if (fd < 0)
    fail("open temp");
  struct TemporaryFile {
    const std::string& path;
    bool pending = true;
    ~TemporaryFile() {
      if (pending)
        ::unlink(path.c_str());
    }
  } cleanup{tmp};
  size_t off = 0;
  while (off < bytes.size()) {
    ssize_t n = ::write(fd, bytes.data() + off, bytes.size() - off);
    if (n < 0 && errno == EINTR)
      continue;
    if (n <= 0) {
      const int error = n < 0 ? errno : EIO;
      ::close(fd);
      errno = error;
      fail("write temp");
    }
    off += size_t(n);
  }
  flush_and_close(fd, "flush temp");

  fire("pre_rename");
  if (::rename(tmp.c_str(), path.c_str()) != 0)
    fail("rename");
  cleanup.pending = false;
  fire("post_rename");

  sync_directory(dirname_of(path));
}

void sync_directory(const std::string& path) {
  fire("pre_dirsync");
  int dfd = ::open(path.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  if (dfd < 0)
    fail("open dir");
  flush_and_close(dfd, "flush dir");
}

// Reads a regular file, distinguishing a missing file from one that cannot be read.
ReadStatus read_file_status(const std::string& path, std::vector<uint8_t>& out) {
  // Only ENOENT means absent; any other failure is Unreadable so callers fail closed instead of
  // rebuilding one-time-key state over something the wallet did not write.
  int fd = ::open(path.c_str(), O_RDONLY | O_NOFOLLOW);
  if (fd < 0)
    return errno == ENOENT ? ReadStatus::Absent : ReadStatus::Unreadable;
  out.clear();
  uint8_t buf[4096];
  for (;;) {
    ssize_t n = ::read(fd, buf, sizeof(buf));
    if (n < 0) {
      ::close(fd);
      fail("read");
    }
    if (n == 0)
      break;
    out.insert(out.end(), buf, buf + n);
  }
  ::close(fd);
  return ReadStatus::Ok;
}

// Reads a file into out and returns true only when it was read successfully.
bool read_file(const std::string& path, std::vector<uint8_t>& out) {
  return read_file_status(path, out) == ReadStatus::Ok;
}

}
