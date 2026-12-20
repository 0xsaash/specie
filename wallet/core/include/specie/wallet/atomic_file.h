// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Durable, all-or-nothing file writes: write temp file, fsync it, atomic rename, fsync the directory.
// This is the only durable mutation in the signing path, so crash-injection tests target it.
// Also provides file reads that distinguish an absent file from an unreadable one.

#ifndef SPECIE_WALLET_ATOMIC_FILE_H
#define SPECIE_WALLET_ATOMIC_FILE_H

#include <cstdint>
#include <functional>
#include <string>
#include <vector>

namespace specie::wallet {

// Test-only hook called before and after rename, and before directory sync ("pre_dirsync").
using CrashHook = std::function<void(const char* point)>;
void set_crash_hook(CrashHook h);
void clear_crash_hook();

// Atomically replaces path with bytes; throws std::runtime_error on IO error.
void atomic_write(const std::string& path, const std::vector<uint8_t>& bytes);

// Persist changes to the entries of an existing directory.
void sync_directory(const std::string& path);

// Reads the whole file into out; false if it cannot be read as a plain file.
bool read_file(const std::string& path, std::vector<uint8_t>& out);

// Loaders of one-time-key state must fail closed on Unreadable (symlink, EACCES, EIO);
// treating it as fresh would reset key state and allow one-time-key reuse.
// Why a read failed: Absent is only a missing file; anything else is Unreadable.
enum class ReadStatus { Ok, Absent, Unreadable };
// Reads the file and reports Ok, Absent (ENOENT only) or Unreadable.
ReadStatus read_file_status(const std::string& path, std::vector<uint8_t>& out);

}

#endif
