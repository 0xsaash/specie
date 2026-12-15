# utf8proc (vendored)

Upstream: https://github.com/JuliaStrings/utf8proc
Version:  v2.11.3
Commit:   e5e799221b45bbb90f5fdc5c69b6b8dfbf017e78
License:  MIT-like + Unicode data license (see LICENSE.md)

Used ONLY by wallet/core (bip39.cpp) to NFKD-normalize the BIP39 mnemonic + passphrase
before PBKDF2 (spec compliance; cross-platform seed reproducibility for non-ASCII passphrases).

Vendored files (verbatim, unmodified): utf8proc.c, utf8proc.h, utf8proc_data.c, LICENSE.md.
To re-vendor: git clone --branch <tag> https://github.com/JuliaStrings/utf8proc && copy the 4 files.
