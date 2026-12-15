// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Defines the G_TRANSLATION_FUN global that the vendored Bitcoin shell leaves extern
// (util/translation.h) for each binary to supply. Specie is a headless node with no i18n, so it is
// null and translated literals return the original string.
// The symbol is referenced by the networking library, so this file is compiled into both the net and
// chainstate libraries; GNU ld only pulls an archive member that resolves an undefined symbol.
// The definition is weak so the copies coalesce and a binary's own strong definition overrides it.
// TranslateFn is re-declared here instead of including util/translation.h, which pulls util/check.h,
// and that header does not compile under NDEBUG.

#include <functional>
#include <string>

using TranslateFn = std::function<std::string(const char*)>;
// extern gives external linkage (a namespace-scope const is internal); weak must be on this
// declaration, and the definition below inherits it.
extern const TranslateFn G_TRANSLATION_FUN __attribute__((weak));
const TranslateFn G_TRANSLATION_FUN{nullptr};
