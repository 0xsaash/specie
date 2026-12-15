// Copyright (c) The Bitcoin Core developers
// Distributed under the MIT software license, see the accompanying
// file COPYING or https://opensource.org/license/mit/.
// Builds the copyright and license text shown by the node's version and help output.
// CopyrightHolders always keeps the Bitcoin Core attribution, even if the configured holders omit it.
// LicenseInfo assembles the full notice: copyright line, project blurb, and MIT license pointer.

#include <bitcoin-build-config.h> // IWYU pragma: keep

#include <common/license_info.h>

#include <tinyformat.h>
#include <util/translation.h>

#include <string>

// Returns the copyright holder lines prefixed with strPrefix, always crediting Bitcoin Core.
std::string CopyrightHolders(const std::string& strPrefix)
{
    const auto copyright_devs = strprintf(_(COPYRIGHT_HOLDERS), COPYRIGHT_HOLDERS_SUBSTITUTION).translated;
    std::string strCopyrightHolders = strPrefix + copyright_devs;

    // Make sure Bitcoin Core copyright is not removed by accident
    if (copyright_devs.find("Bitcoin Core") == std::string::npos) {
        strCopyrightHolders += "\n" + strPrefix + "The Bitcoin Core developers";
    }
    return strCopyrightHolders;
}

// Returns the full license and copyright notice text.
std::string LicenseInfo()
{
    std::string project_info = strprintf(_("Please contribute if you find %s useful."), CLIENT_NAME).translated;
    const std::string homepage{CLIENT_URL};
    if (!homepage.empty()) {
        project_info += " " + strprintf(_("Visit %s for further information about the software."), homepage).translated;
    }

    return CopyrightHolders(strprintf(_("Copyright (C) %i-%i"), 2009, COPYRIGHT_YEAR).translated + " ") +
           "\n\n" + project_info + "\n\n" +
           _("This is experimental software.") + "\n" +
           strprintf(_("Distributed under the MIT software license, see the accompanying file %s or %s"), "COPYING", "<https://opensource.org/license/MIT>").translated +
           "\n";
}
