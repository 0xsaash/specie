# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Build rules for the anchoring command-line tools.
# Defines specie-anchorscan, specie-anchorsim, specie-anchorpublish, specie-anchord,
# specie-anchorpublishd and specie-esplora-check. Each links the specie_anchor library and the
#     vendored
# bitcoin_shell; anchord and esplora-check also link the curl transport.

add_executable(specie-anchorscan
               ${PROJECT_SOURCE_DIR}/node/src/anchor/tool/anchorscan.cpp)
target_include_directories(
  specie-anchorscan
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
target_link_libraries(specie-anchorscan PRIVATE specie_anchor bitcoin_shell)

add_executable(specie-anchorsim
               ${PROJECT_SOURCE_DIR}/node/src/anchor/tool/anchorsim.cpp)
target_include_directories(
  specie-anchorsim
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
target_link_libraries(specie-anchorsim PRIVATE specie_anchor bitcoin_shell)

add_executable(specie-anchorpublish
               ${PROJECT_SOURCE_DIR}/node/src/anchor/tool/anchorpublish.cpp)
target_include_directories(
  specie-anchorpublish
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
target_link_libraries(specie-anchorpublish PRIVATE specie_anchor bitcoin_shell)

add_executable(specie-anchord
               ${PROJECT_SOURCE_DIR}/node/src/anchor/tool/anchord.cpp)
target_include_directories(
  specie-anchord
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
target_link_libraries(specie-anchord PRIVATE specie_anchor specie_anchor_curl
                                             bitcoin_shell)

add_executable(specie-anchorpublishd
               ${PROJECT_SOURCE_DIR}/node/src/anchor/tool/anchorpublishd.cpp)
target_include_directories(
  specie-anchorpublishd
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
target_link_libraries(specie-anchorpublishd PRIVATE specie_anchor bitcoin_shell)

add_executable(specie-esplora-check
               ${PROJECT_SOURCE_DIR}/node/src/anchor/tool/esplora_check.cpp)
target_include_directories(
  specie-esplora-check
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
target_link_libraries(specie-esplora-check
                      PRIVATE specie_anchor specie_anchor_curl bitcoin_shell)
