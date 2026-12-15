# specie-miner: standalone multi-threaded CPU miner. It reuses the node's proof-of-work hash and
# JSON-RPC client, so it is built after node/.
find_package(Threads REQUIRED)

set(SPECIE_MINER_SHELL_INCLUDES
    ${PROJECT_SOURCE_DIR}/node/src
    ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
    ${BS_GEN}
    ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)

add_library(specie_miner_core STATIC ${CMAKE_CURRENT_SOURCE_DIR}/src/miner_core.cpp)
target_include_directories(specie_miner_core PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/src ${SPECIE_MINER_SHELL_INCLUDES})
target_link_libraries(specie_miner_core PUBLIC specie_consensus Threads::Threads)
target_compile_options(specie_miner_core PRIVATE -UNDEBUG)

add_executable(specie-miner ${CMAKE_CURRENT_SOURCE_DIR}/src/specie_miner.cpp)
target_link_libraries(specie-miner PRIVATE specie_miner_core)
target_compile_options(specie-miner PRIVATE -UNDEBUG)
