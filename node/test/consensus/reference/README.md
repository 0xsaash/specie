# C++ consensus reference checks

These standalone checks exercise the production headers in `node/consensus/` and compare selected rules with the shared `conformance/` vectors. Run them from the repository root with `make -C node/consensus check`. The separate Boost suites use `make -C node/consensus test`; LevelDB engine checks use `make -C node/consensus check-engines`.

`node/consensus/Makefile` compiles these sources while keeping `node/consensus/` as its working directory. Relative vector paths in the harnesses therefore continue to resolve from that directory.
