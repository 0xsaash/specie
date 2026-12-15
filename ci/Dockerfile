# Reference build environment: Ubuntu 22.04 with the dependencies from ci/install_deps.sh. The
# formal group needs the whole repository, so run it inside the container instead.
# The reference verifier in docs/spec/verifier-profile.json was built in this environment.
#
#   docker build -f ci/Dockerfile -t specie-build .                     # build group only
#   docker build -f ci/Dockerfile --build-arg DEPS="build docs ui" -t specie-build .
#   docker run --rm -it -v "$PWD":/src -w /src specie-build
FROM ubuntu:22.04@sha256:b000e69a50ff940390233025e7a337fb8469b509e2334fa4d018ac30f3e18cdb

ARG DEPS=build
RUN apt-get update \
 && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends ca-certificates git \
 && rm -rf /var/lib/apt/lists/*
COPY rust-toolchain.toml /opt/specie-deps/rust-toolchain.toml
COPY ci/install_deps.sh /opt/specie-deps/ci/install_deps.sh
RUN bash /opt/specie-deps/ci/install_deps.sh $DEPS && rm -rf /var/lib/apt/lists/*

ENV PATH=/root/.cargo/bin:/root/.local/specie-node/node-v24.24.0-linux-x64/bin:$PATH \
    CC=gcc-13 CXX=g++-13
WORKDIR /src
