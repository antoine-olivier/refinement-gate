# RefinementGate — Ephemeral Isolated TCB Runner (§4bis invariant 1)
# Run with:
#   docker run --rm --network=none --read-only --cap-drop=ALL \
#     --pids-limit=256 --memory=4g --cpus=2 \
#     --tmpfs /tmp:rw,nosuid,size=512m \
#     -v /path/to/exported-trees:/work:ro \
#     refinement-gate:v0.2.0 bench --dir /work --trust-level isolated_tcb
# IMPORTANT: Never mount the Ed25519 signing private key into this container.

FROM rust:1.98-bookworm AS builder
WORKDIR /src
COPY Cargo.toml Cargo.lock ./
COPY src ./src
COPY tests ./tests
RUN cargo build --release --locked

FROM rust:1.98-bookworm AS nanoda_builder
WORKDIR /nanoda
COPY vendor-nanoda/Cargo.toml vendor-nanoda/Cargo.lock vendor-nanoda/README.md ./
COPY vendor-nanoda/src ./src
RUN cargo build --release --locked --bin nanoda_bin

FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates \
      curl \
      git \
      golang-go \
      openjdk-17-jre-headless \
      z3 \
    && mkdir -p /opt/tla \
    && curl -fsSL -o /opt/tla/tla2tools.jar https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar \
    && echo "b6cd3c359d6b9f5ee8af6699fb8e0e87606cbbff644954fbe79fd8f4b68da6f7  /opt/tla/tla2tools.jar" | sha256sum -c - \
    && apt-get purge -y --auto-remove curl \
    && rm -rf /var/lib/apt/lists/* \
    && useradd --system --create-home --shell /usr/sbin/nologin rgate

# Copy only the compiled binaries (no source/keys).
COPY --from=builder /src/target/release/refinement-gate /usr/local/bin/refinement-gate
COPY --from=nanoda_builder /nanoda/target/release/nanoda_bin /usr/local/bin/nanoda_bin
USER rgate
WORKDIR /work
ENTRYPOINT ["/usr/local/bin/refinement-gate"]
