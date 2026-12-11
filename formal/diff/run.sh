#!/usr/bin/env bash
# Lean-vs-Rust differential test: emit vectors from the Lean models, recompute them with the
# verbatim Rust functions extracted from program*/src/lib.rs, fail on any mismatch.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build verify-vectors >/dev/null
lake exe verify-vectors > .lake/vectors.txt
cargo run --quiet --release --manifest-path diff/Cargo.toml -- .lake/vectors.txt
