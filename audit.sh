#!/usr/bin/env bash
# One-command replay of everything zaplabs.io/verify claims.
#   1. Lean 4 proofs: build, forbidden-token scan, #print axioms audit   (formal/audit.sh)
#   2. Lean-vs-Rust differential test on the verbatim Rust functions     (formal/diff/run.sh)
#   3. LiteSVM exploit suites against the compiled sBPF binaries         (bun test tests/)
#   4. Directory: hashes, sBPF flags, theorem lists, counts, mainnet     (verify-directory.sh --onchain)
# Needs elan (Lean), cargo, bun, jq, readelf, curl. Pass --offline to skip the mainnet reads.
set -euo pipefail
cd "$(dirname "$0")"

echo "== 1/4 Lean proofs"
(cd formal && ./audit.sh)
echo "== 2/4 differential test"
(cd formal && ./diff/run.sh)
echo "== 3/4 LiteSVM suites"
[ -d node_modules ] || bun install --ignore-scripts   # bigint-buffer native build crashes bun; the JS fallback is used
bun test tests/
echo "== 4/4 directory"
if [ "${1:-}" = "--offline" ]; then ./verify-directory.sh; else ./verify-directory.sh --onchain; fi
echo "ALL CHECKS PASSED"
