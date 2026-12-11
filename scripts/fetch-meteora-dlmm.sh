#!/usr/bin/env bash
# Fetches the live Meteora DLMM program (LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo) from mainnet into
# tests/fixtures/ for the real-Meteora ZAPPOL01 suites, and pins it: the tests run only against the exact bytes
# recorded here. The binary is Meteora's and is not committed. Needs curl, jq, base64 and sha256sum; set
# SOLANA_RPC_URL for an endpoint other than the public one.
set -euo pipefail
cd "$(dirname "$0")/.."
OUT=tests/fixtures/meteora_dlmm_mainnet.so
PIN=d296c6771cec945601027613ca637c1be6721044c5859009d41c453477844c1f   # deployed slot 423977638, 2,229,776 bytes
RPC=${SOLANA_RPC_URL:-https://api.mainnet-beta.solana.com}
if [ -f "$OUT" ] && [ "$(sha256sum "$OUT" | cut -d' ' -f1)" = "$PIN" ]; then echo "ok $OUT (cached)"; exit 0; fi
rpc() { curl -sSf --retry 4 --retry-delay 3 -H 'Content-Type: application/json' -d "$1" "$RPC"; }
pd=$(rpc '{"jsonrpc":"2.0","id":1,"method":"getAccountInfo","params":["LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo",{"encoding":"jsonParsed"}]}' |
  jq -r '.result.value.data.parsed.info.programData')
[ -n "$pd" ] && [ "$pd" != null ] || { echo "could not read the program account" >&2; exit 1; }
# ProgramData = 45-byte header (slot, upgrade authority) + the ELF; `solana program dump` writes the same bytes.
rpc "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getAccountInfo\",\"params\":[\"$pd\",{\"encoding\":\"base64\",\"dataSlice\":{\"offset\":45,\"length\":2229776}}]}" |
  jq -r '.result.value.data[0]' | base64 -d > "$OUT.tmp"
got=$(sha256sum "$OUT.tmp" | cut -d' ' -f1)
if [ "$got" != "$PIN" ]; then
  rm -f "$OUT.tmp"
  echo "Meteora DLMM on mainnet differs from the pin: $got (pinned $PIN). Re-run the suites and update the pin deliberately." >&2
  exit 1
fi
mv "$OUT.tmp" "$OUT"
echo "ok $OUT $got"
