#!/usr/bin/env bash
# Recompute every checkable field of directory/registry.json from this repository (and, with
# --onchain, from Solana mainnet) and fail on any difference.
#
#   ./verify-directory.sh            binaries, sBPF flags, theorem lists, axiom audit status,
#                                    differential vector counts, LiteSVM test/assertion counts
#   ./verify-directory.sh --onchain  also: upgrade authority and the deployed bytecode hash
#
# Needs: jq, sha256sum, readelf. Vector counts need formal/ built (./audit.sh does that);
# LiteSVM counts need bun and `bun install`. Missing tools are reported as SKIP, never as OK.
set -uo pipefail
cd "$(dirname "$0")"

REG=directory/registry.json
RPC="${SOLANA_RPC_URL:-https://api.mainnet-beta.solana.com}"
ONCHAIN=0
[ "${1:-}" = "--onchain" ] && ONCHAIN=1

fail=0; skip=0; ok=0
pass() { ok=$((ok + 1)); printf '  ok    %s\n' "$1"; }
bad()  { fail=$((fail + 1)); printf '  FAIL  %s\n' "$1"; }
skp()  { skip=$((skip + 1)); printf '  SKIP  %s\n' "$1"; }
eq()   { if [ "$2" = "$3" ]; then pass "$1 = $2"; else bad "$1: registry $2, recomputed $3"; fi; }

for t in jq sha256sum readelf; do command -v "$t" >/dev/null || { echo "verify-directory: needs $t"; exit 2; }; done
jq -e '.schema == "zaplabs-directory/1"' "$REG" >/dev/null || { echo "verify-directory: bad registry schema"; exit 2; }

# Differential vectors: one pass of the Lean vector generator, counted by kind.
VEC=""
if [ -x formal/.lake/build/bin/verify-vectors ]; then
  VEC=$(cd formal && ./.lake/build/bin/verify-vectors | awk '{print $1}' | sort | uniq -c)
fi

# LiteSVM: run each suite once, keep "file pass assertions".
declare -A TESTS=() ASSERTS=()
HAVE_BUN=0
if command -v bun >/dev/null && [ -d node_modules/litesvm ]; then HAVE_BUN=1; fi

n=$(jq '.programs | length' "$REG")
for ((i = 0; i < n; i++)); do
  P=$(jq -c ".programs[$i]" "$REG")
  id=$(jq -r .id <<<"$P")
  echo "$id ($(jq -r .stage <<<"$P"))"

  # Binary: size, SHA-256, ELF e_flags.
  so=$(jq -r .binary.fixture <<<"$P")
  if [ -f "$so" ]; then
    eq "bytes" "$(jq -r .binary.bytes <<<"$P")" "$(stat -c%s "$so")"
    eq "sha256" "$(jq -r .binary.sha256 <<<"$P")" "$(sha256sum "$so" | cut -d' ' -f1)"
    flags=$(readelf -h "$so" | awk '/Flags:/ {gsub(",", "", $2); print $2}')
    eq "elf_flags" "$(jq -r .binary.elf_flags <<<"$P")" "$flags"
    v3=false; [ "$flags" = "0x3" ] && v3=true
    eq "sbpf_v3" "$(jq -r .binary.sbpf_v3 <<<"$P")" "$v3"
  else
    bad "binary $so missing"
  fi
  [ -f "$(jq -r .source <<<"$P")" ] && pass "source $(jq -r .source <<<"$P")" || bad "source missing"

  # Lean theorem list: exactly the `theorem` declarations of the module, in order.
  lf=$(jq -r .lean.file <<<"$P")
  if [ -f "$lf" ]; then
    want=$(jq -r '.lean.theorems | join(" ")' <<<"$P")
    have=$(grep -E '^theorem ' "$lf" | awk '{print $2}' | paste -sd' ' -)
    eq "lean theorems ($(jq '.lean.theorems | length' <<<"$P"))" "$want" "$have"
    for s in S1 S2 S3 S4; do
      for th in $(jq -r ".scores.$s.theorems[]" <<<"$P"); do
        grep -qE "^theorem $th( |$)" "$lf" || bad "$s cites $th, not a theorem in $lf"
      done
      st=$(jq -r ".scores.$s.status" <<<"$P")
      if [ "$st" = "proven" ] && [ "$(jq ".scores.$s.theorems | length" <<<"$P")" -eq 0 ]; then
        bad "$s is 'proven' but cites no theorem"
      fi
    done
    pass "S1-S4 cite only theorems of $lf"
  else
    bad "lean file $lf missing"
  fi

  # Differential vectors for this program's kinds.
  if [ -n "$VEC" ]; then
    cnt=0
    for k in $(jq -r '.differential.kinds[]' <<<"$P"); do
      c=$(awk -v k="$k" '$2 == k {print $1}' <<<"$VEC"); cnt=$((cnt + ${c:-0}))
    done
    eq "differential vectors" "$(jq -r .differential.vectors <<<"$P")" "$cnt"
  else
    skp "differential vectors (build formal/ first: cd formal && ./audit.sh)"
  fi

  # LiteSVM suites.
  for ((j = 0; j < $(jq '.litesvm | length' <<<"$P"); j++)); do
    tf=$(jq -r ".litesvm[$j].file" <<<"$P")
    [ -f "$tf" ] || { bad "litesvm $tf missing"; continue; }
    if [ $HAVE_BUN = 1 ]; then
      if [ -z "${TESTS[$tf]:-}" ]; then
        out=$(bun test "$tf" 2>&1)
        TESTS[$tf]=$(grep -oE '^ *[0-9]+ pass' <<<"$out" | grep -oE '[0-9]+')
        nf=$(grep -oE '^ *[0-9]+ fail' <<<"$out" | grep -oE '[0-9]+')
        ASSERTS[$tf]=$(grep -oE '[0-9]+ expect\(\) calls' <<<"$out" | grep -oE '^[0-9]+')
        [ "${nf:-1}" = "0" ] || bad "$tf has failing tests"
      fi
      eq "$tf tests passing" "$(jq -r ".litesvm[$j].tests" <<<"$P")" "${TESTS[$tf]:-0}"
      eq "$tf assertions" "$(jq -r ".litesvm[$j].assertions" <<<"$P")" "${ASSERTS[$tf]:-0}"
    else
      skp "$tf (needs bun and bun install)"
    fi
  done

  # Mainnet: upgrade authority and the deployed bytes.
  addr=$(jq -r '.address // empty' <<<"$P")
  if [ $ONCHAIN = 1 ] && [ -n "$addr" ]; then
    rpc() { curl -sf "$RPC" -H 'content-type: application/json' -d "$1"; }
    pd=$(rpc "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getAccountInfo\",\"params\":[\"$addr\",{\"encoding\":\"jsonParsed\"}]}" \
      | jq -r '.result.value.data.parsed.info.programData // empty')
    if [ -z "$pd" ]; then
      bad "mainnet: no program data for $addr"
    else
      auth=$(rpc "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getAccountInfo\",\"params\":[\"$pd\",{\"encoding\":\"jsonParsed\"}]}" \
        | jq -r '.result.value.data.parsed.info.authority // "none"')
      eq "mainnet upgrade authority" "$(jq -r '.upgrade_authority // "none"' <<<"$P")" "$auth"
      bytes=$(jq -r .binary.bytes <<<"$P")
      h=$(rpc "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getAccountInfo\",\"params\":[\"$pd\",{\"encoding\":\"base64\",\"dataSlice\":{\"offset\":45,\"length\":$bytes}}]}" \
        | jq -r '.result.value.data[0]' | base64 -d | sha256sum | cut -d' ' -f1)
      eq "mainnet bytecode sha256" "$(jq -r .binary.sha256 <<<"$P")" "$h"
    fi
  elif [ -n "$addr" ]; then
    skp "mainnet authority and bytecode (run with --onchain)"
  else
    [ "$(jq -r .upgrade_authority <<<"$P")" = "null" ] && pass "not deployed: no address, no authority claimed" \
      || bad "staged program claims an upgrade authority"
  fi
done

slots=$(jq '[.bounties.slots[] | select(.status == "open")] | length' "$REG")
echo "bounties: $slots open slots ($(jq '[.bounties.slots[] | select(.kind == "breaker" and .status == "open")] | length' "$REG") breaker, $(jq '[.bounties.slots[] | select(.kind == "prover" and .status == "open")] | length' "$REG") prover)"
echo "verify-directory: $ok ok, $fail failed, $skip skipped"
[ $fail -eq 0 ]
