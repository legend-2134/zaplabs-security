#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Reproduce every claim in this folder:
#   1. bin/*.so match bin/SHA256SUMS and the generated Lean data (scripts/gen.py --check);
#   2. lake build (Lean 4.36.0, lean-svm pinned in lake-manifest.json);
#   3. no sorry/admit/native_decide/axiom in our sources, and the claimed theorems use only
#      propext / Classical.choice / Quot.sound (scripts/Audit.lean);
#      and concrete settles run as the definitions say (scripts/SettleRun.lean, execution only);
#   4. both independent kernels re-check the exported theorems:
#      leanchecker --from-export and nanoda_bin.
# --onchain also dumps ZAPPOS01 from mainnet (read-only RPC) and compares bytes.
set -euo pipefail
cd "$(dirname "$0")"
# Memory: limit parallel Lean jobs, and refuse to start when RAM is short. Lake has no -j flag; LEAN_NUM_THREADS is what limits its jobs.
# Do not wrap this in a tight cgroup MemoryMax: a job thrashing at its cap raises memory pressure
# for the whole user session, and systemd-oomd may then kill another service.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
min_gib="${CHECK_MIN_FREE_GIB:-8}"
free_gib=$(awk '/^MemAvailable:/ {print int($2 / 1048576)}' /proc/meminfo)
if [ "$free_gib" -lt "$min_gib" ]; then
  echo "FAIL: ${free_gib} GiB RAM available, need ${min_gib} (override with CHECK_MIN_FREE_GIB)"; exit 1
fi
bin=$(dirname "$(elan which lean)")
python3 -I scripts/gen.py --check
lake build
if grep -rnwE --include='*.lean' 'sorry|admit|native_decide' BytecodeProofs || grep -rnE --include='*.lean' '^\s*axiom ' BytecodeProofs; then
  echo "FAIL: sorry/admit/native_decide/axiom in sources"; exit 1
fi
lake env lean scripts/Audit.lean
lake env lean --run scripts/SettleRun.lean | tail -1
names=$(grep -oE '`BytecodeProofs\.[A-Za-z0-9_.]+' scripts/Audit.lean | tr -d '`' | tr '\n' ' ')
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
# shellcheck disable=SC2086
lake env leanexport BytecodeProofs -- $names > "$w/export.ndjson"
echo "export: $(wc -l < "$w/export.ndjson") lines"
lc=$("$bin/leanchecker" --from-export "$w/export.ndjson" 2>&1 || true)
printf '{"export_file_path":"%s","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"pp_declars":[],"pp_to_stdout":false,"print_success_message":true}' "$w/export.ndjson" > "$w/nanoda.json"
# nanoda recurses on deep terms (the verifier run); give its main thread room.
nd=$( (ulimit -s unlimited 2>/dev/null || ulimit -s 4194304; "$bin/nanoda_bin" "$w/nanoda.json") 2>&1 || true)
echo "leanchecker: $(tail -1 <<<"$lc")"
echo "nanoda:      $(grep -Eo 'Checked [0-9]+ declarations.*' <<<"$nd" | tail -1)"
grep -q 'Lean default kernel accepts' <<<"$lc" || { echo "FAIL: leanchecker"; echo "$lc" | tail -5; exit 1; }
grep -Eq 'Checked [0-9]+ declarations with no (typechecker )?errors' <<<"$nd" || { echo "FAIL: nanoda"; echo "$nd" | tail -5; exit 1; }
if [ "${1:-}" = "--onchain" ]; then
  # The public RPC rate-limits; retry before giving up.
  for i in 1 2 3 4 5; do
    solana program dump BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws "$w/live.so" -um >/dev/null && break
    [ "$i" = 5 ] && { echo "FAIL: cannot read the program from mainnet"; exit 1; }
    sleep $((i * 15))
  done
  n=$(stat -c %s bin/zappos01.so)
  cmp <(head -c "$n" "$w/live.so") bin/zappos01.so
  [ -z "$(tail -c +$((n+1)) "$w/live.so" | tr -d '\0')" ] || { echo "FAIL: non-zero bytes after the ELF"; exit 1; }
  echo "onchain: ZAPPOS01 programdata = bin/zappos01.so + $(( $(stat -c %s "$w/live.so") - n )) zero bytes"
fi
echo "check: all claims verified"
