#!/usr/bin/env bash
# Reproducible proof audit: build, then fail unless
#   * no `sorry` / `admit` / `axiom` token appears in any Lean source,
#   * every theorem's `#print axioms` lists only propext / Classical.choice / Quot.sound (or none).
set -euo pipefail
cd "$(dirname "$0")"
start=$(date +%s.%N)
if ! out=$(lake build 2>&1); then echo "$out" | grep -E "^(error|warning)"; echo "FAIL: lake build failed"; exit 1; fi
if echo "$out" | grep -qE "^(warning|error)"; then echo "$out" | grep -E "^(warning|error)"; echo "FAIL: warnings"; exit 1; fi
end=$(date +%s.%N)

hits=$(grep -rnE "\b(sorry|admit|axiom)\b" --include=*.lean ZapLabs ZapLabs.lean VerifyVectors.lean || true)
if [ -n "$hits" ]; then echo "FAIL: forbidden tokens:"; echo "$hits"; exit 1; fi

report=$(lake env lean ZapLabs/AuditCheck.lean 2>&1)
echo "$report"
flat=$(echo "$report" | tr '\n' ' ' | sed 's/  */ /g')
total=$(echo "$flat" | grep -oE "'[A-Za-z0-9_.]+' (depends on axioms|does not depend on any axioms)" | wc -l)
bad=$(echo "$flat" | grep -oE "depends on axioms: \[[^]]*\]" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | \
      sed 's/ //g' | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)
if [ -n "$bad" ]; then echo "FAIL: non-standard axioms: $bad"; exit 1; fi
theorems=$(cat ZapLabs/*.lean | grep -cE "^theorem ")
[ "$total" -eq "$theorems" ] || { echo "FAIL: audited $total of $theorems theorems"; exit 1; }
echo "AUDIT OK: $theorems theorems, 0 sorry/admit/axiom, only standard kernel axioms" \
  "(lake build $(awk -v a="$start" -v b="$end" 'BEGIN{printf "%.1f", b-a}')s)"
