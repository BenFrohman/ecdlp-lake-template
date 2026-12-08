#!/usr/bin/env bash
# Axiom audit for ecdlp-lake-template (zero Mathlib).
# Re-elaborates the library so that its `#print axioms` commands run, then fails
# unless every reported axiom is one of: propext, Classical.choice, Quot.sound,
# and unless each main theorem has an axiom report.
set -euo pipefail

LOG="${1:-axiom-audit.log}"
ALLOWED='propext Classical.choice Quot.sound'
MAIN=(EcdlpCurve.crt2_sound EcdlpCurve.pohligHellman2_sound EcdlpCurve.ph_F7_k6 EcdlpCurve.ph_F11_k9)

lake env lean EcdlpLakeTemplate/PohligHellmanCRT.lean > "$LOG" 2>&1 || {
  echo "::error::Lean elaboration failed during axiom audit"; cat "$LOG"; exit 1; }

echo "----- axiom audit output -----"
cat "$LOG"
echo "------------------------------"

if grep -nE '(^|[[:space:]])error(:|\(|\[)' "$LOG"; then
  echo "::error::Errors reported during axiom audit"; exit 1
fi
if grep -nE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|native_decide' "$LOG"; then
  echo "::error::Disallowed axiom / compiler-trust dependency found"; exit 1
fi

fail=0
while IFS= read -r line; do
  axioms=$(sed -n 's/.*depends on axioms: \[\(.*\)\].*/\1/p' <<< "$line" | tr ',' ' ')
  for ax in $axioms; do
    ok=0
    for a in $ALLOWED; do [ "$ax" = "$a" ] && ok=1; done
    if [ $ok -eq 0 ]; then echo "::error::Non-standard axiom '$ax' in: $line"; fail=1; fi
  done
done < <(grep 'depends on axioms:' "$LOG" || true)

for t in "${MAIN[@]}"; do
  if ! grep -qF "'$t' depends on axioms:" "$LOG" && ! grep -qF "'$t' does not depend on any axioms" "$LOG"; then
    echo "::error::No #print axioms report found for $t"; fail=1
  fi
done

[ $fail -eq 0 ] || exit 1
echo "Axiom audit passed: only standard axioms (propext, Classical.choice, Quot.sound)."
