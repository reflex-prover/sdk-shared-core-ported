#!/usr/bin/env bash
# Check this case with ReFlex's framework and review tools from the reflex checkout around it.
# Reflex's crate and CI do not include the case, so this script is its check.
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$REFLEX"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
verus=${VERUS_BIN:-verus}
"$verus" --version
echo "reflex $(state "$REFLEX")"
echo "case $(state "$CASE")"
if grep -rnE '#\[verifier::external\]|verifier\(external\)|#\[verifier::rlimit|exec_allows_no_decreases_clause|cfg\(not\(verus_keep_ghost\)\)' "$CASE/src"; then
    echo "forbidden attribute"; exit 1
fi
(cd "$CASE" && { grep -roE 'GLog::(<[A-Za-z]+>::)?(new_from|new|from_log)|(GHist|IoRec)::(<[A-Za-z]+>::)?new|TlHandle::new|borrow_mut\(\)\.reset' src --include='*.rs' || true; }) \
    | sort | uniq -c | diff - "$CASE/src/ports/restate/surface/ghost-sites.txt"
top=$(grep -rlE 'fn theorem_exec_restate\b' "$CASE/src/ports/restate") || { echo "no top theorem"; exit 1; }
while read -r t; do
    grep -qE "\b$t(::<[^>]*>)?\(" $top || { echo "the top theorem's file does not call $t"; exit 1; }
done < "$CASE/src/ports/restate/surface/top.txt"
[ -s "$CASE/src/ports/restate/surface/top.txt" ] || { echo "top.txt is empty"; exit 1; }
"$verus" --cfg vstd_hash_wf --crate-name=lib --crate-type=lib "$CASE_REL/src/restate_harness.rs" \
    --log vir --log vir-option=no_type --log-dir "$out"
python3 scripts/locality/parse_vir.py "$out/crate.vir" "$out/funcs.json"
python3 scripts/locality/step_contracts.py "$out/funcs.json" restate --check
python3 scripts/locality/audit_surface.py "$out/funcs.json" restate --check "$CASE_REL/docs/ghost-log/restate/audit-surface.md"
python3 scripts/statematch_lint.py restate --table
python3 scripts/trusted_manifest_lint.py --port "$CASE_REL/src/ports/restate" --manifest "$CASE_REL/src/ports/restate/surface/trusted.txt"
# The specification takes nothing on faith.
python3 scripts/trusted_manifest_lint.py --port "$CASE_REL/src/protocol/Restate" --manifest /dev/null
# Reflex's lints skip a case in its own repository unless it is named.
python3 scripts/ghost_fields_lint.py --case restate
python3 scripts/io_boundary_lint.py --case restate
