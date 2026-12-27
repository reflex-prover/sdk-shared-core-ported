#!/usr/bin/env bash
# Every function of the port is upstream's token for token, or tagged and listed in port-audit.md, and none of upstream's is left out.
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
scripts/fetch_restate.sh
python3 -I scripts/restate/port_diff.py third_party/restate/src
