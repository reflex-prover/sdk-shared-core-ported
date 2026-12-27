#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../third_party"
url=$(sed -n 's/^url=//p' restate.lock)
commit=$(sed -n 's/^commit=//p' restate.lock)
if [[ ! -d restate/.git ]]; then
    git init -q restate
fi
if [[ $(git -C restate rev-parse -q --verify HEAD || true) != "$commit" ]]; then
    git -C restate fetch -q --depth 1 "$url" "$commit"
    git -C restate checkout -q --detach FETCH_HEAD
fi
[[ $(git -C restate rev-parse HEAD) == "$commit" ]] || { echo "Wrong upstream commit" >&2; exit 1; }
git -C restate diff --quiet HEAD -- || { echo "Modified upstream tree" >&2; exit 1; }
echo "sdk-shared-core @ $commit"
