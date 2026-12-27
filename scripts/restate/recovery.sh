#!/usr/bin/env bash
# Recovery-path witnesses: unmodified sdk-shared-core against scripted runtime streams, independent of the Verus port.
#   --compare-pr   also run them at the heads of upstream's pull requests 134 (F1, issue 132) and 136 (F7), as they were on 2026-12-27
# Needs network access to github.com and crates.io unless everything is already cached.
set -euo pipefail
cd "$(dirname "$0")/../.."
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$PWD/scripts/restate/target}
scripts/fetch_restate.sh
cargo +1.100.1 run --locked --manifest-path scripts/restate/Cargo.toml --bin recovery
if [[ ${1:-} == --compare-pr ]]; then
    url=$(sed -n 's/^url=//p' third_party/restate.lock)
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    # pull request, its head, the finding that it fixes
    while read -r pr rev finding; do
        mkdir -p "$tmp/$pr/third_party/restate" "$tmp/$pr/scripts/restate"
        git init -q "$tmp/$pr/third_party/restate"
        git -C "$tmp/$pr/third_party/restate" fetch -q --depth 1 "$url" "$rev"
        git -C "$tmp/$pr/third_party/restate" checkout -q --detach FETCH_HEAD
        cp scripts/restate/{Cargo.toml,Cargo.lock,recovery.rs,diff.rs} "$tmp/$pr/scripts/restate/"
        # the branch of 134 has no deployment affinity yet
        [[ $pr != 134 ]] || sed -i 's/, affinity: DeploymentAffinity::None//; s/{DeploymentAffinity, Value}/Value/' "$tmp/$pr/scripts/restate/recovery.rs"
        echo "Testing upstream PR $pr at $rev"
        cargo +1.100.1 run --manifest-path "$tmp/$pr/scripts/restate/Cargo.toml" --bin recovery -- --expect-fixed "$finding" </dev/null
    done <<'PRS'
134 06012900ce6b7a7ba7acce7846f7ddf1c2117cf7 F1
136 45e22d0d0ccb12f81cc425f3a200aaef892d5ff7 F7
PRS
fi
