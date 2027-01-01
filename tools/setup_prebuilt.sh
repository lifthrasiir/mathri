#!/usr/bin/env bash
# Unpack the prebuilt Lean outputs of a release (by default `oleans-efcfcc21b`) into .lake/, each archive
# checked against its SHA-256, then run tools/setup_cloud.sh for the rest (Lean, Mathlib's cache, MPFR, .venv).
# Lake compares hashes: only the modules that changed since the release, and what imports them, are built again.
#
#     tools/setup_prebuilt.sh            # about 5 minutes, and 20 GB of disk
set -euo pipefail
cd "$(dirname "$0")/.."
ASSETS=repos/lifthrasiir/mathri/releases/assets  # through `gh api`, whose token a private repository needs
mkdir -p .lake/build/lib .lake/packages
get() {  # NAME DIR ASSET SHA256
  local f=".lake/$1.tar.zst"
  [ -e ".lake/$1.unpacked" ] && return 0
  gh api -H 'Accept: application/octet-stream' "$ASSETS/$3" > "$f"
  echo "$4  $f" | sha256sum -c --quiet
  zstd -dc "$f" | tar -xf - -C "$2"
  rm -f "$f"
  touch ".lake/$1.unpacked"
}
pids=()
get lean-1 .lake/build/lib 982254614 d673f957b45437f1430efd46d3f5f1bd90be5bc2f79d8265ec1332047ee11396 & pids+=($!)
get lean-2 .lake/build/lib 982254625 ec7cefa0b7714dbf840e61dd77e7f824ea2c8ea49fb79df0fc3ec988d7c8c38e & pids+=($!)
get ir .lake/build 982281458 21ebefe1bf2ccd4b6cc9b54686fc9c0744d69370fc60234ee6d69a53f8780dd7 & pids+=($!)
get floatlib .lake/packages 982254644 d6f0791cca56de492641b1efca3d842c51c5c32b8f18c1d3fd11f74739005c15 & pids+=($!)
for p in "${pids[@]}"; do wait "$p"; done
exec tools/setup_cloud.sh
