#!/usr/bin/env bash
# Invoke with lake env bash /path/to/replay.sh from the pinned Mathlib checkout.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
python3 "$src/verify_origin.py"
export LEAN_PATH="$build:${LEAN_PATH:-}"
export MIMALLOC_PURGE_DELAY=0
for mod in PublishedArithmetic PublishedThreeSquares Squarefree3 IntegratedSquarefree IndependentAudit; do
  cp "$src/$mod.lean" "$build/$mod.lean"
  if [[ "$mod" == IndependentAudit ]]; then
    lean -j1 -M3520 --root="$build" "$build/$mod.lean"
  else
    lean -j1 -M3520 -DElab.async=false --root="$build" -o "$build/$mod.olean" "$build/$mod.lean"
  fi
done
leanchecker -v IntegratedSquarefree
printf 'Checked objects are in %s\n' "$build"
