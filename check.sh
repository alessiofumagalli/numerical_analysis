#!/usr/bin/env bash
# All local checks. The root module is regenerated so that no file is left out of the build.
set -euo pipefail
cd "$(dirname "$0")"; export PATH="$HOME/.elan/bin:$PATH"
{ printf 'module\n\n'; find NumericalAnalysis -name '*.lean' ! -name Audit.lean | LC_ALL=C sort |
  sed 's/\.lean$//; s#/#.#g; s/^/public import /'; } > NumericalAnalysis.lean
lake build --wfail 2>&1 | grep -vE "^trace|Replayed" | tail -40
lake env lean NumericalAnalysis/Audit.lean & a=$!
python3 blueprint/check.py & b=$!
wait $a; wait $b
