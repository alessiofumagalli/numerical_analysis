#!/usr/bin/env bash
# All local checks. The root module is regenerated so that no file is left out of the build.
# The slow ones, with independent kernels, are in scripts/recheck.sh.
set -euo pipefail
cd "$(dirname "$0")"; export PATH="$HOME/.elan/bin:$PATH"
root="--module --lib NumericalAnalysis"
lake exe mk_all $root || lake exe mk_all --check $root  # the first one fails also when it updates
lake exe mk_all ${root}Test || lake exe mk_all --check ${root}Test
lake build --wfail NumericalAnalysis NumericalAnalysisTest Solution 2>&1 | grep -vE "^trace|Replayed" | tail -40
lake env lean scripts/audit.lean & a=$!
python3 blueprint/check.py & b=$!
lake env lean scripts/redundant.lean & c=$!
lake env lean scripts/coverage.lean & d=$!
lake lint & e=$!
python3 scripts/numerics.py & f=$!
./blueprint/build.sh & g=$!
wait $a; wait $b; wait $c; wait $d; wait $e; wait $f; wait $g
