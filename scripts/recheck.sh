#!/usr/bin/env bash
# Checks again every declaration of this library, and all that it uses in mathlib, with the kernels
# that come with Lean: the official one, its paranoid version, con-leche and con-ron. Run it after
# `lake build`. It needs bubblewrap. Lean 4.38 suspended nanoda and lean4lean until they follow its
# new kernel; `lake check --paranoid` will run them again when they come back.
# See https://lean-lang.org/doc/reference/latest/ValidatingProofs/
set -euo pipefail
cd "$(dirname "$0")/.."; export PATH="$HOME/.elan/bin:$PATH"
bin="$(lean --print-prefix)/bin"; tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

# What lets a declaration escape the kernel, or adds an assumption, is not allowed in the sources.
banned='\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe|implemented_by|extern|csimp|skipKernelTC|opaque)\b'
if grep -rnE "$banned" NumericalAnalysis NumericalAnalysisTest --include='*.lean'; then
  echo "FAILED: the sources contain a banned word"; exit 1
fi
echo "ok no banned word in the sources"

# Negative control: a false theorem that Lean accepts, without axioms, when its kernel is skipped.
cat > "$tmp/Bad.lean" <<'L'
import Lean
open Lean
set_option debug.skipKernelTC true in
run_cmd Elab.Command.liftCoreM (addDecl (.thmDecl
  { name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }))
L
cp lean-toolchain "$tmp"  # the exporter looks for it
(cd "$tmp"; "$bin/lean" -o Bad.olean Bad.lean; LEAN_PATH="$tmp" "$bin/leanexport" Bad -- bad > bad.export)
if lake check --from-export "$tmp/bad.export" --paranoid > "$tmp/bad.log" 2>&1; then
  cat "$tmp/bad.log"; echo "FAILED: a false theorem is accepted"; exit 1
elif ! grep -q "rejected the solution" "$tmp/bad.log"; then
  cat "$tmp/bad.log"; echo "FAILED: the negative control stops for another reason"; exit 1
fi
echo "ok a false theorem is rejected"

lake env lean scripts/declarations.lean > "$tmp/names"
echo "$(wc -l < "$tmp/names") declarations to check"
mapfile -t names < "$tmp/names"
lake env "$bin/leanexport" NumericalAnalysis -- "${names[@]}" > "$tmp/library.export"
echo "exported with what they use: $(du -h "$tmp/library.export" | cut -f1)"
lake check --from-export "$tmp/library.export" --paranoid
echo "ok every kernel accepts the library"
