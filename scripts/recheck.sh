#!/usr/bin/env bash
# Checks again every declaration of this library, and all that it uses in mathlib, with the kernels
# that come with Lean: the official one, its paranoid version, con-leche and con-ron. With
# NANODA=<path of nanoda_bin> also with nanoda. Run it after `lake build`. It needs bubblewrap.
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

# Every kernel on an export. The last step of the log tells which one rejects it.
kernels() {
  lake check --from-export "$1" --paranoid || return 1
  if [ -n "${NANODA:-}" ]; then
    printf '{"export_file_path": "%s", "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
      "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
      "num_threads": 4, "print_success_message": true}' "$1" > "$tmp/nanoda.json"
    echo "Running nanoda"; "$NANODA" "$tmp/nanoda.json"
  fi
}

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
if kernels "$tmp/bad.export" > "$tmp/bad.log" 2>&1; then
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
kernels "$tmp/library.export"
echo "ok every kernel accepts the library"
