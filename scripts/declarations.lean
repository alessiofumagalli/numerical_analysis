/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
import NumericalAnalysis

/-! Prints the names of all the declarations of this library, for `scripts/recheck.sh`. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`NumericalAnalysis).isPrefixOf mod do continue
    for name in data.constNames do
      unless name.isInternal do IO.println name
