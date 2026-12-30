/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
import NumericalAnalysis

/-! Fails if a theorem of this library depends on an axiom outside the three standard ones.
Run with `lake env lean NumericalAnalysis/Audit.lean`. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`NumericalAnalysis).isPrefixOf mod do continue
    for name in data.constNames do
      if name.isInternal then continue
      let some (ConstantInfo.thmInfo _) := env.find? name | continue
      let axioms ← liftCoreM (collectAxioms name)
      let bad := axioms.filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
      unless bad.isEmpty do logError m!"{name} depends on {bad.toList}"
      n := n + 1
  if n = 0 then throwError "no theorem found: the audit is not looking at the library"
  logInfo m!"{n} theorems audited"
