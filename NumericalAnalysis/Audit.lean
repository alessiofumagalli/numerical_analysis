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
  let mut thms : Array Name := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`NumericalAnalysis).isPrefixOf mod do continue
    for name in data.constNames do
      if !name.isInternal && (env.find? name matches some (.thmInfo _)) then thms := thms.push name
  if thms.isEmpty then throwError "no theorem found: the audit is not looking at the library"
  -- one walk of the dependencies shared by all theorems
  let mut seen : NameHashSet := {}
  let mut todo := thms
  let mut bad : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    if c matches .axiomInfo _ && n ∉ [``propext, ``Classical.choice, ``Quot.sound] then
      bad := bad.push n
    todo := todo ++ c.type.getUsedConstants ++
      ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    if let .inductInfo v := c then todo := todo ++ v.ctors.toArray
  unless bad.isEmpty do
    for name in thms do
      let axioms ← liftCoreM (collectAxioms name)
      if axioms.any (· ∈ bad) then logError m!"{name} depends on {axioms}"
    throwError "axioms outside the standard ones: {bad}"
  logInfo m!"{thms.size} theorems audited"
