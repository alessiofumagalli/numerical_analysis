/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
import NumericalAnalysis

/-! Fails if a theorem of this library follows in one step, with hypotheses that are in the context,
from another theorem of the library that its proof does not cite. A theorem used to prove the other
one (the two halves of an equivalence, for instance) is only listed.

Run with `lake env lean scripts/redundant.lean`. With `MATHLIB=i/n` it lists also, for a part `i < n`
of the theorems, the ones that follow from a theorem of mathlib; it is slow, 3 GB for each part. -/

open Lean Meta Elab Command LibrarySearch

/-- The constants used by the proof, with the auxiliary lemmas opened. -/
def usedBy (env : Environment) (n : Name) : NameSet := Id.run do
  let mut used : NameSet := {}
  let mut todo := #[n]
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    let some c := env.find? m | continue
    for d in ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if used.contains d then continue
      used := used.insert d
      if d.isInternalDetail then todo := todo.push d
  return used

/-- The theorems of this library (`own`), or the other ones, that give the statement of `n` in one
step. -/
def sources (own : Bool) (n : Name) (type : Expr) : MetaM (Array Name) :=
  forallTelescope type fun _ goal => do
    let g ← mkFreshExprMVar goal
    let mut found := #[]
    for cand@((_, mctx), (a, mod)) in ← librarySearchSymm libSearchFindDecls g.mvarId! do
      if a == n || a.isInternalDetail || found.contains a then continue
      unless ((← getEnv).getModuleFor? a |>.any (`NumericalAnalysis).isPrefixOf) == own do continue
      let s ← saveState
      try
        setMCtx mctx
        let goals ← cand.1.1.apply (← mkLibrarySearchLemma a mod) { allowSynthFailures := true }
        if (← solveByElim [] (exfalso := false) goals (maxDepth := 3)).isEmpty then
          -- not by means of `n` itself, if it is an instance
          unless (← instantiateMVars g).getUsedConstants.contains n do found := found.push a
      catch e => if e.isRuntime then s.restore; break
      s.restore
    return found

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env ← getEnv
  -- written at once, and not at the end of the command
  let out ← IO.FS.Handle.mk "/dev/stdout" .append
  let part := ((← IO.getEnv "MATHLIB").getD "").splitOn "/" |>.filterMap String.toNat?
  let mut thms := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`NumericalAnalysis).isPrefixOf mod do continue
    for n in data.constNames do
      let some (.thmInfo c) := env.find? n | continue
      if n.isInternalDetail || (env.getProjectionFnInfo? n).isSome then continue
      if (← findDeclarationRanges? n).isSome then thms := thms.push (n, c.type)
  let mut late := #[]
  let mut bad := #[]
  for h : j in [0:thms.size] do
    let (n, type) := thms[j]
    let search (own : Bool) := tryCatchRuntimeEx (withCurrHeartbeats <| withReducible <|
        withTheReader Core.Context ({ · with maxHeartbeats := 400000000 }) <|
          some <$> sources own n type) fun _ => pure none
    let used := usedBy env n
    if part.isEmpty then
      let ours ← search true
      if ours.isNone then late := late.push n
      for a in ours.getD #[] do
        if used.contains a then out.putStrLn s!"{n} is an immediate corollary of {a}"
        else if (usedBy env a).contains n then out.putStrLn s!"{n} is used to prove {a}"
        else bad := bad.push m!"{n} follows from {a}"
    else if let [i, k] := part then
      unless j % k == i do continue
      let some found ← search false | late := late.push n
      for a in found do
        unless used.contains a do out.putStrLn s!"{n} follows from {a}"
    out.flush
  logInfo m!"{thms.size} theorems compared, no answer for {late}"
  for m in bad do logError m
