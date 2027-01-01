/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
import NumericalAnalysis
import NumericalAnalysisTest

/-! Fails if something in this library has less than two tests. A test is a theorem in
`NumericalAnalysisTest`.

- A definition or a structure is tested by the theorems that contain it, in the statement or in the
  proof: what it means is checked on a case.
- A theorem, or an instance, is tested by the theorems whose proof depends on it, also through other
  theorems.

`scripts/untested.txt` lists what was there before this check. It can only become shorter: a name
that has its tests, or that does not exist, must be removed from it.

Run with `lake env lean scripts/coverage.lean`. With `UPDATE=1` it removes the names itself. -/

open Lean Elab Command

/-- The number of tests that everything needs. -/
def required := 2

run_cmd do
  let env ← getEnv
  let modOf (n : Name) := (env.getModuleFor? n).getD .anonymous
  let own (n : Name) := (`NumericalAnalysis).isPrefixOf (modOf n)
  let isTest (n : Name) := (`NumericalAnalysisTest).isPrefixOf (modOf n)
  -- what is written in the sources: no auxiliary lemmas, fields and instances made by `deriving`
  let written (n : Name) : CommandElabM Bool := do
    if n.isInternalDetail || (env.getProjectionFnInfo? n).isSome || isAuxRecursor env n ||
      isNoConfusion env n then return false
    return (← liftCoreM (findDeclarationRanges? n)).isSome
  let mut tests := #[]
  let mut items := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`NumericalAnalysis).isPrefixOf mod || (`NumericalAnalysisTest).isPrefixOf mod do continue
    for n in data.constNames do
      let some c := env.find? n | continue
      unless c matches .thmInfo _ | .defnInfo _ | .inductInfo _ do continue
      unless ← written n do continue
      if isTest n then
        if c matches .thmInfo _ then tests := tests.push n
      else items := items.push (n, c matches .thmInfo _ || Meta.isInstanceCore env n)
  if tests.isEmpty || items.isEmpty then
    throwError "nothing found: the check is not looking at the library"
  let mut count : NameMap Nat := {}
  for t in tests do
    -- `direct`: reached only through the auxiliary lemmas of the test itself
    let mut seen : NameSet := NameSet.empty.insert t
    let mut direct : NameSet := {}
    let mut todo := #[(t, true)]
    while !todo.isEmpty do
      let (n, d) := todo.back!
      todo := todo.pop
      let some c := env.find? n | continue
      for m in c.type.getUsedConstants ++
          ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
        -- a field, a constructor or a recursor stands for its structure
        let m := if let some (.ctorInfo v) := env.find? m then v.induct
          else if let some (.recInfo v) := env.find? m then v.getMajorInduct
          else if (env.getProjectionFnInfo? m).isSome || isAuxRecursor env m then m.getPrefix else m
        unless own m || isTest m do continue
        if d && own m then direct := direct.insert m
        if seen.contains m then continue
        seen := seen.insert m
        todo := todo.push (m, d && m.isInternalDetail)
    for (n, isThm) in items do
      if (if isThm then seen else direct).contains n then
        count := count.insert n (count.getD n 0 + 1)
  let missing := items.filter fun (n, _) => count.getD n 0 < required
  let file : System.FilePath := "scripts/untested.txt"
  let text ← if ← file.pathExists then IO.FS.readFile file else pure ""
  let listed := (text.splitOn "\n").filter (· != "")
  let names := missing.map (·.1.toString)
  for thm in [false, true] do
    let all := items.filter (·.2 == thm) |>.size
    let ok := all - (missing.filter (·.2 == thm)).size
    logInfo m!"{if thm then "theorems" else "definitions"} with {required} tests: {ok} of {all}, \
      {ok * 1000 / all / 10}.{ok * 1000 / all % 10}%"
  if (← IO.getEnv "UPDATE").isSome then
    let keep := if listed.isEmpty then names.toList else listed.filter names.contains
    IO.FS.writeFile file ("\n".intercalate keep ++ "\n")
    return
  for (n, _) in missing do
    unless listed.contains n.toString do
      logError m!"{n} has {count.getD n 0} tests, {required} are needed"
  for n in listed do
    unless names.contains n do logError m!"{n} must be removed from {file}"
