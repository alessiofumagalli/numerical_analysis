#!/usr/bin/env python3
"""Checks the LaTeX against Lean. Run from the project root.

- every declaration named in \\lean, \\uses, \\mathlib exists;
- every result cited by a proof is used by the Lean proof;
- every theorem of this library used by the Lean proof is cited;
- every theorem of this library appears in the LaTeX.
- no label or bibliography key is repeated or missing, and every reference is cited.
"""
import re, subprocess, sys, tempfile

tex = open("blueprint/src/content.tex").read()
split = lambda s: [x.strip() for x in s.split(",") if x.strip()]

entries = []
for m in re.finditer(r"\\lean\{([^}]*)\}", tex):
    nxt = tex.find(r"\lean{", m.end())
    body = tex[m.end(): nxt if nxt >= 0 else len(tex)]
    cite = lambda c: [n for g in re.findall(r"\\%s\{([^}]*)\}" % c, body) for n in split(g)]
    own = ["NumericalAnalysis." + n for n in split(m[1])]
    entries.append((own, ["NumericalAnalysis." + n for n in cite("uses")], cite("mathlib")))
print(f"{len(entries)} entries, {sum(len(e[0]) for e in entries)} declarations")

keys = lambda c: [n for g in re.findall(r"\\%s(?:\[[^]]*\])?\{([^}]*)\}" % c, tex) for n in split(g)]
bad = []
for define, use in ("label", "(?:eq)?ref"), ("bibitem", "cite"):
    defined, used = keys(define), set(keys(use))
    bad += [f"{define} {k} is repeated" for k in set(defined) if defined.count(k) > 1]
    bad += [f"{define} {k} is missing" for k in used - set(defined)]
    if define == "bibitem":
        bad += [f"{define} {k} is never cited" for k in set(defined) - used]
if bad:
    sys.exit("\n".join("error: " + b for b in sorted(bad)))

# one entry per line, read by Lean at run time
rows = "\n".join("|".join(" ".join(names) for names in e) for e in entries)
lean = """import NumericalAnalysis
open Lean Elab Command
def names (s : String) : Array Name :=
  ((s.splitOn " ").filter (· != "")).toArray.map String.toName
-- `foo.eq_1`, `foo.eq_def`, `foo.congr_simp`: written by Lean for a definition, not results to cite
def isEqn : Name → Bool
  | .str _ s => s == "eq_def" || s == "congr_simp" ||
      (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
  | _ => false
run_cmd do
  let env ← getEnv
  let mut listed : NameSet := {}
  for row in (← IO.FS.readFile "%s").splitOn "\n" do
    let [own, uses, lib] := (row.splitOn "|").map names | throwError "bad entry {row}"
    let mut used : NameSet := {}
    let mut todo := own
    -- auxiliary lemmas made by tactics (`foo._simp_1`, `foo._proof_1`) are opened as well
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if own.contains n then listed := listed.insert n
      let some c := env.find? n | logError m!"missing declaration {n}"; continue
      let deps := c.type.getUsedConstants ++
        ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for d in deps do
        if used.contains d then continue
        used := used.insert d
        if d.isInternalDetail then
          used := used.insert (privateToUserName d).getPrefix
          todo := todo.push d
    for n in uses ++ lib do
      unless env.contains n do logError m!"{own}: cited {n} does not exist"; continue
      if Linter.isDeprecated env n then logError m!"{own}: cited {n} is deprecated"
      unless used.contains n || own.contains n do logError m!"{own}: cited {n} is not used"
    for n in used.toList do
      if (`NumericalAnalysis).isPrefixOf n && (env.find? n matches some (.thmInfo _)) then
        unless uses.contains n || own.contains n || n.isInternal || isEqn n ||
            (env.getProjectionFnInfo? n).isSome do
          logError m!"{own}: {n} is used but not cited"
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`NumericalAnalysis).isPrefixOf mod do continue
    for n in data.constNames do
      unless env.find? n matches some (.thmInfo _) do continue
      if n.isInternalDetail || listed.contains n || (env.getProjectionFnInfo? n).isSome then continue
      if (← liftCoreM (findDeclarationRanges? n)).isNone then continue
      logError m!"{n} has no LaTeX entry"
"""
with tempfile.NamedTemporaryFile("w") as data, tempfile.NamedTemporaryFile("w", suffix=".lean") as f:
    data.write(rows); data.flush()
    f.write(lean % data.name); f.flush()
    r = subprocess.run(["lake", "env", "lean", f.name], capture_output=True, text=True)
out = re.sub(r"^/\S+: ?", "", r.stdout + r.stderr, flags=re.M).strip()
print(out or "LaTeX and Lean agree")
sys.exit(r.returncode or bool(out))
