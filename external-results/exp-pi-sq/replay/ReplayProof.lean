import Lean
import Lean.Replay
import Export.Parse
import KernelExport

open Lean

abbrev Decls := Std.HashMap Name ConstantInfo

def logThm : Name := `OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled
def useThm : Name := `ExpPiSq.pinned
def goalName : Name := `ExpPiSq.goal
def resultName : Name := `ExpPiSq.exp_pi_sq_unconditional

def readCert (path : System.FilePath) : IO Decls := do
  let file ← IO.FS.Handle.mk path .read
  let data ← Export.parseStream (IO.FS.Stream.ofHandle file)
  return data.constMap

def checkOne (n : Name) (c : ConstantInfo) : IO Unit := do
  if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsupported declaration {n}"
  if let .axiomInfo _ := c then
    if ![ `propext, `Classical.choice, `Quot.sound ].contains n then
      throw <| IO.userError s!"unexpected axiom {n}"

def collect (lookup : Name → Option ConstantInfo) (start : List Name) (acc : Decls := {}) :
    IO Decls := do
  let mut pending := start
  let mut result := acc
  repeat
    let n :: rest := pending | break
    pending := rest
    if result.contains n then continue
    let some ci := lookup n | throw <| IO.userError s!"dependency missing {n}"
    checkOne n ci
    result := result.insert n ci
    for dep in ci.getUsedConstantsAsSet do pending := dep :: pending
    match ci with
    | .inductInfo i => pending := i.all ++ pending
    | .ctorInfo c => pending := c.induct :: pending
    | .recInfo r =>
      pending := r.all ++ pending
      for rr in r.rules do
        pending := rr.ctor :: pending
        for dep in rr.rhs.getUsedConstants do pending := dep :: pending
    | .quotInfo _ => pending := [`Quot,`Quot.mk,`Quot.lift,`Quot.ind,`Eq] ++ pending
    | _ => pure ()
  return result

def showInfo (s : String) : IO Unit := do
  IO.eprintln s
  (← IO.getStderr).flush

def freshCheck (ds : Decls) (names : List Name) : IO Environment := do
  let empty ← mkEmptyEnvironment (trustLevel := 0)
  showInfo s!"Fresh kernel, checking {ds.size} declarations"
  let verified ← empty.replay ds
  for n in names do
    unless (verified.toKernelEnv.find? n).isSome do throw <| IO.userError s!"missing in kernel {n}"
  showInfo "Replay passed"
  return verified

def writeResult (env : Environment) : IO Unit := do
  M.run env do
    let _ ← initState env []
    dumpMetadata
    dumpConstant resultName

def getLocal : IO Decls := do
  let env ← importModules #[{ module := `JointImplication }] {}
  collect (fun n => env.find? n) [goalName, useThm]

def joinChecked (localDs ext : Decls) : IO Environment := do
  -- The goal expression is from 4.33.1. Use the 4.34.1 library at shared names.
  let ref ← collect (fun n => localDs[n]?) [goalName]
  showInfo s!"Pinned statement and dependencies {ref.size}"
  let large ← collect (fun n => ext[n]?) [logThm]
  showInfo s!"Logarithm theorem closure {large.size}"
  for n in [goalName, useThm, resultName, `ExpPiSq.exp_power_of_logs] do
    if large.contains n then throw <| IO.userError s!"unexpected duplicate {n}"
  let ds ← collect (fun n => localDs[n]?) [useThm, goalName] large
  for n in [`Real.pi, `Real.exp, `Transcendental, `IsAlgebraic, `Complex.exp, `Real, `Complex, `algebraicClosure] do
    let some old := localDs[n]? | throw <| IO.userError s!"absent reference {n}"
    let some cur := ds[n]? | throw <| IO.userError s!"absent joint declaration {n}"
    let sameType := old.type == cur.type
    let sameBody := old.value? (allowOpaque := true) == cur.value? (allowOpaque := true)
    showInfo s!"Symbol {n} (shared {large.contains n}) equal types {sameType}, equal values {sameBody}"
  let some (.defnInfo g) := ds[goalName]? | throw <| IO.userError "missing reference"
  let some (.thmInfo _) := ds[logThm]? | throw <| IO.userError "missing logarithm proof"
  let some (.thmInfo _) := ds[useThm]? | throw <| IO.userError "missing implication proof"
  unless !ds.contains resultName do throw <| IO.userError "duplicate result name"
  unless localDs[goalName]!.value? == some g.value do throw <| IO.userError "goal changed"
  let value := mkApp (mkConst useThm) (mkConst logThm [.zero])
  let result := ConstantInfo.thmInfo { name := resultName, levelParams := [], type := g.value, value }
  let ds := ds.insert resultName result
  for (n, c) in ds do
    if let .axiomInfo _ := c then
      unless ref.contains n && ref[n]!.type == c.type do throw <| IO.userError s!"foreign axiom {n}"
      showInfo s!"Axiom {n}"
  let env ← freshCheck ds [resultName, goalName, logThm, useThm]
  let some (.thmInfo answer) := env.toKernelEnv.find? resultName | throw <| IO.userError "no certified result"
  unless answer.type == g.value && answer.value == value do
    throw <| IO.userError "unexpected theorem"
  showInfo s!"Checked {resultName} using {useThm} applied to {logThm} at level zero"
  return env

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path] := args | throw <| IO.userError "expected a proof export"
  let ds ← getLocal
  showInfo s!"Local implication closure {ds.size}"
  let ext ← readCert path
  showInfo s!"External declarations {ext.size}"
  let env ← joinChecked ds ext
  writeResult env
