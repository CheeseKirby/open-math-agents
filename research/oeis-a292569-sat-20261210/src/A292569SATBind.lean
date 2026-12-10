import A292569SATStructure
namespace A292569SATBind
open Lean Lean.Elab Lean.Elab.Command
open A292569SATSemantic A292569SATStructure

elab "read_lrat_native " cnf:term:max ppSpace lrat:term:max : command => do
  Command.liftTermElabM do
    let cnf ← unsafe Lean.Elab.Term.evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe Lean.Elab.Term.evalTerm String (mkConst ``String) lrat
    let (_,ctx,_,proof) ← Mathlib.Tactic.Sat.fromLRATAux cnf lrat `a292569RawSat
    addDecl <| Declaration.defnDecl {
      name := `A292569SATBind.sourceCNF
      levelParams := []
      type := mkConst ``_root_.Sat.Fmla
      value := ctx
      hints := ReducibilityHints.regular 0
      safety := DefinitionSafety.safe }
    addDecl <| Declaration.thmDecl {
      name := `A292569SATBind.refute
      levelParams := []
      type := mkApp2 (mkConst ``_root_.Sat.Fmla.proof) (mkConst `A292569SATBind.sourceCNF) (mkConst ``_root_.Sat.Clause.nil)
      value := proof}

read_lrat_native (include_str "A292569SAT5.cnf") (include_str "A292569SAT5.lrat")

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem exact_input : readFmla (schema 5) sourceCNF = form 5 := by rfl

theorem no_countermodel (v : Atom → Bool) (h : Sat v (form 5)) : False := by
  have hl : Sat v (readFmla (schema 5) sourceCNF) := by rw [exact_input]; exact h
  exact refute _ (lift_sat _ _ _ hl)
#print axioms no_countermodel
end A292569SATBind
