import A292569SATLink
namespace A292569SATFour
open Lean Lean.Elab Lean.Elab.Command
open A292569SATSemantic A292569SATStructure A292569SATLink A292569TwoDigits

elab "read_control_cnf " cnf:term:max : command => do
  Command.liftTermElabM do
    let cnf ← unsafe Lean.Elab.Term.evalTerm String (mkConst ``String) cnf
    let .success _ (_,arr) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,cnf.startPos⟩
      | throwError "invalid literal control DIMACS"
    addDecl <| Declaration.defnDecl {
      name := `A292569SATFour.sourceCNF
      levelParams := []
      type := mkConst ``_root_.Sat.Fmla
      value := Mathlib.Tactic.Sat.buildConj arr 0 arr.size
      hints := ReducibilityHints.regular 0
      safety := DefinitionSafety.safe }

read_control_cnf (include_str "A292569SAT4.cnf")
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem exact_input : readFmla (schema 4) sourceCNF = form 4 := by rfl

private theorem miss (m d : Nat) (hd : d < 10) (hb : 962740+m < B)
    (hi : seen 10 962740 d) (hn : seen 10 962740 9)
    (ho : ¬ seen 10 (962740+m) d) : ¬ sufficient 962740 8 false m := by
  intro H
  specialize H d hd
  rw [if_pos hb] at H
  exact ho (H hi (Or.inl hn))

private theorem failures962740 (w : Nat) (hw : w < 4) :
    ¬ sufficient (r (fun _ => 0)) 8 false (eAt w).M := by
  change ¬ sufficient 962740 8 false (eAt w).M
  interval_cases w
  · exact miss _ 9 (by decide) (by decide) (by norm_num [seen]) (by norm_num [seen]) (by norm_num [seen,eAt,panel])
  · exact miss _ 4 (by decide) (by decide) (by norm_num [seen]) (by norm_num [seen]) (by norm_num [seen,eAt,panel])
  · exact miss _ 4 (by decide) (by decide) (by norm_num [seen]) (by norm_num [seen]) (by norm_num [seen,eAt,panel])
  · exact miss _ 4 (by decide) (by decide) (by norm_num [seen]) (by norm_num [seen]) (by norm_num [seen,eAt,panel])

theorem control_CNF_sat :
    _root_.Sat.Valuation.satisfies_fmla
      (Lift (schema 4) (valuation 4 (fun _ => 0) (out (fun _ => 0)) (cin (fun _ => 0))))
      sourceCNF := by
  apply lift_sat
  rw [exact_input]
  exact build_countermodel 4 (by decide) (fun _ => 0) (fun _ _ => by decide) failures962740

#print axioms control_CNF_sat
end A292569SATFour
