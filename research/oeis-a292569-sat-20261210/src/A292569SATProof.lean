import Mathlib.Tactic.Sat.FromLRAT
set_option maxHeartbeats 0
set_option maxRecDepth 4096
lrat_proof a292569_sat_cnf_unsat (include_str "A292569SAT5.cnf") (include_str "A292569SAT5.lrat")
#print axioms a292569_sat_cnf_unsat
