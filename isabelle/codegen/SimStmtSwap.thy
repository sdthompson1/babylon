theory SimStmtSwap
  imports SimStmtAssign
begin

(* ========================================================================== *)
(* The simulation of statements: swap                                         *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

lemma stmt_sim_Swap:
  assumes IH1: "lvalue_sim k lv1" and IH2: "lvalue_sim k lv2"
  shows "stmt_sim (Suc k) (CoreStmt_Swap g lv1 lv2)"
  sorry

end

end
