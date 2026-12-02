theory SimStmtReturn
  imports SimStmtCtl SimStmtStore
begin

(* ========================================================================== *)
(* The simulation of statements: return                                       *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

lemma stmt_sim_Return:
  assumes IH: "term_sim k t"
  shows "stmt_sim (Suc k) (CoreStmt_Return t)"
  sorry

end

end
