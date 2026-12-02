theory SimStmtWhile
  imports SimStmtCtl SimTermCtl
begin

(* ========================================================================== *)
(* The simulation of statements: while                                        *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

lemma stmt_sim_While:
  assumes IHc: "term_sim k c" and IHb: "stmts_sim k body"
    and IHw: "stmt_sim k (CoreStmt_While g c invs decr body)"
  shows "stmt_sim (Suc k) (CoreStmt_While g c invs decr body)"
  sorry

end

end
