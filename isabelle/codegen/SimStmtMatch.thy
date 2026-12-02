theory SimStmtMatch
  imports SimStmtCtl SimTermMatch
begin

(* ========================================================================== *)
(* The simulation of statements: match                                        *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

lemma stmt_sim_Match:
  assumes IHs: "term_sim k scrut"
    and IHa: "\<And>pat body. (pat, body) \<in> set arms \<Longrightarrow> stmts_sim k body"
  shows "stmt_sim (Suc k) (CoreStmt_Match g scrut arms)"
  sorry

end

end
