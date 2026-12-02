theory SimStmtRef
  imports SimStmtAssign SimStmtDecl
begin

(* ========================================================================== *)
(* The simulation of statements: the declaration of a ref                     *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

lemma stmt_sim_VarDecl_Ref:
  assumes T: "\<And>j tm. j \<le> k \<Longrightarrow> term_sim j tm"
    and TS: "\<And>j tms. j \<le> k \<Longrightarrow> terms_sim j tms"
    and PL: "\<And>j tm. j \<le> k \<Longrightarrow> place_sim j tm"
    and LV: "\<And>j tm. j \<le> k \<Longrightarrow> lvalue_sim j tm"
  shows "stmt_sim (Suc k) (CoreStmt_VarDecl g x Ref ty lv)"
  sorry

end

end
