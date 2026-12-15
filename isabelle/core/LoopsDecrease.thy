theory LoopsDecrease
  imports CoreSyntax TypeSubstStmt
begin

(* Predicate that says that every while loop in a statement (with the exception of
   proof bodies) has a decreases-term. This guarantees the interpreter halts on this
   statement eventually (the interpreter raises RuntimeError if a decreases-term
   doesn't decrease, and the decreases-ordering is well-founded).

   The interpreter never runs the proof body of a CoreStmt_Assert, so it isn't
   included in the condition. *)
fun stmt_loops_decrease :: "CoreStatement \<Rightarrow> bool"
and stmts_loops_decrease :: "CoreStatement list \<Rightarrow> bool" where
  "stmt_loops_decrease (CoreStmt_While _ _ _ decr body) =
    (decr \<noteq> None \<and> stmts_loops_decrease body)"
| "stmt_loops_decrease (CoreStmt_Match _ _ arms) =
    (\<forall>arm \<in> set arms. stmts_loops_decrease (snd arm))"
| "stmt_loops_decrease (CoreStmt_Block body) = stmts_loops_decrease body"
| "stmt_loops_decrease _ = True"
| "stmts_loops_decrease [] = True"
| "stmts_loops_decrease (stmt # stmts) =
    (stmt_loops_decrease stmt \<and> stmts_loops_decrease stmts)"

lemma stmts_loops_decrease_iff:
  "stmts_loops_decrease stmts \<longleftrightarrow> (\<forall>stmt \<in> set stmts. stmt_loops_decrease stmt)"
  by (induction stmts) auto

(* A type substitution does not change the stmt_loops_decrease property. *)
lemma stmt_loops_decrease_subst:
  "stmt_loops_decrease (apply_subst_to_statement subst stmt) = stmt_loops_decrease stmt"
  and stmts_loops_decrease_subst:
  "stmts_loops_decrease (apply_subst_to_statement_list subst stmts) = stmts_loops_decrease stmts"
  by (induction subst stmt and subst stmts
      rule: apply_subst_to_statement_apply_subst_to_statement_list.induct)
     (auto split: prod.splits)

end
