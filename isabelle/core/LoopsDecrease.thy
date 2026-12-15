theory LoopsDecrease
  imports CoreSyntax
begin

(* Every while loop that can run has a decreases-term. This is one of the
   hypotheses of the termination theorem (core_termination,
   interpreter/CoreTermination.thy).

   The proof body of a CoreStmt_Assert is not looked at: the interpreter never
   runs it, so a loop there cannot keep a program from terminating. *)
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

end
