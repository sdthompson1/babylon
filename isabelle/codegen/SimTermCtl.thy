theory SimTermCtl
  imports SimTermBase
begin

(* ========================================================================== *)
(* The simulation of terms: the short-circuit operators *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>The short-circuit operators\<close>

(* And, Or and Implies: the statements of the right operand run in a nested
   scope, and only when the left operand does not decide the result. *)
lemma term_sim_Binop_sc:
  assumes sc: "binop_of op = None" and IH1: "term_sim k t1" and IH2: "term_sim k t2"
  shows "term_sim (Suc k) (CoreTm_Binop op t1 t2)"
  sorry

end

end
