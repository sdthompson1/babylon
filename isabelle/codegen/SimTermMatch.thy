theory SimTermMatch
  imports SimTermStore
begin

(* ========================================================================== *)
(* The simulation of terms: Match *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Match\<close>

(* The scrutinee, its tag (match_tag), the result temporary (temp_for), and
   the chain of arms (arm_cond, if_chain): the arm that Core chooses
   (find_matching_arm) is the one whose statements run, in a nested scope,
   and its result is stored in the temporary (temp_store). *)
lemma term_sim_own_Match:
  assumes IH1: "term_sim k s" and IH2: "\<And>pat body. (pat, body) \<in> set arms \<Longrightarrow> term_sim k body"
  shows "term_sim_own (Suc k) (CoreTm_Match s arms)"
  sorry

end

end
