theory SimTermAgg
  imports SimTermStore
begin

(* ========================================================================== *)
(* The simulation of terms: constructors and records *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>The constructor of a variant\<close>

(* A buffer temporary: the tag is stored, then the payload's statements run,
   then the payload is stored after the tag. *)
lemma term_sim_own_VariantCtor:
  assumes IH: "term_sim k t"
  shows "term_sim_own (Suc k) (CoreTm_VariantCtor c tys t)"
  sorry


section \<open>Records\<close>

(* A buffer temporary; each field is stored right after its statements.
   Core evaluates the fields as a list (interp_term_list), each at a fuel of
   its own below k. *)
lemma term_sim_own_Record:
  assumes IH: "\<And>j t. j < k \<Longrightarrow> t \<in> snd ` set flds \<Longrightarrow> term_sim j t"
  shows "term_sim_own (Suc k) (CoreTm_Record flds)"
  sorry

end

end
