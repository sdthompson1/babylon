theory SimTermArr
  imports SimTermStore
begin

(* ========================================================================== *)
(* The simulation of terms: array literals *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Array literals\<close>

(* The array temporary is declared first, then all the statements of the
   elements run, then all the stores. The result of element k has to
   survive the stores of the elements before it, which write the array
   temporary: a block that is older than the element's own statements and
   not in the footprint. *)
lemma term_sim_own_LitArray:
  assumes IH: "terms_sim k tms"
  shows "term_sim_own (Suc k) (CoreTm_LitArray ety tms)"
  sorry

end

end
