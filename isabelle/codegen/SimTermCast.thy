theory SimTermCast
  imports SimTermProj SimPlaceCast
begin

(* ========================================================================== *)
(* The simulation of terms: casts *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Casts\<close>

(* lower_term: a numeric cast of the value (cast_result gives ME_Cast), or an
   array cast of the place that lower_term gives for the operand
   (cast_place). *)
lemma term_sim_Cast:
  assumes IH: "term_sim k t"
  shows "term_sim (Suc k) (CoreTm_Cast ty t)"
  sorry

(* lower_addr of an array cast: the cast of the place of the operand. (The
   place of a cast that is not an array cast is a temporary:
   SimTermAddr.thy.) *)
lemma place_sim_Cast_array:
  assumes arr: "is_array_type ty" and IH: "place_sim k t"
  shows "place_sim (Suc k) (CoreTm_Cast ty t)"
  sorry

(* The location of an array cast of an lvalue: one more step of the path. *)
lemma lvalue_sim_Cast:
  assumes IH: "lvalue_sim k t"
  shows "lvalue_sim (Suc k) (CoreTm_Cast ty t)"
  sorry

end

end
