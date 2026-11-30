theory SimTermAddr
  imports SimTerm1 SimTermVar SimTermProj SimTermCast SimTermCtl SimTermMatch SimTermLet SimTermCall SimTermAgg SimTermArr
begin

(* ========================================================================== *)
(* The simulation of terms: the places of terms that are not lvalue-shaped    *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

(* lower_addr of a term that is not a variable, a projection or an array
   cast gives either the result of lower_term, when that is a place in
   storage of the term's own (an array literal, a constructor, a record, and
   the aggregate results of a call, a Match, a Sizeof and a Default), or
   the address of a temporary into which the result is stored. This theory
   proves the place claim for these forms from the term claim at the same
   fuel, and the claims that are vacuous: the ghost forms, the lvalue claim
   of a term that is not lvalue-shaped, and every claim at fuel 0. *)

context codegen_sim
begin

section \<open>Fuel 0 and the ghost forms\<close>

lemma term_sim_0: "term_sim 0 tm"
  sorry

lemma terms_sim_0: "terms_sim 0 tms"
  sorry

lemma place_sim_0: "place_sim 0 tm"
  sorry

lemma lvalue_sim_0: "lvalue_sim 0 tm"
  sorry

lemma term_sim_Quantifier: "term_sim fuel (CoreTm_Quantifier q x ty t)"
  sorry

lemma term_sim_Allocated: "term_sim fuel (CoreTm_Allocated t)"
  sorry

lemma place_sim_Quantifier: "place_sim fuel (CoreTm_Quantifier q x ty t)"
  sorry

lemma place_sim_Allocated: "place_sim fuel (CoreTm_Allocated t)"
  sorry

(* interp_lvalue is a TypeError on a term that is not lvalue-shaped. *)
lemma lvalue_sim_other:
  assumes "\<not> lvalue_shape tm"
  shows "lvalue_sim fuel tm"
  sorry


section \<open>A value in a temporary\<close>

lemma place_sim_LitBool: "place_sim fuel (CoreTm_LitBool b)"
  sorry

lemma place_sim_LitInt: "place_sim fuel (CoreTm_LitInt i)"
  sorry

lemma place_sim_Unop:
  assumes "term_sim fuel (CoreTm_Unop op t)"
  shows "place_sim fuel (CoreTm_Unop op t)"
  sorry

lemma place_sim_Binop:
  assumes "term_sim fuel (CoreTm_Binop op t1 t2)"
  shows "place_sim fuel (CoreTm_Binop op t1 t2)"
  sorry

lemma place_sim_Cast_other:
  assumes "\<not> is_array_type ty" and "term_sim fuel (CoreTm_Cast ty t)"
  shows "place_sim fuel (CoreTm_Cast ty t)"
  sorry

(* The result of a Let is copied, whatever its type: it is a value of its
   own, where lower_term gives the place of the body, which may be a
   variable. The body is in a value position, so the value is not allocated
   and the copy reaches no block. *)
lemma place_sim_Let:
  assumes "term_sim fuel (CoreTm_Let x t1 t2)"
  shows "place_sim fuel (CoreTm_Let x t1 t2)"
  sorry


section \<open>Terms that are their own place\<close>

lemma place_sim_LitArray:
  assumes "term_sim_own fuel (CoreTm_LitArray ety tms)"
  shows "place_sim fuel (CoreTm_LitArray ety tms)"
  sorry

lemma place_sim_VariantCtor:
  assumes "term_sim_own fuel (CoreTm_VariantCtor c tys t)"
  shows "place_sim fuel (CoreTm_VariantCtor c tys t)"
  sorry

lemma place_sim_Record:
  assumes "term_sim_own fuel (CoreTm_Record flds)"
  shows "place_sim fuel (CoreTm_Record flds)"
  sorry

(* A scalar result goes into a temporary; an aggregate result is the place. *)
lemma place_sim_FunctionCall:
  assumes "term_sim_own fuel (CoreTm_FunctionCall f tys args)"
  shows "place_sim fuel (CoreTm_FunctionCall f tys args)"
  sorry

lemma place_sim_Match:
  assumes "term_sim_own fuel (CoreTm_Match s arms)"
  shows "place_sim fuel (CoreTm_Match s arms)"
  sorry

lemma place_sim_Sizeof:
  assumes "term_sim_own fuel (CoreTm_Sizeof t)"
  shows "place_sim fuel (CoreTm_Sizeof t)"
  sorry

lemma place_sim_Default:
  assumes "term_sim_own fuel (CoreTm_Default ty)"
  shows "place_sim fuel (CoreTm_Default ty)"
  sorry

end

end
