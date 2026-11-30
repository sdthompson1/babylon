theory SimTermVar
  imports SimPlaceCast
begin

(* ========================================================================== *)
(* The simulation of terms: variables *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Variables\<close>

(* Reading a variable through its representation (read_rep, over the four
   kinds of VarRep, with lazy_addr for a lazy reference). *)
lemma term_sim_Var: "term_sim fuel (CoreTm_Var x)"
  sorry

(* The address of a variable (addr_rep) as the place of its value. A
   variable is an lvalue, so the claim's clause about terms that are not
   lvalues is vacuous. *)
lemma place_sim_Var: "place_sim fuel (CoreTm_Var x)"
  sorry

(* The address of a variable as the location of the lvalue. *)
lemma lvalue_sim_Var: "lvalue_sim fuel (CoreTm_Var x)"
  sorry

end

end
