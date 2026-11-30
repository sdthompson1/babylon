theory SimTermCall
  imports SimTermBase
begin

(* ========================================================================== *)
(* The simulation of terms: a call inside a term *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>A call inside a term\<close>

(* From the call claim at lower fuel. The function is pure, so Core hands
   back the state it was given (pure_call_state, SimCoreFacts.thy), the call
   has no ref argument, and its frame clause with the equal worlds is mext
   (ext_frame_mext). The result is the value, the return buffer (loaded if
   the static type is scalar), or a dummy place for the unit type. *)
lemma term_sim_own_FunctionCall:
  assumes IH: "call_sim k f tys args"
  shows "term_sim_own (Suc k) (CoreTm_FunctionCall f tys args)"
  sorry

end

end
