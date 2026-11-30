theory SimLower
  imports CodeGenTypingTerm
begin

(* ========================================================================== *)
(* The simulation proof: the lowering functions only add names                *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* Every lowering function threads the generator's state, and the set of
   names in use (CS_Used) only grows. Stage 5 has this as a part of
   lowered_ok, under the typing invariant cg_ok; the simulation needs it
   with no hypothesis, for a term that is lowered but not executed (the
   arms of a Match that are not taken): the names of the MiniC state are
   still in use after it. *)

lemma used_le_fresh_name: "fresh_name f hint s = Inr (n, s') \<Longrightarrow> used_le s s'"
  sorry

lemma used_le_local_name: "local_name f x s = Inr (n, s') \<Longrightarrow> used_le s s'"
  sorry

lemma used_le_temp_for: "temp_for cg hint ty s = Inr (r, s') \<Longrightarrow> used_le s s'"
  sorry

lemma used_le_build_desc: "build_desc cg dimsF toTy p s = Inr (r, s') \<Longrightarrow> used_le s s'"
  sorry

lemma used_le_cast_place: "cast_place cg fromTy toTy p s = Inr (r, s') \<Longrightarrow> used_le s s'"
  sorry

lemma used_le_cast_result: "cast_result cg fromTy toTy e s = Inr (r, s') \<Longrightarrow> used_le s s'"
  sorry

lemma used_le_lazy_addr: "lazy_addr cg ll s = Inr (r, s') \<Longrightarrow> used_le s s'"
  sorry

lemma used_le_read_rep: "read_rep cg rep ty s = Inr (r, s') \<Longrightarrow> used_le s s'"
  sorry

lemma used_le_addr_rep: "addr_rep cg rep s = Inr (r, s') \<Longrightarrow> used_le s s'"
  sorry

lemma used_le_match_tag: "match_tag cg scrutTy es s = Inr (r, s') \<Longrightarrow> used_le s s'"
  sorry

lemma arm_cond_state: "arm_cond cg scrutTy tag pat s = Inr (r, s') \<Longrightarrow> s' = s"
  sorry

theorem lower_used_le:
  shows "lower_term cg tm s = Inr (r, s') \<Longrightarrow> used_le s s'"
    and "lower_addr cg tm s = Inr (r, s') \<Longrightarrow> used_le s s'"
    and "lower_call cg f tys args s = Inr (rc, s') \<Longrightarrow> used_le s s'"
  sorry

(* A list of terms lowered one after the other. *)
lemma used_le_lower_terms: "cg_mapM (lower_term cg) tms s = Inr (rs, s') \<Longrightarrow> used_le s s'"
  sorry

end
