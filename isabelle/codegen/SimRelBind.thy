theory SimRelBind
  imports SimRelVars
begin

(* ========================================================================== *)
(* The simulation proof: the interface of the per-frame relation (binding a const local) *)
(* (minic/DESIGN.md, section 12.3)                                            *)
(* ========================================================================== *)

(* The fourth part of the interface of frame_rel: the state of the body of
   a Let. *)

context codegen_sim
begin
section \<open>Interface: binding a const local\<close>

(* The state of a Let body (and, in 6c, of a by-value parameter): Core
   binds x to a new const cell holding the value v1 of a term of type ty1;
   the generator binds x to a representation rep. The new cell gets the
   region r, which may lie anywhere: in the block of a new scalar variable,
   or at the place of the right-hand side, for an aggregate. The footprint
   grows to F, which has the region and what the value reaches. *)
lemma frame_rel_bind_const:
  assumes "frame_rel cg fm st ms"
    and "core_term_type (CG_TyEnv cg) NotGhost t1 = Some ty1"
    and "value_has_type (CG_TyEnv cg) v1 (ity st ty1)"
    and "FM_Foot fm \<subseteq> F" and "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and "val_at F ms (region_ptr r) (ity st ty1) v1"
    and "rep_at (fm \<lparr> FM_Foot := F \<rparr>) (IS_TyArgs st) ms rep (r, ity st ty1, [])"
    and "rep_kind_ok ty1 rep"
  shows "frame_rel (cg_bind_var cg (let_env (CG_TyEnv cg) x ty1) x rep)
           (fm \<lparr> FM_Typing := FM_Typing fm @ [ity st ty1], FM_Regions := FM_Regions fm @ [r], FM_Foot := F \<rparr>)
           (bind_const_local x v1 st) ms"
  sorry

lemma asz_bind_const [simp]: "asz (bind_const_local x v st) = asz st"
  by (simp add: asz_def Let_def)

lemma szok_bind_const [simp]: "szok (bind_const_local x v st) = szok st"
  unfolding szok_def asz_bind_const ..


end

end
