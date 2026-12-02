theory SimStmtBind
  imports SimStmtRel
begin

(* ========================================================================== *)
(* The simulation of statements: a var declaration                            *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>A var declaration\<close>

(* The state after `var x = ..`. The statement started in the states st, ms,
   with the relation and the invariant. Core binds x to a new mutable cell
   holding v1. The statements that ran (those of the initialiser, the
   declaration of the MiniC variable n, the store of the value into it)
   wrote only to blocks that they allocated (mext), and left the value in
   the block b of the variable n, which is one of the new blocks: the bytes
   there represent v1, which reaches no block (it was in a value position).
   Then the relation and the invariant hold between the Core state after
   the declaration and the MiniC state ms', for the environment cg' in
   which x has the representation rep and the type ty1, with the new cell
   in FM_Mut; and the write set has grown by a range in a new block only. *)
lemma frame_bind_mut:
  fixes st :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and mx: "mext ms ms'"
    and cgV: "CG_Vars cg' = fmupd x rep (CG_Vars cg)"
    and wf': "tyenv_well_formed (CG_TyEnv cg')" and tables': "same_tables (CG_TyEnv cg')"
    and notghost': "TE_FunctionGhost (CG_TyEnv cg') = NotGhost"
    and ret': "CG_Ret cg' = CG_Ret cg"
    and rty': "TE_ReturnType (CG_TyEnv cg') = TE_ReturnType (CG_TyEnv cg)"
    and tvs: "TE_TypeVars (CG_TyEnv cg') = TE_TypeVars (CG_TyEnv cg)"
    and lkx: "tyenv_lookup_var (CG_TyEnv cg') x = Some ty1"
    and lko: "\<And>y. y \<noteq> x \<Longrightarrow> tyenv_lookup_var (CG_TyEnv cg') y = tyenv_lookup_var (CG_TyEnv cg) y"
    and matches': "state_matches_env (bind_mutable_local x v1 st) (CG_TyEnv cg') (FM_Typing fm @ [ity st ty1])"
    and cty: "is_complete_type ty1"
    and rep: "(rep = VR_Scalar n cty \<and> scalar_ty ty1 = Some cty
                 \<and> MiniCSemantics.lookup_var ms' n = Some (MVar_Scalar cty b))
              \<or> (rep = VR_Buf n \<and> scalar_ty ty1 = None \<and> MiniCSemantics.lookup_var ms' n = Some (MVar_Buf b))"
    and bnew: "b \<in> new_blocks ms ms'"
    and va: "val_at {b} ms' (MP_Addr b 0) (ity st ty1) v1"
    and re: "\<And>mem bs. rep_val genv enc hmap mem (ity st ty1) v1 bs
               \<Longrightarrow> reach_blocks genv enc mem (ity st ty1) v1 bs = {}"
    and fm': "fm' = (fm_push fm (ity st ty1) (b, 0) (MM_Next (MS_Mem ms')))
                      \<lparr> FM_Foot := insert b (FM_Foot fm), FM_Mut := insert (length (IS_Store st)) (FM_Mut fm) \<rparr>"
  shows "frame_rel cg' fm' (bind_mutable_local x v1 st) ms'"
    and "stmt_inv cg' fm' (bind_mutable_local x v1 st) ms'"
    and "wr_le ms (frame_R fm' (bind_mutable_local x v1 st) ms') (frame_X fm' (bind_mutable_local x v1 st) ms')
                  (frame_R fm st ms) (frame_X fm st ms)"
    and "fm_kept fm fm' (length (IS_Store st))" and "FM_Heap fm' = FM_Heap fm"
  sorry

end

end
