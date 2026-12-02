theory SimStmtScope
  imports SimStmtRel
begin

(* ========================================================================== *)
(* The simulation of statements: leaving a scope                              *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Leaving a scope\<close>

(* The frame map when the cells from n on are dropped. *)
definition fm_cut :: "FrameMap \<Rightarrow> nat \<Rightarrow> FrameMap" where
  "fm_cut fm n = fm \<lparr> FM_Typing := take n (FM_Typing fm), FM_Regions := take n (FM_Regions fm),
                      FM_Bound := take n (FM_Bound fm), FM_Mut := FM_Mut fm \<inter> {..<n} \<rparr>"

(* A nested scope was entered in the states st, ms (with the relation and
   the invariant, for the environment cg) and its body ran from ms with an
   empty stack list to st', ms' (with the relation and the invariant for
   some environment cg' of the same function, and the frame clause of a
   statement). Then the scope exit succeeds, freeing the blocks that the
   body declared, and the relation and the invariant hold for cg between
   restore_scope st st' and the state after the exit: the surviving cells
   have their regions in blocks older than the scope and reach only heap
   blocks and blocks older than themselves (heap_ok), none of which the exit
   frees; what the variables of cg say held in every state that the frame
   clause allows (aux_stable at the entry), whether or not the body shadowed
   them. *)
lemma frame_scope_exit:
  fixes st st' :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) (ms \<lparr> MS_Stack := [] \<rparr>) ms'"
    and fk: "fm_kept fm fm' (length (IS_Store st))"
    and hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
    and len: "length (IS_Store st) \<le> length (IS_Store st')"
    and fr': "frame_rel cg' fm' st' ms'" and si': "stmt_inv cg' fm' st' ms'"
    and wl: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and rk: "CG_Ret cg' = CG_Ret cg" and rt: "TE_ReturnType (CG_TyEnv cg') = TE_ReturnType (CG_TyEnv cg)"
    and sp: "static_parts_eq st st'"
  shows "\<exists>ms2. scope_exit ms ms' = Some ms2
           \<and> frame_rel cg (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2
           \<and> stmt_inv cg (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2
           \<and> fm_kept fm (fm_cut fm' (length (IS_Store st))) (length (IS_Store st))
           \<and> FM_Heap (fm_cut fm' (length (IS_Store st))) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2
           \<and> wr_le ms (frame_R (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)
           \<and> (\<forall>v mv. ret_ok cg' fm' st' ms' v mv
                 \<longrightarrow> ret_ok cg (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2 v mv)
           \<and> MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
  sorry

end

end
