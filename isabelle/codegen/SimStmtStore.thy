theory SimStmtStore
  imports SimStmtRel
begin

(* ========================================================================== *)
(* The simulation of statements: a store through a writable location          *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Writable locations\<close>

(* What interp_lvalue gives in writable mode is a location that the frame
   can write: in one of its own cells, or at a path that extends the path
   of a target. *)
lemma lvalue_writable:
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and lv: "interp_lvalue d fuel True st tm = Inr (adr, path)"
  shows "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
    and "adr \<in> FM_Mut fm" and "adr < length (IS_Store st)" and "FM_Alias fm adr = None"
  sorry

(* The bytes at a place of a path in a cell represent the value at the
   path. *)
lemma lv_place_read:
  assumes fr: "frame_rel cg fm st ms" and adr: "adr < length (IS_Store st)" and pl: "FM_Alias fm adr = None"
    and lp: "lv_place G fm ms adr path q"
    and gv: "get_value_at_path (IS_Store st ! adr) path = Inr vold"
  shows "\<exists>ty' bs0. type_at_path genv (FM_Typing fm ! adr) path = Some ty'
            \<and> mem_read (MS_Mem ms) q (gsz genv enc ty') = Some bs0
            \<and> rep_val genv enc hmap (MS_Mem ms) ty' vold bs0"
  sorry

(* Such a location is covered by the frame's write set. (Proved here for a
   path without array casts.) *)
lemma frame_covers:
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and adr: "adr < length (IS_Store st)"
    and wl: "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
    and nc: "no_cast path"
  shows "loc_covered fm st ms adr path (frame_R fm st ms) (frame_X fm st ms)"
  sorry


section \<open>Sharing: a write under a const cell\<close>

(* The sharing clause is what keeps a cell that the frame cannot write: a
   write inside the frame's write set leaves the bytes of the cell, its
   representation, and what it reaches and reads as they were. The cell may
   be a view (a descriptor whose data pointer points into a block that the
   write set has ranges in): the ranges are compared as bytes. *)
lemma prot_write:
  fixes ms :: "'w MState"
  assumes pr: "prot_ok fm st ms ty v r"
    and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
    and wr: "mem_write (MS_Mem ms) (MP_Addr b off) new = Some m'"
    and ri: "range_in (MP_Addr b off, length new) (frame_R fm st ms) (frame_X fm st ms)"
  shows "cell_rep genv enc hmap m' ty v r"
    and "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    and "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
  sorry


section \<open>A store\<close>

(* The state after a store through a writable location: Core updates the
   cell adr at the path with v', which reaches no block (the right-hand side
   of an assignment is in a value position); MiniC writes the bytes bs' of
   v' at a place q of the path. The relation and the invariant hold again,
   the store is inside the frame's write set, and the write set has not
   grown. (For a path without array casts.) *)
lemma frame_store:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and adr: "adr < length (IS_Store st)"
    and wl: "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
    and nc: "no_cast path"
    and pl: "lv_place G fm ms adr path q"
    and tp: "type_at_path genv (FM_Typing fm ! adr) path = Some ty'" and cty: "is_complete_type ty'"
    and upd: "update_value_at_path (IS_Store st ! adr) path v' = Inr w"
    and rep': "rep_val genv enc hmap (MS_Mem ms) ty' v' bs'"
    and re': "reach_blocks genv enc (MS_Mem ms) ty' v' bs' = {}"
    and wr: "mem_write (MS_Mem ms) q bs' = Some m'"
    and sm: "state_matches_env (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (CG_TyEnv cg) (FM_Typing fm)"
  shows "frame_rel cg fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "stmt_inv cg fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "wr_le ms (frame_R fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_X fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_R fm st ms) (frame_X fm st ms)"
  sorry

end

end
