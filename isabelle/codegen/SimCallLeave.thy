theory SimCallLeave
  imports SimCallOut
begin

(* ========================================================================== *)
(* Stage 6c: leaving the frame of a callee, as the exit of a scope            *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* When a callee returns, call_fun frees the blocks of the callee's stack
   list and puts the caller's variables and stack list back, and Core cuts
   the store back to the caller's cells (restore_scope). That is what the
   exit of a scope does, and frame_scope_exit (SimStmtScope.thy) has the
   relation and the invariant after it. It is stated for one frame: one
   generator environment, and a frame map that the body kept (fm_kept).

   So the callee's final state is first looked at in the caller's shape:
     msv  the callee's final MiniC state with the caller's variables
          (nothing freed; the stack list is the callee's);
     str  the Core state that the call returns (restore_scope);
     fmv  a frame map of the caller for str and msv.
   The caller's relation and invariant for (fmv, str, msv), the frame clause
   from the state msE of the call to msv with the caller's write set, and
   the bound on the write set are the content of the call (the callee's
   exit facts, turned into the caller's). Given them, this theory leaves
   the frame: frame_scope_exit does the freeing.

   msE is the state at the MS_Call, up to blocks that are outside the
   caller's footprint (the return buffer, which the callee wrote:
   inv_outside). It has the caller's variables and stack list. *)

context codegen_sim
begin

lemma call_leave:
  fixes st post str :: "'w InterpState" and ms1 msE msb msv :: "'w MState"
  assumes frE: "frame_rel cg fm st msE" and siE: "stmt_inv cg fm st msE"
    and msv: "msv = msb \<lparr> MS_Locals := MS_Locals ms1 \<rparr>"
    and lE: "MS_Locals msE = MS_Locals ms1" and sE: "MS_Stack msE = MS_Stack ms1"
    and str: "str = restore_scope st post"
    and len: "length (IS_Store st) \<le> length (IS_Store post)"
    and sp: "static_parts_eq st str"
    and ef: "ext_frame (frame_R fm st msE) (frame_X fm st msE) (msE \<lparr> MS_Stack := [] \<rparr>) msv"
    and frv: "frame_rel cg fmv str msv" and siv: "stmt_inv cg fmv str msv"
    and fk: "fm_kept fm fmv (length (IS_Store st))"
    and hp: "FM_Heap fmv \<subseteq> FM_Heap fm \<union> new_blocks msE msv"
    and wl: "wr_le msE (frame_R fmv str msv) (frame_X fmv str msv) (frame_R fm st msE) (frame_X fm st msE)"
    and fm2: "fm2 = fm_cut fmv (length (IS_Store st))"
  shows "\<exists>ms2. scope_exit ms1 msb = Some ms2
           \<and> frame_rel cg fm2 str ms2 \<and> stmt_inv cg fm2 str ms2
           \<and> ext_frame (frame_R fm st msE) (frame_X fm st msE) msE ms2
           \<and> fm_kept fm fm2 (length (IS_Store st))
           \<and> FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks msE ms2
           \<and> wr_le msE (frame_R fm2 str ms2) (frame_X fm2 str ms2) (frame_R fm st msE) (frame_X fm st msE)
           \<and> MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var msE
           \<and> MS_Stack ms2 = MS_Stack ms1 \<and> MS_World ms2 = MS_World msb
           \<and> MM_Next (MS_Mem ms2) = MM_Next (MS_Mem msb) \<and> mem_wf (MS_Mem ms2)
           \<and> (\<forall>b. fmlookup (MM_Blocks (MS_Mem ms2)) b
                    = (if b \<in> set (MS_Stack msb) then None else fmlookup (MM_Blocks (MS_Mem msb)) b))"
proof -
  let ?n = "length (IS_Store st)"
  let ?R = "frame_R fm st msE" and ?X = "frame_X fm st msE"
  have rs: "restore_scope st str = str" unfolding str using len by simp
  have len': "?n \<le> length (IS_Store str)" unfolding str using len by simp
  have ef': "ext_frame (?R \<union> ret_range cg fm st) ?X (msE \<lparr> MS_Stack := [] \<rparr>) msv"
    by (rule ext_frame_mono[OF ef]) simp_all
  from frame_scope_exit[OF frE siE ef' fk hp len' frv siv wl refl refl sp]
  obtain ms2 where ex: "scope_exit msE msv = Some ms2"
    and fr2: "frame_rel cg (fm_cut fmv ?n) (restore_scope st str) ms2"
    and si2: "stmt_inv cg (fm_cut fmv ?n) (restore_scope st str) ms2"
    and fk2: "fm_kept fm (fm_cut fmv ?n) ?n"
    and hp2: "FM_Heap (fm_cut fmv ?n) \<subseteq> FM_Heap fm \<union> new_blocks msE ms2"
    and wl2: "wr_le msE (frame_R (fm_cut fmv ?n) (restore_scope st str) ms2)
                        (frame_X (fm_cut fmv ?n) (restore_scope st str) ms2) ?R ?X"
    and lv2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var msE"
    by (elim exE conjE)
  from se_scope_exit_frame[OF ef fr_mem_wf[OF frE]] obtain ms2' where ex': "scope_exit msE msv = Some ms2'"
    and ef2: "ext_frame ?R ?X msE ms2'"
    and nx2: "MM_Next (MS_Mem ms2') = MM_Next (MS_Mem msv)"
    and lk2: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms2')) b
                 = (if b \<in> set (MS_Stack msv) then None else fmlookup (MM_Blocks (MS_Mem msv)) b)"
    and stk2: "MS_Stack ms2' = MS_Stack msE" and w2: "MS_World ms2' = MS_World msv"
    and wf2: "mem_wf (MS_Mem ms2')"
    by (elim exE conjE)
  have e2: "ms2' = ms2" using ex ex' by simp
  have ex1: "scope_exit ms1 msb = Some ms2"
    using ex unfolding scope_exit_def msv by (auto simp: lE sE split: option.splits)
  show ?thesis
    using ex1 fr2 si2 ef2 fk2 hp2 wl2 lv2 stk2 w2 nx2 wf2 lk2 unfolding rs e2 fm2 msv sE
    by (intro exI[of _ ms2]) simp
qed

end

end
