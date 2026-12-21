theory SimStmtCtl
  imports SimStmtBlock
begin

(* ========================================================================== *)
(* The simulation of statements: control flow                                 *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* The conclusion of a statement claim, stmt_post, speaks of the run of a
   statement list (runs ctx ms S). A loop iteration, the arm of a match and
   the body of a block are not runs of a list from the state of the claim:
   they are runs of a scope, or the run of one statement after another run.
   stmt_res is stmt_post with the run as a parameter, so that the three
   steps that the control statements are made of can be stated once:

     stmt_res_seq    what comes after a statement that continued;
     stmt_res_mext   what comes after the statements of a term;
     stmt_res_scope  a nested scope: the body's conclusion from the state
                     with the empty stack list gives the conclusion of the
                     scope, with restore_scope on the Core side.

   None of them looks at the run: each hands back the run it was given
   (the scope adds the scope exit to it), and the case turns that into the
   run of the generated statement with stmt_res_mono. *)

context codegen_sim
begin

section \<open>The conclusion of a statement, for any run\<close>

definition stmt_res :: "CGEnv \<Rightarrow> CGState \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState
                         \<Rightarrow> ('w MState \<Rightarrow> MOutcome \<Rightarrow> bool) \<Rightarrow> 'w ExecResult \<Rightarrow> bool" where
  "stmt_res cg' s' fm st ms RUN res \<longleftrightarrow>
     (\<exists>ms' out fm'.
        RUN ms' out \<and> names_ok ms' s'
        \<and> ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'
        \<and> fm_kept fm fm' (length (IS_Store st))
        \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
        \<and> leak_step fm st ms fm' (result_state res) ms'
        \<and> (case res of
             Continue st' \<Rightarrow> out = MO_Normal \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> frame_rel cg' fm' st' ms' \<and> stmt_inv cg' fm' st' ms'
                    \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
           | Return st' v \<Rightarrow>
               (\<exists>mv cg''. out = MO_Return mv \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> CG_Ret cg'' = CG_Ret cg'
                    \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')
                    \<and> frame_rel cg'' fm' st' ms' \<and> stmt_inv cg'' fm' st' ms'
                    \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
                    \<and> ret_ok cg'' fm' st' ms' v mv)))"

lemma stmt_post_res: "stmt_post cg' s' fm st ms S res = stmt_res cg' s' fm st ms (runs ctx ms S) res"
  unfolding stmt_post_def stmt_res_def by (rule refl)

lemma stmt_res_mono:
  assumes "stmt_res cg' s' fm st ms RUN res" and "\<And>ms' out. RUN ms' out \<Longrightarrow> RUN' ms' out"
  shows "stmt_res cg' s' fm st ms RUN' res"
proof -
  from assms(1)[unfolded stmt_res_def] obtain ms' out fm' where
    run: "RUN ms' out" and rest: "names_ok ms' s'
        \<and> ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'
        \<and> fm_kept fm fm' (length (IS_Store st))
        \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
        \<and> leak_step fm st ms fm' (result_state res) ms'
        \<and> (case res of
             Continue st' \<Rightarrow> out = MO_Normal \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> frame_rel cg' fm' st' ms' \<and> stmt_inv cg' fm' st' ms'
                    \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
           | Return st' v \<Rightarrow>
               (\<exists>mv cg''. out = MO_Return mv \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> CG_Ret cg'' = CG_Ret cg'
                    \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')
                    \<and> frame_rel cg'' fm' st' ms' \<and> stmt_inv cg'' fm' st' ms'
                    \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
                    \<and> ret_ok cg'' fm' st' ms' v mv))"
    by blast
  show ?thesis
    unfolding stmt_res_def
    by (rule exI[of _ ms'], rule exI[of _ out], rule exI[of _ fm'], rule conjI[OF assms(2)[OF run] rest])
qed

lemma stmt_res_ContinueI:
  assumes "RUN ms' MO_Normal" and "names_ok ms' s'"
    and "ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'"
    and "fm_kept fm fm' (length (IS_Store st))"
    and "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
    and "length (IS_Store st) \<le> length (IS_Store st')"
    and "frame_rel cg' fm' st' ms'" and "stmt_inv cg' fm' st' ms'"
    and "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and "leak_step fm st ms fm' st' ms'"
  shows "stmt_res cg' s' fm st ms RUN (Continue st')"
  unfolding stmt_res_def
  by (rule exI[of _ ms'], rule exI[of _ MO_Normal], rule exI[of _ fm']) (use assms in simp)

lemma stmt_res_ReturnI:
  assumes "RUN ms' (MO_Return mv)" and "names_ok ms' s'"
    and "ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'"
    and "fm_kept fm fm' (length (IS_Store st))"
    and "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
    and "length (IS_Store st) \<le> length (IS_Store st')"
    and "CG_Ret cg'' = CG_Ret cg'" and "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')"
    and "frame_rel cg'' fm' st' ms'" and "stmt_inv cg'' fm' st' ms'"
    and "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and "ret_ok cg'' fm' st' ms' v mv"
    and "leak_step fm st ms fm' st' ms'"
  shows "stmt_res cg' s' fm st ms RUN (Return st' v)"
  unfolding stmt_res_def
  by (rule exI[of _ ms'], rule exI[of _ "MO_Return mv"], rule exI[of _ fm'])
     (use assms in \<open>simp; blast\<close>)

lemma stmt_res_ContinueD:
  assumes "stmt_res cg' s' fm st ms RUN (Continue st')"
  shows "\<exists>ms' fm'. RUN ms' MO_Normal \<and> names_ok ms' s'
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'
           \<and> fm_kept fm fm' (length (IS_Store st))
           \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
           \<and> length (IS_Store st) \<le> length (IS_Store st')
           \<and> frame_rel cg' fm' st' ms' \<and> stmt_inv cg' fm' st' ms'
           \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
           \<and> leak_step fm st ms fm' st' ms'"
  using assms unfolding stmt_res_def by auto

lemma stmt_res_ReturnD:
  assumes "stmt_res cg' s' fm st ms RUN (Return st' v)"
  shows "\<exists>ms' fm' mv cg''. RUN ms' (MO_Return mv) \<and> names_ok ms' s'
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'
           \<and> fm_kept fm fm' (length (IS_Store st))
           \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
           \<and> length (IS_Store st) \<le> length (IS_Store st')
           \<and> CG_Ret cg'' = CG_Ret cg' \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')
           \<and> frame_rel cg'' fm' st' ms' \<and> stmt_inv cg'' fm' st' ms'
           \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
           \<and> ret_ok cg'' fm' st' ms' v mv
           \<and> leak_step fm st ms fm' st' ms'"
  using assms unfolding stmt_res_def by auto

(* The environment of the conclusion matters only through its return kind
   and return type. *)
lemma stmt_res_ret_cong:
  assumes "stmt_res cg1 s' fm st ms RUN (Return st' v)"
    and "CG_Ret cg2 = CG_Ret cg1" and "TE_ReturnType (CG_TyEnv cg2) = TE_ReturnType (CG_TyEnv cg1)"
  shows "stmt_res cg2 s' fm st ms RUN (Return st' v)"
proof -
  have rr: "ret_range cg2 fm st = ret_range cg1 fm st" by (rule ret_range_cong[OF refl assms(3) refl])
  from stmt_res_ReturnD[OF assms(1)] obtain ms' fm' mv cg'' where
    a: "RUN ms' (MO_Return mv)" "names_ok ms' s'"
      "ext_frame (frame_R fm st ms \<union> ret_range cg1 fm st) (frame_X fm st ms) ms ms'"
      "fm_kept fm fm' (length (IS_Store st))"
      "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
      "length (IS_Store st) \<le> length (IS_Store st')"
    and rk: "CG_Ret cg'' = CG_Ret cg1" and rt: "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg1)"
    and b: "frame_rel cg'' fm' st' ms'" "stmt_inv cg'' fm' st' ms'"
      "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
      "ret_ok cg'' fm' st' ms' v mv"
      "leak_step fm st ms fm' st' ms'"
    by (elim exE conjE)
  show ?thesis
    by (rule stmt_res_ReturnI[where cg'' = cg'' and ms' = ms' and fm' = fm' and mv = mv])
       (use a b rk rt rr assms(2,3) in simp_all)
qed


section \<open>After a statement that continued\<close>

(* stmt_post_seq (SimStmtRel.thy) for any run: the conclusion of what comes
   after a statement, from the state that the statement left, is a
   conclusion from the state before it. *)
lemma stmt_res_seq:
  fixes st st1 :: "'w InterpState" and ms ms1 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and ef1: "ext_frame (frame_R fm st ms \<union> ret_range cg1 fm st) (frame_X fm st ms) ms ms1"
    and fk1: "fm_kept fm fm1 (length (IS_Store st))"
    and hp1: "FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ms1"
    and len1: "length (IS_Store st) \<le> length (IS_Store st1)"
    and si1: "stmt_inv cgi fm1 st1 ms1"
    and wl1: "wr_le ms (frame_R fm1 st1 ms1) (frame_X fm1 st1 ms1) (frame_R fm st ms) (frame_X fm st ms)"
    and rr: "TE_ReturnType (CG_TyEnv cg2) = TE_ReturnType (CG_TyEnv cg1)" and ta: "IS_TyArgs st1 = IS_TyArgs st"
    and post2: "stmt_res cg2 s' fm1 st1 ms1 RUN res"
    and ls1: "leak_step fm st ms fm1 st1 ms1"
  shows "stmt_res cg2 s' fm st ms RUN res"
proof -
  let ?R = "frame_R fm st ms" and ?X = "frame_X fm st ms"
  let ?R1 = "frame_R fm1 st1 ms1" and ?X1 = "frame_X fm1 st1 ms1"
  from post2[unfolded stmt_res_def] obtain ms2 out fm2 where
    run2: "RUN ms2 out" and nm: "names_ok ms2 s'"
    and ef2: "ext_frame (?R1 \<union> ret_range cg2 fm1 st1) ?X1 ms1 ms2"
    and fk2: "fm_kept fm1 fm2 (length (IS_Store st1))"
    and hp2: "FM_Heap fm2 \<subseteq> FM_Heap fm1 \<union> new_blocks ms1 ms2"
    and ls2: "leak_step fm1 st1 ms1 fm2 (result_state res) ms2"
    and rest: "case res of
             Continue st' \<Rightarrow> out = MO_Normal \<and> length (IS_Store st1) \<le> length (IS_Store st')
                    \<and> frame_rel cg2 fm2 st' ms2 \<and> stmt_inv cg2 fm2 st' ms2
                    \<and> wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R1 ?X1
           | Return st' v \<Rightarrow>
               (\<exists>mv cg''. out = MO_Return mv \<and> length (IS_Store st1) \<le> length (IS_Store st')
                    \<and> CG_Ret cg'' = CG_Ret cg2
                    \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg2)
                    \<and> frame_rel cg'' fm2 st' ms2 \<and> stmt_inv cg'' fm2 st' ms2
                    \<and> wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R1 ?X1
                    \<and> ret_ok cg'' fm2 st' ms2 v mv)"
    by (elim exE conjE)
  have ret1: "ret_range cg2 fm1 st1 = ret_range cg2 fm st"
    by (rule ret_range_cong) (use fk1 ta in \<open>simp_all add: fm_kept_def\<close>)
  have ret0: "ret_range cg1 fm st = ret_range cg2 fm st"
    by (rule ret_range_cong) (simp_all add: rr)
  note nx1 = ef_next[OF ef1] and nx2 = ef_next[OF ef2]
  have ef: "ext_frame (?R \<union> ret_range cg2 fm st) ?X ms ms2"
    by (rule ext_frame_trans[OF ef1[unfolded ret0] ef2[unfolded ret1] wr_le_Un[OF wl1]
          stack_not_frame_X[OF si1] fr_mem_wf[OF fr]])
  have fk: "fm_kept fm fm2 (length (IS_Store st))" by (rule fm_kept_trans[OF fk1 fk2 len1])
  have hp: "FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
    using hp1 hp2 new_blocks_Un[OF nx1 nx2] by blast
  have wl: "wr_le ms R' X' ?R ?X" if "wr_le ms1 R' X' ?R1 ?X1" for R' X'
    by (rule wr_le_trans[OF wl1 that nx1])
  have stk: "set (MS_Stack ms1) \<subseteq> set (MS_Stack ms2)" using ef2 unfolding ext_frame_def by auto
  have ls: "leak_step fm st ms fm2 (result_state res) ms2"
    by (rule leak_step_trans[OF ls1 ls2 fk2 len1 stk])
  have rest': "case res of
             Continue st' \<Rightarrow> out = MO_Normal \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> frame_rel cg2 fm2 st' ms2 \<and> stmt_inv cg2 fm2 st' ms2
                    \<and> wr_le ms (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R ?X
           | Return st' v \<Rightarrow>
               (\<exists>mv cg''. out = MO_Return mv \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> CG_Ret cg'' = CG_Ret cg2
                    \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg2)
                    \<and> frame_rel cg'' fm2 st' ms2 \<and> stmt_inv cg'' fm2 st' ms2
                    \<and> wr_le ms (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R ?X
                    \<and> ret_ok cg'' fm2 st' ms2 v mv)"
  proof (cases res)
    case (Continue st')
    with rest have "out = MO_Normal" and "length (IS_Store st1) \<le> length (IS_Store st')"
      and "frame_rel cg2 fm2 st' ms2" and "stmt_inv cg2 fm2 st' ms2"
      and "wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R1 ?X1"
      by simp_all
    then show ?thesis unfolding Continue using len1 wl by simp
  next
    case (Return st' v)
    with rest obtain mv cg'' where "out = MO_Return mv" and "length (IS_Store st1) \<le> length (IS_Store st')"
      and "CG_Ret cg'' = CG_Ret cg2" and "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg2)"
      and "frame_rel cg'' fm2 st' ms2" and "stmt_inv cg'' fm2 st' ms2"
      and "wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R1 ?X1"
      and "ret_ok cg'' fm2 st' ms2 v mv"
      by auto
    then show ?thesis unfolding Return using len1 wl by auto
  qed
  show ?thesis
    unfolding stmt_res_def using run2 nm ef fk hp ls rest'
    by (intro exI[of _ ms2] exI[of _ out] exI[of _ fm2] conjI)
qed


section \<open>After the statements of a term\<close>

(* The statements of a term only allocate, and write what they allocated
   (mext): the relation, the invariant and the write set are the same after
   them (frame_rel_mext, stmt_inv_mext, frame_wr_mext), and a conclusion
   from the later state is a conclusion from the earlier one. *)
lemma stmt_res_mext:
  fixes st :: "'w InterpState" and ms ms1 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and mx: "mext ms ms1"
    and post: "stmt_res cg2 s' fm st ms1 RUN res"
  shows "stmt_res cg2 s' fm st ms RUN res"
proof -
  have ef0: "ext_frame {} {} ms ms1" by (rule mext_ext_frame[OF mx fr_mem_wf[OF fr]])
  have ef1: "ext_frame (frame_R fm st ms \<union> ret_range cg2 fm st) (frame_X fm st ms) ms ms1"
    by (rule ext_frame_mono[OF ef0]) simp_all
  have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr si mx])
  have wl1: "wr_le ms (frame_R fm st ms1) (frame_X fm st ms1) (frame_R fm st ms) (frame_X fm st ms)"
    unfolding frame_wr_mext[OF fr si mx] by simp
  show ?thesis
    by (rule stmt_res_seq[OF fr ef1 fm_kept_refl _ order_refl si1 wl1 refl refl post leak_step_mext[OF fr mx]]) simp
qed

(* The same for stmt_post, with the run put together. *)
lemma stmt_post_mext:
  fixes st :: "'w InterpState" and ms ms1 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and mx: "mext ms ms1"
    and run: "runs ctx ms S1 ms1 MO_Normal"
    and post: "stmt_post cg2 s' fm st ms1 S2 res"
  shows "stmt_post cg2 s' fm st ms (S1 @ S2) res"
  unfolding stmt_post_res
  by (rule stmt_res_mono[OF stmt_res_mext[OF fr si mx post[unfolded stmt_post_res]]])
     (rule runs_append[OF run])


section \<open>A nested scope\<close>

(* The Core result of a scope: the result of its body with the scope left. *)
fun scope_result :: "'w InterpState \<Rightarrow> 'w ExecResult \<Rightarrow> 'w ExecResult" where
  "scope_result st (Continue st') = Continue (restore_scope st st')"
| "scope_result st (Return st' v) = Return (restore_scope st st') v"

lemma restore_scope_same [simp]: "restore_scope st st = st"
  by simp

(* The body of a scope was lowered in some environment cgb with the return
   kind and return type of cg (cg_nested cg and what the body's
   declarations made of it), and its conclusion holds from the state with
   the empty stack list. Then the scope, which is the body followed by the
   scope exit, has the conclusion of a statement from the state itself, for
   the environment cg and the Core result with the scope left
   (frame_scope_exit). The generator's state s' is the one after the body;
   the names of the state after the exit are those of the state before the
   scope. *)
lemma stmt_res_scope:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and nm: "names_ok ms s'"
    and rkb: "CG_Ret cgb = CG_Ret cg" and rtb: "TE_ReturnType (CG_TyEnv cgb) = TE_ReturnType (CG_TyEnv cg)"
    and sp: "static_parts_eq st (result_state rb)"
    and pb: "stmt_res cgb sb fm st (ms \<lparr> MS_Stack := [] \<rparr>) RUN rb"
    and nl: "\<not> scope_leaks st (result_state rb)"
  shows "stmt_res cg s' fm st ms (\<lambda>ms2 out. \<exists>ms'. RUN ms' out \<and> scope_exit ms ms' = Some ms2)
           (scope_result st rb)"
proof -
  let ?n = "length (IS_Store st)"
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  let ?RUN = "\<lambda>ms2 out. \<exists>ms'. RUN ms' out \<and> scope_exit ms ms' = Some ms2"
  have rrb: "ret_range cgb fm st = ret_range cg fm st" by (rule ret_range_cong[OF refl rtb refl])
  show ?thesis
  proof (cases rb)
    case (Continue st')
    have "\<exists>ms' fm'. RUN ms' MO_Normal \<and> names_ok ms' sb
           \<and> ext_frame (frame_R fm st ?ms0 \<union> ret_range cgb fm st) (frame_X fm st ?ms0) ?ms0 ms'
           \<and> fm_kept fm fm' ?n
           \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ?ms0 ms'
           \<and> ?n \<le> length (IS_Store st')
           \<and> frame_rel cgb fm' st' ms' \<and> stmt_inv cgb fm' st' ms'
           \<and> wr_le ?ms0 (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ?ms0) (frame_X fm st ?ms0)
           \<and> leak_step fm st ?ms0 fm' st' ms'"
      by (rule stmt_res_ContinueD[OF pb[unfolded Continue]])
    then obtain ms' fm' where run: "RUN ms' MO_Normal"
      and ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ?ms0 ms'"
      and fk: "fm_kept fm fm' ?n"
      and hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
      and len: "?n \<le> length (IS_Store st')"
      and fr': "frame_rel cgb fm' st' ms'" and si': "stmt_inv cgb fm' st' ms'"
      and wl: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
      and ls: "leak_step fm st ms fm' st' ms'"
      unfolding rrb by (simp, elim exE conjE)
    from sp Continue have sp': "static_parts_eq st st'" by simp
    from nl Continue have nl': "\<not> scope_leaks st st'" by simp
    have "\<exists>ms2. scope_exit ms ms' = Some ms2
           \<and> frame_rel cg (fm_cut fm' ?n) (restore_scope st st') ms2
           \<and> stmt_inv cg (fm_cut fm' ?n) (restore_scope st st') ms2
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2
           \<and> fm_kept fm (fm_cut fm' ?n) ?n
           \<and> FM_Heap (fm_cut fm' ?n) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2
           \<and> wr_le ms (frame_R (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)
           \<and> (\<forall>v mv. ret_ok cgb fm' st' ms' v mv
                 \<longrightarrow> ret_ok cg (fm_cut fm' ?n) (restore_scope st st') ms2 v mv)
           \<and> MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
      by (rule frame_scope_exit[OF fr si ef fk hp len fr' si' wl rkb rtb sp'])
    then obtain ms2 where se: "scope_exit ms ms' = Some ms2"
      and fr2: "frame_rel cg (fm_cut fm' ?n) (restore_scope st st') ms2"
      and si2: "stmt_inv cg (fm_cut fm' ?n) (restore_scope st st') ms2"
      and ef2: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
      and fk2: "fm_kept fm (fm_cut fm' ?n) ?n"
      and hp2: "FM_Heap (fm_cut fm' ?n) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
      and wl2: "wr_le ms (frame_R (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)"
      and lk2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
      by (elim exE conjE)
    have run2: "?RUN ms2 MO_Normal" using run se by blast
    have nm2: "names_ok ms2 s'" by (rule names_ok_cong[OF nm lk2])
    have len2: "?n \<le> length (IS_Store (restore_scope st st'))" using len by simp
    have ls2: "leak_step fm st ms (fm_cut fm' ?n) (restore_scope st st') ms2"
      by (rule leak_scope_exit[OF fr si ef fk hp len fr' si' wl rkb rtb sp' ls nl' se])
    show ?thesis
      unfolding Continue scope_result.simps
      by (rule stmt_res_ContinueI[of ?RUN, OF run2 nm2 ef2 fk2 hp2 len2 fr2 si2 wl2 ls2])
  next
    case (Return st' v)
    have "\<exists>ms' fm' mv cg''. RUN ms' (MO_Return mv) \<and> names_ok ms' sb
           \<and> ext_frame (frame_R fm st ?ms0 \<union> ret_range cgb fm st) (frame_X fm st ?ms0) ?ms0 ms'
           \<and> fm_kept fm fm' ?n
           \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ?ms0 ms'
           \<and> ?n \<le> length (IS_Store st')
           \<and> CG_Ret cg'' = CG_Ret cgb \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cgb)
           \<and> frame_rel cg'' fm' st' ms' \<and> stmt_inv cg'' fm' st' ms'
           \<and> wr_le ?ms0 (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ?ms0) (frame_X fm st ?ms0)
           \<and> ret_ok cg'' fm' st' ms' v mv
           \<and> leak_step fm st ?ms0 fm' st' ms'"
      by (rule stmt_res_ReturnD[OF pb[unfolded Return]])
    then obtain ms' fm' mv cg'' where run: "RUN ms' (MO_Return mv)"
      and ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ?ms0 ms'"
      and fk: "fm_kept fm fm' ?n"
      and hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
      and len: "?n \<le> length (IS_Store st')"
      and rk'': "CG_Ret cg'' = CG_Ret cgb" and rt'': "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cgb)"
      and fr': "frame_rel cg'' fm' st' ms'" and si': "stmt_inv cg'' fm' st' ms'"
      and wl: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
      and ro: "ret_ok cg'' fm' st' ms' v mv"
      and ls: "leak_step fm st ms fm' st' ms'"
      unfolding rrb by (simp, elim exE conjE)
    from sp Return have sp': "static_parts_eq st st'" by simp
    from nl Return have nl': "\<not> scope_leaks st st'" by simp
    have "\<exists>ms2. scope_exit ms ms' = Some ms2
           \<and> frame_rel cg (fm_cut fm' ?n) (restore_scope st st') ms2
           \<and> stmt_inv cg (fm_cut fm' ?n) (restore_scope st st') ms2
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2
           \<and> fm_kept fm (fm_cut fm' ?n) ?n
           \<and> FM_Heap (fm_cut fm' ?n) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2
           \<and> wr_le ms (frame_R (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)
           \<and> (\<forall>v mv. ret_ok cg'' fm' st' ms' v mv
                 \<longrightarrow> ret_ok cg (fm_cut fm' ?n) (restore_scope st st') ms2 v mv)
           \<and> MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
      by (rule frame_scope_exit[OF fr si ef fk hp len fr' si' wl rk''[unfolded rkb] rt''[unfolded rtb] sp'])
    then obtain ms2 where se: "scope_exit ms ms' = Some ms2"
      and fr2: "frame_rel cg (fm_cut fm' ?n) (restore_scope st st') ms2"
      and si2: "stmt_inv cg (fm_cut fm' ?n) (restore_scope st st') ms2"
      and ef2: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
      and fk2: "fm_kept fm (fm_cut fm' ?n) ?n"
      and hp2: "FM_Heap (fm_cut fm' ?n) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
      and wl2: "wr_le ms (frame_R (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)"
      and ro2: "\<forall>v mv. ret_ok cg'' fm' st' ms' v mv
                 \<longrightarrow> ret_ok cg (fm_cut fm' ?n) (restore_scope st st') ms2 v mv"
      and lk2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
      by (elim exE conjE)
    have run2: "?RUN ms2 (MO_Return mv)" using run se by blast
    have nm2: "names_ok ms2 s'" by (rule names_ok_cong[OF nm lk2])
    have len2: "?n \<le> length (IS_Store (restore_scope st st'))" using len by simp
    have ls2: "leak_step fm st ms (fm_cut fm' ?n) (restore_scope st st') ms2"
      by (rule leak_scope_exit[OF fr si ef fk hp len fr' si' wl rk''[unfolded rkb] rt''[unfolded rtb] sp' ls nl' se])
    show ?thesis
      unfolding Return scope_result.simps
      by (rule stmt_res_ReturnI[of ?RUN, OF run2 nm2 ef2 fk2 hp2 len2 refl refl fr2 si2 wl2
                ro2[rule_format, OF ro] ls2])
  qed
qed

(* The scope of a list of statements that the claim covers: runs_scope. *)
lemma stmt_post_scope:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and nm: "names_ok ms s'"
    and rkb: "CG_Ret cgb = CG_Ret cg" and rtb: "TE_ReturnType (CG_TyEnv cgb) = TE_ReturnType (CG_TyEnv cg)"
    and sp: "static_parts_eq st (result_state rb)"
    and pb: "stmt_post cgb sb fm st (ms \<lparr> MS_Stack := [] \<rparr>) S rb"
    and nl: "\<not> scope_leaks st (result_state rb)"
  shows "stmt_res cg s' fm st ms (runs_scope ctx ms S) (scope_result st rb)"
  by (rule stmt_res_mono[OF stmt_res_scope[OF fr si nm rkb rtb sp pb[unfolded stmt_post_res] nl]])
     (elim exE conjE, rule runs_scope_I)

(* A scope that is left by a break (the exit of a loop, whose condition's
   statements declared temporaries): nothing was written, the Core state is
   the same, and the scope exit frees the temporaries. The run of the body
   is any run that the statements of terms make (mext from the state with
   the empty stack list). *)
lemma frame_scope_break:
  fixes st :: "'w InterpState" and ms ms1 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s'"
    and mx: "mext (ms \<lparr> MS_Stack := [] \<rparr>) ms1" and nm1: "names_ok ms1 sb"
    and run: "RUN ms1"
  shows "stmt_res cg s' fm st ms (\<lambda>ms2 out. out = MO_Normal \<and> (\<exists>ms'. RUN ms' \<and> scope_exit ms ms' = Some ms2))
           (Continue st)"
proof -
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  have fr0: "frame_rel cg fm st ?ms0" using fr by simp
  have si0: "stmt_inv cg fm st ?ms0" by (rule stmt_inv_stack[OF si])
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr0 mx])
  have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr0 si0 mx])
  have ef0: "ext_frame {} {} ?ms0 ms1" by (rule mext_ext_frame[OF mx fr_mem_wf[OF fr0]])
  have ef1: "ext_frame (frame_R fm st ?ms0 \<union> ret_range cg fm st) (frame_X fm st ?ms0) ?ms0 ms1"
    by (rule ext_frame_mono[OF ef0]) simp_all
  have wl1: "wr_le ?ms0 (frame_R fm st ms1) (frame_X fm st ms1) (frame_R fm st ?ms0) (frame_X fm st ?ms0)"
    unfolding frame_wr_mext[OF fr0 si0 mx] by simp
  have pb: "stmt_res cg sb fm st ?ms0 (\<lambda>ms' out. out = MO_Normal \<and> RUN ms') (Continue st)"
    by (rule stmt_res_ContinueI[where ms' = ms1 and fm' = fm])
       (use run nm1 ef1 fr1 si1 wl1 leak_step_mext[OF fr0 mx] in \<open>simp_all add: new_blocks_def\<close>)
  have "stmt_res cg s' fm st ms
          (\<lambda>ms2 out. \<exists>ms'. (out = MO_Normal \<and> RUN ms') \<and> scope_exit ms ms' = Some ms2)
          (scope_result st (Continue st))"
    by (rule stmt_res_scope[OF fr si nm refl refl _ pb]) (simp_all add: static_parts_eq_refl scope_leaks_def)
  then have "stmt_res cg s' fm st ms
          (\<lambda>ms2 out. \<exists>ms'. (out = MO_Normal \<and> RUN ms') \<and> scope_exit ms ms' = Some ms2) (Continue st)"
    by simp
  then show ?thesis by (rule stmt_res_mono) blast
qed

(* The run of a one-statement list is the run of the statement. *)
lemma runs_single_iff: "runs ctx ms [s] ms' out \<longleftrightarrow> runs1 ctx ms s ms' out"
proof
  assume "runs ctx ms [s] ms' out"
  then obtain fuel where "exec_stmts fuel ctx ms [s] = Inr (ms', out)" unfolding runs_def by blast
  then obtain f where ex: "exec_stmts (Suc f) ctx ms [s] = Inr (ms', out)" by (cases fuel) auto
  then obtain ms1 o1 where e1: "exec_stmt f ctx ms s = Inr (ms1, o1)" by (auto split: sum.splits)
  have "ms1 = ms' \<and> o1 = out"
  proof (cases "o1 = MO_Normal")
    case True
    with ex e1 have "exec_stmts f ctx ms1 [] = Inr (ms', out)" by simp
    then show ?thesis using True by (cases f) auto
  next
    case False
    with ex e1 show ?thesis by (cases o1) auto
  qed
  with e1 show "runs1 ctx ms s ms' out" unfolding runs1_def by blast
qed (rule runs_single)

end

end
