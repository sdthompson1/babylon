theory SimCallRet
  imports SimCallPure
begin

(* ========================================================================== *)
(* Stage 6c: leaving the frame of a function without ref parameters           *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* The body ran to a `return` (stmt_post in its Return branch). call_fun
   checks the outcome against the return type, frees the blocks of the
   callee's stack list (the parameters and what the body declared and did
   not free itself) and puts the caller's variables and stack list back.

   With no target and no own mutable cell at entry the write set of the
   callee is empty, so its frame clause says that nothing older than the
   frame was written but the return buffer. This theory states what the
   caller's state is after the call in those terms: every block older than
   the call is as it was, except the return buffer, which is still live.

   And no block that the call made is live after it, when the simulation is
   tight. Such a block is not on the callee's stack list, which is freed;
   so by the body's leak_step a mutable cell reaches it when the body
   returns. A cell that the callee made is an owner, and Core has checked
   at the end of the body that it holds no allocated value (st0 is the
   caller's state: the premise is what leave_scope found), so it reaches
   nothing. A cell of the caller holds the value that it held at entry
   (the function has no ref parameter), in blocks that the body did not
   write, so it reaches what it reached: heap blocks that are older than
   the call. *)

context codegen_sim
begin

lemma call_leave_pure:
  fixes stn post st0 :: "'w InterpState" and ms1 ms0 :: "'w MState"
  assumes sp: "stmt_post cg' s2 fmn stn ms0 (MF_Body mf) (Return post v)"
    and wr: "FM_Wr fmn = {}" and mut: "\<forall>a \<in> FM_Mut fmn. a < FM_StoreBase fmn" and ret: "FM_Ret fmn = R"
    and Rold: "\<forall>r. R = Some r \<longrightarrow> fst r < MM_Next (MS_Mem ms1)"
    and cgr: "CG_Ret cg' = ret_kind rty" and cgt: "TE_ReturnType (CG_TyEnv cg') = rty"
    and lf: "lookup_fun prog f = Some mf" and ext: "MF_Extern mf = None"
    and mfr: "MF_Ret mf = rk_cty (ret_kind rty)"
    and bp: "bind_params enc (ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>) (MF_Params mf) vals = Some ms0"
    and wf1: "mem_wf (MS_Mem ms1)"
    and frn: "frame_rel cgn fmn stn ms0" and sin: "stmt_inv cgn fmn stn ms0"
    and hpn: "FM_Heap fmn \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and c1: "\<forall>a \<in> FM_Mut fmn. IS_Store post ! a = IS_Store stn ! a"
    and nl: "\<not> scope_leaks st0 post" and len0: "length (IS_Store st0) \<le> length (IS_Store stn)"
  shows "\<exists>ms2 retv. calls ctx ms1 f vals ms2 retv
       \<and> MS_Globals ms2 = MS_Globals ms1 \<and> MS_Locals ms2 = MS_Locals ms1 \<and> MS_Stack ms2 = MS_Stack ms1
       \<and> MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2) \<and> mem_wf (MS_Mem ms2) \<and> IS_World post = MS_World ms2
       \<and> (\<forall>b < MM_Next (MS_Mem ms1). (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b)
       \<and> (\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None)
       \<and> (case ret_kind rty of
            RK_Scalar cty \<Rightarrow> (\<exists>mv. retv = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
          | RK_Unit \<Rightarrow> retv = None
          | RK_Buf \<Rightarrow> retv = None
              \<and> (\<exists>r bs mem0. R = Some r
                    \<and> mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity post rty)) = Some bs
                    \<and> rep_val genv enc hmap mem0 (ity post rty) v bs))
       \<and> (tight \<longrightarrow> (\<forall>b. MM_Next (MS_Mem ms1) \<le> b \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ms2)) b = None))"
proof -
  let ?N1 = "MM_Next (MS_Mem ms1)"
  let ?msc = "ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>"
  let ?np = "length (MF_Params mf)"
  from stmt_post_ReturnD[OF sp] obtain msb fm' mv cg'' where
    run: "runs ctx ms0 (MF_Body mf) msb (MO_Return mv)" and nmb: "names_ok msb s2"
    and ef: "ext_frame (frame_R fmn stn ms0 \<union> ret_range cg' fmn stn) (frame_X fmn stn ms0) ms0 msb"
    and fk: "fm_kept fmn fm' (length (IS_Store stn))"
    and hp: "FM_Heap fm' \<subseteq> FM_Heap fmn \<union> new_blocks ms0 msb"
    and ln: "length (IS_Store stn) \<le> length (IS_Store post)"
    and cr: "CG_Ret cg'' = CG_Ret cg'" and ct: "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')"
    and frb: "frame_rel cg'' fm' post msb" and sib: "stmt_inv cg'' fm' post msb"
    and wl: "wr_le ms0 (frame_R fm' post msb) (frame_X fm' post msb) (frame_R fmn stn ms0) (frame_X fmn stn ms0)"
    and ro: "ret_ok cg'' fm' post msb v mv"
    and ls: "leak_step fmn stn ms0 fm' post msb"
    by (elim exE conjE)
  have tags: "wr_tags fmn stn = {}" by (rule wr_tags_empty[OF wr]) (use mut in blast)
  have ef0: "ext_frame (ret_range cg' fmn stn) {} ms0 msb"
    using ef unfolding frame_wr_empty(1)[OF tags] frame_wr_empty(2)[OF tags] by simp
  note kept = ef_kept[OF ef0]
  \<comment> \<open>the state that the body started in\<close>
  have nx0: "MM_Next (MS_Mem ms0) = ?N1 + ?np" using bp_next[OF bp] by simp
  have old: "\<And>b. b < ?N1 \<Longrightarrow> fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    using bp_old[OF bp] by simp
  have stk0: "MS_Stack ms0 = rev [?N1 ..< ?N1 + ?np]" using bp_stack[OF bp] by simp
  have live0: "fmlookup (MM_Blocks (MS_Mem ms0)) b \<noteq> None" if "?N1 \<le> b" "b < ?N1 + ?np" for b
  proof -
    from that obtain i where i: "i < ?np" and b: "b = ?N1 + i" by (metis le_Suc_ex nat_add_left_cancel_less)
    show ?thesis unfolding b using bp_new[OF bp i] by simp
  qed
  have wf0: "mem_wf (MS_Mem ms0)" by (rule bind_params_wf[OF bp]) (simp add: wf1)
  have wfb: "mem_wf (MS_Mem msb)" by (rule ef_wf[OF ef0 wf0])
  have gl0: "MS_Globals ms0 = MS_Globals ms1" using bp_globals[OF bp] by simp
  have glb: "MS_Globals msb = MS_Globals ms1" using ef_globals[OF ef0] gl0 by simp
  \<comment> \<open>the stack list of the callee when it returns: live, distinct, no block older than the call\<close>
  from ef_stack[OF ef0] obtain new where stkb: "MS_Stack msb = new @ MS_Stack ms0" and dn: "distinct new"
    and nw: "\<forall>b \<in> set new. MM_Next (MS_Mem ms0) \<le> b \<and> b < MM_Next (MS_Mem msb)
                \<and> fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None"
    by blast
  have dist: "distinct (MS_Stack msb)" unfolding stkb stk0 using dn nw nx0 by auto
  have ge: "?N1 \<le> b" if "b \<in> set (MS_Stack msb)" for b
    using that nw unfolding stkb stk0 nx0 by auto
  have live: "\<forall>b \<in> set (MS_Stack msb). fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None"
  proof
    fix b assume "b \<in> set (MS_Stack msb)"
    then consider "b \<in> set new" | "?N1 \<le> b" "b < ?N1 + ?np" unfolding stkb stk0 by auto
    then show "fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None"
    proof cases
      case 1
      with nw show ?thesis by blast
    next
      case 2
      from live0[OF 2] obtain data where "fmlookup (MM_Blocks (MS_Mem ms0)) b = Some data" by blast
      from frame_kept_live[OF kept this] show ?thesis by auto
    qed
  qed
  from mem_free_all_live[OF dist live] obtain mem2 where
    fr: "mem_free_all (MS_Mem msb) (MS_Stack msb) = Some mem2" and nx2: "MM_Next mem2 = MM_Next (MS_Mem msb)"
    and lk2: "\<forall>b. fmlookup (MM_Blocks mem2) b
                 = (if b \<in> set (MS_Stack msb) then None else fmlookup (MM_Blocks (MS_Mem msb)) b)"
    by blast
  define ms2 where "ms2 = msb \<lparr> MS_Mem := mem2, MS_Locals := MS_Locals ms1, MS_Stack := MS_Stack ms1 \<rparr>"
  have se: "scope_exit ms1 msb = Some ms2" using fr by (simp add: scope_exit_def ms2_def)
  \<comment> \<open>the return value\<close>
  have cr'': "CG_Ret cg'' = ret_kind rty" using cr cgr by simp
  have ct'': "TE_ReturnType (CG_TyEnv cg'') = rty" using ct cgt by simp
  have chk: "check_return (MF_Ret mf) (MO_Return mv) = Some mv"
    using ro unfolding ret_ok_def cr'' mfr
    by (cases "ret_kind rty") (auto simp: check_return_def)
  have call: "calls ctx ms1 f vals ms2 mv"
    by (rule calls_fun[OF _ ext _ run chk se]) (simp_all add: ctx_prog ctx_enc lf bp)
  \<comment> \<open>the blocks older than the call\<close>
  have same2: "fmlookup (MM_Blocks mem2) b = fmlookup (MM_Blocks (MS_Mem msb)) b" if "b < ?N1" for b
    using lk2 ge[of b] that by auto
  have same: "fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    if b: "b < ?N1" and nr: "\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r" for b
  proof -
    have nR: "b' \<notin> {b}" if "(p, n) \<in> ret_range cg' fmn stn" and "p = MP_Addr b' off" for p n b' off
      using that nr unfolding ret_range_def ret by (auto split: option.splits simp: region_ptr_def)
    have "mem_agree {b} (MS_Mem ms0) (MS_Mem msb)"
      by (rule ext_frame_blocks_agree(2)[OF ef0 _ _ nR]) (use b nx0 in auto)
    then have "fmlookup (MM_Blocks (MS_Mem msb)) b = fmlookup (MM_Blocks (MS_Mem ms0)) b"
      unfolding mem_agree_def by simp
    then show ?thesis using same2[OF b] old[OF b] by (simp add: ms2_def)
  qed
  have stays: "fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
    if b: "b < ?N1" and lv: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None" for b
  proof -
    from lv old[OF b] obtain data where "fmlookup (MM_Blocks (MS_Mem ms0)) b = Some data" by auto
    from frame_kept_live[OF kept this] have "fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None" by auto
    then show ?thesis using same2[OF b] by (simp add: ms2_def)
  qed
  have nx: "?N1 \<le> MM_Next (MS_Mem ms2)" using ef_next[OF ef0] nx0 by (simp add: ms2_def nx2)
  have wf2: "mem_wf (MS_Mem ms2)" using mem_wf_free_all[OF wfb fr] by (simp add: ms2_def)
  have wd: "IS_World post = MS_World ms2" using fr_world[OF frb] by (simp add: ms2_def)
  have retv: "case ret_kind rty of
            RK_Scalar cty \<Rightarrow> (\<exists>x. mv = Some x \<and> scalar_val hmap v = Some x \<and> val_has_ty x cty)
          | RK_Unit \<Rightarrow> mv = None
          | RK_Buf \<Rightarrow> mv = None
              \<and> (\<exists>r bs mem0. R = Some r
                    \<and> mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity post rty)) = Some bs
                    \<and> rep_val genv enc hmap mem0 (ity post rty) v bs)"
  proof (cases "ret_kind rty")
    case (RK_Scalar cty)
    with ro show ?thesis unfolding ret_ok_def cr'' by simp
  next
    case RK_Unit
    with ro show ?thesis unfolding ret_ok_def cr'' by simp
  next
    case RK_Buf
    from ro RK_Buf obtain r bs mem0 where mvn: "mv = None" and fr': "FM_Ret fm' = Some r"
      and rd: "mem_read (MS_Mem msb) (region_ptr r) (gsz genv enc (ity post rty)) = Some bs"
      and rep: "rep_val genv enc hmap mem0 (ity post rty) v bs"
      unfolding ret_ok_def cr'' ct'' by auto
    have Rr: "R = Some r" using fk fr' ret unfolding fm_kept_def by simp
    \<comment> \<open>the buffer is older than the call, so it is not a block of the callee's stack list\<close>
    have rold: "fst r < ?N1" using Rold Rr by blast
    have "fmlookup (MM_Blocks (MS_Mem ms2)) (fst r) = fmlookup (MM_Blocks (MS_Mem msb)) (fst r)"
      using same2[OF rold] by (simp add: ms2_def)
    then have rd2: "mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity post rty)) = Some bs"
      using rd by (simp add: mem_read_def region_ptr_def)
    show ?thesis unfolding RK_Buf using mvn Rr rd2 rep by auto
  qed
  \<comment> \<open>no block that the call made is left\<close>
  have gone: "fmlookup (MM_Blocks (MS_Mem ms2)) b = None" if t: tight and b: "?N1 \<le> b" for b
  proof (rule ccontr)
    assume "fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
    then have lb: "fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None" and ns: "b \<notin> set (MS_Stack msb)"
      using lk2[rule_format, of b] by (auto simp: ms2_def split: if_splits)
    have n0: "fmlookup (MM_Blocks (MS_Mem ms0)) b = None"
    proof (rule ccontr)
      assume "fmlookup (MM_Blocks (MS_Mem ms0)) b \<noteq> None"
      then have "b \<in> live_blocks (MS_Mem ms0)" by (simp add: live_blocks_def)
      from mem_wf_live[OF wf0 this] have "b < ?N1 + ?np" using nx0 by simp
      with b have "b \<in> set (MS_Stack ms0)" unfolding stk0 by simp
      with ns show False unfolding stkb by simp
    qed
    from acctD[OF ls_acct[OF ls t] lb] n0 ns have "b \<in> mut_reach fm' post msb" by blast
    then obtain a where a: "a \<in> FM_Mut fm'"
      and ba: "b \<in> cell_reach genv enc (MS_Mem msb) (FM_Typing fm' ! a) (IS_Store post ! a) (FM_Regions fm' ! a)"
      by (rule mut_reachE)
    show False
    proof (cases "length (IS_Store stn) \<le> a")
      case True
      have ow: "a |\<in>| IS_Owned post" by (rule ls_new[OF ls a True])
      have alt: "a < length (IS_Store post)" by (rule mut_len[OF fr_owned[OF frb] a])
      have na: "\<not> is_allocated (IS_ExternAlloc post) (IS_Store post ! a)"
        using nl ow alt True len0 unfolding scope_leaks_def by auto
      from mut_unalloc_reach[OF frb a na] ba show False by simp
    next
      case False
      then have lt: "a < length (IS_Store stn)" by simp
      from fk lt a have an: "a \<in> FM_Mut fmn" and e: "FM_Typing fm' ! a = FM_Typing fmn ! a"
        "FM_Regions fm' ! a = FM_Regions fmn ! a"
        unfolding fm_kept_def by blast+
      have k: "keeps (FM_Foot fmn) ms0 msb"
        unfolding keeps_def
      proof
        show "vars_le ms0 msb" using ef0 unfolding ext_frame_def by blast
        show "mem_agree (FM_Foot fmn) (MS_Mem ms0) (MS_Mem msb)"
          by (rule ext_frame_blocks_agree(2)[OF ef0 fr_foot_below[OF frn] _ ret_range_out[OF si_ret[OF sin]]]) simp
      qed
      from ba have "b \<in> cell_reach genv enc (MS_Mem msb) (FM_Typing fmn ! a) (IS_Store stn ! a) (FM_Regions fmn ! a)"
        unfolding e c1[rule_format, OF an] .
      then have "b \<in> mut_reach fmn stn msb" by (rule mut_reachI[OF an])
      then have "b \<in> mut_reach fmn stn ms0" unfolding mut_reach_keeps[OF frn k] .
      then obtain a' where a': "a' \<in> FM_Mut fmn"
        and "b \<in> cell_reach genv enc (MS_Mem ms0) (FM_Typing fmn ! a') (IS_Store stn ! a') (FM_Regions fmn ! a')"
        by (rule mut_reachE)
      with mut_heap[OF fr_owned[OF frn] a'] hpn have "b < ?N1" by blast
      with b show False by simp
    qed
  qed
  show ?thesis
    using call glb nx wf2 wd same stays retv gone
    by (intro exI[of _ ms2] exI[of _ mv]) (simp add: ms2_def)
qed

end

end
