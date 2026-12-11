theory SimCallExtRun
  imports SimCallExtArgs RepValLive SimLeafLoc
begin

(* ========================================================================== *)
(* Stage 6d: the MS_Call of an extern function, any parameters                *)
(* (minic/DESIGN.md, sections 6.2 and 12)                                     *)
(* ========================================================================== *)

(* The MS_Call of an extern function at a call site (call_site,
   SimCallStmt.thy). Three parts:

   - the premise of the hypothesis extern_rep holds of the arguments
     (xs_args_rep, SimCallExtArgs.thy): each is represented, the pieces of
     the ref arguments are apart, what is only read is apart from them;
   - the model runs (xs_call): extern_rep gives the memory that it hands
     back, with the frame condition and the results;
   - the caller's relation and invariant hold in that memory, for the store
     that apply_ref_updates gives and a frame map with the heap blocks
     after the call (xs_after, by frame_change_heap). *)

section \<open>The updates of the ref arguments, in Core\<close>

lemma apply_ref_updates_store:
  "apply_ref_updates s locs us = Inr s' \<Longrightarrow> s' = s \<lparr> IS_Store := IS_Store s' \<rparr>"
proof (induction locs arbitrary: s us)
  case Nil
  then show ?case by (cases us) simp_all
next
  case (Cons l locs)
  obtain addr path where l: "l = (addr, path)" by (cases l)
  from Cons.prems obtain u us' where us: "us = u # us'" unfolding l by (cases us) simp_all
  from Cons.prems[unfolded l us] obtain w where
    rec: "apply_ref_updates (s \<lparr> IS_Store := (IS_Store s)[addr := w] \<rparr>) locs us' = Inr s'"
    by (auto simp: Let_def split: sum.splits)
  from Cons.IH[OF rec] show ?case by simp
qed

(* A path that every updated location extends, or does not alias, or that is
   in another cell, is valid after the updates. *)
lemma apply_ref_updates_valid:
  "apply_ref_updates s locs us = Inr s' \<Longrightarrow> get_value_at_path (IS_Store s ! a) pa = Inr v0
   \<Longrightarrow> \<forall>l \<in> set locs. fst l \<noteq> a \<or> (\<exists>rest. snd l = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, snd l)
   \<Longrightarrow> \<exists>v. get_value_at_path (IS_Store s' ! a) pa = Inr v"
proof (induction locs arbitrary: s us v0)
  case Nil
  then show ?case by (cases us) auto
next
  case (Cons l locs)
  obtain addr path where l: "l = (addr, path)" by (cases l)
  from Cons.prems(1) obtain u us' where us: "us = u # us'" unfolding l by (cases us) simp_all
  from Cons.prems(1)[unfolded l us] obtain w where
    upd: "update_value_at_path (IS_Store s ! addr) path u = Inr w"
    and rec: "apply_ref_updates (s \<lparr> IS_Store := (IS_Store s)[addr := w] \<rparr>) locs us' = Inr s'"
    by (auto simp: Let_def split: sum.splits)
  have "\<exists>v1. get_value_at_path ((IS_Store s)[addr := w] ! a) pa = Inr v1"
  proof (cases "addr = a \<and> a < length (IS_Store s)")
    case False
    then show ?thesis using Cons.prems(2) by (cases "addr = a") (simp_all add: list_update_beyond)
  next
    case True
    from Cons.prems(3) True have "(\<exists>rest. path = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, path)"
      unfolding l by auto
    then have "\<exists>v1. get_value_at_path w pa = Inr v1"
    proof
      assume "\<exists>rest. path = pa @ rest"
      then obtain rest where pe: "path = pa @ rest" ..
      from update_get_prefix[OF upd[unfolded pe]] show ?thesis by blast
    next
      assume na: "\<not> lvalues_alias (a, pa) (a, path)"
      then have n1: "\<not> path_prefix (strip_casts path) (strip_casts pa)"
        and n2: "\<not> path_prefix (strip_casts pa) (strip_casts path)" by (simp_all add: lvalues_alias_def)
      have g: "get_value_at_path (IS_Store s ! addr) pa = Inr v0" using Cons.prems(2) True by simp
      have "get_value_at_path w pa = Inr v0" by (rule update_get_other[OF upd n1 n2 g])
      then show ?thesis by blast
    qed
    then show ?thesis using True by simp
  qed
  then obtain v1 where g1: "get_value_at_path (IS_Store (s \<lparr> IS_Store := (IS_Store s)[addr := w] \<rparr>) ! a) pa = Inr v1"
    by auto
  have rest: "\<forall>l \<in> set locs. fst l \<noteq> a \<or> (\<exists>rest. snd l = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, snd l)"
    using Cons.prems(3) by simp
  show ?case by (rule Cons.IH[OF rec g1 rest])
qed

(* A location that does not alias a path does not alias it when it is
   extended. *)
lemma not_alias_extend:
  assumes "\<not> lvalues_alias (a, pa) (a, p0)"
  shows "\<not> lvalues_alias (a, pa) (a, p0 @ rest)"
proof -
  from assms have "\<not> lvalues_alias (a, p0) (a, pa)" using lvalues_alias_sym by blast
  from lvalues_alias_extend[OF this, of rest] show ?thesis by (simp add: lvalues_alias_def)
qed


section \<open>The caller's state after the model ran\<close>

(* The setting: the entry (ext_entry), the results of the Core function, the
   state st' that the updates of the ref arguments give, and the memory mem'
   that the model handed back, with what extern_rep says of it. *)
locale ext_exit = ext_entry +
  fixes E and w' and us and v and st' and mem' and r
  assumes Er: "E (IS_World st) (map (ity st) tys) vs = (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    and fk: "frame_kept (pieces_R cs.xpcs) (pieces_X cs.xpcs) (MS_Mem ms1) mem'"
    and nx: "MM_Next (MS_Mem ms1) \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info (map (ity st) tys) vs (MS_Mem ms1) mem' rvals avals us v r"
begin

subsection \<open>The states\<close>

(* The memory of the call with the return buffer as the model left it: the
   caller's relation and invariant hold in it as in ms1 (ce_caller_inv), and
   from it the model's memory is one that the caller's frame clause allows. *)
definition xmemE :: MMem where
  "xmemE = (case R of
              None \<Rightarrow> MS_Mem ms1
            | Some rr \<Rightarrow> (case fmlookup (MM_Blocks mem') (fst rr) of
                            None \<Rightarrow> MS_Mem ms1
                          | Some data \<Rightarrow> (MS_Mem ms1) \<lparr> MM_Blocks := fmupd (fst rr) data (MM_Blocks (MS_Mem ms1)) \<rparr>))"

abbreviation "xmsE \<equiv> ms1 \<lparr> MS_Mem := xmemE \<rparr>"
abbreviation "xms2 \<equiv> ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>"

(* The heap blocks after the call: those that no piece of the call reached,
   and what the updates reach. *)
definition xnew :: "nat \<Rightarrow> nat set" where
  "xnew n = snd (ptr_piece genv enc mem' (ref_ty info (map (ity st) tys) n) (us ! n) (ref_ptr info avals n))"

definition xH2 :: "nat set" where
  "xH2 = (FM_Heap fm - pieces_X cs.xpcs) \<union> (\<Union>n < length (ref_params info). xnew n)"

lemma xx_st': "st' = st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>"
  by (rule trans[OF apply_ref_updates_store[OF aru]]) simp

lemma xx_len: "length (IS_Store st') = length (IS_Store st)"
  using apply_ref_updates_frame[OF aru] by simp

(* The return buffer: an old block outside F1, live after the call. *)
lemma xx_buf:
  assumes Rr: "R = Some rr"
  shows "fst rr < MM_Next (MS_Mem ms1)" and "fst rr \<notin> F1" and "fst rr \<notin> frame_X fm st ms1"
    and "\<exists>data. fmlookup (MM_Blocks mem') (fst rr) = Some data"
proof -
  from Rr rnone have rk: "ret_kind (FI_ReturnType info) = RK_Buf" by auto
  from rbuf[rule_format, OF rk] Rr obtain b where rr: "rr = (b, 0)" and b1: "b < MM_Next (MS_Mem ms1)"
    and bF: "b \<notin> F1"
    and pr: "ptr_range_ok (MS_Mem ms1) (MP_Addr b 0) (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
    by auto
  show "fst rr < MM_Next (MS_Mem ms1)" and "fst rr \<notin> F1" using b1 bF rr by simp_all
  show "fst rr \<notin> frame_X fm st ms1" using frame_X_foot[OF fr si] F1 bF rr by auto
  from pr obtain data where l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data"
    by (auto simp: ptr_range_ok_def split: option.splits)
  have bX: "b \<notin> pieces_X cs.xpcs" using xe_X ce_X_old F1 bF by blast
  from frame_kept_live[OF fk l1 bX] show "\<exists>data. fmlookup (MM_Blocks mem') (fst rr) = Some data"
    unfolding rr by auto
qed

lemma xx_E:
  shows xx_nxE: "MM_Next xmemE = MM_Next (MS_Mem ms1)"
    and xx_sameE: "\<forall>b. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
                     fmlookup (MM_Blocks xmemE) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and xx_bufE: "\<forall>rr. R = Some rr \<longrightarrow> fmlookup (MM_Blocks xmemE) (fst rr) = fmlookup (MM_Blocks mem') (fst rr)"
    and xx_wfE: "mem_wf xmemE"
proof -
  show "MM_Next xmemE = MM_Next (MS_Mem ms1)"
    unfolding xmemE_def by (simp split: option.splits)
  show "\<forall>b. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
            fmlookup (MM_Blocks xmemE) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    unfolding xmemE_def by (auto split: option.splits)
  show "\<forall>rr. R = Some rr \<longrightarrow> fmlookup (MM_Blocks xmemE) (fst rr) = fmlookup (MM_Blocks mem') (fst rr)"
  proof (intro allI impI)
    fix rr assume Rr: "R = Some rr"
    from xx_buf(4)[OF Rr] obtain data where "fmlookup (MM_Blocks mem') (fst rr) = Some data" by blast
    then show "fmlookup (MM_Blocks xmemE) (fst rr) = fmlookup (MM_Blocks mem') (fst rr)"
      unfolding xmemE_def by (simp add: Rr)
  qed
  show "mem_wf xmemE"
  proof (cases R)
    case None
    then show ?thesis unfolding xmemE_def using fr_mem_wf[OF fr] by simp
  next
    case (Some rr)
    from xx_buf(1)[OF Some] fr_mem_wf[OF fr] show ?thesis
      unfolding xmemE_def mem_wf_def by (auto simp: Some split: option.splits)
  qed
qed

lemma xx_liveE: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks xmemE) b \<noteq> None"
proof (intro allI impI)
  fix b assume lv: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
  show "fmlookup (MM_Blocks xmemE) b \<noteq> None"
  proof (cases "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr")
    case True
    with xx_sameE lv show ?thesis by simp
  next
    case False
    then obtain rr where Rr: "R = Some rr" and b: "b = fst rr" by blast
    from xx_buf(4)[OF Rr] xx_bufE Rr show ?thesis unfolding b by auto
  qed
qed

(* The caller's relation and invariant with the buffer as the model left
   it. *)
lemma xx_caller:
  shows xx_frE: "frame_rel cg fm st xmsE" and xx_siE: "stmt_inv cg fm st xmsE"
    and xx_RE: "frame_R fm st xmsE = frame_R fm st ms1" and xx_XE: "frame_X fm st xmsE = frame_X fm st ms1"
proof -
  have sameE: "\<forall>b. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
                 fmlookup (MM_Blocks (MS_Mem xmsE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    using xx_sameE by simp
  note ci = ce_caller_inv[where msE = xmsE, OF _ _ _ _ _ _ sameE]
  show "frame_rel cg fm st xmsE" by (rule ci(1)) (simp_all add: xx_nxE xx_wfE)
  show "stmt_inv cg fm st xmsE" by (rule ci(2)) (simp_all add: xx_nxE xx_wfE)
  show "frame_R fm st xmsE = frame_R fm st ms1" by (rule ci(3)) (simp_all add: xx_nxE xx_wfE)
  show "frame_X fm st xmsE = frame_X fm st ms1" by (rule ci(4)) (simp_all add: xx_nxE xx_wfE)
qed


subsection \<open>The frame clause\<close>

(* What the model left alone, in terms of the caller's write set: the pieces
   of the call are inside it (ce_R_inside, ce_X_sub). *)
lemma xx_kept: "frame_kept (frame_R fm st ms1) (frame_X fm st ms1) xmemE mem'"
  unfolding frame_kept_def
proof (intro conjI allI impI)
  fix b data assume lk: "fmlookup (MM_Blocks xmemE) b = Some data" and bX: "b \<notin> frame_X fm st ms1"
  show "\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
          \<and> (\<forall>n < length data.
                (\<forall>(p, len) \<in> frame_R fm st ms1. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> n \<and> n < ofs + len))
                \<longrightarrow> data' ! n = data ! n)"
  proof (cases "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr")
    case False
    then obtain rr where Rr: "R = Some rr" and b: "b = fst rr" by blast
    from xx_bufE Rr lk have "fmlookup (MM_Blocks mem') b = Some data" unfolding b by simp
    then show ?thesis by simp
  next
    case nb: True
    with xx_sameE lk have l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data" by simp
    have bX': "b \<notin> pieces_X cs.xpcs" using xe_X ce_X_sub bX by blast
    from frame_kept_live[OF fk l1 bX'] obtain data' where l': "fmlookup (MM_Blocks mem') b = Some data'"
      and len: "length data' = length data"
      and eqs: "\<forall>n < length data.
                  (\<forall>ofs len. (MP_Addr b ofs, len) \<in> pieces_R cs.xpcs \<longrightarrow> \<not> (ofs \<le> n \<and> n < ofs + len))
                  \<longrightarrow> data' ! n = data ! n"
      by blast
    have "data' ! n = data ! n"
      if n: "n < length data"
        and out: "\<forall>(p, len) \<in> frame_R fm st ms1. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> n \<and> n < ofs + len)" for n
    proof (rule eqs[rule_format, OF n])
      fix ofs len assume rin: "(MP_Addr b ofs, len) \<in> pieces_R cs.xpcs"
      from xe_R[OF rin] nb have "(MP_Addr b ofs, len) \<in> frame_R fmn stn ms0" by auto
      from ce_R_inside[OF this] obtain rg0 where r0: "rg0 \<in> frame_R fm st ms1"
        and ins: "inside (MP_Addr b ofs, len) rg0 (frame_X fm st ms1)" by blast
      from ins[unfolded inside_def, rule_format, of b ofs] bX obtain off1 where
        f0: "fst rg0 = MP_Addr b off1" and le1: "off1 \<le> ofs" and le2: "ofs + len \<le> off1 + snd rg0" by auto
      have "(MP_Addr b off1, snd rg0) \<in> frame_R fm st ms1" using r0 f0 by (metis prod.collapse)
      with out have "\<not> (off1 \<le> n \<and> n < off1 + snd rg0)" by blast
      with le1 le2 show "\<not> (ofs \<le> n \<and> n < ofs + len)" by auto
    qed
    with l' len show ?thesis by blast
  qed
next
  fix b assume b: "b < MM_Next xmemE" and dead: "fmlookup (MM_Blocks xmemE) b = None"
  have nb: "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr"
  proof (intro allI impI notI)
    fix rr assume Rr: "R = Some rr" and "b = fst rr"
    with xx_bufE xx_buf(4)[OF Rr] dead show False by auto
  qed
  with xx_sameE dead have "fmlookup (MM_Blocks (MS_Mem ms1)) b = None" by simp
  with fk b[unfolded xx_nxE] show "fmlookup (MM_Blocks mem') b = None" unfolding frame_kept_def by blast
qed

lemma xx_ef: "ext_frame (frame_R fm st ms1) (frame_X fm st ms1) xmsE xms2"
  unfolding ext_frame_def
proof (intro conjI)
  show "MS_Globals xms2 = MS_Globals xmsE" by simp
  show "vars_le xmsE xms2" unfolding vars_le_def MiniCSemantics.lookup_var_def by (auto split: option.splits)
  show "MM_Next (MS_Mem xmsE) \<le> MM_Next (MS_Mem xms2)" using nx xx_nxE by simp
  show "frame_kept (frame_R fm st ms1) (frame_X fm st ms1) (MS_Mem xmsE) (MS_Mem xms2)" using xx_kept by simp
  show "\<exists>new. MS_Stack xms2 = new @ MS_Stack xmsE \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem xmsE) \<le> b \<and> b < MM_Next (MS_Mem xms2)
                \<and> fmlookup (MM_Blocks (MS_Mem xms2)) b \<noteq> None)"
    by (rule exI[of _ "[]"]) simp
  show "mem_wf (MS_Mem xmsE) \<longrightarrow> mem_wf (MS_Mem xms2)" using wf' by simp
qed


subsection \<open>The locations that are updated\<close>

lemma xx_loc:
  assumes "l \<in> set (map (\<lambda>i. projr (rrs ! i)) (ref_params info))"
  shows "fst l \<in> FM_Mut fm"
    and "fst l \<in> fm_own fm st \<or> (\<exists>p0 q0 rest. (fst l, p0, q0) \<in> FM_Wr fm \<and> snd l = p0 @ rest)"
proof -
  from assms obtain i where i: "i \<in> set (ref_params info)" and l: "l = projr (rrs ! i)" by auto
  from i have iN: "i < length (FI_TmArgs info)" and ir: "fst (snd (FI_TmArgs info ! i)) = Ref"
    by (simp_all add: ref_params_mem)
  from xe_ref[OF iN ir] obtain a p where rk: "rrs ! i = Inr (a, p)"
    and lv: "interp_lvalue d k True st (args ! i) = Inr (a, p)" and am: "a \<in> FM_Mut fm" by blast
  have le: "l = (a, p)" unfolding l rk by simp
  show "fst l \<in> FM_Mut fm" unfolding le using am by simp
  show "fst l \<in> fm_own fm st \<or> (\<exists>p0 q0 rest. (fst l, p0, q0) \<in> FM_Wr fm \<and> snd l = p0 @ rest)"
    unfolding le using lvalue_writable(1)[OF fr si lv] by simp
qed

lemma xx_nm:
  assumes "c \<notin> FM_Mut fm"
  shows "IS_Store st' ! c = IS_Store st ! c"
proof -
  have "c \<notin> fst ` set (map (\<lambda>i. projr (rrs ! i)) (ref_params info))" using xx_loc(1) assms by blast
  with apply_ref_updates_frame[OF aru] show ?thesis by simp
qed

(* The targets and the kept paths of the caller are valid after the
   updates. *)
lemma xx_tgt:
  assumes t: "(a, pa, q1) \<in> FM_Wr fm"
  shows "\<exists>v. get_value_at_path (IS_Store st' ! a) pa = Inr v"
proof -
  note TF = target_facts[OF fr si t]
  from TF(8) obtain v0 where g0: "get_value_at_path (IS_Store (st \<lparr> IS_World := w' \<rparr>) ! a) pa = Inr v0" by auto
  note TO = si_targets[OF si, unfolded targets_ok_def, THEN conjunct2, rule_format]
  show ?thesis
  proof (rule apply_ref_updates_valid[OF aru g0], intro ballI)
    fix l assume l: "l \<in> set (map (\<lambda>i. projr (rrs ! i)) (ref_params info))"
    from xx_loc(2)[OF l] show "fst l \<noteq> a \<or> (\<exists>rest. snd l = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, snd l)"
    proof
      assume "fst l \<in> fm_own fm st"
      with fm_ownD(1)[of "fst l" fm st] TF(1) show ?thesis by auto
    next
      assume "\<exists>p0 q0 rest. (fst l, p0, q0) \<in> FM_Wr fm \<and> snd l = p0 @ rest"
      then obtain p0 q0 rest where t0: "(fst l, p0, q0) \<in> FM_Wr fm" and le: "snd l = p0 @ rest" by blast
      show ?thesis
      proof (cases "fst l = a")
        case False
        then show ?thesis by blast
      next
        case True
        show ?thesis
        proof (cases "(pa, q1) = (p0, q0)")
          case e: True
          then show ?thesis using le by blast
        next
          case ne: False
          have "\<not> lvalues_alias (a, pa) (a, p0)" by (rule TO[OF t t0[unfolded True] ne])
          from not_alias_extend[OF this] show ?thesis unfolding le by blast
        qed
      qed
    qed
  qed
qed

lemma xx_keep:
  assumes kp: "(a, pa) \<in> FM_Keep fm"
  shows "\<exists>v. get_value_at_path (IS_Store st' ! a) pa = Inr v"
proof -
  note K = keep_okD[OF si_keep[OF si] kp]
  from K(2) obtain v0 where g0: "get_value_at_path (IS_Store (st \<lparr> IS_World := w' \<rparr>) ! a) pa = Inr v0" by auto
  show ?thesis
  proof (rule apply_ref_updates_valid[OF aru g0], intro ballI)
    fix l assume l: "l \<in> set (map (\<lambda>i. projr (rrs ! i)) (ref_params info))"
    from xx_loc(2)[OF l] show "fst l \<noteq> a \<or> (\<exists>rest. snd l = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, snd l)"
    proof
      assume "fst l \<in> fm_own fm st"
      with fm_ownD(1)[of "fst l" fm st] K(1) show ?thesis by auto
    next
      assume "\<exists>p0 q0 rest. (fst l, p0, q0) \<in> FM_Wr fm \<and> snd l = p0 @ rest"
      then obtain p0 q0 rest where t0: "(fst l, p0, q0) \<in> FM_Wr fm" and le: "snd l = p0 @ rest" by blast
      show ?thesis
      proof (cases "fst l = a")
        case False
        then show ?thesis by blast
      next
        case True
        from K(3)[OF t0[unfolded True]] show ?thesis
        proof
          assume "\<exists>r. p0 = pa @ r"
          then obtain r0 where "p0 = pa @ r0" ..
          then have "snd l = pa @ (r0 @ rest)" using le by simp
          then show ?thesis by blast
        next
          assume "\<not> lvalues_alias (a, pa) (a, p0)"
          from not_alias_extend[OF this] show ?thesis unfolding le by blast
        qed
      qed
    qed
  qed
qed


subsection \<open>What is protected\<close>

(* A protected cell is as it was in every state that the frame clause
   allows (prot_in_frozen). *)
lemma xx_prot:
  assumes pr: "prot_ok fm st xmsE ty0 v0 r0" and cr: "cell_rep genv enc hmap (MS_Mem xmsE) ty0 v0 r0"
  shows "cell_rep genv enc hmap mem' ty0 v0 r0
       \<and> cell_reach genv enc mem' ty0 v0 r0 = cell_reach genv enc (MS_Mem xmsE) ty0 v0 r0
       \<and> cell_ranges mem' ty0 v0 r0 = cell_ranges (MS_Mem xmsE) ty0 v0 r0"
proof -
  from cr obtain bs where rd: "mem_read (MS_Mem xmsE) (region_ptr r0) (gsz genv enc ty0) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem xmsE) ty0 v0 bs" by (rule cell_rep_bytes)
  have pin: "ptr_in UNIV (region_ptr r0)" by (cases r0) (simp add: region_ptr_def)
  have va: "val_at UNIV xmsE (region_ptr r0) ty0 v0" unfolding val_at_def using pin rd rep by blast
  have ef: "ext_frame (frame_R fm st xmsE \<union> {}) (frame_X fm st xmsE) xmsE xms2"
    using xx_ef unfolding xx_RE xx_XE by simp
  have fz: "frozen UNIV (MS_Mem xmsE) (MS_Mem xms2) ty0 v0 (region_ptr r0)"
    by (rule prot_in_frozen[OF pr[unfolded prot_ok_in] va ef]) simp
  from fz obtain bs' where rd0: "mem_read (MS_Mem xmsE) (region_ptr r0) (gsz genv enc ty0) = Some bs'"
    and rd': "mem_read (MS_Mem xms2) (region_ptr r0) (gsz genv enc ty0) = Some bs'"
    and rep': "rep_val genv enc hmap (MS_Mem xms2) ty0 v0 bs'"
    and rr: "reach_ranges genv enc (MS_Mem xms2) ty0 v0 bs' = reach_ranges genv enc (MS_Mem xmsE) ty0 v0 bs'"
    and rb: "reach_blocks genv enc (MS_Mem xms2) ty0 v0 bs' = reach_blocks genv enc (MS_Mem xmsE) ty0 v0 bs'"
    by (rule frozenE)
  have be: "bs' = bs" using rd rd0 by simp
  have rdm: "mem_read mem' (region_ptr r0) (gsz genv enc ty0) = Some bs" using rd' be by simp
  have "cell_rep genv enc hmap mem' ty0 v0 r0"
    unfolding cell_rep_def region_bytes_def using rdm rep' be by simp
  moreover have "cell_reach genv enc mem' ty0 v0 r0 = cell_reach genv enc (MS_Mem xmsE) ty0 v0 r0"
    unfolding cell_reach_def region_bytes_def using rdm rd rb be by simp
  moreover have "cell_ranges mem' ty0 v0 r0 = cell_ranges (MS_Mem xmsE) ty0 v0 r0"
    unfolding cell_ranges_def region_bytes_def using rdm rd rr be by simp
  ultimately show ?thesis by blast
qed


subsection \<open>The heap blocks\<close>

lemma xx_new:
  assumes n: "n < length (ref_params info)"
  shows "xnew n \<subseteq> pieces_X cs.xpcs \<union> {MM_Next (MS_Mem ms1) ..}" and "xnew n \<subseteq> {..<MM_Next mem'}"
proof -
  let ?ty = "ref_ty info (map (ity st) tys) n"
  from res[unfolded results_rep_def, THEN conjunct2, THEN conjunct1, rule_format, OF n] obtain bs where
    rd: "mem_read mem' (ref_ptr info avals n) (gsz genv enc ?ty) = Some bs"
    and rep: "rep_val genv enc hmap mem' ?ty (us ! n) bs"
    and sub: "piece_reach genv enc mem' ?ty (us ! n) bs
              \<subseteq> pieces_X (call_pieces genv enc info (map (ity st) tys) vs (MS_Mem ms1) rvals avals)
                \<union> {MM_Next (MS_Mem ms1) ..}"
    by blast
  have xn: "xnew n = piece_reach genv enc mem' ?ty (us ! n) bs" unfolding xnew_def ptr_piece_def rd by simp
  show "xnew n \<subseteq> pieces_X cs.xpcs \<union> {MM_Next (MS_Mem ms1) ..}" unfolding xn cs.xpcs_def by (rule sub)
  have "piece_reach genv enc mem' ?ty (us ! n) bs \<subseteq> reach_blocks genv enc mem' ?ty (us ! n) bs"
    unfolding piece_reach_def by auto
  with rep_val_reach_below[OF venc rep wf'] show "xnew n \<subseteq> {..<MM_Next mem'}" unfolding xn by blast
qed

lemma xx_X_heap: "pieces_X cs.xpcs \<subseteq> frame_X fm st ms1"
  using xe_X ce_X_sub by blast

lemma xx_hsub: "xH2 \<subseteq> FM_Heap fm \<union> {MM_Next (MS_Mem xmsE) ..< MM_Next mem'}"
proof
  fix b assume "b \<in> xH2"
  then consider "b \<in> FM_Heap fm" | n where "n < length (ref_params info)" "b \<in> xnew n"
    unfolding xH2_def by auto
  then show "b \<in> FM_Heap fm \<union> {MM_Next (MS_Mem xmsE) ..< MM_Next mem'}"
  proof cases
    case 1
    then show ?thesis by simp
  next
    case (2 n)
    from xx_new[OF 2(1)] 2(2) have "b \<in> pieces_X cs.xpcs \<or> MM_Next (MS_Mem ms1) \<le> b" and "b < MM_Next mem'"
      by auto
    with xx_X_heap frame_X_heap[OF si] show ?thesis by (auto simp: xx_nxE)
  qed
qed

lemma xx_hkeep: "FM_Heap fm - frame_X fm st xmsE \<subseteq> xH2"
  unfolding xH2_def xx_XE using xx_X_heap by blast


subsection \<open>The locations of the ref arguments, as the caller sees them\<close>

(* The n-th ref argument: its location, the blocks that its old value
   reached (the blocks of its piece), and those that the update reaches
   (xnew). *)
definition xloc :: "nat \<Rightarrow> nat \<times> LValuePath list" where
  "xloc n = projr (rrs ! (ref_params info ! n))"

definition xold :: "nat \<Rightarrow> nat set" where
  "xold n = snd (xpiece n)"

abbreviation xcr :: "nat \<Rightarrow> nat set" where
  "xcr c \<equiv> cell_reach genv enc (MS_Mem xmsE) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"

abbreviation xcr' :: "nat \<Rightarrow> nat set" where
  "xcr' c \<equiv> cell_reach genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)"

(* The ref arguments whose location is in the cell c. *)
definition xin :: "nat \<Rightarrow> nat set" where
  "xin c = {n. n < length (ref_params info) \<and> fst (xloc n) = c}"

lemma xx_X_old: "pieces_X cs.xpcs = (\<Union>n < length (ref_params info). xold n)"
  unfolding xe_pcs pieces_X_def xold_def by auto

lemma xx_agreeE: "mem_agree F1 (MS_Mem ms1) xmemE"
  unfolding mem_agree_def
proof
  fix b assume b: "b \<in> F1"
  have nb: "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr" using xx_buf(2) b by blast
  from xx_sameE nb show "fmlookup (MM_Blocks xmemE) b = fmlookup (MM_Blocks (MS_Mem ms1)) b" by simp
qed

(* The piece of the n-th ref argument is the piece of its location in the
   caller's frame, with the buffer as the model left it. *)
lemma xx_old_piece:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>a p q. xloc n = (a, p) \<and> a \<in> FM_Mut fm \<and> lv_place F1 fm xmsE a p q
           \<and> piece fm st xmsE (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))"
proof -
  let ?i = "ref_params info ! n"
  note rn = ref_params_nth[OF n]
  let ?ty = "ity st (apply_subst subst (fst (FI_TmArgs info ! ?i)))"
  from xe_ref[OF rn] obtain a p b off bs where rk: "rrs ! ?i = Inr (a, p)"
    and av: "avals ! ?i = MV_Ptr (MP_Addr b off)" and tw: "(a, p, MP_Addr b off) \<in> W"
    and lv: "interp_lvalue d k True st (args ! ?i) = Inr (a, p)"
    and am: "a \<in> FM_Mut fm" and alt: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ?ty"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! ?i)"
    and lp: "lv_place F1 fm ms1 a p (MP_Addr b off)" and bF: "b \<in> F1"
    and rd: "mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty (vs ! ?i) bs"
    and pc: "piece fmn stn ms0 (WT_Target a p (MP_Addr b off))
             = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    and reach: "reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! ?i) bs \<subseteq> F1"
    by (elim exE conjE)
  have ty: "ref_ty info (map (ity st) tys) n = ?ty" unfolding ref_ty_def by (rule cs.xs_ipar[OF rn(1)])
  have xp: "xpiece n = (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    unfolding ptr_piece_def ty ref_val_def ref_ptr_def av by (simp add: rd)
  have rdE: "mem_read xmemE (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
    using mem_read_agree_in[OF xx_agreeE, of "MP_Addr b off" "gsz genv enc ?ty"] bF rd by simp
  have ag: "blocks_agree (MS_Mem ms1) xmemE (reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    by (rule blocks_agree_subset[OF mem_agree_blocks[OF xx_agreeE] reach])
  have wr: "wr_reach xmemE ?ty (vs ! ?i) bs = wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs"
    unfolding wr_reach_def reach_blocks_agree[OF ag] ..
  have "piece fm st xmsE (WT_Target a p (MP_Addr b off))
        = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach xmemE ?ty (vs ! ?i) bs)"
    unfolding piece_def by (simp add: tp gv rdE)
  then have pcE: "piece fm st xmsE (WT_Target a p (MP_Addr b off)) = Some (fst (xpiece n), snd (xpiece n))"
    unfolding wr xp by simp
  have lpE: "lv_place F1 fm xmsE a p (MP_Addr b off)"
    using lp unfolding lv_place_def by (simp add: place_of_agree[OF xx_agreeE])
  have xl: "xloc n = (a, p)" unfolding xloc_def rk by simp
  show ?thesis using xl am lpE pcE by blast
qed

(* The n-th ref argument in full: its location, its place, its type and its
   bytes. *)
abbreviation xty :: "nat \<Rightarrow> CoreType" where
  "xty n \<equiv> ref_ty info (map (ity st) tys) n"

lemma xx_arg:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>a p q bs. xloc n = (a, p) \<and> a \<in> FM_Mut fm \<and> a < length (IS_Store st) \<and> q = ref_ptr info avals n
           \<and> place_of F1 genv enc xmemE (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q
           \<and> type_at_path genv (FM_Typing fm ! a) p = Some (xty n)
           \<and> get_value_at_path (IS_Store st ! a) p = Inr (ref_val info vs n)
           \<and> mem_read xmemE q (gsz genv enc (xty n)) = Some bs
           \<and> mem_read (MS_Mem ms1) q (gsz genv enc (xty n)) = Some bs
           \<and> xpiece n = (wr_range (xty n) q bs, wr_reach xmemE (xty n) (ref_val info vs n) bs)
           \<and> lv_place F1 fm xmsE a p q
           \<and> piece fm st xmsE (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))"
proof -
  let ?i = "ref_params info ! n"
  note rn = ref_params_nth[OF n]
  let ?ty = "ity st (apply_subst subst (fst (FI_TmArgs info ! ?i)))"
  from xe_ref[OF rn] obtain a p b off bs where rk: "rrs ! ?i = Inr (a, p)"
    and av: "avals ! ?i = MV_Ptr (MP_Addr b off)" and tw: "(a, p, MP_Addr b off) \<in> W"
    and lv: "interp_lvalue d k True st (args ! ?i) = Inr (a, p)"
    and am: "a \<in> FM_Mut fm" and alt: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ?ty"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! ?i)"
    and lp: "lv_place F1 fm ms1 a p (MP_Addr b off)" and bF: "b \<in> F1"
    and rd: "mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty (vs ! ?i) bs"
    and pc: "piece fmn stn ms0 (WT_Target a p (MP_Addr b off))
             = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    and reach: "reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! ?i) bs \<subseteq> F1"
    by (elim exE conjE)
  have ty: "xty n = ?ty" unfolding ref_ty_def by (rule cs.xs_ipar[OF rn(1)])
  have rdE: "mem_read xmemE (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
    using mem_read_agree_in[OF xx_agreeE, of "MP_Addr b off" "gsz genv enc ?ty"] bF rd by simp
  have ag: "blocks_agree (MS_Mem ms1) xmemE (reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    by (rule blocks_agree_subset[OF mem_agree_blocks[OF xx_agreeE] reach])
  have wr: "wr_reach xmemE ?ty (vs ! ?i) bs = wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs"
    unfolding wr_reach_def reach_blocks_agree[OF ag] ..
  have xp: "xpiece n = (wr_range ?ty (MP_Addr b off) bs, wr_reach xmemE ?ty (vs ! ?i) bs)"
    unfolding ptr_piece_def ty ref_val_def ref_ptr_def av wr by (simp add: rd)
  have "piece fm st xmsE (WT_Target a p (MP_Addr b off))
        = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach xmemE ?ty (vs ! ?i) bs)"
    unfolding piece_def by (simp add: tp gv rdE)
  then have pcE: "piece fm st xmsE (WT_Target a p (MP_Addr b off)) = Some (fst (xpiece n), snd (xpiece n))"
    unfolding xp by simp
  have lpE: "lv_place F1 fm xmsE a p (MP_Addr b off)"
    using lp unfolding lv_place_def by (simp add: place_of_agree[OF xx_agreeE])
  have po: "place_of F1 genv enc xmemE (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p (MP_Addr b off)"
    using lpE by (simp add: lv_place_plain[OF al])
  have xl: "xloc n = (a, p)" unfolding xloc_def rk by simp
  have qe: "MP_Addr b off = ref_ptr info avals n" unfolding ref_ptr_def av by simp
  have rv: "ref_val info vs n = vs ! ?i" unfolding ref_val_def ..
  show ?thesis
    by (rule exI[of _ a], rule exI[of _ p], rule exI[of _ "MP_Addr b off"], rule exI[of _ bs])
       (intro conjI xl am alt qe po tp[folded ty] gv[folded rv] rdE[folded ty] rd[folded ty]
              xp[folded ty rv] lpE pcE)
qed

(* What the hypothesis says of the n-th ref argument after the call. *)
lemma xx_res:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>bs'. mem_read mem' (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs'
           \<and> rep_val genv enc hmap mem' (xty n) (us ! n) bs'
           \<and> val_owned genv enc mem' (xty n) (us ! n) bs'
           \<and> xnew n = piece_reach genv enc mem' (xty n) (us ! n) bs'
           \<and> (\<not> is_complete_type (xty n) \<longrightarrow>
                 mem_read (MS_Mem ms1) (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs')"
proof -
  from res[unfolded results_rep_def, THEN conjunct2, THEN conjunct1, rule_format, OF n] obtain bs where
    rd: "mem_read mem' (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs"
    and rep: "rep_val genv enc hmap mem' (xty n) (us ! n) bs"
    and ow: "val_owned genv enc mem' (xty n) (us ! n) bs"
    and sub: "piece_reach genv enc mem' (xty n) (us ! n) bs
              \<subseteq> pieces_X (call_pieces genv enc info (map (ity st) tys) vs (MS_Mem ms1) rvals avals)
                \<union> {MM_Next (MS_Mem ms1) ..}"
    and inc: "\<not> is_complete_type (xty n) \<longrightarrow>
                 mem_read (MS_Mem ms1) (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs"
    by (elim exE conjE)
  have xn: "xnew n = piece_reach genv enc mem' (xty n) (us ! n) bs" unfolding xnew_def ptr_piece_def rd by simp
  from rd rep ow xn inc show ?thesis by blast
qed

(* A location of the caller that a ref argument does not alias is apart
   from the piece of the argument. *)
lemma xx_apart:
  assumes a: "a \<in> FM_Mut fm" and lp: "lv_place F1 fm xmsE a pL qL"
    and pc: "piece fm st xmsE (WT_Target a pL qL) = Some (rgL, XL)"
    and n: "n < length (ref_params info)"
    and na: "fst (xloc n) \<noteq> a \<or> \<not> lvalues_alias (a, pL) (a, snd (xloc n))"
  shows "ptr_regions_disjoint rgL (fst (xpiece n))" and "XL \<inter> xold n = {}"
    and "\<not> ptr_in (xold n) (fst rgL)" and "\<not> ptr_in XL (fst (fst (xpiece n)))"
proof -
  from xx_old_piece[OF n] obtain a2 p2 q2 where xl: "xloc n = (a2, p2)" and am2: "a2 \<in> FM_Mut fm"
    and lp2: "lv_place F1 fm xmsE a2 p2 q2"
    and pc2: "piece fm st xmsE (WT_Target a2 p2 q2) = Some (fst (xpiece n), snd (xpiece n))" by blast
  have "ptr_regions_disjoint rgL (fst (xpiece n)) \<and> XL \<inter> snd (xpiece n) = {}
        \<and> \<not> ptr_in (snd (xpiece n)) (fst rgL) \<and> \<not> ptr_in XL (fst (fst (xpiece n)))"
  proof (cases "a2 = a")
    case True
    from na have nal: "\<not> lvalues_alias (a, pL) (a, p2)" unfolding xl True by simp
    then have nal2: "\<not> lvalues_alias (a, p2) (a, pL)" using lvalues_alias_sym by blast
    note A = loc_pieces_apart[OF xx_frE a lp lp2[unfolded True] nal pc pc2[unfolded True]]
    note B = loc_pieces_apart[OF xx_frE a lp2[unfolded True] lp nal2 pc2[unfolded True] pc]
    from A B(3) show ?thesis by simp
  next
    case False
    then have ne: "a \<noteq> a2" by simp
    note A = cells_pieces_apart[OF xx_frE a am2 ne lp lp2 pc pc2]
    note B = cells_pieces_apart[OF xx_frE am2 a False lp2 lp pc2 pc]
    from A B(3) show ?thesis by simp
  qed
  then show "ptr_regions_disjoint rgL (fst (xpiece n))" and "XL \<inter> xold n = {}"
    and "\<not> ptr_in (xold n) (fst rgL)" and "\<not> ptr_in XL (fst (fst (xpiece n)))" unfolding xold_def by blast+
qed

(* Two ref arguments have locations that do not alias. *)
lemma xx_loc_ne:
  assumes n: "n < length (ref_params info)" and l: "l < length (ref_params info)" and ne: "n \<noteq> l"
  shows "\<not> lvalues_alias (xloc n) (xloc l)"
proof -
  note rn = ref_params_nth[OF n] and rl = ref_params_nth[OF l]
  from xe_ref[OF rn] obtain a p where rk: "rrs ! (ref_params info ! n) = Inr (a, p)" by blast
  from xe_ref[OF rl] obtain a2 p2 where rk2: "rrs ! (ref_params info ! l) = Inr (a2, p2)" by blast
  have ij: "ref_params info ! n \<noteq> ref_params info ! l"
    using ne n l ref_params_distinct[of info] by (simp add: nth_eq_iff_index_eq)
  have "\<not> lvalues_alias (a, p) (a2, p2)" by (rule xe_ref_ne[OF rn rl(1) ij rk rk2])
  then show ?thesis unfolding xloc_def rk rk2 by simp
qed


subsection \<open>The updates of the ref arguments in one cell, in Core\<close>

definition xns :: "nat \<Rightarrow> nat list" where
  "xns c = filter (\<lambda>n. fst (xloc n) = c) [0..<length (ref_params info)]"

definition xpu :: "nat \<Rightarrow> LValuePath list \<times> CoreValue" where
  "xpu n = (snd (xloc n), us ! n)"

lemma xx_us_len: "length us = length (ref_params info)"
  by (rule res[unfolded results_rep_def, THEN conjunct1])

lemma xx_rupds:
  assumes c: "c < length (IS_Store st)"
  shows "rupds (IS_Store st ! c) (map xpu (xns c)) = Some (IS_Store st' ! c)"
proof -
  let ?locs = "map (\<lambda>i. projr (rrs ! i)) (ref_params info)"
  have z: "zip ?locs us = map (\<lambda>n. (xloc n, us ! n)) [0..<length (ref_params info)]"
    by (rule nth_equalityI) (simp_all add: xx_us_len xloc_def)
  have "map (\<lambda>lu. (snd (fst lu), snd lu)) (filter (\<lambda>lu. fst (fst lu) = c) (zip ?locs us)) = map xpu (xns c)"
    unfolding z xns_def filter_map map_map by (simp add: comp_def xpu_def)
  with apply_ref_updates_cell[OF aru, of c] c show ?thesis by simp
qed

lemma xx_paths_apart: "paths_apart (map xpu (xns c))"
proof (rule paths_apart_map)
  show "distinct (xns c)" unfolding xns_def by simp
  show "\<forall>n \<in> set (xns c). \<forall>l \<in> set (xns c). n \<noteq> l \<longrightarrow>
          \<not> path_prefix (strip_casts (fst (xpu n))) (strip_casts (fst (xpu l)))"
  proof (intro ballI impI)
    fix n l assume n: "n \<in> set (xns c)" and l: "l \<in> set (xns c)" and ne: "n \<noteq> l"
    from n l have nN: "n < length (ref_params info)" and lN: "l < length (ref_params info)"
      and cn: "fst (xloc n) = c" and cl: "fst (xloc l) = c" unfolding xns_def by simp_all
    from xx_loc_ne[OF nN lN ne] show "\<not> path_prefix (strip_casts (fst (xpu n))) (strip_casts (fst (xpu l)))"
      by (simp add: lvalues_alias_def xpu_def cn cl)
  qed
qed

lemma xx_get_strip:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>vS. get_value_at_path (IS_Store st ! fst (xloc n)) (strip_casts (snd (xloc n))) = Inr vS"
proof -
  from xx_arg[OF n] obtain a p where xl: "xloc n = (a, p)"
    and gv: "\<exists>x. get_value_at_path (IS_Store st ! a) p = Inr x" by blast
  from gv obtain x where g: "get_value_at_path (IS_Store st ! a) p = Inr x" ..
  from norm_path_split[of p] obtain cs0 where np: "norm_path p = strip_casts p @ cs0" by blast
  from get_value_at_path_appendD[OF get_at_norm_path[OF g, unfolded np]] show ?thesis unfolding xl by auto
qed

lemma xx_leaf_val:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>u0. leaf_val (IS_Store st ! fst (xloc n)) (snd (xloc n)) (us ! n) u0"
proof -
  let ?c = "fst (xloc n)"
  from xx_arg[OF n] obtain a p where xl: "xloc n = (a, p)" and alt: "a < length (IS_Store st)" by blast
  have c: "?c < length (IS_Store st)" unfolding xl using alt by simp
  have ex: "\<forall>pu \<in> set (map xpu (xns ?c)). \<exists>vS. get_value_at_path (IS_Store st ! ?c) (strip_casts (fst pu)) = Inr vS"
  proof
    fix pu assume "pu \<in> set (map xpu (xns ?c))"
    then obtain l where l: "l < length (ref_params info)" and cl: "fst (xloc l) = ?c" and pu: "pu = xpu l"
      unfolding xns_def by auto
    from xx_get_strip[OF l] show "\<exists>vS. get_value_at_path (IS_Store st ! ?c) (strip_casts (fst pu)) = Inr vS"
      unfolding pu xpu_def cl by simp
  qed
  have "xpu n \<in> set (map xpu (xns ?c))" unfolding xns_def using n by simp
  from rupds_leaf_val[OF xx_rupds[OF c] xx_paths_apart ex, rule_format, OF this] show ?thesis
    unfolding xpu_def by simp
qed

(* What the old value of a ref argument reached is reached by its cell. *)
lemma xx_old_in:
  assumes n: "n < length (ref_params info)"
  shows "fst (xloc n) \<in> FM_Mut fm" and "xold n \<subseteq> xcr (fst (xloc n))"
proof -
  from xx_old_piece[OF n] obtain a p q where xl: "xloc n = (a, p)" and am: "a \<in> FM_Mut fm"
    and lp: "lv_place F1 fm xmsE a p q"
    and pc: "piece fm st xmsE (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))" by blast
  show "fst (xloc n) \<in> FM_Mut fm" unfolding xl using am by simp
  show "xold n \<subseteq> xcr (fst (xloc n))" unfolding xl xold_def using loc_piece_in_cell(1)[OF xx_frE am lp pc] by simp
qed

lemma xx_cr_disj:
  assumes "c \<in> FM_Mut fm" and "c' \<in> FM_Mut fm" and "c \<noteq> c'"
  shows "xcr c \<inter> xcr c' = {}"
  using fr_owned[OF xx_frE, unfolded mut_owned_def, THEN conjunct2, rule_format, OF assms] by blast

lemma xx_cr_old:
  assumes c: "c \<in> FM_Mut fm"
  shows "xcr c \<subseteq> FM_Heap fm" and "xcr c \<subseteq> {..<MM_Next (MS_Mem ms1)}"
proof -
  show h: "xcr c \<subseteq> FM_Heap fm" by (rule mut_heap[OF fr_owned[OF xx_frE] c])
  from h fr_heap_foot[OF fr] fr_foot_below[OF fr] show "xcr c \<subseteq> {..<MM_Next (MS_Mem ms1)}" by blast
qed

(* What a cell reaches apart from the old values of the ref arguments in it
   is in no piece of the call. *)
lemma xx_cr_rest:
  assumes c: "c \<in> FM_Mut fm"
  shows "(xcr c - (\<Union>n \<in> xin c. xold n)) \<inter> pieces_X cs.xpcs = {}"
proof (rule ccontr)
  assume "(xcr c - (\<Union>n \<in> xin c. xold n)) \<inter> pieces_X cs.xpcs \<noteq> {}"
  then obtain x n where xc: "x \<in> xcr c" and nin: "x \<notin> (\<Union>n \<in> xin c. xold n)"
    and n: "n < length (ref_params info)" and xo: "x \<in> xold n" unfolding xx_X_old by auto
  from nin n xo have ne: "fst (xloc n) \<noteq> c" unfolding xin_def by auto
  note O = xx_old_in[OF n]
  from xx_cr_disj[OF O(1) c ne] O(2) xo xc show False by blast
qed

(* The updates of two ref arguments reach no block in common. *)
lemma xx_new_disj:
  assumes "n < length (ref_params info)" and "l < length (ref_params info)" and "n \<noteq> l"
  shows "xnew n \<inter> xnew l = {}"
  unfolding xnew_def
  by (rule res[unfolded results_rep_def, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF assms])


subsection \<open>The mutable cells and the pieces\<close>

(* The memory of the call, with the buffer as the model left it, against the
   memory that the model handed back. *)
lemma xx_fkE: "frame_kept (pieces_R cs.xpcs) (pieces_X cs.xpcs) xmemE mem'"
proof (rule frame_keptI)
  fix b data assume lk: "fmlookup (MM_Blocks xmemE) b = Some data" and bX: "b \<notin> pieces_X cs.xpcs"
  show "\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
          \<and> (\<forall>k < length data.
                (\<forall>ofs n. (MP_Addr b ofs, n) \<in> pieces_R cs.xpcs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                \<longrightarrow> data' ! k = data ! k)"
  proof (cases "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr")
    case False
    then obtain rr where Rr: "R = Some rr" and b: "b = fst rr" by blast
    from xx_bufE Rr lk have "fmlookup (MM_Blocks mem') b = Some data" unfolding b by simp
    then show ?thesis by simp
  next
    case True
    with xx_sameE lk have l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data" by simp
    from frame_kept_live[OF fk l1 bX] show ?thesis .
  qed
next
  fix b assume b: "b < MM_Next xmemE" and dead: "fmlookup (MM_Blocks xmemE) b = None"
  have nb: "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr"
  proof (intro allI impI notI)
    fix rr assume Rr: "R = Some rr" and "b = fst rr"
    with xx_bufE xx_buf(4)[OF Rr] dead show False by auto
  qed
  with xx_sameE dead have "fmlookup (MM_Blocks (MS_Mem ms1)) b = None" by simp
  with fk b[unfolded xx_nxE] show "fmlookup (MM_Blocks mem') b = None" unfolding frame_kept_def by blast
qed

(* A mutable cell is a node (own_at, SimPlaceUpdate.thy). *)
lemma xx_cell_node:
  assumes c: "c \<in> FM_Mut fm"
  shows "\<exists>bsc. own_at xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) (IS_Store st ! c) bsc
           \<and> xcr c = reach_blocks genv enc xmemE (FM_Typing fm ! c) (IS_Store st ! c) bsc
           \<and> is_complete_type (FM_Typing fm ! c)"
proof -
  from gnode_cell[OF xx_frE c] obtain bsc where
    nd: "gnode xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) (IS_Store st ! c) bsc"
    and cr: "xcr c = reach_blocks genv enc xmemE (FM_Typing fm ! c) (IS_Store st ! c) bsc" by auto
  have ct: "is_complete_type (FM_Typing fm ! c)" by (rule mut_complete[OF fr_owned[OF xx_frE] c])
  have "own_at xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) (IS_Store st ! c) bsc"
    by (rule own_atI[OF gnodeD(1)[OF nd] gnodeD(2)[OF nd] gnodeD(3)[OF nd]]) (rule gnodeD(5)[OF nd ct])
  with cr ct show ?thesis by blast
qed

(* TO BE PROVED (deliverable 8): the ref arguments whose location is in the
   cell c, as leaves below the cell (leaves_update, SimLeaves.thy). The path
   of a leaf is the path of the location without its casts, and the leaf is
   the value there: for an argument of a view type, the array that is
   viewed (agent-notes/PROGRESS.md, "What is left", has the cases). *)
lemma xx_leaves:
  assumes c: "c \<in> FM_Mut fm"
    and own: "own_at xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) (IS_Store st ! c) bsc"
  shows "\<exists>ls. (\<forall>lf \<in> set ls. leaf_ok xmemE mem' F1 (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c))
                                 (IS_Store st ! c) lf)
            \<and> leaves_apart ls \<and> upds (IS_Store st ! c) ls = Some (IS_Store st' ! c)
            \<and> node_frame xmemE (pieces_R cs.xpcs) (pieces_X cs.xpcs) (FM_Typing fm ! c)
                 (region_ptr (FM_Regions fm ! c)) (IS_Store st ! c) bsc ls
            \<and> old_rest xmemE (FM_Typing fm ! c) (IS_Store st ! c) bsc ls \<union> \<Union> (ML_Reach ` set ls)
                \<subseteq> (xcr c - (\<Union>n \<in> xin c. xold n)) \<union> (\<Union>n \<in> xin c. xnew n)"
  sorry

(* A mutable cell after the call. It represents the value that the updates
   of the ref arguments in it give, owns what it reaches, and reaches what
   it reached apart from the old values of those arguments, and what their
   updates reach: leaves_update at the cell. *)
lemma xx_cell:
  assumes c: "c \<in> FM_Mut fm"
  shows "cell_rep genv enc hmap mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)"
    and "cell_owned genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)"
    and "xcr' c \<subseteq> (xcr c - (\<Union>n \<in> xin c. xold n)) \<union> (\<Union>n \<in> xin c. xnew n)"
proof -
  let ?T = "FM_Typing fm ! c" and ?r = "FM_Regions fm ! c"
  from xx_cell_node[OF c] obtain bsc where own: "own_at xmemE ?T (region_ptr ?r) (IS_Store st ! c) bsc"
    and cr: "xcr c = reach_blocks genv enc xmemE ?T (IS_Store st ! c) bsc"
    and ct: "is_complete_type ?T" by blast
  \<comment> \<open>the block of the cell is old, and in no piece of the call\<close>
  have rp: "region_ptr ?r = MP_Addr (fst ?r) (snd ?r)" by (simp add: region_ptr_def)
  have nold: "fst ?r \<notin> xcr c" using own_atD(4)[OF own rp] cr by simp
  have npx: "fst ?r \<notin> pieces_X cs.xpcs"
  proof
    assume "fst ?r \<in> pieces_X cs.xpcs"
    then obtain l where l: "l < length (ref_params info)" and xo: "fst ?r \<in> xold l" unfolding xx_X_old by auto
    note O = xx_old_in[OF l]
    from subsetD[OF O(2) xo] have in1: "fst ?r \<in> xcr (fst (xloc l))" .
    show False
    proof (cases "fst (xloc l) = c")
      case True
      with in1 nold show False by simp
    next
      case False
      then have ne: "c \<noteq> fst (xloc l)" by simp
      from fr_owned[OF xx_frE, unfolded mut_owned_def, THEN conjunct2, rule_format, OF c O(1) ne] in1
      show False by blast
    qed
  qed
  have live: "fst ?r < MM_Next (MS_Mem ms1)"
  proof -
    from mem_read_Some_block[OF own_atD(1)[OF own]] rp obtain data where
      "fmlookup (MM_Blocks xmemE) (fst ?r) = Some data" by auto
    with xx_wfE have "fst ?r < MM_Next xmemE" unfolding mem_wf_def by (metis fmdom'I)
    then show ?thesis by (simp add: xx_nxE)
  qed
  have nnew: "fst ?r \<notin> xnew n" if n: "n < length (ref_params info)" for n
    using subsetD[OF xx_new(1)[OF n], of "fst ?r"] npx live by auto
  from xx_leaves[OF c own] obtain ls where
    lo: "\<forall>lf \<in> set ls. leaf_ok xmemE mem' F1 ?T (region_ptr ?r) (IS_Store st ! c) lf"
    and ap: "leaves_apart ls" and up: "upds (IS_Store st ! c) ls = Some (IS_Store st' ! c)"
    and nf: "node_frame xmemE (pieces_R cs.xpcs) (pieces_X cs.xpcs) ?T (region_ptr ?r) (IS_Store st ! c) bsc ls"
    and sub: "old_rest xmemE ?T (IS_Store st ! c) bsc ls \<union> \<Union> (ML_Reach ` set ls)
                \<subseteq> (xcr c - (\<Union>n \<in> xin c. xold n)) \<union> (\<Union>n \<in> xin c. xnew n)"
    by (elim exE conjE)
  from leaves_update[OF xx_fkE own ct lo ap up nf, unfolded leaf_new_def] obtain bs' where
    rd: "mem_read mem' (region_ptr ?r) (gsz genv enc ?T) = Some bs'"
    and rep: "rep_val genv enc hmap mem' ?T (IS_Store st' ! c) bs'"
    and ow: "val_owned genv enc mem' ?T (IS_Store st' ! c) bs'"
    and re: "reach_blocks genv enc mem' ?T (IS_Store st' ! c) bs'
             \<subseteq> old_rest xmemE ?T (IS_Store st ! c) bsc ls \<union> \<Union> (ML_Reach ` set ls)" by blast
  show "cell_rep genv enc hmap mem' ?T (IS_Store st' ! c) ?r"
    unfolding cell_rep_def region_bytes_def using rd rep by simp
  have nb': "fst ?r \<notin> reach_blocks genv enc mem' ?T (IS_Store st' ! c) bs'"
  proof
    assume "fst ?r \<in> reach_blocks genv enc mem' ?T (IS_Store st' ! c) bs'"
    with re sub have "fst ?r \<in> xcr c \<or> (\<exists>n \<in> xin c. fst ?r \<in> xnew n)" by blast
    then show False
    proof
      assume "fst ?r \<in> xcr c"
      with nold show False by simp
    next
      assume "\<exists>n \<in> xin c. fst ?r \<in> xnew n"
      then obtain n where "n \<in> xin c" and x: "fst ?r \<in> xnew n" by blast
      then have "n < length (ref_params info)" unfolding xin_def by simp
      from nnew[OF this] x show False by simp
    qed
  qed
  show "cell_owned genv enc mem' ?T (IS_Store st' ! c) ?r"
    unfolding cell_owned_def region_bytes_def using rd ow nb' by simp
  have x': "xcr' c = reach_blocks genv enc mem' ?T (IS_Store st' ! c) bs'"
    unfolding cell_reach_def region_bytes_def using rd by simp
  show "xcr' c \<subseteq> (xcr c - (\<Union>n \<in> xin c. xold n)) \<union> (\<Union>n \<in> xin c. xnew n)"
    unfolding x' using re sub by blast
qed

lemma xx_cell_cases:
  assumes c: "c \<in> FM_Mut fm" and x: "x \<in> xcr' c"
  obtains (old) "x \<in> xcr c" and "x \<notin> (\<Union>n \<in> xin c. xold n)"
  | (new) n where "n < length (ref_params info)" and "fst (xloc n) = c" and "x \<in> xnew n"
proof -
  from subsetD[OF xx_cell(3)[OF c] x] show thesis
  proof (rule UnE)
    assume "x \<in> xcr c - (\<Union>n \<in> xin c. xold n)"
    then have "x \<in> xcr c" and "x \<notin> (\<Union>n \<in> xin c. xold n)" by simp_all
    then show thesis by (rule old)
  next
    assume "x \<in> (\<Union>n \<in> xin c. xnew n)"
    then obtain n where n: "n \<in> xin c" and xn: "x \<in> xnew n" by blast
    from n have "n < length (ref_params info)" and "fst (xloc n) = c" unfolding xin_def by simp_all
    then show thesis using xn by (rule new)
  qed
qed

(* A block that a cell still reaches of what it reached is in no piece of
   the call and is not new, so no update reaches it. *)
lemma xx_cross:
  assumes a: "a \<in> FM_Mut fm" and xa: "x \<in> xcr a" and xo: "x \<notin> (\<Union>n \<in> xin a. xold n)"
    and l: "l < length (ref_params info)" and xl: "x \<in> xnew l"
  shows False
proof -
  from subsetD[OF xx_new(1)[OF l] xl] have "x \<in> pieces_X cs.xpcs \<or> MM_Next (MS_Mem ms1) \<le> x" by simp
  moreover have "x \<notin> pieces_X cs.xpcs"
  proof
    assume "x \<in> pieces_X cs.xpcs"
    with xa xo have "x \<in> (xcr a - (\<Union>n \<in> xin a. xold n)) \<inter> pieces_X cs.xpcs" by simp
    with xx_cr_rest[OF a] show False by simp
  qed
  moreover have "x < MM_Next (MS_Mem ms1)" using subsetD[OF xx_cr_old(2)[OF a] xa] by simp
  ultimately show False by simp
qed

lemma xx_mut:
  assumes c: "c \<in> FM_Mut fm"
  shows "cell_rep genv enc hmap mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)
       \<and> cell_owned genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)
       \<and> cell_reach genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c) \<subseteq> xH2
       \<and> cell_reach genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)
           \<subseteq> (\<Union>c' \<in> FM_Mut fm. cell_reach genv enc (MS_Mem xmsE) (FM_Typing fm ! c') (IS_Store st ! c')
                                     (FM_Regions fm ! c'))
             \<union> {MM_Next (MS_Mem xmsE)..}"
proof (intro conjI)
  note C = xx_cell[OF c]
  show "cell_rep genv enc hmap mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)" by (rule C(1))
  show "cell_owned genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)" by (rule C(2))
  show "xcr' c \<subseteq> xH2"
  proof
    fix x assume "x \<in> xcr' c"
    from c this show "x \<in> xH2"
    proof (cases rule: xx_cell_cases)
      case old
      have "x \<in> FM_Heap fm" by (rule subsetD[OF xx_cr_old(1)[OF c] old(1)])
      moreover have "x \<notin> pieces_X cs.xpcs"
      proof
        assume "x \<in> pieces_X cs.xpcs"
        with old have "x \<in> (xcr c - (\<Union>n \<in> xin c. xold n)) \<inter> pieces_X cs.xpcs" by simp
        with xx_cr_rest[OF c] show False by simp
      qed
      ultimately show ?thesis unfolding xH2_def by simp
    next
      case (new n)
      then show ?thesis unfolding xH2_def by auto
    qed
  qed
  show "xcr' c \<subseteq> (\<Union>c' \<in> FM_Mut fm. xcr c') \<union> {MM_Next (MS_Mem xmsE)..}"
  proof
    fix x assume "x \<in> xcr' c"
    from c this show "x \<in> (\<Union>c' \<in> FM_Mut fm. xcr c') \<union> {MM_Next (MS_Mem xmsE)..}"
    proof (cases rule: xx_cell_cases)
      case old
      with c show ?thesis by blast
    next
      case (new n)
      from subsetD[OF xx_new(1)[OF new(1)] new(3)]
      have "x \<in> pieces_X cs.xpcs \<or> MM_Next (MS_Mem ms1) \<le> x" by simp
      then show ?thesis
      proof
        assume "x \<in> pieces_X cs.xpcs"
        then obtain l where l: "l < length (ref_params info)" and xo: "x \<in> xold l" unfolding xx_X_old by auto
        note O = xx_old_in[OF l]
        from subsetD[OF O(2) xo] O(1) show ?thesis by blast
      next
        assume "MM_Next (MS_Mem ms1) \<le> x"
        then show ?thesis by (simp add: xx_nxE)
      qed
    qed
  qed
qed

lemma xx_mdisj:
  assumes c: "c \<in> FM_Mut fm" and c': "c' \<in> FM_Mut fm" and ne: "c \<noteq> c'"
  shows "cell_reach genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)
       \<inter> cell_reach genv enc mem' (FM_Typing fm ! c') (IS_Store st' ! c') (FM_Regions fm ! c') = {}"
proof (rule ccontr)
  assume "xcr' c \<inter> xcr' c' \<noteq> {}"
  then obtain x where x1: "x \<in> xcr' c" and x2: "x \<in> xcr' c'" by blast
  from c x1 show False
  proof (cases rule: xx_cell_cases)
    case o1: old
    from c' x2 show False
    proof (cases rule: xx_cell_cases)
      case old
      have "x \<in> xcr c \<inter> xcr c'" using o1(1) old(1) by simp
      with xx_cr_disj[OF c c' ne] show False by simp
    next
      case (new l)
      show False by (rule xx_cross[OF c o1 new(1) new(3)])
    qed
  next
    case n1: (new n)
    from c' x2 show False
    proof (cases rule: xx_cell_cases)
      case old
      show False by (rule xx_cross[OF c' old n1(1) n1(3)])
    next
      case (new l)
      have "n \<noteq> l" using n1(2) new(2) ne by auto
      from xx_new_disj[OF n1(1) new(1) this] n1(3) new(3) show False by blast
    qed
  qed
qed

lemma xx_piece:
  assumes "t \<in> wr_tags fm st"
    and "piece fm (st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>) (xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>) t
         = Some (rg, X2)"
  shows "(\<exists>X. piece fm st xmsE t = Some (rg, X)) \<and> X2 \<subseteq> xH2
         \<and> X2 \<subseteq> frame_X fm st xmsE \<union> {MM_Next (MS_Mem xmsE)..}"
  sorry

lemma xx_pdisj:
  assumes "t1 \<in> wr_tags fm st" and "t2 \<in> wr_tags fm st" and "t1 \<noteq> t2"
    and "piece fm (st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>) (xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>) t1
         = Some (rg1, X1)"
    and "piece fm (st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>) (xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>) t2
         = Some (rg2, X2)"
  shows "X1 \<inter> X2 = {}"
  sorry


subsection \<open>The claim\<close>

lemma xx_ret:
  "case ret_kind (FI_ReturnType info) of
     RK_Scalar cty \<Rightarrow> (\<exists>mv. r = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
   | RK_Unit \<Rightarrow> r = None
   | RK_Buf \<Rightarrow> r = None
       \<and> (\<exists>rr bs mem0. R = Some rr
             \<and> mem_read mem' (region_ptr rr) (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))) = Some bs
             \<and> rep_val genv enc hmap mem0 (ity st (apply_subst subst (FI_ReturnType info))) v bs)"
proof (cases "ret_kind (FI_ReturnType info)")
  case (RK_Scalar cty)
  from res RK_Scalar obtain mv where r: "r = Some mv" and svm: "scalar_val hmap v = Some mv"
    unfolding results_rep_def by auto
  have sc: "scalar_ty (FI_ReturnType info) = Some cty"
    using RK_Scalar by (auto simp: ret_kind_def split: option.splits if_splits)
  from scalar_val_typed_subst[OF scalar_ty_apply_subst[OF sc] vt[unfolded subst], where hmap = hmap] svm
  have "val_has_ty mv cty" by auto
  with r svm show ?thesis unfolding RK_Scalar by simp
next
  case RK_Unit
  with res show ?thesis unfolding results_rep_def by simp
next
  case RK_Buf
  from res RK_Buf obtain p bs where r: "r = None" and rvp: "rvals = [MV_Ptr p]"
    and rd: "mem_read mem' p (gsz genv enc (inst_ret_type info (map (ity st) tys))) = Some bs"
    and rep: "rep_val genv enc hmap mem' (inst_ret_type info (map (ity st) tys)) v bs"
    unfolding results_rep_def by auto
  from rbuf RK_Buf obtain b where rvb: "rvals = [MV_Ptr (MP_Addr b 0)]" and Rb: "R = Some (b, 0)" by blast
  have p: "p = MP_Addr b 0" using rvp rvb by simp
  show ?thesis unfolding RK_Buf using r Rb rd rep unfolding cs.xs_iret p by (auto simp: region_ptr_def)
qed

theorem xx_after:
  "\<exists>fm2 msE. call_out cg fm st st' R (ret_kind (FI_ReturnType info))
      (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE xms2 fm2 r"
proof -
  let ?fm2 = "fm \<lparr> FM_Foot := FM_Foot fm \<union> xH2, FM_Heap := xH2 \<rparr>"
  let ?st2 = "st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>"
  let ?ms2 = "xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>"
  have ms2: "?ms2 = xms2" by simp
  have next2: "MM_Next (MS_Mem xmsE) \<le> MM_Next mem'" using nx xx_nxE by simp
  have ef: "ext_frame (frame_R fm st xmsE) (frame_X fm st xmsE) xmsE ?ms2"
    unfolding xx_RE xx_XE ms2 by (rule xx_ef)
  have sm: "state_matches_env ?st2 (CG_TyEnv cg) (FM_Typing fm)" using sm' xx_st' by simp
  have fr2': "frame_rel cg ?fm2 ?st2 ?ms2"
    by (rule frame_change_heap(1)[OF xx_frE xx_siE xx_len xx_nm next2 wf' ef sm xx_hsub xx_hkeep xx_mut xx_mdisj
          xx_prot xx_piece xx_pdisj xx_tgt xx_keep])
  have si2': "stmt_inv cg ?fm2 ?st2 ?ms2"
    by (rule frame_change_heap(2)[OF xx_frE xx_siE xx_len xx_nm next2 wf' ef sm xx_hsub xx_hkeep xx_mut xx_mdisj
          xx_prot xx_piece xx_pdisj xx_tgt xx_keep])
  have wl2': "wr_le xmsE (frame_R ?fm2 ?st2 ?ms2) (frame_X ?fm2 ?st2 ?ms2) (frame_R fm st xmsE) (frame_X fm st xmsE)"
    by (rule frame_change_heap(3)[OF xx_frE xx_siE xx_len xx_nm next2 wf' ef sm xx_hsub xx_hkeep xx_mut xx_mdisj
          xx_prot xx_piece xx_pdisj xx_tgt xx_keep])
  have fk2: "fm_kept fm ?fm2 (length (IS_Store st))"
    by (rule frame_change_heap(4)[OF xx_frE xx_siE xx_len xx_nm next2 wf' ef sm xx_hsub xx_hkeep xx_mut xx_mdisj
          xx_prot xx_piece xx_pdisj xx_tgt xx_keep])
  note st2 = xx_st'[symmetric]
  have fr2: "frame_rel cg ?fm2 st' xms2" using fr2'[unfolded ms2] unfolding st2 .
  have si2: "stmt_inv cg ?fm2 st' xms2" using si2'[unfolded ms2] unfolding st2 .
  have wl2: "wr_le ms1 (frame_R ?fm2 st' xms2) (frame_X ?fm2 st' xms2) (frame_R fm st ms1) (frame_X fm st ms1)"
    using wl2'[unfolded ms2 xx_RE xx_XE] unfolding st2 wr_le_def by (simp add: xx_nxE)
  have hp2: "FM_Heap ?fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms1 xms2"
    using xx_hsub by (simp add: new_blocks_def xx_nxE)
  have foot2: "FM_Foot ?fm2 \<subseteq> FM_Foot fm \<union> {MM_Next (MS_Mem ms1)..}"
    using xx_hsub fr_heap_foot[OF fr] by (auto simp: xx_nxE)
  have wd: "IS_World st' = MS_World xms2" by (subst xx_st') simp
  have sameE: "\<forall>b. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
                 fmlookup (MM_Blocks (MS_Mem xmsE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    using xx_sameE by simp
  have liveE: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks (MS_Mem xmsE)) b \<noteq> None"
    using xx_liveE by simp
  have ret2: "case ret_kind (FI_ReturnType info) of
            RK_Scalar cty \<Rightarrow> (\<exists>mv. r = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
          | RK_Unit \<Rightarrow> r = None
          | RK_Buf \<Rightarrow> r = None
              \<and> (\<exists>rr bs mem0. R = Some rr
                    \<and> mem_read (MS_Mem xms2) (region_ptr rr)
                          (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))) = Some bs
                    \<and> rep_val genv enc hmap mem0 (ity st (apply_subst subst (FI_ReturnType info))) v bs)"
    using xx_ret by (cases "ret_kind (FI_ReturnType info)") simp_all
  have "call_out cg fm st st' R (ret_kind (FI_ReturnType info))
          (ity st (apply_subst subst (FI_ReturnType info))) v ms1 xmsE xms2 ?fm2 r"
    unfolding call_out_def
    apply (intro conjI)
    using nx wf' wd xx_nxE xx_wfE sameE liveE fr2 si2 xx_ef fk2 hp2 wl2 foot2 ret2
    by simp_all
  then show ?thesis by blast
qed

end


context ext_entry
begin

lemma xs_after:
  assumes Er: "E (IS_World st) (map (ity st) tys) vs = (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    and fk: "frame_kept (pieces_R cs.xpcs) (pieces_X cs.xpcs) (MS_Mem ms1) mem'"
    and nx: "MM_Next (MS_Mem ms1) \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info (map (ity st) tys) vs (MS_Mem ms1) mem' rvals avals us v r"
  shows "\<exists>fm2 msE. call_out cg fm st st' R (ret_kind (FI_ReturnType info))
             (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE
             (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) fm2 r"
  by (rule ext_exit.xx_after[OF ext_exit.intro[OF ext_entry_axioms ext_exit_axioms.intro[where E = E, OF Er aru vt sm' fk nx
        wf' res]]])

end


section \<open>The MS_Call\<close>

context call_site
begin

theorem xs_call:
  fixes st' stn :: "'w InterpState"
  assumes cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and ok: "extern_ok f E"
    and Er: "E (IS_World st) (map (ity st) tys) vs = (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    and cok: "callok st (f, tys)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
  shows "\<exists>ms2 retv fm2 msE. calls ctx ms1 f (rvals @ svals @ avals) ms2 retv
       \<and> call_out cg fm st st' R (ret_kind (FI_ReturnType info))
             (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE ms2 fm2 retv"
proof -
  let ?tys' = "map (ity st) tys"
  let ?mem = "MS_Mem ms1"
  let ?msc = "ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>"
  let ?vals = "rvals @ svals @ avals"
  let ?N1 = "MM_Next (MS_Mem ms1)"
  \<comment> \<open>the two sides of the function\<close>
  from ok obtain info' M where i': "fmlookup (TE_Functions genv) f = Some info'"
    and M: "fmlookup (MC_Externs ctx) f = Some M" and er0: "extern_rep genv enc hmap info' E M"
    unfolding extern_ok_def by blast
  have ii: "info' = info" using i' info by simp
  note er = er0[unfolded ii]
  from generated_fun[OF cf] obtain mf where lf: "lookup_fun prog f = Some mf"
    and low: "lower_function m cnames (fset_of_list (module_fun_names m)) fun_used f cf = Inr mf"
    by blast
  from lower_function_Inr[OF low] obtain info0 u st1 where
    i0: "fmlookup (TE_Functions genv) f = Some info0"
    and chk0: "check_fun_names (fset_of_list (module_fun_names m)) f cf info0 \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
               = Inr (u, st1)"
    and ex: "CF_Body cf = None \<longrightarrow> MF_Extern mf \<noteq> None"
    by (elim exE conjE)
  have i00: "info0 = info" using i0 info by simp
  note chk = chk0[unfolded i00]
  from ex body obtain cname where mfe: "MF_Extern mf = Some cname" by auto
  \<comment> \<open>the call site as the entry of a frame: the parameters bound, the locations of the ref arguments as
      targets\<close>
  note cn = check_fun_names_Inr[OF chk]
  note len = cn(1) and dist = cn(2)
  have lr: "length rvals = length (ret_params info)" using list_all2_lengthD[OF rt] by simp
  have at: "list_all2 val_has_ty avals
              (map snd (map (\<lambda>(x, (ty, vor, _)). (x, param_cty ty vor)) (zip (CF_Args cf) (FI_TmArgs info))))"
    by (rule list_all2_all_nthI) (use la len avt in \<open>simp_all add: split_beta\<close>)
  have stt: "list_all2 val_has_ty svals (map snd (map (\<lambda>v. (size_param v, CTy_U64)) (FI_TyArgs info)))"
    by (rule list_all2_all_nthI) (use ls tylen svt in simp_all)
  have vty: "list_all2 val_has_ty ?vals (map snd (fun_params cf info))"
    unfolding fun_params_alt map_append by (intro list_all2_appendI rt stt at)
  have "\<exists>ms0. bind_params enc ?msc (fun_params cf info) ?vals = Some ms0"
  proof (rule bind_params_exists)
    show "length ?vals = length (fun_params cf info)" using list_all2_lengthD[OF vty] by simp
    fix i assume "i < length (fun_params cf info)"
    then show "val_has_ty (?vals ! i) (snd (fun_params cf info ! i))"
      using list_all2_nthD2[OF vty, of i] by simp
  qed
  then obtain ms0 where bp: "bind_params enc ?msc (fun_params cf info) ?vals = Some ms0" by blast
  define W where "W = {(a, p, q). \<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref
                           \<and> rrs ! i = Inr (a, p) \<and> avals ! i = MV_Ptr q}"
  define K where "K = FM_Keep fm \<union> {(a, p). \<exists>q. (a, p, q) \<in> FM_Wr fm}"
  define fm0 where "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F1 \<union> {?N1 ..< MM_Next (MS_Mem ms0)},
                               FM_Base := ?N1, FM_StoreBase := length (IS_Store st), FM_Ret := R, FM_Wr := W,
                               FM_Keep := K \<rparr>"
  have rbuf0: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < ?N1 \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    using rbuf by blast
  have rbne0: "\<forall>r' r. FM_Ret fm = Some r' \<longrightarrow> R = Some r \<longrightarrow> fst r' \<noteq> fst r"
    using rbuf rnone by auto
  from call_enter[OF fr si info len dist chk tylen tywk tycp tyrt cok F1 F1b bp lr ls la sv subst
          rbuf0 rnone rbne0 lvs alen args refs rrsdef evs nal apart Tnew TF1 walks ifn ifl ifv lrr fold fm0_def
          W_def K_def]
  obtain fmn where frn: "frame_rel (fun_cg m f cf info) fmn stn ms0"
    and sin: "stmt_inv (fun_cg m f cf info) fmn stn ms0"
    and nmn: "names_ok ms0 st1"
    and pinv: "parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    and pcs: "pcells (param_cell st ms0 (FM_Foot fm0) ?N1 info subst vs avals)
                 (cleared st info tys) ifargs (length (FI_TmArgs info)) fmn stn"
    and pvars: "\<forall>i < length (FI_TmArgs info). var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i)
                   (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))) (avals ! i)"
    and pnew: "\<forall>x \<in> fst ` set (fun_params cf info). \<exists>cty b. fmlookup (MS_Locals ms0) x = Some (MVar_Scalar cty b)
                   \<and> ?N1 \<le> b \<and> b < MM_Next (MS_Mem ms0)"
    and pret: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>r. R = Some r \<and> var_holds (FM_Foot fm0) ms0 ret_param CTy_CharPtr (MV_Ptr (region_ptr r)))"
    by (elim exE conjE)
  note ce = call_entry.intro[OF codegen_sim_axioms call_entry_axioms.intro[OF fr si info len dist tylen tywk tycp
          tyrt cok F1 F1b bp lr ls la sv subst rbuf0 rnone rbne0 lvs alen args refs rrsdef evs nal apart Tnew TF1
          walks ifn ifl ifv lrr fold fm0_def W_def K_def frn pinv pcs pvars pnew pret]]
  note ee = ext_entry.intro[OF ce ext_entry_axioms.intro[OF szt rt svt avt]]
  \<comment> \<open>the model runs\<close>
  have p1: "length ?tys' = length (FI_TyArgs info)" using tylen by simp
  have Er': "E (MS_World ms1) ?tys' vs = (w', us, v)" using Er fr_world[OF fr] by simp
  have ar: "args_rep genv enc hmap info ?tys' vs ?mem rvals avals" by (rule ext_entry.xs_args_rep[OF ee])
  from extern_repD[OF er p1 xs_tys_ok xs_vals_typed fr_mem_wf[OF fr] ar Er'] obtain mem' r where
    Mr: "M (MS_World ms1) ?mem (rvals @ map (\<lambda>ty. MV_U64 (int (gsz genv enc ty))) ?tys' @ avals) = Some (w', mem', r)"
    and fk: "frame_kept (pieces_R xpcs) (pieces_X xpcs) ?mem mem'"
    and nx: "MM_Next ?mem \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info ?tys' vs ?mem mem' rvals avals us v r"
    unfolding xpcs_def by blast
  have sve: "map (\<lambda>ty. MV_U64 (int (gsz genv enc ty))) ?tys' = svals"
    by (rule nth_equalityI) (use ls sv in simp_all)
  have call: "calls ctx ms1 f (rvals @ svals @ avals) (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) r"
    by (rule calls_extern[OF _ mfe M]) (use lf Mr sve in \<open>simp_all add: ctx_prog\<close>)
  \<comment> \<open>the caller's state after it\<close>
  from ext_entry.xs_after[OF ee, where E = E, OF Er aru vt sm' fk nx wf' res] obtain fm2 msE where
    co: "call_out cg fm st st' R (ret_kind (FI_ReturnType info))
           (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) fm2 r"
    by blast
  from call co show ?thesis by blast
qed

end

end
