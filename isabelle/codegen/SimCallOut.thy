theory SimCallOut
  imports SimCallFrame
begin

(* ========================================================================== *)
(* Stage 6c: the relation and the invariant do not read outside the footprint *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* A call writes two things that belong to the caller and are in no write
   set: the return buffer, which the callee fills, and the result variable,
   which the MS_Call stores the returned scalar in. Both are blocks that the
   call's own statements declared, outside the footprint of the caller's
   relation. This theory shows that the relation and the statement invariant
   are the same statements about a state that differs from the given one in
   blocks outside the footprint (and other than the frame's own return
   buffer).

   For the stability clause this is not immediate: it quantifies over the
   states that the frame clause allows from the given state, and the frame
   clause compares all blocks. A state ms'' that is allowed from the changed
   state ms' is turned into one that is allowed from ms by putting the bytes
   of ms back into the changed blocks; the two agree on the footprint, and
   aux_rel reads the footprint only. *)

context codegen_sim
begin

(* A pointer is as apart in a memory that agrees on the footprint. *)
lemma ptr_apart_agree:
  fixes ms ms' :: "'w MState"
  assumes pa: "ptr_apart F R X ms ro ty q" and ag: "mem_agree F (MS_Mem ms) (MS_Mem ms')"
  shows "ptr_apart F R X ms' ro ty q"
proof -
  note A = pa[unfolded ptr_apart_def]
  have c1: "\<exists>b off v. q = MP_Addr b off \<and> val_at F ms' q ty v \<and> prot_in R X (MS_Mem ms') ty v (b, off)" if ro
  proof -
    from A that obtain b off v where q: "q = MP_Addr b off" and va: "val_at F ms q ty v"
      and pi: "prot_in R X (MS_Mem ms) ty v (b, off)" by blast
    have va': "val_at F ms' q ty v" by (rule val_at_agree[OF va ag])
    from va obtain bs where pin: "ptr_in F q" and rd: "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs"
      and rb: "reach_blocks genv enc (MS_Mem ms) ty v bs \<subseteq> F" unfolding val_at_def by blast
    have rp: "region_ptr (b, off) = q" unfolding region_ptr_def q by simp
    have r: "fst (b, off) \<in> F" using pin unfolding q by simp
    have reach: "cell_reach genv enc (MS_Mem ms) ty v (b, off) \<subseteq> F"
      unfolding cell_reach_def region_bytes_def rp rd using rb by simp
    have cr: "cell_rep genv enc hmap (MS_Mem ms) ty v (b, off)"
      unfolding cell_rep_def region_bytes_def rp using rd rep by blast
    have pi': "prot_in R X (MS_Mem ms') ty v (b, off)"
      unfolding prot_in_def cell_ranges_frame[OF ag r reach cr] cell_reach_frame[OF ag r reach]
      using pi[unfolded prot_in_def] .
    show ?thesis using q va' pi' by blast
  qed
  show ?thesis unfolding ptr_apart_def using c1 A by blast
qed

lemma inv_outside:
  fixes st :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and Bf: "B \<inter> FM_Foot fm = {}" and Bb: "B \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and Br: "\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r \<notin> B"
    and same: "\<forall>b. b \<notin> B \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
    and nx: "MM_Next (MS_Mem ms') = MM_Next (MS_Mem ms)" and wf': "mem_wf (MS_Mem ms')"
    and lc: "MS_Locals ms' = MS_Locals ms" and gl: "MS_Globals ms' = MS_Globals ms"
    and stk: "MS_Stack ms' = MS_Stack ms" and wd: "MS_World ms' = MS_World ms"
  shows "frame_rel cg fm st ms'" and "stmt_inv cg fm st ms'"
    and "frame_R fm st ms' = frame_R fm st ms" and "frame_X fm st ms' = frame_X fm st ms"
proof -
  have lv: "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms" by (rule lookup_var_cong[OF lc gl])
  have ag: "mem_agree (FM_Foot fm) (MS_Mem ms) (MS_Mem ms')"
    unfolding mem_agree_def using same Bf by blast
  have k: "keeps (FM_Foot fm) ms ms'" unfolding keeps_def vars_le_def lv using ag by simp
  show fr': "frame_rel cg fm st ms'" by (rule frame_rel_keeps[OF fr k wd wf' _ gl]) (simp add: nx)
  note foot = fr_foot[OF fr]
  note Req = frame_wr_agree(1)[OF fr si ag] and Xeq = frame_wr_agree(2)[OF fr si ag]
  show "frame_R fm st ms' = frame_R fm st ms" by (rule Req)
  show "frame_X fm st ms' = frame_X fm st ms" by (rule Xeq)
  note pe = piece_agree[OF fr si ag]
  have pieces: "pieces_ok fm st ms'"
    using si_pieces[OF si] unfolding pieces_ok_def Xeq by (simp add: pe)
  have share: "share_ok fm st ms'"
    unfolding share_ok_def
  proof (intro conjI allI impI)
    fix c assume c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
    have "prot_ok fm st ms (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
      using si_share[OF si] c nm al unfolding share_ok_def by blast
    then show "prot_ok fm st ms' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
      unfolding prot_ok_agree[OF Req Xeq ag foot_ok_cell[OF foot c al] foot_ok_cell_reach[OF foot c al]
                  cells_rep_cell[OF fr_cells[OF fr] c al]] .
  next
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" "fmlookup (TE_GlobalVars genv) g = Some ty"
    have cr: "cell_rep genv enc hmap (MS_Mem ms) ty v (FM_GRegion fm g)"
      using fr_globals[OF fr] g unfolding globals_rep_def by fastforce
    have "prot_ok fm st ms ty v (FM_GRegion fm g)"
      using si_share[OF si] g unfolding share_ok_def by blast
    then show "prot_ok fm st ms' ty v (FM_GRegion fm g)"
      unfolding prot_ok_agree[OF Req Xeq ag foot_ok_global[OF foot g] foot_ok_global_reach[OF foot g] cr] .
  qed
  have stack: "\<forall>b \<in> set (MS_Stack ms'). b < MM_Next (MS_Mem ms') \<and> b \<notin> FM_Heap fm"
    unfolding stk nx by (rule si_stack[OF si])
  have tg: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> ptr_in (FM_Foot fm) q" by (rule target_facts(6)[OF fr si])
  have a1: "aux_rel cg fm st ms ms'" by (rule aux_rel_keeps[OF si_aux_now[OF si] k tg])
  (* The pointers of the variables: the same pointers, and the footprint is as it was. *)
  have apart: "ptrs_apart cg fm st ms'"
  proof (rule ptrs_apartI)
    fix x n loc r ty0 path ty q
    assume lk: "fmlookup (CG_Vars cg) x = Some (VR_Ptr n)" and vl: "var_loc st x = Some loc"
      and lr: "loc_root fm loc = (r, ty0, path)" and tp: "type_at_path genv ty0 path = Some ty"
      and vh: "var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)"
    from pr_ptr[OF ar_ptrs[OF a1] lk vl lr tp] obtain q0 where
      v0: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q0)"
      and v1: "var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q0)" by blast
    from var_holds_fun[OF v1 vh] have qq: "q = q0" by simp
    show "ptr_apart (FM_Foot fm) (frame_R fm st ms') (frame_X fm st ms') ms' (ro_loc fm loc) ty q"
      unfolding Req Xeq qq by (rule ptr_apart_agree[OF pa_ptr[OF si_apart[OF si] lk vl lr tp v0] ag])
  next
    fix x ll n loc q
    assume lk: "fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)" and b: "ll_base ll = VR_Ptr n"
      and vl: "var_loc st x = Some loc" and vh: "var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)"
    from pr_lazy[OF ar_ptrs[OF a1] lk b] obtain q0 where
      v0: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q0)"
      and v1: "var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q0)" by blast
    from var_holds_fun[OF v1 vh] have qq: "q = q0" by simp
    show "ptr_apart (FM_Foot fm) (frame_R fm st ms') (frame_X fm st ms') ms' (ro_loc fm loc)
            (ity st (ll_base_ty ll)) q"
      unfolding Req Xeq qq by (rule ptr_apart_agree[OF pa_lazy[OF si_apart[OF si] lk b vl v0] ag])
  qed
  have aux: "aux_stable cg fm st ms'"
    unfolding aux_stable_def Req Xeq
  proof (intro allI impI)
    fix ms'' :: "'w MState"
    assume ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms' ms''"
    let ?R = "frame_R fm st ms \<union> ret_range cg fm st" and ?X = "frame_X fm st ms"
    define blk3 where "blk3 = fmfilter (\<lambda>b. b \<notin> B) (MM_Blocks (MS_Mem ms''))
                                ++\<^sub>f fmfilter (\<lambda>b. b \<in> B) (MM_Blocks (MS_Mem ms))"
    have lk3: "fmlookup blk3 b = (if b \<in> B then fmlookup (MM_Blocks (MS_Mem ms)) b
                                   else fmlookup (MM_Blocks (MS_Mem ms'')) b)" for b
      by (cases "fmlookup (MM_Blocks (MS_Mem ms)) b") (auto simp: blk3_def fmlookup_dom_iff)
    define ms3 where "ms3 = ms'' \<lparr> MS_Mem := (MS_Mem ms'') \<lparr> MM_Blocks := blk3 \<rparr> \<rparr>"
    have m3: "MM_Blocks (MS_Mem ms3) = blk3" and n3: "MM_Next (MS_Mem ms3) = MM_Next (MS_Mem ms'')"
      and lv3: "MiniCSemantics.lookup_var ms3 = MiniCSemantics.lookup_var ms''"
      and g3: "MS_Globals ms3 = MS_Globals ms''" and s3: "MS_Stack ms3 = MS_Stack ms''"
      by (simp_all add: ms3_def MiniCSemantics.lookup_var_def)
    note kept = ef_kept[OF ef]
    have nx'': "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms'')" using ef_next[OF ef] nx by simp
    have wf'': "mem_wf (MS_Mem ms'')" by (rule ef_wf[OF ef wf'])
    have fk3: "frame_kept ?R ?X (MS_Mem ms) (MS_Mem ms3)"
    proof (rule frame_keptI)
      fix b data assume lk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data" and bX: "b \<notin> ?X"
      show "\<exists>data'. fmlookup (MM_Blocks (MS_Mem ms3)) b = Some data' \<and> length data' = length data
               \<and> (\<forall>k < length data.
                     (\<forall>ofs n. (MP_Addr b ofs, n) \<in> ?R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                     \<longrightarrow> data' ! k = data ! k)"
      proof (cases "b \<in> B")
        case True
        then show ?thesis unfolding m3 lk3 using lk by simp
      next
        case False
        with same lk have "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data" by simp
        from frame_kept_live[OF kept this bX] show ?thesis unfolding m3 lk3 using False by simp
      qed
    next
      fix b assume b: "b < MM_Next (MS_Mem ms)" and dead: "fmlookup (MM_Blocks (MS_Mem ms)) b = None"
      show "fmlookup (MM_Blocks (MS_Mem ms3)) b = None"
      proof (cases "b \<in> B")
        case True
        then show ?thesis unfolding m3 lk3 using dead by simp
      next
        case False
        with same dead have "fmlookup (MM_Blocks (MS_Mem ms')) b = None" by simp
        from frame_kept_dead[OF kept _ this] b nx show ?thesis unfolding m3 lk3 using False by simp
      qed
    qed
    from ef_stack[OF ef] obtain new where st'': "MS_Stack ms'' = new @ MS_Stack ms'" and dn: "distinct new"
      and nw: "\<forall>b \<in> set new. MM_Next (MS_Mem ms') \<le> b \<and> b < MM_Next (MS_Mem ms'')
                  \<and> fmlookup (MM_Blocks (MS_Mem ms'')) b \<noteq> None"
      by blast
    have ef3: "ext_frame ?R ?X ms ms3"
      unfolding ext_frame_def
    proof (intro conjI)
      show "MS_Globals ms3 = MS_Globals ms" using ef_globals[OF ef] by (simp add: g3 gl)
      show "vars_le ms ms3" using ef_vars[OF ef] unfolding vars_le_def lv3 lv .
      show "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms3)" unfolding n3 by (rule nx'')
      show "frame_kept ?R ?X (MS_Mem ms) (MS_Mem ms3)" by (rule fk3)
      show "\<exists>new. MS_Stack ms3 = new @ MS_Stack ms \<and> distinct new
              \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms3)
                    \<and> fmlookup (MM_Blocks (MS_Mem ms3)) b \<noteq> None)"
      proof (intro exI[of _ new] conjI ballI)
        show "MS_Stack ms3 = new @ MS_Stack ms" unfolding s3 st'' stk ..
        show "distinct new" by (rule dn)
        fix b assume b: "b \<in> set new"
        with nw have ge: "MM_Next (MS_Mem ms) \<le> b" and lt: "b < MM_Next (MS_Mem ms'')"
          and lvb: "fmlookup (MM_Blocks (MS_Mem ms'')) b \<noteq> None" by (simp_all add: nx)
        have nB: "b \<notin> B" using ge Bb by auto
        show "MM_Next (MS_Mem ms) \<le> b" by (rule ge)
        show "b < MM_Next (MS_Mem ms3)" unfolding n3 by (rule lt)
        show "fmlookup (MM_Blocks (MS_Mem ms3)) b \<noteq> None" unfolding m3 lk3 using nB lvb by simp
      qed
      show "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ms3)"
      proof
        assume wf: "mem_wf (MS_Mem ms)"
        show "mem_wf (MS_Mem ms3)"
          unfolding mem_wf_def m3 n3 lk3
        proof (intro allI impI)
          fix b bs assume "(if b \<in> B then fmlookup (MM_Blocks (MS_Mem ms)) b
                            else fmlookup (MM_Blocks (MS_Mem ms'')) b) = Some bs"
          then show "b < MM_Next (MS_Mem ms'')"
            using wf wf'' nx'' unfolding mem_wf_def by (fastforce split: if_splits)
        qed
      qed
    qed
    have a3: "aux_rel cg fm st ms ms3" by (rule si_aux[OF si, unfolded aux_stable_def, rule_format, OF ef3])
    have ag3: "mem_agree (FM_Foot fm) (MS_Mem ms3) (MS_Mem ms'')"
      unfolding mem_agree_def m3 lk3 using Bf by auto
    have k3: "keeps (FM_Foot fm) ms3 ms''" unfolding keeps_def vars_le_def lv3 using ag3 by simp
    have a2: "aux_rel cg fm st ms ms''" by (rule aux_rel_keeps[OF a3 k3 tg])
    show "aux_rel cg fm st ms' ms''" by (rule aux_rel_rebase[OF a1 a2])
  qed
  have retb: "ret_buf_ok cg fm st ms'"
  proof (rule ret_buf_okI)
    show "\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r < FM_Base fm \<and> fst r \<notin> FM_Foot fm" by (rule ret_buf_ok_out[OF si_ret[OF si]])
  next
    assume rk: "CG_Ret cg = RK_Buf"
    let ?n = "gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg)))"
    from ret_buf_okD[OF si_ret[OF si] rk] obtain r where
      r: "FM_Ret fm = Some r" and rb: "fst r < FM_Base fm" and rh: "fst r \<notin> FM_Heap fm"
      and rf: "fst r \<notin> FM_Foot fm"
      and ok: "ptr_range_ok (MS_Mem ms) (region_ptr r) ?n"
      by (elim exE conjE)
    have "fst r \<notin> B" using Br r by blast
    with same have "fmlookup (MM_Blocks (MS_Mem ms')) (fst r) = fmlookup (MM_Blocks (MS_Mem ms)) (fst r)" by simp
    with ok have ok': "ptr_range_ok (MS_Mem ms') (region_ptr r) ?n" by (simp add: ptr_range_ok_def region_ptr_def)
    show "\<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm \<and> fst r \<notin> FM_Heap fm \<and> fst r \<notin> FM_Foot fm
            \<and> ptr_range_ok (MS_Mem ms') (region_ptr r) ?n"
      using r rb rh rf ok' by (intro exI[of _ r] conjI)
  qed
  have base: "FM_Base fm \<le> MM_Next (MS_Mem ms')" using si_base[OF si] nx by simp
  show "stmt_inv cg fm st ms'"
    unfolding stmt_inv_def
    using si_env[OF si] si_targets[OF si] pieces share aux retb base si_store_base[OF si] stack si_keep[OF si]
      apart
    by (intro conjI)
qed

end

end
