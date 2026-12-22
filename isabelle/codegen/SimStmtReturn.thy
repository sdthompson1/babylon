theory SimStmtReturn
  imports SimStmtCtl SimStmtStore
begin

(* ========================================================================== *)
(* The simulation of statements: return                                       *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* `return t`. Core evaluates t and returns its value; the state does not
   change. The generated code is the statements of t and then, by the
   function's RetKind: MS_Return of the result, for a scalar; MS_Return of
   nothing, for the unit type; a copy of the result's bytes into the return
   buffer followed by MS_Return of nothing, otherwise. The statements of t
   are an extension (mext), after which the relation and the invariant hold
   as before. The copy writes the return buffer, which is outside the
   footprint (ret_buf_ok), so the relation and the invariant do not see it
   (frame_ret_store), and the frame clause allows it (ret_range). *)

context codegen_sim
begin

section \<open>Helpers\<close>

(* A write of the whole return buffer. The block of the buffer is outside
   the footprint, so the memory after the write agrees with the memory
   before it on everything that the relation and the invariant read; the
   write set is the same; and the write is inside what the frame clause of a
   statement allows. *)
lemma frame_ret_store:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and rk: "CG_Ret cg = RK_Buf" and r: "FM_Ret fm = Some r"
    and wr: "mem_write (MS_Mem ms) (region_ptr r) new = Some m'"
    and len: "length new = gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg)))"
  shows "frame_rel cg fm st (ms \<lparr>MS_Mem := m'\<rparr>)" and "stmt_inv cg fm st (ms \<lparr>MS_Mem := m'\<rparr>)"
    and "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms (ms \<lparr>MS_Mem := m'\<rparr>)"
    and "frame_R fm st (ms \<lparr>MS_Mem := m'\<rparr>) = frame_R fm st ms"
    and "frame_X fm st (ms \<lparr>MS_Mem := m'\<rparr>) = frame_X fm st ms"
proof -
  let ?ms2 = "ms \<lparr>MS_Mem := m'\<rparr>"
  let ?n = "gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg)))"
  let ?R = "frame_R fm st ms \<union> ret_range cg fm st"
  let ?X = "frame_X fm st ms"
  note wf = fr_mem_wf[OF fr]
  note foot = fr_foot[OF fr]
  from ret_buf_okD[OF si_ret[OF si] rk] r
  have rb: "fst r < FM_Base fm" and rh: "fst r \<notin> FM_Heap fm" and rf: "fst r \<notin> FM_Foot fm"
    and ok: "ptr_range_ok (MS_Mem ms) (region_ptr r) ?n"
    by auto
  note wr' = wr[unfolded region_ptr_def]
  have nx: "MM_Next m' = MM_Next (MS_Mem ms)" by (rule mem_write_next[OF wr])
  have wf': "mem_wf m'" by (rule mem_wf_write[OF wf wr])
  (* The write keeps the footprint. *)
  have k: "keeps (FM_Foot fm) ms ?ms2" by (rule keeps_write[OF wr' rf])
  have ag: "mem_agree (FM_Foot fm) (MS_Mem ms) (MS_Mem ?ms2)" by (rule keeps_agree[OF k])
  show fr2: "frame_rel cg fm st ?ms2"
    by (rule frame_rel_keeps[OF fr k]) (simp_all add: wf' nx)
  show Req: "frame_R fm st ?ms2 = frame_R fm st ms" by (rule frame_wr_agree(1)[OF fr si ag])
  show Xeq: "frame_X fm st ?ms2 = frame_X fm st ms" by (rule frame_wr_agree(2)[OF fr si ag])
  note pe = piece_agree[OF fr si ag]
  (* The frame clause: the written range is the return buffer. *)
  have rr: "ret_range cg fm st = {(region_ptr r, ?n)}" unfolding ret_range_def r by simp
  have cov: "range_in (MP_Addr (fst r) (snd r), length new) ?R ?X"
    unfolding range_in_def len
  proof (intro exI conjI disjI2)
    show "fst (MP_Addr (fst r) (snd r), ?n) = MP_Addr (fst r) (snd r)" by simp
    show "(MP_Addr (fst r) (snd r), ?n) \<in> ?R" unfolding rr region_ptr_def by simp
    show "snd r \<le> snd r" by simp
    show "snd r + snd (MP_Addr (fst r) (snd r), ?n) \<le> snd r + ?n" by simp
  qed
  show ef0: "ext_frame ?R ?X ms ?ms2"
    by (rule ext_frame_write[OF ext_frame_refl wf wr' disjI1[OF cov]])
  (* The pieces. *)
  have pieces: "pieces_ok fm st ?ms2"
    using si_pieces[OF si] unfolding pieces_ok_def Xeq by (simp add: pe)
  (* Sharing. *)
  have share: "share_ok fm st ?ms2"
    unfolding share_ok_def
  proof (intro conjI allI impI)
    fix c assume c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
    have "prot_ok fm st ms (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
      using si_share[OF si] c nm al unfolding share_ok_def by blast
    then show "prot_ok fm st ?ms2 (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
      unfolding prot_ok_agree[OF Req Xeq ag foot_ok_cell[OF foot c al] foot_ok_cell_reach[OF foot c al]
                  cells_rep_cell[OF fr_cells[OF fr] c al]] .
  next
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" "fmlookup (TE_GlobalVars genv) g = Some ty"
    have cr: "cell_rep genv enc hmap (MS_Mem ms) ty v (FM_GRegion fm g)"
      using fr_globals[OF fr] g unfolding globals_rep_def by fastforce
    have "prot_ok fm st ms ty v (FM_GRegion fm g)"
      using si_share[OF si] g unfolding share_ok_def by blast
    then show "prot_ok fm st ?ms2 ty v (FM_GRegion fm g)"
      unfolding prot_ok_agree[OF Req Xeq ag foot_ok_global[OF foot g] foot_ok_global_reach[OF foot g] cr] .
  qed
  (* The stack list is the same, and so is MM_Next. *)
  have stack: "\<forall>b \<in> set (MS_Stack ?ms2). b < MM_Next (MS_Mem ?ms2) \<and> b \<notin> FM_Heap fm"
    using si_stack[OF si] by (simp add: nx)
  (* What the variables say: a state that the frame clause allows from the
     state after the write is allowed from the state before it. *)
  have aux: "aux_stable cg fm st ?ms2"
    unfolding aux_stable_def Req Xeq
  proof (intro allI impI)
    fix ms'' assume ef: "ext_frame ?R ?X ?ms2 ms''"
    have stk: "\<forall>b \<in> set (MS_Stack ?ms2). b \<notin> ?X" using stack_not_frame_X[OF si] by simp
    have "ext_frame ?R ?X ms ms''" by (rule ext_frame_trans[OF ef0 ef wr_le_refl stk wf])
    from si_aux[OF si, unfolded aux_stable_def, rule_format, OF this]
    have ar: "aux_rel cg fm st ms ms''" .
    have ar0: "aux_rel cg fm st ms ?ms2"
      by (rule si_aux[OF si, unfolded aux_stable_def, rule_format, OF ef0])
    show "aux_rel cg fm st ?ms2 ms''" by (rule aux_rel_rebase[OF ar0 ar])
  qed
  (* The return buffer: a write keeps the length of its block. *)
  have retb: "ret_buf_ok cg fm st ?ms2"
  proof (rule ret_buf_okI)
    show "\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r < FM_Base fm \<and> fst r \<notin> FM_Foot fm" by (rule ret_buf_ok_out[OF si_ret[OF si]])
  next
    have ok': "ptr_range_ok (MS_Mem ?ms2) (region_ptr r) ?n"
      using ptr_range_ok_write[OF wr ok] by simp
    show "\<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm \<and> fst r \<notin> FM_Heap fm \<and> fst r \<notin> FM_Foot fm
            \<and> ptr_range_ok (MS_Mem ?ms2) (region_ptr r) ?n"
      using r rb rh rf ok' by (intro exI[of _ r] conjI)
  qed
  have base: "FM_Base fm \<le> MM_Next (MS_Mem ?ms2)" using si_base[OF si] by (simp add: nx)
  (* The pointers of the variables: the return buffer is outside the footprint. *)
  have ar0: "aux_rel cg fm st ms ?ms2"
    by (rule si_aux[OF si, unfolded aux_stable_def, rule_format, OF ef0])
  have apart: "ptrs_apart cg fm st ?ms2"
  proof (rule ptrs_apart_step[where N = "{}" and RR = "ret_range cg fm st" and cg = cg and fm = fm and st = st
               and ms = ms,
               OF si_apart[OF si] ar_ptrs[OF ar0] ef0 _ fr_foot[OF fr, unfolded foot_ok_def, THEN conjunct1]])
    fix p k b off assume "(p, k) \<in> ret_range cg fm st" and "p = MP_Addr b off"
    then show "b \<notin> FM_Foot fm" by (rule ret_range_out[OF si_ret[OF si]])
  qed (simp_all add: Req Xeq)
  show "stmt_inv cg fm st ?ms2"
    unfolding stmt_inv_def
    using si_env[OF si] si_targets[OF si] pieces share aux retb base si_store_base[OF si] stack si_keep[OF si]
      apart
    by (intro conjI)
qed


section \<open>The case\<close>

lemma stmt_sim_Return:
  assumes IH: "term_sim k t"
  shows "stmt_sim (Suc k) (CoreStmt_Return t)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l: "lower_stmt cg (CoreStmt_Return t) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and ct: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_Return t) = Some env'"
    and sz: "stmt_szok cg st (CoreStmt_Return t)"
    and ex: "interp_statement d (Suc k) st (CoreStmt_Return t) = Inr res"
  let ?env = "CG_TyEnv cg"
  let ?rty = "TE_ReturnType ?env"
  let ?n = "gsz genv enc (ity st ?rty)"
  from ct have tt: "core_term_type ?env NotGhost t = Some ?rty" by (auto split: if_splits)
  from ex obtain v where ev: "interp_term d k st t = Inr v" and res: "res = Return st v"
    by (auto split: sum.splits)
  from sz have tsz: "term_szok cg st t" unfolding stmt_szok_def term_all_def term_tys_all_def by simp
  note rkd = fr_ret[OF fr]
  (* After the statements of the term: a MS_Return that changes nothing. *)
  have post_same: "stmt_post cg s2 fm st ms (S1 @ [MS_Return oe]) (Return st v)"
    if run1: "runs ctx ms S1 ms1 MO_Normal" and mx: "mext ms ms1" and nm1: "names_ok ms1 s2"
      and rr: "runs1 ctx ms1 (MS_Return oe) ms1 (MO_Return mv)" and ro: "ret_ok cg fm st ms1 v mv"
    for S1 ms1 s2 oe mv
  proof (rule stmt_post_mext[OF fr si mx run1])
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr mx])
    have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr si mx])
    show "stmt_post cg s2 fm st ms1 [MS_Return oe] (Return st v)"
      by (rule stmt_post_ReturnI[OF runs_single[OF rr] nm1 ext_frame_refl fm_kept_refl _ order_refl
                refl refl fr1 si1 wr_le_refl ro leak_step_refl[OF fr1]]) simp
  qed
  show "stmt_post cg' s' fm st ms S res"
  proof (cases "CG_Ret cg")
    case (RK_Scalar cty)
    from l obtain S1 e where low: "lower_term cg t s = Inr ((S1, e), s')"
      and S: "S = S1 @ [MS_Return (Some e)]" and cg': "cg' = cg"
      by (auto simp: lower_stmt.simps RK_Scalar split: prod.splits elim!: cg_bind_InrE)
    have sc: "scalar_ty ?rty = Some cty"
      using rkd RK_Scalar by (auto simp: ret_kind_def split: option.splits if_splits)
    from term_simD[OF IH low fr nm tt tsz ev] obtain ms1 where
      run1: "runs ctx ms S1 ms1 MO_Normal" and mx: "mext ms ms1" and nm1: "names_ok ms1 s'"
      and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e ?rty v"
      by blast
    from res_ok_scalarD[OF r1 sc] obtain mv where sv: "scalar_val hmap v = Some mv"
      and ht: "val_has_ty mv cty" and ee: "eval_expr enc ms1 e = Some mv"
      by blast
    have rr: "runs1 ctx ms1 (MS_Return (Some e)) ms1 (MO_Return (Some mv))"
      by (rule runs1_Return_Some) (simp add: ctx_enc ee)
    have ro: "ret_ok cg fm st ms1 v (Some mv)" unfolding ret_ok_def RK_Scalar using sv ht by simp
    show ?thesis unfolding S cg' res by (rule post_same[OF run1 mx nm1 rr ro])
  next
    case RK_Unit
    have ro: "ret_ok cg fm st ms1 v None" for ms1 :: "'w MState" unfolding ret_ok_def RK_Unit by simp
    show ?thesis
    proof (cases "t = CoreTm_Record []")
      case True
      from l have S: "S = [MS_Return None]" and cg': "cg' = cg" and s': "s' = s"
        by (auto simp: lower_stmt.simps RK_Unit True)
      show ?thesis
        unfolding S cg' res s'
        by (rule stmt_post_ReturnI[OF runs_single[OF runs1_Return_None] nm ext_frame_refl fm_kept_refl _
                  order_refl refl refl fr si wr_le_refl ro leak_step_refl[OF fr]]) simp
    next
      case False
      from l obtain S1 e where low: "lower_term cg t s = Inr ((S1, e), s')"
        and S: "S = S1 @ [MS_Return None]" and cg': "cg' = cg"
        by (auto simp: lower_stmt.simps RK_Unit False split: prod.splits elim!: cg_bind_InrE)
      from term_simD[OF IH low fr nm tt tsz ev] obtain ms1 where
        run1: "runs ctx ms S1 ms1 MO_Normal" and mx: "mext ms ms1" and nm1: "names_ok ms1 s'"
        by blast
      show ?thesis unfolding S cg' res by (rule post_same[OF run1 mx nm1 runs1_Return_None ro])
    qed
  next
    case RK_Buf
    from l obtain S1 p where low: "lower_term cg t s = Inr ((S1, p), s')"
      and S: "S = S1 @ [MS_Copy (ME_Var ret_param) p (cg_size cg ?rty), MS_Return None]" and cg': "cg' = cg"
      by (auto simp: lower_stmt.simps RK_Buf split: prod.splits elim!: cg_bind_InrE)
    have sc: "scalar_ty ?rty = None"
      using rkd RK_Buf by (auto simp: ret_kind_def split: option.splits if_splits)
    from term_simD[OF IH low fr nm tt tsz ev] obtain ms1 where
      run1: "runs ctx ms S1 ms1 MO_Normal" and mx: "mext ms ms1" and nm1: "names_ok ms1 s'"
      and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 p ?rty v"
      by blast
    let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1"
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr mx])
    have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr si mx])
    (* The result is a place: bytes that represent the value. *)
    have po: "place_ok ?F1 st ms1 p ?rty v" by (rule res_ok_placeD[OF r1 sc])
    from po obtain q where evp: "eval_expr enc ms1 p = Some (MV_Ptr q)"
      and va: "val_at ?F1 ms1 q (ity st ?rty) v"
      by (rule place_okE)
    from va obtain bs where rd: "mem_read (MS_Mem ms1) q ?n = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms1) (ity st ?rty) v bs"
      unfolding val_at_def by blast
    have len: "length bs = ?n" by (rule mem_read_length[OF rd])
    (* ret$ holds the pointer to the return buffer, which can be written. *)
    from ar_ret[OF si_aux_now[OF si1] RK_Buf] obtain r where r: "FM_Ret fm = Some r"
      and vh: "var_holds (FM_Foot fm) ms1 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      by blast
    have evr: "eval_expr enc ms1 (ME_Var ret_param) = Some (MV_Ptr (region_ptr r))"
      by (rule var_holds_eval(1)[OF vh])
    from ret_buf_okD[OF si_ret[OF si1] RK_Buf] r
    have ok: "ptr_range_ok (MS_Mem ms1) (region_ptr r) ?n" by auto
    have "\<exists>m'. mem_write (MS_Mem ms1) (region_ptr r) bs = Some m'"
      using ok len by (auto simp: ptr_range_ok_def mem_write_def region_ptr_def split: option.splits)
    then obtain m' where wr: "mem_write (MS_Mem ms1) (region_ptr r) bs = Some m'" ..
    let ?ms2 = "ms1 \<lparr>MS_Mem := m'\<rparr>"
    (* The size of the return type. *)
    have wk: "is_well_kinded ?env ?rty" by (rule core_term_type_well_kinded[OF tt fr_wf[OF fr]])
    have szr: "szok st ?rty" by (rule term_all_type[OF tsz]) (use tt in simp)
    have sze: "eval_size (MC_Enc ctx) ms1 (cg_size cg ?rty) = Some ?n"
      unfolding ctx_enc eval_size_def eval_int_def eval_cg_size(1)[OF fr1 wk szr] by simp
    have epr: "eval_ptr (MC_Enc ctx) ms1 (ME_Var ret_param) = Some (region_ptr r)"
      unfolding ctx_enc eval_ptr_def evr by simp
    have epp: "eval_ptr (MC_Enc ctx) ms1 p = Some q" unfolding ctx_enc eval_ptr_def evp by simp
    have runc: "runs1 ctx ms1 (MS_Copy (ME_Var ret_param) p (cg_size cg ?rty)) ?ms2 MO_Normal"
      by (rule runs1_Copy[OF epr epp sze rd wr])
    have run2: "runs ctx ms1 [MS_Copy (ME_Var ret_param) p (cg_size cg ?rty), MS_Return None] ?ms2
                  (MO_Return None)"
      by (rule runs_Cons[OF runc runs_single[OF runs1_Return_None]])
    have nm2: "names_ok ?ms2 s'" by (rule names_ok_cong[OF nm1]) simp
    (* The write of the buffer. *)
    note frs = frame_ret_store[OF fr1 si1 RK_Buf r wr len]
    have wl: "wr_le ms1 (frame_R fm st ?ms2) (frame_X fm st ?ms2) (frame_R fm st ms1) (frame_X fm st ms1)"
      unfolding frs(4) frs(5) by simp
    have rd2: "mem_read (MS_Mem ?ms2) (region_ptr r) ?n = Some bs"
      using mem_read_mem_write[OF wr[unfolded region_ptr_def]] by (simp add: len region_ptr_def)
    have ro: "ret_ok cg fm st ?ms2 v None"
      unfolding ret_ok_def RK_Buf using r rd2 rep by auto
    (* Nothing is lost: the buffer is outside the footprint, and a write allocates nothing. *)
    have ls: "leak_step fm st ms1 fm st ?ms2"
    proof (rule leak_step_keeps[OF fr1])
      have nf: "fst r \<notin> FM_Foot fm" using ret_buf_ok_out[OF si_ret[OF si1]] r by blast
      show "keeps (FM_Foot fm) ms1 ?ms2" by (rule keeps_write[OF wr[unfolded region_ptr_def] nf])
      show "new_on_stack ms1 ?ms2" if tight
        by (rule mextw_new[OF mextw_write[OF wr[unfolded region_ptr_def] order_refl] that])
    qed
    have post: "stmt_post cg s' fm st ms1 [MS_Copy (ME_Var ret_param) p (cg_size cg ?rty), MS_Return None]
                  (Return st v)"
      by (rule stmt_post_ReturnI[OF run2 nm2 frs(3) fm_kept_refl _ order_refl refl refl frs(1) frs(2) wl ro ls])
         simp
    show ?thesis unfolding S cg' res by (rule stmt_post_mext[OF fr si mx run1 post])
  qed
qed

end

end
