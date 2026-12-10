theory SimStmtBindRef
  imports SimStmtBind
begin

(* ========================================================================== *)
(* The simulation of statements: the state after the declaration of a ref     *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

(* `ref x = lv` binds x in Core to the location of lv (bind_ref) when the
   base variable of lv is writable, and to a new const cell that holds a
   copy of the value (bind_const_local) when it is read-only. In MiniC x is
   a pointer variable that holds the address of lv, or a lazy reference: a
   tree over the base variable's representation, with the indices frozen in
   variables. In both cases the statements that ran allocated and wrote new
   blocks only.

   The two lemmas of this theory, frame_bind_ref and frame_bind_alias, give
   the relation and the invariant after the declaration. They take the
   representation of x as a hypothesis in the form that the invariant needs
   it (stab): the representation denotes the location of x in every state
   that has the variables of the final state, agrees with it on the new
   blocks, and in which the frame's old variables say what they said
   (aux_rel); and a pointer variable is pinned there. The case lemma has it
   from the lemmas about lower_addr and freeze_lvalue (SimStmtRefAddr.thy,
   SimStmtRefFreeze.thy). *)

section \<open>Helpers\<close>

lemma var_loc_bind_ref:
  "var_loc (bind_ref x (a, p) st) y = (if y = x then Some (CL_Cell a p) else var_loc st y)"
  by (auto simp: var_loc_def split: option.splits)

context codegen_sim
begin

(* A state that the frame clause allows after the statements of a term (or
   of a declaration that wrote new blocks only): it is one that the frame
   clause allows from the state before them, and it agrees with the state
   after them on the blocks that they allocated: no block of the write set
   and no range of it is in a new block. *)
lemma bref_later:
  fixes st :: "'w InterpState" and ms ms' ms3 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and mx: "mext ms ms'"
    and ef: "ext_frame (frame_R fm st ms' \<union> ret_range cg fm st) (frame_X fm st ms') ms' ms3"
  shows "aux_rel cg fm st ms ms3" and "aux_rel cg fm st ms' ms3" and "vars_le ms' ms3"
    and "mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)"
proof -
  note fr1 = frame_rel_mext[OF fr mx] and si1 = stmt_inv_mext[OF fr si mx]
  note Req = frame_wr_mext(1)[OF fr si mx] and Xeq = frame_wr_mext(2)[OF fr si mx]
  note wf = fr_mem_wf[OF fr]
  have ef0: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms'"
    by (rule ext_frame_mono[OF mext_ext_frame[OF mx wf]]) simp_all
  have stk: "\<forall>b \<in> set (MS_Stack ms'). b \<notin> frame_X fm st ms"
    using stack_not_frame_X[OF si1] unfolding Xeq .
  have ef3: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms3"
    by (rule ext_frame_trans[OF ef0 ef[unfolded Req Xeq] wr_le_refl stk wf])
  show "aux_rel cg fm st ms ms3" by (rule aux_stableD(1)[OF si ef3])
  show "aux_rel cg fm st ms' ms3" by (rule aux_stableD(1)[OF si1 ef])
  show "vars_le ms' ms3" by (rule ef_vars[OF ef])
  have nx: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')" by (rule mextw_next[OF mx])
  have hb: "FM_Heap fm \<subseteq> {..<MM_Next (MS_Mem ms)}" by (rule heap_ok_below[OF fr_heap[OF fr]])
  have fb: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}" by (rule fr_foot_below[OF fr])
  show "mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)"
  proof (rule ext_frame_blocks_agree(2)[OF ef])
    show "new_blocks ms ms' \<subseteq> {..<MM_Next (MS_Mem ms')}" by (auto simp: new_blocks_def)
    show "new_blocks ms ms' \<inter> frame_X fm st ms' = {}"
      using frame_X_heap[OF si1] hb by (auto simp: new_blocks_def)
  next
    fix p n b off
    assume pn: "(p, n) \<in> frame_R fm st ms' \<union> ret_range cg fm st" and p: "p = MP_Addr b off"
    from pn have "b < MM_Next (MS_Mem ms)"
    proof
      assume "(p, n) \<in> frame_R fm st ms'"
      from frame_R_foot[OF fr1 si1 this[unfolded p]] fb show ?thesis by blast
    next
      assume rr: "(p, n) \<in> ret_range cg fm st"
      then obtain r where r: "FM_Ret fm = Some r" and pr: "p = region_ptr r"
        unfolding ret_range_def by (auto split: option.splits)
      from ret_buf_ok_base[OF si_ret[OF si]] r have "fst r < FM_Base fm" by blast
      moreover have "fst r = b" using pr p by (simp add: region_ptr_def)
      ultimately show ?thesis using si_base[OF si] by simp
    qed
    then show "b \<notin> new_blocks ms ms'" by (simp add: new_blocks_def)
  qed
qed

(* What the frame's variables say stays true after the declaration of x,
   for the new environment, frame map and Core state: the old variables are
   where they were, with the same roots; the footprint has grown by the new
   blocks; the write set is the same; and the representation of x denotes
   its location, and pins it if it is a pointer variable, in every state as
   in the hypothesis stab. *)
lemma bref_aux_stable:
  fixes st st' :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and mx: "mext ms ms'"
    and cgV: "CG_Vars cg' = fmupd x rep (CG_Vars cg)"
    and ret': "CG_Ret cg' = CG_Ret cg"
    and rty': "TE_ReturnType (CG_TyEnv cg') = TE_ReturnType (CG_TyEnv cg)"
    and tvs: "TE_TypeVars (CG_TyEnv cg') = TE_TypeVars (CG_TyEnv cg)"
    and lkx: "tyenv_lookup_var (CG_TyEnv cg') x = Some ty1"
    and lko: "\<And>y. y \<noteq> x \<Longrightarrow> tyenv_lookup_var (CG_TyEnv cg') y = tyenv_lookup_var (CG_TyEnv cg) y"
    and kind: "rep_kind_ok ty1 rep"
    and nb: "\<And>a. rep_addr rep = Some a \<Longrightarrow> \<exists>n. rep = VR_Ptr n"
    and sA: "IS_TyArgs st' = IS_TyArgs st"
    and vlx: "var_loc st' x = Some locx" and vlo: "\<And>y. y \<noteq> x \<Longrightarrow> var_loc st' y = var_loc st y"
    and lro: "\<And>y loc. var_loc st y = Some loc \<Longrightarrow> loc_root fm' loc = loc_root fm loc"
    and fF: "FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms'" and fRet: "FM_Ret fm' = FM_Ret fm"
    and fWr: "FM_Wr fm' = FM_Wr fm" and fFun: "FM_Fun fm' = FM_Fun fm"
    and fTg: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
                FM_Typing fm' ! a = FM_Typing fm ! a \<and> FM_Regions fm' ! a = FM_Regions fm ! a"
    and R': "frame_R fm' st' ms' = frame_R fm st ms'" and X': "frame_X fm' st' ms' = frame_X fm st ms'"
    and stab: "\<And>ms3 :: 'w MState. vars_le ms' ms3 \<Longrightarrow> mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)
                 \<Longrightarrow> aux_rel cg fm st ms ms3 \<Longrightarrow>
                 rep_at fm' (IS_TyArgs st) ms3 rep (loc_root fm' locx)
                 \<and> (\<forall>n r ty0 p ty. rep = VR_Ptr n \<longrightarrow> loc_root fm' locx = (r, ty0, p) \<longrightarrow>
                      type_at_path genv ty0 p = Some ty \<longrightarrow>
                      (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                         \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                         \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) ty q))"
    and lzb: "\<And>ll n. rep = VR_Lazy ll \<Longrightarrow> ll_base ll = VR_Ptr n \<Longrightarrow> lazy_base_of cg fm st yb ll n"
  shows "aux_stable cg' fm' st' ms'" and "vars_rel cg' fm' st' ms'" and "sizes_rel cg' fm' st' ms'"
proof -
  have Fsub: "FM_Foot fm \<subseteq> FM_Foot fm'" unfolding fF by blast
  have rr: "ret_range cg' fm' st' = ret_range cg fm st" by (rule ret_range_cong[OF fRet rty' sA])
  have asz_eq: "asz st' = asz st" by (simp add: asz_def sA)
  have ar: "aux_rel cg' fm' st' ms' ms3"
    if ef: "ext_frame (frame_R fm st ms' \<union> ret_range cg fm st) (frame_X fm st ms') ms' ms3"
    for ms3 :: "'w MState"
  proof -
    note L = bref_later[OF fr si mx ef]
    note a0 = L(1) and a1 = L(2)
    note S = stab[OF L(3) L(4) a0]
    show ?thesis
    proof (rule aux_relI)
      show "vars_rel cg' fm' st' ms3"
        unfolding vars_rel_def
      proof (intro allI impI)
        fix y rep0 assume lk: "fmlookup (CG_Vars cg') y = Some rep0"
        show "(\<exists>loc. var_loc st' y = Some loc \<and> rep_at fm' (IS_TyArgs st') ms3 rep0 (loc_root fm' loc))
              \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv cg') y = Some sty \<longrightarrow> rep_kind_ok sty rep0)"
        proof (cases "y = x")
          case True
          with lk cgV have r0: "rep0 = rep" by simp
          show ?thesis unfolding True r0 sA using vlx S[THEN conjunct1] lkx kind by simp
        next
          case False
          with lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some rep0" by simp
          note V0 = ar_vars[OF a0, unfolded vars_rel_def, rule_format, OF lk0]
          from V0[THEN conjunct1] obtain loc where vl: "var_loc st y = Some loc"
            and ra0: "rep_at fm (IS_TyArgs st) ms3 rep0 (loc_root fm loc)"
            by (elim exE conjE)
          from rep_at_foot_mono[OF Fsub, THEN conjunct1, rule_format, OF ra0]
          have "rep_at fm' (IS_TyArgs st') ms3 rep0 (loc_root fm' loc)" by (simp add: sA lro[OF vl])
          moreover have "var_loc st' y = Some loc" using vlo[OF False] vl by simp
          moreover have "\<forall>sty. tyenv_lookup_var (CG_TyEnv cg') y = Some sty \<longrightarrow> rep_kind_ok sty rep0"
            using V0[THEN conjunct2] lko[OF False] by simp
          ultimately show ?thesis by blast
        qed
      qed
      show "sizes_rel cg' fm' st' ms3"
        unfolding sizes_rel_def tvs fFun asz_eq
      proof (intro allI impI)
        fix tv assume tv: "tv |\<in>| TE_TypeVars (CG_TyEnv cg)"
        note S0 = ar_sizes[OF a0, unfolded sizes_rel_def, rule_format, OF tv]
        show "var_holds (FM_Foot fm') ms3 (size_param tv) CTy_U64 (MV_U64 (int (asz st tv)))
              \<and> asz st tv \<le> fun_bound P m (FM_Fun fm) tv"
          using var_holds_mono[OF S0[THEN conjunct1] Fsub] S0[THEN conjunct2] by blast
      qed
      show "ptrs_rel cg' fm' st' ms' ms3"
      proof (rule ptrs_relI)
        fix y n loc r ty0 p ty
        assume lk: "fmlookup (CG_Vars cg') y = Some (VR_Ptr n)" and vl': "var_loc st' y = Some loc"
          and lr: "loc_root fm' loc = (r, ty0, p)" and tp: "type_at_path genv ty0 p = Some ty"
        show "\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) ty q"
        proof (cases "y = x")
          case True
          with lk cgV have r0: "rep = VR_Ptr n" by simp
          from vl' True vlx have l0: "loc = locx" by simp
          show ?thesis by (rule S[THEN conjunct2, rule_format, OF r0 lr[unfolded l0] tp])
        next
          case False
          with lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some (VR_Ptr n)" by simp
          have vl: "var_loc st y = Some loc" using vl' vlo[OF False] by simp
          from pr_ptr[OF ar_ptrs[OF a1] lk0 vl lr[unfolded lro[OF vl]] tp]
          obtain q where v1: "var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)"
            and v3: "var_holds (FM_Foot fm) ms3 n CTy_CharPtr (MV_Ptr q)"
            and an: "anchored (FM_Foot fm) (MS_Mem ms') (MS_Mem ms3) ty q" by blast
          show ?thesis
            using var_holds_mono[OF v1 Fsub] var_holds_mono[OF v3 Fsub] anchored_mono[OF an Fsub] by blast
        qed
      next
        fix y rep0 a loc r ty0 p
        assume lk: "fmlookup (CG_Vars cg') y = Some rep0" and ra: "rep_addr rep0 = Some a"
          and np: "\<And>n. rep0 \<noteq> VR_Ptr n" and vl': "var_loc st' y = Some loc"
          and lr: "loc_root fm' loc = (r, ty0, p)"
        have ne: "y \<noteq> x"
        proof
          assume "y = x"
          with lk cgV have "rep0 = rep" by simp
          with nb[of a] ra np show False by blast
        qed
        with lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some rep0" by simp
        have vl: "var_loc st y = Some loc" using vl' vlo[OF ne] by simp
        show "anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) ty0 (region_ptr r)"
          by (rule anchored_mono[OF pr_buf[OF ar_ptrs[OF a1] lk0 ra np vl lr[unfolded lro[OF vl]]] Fsub])
      next
        fix y ll n
        assume lk: "fmlookup (CG_Vars cg') y = Some (VR_Lazy ll)" and bs: "ll_base ll = VR_Ptr n"
        show "\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) (ity st' (ll_base_ty ll)) q"
        proof (cases "y = x")
          case True
          with lk cgV have r0: "rep = VR_Lazy ll" by simp
          show ?thesis unfolding sA by (rule lazy_base_ptrs[OF ar_ptrs[OF a1] lzb[OF r0 bs] Fsub])
        next
          case False
          with lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some (VR_Lazy ll)" by simp
          show ?thesis by (rule pr_lazy_mono[OF ar_ptrs[OF a1] lk0 bs Fsub sA])
        qed
      qed
    next
      assume "CG_Ret cg' = RK_Buf"
      then have "CG_Ret cg = RK_Buf" by (simp add: ret')
      from ar_ret[OF a0 this] obtain r where r1: "FM_Ret fm = Some r"
        and r2: "var_holds (FM_Foot fm) ms3 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
        by (elim exE conjE)
      from r1 var_holds_mono[OF r2 Fsub]
      show "\<exists>r. FM_Ret fm' = Some r \<and> var_holds (FM_Foot fm') ms3 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
        unfolding fRet by blast
    next
      fix a p q assume w: "(a, p, q) \<in> FM_Wr fm'"
      then have w0: "(a, p, q) \<in> FM_Wr fm" by (simp add: fWr)
      show "place_of (FM_Foot fm') genv enc (MS_Mem ms3) (FM_Typing fm' ! a) (region_ptr (FM_Regions fm' ! a)) p q"
        using place_of_mono[OF ar_place[OF a0 w0] Fsub] fTg[OF w0] by simp
    next
      fix a p q ty assume w: "(a, p, q) \<in> FM_Wr fm'"
        and tp: "type_at_path genv (FM_Typing fm' ! a) p = Some ty" and nc: "\<not> is_complete_type ty"
      from w have w0: "(a, p, q) \<in> FM_Wr fm" by (simp add: fWr)
      from tp fTg[OF w0] have tp0: "type_at_path genv (FM_Typing fm ! a) p = Some ty" by simp
      show "mem_read (MS_Mem ms3) q (gsz genv enc ty) = mem_read (MS_Mem ms') q (gsz genv enc ty)"
        by (rule ar_read[OF a1 w0 tp0 nc])
    qed
  qed
  show "aux_stable cg' fm' st' ms'"
    unfolding aux_stable_def R' X' rr using ar by blast
  have "aux_rel cg' fm' st' ms' ms'" by (rule ar) simp
  then show "vars_rel cg' fm' st' ms'" and "sizes_rel cg' fm' st' ms'"
    by (rule ar_vars, rule ar_sizes)
qed


section \<open>A ref to a writable base\<close>

(* The state after `ref x = lv` when the base of lv is writable. Core binds
   x to the location (adr, path) of lv, which the frame can write (wl). No
   cell is added; the footprint grows by the new blocks (the pointer
   variable or the index variables of x, and the temporaries of the address
   computation); the write set is the same. *)
lemma frame_bind_ref:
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
    and matches': "state_matches_env (bind_ref x (adr, path) st) (CG_TyEnv cg') (FM_Typing fm)"
    and wl: "adr \<in> fm_own fm st \<or> (\<exists>p q rest. (adr, p, q) \<in> FM_Wr fm \<and> path = p @ rest)"
    and kind: "rep_kind_ok ty1 rep"
    and nb: "\<And>a. rep_addr rep = Some a \<Longrightarrow> \<exists>n. rep = VR_Ptr n"
    and fm': "fm' = fm \<lparr> FM_Foot := FM_Foot fm \<union> new_blocks ms ms' \<rparr>"
    and stab: "\<And>ms3 :: 'w MState. vars_le ms' ms3 \<Longrightarrow> mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)
                 \<Longrightarrow> aux_rel cg fm st ms ms3 \<Longrightarrow>
                 rep_at fm' (IS_TyArgs st) ms3 rep (cell_loc fm adr path)
                 \<and> (\<forall>n r ty0 p ty. rep = VR_Ptr n \<longrightarrow> cell_loc fm adr path = (r, ty0, p) \<longrightarrow>
                      type_at_path genv ty0 p = Some ty \<longrightarrow>
                      (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                         \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                         \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) ty q))"
    and lzb: "\<And>ll n. rep = VR_Lazy ll \<Longrightarrow> ll_base ll = VR_Ptr n \<Longrightarrow> lazy_base_of cg fm st yb ll n"
    and vlb: "\<And>ll. rep = VR_Lazy ll \<Longrightarrow> \<exists>locb. var_loc st yb = Some locb \<and> \<not> ro_loc fm locb"
    and newp: "\<And>n q r ty0 p ty. rep = VR_Ptr n \<Longrightarrow> cell_loc fm adr path = (r, ty0, p)
                 \<Longrightarrow> type_at_path genv ty0 p = Some ty
                 \<Longrightarrow> var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                 \<Longrightarrow> ptr_apart (FM_Foot fm') (frame_R fm st ms) (frame_X fm st ms) ms' False ty q"
  shows "frame_rel cg' fm' (bind_ref x (adr, path) st) ms'"
    and "stmt_inv cg' fm' (bind_ref x (adr, path) st) ms'"
    and "wr_le ms (frame_R fm' (bind_ref x (adr, path) st) ms') (frame_X fm' (bind_ref x (adr, path) st) ms')
                  (frame_R fm st ms) (frame_X fm st ms)"
    and "fm_kept fm fm' (length (IS_Store st))" and "FM_Heap fm' = FM_Heap fm"
proof -
  define st' where "st' = bind_ref x (adr, path) st"
  note fr1 = frame_rel_mext[OF fr mx] and si1 = stmt_inv_mext[OF fr si mx]
  note wr1 = frame_wr_mext[OF fr si mx]
  have nx: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')" by (rule mextw_next[OF mx])

  (* The fields of the new frame map and of the new Core state. *)
  have fT: "FM_Typing fm' = FM_Typing fm" and fRg: "FM_Regions fm' = FM_Regions fm"
    and fB: "FM_Bound fm' = FM_Bound fm" and fA: "FM_Alias fm' = FM_Alias fm"
    and fF: "FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms'" and fM: "FM_Mut fm' = FM_Mut fm"
    and fG: "FM_GRegion fm' = FM_GRegion fm" and fFun: "FM_Fun fm' = FM_Fun fm"
    and fH: "FM_Heap fm' = FM_Heap fm" and fBase: "FM_Base fm' = FM_Base fm"
    and fSB: "FM_StoreBase fm' = FM_StoreBase fm" and fRet: "FM_Ret fm' = FM_Ret fm"
    and fWr: "FM_Wr fm' = FM_Wr fm" and fK: "FM_Keep fm' = FM_Keep fm"
    by (simp_all add: fm')
  have sS: "IS_Store st' = IS_Store st" and sG: "IS_Globals st' = IS_Globals st"
    and sA: "IS_TyArgs st' = IS_TyArgs st" and sW: "IS_World st' = IS_World st"
    and sGh: "IS_Ghost st' = IS_Ghost st"
    and sL: "IS_Locals st' = fmdrop x (IS_Locals st)" and sRf: "IS_Refs st' = fmupd x (adr, path) (IS_Refs st)"
    and sC: "IS_ConstLocals st' = fminus (IS_ConstLocals st) {|x|}"
    by (simp_all add: st'_def)
  have vloc: "\<And>y. var_loc st' y = (if y = x then Some (CL_Cell adr path) else var_loc st y)"
    unfolding st'_def by (rule var_loc_bind_ref)
  have cl: "cell_loc fm' a p = cell_loc fm a p" for a p by (simp add: cell_loc_def fA fT fRg cong: option.case_cong)
  have lr: "loc_root fm' loc = loc_root fm loc" for loc by (cases loc) (simp_all add: cl fG)
  have own: "fm_own fm' st' = fm_own fm st" by (simp add: fm_own_def fSB fM sS)
  have tags: "wr_tags fm' st' = wr_tags fm st" by (simp add: wr_tags_def own fWr)
  have pc: "piece fm' st' ms' t = piece fm st ms' t" for t
    unfolding piece_def cell_range_def fT fRg sS ..
  have R': "frame_R fm' st' ms' = frame_R fm st ms'" by (simp add: frame_R_def tags pc)
  have X': "frame_X fm' st' ms' = frame_X fm st ms'" by (simp add: frame_X_def tags pc)

  (* What the variables say, now and in every state that the frame clause
     allows. *)
  have vlx: "var_loc st' x = Some (CL_Cell adr path)" by (simp add: vloc)
  have vlo: "\<And>y. y \<noteq> x \<Longrightarrow> var_loc st' y = var_loc st y" by (simp add: vloc)
  have fTg: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
               FM_Typing fm' ! a = FM_Typing fm ! a \<and> FM_Regions fm' ! a = FM_Regions fm ! a"
    by (simp add: fT fRg)
  have lrx: "loc_root fm' (CL_Cell adr path) = cell_loc fm adr path" by (simp add: cl)
  note AX = bref_aux_stable[OF fr si mx cgV ret' rty' tvs lkx lko kind nb sA vlx vlo lr fF fRet fWr fFun fTg R' X'
              stab[folded lrx] lzb]
  note AX1 = AX(1) and AX2 = AX(2) and AX3 = AX(3)

  (* 1. The relation. *)
  have fb: "FM_Foot fm \<union> new_blocks ms ms' \<subseteq> {..<MM_Next (MS_Mem ms')}"
    using fr_foot_below[OF fr] nx by (auto simp: new_blocks_def)
  have fr2: "frame_rel cg fm' st ms'"
    unfolding fm' by (rule frame_rel_foot[OF fr1 _ fb]) simp
  note retk = fr_ret[OF fr]
  have F1: "frame_rel cg' fm' st' ms'"
    unfolding frame_rel_def
  proof (intro conjI)
    show "tyenv_well_formed (CG_TyEnv cg')" by (rule wf')
    show "same_tables (CG_TyEnv cg')" by (rule tables')
    show "TE_FunctionGhost (CG_TyEnv cg') = NotGhost" by (rule notghost')
    show "state_matches_env st' (CG_TyEnv cg') (FM_Typing fm')" unfolding fT st'_def by (rule matches')
    show "IS_Ghost st' = NotGhost" unfolding sGh by (rule fr_mode[OF fr])
    show "typesubst_complete (IS_TyArgs st')" unfolding sA by (rule fr_tyargs_complete[OF fr])
    show "\<forall>ty \<in> fmran' (IS_TyArgs st'). math_free ty" unfolding sA by (rule fr_tyargs_math_free[OF fr])
    show "IS_World st' = MS_World ms'" unfolding sW by (rule fr_world[OF fr2])
    show "mem_wf (MS_Mem ms')" by (rule fr_mem_wf[OF fr2])
    show "cells_rep fm' st' ms'" using fr_cells[OF fr2] by (simp add: cells_rep_def sS)
    show "globals_rep genv enc hmap (MS_Mem ms') (IS_Globals st') (FM_GRegion fm')"
      unfolding sG by (rule fr_globals[OF fr2])
    show "foot_ok fm' st' ms'" using fr_foot[OF fr2] by (simp add: foot_ok_def sS sG)
    show "mut_owned fm' st' ms'" using fr_owned[OF fr2] by (simp add: mut_owned_def sS sG)
    show "vars_rel cg' fm' st' ms'" by (rule AX2)
    show "sizes_rel cg' fm' st' ms'" by (rule AX3)
    show "CG_Ret cg' = ret_kind (TE_ReturnType (CG_TyEnv cg'))" unfolding ret' rty' by (rule retk)
    show "heap_ok fm' st' ms'" using fr_heap[OF fr2] by (simp add: heap_ok_def sS sG)
    show "alias_ok fm' st'" using fr_alias[OF fr2] by (simp add: alias_ok_def sS sG)
    show "funs_rel st'" by (rule funs_rel_cong[OF fr_funs[OF fr]]) (simp add: st'_def)
    show "gvars_ok fm' ms'" by (rule gvars_ok_cong[OF fr_gvars[OF fr2] refl]) (simp add: fG)
    show "FM_Heap fm' \<subseteq> FM_Foot fm'" using fr_heap_foot[OF fr2] by (simp add: fH)
  qed

  (* 2. The invariant, clause by clause. *)
  note E = si_env[OF si, unfolded env_wr_def]
  have inv_env: "env_wr fm' st'"
    unfolding env_wr_def own fWr fM
  proof (intro conjI allI impI)
    fix y a assume lk: "fmlookup (IS_Locals st') y = Some a" and nc: "y |\<notin>| IS_ConstLocals st'"
    from lk have ne: "y \<noteq> x" and l0: "fmlookup (IS_Locals st) y = Some a" by (auto simp: sL split: if_splits)
    from nc ne have n0: "y |\<notin>| IS_ConstLocals st" by (simp add: sC)
    show "a \<in> fm_own fm st" by (rule E[THEN conjunct1, rule_format, OF l0 n0])
  next
    fix y a p assume lk: "fmlookup (IS_Refs st') y = Some (a, p)"
    show "a \<in> fm_own fm st \<or> (\<exists>p' q rest. (a, p', q) \<in> FM_Wr fm \<and> p = p' @ rest)"
    proof (cases "y = x")
      case True
      with lk have "a = adr" and "p = path" by (simp_all add: sRf)
      with wl show ?thesis by simp
    next
      case False
      with lk have l0: "fmlookup (IS_Refs st) y = Some (a, p)" by (simp add: sRf)
      show ?thesis by (rule E[THEN conjunct2, THEN conjunct1, rule_format, OF l0])
    qed
  next
    fix y a assume lk: "fmlookup (IS_Locals st') y = Some a" and c: "y |\<in>| IS_ConstLocals st'"
    from lk have l0: "fmlookup (IS_Locals st) y = Some a" by (auto simp: sL split: if_splits)
    from c have c0: "y |\<in>| IS_ConstLocals st" by (simp add: sC)
    show "a \<notin> FM_Mut fm" by (rule E[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF l0 c0])
  next
    fix y ap assume lk: "fmlookup (IS_Refs st') y = Some ap"
    show "y |\<notin>| IS_ConstLocals st'"
    proof (cases "y = x")
      case True
      then show ?thesis by (simp add: sC)
    next
      case False
      with lk have l0: "fmlookup (IS_Refs st) y = Some ap" by (simp add: sRf)
      from E[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format, OF l0] show ?thesis by (simp add: sC)
    qed
  qed
  have inv_tg: "targets_ok fm' st'"
    using si_targets[OF si] by (simp add: targets_ok_def fWr fSB fM fBase fT sS)
  have inv_pc: "pieces_ok fm' st' ms'"
    using si_pieces[OF si1] by (simp add: pieces_ok_def tags pc X' fH)
  have inv_sh: "share_ok fm' st' ms'"
    using si_share[OF si1] by (simp add: share_ok_def prot_ok_def R' X' fM fA fT fRg fG sS sG)
  have inv_ret: "ret_buf_ok cg' fm' st' ms'"
  proof (rule ret_buf_okI)
    show "\<forall>r. FM_Ret fm' = Some r \<longrightarrow> fst r < FM_Base fm' \<and> fst r \<notin> FM_Foot fm'"
      using ret_buf_ok_out[OF si_ret[OF si1]] si_base[OF si] by (auto simp: fRet fBase fF new_blocks_def)
  next
    assume "CG_Ret cg' = RK_Buf"
    then have rk: "CG_Ret cg = RK_Buf" by (simp add: ret')
    from ret_buf_okD[OF si_ret[OF si1] rk] obtain r where
      r1: "FM_Ret fm = Some r" and r2: "fst r < FM_Base fm" and r3: "fst r \<notin> FM_Heap fm"
      and r3f: "fst r \<notin> FM_Foot fm"
      and r4: "ptr_range_ok (MS_Mem ms') (region_ptr r) (gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))"
      by (elim exE conjE)
    have "fst r \<notin> new_blocks ms ms'" using r2 si_base[OF si] by (simp add: new_blocks_def)
    with r3f have r3f': "fst r \<notin> FM_Foot fm \<union> new_blocks ms ms'" by simp
    show "\<exists>r. FM_Ret fm' = Some r \<and> fst r < FM_Base fm' \<and> fst r \<notin> FM_Heap fm' \<and> fst r \<notin> FM_Foot fm'
            \<and> ptr_range_ok (MS_Mem ms') (region_ptr r) (gsz genv enc (ity st' (TE_ReturnType (CG_TyEnv cg'))))"
      unfolding fRet fBase fH fF sA rty'
      by (rule exI[of _ r], intro conjI) (rule r1 r2 r3 r3f' r4)+
  qed
  have B1: "FM_Base fm' \<le> MM_Next (MS_Mem ms')" using si_base[OF si1] by (simp add: fBase)
  have B2: "FM_StoreBase fm' \<le> length (IS_Store st')" using si_store_base[OF si] by (simp add: fSB sS)
  have B3: "\<forall>c \<in> set (MS_Stack ms'). c < MM_Next (MS_Mem ms') \<and> c \<notin> FM_Heap fm'"
    using si_stack[OF si1] by (simp add: fH)
  have inv_keep: "keep_ok fm' st'"
    by (rule keep_ok_cong[OF si_keep[OF si] fK fWr fSB]) (use si_store_base[OF si] in \<open>simp add: sS nth_append\<close>)
  (* The pointers of the variables. *)
  have adrM: "adr \<in> FM_Mut fm"
    using wl fm_ownD(3)[of adr fm st] targets_okD(2)[OF si_targets[OF si]] by blast
  have WL: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    using R' X' wr1 by simp
  have inv_apart: "ptrs_apart cg' fm' st' ms'"
  proof (rule ptrs_apart_mext_step[where N = "{x}", OF fr si mx WL _ sA])
    show "FM_Foot fm \<subseteq> FM_Foot fm'" unfolding fF by blast
  next
    fix y rep0 loc
    assume ne: "y \<notin> {x}" and lk: "fmlookup (CG_Vars cg') y = Some rep0" and vl': "var_loc st' y = Some loc"
    from ne lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some rep0" by simp
    have vl: "var_loc st y = Some loc" using vl' vlo ne by simp
    have "ro_loc fm loc = ro_loc fm' loc" by (cases loc) (simp_all add: fM)
    then show "fmlookup (CG_Vars cg) y = Some rep0 \<and> var_loc st y = Some loc
               \<and> loc_root fm loc = loc_root fm' loc \<and> ro_loc fm loc = ro_loc fm' loc"
      using lk0 vl lr by simp
  next
    fix y n loc r ty0 p ty q
    assume yx: "y \<in> {x}" and lk: "fmlookup (CG_Vars cg') y = Some (VR_Ptr n)" and vl': "var_loc st' y = Some loc"
      and lr': "loc_root fm' loc = (r, ty0, p)" and tp: "type_at_path genv ty0 p = Some ty"
      and vh: "var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)"
    from yx lk cgV have r0: "rep = VR_Ptr n" by simp
    from yx vl' vlx have l0: "loc = CL_Cell adr path" by simp
    have ro: "ro_loc fm' loc = False" unfolding l0 using adrM by (simp add: fM)
    show "ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' loc) ty q"
      unfolding ro R' X' wr1 by (rule newp[OF r0 lr'[unfolded l0 lrx] tp vh])
  next
    fix y ll n loc q
    assume yx: "y \<in> {x}" and lk: "fmlookup (CG_Vars cg') y = Some (VR_Lazy ll)" and bs: "ll_base ll = VR_Ptr n"
      and vl': "var_loc st' y = Some loc" and vh: "var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)"
    from yx lk cgV have r0: "rep = VR_Lazy ll" by simp
    from yx vl' vlx have l0: "loc = CL_Cell adr path" by simp
    have ro: "ro_loc fm' loc = False" unfolding l0 using adrM by (simp add: fM)
    from vlb[OF r0] obtain locb where vb: "var_loc st yb = Some locb" and rb: "\<not> ro_loc fm locb" by blast
    have Fs: "FM_Foot fm \<subseteq> FM_Foot fm'" unfolding fF by blast
    show "ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' loc)
            (ity st' (ll_base_ty ll)) q"
      unfolding ro R' X' sA using lazy_base_apart[OF si1 lzb[OF r0 bs] vb Fs vh] rb by simp
  qed
  have SI: "stmt_inv cg' fm' st' ms'"
    unfolding stmt_inv_def by (intro conjI inv_env inv_tg inv_pc inv_sh AX1 inv_ret B1 B2 B3 inv_keep inv_apart)

  show "frame_rel cg' fm' (bind_ref x (adr, path) st) ms'" using F1 unfolding st'_def .
  show "stmt_inv cg' fm' (bind_ref x (adr, path) st) ms'" using SI unfolding st'_def .
  show "wr_le ms (frame_R fm' (bind_ref x (adr, path) st) ms') (frame_X fm' (bind_ref x (adr, path) st) ms')
                 (frame_R fm st ms) (frame_X fm st ms)"
    using R' X' wr1 unfolding st'_def by simp
  show "fm_kept fm fm' (length (IS_Store st))"
    unfolding fm_kept_def by (simp add: fFun fBase fSB fRet fG fWr fK fF fM fT fRg fA fB)
  show "FM_Heap fm' = FM_Heap fm" by (rule fH)
qed


section \<open>A ref to a read-only base\<close>

(* The state after `ref x = lv` when the base y of lv is read-only (a const
   local or a global). Core binds x to a new const cell that holds the value
   v of lv. The new cell is an alias cell: a name for the location of lv,
   which is the root (r, ty0, p0) of the location of y followed by the path
   `rest` that lv spells; the root is in a const cell with bytes of its own
   or in a global (a const local is not a mutable cell: env_wr), so it is
   never written. The write set is the same. *)
lemma frame_bind_alias:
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
    and lko: "\<And>z. z \<noteq> x \<Longrightarrow> tyenv_lookup_var (CG_TyEnv cg') z = tyenv_lookup_var (CG_TyEnv cg) z"
    and matches': "state_matches_env (bind_const_local x v st) (CG_TyEnv cg') (FM_Typing fm @ [ty'])"
    and vly: "var_loc st y = Some loc" and lry: "loc_root fm loc = (r, ty0, p0)"
    and ro: "\<And>c pth. loc = CL_Cell c pth \<Longrightarrow> c \<notin> FM_Mut fm"
    and lv0: "loc_value st loc = Inr v0" and gv: "get_value_at_path v0 rest = Inr v"
    and tp: "type_at_path genv ty0 (p0 @ rest) = Some ty'"
    and kind: "rep_kind_ok ty1 rep"
    and nb: "\<And>a. rep_addr rep = Some a \<Longrightarrow> \<exists>n. rep = VR_Ptr n"
    and fm': "fm' = (fm_push fm ty' rg0 (MM_Next (MS_Mem ms')))
                      \<lparr> FM_Alias := (FM_Alias fm)(length (IS_Store st) := Some (r, ty0, p0 @ rest)),
                        FM_Foot := FM_Foot fm \<union> new_blocks ms ms' \<rparr>"
    and stab: "\<And>ms3 :: 'w MState. vars_le ms' ms3 \<Longrightarrow> mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)
                 \<Longrightarrow> aux_rel cg fm st ms ms3 \<Longrightarrow>
                 rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0 @ rest)
                 \<and> (\<forall>n ty. rep = VR_Ptr n \<longrightarrow> type_at_path genv ty0 (p0 @ rest) = Some ty \<longrightarrow>
                      (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                         \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                         \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) ty q))"
    and lzb: "\<And>ll n. rep = VR_Lazy ll \<Longrightarrow> ll_base ll = VR_Ptr n \<Longrightarrow> lazy_base_of cg fm st y ll n"
    and newp: "\<And>n q ty. rep = VR_Ptr n \<Longrightarrow> type_at_path genv ty0 (p0 @ rest) = Some ty
                 \<Longrightarrow> var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                 \<Longrightarrow> ptr_apart (FM_Foot fm') (frame_R fm st ms) (frame_X fm st ms) ms' True ty q"
  shows "frame_rel cg' fm' (bind_const_local x v st) ms'"
    and "stmt_inv cg' fm' (bind_const_local x v st) ms'"
    and "wr_le ms (frame_R fm' (bind_const_local x v st) ms') (frame_X fm' (bind_const_local x v st) ms')
                  (frame_R fm st ms) (frame_X fm st ms)"
    and "fm_kept fm fm' (length (IS_Store st))" and "FM_Heap fm' = FM_Heap fm"
proof -
  let ?N = "length (IS_Store st)"
  define st' where "st' = bind_const_local x v st"
  note fr1 = frame_rel_mext[OF fr mx] and si1 = stmt_inv_mext[OF fr si mx]
  note wr1 = frame_wr_mext[OF fr si mx]
  have nx: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')" by (rule mextw_next[OF mx])
  note cr = fr_cells[OF fr]
  have lenT: "length (FM_Typing fm) = ?N" by (rule cells_rep_typing[OF cr])
  have lenR: "length (FM_Regions fm) = ?N" by (rule cells_rep_regions[OF cr])
  have lenB: "length (FM_Bound fm) = ?N" by (rule cells_rep_bound[OF cr])
  note mo = fr_owned[OF fr]
  have mut_lt: "a < ?N" if "a \<in> FM_Mut fm" for a by (rule mut_len[OF mo that])

  (* The fields of the new frame map and of the new Core state. *)
  have fT: "FM_Typing fm' = FM_Typing fm @ [ty']" and fRg: "FM_Regions fm' = FM_Regions fm @ [rg0]"
    and fB: "FM_Bound fm' = FM_Bound fm @ [MM_Next (MS_Mem ms')]"
    and fA: "FM_Alias fm' = (FM_Alias fm)(?N := Some (r, ty0, p0 @ rest))"
    and fF: "FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms'" and fM: "FM_Mut fm' = FM_Mut fm"
    and fG: "FM_GRegion fm' = FM_GRegion fm" and fFun: "FM_Fun fm' = FM_Fun fm"
    and fH: "FM_Heap fm' = FM_Heap fm" and fBase: "FM_Base fm' = FM_Base fm"
    and fSB: "FM_StoreBase fm' = FM_StoreBase fm" and fRet: "FM_Ret fm' = FM_Ret fm"
    and fWr: "FM_Wr fm' = FM_Wr fm" and fK: "FM_Keep fm' = FM_Keep fm"
    by (simp_all add: fm')
  have sS: "IS_Store st' = IS_Store st @ [v]" and sG: "IS_Globals st' = IS_Globals st"
    and sA: "IS_TyArgs st' = IS_TyArgs st" and sW: "IS_World st' = IS_World st"
    and sGh: "IS_Ghost st' = IS_Ghost st"
    and sL: "IS_Locals st' = fmupd x ?N (IS_Locals st)" and sRf: "IS_Refs st' = fmdrop x (IS_Refs st)"
    and sC: "IS_ConstLocals st' = finsert x (IS_ConstLocals st)"
    by (simp_all add: st'_def Let_def)
  have vloc: "\<And>z. var_loc st' z = (if z = x then Some (CL_Cell ?N []) else var_loc st z)"
    unfolding st'_def by (rule var_loc_bind_const)
  have oT: "\<And>a. a < ?N \<Longrightarrow> FM_Typing fm' ! a = FM_Typing fm ! a" by (simp add: fT nth_append lenT)
  have oR: "\<And>a. a < ?N \<Longrightarrow> FM_Regions fm' ! a = FM_Regions fm ! a" by (simp add: fRg nth_append lenR)
  have oB: "\<And>a. a < ?N \<Longrightarrow> FM_Bound fm' ! a = FM_Bound fm ! a" by (simp add: fB nth_append lenB)
  have oS: "\<And>a. a < ?N \<Longrightarrow> IS_Store st' ! a = IS_Store st ! a" by (simp add: sS nth_append)
  have oA: "\<And>a. a < ?N \<Longrightarrow> FM_Alias fm' a = FM_Alias fm a" by (simp add: fA)
  have oL: "\<And>a. a < ?N \<Longrightarrow> a < length (IS_Store st')" by (simp add: sS)
  have nT: "FM_Typing fm' ! ?N = ty'" by (simp add: fT nth_append lenT)
  have nS: "IS_Store st' ! ?N = v" by (simp add: sS nth_append)
  have nA: "FM_Alias fm' ?N = Some (r, ty0, p0 @ rest)" by (simp add: fA)
  have nB: "FM_Bound fm' ! ?N = MM_Next (MS_Mem ms')" by (simp add: fB nth_append lenB)
  have split: "a < ?N \<or> a = ?N" if "a < length (IS_Store st')" for a using that by (auto simp: sS)
  have plain_lt: "a < ?N" if "a < length (IS_Store st')" and "FM_Alias fm' a = None" for a
    using split[OF that(1)] that(2) nA by auto
  have Fsub: "FM_Foot fm \<subseteq> FM_Foot fm'" by (auto simp: fF)
  have cl: "cell_loc fm' a p = cell_loc fm a p" if "a < ?N" for a p
    by (simp add: cell_loc_def oA[OF that] oT[OF that] oR[OF that] cong: option.case_cong)
  have lr: "loc_root fm' l = loc_root fm l" if "var_loc st z = Some l" for z l
  proof (cases l)
    case (CL_Cell a pth)
    have "a < ?N" by (rule var_loc_cell_bound[OF fr_matches[OF fr] that[unfolded CL_Cell]])
    then show ?thesis unfolding CL_Cell by (simp add: cl)
  next
    case (CL_Global g)
    then show ?thesis by (simp add: fG)
  qed
  have lrx: "loc_root fm' (CL_Cell ?N []) = (r, ty0, p0 @ rest)" by (simp add: cell_loc_def nA)

  (* The write set is the same. *)
  have own: "fm_own fm' st' = fm_own fm st"
    using mut_lt by (auto simp: fm_own_def fSB fM sS dest: less_SucI)
  have tags: "wr_tags fm' st' = wr_tags fm st" by (simp add: wr_tags_def own fWr)
  have tgt_lt: "a < ?N" if "(a, p, q) \<in> FM_Wr fm" for a p q by (rule target_facts(2)[OF fr si that])
  have pc: "piece fm' st' ms2 t = piece fm st ms2 t"
    if t: "t \<in> wr_tags fm st" for t and ms2 :: "'w MState"
  proof (cases t)
    case (WT_Cell a)
    with t have "a < ?N" by (simp add: fm_own_def)
    then show ?thesis unfolding WT_Cell by (simp add: cell_range_def oT oR oS)
  next
    case (WT_Target a p q)
    with t have "a < ?N" using tgt_lt by simp
    then show ?thesis unfolding WT_Target piece_def by (simp add: oT oS cong: option.case_cong sum.case_cong)
  qed
  have R': "frame_R fm' st' ms' = frame_R fm st ms'" unfolding frame_R_def tags by (simp add: pc)
  have X': "frame_X fm' st' ms' = frame_X fm st ms'" unfolding frame_X_def tags by (simp add: pc)

  (* What the variables say, now and in every state that the frame clause
     allows. *)
  have vlx: "var_loc st' x = Some (CL_Cell ?N [])" by (simp add: vloc)
  have vlo: "\<And>z. z \<noteq> x \<Longrightarrow> var_loc st' z = var_loc st z" by (simp add: vloc)
  have fTg: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
               FM_Typing fm' ! a = FM_Typing fm ! a \<and> FM_Regions fm' ! a = FM_Regions fm ! a"
    using tgt_lt by (simp add: oT oR)
  have stab': "rep_at fm' (IS_TyArgs st) ms3 rep (loc_root fm' (CL_Cell ?N []))
                 \<and> (\<forall>n r1 ty2 p ty. rep = VR_Ptr n \<longrightarrow> loc_root fm' (CL_Cell ?N []) = (r1, ty2, p) \<longrightarrow>
                      type_at_path genv ty2 p = Some ty \<longrightarrow>
                      (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                         \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                         \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) ty q))"
    if "vars_le ms' ms3" and "mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)"
      and "aux_rel cg fm st ms ms3" for ms3 :: "'w MState"
    unfolding lrx using stab[OF that] by blast
  note AX = bref_aux_stable[OF fr si mx cgV ret' rty' tvs lkx lko kind nb sA vlx vlo lr fF fRet fWr fFun fTg R' X' stab' lzb]
  note AX1 = AX(1) and AX2 = AX(2) and AX3 = AX(3)

  (* The location that the new cell is a name for: its root is in an older
     const cell with bytes of its own, or in a global, and the value there,
     at the path of y, is the value of y. *)
  have base: "\<exists>vb. get_value_at_path vb p0 = Inr v0
            \<and> ((\<exists>c < ?N. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm \<and> r = FM_Regions fm ! c
                         \<and> ty0 = FM_Typing fm ! c \<and> vb = IS_Store st ! c)
               \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some ty0
                      \<and> r = FM_GRegion fm g))"
  proof (cases loc)
    case (CL_Global g)
    from lv0 have gl: "fmlookup (IS_Globals st) g = Some v0" unfolding CL_Global by (simp split: option.splits)
    from fr_globals[OF fr] gl obtain gty where gt: "fmlookup (TE_GlobalVars genv) g = Some gty"
      unfolding globals_rep_def by blast
    from lry have "r = FM_GRegion fm g" and "ty0 = gty" and "p0 = []" unfolding CL_Global by (simp_all add: gt)
    with gl gt show ?thesis by auto
  next
    case (CL_Cell c pth)
    have cN: "c < ?N" by (rule var_loc_cell_bound[OF fr_matches[OF fr] vly[unfolded CL_Cell]])
    have cm: "c \<notin> FM_Mut fm" by (rule ro[OF CL_Cell])
    from lv0 have gc: "get_value_at_path (IS_Store st ! c) pth = Inr v0" unfolding CL_Cell by simp
    show ?thesis
    proof (cases "FM_Alias fm c")
      case None
      from lry have "r = FM_Regions fm ! c" and "ty0 = FM_Typing fm ! c" and "p0 = pth"
        unfolding CL_Cell by (simp_all add: cell_loc_def None)
      with gc cN cm None show ?thesis by blast
    next
      case (Some al)
      obtain rc tyc pc where al: "al = (rc, tyc, pc)" by (cases al)
      from lry have e: "r = rc" "ty0 = tyc" "p0 = pc @ pth"
        unfolding CL_Cell by (simp_all add: cell_loc_def Some al)
      note A = fr_alias[OF fr, unfolded alias_ok_def, rule_format, OF cN Some[unfolded al]]
      from A[THEN conjunct2] obtain vb where g1: "get_value_at_path vb pc = Inr (IS_Store st ! c)"
        and g2: "(\<exists>c' < c. FM_Alias fm c' = None \<and> c' \<notin> FM_Mut fm \<and> rc = FM_Regions fm ! c'
                          \<and> tyc = FM_Typing fm ! c' \<and> vb = IS_Store st ! c')
                 \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some tyc
                        \<and> rc = FM_GRegion fm g)"
        by blast
      have "get_value_at_path vb p0 = Inr v0" unfolding e by (simp add: get_value_at_path_append g1 gc)
      moreover from g2 cN
      have "(\<exists>c' < ?N. FM_Alias fm c' = None \<and> c' \<notin> FM_Mut fm \<and> r = FM_Regions fm ! c'
                          \<and> ty0 = FM_Typing fm ! c' \<and> vb = IS_Store st ! c')
                 \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some ty0
                        \<and> r = FM_GRegion fm g)"
        unfolding e using less_trans[OF _ cN] by blast
      ultimately show ?thesis by blast
    qed
  qed

  (* 1. The relation. *)
  have fb: "FM_Foot fm' \<subseteq> {..<MM_Next (MS_Mem ms')}"
    unfolding fF using fr_foot_below[OF fr] nx by (auto simp: new_blocks_def)
  note foot = fr_foot[OF fr1] and hp = fr_heap[OF fr1] and cr1 = fr_cells[OF fr1]
  have F1: "frame_rel cg' fm' st' ms'"
    unfolding frame_rel_def
  proof (intro conjI)
    show "tyenv_well_formed (CG_TyEnv cg')" by (rule wf')
    show "same_tables (CG_TyEnv cg')" by (rule tables')
    show "TE_FunctionGhost (CG_TyEnv cg') = NotGhost" by (rule notghost')
    show "state_matches_env st' (CG_TyEnv cg') (FM_Typing fm')" unfolding fT st'_def by (rule matches')
    show "IS_Ghost st' = NotGhost" unfolding sGh by (rule fr_mode[OF fr])
    show "typesubst_complete (IS_TyArgs st')" unfolding sA by (rule fr_tyargs_complete[OF fr])
    show "\<forall>ty \<in> fmran' (IS_TyArgs st'). math_free ty" unfolding sA by (rule fr_tyargs_math_free[OF fr])
    show "IS_World st' = MS_World ms'" unfolding sW by (rule fr_world[OF fr1])
    show "mem_wf (MS_Mem ms')" by (rule fr_mem_wf[OF fr1])
    show "cells_rep fm' st' ms'"
      unfolding cells_rep_def
    proof (intro conjI allI impI)
      show "length (FM_Regions fm') = length (IS_Store st')" by (simp add: fRg sS lenR)
      show "length (FM_Typing fm') = length (IS_Store st')" by (simp add: fT sS lenT)
      show "length (FM_Bound fm') = length (IS_Store st')" by (simp add: fB sS lenB)
    next
      fix i assume i: "i < length (IS_Store st')" and al: "FM_Alias fm' i = None"
      note lt = plain_lt[OF i al]
      show "cell_rep genv enc hmap (MS_Mem ms') (FM_Typing fm' ! i) (IS_Store st' ! i) (FM_Regions fm' ! i)"
        unfolding oT[OF lt] oS[OF lt] oR[OF lt]
        by (rule cells_rep_cell[OF cr1 lt al[unfolded oA[OF lt]]])
    qed
    show "globals_rep genv enc hmap (MS_Mem ms') (IS_Globals st') (FM_GRegion fm')"
      unfolding sG fG by (rule fr_globals[OF fr1])
    show "foot_ok fm' st' ms'"
      unfolding foot_ok_def
    proof (intro conjI allI impI)
      show "FM_Foot fm' \<subseteq> {..<MM_Next (MS_Mem ms')}" by (rule fb)
    next
      fix a assume a: "a < length (IS_Store st')" and al: "FM_Alias fm' a = None"
      note lt = plain_lt[OF a al]
      show "fst (FM_Regions fm' ! a) \<in> FM_Foot fm'"
        unfolding oR[OF lt] using foot_ok_cell[OF foot lt al[unfolded oA[OF lt]]] Fsub by blast
      show "cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
            \<subseteq> FM_Foot fm'"
        unfolding oT[OF lt] oS[OF lt] oR[OF lt]
        using foot_ok_cell_reach[OF foot lt al[unfolded oA[OF lt]]] Fsub by blast
    next
      fix g vg gty
      assume "fmlookup (IS_Globals st') g = Some vg" and gt: "fmlookup (TE_GlobalVars genv) g = Some gty"
      then have gl: "fmlookup (IS_Globals st) g = Some vg" by (simp add: sG)
      show "fst (FM_GRegion fm' g) \<in> FM_Foot fm'"
        unfolding fG using foot_ok_global[OF foot gl gt] Fsub by blast
      show "cell_reach genv enc (MS_Mem ms') gty vg (FM_GRegion fm' g) \<subseteq> FM_Foot fm'"
        unfolding fG using foot_ok_global_reach[OF foot gl gt] Fsub by blast
    qed
    have "mut_owned fm' st' ms' = mut_owned fm st ms'"
      unfolding mut_owned_def
      by (simp add: fM fG fH sG oT[OF mut_lt] oR[OF mut_lt] oS[OF mut_lt] oA[OF mut_lt] oL[OF mut_lt] mut_lt)
    then show "mut_owned fm' st' ms'" using fr_owned[OF fr1] by simp
    show "vars_rel cg' fm' st' ms'" by (rule AX2)
    show "sizes_rel cg' fm' st' ms'" by (rule AX3)
    show "CG_Ret cg' = ret_kind (TE_ReturnType (CG_TyEnv cg'))" unfolding ret' rty' by (rule fr_ret[OF fr])
    show "heap_ok fm' st' ms'"
      unfolding heap_ok_def
    proof (intro conjI allI impI)
      show "FM_Heap fm' \<subseteq> {..<MM_Next (MS_Mem ms')}" unfolding fH by (rule heap_ok_below[OF hp])
    next
      fix a assume a: "a < length (IS_Store st')"
      from split[OF a] show "FM_Bound fm' ! a \<le> MM_Next (MS_Mem ms')"
      proof
        assume lt: "a < ?N"
        show ?thesis unfolding oB[OF lt] by (rule heap_ok_bound[OF hp lt])
      next
        assume "a = ?N"
        then show ?thesis by (simp add: nB)
      qed
    next
      fix a assume a: "a < length (IS_Store st')" and al: "FM_Alias fm' a = None"
      note lt = plain_lt[OF a al]
      show "cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
            \<subseteq> FM_Heap fm' \<union> {..<FM_Bound fm' ! a}"
        unfolding oT[OF lt] oS[OF lt] oR[OF lt] oB[OF lt] fH
        by (rule heap_ok_cell[OF hp lt al[unfolded oA[OF lt]]])
    next
      fix g vg gty
      assume "fmlookup (IS_Globals st') g = Some vg" and gt: "fmlookup (TE_GlobalVars genv) g = Some gty"
      then have gl: "fmlookup (IS_Globals st) g = Some vg" by (simp add: sG)
      show "fst (FM_GRegion fm' g) < FM_Base fm'" unfolding fG fBase by (rule heap_ok_global[OF hp gl gt])
      show "cell_reach genv enc (MS_Mem ms') gty vg (FM_GRegion fm' g) \<subseteq> {..<FM_Base fm'}"
        unfolding fG fBase by (rule heap_ok_global_reach[OF hp gl gt])
    qed
    show "alias_ok fm' st'"
      unfolding alias_ok_def
    proof (intro allI impI)
      fix a r1 ty2 p assume a: "a < length (IS_Store st')" and al: "FM_Alias fm' a = Some (r1, ty2, p)"
      from split[OF a]
      show "type_at_path genv ty2 p = Some (FM_Typing fm' ! a)
            \<and> (\<exists>vb. get_value_at_path vb p = Inr (IS_Store st' ! a)
                 \<and> ((\<exists>c < a. FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                             \<and> r1 = FM_Regions fm' ! c \<and> ty2 = FM_Typing fm' ! c \<and> vb = IS_Store st' ! c)
                    \<or> (\<exists>g. fmlookup (IS_Globals st') g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some ty2
                           \<and> r1 = FM_GRegion fm' g)))"
      proof
        assume lt: "a < ?N"
        note A = fr_alias[OF fr, unfolded alias_ok_def, rule_format, OF lt al[unfolded oA[OF lt]]]
        from A[THEN conjunct2] obtain vb where g1: "get_value_at_path vb p = Inr (IS_Store st ! a)"
          and g2: "(\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm \<and> r1 = FM_Regions fm ! c
                            \<and> ty2 = FM_Typing fm ! c \<and> vb = IS_Store st ! c)
                   \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some ty2
                          \<and> r1 = FM_GRegion fm g)"
          by blast
        from g2 have "(\<exists>c < a. FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                             \<and> r1 = FM_Regions fm' ! c \<and> ty2 = FM_Typing fm' ! c \<and> vb = IS_Store st' ! c)
                    \<or> (\<exists>g. fmlookup (IS_Globals st') g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some ty2
                           \<and> r1 = FM_GRegion fm' g)"
        proof
          assume "\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm \<and> r1 = FM_Regions fm ! c
                            \<and> ty2 = FM_Typing fm ! c \<and> vb = IS_Store st ! c"
          then obtain c where ca: "c < a" and c1: "FM_Alias fm c = None" "c \<notin> FM_Mut fm"
            "r1 = FM_Regions fm ! c" "ty2 = FM_Typing fm ! c" "vb = IS_Store st ! c" by blast
          have cN: "c < ?N" using ca lt by simp
          show ?thesis
            by (rule disjI1, rule exI[of _ c]) (use ca c1 in \<open>simp add: oA[OF cN] fM oR[OF cN] oT[OF cN] oS[OF cN]\<close>)
        next
          assume "\<exists>g. fmlookup (IS_Globals st) g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some ty2
                          \<and> r1 = FM_GRegion fm g"
          then show ?thesis by (simp add: sG fG)
        qed
        with A[THEN conjunct1] g1 show ?thesis unfolding oT[OF lt] oS[OF lt] by blast
      next
        assume eq: "a = ?N"
        from al have e: "r1 = r" "ty2 = ty0" "p = p0 @ rest" unfolding eq nA by simp_all
        from base obtain vb where b1: "get_value_at_path vb p0 = Inr v0"
          and b2: "(\<exists>c < ?N. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm \<and> r = FM_Regions fm ! c
                         \<and> ty0 = FM_Typing fm ! c \<and> vb = IS_Store st ! c)
               \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some ty0
                      \<and> r = FM_GRegion fm g)"
          by blast
        have g1: "get_value_at_path vb (p0 @ rest) = Inr v" by (simp add: get_value_at_path_append b1 gv)
        from b2 have "(\<exists>c < ?N. FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                             \<and> r = FM_Regions fm' ! c \<and> ty0 = FM_Typing fm' ! c \<and> vb = IS_Store st' ! c)
                    \<or> (\<exists>g. fmlookup (IS_Globals st') g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some ty0
                           \<and> r = FM_GRegion fm' g)"
        proof
          assume "\<exists>c < ?N. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm \<and> r = FM_Regions fm ! c
                         \<and> ty0 = FM_Typing fm ! c \<and> vb = IS_Store st ! c"
          then obtain c where cN: "c < ?N" and c1: "FM_Alias fm c = None" "c \<notin> FM_Mut fm"
            "r = FM_Regions fm ! c" "ty0 = FM_Typing fm ! c" "vb = IS_Store st ! c" by blast
          show ?thesis
            by (rule disjI1, rule exI[of _ c]) (use cN c1 in \<open>simp add: oA[OF cN] fM oR[OF cN] oT[OF cN] oS[OF cN]\<close>)
        next
          assume "\<exists>g. fmlookup (IS_Globals st) g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some ty0
                      \<and> r = FM_GRegion fm g"
          then show ?thesis by (simp add: sG fG)
        qed
        with tp g1 show ?thesis unfolding eq e nT nS by blast
      qed
    qed
    show "funs_rel st'" by (rule funs_rel_cong[OF fr_funs[OF fr]]) (simp add: st'_def Let_def)
    show "gvars_ok fm' ms'" by (rule gvars_ok_cong[OF fr_gvars[OF fr1] refl]) (simp add: fG)
    show "FM_Heap fm' \<subseteq> FM_Foot fm'" using fr_heap_foot[OF fr1] by (auto simp: fH fF)
  qed

  (* 2. The invariant, clause by clause. *)
  note E = si_env[OF si, unfolded env_wr_def]
  have inv_env: "env_wr fm' st'"
    unfolding env_wr_def own fWr fM
  proof (intro conjI allI impI)
    fix z a assume lk: "fmlookup (IS_Locals st') z = Some a" and nc: "z |\<notin>| IS_ConstLocals st'"
    from nc have ne: "z \<noteq> x" and n0: "z |\<notin>| IS_ConstLocals st" by (simp_all add: sC)
    from lk ne have l0: "fmlookup (IS_Locals st) z = Some a" by (simp add: sL)
    show "a \<in> fm_own fm st" by (rule E[THEN conjunct1, rule_format, OF l0 n0])
  next
    fix z a p assume lk: "fmlookup (IS_Refs st') z = Some (a, p)"
    then have l0: "fmlookup (IS_Refs st) z = Some (a, p)" by (simp add: sRf split: if_splits)
    show "a \<in> fm_own fm st \<or> (\<exists>p' q rest. (a, p', q) \<in> FM_Wr fm \<and> p = p' @ rest)"
      by (rule E[THEN conjunct2, THEN conjunct1, rule_format, OF l0])
  next
    fix z a assume lk: "fmlookup (IS_Locals st') z = Some a" and c: "z |\<in>| IS_ConstLocals st'"
    show "a \<notin> FM_Mut fm"
    proof (cases "z = x")
      case True
      with lk have "a = ?N" by (simp add: sL)
      then show ?thesis using mut_lt by blast
    next
      case False
      with lk have l0: "fmlookup (IS_Locals st) z = Some a" by (simp add: sL)
      from c False have c0: "z |\<in>| IS_ConstLocals st" by (simp add: sC)
      show ?thesis by (rule E[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF l0 c0])
    qed
  next
    fix z ap assume lk: "fmlookup (IS_Refs st') z = Some ap"
    then have ne: "z \<noteq> x" and l0: "fmlookup (IS_Refs st) z = Some ap" by (auto simp: sRf split: if_splits)
    from E[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format, OF l0] ne
    show "z |\<notin>| IS_ConstLocals st'" by (simp add: sC)
  qed
  have inv_tg: "targets_ok fm' st'"
  proof (rule bm_targets_okI)
    fix a p q assume w: "(a, p, q) \<in> FM_Wr fm'"
    then have w0: "(a, p, q) \<in> FM_Wr fm" by (simp add: fWr)
    note tf = target_facts[OF fr si w0]
    have lt: "a < ?N" by (rule tf(2))
    from tf(8) obtain ty v2 where a1: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
      and a2: "is_complete_type ty
                \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
      and a3: "get_value_at_path (IS_Store st ! a) p = Inr v2"
      by blast
    have "\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
            \<and> (is_complete_type ty
                \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                 \<and> is_complete_type elemTy))
            \<and> get_value_at_path (IS_Store st ! a) p = Inr v"
      using a1 a2 a3 by blast
    moreover have "a \<in> FM_Mut fm'" using tf(3) by (simp add: fM)
    ultimately
    show "a < FM_StoreBase fm' \<and> a \<in> FM_Mut fm' \<and> ptr_in {..<FM_Base fm'} q
          \<and> (\<exists>ty v. type_at_path genv (FM_Typing fm' ! a) p = Some ty
                \<and> (is_complete_type ty
                    \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                     \<and> is_complete_type elemTy))
                \<and> get_value_at_path (IS_Store st' ! a) p = Inr v)"
      unfolding fSB fBase oT[OF lt] oS[OF lt] using tf(1) tf(5) by blast
  next
    fix a p q p' q'
    assume w1: "(a, p, q) \<in> FM_Wr fm'" and w2: "(a, p', q') \<in> FM_Wr fm'" and ne: "(p, q) \<noteq> (p', q')"
    from w1 w2 have w1': "(a, p, q) \<in> FM_Wr fm" and w2': "(a, p', q') \<in> FM_Wr fm" by (simp_all add: fWr)
    show "\<not> lvalues_alias (a, p) (a, p')"
      by (rule si_targets[OF si, unfolded targets_ok_def, THEN conjunct2, rule_format, OF w1' w2' ne])
  qed
  have inv_pc: "pieces_ok fm' st' ms'"
    using si_pieces[OF si1] unfolding pieces_ok_def tags X' fH by (simp add: pc)
  have pr: "prot_ok fm' st' ms' ty v2 r2 = prot_ok fm st ms' ty v2 r2" for ty v2 r2
    by (simp add: prot_ok_def R' X')
  have inv_sh: "share_ok fm' st' ms'"
    unfolding share_ok_def pr
  proof (intro conjI allI impI)
    fix c assume c: "c < length (IS_Store st')" and nm: "c \<notin> FM_Mut fm'" and al: "FM_Alias fm' c = None"
    note lt = plain_lt[OF c al]
    show "prot_ok fm st ms' (FM_Typing fm' ! c) (IS_Store st' ! c) (FM_Regions fm' ! c)"
      unfolding oT[OF lt] oS[OF lt] oR[OF lt]
      by (rule si_share[OF si1, unfolded share_ok_def, THEN conjunct1, rule_format,
                 OF lt nm[unfolded fM] al[unfolded oA[OF lt]]])
  next
    fix g vg gty assume g: "fmlookup (IS_Globals st') g = Some vg" and gt: "fmlookup (TE_GlobalVars genv) g = Some gty"
    show "prot_ok fm st ms' gty vg (FM_GRegion fm' g)"
      unfolding fG
      by (rule si_share[OF si1, unfolded share_ok_def, THEN conjunct2, rule_format, OF g[unfolded sG] gt])
  qed
  have inv_ret: "ret_buf_ok cg' fm' st' ms'"
  proof (rule ret_buf_okI)
    show "\<forall>r. FM_Ret fm' = Some r \<longrightarrow> fst r < FM_Base fm' \<and> fst r \<notin> FM_Foot fm'"
      using ret_buf_ok_out[OF si_ret[OF si1]] si_base[OF si] by (auto simp: fRet fBase fF new_blocks_def)
  next
    assume "CG_Ret cg' = RK_Buf"
    then have rk: "CG_Ret cg = RK_Buf" by (simp add: ret')
    from ret_buf_okD[OF si_ret[OF si1] rk] obtain rr where
      r1: "FM_Ret fm = Some rr" and r2: "fst rr < FM_Base fm" and r3: "fst rr \<notin> FM_Heap fm"
      and r3f: "fst rr \<notin> FM_Foot fm"
      and r4: "ptr_range_ok (MS_Mem ms') (region_ptr rr) (gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))"
      by (elim exE conjE)
    have "fst rr \<notin> new_blocks ms ms'" using r2 si_base[OF si] by (simp add: new_blocks_def)
    with r3f have r3f': "fst rr \<notin> FM_Foot fm \<union> new_blocks ms ms'" by simp
    show "\<exists>r. FM_Ret fm' = Some r \<and> fst r < FM_Base fm' \<and> fst r \<notin> FM_Heap fm' \<and> fst r \<notin> FM_Foot fm'
            \<and> ptr_range_ok (MS_Mem ms') (region_ptr r) (gsz genv enc (ity st' (TE_ReturnType (CG_TyEnv cg'))))"
      unfolding fRet fBase fH fF sA rty'
      by (rule exI[of _ rr], intro conjI) (rule r1 r2 r3 r3f' r4)+
  qed
  have B1: "FM_Base fm' \<le> MM_Next (MS_Mem ms')" using si_base[OF si1] by (simp add: fBase)
  have B2: "FM_StoreBase fm' \<le> length (IS_Store st')" using si_store_base[OF si] by (simp add: fSB sS)
  have B3: "\<forall>c \<in> set (MS_Stack ms'). c < MM_Next (MS_Mem ms') \<and> c \<notin> FM_Heap fm'"
    using si_stack[OF si1] by (simp add: fH)
  have inv_keep: "keep_ok fm' st'"
    by (rule keep_ok_cong[OF si_keep[OF si] fK fWr fSB]) (use si_store_base[OF si] in \<open>simp add: sS nth_append\<close>)
  (* The pointers of the variables. *)
  have WL: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    using R' X' wr1 by simp
  have roN: "ro_loc fm' (CL_Cell ?N []) = True" using mut_lt by (auto simp: fM)
  have roy: "ro_loc fm loc = True" using ro by (cases loc) simp_all
  have inv_apart: "ptrs_apart cg' fm' st' ms'"
  proof (rule ptrs_apart_mext_step[where N = "{x}", OF fr si mx WL Fsub sA])
    fix z rep0 l
    assume ne: "z \<notin> {x}" and lk: "fmlookup (CG_Vars cg') z = Some rep0" and vl': "var_loc st' z = Some l"
    from ne lk cgV have lk0: "fmlookup (CG_Vars cg) z = Some rep0" by simp
    have vl: "var_loc st z = Some l" using vl' vlo ne by simp
    have "ro_loc fm l = ro_loc fm' l" by (cases l) (simp_all add: fM)
    then show "fmlookup (CG_Vars cg) z = Some rep0 \<and> var_loc st z = Some l
               \<and> loc_root fm l = loc_root fm' l \<and> ro_loc fm l = ro_loc fm' l"
      using lk0 vl lr[OF vl] by simp
  next
    fix z n l r1 ty2 p ty q
    assume zx: "z \<in> {x}" and lk: "fmlookup (CG_Vars cg') z = Some (VR_Ptr n)" and vl': "var_loc st' z = Some l"
      and lr': "loc_root fm' l = (r1, ty2, p)" and tp: "type_at_path genv ty2 p = Some ty"
      and vh: "var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)"
    from zx lk cgV have r0: "rep = VR_Ptr n" by simp
    from zx vl' vlx have l0: "l = CL_Cell ?N []" by simp
    from lr'[unfolded l0 lrx] have e: "ty2 = ty0" "p = p0 @ rest" by simp_all
    show "ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' l) ty q"
      unfolding l0 roN R' X' wr1 by (rule newp[OF r0 tp[unfolded e] vh])
  next
    fix z ll n l q
    assume zx: "z \<in> {x}" and lk: "fmlookup (CG_Vars cg') z = Some (VR_Lazy ll)" and bs: "ll_base ll = VR_Ptr n"
      and vl': "var_loc st' z = Some l" and vh: "var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)"
    from zx lk cgV have r0: "rep = VR_Lazy ll" by simp
    from zx vl' vlx have l0: "l = CL_Cell ?N []" by simp
    show "ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' l)
            (ity st' (ll_base_ty ll)) q"
      unfolding l0 roN R' X' sA using lazy_base_apart[OF si1 lzb[OF r0 bs] vly Fsub vh] roy by simp
  qed
  have SI: "stmt_inv cg' fm' st' ms'"
    unfolding stmt_inv_def by (intro conjI inv_env inv_tg inv_pc inv_sh AX1 inv_ret B1 B2 B3 inv_keep inv_apart)

  show "frame_rel cg' fm' (bind_const_local x v st) ms'" using F1 unfolding st'_def .
  show "stmt_inv cg' fm' (bind_const_local x v st) ms'" using SI unfolding st'_def .
  show "wr_le ms (frame_R fm' (bind_const_local x v st) ms') (frame_X fm' (bind_const_local x v st) ms')
                 (frame_R fm st ms) (frame_X fm st ms)"
    using R' X' wr1 unfolding st'_def by simp
  show "fm_kept fm fm' (length (IS_Store st))"
    unfolding fm_kept_def
    by (auto simp: fFun fBase fSB fRet fG fWr fK fF fM oT oR oA oB)
  show "FM_Heap fm' = FM_Heap fm" by (rule fH)
qed

end

end
