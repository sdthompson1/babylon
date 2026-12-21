theory SimStmtBind
  imports SimStmtRel
begin

(* ========================================================================== *)
(* The simulation of statements: a var declaration                            *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

section \<open>Helpers\<close>

(* The location of a variable after a mutable local is bound: the new name is
   at the new cell; every other name is where it was. *)
lemma var_loc_bind_mutable:
  "var_loc (bind_mutable_local x v st) y
   = (if y = x then Some (CL_Cell (length (IS_Store st)) []) else var_loc st y)"
  by (auto simp: var_loc_def Let_def split: option.splits)

(* The same for the variable of a Var declaration (bind_var_local), in
   either mode. *)
lemma var_loc_bind_var:
  "var_loc (bind_var_local md x v st) y
   = (if y = x then Some (CL_Cell (length (IS_Store st)) []) else var_loc st y)"
  by (auto simp: var_loc_def Let_def split: option.splits)

context codegen_sim
begin

(* A range in a block is disjoint from every range that is in another
   block (or at the null pointer). *)
lemma bm_other_block_disjoint:
  assumes "\<forall>c off. fst rg = MP_Addr c off \<longrightarrow> c \<noteq> b"
  shows "ptr_regions_disjoint (MP_Addr b off0, len) rg" and "ptr_regions_disjoint rg (MP_Addr b off0, len)"
  using assms unfolding ptr_regions_disjoint_def by (cases "fst rg"; auto)+

(* The frame clause with one range less. A state that the frame clause
   allows, with a range in the block b among the ranges that may be written,
   becomes a state that the frame clause allows without that range when the
   block b is given back the bytes that it had. (The two states differ in
   the block b only.) *)
lemma bm_ext_frame_restore:
  fixes ms ms2 :: "'w MState"
  assumes ef: "ext_frame (insert (MP_Addr b off, len) R) X ms ms2"
    and live: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
    and lt: "b < MM_Next (MS_Mem ms)"
  shows "ext_frame R X ms (ms2 \<lparr> MS_Mem := (MS_Mem ms2) \<lparr> MM_Blocks := fmupd b data (MM_Blocks (MS_Mem ms2)) \<rparr> \<rparr>)"
proof -
  define mr where "mr = (MS_Mem ms2) \<lparr> MM_Blocks := fmupd b data (MM_Blocks (MS_Mem ms2)) \<rparr>"
  have blk: "MM_Blocks mr = fmupd b data (MM_Blocks (MS_Mem ms2))" and nxt: "MM_Next mr = MM_Next (MS_Mem ms2)"
    by (simp_all add: mr_def)
  note fk = ef_kept[OF ef, unfolded frame_kept_def]
  have fk': "frame_kept R X (MS_Mem ms) mr"
    unfolding frame_kept_def
  proof (intro conjI allI impI)
    fix c dat assume lk: "fmlookup (MM_Blocks (MS_Mem ms)) c = Some dat" and cx: "c \<notin> X"
    show "\<exists>data'. fmlookup (MM_Blocks mr) c = Some data' \<and> length data' = length dat
            \<and> (\<forall>k < length dat.
                  (\<forall>(p, n) \<in> R. \<forall>ofs. p = MP_Addr c ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                  \<longrightarrow> data' ! k = dat ! k)"
    proof (cases "c = b")
      case True
      with lk live have "dat = data" by simp
      then show ?thesis using True by (simp add: blk)
    next
      case False
      from fk[THEN conjunct1, rule_format, OF lk cx] obtain d' where
        l2: "fmlookup (MM_Blocks (MS_Mem ms2)) c = Some d'" and ln: "length d' = length dat"
        and eq: "\<forall>k < length dat.
                   (\<forall>(p, n) \<in> insert (MP_Addr b off, len) R. \<forall>ofs. p = MP_Addr c ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                   \<longrightarrow> d' ! k = dat ! k"
        by (elim exE conjE)
      have eq': "d' ! k = dat ! k"
        if k: "k < length dat"
          and h: "\<forall>(p, n) \<in> R. \<forall>ofs. p = MP_Addr c ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n)" for k
      proof -
        have "\<forall>(p, n) \<in> insert (MP_Addr b off, len) R. \<forall>ofs. p = MP_Addr c ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n)"
          using h False by auto
        with eq k show ?thesis by blast
      qed
      have "fmlookup (MM_Blocks mr) c = Some d'" using l2 False by (simp add: blk)
      with ln eq' show ?thesis by blast
    qed
  next
    fix c assume c: "c < MM_Next (MS_Mem ms)" and dead: "fmlookup (MM_Blocks (MS_Mem ms)) c = None"
    from dead live have "c \<noteq> b" by auto
    moreover from fk[THEN conjunct2, rule_format, OF c dead]
    have "fmlookup (MM_Blocks (MS_Mem ms2)) c = None" .
    ultimately show "fmlookup (MM_Blocks mr) c = None" by (simp add: blk)
  qed
  have vl: "vars_le ms (ms2 \<lparr> MS_Mem := mr \<rparr>)"
    using ef_vars[OF ef] by (simp add: vars_le_def MiniCSemantics.lookup_var_def)
  from ef_stack[OF ef] obtain new where n1: "MS_Stack ms2 = new @ MS_Stack ms" and n2: "distinct new"
    and n3: "\<forall>c \<in> set new. MM_Next (MS_Mem ms) \<le> c \<and> c < MM_Next (MS_Mem ms2)
                \<and> fmlookup (MM_Blocks (MS_Mem ms2)) c \<noteq> None"
    by (elim exE conjE)
  have stk: "\<exists>new. MS_Stack (ms2 \<lparr> MS_Mem := mr \<rparr>) = new @ MS_Stack ms \<and> distinct new
               \<and> (\<forall>c \<in> set new. MM_Next (MS_Mem ms) \<le> c \<and> c < MM_Next (MS_Mem (ms2 \<lparr> MS_Mem := mr \<rparr>))
                     \<and> fmlookup (MM_Blocks (MS_Mem (ms2 \<lparr> MS_Mem := mr \<rparr>))) c \<noteq> None)"
    by (rule exI[of _ new]) (use n1 n2 n3 in \<open>auto simp: blk nxt\<close>)
  have wf: "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf mr"
  proof
    assume "mem_wf (MS_Mem ms)"
    from ef_wf[OF ef this, unfolded mem_wf_def]
    have w2: "\<forall>c bs. fmlookup (MM_Blocks (MS_Mem ms2)) c = Some bs \<longrightarrow> c < MM_Next (MS_Mem ms2)" .
    show "mem_wf mr"
      unfolding mem_wf_def using w2 lt ef_next[OF ef] by (auto simp: blk nxt split: if_splits)
  qed
  have "ext_frame R X ms (ms2 \<lparr> MS_Mem := mr \<rparr>)"
    unfolding ext_frame_def
  proof (intro conjI)
    show "MS_Globals (ms2 \<lparr> MS_Mem := mr \<rparr>) = MS_Globals ms" using ef_globals[OF ef] by simp
    show "vars_le ms (ms2 \<lparr> MS_Mem := mr \<rparr>)" by (rule vl)
    show "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem (ms2 \<lparr> MS_Mem := mr \<rparr>))" using ef_next[OF ef] by (simp add: nxt)
    show "frame_kept R X (MS_Mem ms) (MS_Mem (ms2 \<lparr> MS_Mem := mr \<rparr>))" using fk' by simp
    show "\<exists>new. MS_Stack (ms2 \<lparr> MS_Mem := mr \<rparr>) = new @ MS_Stack ms \<and> distinct new
               \<and> (\<forall>c \<in> set new. MM_Next (MS_Mem ms) \<le> c \<and> c < MM_Next (MS_Mem (ms2 \<lparr> MS_Mem := mr \<rparr>))
                     \<and> fmlookup (MM_Blocks (MS_Mem (ms2 \<lparr> MS_Mem := mr \<rparr>))) c \<noteq> None)"
      by (rule stk)
    show "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem (ms2 \<lparr> MS_Mem := mr \<rparr>))" using wf by simp
  qed
  then show ?thesis unfolding mr_def .
qed

(* Clause by clause introduction of targets_ok, pieces_ok and aux_rel, and
   the clauses of aux_rel. *)
lemma bm_targets_okI:
  assumes "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
             a < FM_StoreBase fm \<and> a \<in> FM_Mut fm \<and> ptr_in {..<FM_Base fm} q
             \<and> (\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
                   \<and> (is_complete_type ty
                       \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                        \<and> is_complete_type elemTy))
                   \<and> get_value_at_path (IS_Store st ! a) p = Inr v)"
    and "\<And>a p q p' q'. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> (a, p', q') \<in> FM_Wr fm \<Longrightarrow> (p, q) \<noteq> (p', q') \<Longrightarrow>
             \<not> lvalues_alias (a, p) (a, p')"
  shows "targets_ok fm st"
  unfolding targets_ok_def
proof (intro conjI)
  show "\<forall>(a, p, q) \<in> FM_Wr fm.
          a < FM_StoreBase fm \<and> a \<in> FM_Mut fm \<and> ptr_in {..<FM_Base fm} q
          \<and> (\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
                \<and> (is_complete_type ty
                    \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                     \<and> is_complete_type elemTy))
                \<and> get_value_at_path (IS_Store st ! a) p = Inr v)"
    using assms(1) by blast
  show "\<forall>a p q p' q'. (a, p, q) \<in> FM_Wr fm \<longrightarrow> (a, p', q') \<in> FM_Wr fm \<longrightarrow> (p, q) \<noteq> (p', q') \<longrightarrow>
          \<not> lvalues_alias (a, p) (a, p')"
    using assms(2) by blast
qed

lemma bm_pieces_okI:
  assumes "\<And>t rg X. t \<in> wr_tags fm st \<Longrightarrow> piece fm st ms t = Some (rg, X) \<Longrightarrow>
             X \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st ms) (fst rg)"
    and "\<And>t1 t2 rg1 X1 rg2 X2. t1 \<in> wr_tags fm st \<Longrightarrow> t2 \<in> wr_tags fm st \<Longrightarrow> t1 \<noteq> t2 \<Longrightarrow>
             piece fm st ms t1 = Some (rg1, X1) \<Longrightarrow> piece fm st ms t2 = Some (rg2, X2) \<Longrightarrow>
             ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}"
  shows "pieces_ok fm st ms"
  unfolding pieces_ok_def
proof (intro conjI)
  show "\<forall>t \<in> wr_tags fm st. \<forall>rg X. piece fm st ms t = Some (rg, X) \<longrightarrow>
          X \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st ms) (fst rg)"
    using assms(1) by blast
  show "\<forall>t1 \<in> wr_tags fm st. \<forall>t2 \<in> wr_tags fm st. t1 \<noteq> t2 \<longrightarrow>
          (\<forall>rg1 X1 rg2 X2. piece fm st ms t1 = Some (rg1, X1) \<longrightarrow> piece fm st ms t2 = Some (rg2, X2) \<longrightarrow>
             ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {})"
    using assms(2) by blast
qed

lemma bm_aux_relD:
  assumes "aux_rel cg fm st ms ms'"
  shows "vars_rel cg fm st ms'" and "sizes_rel cg fm st ms'"
    and "CG_Ret cg = RK_Buf \<Longrightarrow>
           \<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    and "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
           place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and "\<And>a p q ty. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> type_at_path genv (FM_Typing fm ! a) p = Some ty \<Longrightarrow>
           \<not> is_complete_type ty \<Longrightarrow>
           mem_read (MS_Mem ms') q (gsz genv enc ty) = mem_read (MS_Mem ms) q (gsz genv enc ty)"
    and "ptrs_rel cg fm st ms ms'"
  by (rule ar_vars[OF assms] ar_sizes[OF assms] ar_ret[OF assms] ar_place[OF assms] ar_read[OF assms]
           ar_ptrs[OF assms]; assumption)+

lemmas bm_aux_relI = aux_relI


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
    and matches': "state_matches_env (bind_var_local md x v1 st) (CG_TyEnv cg') (FM_Typing fm @ [ity st ty1])"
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
  shows "frame_rel cg' fm' (bind_var_local md x v1 st) ms'"
    and "stmt_inv cg' fm' (bind_var_local md x v1 st) ms'"
    and "wr_le ms (frame_R fm' (bind_var_local md x v1 st) ms') (frame_X fm' (bind_var_local md x v1 st) ms')
                  (frame_R fm st ms) (frame_X fm st ms)"
    and "fm_kept fm fm' (length (IS_Store st))" and "FM_Heap fm' = FM_Heap fm"
proof -
  let ?N = "length (IS_Store st)"
  let ?ty = "ity st ty1"
  let ?rg = "(MP_Addr b 0, gsz genv enc ?ty)"
  define st' where "st' = bind_var_local md x v1 st"

  (* The relation and the invariant in the later MiniC state; the new block
     is in no set of blocks of the old frame map. *)
  have fr1: "frame_rel cg fm st ms'" by (rule frame_rel_mext[OF fr mx])
  have si1: "stmt_inv cg fm st ms'" by (rule stmt_inv_mext[OF fr si mx])
  note wr1 = frame_wr_mext[OF fr si mx]
  from bnew have b_ge: "MM_Next (MS_Mem ms) \<le> b" and b_lt: "b < MM_Next (MS_Mem ms')"
    unfolding new_blocks_def by simp_all
  have b_foot: "b \<notin> FM_Foot fm" using fr_foot_below[OF fr] b_ge by auto
  have base_le: "FM_Base fm \<le> b" using si_base[OF si] b_ge by simp
  have b_X: "b \<notin> frame_X fm st ms'" using frame_X_foot[OF fr1 si1] b_foot by blast
  note cr = fr_cells[OF fr]
  have lenT: "length (FM_Typing fm) = ?N" by (rule cells_rep_typing[OF cr])
  have lenR: "length (FM_Regions fm) = ?N" by (rule cells_rep_regions[OF cr])
  have lenB: "length (FM_Bound fm) = ?N" by (rule cells_rep_bound[OF cr])

  (* The fields of the new frame map and of the new Core state. *)
  have fT: "FM_Typing fm' = FM_Typing fm @ [?ty]" and fRg: "FM_Regions fm' = FM_Regions fm @ [(b, 0)]"
    and fB: "FM_Bound fm' = FM_Bound fm @ [MM_Next (MS_Mem ms')]"
    and fA: "FM_Alias fm' = (FM_Alias fm)(?N := None)"
    and fF: "FM_Foot fm' = insert b (FM_Foot fm)" and fM: "FM_Mut fm' = insert ?N (FM_Mut fm)"
    and fG: "FM_GRegion fm' = FM_GRegion fm" and fFun: "FM_Fun fm' = FM_Fun fm"
    and fH: "FM_Heap fm' = FM_Heap fm" and fBase: "FM_Base fm' = FM_Base fm"
    and fSB: "FM_StoreBase fm' = FM_StoreBase fm" and fRet: "FM_Ret fm' = FM_Ret fm"
    and fWr: "FM_Wr fm' = FM_Wr fm" and fK: "FM_Keep fm' = FM_Keep fm"
    by (simp_all add: fm' lenT)
  have sS: "IS_Store st' = IS_Store st @ [v1]" and sG: "IS_Globals st' = IS_Globals st"
    and sA: "IS_TyArgs st' = IS_TyArgs st" and sW: "IS_World st' = IS_World st"
    and sGh: "IS_Ghost st' = IS_Ghost st"
    and sL: "IS_Locals st' = fmupd x ?N (IS_Locals st)" and sRf: "IS_Refs st' = fmdrop x (IS_Refs st)"
    and sC: "IS_ConstLocals st' = fminus (IS_ConstLocals st) {|x|}"
    and sFn: "IS_Functions st' = IS_Functions st"
    by (simp_all add: st'_def Let_def)
  have vloc: "\<And>y. var_loc st' y = (if y = x then Some (CL_Cell ?N []) else var_loc st y)"
    unfolding st'_def by (rule var_loc_bind_var)
  have oT: "\<And>a. a < ?N \<Longrightarrow> FM_Typing fm' ! a = FM_Typing fm ! a" by (simp add: fT nth_append lenT)
  have oR: "\<And>a. a < ?N \<Longrightarrow> FM_Regions fm' ! a = FM_Regions fm ! a" by (simp add: fRg nth_append lenR)
  have oS: "\<And>a. a < ?N \<Longrightarrow> IS_Store st' ! a = IS_Store st ! a" by (simp add: sS nth_append)
  have oA: "\<And>a. a < ?N \<Longrightarrow> FM_Alias fm' a = FM_Alias fm a" by (simp add: fA)
  have nT: "FM_Typing fm' ! ?N = ?ty" by (simp add: fT nth_append lenT)
  have nR: "FM_Regions fm' ! ?N = (b, 0)" by (simp add: fRg nth_append lenR)
  have nS: "IS_Store st' ! ?N = v1" by (simp add: sS nth_append)
  have nA: "FM_Alias fm' ?N = None" by (simp add: fA)
  have Fsub: "FM_Foot fm \<subseteq> FM_Foot fm'" by (auto simp: fF)

  (* The bytes of the new cell: they represent v1, which reaches nothing. *)
  from va obtain bs where rd: "mem_read (MS_Mem ms') (MP_Addr b 0) (gsz genv enc ?ty) = Some bs"
    and rv: "rep_val genv enc hmap (MS_Mem ms') ?ty v1 bs"
    unfolding val_at_def by blast
  have reach0: "reach_blocks genv enc (MS_Mem ms') ?ty v1 bs = {}" by (rule re[OF rv])
  have rb: "region_bytes genv enc (MS_Mem ms') ?ty (b, 0) = Some bs"
    unfolding region_bytes_def region_ptr_def using rd by simp
  have creach: "cell_reach genv enc (MS_Mem ms') ?ty v1 (b, 0) = {}"
    unfolding cell_reach_def rb using reach0 by simp
  from mem_read_Some_block[OF rd] obtain data where live: "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data"
    by auto
  have cr_new: "cell_range fm' ?N = ?rg" by (simp add: cell_range_def nT nR region_ptr_def)
  have reach_new: "cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! ?N) (IS_Store st' ! ?N) (FM_Regions fm' ! ?N) = {}"
    by (simp add: nT nR nS creach)

  (* The representation of x denotes the new cell, in every state that has
     the variable n. *)
  have kind: "rep_kind_ok ty1 rep" using rep by auto
  have ra_gen: "rep_at fm0 tyargs ms2 rep ((b, 0), ?ty, [])"
    if vle: "vars_le ms' ms2" for fm0 tyargs and ms2 :: "'w MState"
    using rep
  proof (elim disjE conjE)
    assume r: "rep = VR_Scalar n cty" and s: "scalar_ty ty1 = Some cty"
      and l: "MiniCSemantics.lookup_var ms' n = Some (MVar_Scalar cty b)"
    have "MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar cty b)"
      by (rule vle[unfolded vars_le_def, rule_format, OF l])
    then show ?thesis unfolding r using scalar_ty_apply_subst[OF s] by simp
  next
    assume r: "rep = VR_Buf n" and l: "MiniCSemantics.lookup_var ms' n = Some (MVar_Buf b)"
    have "MiniCSemantics.lookup_var ms2 n = Some (MVar_Buf b)"
      by (rule vle[unfolded vars_le_def, rule_format, OF l])
    then show ?thesis unfolding r by simp
  qed

  (* 1. The relation. *)
  have ty_c: "is_complete_type ?ty"
    by (rule apply_subst_preserves_complete[OF cty fr_tyargs_complete[OF fr, unfolded typesubst_complete_def]])
  have retk: "CG_Ret cg' = ret_kind (TE_ReturnType (CG_TyEnv cg'))" using fr_ret[OF fr] ret' rty' by simp
  have subF: "FM_Foot fm \<subseteq> insert b (FM_Foot fm)" by blast
  have belowF: "insert b (FM_Foot fm) \<subseteq> {..<MM_Next (MS_Mem ms')}" using fr_foot_below[OF fr1] b_lt by simp
  have "val_at (insert b (FM_Foot fm)) ms' (MP_Addr b 0) ?ty v1" by (rule val_at_mono[OF va]) simp
  then have vaF: "val_at (insert b (FM_Foot fm)) ms' (region_ptr (b, 0)) ?ty v1" by (simp add: region_ptr_def)
  have raF: "rep_at (fm \<lparr> FM_Foot := insert b (FM_Foot fm) \<rparr>) (IS_TyArgs st) ms' rep ((b, 0), ?ty, [])"
    by (rule ra_gen[OF vars_le_refl])
  have bndle: "MM_Next (MS_Mem ms') \<le> MM_Next (MS_Mem ms')" by simp
  have rbnd: "cell_reach genv enc (MS_Mem ms') ?ty v1 (b, 0) \<subseteq> FM_Heap fm \<union> {..<MM_Next (MS_Mem ms')}"
    by (simp add: creach)
  have own1: "val_owned genv enc (MS_Mem ms') ?ty v1 (the (region_bytes genv enc (MS_Mem ms') ?ty (b, 0)))"
    unfolding rb using reach_empty_owned[OF reach0] by simp
  have Mc: "insert ?N (FM_Mut fm) = FM_Mut fm
            \<or> (insert ?N (FM_Mut fm) = insert ?N (FM_Mut fm) \<and> is_complete_type ?ty
                 \<and> fst (b, 0) \<notin> FM_Foot fm \<and> cell_reach genv enc (MS_Mem ms') ?ty v1 (b, 0) = {}
                 \<and> val_owned genv enc (MS_Mem ms') ?ty v1 (the (region_bytes genv enc (MS_Mem ms') ?ty (b, 0))))"
    using ty_c b_foot creach own1 by simp
  have F1: "frame_rel cg' fm' st' ms'"
    unfolding fm'
    by (rule frame_rel_push[OF fr1 cgV wf' tables' notghost' retk tvs lkx lko matches'[folded st'_def]
              sS sG sA sW sGh vloc subF belowF vaF raF kind bndle rbnd Mc sFn])

  (* 2. The pieces of the new state: those of the old one, and the new
     cell, which is a range in the block b and reaches nothing. *)
  have own: "fm_own fm' st' = insert ?N (fm_own fm st)"
    using si_store_base[OF si] by (auto simp: fm_own_def fSB fM sS)
  have tags: "wr_tags fm' st' = insert (WT_Cell ?N) (wr_tags fm st)"
    unfolding wr_tags_def own fWr by auto
  have tgt_lt: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> a < ?N" by (rule target_facts(2)[OF fr si])
  have pc_old: "piece fm' st' ms2 t = piece fm st ms2 t"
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
  have pc_new: "piece fm' st' ms' (WT_Cell ?N) = Some (?rg, {})"
    unfolding piece_cell cr_new reach_new ..
  have new_tag: "WT_Cell ?N \<in> wr_tags fm' st'" unfolding tags by blast
  have old_tag: "\<And>t. t \<in> wr_tags fm st \<Longrightarrow> t \<in> wr_tags fm' st'" unfolding tags by blast
  have split: "(t = WT_Cell ?N \<and> rg = ?rg \<and> X = {})
               \<or> (t \<noteq> WT_Cell ?N \<and> t \<in> wr_tags fm st \<and> piece fm st ms' t = Some (rg, X))"
    if t: "t \<in> wr_tags fm' st'" and p: "piece fm' st' ms' t = Some (rg, X)" for t rg X
  proof (cases "t = WT_Cell ?N")
    case True
    from p[unfolded True pc_new] True show ?thesis by simp
  next
    case False
    from t False have t0: "t \<in> wr_tags fm st" unfolding tags by blast
    from p have "piece fm st ms' t = Some (rg, X)" unfolding pc_old[OF t0] .
    with False t0 show ?thesis by blast
  qed
  have R': "frame_R fm' st' ms' = insert ?rg (frame_R fm st ms')"
  proof (intro set_eqI iffI)
    fix rg assume "rg \<in> frame_R fm' st' ms'"
    then obtain t X where t: "t \<in> wr_tags fm' st'" and p: "piece fm' st' ms' t = Some (rg, X)"
      by (rule frame_R_E)
    from split[OF t p] show "rg \<in> insert ?rg (frame_R fm st ms')"
    proof (elim disjE conjE)
      assume "rg = ?rg"
      then show ?thesis by simp
    next
      assume "t \<in> wr_tags fm st" and "piece fm st ms' t = Some (rg, X)"
      from frame_R_I[OF this] show ?thesis by simp
    qed
  next
    fix rg assume "rg \<in> insert ?rg (frame_R fm st ms')"
    then consider "rg = ?rg" | "rg \<in> frame_R fm st ms'" by blast
    then show "rg \<in> frame_R fm' st' ms'"
    proof cases
      case 1
      from frame_R_I[OF new_tag pc_new] 1 show ?thesis by simp
    next
      case 2
      then obtain t X where t: "t \<in> wr_tags fm st" and p: "piece fm st ms' t = Some (rg, X)"
        by (rule frame_R_E)
      have "piece fm' st' ms' t = Some (rg, X)" unfolding pc_old[OF t] by (rule p)
      from frame_R_I[OF old_tag[OF t] this] show ?thesis .
    qed
  qed
  have X': "frame_X fm' st' ms' = frame_X fm st ms'"
  proof (intro set_eqI iffI)
    fix c assume "c \<in> frame_X fm' st' ms'"
    then obtain t rg X where t: "t \<in> wr_tags fm' st'" and p: "piece fm' st' ms' t = Some (rg, X)"
      and c: "c \<in> X"
      by (rule frame_X_E)
    from split[OF t p] show "c \<in> frame_X fm st ms'"
    proof (elim disjE conjE)
      assume "X = {}"
      with c show ?thesis by simp
    next
      assume "t \<in> wr_tags fm st" and "piece fm st ms' t = Some (rg, X)"
      from frame_X_I[OF this] c show ?thesis by blast
    qed
  next
    fix c assume "c \<in> frame_X fm st ms'"
    then obtain t rg X where t: "t \<in> wr_tags fm st" and p: "piece fm st ms' t = Some (rg, X)"
      and c: "c \<in> X"
      by (rule frame_X_E)
    have "piece fm' st' ms' t = Some (rg, X)" unfolding pc_old[OF t] by (rule p)
    from frame_X_I[OF old_tag[OF t] this] c show "c \<in> frame_X fm' st' ms'" by blast
  qed
  (* The new range is disjoint from every old piece's range. *)
  have new_old: "ptr_regions_disjoint ?rg rg \<and> ptr_regions_disjoint rg ?rg"
    if t: "t \<in> wr_tags fm st" and p: "piece fm st ms' t = Some (rg, X)" for t rg X
  proof -
    have "\<forall>c off. fst rg = MP_Addr c off \<longrightarrow> c \<noteq> b"
      using piece_foot(2)[OF fr1 si1 t p] b_foot by blast
    from bm_other_block_disjoint[OF this] show ?thesis by blast
  qed

  (* 3. The invariant, clause by clause. *)
  have inv_env: "env_wr fm' st'"
    unfolding env_wr_def
  proof (intro conjI allI impI)
    fix y a assume lk: "fmlookup (IS_Locals st') y = Some a" and nc: "y |\<notin>| IS_ConstLocals st'"
    show "a \<in> fm_own fm' st'"
    proof (cases "y = x")
      case True
      with lk show ?thesis by (simp add: sL own)
    next
      case False
      with lk have l0: "fmlookup (IS_Locals st) y = Some a" by (simp add: sL)
      from nc False have n0: "y |\<notin>| IS_ConstLocals st" by (simp add: sC)
      from si_env[OF si, unfolded env_wr_def, THEN conjunct1, rule_format, OF l0 n0]
      show ?thesis by (simp add: own)
    qed
  next
    fix y a path assume lk: "fmlookup (IS_Refs st') y = Some (a, path)"
    then have l0: "fmlookup (IS_Refs st) y = Some (a, path)" by (simp add: sRf split: if_splits)
    from si_env[OF si, unfolded env_wr_def, THEN conjunct2, THEN conjunct1, rule_format, OF l0]
    show "a \<in> fm_own fm' st' \<or> (\<exists>p q rest. (a, p, q) \<in> FM_Wr fm' \<and> path = p @ rest)"
      unfolding own fWr by blast
  next
    fix y a assume lk: "fmlookup (IS_Locals st') y = Some a" and c: "y |\<in>| IS_ConstLocals st'"
    from c have ne: "y \<noteq> x" and c0: "y |\<in>| IS_ConstLocals st" by (auto simp: sC)
    from lk ne have l0: "fmlookup (IS_Locals st) y = Some a" by (simp add: sL)
    have "a \<notin> FM_Mut fm"
      by (rule si_env[OF si, unfolded env_wr_def, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF l0 c0])
    moreover have "a < ?N" using fr_matches[OF fr] l0 var_loc_cell_bound[OF fr_matches[OF fr], of y a "[]"]
      by (simp add: var_loc_def)
    ultimately show "a \<notin> FM_Mut fm'" by (simp add: fM)
  next
    fix y ap assume lk: "fmlookup (IS_Refs st') y = Some ap"
    then have ne: "y \<noteq> x" and l0: "fmlookup (IS_Refs st) y = Some ap" by (auto simp: sRf split: if_splits)
    from si_env[OF si, unfolded env_wr_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format, OF l0]
    show "y |\<notin>| IS_ConstLocals st'" by (simp add: sC)
  qed

  have inv_tg: "targets_ok fm' st'"
  proof (rule bm_targets_okI)
    fix a p q assume w: "(a, p, q) \<in> FM_Wr fm'"
    then have w0: "(a, p, q) \<in> FM_Wr fm" by (simp add: fWr)
    note tf = target_facts[OF fr si w0]
    have lt: "a < ?N" by (rule tf(2))
    from tf(8) obtain ty v where a1: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
      and a2: "is_complete_type ty
                \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
      and a3: "get_value_at_path (IS_Store st ! a) p = Inr v"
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
  proof -
    note P0 = si_pieces[OF si1, unfolded pieces_ok_def]
    have p1: "X \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st ms') (fst rg)"
      if "t \<in> wr_tags fm st" and "piece fm st ms' t = Some (rg, X)" for t rg X
      by (rule P0[THEN conjunct1, rule_format, OF that])
    have p2: "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}"
      if "t1 \<in> wr_tags fm st" and "t2 \<in> wr_tags fm st" and "t1 \<noteq> t2"
        and "piece fm st ms' t1 = Some (rg1, X1)" and "piece fm st ms' t2 = Some (rg2, X2)"
      for t1 t2 rg1 X1 rg2 X2
      by (rule P0[THEN conjunct2, rule_format, OF that])
    show ?thesis
    proof (rule bm_pieces_okI)
      fix t rg X assume t: "t \<in> wr_tags fm' st'" and p: "piece fm' st' ms' t = Some (rg, X)"
      from split[OF t p] show "X \<subseteq> FM_Heap fm' \<and> \<not> ptr_in (frame_X fm' st' ms') (fst rg)"
      proof (elim disjE conjE)
        assume "rg = ?rg" and "X = {}"
        then show ?thesis using b_X by (simp add: X')
      next
        assume "t \<in> wr_tags fm st" and "piece fm st ms' t = Some (rg, X)"
        from p1[OF this] show ?thesis by (simp add: X' fH)
      qed
    next
      fix t1 t2 rg1 X1 rg2 X2
      assume t1: "t1 \<in> wr_tags fm' st'" and t2: "t2 \<in> wr_tags fm' st'" and ne: "t1 \<noteq> t2"
        and q1: "piece fm' st' ms' t1 = Some (rg1, X1)" and q2: "piece fm' st' ms' t2 = Some (rg2, X2)"
      show "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}"
      proof (cases "t1 = WT_Cell ?N")
        case True
        with ne have n2: "t2 \<noteq> WT_Cell ?N" by simp
        from split[OF t1 q1] True have e1: "rg1 = ?rg" "X1 = {}" by blast+
        from split[OF t2 q2] n2 have o2: "t2 \<in> wr_tags fm st" "piece fm st ms' t2 = Some (rg2, X2)" by blast+
        show ?thesis using new_old[OF o2] unfolding e1 by simp
      next
        case False
        from split[OF t1 q1] False have o1: "t1 \<in> wr_tags fm st" "piece fm st ms' t1 = Some (rg1, X1)" by blast+
        show ?thesis
        proof (cases "t2 = WT_Cell ?N")
          case True
          from split[OF t2 q2] True have e2: "rg2 = ?rg" "X2 = {}" by blast+
          show ?thesis using new_old[OF o1] unfolding e2 by simp
        next
          case F2: False
          from split[OF t2 q2] F2 have o2: "t2 \<in> wr_tags fm st" "piece fm st ms' t2 = Some (rg2, X2)" by blast+
          show ?thesis by (rule p2[OF o1(1) o2(1) ne o1(2) o2(2)])
        qed
      qed
    qed
  qed

  (* What was apart from the old write set, and is not in the block b nor
     reaches it, is apart from the new one. *)
  have prot: "prot_ok fm' st' ms' ty v r"
    if p0: "prot_ok fm st ms' ty v r" and nb: "fst r \<noteq> b"
      and nr: "b \<notin> cell_reach genv enc (MS_Mem ms') ty v r" for ty v r
  proof -
    note Q = p0[unfolded prot_ok_def]
    note q1 = Q[THEN conjunct1] and q2 = Q[THEN conjunct2, THEN conjunct1]
      and q3 = Q[THEN conjunct2, THEN conjunct2]
    have d1: "ptr_regions_disjoint (region_ptr r, gsz genv enc ty) ?rg"
      by (rule bm_other_block_disjoint(2)) (use nb in \<open>auto simp: region_ptr_def\<close>)
    have d2: "ptr_regions_disjoint rg' ?rg" if rg': "rg' \<in> cell_ranges (MS_Mem ms') ty v r" for rg'
    proof (rule bm_other_block_disjoint(2), intro allI impI)
      fix c off assume f: "fst rg' = MP_Addr c off"
      show "c \<noteq> b"
      proof (cases "region_bytes genv enc (MS_Mem ms') ty r")
        case None
        with rg' show ?thesis by (simp add: cell_ranges_def)
      next
        case (Some bs0)
        with rg' have "rg' \<in> reach_ranges genv enc (MS_Mem ms') ty v bs0" by (simp add: cell_ranges_def)
        with f have "(MP_Addr c off, snd rg') \<in> reach_ranges genv enc (MS_Mem ms') ty v bs0"
          by (cases rg') simp
        then have "c \<in> reach_blocks genv enc (MS_Mem ms') ty v bs0"
          by (subst reach_ranges_blocks) blast
        then have "c \<in> cell_reach genv enc (MS_Mem ms') ty v r" by (simp add: cell_reach_def Some)
        with nr show ?thesis by blast
      qed
    qed
    have A: "\<forall>rg \<in> insert ?rg (frame_R fm st ms').
               (placeless ty \<or> ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg)
               \<and> (\<forall>rg' \<in> cell_ranges (MS_Mem ms') ty v r. ptr_regions_disjoint rg' rg)"
      using q1 d1 d2 by blast
    show ?thesis unfolding prot_ok_def R' X' by (rule conjI[OF A conjI[OF q2 q3]])
  qed

  have inv_sh: "share_ok fm' st' ms'"
    unfolding share_ok_def
  proof (intro conjI allI impI)
    fix c assume c: "c < length (IS_Store st')" and nm: "c \<notin> FM_Mut fm'" and al: "FM_Alias fm' c = None"
    from nm have cN: "c \<noteq> ?N" and nm0: "c \<notin> FM_Mut fm" by (simp_all add: fM)
    with c have lt: "c < ?N" by (simp add: sS)
    from al lt have al0: "FM_Alias fm c = None" by (simp add: oA)
    have p0: "prot_ok fm st ms' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
      by (rule si_share[OF si1, unfolded share_ok_def, THEN conjunct1, rule_format, OF lt nm0 al0])
    have "fst (FM_Regions fm ! c) \<in> FM_Foot fm" by (rule foot_ok_cell[OF fr_foot[OF fr1] lt al0])
    then have nb: "fst (FM_Regions fm ! c) \<noteq> b" using b_foot by blast
    have "cell_reach genv enc (MS_Mem ms') (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c) \<subseteq> FM_Foot fm"
      by (rule foot_ok_cell_reach[OF fr_foot[OF fr1] lt al0])
    then have nr: "b \<notin> cell_reach genv enc (MS_Mem ms') (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
      using b_foot by blast
    show "prot_ok fm' st' ms' (FM_Typing fm' ! c) (IS_Store st' ! c) (FM_Regions fm' ! c)"
      unfolding oT[OF lt] oS[OF lt] oR[OF lt] by (rule prot[OF p0 nb nr])
  next
    fix g v ty assume g: "fmlookup (IS_Globals st') g = Some v" and gt: "fmlookup (TE_GlobalVars genv) g = Some ty"
    from g have g0: "fmlookup (IS_Globals st) g = Some v" by (simp add: sG)
    have p0: "prot_ok fm st ms' ty v (FM_GRegion fm g)"
      by (rule si_share[OF si1, unfolded share_ok_def, THEN conjunct2, rule_format, OF g0 gt])
    have "fst (FM_GRegion fm g) \<in> FM_Foot fm" by (rule foot_ok_global[OF fr_foot[OF fr1] g0 gt])
    then have nb: "fst (FM_GRegion fm g) \<noteq> b" using b_foot by blast
    have "cell_reach genv enc (MS_Mem ms') ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
      by (rule foot_ok_global_reach[OF fr_foot[OF fr1] g0 gt])
    then have nr: "b \<notin> cell_reach genv enc (MS_Mem ms') ty v (FM_GRegion fm g)" using b_foot by blast
    show "prot_ok fm' st' ms' ty v (FM_GRegion fm' g)"
      unfolding fG by (rule prot[OF p0 nb nr])
  qed

  have rr: "ret_range cg' fm' st' = ret_range cg fm st" by (rule ret_range_cong[OF fRet rty' sA])
  have asz_eq: "asz st' = asz st" by (simp add: asz_def sA)

  have lr_old0: "loc_root fm' loc = loc_root fm loc" and ro_old0: "ro_loc fm' loc = ro_loc fm loc"
    if vl: "var_loc st y = Some loc" for y loc
  proof -
    show "loc_root fm' loc = loc_root fm loc"
    proof (cases loc)
      case (CL_Cell a path)
      have "a < ?N" by (rule var_loc_cell_bound[OF fr_matches[OF fr] vl[unfolded CL_Cell]])
      then show ?thesis unfolding CL_Cell by (simp add: cell_loc_def oA oT oR cong: option.case_cong)
    next
      case (CL_Global g)
      then show ?thesis by (simp add: fG)
    qed
    show "ro_loc fm' loc = ro_loc fm loc"
    proof (cases loc)
      case (CL_Cell a path)
      have "a < ?N" by (rule var_loc_cell_bound[OF fr_matches[OF fr] vl[unfolded CL_Cell]])
      then show ?thesis unfolding CL_Cell by (simp add: fM)
    next
      case (CL_Global g)
      then show ?thesis by simp
    qed
  qed

  have inv_aux: "aux_stable cg' fm' st' ms'"
    unfolding aux_stable_def
  proof (intro allI impI)
    fix ms2 :: "'w MState"
    assume ef: "ext_frame (frame_R fm' st' ms' \<union> ret_range cg' fm' st') (frame_X fm' st' ms') ms' ms2"
    have ef1: "ext_frame (insert ?rg (frame_R fm st ms' \<union> ret_range cg fm st)) (frame_X fm st ms') ms' ms2"
      using ef[unfolded R' X' rr] by simp
    (* The state with the block b as it was: the old frame clause allows it,
       and it differs from ms2 outside the old footprint only. *)
    define msr where "msr = ms2 \<lparr> MS_Mem := (MS_Mem ms2) \<lparr> MM_Blocks := fmupd b data (MM_Blocks (MS_Mem ms2)) \<rparr> \<rparr>"
    have efr: "ext_frame (frame_R fm st ms' \<union> ret_range cg fm st) (frame_X fm st ms') ms' msr"
      unfolding msr_def by (rule bm_ext_frame_restore[OF ef1 live b_lt])
    have ar: "aux_rel cg fm st ms' msr" by (rule aux_stableD(1)[OF si1 efr])
    have kp: "keeps (FM_Foot fm) msr ms2"
      unfolding keeps_def mem_agree_def vars_le_def msr_def
      using b_foot by (auto simp: MiniCSemantics.lookup_var_def)
    have a2: "aux_rel cg fm st ms' ms2"
      by (rule aux_rel_keeps[OF ar kp target_facts(6)[OF fr1 si1]])
    note A2 = bm_aux_relD[OF a2]
    have vl2: "vars_le ms' ms2" by (rule ef_vars[OF ef])

    have V: "vars_rel cg' fm' st' ms2"
      unfolding vars_rel_def
    proof (intro allI impI)
      fix y rep0 assume lk: "fmlookup (CG_Vars cg') y = Some rep0"
      show "(\<exists>loc. var_loc st' y = Some loc \<and> rep_at fm' (IS_TyArgs st') ms2 rep0 (loc_root fm' loc))
            \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv cg') y = Some sty \<longrightarrow> rep_kind_ok sty rep0)"
      proof (cases "y = x")
        case True
        with lk cgV have r0: "rep0 = rep" by simp
        have "cell_loc fm' ?N [] = ((b, 0), ?ty, [])" by (simp add: cell_loc_def nA nT nR)
        then have "rep_at fm' (IS_TyArgs st') ms2 rep0 (loc_root fm' (CL_Cell ?N []))"
          unfolding r0 using ra_gen[OF vl2] by simp
        moreover have "var_loc st' y = Some (CL_Cell ?N [])" using vloc True by simp
        moreover have "\<forall>sty. tyenv_lookup_var (CG_TyEnv cg') y = Some sty \<longrightarrow> rep_kind_ok sty rep0"
          using lkx kind True r0 by simp
        ultimately show ?thesis by blast
      next
        case False
        with lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some rep0" by simp
        note V0 = A2(1)[unfolded vars_rel_def, rule_format, OF lk0]
        from V0[THEN conjunct1] obtain loc where vl: "var_loc st y = Some loc"
          and ra0: "rep_at fm (IS_TyArgs st) ms2 rep0 (loc_root fm loc)"
          by (elim exE conjE)
        note k0 = V0[THEN conjunct2]
        have lr: "loc_root fm' loc = loc_root fm loc"
        proof (cases loc)
          case (CL_Cell a path)
          have "a < ?N" by (rule var_loc_cell_bound[OF fr_matches[OF fr] vl[unfolded CL_Cell]])
          then show ?thesis unfolding CL_Cell by (simp add: cell_loc_def oA oT oR cong: option.case_cong)
        next
          case (CL_Global g)
          then show ?thesis by (simp add: fG)
        qed
        from rep_at_foot_mono[OF Fsub, THEN conjunct1, rule_format, OF ra0]
        have "rep_at fm' (IS_TyArgs st) ms2 rep0 (loc_root fm loc)" .
        then have "rep_at fm' (IS_TyArgs st') ms2 rep0 (loc_root fm' loc)" by (simp add: sA lr)
        moreover have "var_loc st' y = Some loc" using vloc False vl by simp
        moreover have "\<forall>sty. tyenv_lookup_var (CG_TyEnv cg') y = Some sty \<longrightarrow> rep_kind_ok sty rep0"
          using k0 lko[OF False] by simp
        ultimately show ?thesis by blast
      qed
    qed

    have SZ: "sizes_rel cg' fm' st' ms2"
      unfolding sizes_rel_def tvs fFun asz_eq
    proof (intro allI impI)
      fix tv assume tv: "tv |\<in>| TE_TypeVars (CG_TyEnv cg)"
      note S0 = A2(2)[unfolded sizes_rel_def, rule_format, OF tv]
      show "var_holds (FM_Foot fm') ms2 (size_param tv) CTy_U64 (MV_U64 (int (asz st tv)))
            \<and> asz st tv \<le> fun_bound P m (FM_Fun fm) tv"
        using var_holds_mono[OF S0[THEN conjunct1] Fsub] S0[THEN conjunct2] by blast
    qed

    have lr_old: "loc_root fm' loc = loc_root fm loc" if vl: "var_loc st y = Some loc" for y loc
    proof (cases loc)
      case (CL_Cell a path)
      have "a < ?N" by (rule var_loc_cell_bound[OF fr_matches[OF fr] vl[unfolded CL_Cell]])
      then show ?thesis unfolding CL_Cell by (simp add: cell_loc_def oA oT oR cong: option.case_cong)
    next
      case (CL_Global g)
      then show ?thesis by (simp add: fG)
    qed
    have PR: "ptrs_rel cg' fm' st' ms' ms2"
    proof (rule ptrs_relI)
      fix y k loc r ty0 path ty
      assume lk: "fmlookup (CG_Vars cg') y = Some (VR_Ptr k)" and vl': "var_loc st' y = Some loc"
        and lr': "loc_root fm' loc = (r, ty0, path)" and tp: "type_at_path genv ty0 path = Some ty"
      have ne: "y \<noteq> x" using lk cgV rep by auto
      with lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some (VR_Ptr k)" by simp
      have vl: "var_loc st y = Some loc" using vl' vloc ne by simp
      from pr_ptr[OF A2(6) lk0 vl lr'[unfolded lr_old[OF vl]] tp] obtain q where
        v0: "var_holds (FM_Foot fm) ms' k CTy_CharPtr (MV_Ptr q)"
        and v1: "var_holds (FM_Foot fm) ms2 k CTy_CharPtr (MV_Ptr q)"
        and an: "anchored (FM_Foot fm) (MS_Mem ms') (MS_Mem ms2) ty q" by blast
      show "\<exists>q. var_holds (FM_Foot fm') ms' k CTy_CharPtr (MV_Ptr q)
                \<and> var_holds (FM_Foot fm') ms2 k CTy_CharPtr (MV_Ptr q)
                \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms2) ty q"
        using var_holds_mono[OF v0 Fsub] var_holds_mono[OF v1 Fsub] anchored_mono[OF an Fsub] by blast
    next
      fix y rep0 a loc r ty0 path
      assume lk: "fmlookup (CG_Vars cg') y = Some rep0" and ra: "rep_addr rep0 = Some a"
        and np: "\<And>k. rep0 \<noteq> VR_Ptr k" and vl': "var_loc st' y = Some loc"
        and lr': "loc_root fm' loc = (r, ty0, path)"
      show "anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms2) ty0 (region_ptr r)"
      proof (cases "y = x")
        case True
        have loc: "loc = CL_Cell ?N []" using vl' vloc True by simp
        have "cell_loc fm' ?N [] = ((b, 0), ?ty, [])" by (simp add: cell_loc_def nA nT nR)
        with lr' loc have r: "r = (b, 0)" and t0: "ty0 = ?ty" by simp_all
        have nX: "b \<notin> frame_X fm' st' ms'" unfolding X' by (rule b_X)
        have rd2: "mem_read (MS_Mem ms2) (MP_Addr b 0) (gsz genv enc ?ty) \<noteq> None"
          by (rule frame_kept_readable[OF ef_kept[OF ef] rd nX])
        have pin: "ptr_in (FM_Foot fm') (MP_Addr b 0)" by (simp add: fF)
        show ?thesis unfolding r t0 region_ptr_def fst_conv snd_conv
          by (rule anchored_completeI[OF pin ty_c rd2])
      next
        case False
        with lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some rep0" by simp
        have vl: "var_loc st y = Some loc" using vl' vloc False by simp
        show ?thesis
          by (rule anchored_mono[OF pr_buf[OF A2(6) lk0 ra np vl lr'[unfolded lr_old[OF vl]]] Fsub])
      qed
    next
      fix y ll k
      assume lk: "fmlookup (CG_Vars cg') y = Some (VR_Lazy ll)" and bs: "ll_base ll = VR_Ptr k"
      have ne: "y \<noteq> x" using lk cgV rep by auto
      with lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some (VR_Lazy ll)" by simp
      show "\<exists>q. var_holds (FM_Foot fm') ms' k CTy_CharPtr (MV_Ptr q)
                \<and> var_holds (FM_Foot fm') ms2 k CTy_CharPtr (MV_Ptr q)
                \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms2) (ity st' (ll_base_ty ll)) q"
        by (rule pr_lazy_mono[OF A2(6) lk0 bs Fsub sA])
    qed

    show "aux_rel cg' fm' st' ms' ms2"
    proof (rule bm_aux_relI[OF V SZ PR])
      assume "CG_Ret cg' = RK_Buf"
      then have "CG_Ret cg = RK_Buf" by (simp add: ret')
      from A2(3)[OF this] obtain r where r1: "FM_Ret fm = Some r"
        and r2: "var_holds (FM_Foot fm) ms2 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
        by (elim exE conjE)
      from r1 var_holds_mono[OF r2 Fsub]
      show "\<exists>r. FM_Ret fm' = Some r \<and> var_holds (FM_Foot fm') ms2 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
        unfolding fRet by blast
    next
      fix a p q assume w: "(a, p, q) \<in> FM_Wr fm'"
      then have w0: "(a, p, q) \<in> FM_Wr fm" by (simp add: fWr)
      have lt: "a < ?N" by (rule tgt_lt[OF w0])
      show "place_of (FM_Foot fm') genv enc (MS_Mem ms2) (FM_Typing fm' ! a) (region_ptr (FM_Regions fm' ! a)) p q"
        unfolding oT[OF lt] oR[OF lt] by (rule place_of_mono[OF A2(4)[OF w0] Fsub])
    next
      fix a p q ty assume w: "(a, p, q) \<in> FM_Wr fm'"
        and tp: "type_at_path genv (FM_Typing fm' ! a) p = Some ty" and nc: "\<not> is_complete_type ty"
      from w have w0: "(a, p, q) \<in> FM_Wr fm" by (simp add: fWr)
      have lt: "a < ?N" by (rule tgt_lt[OF w0])
      show "mem_read (MS_Mem ms2) q (gsz genv enc ty) = mem_read (MS_Mem ms') q (gsz genv enc ty)"
        by (rule A2(5)[OF w0 tp[unfolded oT[OF lt]] nc])
    qed
  qed

  have inv_ret: "ret_buf_ok cg' fm' st' ms'"
  proof (cases "CG_Ret cg = RK_Buf")
    case False
    then show ?thesis using ret_buf_ok_out[OF si_ret[OF si1]] base_le unfolding ret_buf_ok_def
      by (auto simp: ret' fRet fBase fF)
  next
    case True
    let ?rr = "gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg)))"
    from ret_buf_okD[OF si_ret[OF si1] True] obtain r where
      r1: "FM_Ret fm = Some r" and r2: "fst r < FM_Base fm" and r3: "fst r \<notin> FM_Heap fm"
      and r3f: "fst r \<notin> FM_Foot fm"
      and r4: "ptr_range_ok (MS_Mem ms') (region_ptr r) ?rr"
      by (elim exE conjE)
    have rb_ne: "fst r \<noteq> b" using r2 base_le by simp
    have rt_eq: "gsz genv enc (ity st' (TE_ReturnType (CG_TyEnv cg'))) = ?rr" by (simp add: sA rty')
    have r3f': "fst r \<notin> insert b (FM_Foot fm)" using r3f rb_ne by simp
    show ?thesis
    proof (rule ret_buf_okI)
      show "\<forall>r. FM_Ret fm' = Some r \<longrightarrow> fst r < FM_Base fm' \<and> fst r \<notin> FM_Foot fm'"
        using ret_buf_ok_out[OF si_ret[OF si1]] base_le by (auto simp: fRet fBase fF)
      show "\<exists>r. FM_Ret fm' = Some r \<and> fst r < FM_Base fm' \<and> fst r \<notin> FM_Heap fm' \<and> fst r \<notin> FM_Foot fm'
               \<and> ptr_range_ok (MS_Mem ms') (region_ptr r) (gsz genv enc (ity st' (TE_ReturnType (CG_TyEnv cg'))))"
        unfolding fRet fBase fH fF rt_eq
        by (rule exI[of _ r], intro conjI) (rule r1 r2 r3 r3f' r4)+
    qed
  qed

  have B1: "FM_Base fm' \<le> MM_Next (MS_Mem ms')" using si_base[OF si1] by (simp add: fBase)
  have B2: "FM_StoreBase fm' \<le> length (IS_Store st')" using si_store_base[OF si] by (simp add: fSB sS)
  have B3: "\<forall>c \<in> set (MS_Stack ms'). c < MM_Next (MS_Mem ms') \<and> c \<notin> FM_Heap fm'"
    using si_stack[OF si1] by (simp add: fH)
  have inv_keep: "keep_ok fm' st'"
    by (rule keep_ok_cong[OF si_keep[OF si] fK fWr fSB]) (use si_store_base[OF si] in \<open>simp add: sS nth_append\<close>)
  (* 4. The write set grew by a range in a new block. *)
  have WL: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    unfolding wr_le_def R' X' wr1 using b_ge by auto

  (* The pointers of the variables: the new variable has none. *)
  have inv_apart: "ptrs_apart cg' fm' st' ms'"
  proof (rule ptrs_apart_mext_step[where N = "{x}", OF fr si mx WL Fsub sA])
    fix y rep0 loc
    assume ne: "y \<notin> {x}" and lk: "fmlookup (CG_Vars cg') y = Some rep0" and vl': "var_loc st' y = Some loc"
    from ne lk cgV have lk0: "fmlookup (CG_Vars cg) y = Some rep0" by simp
    have vl: "var_loc st y = Some loc" using vl' vloc ne by simp
    show "fmlookup (CG_Vars cg) y = Some rep0 \<and> var_loc st y = Some loc
          \<and> loc_root fm loc = loc_root fm' loc \<and> ro_loc fm loc = ro_loc fm' loc"
      using lk0 vl lr_old0[OF vl] ro_old0[OF vl] by simp
  qed (use cgV rep in auto)

  have SI: "stmt_inv cg' fm' st' ms'"
    unfolding stmt_inv_def
    by (intro conjI inv_env inv_tg inv_pc inv_sh inv_aux inv_ret B1 B2 B3 inv_keep inv_apart)

  (* 5. The frame map is kept for the old cells. *)
  have FK: "fm_kept fm fm' ?N"
    unfolding fm_kept_def
    by (auto simp: fFun fBase fSB fRet fG fWr fK fF fM oT oR oA fB nth_append lenB)

  show "frame_rel cg' fm' (bind_var_local md x v1 st) ms'" using F1 unfolding st'_def .
  show "stmt_inv cg' fm' (bind_var_local md x v1 st) ms'" using SI unfolding st'_def .
  show "wr_le ms (frame_R fm' (bind_var_local md x v1 st) ms') (frame_X fm' (bind_var_local md x v1 st) ms')
                 (frame_R fm st ms) (frame_X fm st ms)"
    using WL unfolding st'_def .
  show "fm_kept fm fm' (length (IS_Store st))" by (rule FK)
  show "FM_Heap fm' = FM_Heap fm" by (rule fH)
qed

end

end
