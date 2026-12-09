theory SimCallEnterInv
  imports SimCallGeom
begin

(* ========================================================================== *)
(* Stage 6c: the statement invariant at the entry of a callee                 *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>A by-value argument that is passed by pointer\<close>

(* Core binds a by-value argument as a copy; the generated code passes the
   address of the argument's place, and the parameter becomes a const cell of
   the callee whose region is that place. The cell has to be apart from what
   the callee can write (share_ok), which is the targets of its ref
   parameters. What the caller knows of the place is one of two things:

    - the argument resolved, as an lvalue, to a location in a mutable cell,
      and the place is a place of that location: the aliasing check of the
      call keeps it apart from every ref argument;
    - the place is protected against the caller's whole write set (prot_ok,
      the notion of the sharing clause): it is storage that the argument's
      own statements allocated, or a part of a const cell of the caller or
      of a global. The callee's write set is inside the caller's. *)
definition arg_apart :: "nat \<Rightarrow> nat set \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreType \<Rightarrow> VarOrRef
                         \<Rightarrow> CoreTerm \<Rightarrow> MVal \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "arg_apart k F fm st ms pty vor a av ty v \<longleftrightarrow>
     (vor = Var \<longrightarrow> \<not> is_scalar pty \<longrightarrow>
        (\<exists>b off. av = MV_Ptr (MP_Addr b off)
           \<and> ((\<exists>adr path. interp_lvalue d k False st a = Inr (adr, path) \<and> adr \<in> FM_Mut fm
                  \<and> lv_place F fm ms adr path (MP_Addr b off))
              \<or> prot_ok fm st ms ty v (b, off))))"


section \<open>The invariant at entry, clause by clause\<close>

(* The setting: the hypotheses of call_enter, and the frame map fmn that
   call_enter_rel gives, with what it says of the cells (parg_inv for those
   of the caller, pcells for those of the by-value parameters). *)
context
  fixes cg :: CGEnv and fm fm0 fmn :: FrameMap and st stn :: "'w InterpState" and ms1 ms0 :: "'w MState"
    and f :: string and cf :: CoreFunction and info :: FunInfo and tys :: "CoreType list"
    and args :: "CoreTerm list" and vs :: "CoreValue list" and rvals svals avals :: "MVal list"
    and rrs :: "(InterpError + nat \<times> LValuePath list) list"
    and ifargs :: "(string \<times> VarOrRef \<times> GhostOrNot) list" and subst :: TypeSubst
    and R :: "Region option" and W :: "(nat \<times> LValuePath list \<times> MPtr) set" and K :: "(nat \<times> LValuePath list) set"
    and F1 :: "nat set" and k :: nat
  assumes fr: "frame_rel cg fm st ms1" and si: "stmt_inv cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and cok: "callok st (f, tys)"
    and F1: "FM_Foot fm \<subseteq> F1" and F1b: "F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and bp: "bind_params enc (ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>) (fun_params cf info)
               (rvals @ svals @ avals) = Some ms0"
    and lr: "length rvals = length (ret_params info)" and ls: "length svals = length tys"
    and la: "length avals = length (FI_TmArgs info)"
    and sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and lvs: "length vs = length (FI_TmArgs info)" and alen: "length args = length (FI_TmArgs info)"
    and args: "\<forall>i < length (FI_TmArgs info). \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                 \<and> arg_ok F1 st ms1 (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) e
                      (apply_subst subst (fst (FI_TmArgs info ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
    and refs: "\<forall>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow>
                 (\<exists>adr path q. rrs ! i = Inr (adr, path) \<and> avals ! i = MV_Ptr q
                    \<and> adr < length (IS_Store st)
                    \<and> type_at_path genv (FM_Typing fm ! adr) path
                        = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                    \<and> lv_place F1 fm ms1 adr path q)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and apart: "\<forall>i < length (FI_TmArgs info). arg_apart k F1 fm st ms1 (fst (FI_TmArgs info ! i))
                  (fst (snd (FI_TmArgs info ! i))) (args ! i) (avals ! i)
                  (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and fm0: "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)},
                         FM_Base := MM_Next (MS_Mem ms1), FM_StoreBase := length (IS_Store st),
                         FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>"
    and W: "W = {(a, p, q). \<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref
                     \<and> rrs ! i = Inr (a, p) \<and> avals ! i = MV_Ptr q}"
    and K: "K = FM_Keep fm \<union> {(a, p). \<exists>q. (a, p, q) \<in> FM_Wr fm}"
    and frn: "frame_rel (fun_cg m f cf info) fmn stn ms0"
    and pinv: "parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    and pcs: "pcells (param_cell st ms0 (FM_Foot fm0) (MM_Next (MS_Mem ms1)) info subst vs avals)
                 (cleared st info tys) ifargs (length (FI_TmArgs info)) fmn stn"
begin

lemma ce_fields:
  shows "FM_Mut fmn = FM_Mut fm" and "FM_Wr fmn = W" and "FM_Keep fmn = K"
    and "FM_StoreBase fmn = length (IS_Store st)" and "FM_Base fmn = MM_Next (MS_Mem ms1)"
    and "FM_Ret fmn = R" and "FM_Heap fmn = FM_Heap fm"
    and "FM_Foot fmn = F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)}"
    and "FM_GRegion fmn = FM_GRegion fm" and "FM_Fun fmn = f"
  using pg_mut[OF pinv] pg_wr[OF pinv] pg_keep[OF pinv] pg_store_base[OF pinv] pg_base[OF pinv]
        pg_ret[OF pinv] pg_heap[OF pinv] pg_foot[OF pinv] pg_gregion[OF pinv] pg_fun[OF pinv]
  unfolding fm0 by simp_all

(* The caller's cells are as they were. *)
lemma ce_old:
  assumes "a < length (IS_Store st)"
  shows "IS_Store stn ! a = IS_Store st ! a" and "FM_Typing fmn ! a = FM_Typing fm ! a"
    and "FM_Regions fmn ! a = FM_Regions fm ! a" and "FM_Alias fmn a = FM_Alias fm a"
  using pg_old[OF pinv, of a] assms unfolding fm0 by simp_all

lemma ce_mut_lt: "a \<in> FM_Mut fm \<Longrightarrow> a < length (IS_Store st)"
  by (rule mut_len[OF fr_owned[OF fr]])

lemma ce_len: "length (IS_Store st) \<le> length (IS_Store stn)"
  using pg_len[OF pinv] by simp

lemma ce_next: "MM_Next (MS_Mem ms0) = MM_Next (MS_Mem ms1) + length (fun_params cf info)"
  using bp_next[OF bp] by simp

lemma ce_tyargs: "IS_TyArgs stn = callee_tyargs st info tys"
  using pg_tyargs[OF pinv] by simp

(* A target of the callee: the argument of a ref parameter, which resolved
   to a valid path of a mutable cell that the caller can write. *)
lemma ce_target:
  assumes t: "(a, p, q) \<in> W"
  shows "\<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<and> rrs ! i = Inr (a, p)
            \<and> avals ! i = MV_Ptr q
            \<and> interp_lvalue d k True st (args ! i) = Inr (a, p)
            \<and> type_at_path genv (FM_Typing fm ! a) p = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
            \<and> get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)
            \<and> lv_place F1 fm ms1 a p q"
    and "a < length (IS_Store st)" and "a \<in> FM_Mut fm" and "FM_Alias fm a = None"
    and "a \<in> fm_own fm st \<or> (\<exists>p0 q0 rest. (a, p0, q0) \<in> FM_Wr fm \<and> p = p0 @ rest)"
proof -
  from t[unfolded W] obtain i where i: "i < length (FI_TmArgs info)" and r: "fst (snd (FI_TmArgs info ! i)) = Ref"
    and rk: "rrs ! i = Inr (a, p)" and av: "avals ! i = MV_Ptr q" by blast
  have ia: "i < length args" using i alen by simp
  have lv: "interp_lvalue d k True st (args ! i) = Inr (a, p)" using rrsdef[rule_format, OF ia] rk by simp
  from refs[rule_format, OF i r] rk av
  have tp: "type_at_path genv (FM_Typing fm ! a) p = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))"
    and lp: "lv_place F1 fm ms1 a p q" by auto
  have gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)"
    by (rule lvalue_value_path[OF lv evs[rule_format, OF ia]])
  note w = lvalue_writable[OF fr si lv]
  show "\<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<and> rrs ! i = Inr (a, p)
            \<and> avals ! i = MV_Ptr q
            \<and> interp_lvalue d k True st (args ! i) = Inr (a, p)
            \<and> type_at_path genv (FM_Typing fm ! a) p = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
            \<and> get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)
            \<and> lv_place F1 fm ms1 a p q"
    using i r rk av lv tp gv lp by blast
  show "a < length (IS_Store st)" by (rule w(3))
  show "a \<in> FM_Mut fm" by (rule w(2))
  show "FM_Alias fm a = None" by (rule w(4))
  show "a \<in> fm_own fm st \<or> (\<exists>p0 q0 rest. (a, p0, q0) \<in> FM_Wr fm \<and> p = p0 @ rest)" by (rule w(1))
qed

(* The frame has no mutable cell of its own: its write set is its targets. *)
lemma ce_own: "fm_own fmn stn = {}"
  unfolding fm_own_def ce_fields using ce_mut_lt by fastforce

lemma ce_env_wr: "env_wr fmn stn"
  unfolding env_wr_def
proof (intro conjI allI impI)
  fix x a assume "fmlookup (IS_Locals stn) x = Some a" and "x |\<notin>| IS_ConstLocals stn"
  with pg_locals[OF pinv] show "a \<in> fm_own fmn stn" by blast
next
  fix x a path assume lk: "fmlookup (IS_Refs stn) x = Some (a, path)"
  from pg_refs[OF pinv lk] obtain i where i: "i < length (FI_TmArgs info)"
    and r: "fst (snd (ifargs ! i)) = Ref" and rk: "rrs ! i = Inr (a, path)" by blast
  have r': "fst (snd (FI_TmArgs info ! i)) = Ref" using ifv i r by simp
  from refs[rule_format, OF i r'] rk obtain q where "avals ! i = MV_Ptr q" by auto
  then have "(a, path, q) \<in> W" unfolding W using i r' rk by blast
  then have "\<exists>p q rest. (a, p, q) \<in> FM_Wr fmn \<and> path = p @ rest"
    unfolding ce_fields(2) by (intro exI[of _ path] exI[of _ q] exI[of _ "[]"]) simp
  then show "a \<in> fm_own fmn stn \<or> (\<exists>p q rest. (a, p, q) \<in> FM_Wr fmn \<and> path = p @ rest)" ..
next
  fix x a assume lk: "fmlookup (IS_Locals stn) x = Some a" and "x |\<in>| IS_ConstLocals stn"
  from pg_locals[OF pinv lk] have "length (IS_Store st) \<le> a" by simp
  then show "a \<notin> FM_Mut fmn" unfolding ce_fields(1) using ce_mut_lt[of a] by auto
next
  fix x ap assume "fmlookup (IS_Refs stn) x = Some ap"
  from pg_refs[OF pinv this] show "x |\<notin>| IS_ConstLocals stn" by blast
qed

(* The pointer of a target is in a block older than the call. *)
lemma ce_target_ptr:
  assumes t: "(a, p, q) \<in> W"
  shows "ptr_in F1 q"
proof -
  note T = ce_target[OF t]
  from T(1) have lp: "lv_place F1 fm ms1 a p q" by blast
  let ?r = "FM_Regions fm ! a"
  from lp have po: "place_of F1 genv enc (MS_Mem ms1) (FM_Typing fm ! a) (region_ptr ?r) p q"
    by (simp add: lv_place_plain[OF T(4)])
  show ?thesis
  proof (cases "p = []")
    case True
    with po have q: "q = region_ptr ?r" by simp
    have "fst ?r \<in> FM_Foot fm" by (rule foot_ok_cell[OF fr_foot[OF fr] T(2) T(4)])
    then show ?thesis unfolding q using F1 by (cases ?r) (auto simp: region_ptr_def)
  next
    case False
    from place_of_ptr_in[OF po False] show ?thesis by simp
  qed
qed

lemma ce_targets_ok: "targets_ok fmn stn"
  unfolding targets_ok_def ce_fields
proof (intro conjI)
  show "\<forall>(a, p, q) \<in> W. a < length (IS_Store st) \<and> a \<in> FM_Mut fm \<and> ptr_in {..<MM_Next (MS_Mem ms1)} q
          \<and> (\<exists>ty v. type_at_path genv (FM_Typing fmn ! a) p = Some ty
                \<and> (is_complete_type ty
                    \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                     \<and> is_complete_type elemTy))
                \<and> get_value_at_path (IS_Store stn ! a) p = Inr v)"
  proof (intro ballI, clarify)
    fix a p q assume t: "(a, p, q) \<in> W"
    note T = ce_target[OF t]
    from T(1) obtain i where
      tp: "type_at_path genv (FM_Typing fm ! a) p = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))"
      and gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)" by blast
    let ?ty = "ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
    have cT: "is_complete_type (FM_Typing fm ! a)" by (rule mut_complete[OF fr_owned[OF fr] T(3)])
    from type_at_path_kind[OF disjI1[OF cT] tp]
    have kind: "is_complete_type ?ty
                \<or> (\<exists>elemTy dims. ?ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
      by (auto dest: dims_fixed_no_unknown)
    have pin: "ptr_in {..<MM_Next (MS_Mem ms1)} q" by (rule ptr_in_mono[OF ce_target_ptr[OF t] F1b])
    show "a < length (IS_Store st) \<and> a \<in> FM_Mut fm \<and> ptr_in {..<MM_Next (MS_Mem ms1)} q
          \<and> (\<exists>ty v. type_at_path genv (FM_Typing fmn ! a) p = Some ty
                \<and> (is_complete_type ty
                    \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                     \<and> is_complete_type elemTy))
                \<and> get_value_at_path (IS_Store stn ! a) p = Inr v)"
      unfolding ce_old(1)[OF T(2)] ce_old(2)[OF T(2)] using T(2) T(3) pin tp kind gv by blast
  qed
  show "\<forall>a p q p' q'. (a, p, q) \<in> W \<longrightarrow> (a, p', q') \<in> W \<longrightarrow> (p, q) \<noteq> (p', q') \<longrightarrow>
          \<not> lvalues_alias (a, p) (a, p')"
  proof (intro allI impI)
    fix a p q p' q' assume t1: "(a, p, q) \<in> W" and t2: "(a, p', q') \<in> W" and ne: "(p, q) \<noteq> (p', q')"
    from ce_target(1)[OF t1] obtain i where i: "i < length (FI_TmArgs info)"
      and ri: "fst (snd (FI_TmArgs info ! i)) = Ref" and rki: "rrs ! i = Inr (a, p)" and avi: "avals ! i = MV_Ptr q"
      and lvi: "interp_lvalue d k True st (args ! i) = Inr (a, p)" by blast
    from ce_target(1)[OF t2] obtain j where j: "j < length (FI_TmArgs info)"
      and rkj: "rrs ! j = Inr (a, p')" and avj: "avals ! j = MV_Ptr q'"
      and lvj: "interp_lvalue d k True st (args ! j) = Inr (a, p')" by blast
    have ij: "i \<noteq> j" using ne rki rkj avi avj by auto
    have ia: "i < length args" and ja: "j < length args" using i j alen by simp_all
    show "\<not> lvalues_alias (a, p) (a, p')"
      by (rule nal[rule_format, OF ia ja ij disjI1[OF ri] interp_lvalue_writable_Inr[OF lvi]
                 interp_lvalue_writable_Inr[OF lvj]])
  qed
qed

lemma ce_ret_ty: "ity stn (TE_ReturnType (CG_TyEnv (fun_cg m f cf info))) = ity st (apply_subst subst (FI_ReturnType info))"
proof -
  have "TE_ReturnType (CG_TyEnv (fun_cg m f cf info)) = FI_ReturnType info"
    unfolding par_cg_full[OF len, symmetric] by (simp add: par_env_ret)
  then show ?thesis unfolding ce_tyargs subst using callee_ity[OF info tylen fun_sig_tyvars(2)[OF info]] by simp
qed

lemma ce_ret_buf: "ret_buf_ok (fun_cg m f cf info) fmn stn ms0"
proof (rule ret_buf_okI)
  show "\<forall>r. FM_Ret fmn = Some r \<longrightarrow> fst r < FM_Base fmn \<and> fst r \<notin> FM_Foot fmn"
    unfolding ce_fields using rbuf rnone by auto
  assume "CG_Ret (fun_cg m f cf info) = RK_Buf"
  then have rk: "ret_kind (FI_ReturnType info) = RK_Buf" unfolding par_cg_full[OF len, symmetric] by simp
  from rbuf[rule_format, OF rk] obtain b where Rb: "R = Some (b, 0)" and b: "b < MM_Next (MS_Mem ms1)" "b \<notin> F1"
    and pr: "ptr_range_ok (MS_Mem ms1) (MP_Addr b 0) (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
    by blast
  have bh: "b \<notin> FM_Heap fm" using b(2) fr_heap_foot[OF fr] F1 by blast
  have "fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b" using bp_old[OF bp, of b] b(1) by simp
  then have pr0: "ptr_range_ok (MS_Mem ms0) (MP_Addr b 0) (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
    using pr by (simp add: ptr_range_ok_def)
  show "\<exists>r. FM_Ret fmn = Some r \<and> fst r < FM_Base fmn \<and> fst r \<notin> FM_Heap fmn \<and> fst r \<notin> FM_Foot fmn
            \<and> ptr_range_ok (MS_Mem ms0) (region_ptr r)
                 (gsz genv enc (ity stn (TE_ReturnType (CG_TyEnv (fun_cg m f cf info)))))"
    unfolding ce_fields ce_ret_ty Rb using b bh pr0 by (simp add: region_ptr_def)
qed

lemma ce_keep: "keep_ok fmn stn"
  unfolding keep_ok_def ce_fields
proof (intro ballI, clarify)
  fix a p assume kp: "(a, p) \<in> K"
  \<comment> \<open>a kept path of the caller, or a target of the caller: in both cases an older cell, a valid path, and
      every target of the caller extends it or does not alias it\<close>
  have base: "a < FM_StoreBase fm \<and> (\<exists>v. get_value_at_path (IS_Store st ! a) p = Inr v)
              \<and> (\<forall>p1 q1. (a, p1, q1) \<in> FM_Wr fm \<longrightarrow> (\<exists>rest. p1 = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, p1))"
  proof (cases "(a, p) \<in> FM_Keep fm")
    case True
    note Kc = keep_okD[OF si_keep[OF si] True]
    show ?thesis using Kc(1) Kc(2) Kc(3) by blast
  next
    case False
    with kp[unfolded K] obtain q0 where t0: "(a, p, q0) \<in> FM_Wr fm" by blast
    note tk = si_targets[OF si, unfolded targets_ok_def]
    from tk[THEN conjunct1, rule_format, OF t0] have a: "a < FM_StoreBase fm"
      and v: "\<exists>v. get_value_at_path (IS_Store st ! a) p = Inr v" by auto
    have "(\<exists>rest. p1 = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, p1)" if t1: "(a, p1, q1) \<in> FM_Wr fm" for p1 q1
    proof (cases "(p, q0) = (p1, q1)")
      case True
      then show ?thesis by simp
    next
      case False
      from tk[THEN conjunct2, rule_format, OF t0 t1 False] show ?thesis by simp
    qed
    then show ?thesis using a v by blast
  qed
  have alt: "a < length (IS_Store st)" using base si_store_base[OF si] by simp
  have "(\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt)" if t: "(a, pt, q) \<in> W" for pt q
  proof -
    from ce_target(5)[OF t] have "\<exists>p0 q0 rest. (a, p0, q0) \<in> FM_Wr fm \<and> pt = p0 @ rest"
      using base fm_ownD(1)[of a fm st] by fastforce
    then obtain p0 q0 rest where t0: "(a, p0, q0) \<in> FM_Wr fm" and pt: "pt = p0 @ rest" by blast
    from base t0 have "(\<exists>r. p0 = p @ r) \<or> \<not> lvalues_alias (a, p) (a, p0)" by blast
    then show ?thesis
    proof
      assume "\<exists>r. p0 = p @ r"
      then show ?thesis unfolding pt by auto
    next
      assume "\<not> lvalues_alias (a, p) (a, p0)"
      then have na: "\<not> lvalues_alias (a, p0) (a, p)" by (simp add: lvalues_alias_sym)
      from lvalues_alias_extend[OF na, of rest] have "\<not> lvalues_alias (a, p) (a, pt)"
        unfolding pt by (simp add: lvalues_alias_def)
      then show ?thesis ..
    qed
  qed
  then show "a < length (IS_Store st) \<and> (\<exists>v. get_value_at_path (IS_Store stn ! a) p = Inr v)
        \<and> (\<forall>pt q. (a, pt, q) \<in> W \<longrightarrow> (\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt))"
    unfolding ce_old(1)[OF alt] using alt base by blast
qed

lemma ce_stack: "\<forall>b \<in> set (MS_Stack ms0). b < MM_Next (MS_Mem ms0) \<and> b \<notin> FM_Heap fmn"
proof -
  have heapb: "FM_Heap fm \<subseteq> {..<MM_Next (MS_Mem ms1)}" using fr_heap_foot[OF fr] fr_foot_below[OF fr] by blast
  show ?thesis unfolding ce_fields using bp_stack[OF bp] heapb ce_next by auto
qed

(* The three clauses that are the content of the entry. *)

(* The pieces are the targets: valid paths of mutable cells, no two of which
   alias. (F1: two paths of one owned cell.) *)
lemma ce_pieces: "pieces_ok fmn stn ms0"
proof (rule pieces_ok_targets[OF frn ce_own ce_targets_ok])
  fix a p q assume t: "(a, p, q) \<in> FM_Wr fmn"
  then have tw: "(a, p, q) \<in> W" unfolding ce_fields(2) .
  note T = ce_target[OF tw]
  from T(1) have lp: "lv_place F1 fm ms1 a p q" by blast
  have ag: "mem_agree F1 (MS_Mem ms1) (MS_Mem ms0)"
    unfolding mem_agree_def using bp_old[OF bp] F1b by auto
  have "lv_place (FM_Foot fmn) fm ms0 a p q"
    using lp unfolding lv_place_def ce_fields(8) by (intro place_of_mono[OF place_of_agree[OF ag]]) auto
  then have "lv_place (FM_Foot fmn) fm0 ms0 a p q"
    by (subst lv_place_fm_cong[of fm0 fm]) (simp_all add: fm0)
  then show "lv_place (FM_Foot fmn) fmn ms0 a p q"
    by (subst parg_lv_place[OF pinv]) (simp_all add: T(2))
qed

(* A const cell of the caller and a global are protected against the
   caller's write set, which contains the callee's (F2); the cell of a
   by-value parameter is a new block, or protected by arg_apart. *)
lemma ce_share: "share_ok fmn stn ms0"
  sorry

(* In every state that the callee's frame clause allows: the parameters'
   variables are in new blocks, a by-value aggregate is protected, and the
   walk to a target reads nothing inside a piece. *)
lemma ce_aux: "aux_stable (fun_cg m f cf info) fmn stn ms0"
  sorry

(* The pointers of the parameters' variables (clause 8): a by-value
   aggregate parameter holds the region of its const cell, which is
   protected (ce_share); a ref parameter of a view type holds the descriptor
   of its argument, which is apart from the pieces of the targets (new, or
   a T[*] in a cell of the caller, or the view of a pointer variable of
   the caller: the caller's own clause). *)
lemma ce_apart: "ptrs_apart (fun_cg m f cf info) fmn stn ms0"
  sorry

lemma ce_stmt_inv: "stmt_inv (fun_cg m f cf info) fmn stn ms0"
  unfolding stmt_inv_def
  using ce_env_wr ce_targets_ok ce_pieces ce_share ce_aux ce_ret_buf ce_stack ce_keep ce_len ce_next ce_apart
  by (simp add: ce_fields)

end


section \<open>Entering\<close>

(* The relation, the statement invariant and names_ok for the states that
   the body of the callee starts in. The frame map of the callee is the
   caller's with the callee's bases, the return region R, the targets W (one
   per ref parameter: the location that the argument resolved to and the
   pointer passed) and the kept paths K (the caller's, and the caller's
   targets), and one const cell per by-value parameter (parg_inv). *)
lemma call_enter:
  fixes st stn :: "'w InterpState" and ms1 ms0 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms1" and si: "stmt_inv cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and chk: "check_fun_names (fset_of_list (module_fun_names m)) f cf info \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
              = Inr (u, st1)"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and cok: "callok st (f, tys)"
    and F1: "FM_Foot fm \<subseteq> F1" and F1b: "F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and bp: "bind_params enc (ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>) (fun_params cf info)
               (rvals @ svals @ avals) = Some ms0"
    and lr: "length rvals = length (ret_params info)" and ls: "length svals = length tys"
    and la: "length avals = length (FI_TmArgs info)"
    and sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and lvs: "length vs = length (FI_TmArgs info)" and alen: "length args = length (FI_TmArgs info)"
    and args: "\<forall>i < length (FI_TmArgs info). \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                 \<and> arg_ok F1 st ms1 (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) e
                      (apply_subst subst (fst (FI_TmArgs info ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
    and refs: "\<forall>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow>
                 (\<exists>adr path q. rrs ! i = Inr (adr, path) \<and> avals ! i = MV_Ptr q
                    \<and> adr < length (IS_Store st)
                    \<and> type_at_path genv (FM_Typing fm ! adr) path
                        = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                    \<and> lv_place F1 fm ms1 adr path q)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and apart: "\<forall>i < length (FI_TmArgs info). arg_apart k F1 fm st ms1 (fst (FI_TmArgs info ! i))
                  (fst (snd (FI_TmArgs info ! i))) (args ! i) (avals ! i)
                  (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and fm0: "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)},
                         FM_Base := MM_Next (MS_Mem ms1), FM_StoreBase := length (IS_Store st),
                         FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>"
    and W: "W = {(a, p, q). \<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref
                     \<and> rrs ! i = Inr (a, p) \<and> avals ! i = MV_Ptr q}"
    and K: "K = FM_Keep fm \<union> {(a, p). \<exists>q. (a, p, q) \<in> FM_Wr fm}"
  shows "\<exists>fmn. frame_rel (fun_cg m f cf info) fmn stn ms0 \<and> stmt_inv (fun_cg m f cf info) fmn stn ms0
           \<and> names_ok ms0 st1
           \<and> parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
proof -
  from call_enter_rel[OF fr info len dist chk tylen tywk tycp tyrt cok F1 F1b bp lr ls la sv subst lvs args refs
         ifn ifl ifv lrr fold fm0]
  obtain fmn where frn: "frame_rel (fun_cg m f cf info) fmn stn ms0" and nmn: "names_ok ms0 st1"
    and pinv: "parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    and pcs: "pcells (param_cell st ms0 (FM_Foot fm0) (MM_Next (MS_Mem ms1)) info subst vs avals)
                 (cleared st info tys) ifargs (length (FI_TmArgs info)) fmn stn"
    by (elim exE conjE)
  have "stmt_inv (fun_cg m f cf info) fmn stn ms0"
    by (rule ce_stmt_inv[OF fr si info len dist tylen tywk tycp tyrt cok F1 F1b bp lr ls la sv subst rbuf rnone
          lvs alen args refs rrsdef evs nal apart ifn ifl ifv lrr fold fm0 W K frn pinv pcs])
  with frn nmn pinv show ?thesis by blast
qed

end

end
