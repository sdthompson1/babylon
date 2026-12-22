theory SimCallExtArgs
  imports SimExtChange
begin

(* ========================================================================== *)
(* Stage 6d: the arguments of a call of an extern function                    *)
(* (minic/DESIGN.md, sections 6.2 and 12)                                     *)
(* ========================================================================== *)

(* The premise of the hypothesis extern_rep at a call site (args_rep,
   ExternRep.thy): each argument is represented, a ref argument owns what it
   reaches, the pieces of the ref arguments are apart, and what is only read
   is apart from them.

   The geometry is that of the entry of a callee (SimCallEnterInv.thy): the
   call site, with the locations of the ref arguments as the targets of a
   frame that has no cell of its own. That setting, the locale call_entry,
   does not ask for a body: it needs the parameter names, the bound
   parameters and Core's binding of the arguments, which an extern function
   has too. So the premise is read off the invariant at that entry
   (ext_entry below). The entry state is used for this only: its parameter
   blocks have the numbers of the blocks that the model allocates, so it
   says nothing of the state after the call. *)

context codegen_sim
begin

(* The state that a call returns is typed with the store typing of the
   state before it (type soundness of the interpreter; the call keeps the
   length of the store). *)
lemma call_state_typed:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms" and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and refs: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)"
    and call: "interp_function_call d fuel st f tys args = Inr (st', v)"
    and len: "length (IS_Store st') = length (IS_Store st)"
  shows "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
proof -
  let ?env = "CG_TyEnv cg"
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  have ginfo: "fmlookup (TE_Functions genv) f = Some info" using info same_tablesD(4)[OF fr_tables[OF fr]] by simp
  have ng: "FI_Ghost info = NotGhost" using gf ginfo unfolding core_module_ghost_free_def by blast
  have ngp: "no_ghost_params info" by (rule fr_no_ghost_params[OF fr info])
  from cat have tylen: "length tys = length (FI_TyArgs info)" and alen: "length args = length (FI_TmArgs info)"
    and tywk: "list_all (is_well_kinded ?env) tys"
    and aty: "\<forall>i < length args. core_term_type ?env NotGhost (args ! i)
                = Some (apply_subst ?subst (fst (FI_TmArgs info ! i)))"
    unfolding call_args_typed_def by blast+
  have la: "list_all2 (\<lambda>tm (ty, _, g). core_term_type ?env (param_mode NotGhost g) tm = Some (apply_subst ?subst ty))
              args (FI_TmArgs info)"
  proof (rule list_all2_all_nthI[OF alen])
    fix i assume i: "i < length args"
    obtain pty vor g where p: "FI_TmArgs info ! i = (pty, vor, g)" by (rule prod_cases3)
    have "FI_TmArgs info ! i \<in> set (FI_TmArgs info)" using i alen by simp
    with ngp have g: "g = NotGhost" unfolding no_ghost_params_def p by (auto simp: list_all_iff)
    show "(\<lambda>tm (ty, _, g). core_term_type ?env (param_mode NotGhost g) tm = Some (apply_subst ?subst ty))
            (args ! i) (FI_TmArgs info ! i)"
      using aty[rule_format, OF i] unfolding p g by (simp add: param_mode_def)
  qed
  have "sound_function_call_result st ?env (FM_Typing fm)
          (apply_subst ?subst (FI_ReturnType info)) (interp_function_call d fuel st f tys args)"
    by (rule interp_function_call_sound[OF fr_matches[OF fr] fr_wf[OF fr] info la fr_mode[OF fr] _ refl tylen tywk refs])
       (simp add: ng)
  then obtain T' where sm: "state_matches_env st' ?env T'" and ext: "storeTyping_extends (FM_Typing fm) T'"
    unfolding call by auto
  have l1: "length T' = length (IS_Store st')" using sm unfolding state_matches_env_def store_well_typed_def by blast
  have l0: "length (FM_Typing fm) = length (IS_Store st)"
    using fr_matches[OF fr] unfolding state_matches_env_def store_well_typed_def by blast
  from ext l1 l0 len have "T' = FM_Typing fm" unfolding storeTyping_extends_def by auto
  with sm show ?thesis by simp
qed

end


context call_site
begin

section \<open>The instantiation\<close>

(* The pieces of the call (ExternRep.thy), for the list of instantiated type
   arguments that call_body passes. *)
definition xpcs :: "Piece list" where
  "xpcs = call_pieces genv enc info (map (ity st) tys) vs (MS_Mem ms1) rvals avals"

lemma xs_csub: "fmap_of_list (zip (FI_TyArgs info) (map (ity st) tys)) = callee_tyargs st info tys"
  by (simp add: callee_tyargs_def)

lemma xs_iret: "inst_ret_type info (map (ity st) tys) = ity st (apply_subst subst (FI_ReturnType info))"
  unfolding inst_ret_type_def xs_csub subst by (rule callee_ity[OF info tylen fun_sig_tyvars(2)[OF info]])

lemma xs_ipar:
  assumes i: "i < length (FI_TmArgs info)"
  shows "fst (inst_param_types info (map (ity st) tys) ! i) = ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
proof -
  have "fst (inst_param_types info (map (ity st) tys) ! i)
        = apply_subst (callee_tyargs st info tys) (fst (FI_TmArgs info ! i))"
    unfolding inst_param_types_def xs_csub using i by (simp add: split_beta)
  then show ?thesis unfolding subst using callee_ity[OF info tylen fun_sig_tyvars(1)[OF info i]] by simp
qed

lemma xs_tys_ok:
  "\<forall>ty \<in> set (map (ity st) tys). type_tyvars ty = {} \<and> is_well_kinded genv ty \<and> is_complete_type ty \<and> math_free ty
                                  \<and> gsz genv enc ty < u64_max"
proof
  fix ty assume "ty \<in> set (map (ity st) tys)"
  then obtain t where t: "t \<in> set tys" and ty: "ty = ity st t" by auto
  have wk: "is_well_kinded (CG_TyEnv cg) t" using tywk t by (simp add: list_all_iff)
  have g: "type_tyvars (ity st t) = {}" by (rule is_well_kinded_apply_IS_TyArgs_ground[OF fr_matches[OF fr] wk])
  have w0: "is_well_kinded (CG_TyEnv cg) (ity st t)" by (rule is_well_kinded_apply_IS_TyArgs[OF fr_matches[OF fr] wk])
  have w: "is_well_kinded genv (ity st t)"
    using w0 is_well_kinded_ground_cong_env[OF g same_tablesD(1)[OF fr_tables[OF fr]]] by simp
  have c: "is_complete_type (ity st t)" by (rule fr_ity_complete[OF fr]) (use tycp t in \<open>simp add: list_all_iff\<close>)
  from tyrt t have "is_runtime_type (CG_TyEnv cg) t" by (simp add: list_all_iff)
  then have "math_free t" by (rule is_runtime_type_math_free)
  then have mf: "math_free (ity st t)"
    by (rule math_free_subst) (use fr_tyargs_math_free[OF fr] in \<open>auto intro: fmran'I\<close>)
  have sz: "gsz genv enc (ity st t) < u64_max" by (rule gsz_fits) (use szt t in blast)
  show "type_tyvars ty = {} \<and> is_well_kinded genv ty \<and> is_complete_type ty \<and> math_free ty
        \<and> gsz genv enc ty < u64_max"
    unfolding ty using g w c mf sz by simp
qed

lemma xs_vals_typed:
  "list_all2 (value_has_type genv) vs (map fst (inst_param_types info (map (ity st) tys)))"
proof (rule list_all2_all_nthI)
  have lip: "length (inst_param_types info (map (ity st) tys)) = length (FI_TmArgs info)"
    by (simp add: inst_param_types_def)
  show "length vs = length (map fst (inst_param_types info (map (ity st) tys)))" using lvs lip by simp
  fix i assume "i < length vs"
  then have i: "i < length (FI_TmArgs info)" using lvs by simp
  from args[rule_format, OF i]
  have "value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))" by blast
  then show "value_has_type genv (vs ! i) (map fst (inst_param_types info (map (ity st) tys)) ! i)"
    using i lip xs_ipar[OF i] by simp
qed

end


section \<open>Pieces: a buffer in front of the pieces of the ref arguments\<close>

lemma pieces_X_Cons_empty: "snd b = {} \<Longrightarrow> pieces_X (b # ps) = pieces_X ps"
  by (simp add: pieces_X_def)

(* A piece with no block, whose range is apart from the others. *)
lemma pieces_apart_Cons:
  assumes ap: "pieces_apart ps" and e: "snd b = {}" and nin: "\<not> ptr_in (pieces_X ps) (fst (fst b))"
    and dj: "\<forall>p \<in> set ps. ptr_regions_disjoint (fst b) (fst p) \<and> ptr_regions_disjoint (fst p) (fst b)"
  shows "pieces_apart (b # ps)"
proof -
  note A1 = ap[unfolded pieces_apart_def, THEN conjunct1, rule_format]
    and A2 = ap[unfolded pieces_apart_def, THEN conjunct2, rule_format]
  show ?thesis unfolding pieces_apart_def pieces_X_Cons_empty[OF e]
  proof (rule conjI)
    show "\<forall>k < length (b # ps). \<not> ptr_in (pieces_X ps) (fst (fst ((b # ps) ! k)))"
    proof (intro allI impI)
      fix k assume "k < length (b # ps)"
      then show "\<not> ptr_in (pieces_X ps) (fst (fst ((b # ps) ! k)))" using A1 nin by (cases k) simp_all
    qed
    show "\<forall>k < length (b # ps). \<forall>l < length (b # ps). k \<noteq> l \<longrightarrow>
            ptr_regions_disjoint (fst ((b # ps) ! k)) (fst ((b # ps) ! l))
            \<and> snd ((b # ps) ! k) \<inter> snd ((b # ps) ! l) = {}"
    proof (intro allI impI)
      fix k l assume k: "k < length (b # ps)" and l: "l < length (b # ps)" and ne: "k \<noteq> l"
      show "ptr_regions_disjoint (fst ((b # ps) ! k)) (fst ((b # ps) ! l))
            \<and> snd ((b # ps) ! k) \<inter> snd ((b # ps) ! l) = {}"
      proof (cases k)
        case 0
        with ne obtain l' where l': "l = Suc l'" by (cases l) auto
        with l have "ps ! l' \<in> set ps" by simp
        with dj show ?thesis unfolding 0 l' using e by simp
      next
        case (Suc k')
        with k have kin: "ps ! k' \<in> set ps" and k'l: "k' < length ps" by simp_all
        show ?thesis
        proof (cases l)
          case 0
          with dj kin show ?thesis unfolding Suc 0 using e by simp
        next
          case l': (Suc l')
          with l ne Suc have "l' < length ps" and "k' \<noteq> l'" by simp_all
          from A2[OF k'l this] show ?thesis unfolding Suc l' by simp
        qed
      qed
    qed
  qed
qed

lemma region_apart_mono:
  "region_apart env enc R X mem ty v r \<Longrightarrow> R' \<subseteq> R \<Longrightarrow> X' \<subseteq> X \<Longrightarrow> region_apart env enc R' X' mem ty v r"
  unfolding region_apart_def by blast

lemma region_apart_Un:
  "region_apart env enc R1 X mem ty v r \<Longrightarrow> region_apart env enc R2 X mem ty v r
   \<Longrightarrow> region_apart env enc (R1 \<union> R2) X mem ty v r"
  unfolding region_apart_def by blast


section \<open>The call site as the entry of a frame without cells\<close>

locale ext_entry = call_entry +
  assumes szt: "\<forall>ty \<in> set tys. szok st ty"
    and rt: "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and svt: "\<forall>i < length svals. val_has_ty (svals ! i) CTy_U64"
    and avt: "\<forall>i < length avals. val_has_ty (avals ! i)
                 (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))))"
begin

lemma xe_rbuf:
  "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
     (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
          \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
          \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
               (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
proof
  assume "ret_kind (FI_ReturnType info) = RK_Buf"
  with rbuf obtain b where b: "rvals = [MV_Ptr (MP_Addr b 0)]" "R = Some (b, 0)" "b < MM_Next (MS_Mem ms1)" "b \<notin> F1"
    "ptr_range_ok (MS_Mem ms1) (MP_Addr b 0) (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
    by blast
  have "\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b" using rbne b(2) by auto
  with b show "\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
          \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
          \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
               (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
    by blast
qed

lemma xe_site:
  "call_site m cnames mainName prog enc P hmap d ctx tight cg fm st ms1 f info tys args vs rvals svals avals
     rrs subst R F1 T k"
  by (rule call_site.intro[OF codegen_sim_axioms call_site_axioms.intro[OF fr si info tylen tywk tycp tyrt szt F1
        F1b rt ls la svt avt sv subst xe_rbuf rnone lvs alen args refs rrsdef evs nal apart Tnew TF1 walks lrr]])

end

sublocale ext_entry \<subseteq> cs: call_site m cnames mainName prog enc P hmap d ctx tight cg fm st ms1 f info tys args vs
                              rvals svals avals rrs subst R F1 T k
  by (rule xe_site)

context ext_entry
begin

section \<open>The arguments in the two memories\<close>

(* What is in blocks of F1 is the same in the memory of the call and in the
   memory with the parameters bound. *)
lemma xe_same:
  assumes rd: "mem_read (MS_Mem ms1) (MP_Addr b off) n = Some bs" and bF: "b \<in> F1"
    and rep: "rep_val genv enc hmap (MS_Mem ms1) ty v bs"
    and reach: "reach_blocks genv enc (MS_Mem ms1) ty v bs \<subseteq> F1"
  shows "mem_read (MS_Mem ms0) (MP_Addr b off) n = Some bs"
    and "rep_val genv enc hmap (MS_Mem ms0) ty v bs"
    and "reach_blocks genv enc (MS_Mem ms0) ty v bs = reach_blocks genv enc (MS_Mem ms1) ty v bs"
proof -
  have ag: "blocks_agree (MS_Mem ms1) (MS_Mem ms0) (reach_blocks genv enc (MS_Mem ms1) ty v bs)"
    by (rule blocks_agree_subset[OF mem_agree_blocks[OF ce_agree1] reach])
  show "mem_read (MS_Mem ms0) (MP_Addr b off) n = Some bs"
    using mem_read_agree_in[OF ce_agree1, of "MP_Addr b off" n] bF rd by simp
  show "rep_val genv enc hmap (MS_Mem ms0) ty v bs" by (rule rep_val_frame[OF venc rep ag])
  show "reach_blocks genv enc (MS_Mem ms0) ty v bs = reach_blocks genv enc (MS_Mem ms1) ty v bs"
    by (rule reach_blocks_agree[OF ag])
qed

(* An argument that is passed by pointer: the place, in a block of F1. *)
lemma xe_ptr:
  assumes i: "i < length (FI_TmArgs info)"
    and pb: "param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))"
  shows "\<exists>b off bs. avals ! i = MV_Ptr (MP_Addr b off) \<and> b \<in> F1
    \<and> mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))))
         = Some bs
    \<and> rep_val genv enc hmap (MS_Mem ms1) (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i) bs
    \<and> reach_blocks genv enc (MS_Mem ms1) (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i) bs
         \<subseteq> F1"
proof -
  let ?pty = "fst (FI_TmArgs info ! i)"
  let ?ty = "ity st (apply_subst subst ?pty)"
  from args[rule_format, OF i] obtain e where
    aok: "arg_ok F1 st ms1 ?pty (fst (snd (FI_TmArgs info ! i))) e (apply_subst subst ?pty) (vs ! i)"
    and ev: "eval_expr enc ms1 e = Some (avals ! i)" by blast
  from aok pb have "place_ok F1 st ms1 e (apply_subst subst ?pty) (vs ! i)" by (simp add: arg_ok_def)
  then obtain q where eq: "eval_expr enc ms1 e = Some (MV_Ptr q)" and va: "val_at F1 ms1 q ?ty (vs ! i)"
    by (rule place_okE)
  from val_atE[OF va] obtain b off bs where q: "q = MP_Addr b off" and bF: "b \<in> F1"
    and rd: "mem_read (MS_Mem ms1) q (gsz genv enc ?ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty (vs ! i) bs"
    and reach: "reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! i) bs \<subseteq> F1"
    by blast
  have av: "avals ! i = MV_Ptr (MP_Addr b off)" using ev eq q by simp
  show ?thesis
    by (rule exI[of _ b], rule exI[of _ off], rule exI[of _ bs]) (intro conjI av bF rd[unfolded q] rep reach)
qed

(* A ref argument: the location it resolved to is a target of the entry,
   and the piece of that target is the piece of the pointer in the memory
   of the call. *)
lemma xe_ref:
  assumes i: "i < length (FI_TmArgs info)" and r: "fst (snd (FI_TmArgs info ! i)) = Ref"
  shows "\<exists>a p b off bs. rrs ! i = Inr (a, p) \<and> avals ! i = MV_Ptr (MP_Addr b off)
    \<and> (a, p, MP_Addr b off) \<in> W \<and> interp_lvalue d k True st (args ! i) = Inr (a, p)
    \<and> a \<in> FM_Mut fm \<and> a < length (IS_Store st) \<and> FM_Alias fm a = None
    \<and> type_at_path genv (FM_Typing fm ! a) p = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
    \<and> get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)
    \<and> lv_place F1 fm ms1 a p (MP_Addr b off) \<and> b \<in> F1
    \<and> mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))))
         = Some bs
    \<and> rep_val genv enc hmap (MS_Mem ms1) (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i) bs
    \<and> piece fmn stn ms0 (WT_Target a p (MP_Addr b off))
         = Some (wr_range (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (MP_Addr b off) bs,
                 wr_reach (MS_Mem ms1) (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i) bs)
    \<and> reach_blocks genv enc (MS_Mem ms1) (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i) bs
         \<subseteq> F1"
proof -
  let ?ty = "ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
  have pb: "param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))"
    unfolding r by (simp add: param_by_ptr_def)
  from xe_ptr[OF i pb] obtain b off bs where av: "avals ! i = MV_Ptr (MP_Addr b off)" and bF: "b \<in> F1"
    and rd: "mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty (vs ! i) bs"
    and reach: "reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! i) bs \<subseteq> F1" by (elim exE conjE)
  from refs[rule_format, OF i r] av obtain a p where rk: "rrs ! i = Inr (a, p)"
    and alt: "a < length (IS_Store st)"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ?ty"
    and lp: "lv_place F1 fm ms1 a p (MP_Addr b off)" by auto
  have ia: "i < length args" using i alen by simp
  have lv: "interp_lvalue d k True st (args ! i) = Inr (a, p)" using rrsdef[rule_format, OF ia] rk by simp
  have gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)"
    by (rule lvalue_value_path[OF lv evs[rule_format, OF ia]])
  note w = lvalue_writable[OF fr si lv]
  have tw: "(a, p, MP_Addr b off) \<in> W" unfolding W using i r rk av by blast
  note S = xe_same[OF rd bF rep reach]
  have wr: "wr_reach (MS_Mem ms0) ?ty (vs ! i) bs = wr_reach (MS_Mem ms1) ?ty (vs ! i) bs"
    unfolding wr_reach_def S(3) ..
  have "piece fmn stn ms0 (WT_Target a p (MP_Addr b off))
        = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms0) ?ty (vs ! i) bs)"
    unfolding piece_def by (simp add: ce_old(1,2)[OF alt] tp gv S(1))
  then have pc: "piece fmn stn ms0 (WT_Target a p (MP_Addr b off))
        = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms1) ?ty (vs ! i) bs)"
    unfolding wr .
  show ?thesis
    by (rule exI[of _ a], rule exI[of _ p], rule exI[of _ b], rule exI[of _ off], rule exI[of _ bs])
       (intro conjI rk av tw lv w(2) alt w(4) tp gv lp bF rd rep pc reach)
qed

(* Two ref arguments have two targets. *)
lemma xe_ref_ne:
  assumes i: "i < length (FI_TmArgs info)" and ri: "fst (snd (FI_TmArgs info ! i)) = Ref"
    and j: "j < length (FI_TmArgs info)" and ij: "i \<noteq> j"
    and rki: "rrs ! i = Inr (a, p)" and rkj: "rrs ! j = Inr (a2, p2)"
  shows "\<not> lvalues_alias (a, p) (a2, p2)"
proof -
  have ia: "i < length args" and ja: "j < length args" using i j alen by simp_all
  have lvi: "interp_lvalue d k True st (args ! i) = Inr (a, p)" using rrsdef[rule_format, OF ia] rki by simp
  have lvj: "interp_lvalue d k True st (args ! j) = Inr (a2, p2)" using rrsdef[rule_format, OF ja] rkj by simp
  show ?thesis
    by (rule nal[rule_format, OF ia ja ij disjI1[OF ri] interp_lvalue_writable_Inr[OF lvi]
                   interp_lvalue_writable_Inr[OF lvj]])
qed


section \<open>The pieces of the call\<close>

abbreviation xpiece :: "nat \<Rightarrow> Piece" where
  "xpiece n \<equiv> ptr_piece genv enc (MS_Mem ms1) (ref_ty info (map (ity st) tys) n) (ref_val info vs n)
                 (ref_ptr info avals n)"

lemma xe_pcs:
  "cs.xpcs = map (\<lambda>a. ((arg_ptr a, gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))), {})) rvals
             @ map xpiece [0..<length (ref_params info)]"
  unfolding cs.xpcs_def call_pieces_def cs.xs_iret ..

(* The piece of the n-th ref parameter is the piece of a target of the
   entry. *)
lemma xe_piece:
  assumes n: "n < length (ref_params info)"
  obtains a p q where "(a, p, q) \<in> W" and "rrs ! (ref_params info ! n) = Inr (a, p)"
    and "piece fmn stn ms0 (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))"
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
    by (elim exE conjE)
  have ty: "ref_ty info (map (ity st) tys) n = ?ty" unfolding ref_ty_def by (rule cs.xs_ipar[OF rn(1)])
  have xp: "xpiece n = (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    unfolding ptr_piece_def ty ref_val_def ref_ptr_def av by (simp add: rd)
  show thesis by (rule that[OF tw rk]) (simp add: pc xp)
qed

lemma xe_piece_tag:
  assumes "(a, p, q) \<in> W"
  shows "WT_Target a p q \<in> wr_tags fmn stn"
  using assms by (simp add: ce_fields(2))

(* The blocks of the call are blocks of the entry's write set, and a range
   of the call is one of its ranges or the return buffer. *)
lemma xe_X: "pieces_X cs.xpcs \<subseteq> frame_X fmn stn ms0"
proof
  fix x assume "x \<in> pieces_X cs.xpcs"
  then obtain n where n: "n < length (ref_params info)" and x: "x \<in> snd (xpiece n)"
    unfolding xe_pcs pieces_X_def by auto
  from xe_piece[OF n] obtain a p q where tw: "(a, p, q) \<in> W"
    and pc: "piece fmn stn ms0 (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))" by blast
  from frame_X_I[OF xe_piece_tag[OF tw] pc] x show "x \<in> frame_X fmn stn ms0" by blast
qed

lemma xe_R:
  assumes "rg \<in> pieces_R cs.xpcs"
  shows "rg \<in> frame_R fmn stn ms0
         \<or> (\<exists>b. R = Some (b, 0) \<and> b \<notin> F1
                \<and> rg = (MP_Addr b 0, gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
proof -
  from assms[unfolded xe_pcs pieces_R_def] consider
     (buf) a where "a \<in> set rvals"
        "rg = (arg_ptr a, gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
   | (ref) n where "n < length (ref_params info)" "rg = fst (xpiece n)"
    by auto
  then show ?thesis
  proof cases
    case (buf a)
    have rk: "ret_kind (FI_ReturnType info) = RK_Buf"
    proof (rule ccontr)
      assume "ret_kind (FI_ReturnType info) \<noteq> RK_Buf"
      from ret_params_other[OF this] lr buf(1) show False by simp
    qed
    from rbuf rk obtain b where "rvals = [MV_Ptr (MP_Addr b 0)]" "R = Some (b, 0)" "b \<notin> F1" by blast
    with buf show ?thesis by simp
  next
    case (ref n)
    from xe_piece[OF ref(1)] obtain a p q where tw: "(a, p, q) \<in> W"
      and pc: "piece fmn stn ms0 (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))" by blast
    from frame_R_I[OF xe_piece_tag[OF tw] pc] ref(2) show ?thesis by blast
  qed
qed

(* The return buffer is apart from everything of the entry's write set. *)
lemma xe_buf_out:
  assumes Rb: "R = Some (b, 0)" and nb: "b \<notin> F1"
  shows "b \<notin> frame_X fmn stn ms0" and "\<And>off n. (MP_Addr b off, n) \<notin> frame_R fmn stn ms0"
proof -
  show "b \<notin> frame_X fmn stn ms0" using ce_X_old F1 nb by blast
  fix off n show "(MP_Addr b off, n) \<notin> frame_R fmn stn ms0" using ce_R_old[of b off n] F1 nb by blast
qed

lemma xe_ref_pieces_apart: "pieces_apart (map xpiece [0..<length (ref_params info)])"
proof -
  let ?n = "length (ref_params info)"
  let ?ps = "map xpiece [0..<?n]"
  note PO = ce_pieces[unfolded pieces_ok_def]
  have Xs: "pieces_X ?ps \<subseteq> frame_X fmn stn ms0"
  proof -
    have "pieces_X ?ps \<subseteq> pieces_X cs.xpcs" unfolding xe_pcs pieces_X_def by auto
    with xe_X show ?thesis by blast
  qed
  show ?thesis unfolding pieces_apart_def
  proof (rule conjI)
    show "\<forall>n < length ?ps. \<not> ptr_in (pieces_X ?ps) (fst (fst (?ps ! n)))"
    proof (intro allI impI)
      fix n assume "n < length ?ps"
      then have n: "n < ?n" by simp
      from xe_piece[OF n] obtain a p q where tw: "(a, p, q) \<in> W"
        and pc: "piece fmn stn ms0 (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))" by blast
      from PO[THEN conjunct1, rule_format, OF xe_piece_tag[OF tw] pc]
      have "\<not> ptr_in (frame_X fmn stn ms0) (fst (fst (xpiece n)))" by blast
      then have "\<not> ptr_in (pieces_X ?ps) (fst (fst (xpiece n)))" using ptr_in_mono[OF _ Xs] by blast
      then show "\<not> ptr_in (pieces_X ?ps) (fst (fst (?ps ! n)))" using n by simp
    qed
    show "\<forall>n < length ?ps. \<forall>l < length ?ps. n \<noteq> l \<longrightarrow>
            ptr_regions_disjoint (fst (?ps ! n)) (fst (?ps ! l)) \<and> snd (?ps ! n) \<inter> snd (?ps ! l) = {}"
    proof (intro allI impI)
      fix n l assume "n < length ?ps" and "l < length ?ps" and ne: "n \<noteq> l"
      then have n: "n < ?n" and l: "l < ?n" by simp_all
      from xe_piece[OF n] obtain a p q where tw: "(a, p, q) \<in> W" and rk: "rrs ! (ref_params info ! n) = Inr (a, p)"
        and pc: "piece fmn stn ms0 (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))" by blast
      from xe_piece[OF l] obtain a2 p2 q2 where tw2: "(a2, p2, q2) \<in> W"
        and rk2: "rrs ! (ref_params info ! l) = Inr (a2, p2)"
        and pc2: "piece fmn stn ms0 (WT_Target a2 p2 q2) = Some (fst (xpiece l), snd (xpiece l))" by blast
      have ij: "ref_params info ! n \<noteq> ref_params info ! l"
        using ne n l ref_params_distinct[of info] by (simp add: nth_eq_iff_index_eq)
      note rn = ref_params_nth[OF n] and rl = ref_params_nth[OF l]
      have na: "\<not> lvalues_alias (a, p) (a2, p2)" by (rule xe_ref_ne[OF rn rl(1) ij rk rk2])
      have tne: "WT_Target a p q \<noteq> WT_Target a2 p2 q2"
      proof
        assume "WT_Target a p q = WT_Target a2 p2 q2"
        then have "a2 = a" "p2 = p" by simp_all
        with na show False by (simp add: lvalues_alias_def path_prefix_def)
      qed
      from PO[THEN conjunct2, rule_format, OF xe_piece_tag[OF tw] xe_piece_tag[OF tw2] tne pc pc2]
      show "ptr_regions_disjoint (fst (?ps ! n)) (fst (?ps ! l)) \<and> snd (?ps ! n) \<inter> snd (?ps ! l) = {}"
        using n l by simp
    qed
  qed
qed

lemma xe_pieces_apart: "pieces_apart cs.xpcs"
proof (cases "ret_kind (FI_ReturnType info) = RK_Buf")
  case False
  from ret_params_other[OF False] lr have "rvals = []" by simp
  then show ?thesis unfolding xe_pcs using xe_ref_pieces_apart by simp
next
  case True
  let ?ps = "map xpiece [0..<length (ref_params info)]"
  let ?g = "gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))"
  from rbuf True obtain b where rv: "rvals = [MV_Ptr (MP_Addr b 0)]" and Rb: "R = Some (b, 0)" and nb: "b \<notin> F1"
    by blast
  note out = xe_buf_out[OF Rb nb]
  have Xs: "pieces_X ?ps \<subseteq> frame_X fmn stn ms0"
  proof -
    have "pieces_X ?ps \<subseteq> pieces_X cs.xpcs" unfolding xe_pcs pieces_X_def by auto
    with xe_X show ?thesis by blast
  qed
  have dj: "\<forall>pc \<in> set ?ps. ptr_regions_disjoint (MP_Addr b 0, ?g) (fst pc)
                         \<and> ptr_regions_disjoint (fst pc) (MP_Addr b 0, ?g)"
  proof
    fix pc assume "pc \<in> set ?ps"
    then obtain n where n: "n < length (ref_params info)" and pce: "pc = xpiece n" by auto
    have "fst pc \<in> pieces_R cs.xpcs" unfolding xe_pcs pieces_R_def pce using n by simp
    from xe_R[OF this] have "fst pc \<in> frame_R fmn stn ms0 \<or> fst (fst pc) = MP_Addr b 0" using Rb by auto
    moreover have "fst (fst pc) \<noteq> MP_Addr b 0"
    proof
      assume e: "fst (fst pc) = MP_Addr b 0"
      from xe_piece[OF n] obtain a p q where tw: "(a, p, q) \<in> W"
        and pcc: "piece fmn stn ms0 (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))" by blast
      from frame_R_I[OF xe_piece_tag[OF tw] pcc] have "fst pc \<in> frame_R fmn stn ms0" unfolding pce .
      then have "(MP_Addr b 0, snd (fst pc)) \<in> frame_R fmn stn ms0" using e by (metis prod.collapse)
      with out(2) show False by blast
    qed
    ultimately have inR: "fst pc \<in> frame_R fmn stn ms0" by blast
    have nbk: "\<And>off. fst (fst pc) \<noteq> MP_Addr b off"
    proof
      fix off assume e: "fst (fst pc) = MP_Addr b off"
      from inR have "(MP_Addr b off, snd (fst pc)) \<in> frame_R fmn stn ms0" using e by (metis prod.collapse)
      with out(2) show False by blast
    qed
    show "ptr_regions_disjoint (MP_Addr b 0, ?g) (fst pc) \<and> ptr_regions_disjoint (fst pc) (MP_Addr b 0, ?g)"
      using nbk by (cases "fst (fst pc)") (auto simp: ptr_regions_disjoint_def)
  qed
  have "pieces_apart (((MP_Addr b 0, ?g), {}) # ?ps)"
    by (rule pieces_apart_Cons[OF xe_ref_pieces_apart]) (use out(1) Xs dj in auto)
  then show ?thesis unfolding xe_pcs by (simp add: rv)
qed


section \<open>What is only read\<close>

(* A by-value argument that is passed by pointer is protected in the entry
   (as the cell of the parameter is: ce_share_new). *)
lemma xe_prot:
  assumes i: "i < length (FI_TmArgs info)" and vr: "fst (snd (FI_TmArgs info ! i)) = Var"
    and ns: "\<not> is_scalar (fst (FI_TmArgs info ! i))"
    and av: "avals ! i = MV_Ptr (MP_Addr b off)"
  shows "prot_ok fmn stn ms0 (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i) (b, off)"
proof -
  let ?pty = "fst (FI_TmArgs info ! i)"
  let ?ty = "ity st (apply_subst subst ?pty)"
  note A = apart[rule_format, OF i, unfolded arg_apart_def, rule_format, OF vr ns]
  from A av
  have alt: "(\<exists>adr path. interp_lvalue d k False st (args ! i) = Inr (adr, path) \<and> adr \<in> FM_Mut fm
                 \<and> lv_place F1 fm ms1 adr path (MP_Addr b off))
             \<or> prot_ok fm st ms1 ?ty (vs ! i) (b, off)" by auto
  from alt show ?thesis
  proof
    assume "\<exists>adr path. interp_lvalue d k False st (args ! i) = Inr (adr, path) \<and> adr \<in> FM_Mut fm
               \<and> lv_place F1 fm ms1 adr path (MP_Addr b off)"
    then obtain adr path where lv: "interp_lvalue d k False st (args ! i) = Inr (adr, path)"
      and am: "adr \<in> FM_Mut fm" and lp: "lv_place F1 fm ms1 adr path (MP_Addr b off)" by blast
    show ?thesis by (rule ce_share_loc[OF i vr ns lv am lp av])
  next
    assume po: "prot_ok fm st ms1 ?ty (vs ! i) (b, off)"
    have pb: "param_by_ptr ?pty (fst (snd (FI_TmArgs info ! i)))" using ns by (simp add: param_by_ptr_def)
    from xe_ptr[OF i pb] obtain b' off' bs where av': "avals ! i = MV_Ptr (MP_Addr b' off')" and bF': "b' \<in> F1"
      and rd': "mem_read (MS_Mem ms1) (MP_Addr b' off') (gsz genv enc ?ty) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty (vs ! i) bs"
      and reach: "reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! i) bs \<subseteq> F1" by (elim exE conjE)
    from av av' have be: "b' = b" "off' = off" by simp_all
    note bF = bF'[unfolded be] and rd = rd'[unfolded be]
    have va1: "val_at F1 ms1 (region_ptr (b, off)) ?ty (vs ! i)"
      unfolding val_at_def region_ptr_def using bF rd rep reach by auto
    show ?thesis by (rule ce_prot[OF po va1])
  qed
qed

(* And so it is apart from the pieces of the call, in the memory of the
   call. *)
lemma xe_region_apart:
  assumes i: "i < length (FI_TmArgs info)" and vr: "fst (snd (FI_TmArgs info ! i)) = Var"
    and ns: "\<not> is_scalar (fst (FI_TmArgs info ! i))"
    and av: "avals ! i = MV_Ptr (MP_Addr b off)"
  shows "region_apart genv enc (pieces_R cs.xpcs) (pieces_X cs.xpcs) (MS_Mem ms1)
           (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i) (b, off)"
proof -
  let ?pty = "fst (FI_TmArgs info ! i)"
  let ?ty = "ity st (apply_subst subst ?pty)"
  let ?v = "vs ! i"
  let ?g = "gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))"
  have pb: "param_by_ptr ?pty (fst (snd (FI_TmArgs info ! i)))" using ns by (simp add: param_by_ptr_def)
  from xe_ptr[OF i pb] obtain b' off' bs where av': "avals ! i = MV_Ptr (MP_Addr b' off')" and bF': "b' \<in> F1"
    and rd': "mem_read (MS_Mem ms1) (MP_Addr b' off') (gsz genv enc ?ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty ?v bs"
    and reach: "reach_blocks genv enc (MS_Mem ms1) ?ty ?v bs \<subseteq> F1" by (elim exE conjE)
  from av av' have be: "b' = b" "off' = off" by simp_all
  note bF = bF'[unfolded be] and rd = rd'[unfolded be]
  have r: "fst (b, off) \<in> F1" using bF by simp
  have creach: "cell_reach genv enc (MS_Mem ms1) ?ty ?v (b, off) \<subseteq> F1"
    unfolding cell_reach_def region_bytes_def region_ptr_def using rd reach by simp
  have cr: "cell_rep genv enc hmap (MS_Mem ms1) ?ty ?v (b, off)"
    unfolding cell_rep_def region_bytes_def region_ptr_def using rd rep by auto
  \<comment> \<open>against the write set of the entry, in the memory of the call\<close>
  have p1: "prot_in (frame_R fmn stn ms0) (frame_X fmn stn ms0) (MS_Mem ms1) ?ty ?v (b, off)"
    using xe_prot[OF i vr ns av, unfolded prot_ok_in prot_in_def]
    unfolding prot_in_def cell_ranges_frame[OF ce_agree1 r creach cr] cell_reach_frame[OF ce_agree1 r creach] .
  \<comment> \<open>against the return buffer\<close>
  have rr: "region_ranges genv enc (MS_Mem ms1) ?ty ?v (b, off) = reach_ranges genv enc (MS_Mem ms1) ?ty ?v bs"
    unfolding region_ranges_def region_bytes_def region_ptr_def using rd by simp
  define RB where "RB = {rg. \<exists>br. R = Some (br, 0) \<and> br \<notin> F1 \<and> rg = (MP_Addr br 0, ?g)}"
  have p2: "prot_in RB (frame_X fmn stn ms0) (MS_Mem ms1) ?ty ?v (b, off)"
    unfolding prot_in_def
  proof (intro conjI ballI)
    fix rg assume "rg \<in> RB"
    then obtain br where rg: "rg = (MP_Addr br 0, ?g)" and brF: "br \<notin> F1" unfolding RB_def by blast
    have "b \<noteq> br" using bF brF by blast
    then show "placeless ?ty \<or> ptr_regions_disjoint (region_ptr (b, off), gsz genv enc ?ty) rg"
      by (simp add: rg region_ptr_def ptr_regions_disjoint_def)
    fix rg' assume "rg' \<in> region_ranges genv enc (MS_Mem ms1) ?ty ?v (b, off)"
    then have mem': "rg' \<in> reach_ranges genv enc (MS_Mem ms1) ?ty ?v bs" unfolding rr .
    obtain p' n' where rg': "rg' = (p', n')" by (cases rg')
    from reach_ranges_Addr[OF mem'[unfolded rg']] obtain c co where p': "p' = MP_Addr c co" by blast
    have "c \<in> reach_blocks genv enc (MS_Mem ms1) ?ty ?v bs"
      unfolding reach_ranges_blocks using mem' rg' p' by blast
    with reach brF have "c \<noteq> br" by blast
    then show "ptr_regions_disjoint rg' rg" by (simp add: rg rg' p' ptr_regions_disjoint_def)
  next
    show "fst (b, off) \<notin> frame_X fmn stn ms0" using p1 unfolding prot_in_def by blast
    show "cell_reach genv enc (MS_Mem ms1) ?ty ?v (b, off) \<inter> frame_X fmn stn ms0 = {}"
      using p1 unfolding prot_in_def by blast
  qed
  have sub: "pieces_R cs.xpcs \<subseteq> frame_R fmn stn ms0 \<union> RB"
    using xe_R unfolding RB_def by blast
  show ?thesis by (rule region_apart_mono[OF region_apart_Un[OF p1 p2] sub xe_X])
qed


section \<open>The premise of the hypothesis\<close>

lemma xe_arg_rep:
  assumes i: "i < length (FI_TmArgs info)"
  shows "arg_rep genv enc hmap (pieces_R cs.xpcs) (pieces_X cs.xpcs) (MS_Mem ms1)
           (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))
           (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i) (avals ! i)"
proof (cases "param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))")
  case False
  \<comment> \<open>a scalar: its MiniC value\<close>
  let ?pty = "fst (FI_TmArgs info ! i)"
  from False obtain cty where sc: "scalar_ty ?pty = Some cty" by (auto simp: param_by_ptr_def)
  have ty: "apply_subst subst ?pty = ?pty" by (rule scalar_ty_ity[OF sc])
  from args[rule_format, OF i] obtain e where
    aok: "arg_ok F1 st ms1 ?pty (fst (snd (FI_TmArgs info ! i))) e (apply_subst subst ?pty) (vs ! i)"
    and ev: "eval_expr enc ms1 e = Some (avals ! i)" by blast
  from aok False have "res_ok F1 st ms1 e ?pty (vs ! i)" by (simp add: arg_ok_def ty)
  then obtain mv where "scalar_val hmap (vs ! i) = Some mv" and "eval_expr enc ms1 e = Some mv"
    by (rule res_ok_scalarD[OF _ sc])
  with ev have "scalar_val hmap (vs ! i) = Some (avals ! i)" by simp
  with False show ?thesis by (simp add: arg_rep_def)
next
  case pb: True
  let ?pty = "fst (FI_TmArgs info ! i)"
  let ?ty = "ity st (apply_subst subst ?pty)"
  show ?thesis
  proof (cases "fst (snd (FI_TmArgs info ! i))")
    case Var
    with pb have ns: "\<not> is_scalar ?pty" by (simp add: param_by_ptr_def)
    from xe_ptr[OF i pb] obtain b off bs where av: "avals ! i = MV_Ptr (MP_Addr b off)" and bF: "b \<in> F1"
      and rd: "mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty (vs ! i) bs"
      and reach: "reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! i) bs \<subseteq> F1" by (elim exE conjE)
    note ra = xe_region_apart[OF i Var ns av]
    show ?thesis unfolding arg_rep_def Var using pb[unfolded Var] av rd rep ra by auto
  next
    case Ref
    from xe_ref[OF i Ref] obtain a p b off bs where rk: "rrs ! i = Inr (a, p)"
      and av: "avals ! i = MV_Ptr (MP_Addr b off)" and tw: "(a, p, MP_Addr b off) \<in> W"
      and lv: "interp_lvalue d k True st (args ! i) = Inr (a, p)"
      and am: "a \<in> FM_Mut fm" and alt: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
      and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ?ty"
      and gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)"
      and lp: "lv_place F1 fm ms1 a p (MP_Addr b off)" and bF: "b \<in> F1"
      and rd: "mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty (vs ! i) bs"
      and pc: "piece fmn stn ms0 (WT_Target a p (MP_Addr b off))
               = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms1) ?ty (vs ! i) bs)"
      by (elim exE conjE)
    \<comment> \<open>the value at a location in a mutable cell owns what it reaches\<close>
    from gnode_cell[OF fr am] obtain bsc where
      n0: "gnode (MS_Mem ms1) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store st ! a) bsc" by blast
    from lp have po: "place_of F1 genv enc (MS_Mem ms1) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p
                        (MP_Addr b off)"
      by (simp add: lv_place_plain[OF al])
    from gnode_walk[OF n0 po gv] tp obtain bs' where n': "gnode (MS_Mem ms1) ?ty (MP_Addr b off) (vs ! i) bs'"
      by auto
    have "bs' = bs" using gnodeD(1)[OF n'] rd by simp
    with gnodeD(3)[OF n'] have own: "val_owned genv enc (MS_Mem ms1) ?ty (vs ! i) bs" by simp
    \<comment> \<open>the descriptor of a view is apart from the pieces\<close>
    have view: "(\<forall>rg \<in> pieces_R cs.xpcs. ptr_regions_disjoint (MP_Addr b off, gsz genv enc ?ty) rg)
                \<and> b \<notin> pieces_X cs.xpcs" if nc: "\<not> is_complete_type ?ty"
    proof -
      have na: "\<not> lvalues_alias (a, p) (a2, p2)"
        if t2: "(a2, p2, q2) \<in> W" and other: "(a2, p2, q2) \<noteq> (a, p, MP_Addr b off)" for a2 p2 q2
      proof -
        from t2[unfolded W] obtain j where j: "j < length (FI_TmArgs info)"
          and rkj: "rrs ! j = Inr (a2, p2)" and avj: "avals ! j = MV_Ptr q2" by blast
        have ij: "i \<noteq> j" using other rk rkj av avj by auto
        show ?thesis by (rule xe_ref_ne[OF i Ref j ij rk rkj])
      qed
      have V: "(\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (MP_Addr b off, gsz genv enc ?ty) rg)
               \<and> \<not> ptr_in (frame_X fmn stn ms0) (MP_Addr b off)"
        by (rule ce_arg_view_apart[OF i pb lv am av nc]) (rule na)
      have d: "ptr_regions_disjoint (MP_Addr b off, gsz genv enc ?ty) rg" if rg: "rg \<in> pieces_R cs.xpcs" for rg
      proof -
        from xe_R[OF rg] show ?thesis
        proof
          assume "rg \<in> frame_R fmn stn ms0"
          with V show ?thesis by blast
        next
          assume "\<exists>br. R = Some (br, 0) \<and> br \<notin> F1
                    \<and> rg = (MP_Addr br 0, gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
          then obtain br where "br \<notin> F1"
            and rge: "rg = (MP_Addr br 0, gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))" by blast
          with bF have "b \<noteq> br" by blast
          then show ?thesis unfolding rge by (simp add: ptr_regions_disjoint_def)
        qed
      qed
      have "b \<notin> frame_X fmn stn ms0" using V by simp
      with xe_X d show ?thesis by blast
    qed
    show ?thesis unfolding arg_rep_def Ref using pb[unfolded Ref] av rd rep own view by auto
  qed
qed

theorem xs_args_rep:
  "args_rep genv enc hmap info (map (ity st) tys) vs (MS_Mem ms1) rvals avals"
  unfolding args_rep_def Let_def cs.xpcs_def[symmetric]
proof (intro conjI)
  show "length vs = length (FI_TmArgs info)" by (rule lvs)
  show "length avals = length (FI_TmArgs info)" by (rule la)
  show "case ret_kind (FI_ReturnType info) of
          RK_Buf \<Rightarrow> (\<exists>p. rvals = [MV_Ptr p]
                       \<and> ptr_range_ok (MS_Mem ms1) p (gsz genv enc (inst_ret_type info (map (ity st) tys))))
        | _ \<Rightarrow> rvals = []"
  proof (cases "ret_kind (FI_ReturnType info) = RK_Buf")
    case True
    with rbuf show ?thesis unfolding cs.xs_iret by auto
  next
    case False
    from ret_params_other[OF False] lr have "rvals = []" by simp
    with False show ?thesis by (cases "ret_kind (FI_ReturnType info)") simp_all
  qed
  show "\<forall>i < length (FI_TmArgs info).
          arg_rep genv enc hmap (pieces_R cs.xpcs) (pieces_X cs.xpcs) (MS_Mem ms1)
            (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))
            (fst (inst_param_types info (map (ity st) tys) ! i)) (vs ! i) (avals ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length (FI_TmArgs info)"
    show "arg_rep genv enc hmap (pieces_R cs.xpcs) (pieces_X cs.xpcs) (MS_Mem ms1)
            (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))
            (fst (inst_param_types info (map (ity st) tys) ! i)) (vs ! i) (avals ! i)"
      unfolding cs.xs_ipar[OF i] by (rule xe_arg_rep[OF i])
  qed
  show "pieces_apart cs.xpcs" by (rule xe_pieces_apart)
qed

end

end
