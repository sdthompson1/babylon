theory SimCallExtern
  imports SimCallClaim
begin

(* ========================================================================== *)
(* Stage 6d: call_sim for a function without a body (an extern function)      *)
(* (minic/DESIGN.md, sections 6.2 and 12)                                     *)
(* ========================================================================== *)

(* The call of an extern function all of whose parameters are by value. The
   arguments and the end of the claim are those of a function with a body
   (call_mid_args, call_sim_tail: SimCallClaim.thy). What is new is the
   MS_Call: the model of the MiniC context runs (calls_extern), and the
   hypothesis extern_rep (ExternRep.thy), which funs_rel has for the
   function, says what it does. Its premise, args_rep, follows from what
   the term claims give for the arguments (arg_ok); its conclusion gives
   call_done. *)

lemma rights_map_Inr [simp]: "rights (map Inr xs) = xs"
  by (induction xs) simp_all

lemma rights_all_Inl: "(\<forall>x \<in> set xs. \<exists>e. x = Inl e) \<Longrightarrow> rights xs = []"
  by (induction xs) auto

context codegen_sim
begin

section \<open>Core's side of the call\<close>

(* A successful call of a function without a body, all of whose parameters
   are by value: the arguments evaluated in the caller's state, the Core
   function applied to the world, the type arguments and the values, no
   update, the check of the returned value, and the caller's state handed
   back with the new world. *)
lemma call_core_extern_pure:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and call: "interp_function_call d (Suc k) st f tys args = Inr (st', v)"
  shows "\<exists>E vs w'. extern_ok f E
           \<and> length vs = length (FI_TmArgs info) \<and> length args = length (FI_TmArgs info)
           \<and> (\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i))
           \<and> E (IS_World st) (map (ity st) tys) vs = Some (w', [], v)
           \<and> value_position st (Inr v) = Inr v \<and> st' = st \<lparr> IS_World := w' \<rparr>"
proof -
  from call_core_args[OF fr info cf vars call] obtain ifn rrs vs pre where
    ifl: "fmlookup (IS_Functions st) f = Some ifn"
    and ifnm: "map fst (IF_Args ifn) = CF_Args cf" and ial: "length (IF_Args ifn) = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (IF_Args ifn). fst (snd (IF_Args ifn ! i)) = Var"
    and lrr: "length rrs = length (FI_TmArgs info)" and lvs: "length vs = length (FI_TmArgs info)"
    and alen: "length args = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and fold: "fold process_one_arg (zip (IF_Args ifn) (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr pre"
    and cb: "call_body (interp_statement_list d k) st ifn (map (ity st) tys) rrs (map Inr vs) pre = Inr (st', v)"
    by (elim exE conjE)
  from fr_funs[OF fr] cf have
    "\<exists>ifn. fmlookup (IS_Functions st) f = Some ifn \<and> map fst (IF_Args ifn) = CF_Args cf
        \<and> (case CF_Body cf of Some body \<Rightarrow> IF_Body ifn = Inl body
            | None \<Rightarrow> (\<exists>E. IF_Body ifn = Inr E \<and> extern_ok f E))"
    unfolding funs_rel_def by blast
  with body ifl obtain E where ifb: "IF_Body ifn = Inr E" and ok: "extern_ok f E" by auto
  \<comment> \<open>no parameter is a ref: there is no location to update\<close>
  have refs: "rights (map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                          (zip (IF_Args ifn) rrs)) = []"
  proof (rule rights_all_Inl, rule ballI)
    fix x assume "x \<in> set (map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                              (zip (IF_Args ifn) rrs))"
    then obtain n vr g rr where mem: "((n, vr, g), rr) \<in> set (zip (IF_Args ifn) rrs)"
      and x: "x = (if vr = Ref then rr else Inl TypeError)"
      by auto
    from mem have "(n, vr, g) \<in> set (IF_Args ifn)" by (rule set_zip_leftD)
    then obtain i where "i < length (IF_Args ifn)" and "IF_Args ifn ! i = (n, vr, g)"
      by (auto simp: in_set_conv_nth)
    with ifv have "vr = Var" by auto
    then show "\<exists>e. x = Inl e" unfolding x by simp
  qed
  from cb obtain w' us r where Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, r)"
    unfolding call_body_def ifb
    by (cases "E (IS_World st) (map (ity st) tys) vs") (auto simp: Let_def)
  from cb have "(case apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) [] us of
                   Inr finalState \<Rightarrow>
                     (case value_position st (Inr r) of
                        Inl err \<Rightarrow> Inl err
                      | Inr _ \<Rightarrow> Inr (finalState, r))
                 | Inl err \<Rightarrow> Inl err) = Inr (st', v)"
    unfolding call_body_def ifb by (simp add: Let_def refs Er)
  then have us: "us = []" and rv: "r = v" and st': "st' = st \<lparr> IS_World := w' \<rparr>"
    and vp: "value_position st (Inr v) = Inr v"
    by (cases us; auto split: sum.splits dest: value_position_InrD)+
  show ?thesis
    using ok lvs alen evs Er[unfolded us rv] vp st' by blast
qed


section \<open>The MS_Call\<close>

(* The call itself, from the state ms1 in which the arguments have been
   evaluated: the model runs, and extern_rep says what it does. The
   hypotheses are those of call_run_pure (SimCallStep.thy) about the
   arguments, with the Core function's result in place of the run of a
   body, and the type of the value returned.

   The pieces of the call are the return buffer, or none: there is no ref
   argument. A by-value argument that is passed as a pointer is a place in
   the footprint F1 that reaches only blocks of F1, and the return buffer
   is a block outside F1: that is the premise region_apart. *)
lemma call_run_extern:
  fixes st :: "'w InterpState" and ms1 :: "'w MState"
  assumes cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and fr: "frame_rel cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and szt: "\<forall>ty \<in> set tys. szok st ty"
    and allvar: "\<forall>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Var"
    and rt: "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and ls: "length svals = length tys" and la: "length avals = length (FI_TmArgs info)"
    and sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and lvs: "length vs = length (FI_TmArgs info)"
    and args: "\<forall>i < length (FI_TmArgs info). \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                 \<and> arg_ok F1 st ms1 (fst (FI_TmArgs info ! i)) Var e
                      (apply_subst subst (fst (FI_TmArgs info ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
    and ok: "extern_ok f E"
    and Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, v)"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
  shows "\<exists>ms2 retv. calls ctx ms1 f (rvals @ svals @ avals) ms2 retv
       \<and> call_done st (FI_ReturnType info) (apply_subst subst (FI_ReturnType info)) R w' v ms1 ms2 retv"
proof -
  let ?ps = "FI_TmArgs info"
  let ?n = "length ?ps"
  let ?rty = "FI_ReturnType info"
  let ?irty = "ity st (apply_subst subst ?rty)"
  let ?mem = "MS_Mem ms1"
  let ?tys' = "map (ity st) tys"
  \<comment> \<open>the two sides of the function\<close>
  from ok obtain info' M where i': "fmlookup (TE_Functions genv) f = Some info'"
    and M: "fmlookup (MC_Externs ctx) f = Some M" and er0: "extern_rep genv enc hmap info' E M"
    unfolding extern_ok_def by blast
  have ii: "info' = info" using i' info by simp
  note er = er0[unfolded ii]
  from generated_extern[OF cf body] obtain mf info'' cname where lf: "lookup_fun prog f = Some mf"
    and "fmlookup (TE_Functions genv) f = Some info''"
    and "MF_Name mf = f" and "MF_Params mf = fun_params cf info''"
    and "MF_Ret mf = rk_cty (ret_kind (FI_ReturnType info''))" and mfe: "MF_Extern mf = Some cname"
    by blast
  \<comment> \<open>the instantiation: the type arguments of the call, resolved against the caller's\<close>
  have csub: "fmap_of_list (zip (FI_TyArgs info) ?tys') = callee_tyargs st info tys"
    by (simp add: callee_tyargs_def)
  have iret: "inst_ret_type info ?tys' = ?irty"
    unfolding inst_ret_type_def csub subst by (rule callee_ity[OF info tylen fun_sig_tyvars(2)[OF info]])
  have lip: "length (inst_param_types info ?tys') = ?n" by (simp add: inst_param_types_def)
  have ipar: "fst (inst_param_types info ?tys' ! i) = ity st (apply_subst subst (fst (?ps ! i)))" if i: "i < ?n" for i
  proof -
    have "fst (inst_param_types info ?tys' ! i) = apply_subst (callee_tyargs st info tys) (fst (?ps ! i))"
      unfolding inst_param_types_def csub using i by (simp add: split_beta)
    then show ?thesis unfolding subst using callee_ity[OF info tylen fun_sig_tyvars(1)[OF info i]] by simp
  qed
  have p1: "length ?tys' = length (FI_TyArgs info)" using tylen by simp
  have p2: "\<forall>ty \<in> set ?tys'. type_tyvars ty = {} \<and> is_well_kinded genv ty \<and> is_complete_type ty \<and> math_free ty
                               \<and> gsz genv enc ty < u64_max"
  proof
    fix ty assume "ty \<in> set ?tys'"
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
  have p3: "list_all2 (value_has_type genv) vs (map fst (inst_param_types info ?tys'))"
  proof (rule list_all2_all_nthI)
    show "length vs = length (map fst (inst_param_types info ?tys'))" using lvs lip by simp
    fix i assume "i < length vs"
    then have i: "i < ?n" using lvs by simp
    from args[rule_format, OF i] have "value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (?ps ! i))))"
      by blast
    then show "value_has_type genv (vs ! i) (map fst (inst_param_types info ?tys') ! i)"
      using i lip ipar[OF i] by simp
  qed
  have p4: "mem_wf ?mem" by (rule fr_mem_wf[OF fr])
  \<comment> \<open>the pieces of the call: the return buffer, or none\<close>
  have rp: "ref_params info = []"
    unfolding ref_params_def using allvar by (auto simp: filter_empty_conv)
  have rvn: "rvals = []" if "ret_kind ?rty \<noteq> RK_Buf"
    using rt ret_params_other[OF that] by simp
  define pcs where "pcs = call_pieces genv enc info ?tys' vs ?mem rvals avals"
  have pcs: "pcs = map (\<lambda>a. ((arg_ptr a, gsz genv enc ?irty), {})) rvals"
    unfolding pcs_def call_pieces_def rp iret by simp
  have X: "pieces_X pcs = {}" unfolding pcs pieces_X_def by auto
  have Rin: "\<exists>b. ret_kind ?rty = RK_Buf \<and> rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0)
               \<and> rg = (MP_Addr b 0, gsz genv enc ?irty) \<and> b \<notin> F1"
    if rg: "rg \<in> pieces_R pcs" for rg
  proof (cases "ret_kind ?rty = RK_Buf")
    case True
    with rbuf obtain b where "rvals = [MV_Ptr (MP_Addr b 0)]" "R = Some (b, 0)" "b \<notin> F1" by blast
    with rg True show ?thesis unfolding pcs pieces_R_def by simp
  next
    case False
    with rg rvn show ?thesis unfolding pcs pieces_R_def by simp
  qed
  have lpc: "length pcs \<le> 1"
  proof (cases "ret_kind ?rty = RK_Buf")
    case True
    with rbuf show ?thesis unfolding pcs by auto
  next
    case False
    with rvn show ?thesis unfolding pcs by simp
  qed
  have p5: "args_rep genv enc hmap info ?tys' vs ?mem rvals avals"
    unfolding args_rep_def Let_def pcs_def[symmetric]
  proof (intro conjI)
    show "length vs = ?n" by (rule lvs)
    show "length avals = ?n" by (rule la)
    show "case ret_kind ?rty of
            RK_Buf \<Rightarrow> (\<exists>p. rvals = [MV_Ptr p] \<and> ptr_range_ok ?mem p (gsz genv enc (inst_ret_type info ?tys')))
          | _ \<Rightarrow> rvals = []"
    proof (cases "ret_kind ?rty")
      case RK_Buf
      with rbuf show ?thesis unfolding iret by auto
    qed (use rvn in simp_all)
    show "\<forall>i < ?n. arg_rep genv enc hmap (pieces_R pcs) (pieces_X pcs) ?mem (fst (?ps ! i)) (fst (snd (?ps ! i)))
                      (fst (inst_param_types info ?tys' ! i)) (vs ! i) (avals ! i)"
    proof (intro allI impI)
      fix i assume i: "i < ?n"
      let ?pty = "fst (?ps ! i)"
      let ?ity = "ity st (apply_subst subst ?pty)"
      from args[rule_format, OF i] obtain e where
        aok: "arg_ok F1 st ms1 ?pty Var e (apply_subst subst ?pty) (vs ! i)"
        and ev: "eval_expr enc ms1 e = Some (avals ! i)"
        by blast
      have vor: "fst (snd (?ps ! i)) = Var" using allvar i by simp
      show "arg_rep genv enc hmap (pieces_R pcs) (pieces_X pcs) ?mem ?pty (fst (snd (?ps ! i)))
              (fst (inst_param_types info ?tys' ! i)) (vs ! i) (avals ! i)"
        unfolding vor ipar[OF i]
      proof (cases "param_by_ptr ?pty Var")
        case False
        \<comment> \<open>a scalar: its MiniC value\<close>
        then obtain cty where sc: "scalar_ty ?pty = Some cty" by (auto simp: param_by_ptr_def)
        have ty: "apply_subst subst ?pty = ?pty" by (rule scalar_ty_ity[OF sc])
        from aok False have "res_ok F1 st ms1 e ?pty (vs ! i)" by (simp add: arg_ok_def ty)
        then obtain mv where "scalar_val hmap (vs ! i) = Some mv" and "eval_expr enc ms1 e = Some mv"
          by (rule res_ok_scalarD[OF _ sc])
        with ev have "scalar_val hmap (vs ! i) = Some (avals ! i)" by simp
        with False show "arg_rep genv enc hmap (pieces_R pcs) (pieces_X pcs) ?mem ?pty Var ?ity (vs ! i) (avals ! i)"
          by (simp add: arg_rep_def)
      next
        case True
        \<comment> \<open>a pointer to a place in the footprint, which the call does not write\<close>
        from aok True have "place_ok F1 st ms1 e (apply_subst subst ?pty) (vs ! i)" by (simp add: arg_ok_def)
        then obtain q where eq: "eval_expr enc ms1 e = Some (MV_Ptr q)" and va: "val_at F1 ms1 q ?ity (vs ! i)"
          by (rule place_okE)
        from val_atE[OF va] obtain b off bs where q: "q = MP_Addr b off" and bF: "b \<in> F1"
          and rd: "mem_read ?mem q (gsz genv enc ?ity) = Some bs"
          and rep: "rep_val genv enc hmap ?mem ?ity (vs ! i) bs"
          and reach: "reach_blocks genv enc ?mem ?ity (vs ! i) bs \<subseteq> F1"
          by blast
        have av: "avals ! i = MV_Ptr (MP_Addr b off)" using ev eq q by simp
        have rr: "region_ranges genv enc ?mem ?ity (vs ! i) (b, off) = reach_ranges genv enc ?mem ?ity (vs ! i) bs"
          unfolding region_ranges_def region_bytes_def region_ptr_def using rd q by simp
        have prot: "region_apart genv enc (pieces_R pcs) (pieces_X pcs) ?mem ?ity (vs ! i) (b, off)"
          unfolding region_apart_def X
        proof (intro conjI ballI)
          fix rg assume "rg \<in> pieces_R pcs"
          from Rin[OF this] obtain br where rg: "rg = (MP_Addr br 0, gsz genv enc ?irty)" and brF: "br \<notin> F1"
            by blast
          have "b \<noteq> br" using bF brF by blast
          then show "placeless ?ity \<or> ptr_regions_disjoint (region_ptr (b, off), gsz genv enc ?ity) rg"
            by (simp add: rg region_ptr_def ptr_regions_disjoint_def)
          fix rg' assume "rg' \<in> region_ranges genv enc ?mem ?ity (vs ! i) (b, off)"
          then have mem': "rg' \<in> reach_ranges genv enc ?mem ?ity (vs ! i) bs" unfolding rr .
          obtain p' n' where rg': "rg' = (p', n')" by (cases rg')
          from reach_ranges_Addr[OF mem'[unfolded rg']] obtain c co where p': "p' = MP_Addr c co" by blast
          have "c \<in> reach_blocks genv enc ?mem ?ity (vs ! i) bs"
            unfolding reach_ranges_blocks using mem' rg' p' by blast
          with reach brF have "c \<noteq> br" by blast
          then show "ptr_regions_disjoint rg' rg" by (simp add: rg rg' p' ptr_regions_disjoint_def)
        qed simp_all
        show "arg_rep genv enc hmap (pieces_R pcs) (pieces_X pcs) ?mem ?pty Var ?ity (vs ! i) (avals ! i)"
          unfolding arg_rep_def using True av rd[unfolded q] rep prot by auto
      qed
    qed
    have pin: "\<not> ptr_in {} p" for p by (cases p) simp_all
    show "pieces_apart pcs"
      unfolding pieces_apart_def X using lpc pin by auto
  qed
  have Er': "E (MS_World ms1) ?tys' vs = Some (w', us, v)" using Er fr_world[OF fr] by simp
  from extern_repD[OF er p1 p2 p3 p4 p5 Er'] obtain mem' r where
    Mr: "M (MS_World ms1) ?mem (rvals @ map (\<lambda>ty. MV_U64 (int (gsz genv enc ty))) ?tys' @ avals) = Some (w', mem', r)"
    and fk: "frame_kept (pieces_R pcs) (pieces_X pcs) ?mem mem'"
    and nx: "MM_Next ?mem \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info ?tys' vs ?mem mem' rvals avals us v r"
    unfolding pcs_def by blast
  \<comment> \<open>the call\<close>
  have sve: "map (\<lambda>ty. MV_U64 (int (gsz genv enc ty))) ?tys' = svals"
    by (rule nth_equalityI) (use ls sv in simp_all)
  define ms2 where "ms2 = ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>"
  have call: "calls ctx ms1 f (rvals @ svals @ avals) ms2 r"
    unfolding ms2_def by (rule calls_extern[OF _ mfe M]) (use lf Mr sve in \<open>simp_all add: ctx_prog\<close>)
  \<comment> \<open>what it left alone\<close>
  have same: "\<forall>b < MM_Next ?mem. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
                fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks ?mem) b"
  proof (intro allI impI)
    fix b assume b: "b < MM_Next ?mem" and nr: "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr"
    show "fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks ?mem) b"
    proof (cases "fmlookup (MM_Blocks ?mem) b")
      case None
      with fk b show ?thesis unfolding frame_kept_def by simp
    next
      case (Some data)
      have "\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
              \<and> (\<forall>k < length data.
                    (\<forall>(p, n) \<in> pieces_R pcs. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                    \<longrightarrow> data' ! k = data ! k)"
        using fk[unfolded frame_kept_def X, THEN conjunct1, THEN spec[where x = b], THEN spec[where x = data]] Some
        by simp
      then obtain data' where l': "fmlookup (MM_Blocks mem') b = Some data'"
        and len: "length data' = length data"
        and eqs: "\<forall>k < length data.
                    (\<forall>(p, n) \<in> pieces_R pcs. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                    \<longrightarrow> data' ! k = data ! k"
        by blast
      have nob: "\<forall>(p, n) \<in> pieces_R pcs. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n)" for k
      proof (clarify)
        fix p n ofs assume "(MP_Addr b ofs, n) \<in> pieces_R pcs"
        from Rin[OF this] nr show False by auto
      qed
      have "data' = data"
        by (rule nth_equalityI[OF len]) (use eqs nob len in auto)
      with l' Some show ?thesis by simp
    qed
  qed
  have stays: "\<forall>b < MM_Next ?mem. fmlookup (MM_Blocks ?mem) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks mem') b \<noteq> None"
    using fk unfolding frame_kept_def X by fastforce
  \<comment> \<open>the result\<close>
  have retc: "case ret_kind ?rty of
          RK_Scalar cty \<Rightarrow> (\<exists>mv. r = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
        | RK_Unit \<Rightarrow> r = None
        | RK_Buf \<Rightarrow> r = None
            \<and> (\<exists>rr bs mem0. R = Some rr
                  \<and> mem_read mem' (region_ptr rr) (gsz genv enc ?irty) = Some bs
                  \<and> rep_val genv enc hmap mem0 ?irty v bs)"
  proof (cases "ret_kind ?rty")
    case (RK_Scalar cty)
    from res RK_Scalar obtain mv where r: "r = Some mv" and svm: "scalar_val hmap v = Some mv"
      unfolding results_rep_def by auto
    have sc: "scalar_ty ?rty = Some cty" using RK_Scalar by (auto simp: ret_kind_def split: option.splits if_splits)
    from scalar_val_typed_subst[OF scalar_ty_apply_subst[OF sc] vt, where hmap = hmap] svm
    have "val_has_ty mv cty" by auto
    with r svm show ?thesis unfolding RK_Scalar by simp
  next
    case RK_Unit
    with res show ?thesis unfolding results_rep_def by simp
  next
    case RK_Buf
    from res RK_Buf obtain p bs where r: "r = None" and rvp: "rvals = [MV_Ptr p]"
      and rd: "mem_read mem' p (gsz genv enc (inst_ret_type info ?tys')) = Some bs"
      and rep: "rep_val genv enc hmap mem' (inst_ret_type info ?tys') v bs"
      unfolding results_rep_def by auto
    from rbuf RK_Buf obtain b where rvb: "rvals = [MV_Ptr (MP_Addr b 0)]" and Rb: "R = Some (b, 0)" by blast
    have p: "p = MP_Addr b 0" using rvp rvb by simp
    show ?thesis unfolding RK_Buf using r Rb rd rep unfolding iret p by (auto simp: region_ptr_def)
  qed
  have m2: "MS_Mem ms2 = mem'" "MS_World ms2 = w'" "MS_Globals ms2 = MS_Globals ms1"
    "MS_Locals ms2 = MS_Locals ms1" "MS_Stack ms2 = MS_Stack ms1"
    by (simp_all add: ms2_def)
  have "call_done st ?rty (apply_subst subst ?rty) R w' v ms1 ms2 r"
    unfolding call_done_def m2 by (intro conjI refl nx wf' same stays retc)
  with call show ?thesis by blast
qed


section \<open>The arguments and the MS_Call\<close>

lemma call_mid_extern:
  fixes st :: "'w InterpState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and sza: "\<forall>t \<in> set args. term_szok cg st t" and szt: "\<forall>ty \<in> set tys. szok st ty"
    and lvs: "length vs = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and ok: "extern_ok f E"
    and Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, v)"
    and vt: "value_has_type genv v
               (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))"
  shows "call_mid_ok cg fm st f tys args info s' w' v"
  unfolding call_mid_ok_def
proof (intro allI impI)
  fix msd :: "'w MState" and s1 argsL retArgs rvals and R :: "Region option"
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  let ?ps = "FI_TmArgs info"
  assume lm: "cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s')"
    and fr: "frame_rel cg fm st msd" and nm: "names_ok msd s1"
    and rv: "\<forall>ms'. mext msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some rvals"
    and rt: "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
           (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem msd)
                \<and> b \<notin> FM_Foot fm
                \<and> ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                     (gsz genv enc (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys))
                                                         (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
  have ginfo: "fmlookup (TE_Functions genv) f = Some info" using info same_tablesD(4)[OF fr_tables[OF fr]] by simp
  from cat have tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    unfolding call_args_typed_def by blast+
  have allvar: "\<forall>i < length ?ps. fst (snd (?ps ! i)) = Var"
  proof (intro allI impI)
    fix i assume "i < length ?ps"
    then have "?ps ! i \<in> set ?ps" by simp
    with vars show "fst (snd (?ps ! i)) = Var" by (auto simp: list_all_iff split_beta)
  qed
  from call_mid_args[OF T PL fr nm info cat vars sza szt lm refl rv rbuf lvs evs]
  obtain ms1 svals avals where run1: "runs ctx msd (concat (map fst argsL)) ms1 MO_Normal"
    and x1: "mext msd ms1" and nm1: "names_ok ms1 s'"
    and ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some (rvals @ svals @ avals)"
    and fr1: "frame_rel cg fm st ms1"
    and ls: "length svals = length tys" and la: "length avals = length ?ps"
    and svt: "\<forall>i < length svals. val_has_ty (svals ! i) CTy_U64"
    and avt: "\<forall>i < length avals. val_has_ty (avals ! i) (param_cty (fst (?ps ! i)) (fst (snd (?ps ! i))))"
    and sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
    and rbuf1: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
             (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1)
                  \<and> b \<notin> FM_Foot fm \<union> new_blocks msd ms1
                  \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                       (gsz genv enc (ity st (apply_subst ?subst (FI_ReturnType info)))))"
    and args': "\<forall>i < length ?ps. \<exists>e.
             value_has_type genv (vs ! i) (ity st (apply_subst ?subst (fst (?ps ! i))))
             \<and> arg_ok (FM_Foot fm \<union> new_blocks msd ms1) st ms1 (fst (?ps ! i)) Var e
                  (apply_subst ?subst (fst (?ps ! i))) (vs ! i)
             \<and> eval_expr enc ms1 e = Some (avals ! i)"
    by (elim exE conjE)
  from call_run_extern[OF cf body fr1 ginfo tylen tywk tcp trt szt allvar rt ls la sv refl rbuf1 rnone lvs args'
         ok Er vt]
  obtain ms2 retv where call: "calls ctx ms1 f (rvals @ svals @ avals) ms2 retv"
    and dn: "call_done st (FI_ReturnType info) (apply_subst ?subst (FI_ReturnType info)) R w' v ms1 ms2 retv"
    by blast
  show "\<exists>ms1 vals ms2 retv. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
            \<and> names_ok ms1 s'
            \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals
            \<and> calls ctx ms1 f vals ms2 retv
            \<and> call_done st (FI_ReturnType info)
                  (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) R w' v
                  ms1 ms2 retv"
    using run1 x1 nm1 ev call dn by blast
qed


section \<open>The claim\<close>

(* call_sim for a function of the module without a body, from the term and
   place claims at the fuel below. (An extern function takes no fuel: the
   statement claims are not needed.) *)
lemma call_sim_extern:
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
  shows "call_sim (Suc k) f tys args"
proof (rule call_simI)
  fix cg s S res s' fm and st :: "'w InterpState" and ms :: "'w MState" and info st' v
  assume low: "lower_call cg f tys args s = Inr ((S, res), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and sza: "\<forall>t \<in> set args. term_szok cg st t" and szt: "\<forall>ty \<in> set tys. szok st ty"
    and szr: "szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
    and cok: "callok st (f, tys)"
    and call: "interp_function_call d (Suc k) st f tys args = Inr (st', v)"
  \<comment> \<open>Core\<close>
  from call_core_extern_pure[OF fr info cf body vars call] obtain E vs w' where ok: "extern_ok f E"
    and lvs: "length vs = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', [], v)"
    and vp: "value_position st (Inr v) = Inr v" and st'eq: "st' = st \<lparr> IS_World := w' \<rparr>"
    by (elim exE conjE)
  have wst: "IS_World st' = w'" unfolding st'eq by simp
  have vt: "value_has_type genv v
              (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))"
    by (rule call_result_typed[OF fr info cat vars call])
  have na: "\<not> is_allocated (IS_ExternAlloc st) v"
    using vp fr_mode[OF fr] by (simp add: value_position_Inr_iff)
  \<comment> \<open>the arguments and the call\<close>
  have mid: "call_mid_ok cg fm st f tys args info s' w' v"
    by (rule call_mid_extern[OF T PL cf body info cat tcp trt vars sza szt lvs evs ok Er vt])
  have "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame {} {} ms ms' \<and> IS_World st' = MS_World ms'
              \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v"
    unfolding wst by (rule call_sim_tail[OF low fr nm info cat tcp szr vt na mid])
  then obtain ms' where A: "runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame {} {} ms ms' \<and> IS_World st' = MS_World ms'
              \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v" ..
  have nos: "tight \<longrightarrow> new_on_stack ms ms'" sorry \<comment> \<open>TODO (no-leak): not proved yet\<close>
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame {} {} ms ms' \<and> IS_World st' = MS_World ms'
              \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> (tight \<longrightarrow> new_on_stack ms ms')"
    using A nos by (intro exI[of _ ms']) simp
qed

(* The call claim at fuel n, for a function of the module without a body,
   from the claims at every fuel below n (the counterpart of call_step,
   SimCallClaim.thy). *)
theorem call_step_extern:
  assumes T: "\<And>j tm. j < n \<Longrightarrow> term_sim j tm"
    and PL: "\<And>j tm. j < n \<Longrightarrow> place_sim j tm"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
  shows "call_sim n f tys args"
proof (cases n)
  case 0
  show ?thesis unfolding 0 call_sim_def by simp
next
  case (Suc k)
  have k: "k < n" unfolding Suc by simp
  show ?thesis unfolding Suc by (rule call_sim_extern[OF T[OF k] PL[OF k] cf body])
qed

end

end
