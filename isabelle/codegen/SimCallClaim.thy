theory SimCallClaim
  imports SimCallStep
begin

(* ========================================================================== *)
(* Stage 6c: call_sim for a function with a body, and the step                *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>What the typing of a call says\<close>

(* The instantiated return type is well kinded in the caller's environment
   (its size expression is evaluated there), and complete. *)
lemma call_ret_well_kinded:
  fixes st :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms" and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys" and tylen: "length tys = length (FI_TyArgs info)"
  shows "is_well_kinded (CG_TyEnv cg) (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
proof -
  let ?src = "genv \<lparr> TE_TypeVars := TE_AbstractTypes genv |\<union>| fset_of_list (FI_TyArgs info) \<rparr>"
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  have ginfo: "fmlookup (TE_Functions genv) f = Some info" using info same_tablesD(4)[OF fr_tables[OF fr]] by simp
  have wk: "is_well_kinded ?src (FI_ReturnType info)"
    using genv_wf ginfo unfolding tyenv_well_formed_def tyenv_fun_types_well_kinded_def by blast
  show ?thesis
  proof (rule apply_subst_preserves_well_kinded[OF wk])
    show "TE_Datatypes (CG_TyEnv cg) = TE_Datatypes ?src" using same_tablesD(1)[OF fr_tables[OF fr]] by simp
    fix n assume "n |\<in>| TE_TypeVars ?src"
    then have n: "n \<in> set (FI_TyArgs info)" by (simp add: genv_no_abstract fset_of_list.rep_eq)
    with tylen obtain ty' where lk: "map_of (zip (FI_TyArgs info) tys) n = Some ty'"
      using map_of_zip_is_Some[of "FI_TyArgs info" tys n] by auto
    then have lk': "fmlookup ?subst n = Some ty'" by (simp add: fmlookup_of_list)
    from typesubst_well_kinded_from_zip[OF tywk, of "FI_TyArgs info"] lk'
    have "is_well_kinded (CG_TyEnv cg) ty'" unfolding typesubst_well_kinded_def by blast
    then show "case fmlookup ?subst n of Some ty' \<Rightarrow> is_well_kinded (CG_TyEnv cg) ty'
               | None \<Rightarrow> n |\<in>| TE_TypeVars (CG_TyEnv cg)"
      using lk' by simp
  qed
qed

lemma call_ret_complete:
  fixes st :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms" and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and tycp: "list_all is_complete_type tys"
  shows "is_complete_type (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))"
proof -
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  have ginfo: "fmlookup (TE_Functions genv) f = Some info" using info same_tablesD(4)[OF fr_tables[OF fr]] by simp
  have ng: "FI_Ghost info = NotGhost" by (rule fun_info_exec(1)[OF ginfo])
  have c: "is_complete_type (FI_ReturnType info)"
    using genv_wf ginfo ng unfolding tyenv_well_formed_def tyenv_fun_return_types_complete_def by blast
  have "is_complete_type (apply_subst ?subst (FI_ReturnType info))"
  proof (rule is_complete_type_subst[OF c])
    fix x t assume "fmlookup ?subst x = Some t"
    then have "(x, t) \<in> set (zip (FI_TyArgs info) tys)" by (simp add: fmlookup_of_list map_of_SomeD)
    then have "t \<in> set tys" by (rule set_zip_rightD)
    with tycp show "is_complete_type t" by (simp add: list_all_iff)
  qed
  then show ?thesis by (rule fr_ity_complete[OF fr])
qed

(* The value that a call returns has the instantiated return type (type
   soundness of the interpreter). *)
lemma call_result_typed:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms" and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and call: "interp_function_call d fuel st f tys args = Inr (st', v)"
  shows "value_has_type genv v (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))"
proof -
  let ?env = "CG_TyEnv cg"
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  have ginfo: "fmlookup (TE_Functions genv) f = Some info" using info same_tablesD(4)[OF fr_tables[OF fr]] by simp
  have ng: "FI_Ghost info = NotGhost" by (rule fun_info_exec(1)[OF ginfo])
  have ngp: "no_ghost_params info" by (rule fun_info_exec(2)[OF ginfo])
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
  have refs: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue ?env (args ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length args" and r: "fst (snd (FI_TmArgs info ! i)) = Ref"
    have "FI_TmArgs info ! i \<in> set (FI_TmArgs info)" using i alen by simp
    with vars have "fst (snd (FI_TmArgs info ! i)) = Var" by (auto simp: list_all_iff split_beta)
    with r show "is_writable_lvalue ?env (args ! i)" by simp
  qed
  have "sound_function_call_result st ?env (FM_Typing fm)
          (apply_subst ?subst (FI_ReturnType info)) (interp_function_call d fuel st f tys args)"
    by (rule interp_function_call_sound[OF fr_matches[OF fr] fr_wf[OF fr] info la fr_mode[OF fr] _ refl tylen tywk refs])
       (simp add: ng)
  then have "value_has_type ?env v (ity st (apply_subst ?subst (FI_ReturnType info)))" unfolding call by simp
  then show ?thesis unfolding fr_value_has_type_genv[OF fr] .
qed

(* The expression of an argument has a value of the parameter's C type. *)
lemma arg_ok_eval:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes ok: "arg_ok F st ms pty Var e ty v" and sc: "is_scalar pty \<Longrightarrow> ty = pty"
  shows "\<exists>av. eval_expr enc ms e = Some av \<and> val_has_ty av (param_cty pty Var)"
proof (cases "scalar_ty pty")
  case None
  then have bp: "param_by_ptr pty Var" by (simp add: param_by_ptr_def)
  from ok bp have "place_ok F st ms e ty v" by (simp add: arg_ok_def)
  then obtain q where "eval_expr enc ms e = Some (MV_Ptr q)" by (rule place_okE)
  then show ?thesis using bp by (simp add: param_cty_def)
next
  case (Some cty)
  then have nbp: "\<not> param_by_ptr pty Var" by (simp add: param_by_ptr_def)
  have ty: "ty = pty" using sc Some by simp
  from ok nbp have "res_ok F st ms e pty v" by (simp add: arg_ok_def ty)
  then obtain mv where "val_has_ty mv cty" and "eval_expr enc ms e = Some mv"
    by (rule res_ok_scalarD[OF _ Some])
  then show ?thesis using nbp Some by (simp add: param_cty_def)
qed


section \<open>The arguments and the MS_Call\<close>

(* From the state msd after the declaration of the return buffer or of the
   result variable: the arguments' statements run to ms1, the arguments of
   the MS_Call evaluate there, and the call runs (call_run_pure). The
   values rvals of the expressions retArgs, and the return region R of the
   callee, are what the declaration gave. *)
lemma call_mid_pure:
  fixes st stn post :: "'w InterpState" and msd :: "'w MState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and SS: "\<And>stmts. stmts_sim k stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
    and fr: "frame_rel cg fm st msd" and nm: "names_ok msd s1"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and sza: "\<forall>t \<in> set args. term_szok cg st t" and szt: "\<forall>ty \<in> set tys. szok st ty"
    and cok: "callok st (f, tys)"
    and lm: "cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s')"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rv: "\<And>ms'. mext msd ms' \<Longrightarrow> eval_exprs enc ms' retArgs = Some rvals"
    and rt: "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem msd)
                      \<and> b \<notin> FM_Foot fm
                      \<and> ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and lvs: "length vs = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length ifargs. fst (snd (ifargs ! i)) = Var"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and xb: "interp_statement_list d k stn body = Inr (Return post v)"
  shows "\<exists>ms1 vals ms2 retv. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
       \<and> names_ok ms1 s'
       \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals
       \<and> calls ctx ms1 f vals ms2 retv
       \<and> MS_Globals ms2 = MS_Globals ms1 \<and> MS_Locals ms2 = MS_Locals ms1 \<and> MS_Stack ms2 = MS_Stack ms1
       \<and> MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2) \<and> mem_wf (MS_Mem ms2) \<and> IS_World post = MS_World ms2
       \<and> (\<forall>b < MM_Next (MS_Mem ms1). (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b)
       \<and> (\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None)
       \<and> (case ret_kind (FI_ReturnType info) of
            RK_Scalar cty \<Rightarrow> (\<exists>mv. retv = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
          | RK_Unit \<Rightarrow> retv = None
          | RK_Buf \<Rightarrow> retv = None
              \<and> (\<exists>r bs mem0. R = Some r
                    \<and> mem_read (MS_Mem ms2) (region_ptr r)
                         (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))) = Some bs
                    \<and> rep_val genv enc hmap mem0 (ity st (apply_subst subst (FI_ReturnType info))) v bs))"
proof -
  let ?env = "CG_TyEnv cg"
  let ?ps = "FI_TmArgs info"
  let ?n = "length ?ps"
  have ginfo: "fmlookup (TE_Functions genv) f = Some info" using info same_tablesD(4)[OF fr_tables[OF fr]] by simp
  from cat have tylen: "length tys = length (FI_TyArgs info)" and alen: "length args = ?n"
    and tywk: "list_all (is_well_kinded ?env) tys"
    and aty: "\<forall>i < length args. core_term_type ?env NotGhost (args ! i) = Some (apply_subst subst (fst (?ps ! i)))"
    unfolding call_args_typed_def subst by blast+
  have allvar: "\<forall>i < ?n. fst (snd (?ps ! i)) = Var"
  proof (intro allI impI)
    fix i assume "i < ?n"
    then have "?ps ! i \<in> set ?ps" by simp
    with vars show "fst (snd (?ps ! i)) = Var" by (auto simp: list_all_iff split_beta)
  qed
  \<comment> \<open>the arguments\<close>
  define tyl where "tyl = map (\<lambda>p. apply_subst subst (fst p)) ?ps"
  have pre: "\<forall>i < length args. core_term_type ?env NotGhost (args ! i) = Some (tyl ! i)
               \<and> term_szok cg st (args ! i) \<and> interp_term d k st (args ! i) = Inr (vs ! i)"
    using aty sza evs alen by (simp add: tyl_def)
  have l2: "length tyl = length args" using alen by (simp add: tyl_def)
  have l3: "length vs = length args" using lvs alen by simp
  from call_args_sim[OF T PL lm fr nm alen[symmetric] l2 l3 pre] obtain ms1 where
    run1: "runs ctx msd (concat (map fst argsL)) ms1 MO_Normal" and x1: "mext msd ms1"
    and nm1: "names_ok ms1 s'" and lenL: "length argsL = length args"
    and ok: "\<forall>i < length args. arg_ok (FM_Foot fm \<union> new_blocks msd ms1) st ms1
                (fst (?ps ! i)) (fst (snd (?ps ! i))) (snd (argsL ! i)) (tyl ! i) (vs ! i)"
    by blast
  let ?F1 = "FM_Foot fm \<union> new_blocks msd ms1"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr x1])
  have F1: "FM_Foot fm \<subseteq> ?F1" by blast
  have F1b: "?F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}" by (rule foot_new_below[OF fr x1])
  have oki: "arg_ok ?F1 st ms1 (fst (?ps ! i)) Var (snd (argsL ! i)) (apply_subst subst (fst (?ps ! i))) (vs ! i)"
    if i: "i < ?n" for i
    using ok[rule_format, of i] i alen allvar by (simp add: tyl_def)
  have sc: "apply_subst subst pty = pty" if "is_scalar pty" for pty
  proof -
    from that obtain c where "scalar_ty pty = Some c" by auto
    then show ?thesis by (rule scalar_ty_ity)
  qed
  define avals where "avals = map (\<lambda>e. the (eval_expr enc ms1 e)) (map snd argsL)"
  have la: "length avals = ?n" using lenL alen by (simp add: avals_def)
  have av: "eval_expr enc ms1 (snd (argsL ! i)) = Some (avals ! i)
            \<and> val_has_ty (avals ! i) (param_cty (fst (?ps ! i)) Var)" if i: "i < ?n" for i
  proof -
    from arg_ok_eval[OF oki[OF i] sc] obtain a where a: "eval_expr enc ms1 (snd (argsL ! i)) = Some a"
      and at: "val_has_ty a (param_cty (fst (?ps ! i)) Var)" by blast
    have "avals ! i = a" using i lenL alen a by (simp add: avals_def)
    with a at show ?thesis by simp
  qed
  have avt: "\<forall>i < length avals. val_has_ty (avals ! i) (param_cty (fst (?ps ! i)) (fst (snd (?ps ! i))))"
    using av allvar la by simp
  \<comment> \<open>the sizes of the type arguments\<close>
  define svals where "svals = map (\<lambda>t. MV_U64 (int (gsz genv enc (ity st t)))) tys"
  have ls: "length svals = length tys" by (simp add: svals_def)
  have se: "eval_expr enc ms1 (cg_size cg (tys ! i)) = Some (svals ! i)" if i: "i < length tys" for i
  proof -
    have mem: "tys ! i \<in> set tys" using i by simp
    have wk: "is_well_kinded ?env (tys ! i)" using tywk mem by (simp add: list_all_iff)
    have sz: "szok st (tys ! i)" using szt mem by blast
    show ?thesis using eval_cg_size(1)[OF fr1 wk sz] i by (simp add: svals_def)
  qed
  have svt: "\<forall>i < length svals. val_has_ty (svals ! i) CTy_U64"
  proof (intro allI impI)
    fix i assume "i < length svals"
    then have i: "i < length tys" using ls by simp
    let ?x = "int (gsz genv enc (ity st (tys ! i)))"
    have e: "eval_expr enc ms1 (cg_size cg (tys ! i)) = Some (MV_U64 ?x)" using se[OF i] i by (simp add: svals_def)
    from eval_expr_has_ty[OF venc e] obtain cty where "val_has_ty (MV_U64 ?x) cty" by blast
    then have "val_has_ty (MV_U64 ?x) CTy_U64" by (cases cty) simp_all
    then show "val_has_ty (svals ! i) CTy_U64" using i by (simp add: svals_def)
  qed
  have sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))" by (simp add: svals_def)
  \<comment> \<open>the arguments of the MS_Call\<close>
  have e2: "eval_exprs enc ms1 (map (cg_size cg) tys) = Some svals"
    by (rule eval_exprs_nth) (use ls se in simp_all)
  have e3: "eval_exprs enc ms1 (map snd argsL) = Some avals"
    by (rule eval_exprs_nth) (use la lenL alen av in simp_all)
  have ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some (rvals @ svals @ avals)"
    by (intro eval_exprs_append rv[OF x1] e2 e3)
  \<comment> \<open>the return buffer, seen from the call\<close>
  have rbuf1: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> ?F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
  proof
    assume "ret_kind (FI_ReturnType info) = RK_Buf"
    with rbuf obtain b where rvb: "rvals = [MV_Ptr (MP_Addr b 0)]" and Rb: "R = Some (b, 0)"
      and bd: "b < MM_Next (MS_Mem msd)" and bf: "b \<notin> FM_Foot fm"
      and pr: "ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                 (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
      by blast
    have b1: "b < MM_Next (MS_Mem ms1)" using bd mext_next[OF x1] by simp
    have bn: "b \<notin> ?F1" using bf bd by (simp add: new_blocks_def)
    have "fmlookup (MM_Blocks (MS_Mem ms1)) b = fmlookup (MM_Blocks (MS_Mem msd)) b" by (rule mextw_below[OF x1 bd])
    then have pr1: "ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                 (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
      using pr by (simp add: ptr_range_ok_def)
    show "\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> ?F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
      using rvb Rb b1 bn pr1 by blast
  qed
  have args': "\<forall>i < ?n. \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (?ps ! i))))
                 \<and> arg_ok ?F1 st ms1 (fst (?ps ! i)) Var e (apply_subst subst (fst (?ps ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
  proof (intro allI impI)
    fix i assume i: "i < ?n"
    then have ia: "i < length args" using alen by simp
    have vt: "value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (?ps ! i))))"
      by (rule fr_term_typed(1)[OF fr aty[rule_format, OF ia] evs[rule_format, OF ia]])
    show "\<exists>e. value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (?ps ! i))))
                 \<and> arg_ok ?F1 st ms1 (fst (?ps ! i)) Var e (apply_subst subst (fst (?ps ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
      using vt oki[OF i] av[OF i] by blast
  qed
  from call_run_pure[OF SS cf body fr1 ginfo tylen tywk tcp trt cok allvar F1 F1b rt ls la svt avt sv subst
         rbuf1 rnone lvs args' ifn ifl ifv lrr fold xb]
  obtain ms2 retv where call: "calls ctx ms1 f (rvals @ svals @ avals) ms2 retv"
    and rest: "MS_Globals ms2 = MS_Globals ms1 \<and> MS_Locals ms2 = MS_Locals ms1 \<and> MS_Stack ms2 = MS_Stack ms1
       \<and> MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2) \<and> mem_wf (MS_Mem ms2) \<and> IS_World post = MS_World ms2
       \<and> (\<forall>b < MM_Next (MS_Mem ms1). (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b)
       \<and> (\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None)
       \<and> (case ret_kind (FI_ReturnType info) of
            RK_Scalar cty \<Rightarrow> (\<exists>mv. retv = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
          | RK_Unit \<Rightarrow> retv = None
          | RK_Buf \<Rightarrow> retv = None
              \<and> (\<exists>r bs mem0. R = Some r
                    \<and> mem_read (MS_Mem ms2) (region_ptr r)
                         (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))) = Some bs
                    \<and> rep_val genv enc hmap mem0 (ity st (apply_subst subst (FI_ReturnType info))) v bs))"
    by blast
  show ?thesis
    by (intro exI[of _ ms1] exI[of _ "rvals @ svals @ avals"] exI[of _ ms2] exI[of _ retv])
       (rule conjI[OF run1] conjI[OF x1] conjI[OF nm1] conjI[OF ev] conjI[OF call] rest)+
qed

end

end
