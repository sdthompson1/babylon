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
   result variable, up to the MS_Call: the arguments' statements run to
   ms1, and the arguments of the MS_Call evaluate there, to the values
   rvals of the expressions retArgs (which the declaration gave), the sizes
   svals of the type arguments and the arguments avals. This part does not
   depend on the callee. *)
lemma call_mid_args:
  fixes st :: "'w InterpState" and msd :: "'w MState" and R :: "Region option"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm"
    and fr: "frame_rel cg fm st msd" and nm: "names_ok msd s1"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and sza: "\<forall>t \<in> set args. term_szok cg st t" and szt: "\<forall>ty \<in> set tys. szok st ty"
    and lm: "cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s')"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rv: "\<forall>ms'. mext msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some rvals"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem msd)
                      \<and> b \<notin> FM_Foot fm
                      \<and> ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and lvs: "length vs = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
  shows "\<exists>ms1 svals avals. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
       \<and> names_ok ms1 s'
       \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some (rvals @ svals @ avals)
       \<and> frame_rel cg fm st ms1
       \<and> length svals = length tys \<and> length avals = length (FI_TmArgs info)
       \<and> (\<forall>i < length svals. val_has_ty (svals ! i) CTy_U64)
       \<and> (\<forall>i < length avals. val_has_ty (avals ! i)
               (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))))
       \<and> (\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i)))))
       \<and> (ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
             (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1)
                  \<and> b \<notin> FM_Foot fm \<union> new_blocks msd ms1
                  \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                       (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))))
       \<and> (\<forall>i < length (FI_TmArgs info). \<exists>e.
             value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
             \<and> arg_ok (FM_Foot fm \<union> new_blocks msd ms1) st ms1 (fst (FI_TmArgs info ! i)) Var e
                  (apply_subst subst (fst (FI_TmArgs info ! i))) (vs ! i)
             \<and> eval_expr enc ms1 e = Some (avals ! i))"
proof -
  let ?env = "CG_TyEnv cg"
  let ?ps = "FI_TmArgs info"
  let ?n = "length ?ps"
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
    by (intro eval_exprs_append rv[rule_format, OF x1] e2 e3)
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
  show ?thesis
    by (rule exI[of _ ms1], rule exI[of _ svals], rule exI[of _ avals])
       (rule conjI[OF run1] conjI[OF x1] conjI[OF nm1] conjI[OF ev] conjI[OF fr1] conjI[OF ls] conjI[OF la]
             conjI[OF svt] conjI[OF avt] conjI[OF sv] conjI[OF rbuf1] args')+
qed

(* The arguments and the MS_Call of a function without ref parameters, for
   the world w that Core has after the call and the value v that it
   returns: from every state msd after the declaration of the return buffer
   or of the result variable (the values rvals of the expressions retArgs,
   and the return region R, are what the declaration gave), the arguments'
   statements run to a state ms1, the arguments of the MS_Call evaluate
   there, and the call runs to a state ms2 with call_done (SimCallStep.thy).
   It is what the end of the claim needs of the callee (call_sim_tail), for
   a function with a body (call_mid_pure) and for an extern function
   (call_mid_extern, SimCallExtern.thy). *)
definition call_mid_ok :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> string \<Rightarrow> CoreType list \<Rightarrow> CoreTerm list
                           \<Rightarrow> FunInfo \<Rightarrow> CGState \<Rightarrow> 'w \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "call_mid_ok cg fm st f tys args info s' w v \<longleftrightarrow>
     (\<forall>(msd :: 'w MState) s1 argsL retArgs rvals R.
        cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s') \<longrightarrow>
        frame_rel cg fm st msd \<longrightarrow> names_ok msd s1 \<longrightarrow>
        (\<forall>ms'. mext msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some rvals) \<longrightarrow>
        list_all2 val_has_ty rvals (map snd (ret_params info)) \<longrightarrow>
        (ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
           (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem msd)
                \<and> b \<notin> FM_Foot fm
                \<and> ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                     (gsz genv enc (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys))
                                                         (FI_ReturnType info)))))) \<longrightarrow>
        (ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None) \<longrightarrow>
        (\<exists>ms1 vals ms2 retv. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
            \<and> names_ok ms1 s'
            \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals
            \<and> calls ctx ms1 f vals ms2 retv
            \<and> call_done st (FI_ReturnType info)
                  (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) R w v ms1 ms2 retv))"

lemma call_mid_okD:
  fixes st :: "'w InterpState" and msd :: "'w MState"
  assumes "call_mid_ok cg fm st f tys args info s' w v"
    and "cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s')"
    and "frame_rel cg fm st msd" and "names_ok msd s1"
    and "\<forall>ms'. mext msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some rvals"
    and "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
           (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem msd)
                \<and> b \<notin> FM_Foot fm
                \<and> ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                     (gsz genv enc (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys))
                                                         (FI_ReturnType info)))))"
    and "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
  obtains ms1 vals ms2 retv where "runs ctx msd (concat (map fst argsL)) ms1 MO_Normal" and "mext msd ms1"
    and "names_ok ms1 s'"
    and "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals"
    and "calls ctx ms1 f vals ms2 retv"
    and "call_done st (FI_ReturnType info)
           (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) R w v ms1 ms2 retv"
proof -
  note H = assms(1)[unfolded call_mid_ok_def, THEN spec[where x = msd], THEN spec[where x = s1],
                    THEN spec[where x = argsL], THEN spec[where x = retArgs], THEN spec[where x = rvals],
                    THEN spec[where x = R]]
  from H[THEN mp, OF assms(2), THEN mp, OF assms(3), THEN mp, OF assms(4), THEN mp, OF assms(5),
         THEN mp, OF assms(6), THEN mp, OF assms(7), THEN mp, OF assms(8)]
  show thesis using that by blast
qed

(* For a function with a body (call_run_pure). *)
lemma call_mid_pure:
  fixes st stn post :: "'w InterpState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and SS: "\<And>stmts. stmts_sim k stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and sza: "\<forall>t \<in> set args. term_szok cg st t" and szt: "\<forall>ty \<in> set tys. szok st ty"
    and cok: "callok st (f, tys)"
    and lvs: "length vs = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length ifargs. fst (snd (ifargs ! i)) = Var"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and xb: "interp_statement_list d k stn body = Inr (Return post v)"
    and nl: "\<not> scope_leaks st post"
    and c1: "\<forall>a < length (IS_Store st). IS_Store post ! a = IS_Store stn ! a"
  shows "call_mid_ok cg fm st f tys args info s' (IS_World post) v"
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
  have F1: "FM_Foot fm \<subseteq> FM_Foot fm \<union> new_blocks msd ms1" by blast
  have F1b: "FM_Foot fm \<union> new_blocks msd ms1 \<subseteq> {..<MM_Next (MS_Mem ms1)}" by (rule foot_new_below[OF fr x1])
  from call_run_pure[OF SS cf body fr1 ginfo tylen tywk tcp trt cok allvar F1 F1b rt ls la svt avt sv refl
         rbuf1 rnone lvs args' ifn ifl ifv lrr fold xb nl c1]
  obtain ms2 retv where call: "calls ctx ms1 f (rvals @ svals @ avals) ms2 retv"
    and dn: "call_done st (FI_ReturnType info) (apply_subst ?subst (FI_ReturnType info)) R (IS_World post) v
               ms1 ms2 retv"
    by blast
  show "\<exists>ms1 vals ms2 retv. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
            \<and> names_ok ms1 s'
            \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals
            \<and> calls ctx ms1 f vals ms2 retv
            \<and> call_done st (FI_ReturnType info)
                  (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) R
                  (IS_World post) v ms1 ms2 retv"
    using run1 x1 nm1 ev call dn by blast
qed


section \<open>The claim\<close>

(* The end of the claim, for both kinds of function: the declaration of the
   return buffer or of the result variable, the arguments and the MS_Call
   (call_mid_ok), the frame clause and the result. Core's side gave the
   world w after the call and the value v, which has the instantiated
   return type and is not allocated (R4). When the simulation is tight,
   every block that is new and live is on the stack list (the return
   buffer or the result variable, and what the arguments declared). *)
lemma call_sim_tail:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes low: "lower_call cg f tys args s = Inr ((S, res), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys"
    and szr: "szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
    and vt: "value_has_type genv v
               (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))"
    and na: "\<not> is_allocated (IS_ExternAlloc st) v"
    and mid: "call_mid_ok cg fm st f tys args info s' w v"
  shows "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame {} {} ms ms' \<and> w = MS_World ms'
              \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> (tight \<longrightarrow> new_on_stack ms ms')"
proof -
  let ?env = "CG_TyEnv cg"
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  let ?rty = "FI_ReturnType info"
  let ?irty = "apply_subst ?subst ?rty"
  let ?b = "MM_Next (MS_Mem ms)"
  have lens: "length args = length (FI_TmArgs info)" "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded ?env) tys"
    using cat unfolding call_args_typed_def by simp_all
  note wf = fr_mem_wf[OF fr]
  have wkr: "is_well_kinded ?env ?irty" by (rule call_ret_well_kinded[OF fr info tywk lens(2)])
  have cpr: "is_complete_type (ity st ?irty)" by (rule call_ret_complete[OF fr info tcp])
  \<comment> \<open>the lowering\<close>
  have cl: "cg_lift (CG_Fun cg) (''unknown function '' @ f) (fmlookup (TE_Functions ?env) f) s = Inr (info, s)"
    using info by (simp add: cg_lift_Inr)
  let ?retK = "(case ret_kind ?rty of
           RK_Scalar cty \<Rightarrow> cg_bind (fresh_name (CG_Fun cg) ''call'') (\<lambda>x. cg_return ([MS_DeclScalar x cty], [], Some x, CR_Scalar (ME_Var x)))
         | RK_Unit \<Rightarrow> cg_return ([], [], None, CR_Unit)
         | RK_Buf \<Rightarrow> cg_bind (fresh_name (CG_Fun cg) ''ret'')
               (\<lambda>r. cg_return ([MS_DeclBuf r (buf_size (cg_size cg ?irty))], [ME_AddrOf r], None, CR_Place (ME_AddrOf r))))"
  have unf: "lower_call cg f tys args s =
      cg_bind ?retK (\<lambda>(Sret, retArgs, xopt, res).
      cg_bind (cg_mapM (lower_arg cg) (zip args (FI_TmArgs info))) (\<lambda>argsL.
      cg_return (Sret @ concat (map fst argsL) @ [MS_Call xopt f (retArgs @ map (cg_size cg) tys @ map snd argsL)], res))) s"
    unfolding lower_call.simps cg_bind_def cl by (simp add: lens cg_return_def Let_def)
  from low[unfolded unf] obtain r1 s1 where rk': "?retK s = Inr (r1, s1)"
    and k1: "(\<lambda>(Sret, retArgs, xopt, res). cg_bind (cg_mapM (lower_arg cg) (zip args (FI_TmArgs info))) (\<lambda>argsL.
      cg_return (Sret @ concat (map fst argsL) @ [MS_Call xopt f (retArgs @ map (cg_size cg) tys @ map snd argsL)], res))) r1 s1 = Inr ((S, res), s')"
    by (rule cg_bind_InrE)
  obtain Sret retArgs xopt res1 where r1: "r1 = (Sret, retArgs, xopt, res1)" by (rule prod_cases4)
  have rk: "?retK s = Inr ((Sret, retArgs, xopt, res1), s1)" using rk' r1 by simp
  from k1[unfolded r1 case_prod_conv] obtain argsL s2 where
    lm0: "cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s2)"
    and k2: "cg_return (Sret @ concat (map fst argsL) @ [MS_Call xopt f (retArgs @ map (cg_size cg) tys @ map snd argsL)], res1) s2 = Inr ((S, res), s')"
    by (rule cg_bind_InrE)
  from k2 have S: "S = Sret @ concat (map fst argsL) @ [MS_Call xopt f (retArgs @ map (cg_size cg) tys @ map snd argsL)]"
    and res: "res = res1" and s2: "s' = s2" by (auto simp: cg_return_def)
  note lm = lm0[folded s2]
  show ?thesis
  proof (cases "ret_kind ?rty")
    case RK_Unit
    \<comment> \<open>nothing is declared and nothing comes back\<close>
    have eq: "Sret = []" "retArgs = []" "xopt = None" "res1 = CR_Unit" "s1 = s"
      using rk unfolding RK_Unit RetKind.case by (auto simp: cg_return_def)
    have rt: "list_all2 val_has_ty [] (map snd (ret_params info))" using RK_Unit by (simp add: ret_params_other)
    have rv0: "\<forall>ms' :: 'w MState. mext ms ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some []"
      by (simp add: eq(2))
    have rb0: "ret_kind ?rty = RK_Buf \<longrightarrow>
                 (\<exists>b. [] = [MV_Ptr (MP_Addr b 0)] \<and> (None :: Region option) = Some (b, 0)
                      \<and> b < MM_Next (MS_Mem ms) \<and> b \<notin> FM_Foot fm
                      \<and> ptr_range_ok (MS_Mem ms) (MP_Addr b 0) (gsz genv enc (ity st ?irty)))"
      using RK_Unit by simp
    have rn0: "ret_kind ?rty \<noteq> RK_Buf \<longrightarrow> (None :: Region option) = None" by simp
    from call_mid_okD[OF mid lm fr nm[folded eq(5)] rv0 rt rb0 rn0]
    obtain ms1 vals ms2 retv where run1: "runs ctx ms (concat (map fst argsL)) ms1 MO_Normal"
      and x1: "mext ms ms1" and nm1: "names_ok ms1 s'"
      and ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals"
      and cl2: "calls ctx ms1 f vals ms2 retv"
      and dn: "call_done st ?rty ?irty (None :: Region option) w v ms1 ms2 retv"
      by blast
    note gl2 = call_doneD(1)[OF dn] and lc2 = call_doneD(2)[OF dn] and stk2 = call_doneD(3)[OF dn]
      and nx2 = call_doneD(4)[OF dn] and wf2 = call_doneD(5)[OF dn] and wd2 = call_doneD(6)[OF dn]
      and same = call_doneD(7)[OF dn] and stays = call_doneD(8)[OF dn] and retv = call_doneD(9)[OF dn]
    have lv2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms1" by (rule lookup_var_cong[OF lc2 gl2])
    have r1c: "runs1 ctx ms1 (MS_Call None f (retArgs @ map (cg_size cg) tys @ map snd argsL)) ms2 MO_Normal"
      by (rule runs1_Call_None[OF _ cl2]) (simp add: ctx_enc ev)
    have run: "runs ctx ms S ms2 MO_Normal"
      unfolding S eq(1,3) using runs_append[OF run1 runs_single[OF r1c[unfolded eq(3)]]] by simp
    have nm2: "names_ok ms2 s'" by (rule names_ok_cong[OF nm1 lv2])
    have same': "\<forall>b < ?b. fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
      using same mext_next[OF x1] by auto
    have ef: "ext_frame {} {} ms ms2" by (rule ext_frame_call[OF x1 wf gl2 lc2 stk2 nx2 wf2 same' stays])
    have irty: "?irty = CoreTy_Record []" unfolding ret_kind_UnitD[OF RK_Unit] by simp
    have vu: "v = CV_Record []" using vt unfolding irty by (cases v) (auto split: CoreType.splits)
    have cr: "call_res_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms ms2 ?rty ?irty res v"
      unfolding call_res_ok_def RK_Unit res eq(4) using vu by simp
    have nos: "tight \<longrightarrow> new_on_stack ms ms2" by (intro impI, rule call_done_new[OF dn x1]) simp_all
    show ?thesis using run nm2 ef wd2 cr nos by (intro exI[of _ ms2]) simp
  next
    case RK_Buf
    \<comment> \<open>the return buffer is declared; the callee writes the value into it\<close>
    from rk[unfolded RK_Buf RetKind.case] obtain r where fn: "fresh_name (CG_Fun cg) ''ret'' s = Inr (r, s1)"
      and eq: "Sret = [MS_DeclBuf r (buf_size (cg_size cg ?irty))]" "retArgs = [ME_AddrOf r]" "xopt = None"
              "res1 = CR_Place (ME_AddrOf r)"
      by (auto simp: cg_return_def elim!: cg_bind_InrE)
    note fnf = fresh_name_Inr[OF fn]
    have fresh: "MiniCSemantics.lookup_var ms r = None" by (rule names_ok_fresh[OF nm fnf(1)])
    have esz: "eval_expr enc ms (cg_size cg ?irty) = Some (MV_U64 (int (gsz genv enc (ity st ?irty))))"
      by (rule eval_cg_size(1)[OF fr wkr szr])
    from eval_buf_size[OF esz gsz_fits[OF szr]] obtain n where
      bs: "eval_size enc ms (buf_size (cg_size cg ?irty)) = Some n" and nz: "n \<noteq> 0"
      and le: "gsz genv enc (ity st ?irty) \<le> n" by blast
    let ?msd = "declare_var ms r MVar_Buf n"
    have rund: "runs ctx ms Sret ?msd MO_Normal"
      unfolding eq(1) by (rule runs_decl_buf(1)[OF fresh _ nz]) (simp add: ctx_enc bs)
    have xd: "mext ms ?msd" by (rule mext_declare[OF fresh])
    have nmd: "names_ok ?msd s1" by (rule names_ok_declare[OF nm fnf(2)])
    have frd: "frame_rel cg fm st ?msd" by (rule frame_rel_mext[OF fr xd])
    have lkd: "MiniCSemantics.lookup_var ?msd r = Some (MVar_Buf ?b)" by (simp add: lookup_var_declare)
    have blkd: "fmlookup (MM_Blocks (MS_Mem ?msd)) ?b = Some (replicate n MB_Undef)" by (rule declare_var_block)
    have nxd: "MM_Next (MS_Mem ?msd) = Suc ?b" by simp
    have bfoot: "?b \<notin> FM_Foot fm" using fr_foot_below[OF fr] by auto
    have rv: "\<forall>ms' :: 'w MState. mext ?msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some [MV_Ptr (MP_Addr ?b 0)]"
    proof (intro allI impI)
      fix ms' :: "'w MState" assume "mext ?msd ms'"
      from mextw_var[OF this lkd] show "eval_exprs enc ms' retArgs = Some [MV_Ptr (MP_Addr ?b 0)]"
        unfolding eq(2) by simp
    qed
    have rt: "list_all2 val_has_ty [MV_Ptr (MP_Addr ?b 0)] (map snd (ret_params info))" using RK_Buf by simp
    have rbuf: "ret_kind ?rty = RK_Buf \<longrightarrow>
                 (\<exists>b. [MV_Ptr (MP_Addr ?b 0)] = [MV_Ptr (MP_Addr b 0)] \<and> Some (?b, 0 :: nat) = Some (b, 0)
                      \<and> b < MM_Next (MS_Mem ?msd) \<and> b \<notin> FM_Foot fm
                      \<and> ptr_range_ok (MS_Mem ?msd) (MP_Addr b 0) (gsz genv enc (ity st ?irty)))"
      using bfoot le blkd by (intro impI exI[of _ ?b]) (simp add: ptr_range_ok_def)
    have rnone: "ret_kind ?rty \<noteq> RK_Buf \<longrightarrow> Some (?b, 0 :: nat) = None" using RK_Buf by simp
    from call_mid_okD[OF mid lm frd nmd rv rt rbuf rnone]
    obtain ms1 vals ms2 retv where run1: "runs ctx ?msd (concat (map fst argsL)) ms1 MO_Normal"
      and x1: "mext ?msd ms1" and nm1: "names_ok ms1 s'"
      and ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals"
      and cl2: "calls ctx ms1 f vals ms2 retv"
      and dn: "call_done st ?rty ?irty (Some (?b, 0 :: nat)) w v ms1 ms2 retv"
      by blast
    note gl2 = call_doneD(1)[OF dn] and lc2 = call_doneD(2)[OF dn] and stk2 = call_doneD(3)[OF dn]
      and nx2 = call_doneD(4)[OF dn] and wf2 = call_doneD(5)[OF dn] and wd2 = call_doneD(6)[OF dn]
      and same = call_doneD(7)[OF dn] and stays = call_doneD(8)[OF dn] and retv = call_doneD(9)[OF dn]
    have x: "mext ms ms1" by (rule mext_trans[OF xd x1])
    have lv2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms1" by (rule lookup_var_cong[OF lc2 gl2])
    have r1c: "runs1 ctx ms1 (MS_Call None f (retArgs @ map (cg_size cg) tys @ map snd argsL)) ms2 MO_Normal"
      by (rule runs1_Call_None[OF _ cl2]) (simp add: ctx_enc ev)
    have run: "runs ctx ms S ms2 MO_Normal"
      unfolding S eq(3) by (rule runs_append[OF rund runs_append[OF run1 runs_single[OF r1c]]])
    have nm2: "names_ok ms2 s'" by (rule names_ok_cong[OF nm1 lv2])
    have same': "\<forall>b < ?b. fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
      using same mext_next[OF x] by auto
    have ef: "ext_frame {} {} ms ms2" by (rule ext_frame_call[OF x wf gl2 lc2 stk2 nx2 wf2 same' stays])
    \<comment> \<open>the value in the buffer\<close>
    from retv RK_Buf obtain bs mem0 where
      rd: "mem_read (MS_Mem ms2) (MP_Addr ?b 0) (gsz genv enc (ity st ?irty)) = Some bs"
      and rep0: "rep_val genv enc hmap mem0 (ity st ?irty) v bs"
      by (auto simp: region_ptr_def)
    have reach0: "reach_blocks genv enc mem0 (ity st ?irty) v bs = {}"
      by (rule unallocated_reach_empty[OF venc genv_wf rep0 vt cpr na])
    have rep2: "rep_val genv enc hmap (MS_Mem ms2) (ity st ?irty) v bs"
      by (rule rep_val_frame[OF venc rep0]) (simp add: blocks_agree_def reach0)
    have reach2: "reach_blocks genv enc (MS_Mem ms2) (ity st ?irty) v bs = {}"
      by (rule unallocated_reach_empty[OF venc genv_wf rep2 vt cpr na])
    have bnew: "?b \<in> new_blocks ms ms2" using mext_next[OF x1] nx2 by (simp add: new_blocks_def)
    have va: "val_at (new_blocks ms ms2) ms2 (MP_Addr ?b 0) (ity st ?irty) v"
      by (rule val_atI[OF _ rd rep2]) (simp_all add: bnew reach2)
    have lk2: "MiniCSemantics.lookup_var ms2 r = Some (MVar_Buf ?b)" unfolding lv2 by (rule mextw_var[OF x1 lkd])
    have e2: "eval_expr enc ms2 (ME_AddrOf r) = Some (MV_Ptr (MP_Addr ?b 0))" using lk2 by simp
    have cr: "call_res_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms ms2 ?rty ?irty res v"
      unfolding call_res_ok_def RK_Buf res eq(4) using stable_AddrOf[OF lk2] e2 va by auto
    have blk1: "fmlookup (MM_Blocks (MS_Mem ms1)) ?b \<noteq> None" using mextw_below[OF x1, of ?b] blkd by simp
    have nos: "tight \<longrightarrow> new_on_stack ms ms2" by (intro impI, rule call_done_new[OF dn x]) (use blk1 in auto)
    show ?thesis using run nm2 ef wd2 cr nos by (intro exI[of _ ms2]) simp
  next
    case (RK_Scalar cty)
    \<comment> \<open>the result variable is declared; the MS_Call stores the returned value in it\<close>
    from rk[unfolded RK_Scalar RetKind.case] obtain x where fn: "fresh_name (CG_Fun cg) ''call'' s = Inr (x, s1)"
      and eq: "Sret = [MS_DeclScalar x cty]" "retArgs = []" "xopt = Some x" "res1 = CR_Scalar (ME_Var x)"
      by (auto simp: cg_return_def elim!: cg_bind_InrE)
    note fnf = fresh_name_Inr[OF fn]
    have fresh: "MiniCSemantics.lookup_var ms x = None" by (rule names_ok_fresh[OF nm fnf(1)])
    let ?msd = "declare_var ms x (MVar_Scalar cty) (ty_width enc cty)"
    have rund: "runs ctx ms Sret ?msd MO_Normal"
      unfolding eq(1) using runs_single[OF runs1_DeclScalar[of ctx ms x cty]] by (simp add: ctx_enc)
    have xd: "mext ms ?msd" by (rule mext_declare[OF fresh])
    have nmd: "names_ok ?msd s1" by (rule names_ok_declare[OF nm fnf(2)])
    have frd: "frame_rel cg fm st ?msd" by (rule frame_rel_mext[OF fr xd])
    have lkd: "MiniCSemantics.lookup_var ?msd x = Some (MVar_Scalar cty ?b)" by (simp add: lookup_var_declare)
    have blkd: "fmlookup (MM_Blocks (MS_Mem ?msd)) ?b = Some (replicate (ty_width enc cty) MB_Undef)"
      by (rule declare_var_block)
    have rt: "list_all2 val_has_ty [] (map snd (ret_params info))" using RK_Scalar by (simp add: ret_params_other)
    have rv0: "\<forall>ms' :: 'w MState. mext ?msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some []"
      by (simp add: eq(2))
    have rb0: "ret_kind ?rty = RK_Buf \<longrightarrow>
                 (\<exists>b. [] = [MV_Ptr (MP_Addr b 0)] \<and> (None :: Region option) = Some (b, 0)
                      \<and> b < MM_Next (MS_Mem ?msd) \<and> b \<notin> FM_Foot fm
                      \<and> ptr_range_ok (MS_Mem ?msd) (MP_Addr b 0) (gsz genv enc (ity st ?irty)))"
      using RK_Scalar by simp
    have rn0: "ret_kind ?rty \<noteq> RK_Buf \<longrightarrow> (None :: Region option) = None" by simp
    from call_mid_okD[OF mid lm frd nmd rv0 rt rb0 rn0]
    obtain ms1 vals ms2 retv where run1: "runs ctx ?msd (concat (map fst argsL)) ms1 MO_Normal"
      and x1: "mext ?msd ms1" and nm1: "names_ok ms1 s'"
      and ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals"
      and cl2': "calls ctx ms1 f vals ms2 retv"
      and dn: "call_done st ?rty ?irty (None :: Region option) w v ms1 ms2 retv"
      by blast
    note gl2 = call_doneD(1)[OF dn] and lc2 = call_doneD(2)[OF dn] and stk2 = call_doneD(3)[OF dn]
      and nx2 = call_doneD(4)[OF dn] and wf2 = call_doneD(5)[OF dn] and wd2 = call_doneD(6)[OF dn]
      and same = call_doneD(7)[OF dn] and stays = call_doneD(8)[OF dn] and retv = call_doneD(9)[OF dn]
    from retv[unfolded RK_Scalar] obtain mv where rve: "retv = Some mv"
      and sv: "scalar_val hmap v = Some mv" and ht: "val_has_ty mv cty"
      by auto
    note cl2 = cl2'[unfolded rve]
    have x: "mext ms ms1" by (rule mext_trans[OF xd x1])
    have b1: "?b < MM_Next (MS_Mem ms1)" using mext_next[OF x1] by simp
    have lv2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms1" by (rule lookup_var_cong[OF lc2 gl2])
    have lk2: "MiniCSemantics.lookup_var ms2 x = Some (MVar_Scalar cty ?b)" unfolding lv2 by (rule mextw_var[OF x1 lkd])
    have blk1: "fmlookup (MM_Blocks (MS_Mem ms1)) ?b = Some (replicate (ty_width enc cty) MB_Undef)"
      using mextw_below[OF x1, of ?b] blkd by simp
    have blk2: "fmlookup (MM_Blocks (MS_Mem ms2)) ?b = Some (replicate (ty_width enc cty) MB_Undef)"
      using same[rule_format, OF b1] blk1 by simp
    have rd: "mem_read (MS_Mem ms2) (MP_Addr ?b 0) (ty_width enc cty) = Some (replicate (ty_width enc cty) MB_Undef)"
      using blk2 by (simp add: mem_read_def)
    from mem_store_of_read[OF venc rd ht] obtain m' where
      sto: "mem_store enc (MS_Mem ms2) cty (MP_Addr ?b 0) mv = Some m'"
      and wr: "mem_write (MS_Mem ms2) (MP_Addr ?b 0) (encode_val enc mv) = Some m'" by blast
    let ?ms3 = "ms2 \<lparr> MS_Mem := m' \<rparr>"
    have av: "assign_var enc ms2 x mv = Some ?ms3" by (rule assign_var_I[OF lk2 sto])
    have r1c: "runs1 ctx ms1 (MS_Call (Some x) f (retArgs @ map (cg_size cg) tys @ map snd argsL)) ?ms3 MO_Normal"
      by (rule runs1_Call_Some[OF _ cl2]) (simp_all add: ctx_enc ev av)
    have run: "runs ctx ms S ?ms3 MO_Normal"
      unfolding S eq(3) by (rule runs_append[OF rund runs_append[OF run1 runs_single[OF r1c]]])
    have lv3: "MiniCSemantics.lookup_var ?ms3 = MiniCSemantics.lookup_var ms1"
      by (rule lookup_var_cong) (simp_all add: lc2 gl2)
    have nm3: "names_ok ?ms3 s'" by (rule names_ok_cong[OF nm1 lv3])
    have nx3: "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ?ms3)" using nx2 mem_write_next[OF wr] by simp
    have wf3: "mem_wf (MS_Mem ?ms3)" using mem_wf_write[OF wf2 wr] by simp
    have same3: "\<forall>b < ?b. fmlookup (MM_Blocks (MS_Mem ?ms3)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    proof (intro allI impI)
      fix b assume b: "b < ?b"
      then have "b < MM_Next (MS_Mem ms1)" using b1 by simp
      from same[rule_format, OF this] have "fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
        by simp
      moreover have "fmlookup (MM_Blocks m') b = fmlookup (MM_Blocks (MS_Mem ms2)) b"
        by (rule mem_write_lookup_other[OF wr]) (use b in simp)
      ultimately show "fmlookup (MM_Blocks (MS_Mem ?ms3)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b" by simp
    qed
    have stays3: "\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem ?ms3)) b \<noteq> None"
      using stays mem_write_block_live[OF wr] by simp
    have ef: "ext_frame {} {} ms ?ms3"
      by (rule ext_frame_call[OF x wf _ _ _ nx3 wf3 same3 stays3]) (simp_all add: gl2 lc2 stk2)
    have bnew: "?b \<in> FM_Foot fm \<union> new_blocks ms ?ms3" using b1 nx3 by (simp add: new_blocks_def)
    have ld: "mem_load enc (MS_Mem ?ms3) cty (MP_Addr ?b 0) = Some mv" using mem_load_mem_store[OF venc sto] by simp
    have vh: "var_holds (FM_Foot fm \<union> new_blocks ms ?ms3) ?ms3 x cty mv"
      unfolding var_holds_def using lk2 bnew ld lv3 lv2 by auto
    have cr: "call_res_ok (FM_Foot fm \<union> new_blocks ms ?ms3) st ms ?ms3 ?rty ?irty res v"
      unfolding call_res_ok_def RK_Scalar res eq(4) using var_holds_eval[OF vh] sv ht by auto
    have nos: "tight \<longrightarrow> new_on_stack ms ?ms3"
    proof
      assume tight
      then have "new_on_stack ms ms2" by (rule call_done_new[OF dn x, rotated]) simp
      then show "new_on_stack ms ?ms3" unfolding new_on_stack_def using mem_write_block_live[OF wr] by simp
    qed
    show ?thesis using run nm3 ef wd2 cr nos by (intro exI[of _ ?ms3]) simp
  qed
qed

(* call_sim for a function of the module that has a body, from the term,
   place and statement-list claims at the fuel below. *)
lemma call_sim_body:
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and SS: "\<And>stmts. stmts_sim k stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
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
  from call_core_pure[OF fr info cf body vars call] obtain ifargs rrs vs stn post where
    ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length ifargs. fst (snd (ifargs ! i)) = Var"
    and lrr: "length rrs = length (FI_TmArgs info)" and lvs: "length vs = length (FI_TmArgs info)"
    and alen: "length args = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and xb: "interp_statement_list d k stn body = Inr (Return post v)"
    and vp: "value_position st (Inr v) = Inr v" and st'eq: "st' = restore_scope st post"
    and nl: "\<not> scope_leaks st post"
    and c1: "\<forall>a < length (IS_Store st). IS_Store post ! a = IS_Store stn ! a"
    by (elim exE conjE)
  have wst: "IS_World st' = IS_World post" unfolding st'eq by simp
  have vt: "value_has_type genv v
              (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))"
    by (rule call_result_typed[OF fr info cat vars call])
  have na: "\<not> is_allocated (IS_ExternAlloc st) v"
    using vp fr_mode[OF fr] by (simp add: value_position_Inr_iff)
  \<comment> \<open>the arguments and the call\<close>
  have mid: "call_mid_ok cg fm st f tys args info s' (IS_World post) v"
    by (rule call_mid_pure[OF T PL SS cf body info cat tcp trt vars sza szt cok lvs evs ifn ifl ifv lrr fold xb
              nl c1])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame {} {} ms ms' \<and> IS_World st' = MS_World ms'
              \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> (tight \<longrightarrow> new_on_stack ms ms')"
    unfolding wst by (rule call_sim_tail[OF low fr nm info cat tcp szr vt na mid])
qed


section \<open>The step\<close>

(* The call claim at fuel n, for a function of the module that has a body,
   from the claims at every fuel below n. (The claim is the form without
   ref parameters, call_sim; the term step takes it as its assumption.)

   A function without a body is an extern function; its case is stage 6d,
   and stage 6e combines the two by cases on CF_Body. *)
theorem call_step:
  assumes T: "\<And>j tm. j < n \<Longrightarrow> term_sim j tm"
    and PL: "\<And>j tm. j < n \<Longrightarrow> place_sim j tm"
    and SS: "\<And>j stmts. j < n \<Longrightarrow> stmts_sim j stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
  shows "call_sim n f tys args"
proof (cases n)
  case 0
  show ?thesis unfolding 0 call_sim_def by simp
next
  case (Suc k)
  have k: "k < n" unfolding Suc by simp
  show ?thesis unfolding Suc by (rule call_sim_body[OF T[OF k] PL[OF k] SS[OF k] cf body])
qed

end

end
