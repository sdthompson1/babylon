theory SimCallStep
  imports SimCallRet
begin

(* ========================================================================== *)
(* Stage 6c: the call claim for a function with a body (no ref parameters)    *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* call_sim (SimClaims.thy) for a function of the module that has a body,
   from the term, place and statement-list claims at lower fuel. The proof
   follows the generated statements: the declaration of the return buffer
   or of the result variable, the arguments (call_args_sim), the MS_Call
   (call_run_pure: entering, the body by stmts_sim, leaving), and for a
   scalar result the store into the result variable. *)

section \<open>Lists of expressions\<close>

lemma eval_exprs_nth:
  assumes "length vs = length es" and "\<And>i. i < length es \<Longrightarrow> eval_expr enc ms (es ! i) = Some (vs ! i)"
  shows "eval_exprs enc ms es = Some vs"
  using assms
proof (induction es arbitrary: vs)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  from Cons.prems(1) obtain v vs' where vs: "vs = v # vs'" and len: "length vs' = length es"
    by (cases vs) auto
  have e: "eval_expr enc ms e = Some v" using Cons.prems(2)[of 0] vs by simp
  have "eval_exprs enc ms es = Some vs'"
  proof (rule Cons.IH[OF len])
    fix i assume "i < length es"
    then show "eval_expr enc ms (es ! i) = Some (vs' ! i)" using Cons.prems(2)[of "Suc i"] vs by simp
  qed
  with e show ?case unfolding vs by simp
qed

lemma eval_exprs_append:
  assumes "eval_exprs enc ms es1 = Some vs1" and "eval_exprs enc ms es2 = Some vs2"
  shows "eval_exprs enc ms (es1 @ es2) = Some (vs1 @ vs2)"
  using assms by (induction es1 arbitrary: vs1) (auto split: option.splits)


context codegen_sim
begin

section \<open>The frame clause of a call that wrote only new blocks\<close>

(* From the state ms before the call's statements, through the state ms1 at
   the MS_Call (a term extension of ms), to a state ms2 after it that has
   the variables and the stack list of ms1, every block older than ms as it
   was, and every block that was live at the call still live. *)
lemma ext_frame_call:
  fixes ms ms1 ms2 :: "'w MState"
  assumes x1: "mext ms ms1" and wf: "mem_wf (MS_Mem ms)"
    and gl: "MS_Globals ms2 = MS_Globals ms1" and lc: "MS_Locals ms2 = MS_Locals ms1"
    and stk: "MS_Stack ms2 = MS_Stack ms1"
    and nx: "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2)" and wf2: "mem_wf (MS_Mem ms2)"
    and same: "\<forall>b < MM_Next (MS_Mem ms). fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and stays: "\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None
                  \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
  shows "ext_frame {} {} ms ms2"
proof -
  have lv: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms1" by (rule lookup_var_cong[OF lc gl])
  have below: "fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms)) b" if "b < MM_Next (MS_Mem ms)" for b
    using same that mextw_below[OF x1 that] by simp
  have kept: "frame_kept {} {} (MS_Mem ms) (MS_Mem ms2)"
  proof (rule frame_keptI)
    fix b data assume lk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
    have "b < MM_Next (MS_Mem ms)" using wf lk unfolding mem_wf_def by blast
    from below[OF this] lk
    show "\<exists>data'. fmlookup (MM_Blocks (MS_Mem ms2)) b = Some data' \<and> length data' = length data
               \<and> (\<forall>k < length data.
                     (\<forall>ofs n. (MP_Addr b ofs, n) \<in> {} \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                     \<longrightarrow> data' ! k = data ! k)"
      by simp
  next
    fix b assume "b < MM_Next (MS_Mem ms)" and "fmlookup (MM_Blocks (MS_Mem ms)) b = None"
    then show "fmlookup (MM_Blocks (MS_Mem ms2)) b = None" using below by simp
  qed
  from x1 obtain new where st1: "MS_Stack ms1 = new @ MS_Stack ms" and dn: "distinct new"
    and nw: "\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms1)
                \<and> fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
    unfolding mextwt_def by blast
  have stack: "\<exists>new. MS_Stack ms2 = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms2)
                \<and> fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None)"
    using st1 dn nw stays nx unfolding stk by (intro exI[of _ new]) fastforce
  show ?thesis
    unfolding ext_frame_def
  proof (intro conjI)
    show "MS_Globals ms2 = MS_Globals ms" using gl mextw_globals[OF x1] by simp
    show "vars_le ms ms2" using mextw_vars[OF x1] unfolding vars_le_def lv .
    show "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms2)" using mext_next[OF x1] nx by simp
    show "frame_kept {} {} (MS_Mem ms) (MS_Mem ms2)" by (rule kept)
    show "\<exists>new. MS_Stack ms2 = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms2)
                \<and> fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None)"
      by (rule stack)
    show "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ms2)" using wf2 by simp
  qed
qed


section \<open>The sizes in the callee's body\<close>

(* The size hypothesis of the body's claim: every type of the body fits at
   the callee's sizes and every call site in it respects the bound of its
   callee, because the callee's sizes are within its static bound
   (sizes_rel at entry: the dynamic size bound of DESIGN.md section 3.2). *)
lemma callee_szok:
  fixes stn :: "'w InterpState"
  assumes cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)"
    and frn: "frame_rel (fun_cg m f cf info) fmn stn ms0" and fn: "FM_Fun fmn = f"
    and ta: "\<And>v. v \<notin> set (FI_TyArgs info) \<Longrightarrow> fmlookup (IS_TyArgs stn) v = None"
  shows "stmts_szok (fun_cg m f cf info) stn body"
proof -
  have tvs: "TE_TypeVars (CG_TyEnv (fun_cg m f cf info)) = fset_of_list (FI_TyArgs info)"
    unfolding par_cg_full[OF len, symmetric] by (simp add: par_env_tvs)
  have bnd: "asz stn v \<le> fun_bound P m f v" for v
  proof (cases "v \<in> set (FI_TyArgs info)")
    case True
    then have "v |\<in>| TE_TypeVars (CG_TyEnv (fun_cg m f cf info))" unfolding tvs by (simp add: fset_of_list.rep_eq)
    with fr_sizes[OF frn] show ?thesis unfolding sizes_rel_def fn by blast
  next
    case False
    from ta[OF this] show ?thesis by (simp add: asz_def type_subst_sizes_def)
  qed
  have "check_fun_sizes P m f = None" by (rule sizeable_parts(5)[OF sizeable]) (simp add: cf)
  then obtain ftys where ft: "fun_types m f = Some ftys"
    by (auto simp: check_fun_sizes_def split: option.splits)
  then have "\<exists>btys. stmts_types (module_body_env_for genv (CF_Args cf) info) body = Some btys
                \<and> set btys \<subseteq> set ftys"
    unfolding fun_types_def by (auto simp: cf info body Let_def)
  then obtain btys where bt: "stmts_types (module_body_env_for genv (CF_Args cf) info) body = Some btys"
    and sub: "set btys \<subseteq> set ftys"
    by blast
  have fits: "szok stn ty" if "ty \<in> set btys" for ty
    unfolding szok_def
    by (rule sizeable_fun_type_fits[OF sizeable _ ft _ bnd ptr_le]) (use that sub cf in auto)
  have calls: "callok stn c" if c: "c \<in> set (stmts_calls body)" for c
    unfolding callok_def
  proof (intro allI impI)
    fix info' i
    assume i': "fmlookup (TE_Functions genv) (fst c) = Some info'" and i1: "i < length (snd c)"
      and i2: "i < length (FI_TyArgs info')"
    have mem: "(fst c, snd c) \<in> set (fun_calls m f)" unfolding fun_calls_body[OF cf body] using c by simp
    show "type_size genv (enc_ptr_size enc) (asz stn) (snd c ! i) \<le> fun_bound P m (fst c) (FI_TyArgs info' ! i)"
      by (rule sizeable_call_bound[OF sizeable mem i' fun_tyargs_distinct[OF i'] i2 i1 bnd ptr_le])
  qed
  show ?thesis unfolding stmts_szok_def fun_cg_def using bt fits calls by auto
qed


section \<open>The MS_Call\<close>

(* What the MS_Call of a function without ref parameters has done, from the
   state ms1 in which its arguments were evaluated to the state ms2 after
   it: the variables and the stack list are those of ms1, no block number
   is reused, the world is w, every block that is older than the call is as
   it was, except the block of the return region R, and the result v is
   the returned scalar or is represented in the return region. When the
   simulation is tight, no block that the call made is live after it. It
   is the same for a function with a body (call_run_pure) and for an
   extern function (call_run_extern, SimCallExtern.thy). *)
definition call_done :: "'w InterpState \<Rightarrow> CoreType \<Rightarrow> CoreType \<Rightarrow> Region option \<Rightarrow> 'w \<Rightarrow> CoreValue
                         \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> MVal option \<Rightarrow> bool" where
  "call_done st rty irty R w v ms1 ms2 retv \<longleftrightarrow>
     MS_Globals ms2 = MS_Globals ms1 \<and> MS_Locals ms2 = MS_Locals ms1 \<and> MS_Stack ms2 = MS_Stack ms1
     \<and> MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2) \<and> mem_wf (MS_Mem ms2) \<and> w = MS_World ms2
     \<and> (\<forall>b < MM_Next (MS_Mem ms1). (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
           fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b)
     \<and> (\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow>
           fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None)
     \<and> (case ret_kind rty of
          RK_Scalar cty \<Rightarrow> (\<exists>mv. retv = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
        | RK_Unit \<Rightarrow> retv = None
        | RK_Buf \<Rightarrow> retv = None
            \<and> (\<exists>r bs mem0. R = Some r
                  \<and> mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity st irty)) = Some bs
                  \<and> rep_val genv enc hmap mem0 (ity st irty) v bs))
     \<and> (tight \<longrightarrow> (\<forall>b. MM_Next (MS_Mem ms1) \<le> b \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ms2)) b = None))"

lemma call_doneD:
  assumes "call_done st rty irty R w v ms1 ms2 retv"
  shows "MS_Globals ms2 = MS_Globals ms1" and "MS_Locals ms2 = MS_Locals ms1" and "MS_Stack ms2 = MS_Stack ms1"
    and "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2)" and "mem_wf (MS_Mem ms2)" and "w = MS_World ms2"
    and "\<forall>b < MM_Next (MS_Mem ms1). (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
           fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and "\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow>
           fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
    and "case ret_kind rty of
          RK_Scalar cty \<Rightarrow> (\<exists>mv. retv = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
        | RK_Unit \<Rightarrow> retv = None
        | RK_Buf \<Rightarrow> retv = None
            \<and> (\<exists>r bs mem0. R = Some r
                  \<and> mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity st irty)) = Some bs
                  \<and> rep_val genv enc hmap mem0 (ity st irty) v bs)"
    and "tight \<longrightarrow> (\<forall>b. MM_Next (MS_Mem ms1) \<le> b \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ms2)) b = None)"
  using assms unfolding call_done_def by blast+

(* So every block that is live after the call and was not live in a state
   ms before the arguments is on the stack list: it is a block of the
   arguments' statements. *)
lemma call_done_new:
  fixes ms ms1 ms2 :: "'w MState"
  assumes dn: "call_done st rty irty R w v ms1 ms2 retv" and x: "mext ms ms1"
    and Rl: "\<forall>r. R = Some r \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ms1)) (fst r) \<noteq> None"
    and t: tight
  shows "new_on_stack ms ms2"
  unfolding new_on_stack_def
proof (intro allI impI)
  fix b assume l2: "fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None" and n: "fmlookup (MM_Blocks (MS_Mem ms)) b = None"
  have lt: "b < MM_Next (MS_Mem ms1)" using call_doneD(10)[OF dn] t l2 by (meson not_le)
  have l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
  proof (cases "\<exists>r. R = Some r \<and> b = fst r")
    case True
    with Rl show ?thesis by blast
  next
    case False
    with call_doneD(7)[OF dn] lt l2 show ?thesis by auto
  qed
  from mextw_new[OF x t, unfolded new_on_stack_def, rule_format, OF l1 n]
  show "b \<in> set (MS_Stack ms2)" unfolding call_doneD(3)[OF dn] .
qed

(* The call itself, from the state ms1 in which the arguments have been
   evaluated: entering (call_enter_pure), the body (the statement-list claim
   at lower fuel), leaving (call_leave_pure). The hypotheses are those of
   call_enter_pure, with the types of the values passed, and Core's run of
   the body. *)
lemma call_run_pure:
  fixes st stn post :: "'w InterpState" and ms1 :: "'w MState"
  assumes SS: "\<And>stmts. stmts_sim k stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
    and fr: "frame_rel cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and cok: "callok st (f, tys)"
    and allvar: "\<forall>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Var"
    and F1: "FM_Foot fm \<subseteq> F1" and F1b: "F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and rt: "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and ls: "length svals = length tys" and la: "length avals = length (FI_TmArgs info)"
    and svt: "\<forall>i < length svals. val_has_ty (svals ! i) CTy_U64"
    and avt: "\<forall>i < length avals. val_has_ty (avals ! i)
                 (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))))"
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
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length ifargs. fst (snd (ifargs ! i)) = Var"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and xb: "interp_statement_list d k stn body = Inr (Return post v)"
    and nl: "\<not> scope_leaks st post"
    and c1: "\<forall>a < length (IS_Store st). IS_Store post ! a = IS_Store stn ! a"
  shows "\<exists>ms2 retv. calls ctx ms1 f (rvals @ svals @ avals) ms2 retv
       \<and> call_done st (FI_ReturnType info) (apply_subst subst (FI_ReturnType info)) R (IS_World post) v ms1 ms2 retv"
proof -
  let ?cgf = "fun_cg m f cf info"
  let ?rty = "FI_ReturnType info"
  let ?msc = "ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>"
  let ?vals = "rvals @ svals @ avals"
  \<comment> \<open>the generated function\<close>
  from generated_body[OF cf body] obtain mf info' u st1 cg' st2 where
    lf: "lookup_fun prog f = Some mf" and info': "fmlookup (TE_Functions genv) f = Some info'"
    and chk': "check_fun_names (fset_of_list (module_fun_names m)) f cf info' \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
               = Inr (u, st1)"
    and mfn: "MF_Name mf = f" and mfp': "MF_Params mf = fun_params cf info'"
    and mfr': "MF_Ret mf = rk_cty (ret_kind (FI_ReturnType info'))" and mfe: "MF_Extern mf = None"
    and lb': "lower_stmts (fun_cg m f cf info') body st1 = Inr ((MF_Body mf, cg'), st2)"
    by blast
  have ii: "info' = info" using info info' by simp
  note chk = chk'[unfolded ii] and mfp = mfp'[unfolded ii] and mfr = mfr'[unfolded ii] and lb = lb'[unfolded ii]
  note bt = generated_body_typed[OF cf body info]
  note len = bt(1) and dist = bt(2)
  from bt(3) obtain env' where typed: "core_statement_list_type (CG_TyEnv ?cgf) NotGhost body = Some env'"
    by blast
  \<comment> \<open>the parameters are bound\<close>
  have lr: "length rvals = length (ret_params info)" using list_all2_lengthD[OF rt] by simp
  have at: "list_all2 val_has_ty avals
              (map snd (map (\<lambda>(x, (ty, vor, _)). (x, param_cty ty vor)) (zip (CF_Args cf) (FI_TmArgs info))))"
    by (rule list_all2_all_nthI) (use la len avt in \<open>simp_all add: split_beta\<close>)
  have st': "list_all2 val_has_ty svals (map snd (map (\<lambda>v. (size_param v, CTy_U64)) (FI_TyArgs info)))"
    by (rule list_all2_all_nthI) (use ls tylen svt in simp_all)
  have vty: "list_all2 val_has_ty ?vals (map snd (fun_params cf info))"
    unfolding fun_params_alt map_append by (intro list_all2_appendI rt st' at)
  have "\<exists>ms0. bind_params enc ?msc (fun_params cf info) ?vals = Some ms0"
  proof (rule bind_params_exists)
    show "length ?vals = length (fun_params cf info)" using list_all2_lengthD[OF vty] by simp
    fix i assume "i < length (fun_params cf info)"
    then show "val_has_ty (?vals ! i) (snd (fun_params cf info ! i))"
      using list_all2_nthD2[OF vty, of i] by simp
  qed
  then obtain ms0 where bp: "bind_params enc ?msc (fun_params cf info) ?vals = Some ms0" by blast
  \<comment> \<open>entering\<close>
  from call_enter_pure[OF fr info len dist chk tylen tywk tycp tyrt cok allvar F1 F1b bp lr ls la sv subst
        rbuf rnone lvs args ifn ifl ifv lrr fold]
  obtain fmn where frn: "frame_rel ?cgf fmn stn ms0" and sin: "stmt_inv ?cgf fmn stn ms0"
    and nmn: "names_ok ms0 st1" and wrn: "FM_Wr fmn = {}" and mutn: "\<forall>a \<in> FM_Mut fmn. a < FM_StoreBase fmn"
    and retn: "FM_Ret fmn = R"
    and footn: "FM_Foot fmn = F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)}"
    and heapn: "FM_Heap fmn = FM_Heap fm" and basen: "FM_Base fmn = MM_Next (MS_Mem ms1)"
    and tyn: "IS_TyArgs stn = callee_tyargs st info tys"
    and lenn: "length (IS_Store stn) = length (IS_Store st) + length (FI_TmArgs info)"
    and funn: "FM_Fun fmn = f" and sbn: "FM_StoreBase fmn = length (IS_Store st)"
    by (elim exE conjE)
  \<comment> \<open>the body\<close>
  have pg: "TE_ProofGoal (CG_TyEnv ?cgf) = None" by (simp add: fun_cg_def module_body_env_for_def)
  have ta: "fmlookup (IS_TyArgs stn) x = None" if "x \<notin> set (FI_TyArgs info)" for x
  proof -
    have "x \<notin> fst ` set (zip (FI_TyArgs info) (map (apply_subst (IS_TyArgs st)) tys))"
      using that by (auto dest: set_zip_leftD)
    then show ?thesis unfolding tyn callee_tyargs_def by (simp add: fmlookup_of_list map_of_eq_None_iff)
  qed
  have szb: "stmts_szok ?cgf stn body" by (rule callee_szok[OF cf body info len frn funn ta])
  have sp: "stmt_post cg' st2 fmn stn ms0 (MF_Body mf) (Return post v)"
    by (rule stmts_simD[OF SS lb frn sin nmn pg typed bt(4) szb xb])
  \<comment> \<open>leaving\<close>
  from lower_stmts_env[OF lb typed] have e': "CG_TyEnv cg' = env'" and r': "CG_Ret cg' = CG_Ret ?cgf" by blast+
  have rr: "TE_ReturnType (CG_TyEnv ?cgf) = ?rty" unfolding par_cg_full[OF len, symmetric] by (simp add: par_env_ret)
  have cgr: "CG_Ret cg' = ret_kind ?rty" unfolding r' par_cg_full[OF len, symmetric] by simp
  have cgt: "TE_ReturnType (CG_TyEnv cg') = ?rty"
    using core_statement_list_type_fixed_eq[OF typed] rr unfolding e' tyenv_fixed_eq_def by simp
  have Rold: "\<forall>r. R = Some r \<longrightarrow> fst r < MM_Next (MS_Mem ms1)" using rbuf rnone by auto
  have bp2: "bind_params enc ?msc (MF_Params mf) ?vals = Some ms0" unfolding mfp by (rule bp)
  have hpn: "FM_Heap fmn \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    unfolding heapn using fr_heap[OF fr] unfolding heap_ok_def by blast
  have c1n: "\<forall>a \<in> FM_Mut fmn. IS_Store post ! a = IS_Store stn ! a" using mutn c1 unfolding sbn by blast
  have len0: "length (IS_Store st) \<le> length (IS_Store stn)" unfolding lenn by simp
  from call_leave_pure[OF sp wrn mutn retn Rold cgr cgt lf mfe mfr bp2 fr_mem_wf[OF fr] frn sin hpn c1n nl len0]
  obtain ms2 retv where call: "calls ctx ms1 f ?vals ms2 retv"
    and gl2: "MS_Globals ms2 = MS_Globals ms1" and lc2: "MS_Locals ms2 = MS_Locals ms1"
    and stk2: "MS_Stack ms2 = MS_Stack ms1"
    and nx2: "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2)" and wf2: "mem_wf (MS_Mem ms2)"
    and wd2: "IS_World post = MS_World ms2"
    and same: "\<forall>b < MM_Next (MS_Mem ms1). (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and stays: "\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
    and retv: "case ret_kind ?rty of
            RK_Scalar cty \<Rightarrow> (\<exists>mv. retv = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
          | RK_Unit \<Rightarrow> retv = None
          | RK_Buf \<Rightarrow> retv = None
              \<and> (\<exists>r bs mem0. R = Some r
                    \<and> mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity post ?rty)) = Some bs
                    \<and> rep_val genv enc hmap mem0 (ity post ?rty) v bs)"
    and gone: "tight \<longrightarrow> (\<forall>b. MM_Next (MS_Mem ms1) \<le> b \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ms2)) b = None)"
    by (elim exE conjE)
  \<comment> \<open>the type of the result, at the callee's type arguments, is its instance at the caller's\<close>
  have "IS_TyArgs post = IS_TyArgs stn"
    using interp_statement_list_static[OF xb] unfolding static_parts_eq_def by simp
  then have ip: "ity post ?rty = ity st (apply_subst subst ?rty)"
    unfolding tyn subst using callee_ity[OF info tylen fun_sig_tyvars(2)[OF info]] by simp
  have "call_done st ?rty (apply_subst subst ?rty) R (IS_World post) v ms1 ms2 retv"
    unfolding call_done_def using gl2 lc2 stk2 nx2 wf2 wd2 same stays retv[unfolded ip] gone by blast
  with call show ?thesis by blast
qed


section \<open>Core's side of the call\<close>

(* A successful call of a function of the module all of whose parameters are
   by value, up to the point where the callee matters: the function that
   the interpreter's state has for the name, the arguments evaluated in
   the caller's state, the state pre that a body would start in, and what
   call_body made of it. *)
lemma call_core_args:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cf: "fmlookup (CM_Functions m) f = Some cf"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and call: "interp_function_call d (Suc k) st f tys args = Inr (st', v)"
  shows "\<exists>ifn rrs vs pre.
           fmlookup (IS_Functions st) f = Some ifn
           \<and> map fst (IF_Args ifn) = CF_Args cf \<and> length (IF_Args ifn) = length (FI_TmArgs info)
           \<and> (\<forall>i < length (IF_Args ifn). fst (snd (IF_Args ifn ! i)) = Var)
           \<and> length rrs = length (FI_TmArgs info) \<and> length vs = length (FI_TmArgs info)
           \<and> length args = length (FI_TmArgs info)
           \<and> (\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i))
           \<and> fold process_one_arg (zip (IF_Args ifn) (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr pre
           \<and> call_body (interp_statement_list d k) st ifn (map (apply_subst (IS_TyArgs st)) tys)
               rrs (map Inr vs) pre = Inr (st', v)"
proof -
  from funs_relD[OF fr_funs[OF fr] cf] obtain ifn where ifl: "fmlookup (IS_Functions st) f = Some ifn"
    and ifnm: "map fst (IF_Args ifn) = CF_Args cf" and ifd: "IF_Decreases ifn = None"
    by blast
  \<comment> \<open>the function has no decreases-term, so the call is not checked\<close>
  have nd: "\<forall>g. fmlookup (IS_Functions st) f = Some g \<longrightarrow> IF_Decreases g = None"
    using ifl ifd by simp
  have "funs_exist_in_state st (CG_TyEnv cg)" using fr_matches[OF fr] unfolding state_matches_env_def by blast
  from this[unfolded funs_exist_in_state_def, rule_format, OF info] ifl
  have ifm: "fun_info_matches_interp_fun (CG_TyEnv cg) info ifn" by simp
  from ifm have ita: "IF_TyArgs ifn = FI_TyArgs info"
    and la2: "list_all2 (\<lambda>(_, vor1, gh1) (_, vor2, gh2). vor1 = vor2 \<and> gh1 = gh2) (FI_TmArgs info) (IF_Args ifn)"
    unfolding fun_info_matches_interp_fun_def by simp_all
  have ial: "length (IF_Args ifn) = length (FI_TmArgs info)" using list_all2_lengthD[OF la2] by simp
  have ngp: "no_ghost_params info" by (rule fr_no_ghost_params[OF fr info])
  have flags: "fst (snd (IF_Args ifn ! i)) = Var \<and> snd (snd (IF_Args ifn ! i)) = NotGhost"
    if i: "i < length (IF_Args ifn)" for i
  proof -
    have i': "i < length (FI_TmArgs info)" using i ial by simp
    from la2 i' have m: "(\<lambda>(_, vor1, gh1) (_, vor2, gh2). vor1 = vor2 \<and> gh1 = gh2) (FI_TmArgs info ! i) (IF_Args ifn ! i)"
      by (simp add: list_all2_conv_all_nth)
    have mem: "FI_TmArgs info ! i \<in> set (FI_TmArgs info)" using i' by simp
    from vars mem have a: "fst (snd (FI_TmArgs info ! i)) = Var" by (auto simp: list_all_iff split_beta)
    from ngp mem have b: "snd (snd (FI_TmArgs info ! i)) = NotGhost"
      unfolding no_ghost_params_def by (auto simp: list_all_iff split_beta)
    from m a b show ?thesis by (auto simp: split_beta)
  qed
  show ?thesis
  proof (rule interp_function_call_no_decreases_InrE[OF call nd])
    fix ifn' pre
    assume l': "fmlookup (IS_Functions st) f = Some ifn'"
      and alen': "length args = length (IF_Args ifn')" and tlen': "length tys = length (IF_TyArgs ifn')"
      and fold': "fold process_one_arg
           (zip (IF_Args ifn')
                (zip (map_args (interp_writable_lvalue d k) st (IF_Args ifn') args)
                     (map_args (interp_term d k) st (IF_Args ifn') args)))
           (Inr (st \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                         IS_TyArgs := fmap_of_list (zip (IF_TyArgs ifn')
                                        (map (apply_subst (IS_TyArgs st)) tys)) \<rparr>))
         = Inr pre"
      and cb': "call_body (interp_statement_list d k) st ifn'
           (map (apply_subst (IS_TyArgs st)) tys)
           (map_args (interp_writable_lvalue d k) st (IF_Args ifn') args)
           (map_args (interp_term d k) st (IF_Args ifn') args) pre = Inr (st', v)"
    have e: "ifn' = ifn" using l' ifl by simp
    let ?refR = "map_args (interp_writable_lvalue d k) st (IF_Args ifn) args"
    let ?valR = "map_args (interp_term d k) st (IF_Args ifn) args"
    have alen: "length args = length (IF_Args ifn)" using alen' unfolding e .
    have cl: "st \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                    IS_TyArgs := fmap_of_list (zip (IF_TyArgs ifn) (map (apply_subst (IS_TyArgs st)) tys)) \<rparr>
              = cleared st info tys"
      unfolding cleared_def callee_tyargs_def ita ..
    have fold: "fold process_one_arg (zip (IF_Args ifn) (zip ?refR ?valR)) (Inr (cleared st info tys)) = Inr pre"
      using fold' unfolding e cl .
    have cb: "call_body (interp_statement_list d k) st ifn (map (apply_subst (IS_TyArgs st)) tys)
                ?refR ?valR pre = Inr (st', v)"
      using cb' unfolding e .
    have vnth: "?valR ! i = interp_term d k st (args ! i)" if i: "i < length args" for i
    proof -
      have i': "i < length (IF_Args ifn)" using i alen by simp
      obtain n vr g where a: "IF_Args ifn ! i = (n, vr, g)" by (rule prod_cases3)
      from flags[OF i'] a have g: "g = NotGhost" by simp
      show ?thesis using i i' by (simp add: a g)
    qed
    have lR: "length ?refR = length (IF_Args ifn)" "length ?valR = length (IF_Args ifn)" using alen by simp_all
    from fold_process_one_arg_inr_inversion[OF fold lR(1)[symmetric] lR(2)[symmetric]]
    have inr: "\<forall>i < length (IF_Args ifn). \<exists>w. ?valR ! i = Inr w" by blast
    define vs where "vs = map projr ?valR"
    have mv: "map Inr vs = ?valR"
    proof (rule nth_equalityI)
      show "length (map Inr vs) = length ?valR" by (simp add: vs_def)
      fix i assume "i < length (map Inr vs)"
      then have i: "i < length (IF_Args ifn)" using lR(2) by (simp add: vs_def)
      from inr[rule_format, OF i] obtain w where w: "?valR ! i = Inr w" by blast
      show "map Inr vs ! i = ?valR ! i" using i lR(2) by (simp add: vs_def w)
    qed
    have lvs: "length vs = length (FI_TmArgs info)" using lR(2) ial by (simp add: vs_def)
    have evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    proof (intro allI impI)
      fix i assume i: "i < length args"
      have "?valR ! i = Inr (vs ! i)" by (subst mv[symmetric]) (use i alen ial lvs in simp)
      then show "interp_term d k st (args ! i) = Inr (vs ! i)" using vnth[OF i] by simp
    qed
    have ifv: "\<forall>i < length (IF_Args ifn). fst (snd (IF_Args ifn ! i)) = Var" using flags by blast
    have lrr: "length ?refR = length (FI_TmArgs info)" using lR(1) ial by simp
    have fold2: "fold process_one_arg (zip (IF_Args ifn) (zip ?refR (map Inr vs))) (Inr (cleared st info tys)) = Inr pre"
      unfolding mv by (rule fold)
    have cb2: "call_body (interp_statement_list d k) st ifn (map (apply_subst (IS_TyArgs st)) tys)
                 ?refR (map Inr vs) pre = Inr (st', v)"
      unfolding mv by (rule cb)
    show ?thesis
      using ifl ifnm ial ifv lrr lvs alen[unfolded ial] evs fold2 cb2
      by (intro exI[of _ ifn] exI[of _ ?refR] exI[of _ vs] exI[of _ pre]) blast
  qed
qed

(* A successful call of a function with a body, all of whose parameters are
   by value: the arguments evaluated in the caller's state, the state that
   the body starts in, the body's run to a `return`, the check of the
   returned value, and the state handed back. *)
lemma call_core_pure:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and call: "interp_function_call d (Suc k) st f tys args = Inr (st', v)"
  shows "\<exists>ifargs rrs vs stn post.
           map fst ifargs = CF_Args cf \<and> length ifargs = length (FI_TmArgs info)
           \<and> (\<forall>i < length ifargs. fst (snd (ifargs ! i)) = Var)
           \<and> length rrs = length (FI_TmArgs info) \<and> length vs = length (FI_TmArgs info)
           \<and> length args = length (FI_TmArgs info)
           \<and> (\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i))
           \<and> fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn
           \<and> interp_statement_list d k stn body = Inr (Return post v)
           \<and> value_position st (Inr v) = Inr v \<and> st' = restore_scope st post
           \<and> \<not> scope_leaks st post
           \<and> (\<forall>a < length (IS_Store st). IS_Store post ! a = IS_Store stn ! a)"
proof -
  from call_core_args[OF fr info cf vars call] obtain ifn rrs vs pre where
    ifl: "fmlookup (IS_Functions st) f = Some ifn"
    and ifnm: "map fst (IF_Args ifn) = CF_Args cf" and ial: "length (IF_Args ifn) = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (IF_Args ifn). fst (snd (IF_Args ifn ! i)) = Var"
    and lrr: "length rrs = length (FI_TmArgs info)" and lvs: "length vs = length (FI_TmArgs info)"
    and alen: "length args = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and fold: "fold process_one_arg (zip (IF_Args ifn) (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr pre"
    and cb: "call_body (interp_statement_list d k) st ifn (map (apply_subst (IS_TyArgs st)) tys)
               rrs (map Inr vs) pre = Inr (st', v)"
    by (elim exE conjE)
  from funs_relD[OF fr_funs[OF fr] cf] obtain ifn' where l': "fmlookup (IS_Functions st) f = Some ifn'"
    and ifb0: "\<And>body. CF_Body cf = Some body \<Longrightarrow> IF_Body ifn' = Inl body"
    by blast
  have ifb: "IF_Body ifn = Inl body" using ifb0[OF body] l' ifl by simp
  from cb have "(case interp_statement_list d k pre body of
                   Inr (Return postCallState retVal) \<Rightarrow>
                     (case value_position st (Inr retVal) of
                        Inl err \<Rightarrow> Inl err
                      | Inr _ \<Rightarrow>
                          (case leave_scope st postCallState of
                             Inl err \<Rightarrow> Inl err
                           | Inr newState \<Rightarrow> Inr (newState, retVal)))
                 | Inr (Continue _) \<Rightarrow> Inl RuntimeError
                 | Inl err \<Rightarrow> Inl err) = Inr (st', v)"
    unfolding call_body_def ifb by simp
  then obtain post where xb: "interp_statement_list d k pre body = Inr (Return post v)"
    and vp: "value_position st (Inr v) = Inr v" and st': "st' = restore_scope st post"
    and nl: "\<not> scope_leaks st post"
    by (auto split: sum.splits ExecResult.splits dest: value_position_InrD)
  \<comment> \<open>the callee's frame refers to no cell of the caller, so the body changes none\<close>
  have same: "IS_Store post ! a = IS_Store pre ! a" if a: "a < length (IS_Store st)" for a
  proof -
    note F = fold_process_one_arg_frame[OF fold]
    from F[THEN conjunct1] obtain extra where se: "IS_Store pre = IS_Store (cleared st info tys) @ extra" ..
    have nr: "ref_arg_addrs (zip (IF_Args ifn) (zip rrs (map Inr vs))) = {}"
    proof -
      have False if mem: "((name, Ref, gh), rr, vr) \<in> set (zip (IF_Args ifn) (zip rrs (map Inr vs)))"
        for name gh rr vr
      proof -
        from set_zip_leftD[OF mem] obtain i where "i < length (IF_Args ifn)" "IF_Args ifn ! i = (name, Ref, gh)"
          by (auto simp: in_set_conv_nth)
        with ifv show False by auto
      qed
      then show ?thesis unfolding ref_arg_addrs_def by blast
    qed
    have fa0: "frame_addrs (cleared st info tys) = {}" by (simp add: frame_addrs_def)
    have nf: "a \<notin> frame_addrs pre"
    proof
      assume "a \<in> frame_addrs pre"
      from F[THEN conjunct2, rule_format, OF this] show False unfolding fa0 nr using a by simp
    qed
    have lt: "a < length (IS_Store pre)" unfolding se using a by simp
    have fs: "frame_step pre post" using interp_statement_list_frame[OF xb] by simp
    show ?thesis by (rule frame_stepD(2)[OF fs lt nf])
  qed
  show ?thesis
    using ifnm ial ifv lrr lvs alen evs fold xb vp st' nl same
    by (intro exI[of _ "IF_Args ifn"] exI[of _ rrs] exI[of _ vs] exI[of _ pre] exI[of _ post]) blast
qed

end

end
