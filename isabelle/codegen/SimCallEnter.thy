theory SimCallEnter
  imports SimCallBind
begin

(* ========================================================================== *)
(* Stage 6c: entering the frame of a callee                                   *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* A call starts the body of the callee in the Core state that
   process_one_arg, folded over the arguments, makes from the cleared state
   of the caller, and in the MiniC state that bind_params makes
   (SimCallBind.thy). This theory establishes the relation and the
   statement invariant between those two states, from the relation of the
   caller and from what the call's own statements computed.

   The relation is built one parameter at a time, as Core builds its state:
   from the relation for the cleared state, whose generator environment has
   the globals and no parameter (frame_rel_enter0), by one application of
   frame_rel_push per by-value parameter. The environment after k
   parameters is par_cg ... k; the typing context in it is
   partial_body_env_for (interpreter/TypeSoundnessHelpers2.thy). *)


section \<open>A typing environment with fewer locals\<close>

(* A well-formed environment stays well formed when local variables are
   taken out of it (here: when there is no ghost local). *)
lemma tyenv_well_formed_fewer_locals:
  assumes wf: "tyenv_well_formed env"
    and sub: "\<And>x ty. fmlookup L x = Some ty \<Longrightarrow> fmlookup (TE_LocalVars env) x = Some ty"
    and gh: "TE_GhostLocals env = {||}"
  shows "tyenv_well_formed (env \<lparr> TE_LocalVars := L, TE_ConstLocals := C \<rparr>)"
proof -
  let ?e = "env \<lparr> TE_LocalVars := L, TE_ConstLocals := C \<rparr>"
  have wk: "\<And>ty. is_well_kinded ?e ty = is_well_kinded env ty"
    by (rule is_well_kinded_cong_env) simp_all
  have rt: "\<And>ty. is_runtime_type ?e ty = is_runtime_type env ty"
    by (rule is_runtime_type_cong_fields) simp_all
  have scope_wk: "\<And>tvs t. is_well_kinded (?e \<lparr> TE_TypeVars := tvs \<rparr>) t =
                            is_well_kinded (env \<lparr> TE_TypeVars := tvs \<rparr>) t"
    by (rule is_well_kinded_cong_env) simp_all
  have scope_rt: "\<And>tvs rtvs t. is_runtime_type (?e \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) t =
                                 is_runtime_type (env \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) t"
    by (rule is_runtime_type_cong_fields) simp_all
  note W = wf[unfolded tyenv_well_formed_def]
  have wk0: "\<And>ty. is_well_kinded (env \<lparr> TE_LocalVars := L \<rparr>) ty = is_well_kinded env ty"
    by (rule is_well_kinded_cong_env) simp_all
  have v1: "tyenv_vars_well_kinded ?e"
    using W sub unfolding tyenv_vars_well_kinded_def by (auto simp: wk wk0 scope_wk)
  have rt0: "\<And>ty. is_runtime_type (env \<lparr> TE_LocalVars := L \<rparr>) ty = is_runtime_type env ty"
    by (rule is_runtime_type_cong_fields) simp_all
  have v2: "tyenv_vars_runtime ?e"
    using W sub unfolding tyenv_vars_runtime_def by (auto simp: rt rt0 scope_rt gh)
  have v3: "tyenv_ghost_vars_subset ?e"
    unfolding tyenv_ghost_vars_subset_def by (simp add: gh)
  have rest: "tyenv_return_type_well_kinded ?e \<and> tyenv_return_type_runtime ?e
      \<and> tyenv_return_type_complete ?e \<and> tyenv_ctors_consistent ?e \<and> tyenv_payloads_well_kinded ?e
      \<and> tyenv_payloads_complete ?e \<and> tyenv_ctor_tyvars_distinct ?e \<and> tyenv_ctor_tyvars_fresh ?e
      \<and> tyenv_ctors_by_type_consistent ?e \<and> tyenv_fun_types_well_kinded ?e \<and> tyenv_fun_tyvars_distinct ?e
      \<and> tyenv_fun_tyvars_fresh ?e \<and> tyenv_fun_ghost_constraint ?e \<and> tyenv_fun_return_types_complete ?e
      \<and> tyenv_runtime_tyvars_subset ?e \<and> tyenv_abstract_types_subset ?e \<and> tyenv_datatypes_nonempty ?e
      \<and> tyenv_first_ctor_acyclic ?e"
    using W unfolding tyenv_return_type_well_kinded_def
      tyenv_return_type_runtime_def tyenv_return_type_complete_def
      tyenv_ctors_consistent_def
      tyenv_payloads_well_kinded_def tyenv_payloads_complete_def
      tyenv_ctor_tyvars_distinct_def tyenv_ctors_by_type_consistent_def
      tyenv_fun_types_well_kinded_def
      tyenv_fun_tyvars_distinct_def
      tyenv_fun_ghost_constraint_def Let_def
      tyenv_fun_return_types_complete_def
      tyenv_ctor_tyvars_fresh_def tyenv_fun_tyvars_fresh_def
      tyenv_runtime_tyvars_subset_def
      tyenv_abstract_types_subset_def
      tyenv_datatypes_nonempty_def tyenv_first_ctor_acyclic_def
    by (simp add: wk rt wk0 rt0 scope_wk scope_rt) (elim conjE, intro conjI; assumption)
  show ?thesis unfolding tyenv_well_formed_def using v1 v2 v3 rest by blast
qed

(* A prefix of an association list with distinct keys. *)
lemma map_of_take_Some:
  assumes "distinct (map fst zs)" and "map_of (take k zs) x = Some y"
  shows "map_of zs x = Some y"
proof -
  from map_of_SomeD[OF assms(2)] have "(x, y) \<in> set zs" by (rule in_set_takeD)
  then show ?thesis by (rule map_of_is_SomeI[OF assms(1)])
qed


context codegen_sim
begin

section \<open>The environment after k parameters\<close>

definition par_cg :: "string \<Rightarrow> CoreFunction \<Rightarrow> FunInfo \<Rightarrow> nat \<Rightarrow> CGEnv" where
  "par_cg f cf info k =
     \<lparr> CG_TyEnv = partial_body_env_for genv (CF_Args cf) info k,
       CG_Vars = fold (\<lambda>(x, (ty, vor, _)). fmupd x (param_rep x ty vor))
                   (take k (zip (CF_Args cf) (FI_TmArgs info))) (global_reps genv),
       CG_Ret = ret_kind (FI_ReturnType info), CG_Fun = f \<rparr>"

lemma par_cg_simps [simp]:
  "CG_TyEnv (par_cg f cf info k) = partial_body_env_for genv (CF_Args cf) info k"
  "CG_Ret (par_cg f cf info k) = ret_kind (FI_ReturnType info)"
  "CG_Fun (par_cg f cf info k) = f"
  by (simp_all add: par_cg_def)

lemma par_cg_vars_0 [simp]: "CG_Vars (par_cg f cf info 0) = global_reps genv"
  by (simp add: par_cg_def)

(* With all the parameters it is the environment that lower_function
   lowers the body in. *)
lemma par_cg_full:
  assumes "length (CF_Args cf) = length (FI_TmArgs info)"
  shows "par_cg f cf info (length (FI_TmArgs info)) = fun_cg m f cf info"
proof -
  have "partial_body_env_for genv (CF_Args cf) info (length (FI_TmArgs info))
        = module_body_env_for genv (CF_Args cf) info"
    using partial_body_env_for_full[of info "CF_Args cf" genv] assms
      module_body_env_for_eq_body_env_for[OF genv_no_abstract] by simp
  then show ?thesis unfolding par_cg_def fun_cg_def param_reps_def using assms by simp
qed

lemma par_cg_vars_Suc:
  assumes k: "k < length (FI_TmArgs info)" and len: "length (CF_Args cf) = length (FI_TmArgs info)"
    and kth: "FI_TmArgs info ! k = (pty, vor, gh)"
  shows "CG_Vars (par_cg f cf info (Suc k))
         = fmupd (CF_Args cf ! k) (param_rep (CF_Args cf ! k) pty vor) (CG_Vars (par_cg f cf info k))"
proof -
  let ?zs = "zip (CF_Args cf) (FI_TmArgs info)"
  have kz: "k < length ?zs" using k len by simp
  have "take (Suc k) ?zs = take k ?zs @ [?zs ! k]" by (rule take_Suc_conv_app_nth[OF kz])
  moreover have "?zs ! k = (CF_Args cf ! k, pty, vor, gh)" using kz kth by simp
  ultimately show ?thesis unfolding par_cg_def by simp
qed

(* No variable of the environment of a function's entry is a lazy
   reference: a global is a scalar or a buffer, a parameter a scalar or a
   pointer. *)
lemma param_fold_not_lazy:
  assumes "\<And>x. fmlookup M x \<noteq> Some (VR_Lazy ll)"
  shows "fmlookup (fold (\<lambda>(x, (ty, vor, _)). fmupd x (param_rep x ty vor)) zs M) x \<noteq> Some (VR_Lazy ll)"
  using assms
proof (induction zs arbitrary: M)
  case Nil
  then show ?case by simp
next
  case (Cons z zs)
  obtain y ty vor gh where z: "z = (y, ty, vor, gh)" by (cases z) auto
  have "fmlookup (fmupd y (param_rep y ty vor) M) x' \<noteq> Some (VR_Lazy ll)" for x'
    using Cons.prems[of x'] by (simp add: param_rep_def)
  from Cons.IH[OF this] show ?case unfolding z by simp
qed

lemma par_cg_not_lazy: "fmlookup (CG_Vars (par_cg f cf info k)) x \<noteq> Some (VR_Lazy ll)"
proof -
  have "fmlookup (global_reps genv) x' \<noteq> Some (VR_Lazy ll)" for x'
    by (auto simp: global_reps_def global_rep_def split: option.splits)
  from param_fold_not_lazy[OF this] show ?thesis unfolding par_cg_def by simp
qed

(* The typing context after k parameters. *)
lemma par_env_fields:
  shows par_env_tables: "same_tables (partial_body_env_for genv (CF_Args cf) info k)"
    and par_env_tvs: "TE_TypeVars (partial_body_env_for genv (CF_Args cf) info k) = fset_of_list (FI_TyArgs info)"
    and par_env_ret: "TE_ReturnType (partial_body_env_for genv (CF_Args cf) info k) = FI_ReturnType info"
    and par_env_ghost: "TE_FunctionGhost (partial_body_env_for genv (CF_Args cf) info k) = FI_Ghost info"
    and par_env_globals: "TE_GlobalVars (partial_body_env_for genv (CF_Args cf) info k) = TE_GlobalVars genv"
  by (simp_all add: same_tables_def partial_body_env_for_fields)

lemma par_env_wf:
  assumes info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
  shows "tyenv_well_formed (partial_body_env_for genv (CF_Args cf) info k)"
proof -
  let ?names = "CF_Args cf"
  let ?full = "body_env_for genv ?names info"
  have ng: "FI_Ghost info = NotGhost" and ngp: "no_ghost_params info"
    by (rule fun_info_exec[OF info])+
  have wf_full: "tyenv_well_formed ?full"
    using module_body_env_for_well_formed[OF genv_wf info len]
      module_body_env_for_eq_body_env_for[OF genv_no_abstract, of ?names info] by simp
  have nog: "filter (\<lambda>(_, _, gh). gh = Ghost) (zip ?names (map snd (FI_TmArgs info))) = []"
  proof -
    have "\<forall>p \<in> set (zip ?names (map snd (FI_TmArgs info))). \<not> (case p of (_, _, gh) \<Rightarrow> gh = Ghost)"
    proof
      fix p assume pm: "p \<in> set (zip ?names (map snd (FI_TmArgs info)))"
      obtain a b where p: "p = (a, b)" by (cases p)
      from pm have "b \<in> set (map snd (FI_TmArgs info))" unfolding p by (rule set_zip_rightD)
      then have "snd p \<in> snd ` set (FI_TmArgs info)" unfolding p by simp
      then obtain q where q: "q \<in> set (FI_TmArgs info)" and sp: "snd p = snd q" by blast
      from ngp q have "case q of (_, _, gh) \<Rightarrow> gh = NotGhost" unfolding no_ghost_params_def list_all_iff by blast
      then show "\<not> (case p of (_, _, gh) \<Rightarrow> gh = Ghost)" using sp by (cases p; cases q) auto
    qed
    then show ?thesis by (simp add: filter_empty_conv)
  qed
  have gh: "TE_GhostLocals ?full = {||}" unfolding body_env_for_def using ng nog by simp
  let ?zs = "zip ?names (map fst (FI_TmArgs info))"
  have dz: "distinct (map fst ?zs)" using dist len by simp
  have sub: "fmlookup (fmap_of_list (take k ?zs)) x = Some ty \<Longrightarrow> fmlookup (TE_LocalVars ?full) x = Some ty" for x ty
    unfolding body_env_for_def by (simp add: fmlookup_of_list map_of_take_Some[OF dz])
  have "partial_body_env_for genv ?names info k
        = ?full \<lparr> TE_LocalVars := fmap_of_list (take k ?zs),
                  TE_ConstLocals := fset_of_list (map fst (filter (\<lambda>(_, vor, _). vor = Var)
                                       (take k (zip ?names (map snd (FI_TmArgs info)))))) \<rparr>"
    unfolding partial_body_env_for_def ..
  then show ?thesis using tyenv_well_formed_fewer_locals[OF wf_full sub gh] by simp
qed


(* The typing context of the callee's parameters does not depend on which
   environment of the module it is built from: the caller's environment has
   the tables of the module and no abstract type. *)
lemma par_env_caller:
  assumes tb: "same_tables env" and ab: "TE_AbstractTypes env = {||}"
  shows "partial_body_env_for env names info k = partial_body_env_for genv names info k"
proof -
  have "TE_AbstractAllocLevels env = fmempty" using ab by (metis fmdom_empty fmrestrict_fset_dom fmrestrict_fset_null)
  moreover have "TE_AbstractAllocLevels genv = fmempty"
    using genv_no_abstract by (metis fmdom_empty fmrestrict_fset_dom fmrestrict_fset_null)
  ultimately show ?thesis
    unfolding partial_body_env_for_def body_env_for_def using same_tablesD[OF tb]
    by (intro CoreTyEnv.equality) simp_all
qed


section \<open>The cleared state\<close>

(* The Core state that the callee starts from before any argument is bound,
   and the type arguments it runs at. *)
definition callee_tyargs :: "'w InterpState \<Rightarrow> FunInfo \<Rightarrow> CoreType list \<Rightarrow> TypeSubst" where
  "callee_tyargs st info tys = fmap_of_list (zip (FI_TyArgs info) (map (apply_subst (IS_TyArgs st)) tys))"

definition cleared :: "'w InterpState \<Rightarrow> FunInfo \<Rightarrow> CoreType list \<Rightarrow> 'w InterpState" where
  "cleared st info tys =
     st \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
          IS_TyArgs := callee_tyargs st info tys \<rparr>"

lemma cleared_simps [simp]:
  "IS_Locals (cleared st info tys) = fmempty" "IS_Refs (cleared st info tys) = fmempty"
  "IS_ConstLocals (cleared st info tys) = {||}" "IS_TyArgs (cleared st info tys) = callee_tyargs st info tys"
  "IS_Store (cleared st info tys) = IS_Store st" "IS_Globals (cleared st info tys) = IS_Globals st"
  "IS_Functions (cleared st info tys) = IS_Functions st" "IS_World (cleared st info tys) = IS_World st"
  "IS_Ghost (cleared st info tys) = IS_Ghost st"
  by (simp_all add: cleared_def)

(* The type parameters of a function of the module are distinct. *)
lemma fun_tyargs_distinct: "fmlookup (TE_Functions genv) f = Some info \<Longrightarrow> distinct (FI_TyArgs info)"
  using genv_wf unfolding tyenv_well_formed_def tyenv_fun_tyvars_distinct_def by blast

lemma callee_tyargs_nth:
  assumes "distinct (FI_TyArgs info)" and "length tys = length (FI_TyArgs info)" and "i < length tys"
  shows "fmlookup (callee_tyargs st info tys) (FI_TyArgs info ! i) = Some (ity st (tys ! i))"
proof -
  let ?zs = "zip (FI_TyArgs info) (map (apply_subst (IS_TyArgs st)) tys)"
  have "(FI_TyArgs info ! i, ity st (tys ! i)) \<in> set ?zs"
    using assms(2,3) by (auto simp: in_set_zip intro!: exI[of _ i])
  moreover have "distinct (map fst ?zs)" using assms(1,2) by simp
  ultimately show ?thesis unfolding callee_tyargs_def by (simp add: fmlookup_of_list)
qed

lemma callee_tyargs_ran:
  assumes "ty \<in> fmran' (callee_tyargs st info tys)"
  shows "\<exists>t \<in> set tys. ty = ity st t"
proof -
  from assms obtain v where "fmlookup (callee_tyargs st info tys) v = Some ty" by (auto simp: fmran'_def)
  then have "(v, ty) \<in> set (zip (FI_TyArgs info) (map (apply_subst (IS_TyArgs st)) tys))"
    unfolding callee_tyargs_def by (simp add: fmlookup_of_list map_of_SomeD)
  then have "ty \<in> set (map (apply_subst (IS_TyArgs st)) tys)" by (rule set_zip_rightD)
  then show ?thesis by auto
qed

(* The size of a type parameter of the callee is the size of the call's type
   argument at the caller's instantiation; by the bound of the call site it
   is within the callee's static bound. *)
lemma asz_cleared:
  assumes "distinct (FI_TyArgs info)" and "length tys = length (FI_TyArgs info)" and "i < length tys"
  shows "asz (cleared st info tys) (FI_TyArgs info ! i) = gsz genv enc (ity st (tys ! i))"
  unfolding asz_def type_subst_sizes_def cleared_simps callee_tyargs_nth[OF assms] by simp

(* The relation for the cleared state: the callee's frame before any
   parameter is a Core variable. The MiniC state ms0 is the one the body
   starts in (all the parameters are declared in it already); what is asked
   of it here is that it has the memory of the caller's state ms1 below
   MM_Next, the same globals and world, that no local of it is named like a
   global, and that the size parameters hold the sizes.

   The frame map is the caller's with the callee's name, a footprint F0, the
   bases of the new frame, a return region R and no target. The caller's
   cells stay in it. *)
lemma frame_rel_enter0:
  fixes st :: "'w InterpState" and ms1 ms0 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and cok: "callok st (f, tys)"
    and gl: "MS_Globals ms0 = MS_Globals ms1" and wd: "MS_World ms0 = MS_World ms1"
    and nx: "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms0)"
    and old: "\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and wf0: "mem_wf (MS_Mem ms0)"
    and nog: "\<forall>g. g |\<in>| fmdom (TE_GlobalVars genv) \<longrightarrow> fmlookup (MS_Locals ms0) g = None"
    and F0: "FM_Foot fm \<subseteq> F0" and F0b: "F0 \<subseteq> {..<MM_Next (MS_Mem ms0)}"
    and sizes: "\<forall>i < length tys. var_holds F0 ms0 (size_param (FI_TyArgs info ! i)) CTy_U64
                                    (MV_U64 (int (gsz genv enc (ity st (tys ! i)))))"
    and fm0: "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F0, FM_Base := MM_Next (MS_Mem ms1),
                         FM_StoreBase := length (IS_Store st), FM_Ret := R, FM_Wr := {}, FM_Keep := {} \<rparr>"
  shows "frame_rel (par_cg f cf info 0) fm0 (cleared st info tys) ms0"
proof -
  let ?st0 = "cleared st info tys"
  let ?cg0 = "par_cg f cf info 0"
  let ?env0 = "partial_body_env_for genv (CF_Args cf) info 0"
  note dty = fun_tyargs_distinct[OF info]
  have ng: "FI_Ghost info = NotGhost" by (rule fun_info_exec(1)[OF info])

  (* The caller's relation with the memory of ms0 and the footprint F0. *)
  let ?ms1' = "ms0 \<lparr> MS_Locals := MS_Locals ms1, MS_Stack := MS_Stack ms1 \<rparr>"
  have lv1: "MiniCSemantics.lookup_var ?ms1' = MiniCSemantics.lookup_var ms1"
    by (rule ext) (simp add: MiniCSemantics.lookup_var_def gl cong: option.case_cong)
  have k: "keeps (FM_Foot fm) ms1 ?ms1'"
    unfolding keeps_def vars_le_def mem_agree_def lv1
    using old fr_foot_below[OF fr] by auto
  have fr1: "frame_rel cg fm st ?ms1'"
    by (rule frame_rel_keeps[OF fr k]) (simp_all add: wd wf0 nx gl)
  have fr2: "frame_rel cg (fm \<lparr> FM_Foot := F0 \<rparr>) st ?ms1'"
    by (rule frame_rel_foot[OF fr1 F0]) (use F0b in simp)
  have mem1: "MS_Mem ?ms1' = MS_Mem ms0" by simp

  (* The fields of the new frame map. *)
  have fmT: "FM_Typing fm0 = FM_Typing fm" and fmR: "FM_Regions fm0 = FM_Regions fm"
    and fmB: "FM_Bound fm0 = FM_Bound fm" and fmA: "FM_Alias fm0 = FM_Alias fm"
    and fmF: "FM_Foot fm0 = F0" and fmM: "FM_Mut fm0 = FM_Mut fm"
    and fmG: "FM_GRegion fm0 = FM_GRegion fm" and fmFun: "FM_Fun fm0 = f"
    and fmH: "FM_Heap fm0 = FM_Heap fm" and fmBase: "FM_Base fm0 = MM_Next (MS_Mem ms1)"
    unfolding fm0 by simp_all

  (* 1. The environment. *)
  have wf': "tyenv_well_formed (CG_TyEnv ?cg0)" by (simp add: par_env_wf[OF info len dist])
  have tables': "same_tables (CG_TyEnv ?cg0)" by (simp add: par_env_tables)
  have notghost': "TE_FunctionGhost (CG_TyEnv ?cg0) = NotGhost" by (simp add: par_env_ghost ng)

  (* 2. The Core state matches it. *)
  have ab: "TE_AbstractTypes (CG_TyEnv cg) = {||}"
    using fr_matches[OF fr] unfolding state_matches_env_def by blast
  have matches': "state_matches_env ?st0 (CG_TyEnv ?cg0) (FM_Typing fm0)"
    using cleared_state_matches_partial_env_zero[OF fr_matches[OF fr] tylen tywk refl,
            of "CF_Args cf"]
    unfolding par_env_caller[OF fr_tables[OF fr] ab] fmT by (simp add: cleared_def callee_tyargs_def)

  (* 3. The mode and the type arguments. *)
  have mode': "IS_Ghost ?st0 = NotGhost" using fr_mode[OF fr] by simp
  have complete': "typesubst_complete (IS_TyArgs ?st0)"
    unfolding typesubst_complete_def cleared_simps
  proof
    fix ty assume "ty \<in> fmran' (callee_tyargs st info tys)"
    from callee_tyargs_ran[OF this] obtain t where t: "t \<in> set tys" and ty: "ty = ity st t" by blast
    from tycp t have "is_complete_type t" by (simp add: list_all_iff)
    then show "is_complete_type ty" unfolding ty by (rule fr_ity_complete[OF fr])
  qed
  have math_free': "\<forall>ty \<in> fmran' (IS_TyArgs ?st0). math_free ty"
    unfolding cleared_simps
  proof
    fix ty assume "ty \<in> fmran' (callee_tyargs st info tys)"
    from callee_tyargs_ran[OF this] obtain t where t: "t \<in> set tys" and ty: "ty = ity st t" by blast
    from tyrt t have "is_runtime_type (CG_TyEnv cg) t" by (simp add: list_all_iff)
    then have "math_free t" by (rule is_runtime_type_math_free)
    then show "math_free ty" unfolding ty
      by (rule math_free_subst) (use fr_tyargs_math_free[OF fr] in \<open>auto intro: fmran'I\<close>)
  qed
  have world': "IS_World ?st0 = MS_World ms0" using fr_world[OF fr] by (simp add: wd)

  (* 6 to 8, 12, 13: the cells are the caller's, in the same memory. *)
  have cells': "cells_rep fm0 ?st0 ms0"
    using fr_cells[OF fr2] unfolding cells_rep_def by (simp add: fmT fmR fmB fmA)
  have globals': "globals_rep genv enc hmap (MS_Mem ms0) (IS_Globals ?st0) (FM_GRegion fm0)"
    using fr_globals[OF fr2] by (simp add: fmG)
  have foot': "foot_ok fm0 ?st0 ms0"
    using fr_foot[OF fr2] unfolding foot_ok_def by (simp add: fmT fmR fmA fmF fmG)
  have owned': "mut_owned fm0 ?st0 ms0"
    using fr_owned[OF fr2] unfolding mut_owned_def by (simp add: fmT fmR fmA fmM fmG fmH)
  have alias': "alias_ok fm0 ?st0"
    using fr_alias[OF fr2] unfolding alias_ok_def by (simp add: fmT fmR fmA fmM fmG)
  have heap': "heap_ok fm0 ?st0 ms0"
  proof -
    note H = fr_heap[OF fr2]
    note Ft = fr_foot[OF fr1]
    have below: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms1)}" by (rule fr_foot_below[OF fr])
    have g1: "fst (FM_GRegion fm g) < MM_Next (MS_Mem ms1)"
      and g2: "cell_reach genv enc (MS_Mem ms0) ty v (FM_GRegion fm g) \<subseteq> {..<MM_Next (MS_Mem ms1)}"
      if "fmlookup (IS_Globals st) g = Some v" and "fmlookup (TE_GlobalVars genv) g = Some ty" for g v ty
      using foot_ok_global[OF Ft that] foot_ok_global_reach[OF Ft that] below by auto
    show ?thesis
      unfolding heap_ok_def fmT fmR fmB fmA fmH fmG fmBase cleared_simps
      using heap_ok_below[OF H] heap_ok_bound[OF H] heap_ok_cell[OF H] g1 g2 by simp
  qed

  (* 9. The variables: the globals, which no local shadows. *)
  have vars': "vars_rel ?cg0 fm0 ?st0 ms0"
    unfolding vars_rel_def
  proof (intro allI impI)
    fix x rep assume lk: "fmlookup (CG_Vars ?cg0) x = Some rep"
    then obtain ty where gty: "fmlookup (TE_GlobalVars genv) x = Some ty" and rep: "rep = global_rep x ty"
      by (auto simp: global_reps_def)
    have "global_var_in_state_with_type st (CG_TyEnv cg) x ty"
      using fr_matches[OF fr] gty same_tablesD(5)[OF fr_tables[OF fr]]
      unfolding state_matches_env_def global_vars_exist_in_state_def by simp
    then obtain v where gv: "fmlookup (IS_Globals st) x = Some v"
      unfolding global_var_in_state_with_type_def by (auto split: option.splits)
    have vl: "var_loc ?st0 x = Some (CL_Global x)" unfolding var_loc_def by (simp add: gv)
    from fr_gvars[OF fr] gty obtain b where rg: "FM_GRegion fm x = (b, 0)"
      and mg: "fmlookup (MS_Globals ms1) x
               = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
      unfolding gvars_ok_def by blast
    have nl: "fmlookup (MS_Locals ms0) x = None" using nog gty by (auto simp: fmdomI)
    have lv: "MiniCSemantics.lookup_var ms0 x
              = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
      unfolding MiniCSemantics.lookup_var_def nl gl mg by simp
    have ra: "rep_at fm0 (IS_TyArgs ?st0) ms0 rep (loc_root fm0 (CL_Global x))"
      unfolding rep global_rep_def using lv by (cases "scalar_ty ty") (simp_all add: fmG rg gty)
    have rk: "rep_kind_ok sty rep" if "tyenv_lookup_var (CG_TyEnv ?cg0) x = Some sty" for sty
    proof -
      from that have "sty = ty"
        by (simp add: tyenv_lookup_var_def partial_body_env_for_zero par_env_globals gty)
      then show ?thesis unfolding rep global_rep_def by (cases "scalar_ty ty") simp_all
    qed
    show "(\<exists>loc. var_loc ?st0 x = Some loc \<and> rep_at fm0 (IS_TyArgs ?st0) ms0 rep (loc_root fm0 loc))
          \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv ?cg0) x = Some sty \<longrightarrow> rep_kind_ok sty rep)"
      using vl ra rk by blast
  qed

  (* 10. The size parameters, within the bound of the callee. *)
  have sizes': "sizes_rel ?cg0 fm0 ?st0 ms0"
    unfolding sizes_rel_def
  proof (intro allI impI)
    fix T assume "T |\<in>| TE_TypeVars (CG_TyEnv ?cg0)"
    then have "T \<in> set (FI_TyArgs info)" by (simp add: par_env_tvs fset_of_list.rep_eq)
    then obtain i where i: "i < length tys" and T: "T = FI_TyArgs info ! i"
      using tylen by (auto simp: in_set_conv_nth)
    have a: "asz ?st0 T = gsz genv enc (ity st (tys ! i))" unfolding T by (rule asz_cleared[OF dty tylen i])
    have b: "gsz genv enc (ity st (tys ! i)) \<le> fun_bound P m f T"
      unfolding gsz_ity T using callokD[OF cok info i] i tylen by simp
    show "var_holds (FM_Foot fm0) ms0 (size_param T) CTy_U64 (MV_U64 (int (asz ?st0 T)))
          \<and> asz ?st0 T \<le> fun_bound P m (FM_Fun fm0) T"
      unfolding fmF fmFun a using sizes[rule_format, OF i] b unfolding T by simp
  qed

  have ret': "CG_Ret ?cg0 = ret_kind (TE_ReturnType (CG_TyEnv ?cg0))" by (simp add: par_env_ret)
  have funs': "funs_rel ?st0" by (rule funs_rel_cong[OF fr_funs[OF fr]]) simp
  have gvars': "gvars_ok fm0 ms0" by (rule gvars_ok_cong[OF fr_gvars[OF fr] gl fmG])
  have hf': "FM_Heap fm0 \<subseteq> FM_Foot fm0" unfolding fmH fmF using fr_heap_foot[OF fr] F0 by blast
  show ?thesis
    unfolding frame_rel_def
    using wf' tables' notghost' matches' mode' complete' math_free' world' wf0
      cells' globals' foot' owned' vars' sizes' ret' heap' alias' funs' gvars' hf'
    by (intro conjI)
qed


section \<open>One by-value parameter\<close>

(* Core binds the k-th parameter, a by-value one, to a new const cell that
   holds the value of the argument. The cell's region r is where the bytes
   of the value are: the block of the parameter's own variable for a scalar
   parameter, the place of the argument, which the variable holds, for any
   other. This is frame_rel_push with the environments of the parameters. *)
lemma frame_rel_param:
  fixes stk :: "'w InterpState" and ms0 :: "'w MState"
  assumes fr: "frame_rel (par_cg f cf info k) fmk stk ms0"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and k: "k < length (FI_TmArgs info)" and kth: "FI_TmArgs info ! k = (pty, Var, gh)"
    and vt: "value_has_type genv v (ity stk pty)"
    and va: "val_at (FM_Foot fmk) ms0 (region_ptr r) (ity stk pty) v"
    and ra: "rep_at fmk (IS_TyArgs stk) ms0 (param_rep (CF_Args cf ! k) pty Var) (r, ity stk pty, [])"
    and bnd: "bnd \<le> MM_Next (MS_Mem ms0)"
    and rbnd: "cell_reach genv enc (MS_Mem ms0) (ity stk pty) v r \<subseteq> FM_Heap fmk \<union> {..<bnd}"
  shows "frame_rel (par_cg f cf info (Suc k)) (fm_push fmk (ity stk pty) r bnd)
           (bind_const_local (CF_Args cf ! k) v stk) ms0"
proof -
  let ?x = "CF_Args cf ! k"
  let ?ek = "partial_body_env_for genv (CF_Args cf) info k"
  let ?eS = "partial_body_env_for genv (CF_Args cf) info (Suc k)"
  let ?st' = "bind_const_local ?x v stk"
  have kn: "k < length (CF_Args cf)" using k len by simp
  have ng: "FI_Ghost info = NotGhost" by (rule fun_info_exec(1)[OF info])
  have step: "?eS = ?ek \<lparr> TE_LocalVars := fmupd ?x pty (TE_LocalVars ?ek),
                          TE_ConstLocals := finsert ?x (TE_ConstLocals ?ek) \<rparr>"
    using partial_body_env_for_step[OF k kn kth refl dist, of genv] by simp
  have vt': "value_has_type ?ek v (apply_subst (IS_TyArgs stk) pty)"
    using vt by (simp add: value_has_type_ground_cong_env[OF partial_body_env_for_fields(5) partial_body_env_for_fields(4)])
  have cn: "const_locals_match stk ?ek"
    using fr_matches[OF fr] unfolding state_matches_env_def by simp
  have matches': "state_matches_env ?st' ?eS (FM_Typing fmk @ [ity stk pty])"
  proof (rule state_matches_env_add_local[OF _ vt'])
    show "state_matches_env stk ?ek (FM_Typing fmk)" using fr_matches[OF fr] by simp
    show "(stk \<lparr> IS_Store := IS_Store stk @ [v] \<rparr>, length (IS_Store stk)) = alloc_store stk v" by simp
    show "?st' = (stk \<lparr> IS_Store := IS_Store stk @ [v] \<rparr>)
                   \<lparr> IS_Locals := fmupd ?x (length (IS_Store stk)) (IS_Locals (stk \<lparr> IS_Store := IS_Store stk @ [v] \<rparr>)),
                     IS_Refs := fmdrop ?x (IS_Refs (stk \<lparr> IS_Store := IS_Store stk @ [v] \<rparr>)),
                     IS_ConstLocals := finsert ?x (IS_ConstLocals stk) \<rparr>"
      by (simp add: Let_def)
    show "?eS = ?ek \<lparr> TE_LocalVars := fmupd ?x pty (TE_LocalVars ?ek),
                      TE_ConstLocals := finsert ?x (TE_ConstLocals ?ek) \<rparr>" by (rule step)
    show "const_locals_match ?st' ?eS"
      using cn unfolding const_locals_match_def step by (simp add: Let_def)
  qed
  have "frame_rel (par_cg f cf info (Suc k))
          ((fm_push fmk (ity stk pty) r bnd) \<lparr> FM_Foot := FM_Foot fmk, FM_Mut := FM_Mut fmk \<rparr>) ?st' ms0"
  proof (rule frame_rel_push[OF fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ subset_refl fr_foot_below[OF fr] va _ _ bnd rbnd])
    show "CG_Vars (par_cg f cf info (Suc k)) = fmupd ?x (param_rep ?x pty Var) (CG_Vars (par_cg f cf info k))"
      by (rule par_cg_vars_Suc[OF k len kth])
    show "tyenv_well_formed (CG_TyEnv (par_cg f cf info (Suc k)))" by (simp add: par_env_wf[OF info len dist])
    show "same_tables (CG_TyEnv (par_cg f cf info (Suc k)))" by (simp add: par_env_tables)
    show "TE_FunctionGhost (CG_TyEnv (par_cg f cf info (Suc k))) = NotGhost" by (simp add: par_env_ghost ng)
    show "CG_Ret (par_cg f cf info (Suc k)) = ret_kind (TE_ReturnType (CG_TyEnv (par_cg f cf info (Suc k))))"
      by (simp add: par_env_ret)
    show "TE_TypeVars (CG_TyEnv (par_cg f cf info (Suc k))) = TE_TypeVars (CG_TyEnv (par_cg f cf info k))"
      by (simp add: par_env_tvs)
    show "tyenv_lookup_var (CG_TyEnv (par_cg f cf info (Suc k))) ?x = Some pty"
      by (simp add: step tyenv_lookup_var_def)
    show "tyenv_lookup_var (CG_TyEnv (par_cg f cf info (Suc k))) y = tyenv_lookup_var (CG_TyEnv (par_cg f cf info k)) y"
      if "y \<noteq> ?x" for y
      using that by (simp add: step tyenv_lookup_var_def cong: option.case_cong)
    show "state_matches_env ?st' (CG_TyEnv (par_cg f cf info (Suc k))) (FM_Typing fmk @ [ity stk pty])"
      using matches' by simp
    show "IS_Store ?st' = IS_Store stk @ [v]" "IS_Globals ?st' = IS_Globals stk"
      "IS_TyArgs ?st' = IS_TyArgs stk" "IS_World ?st' = IS_World stk" "IS_Ghost ?st' = IS_Ghost stk"
      by (simp_all add: Let_def)
    show "var_loc ?st' y = (if y = ?x then Some (CL_Cell (length (IS_Store stk)) []) else var_loc stk y)" for y
      by (rule var_loc_bind_const)
    show "rep_at (fmk \<lparr> FM_Foot := FM_Foot fmk \<rparr>) (IS_TyArgs stk) ms0 (param_rep ?x pty Var) (r, ity stk pty, [])"
      using ra by simp
    show "rep_kind_ok pty (param_rep ?x pty Var)"
      by (cases "scalar_ty pty") (simp_all add: param_rep_def param_by_ptr_def)
    show "FM_Mut fmk = FM_Mut fmk \<or> (FM_Mut fmk = insert (length (IS_Store stk)) (FM_Mut fmk)
                 \<and> is_complete_type (ity stk pty)
                 \<and> fst r \<notin> FM_Foot fmk \<and> cell_reach genv enc (MS_Mem ms0) (ity stk pty) v r = {}
                 \<and> val_owned genv enc (MS_Mem ms0) (ity stk pty) v
                      (the (region_bytes genv enc (MS_Mem ms0) (ity stk pty) r)))" by simp
    show "IS_Functions ?st' = IS_Functions stk" by (simp add: Let_def)
  qed
  moreover have "(fm_push fmk (ity stk pty) r bnd) \<lparr> FM_Foot := FM_Foot fmk, FM_Mut := FM_Mut fmk \<rparr>
                 = fm_push fmk (ity stk pty) r bnd"
    by (simp add: fm_push_def)
  ultimately show ?thesis by simp
qed


section \<open>All the parameters of a function without ref parameters\<close>

(* What is the same in the frame map and the Core state after k by-value
   parameters as in the frame map fm0 and the cleared state st0 of
   frame_rel_enter0: the frame map has k more cells and is otherwise fm0; the
   Core state has no reference, and its locals are const and in new cells. *)
definition par_inv :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> nat \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "par_inv fm0 st0 k fmk stk \<longleftrightarrow>
     FM_Fun fmk = FM_Fun fm0 \<and> FM_Foot fmk = FM_Foot fm0 \<and> FM_Mut fmk = FM_Mut fm0
     \<and> FM_Heap fmk = FM_Heap fm0 \<and> FM_Base fmk = FM_Base fm0 \<and> FM_StoreBase fmk = FM_StoreBase fm0
     \<and> FM_Ret fmk = FM_Ret fm0 \<and> FM_Wr fmk = FM_Wr fm0 \<and> FM_GRegion fmk = FM_GRegion fm0
     \<and> IS_TyArgs stk = IS_TyArgs st0 \<and> IS_Refs stk = fmempty
     \<and> length (IS_Store stk) = length (IS_Store st0) + k
     \<and> (\<forall>x a. fmlookup (IS_Locals stk) x = Some a \<longrightarrow> x |\<in>| IS_ConstLocals stk \<and> length (IS_Store st0) \<le> a)
     \<and> FM_Keep fmk = FM_Keep fm0"

lemma par_inv_0: "IS_Refs st0 = fmempty \<Longrightarrow> IS_Locals st0 = fmempty \<Longrightarrow> par_inv fm0 st0 0 fm0 st0"
  unfolding par_inv_def by simp

lemma par_invD:
  assumes "par_inv fm0 st0 k fmk stk"
  shows pi_fun: "FM_Fun fmk = FM_Fun fm0" and pi_foot: "FM_Foot fmk = FM_Foot fm0"
    and pi_mut: "FM_Mut fmk = FM_Mut fm0" and pi_heap: "FM_Heap fmk = FM_Heap fm0"
    and pi_base: "FM_Base fmk = FM_Base fm0" and pi_store_base: "FM_StoreBase fmk = FM_StoreBase fm0"
    and pi_ret: "FM_Ret fmk = FM_Ret fm0" and pi_wr: "FM_Wr fmk = FM_Wr fm0"
    and pi_gregion: "FM_GRegion fmk = FM_GRegion fm0"
    and pi_tyargs: "IS_TyArgs stk = IS_TyArgs st0" and pi_refs: "IS_Refs stk = fmempty"
    and pi_len: "length (IS_Store stk) = length (IS_Store st0) + k"
    and pi_locals: "\<And>x a. fmlookup (IS_Locals stk) x = Some a \<Longrightarrow> x |\<in>| IS_ConstLocals stk \<and> length (IS_Store st0) \<le> a"
    and pi_keep: "FM_Keep fmk = FM_Keep fm0"
  using assms unfolding par_inv_def by blast+

(* The fold of process_one_arg over the arguments of a function whose
   parameters are all by value. Each argument i has a value, typed at the
   parameter's type under the callee's type arguments tya, represented at a
   region r that the parameter's variable denotes (param_rep), and reaching
   only heap blocks and blocks below bnd. *)
lemma frame_rel_params:
  fixes stn :: "'w InterpState" and ms0 :: "'w MState"
  assumes info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and n: "n = length (FI_TmArgs info)"
    and la: "length ifargs = n" and names: "map fst ifargs = CF_Args cf"
    and lr: "length rrs = n" and lv: "length vrs = n"
    and allvar: "\<forall>i < n. fst (snd (FI_TmArgs info ! i)) = Var \<and> fst (snd (ifargs ! i)) = Var"
    and arg: "\<forall>i < n. \<exists>v r. vrs ! i = Inr v
                 \<and> value_has_type genv v (apply_subst tya (fst (FI_TmArgs info ! i)))
                 \<and> val_at (FM_Foot fm0) ms0 (region_ptr r) (apply_subst tya (fst (FI_TmArgs info ! i))) v
                 \<and> rep_at fm0 tya ms0 (param_rep (CF_Args cf ! i) (fst (FI_TmArgs info ! i)) Var)
                      (r, apply_subst tya (fst (FI_TmArgs info ! i)), [])
                 \<and> cell_reach genv enc (MS_Mem ms0) (apply_subst tya (fst (FI_TmArgs info ! i))) v r
                    \<subseteq> FM_Heap fm0 \<union> {..<bnd}"
    and bnd: "bnd \<le> MM_Next (MS_Mem ms0)"
    and tya: "IS_TyArgs st0 = tya"
    and k: "k \<le> n" and fr: "frame_rel (par_cg f cf info k) fmk stk ms0" and inv: "par_inv fm0 st0 k fmk stk"
    and fold: "fold process_one_arg (drop k (zip ifargs (zip rrs vrs))) (Inr stk) = Inr stn"
  shows "\<exists>fmn. frame_rel (par_cg f cf info n) fmn stn ms0 \<and> par_inv fm0 st0 n fmn stn"
  using k fr inv fold
proof (induction "n - k" arbitrary: k fmk stk)
  case 0
  then have kn: "k = n" by simp
  have "drop k (zip ifargs (zip rrs vrs)) = []" unfolding kn using la lr lv by simp
  with "0.prems"(4) have "stk = stn" by simp
  with "0.prems"(2,3) show ?case unfolding kn by blast
next
  case (Suc j)
  let ?tuples = "zip ifargs (zip rrs vrs)"
  let ?x = "CF_Args cf ! k"
  from Suc.hyps(2) have kn: "k < n" by simp
  note frk = Suc.prems(2) and invk = Suc.prems(3)
  have lt: "length ?tuples = n" using la lr lv by simp
  have dr: "drop k ?tuples = (ifargs ! k, rrs ! k, vrs ! k) # drop (Suc k) ?tuples"
    using Cons_nth_drop_Suc[of k ?tuples, symmetric] kn lt la lr lv by simp
  obtain x vor g where ik: "ifargs ! k = (x, vor, g)" by (rule prod_cases3)
  have vor: "vor = Var" using allvar kn ik by auto
  have x: "x = ?x"
  proof -
    have "map fst ifargs ! k = fst (ifargs ! k)" using kn la by simp
    then show ?thesis unfolding names ik by simp
  qed
  obtain pty pv gh where kth0: "FI_TmArgs info ! k = (pty, pv, gh)" by (rule prod_cases3)
  have kth: "FI_TmArgs info ! k = (pty, Var, gh)" using allvar kn kth0 by auto
  from arg[rule_format, OF kn] obtain v r where vk: "vrs ! k = Inr v"
    and vt: "value_has_type genv v (apply_subst tya pty)"
    and va: "val_at (FM_Foot fm0) ms0 (region_ptr r) (apply_subst tya pty) v"
    and ra: "rep_at fm0 tya ms0 (param_rep ?x pty Var) (r, apply_subst tya pty, [])"
    and rb: "cell_reach genv enc (MS_Mem ms0) (apply_subst tya pty) v r \<subseteq> FM_Heap fm0 \<union> {..<bnd}"
    unfolding kth by auto
  have ta: "IS_TyArgs stk = tya" using pi_tyargs[OF invk] tya by simp
  let ?st' = "bind_const_local ?x v stk"
  let ?fm' = "fm_push fmk (ity stk pty) r bnd"
  have step: "process_one_arg (ifargs ! k, rrs ! k, vrs ! k) (Inr stk) = Inr ?st'"
    unfolding ik vor vk x by simp
  have fold': "fold process_one_arg (drop (Suc k) ?tuples) (Inr ?st') = Inr stn"
    using Suc.prems(4) unfolding dr by (simp add: step)
  have kl: "k < length (FI_TmArgs info)" using kn n by simp
  have ra': "rep_at fmk (IS_TyArgs stk) ms0 (param_rep ?x pty Var) (r, ity stk pty, [])"
    unfolding ta
    by (rule rep_at_foot_mono[THEN conjunct1, rule_format, OF _ ra]) (simp add: pi_foot[OF invk])
  have fr': "frame_rel (par_cg f cf info (Suc k)) ?fm' ?st' ms0"
    by (rule frame_rel_param[OF frk info len dist kl kth])
       (use vt va ra' bnd rb in \<open>simp_all add: ta pi_foot[OF invk] pi_heap[OF invk]\<close>)
  have inv': "par_inv fm0 st0 (Suc k) ?fm' ?st'"
    using invk unfolding par_inv_def by (auto simp: fm_push_def Let_def)
  have "j = n - Suc k" using Suc.hyps(2) by simp
  from Suc.hyps(1)[OF this _ fr' inv' fold'] kn show ?case by simp
qed

end

end
