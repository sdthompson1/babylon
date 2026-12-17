theory ElabDeclCorrect
  imports ElabDecl ElabStmtCorrect ConstFoldCorrect "../core/LinkCollapse"
          "../core/AllocLevelSubst" "../util/FSetExtras"
begin

(* Correctness of the declaration-list elaborator: "elaboration produces
   well-typed modules".

   Elaboration does not on its own produce a well-typed CoreModule: a module
   elaborated in isolation refers to types/constants/functions it does not
   itself declare (i.e. its imports), so its raw output has dangling references.
   Well-typedness is established when it is linked with a module supplying
   those references:

     If I is a well-typed CoreModule with an empty substitution, and
     elaborating some declarations in CM_TyEnv I produces M, and
     link_modules [I, M] succeeds producing L, then L is well-typed.

   (The empty-substitution hypothesis is no restriction in practice: the
   contexts the pipeline elaborates against are links of interface faces
   only, and interface elaboration never realizes an abstract type, so
   those contexts always carry empty substitutions. It buys a lot: I is
   already normalized, CM_TyEnv I is directly tyenv_well_formed, and the
   merged substitution of the link is CM_TypeSubst M alone.)

   Note the contrast with link_preserves_well_typed: there BOTH operands are
   independently well-typed and linking preserves that; here M is NOT
   well-typed in isolation, and the link is what closes it.

   The heart of the proof is a fold invariant on elab_declaration_list,
   stated below as elab_decls_invariant: the elaborator's state env is the
   substitution image of the context combined with the module's recorded
   declarations, and everything recorded so far typechecks in the state env.
   This file defines the invariant and states the main lemmas; the proofs
   (the per-declaration preservation induction, and the final link-step
   assembly) follow separately. *)


(* ========================================================================== *)
(* Metavariable freshness of declaration binders                              *)
(* ========================================================================== *)

(* The statement/term elaborator requires every in-scope type variable to be
   distinct from every metavariable name (the "tyvar_fresh_ok n next_mv" entry
   invariant of elab_statement_correct); since the metavariable counter
   restarts at 0 for each declaration, we need the binders fresh at 0, i.e.
   never of the mv_name shape at all. elab_declarations checks this at runtime
   (check_decl_tyvar_names in ElabDecl.thy, a strictly stronger reject-'?'
   check), so successful elaboration implies it - see
   elab_declarations_decls_fresh below. *)
definition decl_tyvars_fresh_ok :: "BabDeclaration \<Rightarrow> bool" where
  "decl_tyvars_fresh_ok d = list_all (\<lambda>n. tyvar_fresh_ok n 0) (decl_tyvar_binders d)"

(* The runtime check implies the freshness predicate: a metavariable name
   always begins with '?'. *)
lemma check_decl_tyvar_names_fresh_ok:
  assumes "check_decl_tyvar_names d = []"
  shows "decl_tyvars_fresh_ok d"
proof -
  have no_qm: "\<forall>n \<in> set (decl_tyvar_binders d). \<not> (n \<noteq> [] \<and> hd n = CHR ''?'')"
    using assms unfolding check_decl_tyvar_names_def
    by (auto split: if_splits)
  have "\<And>i. mv_name i \<noteq> [] \<and> hd (mv_name i) = CHR ''?''"
    unfolding mv_name_def by simp
  with no_qm have "\<forall>n \<in> set (decl_tyvar_binders d). tyvar_fresh_ok n 0"
    unfolding tyvar_fresh_ok_def by fastforce
  then show ?thesis
    unfolding decl_tyvars_fresh_ok_def by (simp add: list_all_iff)
qed

(* Success of elab_declarations implies binder-freshness of its input: the
   runtime guard checked it. This is what lets the correctness theorems state
   freshness as a consequence of success rather than as a side condition. *)
lemma elab_declarations_decls_fresh:
  assumes "elab_declarations env elabEnv ownAbstract ctxGlobals decls = Inr r"
  shows "list_all decl_tyvars_fresh_ok decls"
proof -
  have "concat (map check_decl_tyvar_names decls) = []"
    using assms unfolding elab_declarations_def Let_def
    by (auto split: if_splits)
  then have "\<forall>d \<in> set decls. check_decl_tyvar_names d = []"
    by auto
  then show ?thesis
    using check_decl_tyvar_names_fresh_ok by (simp add: list_all_iff)
qed


(* ========================================================================== *)
(* The array-dimension rewrite                                                *)
(* ========================================================================== *)

(* elab_declaration first rewrites the declaration's array dimensions to
   literals and then dispatches on the result. The correctness lemmas below
   are proved for the dispatcher and lifted to elab_declaration through this
   elimination rule, together with the shape-preservation facts for the
   rewrite (map_dims_declaration_Inr_cases in BabMapDims.thy): the rewrite
   changes only the types and terms inside the declaration, never its name,
   type parameters, or which optional fields are present. *)
lemma elab_declaration_Inr_elim:
  assumes "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr r"
  obtains d' where
    "map_dims_declaration (eval_dim_term env elabEnv (ctxGlobals ++\<^sub>f CM_GlobalVars m)) d
       = Inr d'"
    and "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d' = Inr r"
  using assms unfolding elab_declaration_def
  by (auto split: sum.splits)

(* The rewrite keeps the type-variable binders, hence their freshness. *)
lemma map_dims_declaration_tyvar_binders:
  assumes "map_dims_declaration f d = Inr d'"
  shows "decl_tyvar_binders d' = decl_tyvar_binders d"
  using assms by (cases rule: map_dims_declaration_Inr_cases) simp_all

lemma map_dims_declaration_tyvars_fresh_ok:
  assumes "map_dims_declaration f d = Inr d'"
  shows "decl_tyvars_fresh_ok d' = decl_tyvars_fresh_ok d"
  unfolding decl_tyvars_fresh_ok_def
  by (simp add: map_dims_declaration_tyvar_binders[OF assms])


(* ========================================================================== *)
(* The state env as a function of the context and the module                  *)
(* ========================================================================== *)

(* The elaborator's state env, reconstructed from the (fixed) context env and
   the (growing) module: field-wise combination of the context with the
   module's recorded declarations - definition maps right-biased-unioned,
   the two type-variable fields and the abstract-type level map
   unioned minus the domain of the module's substitution (a realized abstract
   type is no longer abstract) - with the module's substitution then applied to
   all recorded signatures.
   The scope fields (locals, return type, proof fields) are inherited from the
   context, which is at module scope.

   The field formulas deliberately mirror link_result on the two-module list
   [context, m] followed by normalize_module's env rewrite: when the link of
   the context's module and m succeeds, the state env IS the normalized linked
   env. That equation is the M-side of the final assembly. *)
definition module_context_env :: "CoreTyEnv \<Rightarrow> CoreModule \<Rightarrow> CoreTyEnv" where
  "module_context_env ctx m =
     apply_subst_to_tyenv (CM_TypeSubst m)
       (ctx \<lparr>
          TE_GlobalVars := TE_GlobalVars ctx ++\<^sub>f TE_GlobalVars (CM_TyEnv m),
          TE_TypeVars := (TE_TypeVars ctx |\<union>| TE_TypeVars (CM_TyEnv m))
                           |-| fmdom (CM_TypeSubst m),
          TE_RuntimeTypeVars := (TE_RuntimeTypeVars ctx |\<union>| TE_RuntimeTypeVars (CM_TyEnv m))
                           |-| fmdom (CM_TypeSubst m),
          TE_AbstractAllocLevels :=
            fmdrop_fset (fmdom (CM_TypeSubst m))
              (TE_AbstractAllocLevels ctx ++\<^sub>f TE_AbstractAllocLevels (CM_TyEnv m)),
          TE_Functions := TE_Functions ctx ++\<^sub>f TE_Functions (CM_TyEnv m),
          TE_Datatypes := TE_Datatypes ctx ++\<^sub>f TE_Datatypes (CM_TyEnv m),
          TE_DataCtors := TE_DataCtors ctx ++\<^sub>f TE_DataCtors (CM_TyEnv m),
          TE_DataCtorsByType := TE_DataCtorsByType ctx ++\<^sub>f TE_DataCtorsByType (CM_TyEnv m)
        \<rparr>)"


(* ========================================================================== *)
(* Standing facts about the elaboration context                               *)
(* ========================================================================== *)

(* The facts about the (fixed) context env and ownAbstract set that the fold
   invariant carries along unchanged: the context is a well-formed module-scope
   env; the realizable abstract types are among the context's abstract types;
   and the context's type variables and function type parameters are all
   metavariable-fresh. (When the context is CM_TyEnv I for a well-typed
   normalized I, the first two conjuncts come from I's well-typedness.) *)
definition elab_context_ok :: "CoreTyEnv \<Rightarrow> string fset \<Rightarrow> bool" where
  "elab_context_ok env0 ownAbstract =
    (tyenv_well_formed env0
     \<and> tyenv_module_scope env0
     \<and> ownAbstract |\<subseteq>| TE_TypeVars env0
     \<and> (\<forall>n. n |\<in>| TE_TypeVars env0 \<longrightarrow> tyvar_fresh_ok n 0)
     \<and> (\<forall>name info. fmlookup (TE_Functions env0) name = Some info \<longrightarrow>
          list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)))"


(* ========================================================================== *)
(* The fold invariant                                                         *)
(* ========================================================================== *)

(* The invariant maintained by elab_declaration over the state triple
   (env, elabEnv, m), with env0 the (fixed) context env and ownAbstract the
   (fixed) set of realizable abstract types. The conjuncts:

   - the standing context facts (elab_context_ok);
   - env is exactly the context combined with the module and resolved through
     the module's substitution (module_context_env) - the single equation from
     which the M-side of the link assembly falls out;
   - the module satisfies the standing structural invariant
     (core_module_invariant: idempotent capture-avoiding substitution, its
     own type parameters apart from its abstract types, substitution domain
     disjoint from its own abstract types, module scope);
   - the module's own abstract types are new names, not realizable ones
     (needed to keep the substitution domain disjoint from TE_TypeVars
     (CM_TyEnv m) when a realization is recorded);
   - the state env is well-formed and the elab env is well-formed over it
     (the entry conditions of the term/statement elaborator lemmas);
   - the substitution's ranges are well-kinded in the state env, and complete
     (an abstract type is only ever realized by a complete type); both must
     hold to survive into core_module_well_typed of the link;
   - only ownAbstract names are realized, and realized names keep their
     EE_Typedefs entry (so a later declaration of the same name is caught by
     type_name_in_scope - the state env has forgotten the name, the typedef
     table has not);
   - no name touched by the substitution (domain or range tyvars) is a bound
     type parameter anywhere in scope: functions' FI_TyArgs, data constructor
     tyvars, or typedef parameters, across BOTH the context's entries and the
     module's own. Strictly stronger than capture_avoiding m; the typedef
     clause is needed because apply_realization rewrites typedef ranges
     binder-blindly, and the context clause because the final link's capture
     check spans both modules;
   - metavariable freshness: every in-scope type variable, and every type
     parameter of every function in scope, is metavariable-fresh (entry
     conditions for elaborating later declarations' bodies at counter 0);
   - everything recorded so far typechecks in the state env: the module's
     globals and functions, with the substitution applied (phrased via
     normalize_module m, whose globals/bodies are exactly the substituted
     ones). Entries recorded before a realization are re-established by the
     substitution-preservation engine when the realization rewrites env;
     entries recorded after are born resolved (their types avoid the
     substitution domain, so applying it is the identity);
   - the context's global-constant values (ctxGlobals, fixed throughout the
     fold) remain well typed in the state env. Together with the module's own
     globals conjunct this is exactly the premise fold_const_type_preservation needs when
     a constant initializer is evaluated against
     ctxGlobals ++f CM_GlobalVars m. The conjunct is stated over the evolving
     env (not env0) because value_has_type reads the datatype tables, which
     grow and get rewritten as declarations are elaborated; it survives each
     step by the same extension/substitution transfer lemmas as the module's
     own globals conjunct. *)
definition elab_decls_invariant ::
  "CoreTyEnv \<Rightarrow> string fset \<Rightarrow> (string, CoreValue) fmap \<Rightarrow> CoreTyEnv \<Rightarrow> ElabEnv
   \<Rightarrow> CoreModule \<Rightarrow> bool" where
  "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m =
    (elab_context_ok env0 ownAbstract
     \<and> env = module_context_env env0 m
     \<and> core_module_invariant m
     \<and> ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}
     \<and> tyenv_well_formed env
     \<and> elabenv_well_formed env elabEnv
     \<and> typesubst_well_kinded env (CM_TypeSubst m)
     \<and> typesubst_complete (CM_TypeSubst m)
     \<and> fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract
     \<and> fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)
     \<and> subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}
     \<and> (\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0)
     \<and> (\<forall>name info. fmlookup (TE_Functions env) name = Some info \<longrightarrow>
          list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info))
     \<and> module_globals_well_typed env ctxGlobals
     \<and> module_globals_well_typed env (CM_GlobalVars (normalize_module m))
     \<and> module_functions_well_typed env (CM_Functions (normalize_module m)))"


(* ========================================================================== *)
(* The invariant holds initially                                              *)
(* ========================================================================== *)

(* At the start of the fold the module is empty, so the state env is the
   context itself and almost every conjunct is trivial or comes straight from
   the two assumptions. *)
lemma elab_decls_invariant_init:
  assumes ctx: "elab_context_ok env0 ownAbstract"
      and ee: "elabenv_well_formed env0 elabEnv0"
      and gv: "module_globals_well_typed env0 ctxGlobals"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env0 elabEnv0 empty_core_module"
proof -
  have env_eq: "module_context_env env0 empty_core_module = env0"
    unfolding module_context_env_def empty_core_module_def empty_module_tyenv_def
    by (simp add: funion_fempty_right)
  have inv: "core_module_invariant empty_core_module"
    unfolding core_module_invariant_def capture_avoiding_def
              module_tyvars_fresh_def tyenv_ctor_tyvars_fresh_def tyenv_fun_tyvars_fresh_def
              tyenv_module_scope_def empty_core_module_def empty_module_tyenv_def
    by simp
  have norm: "normalize_module empty_core_module = empty_core_module"
    by (rule normalize_module_id_when_empty) (simp add: empty_core_module_def)
  \<comment> \<open>Keep empty_core_module folded in the final goal (so env_eq, inv and norm
      match it), providing just the projections the remaining clauses need.\<close>
  have proj: "CM_TypeSubst empty_core_module = fmempty"
             "CM_GlobalVars empty_core_module = fmempty"
             "CM_Functions empty_core_module = fmempty"
             "TE_TypeVars (CM_TyEnv empty_core_module) = {||}"
    by (simp_all add: empty_core_module_def empty_module_tyenv_def)
  show ?thesis
    unfolding elab_decls_invariant_def
    using ctx ee inv gv
    by (simp add: env_eq norm proj elab_context_ok_def
                  typesubst_well_kinded_def
                  module_globals_well_typed_def module_functions_well_typed_def)
qed


(* ========================================================================== *)
(* Helpers for the per-declaration preservation proof                         *)
(* ========================================================================== *)

(* The type-variable fields of the state env, read off from its definition
   (apply_subst_to_tyenv does not touch them). *)
lemma module_context_env_tyvar_fields:
  "TE_TypeVars (module_context_env ctx m)
     = (TE_TypeVars ctx |\<union>| TE_TypeVars (CM_TyEnv m)) |-| fmdom (CM_TypeSubst m)"
  "TE_RuntimeTypeVars (module_context_env ctx m)
     = (TE_RuntimeTypeVars ctx |\<union>| TE_RuntimeTypeVars (CM_TyEnv m)) |-| fmdom (CM_TypeSubst m)"
  "TE_AbstractTypes (module_context_env ctx m)
     = (TE_AbstractTypes ctx |\<union>| TE_AbstractTypes (CM_TyEnv m)) |-| fmdom (CM_TypeSubst m)"
  "TE_AbstractAllocLevels (module_context_env ctx m)
     = fmdrop_fset (fmdom (CM_TypeSubst m))
         (TE_AbstractAllocLevels ctx ++\<^sub>f TE_AbstractAllocLevels (CM_TyEnv m))"
  unfolding module_context_env_def apply_subst_to_tyenv_def by (simp_all add: funion_fminus)

(* The realizable abstract types are covered by the state env's type
   variables together with the recorded substitution domain: they live in the
   context's TE_TypeVars, and the state env only subtracts realized
   (substitution-domain) names from that. *)
lemma elab_decls_invariant_ownAbstract_cover:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
  shows "ownAbstract |\<subseteq>| TE_TypeVars env |\<union>| fmdom (CM_TypeSubst m)"
proof -
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
    using inv unfolding elab_decls_invariant_def by blast+
  have own_sub: "ownAbstract |\<subseteq>| TE_TypeVars env0"
    using ctx unfolding elab_context_ok_def by blast
  show ?thesis
    unfolding env_eq module_context_env_tyvar_fields(1)
    using own_sub by auto
qed

(* Growing the abstract-type level map (within TE_TypeVars) preserves
   tyenv_well_formed. The clauses that read TE_AbstractTypes (the map's
   domain) only use it as (part of) the TE_TypeVars / TE_RuntimeTypeVars
   override of an inner env; the override grows pointwise, so monotonicity of
   is_well_kinded / is_runtime_type carries them over. The remaining clauses
   do not read the field. *)
lemma tyenv_well_formed_grow_abstract_types:
  assumes wf: "tyenv_well_formed env"
      and sub: "fmdom eAL |\<subseteq>| TE_TypeVars env"
      and ctor_new: "\<And>ctorName dtName tyVars payload.
                       fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)
                       \<Longrightarrow> fset_of_list tyVars |\<inter>| fmdom eAL = {||}"
      and fun_new: "\<And>funName info. fmlookup (TE_Functions env) funName = Some info
                       \<Longrightarrow> fset_of_list (FI_TyArgs info) |\<inter>| fmdom eAL = {||}"
  shows "tyenv_well_formed
           (env \<lparr> TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>)"
proof -
  let ?env' = "env \<lparr> TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>"
  from wf have
    vars_wk: "tyenv_vars_well_kinded env" and
    vars_rt: "tyenv_vars_runtime env" and
    ghost_sub: "tyenv_ghost_vars_subset env" and
    ret_wk: "tyenv_return_type_well_kinded env" and
    ret_rt: "tyenv_return_type_runtime env" and
    ret_cp: "tyenv_return_type_complete env" and
    ctors_cons: "tyenv_ctors_consistent env" and
    pay_wk: "tyenv_payloads_well_kinded env" and
    pay_cp: "tyenv_payloads_complete env" and
    ctor_dist: "tyenv_ctor_tyvars_distinct env" and
    bytype: "tyenv_ctors_by_type_consistent env" and
    fun_wk: "tyenv_fun_types_well_kinded env" and
    fun_dist: "tyenv_fun_tyvars_distinct env" and
    fun_ghost: "tyenv_fun_ghost_constraint env" and
    fun_cp: "tyenv_fun_return_types_complete env" and
    ctor_fresh: "tyenv_ctor_tyvars_fresh env" and
    fun_fresh: "tyenv_fun_tyvars_fresh env" and
    rtv_sub: "tyenv_runtime_tyvars_subset env" and
    abs_sub: "tyenv_abstract_types_subset env" and
    dt_ne: "tyenv_datatypes_nonempty env"
    unfolding tyenv_well_formed_def by blast+
  \<comment> \<open>?env' agrees with env on everything the plain-env kind check reads. The
      runtime check sees more runtime abstract types (the new ones that are
      already runtime type variables), so its ghost set can only shrink.\<close>
  have wk_cong: "\<And>ty. is_well_kinded ?env' ty = is_well_kinded env ty"
    by (rule is_well_kinded_cong_env) simp_all
  have gd_sub_raw:
    "ghost_datatypes_r env ((TE_AbstractTypes env |\<union>| fmdom eAL) |\<inter>| TE_RuntimeTypeVars env)
       \<subseteq> ghost_datatypes env"
    by (rule ghost_datatypes_r_antitone) auto
  have gd_sub: "ghost_datatypes ?env' \<subseteq> ghost_datatypes env"
    using gd_sub_raw by simp
  have rt_mono: "\<And>ty. is_runtime_type env ty \<Longrightarrow> is_runtime_type ?env' ty"
    by (rule is_runtime_type_mono_rtv[OF _ _ gd_sub]) simp_all

  have vars_wk': "tyenv_vars_well_kinded ?env'"
    unfolding tyenv_vars_well_kinded_def
  proof (intro conjI allI impI)
    fix name ty assume "fmlookup (TE_LocalVars ?env') name = Some ty"
    then have lk: "fmlookup (TE_LocalVars env) name = Some ty" by simp
    have "is_well_kinded env ty"
      using vars_wk lk unfolding tyenv_vars_well_kinded_def by blast
    then show "is_well_kinded ?env' ty" by (simp add: wk_cong)
  next
    fix name ty assume "fmlookup (TE_GlobalVars ?env') name = Some ty"
    then have lk: "fmlookup (TE_GlobalVars env) name = Some ty" by simp
    have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env \<rparr>) ty"
      using vars_wk lk unfolding tyenv_vars_well_kinded_def by blast
    then show "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env' \<rparr>) ty"
      by (rule is_well_kinded_mono) auto
  qed

  have vars_rt': "tyenv_vars_runtime ?env'"
    unfolding tyenv_vars_runtime_def
  proof (intro conjI allI impI)
    fix name ty
    assume "fmlookup (TE_LocalVars ?env') name = Some ty \<and> name |\<notin>| TE_GhostLocals ?env'"
    then have "fmlookup (TE_LocalVars env) name = Some ty \<and> name |\<notin>| TE_GhostLocals env"
      by simp
    then have "is_runtime_type env ty"
      using vars_rt unfolding tyenv_vars_runtime_def by blast
    then show "is_runtime_type ?env' ty" by (rule rt_mono)
  next
    fix name ty
    assume "fmlookup (TE_GlobalVars ?env') name = Some ty"
    then have "fmlookup (TE_GlobalVars env) name = Some ty"
      by simp
    then have "is_runtime_type (env \<lparr> TE_TypeVars := TE_AbstractTypes env,
                    TE_RuntimeTypeVars := TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env \<rparr>) ty"
      using vars_rt unfolding tyenv_vars_runtime_def by blast
    then show "is_runtime_type (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env',
                    TE_RuntimeTypeVars := TE_AbstractTypes ?env' |\<inter>| TE_RuntimeTypeVars ?env' \<rparr>) ty"
      by (rule is_runtime_type_mono_rtv) (auto intro: subsetD[OF gd_sub_raw])
  qed

  have ret_wk': "tyenv_return_type_well_kinded ?env'"
    using ret_wk unfolding tyenv_return_type_well_kinded_def by (simp add: wk_cong)
  have ret_rt': "tyenv_return_type_runtime ?env'"
    using ret_rt unfolding tyenv_return_type_runtime_def by (auto intro: rt_mono)
  have ret_cp': "tyenv_return_type_complete ?env'"
    using ret_cp unfolding tyenv_return_type_complete_def by simp
  have fun_cp': "tyenv_fun_return_types_complete ?env'"
    using fun_cp unfolding tyenv_fun_return_types_complete_def by simp
  have ghost_sub': "tyenv_ghost_vars_subset ?env'"
    using ghost_sub unfolding tyenv_ghost_vars_subset_def by simp
  have ctors_cons': "tyenv_ctors_consistent ?env'"
    using ctors_cons unfolding tyenv_ctors_consistent_def by simp
  have pay_cp': "tyenv_payloads_complete ?env'"
    using pay_cp unfolding tyenv_payloads_complete_def by simp
  have ctor_dist': "tyenv_ctor_tyvars_distinct ?env'"
    using ctor_dist unfolding tyenv_ctor_tyvars_distinct_def by simp
  have bytype': "tyenv_ctors_by_type_consistent ?env'"
    using bytype unfolding tyenv_ctors_by_type_consistent_def by simp
  have fun_dist': "tyenv_fun_tyvars_distinct ?env'"
    using fun_dist unfolding tyenv_fun_tyvars_distinct_def by simp
  \<comment> \<open>The new abstract types are apart from every bound type parameter.\<close>
  have ctor_fresh': "tyenv_ctor_tyvars_fresh ?env'"
    unfolding tyenv_ctor_tyvars_fresh_def
  proof (intro allI impI)
    fix ctorName dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?env') ctorName = Some (dtName, tyVars, payload)"
    then have lk: "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
      by simp
    have old: "fset_of_list tyVars |\<inter>| TE_AbstractTypes env = {||}"
      using ctor_fresh lk unfolding tyenv_ctor_tyvars_fresh_def by blast
    show "fset_of_list tyVars |\<inter>| TE_AbstractTypes ?env' = {||}"
      using old ctor_new[OF lk] by (simp add: finter_funion_distrib)
  qed
  have fun_fresh': "tyenv_fun_tyvars_fresh ?env'"
    unfolding tyenv_fun_tyvars_fresh_def
  proof (intro allI impI)
    fix funName info
    assume "fmlookup (TE_Functions ?env') funName = Some info"
    then have lk: "fmlookup (TE_Functions env) funName = Some info" by simp
    have old: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes env = {||}"
      using fun_fresh lk unfolding tyenv_fun_tyvars_fresh_def by blast
    show "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes ?env' = {||}"
      using old fun_new[OF lk] by (simp add: finter_funion_distrib)
  qed
  have rtv_sub': "tyenv_runtime_tyvars_subset ?env'"
    using rtv_sub unfolding tyenv_runtime_tyvars_subset_def by simp
  have dt_ne': "tyenv_datatypes_nonempty ?env'"
    using dt_ne unfolding tyenv_datatypes_nonempty_def by simp
  have abs_sub': "tyenv_abstract_types_subset ?env'"
    using abs_sub sub unfolding tyenv_abstract_types_subset_def by auto

  have pay_wk': "tyenv_payloads_well_kinded ?env'"
    unfolding tyenv_payloads_well_kinded_def
  proof (intro allI impI)
    fix ctorName dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?env') ctorName = Some (dtName, tyVars, payload)"
    then have lk: "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
      by simp
    have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyVars \<rparr>)
                         payload"
      using pay_wk lk unfolding tyenv_payloads_well_kinded_def by blast
    then show "is_well_kinded
                 (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env' |\<union>| fset_of_list tyVars \<rparr>)
                 payload"
      by (rule is_well_kinded_mono) auto
  qed

  have fun_wk': "tyenv_fun_types_well_kinded ?env'"
    unfolding tyenv_fun_types_well_kinded_def
  proof (intro allI impI)
    fix funName info
    assume "fmlookup (TE_Functions ?env') funName = Some info"
    then have lk: "fmlookup (TE_Functions env) funName = Some info" by simp
    have base: "(\<forall>ty \<in> fst ` set (FI_TmArgs info).
                   is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                          |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty)
                \<and> is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                          |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                                 (FI_ReturnType info)"
      using fun_wk lk unfolding tyenv_fun_types_well_kinded_def by blast
    have args: "\<forall>ty \<in> fst ` set (FI_TmArgs info).
                  is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                           |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
    proof
      fix ty assume "ty \<in> fst ` set (FI_TmArgs info)"
      then have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                        |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
        using base by blast
      then show "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                          |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
        by (rule is_well_kinded_mono) auto
    qed
    have ret: "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                        |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                              (FI_ReturnType info)"
    proof -
      have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                   |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) (FI_ReturnType info)"
        using base by blast
      then show ?thesis by (rule is_well_kinded_mono) auto
    qed
    show "(\<forall>ty \<in> fst ` set (FI_TmArgs info).
             is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                      |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty)
          \<and> is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                      |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                           (FI_ReturnType info)"
      using args ret by blast
  qed

  have fun_ghost': "tyenv_fun_ghost_constraint ?env'"
    unfolding tyenv_fun_ghost_constraint_def Let_def
  proof (intro allI impI)
    fix funName info
    assume "fmlookup (TE_Functions ?env') funName = Some info \<and> FI_Ghost info = NotGhost"
    then have lk: "fmlookup (TE_Functions env) funName = Some info"
          and ng: "FI_Ghost info = NotGhost"
      by simp_all
    have base: "(\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
                   is_runtime_type
                     (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                              |\<union>| fset_of_list (FI_TyArgs info),
                            TE_RuntimeTypeVars := (TE_AbstractTypes env
                                                    |\<inter>| TE_RuntimeTypeVars env)
                              |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty)
                \<and> is_runtime_type
                     (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                              |\<union>| fset_of_list (FI_TyArgs info),
                            TE_RuntimeTypeVars := (TE_AbstractTypes env
                                                    |\<inter>| TE_RuntimeTypeVars env)
                              |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                     (FI_ReturnType info)"
      using fun_ghost lk ng unfolding tyenv_fun_ghost_constraint_def Let_def by blast
    have mono: "\<And>ty. is_runtime_type
                     (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                              |\<union>| fset_of_list (FI_TyArgs info),
                            TE_RuntimeTypeVars := (TE_AbstractTypes env
                                                    |\<inter>| TE_RuntimeTypeVars env)
                              |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty
                \<Longrightarrow> is_runtime_type
                     (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                |\<union>| fset_of_list (FI_TyArgs info),
                              TE_RuntimeTypeVars := (TE_AbstractTypes ?env'
                                                      |\<inter>| TE_RuntimeTypeVars ?env')
                                |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
    proof -
      \<comment> \<open>The runtime abstract types of the extended body env include those of
          the original body env, so the ghost set can only shrink.\<close>
      have gd_fun:
        "ghost_datatypes_r env
           ((TE_AbstractTypes env |\<union>| fmdom eAL)
            |\<inter>| (((TE_AbstractTypes env |\<union>| fmdom eAL) |\<inter>| TE_RuntimeTypeVars env)
                      |\<union>| fset_of_list (FI_TyArgs info)))
         \<subseteq> ghost_datatypes_r env
           (TE_AbstractTypes env
            |\<inter>| ((TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                      |\<union>| fset_of_list (FI_TyArgs info)))"
        by (rule ghost_datatypes_r_antitone) auto
      fix ty
      assume "is_runtime_type
                (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                         |\<union>| fset_of_list (FI_TyArgs info),
                       TE_RuntimeTypeVars := (TE_AbstractTypes env
                                               |\<inter>| TE_RuntimeTypeVars env)
                         |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
      then show "is_runtime_type
                   (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                              |\<union>| fset_of_list (FI_TyArgs info),
                            TE_RuntimeTypeVars := (TE_AbstractTypes ?env'
                                                    |\<inter>| TE_RuntimeTypeVars ?env')
                              |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
        by (rule is_runtime_type_mono_rtv) (auto intro: subsetD[OF gd_fun])
    qed
    show "(\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
             is_runtime_type
               (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                          |\<union>| fset_of_list (FI_TyArgs info),
                        TE_RuntimeTypeVars := (TE_AbstractTypes ?env'
                                                |\<inter>| TE_RuntimeTypeVars ?env')
                          |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty)
          \<and> is_runtime_type
               (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                          |\<union>| fset_of_list (FI_TyArgs info),
                        TE_RuntimeTypeVars := (TE_AbstractTypes ?env'
                                                |\<inter>| TE_RuntimeTypeVars ?env')
                          |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
               (FI_ReturnType info)"
      using base mono by blast
  qed

  have fca': "tyenv_first_ctor_acyclic ?env'"
    using tyenv_well_formed_first_ctor_acyclic[OF wf] by simp
  show ?thesis
    unfolding tyenv_well_formed_def
    using vars_wk' vars_rt' ghost_sub' ret_wk' ret_rt' ctors_cons' pay_wk' pay_cp' ctor_dist'
          bytype' fun_wk' fun_dist' fun_ghost' ctor_fresh' fun_fresh' rtv_sub' abs_sub' dt_ne'
          ret_cp' fun_cp' fca'
    by blast
qed

(* Growing the two type-variable fields and the level map together. *)
lemma tyenv_well_formed_grow_tyvar_fields:
  assumes wf: "tyenv_well_formed env"
      and rt_sub: "eRT |\<subseteq>| eTV"
      and ab_sub: "fmdom eAL |\<subseteq>| eTV"
      and ctor_new: "\<And>ctorName dtName tyVars payload.
                       fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)
                       \<Longrightarrow> fset_of_list tyVars |\<inter>| fmdom eAL = {||}"
      and fun_new: "\<And>funName info. fmlookup (TE_Functions env) funName = Some info
                       \<Longrightarrow> fset_of_list (FI_TyArgs info) |\<inter>| fmdom eAL = {||}"
  shows "tyenv_well_formed
           (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                  TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                  TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>)"
proof -
  let ?mid = "env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                    TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT \<rparr>"
  have wf_mid: "tyenv_well_formed ?mid"
    using tyenv_well_formed_extend_tyvars[OF wf rt_sub] .
  have sub_mid: "fmdom eAL |\<subseteq>| TE_TypeVars ?mid"
    using ab_sub by auto
  have "tyenv_well_formed
          (?mid \<lparr> TE_AbstractAllocLevels := TE_AbstractAllocLevels ?mid ++\<^sub>f eAL \<rparr>)"
  proof (rule tyenv_well_formed_grow_abstract_types[OF wf_mid sub_mid])
    fix ctorName dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?mid) ctorName = Some (dtName, tyVars, payload)"
    then show "fset_of_list tyVars |\<inter>| fmdom eAL = {||}" using ctor_new by simp
  next
    fix funName info
    assume "fmlookup (TE_Functions ?mid) funName = Some info"
    then show "fset_of_list (FI_TyArgs info) |\<inter>| fmdom eAL = {||}" using fun_new by simp
  qed
  then show ?thesis by simp
qed

(* tyenv_add_abstract_type, phrased as a growth of the tyvar fields and the
   level map. *)
lemma tyenv_add_abstract_type_as_grow:
  "tyenv_add_abstract_type name ghost level env
     = env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env
                |\<union>| (if ghost = NotGhost then {|name|} else {||}),
             TE_AbstractAllocLevels :=
               TE_AbstractAllocLevels env ++\<^sub>f fmupd name level fmempty \<rparr>"
proof -
  have "fmupd name level (TE_AbstractAllocLevels env)
          = TE_AbstractAllocLevels env ++\<^sub>f fmupd name level fmempty"
    by (rule fmap_ext) simp
  then show ?thesis
    unfolding tyenv_add_abstract_type_def by (cases ghost) simp_all
qed

(* Declaring an abstract type can only make the ghost set smaller: a runtime
   abstract type is one more runtime variable for the payloads; a ghost one
   changes nothing. *)
lemma ghost_datatypes_add_abstract_type_subset:
  "ghost_datatypes (tyenv_add_abstract_type name ghost level env) \<subseteq> ghost_datatypes env"
proof -
  have "ghost_datatypes_r env
          (finsert name (TE_AbstractTypes env)
             |\<inter>| (if ghost = NotGhost then finsert name (TE_RuntimeTypeVars env)
                  else TE_RuntimeTypeVars env))
          \<subseteq> ghost_datatypes env"
    by (rule ghost_datatypes_r_antitone) (auto split: if_splits)
  then show ?thesis unfolding tyenv_add_abstract_type_def by simp
qed

(* The new abstract type must not share its name with a bound type parameter
   in scope (the elaborator checks this against scope_bound_tyvars). *)
lemma tyenv_well_formed_add_abstract_type:
  assumes wf: "tyenv_well_formed env"
      and ctor_new: "\<And>ctorName dtName tyVars payload.
                       fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)
                       \<Longrightarrow> name |\<notin>| fset_of_list tyVars"
      and fun_new: "\<And>funName info. fmlookup (TE_Functions env) funName = Some info
                       \<Longrightarrow> name |\<notin>| fset_of_list (FI_TyArgs info)"
  shows "tyenv_well_formed (tyenv_add_abstract_type name ghost level env)"
  unfolding tyenv_add_abstract_type_as_grow
proof (rule tyenv_well_formed_grow_tyvar_fields[OF wf])
  fix ctorName dtName tyVars payload
  assume "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
  then show "fset_of_list tyVars |\<inter>| fmdom (fmupd name level fmempty) = {||}"
    using ctor_new by (intro fset_eqI) auto
next
  fix funName info
  assume "fmlookup (TE_Functions env) funName = Some info"
  then show "fset_of_list (FI_TyArgs info) |\<inter>| fmdom (fmupd name level fmempty) = {||}"
    using fun_new by (intro fset_eqI) auto
qed (auto split: if_splits)

(* Recorded global values stay well-typed when the tyvar fields grow:
   value_has_type only reads the datatype tables, which are untouched. *)
lemma module_globals_well_typed_grow_tyvar_fields:
  assumes gwt: "module_globals_well_typed env globals"
      and cons: "tyenv_ctors_consistent env"
  shows "module_globals_well_typed
           (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                  TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                  TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>) globals"
proof -
  let ?env' = "env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                     TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                     TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>"
  show ?thesis
    unfolding module_globals_well_typed_def
  proof (intro allI impI)
    fix name v
    assume "fmlookup globals name = Some v"
    then obtain declTy where
        decl: "fmlookup (TE_GlobalVars env) name = Some declTy" and
        t: "value_has_type env v declTy"
      using gwt unfolding module_globals_well_typed_def by blast
    have decl': "fmlookup (TE_GlobalVars ?env') name = Some declTy" using decl by simp
    have t': "value_has_type ?env' v declTy"
      by (rule value_has_type_env_mono[OF _ _ t]) simp_all
    show "\<exists>declTy. fmlookup (TE_GlobalVars ?env') name = Some declTy \<and>
            value_has_type ?env' v declTy"
      using decl' t' by blast
  qed
qed

(* Recorded function bodies stay well-typed when the tyvar fields grow. The
   body env's TE_TypeVars / TE_RuntimeTypeVars are derived from
   TE_AbstractTypes (the level map's domain), so they grow pointwise
   (irrelevant-tyvar weakening), and the leftover level-map difference is
   again invisible. *)

(* The body env of the grown module env extends the old body env widened by
   the new body env's tyvar fields. The scope and declaration fields agree
   outright; for the ghost clause, the runtime abstract types of the widened
   old body env are among those of the new body env, so the new one has no
   more ghost datatypes. *)
lemma module_body_env_grow_tyvar_fields_extends:
  "tyenv_extends
     (module_body_env_for env names info
        \<lparr> TE_TypeVars := TE_TypeVars (module_body_env_for env names info)
             |\<union>| TE_TypeVars (module_body_env_for
                     (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                            TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                            TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>)
                     names info),
          TE_RuntimeTypeVars := TE_RuntimeTypeVars (module_body_env_for env names info)
             |\<union>| TE_RuntimeTypeVars (module_body_env_for
                     (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                            TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                            TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>)
                     names info) \<rparr>)
     (module_body_env_for
        (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
               TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
               TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>)
        names info)"
proof -
  let ?env' = "env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                     TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                     TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>"
  let ?B = "module_body_env_for env names info"
  let ?B' = "module_body_env_for ?env' names info"
  let ?mid = "?B \<lparr> TE_TypeVars := TE_TypeVars ?B |\<union>| TE_TypeVars ?B',
                   TE_RuntimeTypeVars := TE_RuntimeTypeVars ?B
                                          |\<union>| TE_RuntimeTypeVars ?B' \<rparr>"
  have gd: "ghost_datatypes ?B' \<subseteq> ghost_datatypes ?mid"
  proof -
    have sub: "TE_AbstractTypes ?mid |\<inter>| TE_RuntimeTypeVars ?mid
                 |\<subseteq>| TE_AbstractTypes ?B' |\<inter>| TE_RuntimeTypeVars ?B'"
      unfolding module_body_env_for_def by (auto split: if_splits)
    have c1: "ghost_datatypes_r ?B' R = ghost_datatypes_r env R" for R
      by (rule ghost_datatypes_r_cong) (simp_all add: module_body_env_for_def)
    have c2: "ghost_datatypes_r ?mid R = ghost_datatypes_r env R" for R
      by (rule ghost_datatypes_r_cong) (simp_all add: module_body_env_for_def)
    show ?thesis
      unfolding c1 c2 by (rule ghost_datatypes_r_antitone[OF sub])
  qed
  have gc: "name \<notin> ghost_datatypes ?B'" if "name \<notin> ghost_datatypes ?mid" for name
    using gd that by blast
  show ?thesis
    unfolding tyenv_extends_def
    by (intro conjI allI impI fset_eqI;
        (rule gc, assumption)?;
        (auto simp: module_body_env_for_def))
qed

lemma fun_contracts_well_typed_grow_tyvar_fields:
  assumes ok: "fun_contracts_well_typed env info"
      and cons: "tyenv_ctors_consistent env"
  shows "fun_contracts_well_typed
           (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                  TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                  TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>) info"
proof (rule fun_contracts_well_typed_mono[OF ok])
  let ?env' = "env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                     TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                     TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>"
  fix names info' tm
  assume t0: "core_term_type (module_body_env_for env names info') Ghost tm = Some CoreTy_Bool"
  let ?B = "module_body_env_for env names info'"
  let ?B' = "module_body_env_for ?env' names info'"
  let ?mid = "?B \<lparr> TE_TypeVars := TE_TypeVars ?B |\<union>| TE_TypeVars ?B',
                   TE_RuntimeTypeVars := TE_RuntimeTypeVars ?B
                                          |\<union>| TE_RuntimeTypeVars ?B' \<rparr>"
  have t1: "core_term_type ?mid Ghost tm = Some CoreTy_Bool"
    using core_term_type_irrelevant_tyvar[OF t0] .
  have ext: "tyenv_extends ?mid ?B'"
    by (rule module_body_env_grow_tyvar_fields_extends)
  have cons_mid: "tyenv_ctors_consistent ?mid"
    using cons unfolding tyenv_ctors_consistent_def module_body_env_for_def by simp
  show "core_term_type ?B' Ghost tm = Some CoreTy_Bool"
    using core_term_type_tyenv_extends[OF ext cons_mid t1] .
qed

lemma module_functions_well_typed_grow_tyvar_fields:
  assumes fwt: "module_functions_well_typed env funs"
      and cons: "tyenv_ctors_consistent env"
  shows "module_functions_well_typed
           (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                  TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                  TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>) funs"
proof -
  let ?env' = "env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                     TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                     TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>"
  show ?thesis
    unfolding module_functions_well_typed_def
  proof (intro allI impI)
    fix name f
    assume "fmlookup funs name = Some f"
    then obtain info where
        decl: "fmlookup (TE_Functions env) name = Some info" and
        len: "length (CF_Args f) = length (FI_TmArgs info)" and
        dist: "distinct (CF_Args f)" and
        body_ok: "case CF_Body f of
                    None \<Rightarrow> True
                  | Some body \<Rightarrow>
                      core_statement_list_type (module_body_env_for env (CF_Args f) info)
                        (FI_Ghost info) body \<noteq> None" and
        ctr: "fun_contracts_well_typed env info" and
        decr: "has_valid_decreases_type (module_body_env_for env (CF_Args f) info)
                 (CF_Decreases f)"
      using fwt unfolding module_functions_well_typed_def by blast
    have decl': "fmlookup (TE_Functions ?env') name = Some info" using decl by simp
    have decr': "has_valid_decreases_type (module_body_env_for ?env' (CF_Args f) info)
                   (CF_Decreases f)"
    proof -
      let ?B = "module_body_env_for env (CF_Args f) info"
      let ?B' = "module_body_env_for ?env' (CF_Args f) info"
      let ?mid = "?B \<lparr> TE_TypeVars := TE_TypeVars ?B |\<union>| TE_TypeVars ?B',
                       TE_RuntimeTypeVars := TE_RuntimeTypeVars ?B
                                              |\<union>| TE_RuntimeTypeVars ?B' \<rparr>"
      have d1: "has_valid_decreases_type ?mid (CF_Decreases f)"
        using has_valid_decreases_type_irrelevant_tyvar[OF decr] .
      have ext: "tyenv_extends ?mid ?B'"
        by (rule module_body_env_grow_tyvar_fields_extends)
      have cons_mid: "tyenv_ctors_consistent ?mid"
        using cons unfolding tyenv_ctors_consistent_def module_body_env_for_def by simp
      show ?thesis
        using has_valid_decreases_type_tyenv_extends[OF ext cons_mid d1] .
    qed
    have ctr': "fun_contracts_well_typed ?env' info"
      using fun_contracts_well_typed_grow_tyvar_fields[OF ctr cons] .
    have body_ok': "case CF_Body f of
                      None \<Rightarrow> True
                    | Some body \<Rightarrow>
                        core_statement_list_type (module_body_env_for ?env' (CF_Args f) info)
                          (FI_Ghost info) body \<noteq> None"
    proof (cases "CF_Body f")
      case None then show ?thesis by simp
    next
      case (Some body)
      let ?B = "module_body_env_for env (CF_Args f) info"
      let ?B' = "module_body_env_for ?env' (CF_Args f) info"
      have bt: "core_statement_list_type ?B (FI_Ghost info) body \<noteq> None"
        using body_ok Some by simp
      then obtain out where t0: "core_statement_list_type ?B (FI_Ghost info) body = Some out"
        by (cases "core_statement_list_type ?B (FI_Ghost info) body") auto
      let ?mid = "?B \<lparr> TE_TypeVars := TE_TypeVars ?B |\<union>| TE_TypeVars ?B',
                       TE_RuntimeTypeVars := TE_RuntimeTypeVars ?B
                                              |\<union>| TE_RuntimeTypeVars ?B' \<rparr>"
      have t1: "core_statement_list_type ?mid (FI_Ghost info) body
                  = Some (out \<lparr> TE_TypeVars := TE_TypeVars out |\<union>| TE_TypeVars ?B',
                                TE_RuntimeTypeVars := TE_RuntimeTypeVars out
                                                       |\<union>| TE_RuntimeTypeVars ?B' \<rparr>)"
        using core_statement_list_type_irrelevant_tyvar[OF t0] .
      have ext: "tyenv_extends ?mid ?B'"
        by (rule module_body_env_grow_tyvar_fields_extends)
      have cons_mid: "tyenv_ctors_consistent ?mid"
        using cons unfolding tyenv_ctors_consistent_def module_body_env_for_def by simp
      obtain out2 where t2: "core_statement_list_type ?B' (FI_Ghost info) body = Some out2"
        using core_statement_list_type_tyenv_extends[OF t1 ext cons_mid] by blast
      then show ?thesis using Some by simp
    qed
    show "\<exists>info. fmlookup (TE_Functions ?env') name = Some info \<and>
            length (CF_Args f) = length (FI_TmArgs info) \<and>
            distinct (CF_Args f) \<and>
            (case CF_Body f of
               None \<Rightarrow> True
             | Some body \<Rightarrow>
                 core_statement_list_type (module_body_env_for ?env' (CF_Args f) info)
                   (FI_Ghost info) body \<noteq> None) \<and>
            fun_contracts_well_typed ?env' info \<and>
            has_valid_decreases_type (module_body_env_for ?env' (CF_Args f) info)
              (CF_Decreases f)"
      using decl' len dist body_ok' ctr' decr' by simp
  qed
qed

(* Declaring a new abstract type commutes with reconstructing the state env,
   provided the name is not touched by the recorded substitution. *)
lemma module_context_env_add_abstract_type:
  assumes fresh: "name |\<notin>| fmdom (CM_TypeSubst m)"
  shows "module_context_env ctx
           (m \<lparr> CM_TyEnv := tyenv_add_abstract_type name ghost level (CM_TyEnv m) \<rparr>)
       = tyenv_add_abstract_type name ghost level (module_context_env ctx m)"
proof -
  have ins_minus: "\<And>X. finsert name X |-| fmdom (CM_TypeSubst m)
                     = finsert name (X |-| fmdom (CM_TypeSubst m))"
    using fresh by (intro fset_eqI) auto
  \<comment> \<open>The level map: the new entry commutes with the union and, name being
     unresolved, with the drop of the substitution domain.\<close>
  have upd_add: "\<And>X Y. X ++\<^sub>f fmupd name level Y = fmupd name level (X ++\<^sub>f Y)"
    by (intro fmap_ext) auto
  have upd_drop: "\<And>X. fmdrop_fset (fmdom (CM_TypeSubst m)) (fmupd name level X)
                    = fmupd name level (fmdrop_fset (fmdom (CM_TypeSubst m)) X)"
    using fresh by (intro fmap_ext) auto
  show ?thesis
    unfolding module_context_env_def tyenv_add_abstract_type_def apply_subst_to_tyenv_def
    by (cases ghost) (simp_all add: ins_minus upd_add upd_drop)
qed

(* typedefs_well_formed is monotone in the env's type variables (with the
   datatype table unchanged). *)
lemma typedefs_well_formed_mono:
  assumes twf: "typedefs_well_formed env tds"
      and tv: "TE_TypeVars env |\<subseteq>| TE_TypeVars env'"
      and dt: "TE_Datatypes env' = TE_Datatypes env"
  shows "typedefs_well_formed env' tds"
  unfolding typedefs_well_formed_def
proof (intro allI impI)
  fix name tyvars targetTy
  assume lk: "fmlookup tds name = Some (tyvars, targetTy)"
  have d: "distinct tyvars"
   and wk: "is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list tyvars \<rparr>)
                           targetTy"
    using twf lk unfolding typedefs_well_formed_def by blast+
  have "is_well_kinded (env' \<lparr> TE_TypeVars := TE_TypeVars env' |\<union>| fset_of_list tyvars \<rparr>)
                       targetTy"
    using wk by (rule is_well_kinded_mono)
                (use tv dt in \<open>auto simp: less_eq_fset.rep_eq\<close>)
  then show "distinct tyvars
             \<and> is_well_kinded (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                        |\<union>| fset_of_list tyvars \<rparr>) targetTy"
    using d by blast
qed

(* Registering an in-scope type variable in the typedef table keeps the table
   well-formed. *)
lemma typedefs_well_formed_upd_tyvar:
  assumes twf: "typedefs_well_formed env tds"
      and tv: "v |\<in>| TE_TypeVars env"
  shows "typedefs_well_formed env (fmupd v ([], CoreTy_Var v) tds)"
  unfolding typedefs_well_formed_def
proof (intro allI impI)
  fix name tyvars targetTy
  assume lk: "fmlookup (fmupd v ([], CoreTy_Var v) tds) name = Some (tyvars, targetTy)"
  show "distinct tyvars
        \<and> is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list tyvars \<rparr>)
                         targetTy"
  proof (cases "name = v")
    case True
    then have "tyvars = []" and "targetTy = CoreTy_Var v" using lk by auto
    then show ?thesis using tv by simp
  next
    case False
    then have "fmlookup tds name = Some (tyvars, targetTy)" using lk by simp
    then show ?thesis using twf unfolding typedefs_well_formed_def by blast
  qed
qed

(* ... and hence so does registering a whole parameter list. *)
lemma typedefs_well_formed_tyvar_entries:
  assumes twf: "typedefs_well_formed env tds"
      and tvs: "fset_of_list tyvars |\<subseteq>| TE_TypeVars env"
  shows "typedefs_well_formed env (tyvar_typedef_entries tyvars tds)"
  using assms
proof (induction tyvars arbitrary: tds)
  case Nil
  then show ?case by (simp add: tyvar_typedef_entries_def)
next
  case (Cons v vs)
  have v_in: "v |\<in>| TE_TypeVars env" using Cons.prems(2) by auto
  have step: "typedefs_well_formed env (fmupd v ([], CoreTy_Var v) tds)"
    using typedefs_well_formed_upd_tyvar[OF Cons.prems(1) v_in] .
  have unfold: "tyvar_typedef_entries (v # vs) tds
                  = tyvar_typedef_entries vs (fmupd v ([], CoreTy_Var v) tds)"
    unfolding tyvar_typedef_entries_def by simp
  show ?case
    unfolding unfold
    by (rule Cons.IH[OF step]) (use Cons.prems(2) in auto)
qed

(* Updating one typedef entry grows scope_bound_tyvars by at most that
   entry's parameter list. *)
lemma scope_bound_tyvars_typedefs_upd:
  "scope_bound_tyvars env
     (elabEnv \<lparr> EE_Typedefs := fmupd name (tvs, ty) (EE_Typedefs elabEnv) \<rparr>)
   |\<subseteq>| fset_of_list tvs |\<union>| scope_bound_tyvars env elabEnv"
proof
  fix x
  assume "x |\<in>| scope_bound_tyvars env
                  (elabEnv \<lparr> EE_Typedefs := fmupd name (tvs, ty) (EE_Typedefs elabEnv) \<rparr>)"
  then consider
      (fn) "x |\<in>| ffUnion ((\<lambda>info. fset_of_list (FI_TyArgs info))
                             |`| fmran (TE_Functions env))"
    | (dc) "x |\<in>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars)
                             |`| fmran (TE_DataCtors env))"
    | (td) "x |\<in>| ffUnion ((\<lambda>(tyVars, _). fset_of_list tyVars)
                             |`| fmran (fmupd name (tvs, ty) (EE_Typedefs elabEnv)))"
    unfolding scope_bound_tyvars_def by auto
  then show "x |\<in>| fset_of_list tvs |\<union>| scope_bound_tyvars env elabEnv"
  proof cases
    case fn then show ?thesis unfolding scope_bound_tyvars_def by auto
  next
    case dc then show ?thesis unfolding scope_bound_tyvars_def by auto
  next
    case td
    then have "x |\<in>| (\<lambda>(tyVars, _). fset_of_list tyVars) (tvs, ty)
               \<or> x |\<in>| ffUnion ((\<lambda>(tyVars, _). fset_of_list tyVars)
                                  |`| fmran (EE_Typedefs elabEnv))"
      by (rule ffUnion_fmran_fmupd_member)
    then show ?thesis unfolding scope_bound_tyvars_def by auto
  qed
qed

(* scope_bound_tyvars reads the env only through TE_Functions and
   TE_DataCtors. *)
lemma scope_bound_tyvars_cong_env:
  assumes "TE_Functions env' = TE_Functions env"
      and "TE_DataCtors env' = TE_DataCtors env"
  shows "scope_bound_tyvars env' elabEnv = scope_bound_tyvars env elabEnv"
  using assms unfolding scope_bound_tyvars_def by simp

(* elabenv_well_formed transfers to an env with grown type-variable fields:
   typedef targets stay well-kinded, and the data-constructor / return-type
   clauses read only unchanged fields. *)
lemma elabenv_well_formed_grow_tyvar_fields:
  assumes ee: "elabenv_well_formed env elabEnv"
  shows "elabenv_well_formed
           (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                  TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                  TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>) elabEnv"
proof -
  let ?env' = "env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| eTV,
                     TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| eRT,
                     TE_AbstractAllocLevels := TE_AbstractAllocLevels env ++\<^sub>f eAL \<rparr>"
  have td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
   and vd: "nullary_data_ctors_consistent env elabEnv"
   and gc: "ghost_constants_consistent env elabEnv"
   and void: "EE_CurrentFunctionVoid elabEnv \<longrightarrow> TE_ReturnType env = CoreTy_Record []"
    using ee unfolding elabenv_well_formed_def by blast+
  have td': "typedefs_well_formed ?env' (EE_Typedefs elabEnv)"
    by (rule typedefs_well_formed_mono[OF td]) auto
  have vd': "nullary_data_ctors_consistent ?env' elabEnv"
    using vd unfolding nullary_data_ctors_consistent_def by simp
  have gc': "ghost_constants_consistent ?env' elabEnv"
    using gc unfolding ghost_constants_consistent_def by simp
  show ?thesis
    unfolding elabenv_well_formed_def using td' vd' gc' void by simp
qed

(* typesubst_well_kinded is monotone in the env's type variables. *)
lemma typesubst_well_kinded_mono:
  assumes ts: "typesubst_well_kinded env s"
      and tv: "TE_TypeVars env |\<subseteq>| TE_TypeVars env'"
      and dt: "TE_Datatypes env' = TE_Datatypes env"
  shows "typesubst_well_kinded env' s"
  unfolding typesubst_well_kinded_def
proof (intro allI impI)
  fix n ty
  assume "fmlookup s n = Some ty"
  then have "is_well_kinded env ty"
    using ts unfolding typesubst_well_kinded_def by blast
  then show "is_well_kinded env' ty"
    by (rule is_well_kinded_mono)
       (use tv dt in \<open>auto simp: less_eq_fset.rep_eq\<close>)
qed


(* -------------------------------------------------------------------------- *)
(* The state env absorbs the module's substitution                            *)
(* -------------------------------------------------------------------------- *)

(* The state env's type-variable fields avoid the substitution domain (they
   are built by subtracting it). *)
lemma module_context_env_subst_disjoint:
  "TE_TypeVars (module_context_env env0 m) |\<inter>| fmdom (CM_TypeSubst m) = {||}"
  "TE_RuntimeTypeVars (module_context_env env0 m) |\<inter>| fmdom (CM_TypeSubst m) = {||}"
  "TE_AbstractTypes (module_context_env env0 m) |\<inter>| fmdom (CM_TypeSubst m) = {||}"
  unfolding module_context_env_tyvar_fields(1,2,3) by (rule fminus_finter_disjoint)+

(* A type well-kinded in an env whose type variables avoid a substitution's
   domain is untouched by that substitution. *)
lemma apply_subst_id_on_env_type:
  assumes disj: "TE_TypeVars env |\<inter>| fmdom s = {||}"
      and wk: "is_well_kinded env ty"
  shows "apply_subst s ty = ty"
proof -
  have tvs: "type_tyvars ty \<subseteq> fset (TE_TypeVars env)"
    by (rule is_well_kinded_type_tyvars_subset[OF wk])
  have disj': "\<And>x. x |\<in>| TE_TypeVars env \<Longrightarrow> x |\<notin>| fmdom s"
    using disj by (metis fempty_iff finter_iff)
  have "type_tyvars ty \<inter> fset (fmdom s) = {}"
    using tvs disj' by blast
  then show ?thesis by (rule apply_subst_disjoint_id)
qed

(* module_context_env stays at module scope: the scope fields are inherited
   from the context, and both operands' abstract types coincide with their
   type variables, so the combined fields coincide too. *)
lemma module_context_env_module_scope:
  assumes "tyenv_module_scope env0"
      and "tyenv_module_scope (CM_TyEnv m)"
  shows "tyenv_module_scope (module_context_env env0 m)"
  using assms
  unfolding tyenv_module_scope_def module_context_env_def apply_subst_to_tyenv_def
  by auto

(* ... and hence so does the invariant's state env. *)
lemma elab_decls_invariant_module_scope:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
  shows "tyenv_module_scope env"
proof -
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope0: "tyenv_module_scope env0"
    using ctx unfolding elab_context_ok_def by blast
  have scopem: "tyenv_module_scope (CM_TyEnv m)"
    using minv unfolding core_module_invariant_def by blast
  show ?thesis
    using module_context_env_module_scope[OF scope0 scopem] env_eq by simp
qed

(* Per-entry views of the capture conjunct: any one function's type parameters,
   or any one constructor's type variables, are below scope_bound_tyvars. *)
lemma scope_bound_tyvars_fun_entry:
  assumes lk: "fmlookup (TE_Functions env) funName = Some info"
  shows "fset_of_list (FI_TyArgs info) |\<subseteq>| scope_bound_tyvars env elabEnv"
proof
  fix x assume x_in: "x |\<in>| fset_of_list (FI_TyArgs info)"
  have "info |\<in>| fmran (TE_Functions env)" using lk by (rule fmranI)
  then have "fset_of_list (FI_TyArgs info)
               |\<in>| (\<lambda>info. fset_of_list (FI_TyArgs info)) |`| fmran (TE_Functions env)"
    by (rule fimageI)
  then have "x |\<in>| ffUnion ((\<lambda>info. fset_of_list (FI_TyArgs info))
                              |`| fmran (TE_Functions env))"
    unfolding fmember_ffUnion_iff using x_in by blast
  then show "x |\<in>| scope_bound_tyvars env elabEnv"
    unfolding scope_bound_tyvars_def by simp
qed

lemma scope_bound_tyvars_ctor_entry:
  assumes lk: "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
  shows "fset_of_list tyVars |\<subseteq>| scope_bound_tyvars env elabEnv"
proof
  fix x assume x_in: "x |\<in>| fset_of_list tyVars"
  have "(dtName, tyVars, payload) |\<in>| fmran (TE_DataCtors env)"
    using lk by (rule fmranI)
  then have "(\<lambda>(_, tyVars, _). fset_of_list tyVars) (dtName, tyVars, payload)
               |\<in>| (\<lambda>(_, tyVars, _). fset_of_list tyVars) |`| fmran (TE_DataCtors env)"
    by (rule fimageI)
  then have "fset_of_list tyVars
               |\<in>| (\<lambda>(_, tyVars, _). fset_of_list tyVars) |`| fmran (TE_DataCtors env)"
    by simp
  then have "x |\<in>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars)
                              |`| fmran (TE_DataCtors env))"
    unfolding fmember_ffUnion_iff using x_in by blast
  then show "x |\<in>| scope_bound_tyvars env elabEnv"
    unfolding scope_bound_tyvars_def by simp
qed

(* Pointwise idempotence lifts through the funinfo / datactor wrappers. *)
lemma apply_subst_to_funinfo_idem:
  assumes idem: "idempotent_subst s"
  shows "apply_subst_to_funinfo s (apply_subst_to_funinfo s info)
       = apply_subst_to_funinfo s info"
  unfolding apply_subst_to_funinfo_def
  by (simp add: idempotent_subst_twice[OF idem] apply_subst_to_term_idem[OF idem]
                case_prod_beta o_def)

lemma apply_subst_to_datactor_idem:
  assumes idem: "idempotent_subst s"
  shows "apply_subst_to_datactor s (apply_subst_to_datactor s e)
       = apply_subst_to_datactor s e"
  unfolding apply_subst_to_datactor_def
  by (simp add: idempotent_subst_twice[OF idem] case_prod_beta)

(* The state env, used as both source and target, satisfies the module-level
   substitution engine's side conditions: its tyvar fields avoid the domain
   (so the tyvar-coverage clauses reduce to their None branches), its
   constructor table already carries the substitution's image (idempotence),
   and the capture clauses are per-entry views of the invariant's capture
   conjunct. *)
lemma elab_decls_invariant_module_env_subst_ok:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
  shows "module_env_subst_ok (CM_TypeSubst m) env env"
    and "module_env_subst_runtime_ok (CM_TypeSubst m) env env"
proof -
  have env_eq: "env = module_context_env env0 m"
   and cap: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using inv unfolding elab_decls_invariant_def by blast+
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  have rtv_disj: "TE_RuntimeTypeVars env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using module_context_env_subst_disjoint(2)[of env0 m] env_eq by simp
  show "module_env_subst_ok (CM_TypeSubst m) env env"
    unfolding module_env_subst_ok_def
  proof (intro conjI allI impI)
    show "TE_Datatypes env = TE_Datatypes env" by simp
    show "TE_DataCtorsByType env = TE_DataCtorsByType env" by simp
    show "ghost_datatypes env \<subseteq> ghost_datatypes env" by simp
    \<comment> \<open>The constructor table already carries the substitution's image (the state
        env is module_context_env), so applying the idempotent substitution to
        it again is the identity.\<close>
    show "TE_DataCtors env = fmmap (apply_subst_to_datactor (CM_TypeSubst m)) (TE_DataCtors env)"
    proof -
      let ?f = "apply_subst_to_datactor (CM_TypeSubst m)"
      let ?D = "TE_DataCtors env0 ++\<^sub>f TE_DataCtors (CM_TyEnv m)"
      have idem: "idempotent_subst (CM_TypeSubst m)"
        using inv unfolding elab_decls_invariant_def core_module_invariant_def by blast
      have dcs: "TE_DataCtors env = fmmap ?f ?D"
        unfolding env_eq module_context_env_def apply_subst_to_tyenv_def by simp
      show ?thesis
        unfolding dcs
      proof (rule fmap_ext)
        fix k
        show "fmlookup (fmmap ?f ?D) k = fmlookup (fmmap ?f (fmmap ?f ?D)) k"
          by (cases "fmlookup ?D k")
             (simp_all add: apply_subst_to_datactor_idem[OF idem]
                       del: fmlookup_add fmmap_add)
      qed
    qed
    show "TE_AbstractTypes env = TE_AbstractTypes env |-| fmdom (CM_TypeSubst m)"
    proof -
      have "TE_AbstractTypes env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
        using module_context_env_subst_disjoint(3)[of env0 m] env_eq by simp
      then show ?thesis by (auto simp: fset_eq_iff)
    qed
  next
    fix n assume nT: "n |\<in>| TE_TypeVars env"
    then have "n |\<notin>| fmdom (CM_TypeSubst m)"
      using tv_disj by (metis fempty_iff finter_iff)
    then have "fmlookup (CM_TypeSubst m) n = None" by (rule fmdom_notD)
    then show "case fmlookup (CM_TypeSubst m) n of
                 Some ty' \<Rightarrow> is_well_kinded env ty'
               | None \<Rightarrow> n |\<in>| TE_TypeVars env"
      using nT by simp
  next
    fix funName info
    assume lk: "fmlookup (TE_Functions env) funName = Some info"
    show "subst_names (CM_TypeSubst m) |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
      using empty_inter_subset[OF cap scope_bound_tyvars_fun_entry[OF lk]] .
  next
    fix ctorName dtName tyVars payload
    assume lk: "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
    show "subst_names (CM_TypeSubst m) |\<inter>| fset_of_list tyVars = {||}"
      using empty_inter_subset[OF cap scope_bound_tyvars_ctor_entry[OF lk]] .
  qed
  show "module_env_subst_runtime_ok (CM_TypeSubst m) env env"
    unfolding module_env_subst_runtime_ok_def
  proof (intro allI impI)
    fix n assume nR: "n |\<in>| TE_RuntimeTypeVars env"
    then have "n |\<notin>| fmdom (CM_TypeSubst m)"
      using rtv_disj by (metis fempty_iff finter_iff)
    then have "fmlookup (CM_TypeSubst m) n = None" by (rule fmdom_notD)
    then show "case fmlookup (CM_TypeSubst m) n of
                 Some ty' \<Rightarrow> is_runtime_type env ty'
               | None \<Rightarrow> n |\<in>| TE_RuntimeTypeVars env"
      using nR by simp
  qed
qed

(* The heart of "born resolved": the state env already carries the
   substitution's image (its tables are fmmap'd, its scope fields are at
   module scope), so applying the module-level substitution engine to it is
   the identity. *)
lemma state_env_subst_absorb:
  assumes env_eq: "env = module_context_env env0 m"
      and scope0: "tyenv_module_scope env0"
      and idem: "idempotent_subst (CM_TypeSubst m)"
  shows "apply_subst_to_module_env (CM_TypeSubst m) env env = env"
proof -
  let ?s = "CM_TypeSubst m"
  have map_idem: "fmmap (apply_subst ?s) (fmmap (apply_subst ?s) X)
                = fmmap (apply_subst ?s) X" for X :: "(string, CoreType) fmap"
  proof (rule fmap_ext)
    fix k show "fmlookup (fmmap (apply_subst ?s) (fmmap (apply_subst ?s) X)) k
              = fmlookup (fmmap (apply_subst ?s) X) k"
      by (cases "fmlookup X k") (simp_all add: idempotent_subst_twice[OF idem])
  qed
  have fi_idem: "fmmap (apply_subst_to_funinfo ?s) (fmmap (apply_subst_to_funinfo ?s) F)
               = fmmap (apply_subst_to_funinfo ?s) F" for F :: "(string, FunInfo) fmap"
  proof (rule fmap_ext)
    fix k show "fmlookup (fmmap (apply_subst_to_funinfo ?s)
                            (fmmap (apply_subst_to_funinfo ?s) F)) k
              = fmlookup (fmmap (apply_subst_to_funinfo ?s) F) k"
      by (cases "fmlookup F k") (simp_all add: apply_subst_to_funinfo_idem[OF idem])
  qed
  have dc_idem: "fmmap (apply_subst_to_datactor ?s) (fmmap (apply_subst_to_datactor ?s) D)
               = fmmap (apply_subst_to_datactor ?s) D"
    for D :: "(string, string \<times> string list \<times> CoreType) fmap"
  proof (rule fmap_ext)
    fix k show "fmlookup (fmmap (apply_subst_to_datactor ?s)
                            (fmmap (apply_subst_to_datactor ?s) D)) k
              = fmlookup (fmmap (apply_subst_to_datactor ?s) D) k"
      by (cases "fmlookup D k") (simp_all add: apply_subst_to_datactor_idem[OF idem])
  qed
  have locals: "TE_LocalVars env = fmempty"
   and ret: "TE_ReturnType env = CoreTy_Record []"
   and goal_none: "TE_ProofGoal env = None"
    using scope0
    unfolding env_eq module_context_env_def apply_subst_to_tyenv_def
              tyenv_module_scope_def
    by simp_all
  have gv: "TE_GlobalVars env
          = fmmap (apply_subst ?s) (TE_GlobalVars env0 ++\<^sub>f TE_GlobalVars (CM_TyEnv m))"
   and fns: "TE_Functions env
          = fmmap (apply_subst_to_funinfo ?s)
                  (TE_Functions env0 ++\<^sub>f TE_Functions (CM_TyEnv m))"
   and dcs: "TE_DataCtors env
          = fmmap (apply_subst_to_datactor ?s)
                  (TE_DataCtors env0 ++\<^sub>f TE_DataCtors (CM_TyEnv m))"
    unfolding env_eq module_context_env_def apply_subst_to_tyenv_def by simp_all
  show ?thesis
    by (rule CoreTyEnv.equality)
       (simp_all add: apply_subst_to_module_env_def locals ret goal_none
                      gv fns dcs map_idem fi_idem dc_idem)
qed

(* Putting it together: a term typed in the state env at a type of the state
   env stays typed (at the same type) after the module's substitution is
   applied to it - which is exactly what normalize_module does to recorded
   initializers. *)
lemma elab_decls_invariant_subst_typing:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and typed: "core_term_type env ghost tm = Some ty"
      and wk: "is_well_kinded env ty"
  shows "core_term_type env ghost (apply_subst_to_term (CM_TypeSubst m) tm) = Some ty"
proof -
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope0: "tyenv_module_scope env0"
    using ctx unfolding elab_context_ok_def by blast
  have idem: "idempotent_subst (CM_TypeSubst m)"
    using minv unfolding core_module_invariant_def by blast
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  have ok: "module_env_subst_ok (CM_TypeSubst m) env env"
   and rt_ok: "module_env_subst_runtime_ok (CM_TypeSubst m) env env"
    using elab_decls_invariant_module_env_subst_ok[OF inv] by blast+
  have "core_term_type (apply_subst_to_module_env (CM_TypeSubst m) env env) ghost
          (apply_subst_to_term (CM_TypeSubst m) tm)
        = Some (apply_subst (CM_TypeSubst m) ty)"
    using core_term_type_subst_module_env[OF typed tyenv_well_formed_binders_distinct[OF wf] ok] rt_ok
      elab_decls_invariant_def inv typesubst_complete_def by auto
  moreover have "apply_subst_to_module_env (CM_TypeSubst m) env env = env"
    using state_env_subst_absorb[OF env_eq scope0 idem] .
  moreover have "apply_subst (CM_TypeSubst m) ty = ty"
    using apply_subst_id_on_env_type[OF tv_disj wk] .
  ultimately show ?thesis by simp
qed


(* -------------------------------------------------------------------------- *)
(* Declared global types at module scope                                      *)
(* -------------------------------------------------------------------------- *)

(* At module scope the "globals-only" kinding env of tyenv_vars_well_kinded /
   tyenv_vars_runtime collapses to the env itself (TE_AbstractTypes =
   TE_TypeVars, and TE_RuntimeTypeVars is absorbed by the intersection). *)
lemma global_decl_well_kinded_module_scope:
  assumes wf: "tyenv_well_formed env"
      and scope: "tyenv_module_scope env"
      and lk: "fmlookup (TE_GlobalVars env) name = Some ty"
  shows "is_well_kinded env ty"
proof -
  have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env \<rparr>) ty"
    using wf lk unfolding tyenv_well_formed_def tyenv_vars_well_kinded_def by blast
  moreover have "TE_AbstractTypes env = TE_TypeVars env"
    using scope unfolding tyenv_module_scope_def by blast
  ultimately show ?thesis by simp
qed

lemma global_decl_runtime_module_scope:
  assumes wf: "tyenv_well_formed env"
      and scope: "tyenv_module_scope env"
      and lk: "fmlookup (TE_GlobalVars env) name = Some ty"
  shows "is_runtime_type env ty"
proof -
  have "is_runtime_type (env \<lparr> TE_TypeVars := TE_AbstractTypes env,
                               TE_RuntimeTypeVars := TE_AbstractTypes env
                                                      |\<inter>| TE_RuntimeTypeVars env \<rparr>) ty"
    using wf lk unfolding tyenv_well_formed_def tyenv_vars_runtime_def by blast
  moreover have "TE_AbstractTypes env = TE_TypeVars env"
    using scope unfolding tyenv_module_scope_def by blast
  moreover have "TE_TypeVars env |\<inter>| TE_RuntimeTypeVars env = TE_RuntimeTypeVars env"
    using wf unfolding tyenv_well_formed_def tyenv_runtime_tyvars_subset_def
    by (simp add: inf.absorb2)
  ultimately show ?thesis by simp
qed


(* -------------------------------------------------------------------------- *)
(* Adding a global declaration to an env                                      *)
(* -------------------------------------------------------------------------- *)

(* Adding a fresh global is a tyenv extension (old entries survive). *)
lemma tyenv_extends_add_global:
  assumes fresh: "name |\<notin>| fmdom (TE_GlobalVars env)"
  shows "tyenv_extends env (tyenv_add_global name ty env)"
  unfolding tyenv_extends_def tyenv_add_global_def
  using fresh by auto

(* Adding a well-kinded runtime-typed global to a module-scope env preserves
   well-formedness. Only the TE_GlobalVars clauses do real work; everything
   else transfers by congruence. *)
lemma tyenv_well_formed_add_global:
  assumes wf: "tyenv_well_formed env"
      and scope: "tyenv_module_scope env"
      and wk: "is_well_kinded env ty"
      and rt: "is_runtime_type env ty"
  shows "tyenv_well_formed (tyenv_add_global name ty env)"
proof -
  let ?env' = "tyenv_add_global name ty env"
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope unfolding tyenv_module_scope_def by blast
  have rtv_tv: "TE_RuntimeTypeVars env |\<subseteq>| TE_TypeVars env"
    using wf unfolding tyenv_well_formed_def tyenv_runtime_tyvars_subset_def by blast
  have tv_int: "TE_TypeVars env |\<inter>| TE_RuntimeTypeVars env = TE_RuntimeTypeVars env"
    using rtv_tv by (simp add: inf.absorb2)
  have wk_cong: "\<And>tvs ty'. is_well_kinded (?env' \<lparr> TE_TypeVars := tvs \<rparr>) ty'
                          = is_well_kinded (env \<lparr> TE_TypeVars := tvs \<rparr>) ty'"
    by (rule is_well_kinded_cong_env) (simp_all add: tyenv_add_global_def)
  have wk_cong0: "\<And>ty'. is_well_kinded ?env' ty' = is_well_kinded env ty'"
    by (rule is_well_kinded_cong_env) (simp_all add: tyenv_add_global_def)
  have rt_cong: "\<And>tvs rtvs ty'.
        is_runtime_type (?env' \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty'
      = is_runtime_type (env \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty'"
    by (rule is_runtime_type_cong_env) (simp_all add: tyenv_add_global_def)
  have rt_cong0: "\<And>ty'. is_runtime_type ?env' ty' = is_runtime_type env ty'"
    by (rule is_runtime_type_cong_env) (simp_all add: tyenv_add_global_def)
  \<comment> \<open>Folded projections: rewriting with these (rather than unfolding the
      definition) keeps the cong rules' left-hand sides intact.\<close>
  have proj: "TE_LocalVars ?env' = TE_LocalVars env"
             "TE_GhostLocals ?env' = TE_GhostLocals env"
             "TE_TypeVars ?env' = TE_TypeVars env"
             "TE_RuntimeTypeVars ?env' = TE_RuntimeTypeVars env"
             "TE_AbstractTypes ?env' = TE_AbstractTypes env"
             "TE_ReturnType ?env' = TE_ReturnType env"
             "TE_FunctionGhost ?env' = TE_FunctionGhost env"
             "TE_Functions ?env' = TE_Functions env"
             "TE_Datatypes ?env' = TE_Datatypes env"
             "TE_DataCtors ?env' = TE_DataCtors env"
             "TE_DataCtorsByType ?env' = TE_DataCtorsByType env"
    by (simp_all add: tyenv_add_global_def)
  have vwk: "tyenv_vars_well_kinded env"
   and vrt: "tyenv_vars_runtime env"
   and gvs: "tyenv_ghost_vars_subset env"
   and rwk: "tyenv_return_type_well_kinded env"
   and rrt: "tyenv_return_type_runtime env"
   and rrc: "tyenv_return_type_complete env"
   and cons: "tyenv_ctors_consistent env"
   and pwk: "tyenv_payloads_well_kinded env"
   and pcp: "tyenv_payloads_complete env"
   and ctd: "tyenv_ctor_tyvars_distinct env"
   and cbt: "tyenv_ctors_by_type_consistent env"
   and fwk: "tyenv_fun_types_well_kinded env"
   and ftd: "tyenv_fun_tyvars_distinct env"
   and fgc: "tyenv_fun_ghost_constraint env"
   and frc: "tyenv_fun_return_types_complete env"
   and ctf: "tyenv_ctor_tyvars_fresh env"
   and ftf: "tyenv_fun_tyvars_fresh env"
   and rts: "tyenv_runtime_tyvars_subset env"
   and ats: "tyenv_abstract_types_subset env"
   and dne: "tyenv_datatypes_nonempty env"
    using wf unfolding tyenv_well_formed_def by blast+
  have vwk': "tyenv_vars_well_kinded ?env'"
    unfolding tyenv_vars_well_kinded_def
  proof (intro conjI allI impI)
    fix n ty' assume "fmlookup (TE_LocalVars ?env') n = Some ty'"
    then have "fmlookup (TE_LocalVars env) n = Some ty'"
      by (simp add: tyenv_add_global_def)
    then have "is_well_kinded env ty'"
      using vwk unfolding tyenv_vars_well_kinded_def by blast
    then show "is_well_kinded ?env' ty'" by (simp add: wk_cong0)
  next
    fix n ty' assume lk: "fmlookup (TE_GlobalVars ?env') n = Some ty'"
    show "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env' \<rparr>) ty'"
    proof (cases "n = name")
      case True
      then have ty'_eq: "ty' = ty" using lk by (simp add: tyenv_add_global_def)
      show ?thesis
        using wk ty'_eq abs_tv by (simp add: proj wk_cong wk_cong0)
    next
      case False
      then have "fmlookup (TE_GlobalVars env) n = Some ty'"
        using lk by (simp add: tyenv_add_global_def)
      then have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env \<rparr>) ty'"
        using vwk unfolding tyenv_vars_well_kinded_def by blast
      then show ?thesis by (simp add: proj wk_cong wk_cong0 abs_tv)
    qed
  qed
  have vrt': "tyenv_vars_runtime ?env'"
    unfolding tyenv_vars_runtime_def
  proof (intro conjI allI impI)
    fix n ty'
    assume "fmlookup (TE_LocalVars ?env') n = Some ty' \<and> n |\<notin>| TE_GhostLocals ?env'"
    then have "fmlookup (TE_LocalVars env) n = Some ty'" "n |\<notin>| TE_GhostLocals env"
      by (simp_all add: tyenv_add_global_def)
    then have "is_runtime_type env ty'"
      using vrt unfolding tyenv_vars_runtime_def by blast
    then show "is_runtime_type ?env' ty'" by (simp add: rt_cong0)
  next
    fix n ty'
    assume h: "fmlookup (TE_GlobalVars ?env') n = Some ty'"
    then have lk: "fmlookup (fmupd name ty (TE_GlobalVars env)) n = Some ty'"
      by (simp add: tyenv_add_global_def)
    show "is_runtime_type (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env',
                                   TE_RuntimeTypeVars := TE_AbstractTypes ?env'
                                     |\<inter>| TE_RuntimeTypeVars ?env' \<rparr>) ty'"
    proof (cases "n = name")
      case True
      then have ty'_eq: "ty' = ty" using lk by simp
      show ?thesis
        using rt ty'_eq by (simp add: proj rt_cong rt_cong0 abs_tv tv_int)
    next
      case False
      then have lk_env: "fmlookup (TE_GlobalVars env) n = Some ty'" using lk by simp
      have "is_runtime_type (env \<lparr> TE_TypeVars := TE_AbstractTypes env,
                                   TE_RuntimeTypeVars := TE_AbstractTypes env
                                     |\<inter>| TE_RuntimeTypeVars env \<rparr>) ty'"
        using vrt lk_env unfolding tyenv_vars_runtime_def by blast
      then show ?thesis by (simp add: proj rt_cong rt_cong0 abs_tv tv_int)
    qed
  qed
  have gvs': "tyenv_ghost_vars_subset ?env'"
    using gvs unfolding tyenv_ghost_vars_subset_def
    by (auto simp: tyenv_add_global_def)
  have rwk': "tyenv_return_type_well_kinded ?env'"
    using rwk unfolding tyenv_return_type_well_kinded_def
    by (simp add: proj wk_cong0)
  have rrt': "tyenv_return_type_runtime ?env'"
    using rrt unfolding tyenv_return_type_runtime_def
    by (simp add: proj rt_cong0)
  have cons': "tyenv_ctors_consistent ?env'"
    using cons unfolding tyenv_ctors_consistent_def
    by (simp add: tyenv_add_global_def)
  have pwk': "tyenv_payloads_well_kinded ?env'"
    using pwk unfolding tyenv_payloads_well_kinded_def
    by (simp add: proj wk_cong)
  have pcp': "tyenv_payloads_complete ?env'"
    using pcp unfolding tyenv_payloads_complete_def
    by (simp add: tyenv_add_global_def)
  have ctd': "tyenv_ctor_tyvars_distinct ?env'"
    using ctd unfolding tyenv_ctor_tyvars_distinct_def
    by (simp add: tyenv_add_global_def)
  have cbt': "tyenv_ctors_by_type_consistent ?env'"
    using cbt unfolding tyenv_ctors_by_type_consistent_def
    by (simp add: tyenv_add_global_def)
  have fwk': "tyenv_fun_types_well_kinded ?env'"
    using fwk unfolding tyenv_fun_types_well_kinded_def
    by (simp add: proj wk_cong)
  have ftd': "tyenv_fun_tyvars_distinct ?env'"
    using ftd unfolding tyenv_fun_tyvars_distinct_def
    by (simp add: tyenv_add_global_def)
  have fgc': "tyenv_fun_ghost_constraint ?env'"
    using fgc unfolding tyenv_fun_ghost_constraint_def Let_def
    by (simp add: proj rt_cong)
  have frc': "tyenv_fun_return_types_complete ?env'"
    using frc unfolding tyenv_fun_return_types_complete_def
    by (simp add: proj tyenv_add_global_def)
  have ctf': "tyenv_ctor_tyvars_fresh ?env'"
    using ctf unfolding tyenv_ctor_tyvars_fresh_def
    by (simp add: tyenv_add_global_def)
  have ftf': "tyenv_fun_tyvars_fresh ?env'"
    using ftf unfolding tyenv_fun_tyvars_fresh_def
    by (simp add: tyenv_add_global_def)
  have rts': "tyenv_runtime_tyvars_subset ?env'"
    using rts unfolding tyenv_runtime_tyvars_subset_def
    by (simp add: tyenv_add_global_def)
  have ats': "tyenv_abstract_types_subset ?env'"
    using ats unfolding tyenv_abstract_types_subset_def
    by (simp add: tyenv_add_global_def)
  have dne': "tyenv_datatypes_nonempty ?env'"
    using dne unfolding tyenv_datatypes_nonempty_def
    by (simp add: tyenv_add_global_def)
  have rrc': "tyenv_return_type_complete ?env'"
    using rrc unfolding tyenv_return_type_complete_def by (simp add: proj)
  have fca': "tyenv_first_ctor_acyclic ?env'"
    using tyenv_well_formed_first_ctor_acyclic[OF wf] by (simp add: tyenv_add_global_def)
  show ?thesis
    unfolding tyenv_well_formed_def
    using vwk' vrt' gvs' rwk' rrt' cons' pwk' pcp' ctd' cbt' fwk' ftd' fgc' ctf'
          ftf' rts' ats' dne' rrc' frc' fca'
    by blast
qed

(* Recorded globals / functions stay well-typed across a tyenv extension
   (with unchanged abstract types, for the function bodies' envs). *)
lemma module_globals_well_typed_tyenv_extends:
  assumes gwt: "module_globals_well_typed env G"
      and ext: "tyenv_extends env env'"
      and cons: "tyenv_ctors_consistent env"
  shows "module_globals_well_typed env' G"
  unfolding module_globals_well_typed_def
proof (intro allI impI)
  fix name v assume lk: "fmlookup G name = Some v"
  from gwt lk obtain declTy where
    d: "fmlookup (TE_GlobalVars env) name = Some declTy" and
    t: "value_has_type env v declTy"
    unfolding module_globals_well_typed_def by blast
  have d': "fmlookup (TE_GlobalVars env') name = Some declTy"
    using ext d unfolding tyenv_extends_def by blast
  have "value_has_type env' v declTy"
    using value_has_type_tyenv_extends[OF ext t] .
  then show "\<exists>declTy. fmlookup (TE_GlobalVars env') name = Some declTy \<and>
          value_has_type env' v declTy"
    using d' by blast
qed

(* The body env of a function extends along with the enclosing env, provided
   the abstract types are unchanged and the function's type parameters shadow
   no abstract type: then the body envs' ghost sets are those of the enclosing
   envs, and the ghost clause of the extension carries over. *)
lemma module_body_env_for_tyenv_extends:
  assumes ext: "tyenv_extends env env'"
      and abs_eq: "TE_AbstractTypes env' = TE_AbstractTypes env"
      and fresh: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes env = {||}"
  shows "tyenv_extends (module_body_env_for env names info)
                       (module_body_env_for env' names info)"
proof -
  have notin: "\<And>x. x |\<in>| fset_of_list (FI_TyArgs info) \<Longrightarrow> x |\<notin>| TE_AbstractTypes env"
    using fresh by (metis fempty_iff finter_iff)
  have eq: "TE_AbstractTypes env
              |\<inter>| ((TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                        |\<union>| fset_of_list (FI_TyArgs info))
            = TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env"
    using notin by (intro fset_eqI) auto
  show ?thesis
    using ext[unfolded tyenv_extends_def] abs_eq
    unfolding tyenv_extends_def module_body_env_for_def by (auto simp: eq)
qed

(* Function contracts stay well-typed when the env is extended: the contract
   envs are body envs, which extend along with the enclosing env. *)
lemma fun_contracts_well_typed_tyenv_extends:
  assumes ok: "fun_contracts_well_typed env info"
      and ext: "tyenv_extends env env'"
      and cons: "tyenv_ctors_consistent env"
      and abs_eq: "TE_AbstractTypes env' = TE_AbstractTypes env"
      and fresh: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes env = {||}"
  shows "fun_contracts_well_typed env' info"
proof -
  have step: "core_term_type (module_body_env_for env' names info') Ghost tm = Some CoreTy_Bool"
    if t: "core_term_type (module_body_env_for env names info') Ghost tm = Some CoreTy_Bool"
    and tyargs: "FI_TyArgs info' = FI_TyArgs info"
    for names info' tm
  proof -
    have fresh': "fset_of_list (FI_TyArgs info') |\<inter>| TE_AbstractTypes env = {||}"
      unfolding tyargs by (rule fresh)
    have body_ext: "tyenv_extends (module_body_env_for env names info')
                                  (module_body_env_for env' names info')"
      by (rule module_body_env_for_tyenv_extends[OF ext abs_eq fresh'])
    have cons_body: "tyenv_ctors_consistent (module_body_env_for env names info')"
      using cons unfolding tyenv_ctors_consistent_def module_body_env_for_def by simp
    show ?thesis
      using core_term_type_tyenv_extends[OF body_ext cons_body t] .
  qed
  show ?thesis
    unfolding fun_contracts_well_typed_def contracts_typed_in_def
  proof (intro conjI ballI)
    fix tm assume "tm \<in> set (FI_Requires info)"
    then have "core_term_type
                 (module_body_env_for env (contract_arg_names (length (FI_TmArgs info))) info)
                 Ghost tm = Some CoreTy_Bool"
      using ok unfolding fun_contracts_well_typed_def contracts_typed_in_def by blast
    then show "core_term_type
                 (module_body_env_for env' (contract_arg_names (length (FI_TmArgs info))) info)
                 Ghost tm = Some CoreTy_Bool"
      by (rule step[OF _ refl])
  next
    fix tm assume "tm \<in> set (FI_Ensures info)"
    then have "core_term_type
                 (module_body_env_for env (contract_post_names (length (FI_TmArgs info)))
                    (post_funinfo info))
                 Ghost tm = Some CoreTy_Bool"
      using ok unfolding fun_contracts_well_typed_def contracts_typed_in_def by blast
    then show "core_term_type
                 (module_body_env_for env' (contract_post_names (length (FI_TmArgs info)))
                    (post_funinfo info))
                 Ghost tm = Some CoreTy_Bool"
      by (rule step[OF _ post_funinfo_simps(1)])
  qed
qed

lemma module_functions_well_typed_tyenv_extends:
  assumes fwt: "module_functions_well_typed env F"
      and ext: "tyenv_extends env env'"
      and cons: "tyenv_ctors_consistent env"
      and abs_eq: "TE_AbstractTypes env' = TE_AbstractTypes env"
      and fresh: "tyenv_fun_tyvars_fresh env"
  shows "module_functions_well_typed env' F"
  unfolding module_functions_well_typed_def
proof (intro allI impI)
  fix name f assume lk: "fmlookup F name = Some f"
  from fwt lk obtain info where
    info: "fmlookup (TE_Functions env) name = Some info" and
    len: "length (CF_Args f) = length (FI_TmArgs info)" and
    dst: "distinct (CF_Args f)" and
    body: "case CF_Body f of
             None \<Rightarrow> True
           | Some body \<Rightarrow> core_statement_list_type
               (module_body_env_for env (CF_Args f) info) (FI_Ghost info) body \<noteq> None" and
    ctr: "fun_contracts_well_typed env info" and
    decr: "has_valid_decreases_type (module_body_env_for env (CF_Args f) info)
             (CF_Decreases f)"
    unfolding module_functions_well_typed_def by blast
  have fr: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes env = {||}"
    using fresh info unfolding tyenv_fun_tyvars_fresh_def by blast
  have ctr': "fun_contracts_well_typed env' info"
    using fun_contracts_well_typed_tyenv_extends[OF ctr ext cons abs_eq fr] .
  have info': "fmlookup (TE_Functions env') name = Some info"
    using ext info unfolding tyenv_extends_def by blast
  have body_ext: "tyenv_extends (module_body_env_for env (CF_Args f) info)
                                (module_body_env_for env' (CF_Args f) info)"
    by (rule module_body_env_for_tyenv_extends[OF ext abs_eq fr])
  have cons_body: "tyenv_ctors_consistent (module_body_env_for env (CF_Args f) info)"
    using cons unfolding tyenv_ctors_consistent_def module_body_env_for_def by simp
  have body': "case CF_Body f of
                 None \<Rightarrow> True
               | Some body \<Rightarrow> core_statement_list_type
                   (module_body_env_for env' (CF_Args f) info) (FI_Ghost info) body \<noteq> None"
  proof (cases "CF_Body f")
    case None then show ?thesis by simp
  next
    case (Some body)
    then obtain out where t: "core_statement_list_type
        (module_body_env_for env (CF_Args f) info) (FI_Ghost info) body = Some out"
      using body
      by (cases "core_statement_list_type
                   (module_body_env_for env (CF_Args f) info) (FI_Ghost info) body")
         auto
    obtain out2 where "core_statement_list_type
        (module_body_env_for env' (CF_Args f) info) (FI_Ghost info) body = Some out2"
      using core_statement_list_type_tyenv_extends[OF t body_ext cons_body] by blast
    then show ?thesis using Some by simp
  qed
  show "\<exists>info. fmlookup (TE_Functions env') name = Some info \<and>
               length (CF_Args f) = length (FI_TmArgs info) \<and>
               distinct (CF_Args f) \<and>
               (case CF_Body f of
                  None \<Rightarrow> True
                | Some body \<Rightarrow> core_statement_list_type
                    (module_body_env_for env' (CF_Args f) info) (FI_Ghost info) body \<noteq> None) \<and>
               fun_contracts_well_typed env' info \<and>
               has_valid_decreases_type (module_body_env_for env' (CF_Args f) info)
                 (CF_Decreases f)"
    using info' len dst body' ctr'
          has_valid_decreases_type_tyenv_extends[OF body_ext cons_body decr]
    by simp
qed

(* tyenv_add_global commutes with module_context_env, provided the new type
   is untouched by the module's substitution. *)
lemma module_context_env_add_global:
  assumes subst_id: "apply_subst (CM_TypeSubst m) ty = ty"
  shows "tyenv_add_global name ty (module_context_env env0 m)
       = module_context_env env0 (m \<lparr> CM_TyEnv := tyenv_add_global name ty (CM_TyEnv m) \<rparr>)"
  unfolding module_context_env_def apply_subst_to_tyenv_def tyenv_add_global_def
  by (simp add: fmmap_fmupd subst_id)


(* -------------------------------------------------------------------------- *)
(* Correctness of the constant-initializer helpers                            *)
(* -------------------------------------------------------------------------- *)

(* A successful elab_const_rhs produces a term of the declared type (and a
   compile-time constant, in the non-ghost case). *)
lemma elab_const_rhs_correct:
  assumes elab: "elab_const_rhs env elabEnv ghost loc declTy rhs = Inr finalTm"
      and wf: "tyenv_well_formed env"
      and eewf: "elabenv_well_formed env elabEnv"
      and bound: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
      and wk: "is_well_kinded env declTy"
      and rt: "ghost = NotGhost \<longrightarrow> is_runtime_type env declTy"
  shows "core_term_type env ghost finalTm = Some declTy"
    and "ghost = NotGhost \<longrightarrow> is_constant_term finalTm"
proof -
  from elab obtain coreTm rhsTy next_mv coreTm' where
    etm: "elab_term env elabEnv ghost rhs 0 = Inr (coreTm, rhsTy, next_mv)" and
    co: "coerce_term_to_type env loc coreTm rhsTy declTy = Inr coreTm'" and
    inf: "term_inferred env coreTm'" and
    fin: "finalTm = coreTm'"
    unfolding elab_const_rhs_def
    by (auto split: sum.splits prod.splits if_splits)
  show "ghost = NotGhost \<longrightarrow> is_constant_term finalTm"
    using elab unfolding elab_const_rhs_def
    by (auto split: sum.splits prod.splits if_splits)
  have typed_ext: "core_term_type (extend_env_with_tyvars env ghost 0 next_mv)
                     ghost coreTm = Some rhsTy"
    using elab_term_correct(1)[OF etm wf eewf] bound by simp
  show "core_term_type env ghost finalTm = Some declTy"
    unfolding fin
    using coerce_inferred_typed_in_env[OF typed_ext co inf wf bound wk rt] .
qed

(* Likewise for the inferred-type form; here the result type is additionally
   well-kinded (runtime, if non-ghost) courtesy of the no-metavariable check on
   the term. *)
lemma elab_const_rhs_infer_correct:
  assumes elab: "elab_const_rhs_infer env elabEnv ghost loc rhs = Inr (finalTm, resTy)"
      and wf: "tyenv_well_formed env"
      and eewf: "elabenv_well_formed env elabEnv"
      and bound: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
  shows "core_term_type env ghost finalTm = Some resTy"
    and "is_well_kinded env resTy"
    and "ghost = NotGhost \<longrightarrow> is_runtime_type env resTy"
    and "ghost = NotGhost \<longrightarrow> is_constant_term finalTm"
proof -
  from elab obtain next_mv where
    etm: "elab_term env elabEnv ghost rhs 0 = Inr (finalTm, resTy, next_mv)" and
    inf: "term_inferred env finalTm"
    unfolding elab_const_rhs_infer_def
    by (auto split: sum.splits prod.splits if_splits)
  show "ghost = NotGhost \<longrightarrow> is_constant_term finalTm"
    using elab unfolding elab_const_rhs_infer_def
    by (auto split: sum.splits prod.splits if_splits)
  show "core_term_type env ghost finalTm = Some resTy"
    using elab_term_inferred_typed(1)[OF etm wf eewf bound inf] .
  have wkrt: "is_well_kinded env resTy \<and> (ghost = NotGhost \<longrightarrow> is_runtime_type env resTy)"
    using elab_term_inferred_typed(2)[OF etm wf eewf bound inf] .
  then show "is_well_kinded env resTy"
        and "ghost = NotGhost \<longrightarrow> is_runtime_type env resTy" by blast+
qed


(* ========================================================================== *)
(* Each declaration preserves the invariant                                   *)
(* ========================================================================== *)

(* The main induction: elaborating one declaration (with metavariable-fresh
   binders) preserves the invariant. *)
(* ---- Constants ---- *)

(* Step 1: declaring a fresh global (in both the state env and the module's
   CM_TyEnv) preserves the invariant. *)
lemma elab_decls_invariant_add_global:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and notin: "\<not> term_name_in_scope env name"
      and wk: "is_well_kinded env ty"
      and rt: "is_runtime_type env ty"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals
           (tyenv_add_global name ty env) elabEnv
           (m \<lparr> CM_TyEnv := tyenv_add_global name ty (CM_TyEnv m) \<rparr>)"
proof -
  let ?env' = "tyenv_add_global name ty env"
  let ?m' = "m \<lparr> CM_TyEnv := tyenv_add_global name ty (CM_TyEnv m) \<rparr>"
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and own_disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and swk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and tsc: "typesubst_complete (CM_TypeSubst m)"
   and dom_own: "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract"
   and dom_td: "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)"
   and cap_env: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and mv_fn: "\<forall>fname info. fmlookup (TE_Functions env) fname = Some info \<longrightarrow>
                 list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
   and cgwt: "module_globals_well_typed env ctxGlobals"
   and gwt: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
   and fwt: "module_functions_well_typed env (CM_Functions (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  have subst_id: "apply_subst (CM_TypeSubst m) ty = ty"
    using apply_subst_id_on_env_type[OF tv_disj wk] .
  have fresh_g: "name |\<notin>| fmdom (TE_GlobalVars env)"
    using notin unfolding term_name_in_scope_def by blast
  have ext: "tyenv_extends env ?env'"
    using tyenv_extends_add_global[OF fresh_g] .
  have cons: "tyenv_ctors_consistent env"
    using wf unfolding tyenv_well_formed_def by blast
  \<comment> \<open>The individual conjuncts.\<close>
  have env_eq': "?env' = module_context_env env0 ?m'"
    using module_context_env_add_global[OF subst_id, of name env0] env_eq by simp
  have minv': "core_module_invariant ?m'"
proof -
    \<comment> \<open>The freshness conjuncts read only the signature tables and t
he abstract
        types, which a global declaration leaves alone.\<close>
    have cf: "tyenv_ctor_tyvars_fresh (CM_TyEnv m)"
     and ff: "tyenv_fun_tyvars_fresh (CM_TyEnv m)"
      using minv unfolding core_module_invariant_def module_tyvars_fresh_def by blast+
    have cf': "tyenv_ctor_tyvars_fresh (CM_TyEnv ?m')"
      using cf unfolding tyenv_ctor_tyvars_fresh_def by (simp add: tyenv_add_global_def)
    have ff': "tyenv_fun_tyvars_fresh (CM_TyEnv ?m')"
      using ff unfolding tyenv_fun_tyvars_fresh_def by (simp add: tyenv_add_global_def)
    show ?thesis
      using minv cf' ff'
      unfolding core_module_invariant_def capture_avoiding_def
                module_tyvars_fresh_def tyenv_module_scope_def
      by (simp add: tyenv_add_global_def)
  qed
  have own_disj': "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}"
    using own_disj by (simp add: tyenv_add_global_def)
  have wf': "tyenv_well_formed ?env'"
    using tyenv_well_formed_add_global[OF wf scope_env wk rt] .
  have cong_ee: "elabenv_well_formed ?env' elabEnv = elabenv_well_formed env elabEnv"
    by (rule elabenv_well_formed_cong_env) (simp_all add: tyenv_add_global_def)
  have eewf': "elabenv_well_formed ?env' elabEnv"
    using eewf cong_ee by simp
  have swk_env': "typesubst_well_kinded ?env' (CM_TypeSubst m)"
    by (rule typesubst_well_kinded_mono[OF swk]) (simp_all add: tyenv_add_global_def)
  have sbt_cong: "scope_bound_tyvars ?env' elabEnv = scope_bound_tyvars env elabEnv"
    by (rule scope_bound_tyvars_cong_env) (simp_all add: tyenv_add_global_def)
  have mv_tv': "\<forall>n. n |\<in>| TE_TypeVars ?env' \<longrightarrow> tyvar_fresh_ok n 0"
    using mv_tv by (simp add: tyenv_add_global_def)
  have mv_fn': "\<forall>fname info. fmlookup (TE_Functions ?env') fname = Some info \<longrightarrow>
                  list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
    using mv_fn by (simp add: tyenv_add_global_def)
  have glb_same: "CM_GlobalVars (normalize_module ?m') = CM_GlobalVars (normalize_module m)"
    by (simp add: normalize_module_def)
  have fns_same: "CM_Functions (normalize_module ?m') = CM_Functions (normalize_module m)"
    by (simp add: normalize_module_def)
  have cgwt': "module_globals_well_typed ?env' ctxGlobals"
    by (rule module_globals_well_typed_tyenv_extends[OF cgwt ext cons])
  have gwt': "module_globals_well_typed ?env' (CM_GlobalVars (normalize_module ?m'))"
    unfolding glb_same
    by (rule module_globals_well_typed_tyenv_extends[OF gwt ext cons])
  have fresh_fn: "tyenv_fun_tyvars_fresh env"
    using wf unfolding tyenv_well_formed_def by blast
  have fwt': "module_functions_well_typed ?env' (CM_Functions (normalize_module ?m'))"
    unfolding fns_same
    by (rule module_functions_well_typed_tyenv_extends[OF fwt ext cons _ fresh_fn])
       (simp add: tyenv_add_global_def)
  show ?thesis
    unfolding elab_decls_invariant_def
  proof (intro conjI)
    show "elab_context_ok env0 ownAbstract" using ctx .
    show "?env' = module_context_env env0 ?m'" using env_eq' .
    show "core_module_invariant ?m'" using minv' .
    show "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}" using own_disj' .
    show "tyenv_well_formed ?env'" using wf' .
    show "elabenv_well_formed ?env' elabEnv" using eewf' .
    show "typesubst_well_kinded ?env' (CM_TypeSubst ?m')" using swk_env' by simp
    show "typesubst_complete (CM_TypeSubst ?m')" using tsc by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| ownAbstract" using dom_own by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| fmdom (EE_Typedefs elabEnv)" using dom_td by simp
    show "subst_names (CM_TypeSubst ?m') |\<inter>| scope_bound_tyvars ?env' elabEnv = {||}"
      using cap_env sbt_cong by simp
    show "\<forall>n. n |\<in>| TE_TypeVars ?env' \<longrightarrow> tyvar_fresh_ok n 0" using mv_tv' .
    show "\<forall>fname info. fmlookup (TE_Functions ?env') fname = Some info \<longrightarrow>
            list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)" using mv_fn' .
    show "module_globals_well_typed ?env' ctxGlobals" using cgwt' .
    show "module_globals_well_typed ?env' (CM_GlobalVars (normalize_module ?m'))"
      using gwt' .
    show "module_functions_well_typed ?env' (CM_Functions (normalize_module ?m'))"
      using fwt' .
  qed
qed

(* Step 2: recording an initializer's value for an already-declared global
   (only CM_GlobalVars changes; the env is untouched). The value is supplied
   already typed at the declared type - the caller obtains it from
   fold_const_type_preservation. *)
lemma elab_decls_invariant_define_global:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and decl: "fmlookup (TE_GlobalVars env) name = Some declTy"
      and vht: "value_has_type env v declTy"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv
           (m \<lparr> CM_GlobalVars := fmupd name v (CM_GlobalVars m) \<rparr>)"
proof -
  let ?m' = "m \<lparr> CM_GlobalVars := fmupd name v (CM_GlobalVars m) \<rparr>"
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and own_disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and swk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and tsc: "typesubst_complete (CM_TypeSubst m)"
   and dom_own: "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract"
   and dom_td: "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)"
   and cap_env: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and mv_fn: "\<forall>fname info. fmlookup (TE_Functions env) fname = Some info \<longrightarrow>
                 list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
   and cgwt: "module_globals_well_typed env ctxGlobals"
   and gwt: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
   and fwt: "module_functions_well_typed env (CM_Functions (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+
  have mce_same: "module_context_env env0 ?m' = module_context_env env0 m"
    unfolding module_context_env_def by simp
  have minv': "core_module_invariant ?m'"
    using minv
    unfolding core_module_invariant_def capture_avoiding_def
              module_tyvars_fresh_def tyenv_module_scope_def
    by simp
  \<comment> \<open>Values are untouched by normalization: the new entry simply joins the
      old ones.\<close>
  have norm_glb: "CM_GlobalVars (normalize_module ?m')
                = fmupd name v (CM_GlobalVars (normalize_module m))"
    by (simp add: normalize_module_def)
  have gwt': "module_globals_well_typed env (CM_GlobalVars (normalize_module ?m'))"
    unfolding norm_glb module_globals_well_typed_def
  proof (intro allI impI)
    fix n v'
    assume lk: "fmlookup (fmupd name v (CM_GlobalVars (normalize_module m))) n = Some v'"
    show "\<exists>dTy. fmlookup (TE_GlobalVars env) n = Some dTy \<and>
            value_has_type env v' dTy"
    proof (cases "n = name")
      case True
      then have "v' = v" using lk by simp
      then show ?thesis using decl vht True by auto
    next
      case False
      then have "fmlookup (CM_GlobalVars (normalize_module m)) n = Some v'"
        using lk by simp
      then show ?thesis using gwt unfolding module_globals_well_typed_def by blast
    qed
  qed
  have fns_same: "CM_Functions (normalize_module ?m') = CM_Functions (normalize_module m)"
    by (simp add: normalize_module_def)
  show ?thesis
    unfolding elab_decls_invariant_def
  proof (intro conjI)
    show "elab_context_ok env0 ownAbstract" using ctx .
    show "env = module_context_env env0 ?m'" using env_eq mce_same by simp
    show "core_module_invariant ?m'" using minv' .
    show "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}" using own_disj by simp
    show "tyenv_well_formed env" using wf .
    show "elabenv_well_formed env elabEnv" using eewf .
    show "typesubst_well_kinded env (CM_TypeSubst ?m')" using swk by simp
    show "typesubst_complete (CM_TypeSubst ?m')" using tsc by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| ownAbstract" using dom_own by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| fmdom (EE_Typedefs elabEnv)" using dom_td by simp
    show "subst_names (CM_TypeSubst ?m') |\<inter>| scope_bound_tyvars env elabEnv = {||}"
      using cap_env by simp
    show "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0" using mv_tv .
    show "\<forall>fname info. fmlookup (TE_Functions env) fname = Some info \<longrightarrow>
            list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)" using mv_fn .
    show "module_globals_well_typed env ctxGlobals" using cgwt .
    show "module_globals_well_typed env (CM_GlobalVars (normalize_module ?m'))"
      using gwt' .
    show "module_functions_well_typed env (CM_Functions (normalize_module ?m'))"
      using fwt unfolding fns_same .
  qed
qed

(* Steps 1+2 composed: declaring and defining a fresh global at once. *)
lemma elab_decls_invariant_declare_define_global:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and notin: "\<not> term_name_in_scope env name"
      and wk: "is_well_kinded env ty"
      and rt: "is_runtime_type env ty"
      and vht: "value_has_type env v ty"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals
           (tyenv_add_global name ty env) elabEnv
           (m \<lparr> CM_TyEnv := tyenv_add_global name ty (CM_TyEnv m),
                CM_GlobalVars := fmupd name v (CM_GlobalVars m) \<rparr>)"
proof -
  let ?env1 = "tyenv_add_global name ty env"
  let ?m1 = "m \<lparr> CM_TyEnv := tyenv_add_global name ty (CM_TyEnv m) \<rparr>"
  have wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast
  have inv1: "elab_decls_invariant env0 ownAbstract ctxGlobals ?env1 elabEnv ?m1"
    by (rule elab_decls_invariant_add_global[OF inv notin wk rt])
  have fresh_g: "name |\<notin>| fmdom (TE_GlobalVars env)"
    using notin unfolding term_name_in_scope_def by blast
  have lk1: "fmlookup (TE_GlobalVars ?env1) name = Some ty"
    by (simp add: tyenv_add_global_def)
  have ext: "tyenv_extends env ?env1"
    using tyenv_extends_add_global[OF fresh_g] .
  have cons: "tyenv_ctors_consistent env"
    using wf unfolding tyenv_well_formed_def by blast
  have vht1: "value_has_type ?env1 v ty"
    using value_has_type_tyenv_extends[OF ext vht] .
  have "elab_decls_invariant env0 ownAbstract ctxGlobals ?env1 elabEnv
          (?m1 \<lparr> CM_GlobalVars := fmupd name v (CM_GlobalVars ?m1) \<rparr>)"
    by (rule elab_decls_invariant_define_global[OF inv1 lk1 vht1])
  then show ?thesis by simp
qed

(* ---- Elimination rules for the three const-elaboration cases ---- *)

(* These three rules are generic in the ConstElabOps record; the two big
   elimination rules below (for non-ghost and ghost constants) dispatch
   through them and then evaluate the relevant ops record. *)

(* Successful elab_const_declare_only: the duplicate-name check passed, a
   type annotation was present and elaborated, and the result is CEO_Declare. *)
lemma elab_const_declare_only_Inr_elim:
  assumes ok: "elab_const_declare_only ops ghost env elabEnv m loc name optTy
                 = Inr (env', elabEnv', m')"
  obtains ty coreTy where
    "\<not> term_name_in_scope env name"
    "optTy = Some ty"
    "elab_type env elabEnv ghost ty = Inr coreTy"
    "CEO_Declare ops name coreTy env elabEnv m = (env', elabEnv', m')"
proof -
  have notin: "\<not> term_name_in_scope env name"
    using ok unfolding elab_const_declare_only_def
    by (cases "term_name_in_scope env name") simp_all
  from ok notin obtain ty where dty: "optTy = Some ty"
    unfolding elab_const_declare_only_def by (cases optTy) auto
  show thesis
  proof (cases "elab_type env elabEnv ghost ty")
    case (Inl errs)
    then have False using ok notin dty
      unfolding elab_const_declare_only_def by simp
    then show thesis ..
  next
    case (Inr coreTy)
    have res: "CEO_Declare ops name coreTy env elabEnv m = (env', elabEnv', m')"
      using ok notin dty Inr unfolding elab_const_declare_only_def by simp
    show thesis by (rule that[OF notin dty Inr res])
  qed
qed

(* Successful elab_const_define_declared: not already defined, the initializer
   elaborated against the declared type, and CEO_Define produced the new
   module. (The annotation-agreement check passed but contributes nothing to
   the result.) *)
lemma elab_const_define_declared_Inr_elim:
  assumes ok: "elab_const_define_declared ops ghost env elabEnv m loc name declTy optTy rhs
                 = Inr (env', elabEnv', m')"
  obtains finalTm m2 where
    "\<not> CEO_AlreadyDefined ops name m"
    "elab_const_rhs env elabEnv ghost loc declTy rhs = Inr finalTm"
    "CEO_Define ops loc name finalTm m = Inr m2"
    "env' = env"
    "elabEnv' = elabEnv"
    "m' = m2"
proof -
  have nd: "\<not> CEO_AlreadyDefined ops name m"
    using ok unfolding elab_const_define_declared_def
    by (cases "CEO_AlreadyDefined ops name m") simp_all
  obtain u where annot:
    "check_const_type_annot env elabEnv ghost loc declTy optTy = Inr u"
    using ok nd unfolding elab_const_define_declared_def
    by (cases "check_const_type_annot env elabEnv ghost loc declTy optTy") auto
  show thesis
  proof (cases "elab_const_rhs env elabEnv ghost loc declTy rhs")
    case (Inl errs)
    then have False using ok nd annot
      unfolding elab_const_define_declared_def by simp
    then show thesis ..
  next
    case (Inr finalTm)
    from ok nd annot Inr have ok2:
      "(case CEO_Define ops loc name finalTm m of
          Inl errs \<Rightarrow> Inl errs
        | Inr m2 \<Rightarrow> Inr (env, elabEnv, m2)) = Inr (env', elabEnv', m')"
      unfolding elab_const_define_declared_def by simp
    from ok2 obtain m2 where
      def_ok: "CEO_Define ops loc name finalTm m = Inr m2" and
      eqs: "env' = env" "elabEnv' = elabEnv" "m' = m2"
      by (cases "CEO_Define ops loc name finalTm m") auto
    show thesis by (rule that[OF nd Inr def_ok eqs(1) eqs(2) eqs(3)])
  qed
qed

(* Successful elab_const_declare_and_define: fresh name, initializer
   elaborated (annotated or inferred), then CEO_Declare and CEO_Define in
   sequence. *)
lemma elab_const_declare_and_define_Inr_elim:
  assumes ok: "elab_const_declare_and_define ops ghost env elabEnv m loc name optTy rhs
                 = Inr (env', elabEnv', m')"
  obtains finalTm declTy env1 elabEnv1 m1 m2 where
    "\<not> term_name_in_scope env name"
    "elab_const_rhs_annot env elabEnv ghost loc optTy rhs = Inr (finalTm, declTy)"
    "CEO_Declare ops name declTy env elabEnv m = (env1, elabEnv1, m1)"
    "CEO_Define ops loc name finalTm m1 = Inr m2"
    "env' = env1"
    "elabEnv' = elabEnv1"
    "m' = m2"
proof -
  have notin: "\<not> term_name_in_scope env name"
    using ok unfolding elab_const_declare_and_define_def
    by (cases "term_name_in_scope env name") simp_all
  show thesis
  proof (cases "elab_const_rhs_annot env elabEnv ghost loc optTy rhs")
    case (Inl errs)
    then have False using ok notin
      unfolding elab_const_declare_and_define_def by simp
    then show thesis ..
  next
    case (Inr p)
    obtain finalTm declTy where p_eq: "p = (finalTm, declTy)"
      by (cases p) auto
    obtain env1 elabEnv1 m1 where decl_eq:
      "CEO_Declare ops name declTy env elabEnv m = (env1, elabEnv1, m1)"
      by (rule prod_cases3)
    from ok notin Inr p_eq decl_eq have ok2:
      "(case CEO_Define ops loc name finalTm m1 of
          Inl errs \<Rightarrow> Inl errs
        | Inr m3 \<Rightarrow> Inr (env1, elabEnv1, m3)) = Inr (env', elabEnv', m')"
      unfolding elab_const_declare_and_define_def by (simp add: Let_def)
    from ok2 obtain m2 where
      def_ok: "CEO_Define ops loc name finalTm m1 = Inr m2" and
      eqs: "env' = env1" "elabEnv' = elabEnv1" "m' = m2"
      by (cases "CEO_Define ops loc name finalTm m1") auto
    have annot_ok: "elab_const_rhs_annot env elabEnv ghost loc optTy rhs
                      = Inr (finalTm, declTy)"
      using Inr p_eq by simp
    show thesis
      by (rule that[OF notin annot_ok decl_eq def_ok eqs(1) eqs(2) eqs(3)])
  qed
qed

(* The elimination rule for elab_const_decl success on a NON-GHOST constant
   (a ghost constant has its own elimination rule below,
   elab_const_decl_ghost_Inr_elim): one case per branch of
   the elaborator (declaration only; definition of a previously-declared
   constant; declare-and-define with inferred type; declare-and-define with
   annotated type). Each case records the guards that must have passed and
   states the defining equations of the result. The proof dispatches through
   the generic helper elimination rules above and evaluates global_const_ops. *)
lemma elab_const_decl_Inr_elim:
  assumes ok: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
      and ng: "DC_Ghost dc = NotGhost"
  obtains (DeclOnly) ty coreTy where
    "DC_Value dc = None"
    "\<not> term_name_in_scope env (DC_Name dc)"
    "DC_Type dc = Some ty"
    "elab_type env elabEnv (DC_Ghost dc) ty = Inr coreTy"
    "env' = tyenv_add_global (DC_Name dc) coreTy env"
    "elabEnv' = elabEnv"
    "m' = m \<lparr> CM_TyEnv := tyenv_add_global (DC_Name dc) coreTy (CM_TyEnv m) \<rparr>"
  | (DefineDeclared) rhs declTy finalTm v where
    "DC_Value dc = Some rhs"
    "fmlookup (TE_GlobalVars env) (DC_Name dc) = Some declTy"
    "DC_Name dc |\<notin>| fmdom (CM_GlobalVars m)"
    "elab_const_rhs env elabEnv (DC_Ghost dc) (DC_Location dc) declTy rhs
       = Inr finalTm"
    "fold_const (ctxGlobals ++\<^sub>f CM_GlobalVars m) (DC_Location dc) finalTm = Inr v"
    "env' = env"
    "elabEnv' = elabEnv"
    "m' = m \<lparr> CM_GlobalVars := fmupd (DC_Name dc) v (CM_GlobalVars m) \<rparr>"
  | (InferDefine) rhs finalTm declTy v where
    "DC_Value dc = Some rhs"
    "fmlookup (TE_GlobalVars env) (DC_Name dc) = None"
    "DC_Type dc = None"
    "\<not> term_name_in_scope env (DC_Name dc)"
    "elab_const_rhs_infer env elabEnv (DC_Ghost dc) (DC_Location dc) rhs
       = Inr (finalTm, declTy)"
    "fold_const (ctxGlobals ++\<^sub>f CM_GlobalVars m) (DC_Location dc) finalTm = Inr v"
    "env' = tyenv_add_global (DC_Name dc) declTy env"
    "elabEnv' = elabEnv"
    "m' = m \<lparr> CM_TyEnv := tyenv_add_global (DC_Name dc) declTy (CM_TyEnv m),
              CM_GlobalVars := fmupd (DC_Name dc) v (CM_GlobalVars m) \<rparr>"
  | (AnnotDefine) rhs ty declTy finalTm v where
    "DC_Value dc = Some rhs"
    "fmlookup (TE_GlobalVars env) (DC_Name dc) = None"
    "DC_Type dc = Some ty"
    "\<not> term_name_in_scope env (DC_Name dc)"
    "elab_type env elabEnv (DC_Ghost dc) ty = Inr declTy"
    "elab_const_rhs env elabEnv (DC_Ghost dc) (DC_Location dc) declTy rhs
       = Inr finalTm"
    "fold_const (ctxGlobals ++\<^sub>f CM_GlobalVars m) (DC_Location dc) finalTm = Inr v"
    "env' = tyenv_add_global (DC_Name dc) declTy env"
    "elabEnv' = elabEnv"
    "m' = m \<lparr> CM_TyEnv := tyenv_add_global (DC_Name dc) declTy (CM_TyEnv m),
              CM_GlobalVars := fmupd (DC_Name dc) v (CM_GlobalVars m) \<rparr>"
proof (cases "DC_Value dc")
  case None
  from ok have A:
    "elab_const_declare_only (global_const_ops ctxGlobals) (DC_Ghost dc)
       env elabEnv m (DC_Location dc) (DC_Name dc) (DC_Type dc)
     = Inr (env', elabEnv', m')"
    unfolding elab_const_decl_def Let_def by (simp add: None ng)
  from A obtain ty coreTy where
    notin: "\<not> term_name_in_scope env (DC_Name dc)" and
    dty: "DC_Type dc = Some ty" and
    ety: "elab_type env elabEnv (DC_Ghost dc) ty = Inr coreTy" and
    res: "CEO_Declare (global_const_ops ctxGlobals) (DC_Name dc) coreTy env elabEnv m
            = (env', elabEnv', m')"
    by (rule elab_const_declare_only_Inr_elim)
  have env'_eq: "env' = tyenv_add_global (DC_Name dc) coreTy env"
   and ee'_eq: "elabEnv' = elabEnv"
   and m'_eq: "m' = m \<lparr> CM_TyEnv := tyenv_add_global (DC_Name dc) coreTy (CM_TyEnv m) \<rparr>"
    using res by (auto simp: global_const_ops_def)
  show thesis
    by (rule DeclOnly[OF None notin dty ety env'_eq ee'_eq m'_eq])
next
  case (Some rhs)
  \<comment> \<open>The ghostness-agreement guard must have passed\<close>
  have notGC: "DC_Name dc |\<notin>| EE_GhostConstants elabEnv"
    using ok unfolding elab_const_decl_def Let_def
    by (auto simp: Some ng split: if_splits)
  show thesis
  proof (cases "fmlookup (TE_GlobalVars env) (DC_Name dc)")
    case lkSome: (Some declTy)
    from ok have C:
      "elab_const_define_declared (global_const_ops ctxGlobals) (DC_Ghost dc)
         env elabEnv m (DC_Location dc) (DC_Name dc) declTy (DC_Type dc) rhs
       = Inr (env', elabEnv', m')"
      unfolding elab_const_decl_def Let_def
      by (simp add: Some ng lkSome notGC global_const_ops_def)
    from C obtain finalTm m2 where
      ndef: "\<not> CEO_AlreadyDefined (global_const_ops ctxGlobals) (DC_Name dc) m" and
      rhs_ok: "elab_const_rhs env elabEnv (DC_Ghost dc) (DC_Location dc) declTy rhs
                 = Inr finalTm" and
      def_ok: "CEO_Define (global_const_ops ctxGlobals) (DC_Location dc) (DC_Name dc)
                 finalTm m = Inr m2" and
      env'_eq: "env' = env" and ee'_eq: "elabEnv' = elabEnv" and m2_eq: "m' = m2"
      by (rule elab_const_define_declared_Inr_elim)
    have nd: "DC_Name dc |\<notin>| fmdom (CM_GlobalVars m)"
      using ndef by (simp add: global_const_ops_def)
    from def_ok obtain v where
      fold_ok: "fold_const (ctxGlobals ++\<^sub>f CM_GlobalVars m) (DC_Location dc) finalTm
                  = Inr v" and
      m2v: "m2 = m \<lparr> CM_GlobalVars := fmupd (DC_Name dc) v (CM_GlobalVars m) \<rparr>"
      by (cases "fold_const (ctxGlobals ++\<^sub>f CM_GlobalVars m) (DC_Location dc) finalTm")
         (auto simp: global_const_ops_def)
    have m'_eq: "m' = m \<lparr> CM_GlobalVars := fmupd (DC_Name dc) v (CM_GlobalVars m) \<rparr>"
      using m2_eq m2v by simp
    show thesis
      by (rule DefineDeclared[OF Some lkSome nd rhs_ok fold_ok env'_eq ee'_eq m'_eq])
  next
    case lkNone: None
    from ok have D:
      "elab_const_declare_and_define (global_const_ops ctxGlobals) (DC_Ghost dc)
         env elabEnv m (DC_Location dc) (DC_Name dc) (DC_Type dc) rhs
       = Inr (env', elabEnv', m')"
      unfolding elab_const_decl_def Let_def
      by (simp add: Some ng lkNone notGC global_const_ops_def)
    from D obtain finalTm declTy env1 elabEnv1 m1 m2 where
      notin: "\<not> term_name_in_scope env (DC_Name dc)" and
      annot_ok: "elab_const_rhs_annot env elabEnv (DC_Ghost dc) (DC_Location dc)
                   (DC_Type dc) rhs = Inr (finalTm, declTy)" and
      decl_eq: "CEO_Declare (global_const_ops ctxGlobals) (DC_Name dc) declTy
                  env elabEnv m = (env1, elabEnv1, m1)" and
      def_ok: "CEO_Define (global_const_ops ctxGlobals) (DC_Location dc) (DC_Name dc)
                 finalTm m1 = Inr m2" and
      env'_eq1: "env' = env1" and ee'_eq1: "elabEnv' = elabEnv1" and m'_eq1: "m' = m2"
      by (rule elab_const_declare_and_define_Inr_elim)
    have env1_eq: "env1 = tyenv_add_global (DC_Name dc) declTy env"
     and ee1_eq: "elabEnv1 = elabEnv"
     and m1_eq: "m1 = m \<lparr> CM_TyEnv := tyenv_add_global (DC_Name dc) declTy (CM_TyEnv m) \<rparr>"
      using decl_eq by (auto simp: global_const_ops_def)
    from def_ok obtain v where
      fold_ok: "fold_const (ctxGlobals ++\<^sub>f CM_GlobalVars m) (DC_Location dc) finalTm
                  = Inr v" and
      m2v: "m2 = m1 \<lparr> CM_GlobalVars := fmupd (DC_Name dc) v (CM_GlobalVars m1) \<rparr>"
      by (cases "fold_const (ctxGlobals ++\<^sub>f CM_GlobalVars m) (DC_Location dc) finalTm")
         (auto simp: global_const_ops_def m1_eq)
    have env'_eq: "env' = tyenv_add_global (DC_Name dc) declTy env"
      using env'_eq1 env1_eq by simp
    have ee'_eq: "elabEnv' = elabEnv"
      using ee'_eq1 ee1_eq by simp
    have m'_eq: "m' = m \<lparr> CM_TyEnv := tyenv_add_global (DC_Name dc) declTy (CM_TyEnv m),
                          CM_GlobalVars := fmupd (DC_Name dc) v (CM_GlobalVars m) \<rparr>"
      using m'_eq1 m2v m1_eq by simp
    show thesis
    proof (cases "DC_Type dc")
      case tyNone: None
      have infer_ok: "elab_const_rhs_infer env elabEnv (DC_Ghost dc) (DC_Location dc) rhs
                        = Inr (finalTm, declTy)"
        using annot_ok tyNone unfolding elab_const_rhs_annot_def by simp
      show thesis
        by (rule InferDefine[OF Some lkNone tyNone notin infer_ok fold_ok
                                env'_eq ee'_eq m'_eq])
    next
      case tySome: (Some ty)
      obtain declTy0 where
        ety0: "elab_type env elabEnv (DC_Ghost dc) ty = Inr declTy0"
        using annot_ok tySome unfolding elab_const_rhs_annot_def
        by (cases "elab_type env elabEnv (DC_Ghost dc) ty") auto
      obtain finalTm0 where
        rhs0: "elab_const_rhs env elabEnv (DC_Ghost dc) (DC_Location dc) declTy0 rhs
                 = Inr finalTm0"
        using annot_ok tySome ety0 unfolding elab_const_rhs_annot_def
        by (cases "elab_const_rhs env elabEnv (DC_Ghost dc) (DC_Location dc) declTy0 rhs")
           auto
      have both: "declTy0 = declTy \<and> finalTm0 = finalTm"
        using annot_ok tySome ety0 rhs0 unfolding elab_const_rhs_annot_def by simp
      have ety: "elab_type env elabEnv (DC_Ghost dc) ty = Inr declTy"
       and rhs_ok: "elab_const_rhs env elabEnv (DC_Ghost dc) (DC_Location dc) declTy rhs
                      = Inr finalTm"
        using ety0 rhs0 both by auto
      show thesis
        by (rule AnnotDefine[OF Some lkNone tySome notin ety rhs_ok fold_ok
                                env'_eq ee'_eq m'_eq])
    qed
  qed
qed

(* NOTE: elab_const_decl_invariant (the per-branch dispatch) now lives AFTER
   the function section: ghost constants are desugared to nullary ghost
   functions, so their invariant steps reuse the function-side machinery
   (elab_decls_invariant_add_function / elab_decls_invariant_define_function). *)

(* ---- Functions ---- *)

(* -------------------------------------------------------------------------- *)
(* Adding a function declaration to an env                                    *)
(* -------------------------------------------------------------------------- *)

(* Adding a fresh function is a tyenv extension (old entries survive; no
   other field changes). *)
lemma tyenv_extends_add_function:
  assumes fresh: "name |\<notin>| fmdom (TE_Functions env)"
  shows "tyenv_extends env (tyenv_add_function name info env)"
  unfolding tyenv_extends_def tyenv_add_function_def
  using fresh by (auto split: if_splits)

(* Adding a function whose signature satisfies the three per-function clauses
   (argument/return types well-kinded over the declaration's own type
   parameters, parameters distinct, runtime types if non-ghost) preserves
   well-formedness. Only the TE_Functions clauses do real work; everything
   else transfers by congruence. *)
lemma tyenv_well_formed_add_function:
  assumes wf: "tyenv_well_formed env"
      and dist_fi: "distinct (FI_TyArgs info)"
      and wk_args: "\<forall>ty \<in> fst ` set (FI_TmArgs info).
                      is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                              |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
      and wk_ret: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                     (FI_ReturnType info)"
      and rt_p: "FI_Ghost info = NotGhost \<Longrightarrow>
                   (\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
                      is_runtime_type
                        (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                 |\<union>| fset_of_list (FI_TyArgs info),
                               TE_RuntimeTypeVars :=
                                 (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                 |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty)
                   \<and> is_runtime_type
                       (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                |\<union>| fset_of_list (FI_TyArgs info),
                              TE_RuntimeTypeVars :=
                                (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                       (FI_ReturnType info)"
      and ret_cp: "FI_Ghost info = NotGhost \<Longrightarrow> is_complete_type (FI_ReturnType info)"
      and fi_fresh: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes env = {||}"
  shows "tyenv_well_formed (tyenv_add_function name info env)"
proof -
  let ?env' = "tyenv_add_function name info env"
  have wk_cong: "\<And>tvs ty'. is_well_kinded (?env' \<lparr> TE_TypeVars := tvs \<rparr>) ty'
                          = is_well_kinded (env \<lparr> TE_TypeVars := tvs \<rparr>) ty'"
    by (rule is_well_kinded_cong_env) (simp_all add: tyenv_add_function_def)
  have wk_cong0: "\<And>ty'. is_well_kinded ?env' ty' = is_well_kinded env ty'"
    by (rule is_well_kinded_cong_env) (simp_all add: tyenv_add_function_def)
  have rt_cong: "\<And>tvs rtvs ty'.
        is_runtime_type (?env' \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty'
      = is_runtime_type (env \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty'"
    by (rule is_runtime_type_cong_env) (simp_all add: tyenv_add_function_def)
  have rt_cong0: "\<And>ty'. is_runtime_type ?env' ty' = is_runtime_type env ty'"
    by (rule is_runtime_type_cong_env) (simp_all add: tyenv_add_function_def)
  \<comment> \<open>Folded projections: rewriting with these (rather than unfolding the
      definition) keeps the cong rules' left-hand sides intact.\<close>
  have proj: "TE_LocalVars ?env' = TE_LocalVars env"
             "TE_GlobalVars ?env' = TE_GlobalVars env"
             "TE_GhostLocals ?env' = TE_GhostLocals env"
             "TE_TypeVars ?env' = TE_TypeVars env"
             "TE_RuntimeTypeVars ?env' = TE_RuntimeTypeVars env"
             "TE_AbstractTypes ?env' = TE_AbstractTypes env"
             "TE_ReturnType ?env' = TE_ReturnType env"
             "TE_FunctionGhost ?env' = TE_FunctionGhost env"
             "TE_Datatypes ?env' = TE_Datatypes env"
             "TE_DataCtors ?env' = TE_DataCtors env"
             "TE_DataCtorsByType ?env' = TE_DataCtorsByType env"
    by (simp_all add: tyenv_add_function_def)
  have fns: "TE_Functions ?env' = fmupd name info (TE_Functions env)"
    by (simp add: tyenv_add_function_def)
  have vwk: "tyenv_vars_well_kinded env"
   and vrt: "tyenv_vars_runtime env"
   and gvs: "tyenv_ghost_vars_subset env"
   and rwk: "tyenv_return_type_well_kinded env"
   and rrt: "tyenv_return_type_runtime env"
   and rrc: "tyenv_return_type_complete env"
   and cons: "tyenv_ctors_consistent env"
   and pwk: "tyenv_payloads_well_kinded env"
   and pcp: "tyenv_payloads_complete env"
   and ctd: "tyenv_ctor_tyvars_distinct env"
   and cbt: "tyenv_ctors_by_type_consistent env"
   and fwk: "tyenv_fun_types_well_kinded env"
   and ftd: "tyenv_fun_tyvars_distinct env"
   and fgc: "tyenv_fun_ghost_constraint env"
   and frc: "tyenv_fun_return_types_complete env"
   and ctf: "tyenv_ctor_tyvars_fresh env"
   and ftf: "tyenv_fun_tyvars_fresh env"
   and rts: "tyenv_runtime_tyvars_subset env"
   and ats: "tyenv_abstract_types_subset env"
   and dne: "tyenv_datatypes_nonempty env"
    using wf unfolding tyenv_well_formed_def by blast+
  \<comment> \<open>Return types of non-ghost functions stay complete: the new entry's by the
      ret_cp assumption, the old ones by the env's own clause.\<close>
  have frc': "tyenv_fun_return_types_complete ?env'"
    unfolding tyenv_fun_return_types_complete_def
  proof (intro allI impI)
    fix funName info'
    assume "fmlookup (TE_Functions ?env') funName = Some info' \<and> FI_Ghost info' = NotGhost"
    then have lk: "fmlookup (fmupd name info (TE_Functions env)) funName = Some info'"
          and ng: "FI_Ghost info' = NotGhost"
      by (simp_all add: fns)
    show "is_complete_type (FI_ReturnType info')"
    proof (cases "funName = name")
      case True
      then have "info' = info" using lk by simp
      then show ?thesis using ret_cp ng by simp
    next
      case False
      then have "fmlookup (TE_Functions env) funName = Some info'" using lk by simp
      then show ?thesis using frc ng unfolding tyenv_fun_return_types_complete_def by blast
    qed
  qed
  have vwk': "tyenv_vars_well_kinded ?env'"
    using vwk unfolding tyenv_vars_well_kinded_def
    by (simp add: proj wk_cong wk_cong0)
  have vrt': "tyenv_vars_runtime ?env'"
    using vrt unfolding tyenv_vars_runtime_def
    by (simp add: proj rt_cong rt_cong0)
  have gvs': "tyenv_ghost_vars_subset ?env'"
    using gvs unfolding tyenv_ghost_vars_subset_def
    by (simp add: tyenv_add_function_def)
  have rwk': "tyenv_return_type_well_kinded ?env'"
    using rwk unfolding tyenv_return_type_well_kinded_def
    by (simp add: proj wk_cong0)
  have rrt': "tyenv_return_type_runtime ?env'"
    using rrt unfolding tyenv_return_type_runtime_def
    by (simp add: proj rt_cong0)
  have cons': "tyenv_ctors_consistent ?env'"
    using cons unfolding tyenv_ctors_consistent_def
    by (simp add: tyenv_add_function_def)
  have pwk': "tyenv_payloads_well_kinded ?env'"
    using pwk unfolding tyenv_payloads_well_kinded_def
    by (simp add: proj wk_cong)
  have pcp': "tyenv_payloads_complete ?env'"
    using pcp unfolding tyenv_payloads_complete_def
    by (simp add: tyenv_add_function_def)
  have ctd': "tyenv_ctor_tyvars_distinct ?env'"
    using ctd unfolding tyenv_ctor_tyvars_distinct_def
    by (simp add: tyenv_add_function_def)
  have cbt': "tyenv_ctors_by_type_consistent ?env'"
    using cbt unfolding tyenv_ctors_by_type_consistent_def
    by (simp add: tyenv_add_function_def)
  \<comment> \<open>The three function clauses: case split at the new name.\<close>
  have entry_cases: "\<And>funName inf.
      fmlookup (TE_Functions ?env') funName = Some inf \<Longrightarrow>
      inf = info \<or> fmlookup (TE_Functions env) funName = Some inf"
  proof -
    fix funName inf
    assume "fmlookup (TE_Functions ?env') funName = Some inf"
    then have "fmlookup (fmupd name info (TE_Functions env)) funName = Some inf"
      by (simp add: fns)
    then show "inf = info \<or> fmlookup (TE_Functions env) funName = Some inf"
      by (cases "funName = name") auto
  qed
  have fwk': "tyenv_fun_types_well_kinded ?env'"
    unfolding tyenv_fun_types_well_kinded_def
  proof (intro allI impI)
    fix funName inf
    assume "fmlookup (TE_Functions ?env') funName = Some inf"
    then have "inf = info \<or> fmlookup (TE_Functions env) funName = Some inf"
      by (rule entry_cases)
    then show "(\<forall>ty \<in> fst ` set (FI_TmArgs inf).
                  is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                            |\<union>| fset_of_list (FI_TyArgs inf) \<rparr>) ty)
               \<and> is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                           |\<union>| fset_of_list (FI_TyArgs inf) \<rparr>)
                   (FI_ReturnType inf)"
    proof (elim disjE)
      assume inf_eq: "inf = info"
      show ?thesis
        using wk_args wk_ret unfolding inf_eq by (simp add: proj wk_cong)
    next
      assume "fmlookup (TE_Functions env) funName = Some inf"
      then have "(\<forall>ty \<in> fst ` set (FI_TmArgs inf).
                    is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list (FI_TyArgs inf) \<rparr>) ty)
                 \<and> is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                           |\<union>| fset_of_list (FI_TyArgs inf) \<rparr>)
                     (FI_ReturnType inf)"
        using fwk unfolding tyenv_fun_types_well_kinded_def by blast
      then show ?thesis by (simp add: proj wk_cong)
    qed
  qed
  have ftd': "tyenv_fun_tyvars_distinct ?env'"
    unfolding tyenv_fun_tyvars_distinct_def
  proof (intro allI impI)
    fix funName inf
    assume "fmlookup (TE_Functions ?env') funName = Some inf"
    then have "inf = info \<or> fmlookup (TE_Functions env) funName = Some inf"
      by (rule entry_cases)
    then show "distinct (FI_TyArgs inf)"
      using dist_fi ftd unfolding tyenv_fun_tyvars_distinct_def by blast
  qed
  have fgc': "tyenv_fun_ghost_constraint ?env'"
    unfolding tyenv_fun_ghost_constraint_def Let_def
  proof (intro allI impI)
    fix funName inf
    assume h: "fmlookup (TE_Functions ?env') funName = Some inf
               \<and> FI_Ghost inf = NotGhost"
    then have ng: "FI_Ghost inf = NotGhost" by blast
    from h have "inf = info \<or> fmlookup (TE_Functions env) funName = Some inf"
      using entry_cases by blast
    then show "(\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs inf) \<longrightarrow>
                  is_runtime_type
                    (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                               |\<union>| fset_of_list (FI_TyArgs inf),
                             TE_RuntimeTypeVars :=
                               (TE_AbstractTypes ?env' |\<inter>| TE_RuntimeTypeVars ?env')
                               |\<union>| fset_of_list (FI_TyArgs inf) \<rparr>) ty)
               \<and> is_runtime_type
                   (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                              |\<union>| fset_of_list (FI_TyArgs inf),
                            TE_RuntimeTypeVars :=
                              (TE_AbstractTypes ?env' |\<inter>| TE_RuntimeTypeVars ?env')
                              |\<union>| fset_of_list (FI_TyArgs inf) \<rparr>)
                   (FI_ReturnType inf)"
    proof (elim disjE)
      assume inf_eq: "inf = info"
      have ng': "FI_Ghost info = NotGhost"
        using ng unfolding inf_eq .
      show ?thesis
        using conjunct1[OF rt_p[OF ng']] conjunct2[OF rt_p[OF ng']]
        unfolding inf_eq by (simp add: proj rt_cong)
    next
      assume "fmlookup (TE_Functions env) funName = Some inf"
      then have "(\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs inf) \<longrightarrow>
                    is_runtime_type
                      (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                               |\<union>| fset_of_list (FI_TyArgs inf),
                             TE_RuntimeTypeVars :=
                               (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                               |\<union>| fset_of_list (FI_TyArgs inf) \<rparr>) ty)
                 \<and> is_runtime_type
                     (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                              |\<union>| fset_of_list (FI_TyArgs inf),
                            TE_RuntimeTypeVars :=
                              (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                              |\<union>| fset_of_list (FI_TyArgs inf) \<rparr>)
                     (FI_ReturnType inf)"
        using fgc ng unfolding tyenv_fun_ghost_constraint_def Let_def by blast
      then show ?thesis by (simp add: proj rt_cong)
    qed
  qed
  \<comment> \<open>Binder freshness: the new entry's type parameters avoid the abstract
      types by assumption, the old ones by the env's own clause.\<close>
  have ftf': "tyenv_fun_tyvars_fresh ?env'"
    unfolding tyenv_fun_tyvars_fresh_def
  proof (intro allI impI)
    fix funName inf
    assume "fmlookup (TE_Functions ?env') funName = Some inf"
    then have "inf = info \<or> fmlookup (TE_Functions env) funName = Some inf"
      by (rule entry_cases)
    then show "fset_of_list (FI_TyArgs inf) |\<inter>| TE_AbstractTypes ?env' = {||}"
      using fi_fresh ftf unfolding tyenv_fun_tyvars_fresh_def proj(6) by blast
  qed
  have ctf': "tyenv_ctor_tyvars_fresh ?env'"
    using ctf unfolding tyenv_ctor_tyvars_fresh_def by (simp add: proj)
  have rts': "tyenv_runtime_tyvars_subset ?env'"
    using rts unfolding tyenv_runtime_tyvars_subset_def
    by (simp add: tyenv_add_function_def)
  have ats': "tyenv_abstract_types_subset ?env'"
    using ats unfolding tyenv_abstract_types_subset_def
    by (simp add: tyenv_add_function_def)
  have dne': "tyenv_datatypes_nonempty ?env'"
    using dne unfolding tyenv_datatypes_nonempty_def
    by (simp add: tyenv_add_function_def)
  have rrc': "tyenv_return_type_complete ?env'"
    using rrc unfolding tyenv_return_type_complete_def by (simp add: proj)
  have fca': "tyenv_first_ctor_acyclic ?env'"
    using tyenv_well_formed_first_ctor_acyclic[OF wf] by (simp add: tyenv_add_function_def)
  show ?thesis
    unfolding tyenv_well_formed_def
    using vwk' vrt' gvs' rwk' rrt' cons' pwk' pcp' ctd' cbt' fwk' ftd' fgc' ctf'
          ftf' rts' ats' dne' rrc' frc' fca'
    by blast
qed

(* A FunInfo whose types are well-kinded over type variables that avoid a
   substitution's domain (and whose contract terms mention only such type
   variables) is untouched by that substitution. *)
lemma funinfo_subst_id:
  assumes disj: "(TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs info))
                   |\<inter>| fmdom s = {||}"
      and wk_args: "\<forall>ty \<in> fst ` set (FI_TmArgs info).
                      is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                              |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
      and wk_ret: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                           |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                     (FI_ReturnType info)"
      and ctr_tv: "\<forall>tm \<in> set (FI_Requires info) \<union> set (FI_Ensures info).
                     core_term_free_tyvars tm
                       \<subseteq> fset (TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs info))"
  shows "apply_subst_to_funinfo s info = info"
proof -
  let ?wkEnv = "env \<lparr> TE_TypeVars := TE_AbstractTypes env
                        |\<union>| fset_of_list (FI_TyArgs info) \<rparr>"
  have tv_disj: "TE_TypeVars ?wkEnv |\<inter>| fmdom s = {||}"
    using disj by simp
  have args_eq: "map (\<lambda>(ty, vr). (apply_subst s ty, vr)) (FI_TmArgs info)
               = FI_TmArgs info"
  proof (rule map_idI)
    fix x assume x_in: "x \<in> set (FI_TmArgs info)"
    obtain ty vr where x_eq: "x = (ty, vr)" by (cases x) auto
    have "ty \<in> fst ` set (FI_TmArgs info)" using x_in x_eq by force
    then have "is_well_kinded ?wkEnv ty" using wk_args by blast
    then have "apply_subst s ty = ty"
      using apply_subst_id_on_env_type[OF tv_disj] by blast
    then show "(\<lambda>(ty, vr). (apply_subst s ty, vr)) x = x" by (simp add: x_eq)
  qed
  have ret_eq: "apply_subst s (FI_ReturnType info) = FI_ReturnType info"
    using apply_subst_id_on_env_type[OF tv_disj wk_ret] .
  have tv_disj': "fset (TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs info))
                    \<inter> fset (fmdom s) = {}"
    using disj by (metis bot_fset.rep_eq inf_fset.rep_eq)
  have tm_eq: "apply_subst_to_term s tm = tm"
    if mem: "tm \<in> set (FI_Requires info) \<union> set (FI_Ensures info)" for tm
  proof (rule apply_subst_to_term_disjoint_id)
    have "core_term_free_tyvars tm
            \<subseteq> fset (TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs info))"
      using ctr_tv mem by blast
    then show "core_term_free_tyvars tm \<inter> fset (fmdom s) = {}"
      using tv_disj' by blast
  qed
  have req_eq: "map (apply_subst_to_term s) (FI_Requires info) = FI_Requires info"
    by (rule map_idI) (simp add: tm_eq)
  have ens_eq: "map (apply_subst_to_term s) (FI_Ensures info) = FI_Ensures info"
    by (rule map_idI) (simp add: tm_eq)
  show ?thesis
    unfolding apply_subst_to_funinfo_def by (simp add: args_eq ret_eq req_eq ens_eq)
qed

(* tyenv_add_function commutes with module_context_env, provided the new
   FunInfo is untouched by the module's substitution. *)
lemma module_context_env_add_function:
  assumes subst_id: "apply_subst_to_funinfo (CM_TypeSubst m) info = info"
  shows "tyenv_add_function name info (module_context_env env0 m)
       = module_context_env env0
           (m \<lparr> CM_TyEnv := tyenv_add_function name info (CM_TyEnv m) \<rparr>)"
  unfolding module_context_env_def apply_subst_to_tyenv_def tyenv_add_function_def
  by (simp add: fmmap_fmupd subst_id)

(* Adding a function grows scope_bound_tyvars by at most its type
   parameters. *)
lemma scope_bound_tyvars_add_function:
  "scope_bound_tyvars (tyenv_add_function name info env) elabEnv
     |\<subseteq>| fset_of_list (FI_TyArgs info) |\<union>| scope_bound_tyvars env elabEnv"
proof
  fix x
  assume "x |\<in>| scope_bound_tyvars (tyenv_add_function name info env) elabEnv"
  then consider
      (fn) "x |\<in>| ffUnion ((\<lambda>info. fset_of_list (FI_TyArgs info))
                             |`| fmran (fmupd name info (TE_Functions env)))"
    | (dc) "x |\<in>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars)
                             |`| fmran (TE_DataCtors env))"
    | (td) "x |\<in>| ffUnion ((\<lambda>(tyVars, _). fset_of_list tyVars)
                             |`| fmran (EE_Typedefs elabEnv))"
    unfolding scope_bound_tyvars_def tyenv_add_function_def by auto
  then show "x |\<in>| fset_of_list (FI_TyArgs info) |\<union>| scope_bound_tyvars env elabEnv"
  proof cases
    case fn
    from ffUnion_fmran_fmupd_member[OF fn]
    show ?thesis unfolding scope_bound_tyvars_def by auto
  next
    case dc
    then show ?thesis unfolding scope_bound_tyvars_def by auto
  next
    case td
    then show ?thesis unfolding scope_bound_tyvars_def by auto
  qed
qed

(* The invariant only reads three ElabEnv fields (the typedef table, the
   nullary data-constructor set and the void flag); changing any other field - the
   void-functions set, in particular - preserves it. *)
lemma elab_decls_invariant_ee_cong:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and td_eq: "EE_Typedefs elabEnv' = EE_Typedefs elabEnv"
      and vd_ctor_eq: "EE_NullaryDataCtors elabEnv' = EE_NullaryDataCtors elabEnv"
      and vd_eq: "EE_CurrentFunctionVoid elabEnv' = EE_CurrentFunctionVoid elabEnv"
      and gc_eq: "EE_GhostConstants elabEnv' = EE_GhostConstants elabEnv"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv' m"
proof -
  have sbt_eq: "scope_bound_tyvars env elabEnv' = scope_bound_tyvars env elabEnv"
    unfolding scope_bound_tyvars_def by (simp add: td_eq)
  have ee_eq: "elabenv_well_formed env elabEnv' = elabenv_well_formed env elabEnv"
    unfolding elabenv_well_formed_def nullary_data_ctors_consistent_def
              ghost_constants_consistent_def
    by (simp add: td_eq vd_ctor_eq vd_eq gc_eq)
  show ?thesis
    using inv unfolding elab_decls_invariant_def
    using ee_eq sbt_eq td_eq by auto
qed


(* -------------------------------------------------------------------------- *)
(* Correctness of signature elaboration                                       *)
(* -------------------------------------------------------------------------- *)

(* elab_param_types elaborates each type in its own mode. *)
lemma elab_param_types_Inr:
  assumes "elab_param_types env elabEnv ps = Inr tys"
  shows "list_all2 (\<lambda>p ty'. elab_type env elabEnv (fst p) (snd p) = Inr ty') ps tys"
  using assms
proof (induction ps arbitrary: tys)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  obtain mode ty where p: "p = (mode, ty)" by (cases p)
  from Cons.prems obtain ty' tys' where
    hd: "elab_type env elabEnv mode ty = Inr ty'" and
    tl: "elab_param_types env elabEnv ps = Inr tys'" and
    tys: "tys = ty' # tys'"
    unfolding p by (auto split: sum.splits)
  show ?case using hd Cons.IH[OF tl] by (simp add: p tys)
qed

(* A successfully elaborated signature has the declaration's type parameters
   and flags, one argument entry per declared parameter, and argument/return
   types well-kinded over the env extended with the type parameters. For a
   non-ghost function, the return type and the types of the parameters that
   are not ghost are runtime types. A void declaration's return type is unit.
   If the declaration marks no parameter as ghost, the signature has no ghost
   parameter. *)
lemma elab_fun_signature_correct:
  assumes wf: "tyenv_well_formed env"
      and td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
      and sig: "elab_fun_signature env elabEnv df = Inr info"
  shows "FI_TyArgs info = DF_TyArgs df"
    and "FI_Ghost info = DF_Ghost df"
    and "FI_Impure info = DF_Impure df"
    and "length (FI_TmArgs info) = length (DF_TmArgs df)"
    and "\<forall>ty \<in> fst ` set (FI_TmArgs info).
           is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env
                                   |\<union>| fset_of_list (DF_TyArgs df) \<rparr>) ty"
    and "is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env
                                 |\<union>| fset_of_list (DF_TyArgs df) \<rparr>)
           (FI_ReturnType info)"
    and "DF_Ghost df = NotGhost \<Longrightarrow>
           (\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
              is_runtime_type
                (env \<lparr> TE_TypeVars := TE_TypeVars env
                         |\<union>| fset_of_list (DF_TyArgs df),
                       TE_RuntimeTypeVars := TE_RuntimeTypeVars env
                         |\<union>| fset_of_list (DF_TyArgs df) \<rparr>) ty)
           \<and> is_runtime_type
               (env \<lparr> TE_TypeVars := TE_TypeVars env
                        |\<union>| fset_of_list (DF_TyArgs df),
                      TE_RuntimeTypeVars := TE_RuntimeTypeVars env
                        |\<union>| fset_of_list (DF_TyArgs df) \<rparr>)
               (FI_ReturnType info)"
    and "DF_ReturnType df = None \<Longrightarrow> FI_ReturnType info = CoreTy_Record []"
    and "DF_Ghost df = NotGhost \<Longrightarrow> is_complete_type (FI_ReturnType info)"
    and "FI_Requires info = []"
    and "FI_Ensures info = []"
proof -
  let ?tyvars = "DF_TyArgs df"
  let ?ghost = "DF_Ghost df"
  let ?sigEnv = "env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list ?tyvars,
                       TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>|
                         (if ?ghost = NotGhost then fset_of_list ?tyvars
                          else {||}) \<rparr>"
  let ?sigEE = "elabEnv \<lparr> EE_Typedefs :=
                   tyvar_typedef_entries ?tyvars (EE_Typedefs elabEnv) \<rparr>"
  let ?wkEnv = "env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list ?tyvars \<rparr>"
  \<comment> \<open>The parameter types with their modes, and the parameter flags.\<close>
  let ?modes = "map (\<lambda>(_, _, ty, gh). (param_mode ?ghost gh, ty)) (DF_TmArgs df)"
  let ?flags = "map (\<lambda>(_, vor, _, gh). (vor, gh)) (DF_TmArgs df)"
  \<comment> \<open>Peel the two scrutinees one at a time.\<close>
  from sig obtain argTys where
    args: "elab_param_types ?sigEnv ?sigEE ?modes = Inr argTys"
    unfolding elab_fun_signature_def Let_def
    by (cases "elab_param_types ?sigEnv ?sigEE ?modes") auto
  from sig args obtain retTy where
    ret: "(case DF_ReturnType df of
             None \<Rightarrow> Inr (CoreTy_Record [])
           | Some rty \<Rightarrow> elab_type ?sigEnv ?sigEE ?ghost rty) = Inr retTy" and
    ret_cp: "?ghost = NotGhost \<longrightarrow> is_complete_type retTy" and
    info_eq: "info = \<lparr> FI_TyArgs = ?tyvars,
                       FI_TmArgs = zip argTys ?flags,
                       FI_ReturnType = retTy,
                       FI_Ghost = ?ghost,
                       FI_Impure = DF_Impure df,
                       FI_Requires = [],
                       FI_Ensures = [] \<rparr>"
    unfolding elab_fun_signature_def Let_def
    by (cases "case DF_ReturnType df of
                 None \<Rightarrow> Inr (CoreTy_Record [])
               | Some rty \<Rightarrow> elab_type ?sigEnv ?sigEE ?ghost rty")
       (auto split: if_splits)
  \<comment> \<open>Each parameter type was elaborated in the mode of its parameter.\<close>
  note la = elab_param_types_Inr[OF args]
  \<comment> \<open>Structural conclusions.\<close>
  show tyargs: "FI_TyArgs info = DF_TyArgs df" by (simp add: info_eq)
  show "FI_Ghost info = DF_Ghost df" by (simp add: info_eq)
  show "FI_Impure info = DF_Impure df" by (simp add: info_eq)
  show "FI_Requires info = []" by (simp add: info_eq)
  show "FI_Ensures info = []" by (simp add: info_eq)
  have len_args: "length argTys = length (DF_TmArgs df)"
    using list_all2_lengthD[OF la] by simp
  show "length (FI_TmArgs info) = length (DF_TmArgs df)"
    using len_args by (simp add: info_eq)
  have tm_args: "FI_TmArgs info = zip argTys ?flags" by (simp add: info_eq)
  have fst_tm: "fst ` set (FI_TmArgs info) = set argTys"
  proof -
    have "map fst (zip argTys ?flags) = argTys"
      by (rule map_fst_zip) (simp add: len_args)
    then have "set (map fst (FI_TmArgs info)) = set argTys"
      unfolding tm_args by (rule arg_cong)
    then show ?thesis by simp
  qed
  \<comment> \<open>Entry conditions for the type elaborator at the signature env.\<close>
  have rt_sub: "(if ?ghost = NotGhost then fset_of_list ?tyvars else {||})
                  |\<subseteq>| fset_of_list ?tyvars"
    by simp
  have wf_sig: "tyenv_well_formed ?sigEnv"
    using tyenv_well_formed_extend_tyvars[OF wf rt_sub] .
  have td_grow: "typedefs_well_formed ?sigEnv (EE_Typedefs elabEnv)"
    by (rule typedefs_well_formed_mono[OF td]) auto
  have td_sig: "typedefs_well_formed ?sigEnv (EE_Typedefs ?sigEE)"
    using typedefs_well_formed_tyvar_entries[OF td_grow, of ?tyvars] by auto
  \<comment> \<open>Well-kindedness of the argument and return types; the runtime-tyvar
      override is invisible to is_well_kinded.\<close>
  have wk_drop: "\<And>ty. is_well_kinded ?sigEnv ty = is_well_kinded ?wkEnv ty"
    by (rule is_well_kinded_cong_env) simp_all
  have args_wk: "list_all (is_well_kinded ?sigEnv) argTys"
    unfolding list_all_length
  proof (intro allI impI)
    fix i assume i: "i < length argTys"
    from list_all2_nthD2[OF la i]
    have "elab_type ?sigEnv ?sigEE (fst (?modes ! i)) (snd (?modes ! i)) = Inr (argTys ! i)" .
    then show "is_well_kinded ?sigEnv (argTys ! i)"
      by (rule elab_type_is_well_kinded(1)[OF td_sig wf_sig])
  qed
  show "\<forall>ty \<in> fst ` set (FI_TmArgs info). is_well_kinded ?wkEnv ty"
    using args_wk unfolding fst_tm list_all_iff wk_drop by blast
  have ret_wk: "is_well_kinded ?sigEnv retTy"
  proof (cases "DF_ReturnType df")
    case None
    then have "retTy = CoreTy_Record []" using ret by simp
    then show ?thesis by simp
  next
    case (Some rty)
    then have "elab_type ?sigEnv ?sigEE ?ghost rty = Inr retTy" using ret by simp
    then show ?thesis using elab_type_is_well_kinded(1)[OF td_sig wf_sig] by blast
  qed
  show "is_well_kinded ?wkEnv (FI_ReturnType info)"
    using ret_wk unfolding wk_drop by (simp add: info_eq)
  \<comment> \<open>Runtime types, in the non-ghost case (where the signature env's
      runtime-tyvar conditional resolves).\<close>
  show "(\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
           is_runtime_type
             (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list ?tyvars,
                    TE_RuntimeTypeVars := TE_RuntimeTypeVars env
                      |\<union>| fset_of_list ?tyvars \<rparr>) ty)
        \<and> is_runtime_type
            (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list ?tyvars,
                   TE_RuntimeTypeVars := TE_RuntimeTypeVars env
                     |\<union>| fset_of_list ?tyvars \<rparr>)
            (FI_ReturnType info)"
    if ng: "DF_Ghost df = NotGhost"
  proof -
    have env_res: "?sigEnv = env \<lparr> TE_TypeVars := TE_TypeVars env
                                     |\<union>| fset_of_list ?tyvars,
                                   TE_RuntimeTypeVars := TE_RuntimeTypeVars env
                                     |\<union>| fset_of_list ?tyvars \<rparr>"
      by (simp add: ng)
    \<comment> \<open>A parameter that is not ghost had its type elaborated in the mode of
        the function, which is NotGhost.\<close>
    have args_rt: "\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
                     is_runtime_type ?sigEnv ty"
    proof (intro allI impI)
      fix ty vor
      assume mem: "(ty, vor, NotGhost) \<in> set (FI_TmArgs info)"
      from mem obtain i where i: "i < length argTys"
        and ti: "argTys ! i = ty"
        and fi: "?flags ! i = (vor, NotGhost)"
        unfolding tm_args by (auto simp: in_set_zip)
      from i len_args have i2: "i < length (DF_TmArgs df)" by simp
      obtain name vr bty gh where p_eq: "DF_TmArgs df ! i = (name, vr, bty, gh)"
        by (cases "DF_TmArgs df ! i")
      from fi i2 p_eq have gh_eq: "gh = NotGhost" by simp
      have mode_i: "?modes ! i = (NotGhost, bty)"
        using i2 p_eq gh_eq ng by simp
      from list_all2_nthD2[OF la i]
      have "elab_type ?sigEnv ?sigEE (fst (?modes ! i)) (snd (?modes ! i)) = Inr (argTys ! i)" .
      then have "elab_type ?sigEnv ?sigEE NotGhost bty = Inr ty"
        unfolding mode_i ti by simp
      then show "is_runtime_type ?sigEnv ty"
        by (rule elab_type_notghost_is_runtime(1)[OF td_sig wf_sig])
    qed
    have ret_rt: "is_runtime_type ?sigEnv (FI_ReturnType info)"
    proof (cases "DF_ReturnType df")
      case None
      then have "retTy = CoreTy_Record []" using ret by simp
      then show ?thesis by (simp add: info_eq)
    next
      case (Some rty)
      then have "elab_type ?sigEnv ?sigEE ?ghost rty = Inr retTy" using ret by simp
      then have "is_runtime_type ?sigEnv retTy"
        using elab_type_notghost_is_runtime(1)[OF td_sig wf_sig] ng by simp
      then show ?thesis by (simp add: info_eq)
    qed
    show ?thesis
      unfolding env_res[symmetric] by (rule conjI[OF args_rt ret_rt])
  qed
  \<comment> \<open>Void return.\<close>
  show "FI_ReturnType info = CoreTy_Record []" if "DF_ReturnType df = None"
  proof -
    have "retTy = CoreTy_Record []" using ret that by simp
    then show ?thesis by (simp add: info_eq)
  qed
  \<comment> \<open>Complete return type (checked by the elaborator for non-ghost functions).\<close>
  show "is_complete_type (FI_ReturnType info)" if "DF_Ghost df = NotGhost"
    using ret_cp that by (simp add: info_eq)
qed


(* -------------------------------------------------------------------------- *)
(* The invariant step for declaring a function                                *)
(* -------------------------------------------------------------------------- *)

(* Declaring a fresh function (in both the state env and the module's
   CM_TyEnv) preserves the invariant, given the signature facts in the
   well-formedness clauses' own (TE_AbstractTypes-based) form and the
   binder-capture check's disjointness. The ElabEnv is unchanged here; the
   elaborator's void-functions update is invisible to the invariant
   (elab_decls_invariant_ee_cong). *)
lemma elab_decls_invariant_add_function:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and notin: "\<not> term_name_in_scope env name"
      and fi_cap: "subst_names (CM_TypeSubst m)
                     |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
      and fi_abs: "fset_of_list (FI_TyArgs info) |\<inter>| TE_TypeVars env = {||}"
      and fi_fresh: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
      and dist_fi: "distinct (FI_TyArgs info)"
      and wk_args: "\<forall>ty \<in> fst ` set (FI_TmArgs info).
                      is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                              |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
      and wk_ret: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                           |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                     (FI_ReturnType info)"
      and rt_p: "FI_Ghost info = NotGhost \<Longrightarrow>
                   (\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
                      is_runtime_type
                        (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                 |\<union>| fset_of_list (FI_TyArgs info),
                               TE_RuntimeTypeVars :=
                                 (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                 |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty)
                   \<and> is_runtime_type
                       (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                |\<union>| fset_of_list (FI_TyArgs info),
                              TE_RuntimeTypeVars :=
                                (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                       (FI_ReturnType info)"
      and ret_cp: "FI_Ghost info = NotGhost \<Longrightarrow> is_complete_type (FI_ReturnType info)"
      and ctr_tv: "\<forall>tm \<in> set (FI_Requires info) \<union> set (FI_Ensures info).
                     core_term_free_tyvars tm
                       \<subseteq> fset (TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs info))"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals
           (tyenv_add_function name info env) elabEnv
           (m \<lparr> CM_TyEnv := tyenv_add_function name info (CM_TyEnv m) \<rparr>)"
proof -
  let ?env' = "tyenv_add_function name info env"
  let ?m' = "m \<lparr> CM_TyEnv := tyenv_add_function name info (CM_TyEnv m) \<rparr>"
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and own_disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and swk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and tsc: "typesubst_complete (CM_TypeSubst m)"
   and dom_own: "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract"
   and dom_td: "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)"
   and cap_env: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and mv_fn: "\<forall>fname inf. fmlookup (TE_Functions env) fname = Some inf \<longrightarrow>
                 list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)"
   and cgwt: "module_globals_well_typed env ctxGlobals"
   and gwt: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
   and fwt: "module_functions_well_typed env (CM_Functions (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  \<comment> \<open>The new type parameters avoid the substitution's whole name set, so in
      particular its domain.\<close>
  have dom_sub: "fmdom (CM_TypeSubst m) |\<subseteq>| subst_names (CM_TypeSubst m)"
    unfolding subst_names_def by simp
  have fi_cap': "fset_of_list (FI_TyArgs info)
                   |\<inter>| subst_names (CM_TypeSubst m) = {||}"
    using fi_cap by (simp add: inf_commute)
  have fi_dom: "fset_of_list (FI_TyArgs info) |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using empty_inter_subset[OF fi_cap' dom_sub] .
  have wk_disj: "(TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs info))
                   |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    by (simp add: abs_tv inf_sup_distrib2 tv_disj fi_dom)
  have subst_id: "apply_subst_to_funinfo (CM_TypeSubst m) info = info"
    using funinfo_subst_id[OF wk_disj wk_args wk_ret ctr_tv] .
  have fresh_fn: "name |\<notin>| fmdom (TE_Functions env)"
    using notin unfolding term_name_in_scope_def by blast
  have ext: "tyenv_extends env ?env'"
    using tyenv_extends_add_function[OF fresh_fn] .
  have cons: "tyenv_ctors_consistent env"
    using wf unfolding tyenv_well_formed_def by blast
  \<comment> \<open>The individual conjuncts.\<close>
  have env_eq': "?env' = module_context_env env0 ?m'"
    using module_context_env_add_function[OF subst_id, of name env0] env_eq by simp
  have minv': "core_module_invariant ?m'"
  proof -
    have cap_m: "capture_avoiding m"
      using minv unfolding core_module_invariant_def by blast
    have cap': "capture_avoiding ?m'"
      unfolding capture_avoiding_def
    proof (intro conjI allI impI)
      fix funName inf
      assume "fmlookup (TE_Functions (CM_TyEnv ?m')) funName = Some inf"
      then have "fmlookup (fmupd name info (TE_Functions (CM_TyEnv m))) funName
                   = Some inf"
        by (simp add: tyenv_add_function_def)
      then have "inf = info \<or> fmlookup (TE_Functions (CM_TyEnv m)) funName = Some inf"
        by (cases "funName = name") auto
      then show "subst_names (CM_TypeSubst ?m')
                   |\<inter>| fset_of_list (FI_TyArgs inf) = {||}"
        using fi_cap cap_m unfolding capture_avoiding_def by auto
    next
      fix ctorName dtName tyVars payload
      assume "fmlookup (TE_DataCtors (CM_TyEnv ?m')) ctorName
                = Some (dtName, tyVars, payload)"
      then have "fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName
                   = Some (dtName, tyVars, payload)"
        by (simp add: tyenv_add_function_def)
      then show "subst_names (CM_TypeSubst ?m') |\<inter>| fset_of_list tyVars = {||}"
        using cap_m unfolding capture_avoiding_def by fastforce
    qed
    \<comment> \<open>The new type parameters avoid the module's own abstract types, which
        are among the state env's type variables and the substitution domain.\<close>
    have fresh_m: "module_tyvars_fresh m"
     and scope_m: "tyenv_module_scope (CM_TyEnv m)"
      using minv unfolding core_module_invariant_def by blast+
    have fi_m: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
    proof -
      have abs_m: "TE_AbstractTypes (CM_TyEnv m) = TE_TypeVars (CM_TyEnv m)"
        using scope_m unfolding tyenv_module_scope_def by blast
      have tv_m: "TE_TypeVars (CM_TyEnv m) |\<subseteq>| TE_TypeVars env |\<union>| fmdom (CM_TypeSubst m)"
        unfolding env_eq module_context_env_tyvar_fields(1) by auto
      have "fset_of_list (FI_TyArgs info)
              |\<inter>| (TE_TypeVars env |\<union>| fmdom (CM_TypeSubst m)) = {||}"
        using fi_abs fi_dom by (simp add: finter_funion_distrib)
      then show ?thesis unfolding abs_m by (rule empty_inter_subset[OF _ tv_m])
    qed
    have fresh': "module_tyvars_fresh ?m'"
      unfolding module_tyvars_fresh_def
    proof (intro conjI)
      show "tyenv_ctor_tyvars_fresh (CM_TyEnv ?m')"
        using fresh_m unfolding module_tyvars_fresh_def tyenv_ctor_tyvars_fresh_def
        by (simp add: tyenv_add_function_def)
      show "tyenv_fun_tyvars_fresh (CM_TyEnv ?m')"
        unfolding tyenv_fun_tyvars_fresh_def
      proof (intro allI impI)
        fix funName inf
        assume "fmlookup (TE_Functions (CM_TyEnv ?m')) funName = Some inf"
        then have "fmlookup (fmupd name info (TE_Functions (CM_TyEnv m))) funName = Some inf"
          by (simp add: tyenv_add_function_def)
        then have "inf = info \<or> fmlookup (TE_Functions (CM_TyEnv m)) funName = Some inf"
          by (cases "funName = name") auto
        then show "fset_of_list (FI_TyArgs inf) |\<inter>| TE_AbstractTypes (CM_TyEnv ?m') = {||}"
        proof
          assume "inf = info"
          then show ?thesis using fi_m by (simp add: tyenv_add_function_def)
        next
          assume "fmlookup (TE_Functions (CM_TyEnv m)) funName = Some inf"
          then have "fset_of_list (FI_TyArgs inf) |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
            using fresh_m unfolding module_tyvars_fresh_def tyenv_fun_tyvars_fresh_def
            by blast
          then show ?thesis by (simp add: tyenv_add_function_def)
        qed
      qed
    qed
    show ?thesis
      using minv cap' fresh'
      unfolding core_module_invariant_def tyenv_module_scope_def
      by (simp add: tyenv_add_function_def)
  qed
  have own_disj': "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}"
    using own_disj by (simp add: tyenv_add_function_def)
  have fi_abs': "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes env = {||}"
    unfolding abs_tv by (rule fi_abs)
  have wf': "tyenv_well_formed ?env'"
    using tyenv_well_formed_add_function[OF wf dist_fi wk_args wk_ret rt_p ret_cp fi_abs'] .
  \<comment> \<open>The new entry is fresh, so it cannot be a ghost constant, and
      elabenv_well_formed survives the TE_Functions update.\<close>
  have eewf': "elabenv_well_formed ?env' elabEnv"
    using elabenv_well_formed_add_fresh_function[OF eewf fresh_fn]
    by (simp add: tyenv_add_function_def)
  have swk_env': "typesubst_well_kinded ?env' (CM_TypeSubst m)"
    by (rule typesubst_well_kinded_mono[OF swk])
       (simp_all add: tyenv_add_function_def)
  have sbt_bound: "scope_bound_tyvars ?env' elabEnv
                     |\<subseteq>| fset_of_list (FI_TyArgs info)
                          |\<union>| scope_bound_tyvars env elabEnv"
    by (rule scope_bound_tyvars_add_function)
  have cap_new: "subst_names (CM_TypeSubst m)
                   |\<inter>| (fset_of_list (FI_TyArgs info)
                        |\<union>| scope_bound_tyvars env elabEnv) = {||}"
    using fi_cap cap_env by (simp add: inf_sup_distrib1)
  have cap': "subst_names (CM_TypeSubst m)
                |\<inter>| scope_bound_tyvars ?env' elabEnv = {||}"
    using empty_inter_subset[OF cap_new sbt_bound] .
  have mv_tv': "\<forall>n. n |\<in>| TE_TypeVars ?env' \<longrightarrow> tyvar_fresh_ok n 0"
    using mv_tv by (simp add: tyenv_add_function_def)
  have mv_fn': "\<forall>fname inf. fmlookup (TE_Functions ?env') fname = Some inf \<longrightarrow>
                  list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)"
  proof (intro allI impI)
    fix fname inf
    assume "fmlookup (TE_Functions ?env') fname = Some inf"
    then have "fmlookup (fmupd name info (TE_Functions env)) fname = Some inf"
      by (simp add: tyenv_add_function_def)
    then have "inf = info \<or> fmlookup (TE_Functions env) fname = Some inf"
      by (cases "fname = name") auto
    then show "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)"
      using fi_fresh mv_fn by blast
  qed
  have glb_same: "CM_GlobalVars (normalize_module ?m')
                = CM_GlobalVars (normalize_module m)"
    by (simp add: normalize_module_def)
  have fns_same: "CM_Functions (normalize_module ?m')
                = CM_Functions (normalize_module m)"
    by (simp add: normalize_module_def)
  have cgwt': "module_globals_well_typed ?env' ctxGlobals"
    by (rule module_globals_well_typed_tyenv_extends[OF cgwt ext cons])
  have gwt': "module_globals_well_typed ?env' (CM_GlobalVars (normalize_module ?m'))"
    unfolding glb_same
    by (rule module_globals_well_typed_tyenv_extends[OF gwt ext cons])
  have fresh_fn: "tyenv_fun_tyvars_fresh env"
    using wf unfolding tyenv_well_formed_def by blast
  have fwt': "module_functions_well_typed ?env' (CM_Functions (normalize_module ?m'))"
    unfolding fns_same
    by (rule module_functions_well_typed_tyenv_extends[OF fwt ext cons _ fresh_fn])
       (simp add: tyenv_add_function_def)
  show ?thesis
    unfolding elab_decls_invariant_def
  proof (intro conjI)
    show "elab_context_ok env0 ownAbstract" using ctx .
    show "?env' = module_context_env env0 ?m'" using env_eq' .
    show "core_module_invariant ?m'" using minv' .
    show "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}" using own_disj' .
    show "tyenv_well_formed ?env'" using wf' .
    show "elabenv_well_formed ?env' elabEnv" using eewf' .
    show "typesubst_well_kinded ?env' (CM_TypeSubst ?m')" using swk_env' by simp
    show "typesubst_complete (CM_TypeSubst ?m')" using tsc by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| ownAbstract" using dom_own by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| fmdom (EE_Typedefs elabEnv)" using dom_td by simp
    show "subst_names (CM_TypeSubst ?m') |\<inter>| scope_bound_tyvars ?env' elabEnv = {||}"
      using cap' by simp
    show "\<forall>n. n |\<in>| TE_TypeVars ?env' \<longrightarrow> tyvar_fresh_ok n 0" using mv_tv' .
    show "\<forall>fname inf. fmlookup (TE_Functions ?env') fname = Some inf \<longrightarrow>
            list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)" using mv_fn' .
    show "module_globals_well_typed ?env' ctxGlobals" using cgwt' .
    show "module_globals_well_typed ?env' (CM_GlobalVars (normalize_module ?m'))"
      using gwt' .
    show "module_functions_well_typed ?env' (CM_Functions (normalize_module ?m'))"
      using fwt' .
  qed
qed

(* -------------------------------------------------------------------------- *)
(* Function bodies are "born resolved"                                        *)
(* -------------------------------------------------------------------------- *)

(* The body env of a declared function absorbs the module's substitution just
   as the state env does (state_env_subst_absorb): its declaration tables are
   the state env's own, its parameter and return types come from the
   function's signature - whose types avoid the substitution domain, by
   well-formedness and the capture conjunct - and its type-variable fields
   are supplied by the target env, which is the body env itself. *)
lemma elab_decls_invariant_body_env_absorb:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and lk: "fmlookup (TE_Functions env) fname = Some info"
  shows "apply_subst_to_module_env (CM_TypeSubst m)
           (module_body_env_for env names info)
           (module_body_env_for env names info)
         = module_body_env_for env names info"
proof -
  let ?s = "CM_TypeSubst m"
  let ?be = "module_body_env_for env names info"
  let ?wkEnv = "env \<lparr> TE_TypeVars := TE_AbstractTypes env
                        |\<union>| fset_of_list (FI_TyArgs info) \<rparr>"
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and wf: "tyenv_well_formed env"
   and cap_env: "subst_names ?s |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope0: "tyenv_module_scope env0"
    using ctx unfolding elab_context_ok_def by blast
  have idem: "idempotent_subst ?s"
    using minv unfolding core_module_invariant_def by blast
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom ?s = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  have dom_sub: "fmdom ?s |\<subseteq>| subst_names ?s"
    unfolding subst_names_def by simp
  have fi_cap: "subst_names ?s |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
    using empty_inter_subset[OF cap_env scope_bound_tyvars_fun_entry[OF lk]] .
  have fi_cap': "fset_of_list (FI_TyArgs info) |\<inter>| subst_names ?s = {||}"
    using fi_cap by (simp add: inf_commute)
  have fi_dom: "fset_of_list (FI_TyArgs info) |\<inter>| fmdom ?s = {||}"
    using empty_inter_subset[OF fi_cap' dom_sub] .
  \<comment> \<open>The signature's types are fixed by the substitution.\<close>
  have wk_args: "\<forall>ty \<in> fst ` set (FI_TmArgs info). is_well_kinded ?wkEnv ty"
   and wk_ret: "is_well_kinded ?wkEnv (FI_ReturnType info)"
    using wf lk
    unfolding tyenv_well_formed_def tyenv_fun_types_well_kinded_def by blast+
  have tv_wk: "TE_TypeVars ?wkEnv |\<inter>| fmdom ?s = {||}"
    by (simp add: abs_tv inf_sup_distrib2 tv_disj fi_dom)
  have args_id: "\<And>ty. ty \<in> fst ` set (FI_TmArgs info) \<Longrightarrow> apply_subst ?s ty = ty"
    using apply_subst_id_on_env_type[OF tv_wk] wk_args by blast
  have ret_id: "apply_subst ?s (FI_ReturnType info) = FI_ReturnType info"
    using apply_subst_id_on_env_type[OF tv_wk wk_ret] .
  \<comment> \<open>Hence so are the parameter locals.\<close>
  have locals_id: "fmmap (apply_subst ?s)
                     (fmap_of_list (zip names (map fst (FI_TmArgs info))))
                 = fmap_of_list (zip names (map fst (FI_TmArgs info)))"
  proof (rule fmap_ext)
    fix k
    show "fmlookup (fmmap (apply_subst ?s)
                      (fmap_of_list (zip names (map fst (FI_TmArgs info))))) k
        = fmlookup (fmap_of_list (zip names (map fst (FI_TmArgs info)))) k"
    proof (cases "fmlookup (fmap_of_list (zip names (map fst (FI_TmArgs info)))) k")
      case None
      then show ?thesis by simp
    next
      case (Some ty)
      then have "(k, ty) \<in> set (zip names (map fst (FI_TmArgs info)))"
        by (auto simp: fmlookup_of_list dest: map_of_SomeD)
      then have "ty \<in> fst ` set (FI_TmArgs info)"
        by (auto dest: set_zip_rightD)
      then show ?thesis using Some by (simp add: args_id)
    qed
  qed
  \<comment> \<open>The shared declaration tables absorb the substitution exactly as they
      do in the state env.\<close>
  have absorb: "apply_subst_to_module_env ?s env env = env"
    using state_env_subst_absorb[OF env_eq scope0 idem] .
  have gv_abs: "fmmap (apply_subst ?s) (TE_GlobalVars env) = TE_GlobalVars env"
    using arg_cong[where f = TE_GlobalVars, OF absorb] by simp
  have fn_abs: "fmmap (apply_subst_to_funinfo ?s) (TE_Functions env)
              = TE_Functions env"
    using arg_cong[where f = TE_Functions, OF absorb] by simp
  have dc_abs: "fmmap (apply_subst_to_datactor ?s) (TE_DataCtors env)
              = TE_DataCtors env"
    using arg_cong[where f = TE_DataCtors, OF absorb] by simp
  show ?thesis
    by (rule CoreTyEnv.equality)
       (simp_all add: apply_subst_to_module_env_def module_body_env_for_def
                      locals_id ret_id gv_abs fn_abs dc_abs)
qed

(* The body env, used as both source and target, satisfies the substitution
   engine's side conditions - the analogue of
   elab_decls_invariant_module_env_subst_ok at a function's body env. Its
   tyvar fields (the abstract types plus the function's own type parameters)
   avoid the substitution domain, and its declaration tables are the state
   env's, so the capture clauses are the same per-entry views. *)
lemma elab_decls_invariant_body_env_subst_ok:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and lk: "fmlookup (TE_Functions env) fname = Some info"
  shows "module_env_subst_ok (CM_TypeSubst m)
           (module_body_env_for env names info)
           (module_body_env_for env names info)"
    and "module_env_subst_runtime_ok (CM_TypeSubst m)
           (module_body_env_for env names info)
           (module_body_env_for env names info)"
proof -
  let ?s = "CM_TypeSubst m"
  let ?be = "module_body_env_for env names info"
  have env_eq: "env = module_context_env env0 m"
   and cap_env: "subst_names ?s |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom ?s = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  have rtv_disj: "TE_RuntimeTypeVars env |\<inter>| fmdom ?s = {||}"
    using module_context_env_subst_disjoint(2)[of env0 m] env_eq by simp
  have dom_sub: "fmdom ?s |\<subseteq>| subst_names ?s"
    unfolding subst_names_def by simp
  have fi_cap: "subst_names ?s |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
    using empty_inter_subset[OF cap_env scope_bound_tyvars_fun_entry[OF lk]] .
  have fi_cap': "fset_of_list (FI_TyArgs info) |\<inter>| subst_names ?s = {||}"
    using fi_cap by (simp add: inf_commute)
  have fi_dom: "fset_of_list (FI_TyArgs info) |\<inter>| fmdom ?s = {||}"
    using empty_inter_subset[OF fi_cap' dom_sub] .
  have tv_be: "TE_TypeVars ?be |\<inter>| fmdom ?s = {||}"
    by (simp add: module_body_env_for_def abs_tv inf_sup_distrib2 tv_disj fi_dom)
  have dom_rtv: "fmdom ?s |\<inter>| TE_RuntimeTypeVars env = {||}"
    using rtv_disj by (simp add: inf_commute)
  have abs_rtv_disj: "(TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                        |\<inter>| fmdom ?s = {||}"
    using empty_inter_subset[OF dom_rtv inf_le2] by (auto simp: inf_commute)
  have rtv_be: "TE_RuntimeTypeVars ?be |\<inter>| fmdom ?s = {||}"
    by (simp add: module_body_env_for_def inf_sup_distrib2 abs_rtv_disj fi_dom)
  show "module_env_subst_ok ?s ?be ?be"
    unfolding module_env_subst_ok_def
  proof (intro conjI allI impI)
    show "TE_Datatypes ?be = TE_Datatypes ?be" by simp
    show "TE_DataCtorsByType ?be = TE_DataCtorsByType ?be" by simp
    show "ghost_datatypes ?be \<subseteq> ghost_datatypes ?be" by simp
    \<comment> \<open>The body env keeps the state env's constructor table, which already
        carries the substitution's image.\<close>
    have dc_env: "TE_DataCtors env = fmmap (apply_subst_to_datactor ?s) (TE_DataCtors env)"
      using elab_decls_invariant_module_env_subst_ok(1)[OF inv]
      unfolding module_env_subst_ok_def by blast
    have dc_be: "TE_DataCtors ?be = TE_DataCtors env"
      by (simp add: module_body_env_for_def)
    show "TE_DataCtors ?be = fmmap (apply_subst_to_datactor ?s) (TE_DataCtors ?be)"
      unfolding dc_be by (rule dc_env)
    have abs_be: "TE_AbstractTypes ?be = TE_AbstractTypes env"
      by (simp add: module_body_env_for_def)
    have abs_disj: "TE_AbstractTypes env |\<inter>| fmdom ?s = {||}"
      using module_context_env_subst_disjoint(3)[of env0 m] env_eq by simp
    show "TE_AbstractTypes ?be = TE_AbstractTypes ?be |-| fmdom ?s"
      unfolding abs_be using abs_disj by (auto simp: fset_eq_iff)
  next
    fix n assume nT: "n |\<in>| TE_TypeVars ?be"
    then have "n |\<notin>| fmdom ?s"
      using tv_be by (metis fempty_iff finter_iff)
    then have "fmlookup ?s n = None" by (rule fmdom_notD)
    then show "case fmlookup ?s n of
                 Some ty' \<Rightarrow> is_well_kinded ?be ty'
               | None \<Rightarrow> n |\<in>| TE_TypeVars ?be"
      using nT by simp
  next
    fix funName inf
    assume "fmlookup (TE_Functions ?be) funName = Some inf"
    then have lk': "fmlookup (TE_Functions env) funName = Some inf"
      by (simp add: module_body_env_for_def)
    show "subst_names ?s |\<inter>| fset_of_list (FI_TyArgs inf) = {||}"
      using empty_inter_subset[OF cap_env scope_bound_tyvars_fun_entry[OF lk']] .
  next
    fix ctorName dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?be) ctorName = Some (dtName, tyVars, payload)"
    then have lk': "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
      by (simp add: module_body_env_for_def)
    show "subst_names ?s |\<inter>| fset_of_list tyVars = {||}"
      using empty_inter_subset[OF cap_env scope_bound_tyvars_ctor_entry[OF lk']] .
  qed
  show "module_env_subst_runtime_ok ?s ?be ?be"
    unfolding module_env_subst_runtime_ok_def
  proof (intro allI impI)
    fix n assume nR: "n |\<in>| TE_RuntimeTypeVars ?be"
    then have "n |\<notin>| fmdom ?s"
      using rtv_be by (metis fempty_iff finter_iff)
    then have "fmlookup ?s n = None" by (rule fmdom_notD)
    then show "case fmlookup ?s n of
                 Some ty' \<Rightarrow> is_runtime_type ?be ty'
               | None \<Rightarrow> n |\<in>| TE_RuntimeTypeVars ?be"
      using nR by simp
  qed
qed

(* Putting the two together: a function body typed in its body env stays
   typed after the module's substitution is applied to it - which is exactly
   what normalize_module does to recorded bodies. *)
lemma elab_decls_invariant_body_subst_typing:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and lk: "fmlookup (TE_Functions env) fname = Some info"
      and len: "length names = length (FI_TmArgs info)"
      and typed: "core_statement_list_type (module_body_env_for env names info)
                    (FI_Ghost info) body = Some envOut"
  shows "core_statement_list_type (module_body_env_for env names info)
           (FI_Ghost info)
           (apply_subst_to_statement_list (CM_TypeSubst m) body) \<noteq> None"
proof -
  let ?s = "CM_TypeSubst m"
  let ?be = "module_body_env_for env names info"
  have wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast
  have wf_be: "tyenv_well_formed ?be"
    using module_body_env_for_well_formed[OF wf lk len] .
  have ok: "module_env_subst_ok ?s ?be ?be"
   and rt_ok: "module_env_subst_runtime_ok ?s ?be ?be"
    using elab_decls_invariant_body_env_subst_ok[OF inv lk] by blast+
  have cp: "\<forall>ty' \<in> fmran' ?s. is_complete_type ty'"
    using inv unfolding elab_decls_invariant_def typesubst_complete_def by blast
  have "core_statement_list_type (apply_subst_to_module_env ?s ?be ?be)
          (FI_Ghost info) (apply_subst_to_statement_list ?s body)
        = Some (apply_subst_to_module_env ?s ?be envOut)"
    using assms(4) core_statement_list_type_subst_module_env cp ok rt_ok
      tyenv_well_formed_binders_distinct wf_be by blast
  then show ?thesis
    using elab_decls_invariant_body_env_absorb[OF inv lk] by simp
qed


(* -------------------------------------------------------------------------- *)
(* Correctness of body and contract elaboration                               *)
(* -------------------------------------------------------------------------- *)

(* The ElabEnv-side entry conditions of the term and statement elaborator
   theorems, at a body env built over the state env from any signature with
   the declaration's type parameters: the elaboration ElabEnv is well-formed
   for the body env, and the body env's type variables are all fresh-ok at
   counter 0 (the body and contract counters restart at 0). The signature
   need not be in TE_Functions; the body env of post_funinfo qualifies too
   (its type parameters and return type are the function's own). *)
lemma elab_decls_invariant_fun_body_elab_env:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and tyargs: "FI_TyArgs info = DF_TyArgs df"
      and void_ret: "DF_ReturnType df = None \<Longrightarrow> FI_ReturnType info = CoreTy_Record []"
      and fresh: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
  shows "elabenv_well_formed (module_body_env_for env names info) (fun_body_elab_env elabEnv df)"
    and "\<forall>n. n |\<in>| TE_TypeVars (module_body_env_for env names info) \<longrightarrow> tyvar_fresh_ok n 0"
proof -
  let ?be = "module_body_env_for env names info"
  let ?bodyEE = "elabEnv \<lparr> EE_Typedefs := tyvar_typedef_entries (DF_TyArgs df)
                                            (EE_Typedefs elabEnv),
                           EE_CurrentFunctionVoid := (DF_ReturnType df = None) \<rparr>"
  have eewf: "elabenv_well_formed env elabEnv"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
    using eewf unfolding elabenv_well_formed_def by blast
  have td_grow: "typedefs_well_formed ?be (EE_Typedefs elabEnv)"
    by (rule typedefs_well_formed_mono[OF td])
       (simp_all add: module_body_env_for_def abs_tv)
  have fi_sub: "fset_of_list (DF_TyArgs df) |\<subseteq>| TE_TypeVars ?be"
    unfolding tyargs [symmetric] by (simp add: module_body_env_for_def)
  have td_be: "typedefs_well_formed ?be
                 (tyvar_typedef_entries (DF_TyArgs df) (EE_Typedefs elabEnv))"
    using typedefs_well_formed_tyvar_entries[OF td_grow fi_sub] .
  have "elabenv_well_formed ?be ?bodyEE"
    unfolding elabenv_well_formed_def
  proof (intro conjI allI impI)
    show "typedefs_well_formed ?be (EE_Typedefs ?bodyEE)"
      using td_be by simp
  next
    have "nullary_data_ctors_consistent env elabEnv"
      using eewf unfolding elabenv_well_formed_def by blast
    then show "nullary_data_ctors_consistent ?be ?bodyEE"
      unfolding nullary_data_ctors_consistent_def
      by (simp add: module_body_env_for_def)
  next
    have "ghost_constants_consistent env elabEnv"
      using eewf unfolding elabenv_well_formed_def by blast
    then show "ghost_constants_consistent ?be ?bodyEE"
      unfolding ghost_constants_consistent_def
      by (simp add: module_body_env_for_def)
  next
    assume "EE_CurrentFunctionVoid ?bodyEE"
    then have "DF_ReturnType df = None" by simp
    then show "TE_ReturnType ?be = CoreTy_Record []"
      using void_ret by (simp add: module_body_env_for_def)
  qed
  then show "elabenv_well_formed ?be (fun_body_elab_env elabEnv df)"
    unfolding fun_body_elab_env_def .
  show "\<forall>n. n |\<in>| TE_TypeVars ?be \<longrightarrow> tyvar_fresh_ok n 0"
  proof (intro allI impI)
    fix n assume "n |\<in>| TE_TypeVars ?be"
    then have "n |\<in>| TE_TypeVars env \<or> n |\<in>| fset_of_list (FI_TyArgs info)"
      by (auto simp: module_body_env_for_def abs_tv)
    then show "tyvar_fresh_ok n 0"
      using mv_tv fresh by (auto simp: list_all_iff fset_of_list_elem)
  qed
qed

(* Elaborating a function's body (when present) produces a statement list
   that typechecks in the body env - the same env in which the module-level
   check will re-check the recorded body. The entry conditions of the
   statement-elaborator theorem hold at the body env: well-formedness by
   module_body_env_for_well_formed, the ElabEnv conditions by the lemma
   above, and the ghost/proof-goal fields are set directly by
   module_body_env_for. *)
lemma elab_fun_body_correct:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and lk: "fmlookup (TE_Functions env) fname = Some funInfo"
      and tyargs: "FI_TyArgs funInfo = DF_TyArgs df"
      and ghost_eq: "FI_Ghost funInfo = DF_Ghost df"
      and len: "length (map (\<lambda>(n, _, _). n) (DF_TmArgs df))
                  = length (FI_TmArgs funInfo)"
      and void_ret: "DF_ReturnType df = None \<Longrightarrow>
                       FI_ReturnType funInfo = CoreTy_Record []"
      and elab: "elab_fun_body env elabEnv df funInfo = Inr bodyOpt"
  shows "case bodyOpt of
           None \<Rightarrow> True
         | Some coreBody \<Rightarrow>
             core_statement_list_type
               (module_body_env_for env (map (\<lambda>(n, _, _). n) (DF_TmArgs df)) funInfo)
               (FI_Ghost funInfo) coreBody \<noteq> None"
proof -
  let ?be = "module_body_env_for env (map (\<lambda>(n, _, _). n) (DF_TmArgs df)) funInfo"
  let ?bodyEE = "fun_body_elab_env elabEnv df"
  have wf: "tyenv_well_formed env"
   and mv_fn: "\<forall>fname inf. fmlookup (TE_Functions env) fname = Some inf \<longrightarrow>
                 list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)"
    using inv unfolding elab_decls_invariant_def by blast+
  have fresh: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs funInfo)"
    using mv_fn lk by blast
  \<comment> \<open>Entry conditions at the body env.\<close>
  have wf_be: "tyenv_well_formed ?be"
    using module_body_env_for_well_formed[OF wf lk len] .
  note ee = elab_decls_invariant_fun_body_elab_env[OF inv tyargs void_ret fresh]
  have gh_be: "TE_FunctionGhost ?be = Ghost \<longrightarrow> DF_Ghost df = Ghost"
    by (simp add: module_body_env_for_def ghost_eq)
  have pg_be: "DF_Ghost df = NotGhost \<longrightarrow> TE_ProofGoal ?be = None"
    by (simp add: module_body_env_for_def)
  show ?thesis
  proof (cases "DF_Body df")
    case None
    then have "bodyOpt = None"
      using elab unfolding elab_fun_body_def Let_def by (simp add: None)
    then show ?thesis by simp
  next
    case (Some body)
    from elab obtain coreBody envOut mv' where
      elabS: "elab_statement_list ?be ?bodyEE (DF_Ghost df) body 0
                = Inr (coreBody, envOut, mv')" and
      bodyOpt_eq: "bodyOpt = Some (if DF_ReturnType df = None
                                   then coreBody @ [CoreStmt_Return (CoreTm_Record [])]
                                   else coreBody)"
      unfolding elab_fun_body_def Let_def
      by (cases "elab_statement_list ?be ?bodyEE (DF_Ghost df) body 0")
         (auto simp: Some split: prod.splits)
    have typed: "core_statement_list_type ?be (DF_Ghost df) coreBody = Some envOut"
      by (rule elab_statement_list_correct[OF elabS wf_be ee(1) ee(2) gh_be pg_be])
    \<comment> \<open>For a void function, the appended `return {}` typechecks in the env left
       by the body: TE_ReturnType and TE_FunctionGhost are fixed fields of the
       env, so they are still those of the body env (unit, and DF_Ghost df).\<close>
    have ret_typed: "DF_ReturnType df = None \<Longrightarrow>
      core_statement_type envOut (DF_Ghost df) (CoreStmt_Return (CoreTm_Record []))
        = Some envOut"
    proof -
      assume v: "DF_ReturnType df = None"
      have fx: "tyenv_fixed_eq ?be envOut"
        using core_statement_list_type_fixed_eq[OF typed] .
      have "TE_ReturnType envOut = CoreTy_Record []"
        using fx void_ret[OF v] unfolding tyenv_fixed_eq_def
        by (simp add: module_body_env_for_def)
      moreover have "TE_FunctionGhost envOut = DF_Ghost df"
        using fx unfolding tyenv_fixed_eq_def
        by (simp add: module_body_env_for_def ghost_eq)
      ultimately show ?thesis by simp
    qed
    show ?thesis
      unfolding bodyOpt_eq using typed ret_typed
      by (cases "DF_ReturnType df")
         (simp_all add: ghost_eq core_statement_list_type_append)
  qed
qed

(* A contract term elaborated to Bool in Ghost mode (elab_term, then unify
   against Bool, then the inferred check) typechecks to Bool in env itself.
   This is the Assume reasoning (cf. elab_while_invariants_correct in
   ElabStmtCorrect.thy). *)
lemma elab_contract_term_bool:
  assumes etm: "elab_term env elabEnv Ghost tm next_mv = Inr (coreTm, ty, next_mv1)"
      and unif: "unify (\<lambda>n. n |\<notin>| TE_TypeVars env) ty CoreTy_Bool = Some subst"
      and inf: "term_inferred env (apply_subst_to_term subst coreTm)"
      and wf: "tyenv_well_formed env"
      and ee_wf: "elabenv_well_formed env elabEnv"
      and bound: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n next_mv"
  shows "core_term_type env Ghost (apply_subst_to_term subst coreTm) = Some CoreTy_Bool"
proof -
  let ?is_flex = "\<lambda>n. n |\<notin>| TE_TypeVars env"
  let ?envD = "extend_env_with_tyvars env Ghost next_mv next_mv1"
  have typed_ghost: "core_term_type ?envD Ghost coreTm = Some ty"
    using elab_term_correct(1)[OF etm wf ee_wf] bound by simp
  have wfD: "tyenv_well_formed ?envD"
    using wf tyenv_well_formed_extend_env_with_tyvars by blast
  have ty_wk: "is_well_kinded ?envD ty"
    using core_term_type_well_kinded[OF typed_ghost wfD] .
  have subst_wk: "\<forall>ty' \<in> fmran' subst. is_well_kinded ?envD ty'"
    using unify_preserves_well_kinded[OF unif ty_wk] by simp
  have dom_flex: "\<forall>n. n |\<in>| fmdom subst \<longrightarrow> ?is_flex n"
    using unify_unify_list_dom_flex(1)[OF unif] .
  note locals_unaffected = flex_subst_extend_env(1)[OF dom_flex wf]
   and ret_unaffected = flex_subst_extend_env(2)[OF dom_flex wf]
   and abs_no_subst = flex_subst_extend_env(3)[OF dom_flex wf]
  have subst_typed: "core_term_type ?envD Ghost (apply_subst_to_term subst coreTm)
                       = Some (apply_subst subst ty)"
    using apply_subst_to_term_preserves_typing
            [OF typed_ghost wfD subst_wk _ locals_unaffected ret_unaffected abs_no_subst
                unify_bool_range_complete[OF unif]] by simp
  have "apply_subst subst ty = apply_subst subst CoreTy_Bool"
    using unify_sound[OF unif] .
  hence subst_typed_bool:
    "core_term_type ?envD Ghost (apply_subst_to_term subst coreTm) = Some CoreTy_Bool"
    using subst_typed by simp
  show ?thesis
    using inferred_term_typed_in_env[OF subst_typed_bool bound inf wf] .
qed

(* Every `requires` term produced by elab_fun_contracts typechecks to Bool in
   preEnv, and every `ensures` term to Bool in postEnv (both in Ghost mode);
   each also passes the inferred check in its env, so its free type
   variables are that env's. *)
lemma elab_fun_contracts_correct:
  "elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid attrs next_mv
     = Inr (reqs, enss, next_mv') \<Longrightarrow>
   tyenv_well_formed preEnv \<Longrightarrow> elabenv_well_formed preEnv elabEnv \<Longrightarrow>
   (\<forall>n. n |\<in>| TE_TypeVars preEnv \<longrightarrow> tyvar_fresh_ok n next_mv) \<Longrightarrow>
   tyenv_well_formed postEnv \<Longrightarrow> elabenv_well_formed postEnv elabEnv \<Longrightarrow>
   (\<forall>n. n |\<in>| TE_TypeVars postEnv \<longrightarrow> tyvar_fresh_ok n next_mv) \<Longrightarrow>
   list_all (\<lambda>tm. core_term_type preEnv Ghost tm = Some CoreTy_Bool
                  \<and> term_inferred preEnv tm) reqs
   \<and> list_all (\<lambda>tm. core_term_type postEnv Ghost tm = Some CoreTy_Bool
                    \<and> term_inferred postEnv tm) enss"
proof (induction attrs arbitrary: next_mv reqs enss next_mv')
  case Nil
  then show ?case by simp
next
  case (Cons attr rest)
  show ?case
  proof (cases attr)
    case (BabAttr_Requires loc tm)
    let ?tm' = "rename_contract_term argMap argMap tm"
    from Cons.prems(1) obtain coreTm ty next_mv1 subst reqs' where
      etm: "elab_term preEnv elabEnv Ghost ?tm' next_mv = Inr (coreTm, ty, next_mv1)" and
      unif: "unify (\<lambda>n. n |\<notin>| TE_TypeVars preEnv) ty CoreTy_Bool = Some subst" and
      inf: "term_inferred preEnv (apply_subst_to_term subst coreTm)" and
      rec: "elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid rest next_mv1
              = Inr (reqs', enss, next_mv')" and
      reqs_eq: "reqs = apply_subst_to_term subst coreTm # reqs'"
      unfolding BabAttr_Requires
      by (auto split: sum.splits prod.splits option.splits if_splits)
    have head: "core_term_type preEnv Ghost (apply_subst_to_term subst coreTm)
                  = Some CoreTy_Bool"
      using elab_contract_term_bool[OF etm unif inf Cons.prems(2,3,4)] .
    have nmv1: "next_mv \<le> next_mv1" using elab_term_next_mv_monotone[OF etm] .
    have bound_pre1: "\<forall>n. n |\<in>| TE_TypeVars preEnv \<longrightarrow> tyvar_fresh_ok n next_mv1"
      using Cons.prems(4) nmv1 tyvar_fresh_ok_mono by blast
    have bound_post1: "\<forall>n. n |\<in>| TE_TypeVars postEnv \<longrightarrow> tyvar_fresh_ok n next_mv1"
      using Cons.prems(7) nmv1 tyvar_fresh_ok_mono by blast
    have tail: "list_all (\<lambda>tm. core_term_type preEnv Ghost tm = Some CoreTy_Bool
                               \<and> term_inferred preEnv tm) reqs'
                \<and> list_all (\<lambda>tm. core_term_type postEnv Ghost tm = Some CoreTy_Bool
                                 \<and> term_inferred postEnv tm) enss"
      by (rule Cons.IH[OF rec Cons.prems(2,3) bound_pre1 Cons.prems(5,6) bound_post1])
    show ?thesis using head inf tail by (simp add: reqs_eq)
  next
    case (BabAttr_Ensures loc tm)
    let ?tm' = "rename_contract_term argMap oldMap tm"
    from Cons.prems(1) obtain coreTm ty next_mv1 subst enss' where
      etm: "elab_term postEnv elabEnv Ghost ?tm' next_mv = Inr (coreTm, ty, next_mv1)" and
      unif: "unify (\<lambda>n. n |\<notin>| TE_TypeVars postEnv) ty CoreTy_Bool = Some subst" and
      inf: "term_inferred postEnv (apply_subst_to_term subst coreTm)" and
      rec: "elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid rest next_mv1
              = Inr (reqs, enss', next_mv')" and
      enss_eq: "enss = apply_subst_to_term subst coreTm # enss'"
      unfolding BabAttr_Ensures
      by (auto split: sum.splits prod.splits option.splits if_splits)
    have head: "core_term_type postEnv Ghost (apply_subst_to_term subst coreTm)
                  = Some CoreTy_Bool"
      using elab_contract_term_bool[OF etm unif inf Cons.prems(5,6,7)] .
    have nmv1: "next_mv \<le> next_mv1" using elab_term_next_mv_monotone[OF etm] .
    have bound_pre1: "\<forall>n. n |\<in>| TE_TypeVars preEnv \<longrightarrow> tyvar_fresh_ok n next_mv1"
      using Cons.prems(4) nmv1 tyvar_fresh_ok_mono by blast
    have bound_post1: "\<forall>n. n |\<in>| TE_TypeVars postEnv \<longrightarrow> tyvar_fresh_ok n next_mv1"
      using Cons.prems(7) nmv1 tyvar_fresh_ok_mono by blast
    have tail: "list_all (\<lambda>tm. core_term_type preEnv Ghost tm = Some CoreTy_Bool
                               \<and> term_inferred preEnv tm) reqs
                \<and> list_all (\<lambda>tm. core_term_type postEnv Ghost tm = Some CoreTy_Bool
                                 \<and> term_inferred postEnv tm) enss'"
      by (rule Cons.IH[OF rec Cons.prems(2,3) bound_pre1 Cons.prems(5,6) bound_post1])
    show ?thesis using head inf tail by (simp add: enss_eq)
  next
    case (BabAttr_Invariant loc tm)
    then show ?thesis using Cons.prems(1) by simp
  next
    case (BabAttr_Decreases loc tm)
    then show ?thesis using Cons.prems(1) by simp
  qed
qed

(* The contract fields of a FunInfo play no part in its body env, nor in its
   postcondition signature's other fields. *)
lemma module_body_env_for_contracts_irrelevant:
  "module_body_env_for env names (info \<lparr> FI_Requires := reqs, FI_Ensures := enss \<rparr>)
     = module_body_env_for env names info"
  by (simp add: module_body_env_for_def)

lemma post_funinfo_contracts:
  "post_funinfo (info \<lparr> FI_Requires := reqs, FI_Ensures := enss \<rparr>)
     = post_funinfo info \<lparr> FI_Requires := reqs, FI_Ensures := enss \<rparr>"
  by (rule FunInfo.equality) (simp_all add: post_funinfo_def)

(* Elaborating a function's contracts yields the signature with its contract
   fields filled in, and those contracts are well-typed in the state env
   (fun_contracts_well_typed, CoreContractTypecheck.thy): the `requires`
   terms were elaborated in exactly the positional body env that definition
   uses, and the `ensures` terms in the positional post_funinfo body env.
   The contract terms' free type variables are the state env's abstract types
   and the function's own type parameters (which is what
   elab_decls_invariant_add_function needs to see the FunInfo is untouched
   by the module's substitution).

   The function need not be declared in env (it is not, for a fresh
   declaration): the body envs are shown well-formed from the signature
   facts alone (the same facts elab_decls_invariant_add_function takes). *)
lemma elab_fun_contracts_for_correct:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and tyargs: "FI_TyArgs funInfo = DF_TyArgs df"
      and void_ret: "DF_ReturnType df = None \<Longrightarrow> FI_ReturnType funInfo = CoreTy_Record []"
      and fresh: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs funInfo)"
      and wk_args: "\<forall>ty \<in> fst ` set (FI_TmArgs funInfo).
                      is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                              |\<union>| fset_of_list (FI_TyArgs funInfo) \<rparr>) ty"
      and wk_ret: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                           |\<union>| fset_of_list (FI_TyArgs funInfo) \<rparr>)
                     (FI_ReturnType funInfo)"
      and rt_p: "FI_Ghost funInfo = NotGhost \<Longrightarrow>
                   (\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs funInfo) \<longrightarrow>
                      is_runtime_type
                        (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                 |\<union>| fset_of_list (FI_TyArgs funInfo),
                               TE_RuntimeTypeVars :=
                                 (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                 |\<union>| fset_of_list (FI_TyArgs funInfo) \<rparr>) ty)
                   \<and> is_runtime_type
                       (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                |\<union>| fset_of_list (FI_TyArgs funInfo),
                              TE_RuntimeTypeVars :=
                                (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                |\<union>| fset_of_list (FI_TyArgs funInfo) \<rparr>)
                       (FI_ReturnType funInfo)"
      and ret_cp: "FI_Ghost funInfo = NotGhost \<Longrightarrow> is_complete_type (FI_ReturnType funInfo)"
      and elab: "elab_fun_contracts_for env elabEnv df funInfo = Inr funInfo'"
  shows "\<exists>reqs enss. funInfo' = funInfo \<lparr> FI_Requires := reqs, FI_Ensures := enss \<rparr>"
    and "fun_contracts_well_typed env funInfo'"
    and "\<forall>tm \<in> set (FI_Requires funInfo') \<union> set (FI_Ensures funInfo').
           core_term_free_tyvars tm
             \<subseteq> fset (TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs funInfo))"
proof -
  let ?n = "length (FI_TmArgs funInfo)"
  let ?paramNames = "map (\<lambda>(n, _, _). n) (DF_TmArgs df)"
  let ?pre = "module_body_env_for env (contract_arg_names ?n) funInfo"
  let ?post = "module_body_env_for env (contract_post_names ?n) (post_funinfo funInfo)"
  let ?bodyEE = "fun_body_elab_env elabEnv df"
  let ?argMap = "rename_map ?paramNames (contract_arg_names ?n)"
  let ?oldMap = "rename_map ?paramNames (contract_old_names ?n)"
  have wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast
  \<comment> \<open>Peel the definition.\<close>
  from elab obtain reqs enss k where
    con: "elab_fun_contracts ?pre ?post ?bodyEE ?argMap ?oldMap (DF_ReturnType df = None)
            (DF_Attributes df) 0 = Inr (reqs, enss, k)" and
    fi'_eq: "funInfo' = funInfo \<lparr> FI_Requires := reqs, FI_Ensures := enss \<rparr>"
    unfolding elab_fun_contracts_for_def Let_def
    by (cases "elab_fun_contracts ?pre ?post ?bodyEE ?argMap ?oldMap (DF_ReturnType df = None)
                 (DF_Attributes df) 0")
       (auto split: prod.splits)
  \<comment> \<open>Entry conditions at the two contract envs.\<close>
  have len_pre: "length (contract_arg_names ?n) = length (FI_TmArgs funInfo)"
    by (rule length_contract_arg_names)
  have wf_pre: "tyenv_well_formed ?pre"
    by (rule module_body_env_for_well_formed_sig
              [OF wf conjI[OF wk_args wk_ret] rt_p ret_cp len_pre])
  have len_post: "length (contract_post_names ?n) = length (FI_TmArgs (post_funinfo funInfo))"
    by (rule length_post_funinfo_args[symmetric])
  have wf_post: "tyenv_well_formed ?post"
    by (rule module_body_env_for_well_formed_post_sig
              [OF wf conjI[OF wk_args wk_ret] rt_p ret_cp len_post])
  note ee_pre = elab_decls_invariant_fun_body_elab_env
                  [OF inv tyargs void_ret fresh, of "contract_arg_names ?n"]
  have tyargs_post: "FI_TyArgs (post_funinfo funInfo) = DF_TyArgs df"
    by (simp add: tyargs)
  have void_post: "DF_ReturnType df = None \<Longrightarrow> FI_ReturnType (post_funinfo funInfo) = CoreTy_Record []"
    by (simp add: void_ret)
  have fresh_post: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs (post_funinfo funInfo))"
    by (simp add: fresh)
  note ee_post = elab_decls_invariant_fun_body_elab_env
                   [OF inv tyargs_post void_post fresh_post, of "contract_post_names ?n"]
  \<comment> \<open>The contract terms are typed (and inferred) in their envs.\<close>
  have typed: "list_all (\<lambda>tm. core_term_type ?pre Ghost tm = Some CoreTy_Bool
                              \<and> term_inferred ?pre tm) reqs
               \<and> list_all (\<lambda>tm. core_term_type ?post Ghost tm = Some CoreTy_Bool
                                \<and> term_inferred ?post tm) enss"
    by (rule elab_fun_contracts_correct[OF con wf_pre ee_pre(1) ee_pre(2) wf_post ee_post(1) ee_post(2)])
  show "\<exists>reqs enss. funInfo' = funInfo \<lparr> FI_Requires := reqs, FI_Ensures := enss \<rparr>"
    using fi'_eq by blast
  show "fun_contracts_well_typed env funInfo'"
    unfolding fun_contracts_well_typed_def contracts_typed_in_def fi'_eq
              post_funinfo_contracts module_body_env_for_contracts_irrelevant
    using typed by (simp add: list_all_iff)
  \<comment> \<open>Free type variables: the inferred check says they are the env's.\<close>
  have tv_pre: "TE_TypeVars ?pre = TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs funInfo)"
    by (simp add: module_body_env_for_def)
  have tv_post: "TE_TypeVars ?post = TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs funInfo)"
    by (simp add: module_body_env_for_def)
  show "\<forall>tm \<in> set (FI_Requires funInfo') \<union> set (FI_Ensures funInfo').
          core_term_free_tyvars tm
            \<subseteq> fset (TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs funInfo))"
  proof
    fix tm assume "tm \<in> set (FI_Requires funInfo') \<union> set (FI_Ensures funInfo')"
    then have "tm \<in> set reqs \<or> tm \<in> set enss" by (simp add: fi'_eq)
    then show "core_term_free_tyvars tm
                 \<subseteq> fset (TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs funInfo))"
    proof
      assume "tm \<in> set reqs"
      then have "term_inferred ?pre tm" using typed by (simp add: list_all_iff)
      then show ?thesis
        unfolding term_inferred_def tv_pre by (auto simp: list_all_iff)
    next
      assume "tm \<in> set enss"
      then have "term_inferred ?post tm" using typed by (simp add: list_all_iff)
      then show ?thesis
        unfolding term_inferred_def tv_post by (auto simp: list_all_iff)
    qed
  qed
qed


(* -------------------------------------------------------------------------- *)
(* The invariant step for defining a function                                 *)
(* -------------------------------------------------------------------------- *)

(* Recording a definition for an already-declared function (only CM_Functions
   changes). The recorded body is "born resolved": the normalized module
   applies the substitution to it, and the body-env substitution engine shows
   the substituted body still typechecks. *)
lemma elab_decls_invariant_define_function:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and lk: "fmlookup (TE_Functions env) name = Some funInfo"
      and len: "length paramNames = length (FI_TmArgs funInfo)"
      and dst: "distinct paramNames"
      and body_ok: "case bodyOpt of
                      None \<Rightarrow> True
                    | Some coreBody \<Rightarrow>
                        core_statement_list_type
                          (module_body_env_for env paramNames funInfo)
                          (FI_Ghost funInfo) coreBody \<noteq> None"
      and ctr: "fun_contracts_well_typed env funInfo"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv
           (m \<lparr> CM_Functions := fmupd name \<lparr> CF_Args = paramNames,
                                             CF_Body = bodyOpt, CF_Decreases = None \<rparr>
                                      (CM_Functions m) \<rparr>)"
proof -
  let ?m' = "m \<lparr> CM_Functions := fmupd name \<lparr> CF_Args = paramNames,
                                              CF_Body = bodyOpt, CF_Decreases = None \<rparr>
                                       (CM_Functions m) \<rparr>"
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and own_disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and swk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and tsc: "typesubst_complete (CM_TypeSubst m)"
   and dom_own: "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract"
   and dom_td: "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)"
   and cap_env: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and mv_fn: "\<forall>fname inf. fmlookup (TE_Functions env) fname = Some inf \<longrightarrow>
                 list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)"
   and cgwt: "module_globals_well_typed env ctxGlobals"
   and gwt: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
   and fwt: "module_functions_well_typed env (CM_Functions (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+
  have mce_same: "module_context_env env0 ?m' = module_context_env env0 m"
    unfolding module_context_env_def by simp
  have minv': "core_module_invariant ?m'"
    using minv
    unfolding core_module_invariant_def capture_avoiding_def
              module_tyvars_fresh_def tyenv_module_scope_def
    by simp
  \<comment> \<open>The new normalized functions map: the substituted body joins the old
      normalized entries.\<close>
  have norm_fns: "CM_Functions (normalize_module ?m')
                = fmupd name \<lparr> CF_Args = paramNames,
                               CF_Body = map_option
                                 (apply_subst_to_statement_list (CM_TypeSubst m))
                                 bodyOpt,
                               CF_Decreases = None \<rparr>
                        (CM_Functions (normalize_module m))"
    by (simp add: normalize_module_def fmmap_fmupd)
  \<comment> \<open>The new entry's (substituted) body typechecks in its body env.\<close>
  have body': "case map_option (apply_subst_to_statement_list (CM_TypeSubst m)) bodyOpt of
                 None \<Rightarrow> True
               | Some body \<Rightarrow>
                   core_statement_list_type
                     (module_body_env_for env paramNames funInfo)
                     (FI_Ghost funInfo) body \<noteq> None"
  proof (cases bodyOpt)
    case None
    then show ?thesis by simp
  next
    case (Some coreBody)
    then have ne: "core_statement_list_type
                     (module_body_env_for env paramNames funInfo)
                     (FI_Ghost funInfo) coreBody \<noteq> None"
      using body_ok by simp
    then obtain envOut where
      typed: "core_statement_list_type
                (module_body_env_for env paramNames funInfo)
                (FI_Ghost funInfo) coreBody = Some envOut"
      by (cases "core_statement_list_type
                   (module_body_env_for env paramNames funInfo)
                   (FI_Ghost funInfo) coreBody") auto
    show ?thesis
      using elab_decls_invariant_body_subst_typing[OF inv lk len typed]
      by (simp add: Some)
  qed
  have fwt': "module_functions_well_typed env (CM_Functions (normalize_module ?m'))"
    unfolding norm_fns module_functions_well_typed_def
  proof (intro allI impI)
    fix n f
    assume lkf: "fmlookup
                   (fmupd name \<lparr> CF_Args = paramNames,
                                 CF_Body = map_option
                                   (apply_subst_to_statement_list (CM_TypeSubst m))
                                   bodyOpt,
                                 CF_Decreases = None \<rparr>
                          (CM_Functions (normalize_module m))) n = Some f"
    show "\<exists>info. fmlookup (TE_Functions env) n = Some info \<and>
                 length (CF_Args f) = length (FI_TmArgs info) \<and>
                 distinct (CF_Args f) \<and>
                 (case CF_Body f of
                    None \<Rightarrow> True
                  | Some body \<Rightarrow>
                      core_statement_list_type
                        (module_body_env_for env (CF_Args f) info)
                        (FI_Ghost info) body \<noteq> None) \<and>
                 fun_contracts_well_typed env info \<and>
                 has_valid_decreases_type
                   (module_body_env_for env (CF_Args f) info) (CF_Decreases f)"
    proof (cases "n = name")
      case True
      then have f_eq: "f = \<lparr> CF_Args = paramNames,
                             CF_Body = map_option
                               (apply_subst_to_statement_list (CM_TypeSubst m))
                               bodyOpt,
                             CF_Decreases = None \<rparr>"
        using lkf by simp
      show ?thesis
      proof (intro exI[of _ funInfo] conjI)
        show "fmlookup (TE_Functions env) n = Some funInfo"
          using lk True by simp
        show "length (CF_Args f) = length (FI_TmArgs funInfo)"
          using len by (simp add: f_eq)
        show "distinct (CF_Args f)"
          using dst by (simp add: f_eq)
        show "case CF_Body f of
                None \<Rightarrow> True
              | Some body \<Rightarrow>
                  core_statement_list_type
                    (module_body_env_for env (CF_Args f) funInfo)
                    (FI_Ghost funInfo) body \<noteq> None"
          using body' by (simp add: f_eq option.case_eq_if)
        show "fun_contracts_well_typed env funInfo"
          using ctr .
        show "has_valid_decreases_type
                (module_body_env_for env (CF_Args f) funInfo) (CF_Decreases f)"
          by (simp add: f_eq)
      qed
    next
      case False
      then have "fmlookup (CM_Functions (normalize_module m)) n = Some f"
        using lkf by simp
      then show ?thesis
        using fwt unfolding module_functions_well_typed_def by blast
    qed
  qed
  have glb_same: "CM_GlobalVars (normalize_module ?m')
                = CM_GlobalVars (normalize_module m)"
    by (simp add: normalize_module_def)
  show ?thesis
    unfolding elab_decls_invariant_def
  proof (intro conjI)
    show "elab_context_ok env0 ownAbstract" using ctx .
    show "env = module_context_env env0 ?m'" using env_eq mce_same by simp
    show "core_module_invariant ?m'" using minv' .
    show "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}" using own_disj by simp
    show "tyenv_well_formed env" using wf .
    show "elabenv_well_formed env elabEnv" using eewf .
    show "typesubst_well_kinded env (CM_TypeSubst ?m')" using swk by simp
    show "typesubst_complete (CM_TypeSubst ?m')" using tsc by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| ownAbstract" using dom_own by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| fmdom (EE_Typedefs elabEnv)" using dom_td by simp
    show "subst_names (CM_TypeSubst ?m') |\<inter>| scope_bound_tyvars env elabEnv = {||}"
      using cap_env by simp
    show "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0" using mv_tv .
    show "\<forall>fname inf. fmlookup (TE_Functions env) fname = Some inf \<longrightarrow>
            list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)" using mv_fn .
    show "module_globals_well_typed env ctxGlobals" using cgwt .
    show "module_globals_well_typed env (CM_GlobalVars (normalize_module ?m'))"
      using gwt unfolding glb_same .
    show "module_functions_well_typed env (CM_Functions (normalize_module ?m'))"
      using fwt' .
  qed
qed


(* -------------------------------------------------------------------------- *)
(* The function-declaration dispatcher                                        *)
(* -------------------------------------------------------------------------- *)

(* The elimination rule for elab_function_decl success: one case per shape of
   the result (a definition of a previously-declared function, or a fresh
   declaration - possibly with a body). Each case names the elaborated
   signature and body, records the guards that must have passed, and states
   the defining equations of the result. *)
lemma elab_function_decl_Inr_elim:
  assumes ok: "elab_function_decl env elabEnv m df = Inr (env', elabEnv', m')"
  obtains (Define) funInfo declInfo bodyOpt where
    "first_duplicate_name (\<lambda>x. x) (DF_TyArgs df) = None"
    "first_duplicate_name (\<lambda>(n, _, _). n) (DF_TmArgs df) = None"
    "\<not> binder_captures env m (DF_TyArgs df)"
    "\<not> (DF_Extern df \<and> DF_Body df \<noteq> None)"
    "elab_fun_signature env elabEnv df = Inr funInfo"
    "fmlookup (TE_Functions env) (DF_Name df) = Some declInfo"
    "funInfo = declInfo \<lparr> FI_Requires := [], FI_Ensures := [] \<rparr>"
    "DF_Extern df \<or> DF_Body df \<noteq> None"
    "DF_Name df |\<notin>| fmdom (CM_Functions m)"
    "(DF_Name df |\<in>| EE_VoidFunctions elabEnv) = (DF_ReturnType df = None)"
    "fun_contracts_well_typed env declInfo"
    "elab_fun_body env elabEnv df declInfo = Inr bodyOpt"
    "env' = env"
    "elabEnv' = elabEnv"
    "m' = m \<lparr> CM_Functions :=
                fmupd (DF_Name df)
                      \<lparr> CF_Args = map (\<lambda>(n, _, _). n) (DF_TmArgs df),
                        CF_Body = bodyOpt, CF_Decreases = None \<rparr>
                      (CM_Functions m) \<rparr>"
  | (Declare) funInfo funInfo' bodyOpt where
    "first_duplicate_name (\<lambda>x. x) (DF_TyArgs df) = None"
    "first_duplicate_name (\<lambda>(n, _, _). n) (DF_TmArgs df) = None"
    "\<not> binder_captures env m (DF_TyArgs df)"
    "\<not> (DF_Extern df \<and> DF_Body df \<noteq> None)"
    "elab_fun_signature env elabEnv df = Inr funInfo"
    "fmlookup (TE_Functions env) (DF_Name df) = None"
    "\<not> term_name_in_scope env (DF_Name df)"
    "elab_fun_contracts_for env elabEnv df funInfo = Inr funInfo'"
    "elab_fun_body
       (tyenv_add_function (DF_Name df) funInfo' env)
       (if DF_ReturnType df = None
        then elabEnv \<lparr> EE_VoidFunctions :=
               finsert (DF_Name df) (EE_VoidFunctions elabEnv) \<rparr>
        else elabEnv)
       df funInfo' = Inr bodyOpt"
    "env' = tyenv_add_function (DF_Name df) funInfo' env"
    "elabEnv' = (if DF_ReturnType df = None
                 then elabEnv \<lparr> EE_VoidFunctions :=
                        finsert (DF_Name df) (EE_VoidFunctions elabEnv) \<rparr>
                 else elabEnv)"
    "m' = (if DF_Extern df \<or> DF_Body df \<noteq> None
           then m \<lparr> CM_TyEnv := tyenv_add_function (DF_Name df) funInfo' (CM_TyEnv m),
                    CM_Functions :=
                      fmupd (DF_Name df)
                            \<lparr> CF_Args = map (\<lambda>(n, _, _). n) (DF_TmArgs df),
                              CF_Body = bodyOpt, CF_Decreases = None \<rparr>
                            (CM_Functions m) \<rparr>
           else m \<lparr> CM_TyEnv := tyenv_add_function (DF_Name df) funInfo'
                                  (CM_TyEnv m) \<rparr>)"
proof -
  \<comment> \<open>Peel the guards and the signature one at a time (auto with the full
      split set loops on this definition).\<close>
  have g1: "first_duplicate_name (\<lambda>x. x) (DF_TyArgs df) = None"
    using ok unfolding elab_function_decl_def Let_def
    by (cases "first_duplicate_name (\<lambda>x. x) (DF_TyArgs df)") auto
  have g2: "first_duplicate_name (\<lambda>(n, _, _). n) (DF_TmArgs df) = None"
    using ok unfolding elab_function_decl_def Let_def
    by (cases "first_duplicate_name (\<lambda>(n, _, _). n) (DF_TmArgs df)") (auto simp: g1)
  have g3: "\<not> binder_captures env m (DF_TyArgs df)"
    using ok unfolding elab_function_decl_def Let_def
    by (cases "binder_captures env m (DF_TyArgs df)") (auto simp: g1 g2)
  have g4: "\<not> (DF_Extern df \<and> DF_Body df \<noteq> None)"
    using ok unfolding elab_function_decl_def Let_def
    by (cases "DF_Extern df \<and> DF_Body df \<noteq> None") (auto simp: g1 g2 g3)
  \<comment> \<open>The same guard in the simplifier's normal form for the body option
      ("\<noteq> None" normalizes to an existential, so g4 itself does not fire as
      a rewrite on the normalized elaborator equation).\<close>
  have g4': "\<not> (DF_Extern df \<and> (\<exists>y. DF_Body df = Some y))"
    using g4 by simp
  \<comment> \<open>A ghost function has no extern name.\<close>
  have g6: "\<not> (DF_Ghost df = Ghost \<and> DF_ExternName df \<noteq> None)"
  proof
    assume "DF_Ghost df = Ghost \<and> DF_ExternName df \<noteq> None"
    then obtain s where gh: "DF_Ghost df = Ghost" and en: "DF_ExternName df = Some s"
      by auto
    from ok show False
      unfolding elab_function_decl_def Let_def
      by (simp add: g1 g2 g3 g4' gh en)
  qed
  \<comment> \<open>The same guard in the simplifier's normal form (cf. g4').\<close>
  have g6': "\<not> (DF_Ghost df = Ghost \<and> (\<exists>y. DF_ExternName df = Some y))"
    using g6 by simp
  from ok obtain funInfo where
    sig: "elab_fun_signature env elabEnv df = Inr funInfo"
    unfolding elab_function_decl_def Let_def
    by (cases "elab_fun_signature env elabEnv df") (auto simp: g1 g2 g3 g4 g4' g6')
  show thesis
  proof (cases "fmlookup (TE_Functions env) (DF_Name df)")
    case (Some declInfo)
    \<comment> \<open>Peel the define-branch guards one at a time as well: discharging them
        all in one auto with if-splits blows up on this definition.\<close>
    have isdef: "DF_Extern df \<or> DF_Body df \<noteq> None"
      using ok unfolding elab_function_decl_def Let_def
      by (cases "DF_Extern df \<or> DF_Body df \<noteq> None")
         (auto simp: g1 g2 g3 g4 g4' g6' sig Some)
    have nd: "DF_Name df |\<notin>| fmdom (CM_Functions m)"
      using ok isdef unfolding elab_function_decl_def Let_def
      by (cases "DF_Name df |\<in>| fmdom (CM_Functions m)")
         (auto simp: g1 g2 g3 g4 g4' g6' sig Some)
    have ngc: "DF_Name df |\<notin>| EE_GhostConstants elabEnv"
      using ok isdef unfolding elab_function_decl_def Let_def
      by (cases "DF_Name df |\<in>| EE_GhostConstants elabEnv")
         (auto simp: g1 g2 g3 g4 g4' g6' sig Some nd)
    have fi_eq: "funInfo = declInfo \<lparr> FI_Requires := [], FI_Ensures := [] \<rparr>"
      using ok isdef unfolding elab_function_decl_def Let_def
      by (cases "funInfo = declInfo \<lparr> FI_Requires := [], FI_Ensures := [] \<rparr>")
         (auto simp: g1 g2 g3 g4 g4' g6' sig Some nd ngc)
    have vd: "(DF_Name df |\<in>| EE_VoidFunctions elabEnv) = (DF_ReturnType df = None)"
      using ok isdef unfolding elab_function_decl_def Let_def
      by (cases "(DF_Name df |\<in>| EE_VoidFunctions elabEnv) = (DF_ReturnType df = None)")
         (auto simp: g1 g2 g3 g4 g4' g6' sig Some nd ngc fi_eq)
    from ok isdef obtain ci where
      elabC: "elab_fun_contracts_for env elabEnv df declInfo = Inr ci"
      unfolding elab_function_decl_def Let_def
      by (cases "elab_fun_contracts_for env elabEnv df declInfo")
         (auto simp: g1 g2 g3 g4 g4' g6' sig Some nd ngc fi_eq vd)
    have ctr: "fun_contracts_well_typed env declInfo"
      using ok isdef unfolding elab_function_decl_def Let_def
      by (cases "fun_contracts_well_typed env declInfo")
         (auto simp: g1 g2 g3 g4 g4' g6' sig Some nd ngc fi_eq vd elabC)
    from ok isdef obtain bodyOpt where
      elabB: "elab_fun_body env elabEnv df declInfo = Inr bodyOpt" and
      eq1: "env' = env" and
      eq2: "elabEnv' = elabEnv" and
      eq3: "m' = m \<lparr> CM_Functions :=
                       fmupd (DF_Name df)
                             \<lparr> CF_Args = map (\<lambda>(n, _, _). n) (DF_TmArgs df),
                               CF_Body = bodyOpt, CF_Decreases = None \<rparr>
                             (CM_Functions m) \<rparr>"
      unfolding elab_function_decl_def Let_def
      by (cases "elab_fun_body env elabEnv df declInfo")
         (auto simp: g1 g2 g3 g4 g4' g6' sig Some nd ngc fi_eq vd elabC ctr)
    show thesis
      by (rule Define[OF g1 g2 g3 g4 sig Some fi_eq isdef nd vd ctr elabB eq1 eq2 eq3])
  next
    case None
    have notin: "\<not> term_name_in_scope env (DF_Name df)"
      using ok unfolding elab_function_decl_def Let_def
      by (cases "term_name_in_scope env (DF_Name df)")
         (auto simp: g1 g2 g3 g4 g4' g6' sig None)
    from ok obtain funInfo' where
      elabC: "elab_fun_contracts_for env elabEnv df funInfo = Inr funInfo'"
      unfolding elab_function_decl_def Let_def
      by (cases "elab_fun_contracts_for env elabEnv df funInfo")
         (auto simp: g1 g2 g3 g4 g4' g6' sig None notin)
    let ?env1 = "tyenv_add_function (DF_Name df) funInfo' env"
    let ?ee1 = "(if DF_ReturnType df = None
                 then elabEnv \<lparr> EE_VoidFunctions :=
                        finsert (DF_Name df) (EE_VoidFunctions elabEnv) \<rparr>
                 else elabEnv)"
    from ok obtain bodyOpt where
      elabB: "elab_fun_body ?env1 ?ee1 df funInfo' = Inr bodyOpt" and
      eq1: "env' = ?env1" and
      eq2: "elabEnv' = ?ee1" and
      eq3: "m' = (if DF_Extern df \<or> DF_Body df \<noteq> None
                  then m \<lparr> CM_TyEnv := tyenv_add_function (DF_Name df) funInfo'
                                         (CM_TyEnv m),
                           CM_Functions :=
                             fmupd (DF_Name df)
                                   \<lparr> CF_Args = map (\<lambda>(n, _, _). n) (DF_TmArgs df),
                                     CF_Body = bodyOpt, CF_Decreases = None \<rparr>
                                   (CM_Functions m) \<rparr>
                  else m \<lparr> CM_TyEnv := tyenv_add_function (DF_Name df) funInfo'
                                         (CM_TyEnv m) \<rparr>)"
      unfolding elab_function_decl_def Let_def
      by (cases "elab_fun_body ?env1 ?ee1 df funInfo'")
         (auto simp: g1 g2 g3 g4 g4' g6' sig None notin elabC)
    show thesis
      by (rule Declare[OF g1 g2 g3 g4 sig None notin elabC elabB eq1 eq2 eq3])
  qed
qed

(* The branches of elab_function_decl, dispatched to the step lemmas:
   declare-only, declare-and-define, and define-previously-declared. *)
lemma elab_function_decl_invariant:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and fresh: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (DF_TyArgs df)"
      and elab: "elab_function_decl env elabEnv m df = Inr (env', elabEnv', m')"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env' elabEnv' m'"
proof -
  let ?name = "DF_Name df"
  let ?paramNames = "map (\<lambda>(n, _, _). n) (DF_TmArgs df)"
  have wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have rtv_sub: "TE_RuntimeTypeVars env |\<subseteq>| TE_TypeVars env"
    using wf unfolding tyenv_well_formed_def tyenv_runtime_tyvars_subset_def by blast
  have abs_rtv: "TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env
               = TE_RuntimeTypeVars env"
    unfolding abs_tv by (rule inf_absorb2[OF rtv_sub])
  \<comment> \<open>The guard facts and the elaborated signature, common to both cases of
      the elimination rule.\<close>
  from elab obtain funInfo where
    g1: "first_duplicate_name (\<lambda>x. x) (DF_TyArgs df) = None" and
    g2: "first_duplicate_name (\<lambda>(n, _, _). n) (DF_TmArgs df) = None" and
    g3: "\<not> binder_captures env m (DF_TyArgs df)" and
    sig: "elab_fun_signature env elabEnv df = Inr funInfo"
    by (cases rule: elab_function_decl_Inr_elim) blast+
  \<comment> \<open>Signature facts, and their module-scope (TE_AbstractTypes) forms.\<close>
  have td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
    using eewf unfolding elabenv_well_formed_def by blast
  note sigc = elab_fun_signature_correct[OF wf td sig]
  have len_pn: "length ?paramNames = length (FI_TmArgs funInfo)"
    by (simp add: sigc(4))
  have dst_pn: "distinct ?paramNames"
    using first_duplicate_name_None_implies_distinct[OF g2] .
  have dist_fi: "distinct (FI_TyArgs funInfo)"
    using first_duplicate_name_None_implies_distinct[OF g1] by (simp add: sigc(1))
  have fi_fresh: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs funInfo)"
    using fresh by (simp add: sigc(1))
  have bc: "fset_of_list (DF_TyArgs df)
              |\<inter>| (TE_TypeVars env |\<union>| subst_names (CM_TypeSubst m)) = {||}"
    using g3 unfolding binder_captures_def by simp
  have names_sub: "subst_names (CM_TypeSubst m)
                     |\<subseteq>| TE_TypeVars env |\<union>| subst_names (CM_TypeSubst m)"
    by simp
  have fi_cap: "subst_names (CM_TypeSubst m)
                  |\<inter>| fset_of_list (FI_TyArgs funInfo) = {||}"
    using empty_inter_subset[OF bc names_sub] by (simp add: sigc(1) inf_commute)
  have tv_sub: "TE_TypeVars env |\<subseteq>| TE_TypeVars env |\<union>| subst_names (CM_TypeSubst m)"
    by simp
  have fi_abs: "fset_of_list (FI_TyArgs funInfo) |\<inter>| TE_TypeVars env = {||}"
    using empty_inter_subset[OF bc tv_sub] by (simp add: sigc(1))
  have wk_args': "\<forall>ty \<in> fst ` set (FI_TmArgs funInfo).
                    is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list (FI_TyArgs funInfo) \<rparr>) ty"
    using sigc(5) unfolding abs_tv sigc(1) .
  have wk_ret': "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                         |\<union>| fset_of_list (FI_TyArgs funInfo) \<rparr>)
                   (FI_ReturnType funInfo)"
    using sigc(6) unfolding abs_tv sigc(1) .
  have rt_p': "(\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs funInfo) \<longrightarrow>
                  is_runtime_type
                    (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                             |\<union>| fset_of_list (FI_TyArgs funInfo),
                           TE_RuntimeTypeVars :=
                             (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                             |\<union>| fset_of_list (FI_TyArgs funInfo) \<rparr>) ty)
               \<and> is_runtime_type
                   (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                            |\<union>| fset_of_list (FI_TyArgs funInfo),
                          TE_RuntimeTypeVars :=
                            (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                            |\<union>| fset_of_list (FI_TyArgs funInfo) \<rparr>)
                   (FI_ReturnType funInfo)"
    if ng: "FI_Ghost funInfo = NotGhost"
  proof -
    have ng_df: "DF_Ghost df = NotGhost" using ng sigc(2) by simp
    show ?thesis
      using sigc(7)[OF ng_df] unfolding abs_tv inf_absorb2[OF rtv_sub] sigc(1) .
  qed
  have ret_cp': "FI_Ghost funInfo = NotGhost \<Longrightarrow> is_complete_type (FI_ReturnType funInfo)"
    using sigc(9) sigc(2) by simp
  \<comment> \<open>Dispatch on whether the function is already declared.\<close>
  from elab show ?thesis
  proof (cases rule: elab_function_decl_Inr_elim)
    case (Define funInfo2 declInfo bodyOpt)
    \<comment> \<open>Definition of a previously-declared function: only CM_Functions
        changes, and the guards force the elaborated signature to coincide
        with the declared one (up to the contract fields, which the
        declaration keeps). The declaration's contracts were re-checked.\<close>
    have fi: "funInfo2 = funInfo" using Define(5) sig by simp
    have fi_eq: "funInfo = declInfo \<lparr> FI_Requires := [], FI_Ensures := [] \<rparr>"
      using Define(7) fi by simp
    note lk = Define(6)
    have tyargs_d: "FI_TyArgs declInfo = DF_TyArgs df"
      using sigc(1) by (simp add: fi_eq)
    have ghost_d: "FI_Ghost declInfo = DF_Ghost df"
      using sigc(2) by (simp add: fi_eq)
    have len_d: "length ?paramNames = length (FI_TmArgs declInfo)"
      using len_pn by (simp add: fi_eq)
    have void_d: "DF_ReturnType df = None \<Longrightarrow> FI_ReturnType declInfo = CoreTy_Record []"
      using sigc(8) by (simp add: fi_eq)
    have body_ok: "case bodyOpt of
                     None \<Rightarrow> True
                   | Some coreBody \<Rightarrow>
                       core_statement_list_type
                         (module_body_env_for env ?paramNames declInfo)
                         (FI_Ghost declInfo) coreBody \<noteq> None"
      by (rule elab_fun_body_correct[OF inv lk tyargs_d ghost_d len_d void_d Define(12)])
    have "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv
            (m \<lparr> CM_Functions := fmupd ?name \<lparr> CF_Args = ?paramNames,
                                                CF_Body = bodyOpt, CF_Decreases = None \<rparr>
                                       (CM_Functions m) \<rparr>)"
      by (rule elab_decls_invariant_define_function
                 [OF inv lk len_d dst_pn body_ok Define(11)])
    then show ?thesis using Define(13) Define(14) Define(15) by simp
  next
    case (Declare funInfo2 funInfo' bodyOpt)
    \<comment> \<open>Fresh declaration: elaborate the contracts (giving the final FunInfo),
        add the function to the state env and the module's own type env, then
        (for a definition) record the body.\<close>
    have fi: "funInfo2 = funInfo" using Declare(5) sig by simp
    note notin = Declare(7)
    have elabC: "elab_fun_contracts_for env elabEnv df funInfo = Inr funInfo'"
      using Declare(8) fi by simp
    note cfc = elab_fun_contracts_for_correct
                 [OF inv sigc(1) sigc(8) fi_fresh wk_args' wk_ret' rt_p' ret_cp' elabC]
    obtain reqs enss where
      fi'_eq: "funInfo' = funInfo \<lparr> FI_Requires := reqs, FI_Ensures := enss \<rparr>"
      using cfc(1) by blast
    \<comment> \<open>The final FunInfo differs from the elaborated signature only in its
        contract fields, so the signature facts carry over.\<close>
    have fields: "FI_TyArgs funInfo' = FI_TyArgs funInfo"
                 "FI_TmArgs funInfo' = FI_TmArgs funInfo"
                 "FI_ReturnType funInfo' = FI_ReturnType funInfo"
                 "FI_Ghost funInfo' = FI_Ghost funInfo"
                 "FI_Impure funInfo' = FI_Impure funInfo"
      by (simp_all add: fi'_eq)
    have fi_cap'': "subst_names (CM_TypeSubst m)
                      |\<inter>| fset_of_list (FI_TyArgs funInfo') = {||}"
      using fi_cap unfolding fields .
    have fi_abs'': "fset_of_list (FI_TyArgs funInfo') |\<inter>| TE_TypeVars env = {||}"
      using fi_abs unfolding fields .
    have fi_fresh'': "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs funInfo')"
      using fi_fresh unfolding fields .
    have dist_fi'': "distinct (FI_TyArgs funInfo')"
      using dist_fi unfolding fields .
    have wk_args'': "\<forall>ty \<in> fst ` set (FI_TmArgs funInfo').
                       is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                               |\<union>| fset_of_list (FI_TyArgs funInfo') \<rparr>) ty"
      using wk_args' unfolding fields .
    have wk_ret'': "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list (FI_TyArgs funInfo') \<rparr>)
                      (FI_ReturnType funInfo')"
      using wk_ret' unfolding fields .
    have rt_p'': "(\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs funInfo') \<longrightarrow>
                     is_runtime_type
                       (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                |\<union>| fset_of_list (FI_TyArgs funInfo'),
                              TE_RuntimeTypeVars :=
                                (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                |\<union>| fset_of_list (FI_TyArgs funInfo') \<rparr>) ty)
                  \<and> is_runtime_type
                      (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                               |\<union>| fset_of_list (FI_TyArgs funInfo'),
                             TE_RuntimeTypeVars :=
                               (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                               |\<union>| fset_of_list (FI_TyArgs funInfo') \<rparr>)
                      (FI_ReturnType funInfo')"
      if ng: "FI_Ghost funInfo' = NotGhost"
    proof -
      have ng0: "FI_Ghost funInfo = NotGhost" using ng unfolding fields .
      from rt_p'[OF ng0] show ?thesis unfolding fields .
    qed
    have ret_cp'': "FI_Ghost funInfo' = NotGhost \<Longrightarrow> is_complete_type (FI_ReturnType funInfo')"
      using ret_cp' by (simp add: fields)
    have ctr_tv'': "\<forall>tm \<in> set (FI_Requires funInfo') \<union> set (FI_Ensures funInfo').
                      core_term_free_tyvars tm
                        \<subseteq> fset (TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs funInfo'))"
      using cfc(3) unfolding fields .
    have tyargs'': "FI_TyArgs funInfo' = DF_TyArgs df"
      using sigc(1) unfolding fields .
    have ghost'': "FI_Ghost funInfo' = DF_Ghost df"
      using sigc(2) unfolding fields .
    have len'': "length ?paramNames = length (FI_TmArgs funInfo')"
      using len_pn unfolding fields .
    have void'': "DF_ReturnType df = None \<Longrightarrow> FI_ReturnType funInfo' = CoreTy_Record []"
      using sigc(8) by (simp add: fields)
    let ?env1 = "tyenv_add_function ?name funInfo' env"
    let ?ee1 = "(if DF_ReturnType df = None
                 then elabEnv \<lparr> EE_VoidFunctions :=
                        finsert ?name (EE_VoidFunctions elabEnv) \<rparr>
                 else elabEnv)"
    let ?m1 = "m \<lparr> CM_TyEnv := tyenv_add_function ?name funInfo' (CM_TyEnv m) \<rparr>"
    have elabB: "elab_fun_body ?env1 ?ee1 df funInfo' = Inr bodyOpt"
      using Declare(9) .
    have inv1: "elab_decls_invariant env0 ownAbstract ctxGlobals ?env1 elabEnv ?m1"
      by (rule elab_decls_invariant_add_function
                 [OF inv notin fi_cap'' fi_abs'' fi_fresh'' dist_fi'' wk_args'' wk_ret'' rt_p''
                     ret_cp'' ctr_tv''])
    \<comment> \<open>The contracts stay well-typed once the function is in the env.\<close>
    have fresh_fn: "?name |\<notin>| fmdom (TE_Functions env)"
      using notin unfolding term_name_in_scope_def by blast
    have ctr1: "fun_contracts_well_typed ?env1 funInfo'"
    proof (rule fun_contracts_well_typed_tyenv_extends[OF cfc(2)])
      show "tyenv_extends env ?env1"
        using tyenv_extends_add_function[OF fresh_fn] .
      show "tyenv_ctors_consistent env"
        using wf unfolding tyenv_well_formed_def by blast
      show "TE_AbstractTypes ?env1 = TE_AbstractTypes env"
        by (simp add: tyenv_add_function_def)
      have "TE_AbstractTypes env |\<subseteq>| TE_TypeVars env"
        using wf unfolding tyenv_well_formed_def tyenv_abstract_types_subset_def by blast
      then show "fset_of_list (FI_TyArgs funInfo') |\<inter>| TE_AbstractTypes env = {||}"
        by (rule empty_inter_subset[OF fi_abs''])
    qed
    have ee_td: "EE_Typedefs ?ee1 = EE_Typedefs elabEnv"
      by (cases "DF_ReturnType df = None") simp_all
    have ee_vc: "EE_NullaryDataCtors ?ee1 = EE_NullaryDataCtors elabEnv"
      by (cases "DF_ReturnType df = None") simp_all
    have ee_vd: "EE_CurrentFunctionVoid ?ee1 = EE_CurrentFunctionVoid elabEnv"
      by (cases "DF_ReturnType df = None") simp_all
    have ee_gc: "EE_GhostConstants ?ee1 = EE_GhostConstants elabEnv"
      by (cases "DF_ReturnType df = None") simp_all
    have inv2: "elab_decls_invariant env0 ownAbstract ctxGlobals ?env1 ?ee1 ?m1"
      by (rule elab_decls_invariant_ee_cong[OF inv1 ee_td ee_vc ee_vd ee_gc])
    have lk1: "fmlookup (TE_Functions ?env1) ?name = Some funInfo'"
      by (simp add: tyenv_add_function_def)
    have body_ok: "case bodyOpt of
                     None \<Rightarrow> True
                   | Some coreBody \<Rightarrow>
                       core_statement_list_type
                         (module_body_env_for ?env1 ?paramNames funInfo')
                         (FI_Ghost funInfo') coreBody \<noteq> None"
      by (rule elab_fun_body_correct[OF inv2 lk1 tyargs'' ghost'' len'' void'' elabB])
    show ?thesis
    proof (cases "DF_Extern df \<or> DF_Body df \<noteq> None")
      case True
      have "elab_decls_invariant env0 ownAbstract ctxGlobals ?env1 ?ee1
              (?m1 \<lparr> CM_Functions := fmupd ?name \<lparr> CF_Args = ?paramNames,
                                                    CF_Body = bodyOpt, CF_Decreases = None \<rparr>
                                           (CM_Functions ?m1) \<rparr>)"
        by (rule elab_decls_invariant_define_function
                   [OF inv2 lk1 len'' dst_pn body_ok ctr1])
      then show ?thesis using Declare(10) Declare(11) Declare(12) True by simp
    next
      case False
      then show ?thesis using inv2 Declare(10) Declare(11) Declare(12) by simp
    qed
  qed
qed

(* ---- Ghost constants (desugared to nullary ghost functions) ---- *)

(* The elimination rule for elab_const_decl success on a GHOST constant: one
   case per branch (declaration only; definition of a previously-declared
   ghost constant; declare-and-define with inferred type; declare-and-define
   with annotated type). Mirrors elab_const_decl_Inr_elim; the "previously
   declared" test is EE_GhostConstants membership (via the CEO_LookupDecl of
   ghost_const_ops). *)
lemma elab_const_decl_ghost_Inr_elim:
  assumes ok: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
      and g: "DC_Ghost dc = Ghost"
  obtains (DeclOnly) ty coreTy where
    "DC_Value dc = None"
    "\<not> term_name_in_scope env (DC_Name dc)"
    "DC_Type dc = Some ty"
    "elab_type env elabEnv Ghost ty = Inr coreTy"
    "env' = tyenv_add_function (DC_Name dc) (ghost_const_fun_info coreTy) env"
    "elabEnv' = elabEnv \<lparr> EE_GhostConstants :=
                    finsert (DC_Name dc) (EE_GhostConstants elabEnv) \<rparr>"
    "m' = m \<lparr> CM_TyEnv := tyenv_add_function (DC_Name dc)
                            (ghost_const_fun_info coreTy) (CM_TyEnv m) \<rparr>"
  | (DefineDeclared) rhs declInfo finalTm where
    "DC_Value dc = Some rhs"
    "DC_Name dc |\<in>| EE_GhostConstants elabEnv"
    "fmlookup (TE_Functions env) (DC_Name dc) = Some declInfo"
    "DC_Name dc |\<notin>| fmdom (CM_Functions m)"
    "elab_const_rhs env elabEnv Ghost (DC_Location dc) (FI_ReturnType declInfo) rhs
       = Inr finalTm"
    "env' = env"
    "elabEnv' = elabEnv"
    "m' = m \<lparr> CM_Functions := fmupd (DC_Name dc) (ghost_const_fun finalTm)
                                    (CM_Functions m) \<rparr>"
  | (InferDefine) rhs finalTm declTy where
    "DC_Value dc = Some rhs"
    "DC_Name dc |\<notin>| EE_GhostConstants elabEnv"
    "DC_Type dc = None"
    "\<not> term_name_in_scope env (DC_Name dc)"
    "elab_const_rhs_infer env elabEnv Ghost (DC_Location dc) rhs
       = Inr (finalTm, declTy)"
    "env' = tyenv_add_function (DC_Name dc) (ghost_const_fun_info declTy) env"
    "elabEnv' = elabEnv \<lparr> EE_GhostConstants :=
                    finsert (DC_Name dc) (EE_GhostConstants elabEnv) \<rparr>"
    "m' = m \<lparr> CM_TyEnv := tyenv_add_function (DC_Name dc)
                            (ghost_const_fun_info declTy) (CM_TyEnv m),
              CM_Functions := fmupd (DC_Name dc) (ghost_const_fun finalTm)
                                    (CM_Functions m) \<rparr>"
  | (AnnotDefine) rhs ty declTy finalTm where
    "DC_Value dc = Some rhs"
    "DC_Name dc |\<notin>| EE_GhostConstants elabEnv"
    "DC_Type dc = Some ty"
    "\<not> term_name_in_scope env (DC_Name dc)"
    "elab_type env elabEnv Ghost ty = Inr declTy"
    "elab_const_rhs env elabEnv Ghost (DC_Location dc) declTy rhs = Inr finalTm"
    "env' = tyenv_add_function (DC_Name dc) (ghost_const_fun_info declTy) env"
    "elabEnv' = elabEnv \<lparr> EE_GhostConstants :=
                    finsert (DC_Name dc) (EE_GhostConstants elabEnv) \<rparr>"
    "m' = m \<lparr> CM_TyEnv := tyenv_add_function (DC_Name dc)
                            (ghost_const_fun_info declTy) (CM_TyEnv m),
              CM_Functions := fmupd (DC_Name dc) (ghost_const_fun finalTm)
                                    (CM_Functions m) \<rparr>"
proof (cases "DC_Value dc")
  case None
  from ok have A:
    "elab_const_declare_only ghost_const_ops Ghost env elabEnv m
       (DC_Location dc) (DC_Name dc) (DC_Type dc) = Inr (env', elabEnv', m')"
    unfolding elab_const_decl_def Let_def by (simp add: None g)
  from A obtain ty coreTy where
    notin: "\<not> term_name_in_scope env (DC_Name dc)" and
    dty: "DC_Type dc = Some ty" and
    ety: "elab_type env elabEnv Ghost ty = Inr coreTy" and
    res: "CEO_Declare ghost_const_ops (DC_Name dc) coreTy env elabEnv m
            = (env', elabEnv', m')"
    by (rule elab_const_declare_only_Inr_elim)
  have env'_eq: "env' = tyenv_add_function (DC_Name dc) (ghost_const_fun_info coreTy) env"
   and ee'_eq: "elabEnv' = elabEnv \<lparr> EE_GhostConstants :=
                    finsert (DC_Name dc) (EE_GhostConstants elabEnv) \<rparr>"
   and m'_eq: "m' = m \<lparr> CM_TyEnv := tyenv_add_function (DC_Name dc)
                          (ghost_const_fun_info coreTy) (CM_TyEnv m) \<rparr>"
    using res by (auto simp: ghost_const_ops_def Let_def)
  show thesis
    by (rule DeclOnly[OF None notin dty ety env'_eq ee'_eq m'_eq])
next
  case (Some rhs)
  \<comment> \<open>The ghostness-agreement guard must have passed\<close>
  have notGV: "DC_Name dc |\<notin>| fmdom (TE_GlobalVars env)"
    using ok unfolding elab_const_decl_def Let_def
    by (auto simp: Some g split: if_splits)
  show thesis
  proof (cases "DC_Name dc |\<in>| EE_GhostConstants elabEnv")
    case memb: True
    show thesis
    proof (cases "fmlookup (TE_Functions env) (DC_Name dc)")
      case lkNone: None
      have False
        using ok unfolding elab_const_decl_def Let_def
        by (simp add: Some g memb lkNone notGV ghost_const_ops_def)
      then show thesis ..
    next
      case lkSome: (Some declInfo)
      from ok have C:
        "elab_const_define_declared ghost_const_ops Ghost env elabEnv m
           (DC_Location dc) (DC_Name dc) (FI_ReturnType declInfo) (DC_Type dc) rhs
         = Inr (env', elabEnv', m')"
        unfolding elab_const_decl_def Let_def
        by (simp add: Some g memb lkSome notGV ghost_const_ops_def)
      from C obtain finalTm m2 where
        ndef: "\<not> CEO_AlreadyDefined ghost_const_ops (DC_Name dc) m" and
        rhs_ok: "elab_const_rhs env elabEnv Ghost (DC_Location dc)
                   (FI_ReturnType declInfo) rhs = Inr finalTm" and
        def_ok: "CEO_Define ghost_const_ops (DC_Location dc) (DC_Name dc) finalTm m
                   = Inr m2" and
        env'_eq: "env' = env" and ee'_eq: "elabEnv' = elabEnv" and m2_eq: "m' = m2"
        by (rule elab_const_define_declared_Inr_elim)
      have nd: "DC_Name dc |\<notin>| fmdom (CM_Functions m)"
        using ndef by (simp add: ghost_const_ops_def)
      have m'_eq: "m' = m \<lparr> CM_Functions := fmupd (DC_Name dc) (ghost_const_fun finalTm)
                                                  (CM_Functions m) \<rparr>"
        using m2_eq def_ok by (simp add: ghost_const_ops_def)
      show thesis
        by (rule DefineDeclared[OF Some memb lkSome nd rhs_ok env'_eq ee'_eq m'_eq])
    qed
  next
    case nmemb: False
    from ok have D:
      "elab_const_declare_and_define ghost_const_ops Ghost env elabEnv m
         (DC_Location dc) (DC_Name dc) (DC_Type dc) rhs = Inr (env', elabEnv', m')"
      unfolding elab_const_decl_def Let_def
      by (simp add: Some g nmemb notGV ghost_const_ops_def)
    from D obtain finalTm declTy env1 elabEnv1 m1 m2 where
      notin: "\<not> term_name_in_scope env (DC_Name dc)" and
      annot_ok: "elab_const_rhs_annot env elabEnv Ghost (DC_Location dc)
                   (DC_Type dc) rhs = Inr (finalTm, declTy)" and
      decl_eq: "CEO_Declare ghost_const_ops (DC_Name dc) declTy env elabEnv m
                  = (env1, elabEnv1, m1)" and
      def_ok: "CEO_Define ghost_const_ops (DC_Location dc) (DC_Name dc) finalTm m1
                 = Inr m2" and
      env'_eq1: "env' = env1" and ee'_eq1: "elabEnv' = elabEnv1" and m'_eq1: "m' = m2"
      by (rule elab_const_declare_and_define_Inr_elim)
    have env1_eq: "env1 = tyenv_add_function (DC_Name dc)
                            (ghost_const_fun_info declTy) env"
     and ee1_eq: "elabEnv1 = elabEnv \<lparr> EE_GhostConstants :=
                      finsert (DC_Name dc) (EE_GhostConstants elabEnv) \<rparr>"
     and m1_eq: "m1 = m \<lparr> CM_TyEnv := tyenv_add_function (DC_Name dc)
                            (ghost_const_fun_info declTy) (CM_TyEnv m) \<rparr>"
      using decl_eq by (auto simp: ghost_const_ops_def Let_def)
    have env'_eq: "env' = tyenv_add_function (DC_Name dc)
                            (ghost_const_fun_info declTy) env"
      using env'_eq1 env1_eq by simp
    have ee'_eq: "elabEnv' = elabEnv \<lparr> EE_GhostConstants :=
                      finsert (DC_Name dc) (EE_GhostConstants elabEnv) \<rparr>"
      using ee'_eq1 ee1_eq by simp
    have m'_eq: "m' = m \<lparr> CM_TyEnv := tyenv_add_function (DC_Name dc)
                            (ghost_const_fun_info declTy) (CM_TyEnv m),
                          CM_Functions := fmupd (DC_Name dc) (ghost_const_fun finalTm)
                                                (CM_Functions m) \<rparr>"
      using m'_eq1 def_ok m1_eq by (simp add: ghost_const_ops_def)
    show thesis
    proof (cases "DC_Type dc")
      case tyNone: None
      have infer_ok: "elab_const_rhs_infer env elabEnv Ghost (DC_Location dc) rhs
                        = Inr (finalTm, declTy)"
        using annot_ok tyNone unfolding elab_const_rhs_annot_def by simp
      show thesis
        by (rule InferDefine[OF Some nmemb tyNone notin infer_ok
                                env'_eq ee'_eq m'_eq])
    next
      case tySome: (Some ty)
      obtain declTy0 where
        ety0: "elab_type env elabEnv Ghost ty = Inr declTy0"
        using annot_ok tySome unfolding elab_const_rhs_annot_def
        by (cases "elab_type env elabEnv Ghost ty") auto
      obtain finalTm0 where
        rhs0: "elab_const_rhs env elabEnv Ghost (DC_Location dc) declTy0 rhs
                 = Inr finalTm0"
        using annot_ok tySome ety0 unfolding elab_const_rhs_annot_def
        by (cases "elab_const_rhs env elabEnv Ghost (DC_Location dc) declTy0 rhs") auto
      have both: "declTy0 = declTy \<and> finalTm0 = finalTm"
        using annot_ok tySome ety0 rhs0 unfolding elab_const_rhs_annot_def by simp
      have ety: "elab_type env elabEnv Ghost ty = Inr declTy"
       and rhs_ok: "elab_const_rhs env elabEnv Ghost (DC_Location dc) declTy rhs
                      = Inr finalTm"
        using ety0 rhs0 both by auto
      show thesis
        by (rule AnnotDefine[OF Some nmemb tySome notin ety rhs_ok
                                env'_eq ee'_eq m'_eq])
    qed
  qed
qed

(* The desugared ghost constant's body typechecks: `return tm` in the nullary
   ghost body env. At module scope, that body env agrees with env on every
   field core_term_type reads (the locals it clears are already empty), so the
   initializer's typing transfers directly and the Return rule closes the
   statement. This is the "functions obligation" that replaces the old
   ghost-globals obligation. *)
lemma ghost_const_body_typechecks:
  assumes wf: "tyenv_well_formed env"
      and scope: "tyenv_module_scope env"
      and typed: "core_term_type env Ghost tm = Some ty"
  shows "core_statement_list_type
           (module_body_env_for env [] (ghost_const_fun_info ty))
           Ghost [CoreStmt_Return tm] \<noteq> None"
proof -
  let ?be = "module_body_env_for env [] (ghost_const_fun_info ty)"
  have rtv_sub: "TE_RuntimeTypeVars env |\<subseteq>| TE_TypeVars env"
    using wf unfolding tyenv_well_formed_def tyenv_runtime_tyvars_subset_def by blast
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope unfolding tyenv_module_scope_def by blast
  have rtv_eq: "TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env
                  = TE_RuntimeTypeVars env"
    unfolding abs_tv by (rule inf_absorb2[OF rtv_sub])
  have typed_be: "core_term_type ?be Ghost tm = Some ty"
  proof -
    have "core_term_type ?be Ghost tm = core_term_type env Ghost tm"
      by (rule core_term_type_cong_env)
         (use scope rtv_eq abs_tv
          in \<open>simp_all add: module_body_env_for_def ghost_const_fun_info_def
                            tyenv_module_scope_def funion_fempty_right\<close>)
    then show ?thesis using typed by simp
  qed
  \<comment> \<open>Discharge the Return rule's guard via the body env's field values (fed to
     simp as oriented field facts - a whole-statement equation would have its
     own left-hand side rewritten away by the Return equation first).\<close>
  have fg: "TE_FunctionGhost ?be = Ghost"
    by (simp add: module_body_env_for_def ghost_const_fun_info_def)
  have rt: "TE_ReturnType ?be = ty"
    by (simp add: module_body_env_for_def ghost_const_fun_info_def)
  show ?thesis
    by (simp add: fg rt typed_be)
qed

(* Inserting a name into EE_GhostConstants preserves the invariant, provided
   the name has the desugared-ghost-constant FunInfo in the state env (which
   is exactly what the new consistency conjunct demands). Nothing else in the
   invariant reads EE_GhostConstants. *)
lemma elab_decls_invariant_insert_ghost_constant:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and lk: "fmlookup (TE_Functions env) name = Some (ghost_const_fun_info retTy)"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env
           (elabEnv \<lparr> EE_GhostConstants := finsert name (EE_GhostConstants elabEnv) \<rparr>) m"
proof -
  let ?ee' = "elabEnv \<lparr> EE_GhostConstants := finsert name (EE_GhostConstants elabEnv) \<rparr>"
  have eewf: "elabenv_well_formed env elabEnv"
    using inv unfolding elab_decls_invariant_def by blast
  have gc': "ghost_constants_consistent env ?ee'"
  proof -
    have gc: "ghost_constants_consistent env elabEnv"
      using eewf unfolding elabenv_well_formed_def by blast
    show ?thesis
      using gc lk
      unfolding ghost_constants_consistent_def ghost_const_fun_info_def
      by auto
  qed
  have eewf': "elabenv_well_formed env ?ee'"
    using eewf gc'
    unfolding elabenv_well_formed_def nullary_data_ctors_consistent_def
              typedefs_well_formed_def
    by simp
  have sbt_eq: "scope_bound_tyvars env ?ee' = scope_bound_tyvars env elabEnv"
    unfolding scope_bound_tyvars_def by simp
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and own_disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and wf: "tyenv_well_formed env"
   and swk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and tsc: "typesubst_complete (CM_TypeSubst m)"
   and dom_own: "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract"
   and dom_td: "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)"
   and cap_env: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and mv_fn: "\<forall>fname info. fmlookup (TE_Functions env) fname = Some info \<longrightarrow>
                 list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
   and cgwt: "module_globals_well_typed env ctxGlobals"
   and gwt: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
   and fwt: "module_functions_well_typed env (CM_Functions (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+
  show ?thesis
    unfolding elab_decls_invariant_def
  proof (intro conjI)
    show "elab_context_ok env0 ownAbstract" using ctx .
    show "env = module_context_env env0 m" using env_eq .
    show "core_module_invariant m" using minv .
    show "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}" using own_disj .
    show "tyenv_well_formed env" using wf .
    show "elabenv_well_formed env ?ee'" using eewf' .
    show "typesubst_well_kinded env (CM_TypeSubst m)" using swk .
    show "typesubst_complete (CM_TypeSubst m)" using tsc .
    show "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract" using dom_own .
    show "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs ?ee')" using dom_td by simp
    show "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env ?ee' = {||}"
      using cap_env sbt_eq by simp
    show "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0" using mv_tv .
    show "\<forall>fname info. fmlookup (TE_Functions env) fname = Some info \<longrightarrow>
            list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)" using mv_fn .
    show "module_globals_well_typed env ctxGlobals" using cgwt .
    show "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
      using gwt .
    show "module_functions_well_typed env (CM_Functions (normalize_module m))"
      using fwt .
  qed
qed

(* Step 1 for ghost constants: declaring a fresh ghost constant - i.e. adding
   its nullary ghost FunInfo to the state env and the module's own env, and
   recording the name in EE_GhostConstants. Specializes
   elab_decls_invariant_add_function (all the type-parameter side conditions
   are trivial for a nullary signature). *)
lemma elab_decls_invariant_add_ghost_const:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and notin: "\<not> term_name_in_scope env name"
      and wk: "is_well_kinded env coreTy"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals
           (tyenv_add_function name (ghost_const_fun_info coreTy) env)
           (elabEnv \<lparr> EE_GhostConstants := finsert name (EE_GhostConstants elabEnv) \<rparr>)
           (m \<lparr> CM_TyEnv := tyenv_add_function name (ghost_const_fun_info coreTy)
                              (CM_TyEnv m) \<rparr>)"
proof -
  let ?info = "ghost_const_fun_info coreTy"
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have fi_cap: "subst_names (CM_TypeSubst m) |\<inter>| fset_of_list (FI_TyArgs ?info) = {||}"
    by (simp add: ghost_const_fun_info_def)
  have fi_abs: "fset_of_list (FI_TyArgs ?info) |\<inter>| TE_TypeVars env = {||}"
    by (simp add: ghost_const_fun_info_def)
  have fi_fresh: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs ?info)"
    by (simp add: ghost_const_fun_info_def)
  have dist_fi: "distinct (FI_TyArgs ?info)"
    by (simp add: ghost_const_fun_info_def)
  have wk_args: "\<forall>ty \<in> fst ` set (FI_TmArgs ?info).
                   is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                           |\<union>| fset_of_list (FI_TyArgs ?info) \<rparr>) ty"
    by (simp add: ghost_const_fun_info_def)
  have tv_eq: "TE_TypeVars (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                    |\<union>| fset_of_list (FI_TyArgs ?info) \<rparr>)
                 = TE_TypeVars env"
    by (simp add: ghost_const_fun_info_def abs_tv funion_fempty_right)
  have wk_ret: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                        |\<union>| fset_of_list (FI_TyArgs ?info) \<rparr>)
                  (FI_ReturnType ?info)"
  proof -
    have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                  |\<union>| fset_of_list (FI_TyArgs ?info) \<rparr>) coreTy
            = is_well_kinded env coreTy"
      by (rule is_well_kinded_cong_env) (simp_all add: tv_eq)
    then show ?thesis using wk by (simp add: ghost_const_fun_info_def)
  qed
  have rt_p: "FI_Ghost ?info = NotGhost \<Longrightarrow>
                (\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs ?info) \<longrightarrow>
                   is_runtime_type
                     (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                              |\<union>| fset_of_list (FI_TyArgs ?info),
                            TE_RuntimeTypeVars :=
                              (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                              |\<union>| fset_of_list (FI_TyArgs ?info) \<rparr>) ty)
                \<and> is_runtime_type
                    (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                             |\<union>| fset_of_list (FI_TyArgs ?info),
                           TE_RuntimeTypeVars :=
                             (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                             |\<union>| fset_of_list (FI_TyArgs ?info) \<rparr>)
                    (FI_ReturnType ?info)"
    by (simp add: ghost_const_fun_info_def)
  \<comment> \<open>A ghost constant's desugared function is ghost, so the complete-return-type
      condition is vacuous.\<close>
  have ret_cp: "FI_Ghost ?info = NotGhost \<Longrightarrow> is_complete_type (FI_ReturnType ?info)"
    by (simp add: ghost_const_fun_info_def)
  have ctr_tv: "\<forall>tm \<in> set (FI_Requires ?info) \<union> set (FI_Ensures ?info).
                  core_term_free_tyvars tm
                    \<subseteq> fset (TE_AbstractTypes env |\<union>| fset_of_list (FI_TyArgs ?info))"
    by (simp add: ghost_const_fun_info_def)
  have inv1: "elab_decls_invariant env0 ownAbstract ctxGlobals
                (tyenv_add_function name ?info env) elabEnv
                (m \<lparr> CM_TyEnv := tyenv_add_function name ?info (CM_TyEnv m) \<rparr>)"
    by (rule elab_decls_invariant_add_function
               [OF inv notin fi_cap fi_abs fi_fresh dist_fi wk_args wk_ret rt_p ret_cp ctr_tv])
  have lk1: "fmlookup (TE_Functions (tyenv_add_function name ?info env)) name
               = Some ?info"
    by (simp add: tyenv_add_function_def)
  show ?thesis
    by (rule elab_decls_invariant_insert_ghost_constant[OF inv1 lk1])
qed

(* Step 2 for ghost constants: recording the desugared definition (a nullary
   CoreFunction whose body returns the initializer) for an already-declared
   ghost constant. Wraps elab_decls_invariant_define_function; the body
   obligation is ghost_const_body_typechecks. *)
lemma elab_decls_invariant_define_ghost_const:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and lk: "fmlookup (TE_Functions env) name = Some (ghost_const_fun_info declTy)"
      and typed: "core_term_type env Ghost finalTm = Some declTy"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv
           (m \<lparr> CM_Functions := fmupd name (ghost_const_fun finalTm)
                                      (CM_Functions m) \<rparr>)"
proof -
  have wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have len: "length ([] :: string list)
               = length (FI_TmArgs (ghost_const_fun_info declTy))"
    by (simp add: ghost_const_fun_info_def)
  have dst: "distinct ([] :: string list)" by simp
  have body_ok: "case Some [CoreStmt_Return finalTm] of
                   None \<Rightarrow> True
                 | Some coreBody \<Rightarrow>
                     core_statement_list_type
                       (module_body_env_for env [] (ghost_const_fun_info declTy))
                       (FI_Ghost (ghost_const_fun_info declTy)) coreBody \<noteq> None"
    using ghost_const_body_typechecks[OF wf scope_env typed]
    by (simp add: ghost_const_fun_info_def)
  have ctr: "fun_contracts_well_typed env (ghost_const_fun_info declTy)"
    by (rule fun_contracts_well_typed_empty) (simp_all add: ghost_const_fun_info_def)
  show ?thesis
    using elab_decls_invariant_define_function[OF inv lk len dst body_ok ctr]
    by (simp add: ghost_const_fun_def)
qed

(* Declaring and defining a fresh ghost constant in one step (the two
   defining branches without a prior declaration): add_ghost_const followed
   by define_ghost_const, with the rhs typing moved to the extended env. *)
lemma elab_decls_invariant_add_define_ghost_const:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and notin: "\<not> term_name_in_scope env name"
      and wk: "is_well_kinded env declTy"
      and typed: "core_term_type env Ghost finalTm = Some declTy"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals
           (tyenv_add_function name (ghost_const_fun_info declTy) env)
           (elabEnv \<lparr> EE_GhostConstants := finsert name (EE_GhostConstants elabEnv) \<rparr>)
           (m \<lparr> CM_TyEnv := tyenv_add_function name (ghost_const_fun_info declTy) (CM_TyEnv m),
                CM_Functions := fmupd name (ghost_const_fun finalTm) (CM_Functions m) \<rparr>)"
proof -
  let ?env1 = "tyenv_add_function name (ghost_const_fun_info declTy) env"
  let ?ee1 = "elabEnv \<lparr> EE_GhostConstants := finsert name (EE_GhostConstants elabEnv) \<rparr>"
  let ?m1 = "m \<lparr> CM_TyEnv := tyenv_add_function name (ghost_const_fun_info declTy)
                               (CM_TyEnv m) \<rparr>"
  have inv1: "elab_decls_invariant env0 ownAbstract ctxGlobals ?env1 ?ee1 ?m1"
    by (rule elab_decls_invariant_add_ghost_const[OF inv notin wk])
  have wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast
  have fresh_fn: "name |\<notin>| fmdom (TE_Functions env)"
    using notin unfolding term_name_in_scope_def by blast
  have ext: "tyenv_extends env ?env1"
    using tyenv_extends_add_function[OF fresh_fn] .
  have cons: "tyenv_ctors_consistent env"
    using wf unfolding tyenv_well_formed_def by blast
  have typed1: "core_term_type ?env1 Ghost finalTm = Some declTy"
    using core_term_type_tyenv_extends[OF ext cons typed] .
  have lk1: "fmlookup (TE_Functions ?env1) name = Some (ghost_const_fun_info declTy)"
    by (simp add: tyenv_add_function_def)
  have "elab_decls_invariant env0 ownAbstract ctxGlobals ?env1 ?ee1
          (?m1 \<lparr> CM_Functions := fmupd name (ghost_const_fun finalTm) (CM_Functions ?m1) \<rparr>)"
    by (rule elab_decls_invariant_define_ghost_const[OF inv1 lk1 typed1])
  then show ?thesis by simp
qed

(* The four ghost branches of elab_const_decl, dispatched to the step lemmas.
   The DefineDeclared branch recovers the declared FunInfo's shape from the
   ghost-constants consistency conjunct of the invariant. *)
lemma elab_const_decl_ghost_invariant:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and elab: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
      and g: "DC_Ghost dc = Ghost"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env' elabEnv' m'"
proof -
  have wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
    using inv unfolding elab_decls_invariant_def by blast+
  have td_wf: "typedefs_well_formed env (EE_Typedefs elabEnv)"
    using eewf unfolding elabenv_well_formed_def by blast
  from elab g show ?thesis
  proof (cases rule: elab_const_decl_ghost_Inr_elim)
    case (DeclOnly ty coreTy)
    \<comment> \<open>Declaration without definition (requires a type annotation).\<close>
    note notin = DeclOnly(2) and ety = DeclOnly(4)
    have wk: "is_well_kinded env coreTy"
      using elab_type_is_well_kinded(1)[OF td_wf wf ety] .
    show ?thesis
      unfolding DeclOnly(5) DeclOnly(6) DeclOnly(7)
      by (rule elab_decls_invariant_add_ghost_const[OF inv notin wk])
  next
    case (DefineDeclared rhs declInfo finalTm)
    \<comment> \<open>Definition of a previously-declared ghost constant.\<close>
    note mem = DefineDeclared(2) and lk = DefineDeclared(3)
     and rhs_ok = DefineDeclared(5)
    \<comment> \<open>The declared FunInfo has the desugared shape (consistency conjunct).\<close>
    have gc: "ghost_constants_consistent env elabEnv"
      using eewf unfolding elabenv_well_formed_def by blast
    obtain retTy where declInfo_eq: "declInfo = ghost_const_fun_info retTy"
      using gc mem lk
      unfolding ghost_constants_consistent_def ghost_const_fun_info_def
      by fastforce
    have ret_eq: "FI_ReturnType declInfo = retTy"
      by (simp add: declInfo_eq ghost_const_fun_info_def)
    \<comment> \<open>The declared return type is well-kinded (function-signature clause of
       tyenv_well_formed, with no type parameters, at module scope).\<close>
    have scope_env: "tyenv_module_scope env"
      using elab_decls_invariant_module_scope[OF inv] .
    have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
      using scope_env unfolding tyenv_module_scope_def by blast
    have wk_decl: "is_well_kinded env retTy"
    proof -
      have wk0: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                        |\<union>| fset_of_list (FI_TyArgs declInfo) \<rparr>)
                   (FI_ReturnType declInfo)"
        using wf lk
        unfolding tyenv_well_formed_def tyenv_fun_types_well_kinded_def by blast
      have tv_eq: "TE_TypeVars (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                       |\<union>| fset_of_list (FI_TyArgs declInfo) \<rparr>)
                     = TE_TypeVars env"
        by (simp add: declInfo_eq ghost_const_fun_info_def abs_tv funion_fempty_right)
      have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                    |\<union>| fset_of_list (FI_TyArgs declInfo) \<rparr>)
              (FI_ReturnType declInfo)
              = is_well_kinded env (FI_ReturnType declInfo)"
        by (rule is_well_kinded_cong_env) (simp_all add: tv_eq)
      then show ?thesis using wk0 ret_eq by simp
    qed
    have rt_decl: "Ghost = NotGhost \<longrightarrow> is_runtime_type env retTy" by simp
    have rhs_ok': "elab_const_rhs env elabEnv Ghost (DC_Location dc) retTy rhs
                     = Inr finalTm"
      using rhs_ok ret_eq by simp
    have typed: "core_term_type env Ghost finalTm = Some retTy"
      using elab_const_rhs_correct(1)[OF rhs_ok' wf eewf mv_tv wk_decl rt_decl] .
    have lk': "fmlookup (TE_Functions env) (DC_Name dc)
                 = Some (ghost_const_fun_info retTy)"
      using lk declInfo_eq by simp
    show ?thesis
      unfolding DefineDeclared(6) DefineDeclared(7) DefineDeclared(8)
      by (rule elab_decls_invariant_define_ghost_const[OF inv lk' typed])
  next
    case (InferDefine rhs finalTm declTy)
    \<comment> \<open>No annotation: the constant's type is inferred from the rhs.\<close>
    note notin = InferDefine(4) and infer_ok = InferDefine(5)
    have typed: "core_term_type env Ghost finalTm = Some declTy"
     and wk: "is_well_kinded env declTy"
      using elab_const_rhs_infer_correct[OF infer_ok wf eewf mv_tv] by blast+
    show ?thesis
      unfolding InferDefine(6) InferDefine(7) InferDefine(8)
      using elab_decls_invariant_add_define_ghost_const[OF inv notin wk typed] by simp
  next
    case (AnnotDefine rhs ty declTy finalTm)
    \<comment> \<open>Annotated: the annotation fixes the type, the rhs is coerced to it.\<close>
    note notin = AnnotDefine(4) and ety = AnnotDefine(5)
     and rhs_ok = AnnotDefine(6)
    have wk: "is_well_kinded env declTy"
      using elab_type_is_well_kinded(1)[OF td_wf wf ety] .
    have rt_decl: "Ghost = NotGhost \<longrightarrow> is_runtime_type env declTy" by simp
    have typed: "core_term_type env Ghost finalTm = Some declTy"
      using elab_const_rhs_correct(1)[OF rhs_ok wf eewf mv_tv wk rt_decl] .
    show ?thesis
      unfolding AnnotDefine(7) AnnotDefine(8) AnnotDefine(9)
      using elab_decls_invariant_add_define_ghost_const[OF inv notin wk typed] by simp
  qed
qed

(* ---- The combined constant dispatch ---- *)

(* elab_const_decl preserves the invariant: ghost constants go through the
   desugaring path above; non-ghost constants through the globals path. *)
lemma elab_const_decl_invariant:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and elab: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env' elabEnv' m'"
proof (cases "DC_Ghost dc")
  case Ghost
  show ?thesis
    by (rule elab_const_decl_ghost_invariant[OF inv elab Ghost])
next
  case NotGhost
  have wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and cgwt: "module_globals_well_typed env ctxGlobals"
   and gwt: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+
  have td_wf: "typedefs_well_formed env (EE_Typedefs elabEnv)"
    using eewf unfolding elabenv_well_formed_def by blast
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  \<comment> \<open>The facts fold_const_type_preservation consumes: module scope means no locals, and
      the evaluation environment (context values overlaid with the module's
      own) is well typed in the state env.\<close>
  have locals: "TE_LocalVars env = fmempty"
    using scope_env unfolding tyenv_module_scope_def by blast
  have gwt_m: "module_globals_well_typed env (CM_GlobalVars m)"
    using gwt by (simp add: normalize_module_def)
  have combined: "module_globals_well_typed env (ctxGlobals ++\<^sub>f CM_GlobalVars m)"
    by (rule module_globals_well_typed_fmadd[OF cgwt gwt_m])
  from elab NotGhost show ?thesis
  proof (cases rule: elab_const_decl_Inr_elim)
    case (DeclOnly ty coreTy)
    \<comment> \<open>Declaration without definition (requires a type annotation).\<close>
    note notin = DeclOnly(2) and ety = DeclOnly(4)
    have wk: "is_well_kinded env coreTy"
      using elab_type_is_well_kinded(1)[OF td_wf wf ety] .
    have rt: "is_runtime_type env coreTy"
      using elab_type_notghost_is_runtime(1)[OF td_wf wf] ety NotGhost by auto
    show ?thesis
      unfolding DeclOnly(5) DeclOnly(6) DeclOnly(7)
      by (rule elab_decls_invariant_add_global[OF inv notin wk rt])
  next
    case (DefineDeclared rhs declTy finalTm v)
    \<comment> \<open>Definition of a previously-declared constant.\<close>
    note lk = DefineDeclared(2) and rhs_ok = DefineDeclared(4)
     and fold_ok = DefineDeclared(5)
    have wk_decl: "is_well_kinded env declTy"
      using global_decl_well_kinded_module_scope[OF wf scope_env lk] .
    have rt_decl0: "is_runtime_type env declTy"
      using global_decl_runtime_module_scope[OF wf scope_env lk] .
    have rt_decl: "DC_Ghost dc = NotGhost \<longrightarrow> is_runtime_type env declTy"
      using rt_decl0 by simp
    have typed0: "core_term_type env (DC_Ghost dc) finalTm = Some declTy"
      using elab_const_rhs_correct(1)[OF rhs_ok wf eewf mv_tv wk_decl rt_decl] .
    have typed: "core_term_type env NotGhost finalTm = Some declTy"
      using typed0 NotGhost by simp
    have vht: "value_has_type env v declTy"
      using fold_const_type_preservation[OF fold_ok typed locals combined] .
    show ?thesis
      unfolding DefineDeclared(6) DefineDeclared(7) DefineDeclared(8)
      by (rule elab_decls_invariant_define_global[OF inv lk vht])
  next
    case (InferDefine rhs finalTm declTy v)
    \<comment> \<open>No annotation: the constant's type is inferred from the rhs.\<close>
    note notin = InferDefine(4) and infer_ok = InferDefine(5)
     and fold_ok = InferDefine(6)
    have typed0: "core_term_type env (DC_Ghost dc) finalTm = Some declTy"
     and wk: "is_well_kinded env declTy"
     and rt0: "DC_Ghost dc = NotGhost \<longrightarrow> is_runtime_type env declTy"
      using elab_const_rhs_infer_correct[OF infer_ok wf eewf mv_tv] by blast+
    have typed: "core_term_type env NotGhost finalTm = Some declTy"
     and rt: "is_runtime_type env declTy"
      using typed0 rt0 NotGhost by simp_all
    have vht: "value_has_type env v declTy"
      using fold_const_type_preservation[OF fold_ok typed locals combined] .
    show ?thesis
      unfolding InferDefine(7) InferDefine(8) InferDefine(9)
      by (rule elab_decls_invariant_declare_define_global
                 [OF inv notin wk rt vht])
  next
    case (AnnotDefine rhs ty declTy finalTm v)
    \<comment> \<open>Annotated: the annotation fixes the type, the rhs is coerced to it.\<close>
    note notin = AnnotDefine(4) and ety = AnnotDefine(5)
     and rhs_ok = AnnotDefine(6) and fold_ok = AnnotDefine(7)
    have wk: "is_well_kinded env declTy"
      using elab_type_is_well_kinded(1)[OF td_wf wf ety] .
    have rt: "is_runtime_type env declTy"
      using elab_type_notghost_is_runtime(1)[OF td_wf wf] ety NotGhost by auto
    have rt_impl: "DC_Ghost dc = NotGhost \<longrightarrow> is_runtime_type env declTy"
      using rt by simp
    have typed0: "core_term_type env (DC_Ghost dc) finalTm = Some declTy"
      using elab_const_rhs_correct(1)[OF rhs_ok wf eewf mv_tv wk rt_impl] .
    have typed: "core_term_type env NotGhost finalTm = Some declTy"
      using typed0 NotGhost by simp
    have vht: "value_has_type env v declTy"
      using fold_const_type_preservation[OF fold_ok typed locals combined] .
    show ?thesis
      unfolding AnnotDefine(8) AnnotDefine(9) AnnotDefine(10)
      by (rule elab_decls_invariant_declare_define_global
                 [OF inv notin wk rt vht])
  qed
qed

(* ---- Realizations (shared by datatypes and typedefs) ---- *)

(* -------------------------------------------------------------------------- *)
(* The updated substitution is a composition                                   *)
(* -------------------------------------------------------------------------- *)

(* apply_realization updates the module's substitution to
   "fmupd name target (fmmap (apply_subst {name |-> target}) sigma)": the new
   binding, with the old ranges rewritten through it. Since name is a type
   variable of the state env it is fresh for the old domain, and then this is
   exactly compose_subst of the singleton after sigma - which makes the whole
   compose-subst lemma inventory (TypeSubst.thy) available. *)

lemma realization_subst_compose:
  assumes "name |\<notin>| fmdom \<sigma>"
  shows "fmupd name target (fmmap (apply_subst (fmupd name target fmempty)) \<sigma>)
           = compose_subst (fmupd name target fmempty) \<sigma>"
  unfolding compose_subst_def
  using fmadd_singleton_fresh
          [of name "fmmap (apply_subst (fmupd name target fmempty)) \<sigma>" target]
        assms
  by simp

(* The name set of the singleton substitution: its domain name plus the
   target's type variables (the fset realization_captures checks against). *)
lemma subst_names_singleton_subset:
  "subst_names (fmupd name target fmempty)
     |\<subseteq>| finsert name (fset_of_list (type_tyvars_list target))"
proof
  fix x assume "x |\<in>| subst_names (fmupd name target fmempty)"
  then have "x |\<in>| fmdom (fmupd name target fmempty)
           \<or> x \<in> subst_range_tyvars (fmupd name target fmempty)"
    by (simp add: subst_names_member)
  moreover have "fmran' (fmupd name target fmempty) = {target}"
    by (auto simp: fmlookup_ran'_iff split: if_splits)
  ultimately show "x |\<in>| finsert name (fset_of_list (type_tyvars_list target))"
    unfolding subst_range_tyvars_def
    by (auto simp: fset_of_list_elem set_type_tyvars_list)
qed

(* Composition can only mention names of the two operands. *)
lemma subst_names_compose_subset:
  "subst_names (compose_subst s2 s1) |\<subseteq>| subst_names s2 |\<union>| subst_names s1"
proof
  fix x assume "x |\<in>| subst_names (compose_subst s2 s1)"
  then have "x |\<in>| fmdom (compose_subst s2 s1)
           \<or> x \<in> subst_range_tyvars (compose_subst s2 s1)"
    by (simp add: subst_names_member)
  then show "x |\<in>| subst_names s2 |\<union>| subst_names s1"
  proof
    assume "x |\<in>| fmdom (compose_subst s2 s1)"
    then show ?thesis
      by (auto simp: fmdom_compose_subst subst_names_def)
  next
    assume "x \<in> subst_range_tyvars (compose_subst s2 s1)"
    then obtain ty where ty_in: "ty \<in> fmran' (compose_subst s2 s1)"
                     and x_ty: "x \<in> type_tyvars ty"
      unfolding subst_range_tyvars_def by auto
    from compose_subst_range[OF ty_in] show ?thesis
    proof
      assume "ty \<in> fmran' s2"
      then have "x \<in> subst_range_tyvars s2"
        using x_ty unfolding subst_range_tyvars_def by auto
      then show ?thesis by (auto simp: subst_names_member)
    next
      assume "\<exists>ty1 \<in> fmran' s1. ty = apply_subst s2 ty1"
      then obtain ty1 where ty1_in: "ty1 \<in> fmran' s1"
                        and ty_eq: "ty = apply_subst s2 ty1" by auto
      have "x \<in> (type_tyvars ty1 - fset (fmdom s2)) \<union> subst_range_tyvars s2"
        using x_ty apply_subst_tyvars_result[of s2 ty1] unfolding ty_eq by auto
      then have "x \<in> subst_range_tyvars s1 \<or> x \<in> subst_range_tyvars s2"
        using ty1_in unfolding subst_range_tyvars_def by auto
      then show ?thesis by (auto simp: subst_names_member)
    qed
  qed
qed

(* Composition lifts through the funinfo / datactor wrappers. *)
lemma apply_subst_to_funinfo_compose:
  "apply_subst_to_funinfo (compose_subst s2 s1) info
     = apply_subst_to_funinfo s2 (apply_subst_to_funinfo s1 info)"
  unfolding apply_subst_to_funinfo_def
  by (simp add: compose_subst_correct apply_subst_to_term_compose case_prod_beta o_def)

lemma apply_subst_to_datactor_compose:
  "apply_subst_to_datactor (compose_subst s2 s1) e
     = apply_subst_to_datactor s2 (apply_subst_to_datactor s1 e)"
  unfolding apply_subst_to_datactor_def
  by (simp add: compose_subst_correct split: prod.splits)

(* -------------------------------------------------------------------------- *)
(* Removing a type variable a type does not mention                            *)
(* -------------------------------------------------------------------------- *)

(* The realization drops name from the state env's type-variable fields; any
   type that does not mention name keeps its well-kindedness / runtime-ness.
   (These are the shrinking counterparts of is_well_kinded_mono /
   is_runtime_type_mono_rtv, via the transfer lemmas.) *)
lemma is_well_kinded_shrink_tyvar:
  assumes wk: "is_well_kinded env ty"
      and notin: "name \<notin> type_tyvars ty"
      and tv: "TE_TypeVars env' = TE_TypeVars env |-| {|name|}"
      and dt: "TE_Datatypes env' = TE_Datatypes env"
  shows "is_well_kinded env' ty"
proof (rule is_well_kinded_transfer[OF wk _ dt])
  have "type_tyvars ty \<subseteq> fset (TE_TypeVars env)"
    by (rule is_well_kinded_type_tyvars_subset[OF wk])
  then show "type_tyvars ty \<subseteq> fset (TE_TypeVars env')"
    unfolding tv using notin by auto
qed

lemma is_runtime_type_shrink_tyvar:
  assumes rt: "is_runtime_type env ty"
      and notin: "name \<notin> type_tyvars ty"
      and rtv: "TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env |-| {|name|}"
      and gd: "ghost_datatypes env' \<subseteq> ghost_datatypes env"
  shows "is_runtime_type env' ty"
proof (rule is_runtime_type_transfer[OF rt _ gd])
  have "type_tyvars ty \<subseteq> fset (TE_RuntimeTypeVars env)"
    by (rule is_runtime_type_tyvars_subset[OF rt])
  then show "type_tyvars ty \<subseteq> fset (TE_RuntimeTypeVars env')"
    unfolding rtv using notin by auto
qed

(* -------------------------------------------------------------------------- *)
(* Small helpers                                                               *)
(* -------------------------------------------------------------------------- *)

(* Per-entry view of the typedef summand of scope_bound_tyvars (mirror of
   scope_bound_tyvars_fun_entry / _ctor_entry). *)
lemma scope_bound_tyvars_typedef_entry:
  assumes lk: "fmlookup (EE_Typedefs elabEnv) tdName = Some (tyvars, ty)"
  shows "fset_of_list tyvars |\<subseteq>| scope_bound_tyvars env elabEnv"
proof
  fix x assume x_in: "x |\<in>| fset_of_list tyvars"
  have "(tyvars, ty) |\<in>| fmran (EE_Typedefs elabEnv)"
    using lk by (rule fmranI)
  then have "(\<lambda>(tyVars, _). fset_of_list tyVars) (tyvars, ty)
               |\<in>| (\<lambda>(tyVars, _). fset_of_list tyVars) |`| fmran (EE_Typedefs elabEnv)"
    by (rule fimageI)
  then have "fset_of_list tyvars
               |\<in>| (\<lambda>(tyVars, _). fset_of_list tyVars) |`| fmran (EE_Typedefs elabEnv)"
    by simp
  then have "x |\<in>| ffUnion ((\<lambda>(tyVars, _). fset_of_list tyVars)
                              |`| fmran (EE_Typedefs elabEnv))"
    unfolding fmember_ffUnion_iff using x_in by blast
  then show "x |\<in>| scope_bound_tyvars env elabEnv"
    unfolding scope_bound_tyvars_def by simp
qed

(* -------------------------------------------------------------------------- *)
(* The realization commutes with module_context_env                            *)
(* -------------------------------------------------------------------------- *)

(* Applying the singleton substitution to the state env and dropping name from
   its type-variable fields IS the state env of the module with the extended
   substitution: composing the table maps and absorbing the extra subtraction
   into the enlarged substitution domain. This is invariant conjunct 2 for the
   realization step. *)
lemma apply_realization_env_eq:
  assumes env_eq: "env = module_context_env env0 m"
      and name_dom: "name |\<notin>| fmdom (CM_TypeSubst m)"
  shows "(apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>
         = module_context_env env0
             (m \<lparr> CM_TypeSubst := fmupd name target
                    (fmmap (apply_subst (fmupd name target fmempty)) (CM_TypeSubst m)) \<rparr>)"
proof -
  let ?s = "fmupd name target fmempty"
  let ?\<sigma> = "CM_TypeSubst m"
  let ?\<sigma>' = "fmupd name target (fmmap (apply_subst ?s) ?\<sigma>)"
  have comp: "?\<sigma>' = compose_subst ?s ?\<sigma>"
    by (rule realization_subst_compose[OF name_dom])
  have pt: "\<And>ty. apply_subst ?\<sigma>' ty = apply_subst ?s (apply_subst ?\<sigma> ty)"
    unfolding comp by (rule compose_subst_correct)
  have pt_fi: "\<And>i. apply_subst_to_funinfo ?\<sigma>' i
                 = apply_subst_to_funinfo ?s (apply_subst_to_funinfo ?\<sigma> i)"
    unfolding comp by (rule apply_subst_to_funinfo_compose)
  have pt_dc: "\<And>e. apply_subst_to_datactor ?\<sigma>' e
                 = apply_subst_to_datactor ?s (apply_subst_to_datactor ?\<sigma> e)"
    unfolding comp by (rule apply_subst_to_datactor_compose)
  have map_ty: "fmmap (apply_subst ?s) (fmmap (apply_subst ?\<sigma>) X)
                  = fmmap (apply_subst ?\<sigma>') X"
    for X :: "(string, CoreType) fmap"
  proof (rule fmap_ext)
    fix k show "fmlookup (fmmap (apply_subst ?s) (fmmap (apply_subst ?\<sigma>) X)) k
              = fmlookup (fmmap (apply_subst ?\<sigma>') X) k"
      by (cases "fmlookup X k") (simp_all add: pt)
  qed
  have map_fi: "fmmap (apply_subst_to_funinfo ?s) (fmmap (apply_subst_to_funinfo ?\<sigma>) F)
                  = fmmap (apply_subst_to_funinfo ?\<sigma>') F"
    for F :: "(string, FunInfo) fmap"
  proof (rule fmap_ext)
    fix k show "fmlookup (fmmap (apply_subst_to_funinfo ?s)
                            (fmmap (apply_subst_to_funinfo ?\<sigma>) F)) k
              = fmlookup (fmmap (apply_subst_to_funinfo ?\<sigma>') F) k"
      by (cases "fmlookup F k") (simp_all add: pt_fi)
  qed
  have map_dc: "fmmap (apply_subst_to_datactor ?s) (fmmap (apply_subst_to_datactor ?\<sigma>) D)
                  = fmmap (apply_subst_to_datactor ?\<sigma>') D"
    for D :: "(string, string \<times> string list \<times> CoreType) fmap"
  proof (rule fmap_ext)
    fix k show "fmlookup (fmmap (apply_subst_to_datactor ?s)
                            (fmmap (apply_subst_to_datactor ?\<sigma>) D)) k
              = fmlookup (fmmap (apply_subst_to_datactor ?\<sigma>') D) k"
      by (cases "fmlookup D k") (simp_all add: pt_dc)
  qed
  have tv_alg: "(A |-| B) |-| {|name|} = A |-| finsert name B"
    for A B :: "string fset"
    by (rule fset_eqI) auto
  show ?thesis
    unfolding env_eq module_context_env_def apply_subst_to_tyenv_def
    by (simp add: map_ty map_fi map_dc tv_alg)
qed

(* -------------------------------------------------------------------------- *)
(* The extended substitution keeps core_module_invariant                       *)
(* -------------------------------------------------------------------------- *)

(* Idempotence: the new ranges (target, and the old ranges rewritten through
   the singleton) avoid the enlarged domain - target's type variables live in
   the state env's TE_TypeVars, which is disjoint from both the old domain and
   (by the no-self-reference check) from name itself; surviving old range
   variables avoid the old domain by the old idempotence and are not name
   (they survived the rewrite). *)
lemma apply_realization_idempotent:
  assumes idem: "idempotent_subst \<sigma>"
      and name_dom: "name |\<notin>| fmdom \<sigma>"
      and tgt_dom: "type_tyvars target \<inter> fset (fmdom \<sigma>) = {}"
      and noself: "name \<notin> type_tyvars target"
  shows "idempotent_subst (fmupd name target (fmmap (apply_subst (fmupd name target fmempty)) \<sigma>))"
proof -
  let ?s = "fmupd name target fmempty"
  let ?\<sigma>' = "fmupd name target (fmmap (apply_subst ?s) \<sigma>)"
  have ran_s: "fmran' ?s = {target}"
    by (auto simp: fmlookup_ran'_iff split: if_splits)
  have srt_s: "subst_range_tyvars ?s = type_tyvars target"
    unfolding subst_range_tyvars_def ran_s by simp
  have "subst_range_tyvars ?\<sigma>' \<inter> fset (fmdom ?\<sigma>') = {}"
  proof -
    have "c \<notin> fset (fmdom ?\<sigma>')" if c_in: "c \<in> subst_range_tyvars ?\<sigma>'" for c
    proof -
      from c_in obtain ty where ty_ran: "ty \<in> fmran' ?\<sigma>'"
                            and c_ty: "c \<in> type_tyvars ty"
        unfolding subst_range_tyvars_def by auto
      from ty_ran obtain k where lk: "fmlookup ?\<sigma>' k = Some ty"
        by (auto simp: fmlookup_ran'_iff)
      show ?thesis
      proof (cases "k = name")
        case True
        then have "ty = target" using lk by simp
        then have "c \<in> type_tyvars target" using c_ty by simp
        then show ?thesis using tgt_dom noself by auto
      next
        case False
        then obtain ty0 where lk0: "fmlookup \<sigma> k = Some ty0"
                          and ty_eq: "ty = apply_subst ?s ty0"
          using lk by (cases "fmlookup \<sigma> k") auto
        have c_dec: "c \<in> (type_tyvars ty0 - fset (fmdom ?s)) \<union> subst_range_tyvars ?s"
          using c_ty apply_subst_tyvars_result[of ?s ty0] unfolding ty_eq by auto
        show ?thesis
        proof (cases "c \<in> type_tyvars target")
          case True
          then show ?thesis using tgt_dom noself by auto
        next
          case False
          then have c_old: "c \<in> type_tyvars ty0" and c_name: "c \<noteq> name"
            using c_dec unfolding srt_s by auto
          have "ty0 \<in> fmran' \<sigma>" using lk0 by (auto simp: fmlookup_ran'_iff)
          then have "c \<in> subst_range_tyvars \<sigma>"
            using c_old unfolding subst_range_tyvars_def by auto
          then have "c \<notin> fset (fmdom \<sigma>)"
            using idem unfolding idempotent_subst_def by auto
          then show ?thesis using c_name by auto
        qed
      qed
    qed
    then show ?thesis by auto
  qed
  then show ?thesis unfolding idempotent_subst_def .
qed

(* The whole standing module invariant survives the realization: the module's
   own type environment is untouched, so only the substitution-facing clauses
   need work. Capture-avoidance is re-derived from the scope_bound_tyvars
   discipline (every CM_TyEnv m binder also appears in the state env, whose
   binders both the old substitution and the new binding avoid). *)
lemma apply_realization_module_invariant:
  assumes minv: "core_module_invariant m"
      and env_eq: "env = module_context_env env0 m"
      and name_dom: "name |\<notin>| fmdom (CM_TypeSubst m)"
      and name_m: "name |\<notin>| TE_TypeVars (CM_TyEnv m)"
      and tgt_dom: "type_tyvars target \<inter> fset (fmdom (CM_TypeSubst m)) = {}"
      and noself: "name \<notin> type_tyvars target"
      and cap: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
      and cap_new: "finsert name (fset_of_list (type_tyvars_list target))
                      |\<inter>| scope_bound_tyvars env elabEnv = {||}"
  shows "core_module_invariant
           (m \<lparr> CM_TypeSubst := fmupd name target
                  (fmmap (apply_subst (fmupd name target fmempty)) (CM_TypeSubst m)) \<rparr>)"
proof -
  let ?s = "fmupd name target fmempty"
  let ?\<sigma> = "CM_TypeSubst m"
  let ?\<sigma>' = "fmupd name target (fmmap (apply_subst ?s) ?\<sigma>)"
  let ?m' = "m \<lparr> CM_TypeSubst := ?\<sigma>' \<rparr>"
  have idem0: "idempotent_subst ?\<sigma>"
   and disj0: "fmdom ?\<sigma> |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and rtv0: "TE_RuntimeTypeVars (CM_TyEnv m) |\<subseteq>| TE_TypeVars (CM_TyEnv m)"
   and scope0m: "tyenv_module_scope (CM_TyEnv m)"
    using minv unfolding core_module_invariant_def by blast+
  have fresh0: "module_tyvars_fresh m"
    by (rule core_module_invariant_tyvars_fresh[OF minv])
  have comp: "?\<sigma>' = compose_subst ?s ?\<sigma>"
    by (rule realization_subst_compose[OF name_dom])
  have idem': "idempotent_subst ?\<sigma>'"
    by (rule apply_realization_idempotent[OF idem0 name_dom tgt_dom noself])
  have sn': "subst_names ?\<sigma>'
               |\<subseteq>| finsert name (fset_of_list (type_tyvars_list target))
                     |\<union>| subst_names ?\<sigma>"
    unfolding comp
    using subst_names_compose_subset[of ?s ?\<sigma>] subst_names_singleton_subset
    by auto
  have cap_all: "(finsert name (fset_of_list (type_tyvars_list target))
                    |\<union>| subst_names ?\<sigma>) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using cap cap_new by (simp add: inf_sup_distrib2)
  have cap': "capture_avoiding ?m'"
    unfolding capture_avoiding_def
  proof (intro conjI allI impI)
    fix funName info
    assume "fmlookup (TE_Functions (CM_TyEnv ?m')) funName = Some info"
    then have lkm0: "fmlookup (TE_Functions (CM_TyEnv m)) funName = Some info" by simp
    have lke: "fmlookup (TE_Functions env) funName
                 = Some (apply_subst_to_funinfo ?\<sigma> info)"
    proof -
      have fns: "TE_Functions env
              = fmmap (apply_subst_to_funinfo ?\<sigma>)
                      (TE_Functions env0 ++\<^sub>f TE_Functions (CM_TyEnv m))"
        unfolding env_eq module_context_env_def apply_subst_to_tyenv_def by simp
      show ?thesis
        by (simp add: fns lkm0 fmdomI[OF lkm0])
    qed
    have fi_sub: "fset_of_list (FI_TyArgs info) |\<subseteq>| scope_bound_tyvars env elabEnv"
      using scope_bound_tyvars_fun_entry[OF lke] by simp
    show "subst_names (CM_TypeSubst ?m') |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
      using empty_inter_mono[OF sn' fi_sub cap_all] by simp
  next
    fix ctorName dtName tyVars payload
    assume "fmlookup (TE_DataCtors (CM_TyEnv ?m')) ctorName = Some (dtName, tyVars, payload)"
    then have lkm0: "fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName
                       = Some (dtName, tyVars, payload)" by simp
    have lke: "fmlookup (TE_DataCtors env) ctorName
                 = Some (dtName, tyVars, apply_subst ?\<sigma> payload)"
    proof -
      have dcs: "TE_DataCtors env
              = fmmap (apply_subst_to_datactor ?\<sigma>)
                      (TE_DataCtors env0 ++\<^sub>f TE_DataCtors (CM_TyEnv m))"
        unfolding env_eq module_context_env_def apply_subst_to_tyenv_def by simp
      show ?thesis
        by (simp add: dcs lkm0 fmdomI[OF lkm0])
    qed
    have tvs_sub: "fset_of_list tyVars |\<subseteq>| scope_bound_tyvars env elabEnv"
      by (rule scope_bound_tyvars_ctor_entry[OF lke])
    show "subst_names (CM_TypeSubst ?m') |\<inter>| fset_of_list tyVars = {||}"
      using empty_inter_mono[OF sn' tvs_sub cap_all] by simp
  qed
  have dom_disj: "fmdom ?\<sigma>' |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
  proof (rule fset_eqI)
    fix x
    have "x |\<in>| fmdom ?\<sigma> \<Longrightarrow> x |\<notin>| TE_TypeVars (CM_TyEnv m)"
      using disj0 by (metis fempty_iff finter_iff)
    then show "x |\<in>| fmdom ?\<sigma>' |\<inter>| TE_TypeVars (CM_TyEnv m) \<longleftrightarrow> x |\<in>| {||}"
      using name_m by auto
  qed
  have fresh': "module_tyvars_fresh ?m'"
    using fresh0 unfolding module_tyvars_fresh_def by simp
  show ?thesis
    unfolding core_module_invariant_def
    using idem' cap' fresh' dom_disj rtv0 scope0m by simp
qed

(* -------------------------------------------------------------------------- *)
(* The realization does not grow the bound-type-parameter set                  *)
(* -------------------------------------------------------------------------- *)

(* The realized env/elabEnv pair binds no new type parameters: the funinfo /
   datactor substitutions keep FI_TyArgs / ctor tyvars, the rewritten typedef
   entries keep their parameter lists, and the new typedef entry for name has
   no parameters. *)
lemma apply_realization_scope_bound:
  assumes env'_eq: "env' = (apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
      and ee'_eq: "elabEnv' = elabEnv
           \<lparr> EE_Typedefs := fmupd name ([], target)
               (fmmap (\<lambda>(tyvars, ty). (tyvars, apply_subst (fmupd name target fmempty) ty))
                      (EE_Typedefs elabEnv)) \<rparr>"
  shows "scope_bound_tyvars env' elabEnv' |\<subseteq>| scope_bound_tyvars env elabEnv"
proof
  let ?s = "fmupd name target fmempty"
  fix x assume "x |\<in>| scope_bound_tyvars env' elabEnv'"
  then consider
      (fn) "x |\<in>| ffUnion ((\<lambda>info. fset_of_list (FI_TyArgs info))
                             |`| fmran (TE_Functions env'))"
    | (dc) "x |\<in>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars)
                             |`| fmran (TE_DataCtors env'))"
    | (td) "x |\<in>| ffUnion ((\<lambda>(tyVars, _). fset_of_list tyVars)
                             |`| fmran (EE_Typedefs elabEnv'))"
    unfolding scope_bound_tyvars_def by auto
  then show "x |\<in>| scope_bound_tyvars env elabEnv"
  proof cases
    case fn
    then obtain S where S_in: "S |\<in>| (\<lambda>info. fset_of_list (FI_TyArgs info))
                                       |`| fmran (TE_Functions env')"
                    and x_S: "x |\<in>| S"
      unfolding fmember_ffUnion_iff by auto
    then obtain i where i_ran: "i |\<in>| fmran (TE_Functions env')"
                    and S_eq: "S = fset_of_list (FI_TyArgs i)" by auto
    obtain k where lk: "fmlookup (TE_Functions env') k = Some i"
      using i_ran by (auto simp: fmlookup_ran_iff)
    have fe: "TE_Functions env' = fmmap (apply_subst_to_funinfo ?s) (TE_Functions env)"
      unfolding env'_eq apply_subst_to_tyenv_def by simp
    from lk obtain i0 where lk0: "fmlookup (TE_Functions env) k = Some i0"
        and i_eq: "i = apply_subst_to_funinfo ?s i0"
      unfolding fe by (cases "fmlookup (TE_Functions env) k") auto
    have "fset_of_list (FI_TyArgs i0) |\<subseteq>| scope_bound_tyvars env elabEnv"
      by (rule scope_bound_tyvars_fun_entry[OF lk0])
    then show ?thesis using x_S S_eq i_eq by auto
  next
    case dc
    then obtain S where S_in: "S |\<in>| (\<lambda>(_, tyVars, _). fset_of_list tyVars)
                                       |`| fmran (TE_DataCtors env')"
                    and x_S: "x |\<in>| S"
      unfolding fmember_ffUnion_iff by blast
    then obtain e where e_ran: "e |\<in>| fmran (TE_DataCtors env')"
                    and S_eq: "S = (\<lambda>(_, tyVars, _). fset_of_list tyVars) e" by auto
    obtain k where lk: "fmlookup (TE_DataCtors env') k = Some e"
      using e_ran by (auto simp: fmlookup_ran_iff)
    have dce: "TE_DataCtors env' = fmmap (apply_subst_to_datactor ?s) (TE_DataCtors env)"
      unfolding env'_eq apply_subst_to_tyenv_def by simp
    from lk obtain e0 where lk0: "fmlookup (TE_DataCtors env) k = Some e0"
        and e_eq: "e = apply_subst_to_datactor ?s e0"
      unfolding dce by (cases "fmlookup (TE_DataCtors env) k") auto
    obtain dt tvs pay where e0_eq: "e0 = (dt, tvs, pay)"
      using prod_cases3 by blast
    have "fset_of_list tvs |\<subseteq>| scope_bound_tyvars env elabEnv"
      by (rule scope_bound_tyvars_ctor_entry[OF lk0[unfolded e0_eq]])
    then show ?thesis using x_S S_eq e_eq e0_eq by auto
  next
    case td
    then obtain S where S_in: "S |\<in>| (\<lambda>(tyVars, _). fset_of_list tyVars)
                                       |`| fmran (EE_Typedefs elabEnv')"
                    and x_S: "x |\<in>| S"
      unfolding fmember_ffUnion_iff by auto
    then obtain e where e_ran: "e |\<in>| fmran (EE_Typedefs elabEnv')"
                    and S_eq: "S = (\<lambda>(tyVars, _). fset_of_list tyVars) e" by auto
    obtain k where lk: "fmlookup (EE_Typedefs elabEnv') k = Some e"
      using e_ran by (auto simp: fmlookup_ran_iff)
    show ?thesis
    proof (cases "k = name")
      case True
      then have "e = ([], target)" using lk unfolding ee'_eq by simp
      then have "S = {||}" using S_eq by simp
      then show ?thesis using x_S by simp
    next
      case False
      from lk False obtain tvs ty0
        where lk0: "fmlookup (EE_Typedefs elabEnv) k = Some (tvs, ty0)"
          and e_eq: "e = (tvs, apply_subst ?s ty0)"
        unfolding ee'_eq by (cases "fmlookup (EE_Typedefs elabEnv) k") auto
      have "fset_of_list tvs |\<subseteq>| scope_bound_tyvars env elabEnv"
        by (rule scope_bound_tyvars_typedef_entry[OF lk0])
      then show ?thesis using x_S S_eq e_eq by auto
    qed
  qed
qed

(* -------------------------------------------------------------------------- *)
(* The realized env as the engine's output                                     *)
(* -------------------------------------------------------------------------- *)

(* The realized state env is the module-level substitution engine's image of
   the old state env under the singleton substitution, with itself as the
   tyvar-supplying target: at module scope the extra fields the engine touches
   (locals, return type, proof goal) are all trivial. *)
lemma apply_realization_state_absorb:
  assumes env'_eq: "env' = (apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
      and scope_env: "tyenv_module_scope env"
  shows "apply_subst_to_module_env (fmupd name target fmempty) env' env = env'"
proof -
  have locals: "TE_LocalVars env = fmempty"
   and ret: "TE_ReturnType env = CoreTy_Record []"
   and goal_none: "TE_ProofGoal env = None"
    using scope_env unfolding tyenv_module_scope_def by simp_all
  show ?thesis
    by (rule CoreTyEnv.equality)
       (simp_all add: env'_eq apply_subst_to_module_env_def apply_subst_to_tyenv_def
                      locals ret goal_none)
qed

(* The engine's side conditions for that pass: name is covered by the
   singleton (its image target is well-kinded in the realized env), every
   other type variable survives, and the singleton's names avoid all bound
   type parameters (from the realization_captures check). The realized env's
   ghost datatypes are among the old ones (ghost_datatypes_subst_antitone):
   a runtime abstract type is only ever realized by a runtime type, which is
   what the runtime side condition says, and at module scope the runtime
   type variables are all abstract types. *)
lemma apply_realization_subst_ok:
  assumes env'_eq: "env' = (apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
      and abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
      and rtv_sub: "TE_RuntimeTypeVars env |\<subseteq>| TE_TypeVars env"
      and wk': "is_well_kinded env' target"
      and rt': "name |\<in>| TE_RuntimeTypeVars env \<Longrightarrow> is_runtime_type env' target"
      and cap_new: "finsert name (fset_of_list (type_tyvars_list target))
                      |\<inter>| scope_bound_tyvars env elabEnv = {||}"
  shows "module_env_subst_ok (fmupd name target fmempty) env' env"
    and "module_env_subst_runtime_ok (fmupd name target fmempty) env' env"
proof -
  let ?s = "fmupd name target fmempty"
  have sn_sub: "subst_names ?s
                  |\<subseteq>| finsert name (fset_of_list (type_tyvars_list target))"
    by (rule subst_names_singleton_subset)
  have tv_env': "TE_TypeVars env' = TE_TypeVars env |-| {|name|}"
   and rtv_env': "TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env |-| {|name|}"
   and abs_env': "TE_AbstractTypes env' = TE_AbstractTypes env |-| fmdom ?s"
    unfolding env'_eq by simp_all
  have dt_env': "TE_Datatypes env' = TE_Datatypes env"
   and bt_env': "TE_DataCtorsByType env' = TE_DataCtorsByType env"
   and dc_env': "TE_DataCtors env' = fmmap (apply_subst_to_datactor ?s) (TE_DataCtors env)"
    unfolding env'_eq apply_subst_to_tyenv_def by simp_all
  have cap_c: "\<And>ctorName dtName tyVars payload.
                 fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)
                 \<Longrightarrow> subst_names ?s |\<inter>| fset_of_list tyVars = {||}"
    by (rule empty_inter_mono[OF sn_sub scope_bound_tyvars_ctor_entry cap_new])
  show rt_ok: "module_env_subst_runtime_ok ?s env' env"
    unfolding module_env_subst_runtime_ok_def
  proof (intro allI impI)
    fix n assume nR: "n |\<in>| TE_RuntimeTypeVars env"
    show "case fmlookup ?s n of
            Some ty' \<Rightarrow> is_runtime_type env' ty'
          | None \<Rightarrow> n |\<in>| TE_RuntimeTypeVars env'"
    proof (cases "n = name")
      case True then show ?thesis using rt' nR by simp
    next
      case False
      then have "n |\<in>| TE_RuntimeTypeVars env'"
        unfolding rtv_env' using nR by simp
      with False show ?thesis by simp
    qed
  qed
  have scope': "TE_RuntimeTypeVars env' |\<subseteq>| TE_AbstractTypes env'"
    unfolding rtv_env' abs_env' abs_tv using rtv_sub by auto
  have gd_env': "ghost_datatypes env' \<subseteq> ghost_datatypes env"
    by (rule ghost_datatypes_subst_antitone[OF dt_env' bt_env' dc_env' abs_env' cap_c rt_ok scope'])
  show "module_env_subst_ok ?s env' env"
    unfolding module_env_subst_ok_def
  proof (intro conjI allI impI)
    show "TE_Datatypes env' = TE_Datatypes env" by (rule dt_env')
    show "TE_DataCtorsByType env' = TE_DataCtorsByType env" by (rule bt_env')
    show "TE_DataCtors env' = fmmap (apply_subst_to_datactor ?s) (TE_DataCtors env)"
      by (rule dc_env')
    show "TE_AbstractTypes env' = TE_AbstractTypes env |-| fmdom ?s" by (rule abs_env')
    show "ghost_datatypes env' \<subseteq> ghost_datatypes env" by (rule gd_env')
  next
    fix n assume nT: "n |\<in>| TE_TypeVars env"
    show "case fmlookup ?s n of
            Some ty' \<Rightarrow> is_well_kinded env' ty'
          | None \<Rightarrow> n |\<in>| TE_TypeVars env'"
    proof (cases "n = name")
      case True then show ?thesis using wk' by simp
    next
      case False
      then have "n |\<in>| TE_TypeVars env'"
        unfolding tv_env' using nT by simp
      with False show ?thesis by simp
    qed
  next
    fix funName info
    assume lk: "fmlookup (TE_Functions env) funName = Some info"
    show "subst_names ?s |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
      by (rule empty_inter_mono[OF sn_sub scope_bound_tyvars_fun_entry[OF lk] cap_new])
  next
    fix ctorName dtName tyVars payload
    assume lk: "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
    show "subst_names ?s |\<inter>| fset_of_list tyVars = {||}"
      by (rule cap_c[OF lk])
  qed
qed

(* The realized env's ghost datatypes are among the old ones, from the
   elaborator's own check: a runtime abstract type is only ever realized by
   a type that is runtime in the env before the realization. (The target's
   runtime-ness in the realized env then follows, is_runtime_type_shrink_tyvar,
   and is what apply_realization_subst_ok takes.) *)
lemma apply_realization_ghost_datatypes:
  assumes env'_eq: "env' = (apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
      and abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
      and rtv_sub: "TE_RuntimeTypeVars env |\<subseteq>| TE_TypeVars env"
      and noself: "name \<notin> type_tyvars target"
      and rt_ok: "name |\<in>| TE_RuntimeTypeVars env \<Longrightarrow> is_runtime_type env target"
      and cap_new: "finsert name (fset_of_list (type_tyvars_list target))
                      |\<inter>| scope_bound_tyvars env elabEnv = {||}"
  shows "ghost_datatypes env' \<subseteq> ghost_datatypes env"
proof -
  let ?s = "fmupd name target fmempty"
  have sn_sub: "subst_names ?s
                  |\<subseteq>| finsert name (fset_of_list (type_tyvars_list target))"
    by (rule subst_names_singleton_subset)
  have rtv_env': "TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env |-| {|name|}"
   and abs_env': "TE_AbstractTypes env' = TE_AbstractTypes env |-| {|name|}"
    unfolding env'_eq by simp_all
  have dt_env': "TE_Datatypes env' = TE_Datatypes env"
   and bt_env': "TE_DataCtorsByType env' = TE_DataCtorsByType env"
   and dc_env': "TE_DataCtors env' = fmmap (apply_subst_to_datactor ?s) (TE_DataCtors env)"
    unfolding env'_eq apply_subst_to_tyenv_def by simp_all
  show ?thesis
  proof (rule ghost_datatypes_r_subst_antitone_src[OF dt_env' bt_env' dc_env'])
    fix ctorName dtName tyVars payload
    assume lk: "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
    have "subst_names ?s |\<inter>| fset_of_list tyVars = {||}"
      by (rule empty_inter_mono[OF sn_sub scope_bound_tyvars_ctor_entry[OF lk] cap_new])
    then show "fmdom ?s |\<inter>| fset_of_list tyVars = {||}"
      unfolding subst_names_def by auto
  next
    fix n assume n_in: "n |\<in>| TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env"
    show "case fmlookup ?s n of
            Some ty' \<Rightarrow> is_runtime_type_g (ghost_datatypes env)
                          (TE_AbstractTypes env' |\<inter>| TE_RuntimeTypeVars env') ty'
          | None \<Rightarrow> n |\<in>| TE_AbstractTypes env' |\<inter>| TE_RuntimeTypeVars env'"
    proof (cases "n = name")
      case True
      have rt: "is_runtime_type env target" using rt_ok n_in True by auto
      have "type_tyvars target \<subseteq> fset (TE_AbstractTypes env' |\<inter>| TE_RuntimeTypeVars env')"
      proof
        fix x assume x_in: "x \<in> type_tyvars target"
        have "x |\<in>| TE_RuntimeTypeVars env"
          using is_runtime_type_tyvars_subset[OF rt] x_in by auto
        moreover have "x \<noteq> name" using noself x_in by auto
        ultimately show "x \<in> fset (TE_AbstractTypes env' |\<inter>| TE_RuntimeTypeVars env')"
          unfolding abs_env' rtv_env' abs_tv using rtv_sub by (auto dest: fsubsetD)
      qed
      then have "is_runtime_type_g (ghost_datatypes env)
                   (TE_AbstractTypes env' |\<inter>| TE_RuntimeTypeVars env') target"
        using is_runtime_type_g_transfer[OF rt[unfolded is_runtime_type_def] _ subset_refl]
        by blast
      then show ?thesis using True by simp
    next
      case False
      then have "n |\<in>| TE_AbstractTypes env' |\<inter>| TE_RuntimeTypeVars env'"
        using n_in unfolding abs_env' rtv_env' by auto
      then show ?thesis using False by simp
    qed
  qed
qed

(* -------------------------------------------------------------------------- *)
(* The rewritten typedef table stays well-formed                               *)
(* -------------------------------------------------------------------------- *)

lemma apply_realization_typedefs:
  assumes td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
      and env'_eq: "env' = (apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
      and wk': "is_well_kinded env' target"
      and cap_new: "finsert name (fset_of_list (type_tyvars_list target))
                      |\<inter>| scope_bound_tyvars env elabEnv = {||}"
  shows "typedefs_well_formed env'
           (fmupd name ([], target)
              (fmmap (\<lambda>(tyvars, ty). (tyvars, apply_subst (fmupd name target fmempty) ty))
                     (EE_Typedefs elabEnv)))"
proof -
  let ?s = "fmupd name target fmempty"
  have tv_env': "TE_TypeVars env' = TE_TypeVars env |-| {|name|}"
    unfolding env'_eq by simp
  have dt_env': "TE_Datatypes env' = TE_Datatypes env"
    unfolding env'_eq apply_subst_to_tyenv_def by simp
  have name_sb: "name |\<notin>| scope_bound_tyvars env elabEnv"
    using cap_new by (metis fempty_iff finsertCI finter_iff)
  show ?thesis
    unfolding typedefs_well_formed_def
  proof (intro allI impI)
    fix tdName tyvars targetTy
    assume lk: "fmlookup (fmupd name ([], target)
                   (fmmap (\<lambda>(tyvars, ty). (tyvars, apply_subst ?s ty))
                          (EE_Typedefs elabEnv))) tdName
                  = Some (tyvars, targetTy)"
    show "distinct tyvars
          \<and> is_well_kinded (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                     |\<union>| fset_of_list tyvars \<rparr>) targetTy"
    proof (cases "tdName = name")
      case True
      then have e: "tyvars = []" "targetTy = target" using lk by auto
      have "is_well_kinded (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                     |\<union>| fset_of_list tyvars \<rparr>) target"
        by (rule is_well_kinded_mono[OF wk']) auto
      then show ?thesis using e by simp
    next
      case False
      from lk False obtain ty0
        where lk0: "fmlookup (EE_Typedefs elabEnv) tdName = Some (tyvars, ty0)"
          and t_eq: "targetTy = apply_subst ?s ty0"
        by (cases "fmlookup (EE_Typedefs elabEnv) tdName") auto
      from td lk0 have d: "distinct tyvars"
          and wk0: "is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env
                                            |\<union>| fset_of_list tyvars \<rparr>) ty0"
        unfolding typedefs_well_formed_def by blast+
      have "{|name|} |\<inter>| fset_of_list tyvars = {||}"
        by (rule empty_inter_mono[OF _ scope_bound_tyvars_typedef_entry[OF lk0] cap_new])
           auto
      then have name_tvs: "name |\<notin>| fset_of_list tyvars"
        by (metis fempty_iff finsertCI finter_iff)
      have wk1: "is_well_kinded (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                          |\<union>| fset_of_list tyvars \<rparr>)
                                (apply_subst ?s ty0)"
      proof (rule apply_subst_preserves_well_kinded[OF wk0])
        show "TE_Datatypes (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                     |\<union>| fset_of_list tyvars \<rparr>)
                = TE_Datatypes (env \<lparr> TE_TypeVars := TE_TypeVars env
                                        |\<union>| fset_of_list tyvars \<rparr>)"
          by (simp add: dt_env')
      next
        fix k assume kT: "k |\<in>| TE_TypeVars (env \<lparr> TE_TypeVars := TE_TypeVars env
                                                     |\<union>| fset_of_list tyvars \<rparr>)"
        show "case fmlookup ?s k of
                Some ty' \<Rightarrow> is_well_kinded (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                                     |\<union>| fset_of_list tyvars \<rparr>) ty'
              | None \<Rightarrow> k |\<in>| TE_TypeVars (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                                    |\<union>| fset_of_list tyvars \<rparr>)"
        proof (cases "k = name")
          case True
          have "is_well_kinded (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                         |\<union>| fset_of_list tyvars \<rparr>) target"
            by (rule is_well_kinded_mono[OF wk']) auto
          then show ?thesis using True by simp
        next
          case False
          then have "k |\<in>| TE_TypeVars env' |\<union>| fset_of_list tyvars"
            using kT unfolding tv_env' by auto
          with False show ?thesis by simp
        qed
      qed
      show ?thesis using d wk1 t_eq by simp
    qed
  qed
qed

(* -------------------------------------------------------------------------- *)
(* Nullary data constructors survive the payload rewrite                          *)
(* -------------------------------------------------------------------------- *)

(* A nullary constructor's unit payload is a substitution fixpoint, so realization
   preserves nullary-consistency. *)
lemma apply_realization_nullary_ctors:
  assumes vd: "nullary_data_ctors_consistent env elabEnv"
      and env'_eq: "env' = (apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
      and ee'_eq: "EE_NullaryDataCtors elabEnv' = EE_NullaryDataCtors elabEnv"
  shows "nullary_data_ctors_consistent env' elabEnv'"
proof -
  let ?s = "fmupd name target fmempty"
  show ?thesis
    unfolding nullary_data_ctors_consistent_def
  proof (intro allI impI)
    fix cname assume "cname |\<in>| EE_NullaryDataCtors elabEnv'"
    then have "cname |\<in>| EE_NullaryDataCtors elabEnv" using ee'_eq by simp
    then obtain dtName tyvars where
      lk: "fmlookup (TE_DataCtors env) cname = Some (dtName, tyvars, CoreTy_Record [])"
      using vd unfolding nullary_data_ctors_consistent_def by blast
    have lk': "fmlookup (TE_DataCtors env') cname
                 = Some (dtName, tyvars, CoreTy_Record [])"
      unfolding env'_eq apply_subst_to_tyenv_def by (simp add: lk)
    then show "\<exists>dtName tyvars. fmlookup (TE_DataCtors env') cname
                 = Some (dtName, tyvars, CoreTy_Record [])" by blast
  qed
qed

(* A ghost constant's FunInfo keeps its nullary/ghost/pure shape under
   substitution (only the return type is rewritten), so realization preserves
   ghost-constant consistency. *)
lemma apply_realization_ghost_constants:
  assumes gc: "ghost_constants_consistent env elabEnv"
      and env'_eq: "env' = (apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
      and ee'_eq: "EE_GhostConstants elabEnv' = EE_GhostConstants elabEnv"
  shows "ghost_constants_consistent env' elabEnv'"
proof -
  let ?s = "fmupd name target fmempty"
  show ?thesis
    unfolding ghost_constants_consistent_def
  proof (intro allI impI)
    fix gname assume "gname |\<in>| EE_GhostConstants elabEnv'"
    then have "gname |\<in>| EE_GhostConstants elabEnv" using ee'_eq by simp
    then obtain retTy where
      lk: "fmlookup (TE_Functions env) gname =
             Some \<lparr> FI_TyArgs = [], FI_TmArgs = [], FI_ReturnType = retTy,
                    FI_Ghost = Ghost, FI_Impure = False,
                    FI_Requires = [], FI_Ensures = [] \<rparr>"
      using gc unfolding ghost_constants_consistent_def by blast
    have lk': "fmlookup (TE_Functions env') gname =
                 Some \<lparr> FI_TyArgs = [], FI_TmArgs = [],
                        FI_ReturnType = apply_subst ?s retTy,
                        FI_Ghost = Ghost, FI_Impure = False,
                    FI_Requires = [], FI_Ensures = [] \<rparr>"
      unfolding env'_eq apply_subst_to_tyenv_def
      by (simp add: lk apply_subst_to_funinfo_def)
    then show "\<exists>retTy. fmlookup (TE_Functions env') gname =
                 Some \<lparr> FI_TyArgs = [], FI_TmArgs = [], FI_ReturnType = retTy,
                        FI_Ghost = Ghost, FI_Impure = False,
                    FI_Requires = [], FI_Ensures = [] \<rparr>" by blast
  qed
qed

(* -------------------------------------------------------------------------- *)
(* Body envs under the realization                                             *)
(* -------------------------------------------------------------------------- *)

(* Substituting a recorded function's body env with the singleton, with the
   realized env's body env (built over the substituted signature) as the
   tyvar-supplying target, IS the realized body env - the commutation that
   lets the statement-level engine re-establish recorded bodies. *)
lemma apply_realization_body_collapse:
  assumes env'_eq: "env' = (apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
  shows "apply_subst_to_module_env (fmupd name target fmempty)
           (module_body_env_for env' names
              (apply_subst_to_funinfo (fmupd name target fmempty) info))
           (module_body_env_for env names info)
       = module_body_env_for env' names
           (apply_subst_to_funinfo (fmupd name target fmempty) info)"
proof -
  let ?s = "fmupd name target fmempty"
  let ?info' = "apply_subst_to_funinfo ?s info"
  have compF: "\<And>sb. fst \<circ> (\<lambda>(ty, y). (apply_subst sb ty, y)) = apply_subst sb \<circ> fst"
    by (rule ext) auto
  have compS: "\<And>sb. snd \<circ> (\<lambda>(ty, y). (apply_subst sb ty, y)) = snd"
    by (rule ext) auto
  have locals_eq: "fmmap (apply_subst ?s)
                     (fmap_of_list (zip names (map fst (FI_TmArgs info))))
                     = fmap_of_list (zip names (map fst (FI_TmArgs ?info')))"
  proof -
    have "fmmap (apply_subst ?s) (fmap_of_list (zip names (map fst (FI_TmArgs info))))
            = fmap_of_list (zip names (map (apply_subst ?s) (map fst (FI_TmArgs info))))"
      by (simp add: fmmap_fmap_of_list zip_map2[symmetric])
    also have "... = fmap_of_list (zip names (map fst (FI_TmArgs ?info')))"
      by (simp add: compF)
    finally show ?thesis .
  qed
  show ?thesis
    by (rule CoreTyEnv.equality)
       (simp_all add: apply_subst_to_module_env_def module_body_env_for_def
                      env'_eq apply_subst_to_tyenv_def locals_eq compS)
qed

(* The engine's side conditions at the body env: the body env's type variables
   are the ambient abstract types (name covered by the singleton, the rest
   surviving) plus the function's own type parameters (which avoid name by the
   capture discipline); the capture clauses are inherited from the enclosing
   env because the body env keeps its declaration tables. *)
lemma apply_realization_body_subst_ok:
  assumes env'_eq: "env' = (apply_subst_to_tyenv (fmupd name target fmempty) env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
      and abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
      and rtv_sub: "TE_RuntimeTypeVars env |\<subseteq>| TE_TypeVars env"
      and wk': "is_well_kinded env' target"
      and rt': "name |\<in>| TE_RuntimeTypeVars env \<Longrightarrow> is_runtime_type env' target"
      and name_fi: "name |\<notin>| fset_of_list (FI_TyArgs info)"
      and fi_fresh: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes env = {||}"
      and cap_new: "finsert name (fset_of_list (type_tyvars_list target))
                      |\<inter>| scope_bound_tyvars env elabEnv = {||}"
  shows "module_env_subst_ok (fmupd name target fmempty)
           (module_body_env_for env' names
              (apply_subst_to_funinfo (fmupd name target fmempty) info))
           (module_body_env_for env names info)"
    and "module_env_subst_runtime_ok (fmupd name target fmempty)
           (module_body_env_for env' names
              (apply_subst_to_funinfo (fmupd name target fmempty) info))
           (module_body_env_for env names info)"
proof -
  let ?s = "fmupd name target fmempty"
  let ?tb = "module_body_env_for env' names (apply_subst_to_funinfo ?s info)"
  let ?sb = "module_body_env_for env names info"
  have sn_sub: "subst_names ?s
                  |\<subseteq>| finsert name (fset_of_list (type_tyvars_list target))"
    by (rule subst_names_singleton_subset)
  have tv_env': "TE_TypeVars env' = TE_TypeVars env |-| {|name|}"
   and rtv_env': "TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env |-| {|name|}"
   and abs_env': "TE_AbstractTypes env' = TE_AbstractTypes env |-| {|name|}"
    unfolding env'_eq by simp_all
  have dt_env': "TE_Datatypes env' = TE_Datatypes env"
   and bt_env': "TE_DataCtorsByType env' = TE_DataCtorsByType env"
   and dc_env': "TE_DataCtors env' = fmmap (apply_subst_to_datactor ?s) (TE_DataCtors env)"
    unfolding env'_eq apply_subst_to_tyenv_def by simp_all
  have gd_env': "ghost_datatypes env' \<subseteq> ghost_datatypes env"
    using apply_realization_subst_ok(1)[OF env'_eq abs_tv rtv_sub wk' rt' cap_new]
    unfolding module_env_subst_ok_def by blast
  have abs_rtv: "TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env
                   = TE_RuntimeTypeVars env"
    unfolding abs_tv by (rule inf_absorb2[OF rtv_sub])
  have abs_rtv': "TE_AbstractTypes env' |\<inter>| TE_RuntimeTypeVars env'
                    = TE_RuntimeTypeVars env'"
  proof (rule fset_eqI)
    fix x
    show "x |\<in>| TE_AbstractTypes env' |\<inter>| TE_RuntimeTypeVars env'
            \<longleftrightarrow> x |\<in>| TE_RuntimeTypeVars env'"
      unfolding abs_env' rtv_env' abs_tv using rtv_sub by auto
  qed
  have tv_tb: "TE_TypeVars ?tb
                 = (TE_TypeVars env |-| {|name|}) |\<union>| fset_of_list (FI_TyArgs info)"
    by (simp add: module_body_env_for_def abs_env' abs_tv)
  have tv_sb: "TE_TypeVars ?sb = TE_TypeVars env |\<union>| fset_of_list (FI_TyArgs info)"
    by (simp add: module_body_env_for_def abs_tv)
  have rtv_tb: "TE_RuntimeTypeVars ?tb
                  = (TE_RuntimeTypeVars env |-| {|name|})
                    |\<union>| (if FI_Ghost info = NotGhost
                          then fset_of_list (FI_TyArgs info) else {||})"
    by (simp add: module_body_env_for_def abs_rtv'[unfolded rtv_env'] rtv_env')
  have rtv_sb: "TE_RuntimeTypeVars ?sb
                  = TE_RuntimeTypeVars env
                    |\<union>| (if FI_Ghost info = NotGhost
                          then fset_of_list (FI_TyArgs info) else {||})"
    by (simp add: module_body_env_for_def abs_rtv)
  have dt_tb: "TE_Datatypes ?tb = TE_Datatypes env'"
   and dt_sb: "TE_Datatypes ?sb = TE_Datatypes env"
   and bt_tb: "TE_DataCtorsByType ?tb = TE_DataCtorsByType env'"
   and bt_sb: "TE_DataCtorsByType ?sb = TE_DataCtorsByType env"
   and dc_tb: "TE_DataCtors ?tb = TE_DataCtors env'"
   and dc_sb: "TE_DataCtors ?sb = TE_DataCtors env"
   and abs_tb: "TE_AbstractTypes ?tb = TE_AbstractTypes env'"
   and abs_sb: "TE_AbstractTypes ?sb = TE_AbstractTypes env"
    by (simp_all add: module_body_env_for_def)
  \<comment> \<open>The function's type parameters shadow no abstract type, so the body
      envs have the ghost sets of their enclosing envs.\<close>
  have fr: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes env' = {||}"
    unfolding abs_env' by (rule empty_inter_subset[OF fi_fresh fminus_fsubset])
  have gd_tb: "ghost_datatypes ?tb = ghost_datatypes env'"
  proof (cases "FI_Ghost info = NotGhost")
    case True
    then show ?thesis
      using ghost_datatypes_r_scope_eq[OF fr] by (simp add: module_body_env_for_def)
  next
    case False
    then show ?thesis by (simp add: module_body_env_for_def)
  qed
  have gd_sb: "ghost_datatypes ?sb = ghost_datatypes env"
  proof (cases "FI_Ghost info = NotGhost")
    case True
    then show ?thesis
      using ghost_datatypes_r_scope_eq[OF fi_fresh] by (simp add: module_body_env_for_def)
  next
    case False
    then show ?thesis by (simp add: module_body_env_for_def)
  qed
  have wk_tb: "is_well_kinded ?tb target"
  proof (rule is_well_kinded_mono[OF wk'])
    show "fset (TE_TypeVars env') \<subseteq> fset (TE_TypeVars ?tb)"
      unfolding tv_tb tv_env' by auto
    show "\<And>k v. fmlookup (TE_Datatypes env') k = Some v
            \<Longrightarrow> fmlookup (TE_Datatypes ?tb) k = Some v"
      unfolding dt_tb by simp
  qed
  show "module_env_subst_ok ?s ?tb ?sb"
    unfolding module_env_subst_ok_def
  proof (intro conjI allI impI)
    show "TE_Datatypes ?tb = TE_Datatypes ?sb"
      unfolding dt_tb dt_sb by (rule dt_env')
    show "TE_DataCtorsByType ?tb = TE_DataCtorsByType ?sb"
      unfolding bt_tb bt_sb by (rule bt_env')
    show "TE_DataCtors ?tb = fmmap (apply_subst_to_datactor ?s) (TE_DataCtors ?sb)"
      unfolding dc_tb dc_sb by (rule dc_env')
    show "TE_AbstractTypes ?tb = TE_AbstractTypes ?sb |-| fmdom ?s"
      unfolding abs_tb abs_sb abs_env' by simp
    show "ghost_datatypes ?tb \<subseteq> ghost_datatypes ?sb"
      unfolding gd_tb gd_sb by (rule gd_env')
  next
    fix n assume nT: "n |\<in>| TE_TypeVars ?sb"
    show "case fmlookup ?s n of
            Some ty' \<Rightarrow> is_well_kinded ?tb ty'
          | None \<Rightarrow> n |\<in>| TE_TypeVars ?tb"
    proof (cases "n = name")
      case True then show ?thesis using wk_tb by simp
    next
      case False
      then have "n |\<in>| TE_TypeVars ?tb"
        using nT unfolding tv_tb tv_sb by auto
      with False show ?thesis by simp
    qed
  next
    fix funName finfo
    assume "fmlookup (TE_Functions ?sb) funName = Some finfo"
    then have lk: "fmlookup (TE_Functions env) funName = Some finfo"
      by (simp add: module_body_env_for_def)
    show "subst_names ?s |\<inter>| fset_of_list (FI_TyArgs finfo) = {||}"
      by (rule empty_inter_mono[OF sn_sub scope_bound_tyvars_fun_entry[OF lk] cap_new])
  next
    fix ctorName dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?sb) ctorName = Some (dtName, tyVars, payload)"
    then have lk: "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
      by (simp add: module_body_env_for_def)
    show "subst_names ?s |\<inter>| fset_of_list tyVars = {||}"
      by (rule empty_inter_mono[OF sn_sub scope_bound_tyvars_ctor_entry[OF lk] cap_new])
  qed
  have rt_tb: "is_runtime_type ?tb target" if nR: "name |\<in>| TE_RuntimeTypeVars env"
  proof -
    have rt_env': "is_runtime_type env' target" using rt'[OF nR] .
    have "type_tyvars target \<subseteq> fset (TE_RuntimeTypeVars env')"
      by (rule is_runtime_type_tyvars_subset[OF rt_env'])
    then have tvs: "type_tyvars target \<subseteq> fset (TE_RuntimeTypeVars ?tb)"
      unfolding rtv_tb rtv_env' by auto
    show ?thesis
      by (rule is_runtime_type_transfer[OF rt_env' tvs equalityD1[OF gd_tb]])
  qed
  show "module_env_subst_runtime_ok ?s ?tb ?sb"
    unfolding module_env_subst_runtime_ok_def
  proof (intro allI impI)
    fix n assume nR: "n |\<in>| TE_RuntimeTypeVars ?sb"
    show "case fmlookup ?s n of
            Some ty' \<Rightarrow> is_runtime_type ?tb ty'
          | None \<Rightarrow> n |\<in>| TE_RuntimeTypeVars ?tb"
    proof (cases "n = name")
      case True
      have nR0: "name |\<in>| TE_RuntimeTypeVars env"
        using nR name_fi unfolding rtv_sb True by (auto split: if_splits)
      show ?thesis using rt_tb[OF nR0] True by simp
    next
      case False
      then have "n |\<in>| TE_RuntimeTypeVars ?tb"
        using nR unfolding rtv_sb rtv_tb by (auto split: if_splits)
      with False show ?thesis by simp
    qed
  qed
qed

(* A realization by a type that mentions no datatype adds no dependency
   between datatypes, so the elaborator's check (realization_cyclic) is not
   needed for it: the case of an extern type. *)
lemma realization_not_cyclic_no_datatypes:
  assumes acyc: "tyenv_first_ctor_acyclic env"
      and nodt: "type_datatypes target = {}"
  shows "\<not> realization_cyclic env name target"
proof -
  let ?s = "fmupd name target fmempty"
  have ran: "fmran' ?s = {target}"
    using fmran'_singleton_subst[of name target] unfolding singleton_subst_def .
  have le: "first_ctor_tables_le
              (fmmap (apply_subst_to_datactor ?s) (TE_DataCtors env)) (TE_DataCtorsByType env)
              (TE_DataCtors env) (TE_DataCtorsByType env)"
    unfolding first_ctor_tables_le_def
  proof (intro allI impI)
    fix d c cs dt tyvars payloadTy
    assume d: "fmlookup (TE_DataCtorsByType env) d = Some (c # cs)"
       and c: "fmlookup (fmmap (apply_subst_to_datactor ?s) (TE_DataCtors env)) c
                 = Some (dt, tyvars, payloadTy)"
    from c obtain entry where e: "fmlookup (TE_DataCtors env) c = Some entry"
        and e': "apply_subst_to_datactor ?s entry = (dt, tyvars, payloadTy)"
      by (cases "fmlookup (TE_DataCtors env) c") auto
    obtain dt0 tyvars0 payload0 where entry: "entry = (dt0, tyvars0, payload0)"
      by (cases entry) auto
    have p: "payloadTy = apply_subst ?s payload0" using e' entry by simp
    have "set (type_datatype_list payloadTy) \<subseteq> set (type_datatype_list payload0)"
      using type_datatype_list_subst[of ?s payload0] nodt
      unfolding p ran by (simp add: set_type_datatype_list)
    with d e entry
    show "\<exists>cs' dt' tyvars' payloadTy'.
            fmlookup (TE_DataCtorsByType env) d = Some (c # cs')
          \<and> fmlookup (TE_DataCtors env) c = Some (dt', tyvars', payloadTy')
          \<and> set (type_datatype_list payloadTy) \<subseteq> set (type_datatype_list payloadTy')"
      by blast
  qed
  show ?thesis
    unfolding realization_cyclic_def tyenv_first_ctor_acyclic_def
    using first_ctor_acyclic_mono[OF acyc[unfolded tyenv_first_ctor_acyclic_def] le]
    by (simp add: apply_subst_to_tyenv_def)
qed

(* Recording a realization "name |-> target" of one of the module's own
   abstract types preserves the invariant, given the elaborator's checks:
   the target is well-kinded (in particular its type variables are in scope,
   hence disjoint from the substitution domain), does not mention the name
   being realized, is a runtime type if the abstract type was declared
   non-ghost, and neither the name nor the target's type variables collide
   with any bound type parameter in scope. *)
lemma apply_realization_invariant:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and own: "name |\<in>| ownAbstract"
      and tv: "name |\<in>| TE_TypeVars env"
      and wk: "is_well_kinded env target"
      and noself: "name \<notin> type_tyvars target"
      and rt_ok: "name |\<in>| TE_RuntimeTypeVars env \<longrightarrow> is_runtime_type env target"
      and nocap: "\<not> realization_captures env elabEnv name target"
      and res: "apply_realization name target env elabEnv m = (env', elabEnv', m')"
      and cp_t: "is_complete_type target"
      and nocyc: "\<not> realization_cyclic env name target"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env' elabEnv' m'"
proof -
  let ?s = "fmupd name target fmempty"
  let ?\<sigma> = "CM_TypeSubst m"
  let ?\<sigma>' = "fmupd name target (fmmap (apply_subst ?s) ?\<sigma>)"
  \<comment> \<open>The singleton substitution's range is the (complete) target.\<close>
  have cp_s: "\<forall>ty \<in> fmran' ?s. is_complete_type ty"
    using fmran'_singleton_subst[of name target] cp_t
    unfolding singleton_subst_def by simp

  \<comment> \<open>The three components of the result.\<close>
  have env'_eq: "env' = (apply_subst_to_tyenv ?s env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
   and ee'_eq: "elabEnv' = elabEnv
           \<lparr> EE_Typedefs := fmupd name ([], target)
               (fmmap (\<lambda>(tyvars, ty). (tyvars, apply_subst ?s ty))
                      (EE_Typedefs elabEnv)) \<rparr>"
   and m'_eq: "m' = m \<lparr> CM_TypeSubst := ?\<sigma>' \<rparr>"
    using res unfolding apply_realization_def Let_def by auto

  \<comment> \<open>Unpack the invariant.\<close>
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and own_disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and tswk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and tsc: "typesubst_complete (CM_TypeSubst m)"
   and dom_own: "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract"
   and dom_td: "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)"
   and cap: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
   and fresh_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and fresh_fn: "\<forall>fname inf. fmlookup (TE_Functions env) fname = Some inf \<longrightarrow>
                    list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)"
   and cglb: "module_globals_well_typed env ctxGlobals"
   and glb: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
   and fnw: "module_functions_well_typed env (CM_Functions (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+

  \<comment> \<open>Standing facts about the state env and the new binding.\<close>
  have scope_env: "tyenv_module_scope env"
    by (rule elab_decls_invariant_module_scope[OF inv])
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have rtv_sub: "TE_RuntimeTypeVars env |\<subseteq>| TE_TypeVars env"
    using wf[unfolded tyenv_well_formed_def]
    unfolding tyenv_runtime_tyvars_subset_def by simp
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom ?\<sigma> = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  have name_dom: "name |\<notin>| fmdom ?\<sigma>"
    using tv tv_disj by (metis fempty_iff finter_iff)
  have name_m: "name |\<notin>| TE_TypeVars (CM_TyEnv m)"
    using own own_disj by (metis fempty_iff finter_iff)
  have cap_new: "finsert name (fset_of_list (type_tyvars_list target))
                   |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using nocap unfolding realization_captures_def by blast
  have tgt_tvs: "type_tyvars target \<subseteq> fset (TE_TypeVars env)"
    by (rule is_well_kinded_type_tyvars_subset[OF wk])
  have tv_disj': "\<And>x. x |\<in>| TE_TypeVars env \<Longrightarrow> x |\<notin>| fmdom ?\<sigma>"
    using tv_disj by (metis fempty_iff finter_iff)
  have tgt_dom: "type_tyvars target \<inter> fset (fmdom ?\<sigma>) = {}"
    using tgt_tvs tv_disj' by blast
  have comp: "?\<sigma>' = compose_subst ?s ?\<sigma>"
    by (rule realization_subst_compose[OF name_dom])

  \<comment> \<open>Field projections of the realized env.\<close>
  have tv_env': "TE_TypeVars env' = TE_TypeVars env |-| {|name|}"
   and rtv_env': "TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env |-| {|name|}"
   and abs_env': "TE_AbstractTypes env' = TE_AbstractTypes env |-| {|name|}"
    unfolding env'_eq by simp_all
  have dt_env': "TE_Datatypes env' = TE_Datatypes env"
   and gv_env': "TE_GlobalVars env' = fmmap (apply_subst ?s) (TE_GlobalVars env)"
   and fn_env': "TE_Functions env' = fmmap (apply_subst_to_funinfo ?s) (TE_Functions env)"
   and rty_env': "TE_ReturnType env' = TE_ReturnType env"
    unfolding env'_eq apply_subst_to_tyenv_def by simp_all
  \<comment> \<open>The realized env has no more ghost datatypes than the state env.\<close>
  have gd_env': "ghost_datatypes env' \<subseteq> ghost_datatypes env"
    by (rule apply_realization_ghost_datatypes
               [OF env'_eq abs_tv rtv_sub noself rt_ok[rule_format] cap_new])

  \<comment> \<open>The target at the realized env.\<close>
  have wk': "is_well_kinded env' target"
    by (rule is_well_kinded_shrink_tyvar[OF wk noself tv_env' dt_env'])
  have rt': "is_runtime_type env' target" if nR: "name |\<in>| TE_RuntimeTypeVars env"
  proof -
    have "is_runtime_type env target" using rt_ok nR by blast
    then show ?thesis
      by (rule is_runtime_type_shrink_tyvar[OF _ noself rtv_env' gd_env'])
  qed

  \<comment> \<open>The engine pass with the singleton substitution.\<close>
  have ok: "module_env_subst_ok ?s env' env"
   and ok_rt: "module_env_subst_runtime_ok ?s env' env"
    using apply_realization_subst_ok[OF env'_eq abs_tv rtv_sub wk' rt' cap_new] by blast+
  have absorb: "apply_subst_to_module_env ?s env' env = env'"
    by (rule apply_realization_state_absorb[OF env'_eq scope_env])

  \<comment> \<open>Conjunct 2: the state-env equation.\<close>
  have env_eq': "env' = module_context_env env0 m'"
    unfolding env'_eq m'_eq by (rule apply_realization_env_eq[OF env_eq name_dom])

  \<comment> \<open>Conjunct 3: the module invariant.\<close>
  have minv': "core_module_invariant m'"
    unfolding m'_eq
    by (rule apply_realization_module_invariant
               [OF minv env_eq name_dom name_m tgt_dom noself cap cap_new])

  \<comment> \<open>Conjunct 5: well-formedness of the realized env.\<close>
  have wf': "tyenv_well_formed env'"
  proof -
    have abs_target: "TE_AbstractTypes env' = TE_TypeVars env'"
      unfolding tv_env' abs_env' abs_tv by simp
    have rtv_target: "TE_RuntimeTypeVars env' |\<subseteq>| TE_TypeVars env'"
      unfolding tv_env' rtv_env' using rtv_sub by auto
    \<comment> \<open>The last clause is the elaborator's check of the realized env.\<close>
    have acyc': "tyenv_first_ctor_acyclic env'"
      using nocyc unfolding realization_cyclic_def env'_eq by simp
    have "tyenv_well_formed (apply_subst_to_module_env ?s env' env)"
      by (rule tyenv_well_formed_apply_subst_to_module_env
                 [OF wf ok ok_rt cp_s abs_tv abs_target rtv_target])
         (simp add: absorb acyc')
    then show ?thesis unfolding absorb .
  qed

  \<comment> \<open>Conjunct 6: the elab env over the realized env.\<close>
  have eewf': "elabenv_well_formed env' elabEnv'"
  proof -
    have td0: "typedefs_well_formed env (EE_Typedefs elabEnv)"
     and vd_ctor0: "nullary_data_ctors_consistent env elabEnv"
     and gc0: "ghost_constants_consistent env elabEnv"
     and vd0: "EE_CurrentFunctionVoid elabEnv \<longrightarrow> TE_ReturnType env = CoreTy_Record []"
      using eewf unfolding elabenv_well_formed_def by blast+
    have td': "typedefs_well_formed env' (EE_Typedefs elabEnv')"
      unfolding ee'_eq
      using apply_realization_typedefs[OF td0 env'_eq wk' cap_new] by simp
    have vd_ctor': "nullary_data_ctors_consistent env' elabEnv'"
      by (rule apply_realization_nullary_ctors[OF vd_ctor0 env'_eq])
         (simp add: ee'_eq)
    have gc': "ghost_constants_consistent env' elabEnv'"
      by (rule apply_realization_ghost_constants[OF gc0 env'_eq])
         (simp add: ee'_eq)
    have vd': "EE_CurrentFunctionVoid elabEnv' \<longrightarrow> TE_ReturnType env' = CoreTy_Record []"
      using vd0 rty_env' unfolding ee'_eq by simp
    show ?thesis
      unfolding elabenv_well_formed_def using td' vd_ctor' gc' vd' by simp
  qed

  \<comment> \<open>Conjunct 7b: the extended substitution's ranges are complete (the new
      target is, and the rewritten old ranges stay so).\<close>
  have tsc': "typesubst_complete ?\<sigma>'"
    unfolding typesubst_complete_def
  proof
    fix ty assume "ty \<in> fmran' ?\<sigma>'"
    then obtain n where lk: "fmlookup ?\<sigma>' n = Some ty"
      by (auto simp: fmlookup_ran'_iff)
    show "is_complete_type ty"
    proof (cases "n = name")
      case True
      then have "ty = target" using lk by simp
      then show ?thesis using cp_t by simp
    next
      case False
      then obtain ty0 where lk0: "fmlookup ?\<sigma> n = Some ty0"
                        and ty_eq: "ty = apply_subst ?s ty0"
        using lk by (cases "fmlookup ?\<sigma> n") auto
      have cp0: "is_complete_type ty0"
        using tsc lk0 unfolding typesubst_complete_def by (auto intro: fmran'I)
      show ?thesis
        unfolding ty_eq by (rule apply_subst_preserves_complete[OF cp0 cp_s])
    qed
  qed

  \<comment> \<open>Conjunct 7: the extended substitution's ranges are well-kinded.\<close>
  have tswk': "typesubst_well_kinded env' ?\<sigma>'"
    unfolding typesubst_well_kinded_def
  proof (intro allI impI)
    fix n ty assume lk: "fmlookup ?\<sigma>' n = Some ty"
    show "is_well_kinded env' ty"
    proof (cases "n = name")
      case True
      then have "ty = target" using lk by simp
      then show ?thesis using wk' by simp
    next
      case False
      then obtain ty0 where lk0: "fmlookup ?\<sigma> n = Some ty0"
                        and ty_eq: "ty = apply_subst ?s ty0"
        using lk by (cases "fmlookup ?\<sigma> n") auto
      have wk0: "is_well_kinded env ty0"
        using tswk lk0 unfolding typesubst_well_kinded_def by blast
      show ?thesis
        unfolding ty_eq
      proof (rule apply_subst_preserves_well_kinded[OF wk0])
        show "TE_Datatypes env' = TE_Datatypes env" by (rule dt_env')
      next
        fix k assume kT: "k |\<in>| TE_TypeVars env"
        show "case fmlookup ?s k of
                Some ty' \<Rightarrow> is_well_kinded env' ty'
              | None \<Rightarrow> k |\<in>| TE_TypeVars env'"
        proof (cases "k = name")
          case True then show ?thesis using wk' by simp
        next
          case False
          then have "k |\<in>| TE_TypeVars env'" unfolding tv_env' using kT by simp
          with False show ?thesis by simp
        qed
      qed
    qed
  qed

  \<comment> \<open>Conjuncts 4, 8, 9, 10: domains, coverage and capture of the extension.\<close>
  have own_disj': "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m') = {||}"
    unfolding m'_eq using own_disj by simp
  have dom_own': "fmdom ?\<sigma>' |\<subseteq>| ownAbstract"
    using dom_own own by auto
  have dom_td': "fmdom ?\<sigma>' |\<subseteq>| fmdom (EE_Typedefs elabEnv')"
    unfolding ee'_eq using dom_td by auto
  have sn': "subst_names ?\<sigma>'
               |\<subseteq>| finsert name (fset_of_list (type_tyvars_list target))
                     |\<union>| subst_names ?\<sigma>"
    unfolding comp
    using subst_names_compose_subset[of ?s ?\<sigma>] subst_names_singleton_subset by auto
  have cap_all: "(finsert name (fset_of_list (type_tyvars_list target))
                    |\<union>| subst_names ?\<sigma>) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using cap cap_new by (simp add: inf_sup_distrib2)
  have cap': "subst_names ?\<sigma>' |\<inter>| scope_bound_tyvars env' elabEnv' = {||}"
    by (rule empty_inter_mono
               [OF sn' apply_realization_scope_bound[OF env'_eq ee'_eq] cap_all])

  \<comment> \<open>Conjuncts 11, 12: metavariable freshness survives (nothing is added).\<close>
  have fresh_tv': "\<forall>n. n |\<in>| TE_TypeVars env' \<longrightarrow> tyvar_fresh_ok n 0"
    unfolding tv_env' using fresh_tv by auto
  have fresh_fn': "\<forall>fname inf. fmlookup (TE_Functions env') fname = Some inf \<longrightarrow>
                     list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)"
  proof (intro allI impI)
    fix fname inf assume "fmlookup (TE_Functions env') fname = Some inf"
    then obtain inf0 where lk0: "fmlookup (TE_Functions env) fname = Some inf0"
                       and i_eq: "inf = apply_subst_to_funinfo ?s inf0"
      unfolding fn_env' by (cases "fmlookup (TE_Functions env) fname") auto
    have "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf0)"
      using fresh_fn lk0 by blast
    then show "list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)"
      unfolding i_eq by simp
  qed

  \<comment> \<open>Conjunct 13 (and the context-globals conjunct): recorded global VALUES
      survive the singleton pass. The values themselves are untouched (they
      contain no types); their declared types move through the value-side
      substitution engine.\<close>
  have glb_transfer: "\<And>G. module_globals_well_typed env G
                        \<Longrightarrow> module_globals_well_typed env' G"
  proof -
    fix G assume gG: "module_globals_well_typed env G"
    show "module_globals_well_typed env' G"
      unfolding module_globals_well_typed_def
    proof (intro allI impI)
      fix gname v
      assume "fmlookup G gname = Some v"
      with gG obtain declTy
        where dlk: "fmlookup (TE_GlobalVars env) gname = Some declTy"
          and vt: "value_has_type env v declTy"
        unfolding module_globals_well_typed_def by blast
      have dlk': "fmlookup (TE_GlobalVars env') gname = Some (apply_subst ?s declTy)"
        unfolding gv_env' by (simp add: dlk)
      have "value_has_type (apply_subst_to_module_env ?s env' env) v
              (apply_subst ?s declTy)"
        by (rule value_has_type_subst_module_env[OF vt tyenv_well_formed_binders_distinct[OF wf] ok])
      then have vt': "value_has_type env' v (apply_subst ?s declTy)"
        unfolding absorb .
      show "\<exists>declTy'. fmlookup (TE_GlobalVars env') gname = Some declTy' \<and>
              value_has_type env' v declTy'"
        using dlk' vt' by blast
    qed
  qed
  have cglb': "module_globals_well_typed env' ctxGlobals"
    by (rule glb_transfer[OF cglb])
  have glb': "module_globals_well_typed env' (CM_GlobalVars (normalize_module m'))"
  proof -
    have glb_norm: "CM_GlobalVars (normalize_module m')
                      = CM_GlobalVars (normalize_module m)"
      unfolding m'_eq normalize_module_def by simp
    show ?thesis
      unfolding glb_norm by (rule glb_transfer[OF glb])
  qed

  \<comment> \<open>Conjunct 14: recorded function bodies re-typecheck at the realized
      body envs.\<close>
  have fnw': "module_functions_well_typed env' (CM_Functions (normalize_module m'))"
  proof -
    have normf': "CM_Functions (normalize_module m')
        = fmmap (\<lambda>f. f \<lparr> CF_Body := map_option (apply_subst_to_statement_list ?\<sigma>')
                                       (CF_Body f),
                              CF_Decreases := map_option (apply_subst_to_term ?\<sigma>')
                                                (CF_Decreases f) \<rparr>)
                (CM_Functions m)"
      unfolding m'_eq normalize_module_def by simp
    have normf0: "CM_Functions (normalize_module m)
        = fmmap (\<lambda>f. f \<lparr> CF_Body := map_option (apply_subst_to_statement_list ?\<sigma>)
                                       (CF_Body f),
                              CF_Decreases := map_option (apply_subst_to_term ?\<sigma>)
                                                (CF_Decreases f) \<rparr>)
                (CM_Functions m)"
      unfolding normalize_module_def by simp
    have st_comp: "\<And>stmts. apply_subst_to_statement_list ?\<sigma>' stmts
                     = apply_subst_to_statement_list ?s
                         (apply_subst_to_statement_list ?\<sigma> stmts)"
      unfolding apply_subst_to_statement_list_compose comp by (rule refl)
    have tm_comp: "\<And>tm. apply_subst_to_term ?\<sigma>' tm
                     = apply_subst_to_term ?s (apply_subst_to_term ?\<sigma> tm)"
      unfolding apply_subst_to_term_compose comp by (rule refl)
    show ?thesis
      unfolding module_functions_well_typed_def
    proof (intro allI impI)
      fix fname f'
      assume "fmlookup (CM_Functions (normalize_module m')) fname = Some f'"
      then obtain f0 where lk0: "fmlookup (CM_Functions m) fname = Some f0"
          and f'_eq: "f' = f0 \<lparr> CF_Body := map_option (apply_subst_to_statement_list ?\<sigma>')
                                              (CF_Body f0),
                                 CF_Decreases := map_option (apply_subst_to_term ?\<sigma>')
                                                   (CF_Decreases f0) \<rparr>"
        unfolding normf' by (cases "fmlookup (CM_Functions m) fname") auto
      let ?f\<sigma> = "f0 \<lparr> CF_Body := map_option (apply_subst_to_statement_list ?\<sigma>)
                                     (CF_Body f0),
                        CF_Decreases := map_option (apply_subst_to_term ?\<sigma>)
                                          (CF_Decreases f0) \<rparr>"
      have lkn: "fmlookup (CM_Functions (normalize_module m)) fname = Some ?f\<sigma>"
        unfolding normf0 by (simp add: lk0)
      from fnw lkn obtain info
        where ilk: "fmlookup (TE_Functions env) fname = Some info"
          and len\<sigma>: "length (CF_Args ?f\<sigma>) = length (FI_TmArgs info)"
          and dst\<sigma>: "distinct (CF_Args ?f\<sigma>)"
          and body\<sigma>: "case CF_Body ?f\<sigma> of
                        None \<Rightarrow> True
                      | Some body \<Rightarrow>
                          core_statement_list_type
                            (module_body_env_for env (CF_Args ?f\<sigma>) info)
                            (FI_Ghost info) body \<noteq> None"
          and ctr: "fun_contracts_well_typed env info"
          and decr\<sigma>: "has_valid_decreases_type
                        (module_body_env_for env (CF_Args ?f\<sigma>) info) (CF_Decreases ?f\<sigma>)"
        unfolding module_functions_well_typed_def by blast
      have decr: "has_valid_decreases_type
                    (module_body_env_for env (CF_Args f0) info)
                    (map_option (apply_subst_to_term ?\<sigma>) (CF_Decreases f0))"
        using decr\<sigma> by simp
      have len: "length (CF_Args f0) = length (FI_TmArgs info)" using len\<sigma> by simp
      have dst: "distinct (CF_Args f0)" using dst\<sigma> by simp
      have body: "case CF_Body f0 of
                    None \<Rightarrow> True
                  | Some body0 \<Rightarrow>
                      core_statement_list_type
                        (module_body_env_for env (CF_Args f0) info)
                        (FI_Ghost info)
                        (apply_subst_to_statement_list ?\<sigma> body0) \<noteq> None"
        using body\<sigma> by (cases "CF_Body f0") simp_all
      let ?info' = "apply_subst_to_funinfo ?s info"
      have ilk': "fmlookup (TE_Functions env') fname = Some ?info'"
        unfolding fn_env' by (simp add: ilk)
      have wf_be: "tyenv_well_formed (module_body_env_for env (CF_Args f0) info)"
        by (rule module_body_env_for_well_formed[OF wf ilk len])
      have name_fi: "name |\<notin>| fset_of_list (FI_TyArgs info)"
      proof -
        have "{|name|} |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
          by (rule empty_inter_mono
                     [OF _ scope_bound_tyvars_fun_entry[OF ilk] cap_new]) auto
        then show ?thesis by (metis fempty_iff finsertCI finter_iff)
      qed
      have fi_fresh: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes env = {||}"
        using wf ilk unfolding tyenv_well_formed_def tyenv_fun_tyvars_fresh_def by blast
      have ok_be: "module_env_subst_ok ?s
                     (module_body_env_for env' (CF_Args f0) ?info')
                     (module_body_env_for env (CF_Args f0) info)"
       and ok_rt_be: "module_env_subst_runtime_ok ?s
                     (module_body_env_for env' (CF_Args f0) ?info')
                     (module_body_env_for env (CF_Args f0) info)"
        using apply_realization_body_subst_ok
                [OF env'_eq abs_tv rtv_sub wk' rt' name_fi fi_fresh cap_new]
        by blast+
      have collapse: "apply_subst_to_module_env ?s
                        (module_body_env_for env' (CF_Args f0) ?info')
                        (module_body_env_for env (CF_Args f0) info)
                      = module_body_env_for env' (CF_Args f0) ?info'"
        by (rule apply_realization_body_collapse[OF env'_eq])
      have body': "case CF_Body f' of
                     None \<Rightarrow> True
                   | Some body \<Rightarrow>
                       core_statement_list_type
                         (module_body_env_for env' (CF_Args f') ?info')
                         (FI_Ghost ?info') body \<noteq> None"
      proof (cases "CF_Body f0")
        case None then show ?thesis using f'_eq by simp
      next
        case (Some body0)
        from body Some obtain envOut
          where typed: "core_statement_list_type
                          (module_body_env_for env (CF_Args f0) info)
                          (FI_Ghost info)
                          (apply_subst_to_statement_list ?\<sigma> body0) = Some envOut"
          by (cases "core_statement_list_type
                       (module_body_env_for env (CF_Args f0) info)
                       (FI_Ghost info)
                       (apply_subst_to_statement_list ?\<sigma> body0)") auto
        have "core_statement_list_type
                (apply_subst_to_module_env ?s
                   (module_body_env_for env' (CF_Args f0) ?info')
                   (module_body_env_for env (CF_Args f0) info))
                (FI_Ghost info)
                (apply_subst_to_statement_list ?s
                   (apply_subst_to_statement_list ?\<sigma> body0))
              = Some (apply_subst_to_module_env ?s
                         (module_body_env_for env' (CF_Args f0) ?info') envOut)"
          using core_statement_list_type_subst_module_env
                  [OF cp_s typed tyenv_well_formed_binders_distinct[OF wf_be] ok_be] ok_rt_be
          by blast
        then have "core_statement_list_type
                     (module_body_env_for env' (CF_Args f0) ?info')
                     (FI_Ghost info)
                     (apply_subst_to_statement_list ?\<sigma>' body0) \<noteq> None"
          unfolding collapse st_comp by simp
        then show ?thesis using f'_eq Some by simp
      qed
      have decr': "has_valid_decreases_type
                     (module_body_env_for env' (CF_Args f') ?info') (CF_Decreases f')"
      proof -
        have "has_valid_decreases_type
                (apply_subst_to_module_env ?s
                   (module_body_env_for env' (CF_Args f0) ?info')
                   (module_body_env_for env (CF_Args f0) info))
                (map_option (apply_subst_to_term ?s)
                   (map_option (apply_subst_to_term ?\<sigma>) (CF_Decreases f0)))"
          by (rule has_valid_decreases_type_subst_module_env
                     [OF decr tyenv_well_formed_binders_distinct[OF wf_be] ok_be cp_s])
        moreover have "map_option (apply_subst_to_term ?s)
                         (map_option (apply_subst_to_term ?\<sigma>) (CF_Decreases f0))
                       = map_option (apply_subst_to_term ?\<sigma>') (CF_Decreases f0)"
          by (cases "CF_Decreases f0") (simp_all add: tm_comp)
        ultimately show ?thesis
          unfolding collapse using f'_eq by simp
      qed
      \<comment> \<open>The contract terms move through the same singleton pass, at the
          contract body envs.\<close>
      have ctr': "fun_contracts_well_typed env' ?info'"
      proof (rule fun_contracts_well_typed_subst[OF ctr])
        fix names info'' tm
        assume which: "info'' = info \<or> info'' = post_funinfo info"
           and lenN: "length names = length (FI_TmArgs info'')"
           and typed: "core_term_type (module_body_env_for env names info'') Ghost tm
                         = Some CoreTy_Bool"
        have wf_n: "tyenv_well_formed (module_body_env_for env names info'')"
          using which
        proof (elim disjE)
          assume i: "info'' = info"
          show ?thesis
            unfolding i by (rule module_body_env_for_well_formed[OF wf ilk lenN[unfolded i]])
        next
          assume i: "info'' = post_funinfo info"
          show ?thesis
            unfolding i
            by (rule module_body_env_for_well_formed_post[OF wf ilk lenN[unfolded i]])
        qed
        have name_fi'': "name |\<notin>| fset_of_list (FI_TyArgs info'')"
          using which name_fi by auto
        have fi_fresh'': "fset_of_list (FI_TyArgs info'') |\<inter>| TE_AbstractTypes env = {||}"
          using which fi_fresh by auto
        have ok_n: "module_env_subst_ok ?s
                      (module_body_env_for env' names (apply_subst_to_funinfo ?s info''))
                      (module_body_env_for env names info'')"
          using apply_realization_body_subst_ok(1)
                  [OF env'_eq abs_tv rtv_sub wk' rt' name_fi'' fi_fresh'' cap_new] .
        have coll: "apply_subst_to_module_env ?s
                      (module_body_env_for env' names (apply_subst_to_funinfo ?s info''))
                      (module_body_env_for env names info'')
                    = module_body_env_for env' names (apply_subst_to_funinfo ?s info'')"
          by (rule apply_realization_body_collapse[OF env'_eq])
        show "core_term_type (module_body_env_for env' names (apply_subst_to_funinfo ?s info''))
                Ghost (apply_subst_to_term ?s tm) = Some CoreTy_Bool"
          using core_term_type_ghost_bool_subst_module_env
                  [OF typed tyenv_well_formed_binders_distinct[OF wf_n] ok_n cp_s]
          unfolding coll .
      qed
      show "\<exists>info'. fmlookup (TE_Functions env') fname = Some info' \<and>
              length (CF_Args f') = length (FI_TmArgs info') \<and>
              distinct (CF_Args f') \<and>
              (case CF_Body f' of
                 None \<Rightarrow> True
               | Some body \<Rightarrow>
                   core_statement_list_type
                     (module_body_env_for env' (CF_Args f') info')
                     (FI_Ghost info') body \<noteq> None) \<and>
              fun_contracts_well_typed env' info' \<and>
              has_valid_decreases_type
                (module_body_env_for env' (CF_Args f') info') (CF_Decreases f')"
      proof (intro exI[of _ ?info'] conjI)
        show "fmlookup (TE_Functions env') fname = Some ?info'" by (rule ilk')
        show "length (CF_Args f') = length (FI_TmArgs ?info')"
          using len f'_eq by simp
        show "distinct (CF_Args f')" using dst f'_eq by simp
        show "case CF_Body f' of
                None \<Rightarrow> True
              | Some body \<Rightarrow>
                  core_statement_list_type
                    (module_body_env_for env' (CF_Args f') ?info')
                    (FI_Ghost ?info') body \<noteq> None"
          by (rule body')
        show "fun_contracts_well_typed env' ?info'" by (rule ctr')
        show "has_valid_decreases_type
                (module_body_env_for env' (CF_Args f') ?info') (CF_Decreases f')"
          by (rule decr')
      qed
    qed
  qed

  show ?thesis
    unfolding elab_decls_invariant_def
  proof (intro conjI)
    show "elab_context_ok env0 ownAbstract" by (rule ctx)
    show "env' = module_context_env env0 m'" by (rule env_eq')
    show "core_module_invariant m'" by (rule minv')
    show "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m') = {||}" by (rule own_disj')
    show "tyenv_well_formed env'" by (rule wf')
    show "elabenv_well_formed env' elabEnv'" by (rule eewf')
    show "typesubst_well_kinded env' (CM_TypeSubst m')"
      unfolding m'_eq using tswk' by simp
    show "typesubst_complete (CM_TypeSubst m')"
      unfolding m'_eq using tsc' by simp
    show "fmdom (CM_TypeSubst m') |\<subseteq>| ownAbstract"
      unfolding m'_eq using dom_own' by simp
    show "fmdom (CM_TypeSubst m') |\<subseteq>| fmdom (EE_Typedefs elabEnv')"
      unfolding m'_eq using dom_td' by simp
    show "subst_names (CM_TypeSubst m') |\<inter>| scope_bound_tyvars env' elabEnv' = {||}"
      unfolding m'_eq using cap' by simp
    show "\<forall>n. n |\<in>| TE_TypeVars env' \<longrightarrow> tyvar_fresh_ok n 0" by (rule fresh_tv')
    show "\<forall>fname inf. fmlookup (TE_Functions env') fname = Some inf \<longrightarrow>
            list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs inf)" by (rule fresh_fn')
    show "module_globals_well_typed env' ctxGlobals" by (rule cglb')
    show "module_globals_well_typed env' (CM_GlobalVars (normalize_module m'))"
      by (rule glb')
    show "module_functions_well_typed env' (CM_Functions (normalize_module m'))"
      by (rule fnw')
  qed
qed

(* ---- Datatypes ---- *)

(* -------------------------------------------------------------------------- *)
(* Lookup/domain/commutation facts for the two constructor folds              *)
(* -------------------------------------------------------------------------- *)

(* tyenv_add_datatype registers the constructors with
   "fold (\<lambda>(cn, payload). fmupd cn (name, tyvars, payload)) ctors",
   and the elaborator registers arities with
   "fold (\<lambda>(cn, _, arity). fmupd cn arity) ctorInfo". The lemmas below give
   the lookup, domain and commutation behaviour of these folds. *)

(* A name not among the new constructors looks up as before. *)
lemma fold_ctor_upd_lookup_fresh:
  assumes "cn \<notin> fst ` set ctors"
  shows "fmlookup (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors M) cn = fmlookup M cn"
  using assms
proof (induction ctors arbitrary: M)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  obtain c1 p1 where c_eq: "c = (c1, p1)" by (cases c) auto
  have cn_ne: "cn \<noteq> c1" and cn_rest: "cn \<notin> fst ` set cs"
    using Cons.prems c_eq by auto
  show ?case
    using Cons.IH[OF cn_rest] cn_ne by (simp add: c_eq)
qed

(* Any entry of the folded map is either a new-shaped one or an old one. *)
lemma fold_ctor_upd_lookup_cases:
  assumes "fmlookup (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors M) cn = Some entry"
  shows "(\<exists>payload. (cn, payload) \<in> set ctors \<and> entry = (dtName, tyVars, payload))
         \<or> fmlookup M cn = Some entry"
  using assms
proof (induction ctors arbitrary: M)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  obtain c1 p1 where c_eq: "c = (c1, p1)" by (cases c) auto
  from Cons.prems have "fmlookup (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) cs
                          (fmupd c1 (dtName, tyVars, p1) M)) cn = Some entry"
    by (simp add: c_eq)
  from Cons.IH[OF this] show ?case
    using c_eq by (cases "cn = c1") auto
qed

(* With distinct constructor names, a registered constructor looks up exactly
   as registered. *)
lemma fold_ctor_upd_lookup_hit:
  assumes dist: "distinct (map fst ctors)"
      and mem: "(cn, payload) \<in> set ctors"
  shows "fmlookup (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors M) cn
           = Some (dtName, tyVars, payload)"
  using assms
proof (induction ctors arbitrary: M)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  obtain c1 p1 where c_eq: "c = (c1, p1)" by (cases c) auto
  show ?case
  proof (cases "(cn, payload) \<in> set cs")
    case True
    have "distinct (map fst cs)" using Cons.prems(1) by simp
    from Cons.IH[OF this True] show ?thesis by (simp add: c_eq)
  next
    case False
    with Cons.prems(2) c_eq have cn_eq: "cn = c1" and p_eq: "payload = p1" by auto
    have notin_cs: "cn \<notin> fst ` set cs"
      using Cons.prems(1) c_eq cn_eq by auto
    have "fmlookup (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) cs
            (fmupd c1 (dtName, tyVars, p1) M)) cn
            = fmlookup (fmupd c1 (dtName, tyVars, p1) M) cn"
      by (rule fold_ctor_upd_lookup_fresh[OF notin_cs])
    then show ?thesis using cn_eq p_eq by (simp add: c_eq)
  qed
qed

(* The fold lands on the right of a map union: fmupd goes pointwise through
   ++\<^sub>f (fmadd_fmupd), so the whole fold does. *)
lemma fold_ctor_upd_fmadd:
  "A ++\<^sub>f fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors M
     = fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors (A ++\<^sub>f M)"
proof (induction ctors arbitrary: M)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  show ?case by (cases c) (simp add: Cons.IH)
qed

(* Substituting through the folded map: if the substitution fixes every new
   payload, the fold commutes with the entry-wise substitution map. *)
lemma fold_ctor_upd_fmmap_subst:
  assumes idp: "\<And>cn payload. (cn, payload) \<in> set ctors \<Longrightarrow> apply_subst s payload = payload"
  shows "fmmap (apply_subst_to_datactor s)
           (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors M)
       = fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors
           (fmmap (apply_subst_to_datactor s) M)"
  using assms
proof (induction ctors arbitrary: M)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  obtain c1 p1 where c_eq: "c = (c1, p1)" by (cases c) auto
  have p1_id: "apply_subst s p1 = p1" using Cons.prems c_eq by auto
  have step: "fmmap (apply_subst_to_datactor s)
                (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) cs
                   (fmupd c1 (dtName, tyVars, p1) M))
              = fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) cs
                  (fmmap (apply_subst_to_datactor s) (fmupd c1 (dtName, tyVars, p1) M))"
    using Cons.prems by (intro Cons.IH) auto
  have upd: "fmmap (apply_subst_to_datactor s) (fmupd c1 (dtName, tyVars, p1) M)
               = fmupd c1 (dtName, tyVars, p1) (fmmap (apply_subst_to_datactor s) M)"
    by (simp add: fmmap_fmupd apply_subst_to_datactor_def p1_id)
  show ?case using step by (simp add: c_eq upd)
qed

(* Membership in the nullary-constructor name set built from ctorInfo. *)
lemma nullary_ctor_names_mem:
  "cn |\<in>| fset_of_list (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
     \<longleftrightarrow> (\<exists>pay. (cn, pay, True) \<in> set ctorInfo)"
  by (force simp: fset_of_list_elem)

(* -------------------------------------------------------------------------- *)
(* Datatype-growth variants of the env-monotonicity lemmas                    *)
(* -------------------------------------------------------------------------- *)

(* typedefs_well_formed_mono and typesubst_well_kinded_mono demand an
   UNCHANGED datatype table; registering a datatype grows it. These variants
   ask only that old entries survive. *)
lemma typedefs_well_formed_grow_datatypes:
  assumes twf: "typedefs_well_formed env tds"
      and tv: "TE_TypeVars env' = TE_TypeVars env"
      and dt: "\<And>n v. fmlookup (TE_Datatypes env) n = Some v
                 \<Longrightarrow> fmlookup (TE_Datatypes env') n = Some v"
  shows "typedefs_well_formed env' tds"
  unfolding typedefs_well_formed_def
proof (intro allI impI)
  fix name tyvars targetTy
  assume lk: "fmlookup tds name = Some (tyvars, targetTy)"
  have d: "distinct tyvars"
   and wk: "is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list tyvars \<rparr>)
                           targetTy"
    using twf lk unfolding typedefs_well_formed_def by blast+
  have "is_well_kinded (env' \<lparr> TE_TypeVars := TE_TypeVars env' |\<union>| fset_of_list tyvars \<rparr>)
                       targetTy"
  proof (rule is_well_kinded_mono[OF wk])
    show "fset (TE_TypeVars (env \<lparr> TE_TypeVars := TE_TypeVars env
                                     |\<union>| fset_of_list tyvars \<rparr>))
            \<subseteq> fset (TE_TypeVars (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                           |\<union>| fset_of_list tyvars \<rparr>))"
      by (simp add: tv)
  next
    fix n v
    assume "fmlookup (TE_Datatypes (env \<lparr> TE_TypeVars := TE_TypeVars env
                                             |\<union>| fset_of_list tyvars \<rparr>)) n = Some v"
    then have "fmlookup (TE_Datatypes env) n = Some v" by simp
    then show "fmlookup (TE_Datatypes (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                                 |\<union>| fset_of_list tyvars \<rparr>)) n = Some v"
      using dt by simp
  qed
  then show "distinct tyvars
             \<and> is_well_kinded (env' \<lparr> TE_TypeVars := TE_TypeVars env'
                                        |\<union>| fset_of_list tyvars \<rparr>) targetTy"
    using d by blast
qed

lemma typesubst_well_kinded_grow_datatypes:
  assumes ts: "typesubst_well_kinded env s"
      and tv: "TE_TypeVars env' = TE_TypeVars env"
      and dt: "\<And>n v. fmlookup (TE_Datatypes env) n = Some v
                 \<Longrightarrow> fmlookup (TE_Datatypes env') n = Some v"
  shows "typesubst_well_kinded env' s"
  unfolding typesubst_well_kinded_def
proof (intro allI impI)
  fix n ty
  assume "fmlookup s n = Some ty"
  then have wk: "is_well_kinded env ty"
    using ts unfolding typesubst_well_kinded_def by blast
  show "is_well_kinded env' ty"
  proof (rule is_well_kinded_mono[OF wk])
    show "fset (TE_TypeVars env) \<subseteq> fset (TE_TypeVars env')" by (simp add: tv)
  next
    fix n v assume "fmlookup (TE_Datatypes env) n = Some v"
    then show "fmlookup (TE_Datatypes env') n = Some v" by (rule dt)
  qed
qed

(* -------------------------------------------------------------------------- *)
(* tyenv_add_datatype: extension, well-formedness, state-env commutation      *)
(* -------------------------------------------------------------------------- *)

(* Locality of the ghost set: a datatype of env1 that is not ghost there is
   not ghost in an env2 that holds the same entries for env1's datatypes
   (env_local_agree) and has at least env1's runtime abstract types. This is
   the subst = fmempty instance of the substitution engine's lfp lemma: the
   payloads of env1's datatypes mention only datatypes of env1 and keep their
   entries, so env2's least fixpoint cannot reach them. *)
lemma env_local_agree_ghost_local:
  assumes agree: "env_local_agree env1 env2"
      and R: "R1 |\<subseteq>| R2"
      and dom: "dt |\<in>| fmdom (TE_Datatypes env1)"
      and ng: "dt \<notin> ghost_datatypes_r env1 R1"
  shows "dt \<notin> ghost_datatypes_r env2 R2"
proof (rule ghost_datatypes_r_subst_local[where D = "fset (fmdom (TE_Datatypes env1))"
                                            and subst = fmempty, OF _ _ _ _ _ _ ng])
  fix x assume "x \<in> fset (fmdom (TE_Datatypes env1))" "x |\<in>| fmdom (TE_Datatypes env2)"
  then show "x |\<in>| fmdom (TE_Datatypes env1)" by simp
next
  fix x assume x_D: "x \<in> fset (fmdom (TE_Datatypes env1))"
           and "x |\<in>| fmdom (TE_Datatypes env2)"
  have x_in: "x |\<in>| fmdom (TE_Datatypes env1)" using x_D by simp
  show "datatype_ctor_entries env2 x
          = map (\<lambda>(tyvars, payload). (tyvars, apply_subst fmempty payload))
                (datatype_ctor_entries env1 x)"
    using env_local_agree_ctor_entries[OF agree x_in] by (simp add: case_prod_beta)
next
  fix x tyvars payload d
  assume "x \<in> fset (fmdom (TE_Datatypes env1))" "x |\<in>| fmdom (TE_Datatypes env2)"
     and mem: "(tyvars, payload) \<in> set (datatype_ctor_entries env1 x)"
     and d_in: "d \<in> type_datatypes payload"
  obtain c dtName where lk: "fmlookup (TE_DataCtors env1) c = Some (dtName, tyvars, payload)"
    using datatype_ctor_entries_source[OF mem] by blast
  have "type_datatypes payload \<subseteq> fset (fmdom (TE_Datatypes env1))"
    using agree lk unfolding env_local_agree_def by blast
  then show "d \<in> fset (fmdom (TE_Datatypes env1))" using d_in by blast
next
  fix x tyvars payload n
  assume "x \<in> fset (fmdom (TE_Datatypes env1))" "x |\<in>| fmdom (TE_Datatypes env2)"
         "(tyvars, payload) \<in> set (datatype_ctor_entries env1 x)"
         "n |\<in>| fset_of_list tyvars"
  show "fmlookup fmempty n = None" by simp
next
  fix x tyvars payload n
  assume "x \<in> fset (fmdom (TE_Datatypes env1))" "x |\<in>| fmdom (TE_Datatypes env2)"
         "(tyvars, payload) \<in> set (datatype_ctor_entries env1 x)"
         "n \<in> type_tyvars payload"
     and n_R: "n |\<in>| R1"
  show "case fmlookup fmempty n of
          Some ty' \<Rightarrow> is_runtime_type_g (ghost_datatypes_r env2 R2) R2 ty'
        | None \<Rightarrow> n |\<in>| R2"
    using R n_R by (auto dest: fsubsetD)
next
  show "dt \<in> fset (fmdom (TE_Datatypes env1))" using dom by simp
qed

(* Adding a fresh datatype (fresh name, fresh constructor names) leaves every
   old datatype's entries alone: the old payloads are well-kinded in the old
   env, so they reach only old datatypes, whose entries are unchanged. *)
lemma env_local_agree_add_datatype:
  assumes pwk: "tyenv_payloads_well_kinded env"
      and btc: "tyenv_ctors_by_type_consistent env"
      and fresh_dt: "name |\<notin>| fmdom (TE_Datatypes env)"
      and fresh_ctors: "\<And>cn. cn \<in> fst ` set ctors \<Longrightarrow> cn |\<notin>| fmdom (TE_DataCtors env)"
  shows "env_local_agree env (tyenv_add_datatype name tyvars ctors env)"
  unfolding env_local_agree_def
proof (intro conjI allI impI)
  fix dt assume dt_in: "dt |\<in>| fmdom (TE_Datatypes env)"
  have ne: "dt \<noteq> name" using dt_in fresh_dt by blast
  show "fmlookup (TE_Datatypes (tyenv_add_datatype name tyvars ctors env)) dt
          = fmlookup (TE_Datatypes env) dt"
    unfolding tyenv_add_datatype_def using ne by simp
  show "fmlookup (TE_DataCtorsByType (tyenv_add_datatype name tyvars ctors env)) dt
          = fmlookup (TE_DataCtorsByType env) dt"
    unfolding tyenv_add_datatype_def using ne by simp
next
  fix dt cs c
  assume "dt |\<in>| fmdom (TE_Datatypes env)"
     and cs: "fmlookup (TE_DataCtorsByType env) dt = Some cs" and c_in: "c \<in> set cs"
  obtain tv p where "fmlookup (TE_DataCtors env) c = Some (dt, tv, p)"
    using btc cs c_in unfolding tyenv_ctors_by_type_consistent_def by blast
  then have "c |\<in>| fmdom (TE_DataCtors env)" by (rule fmdomI)
  then have "c \<notin> fst ` set ctors" using fresh_ctors by blast
  then show "fmlookup (TE_DataCtors (tyenv_add_datatype name tyvars ctors env)) c
               = fmlookup (TE_DataCtors env) c"
    unfolding tyenv_add_datatype_def by (simp add: fold_ctor_upd_lookup_fresh)
next
  fix c dt tv p assume lk: "fmlookup (TE_DataCtors env) c = Some (dt, tv, p)"
  have pwk_p: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tv \<rparr>) p"
    using pwk lk unfolding tyenv_payloads_well_kinded_def by blast
  show "type_datatypes p \<subseteq> fset (fmdom (TE_Datatypes env))"
    using is_well_kinded_type_datatypes_subset[OF pwk_p] by simp
next
  fix c dt tv p assume "fmlookup (TE_DataCtors env) c = Some (dt, tv, p)"
  show "\<forall>v \<in> type_tyvars p. v \<notin> set tv \<longrightarrow>
          fmlookup (TE_AbstractAllocLevels (tyenv_add_datatype name tyvars ctors env)) v
            = fmlookup (TE_AbstractAllocLevels env) v"
    unfolding tyenv_add_datatype_def by simp
qed

(* Hence an old datatype that is not ghost stays non-ghost when a fresh
   datatype is added (for any runtime abstract types R: the scope forms
   are covered too). *)
lemma ghost_datatypes_r_add_datatype_local:
  assumes pwk: "tyenv_payloads_well_kinded env"
      and btc: "tyenv_ctors_by_type_consistent env"
      and fresh_dt: "name |\<notin>| fmdom (TE_Datatypes env)"
      and fresh_ctors: "\<And>cn. cn \<in> fst ` set ctors \<Longrightarrow> cn |\<notin>| fmdom (TE_DataCtors env)"
      and dom: "dt |\<in>| fmdom (TE_Datatypes env)"
      and ng: "dt \<notin> ghost_datatypes_r env R"
  shows "dt \<notin> ghost_datatypes_r (tyenv_add_datatype name tyvars ctors env) R"
  by (rule env_local_agree_ghost_local
            [OF env_local_agree_add_datatype[OF pwk btc fresh_dt fresh_ctors] fsubset_refl dom ng])

(* Registering a datatype under fresh names is a tyenv extension. The
   freshness of the name in TE_DataCtorsByType is NOT a separate premise at
   the use site: it follows from freshness in TE_Datatypes via
   tyenv_bytype_dom_subset. *)
lemma tyenv_extends_add_datatype:
  assumes pwk: "tyenv_payloads_well_kinded env"
      and btc: "tyenv_ctors_by_type_consistent env"
      and fresh_dt: "name |\<notin>| fmdom (TE_Datatypes env)"
      and fresh_bt: "name |\<notin>| fmdom (TE_DataCtorsByType env)"
      and fresh_ctors: "\<And>cn. cn \<in> fst ` set ctors \<Longrightarrow> cn |\<notin>| fmdom (TE_DataCtors env)"
  shows "tyenv_extends env (tyenv_add_datatype name tyvars ctors env)"
proof -
  have dt: "\<And>n v. fmlookup (TE_Datatypes env) n = Some v \<Longrightarrow>
              fmlookup (fmupd name (length tyvars) (TE_Datatypes env)) n = Some v"
    using fresh_dt by (metis fmdomI fmupd_lookup)
  have bt: "\<And>n cs. fmlookup (TE_DataCtorsByType env) n = Some cs \<Longrightarrow>
              fmlookup (fmupd name (map fst ctors) (TE_DataCtorsByType env)) n = Some cs"
    using fresh_bt by (metis fmdomI fmupd_lookup)
  have dc: "\<And>n e. fmlookup (TE_DataCtors env) n = Some e \<Longrightarrow>
              fmlookup (fold (\<lambda>(cn, payload). fmupd cn (name, tyvars, payload)) ctors
                          (TE_DataCtors env)) n = Some e"
  proof -
    fix n e assume lk: "fmlookup (TE_DataCtors env) n = Some e"
    have "n \<notin> fst ` set ctors"
      using fresh_ctors fmdomI[OF lk] by blast
    then show "fmlookup (fold (\<lambda>(cn, payload). fmupd cn (name, tyvars, payload)) ctors
                           (TE_DataCtors env)) n = Some e"
      using fold_ctor_upd_lookup_fresh lk by metis
  qed
  have gd: "\<And>n. n |\<in>| fmdom (TE_Datatypes env) \<Longrightarrow> n \<notin> ghost_datatypes env
              \<Longrightarrow> n \<notin> ghost_datatypes
                        (env \<lparr> TE_Datatypes := fmupd name (length tyvars) (TE_Datatypes env),
                               TE_DataCtors := fold (\<lambda>(cn, payload). fmupd cn (name, tyvars, payload))
                                                    ctors (TE_DataCtors env),
                               TE_DataCtorsByType := fmupd name (map fst ctors)
                                                       (TE_DataCtorsByType env) \<rparr>)"
    using ghost_datatypes_r_add_datatype_local[OF pwk btc fresh_dt fresh_ctors]
    unfolding tyenv_add_datatype_def by simp
  show ?thesis
    unfolding tyenv_extends_def tyenv_add_datatype_def
    using dt bt dc gd by auto
qed

(* Registering a datatype with fresh names, nonempty distinct constructors
   and well-kinded, complete payloads preserves tyenv_well_formed. The payload
   hypothesis is phrased over exactly the env in which the elaborator
   kind-checked them; the datatype's type parameters must not shadow an
   abstract type (the binder-capture check). Whether the new datatype is
   ghost is immaterial: the ghost set is derived, and the old datatypes keep
   their ghost status (ghost_datatypes_r_add_datatype_local). *)
lemma tyenv_well_formed_add_datatype:
  assumes wf: "tyenv_well_formed env"
      and fresh_dt: "name |\<notin>| fmdom (TE_Datatypes env)"
      and fresh_ctors: "\<And>cn. cn \<in> fst ` set ctors \<Longrightarrow> cn |\<notin>| fmdom (TE_DataCtors env)"
      and nonempty: "ctors \<noteq> []"
      and dist_names: "distinct (map fst ctors)"
      and dist_tvs: "distinct tyvars"
      and tvs_abs: "fset_of_list tyvars |\<inter>| TE_AbstractTypes env = {||}"
      and wk_p: "\<And>cn payload. (cn, payload) \<in> set ctors \<Longrightarrow>
                   is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list tyvars \<rparr>) payload"
      and cp_p: "\<And>cn payload. (cn, payload) \<in> set ctors \<Longrightarrow> is_complete_type payload"
  shows "tyenv_well_formed (tyenv_add_datatype name tyvars ctors env)"
proof -
  let ?env' = "tyenv_add_datatype name tyvars ctors env"
  have vwk: "tyenv_vars_well_kinded env"
   and vrt: "tyenv_vars_runtime env"
   and gvs: "tyenv_ghost_vars_subset env"
   and rwk: "tyenv_return_type_well_kinded env"
   and rrt: "tyenv_return_type_runtime env"
   and rrc: "tyenv_return_type_complete env"
   and cons: "tyenv_ctors_consistent env"
   and pwk: "tyenv_payloads_well_kinded env"
   and pcp: "tyenv_payloads_complete env"
   and ctd: "tyenv_ctor_tyvars_distinct env"
   and cbt: "tyenv_ctors_by_type_consistent env"
   and fwk: "tyenv_fun_types_well_kinded env"
   and ftd: "tyenv_fun_tyvars_distinct env"
   and fgc: "tyenv_fun_ghost_constraint env"
   and frc: "tyenv_fun_return_types_complete env"
   and ctf: "tyenv_ctor_tyvars_fresh env"
   and ftf: "tyenv_fun_tyvars_fresh env"
   and rts: "tyenv_runtime_tyvars_subset env"
   and ats: "tyenv_abstract_types_subset env"
   and dne: "tyenv_datatypes_nonempty env"
    using wf unfolding tyenv_well_formed_def by blast+
  \<comment> \<open>Folded projections of the unchanged fields, and the three changed fields.\<close>
  have proj: "TE_LocalVars ?env' = TE_LocalVars env"
             "TE_GhostLocals ?env' = TE_GhostLocals env"
             "TE_GlobalVars ?env' = TE_GlobalVars env"
             "TE_TypeVars ?env' = TE_TypeVars env"
             "TE_RuntimeTypeVars ?env' = TE_RuntimeTypeVars env"
             "TE_AbstractTypes ?env' = TE_AbstractTypes env"
             "TE_ReturnType ?env' = TE_ReturnType env"
             "TE_FunctionGhost ?env' = TE_FunctionGhost env"
             "TE_Functions ?env' = TE_Functions env"
    by (simp_all add: tyenv_add_datatype_def)
  have dt_new: "TE_Datatypes ?env' = fmupd name (length tyvars) (TE_Datatypes env)"
   and dc_new: "TE_DataCtors ?env'
                  = fold (\<lambda>(cn, payload). fmupd cn (name, tyvars, payload)) ctors
                      (TE_DataCtors env)"
   and bt_new: "TE_DataCtorsByType ?env'
                  = fmupd name (map fst ctors) (TE_DataCtorsByType env)"
    by (simp_all add: tyenv_add_datatype_def)
  \<comment> \<open>Growth of the datatype table, and locality of the ghost set on its old
      domain (for any runtime abstract types, so for the scope forms too).\<close>
  have dt_grow: "\<And>n v. fmlookup (TE_Datatypes env) n = Some v
                   \<Longrightarrow> fmlookup (TE_Datatypes ?env') n = Some v"
    using fresh_dt unfolding dt_new by (metis fmdomI fmupd_lookup)
  have gd_local: "\<And>R n. n |\<in>| fmdom (TE_Datatypes env) \<Longrightarrow> n \<notin> ghost_datatypes_r env R
                    \<Longrightarrow> n \<notin> ghost_datatypes_r ?env' R"
    by (rule ghost_datatypes_r_add_datatype_local[OF pwk cbt fresh_dt fresh_ctors])
  \<comment> \<open>Entry dichotomy for the grown constructor table.\<close>
  have entry_cases: "\<And>cn dtName tyVars payload.
     fmlookup (TE_DataCtors ?env') cn = Some (dtName, tyVars, payload) \<Longrightarrow>
     ((cn, payload) \<in> set ctors \<and> dtName = name \<and> tyVars = tyvars)
     \<or> fmlookup (TE_DataCtors env) cn = Some (dtName, tyVars, payload)"
  proof -
    fix cn dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?env') cn = Some (dtName, tyVars, payload)"
    then have "fmlookup (fold (\<lambda>(c, p). fmupd c (name, tyvars, p)) ctors
                 (TE_DataCtors env)) cn = Some (dtName, tyVars, payload)"
      by (simp add: dc_new)
    from fold_ctor_upd_lookup_cases[OF this]
    show "((cn, payload) \<in> set ctors \<and> dtName = name \<and> tyVars = tyvars)
          \<or> fmlookup (TE_DataCtors env) cn = Some (dtName, tyVars, payload)"
      by auto
  qed
  \<comment> \<open>Transfer engines: well-kindedness survives the table growth, and
      runtime-ness of well-kinded types survives it too (the old datatypes
      keep their ghost status). Each comes in a bare and an
      overridden-tyvar-fields form.\<close>
  have wk_tr0: "\<And>ty. is_well_kinded env ty \<Longrightarrow> is_well_kinded ?env' ty"
  proof -
    fix ty assume w: "is_well_kinded env ty"
    show "is_well_kinded ?env' ty"
    proof (rule is_well_kinded_mono[OF w])
      show "fset (TE_TypeVars env) \<subseteq> fset (TE_TypeVars ?env')" by (simp add: proj)
    next
      fix n v assume "fmlookup (TE_Datatypes env) n = Some v"
      then show "fmlookup (TE_Datatypes ?env') n = Some v" by (rule dt_grow)
    qed
  qed
  have wk_tr: "\<And>tvs ty. is_well_kinded (env \<lparr> TE_TypeVars := tvs \<rparr>) ty
                 \<Longrightarrow> is_well_kinded (?env' \<lparr> TE_TypeVars := tvs \<rparr>) ty"
  proof -
    fix tvs ty assume w: "is_well_kinded (env \<lparr> TE_TypeVars := tvs \<rparr>) ty"
    show "is_well_kinded (?env' \<lparr> TE_TypeVars := tvs \<rparr>) ty"
    proof (rule is_well_kinded_mono[OF w])
      show "fset (TE_TypeVars (env \<lparr> TE_TypeVars := tvs \<rparr>))
              \<subseteq> fset (TE_TypeVars (?env' \<lparr> TE_TypeVars := tvs \<rparr>))" by simp
    next
      fix n v assume "fmlookup (TE_Datatypes (env \<lparr> TE_TypeVars := tvs \<rparr>)) n = Some v"
      then have "fmlookup (TE_Datatypes env) n = Some v" by simp
      then show "fmlookup (TE_Datatypes (?env' \<lparr> TE_TypeVars := tvs \<rparr>)) n = Some v"
        using dt_grow by simp
    qed
  qed
  have rt_tr0: "\<And>ty. is_well_kinded env ty \<Longrightarrow> is_runtime_type env ty
                  \<Longrightarrow> is_runtime_type ?env' ty"
  proof -
    fix ty assume w: "is_well_kinded env ty" and r: "is_runtime_type env ty"
    show "is_runtime_type ?env' ty"
    proof (rule is_runtime_type_transfer_mono[OF w r])
      show "fset (TE_RuntimeTypeVars env) \<subseteq> fset (TE_RuntimeTypeVars ?env')"
        by (simp add: proj)
    next
      fix n assume n_in: "n |\<in>| fmdom (TE_Datatypes env)" and ng: "n \<notin> ghost_datatypes env"
      show "n \<notin> ghost_datatypes ?env'"
        using gd_local[OF n_in ng] by (simp add: proj)
    qed
  qed
  have rt_tr: "\<And>tvs rtvs ty.
        is_well_kinded (env \<lparr> TE_TypeVars := tvs \<rparr>) ty \<Longrightarrow>
        is_runtime_type (env \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty \<Longrightarrow>
        is_runtime_type (?env' \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty"
  proof -
    fix tvs rtvs ty
    assume w: "is_well_kinded (env \<lparr> TE_TypeVars := tvs \<rparr>) ty"
       and r: "is_runtime_type (env \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty"
    have w_cong: "is_well_kinded (env \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty
                    = is_well_kinded (env \<lparr> TE_TypeVars := tvs \<rparr>) ty"
      by (rule is_well_kinded_cong_env) simp_all
    have w2: "is_well_kinded (env \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty"
      using w w_cong by simp
    show "is_runtime_type (?env' \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>) ty"
    proof (rule is_runtime_type_transfer_mono[OF w2 r])
      show "fset (TE_RuntimeTypeVars (env \<lparr> TE_TypeVars := tvs,
                                            TE_RuntimeTypeVars := rtvs \<rparr>))
              \<subseteq> fset (TE_RuntimeTypeVars (?env' \<lparr> TE_TypeVars := tvs,
                                                   TE_RuntimeTypeVars := rtvs \<rparr>))" by simp
    next
      fix n
      assume "n |\<in>| fmdom (TE_Datatypes (env \<lparr> TE_TypeVars := tvs,
                                               TE_RuntimeTypeVars := rtvs \<rparr>))"
         and ng: "n \<notin> ghost_datatypes (env \<lparr> TE_TypeVars := tvs,
                                               TE_RuntimeTypeVars := rtvs \<rparr>)"
      then have n_in: "n |\<in>| fmdom (TE_Datatypes env)" by simp
      have ng': "n \<notin> ghost_datatypes_r env (TE_AbstractTypes env |\<inter>| rtvs)"
        using ng by simp
      show "n \<notin> ghost_datatypes (?env' \<lparr> TE_TypeVars := tvs, TE_RuntimeTypeVars := rtvs \<rparr>)"
        using gd_local[OF n_in ng'] by (simp add: proj)
    qed
  qed
  \<comment> \<open>The seventeen clauses.\<close>
  have vwk': "tyenv_vars_well_kinded ?env'"
    unfolding tyenv_vars_well_kinded_def
  proof (intro conjI allI impI)
    fix n ty assume "fmlookup (TE_LocalVars ?env') n = Some ty"
    then have "fmlookup (TE_LocalVars env) n = Some ty" by (simp add: proj)
    then have "is_well_kinded env ty"
      using vwk unfolding tyenv_vars_well_kinded_def by blast
    then show "is_well_kinded ?env' ty" using wk_tr0 by blast
  next
    fix n ty assume "fmlookup (TE_GlobalVars ?env') n = Some ty"
    then have "fmlookup (TE_GlobalVars env) n = Some ty" by (simp add: proj)
    then have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env \<rparr>) ty"
      using vwk unfolding tyenv_vars_well_kinded_def by blast
    then have "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes env \<rparr>) ty"
      using wk_tr by blast
    then show "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env' \<rparr>) ty"
      by (simp add: proj)
  qed
  have vrt': "tyenv_vars_runtime ?env'"
    unfolding tyenv_vars_runtime_def
  proof (intro conjI allI impI)
    fix n ty
    assume "fmlookup (TE_LocalVars ?env') n = Some ty \<and> n |\<notin>| TE_GhostLocals ?env'"
    then have "fmlookup (TE_LocalVars env) n = Some ty" and "n |\<notin>| TE_GhostLocals env"
      by (simp_all add: proj)
    then have "is_runtime_type env ty" and "is_well_kinded env ty"
      using vrt vwk unfolding tyenv_vars_runtime_def tyenv_vars_well_kinded_def by blast+
    then show "is_runtime_type ?env' ty" using rt_tr0 by blast
  next
    fix n ty
    assume "fmlookup (TE_GlobalVars ?env') n = Some ty"
    then have lk: "fmlookup (TE_GlobalVars env) n = Some ty"
      by (simp add: proj)
    have "is_runtime_type (env \<lparr> TE_TypeVars := TE_AbstractTypes env,
                                 TE_RuntimeTypeVars := TE_AbstractTypes env
                                   |\<inter>| TE_RuntimeTypeVars env \<rparr>) ty"
      using vrt lk unfolding tyenv_vars_runtime_def by blast
    moreover have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env \<rparr>) ty"
      using vwk lk unfolding tyenv_vars_well_kinded_def by blast
    ultimately have "is_runtime_type (?env' \<lparr> TE_TypeVars := TE_AbstractTypes env,
                                              TE_RuntimeTypeVars := TE_AbstractTypes env
                                                |\<inter>| TE_RuntimeTypeVars env \<rparr>) ty"
      using rt_tr by blast
    then show "is_runtime_type (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env',
                                        TE_RuntimeTypeVars := TE_AbstractTypes ?env'
                                          |\<inter>| TE_RuntimeTypeVars ?env' \<rparr>) ty"
      by (simp add: proj)
  qed
  have gvs': "tyenv_ghost_vars_subset ?env'"
    using gvs unfolding tyenv_ghost_vars_subset_def by (simp add: proj)
  have rwk': "tyenv_return_type_well_kinded ?env'"
  proof -
    have "is_well_kinded env (TE_ReturnType env)"
      using rwk unfolding tyenv_return_type_well_kinded_def .
    then have "is_well_kinded ?env' (TE_ReturnType env)" using wk_tr0 by blast
    then show ?thesis
      unfolding tyenv_return_type_well_kinded_def by (simp add: proj)
  qed
  have rrt': "tyenv_return_type_runtime ?env'"
    unfolding tyenv_return_type_runtime_def
  proof (intro impI)
    assume "TE_FunctionGhost ?env' = NotGhost"
    then have "TE_FunctionGhost env = NotGhost" by (simp add: proj)
    then have "is_runtime_type env (TE_ReturnType env)"
      using rrt unfolding tyenv_return_type_runtime_def by simp
    moreover have "is_well_kinded env (TE_ReturnType env)"
      using rwk unfolding tyenv_return_type_well_kinded_def .
    ultimately have "is_runtime_type ?env' (TE_ReturnType env)"
      using rt_tr0 by blast
    then show "is_runtime_type ?env' (TE_ReturnType ?env')" by (simp add: proj)
  qed
  have cons': "tyenv_ctors_consistent ?env'"
    unfolding tyenv_ctors_consistent_def
  proof (intro allI impI)
    fix cn dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?env') cn = Some (dtName, tyVars, payload)"
    from entry_cases[OF this]
    show "fmlookup (TE_Datatypes ?env') dtName = Some (length tyVars)"
    proof (elim disjE conjE)
      assume "dtName = name" and "tyVars = tyvars"
      then show ?thesis by (simp add: dt_new)
    next
      assume "fmlookup (TE_DataCtors env) cn = Some (dtName, tyVars, payload)"
      then have "fmlookup (TE_Datatypes env) dtName = Some (length tyVars)"
        using cons unfolding tyenv_ctors_consistent_def by blast
      then show ?thesis using dt_grow by blast
    qed
  qed
  have pwk': "tyenv_payloads_well_kinded ?env'"
    unfolding tyenv_payloads_well_kinded_def
  proof (intro allI impI)
    fix cn dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?env') cn = Some (dtName, tyVars, payload)"
    from entry_cases[OF this]
    show "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                     |\<union>| fset_of_list tyVars \<rparr>) payload"
    proof (elim disjE conjE)
      assume mem: "(cn, payload) \<in> set ctors" and tvs_eq: "tyVars = tyvars"
      have "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes env
                                       |\<union>| fset_of_list tyvars \<rparr>) payload"
        using wk_tr wk_p[OF mem] by blast
      then show ?thesis using tvs_eq by (simp add: proj)
    next
      assume "fmlookup (TE_DataCtors env) cn = Some (dtName, tyVars, payload)"
      then have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                          |\<union>| fset_of_list tyVars \<rparr>) payload"
        using pwk unfolding tyenv_payloads_well_kinded_def by blast
      then have "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list tyVars \<rparr>) payload"
        using wk_tr by blast
      then show ?thesis by (simp add: proj)
    qed
  qed
  have pcp': "tyenv_payloads_complete ?env'"
    unfolding tyenv_payloads_complete_def
  proof (intro allI impI)
    fix cn dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?env') cn = Some (dtName, tyVars, payload)"
    from entry_cases[OF this] show "is_complete_type payload"
      using pcp cp_p unfolding tyenv_payloads_complete_def by blast
  qed
  have ctd': "tyenv_ctor_tyvars_distinct ?env'"
    unfolding tyenv_ctor_tyvars_distinct_def
  proof (intro allI impI)
    fix cn dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?env') cn = Some (dtName, tyVars, payload)"
    from entry_cases[OF this] show "distinct tyVars"
      using ctd dist_tvs unfolding tyenv_ctor_tyvars_distinct_def by blast
  qed
  have cbt': "tyenv_ctors_by_type_consistent ?env'"
    unfolding tyenv_ctors_by_type_consistent_def
  proof (intro allI impI)
    fix dtName cs ctorName
    assume lk: "fmlookup (TE_DataCtorsByType ?env') dtName = Some cs"
    show "ctorName \<in> set cs \<longleftrightarrow>
            (\<exists>tyVars payload.
               fmlookup (TE_DataCtors ?env') ctorName = Some (dtName, tyVars, payload))"
    proof (rule iffI)
      assume mem: "ctorName \<in> set cs"
      show "\<exists>tyVars payload.
              fmlookup (TE_DataCtors ?env') ctorName = Some (dtName, tyVars, payload)"
      proof (cases "dtName = name")
        case True
        then have "cs = map fst ctors" using lk by (simp add: bt_new)
        then have "ctorName \<in> fst ` set ctors" using mem by simp
        then obtain q where q_in: "q \<in> set ctors" and q_fst: "ctorName = fst q" by auto
        then obtain p where pmem: "(ctorName, p) \<in> set ctors" by (metis eq_fst_iff)
        have "fmlookup (TE_DataCtors ?env') ctorName = Some (name, tyvars, p)"
          unfolding dc_new by (rule fold_ctor_upd_lookup_hit[OF dist_names pmem])
        then show ?thesis using True by blast
      next
        case False
        then have lk_old: "fmlookup (TE_DataCtorsByType env) dtName = Some cs"
          using lk by (simp add: bt_new)
        obtain tyVars payload where
          old: "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
          using cbt lk_old mem unfolding tyenv_ctors_by_type_consistent_def by blast
        have "ctorName \<notin> fst ` set ctors"
          using fresh_ctors fmdomI[OF old] by blast
        then have "fmlookup (TE_DataCtors ?env') ctorName = Some (dtName, tyVars, payload)"
          unfolding dc_new using fold_ctor_upd_lookup_fresh old by metis
        then show ?thesis by blast
      qed
    next
      assume "\<exists>tyVars payload.
                fmlookup (TE_DataCtors ?env') ctorName = Some (dtName, tyVars, payload)"
      then obtain tyVars payload where
        l2: "fmlookup (TE_DataCtors ?env') ctorName = Some (dtName, tyVars, payload)"
        by blast
      from entry_cases[OF l2] show "ctorName \<in> set cs"
      proof (elim disjE conjE)
        assume mem2: "(ctorName, payload) \<in> set ctors" and dn: "dtName = name"
        have cs_eq: "cs = map fst ctors" using lk dn by (simp add: bt_new)
        have "ctorName \<in> fst ` set ctors" using mem2 by force
        then show ?thesis using cs_eq by simp
      next
        assume old: "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
        have "fmlookup (TE_Datatypes env) dtName = Some (length tyVars)"
          using cons old unfolding tyenv_ctors_consistent_def by blast
        then have "dtName \<noteq> name" using fresh_dt by (auto dest: fmdomI)
        then have lk_old: "fmlookup (TE_DataCtorsByType env) dtName = Some cs"
          using lk by (simp add: bt_new)
        then show ?thesis
          using cbt old unfolding tyenv_ctors_by_type_consistent_def by blast
      qed
    qed
  qed
  have fwk': "tyenv_fun_types_well_kinded ?env'"
    unfolding tyenv_fun_types_well_kinded_def
  proof (intro allI impI)
    fix funName info
    assume "fmlookup (TE_Functions ?env') funName = Some info"
    then have lk: "fmlookup (TE_Functions env) funName = Some info" by (simp add: proj)
    have argswk: "\<forall>ty \<in> fst ` set (FI_TmArgs info).
                    is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
     and retwk: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                         |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                                (FI_ReturnType info)"
      using fwk lk unfolding tyenv_fun_types_well_kinded_def by blast+
    have argswk': "\<forall>ty \<in> fst ` set (FI_TmArgs info).
                     is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes env
                                               |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
      using argswk wk_tr by blast
    have retwk': "is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                                 (FI_ReturnType info)"
      using retwk wk_tr by blast
    show "(\<forall>ty \<in> fst ` set (FI_TmArgs info).
             is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                       |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty)
          \<and> is_well_kinded (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                      |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                           (FI_ReturnType info)"
      using argswk' retwk' by (simp add: proj)
  qed
  have ftd': "tyenv_fun_tyvars_distinct ?env'"
    using ftd unfolding tyenv_fun_tyvars_distinct_def by (simp add: proj)
  have frc': "tyenv_fun_return_types_complete ?env'"
    using frc unfolding tyenv_fun_return_types_complete_def by (simp add: proj)
  have fgc': "tyenv_fun_ghost_constraint ?env'"
    unfolding tyenv_fun_ghost_constraint_def Let_def
  proof (intro allI impI)
    fix funName info
    assume "fmlookup (TE_Functions ?env') funName = Some info \<and> FI_Ghost info = NotGhost"
    then have lk: "fmlookup (TE_Functions env) funName = Some info"
          and ng: "FI_Ghost info = NotGhost"
      by (simp_all add: proj)
    have argswk: "\<forall>ty \<in> fst ` set (FI_TmArgs info).
                    is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
     and retwk: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                         |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                                (FI_ReturnType info)"
      using fwk lk unfolding tyenv_fun_types_well_kinded_def by blast+
    have argsrt: "\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
                    is_runtime_type (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                             |\<union>| fset_of_list (FI_TyArgs info),
                                           TE_RuntimeTypeVars :=
                                             (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                             |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
     and retrt: "is_runtime_type (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                          |\<union>| fset_of_list (FI_TyArgs info),
                                        TE_RuntimeTypeVars :=
                                          (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                          |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                                 (FI_ReturnType info)"
      using fgc lk ng unfolding tyenv_fun_ghost_constraint_def Let_def by blast+
    \<comment> \<open>Well-kindedness of the non-ghost parameter types, in the shape the
        transfer lemma wants.\<close>
    have argswk_ng: "\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
                       is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                               |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
      using ball_fst_imp_nonghost_params[OF argswk] .
    have argsrt': "\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
                     is_runtime_type (?env' \<lparr> TE_TypeVars := TE_AbstractTypes env
                                                |\<union>| fset_of_list (FI_TyArgs info),
                                              TE_RuntimeTypeVars :=
                                                (TE_AbstractTypes env
                                                   |\<inter>| TE_RuntimeTypeVars env)
                                                |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty"
      using argsrt argswk_ng rt_tr by blast
    have retrt': "is_runtime_type (?env' \<lparr> TE_TypeVars := TE_AbstractTypes env
                                             |\<union>| fset_of_list (FI_TyArgs info),
                                           TE_RuntimeTypeVars :=
                                             (TE_AbstractTypes env
                                                |\<inter>| TE_RuntimeTypeVars env)
                                             |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                                  (FI_ReturnType info)"
      using retrt retwk rt_tr by blast
    show "(\<forall>ty vor. (ty, vor, NotGhost) \<in> set (FI_TmArgs info) \<longrightarrow>
             is_runtime_type (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                        |\<union>| fset_of_list (FI_TyArgs info),
                                      TE_RuntimeTypeVars :=
                                        (TE_AbstractTypes ?env'
                                           |\<inter>| TE_RuntimeTypeVars ?env')
                                        |\<union>| fset_of_list (FI_TyArgs info) \<rparr>) ty)
          \<and> is_runtime_type (?env' \<lparr> TE_TypeVars := TE_AbstractTypes ?env'
                                       |\<union>| fset_of_list (FI_TyArgs info),
                                     TE_RuntimeTypeVars :=
                                       (TE_AbstractTypes ?env'
                                          |\<inter>| TE_RuntimeTypeVars ?env')
                                       |\<union>| fset_of_list (FI_TyArgs info) \<rparr>)
                            (FI_ReturnType info)"
      using argsrt' retrt' by (simp add: proj)
  qed
  \<comment> \<open>Binder freshness: the new constructors bind the datatype's parameters,
      which avoid the abstract types; the old entries are unchanged.\<close>
  have ctf': "tyenv_ctor_tyvars_fresh ?env'"
    unfolding tyenv_ctor_tyvars_fresh_def
  proof (intro allI impI)
    fix cn dtName tyVars payload
    assume "fmlookup (TE_DataCtors ?env') cn = Some (dtName, tyVars, payload)"
    from entry_cases[OF this]
    show "fset_of_list tyVars |\<inter>| TE_AbstractTypes ?env' = {||}"
    proof (elim disjE conjE)
      assume "tyVars = tyvars"
      then show ?thesis using tvs_abs unfolding proj(6) by simp
    next
      assume "fmlookup (TE_DataCtors env) cn = Some (dtName, tyVars, payload)"
      then show ?thesis
        using ctf unfolding tyenv_ctor_tyvars_fresh_def proj(6) by blast
    qed
  qed
  have ftf': "tyenv_fun_tyvars_fresh ?env'"
    using ftf unfolding tyenv_fun_tyvars_fresh_def by (simp add: proj)
  have rts': "tyenv_runtime_tyvars_subset ?env'"
    using rts unfolding tyenv_runtime_tyvars_subset_def by (simp add: proj)
  have ats': "tyenv_abstract_types_subset ?env'"
    using ats unfolding tyenv_abstract_types_subset_def by (simp add: proj)
  have dne': "tyenv_datatypes_nonempty ?env'"
  proof -
    have H1: "fmdom (TE_Datatypes ?env') |\<subseteq>| fmdom (TE_DataCtorsByType ?env')"
      using dne unfolding tyenv_datatypes_nonempty_def dt_new bt_new
      by (auto dest: fsubsetD)
    have H2: "\<And>dtName cs. fmlookup (TE_DataCtorsByType ?env') dtName = Some cs
                \<Longrightarrow> cs \<noteq> []"
    proof -
      fix dtName cs
      assume "fmlookup (TE_DataCtorsByType ?env') dtName = Some cs"
      then have "cs = map fst ctors
                 \<or> fmlookup (TE_DataCtorsByType env) dtName = Some cs"
        unfolding bt_new by (auto split: if_splits)
      then show "cs \<noteq> []"
        using nonempty dne unfolding tyenv_datatypes_nonempty_def by auto
    qed
    show ?thesis
      unfolding tyenv_datatypes_nonempty_def using H1 H2 by auto
  qed
  have rrc': "tyenv_return_type_complete ?env'"
    using rrc unfolding tyenv_return_type_complete_def by (simp add: proj)
  \<comment> \<open>The new datatype makes no first-constructor cycle: no payload mentions it
      (the payloads, old and new, are well-kinded in env, where it is not
      declared), and the old datatypes keep their first constructors.\<close>
  have fca': "tyenv_first_ctor_acyclic ?env'"
    unfolding tyenv_first_ctor_acyclic_def
  proof (rule first_ctor_acyclic_add_datatype[where name = name,
            OF tyenv_well_formed_first_ctor_acyclic[OF wf, unfolded tyenv_first_ctor_acyclic_def]])
    fix d c cs dt tvs p
    assume d: "fmlookup (TE_DataCtorsByType ?env') d = Some (c # cs)"
       and c: "fmlookup (TE_DataCtors ?env') c = Some (dt, tvs, p)"
       and ne: "d \<noteq> name"
    have d0: "fmlookup (TE_DataCtorsByType env) d = Some (c # cs)"
      using d ne unfolding bt_new by simp
    have "c \<in> set (c # cs)" by simp
    then obtain tv0 p0 where c0: "fmlookup (TE_DataCtors env) c = Some (d, tv0, p0)"
      using cbt d0 unfolding tyenv_ctors_by_type_consistent_def by blast
    have "c \<notin> fst ` set ctors"
      using fresh_ctors c0 by (blast dest: fmdomI)
    then have "fmlookup (TE_DataCtors ?env') c = fmlookup (TE_DataCtors env) c"
      unfolding dc_new by (rule fold_ctor_upd_lookup_fresh)
    with c c0 have "p0 = p" by simp
    with d0 c0
    show "\<exists>cs' dt' tyvars' payloadTy'.
            fmlookup (TE_DataCtorsByType env) d = Some (c # cs')
          \<and> fmlookup (TE_DataCtors env) c = Some (dt', tyvars', payloadTy')
          \<and> set (type_datatype_list p) \<subseteq> set (type_datatype_list payloadTy')"
      by blast
  next
    fix d c cs dt tvs p
    assume c: "fmlookup (TE_DataCtors ?env') c = Some (dt, tvs, p)"
    have "type_datatypes p \<subseteq> fset (fmdom (TE_Datatypes env))"
      using entry_cases[OF c]
    proof
      assume "(c, p) \<in> set ctors \<and> dt = name \<and> tvs = tyvars"
      then have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                          |\<union>| fset_of_list tyvars \<rparr>) p"
        using wk_p by blast
      from is_well_kinded_type_datatypes_subset[OF this] show ?thesis by simp
    next
      assume "fmlookup (TE_DataCtors env) c = Some (dt, tvs, p)"
      then have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                          |\<union>| fset_of_list tvs \<rparr>) p"
        using pwk unfolding tyenv_payloads_well_kinded_def by blast
      from is_well_kinded_type_datatypes_subset[OF this] show ?thesis by simp
    qed
    then show "name \<notin> set (type_datatype_list p)"
      using fresh_dt by (auto simp: set_type_datatype_list)
  qed
  show ?thesis
    unfolding tyenv_well_formed_def
    using vwk' vrt' gvs' rwk' rrt' cons' pwk' pcp' ctd' cbt' fwk' ftd' fgc' ctf'
          ftf' rts' ats' dne' rrc' frc' fca'
    by blast
qed

(* tyenv_add_datatype commutes with reconstructing the state env, provided
   the module's substitution fixes every new payload type. (The datatype and
   by-type tables are untouched by the substitution; the constructor fold
   passes through the map union and the entry-wise substitution map by the
   fold lemmas above.) *)
lemma module_context_env_add_datatype:
  assumes subst_id: "\<And>cn payload. (cn, payload) \<in> set ctors \<Longrightarrow>
                       apply_subst (CM_TypeSubst m) payload = payload"
  shows "tyenv_add_datatype name tyvars ctors (module_context_env env0 m)
           = module_context_env env0
               (m \<lparr> CM_TyEnv := tyenv_add_datatype name tyvars ctors (CM_TyEnv m) \<rparr>)"
  unfolding module_context_env_def apply_subst_to_tyenv_def tyenv_add_datatype_def
  by (simp add: fold_ctor_upd_fmadd fold_ctor_upd_fmmap_subst[OF subst_id])

(* -------------------------------------------------------------------------- *)
(* Correctness of the constructor elaboration                                 *)
(* -------------------------------------------------------------------------- *)

(* An elaborated constructor payload is well-kinded and complete; a constructor
   declared without a payload gets the unit payload CoreTy_Record []. *)
lemma elab_ctor_payload_correct:
  assumes wf: "tyenv_well_formed penv"
      and td: "typedefs_well_formed penv (EE_Typedefs pee)"
      and ep: "elab_ctor_payload penv pee payloadOpt = Inr payloadTy"
  shows "is_well_kinded penv payloadTy
         \<and> is_complete_type payloadTy
         \<and> (payloadOpt = None \<longrightarrow> payloadTy = CoreTy_Record [])"
proof (cases payloadOpt)
  case None
  then show ?thesis using ep by (auto simp: elab_ctor_payload_def)
next
  case (Some ty)
  then obtain pty where et: "elab_type penv pee Ghost ty = Inr pty"
      and cp: "is_complete_type pty" and eq: "payloadTy = pty"
    using ep by (auto simp: elab_ctor_payload_def split: sum.splits if_splits)
  then show ?thesis
    using elab_type_is_well_kinded(1)[OF td wf et] Some by simp
qed

(* elab_data_ctors returns the declared constructor names in order, and each
   payload type is well-kinded (in the env it elaborated in) and complete; a constructor
   declared without a payload (isNullary) gets the unit payload CoreTy_Record []
   (the shape nullary_data_ctors_consistent requires). *)
lemma elab_data_ctors_correct:
  assumes wf: "tyenv_well_formed penv"
      and td: "typedefs_well_formed penv (EE_Typedefs pee)"
      and ec: "elab_data_ctors penv pee dcs = Inr ctorInfo"
  shows "map fst ctorInfo = map (\<lambda>(_, n, _). n) dcs
         \<and> (\<forall>cn pay isNullary. (cn, pay, isNullary) \<in> set ctorInfo \<longrightarrow>
              is_well_kinded penv pay
              \<and> is_complete_type pay
              \<and> (isNullary \<longrightarrow> pay = CoreTy_Record []))"
  using ec
proof (induction dcs arbitrary: ctorInfo)
  case Nil
  then show ?case by simp
next
  case (Cons dc rest)
  obtain cloc cname payloadOpt where dc_eq: "dc = (cloc, cname, payloadOpt)"
    by (cases dc) auto
  \<comment> \<open>Peel the two scrutinees of the Cons clause, one at a time.\<close>
  have "\<exists>p. elab_ctor_payload penv pee payloadOpt = Inr p"
  proof (cases "elab_ctor_payload penv pee payloadOpt")
    case (Inl errs)
    then have "elab_data_ctors penv pee (dc # rest) = Inl errs"
      by (simp add: dc_eq)
    then show ?thesis using Cons.prems by simp
  next
    case (Inr p)
    then show ?thesis by blast
  qed
  then obtain payloadTy where
    pt: "elab_ctor_payload penv pee payloadOpt = Inr payloadTy"
    by blast
  have "\<exists>r. elab_data_ctors penv pee rest = Inr r"
  proof (cases "elab_data_ctors penv pee rest")
    case (Inl errs)
    then have "elab_data_ctors penv pee (dc # rest) = Inl errs"
      using pt by (simp add: dc_eq)
    then show ?thesis using Cons.prems by simp
  next
    case (Inr r)
    then show ?thesis by blast
  qed
  then obtain rest' where er: "elab_data_ctors penv pee rest = Inr rest'"
    by blast
  have info_eq: "ctorInfo = (cname, payloadTy, payloadOpt = None) # rest'"
    using Cons.prems pt er by (simp add: dc_eq)
  \<comment> \<open>Tail facts from the induction hypothesis.\<close>
  have tail_names: "map fst rest' = map (\<lambda>(_, n, _). n) rest"
   and tail_all: "\<forall>cn pay isNullary. (cn, pay, isNullary) \<in> set rest' \<longrightarrow>
                    is_well_kinded penv pay
                    \<and> is_complete_type pay
                    \<and> (isNullary \<longrightarrow> pay = CoreTy_Record [])"
    using Cons.IH[OF er] by blast+
  \<comment> \<open>The head payload is well-kinded and complete, and a payload-less
     declaration elaborates to the unit payload.\<close>
  have head_wk: "is_well_kinded penv payloadTy"
   and head_cp: "is_complete_type payloadTy"
   and head_shape: "payloadOpt = None \<longrightarrow> payloadTy = CoreTy_Record []"
    using elab_ctor_payload_correct[OF wf td pt] by blast+
  show ?case
  proof (rule conjI)
    show "map fst ctorInfo = map (\<lambda>(_, n, _). n) (dc # rest)"
      using tail_names by (simp add: info_eq dc_eq)
  next
    show "\<forall>cn pay isNullary. (cn, pay, isNullary) \<in> set ctorInfo \<longrightarrow>
            is_well_kinded penv pay
            \<and> is_complete_type pay
            \<and> (isNullary \<longrightarrow> pay = CoreTy_Record [])"
    proof (intro allI impI)
      fix cn pay isNullary
      assume "(cn, pay, isNullary) \<in> set ctorInfo"
      then consider
          (hd) "cn = cname" "pay = payloadTy" "isNullary = (payloadOpt = None)"
        | (tl) "(cn, pay, isNullary) \<in> set rest'"
        by (auto simp: info_eq)
      then show "is_well_kinded penv pay
                 \<and> is_complete_type pay
                 \<and> (isNullary \<longrightarrow> pay = CoreTy_Record [])"
      proof cases
        case hd
        then show ?thesis using head_wk head_cp head_shape by simp
      next
        case tl
        then show ?thesis using tail_all by blast
      qed
    qed
  qed
qed

(* -------------------------------------------------------------------------- *)
(* The bound-type-parameter footprint of a new datatype                       *)
(* -------------------------------------------------------------------------- *)

(* Every entry of the folded constructor table is either new-shaped (so its
   contribution to a union over the range is that of a new entry) or an old
   one. Companion of ffUnion_fmran_fmupd_member for the constructor fold. *)
lemma ffUnion_fmran_fold_ctor_member:
  assumes "x |\<in>| ffUnion (f |`| fmran (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors M))"
  shows "(\<exists>p. x |\<in>| f (dtName, tyVars, p)) \<or> x |\<in>| ffUnion (f |`| fmran M)"
proof -
  obtain e where
      e_ran: "e |\<in>| fmran (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors M)"
      and x_in: "x |\<in>| f e"
    using assms unfolding fmember_ffUnion_iff by auto
  obtain k where lk: "fmlookup (fold (\<lambda>(c, p). fmupd c (dtName, tyVars, p)) ctors M) k
                        = Some e"
    using e_ran by (auto simp: fmlookup_ran_iff)
  from fold_ctor_upd_lookup_cases[OF lk]
  show ?thesis
  proof (elim disjE exE conjE)
    fix p
    assume "(k, p) \<in> set ctors" and "e = (dtName, tyVars, p)"
    then show ?thesis using x_in by auto
  next
    assume "fmlookup M k = Some e"
    then have "e |\<in>| fmran M" by (rule fmranI)
    then have "f e |\<in>| f |`| fmran M" by simp
    then have "x |\<in>| ffUnion (f |`| fmran M)"
      unfolding fmember_ffUnion_iff using x_in by blast
    then show ?thesis by simp
  qed
qed

(* Registering a datatype grows scope_bound_tyvars by at most the datatype's
   own type parameters (each new constructor entry carries exactly them). *)
lemma scope_bound_tyvars_add_datatype:
  "scope_bound_tyvars (tyenv_add_datatype name tyvars ctors env) elabEnv2
     |\<subseteq>| fset_of_list tyvars |\<union>| scope_bound_tyvars env elabEnv2"
proof
  fix x
  assume "x |\<in>| scope_bound_tyvars (tyenv_add_datatype name tyvars ctors env)
                  elabEnv2"
  then consider
      (fn) "x |\<in>| ffUnion ((\<lambda>info. fset_of_list (FI_TyArgs info))
                             |`| fmran (TE_Functions env))"
    | (dc) "x |\<in>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars)
                             |`| fmran (fold (\<lambda>(cn, payload). fmupd cn (name, tyvars, payload))
                                          ctors (TE_DataCtors env)))"
    | (td) "x |\<in>| ffUnion ((\<lambda>(tyVars, _). fset_of_list tyVars)
                             |`| fmran (EE_Typedefs elabEnv2))"
    unfolding scope_bound_tyvars_def tyenv_add_datatype_def by auto
  then show "x |\<in>| fset_of_list tyvars |\<union>| scope_bound_tyvars env elabEnv2"
  proof cases
    case fn
    then show ?thesis unfolding scope_bound_tyvars_def by auto
  next
    case dc
    from ffUnion_fmran_fold_ctor_member[OF dc]
    show ?thesis
    proof (elim disjE exE)
      fix p :: CoreType
      assume "x |\<in>| (\<lambda>(_, tyVars, _). fset_of_list tyVars) (name, tyvars, p)"
      then show ?thesis by auto
    next
      assume "x |\<in>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars)
                               |`| fmran (TE_DataCtors env))"
      then show ?thesis unfolding scope_bound_tyvars_def by auto
    qed
  next
    case td
    then show ?thesis unfolding scope_bound_tyvars_def by auto
  qed
qed

(* -------------------------------------------------------------------------- *)
(* The invariant step for registering a datatype                              *)
(* -------------------------------------------------------------------------- *)

(* Registering a datatype (constructor table entries, by-type list, nullary
   constructor names) preserves the fold invariant. The constructor list is
   given in the elaborator's (name, payload, isNullary) form; the conclusion
   is phrased with the projection map and the nullary-name set exactly as the
   elaborator writes them. *)
lemma elab_decls_invariant_add_datatype:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and fresh_dt: "name |\<notin>| fmdom (TE_Datatypes env)"
      and nonempty: "ctorInfo \<noteq> []"
      and dist_names: "distinct (map fst ctorInfo)"
      and fresh_ctors: "\<And>cn. cn \<in> fst ` set ctorInfo \<Longrightarrow> \<not> term_name_in_scope env cn"
      and dist_tvs: "distinct tyvars"
      and nocap: "\<not> binder_captures env m tyvars"
      and wk_p: "\<And>cn pay v. (cn, pay, v) \<in> set ctorInfo \<Longrightarrow>
                   is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                            |\<union>| fset_of_list tyvars \<rparr>) pay"
      and cp_p: "\<And>cn pay v. (cn, pay, v) \<in> set ctorInfo \<Longrightarrow> is_complete_type pay"
      and shape: "\<And>cn pay. (cn, pay, True) \<in> set ctorInfo \<Longrightarrow> pay = CoreTy_Record []"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals
           (tyenv_add_datatype name tyvars (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo) env)
           (elabEnv \<lparr> EE_NullaryDataCtors :=
                        fset_of_list
                          (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
                        |\<union>| EE_NullaryDataCtors elabEnv \<rparr>)
           (m \<lparr> CM_TyEnv := tyenv_add_datatype name tyvars
                              (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo)
                              (CM_TyEnv m) \<rparr>)"
proof -
  let ?ctors = "map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo"
  let ?env' = "tyenv_add_datatype name tyvars ?ctors env"
  let ?ee' = "elabEnv \<lparr> EE_NullaryDataCtors :=
                          fset_of_list
                            (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
                          |\<union>| EE_NullaryDataCtors elabEnv \<rparr>"
  let ?m' = "m \<lparr> CM_TyEnv := tyenv_add_datatype name tyvars ?ctors (CM_TyEnv m) \<rparr>"
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and own_disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and swk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and tsc: "typesubst_complete (CM_TypeSubst m)"
   and dom_own: "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract"
   and dom_td: "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)"
   and cap_env: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and mv_fn: "\<forall>fname info. fmlookup (TE_Functions env) fname = Some info \<longrightarrow>
                 list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
   and cgwt: "module_globals_well_typed env ctxGlobals"
   and gwt: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
   and fwt: "module_functions_well_typed env (CM_Functions (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have cons: "tyenv_ctors_consistent env"
   and cbt: "tyenv_ctors_by_type_consistent env"
   and dne: "tyenv_datatypes_nonempty env"
   and pwk: "tyenv_payloads_well_kinded env"
    using wf unfolding tyenv_well_formed_def by blast+
  \<comment> \<open>The two views of the constructor list.\<close>
  have ctors_names: "map fst ?ctors = map fst ctorInfo"
    by (induction ctorInfo) auto
  have fst_sets: "fst ` set ?ctors = fst ` set ctorInfo"
    by (metis ctors_names set_map)
  have ctors_mem: "\<And>cn pay. (cn, pay) \<in> set ?ctors \<Longrightarrow> \<exists>ar. (cn, pay, ar) \<in> set ctorInfo"
    by force
  have ctors_mem2: "\<And>cn pay ar. (cn, pay, ar) \<in> set ctorInfo \<Longrightarrow> (cn, pay) \<in> set ?ctors"
    by force
  have nonempty': "?ctors \<noteq> []" using nonempty by simp
  have dist_names': "distinct (map fst ?ctors)" using dist_names ctors_names by presburger
  \<comment> \<open>Freshness of the new names in the relevant tables.\<close>
  have fresh_dc: "\<And>cn. cn \<in> fst ` set ?ctors \<Longrightarrow> cn |\<notin>| fmdom (TE_DataCtors env)"
  proof -
    fix cn assume "cn \<in> fst ` set ?ctors"
    then have "cn \<in> fst ` set ctorInfo" using fst_sets by simp
    then have "\<not> term_name_in_scope env cn" by (rule fresh_ctors)
    then show "cn |\<notin>| fmdom (TE_DataCtors env)"
      unfolding term_name_in_scope_def by blast
  qed
  have fresh_bt: "name |\<notin>| fmdom (TE_DataCtorsByType env)"
    using tyenv_bytype_dom_subset[OF cons cbt dne] fresh_dt by blast
  have ext: "tyenv_extends env ?env'"
    using tyenv_extends_add_datatype[OF pwk cbt fresh_dt fresh_bt fresh_dc] .
  \<comment> \<open>The datatype's parameters avoid the abstract types (the capture check,
      at module scope).\<close>
  have tvs_abs: "fset_of_list tyvars |\<inter>| TE_AbstractTypes env = {||}"
    using nocap unfolding binder_captures_def abs_tv by auto
  \<comment> \<open>Payload hypotheses in the pair view.\<close>
  have wk_p': "\<And>cn pay. (cn, pay) \<in> set ?ctors \<Longrightarrow>
                 is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                          |\<union>| fset_of_list tyvars \<rparr>) pay"
  proof -
    fix cn pay assume "(cn, pay) \<in> set ?ctors"
    then obtain ar where "(cn, pay, ar) \<in> set ctorInfo" using ctors_mem by blast
    then show "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                        |\<union>| fset_of_list tyvars \<rparr>) pay"
      by (rule wk_p)
  qed
  have cp_p': "\<And>cn pay. (cn, pay) \<in> set ?ctors \<Longrightarrow> is_complete_type pay"
  proof -
    fix cn pay assume "(cn, pay) \<in> set ?ctors"
    then obtain ar where "(cn, pay, ar) \<in> set ctorInfo" using ctors_mem by blast
    then show "is_complete_type pay" by (rule cp_p)
  qed
  have wf': "tyenv_well_formed ?env'"
    using tyenv_well_formed_add_datatype[OF wf fresh_dt fresh_dc nonempty' dist_names'
                                            dist_tvs tvs_abs wk_p' cp_p'] .
  \<comment> \<open>Folded projections of the changed and unchanged fields.\<close>
  have dt_new: "TE_Datatypes ?env' = fmupd name (length tyvars) (TE_Datatypes env)"
   and dc_new: "TE_DataCtors ?env'
                  = fold (\<lambda>(cn, payload). fmupd cn (name, tyvars, payload)) ?ctors
                      (TE_DataCtors env)"
   and tv_proj: "TE_TypeVars ?env' = TE_TypeVars env"
   and rtv_proj: "TE_RuntimeTypeVars ?env' = TE_RuntimeTypeVars env"
   and abs_proj: "TE_AbstractTypes ?env' = TE_AbstractTypes env"
   and ret_proj: "TE_ReturnType ?env' = TE_ReturnType env"
   and fn_proj: "TE_Functions ?env' = TE_Functions env"
    by (simp_all add: tyenv_add_datatype_def)
  have dt_grow: "\<And>n v. fmlookup (TE_Datatypes env) n = Some v
                   \<Longrightarrow> fmlookup (TE_Datatypes ?env') n = Some v"
    using fresh_dt unfolding dt_new by (metis fmdomI fmupd_lookup)
  \<comment> \<open>The substitution fixes every new payload (its type variables are among
      the state env's type variables and the datatype's parameters, both
      disjoint from the substitution domain).\<close>
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  have snames_tvs: "subst_names (CM_TypeSubst m) |\<inter>| fset_of_list tyvars = {||}"
    using nocap unfolding binder_captures_def by auto
  have tvs_dom_disj: "fset_of_list tyvars |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using nocap unfolding binder_captures_def subst_names_def by auto
  have subst_id: "\<And>cn pay. (cn, pay) \<in> set ?ctors \<Longrightarrow>
                    apply_subst (CM_TypeSubst m) pay = pay"
  proof -
    fix cn pay assume mem: "(cn, pay) \<in> set ?ctors"
    have disj: "TE_TypeVars (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                      |\<union>| fset_of_list tyvars \<rparr>)
                  |\<inter>| fmdom (CM_TypeSubst m) = {||}"
      by (simp add: abs_tv inf_sup_distrib2 tv_disj tvs_dom_disj)
    show "apply_subst (CM_TypeSubst m) pay = pay"
      using apply_subst_id_on_env_type[OF disj wk_p'[OF mem]] .
  qed
  \<comment> \<open>The individual conjuncts.\<close>
  have env_eq': "?env' = module_context_env env0 ?m'"
    using env_eq module_context_env_add_datatype subst_id by presburger
  have minv': "core_module_invariant ?m'"
  proof -
    have idem: "idempotent_subst (CM_TypeSubst m)"
     and cap_m: "capture_avoiding m"
     and fresh_m: "module_tyvars_fresh m"
     and disj: "fmdom (CM_TypeSubst m) |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
     and rtv: "TE_RuntimeTypeVars (CM_TyEnv m) |\<subseteq>| TE_TypeVars (CM_TyEnv m)"
     and scope: "tyenv_module_scope (CM_TyEnv m)"
      using minv unfolding core_module_invariant_def by blast+
    have cap': "capture_avoiding ?m'"
      unfolding capture_avoiding_def
    proof (intro conjI allI impI)
      fix funName info
      assume "fmlookup (TE_Functions (CM_TyEnv ?m')) funName = Some info"
      then have "fmlookup (TE_Functions (CM_TyEnv m)) funName = Some info"
        by (simp add: tyenv_add_datatype_def)
      then show "subst_names (CM_TypeSubst ?m') |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
        using cap_m unfolding capture_avoiding_def by simp
    next
      fix ctorName dtName tyVars payload
      assume "fmlookup (TE_DataCtors (CM_TyEnv ?m')) ctorName
                = Some (dtName, tyVars, payload)"
      then have "fmlookup (fold (\<lambda>(cn, p). fmupd cn (name, tyvars, p)) ?ctors
                   (TE_DataCtors (CM_TyEnv m))) ctorName = Some (dtName, tyVars, payload)"
        by (simp add: tyenv_add_datatype_def)
      from fold_ctor_upd_lookup_cases[OF this]
      show "subst_names (CM_TypeSubst ?m') |\<inter>| fset_of_list tyVars = {||}"
      proof (elim disjE exE conjE)
        fix p
        assume "(ctorName, p) \<in> set ?ctors"
           and "(dtName, tyVars, payload) = (name, tyvars, p)"
        then show ?thesis using snames_tvs by simp
      next
        assume "fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName
                  = Some (dtName, tyVars, payload)"
        then show ?thesis using cap_m unfolding capture_avoiding_def by fastforce
      qed
    qed
    \<comment> \<open>The datatype's parameters also avoid the module's own abstract types,
        which are among the state env's type variables and the substitution
        domain, both of which the capture check keeps them out of.\<close>
    have tvs_m: "fset_of_list tyvars |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
    proof -
      have abs_m: "TE_AbstractTypes (CM_TyEnv m) = TE_TypeVars (CM_TyEnv m)"
        using scope unfolding tyenv_module_scope_def by blast
      have tv_m: "TE_TypeVars (CM_TyEnv m) |\<subseteq>| TE_TypeVars env |\<union>| fmdom (CM_TypeSubst m)"
        unfolding env_eq module_context_env_tyvar_fields(1) by auto
      have tvs_tv: "fset_of_list tyvars |\<inter>| TE_TypeVars env = {||}"
        using nocap unfolding binder_captures_def by auto
      have "fset_of_list tyvars |\<inter>| (TE_TypeVars env |\<union>| fmdom (CM_TypeSubst m)) = {||}"
        using tvs_tv tvs_dom_disj by (simp add: finter_funion_distrib)
      then show ?thesis unfolding abs_m by (rule empty_inter_subset[OF _ tv_m])
    qed
    have fresh': "module_tyvars_fresh ?m'"
      unfolding module_tyvars_fresh_def
    proof (intro conjI)
      show "tyenv_ctor_tyvars_fresh (CM_TyEnv ?m')"
        unfolding tyenv_ctor_tyvars_fresh_def
      proof (intro allI impI)
        fix ctorName dtName tyVars payload
        assume "fmlookup (TE_DataCtors (CM_TyEnv ?m')) ctorName
                  = Some (dtName, tyVars, payload)"
        then have "fmlookup (fold (\<lambda>(cn, p). fmupd cn (name, tyvars, p)) ?ctors
                     (TE_DataCtors (CM_TyEnv m))) ctorName = Some (dtName, tyVars, payload)"
          by (simp add: tyenv_add_datatype_def)
        from fold_ctor_upd_lookup_cases[OF this]
        show "fset_of_list tyVars |\<inter>| TE_AbstractTypes (CM_TyEnv ?m') = {||}"
        proof (elim disjE exE conjE)
          fix p
          assume "(ctorName, p) \<in> set ?ctors"
             and "(dtName, tyVars, payload) = (name, tyvars, p)"
          then show ?thesis using tvs_m by (simp add: tyenv_add_datatype_def)
        next
          assume "fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName
                    = Some (dtName, tyVars, payload)"
          then have "fset_of_list tyVars |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
            using fresh_m unfolding module_tyvars_fresh_def tyenv_ctor_tyvars_fresh_def
            by blast
          then show ?thesis by (simp add: tyenv_add_datatype_def)
        qed
      qed
      show "tyenv_fun_tyvars_fresh (CM_TyEnv ?m')"
        using fresh_m unfolding module_tyvars_fresh_def tyenv_fun_tyvars_fresh_def
        by (simp add: tyenv_add_datatype_def)
    qed
    have disj': "fmdom (CM_TypeSubst ?m') |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}"
      using disj by (simp add: tyenv_add_datatype_def)
    have rtv': "TE_RuntimeTypeVars (CM_TyEnv ?m') |\<subseteq>| TE_TypeVars (CM_TyEnv ?m')"
      using rtv by (simp add: tyenv_add_datatype_def)
    have scope': "tyenv_module_scope (CM_TyEnv ?m')"
      using scope unfolding tyenv_module_scope_def tyenv_add_datatype_def by simp
    show ?thesis
      unfolding core_module_invariant_def
      using idem cap' fresh' disj' rtv' scope' by simp
  qed
  have own_disj': "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}"
    using own_disj by (simp add: tyenv_add_datatype_def)
  \<comment> \<open>The elab env stays well-formed over the grown env.\<close>
  have td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
   and void_old: "EE_CurrentFunctionVoid elabEnv \<longrightarrow> TE_ReturnType env = CoreTy_Record []"
    using eewf unfolding elabenv_well_formed_def by blast+
  have td': "typedefs_well_formed ?env' (EE_Typedefs elabEnv)"
    by (rule typedefs_well_formed_grow_datatypes[OF td tv_proj dt_grow])
  have nullary': "nullary_data_ctors_consistent ?env' ?ee'"
    unfolding nullary_data_ctors_consistent_def
  proof (intro allI impI)
    fix cn
    assume "cn |\<in>| EE_NullaryDataCtors ?ee'"
    then have "cn |\<in>| fset_of_list (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
                 \<or> cn |\<in>| EE_NullaryDataCtors elabEnv"
      by auto
    then show "\<exists>dtN tvs. fmlookup (TE_DataCtors ?env') cn
                 = Some (dtN, tvs, CoreTy_Record [])"
    proof (elim disjE)
      assume "cn |\<in>| fset_of_list (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))"
      then obtain pay where mem: "(cn, pay, True) \<in> set ctorInfo"
        using nullary_ctor_names_mem by metis
      have lk: "fmlookup (TE_DataCtors ?env') cn = Some (name, tyvars, pay)"
        unfolding dc_new
        by (rule fold_ctor_upd_lookup_hit[OF dist_names' ctors_mem2[OF mem]])
      then show ?thesis using shape[OF mem] by blast
    next
      assume "cn |\<in>| EE_NullaryDataCtors elabEnv"
      then obtain dtName' tyVars' where
        old_dc: "fmlookup (TE_DataCtors env) cn = Some (dtName', tyVars', CoreTy_Record [])"
        using eewf unfolding elabenv_well_formed_def nullary_data_ctors_consistent_def by blast
      have "cn \<notin> fst ` set ?ctors"
        using fresh_dc fmdomI[OF old_dc] by blast
      then have "fmlookup (TE_DataCtors ?env') cn = Some (dtName', tyVars', CoreTy_Record [])"
        unfolding dc_new using fold_ctor_upd_lookup_fresh old_dc by metis
      then show ?thesis by blast
    qed
  qed
  have gc0: "ghost_constants_consistent env elabEnv"
    using eewf unfolding elabenv_well_formed_def by blast
  have gc': "ghost_constants_consistent ?env' ?ee'"
    using gc0 unfolding ghost_constants_consistent_def
    by (simp add: tyenv_add_datatype_def)
  have eewf': "elabenv_well_formed ?env' ?ee'"
    unfolding elabenv_well_formed_def
    using td' nullary' gc' void_old ret_proj by simp
  \<comment> \<open>Substitution facts.\<close>
  have swk': "typesubst_well_kinded ?env' (CM_TypeSubst m)"
    by (rule typesubst_well_kinded_grow_datatypes[OF swk tv_proj dt_grow])
  have sbt_ee: "scope_bound_tyvars ?env' ?ee' = scope_bound_tyvars ?env' elabEnv"
    unfolding scope_bound_tyvars_def by simp
  have sbt_bound: "scope_bound_tyvars ?env' elabEnv
                     |\<subseteq>| fset_of_list tyvars |\<union>| scope_bound_tyvars env elabEnv"
    by (rule scope_bound_tyvars_add_datatype)
  have cap': "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars ?env' ?ee' = {||}"
  proof -
    have "subst_names (CM_TypeSubst m)
            |\<inter>| (fset_of_list tyvars |\<union>| scope_bound_tyvars env elabEnv) = {||}"
      by (simp add: inf_sup_distrib1 snames_tvs cap_env)
    then show ?thesis
      unfolding sbt_ee by (rule empty_inter_subset[OF _ sbt_bound])
  qed
  \<comment> \<open>Metavariable freshness.\<close>
  have mv_tv': "\<forall>n. n |\<in>| TE_TypeVars ?env' \<longrightarrow> tyvar_fresh_ok n 0"
    using mv_tv tv_proj by simp
  have mv_fn': "\<forall>fname info. fmlookup (TE_Functions ?env') fname = Some info \<longrightarrow>
                  list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
    using mv_fn fn_proj by simp
  \<comment> \<open>Recorded definitions stay well-typed in the grown env.\<close>
  have glb_same: "CM_GlobalVars (normalize_module ?m') = CM_GlobalVars (normalize_module m)"
    by (simp add: normalize_module_def)
  have fns_same: "CM_Functions (normalize_module ?m') = CM_Functions (normalize_module m)"
    by (simp add: normalize_module_def)
  have cgwt': "module_globals_well_typed ?env' ctxGlobals"
    by (rule module_globals_well_typed_tyenv_extends[OF cgwt ext cons])
  have gwt': "module_globals_well_typed ?env' (CM_GlobalVars (normalize_module ?m'))"
    unfolding glb_same
    by (rule module_globals_well_typed_tyenv_extends[OF gwt ext cons])
  have fresh_fn: "tyenv_fun_tyvars_fresh env"
    using wf unfolding tyenv_well_formed_def by blast
  have fwt': "module_functions_well_typed ?env' (CM_Functions (normalize_module ?m'))"
    unfolding fns_same
    by (rule module_functions_well_typed_tyenv_extends[OF fwt ext cons abs_proj fresh_fn])
  \<comment> \<open>Assemble.\<close>
  show ?thesis
    unfolding elab_decls_invariant_def
  proof (intro conjI)
    show "elab_context_ok env0 ownAbstract" using ctx .
    show "?env' = module_context_env env0 ?m'" using env_eq' .
    show "core_module_invariant ?m'" using minv' .
    show "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}" using own_disj' .
    show "tyenv_well_formed ?env'" using wf' .
    show "elabenv_well_formed ?env' ?ee'" using eewf' .
    show "typesubst_well_kinded ?env' (CM_TypeSubst ?m')" using swk' by simp
    show "typesubst_complete (CM_TypeSubst ?m')" using tsc by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| ownAbstract" using dom_own by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| fmdom (EE_Typedefs ?ee')" using dom_td by simp
    show "subst_names (CM_TypeSubst ?m') |\<inter>| scope_bound_tyvars ?env' ?ee' = {||}"
      using cap' by simp
    show "\<forall>n. n |\<in>| TE_TypeVars ?env' \<longrightarrow> tyvar_fresh_ok n 0" using mv_tv' .
    show "\<forall>fname info. fmlookup (TE_Functions ?env') fname = Some info \<longrightarrow>
            list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)" using mv_fn' .
    show "module_globals_well_typed ?env' ctxGlobals" using cgwt' .
    show "module_globals_well_typed ?env' (CM_GlobalVars (normalize_module ?m'))"
      using gwt' .
    show "module_functions_well_typed ?env' (CM_Functions (normalize_module ?m'))"
      using fwt' .
  qed
qed

(* The same step, but with the elaborator's own checks as premises: the
   constructor-list facts come from elab_data_ctors_correct, elaborated in the
   payload env (the env in which the elaborator kind-checks payloads). *)
lemma elab_decls_invariant_datatype_step:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and fresh_dt: "name |\<notin>| fmdom (TE_Datatypes env)"
      and ne_dcs: "dcs \<noteq> []"
      and dup_tvs: "first_duplicate_name (\<lambda>x. x) tyvars = None"
      and nocap: "\<not> binder_captures env m tyvars"
      and dup_ctors: "first_duplicate_name (\<lambda>(_, n, _). n) dcs = None"
      and fresh_ck: "find (\<lambda>(_, n, _). term_name_in_scope env n) dcs = None"
      and ec: "elab_data_ctors
                 (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars,
                        TE_RuntimeTypeVars :=
                          (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                          |\<union>| fset_of_list tyvars \<rparr>)
                 (elabEnv \<lparr> EE_Typedefs := tyvar_typedef_entries tyvars
                                             (EE_Typedefs elabEnv) \<rparr>)
                 dcs = Inr ctorInfo"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals
           (tyenv_add_datatype name tyvars (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo) env)
           (elabEnv \<lparr> EE_NullaryDataCtors :=
                        fset_of_list
                          (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
                        |\<union>| EE_NullaryDataCtors elabEnv \<rparr>)
           (m \<lparr> CM_TyEnv := tyenv_add_datatype name tyvars
                              (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo)
                              (CM_TyEnv m) \<rparr>)"
proof -
  let ?pEnv = "env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars,
                     TE_RuntimeTypeVars :=
                       (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                       |\<union>| fset_of_list tyvars \<rparr>"
  have wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope_env: "tyenv_module_scope env"
    using elab_decls_invariant_module_scope[OF inv] .
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have rtv_sub: "TE_RuntimeTypeVars env |\<subseteq>| TE_TypeVars env"
    using wf unfolding tyenv_well_formed_def tyenv_runtime_tyvars_subset_def by blast
  have tv_int: "TE_TypeVars env |\<inter>| TE_RuntimeTypeVars env = TE_RuntimeTypeVars env"
    using rtv_sub by (rule inf_absorb2)
  \<comment> \<open>The payload env is a plain tyvar-fields extension of the state env.\<close>
  have pEnv_eq: "?pEnv = env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list tyvars,
                               TE_RuntimeTypeVars := TE_RuntimeTypeVars env
                                                     |\<union>| fset_of_list tyvars \<rparr>"
    by (simp add: abs_tv tv_int)
  have wf_p: "tyenv_well_formed ?pEnv"
    unfolding pEnv_eq
    by (rule tyenv_well_formed_extend_tyvars[OF wf]) simp
  have td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
    using eewf unfolding elabenv_well_formed_def by blast
  have td_mono: "typedefs_well_formed ?pEnv (EE_Typedefs elabEnv)"
    by (rule typedefs_well_formed_mono[OF td]) (auto simp: abs_tv)
  have td_p: "typedefs_well_formed ?pEnv
                (EE_Typedefs (elabEnv \<lparr> EE_Typedefs :=
                   tyvar_typedef_entries tyvars (EE_Typedefs elabEnv) \<rparr>))"
    using typedefs_well_formed_tyvar_entries[OF td_mono, of tyvars] by auto
  \<comment> \<open>Facts from the constructor elaboration.\<close>
  have names_eq: "map fst ctorInfo = map (\<lambda>(_, n, _). n) dcs"
   and all_facts: "\<forall>cn pay isNullary. (cn, pay, isNullary) \<in> set ctorInfo \<longrightarrow>
                     is_well_kinded ?pEnv pay
                     \<and> is_complete_type pay
                     \<and> (isNullary \<longrightarrow> pay = CoreTy_Record [])"
    using elab_data_ctors_correct[OF wf_p td_p ec] by blast+
  have nonempty: "ctorInfo \<noteq> []"
  proof
    assume "ctorInfo = []"
    then have "map (\<lambda>(_, n, _). n) dcs = []" using names_eq by simp
    then show False using ne_dcs by simp
  qed
  have dist_names: "distinct (map fst ctorInfo)"
    using first_duplicate_name_None_implies_distinct[OF dup_ctors] names_eq by simp
  have dist_tvs: "distinct tyvars"
    using first_duplicate_name_None_implies_distinct[OF dup_tvs] by simp
  have fresh_ctors: "\<And>cn. cn \<in> fst ` set ctorInfo \<Longrightarrow> \<not> term_name_in_scope env cn"
  proof -
    fix cn assume "cn \<in> fst ` set ctorInfo"
    then have "cn \<in> set (map (\<lambda>(_, n, _). n) dcs)"
      by (metis names_eq set_map)
    then obtain x where x_in: "x \<in> set dcs" and cn_eq: "cn = (\<lambda>(_, n, _). n) x"
      by auto
    obtain xl xn xp where x_eq: "x = (xl, xn, xp)" by (cases x) auto
    have "\<not> (\<lambda>(_, n, _). term_name_in_scope env n) x"
      using fresh_ck x_in unfolding find_None_iff by blast
    then show "\<not> term_name_in_scope env cn"
      using cn_eq x_eq by simp
  qed
  have wk_p: "\<And>cn pay v. (cn, pay, v) \<in> set ctorInfo \<Longrightarrow>
                is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                         |\<union>| fset_of_list tyvars \<rparr>) pay"
  proof -
    fix cn pay v assume "(cn, pay, v) \<in> set ctorInfo"
    then have w: "is_well_kinded ?pEnv pay" using all_facts by blast
    have cong: "is_well_kinded ?pEnv pay
                  = is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                             |\<union>| fset_of_list tyvars \<rparr>) pay"
      by (rule is_well_kinded_cong_env) simp_all
    show "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env
                                   |\<union>| fset_of_list tyvars \<rparr>) pay"
      using w cong by simp
  qed
  have cp_p: "\<And>cn pay v. (cn, pay, v) \<in> set ctorInfo \<Longrightarrow> is_complete_type pay"
    using all_facts by blast
  have shape: "\<And>cn pay. (cn, pay, True) \<in> set ctorInfo \<Longrightarrow> pay = CoreTy_Record []"
    using all_facts by blast
  show ?thesis
    by (rule elab_decls_invariant_add_datatype[OF inv fresh_dt nonempty dist_names
              fresh_ctors dist_tvs nocap wk_p cp_p shape])
qed

(* A datatype without parameters binds no new type variables, so a
   realization that avoided capture before it was registered still does. *)
lemma realization_captures_add_datatype_nil:
  assumes nocap: "\<not> realization_captures env elabEnv name target"
      and td_eq: "EE_Typedefs elabEnv' = EE_Typedefs elabEnv"
  shows "\<not> realization_captures (tyenv_add_datatype dtname [] ctors env) elabEnv' name target"
proof -
  have sbt_ee: "scope_bound_tyvars (tyenv_add_datatype dtname [] ctors env) elabEnv'
                  = scope_bound_tyvars (tyenv_add_datatype dtname [] ctors env) elabEnv"
    unfolding scope_bound_tyvars_def td_eq ..
  have bnd: "scope_bound_tyvars (tyenv_add_datatype dtname [] ctors env) elabEnv
               |\<subseteq>| scope_bound_tyvars env elabEnv"
    using scope_bound_tyvars_add_datatype[of dtname "[]" ctors env elabEnv] by simp
  have old: "finsert name (fset_of_list (type_tyvars_list target))
               |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using nocap unfolding realization_captures_def by simp
  show ?thesis
    unfolding realization_captures_def sbt_ee
    using empty_inter_subset[OF old bnd] by simp
qed

(* The elimination rule for elab_datatype_decl success: one case per result
   shape (a realization of one of the module's own abstract types, or a plain
   new datatype). Each case names the elaborated constructor info, records
   the guards that must have passed, and states the defining equation of the
   result. *)
lemma elab_datatype_decl_Inr_elim:
  assumes ok: "elab_datatype_decl env elabEnv ownAbstract m dd
                 = Inr (env', elabEnv', m')"
  obtains (Realize) ctorInfo where
    "DD_Name dd |\<in>| TE_TypeVars env"
    "DD_Name dd |\<in>| ownAbstract"
    "DD_TyArgs dd = []"
    "DD_Name dd |\<notin>| fmdom (TE_Datatypes env)"
    "DD_Ctors dd \<noteq> []"
    "first_duplicate_name (\<lambda>x. x) (DD_TyArgs dd) = None"
    "\<not> binder_captures env m (DD_TyArgs dd)"
    "first_duplicate_name (\<lambda>(_, n, _). n) (DD_Ctors dd) = None"
    "find (\<lambda>(_, n, _). term_name_in_scope env n) (DD_Ctors dd) = None"
    "elab_data_ctors
       (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list (DD_TyArgs dd),
              TE_RuntimeTypeVars :=
                (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                |\<union>| fset_of_list (DD_TyArgs dd) \<rparr>)
       (elabEnv \<lparr> EE_Typedefs := tyvar_typedef_entries (DD_TyArgs dd)
                                   (EE_Typedefs elabEnv) \<rparr>)
       (DD_Ctors dd) = Inr ctorInfo"
    "\<not> realization_captures env elabEnv (DD_Name dd)
         (CoreTy_Datatype (DD_Name dd) [])"
    "\<not> (DD_Name dd |\<in>| TE_RuntimeTypeVars env
        \<and> \<not> is_runtime_type
              (tyenv_add_datatype (DD_Name dd) (DD_TyArgs dd)
                 (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo) env)
              (CoreTy_Datatype (DD_Name dd) []))"
    "apply_realization (DD_Name dd) (CoreTy_Datatype (DD_Name dd) [])
       (tyenv_add_datatype (DD_Name dd) (DD_TyArgs dd)
          (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo) env)
       (elabEnv \<lparr> EE_NullaryDataCtors :=
                    fset_of_list
                      (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
                    |\<union>| EE_NullaryDataCtors elabEnv \<rparr>)
       (m \<lparr> CM_TyEnv := tyenv_add_datatype (DD_Name dd) (DD_TyArgs dd)
                          (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo)
                          (CM_TyEnv m) \<rparr>)
     = (env', elabEnv', m')"
    "realization_alloc_ok
       (tyenv_add_datatype (DD_Name dd) (DD_TyArgs dd)
          (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo) env)
       (DD_Name dd) (CoreTy_Datatype (DD_Name dd) [])"
    "\<not> realization_cyclic
         (tyenv_add_datatype (DD_Name dd) (DD_TyArgs dd)
            (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo) env)
         (DD_Name dd) (CoreTy_Datatype (DD_Name dd) [])"
  | (Plain) ctorInfo where
    "DD_Name dd |\<notin>| TE_TypeVars env"
    "\<not> type_name_in_scope env elabEnv (DD_Name dd)"
    "DD_Ctors dd \<noteq> []"
    "first_duplicate_name (\<lambda>x. x) (DD_TyArgs dd) = None"
    "\<not> binder_captures env m (DD_TyArgs dd)"
    "first_duplicate_name (\<lambda>(_, n, _). n) (DD_Ctors dd) = None"
    "find (\<lambda>(_, n, _). term_name_in_scope env n) (DD_Ctors dd) = None"
    "elab_data_ctors
       (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list (DD_TyArgs dd),
              TE_RuntimeTypeVars :=
                (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                |\<union>| fset_of_list (DD_TyArgs dd) \<rparr>)
       (elabEnv \<lparr> EE_Typedefs := tyvar_typedef_entries (DD_TyArgs dd)
                                   (EE_Typedefs elabEnv) \<rparr>)
       (DD_Ctors dd) = Inr ctorInfo"
    "env' = tyenv_add_datatype (DD_Name dd) (DD_TyArgs dd)
              (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo) env"
    "elabEnv' = elabEnv \<lparr> EE_NullaryDataCtors :=
                            fset_of_list
                              (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
                            |\<union>| EE_NullaryDataCtors elabEnv \<rparr>"
    "m' = m \<lparr> CM_TyEnv := tyenv_add_datatype (DD_Name dd) (DD_TyArgs dd)
                            (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo)
                            (CM_TyEnv m) \<rparr>"
  using ok unfolding elab_datatype_decl_def Let_def
  by (auto split: if_splits option.splits sum.splits)

lemma elab_datatype_decl_invariant:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and fresh: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (DD_TyArgs dd)"
      and elab: "elab_datatype_decl env elabEnv ownAbstract m dd = Inr (env', elabEnv', m')"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env' elabEnv' m'"
  using elab
proof (cases rule: elab_datatype_decl_Inr_elim)
  case (Realize ctorInfo)
  \<comment> \<open>A realization of one of the module's own abstract types.\<close>
  note r = Realize(1) and own = Realize(2) and tv0 = Realize(3)
   and fresh_dt = Realize(4) and ne_dcs = Realize(5) and dup_tvs = Realize(6)
   and nocap = Realize(7) and dup_ctors = Realize(8) and find_ck = Realize(9)
   and ec = Realize(10) and g11 = Realize(11) and g10 = Realize(12)
   and res = Realize(13)
  let ?name = "DD_Name dd"
  let ?tyvars = "DD_TyArgs dd"
  let ?ctors1 = "map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo"
  let ?env1 = "tyenv_add_datatype ?name ?tyvars ?ctors1 env"
  let ?ee1 = "elabEnv \<lparr> EE_NullaryDataCtors :=
                          fset_of_list
                            (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
                          |\<union>| EE_NullaryDataCtors elabEnv \<rparr>"
  let ?m1 = "m \<lparr> CM_TyEnv := tyenv_add_datatype ?name ?tyvars ?ctors1 (CM_TyEnv m) \<rparr>"
  have inv1: "elab_decls_invariant env0 ownAbstract ctxGlobals ?env1 ?ee1 ?m1"
    by (rule elab_decls_invariant_datatype_step[OF inv fresh_dt ne_dcs dup_tvs nocap
              dup_ctors find_ck ec])
    \<comment> \<open>The remaining premises of the shared realization lemma.\<close>
    have tv1: "?name |\<in>| TE_TypeVars ?env1"
      using r by (simp add: tyenv_add_datatype_def)
    have wk1: "is_well_kinded ?env1 (CoreTy_Datatype ?name [])"
      by (simp add: tyenv_add_datatype_def tv0)
    have noself1: "?name \<notin> type_tyvars (CoreTy_Datatype ?name [])"
      by simp
    have rtv1: "TE_RuntimeTypeVars ?env1 = TE_RuntimeTypeVars env"
      by (simp add: tyenv_add_datatype_def)
    have rt1: "?name |\<in>| TE_RuntimeTypeVars ?env1 \<longrightarrow>
                 is_runtime_type ?env1 (CoreTy_Datatype ?name [])"
      unfolding rtv1 using g10 by blast
    have nocap1: "\<not> realization_captures ?env1 ?ee1 ?name (CoreTy_Datatype ?name [])"
      unfolding tv0 by (rule realization_captures_add_datatype_nil[OF g11]) simp
    have cp1: "is_complete_type (CoreTy_Datatype ?name [])" by simp
    show ?thesis
      by (rule apply_realization_invariant[OF inv1 own tv1 wk1 noself1 rt1 nocap1 res cp1
                                              Realize(15)])
next
  case (Plain ctorInfo)
  \<comment> \<open>An ordinary (non-realizing) datatype declaration.\<close>
  note notin = Plain(2) and ne_dcs = Plain(3) and dup_tvs = Plain(4)
   and nocap = Plain(5) and dup_ctors = Plain(6) and find_ck = Plain(7)
   and ec = Plain(8)
  have fresh_dt: "DD_Name dd |\<notin>| fmdom (TE_Datatypes env)"
    using notin unfolding type_name_in_scope_def by blast
  show ?thesis
    unfolding Plain(9) Plain(10) Plain(11)
    by (rule elab_decls_invariant_datatype_step[OF inv fresh_dt ne_dcs dup_tvs nocap
              dup_ctors find_ck ec])
qed

(* ---- Typedefs ---- *)

(* Recording a transparent typedef: only EE_Typedefs changes. *)
lemma elab_decls_invariant_add_typedef:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and dist: "distinct tyvars"
      and nocap: "\<not> binder_captures env m tyvars"
      and wk: "is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env
                                       |\<union>| fset_of_list tyvars \<rparr>) target"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env
           (elabEnv \<lparr> EE_Typedefs := fmupd name (tyvars, target) (EE_Typedefs elabEnv) \<rparr>) m"
proof -
  let ?ee' = "elabEnv \<lparr> EE_Typedefs := fmupd name (tyvars, target) (EE_Typedefs elabEnv) \<rparr>"
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and own_disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and swk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and tsc: "typesubst_complete (CM_TypeSubst m)"
   and dom_own: "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract"
   and dom_td: "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)"
   and cap_env: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and mv_fn: "\<forall>fname info. fmlookup (TE_Functions env) fname = Some info \<longrightarrow>
                 list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
   and cgwt: "module_globals_well_typed env ctxGlobals"
   and gwt: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
   and fwt: "module_functions_well_typed env (CM_Functions (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+
  \<comment> \<open>The elab env stays well-formed: the new entry is exactly the shape of
      the typedefs_well_formed clause.\<close>
  have td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
    using eewf unfolding elabenv_well_formed_def by blast
  have td': "typedefs_well_formed env (fmupd name (tyvars, target) (EE_Typedefs elabEnv))"
    unfolding typedefs_well_formed_def
  proof (intro allI impI)
    fix nm tvs tt
    assume lk: "fmlookup (fmupd name (tyvars, target) (EE_Typedefs elabEnv)) nm
                  = Some (tvs, tt)"
    show "distinct tvs
          \<and> is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list tvs \<rparr>) tt"
    proof (cases "nm = name")
      case True
      then have "tvs = tyvars" and "tt = target" using lk by auto
      then show ?thesis using dist wk by simp
    next
      case False
      then have "fmlookup (EE_Typedefs elabEnv) nm = Some (tvs, tt)" using lk by simp
      then show ?thesis using td unfolding typedefs_well_formed_def by blast
    qed
  qed
  have eewf': "elabenv_well_formed env ?ee'"
    using eewf td' unfolding elabenv_well_formed_def nullary_data_ctors_consistent_def by simp
  \<comment> \<open>Capture-avoidance: the new entry's parameters were binder-checked.\<close>
  have tv_disj: "subst_names (CM_TypeSubst m) |\<inter>| fset_of_list tyvars = {||}"
    using nocap unfolding binder_captures_def by auto
  have sbt': "scope_bound_tyvars env ?ee'
                |\<subseteq>| fset_of_list tyvars |\<union>| scope_bound_tyvars env elabEnv"
    by (rule scope_bound_tyvars_typedefs_upd)
  have cap': "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env ?ee' = {||}"
  proof -
    have "subst_names (CM_TypeSubst m)
            |\<inter>| (fset_of_list tyvars |\<union>| scope_bound_tyvars env elabEnv) = {||}"
      by (simp add: inf_sup_distrib1 tv_disj cap_env)
    then show ?thesis by (rule empty_inter_subset[OF _ sbt'])
  qed
  show ?thesis
    unfolding elab_decls_invariant_def
  proof (intro conjI)
    show "elab_context_ok env0 ownAbstract" using ctx .
    show "env = module_context_env env0 m" using env_eq .
    show "core_module_invariant m" using minv .
    show "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}" using own_disj .
    show "tyenv_well_formed env" using wf .
    show "elabenv_well_formed env ?ee'" using eewf' .
    show "typesubst_well_kinded env (CM_TypeSubst m)" using swk .
    show "typesubst_complete (CM_TypeSubst m)" using tsc .
    show "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract" using dom_own .
    show "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs ?ee')" using dom_td by auto
    show "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env ?ee' = {||}" using cap' .
    show "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0" using mv_tv .
    show "\<forall>fname info. fmlookup (TE_Functions env) fname = Some info \<longrightarrow>
            list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)" using mv_fn .
    show "module_globals_well_typed env ctxGlobals" using cgwt .
    show "module_globals_well_typed env (CM_GlobalVars (normalize_module m))" using gwt .
    show "module_functions_well_typed env (CM_Functions (normalize_module m))" using fwt .
  qed
qed

(* Recording a new abstract type ("type T;"): env, elabEnv and the module all
   gain the name (and its declared alloc level). *)
lemma elab_decls_invariant_add_abstract_type:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and notin: "\<not> type_name_in_scope env elabEnv name"
      and nobind: "name |\<notin>| scope_bound_tyvars env elabEnv"
      and fresh: "tyvar_fresh_ok name 0"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals
           (tyenv_add_abstract_type name ghost level env)
           (elabEnv \<lparr> EE_Typedefs := fmupd name ([], CoreTy_Var name)
                                           (EE_Typedefs elabEnv) \<rparr>)
           (m \<lparr> CM_TyEnv := tyenv_add_abstract_type name ghost level (CM_TyEnv m) \<rparr>)"
proof -
  let ?env' = "tyenv_add_abstract_type name ghost level env"
  let ?ee' = "elabEnv \<lparr> EE_Typedefs := fmupd name ([], CoreTy_Var name)
                                            (EE_Typedefs elabEnv) \<rparr>"
  let ?m' = "m \<lparr> CM_TyEnv := tyenv_add_abstract_type name ghost level (CM_TyEnv m) \<rparr>"
  have ctx: "elab_context_ok env0 ownAbstract"
   and env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and own_disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
   and swk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and tsc: "typesubst_complete (CM_TypeSubst m)"
   and dom_own: "fmdom (CM_TypeSubst m) |\<subseteq>| ownAbstract"
   and dom_td: "fmdom (CM_TypeSubst m) |\<subseteq>| fmdom (EE_Typedefs elabEnv)"
   and cap_env: "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
   and mv_tv: "\<forall>n. n |\<in>| TE_TypeVars env \<longrightarrow> tyvar_fresh_ok n 0"
   and mv_fn: "\<forall>fname info. fmlookup (TE_Functions env) fname = Some info \<longrightarrow>
                 list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
   and cgwt: "module_globals_well_typed env ctxGlobals"
   and gwt: "module_globals_well_typed env (CM_GlobalVars (normalize_module m))"
   and fwt: "module_functions_well_typed env (CM_Functions (normalize_module m))"
    using inv unfolding elab_decls_invariant_def by blast+
  \<comment> \<open>Freshness of the new name.\<close>
  have name_td: "name |\<notin>| fmdom (EE_Typedefs elabEnv)"
   and name_tv: "name |\<notin>| TE_TypeVars env"
    using notin unfolding type_name_in_scope_def by blast+
  have name_subst: "name |\<notin>| fmdom (CM_TypeSubst m)"
    using dom_td name_td by blast
  have name_own: "name |\<notin>| ownAbstract"
    using elab_decls_invariant_ownAbstract_cover[OF inv] name_tv name_subst by blast
  \<comment> \<open>The state-env equation.\<close>
  have env_eq': "?env' = module_context_env env0 ?m'"
    using module_context_env_add_abstract_type[OF name_subst] env_eq by simp
  \<comment> \<open>The new name is no bound type parameter of any entry in scope. The
      module's own entries appear in the state env (with the substitution
      applied, which keeps the binders), so the check against the state env's
      scope_bound_tyvars covers them.\<close>
  have ctor_new: "\<And>ctorName dtName tyVars payload.
                    fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)
                    \<Longrightarrow> name |\<notin>| fset_of_list tyVars"
    using scope_bound_tyvars_ctor_entry[where elabEnv = elabEnv] nobind by blast
  have fun_new: "\<And>funName info. fmlookup (TE_Functions env) funName = Some info
                    \<Longrightarrow> name |\<notin>| fset_of_list (FI_TyArgs info)"
    using scope_bound_tyvars_fun_entry[where elabEnv = elabEnv] nobind by (auto dest: fsubsetD)
  \<comment> \<open>The module invariant.\<close>
  have minv': "core_module_invariant ?m'"
  proof -
    have idem: "idempotent_subst (CM_TypeSubst m)"
     and cap: "capture_avoiding m"
     and fresh_m: "module_tyvars_fresh m"
     and disj: "fmdom (CM_TypeSubst m) |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
     and rtv: "TE_RuntimeTypeVars (CM_TyEnv m) |\<subseteq>| TE_TypeVars (CM_TyEnv m)"
     and scope: "tyenv_module_scope (CM_TyEnv m)"
      using minv unfolding core_module_invariant_def by blast+
    have cap': "capture_avoiding ?m'"
      using cap unfolding capture_avoiding_def tyenv_add_abstract_type_def by simp
    have abs': "TE_AbstractTypes (CM_TyEnv ?m') = finsert name (TE_AbstractTypes (CM_TyEnv m))"
      by (simp add: tyenv_add_abstract_type_def)
    have fresh': "module_tyvars_fresh ?m'"
      unfolding module_tyvars_fresh_def
    proof (intro conjI)
      show "tyenv_ctor_tyvars_fresh (CM_TyEnv ?m')"
        unfolding tyenv_ctor_tyvars_fresh_def
      proof (intro allI impI)
        fix ctorName dtName tyVars payload
        assume "fmlookup (TE_DataCtors (CM_TyEnv ?m')) ctorName = Some (dtName, tyVars, payload)"
        then have lkm: "fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName
                          = Some (dtName, tyVars, payload)"
          by (simp add: tyenv_add_abstract_type_def)
        have old: "fset_of_list tyVars |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
          using fresh_m lkm unfolding module_tyvars_fresh_def tyenv_ctor_tyvars_fresh_def
          by blast
        have lke: "fmlookup (TE_DataCtors env) ctorName
                     = Some (dtName, tyVars, apply_subst (CM_TypeSubst m) payload)"
        proof -
          have dcs: "TE_DataCtors env
                  = fmmap (apply_subst_to_datactor (CM_TypeSubst m))
                          (TE_DataCtors env0 ++\<^sub>f TE_DataCtors (CM_TyEnv m))"
            unfolding env_eq module_context_env_def apply_subst_to_tyenv_def by simp
          show ?thesis
            by (simp add: dcs lkm fmdomI[OF lkm] apply_subst_to_datactor_def)
        qed
        have "name |\<notin>| fset_of_list tyVars" by (rule ctor_new[OF lke])
        then show "fset_of_list tyVars |\<inter>| TE_AbstractTypes (CM_TyEnv ?m') = {||}"
          unfolding abs' using old by (auto simp: fset_eq_iff)
      qed
      show "tyenv_fun_tyvars_fresh (CM_TyEnv ?m')"
        unfolding tyenv_fun_tyvars_fresh_def
      proof (intro allI impI)
        fix funName info
        assume "fmlookup (TE_Functions (CM_TyEnv ?m')) funName = Some info"
        then have lkm: "fmlookup (TE_Functions (CM_TyEnv m)) funName = Some info"
          by (simp add: tyenv_add_abstract_type_def)
        have old: "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
          using fresh_m lkm unfolding module_tyvars_fresh_def tyenv_fun_tyvars_fresh_def
          by blast
        have lke: "fmlookup (TE_Functions env) funName
                     = Some (apply_subst_to_funinfo (CM_TypeSubst m) info)"
        proof -
          have fns: "TE_Functions env
                  = fmmap (apply_subst_to_funinfo (CM_TypeSubst m))
                          (TE_Functions env0 ++\<^sub>f TE_Functions (CM_TyEnv m))"
            unfolding env_eq module_context_env_def apply_subst_to_tyenv_def by simp
          show ?thesis
            by (simp add: fns lkm fmdomI[OF lkm])
        qed
        have "name |\<notin>| fset_of_list (FI_TyArgs info)"
          using fun_new[OF lke] by simp
        then show "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes (CM_TyEnv ?m') = {||}"
          unfolding abs' using old by (auto simp: fset_eq_iff)
      qed
    qed
    have disj': "fmdom (CM_TypeSubst ?m') |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}"
      using disj name_subst unfolding tyenv_add_abstract_type_def by simp
    have rtv': "TE_RuntimeTypeVars (CM_TyEnv ?m') |\<subseteq>| TE_TypeVars (CM_TyEnv ?m')"
      using rtv unfolding tyenv_add_abstract_type_def by (cases ghost) auto
    have scope': "tyenv_module_scope (CM_TyEnv ?m')"
      using scope unfolding tyenv_module_scope_def tyenv_add_abstract_type_def by simp
    show ?thesis
      unfolding core_module_invariant_def
      using idem cap' fresh' disj' rtv' scope' by simp
  qed
  \<comment> \<open>The realizable names stay disjoint from the module's own type variables.\<close>
  have own_disj': "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}"
    using own_disj name_own unfolding tyenv_add_abstract_type_def by simp
  \<comment> \<open>Well-formedness of the grown envs.\<close>
  have wf': "tyenv_well_formed ?env'"
    using tyenv_well_formed_add_abstract_type[OF wf ctor_new fun_new] .
  have eewf_grown: "elabenv_well_formed ?env' elabEnv"
    unfolding tyenv_add_abstract_type_as_grow
    by (rule elabenv_well_formed_grow_tyvar_fields[OF eewf])
  have tdg: "typedefs_well_formed ?env' (EE_Typedefs elabEnv)"
    using eewf_grown unfolding elabenv_well_formed_def by blast
  have name_tv': "name |\<in>| TE_TypeVars ?env'"
    unfolding tyenv_add_abstract_type_def by simp
  have td': "typedefs_well_formed ?env'
               (fmupd name ([], CoreTy_Var name) (EE_Typedefs elabEnv))"
    using typedefs_well_formed_upd_tyvar[OF tdg name_tv'] .
  have eewf': "elabenv_well_formed ?env' ?ee'"
    using eewf_grown td' unfolding elabenv_well_formed_def nullary_data_ctors_consistent_def by simp
  \<comment> \<open>Substitution facts.\<close>
  have swk': "typesubst_well_kinded ?env' (CM_TypeSubst m)"
    by (rule typesubst_well_kinded_mono[OF swk])
       (auto simp: tyenv_add_abstract_type_def)
  have sbt_cong: "scope_bound_tyvars ?env' ?ee' = scope_bound_tyvars env ?ee'"
    by (rule scope_bound_tyvars_cong_env)
       (simp_all add: tyenv_add_abstract_type_def)
  have sbt_sub: "scope_bound_tyvars env ?ee' |\<subseteq>| scope_bound_tyvars env elabEnv"
    using scope_bound_tyvars_typedefs_upd[where env = env and elabEnv = elabEnv
                                            and name = name and tvs = "[]"
                                            and ty = "CoreTy_Var name"]
    by simp
  have cap': "subst_names (CM_TypeSubst m) |\<inter>| scope_bound_tyvars ?env' ?ee' = {||}"
    unfolding sbt_cong by (rule empty_inter_subset[OF cap_env sbt_sub])
  \<comment> \<open>Metavariable freshness.\<close>
  have mv_tv': "\<forall>n. n |\<in>| TE_TypeVars ?env' \<longrightarrow> tyvar_fresh_ok n 0"
    using mv_tv fresh unfolding tyenv_add_abstract_type_def by auto
  have mv_fn': "\<forall>fname info. fmlookup (TE_Functions ?env') fname = Some info \<longrightarrow>
                  list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
    using mv_fn unfolding tyenv_add_abstract_type_def by simp
  \<comment> \<open>Recorded definitions stay well-typed in the grown env.\<close>
  have cons: "tyenv_ctors_consistent env"
    using wf unfolding tyenv_well_formed_def by blast
  have glb_same: "CM_GlobalVars (normalize_module ?m') = CM_GlobalVars (normalize_module m)"
    by (simp add: normalize_module_def)
  have fns_same: "CM_Functions (normalize_module ?m') = CM_Functions (normalize_module m)"
    by (simp add: normalize_module_def)
  have cgwt': "module_globals_well_typed ?env' ctxGlobals"
    unfolding tyenv_add_abstract_type_as_grow
    by (rule module_globals_well_typed_grow_tyvar_fields[OF cgwt cons])
  have gwt0: "module_globals_well_typed ?env' (CM_GlobalVars (normalize_module m))"
    unfolding tyenv_add_abstract_type_as_grow
    by (rule module_globals_well_typed_grow_tyvar_fields[OF gwt cons])
  have gwt': "module_globals_well_typed ?env' (CM_GlobalVars (normalize_module ?m'))"
    using gwt0 unfolding glb_same .
  have fwt0: "module_functions_well_typed ?env' (CM_Functions (normalize_module m))"
    unfolding tyenv_add_abstract_type_as_grow
    by (rule module_functions_well_typed_grow_tyvar_fields[OF fwt cons])
  have fwt': "module_functions_well_typed ?env' (CM_Functions (normalize_module ?m'))"
    using fwt0 unfolding fns_same .
  \<comment> \<open>Assemble.\<close>
  show ?thesis
    unfolding elab_decls_invariant_def
  proof (intro conjI)
    show "elab_context_ok env0 ownAbstract" using ctx .
    show "?env' = module_context_env env0 ?m'" using env_eq' .
    show "core_module_invariant ?m'" using minv' .
    show "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv ?m') = {||}" using own_disj' .
    show "tyenv_well_formed ?env'" using wf' .
    show "elabenv_well_formed ?env' ?ee'" using eewf' .
    show "typesubst_well_kinded ?env' (CM_TypeSubst ?m')" using swk' by simp
    show "typesubst_complete (CM_TypeSubst ?m')" using tsc by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| ownAbstract" using dom_own by simp
    show "fmdom (CM_TypeSubst ?m') |\<subseteq>| fmdom (EE_Typedefs ?ee')" using dom_td by auto
    show "subst_names (CM_TypeSubst ?m') |\<inter>| scope_bound_tyvars ?env' ?ee' = {||}"
      using cap' by simp
    show "\<forall>n. n |\<in>| TE_TypeVars ?env' \<longrightarrow> tyvar_fresh_ok n 0" using mv_tv' .
    show "\<forall>fname info. fmlookup (TE_Functions ?env') fname = Some info \<longrightarrow>
            list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)" using mv_fn' .
    show "module_globals_well_typed ?env' ctxGlobals" using cgwt' .
    show "module_globals_well_typed ?env' (CM_GlobalVars (normalize_module ?m'))"
      using gwt' .
    show "module_functions_well_typed ?env' (CM_Functions (normalize_module ?m'))"
      using fwt' .
  qed
qed

(* The elimination rule for elab_typedef_decl success: one case per branch of
   the elaborator (a realization of one of the module's own abstract types; a
   new abstract type; an ordinary transparent typedef; a realization by an
   extern type; a new extern type). Each case records the guards that must
   have passed and states the defining equations of the result. *)
lemma elab_typedef_decl_Inr_elim:
  assumes ok: "elab_typedef_decl env elabEnv ownAbstract m dt
                 = Inr (env', elabEnv', m')"
  obtains (Realize) ty target where
    "\<not> DT_Extern dt"
    "DT_Name dt |\<in>| TE_TypeVars env"
    "DT_Name dt |\<in>| ownAbstract"
    "DT_Definition dt = Some ty"
    "DT_TyArgs dt = []"
    "elab_type env elabEnv Ghost ty = Inr target"
    "DT_Name dt \<notin> type_tyvars target"
    "DT_Name dt |\<in>| TE_RuntimeTypeVars env \<longrightarrow> is_runtime_type env target"
    "\<not> realization_captures env elabEnv (DT_Name dt) target"
    "apply_realization (DT_Name dt) target env elabEnv m = (env', elabEnv', m')"
    "is_complete_type target"
    "realization_alloc_ok env (DT_Name dt) target"
    "\<not> realization_cyclic env (DT_Name dt) target"
  | (NewAbstract)
    "\<not> DT_Extern dt"
    "DT_Name dt |\<notin>| TE_TypeVars env"
    "\<not> type_name_in_scope env elabEnv (DT_Name dt)"
    "DT_Definition dt = None"
    "DT_TyArgs dt = []"
    "DT_Name dt |\<notin>| scope_bound_tyvars env elabEnv"
    "env' = tyenv_add_abstract_type (DT_Name dt) (DT_Ghost dt)
              (alloc_level_to_core (DT_AllocLevel dt)) env"
    "elabEnv' = elabEnv \<lparr> EE_Typedefs := fmupd (DT_Name dt)
                            ([], CoreTy_Var (DT_Name dt)) (EE_Typedefs elabEnv) \<rparr>"
    "m' = m \<lparr> CM_TyEnv := tyenv_add_abstract_type (DT_Name dt) (DT_Ghost dt)
                            (alloc_level_to_core (DT_AllocLevel dt)) (CM_TyEnv m) \<rparr>"
  | (Transparent) ty target where
    "\<not> DT_Extern dt"
    "DT_Name dt |\<notin>| TE_TypeVars env"
    "\<not> type_name_in_scope env elabEnv (DT_Name dt)"
    "DT_Definition dt = Some ty"
    "first_duplicate_name (\<lambda>x. x) (DT_TyArgs dt) = None"
    "\<not> binder_captures env m (DT_TyArgs dt)"
    "elab_type (env \<lparr> TE_TypeVars := TE_TypeVars env
                        |\<union>| fset_of_list (DT_TyArgs dt) \<rparr>)
               (elabEnv \<lparr> EE_Typedefs := tyvar_typedef_entries (DT_TyArgs dt)
                                           (EE_Typedefs elabEnv) \<rparr>)
               Ghost ty = Inr target"
    "env' = env"
    "elabEnv' = elabEnv \<lparr> EE_Typedefs := fmupd (DT_Name dt) (DT_TyArgs dt, target)
                                           (EE_Typedefs elabEnv) \<rparr>"
    "m' = m"
  | (ExternRealize)
    "DT_Extern dt"
    "DT_Ghost dt \<noteq> Ghost"
    "DT_TyArgs dt = []"
    "DT_Name dt |\<in>| TE_TypeVars env"
    "DT_Name dt |\<in>| ownAbstract"
    "realization_alloc_ok env (DT_Name dt)
       (CoreTy_Extern (DT_Name dt) (alloc_level_to_core (DT_AllocLevel dt)))"
    "\<not> realization_captures env elabEnv (DT_Name dt)
       (CoreTy_Extern (DT_Name dt) (alloc_level_to_core (DT_AllocLevel dt)))"
    "apply_realization (DT_Name dt)
       (CoreTy_Extern (DT_Name dt) (alloc_level_to_core (DT_AllocLevel dt)))
       env elabEnv m = (env', elabEnv', m')"
  | (ExternNew)
    "DT_Extern dt"
    "DT_Ghost dt \<noteq> Ghost"
    "DT_TyArgs dt = []"
    "DT_Name dt |\<notin>| TE_TypeVars env"
    "\<not> type_name_in_scope env elabEnv (DT_Name dt)"
    "env' = env"
    "elabEnv' = elabEnv \<lparr> EE_Typedefs := fmupd (DT_Name dt)
                            ([], CoreTy_Extern (DT_Name dt) (alloc_level_to_core (DT_AllocLevel dt)))
                            (EE_Typedefs elabEnv) \<rparr>"
    "m' = m"
proof -
  \<comment> \<open>Peel the guards one at a time - a single auto with the full split set
      does not terminate on this definition.\<close>
  show thesis
  proof (cases "DT_Extern dt")
    case True
    note ext = True
    let ?target = "CoreTy_Extern (DT_Name dt) (alloc_level_to_core (DT_AllocLevel dt))"
    have ng: "DT_Ghost dt \<noteq> Ghost"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "DT_Ghost dt = Ghost") (auto simp: ext)
    have noargs: "DT_TyArgs dt = []"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "DT_TyArgs dt = []") (auto simp: ext ng)
    show thesis
    proof (cases "DT_Name dt |\<in>| TE_TypeVars env")
      case True
      \<comment> \<open>A realization of an abstract type in scope by the extern type.\<close>
      have own: "DT_Name dt |\<in>| ownAbstract"
        using ok unfolding elab_typedef_decl_def Let_def
        by (cases "DT_Name dt |\<in>| ownAbstract") (auto simp: ext ng noargs True)
      have aok: "realization_alloc_ok env (DT_Name dt) ?target"
        using ok unfolding elab_typedef_decl_def Let_def
        by (cases "realization_alloc_ok env (DT_Name dt) ?target")
           (auto simp: ext ng noargs True own)
      have nocap: "\<not> realization_captures env elabEnv (DT_Name dt) ?target"
        using ok unfolding elab_typedef_decl_def Let_def
        by (cases "realization_captures env elabEnv (DT_Name dt) ?target")
           (auto simp: ext ng noargs True own aok)
      have res: "apply_realization (DT_Name dt) ?target env elabEnv m
                   = (env', elabEnv', m')"
        using ok unfolding elab_typedef_decl_def Let_def
        by (auto simp: ext ng noargs True own aok nocap)
      show thesis
        by (rule ExternRealize[OF ext ng noargs True own aok nocap res])
    next
      case False
      \<comment> \<open>A new extern type.\<close>
      have notin: "\<not> type_name_in_scope env elabEnv (DT_Name dt)"
        using ok unfolding elab_typedef_decl_def Let_def
        by (cases "type_name_in_scope env elabEnv (DT_Name dt)")
           (auto simp: ext ng noargs False)
      have eq1: "env' = env"
       and eq2: "elabEnv' = elabEnv \<lparr> EE_Typedefs := fmupd (DT_Name dt)
                    ([], ?target) (EE_Typedefs elabEnv) \<rparr>"
       and eq3: "m' = m"
        using ok unfolding elab_typedef_decl_def Let_def
        by (auto simp: ext ng noargs False notin)
      show thesis
        by (rule ExternNew[OF ext ng noargs False notin eq1 eq2 eq3])
    qed
  next
    case False
    note g1 = False
  show thesis
  proof (cases "DT_Name dt |\<in>| TE_TypeVars env")
    case True
    \<comment> \<open>A realization of an abstract type in scope.\<close>
    have own: "DT_Name dt |\<in>| ownAbstract"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "DT_Name dt |\<in>| ownAbstract") (auto simp: g1 True)
    from ok obtain ty where dtdef: "DT_Definition dt = Some ty"
      unfolding elab_typedef_decl_def Let_def
      by (cases "DT_Definition dt") (auto simp: g1 True own)
    have noargs: "DT_TyArgs dt = []"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "DT_TyArgs dt = []") (auto simp: g1 True own dtdef)
    from ok obtain target where et: "elab_type env elabEnv Ghost ty = Inr target"
      unfolding elab_typedef_decl_def Let_def
      by (cases "elab_type env elabEnv Ghost ty")
         (auto simp: g1 True own dtdef noargs)
    have noself: "DT_Name dt \<notin> type_tyvars target"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "DT_Name dt \<in> type_tyvars target")
         (auto simp: g1 True own dtdef noargs et)
    have rt_ok': "\<not> (DT_Name dt |\<in>| TE_RuntimeTypeVars env
                     \<and> \<not> is_runtime_type env target)"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "DT_Name dt |\<in>| TE_RuntimeTypeVars env
                 \<and> \<not> is_runtime_type env target")
         (auto simp: g1 True own dtdef noargs et noself)
    have cp: "is_complete_type target"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "is_complete_type target")
         (auto simp: g1 True own dtdef noargs et noself rt_ok')
    have aok: "realization_alloc_ok env (DT_Name dt) target"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "realization_alloc_ok env (DT_Name dt) target")
         (auto simp: g1 True own dtdef noargs et noself rt_ok' cp)
    have nocap: "\<not> realization_captures env elabEnv (DT_Name dt) target"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "realization_captures env elabEnv (DT_Name dt) target")
         (auto simp: g1 True own dtdef noargs et noself rt_ok' cp aok)
    have nocyc: "\<not> realization_cyclic env (DT_Name dt) target"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "realization_cyclic env (DT_Name dt) target")
         (auto simp: g1 True own dtdef noargs et noself rt_ok' cp aok nocap)
    have res: "apply_realization (DT_Name dt) target env elabEnv m
                 = (env', elabEnv', m')"
      using ok unfolding elab_typedef_decl_def Let_def
      by (auto simp: g1 True own dtdef noargs et noself rt_ok' cp aok nocap nocyc)
    have rt_ok: "DT_Name dt |\<in>| TE_RuntimeTypeVars env \<longrightarrow> is_runtime_type env target"
      using rt_ok' by blast
    show thesis
      by (rule Realize[OF g1 True own dtdef noargs et noself rt_ok nocap res cp aok nocyc])
  next
    case False
    have notin: "\<not> type_name_in_scope env elabEnv (DT_Name dt)"
      using ok unfolding elab_typedef_decl_def Let_def
      by (cases "type_name_in_scope env elabEnv (DT_Name dt)") (auto simp: g1 False)
    show thesis
    proof (cases "DT_Definition dt")
      case None
      \<comment> \<open>A new abstract type.\<close>
      have noargs: "DT_TyArgs dt = []"
        using ok unfolding elab_typedef_decl_def Let_def
        by (cases "DT_TyArgs dt = []") (auto simp: g1 False notin None)
      have nobind: "DT_Name dt |\<notin>| scope_bound_tyvars env elabEnv"
        using ok unfolding elab_typedef_decl_def Let_def
        by (cases "DT_Name dt |\<in>| scope_bound_tyvars env elabEnv")
           (auto simp: g1 False notin None noargs)
      have eq1: "env' = tyenv_add_abstract_type (DT_Name dt) (DT_Ghost dt)
                          (alloc_level_to_core (DT_AllocLevel dt)) env"
       and eq2: "elabEnv' = elabEnv \<lparr> EE_Typedefs := fmupd (DT_Name dt)
                    ([], CoreTy_Var (DT_Name dt)) (EE_Typedefs elabEnv) \<rparr>"
       and eq3: "m' = m \<lparr> CM_TyEnv := tyenv_add_abstract_type (DT_Name dt)
                    (DT_Ghost dt) (alloc_level_to_core (DT_AllocLevel dt)) (CM_TyEnv m) \<rparr>"
        using ok unfolding elab_typedef_decl_def Let_def
        by (auto simp: g1 False notin None noargs nobind)
      show thesis
        by (rule NewAbstract[OF g1 False notin None noargs nobind eq1 eq2 eq3])
    next
      case (Some ty)
      \<comment> \<open>An ordinary transparent typedef.\<close>
      have dup: "first_duplicate_name (\<lambda>x. x) (DT_TyArgs dt) = None"
        using ok unfolding elab_typedef_decl_def Let_def
        by (cases "first_duplicate_name (\<lambda>x. x) (DT_TyArgs dt)")
           (auto simp: g1 False notin Some)
      have nocap: "\<not> binder_captures env m (DT_TyArgs dt)"
        using ok unfolding elab_typedef_decl_def Let_def
        by (cases "binder_captures env m (DT_TyArgs dt)")
           (auto simp: g1 False notin Some dup)
      from ok obtain target where
        et: "elab_type (env \<lparr> TE_TypeVars := TE_TypeVars env
                                |\<union>| fset_of_list (DT_TyArgs dt) \<rparr>)
                       (elabEnv \<lparr> EE_Typedefs := tyvar_typedef_entries (DT_TyArgs dt)
                                                   (EE_Typedefs elabEnv) \<rparr>)
                       Ghost ty = Inr target"
        unfolding elab_typedef_decl_def Let_def
        by (cases "elab_type (env \<lparr> TE_TypeVars := TE_TypeVars env
                                      |\<union>| fset_of_list (DT_TyArgs dt) \<rparr>)
                             (elabEnv \<lparr> EE_Typedefs :=
                                          tyvar_typedef_entries (DT_TyArgs dt)
                                            (EE_Typedefs elabEnv) \<rparr>)
                             Ghost ty")
           (auto simp: g1 False notin Some dup nocap)
      have eq1: "env' = env"
       and eq2: "elabEnv' = elabEnv \<lparr> EE_Typedefs := fmupd (DT_Name dt)
                    (DT_TyArgs dt, target) (EE_Typedefs elabEnv) \<rparr>"
       and eq3: "m' = m"
        using ok unfolding elab_typedef_decl_def Let_def
        by (auto simp: g1 False notin Some dup nocap et)
      show thesis
        by (rule Transparent[OF g1 False notin Some dup nocap et eq1 eq2 eq3])
    qed
  qed
  qed
qed

lemma elab_typedef_decl_invariant:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and fresh: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (DT_Name dt # DT_TyArgs dt)"
      and elab: "elab_typedef_decl env elabEnv ownAbstract m dt = Inr (env', elabEnv', m')"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env' elabEnv' m'"
  using elab
proof (cases rule: elab_typedef_decl_Inr_elim)
  case (Realize ty target)
  \<comment> \<open>A realization of one of the module's own abstract types.\<close>
  note own = Realize(3) and et = Realize(6) and noself = Realize(7)
   and rt_ok = Realize(8) and nocap = Realize(9) and res = Realize(10)
  have wf: "tyenv_well_formed env"
   and eewf: "elabenv_well_formed env elabEnv"
    using inv unfolding elab_decls_invariant_def by blast+
  have td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
    using eewf unfolding elabenv_well_formed_def by blast
  have wk: "is_well_kinded env target"
    using elab_type_is_well_kinded(1)[OF td wf et] .
  show ?thesis
    by (rule apply_realization_invariant
               [OF inv own Realize(2) wk noself rt_ok nocap res Realize(11) Realize(13)])
next
  case NewAbstract
  note notin = NewAbstract(3) and nobind = NewAbstract(6)
  have fr: "tyvar_fresh_ok (DT_Name dt) 0" using fresh by simp
  show ?thesis
    unfolding NewAbstract(7) NewAbstract(8) NewAbstract(9)
    by (rule elab_decls_invariant_add_abstract_type[OF inv notin nobind fr])
next
  case (Transparent ty target)
  note dupck = Transparent(5) and nocap = Transparent(6) and et = Transparent(7)
   and res = Transparent(8) Transparent(9) Transparent(10)
    have dist: "distinct (DT_TyArgs dt)"
      using first_duplicate_name_None_implies_distinct[OF dupck] by simp
    have wf: "tyenv_well_formed env"
     and eewf: "elabenv_well_formed env elabEnv"
      using inv unfolding elab_decls_invariant_def by blast+
    have td: "typedefs_well_formed env (EE_Typedefs elabEnv)"
      using eewf unfolding elabenv_well_formed_def by blast
    \<comment> \<open>The target is well-kinded in the parameter-extended env - the exact
        shape of the typedefs_well_formed clause.\<close>
    let ?tdEnv = "env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list (DT_TyArgs dt) \<rparr>"
    have wf_td: "tyenv_well_formed ?tdEnv"
      using tyenv_well_formed_extend_tyvars[OF wf,
              where extraTV = "fset_of_list (DT_TyArgs dt)" and extraRT = "{||}"]
      by simp
    have td_mono: "typedefs_well_formed ?tdEnv (EE_Typedefs elabEnv)"
      by (rule typedefs_well_formed_mono[OF td]) auto
    have td_entries: "typedefs_well_formed ?tdEnv
                        (EE_Typedefs (elabEnv \<lparr> EE_Typedefs :=
                           tyvar_typedef_entries (DT_TyArgs dt) (EE_Typedefs elabEnv) \<rparr>))"
      using typedefs_well_formed_tyvar_entries[OF td_mono, of "DT_TyArgs dt"] by auto
    have wk: "is_well_kinded ?tdEnv target"
      using elab_type_is_well_kinded(1)[OF td_entries wf_td et] .
    show ?thesis
      unfolding res
      by (rule elab_decls_invariant_add_typedef[OF inv dist nocap wk])
next
  case ExternRealize
  \<comment> \<open>A realization by an extern type: the target is ground, well-kinded,
     runtime and complete in every env, so only the site's own guards are
     needed.\<close>
  note own = ExternRealize(5) and nocap = ExternRealize(7) and res = ExternRealize(8)
  let ?target = "CoreTy_Extern (DT_Name dt) (alloc_level_to_core (DT_AllocLevel dt))"
  have wk: "is_well_kinded env ?target" by simp
  have noself: "DT_Name dt \<notin> type_tyvars ?target" by simp
  have rt_ok: "DT_Name dt |\<in>| TE_RuntimeTypeVars env \<longrightarrow> is_runtime_type env ?target"
    by simp
  have cp: "is_complete_type ?target" by simp
  \<comment> \<open>An extern type mentions no datatype, so it cannot close a cycle.\<close>
  have wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast
  have nocyc: "\<not> realization_cyclic env (DT_Name dt) ?target"
    by (rule realization_not_cyclic_no_datatypes
               [OF tyenv_well_formed_first_ctor_acyclic[OF wf]]) simp
  show ?thesis
    by (rule apply_realization_invariant
               [OF inv own ExternRealize(4) wk noself rt_ok nocap res cp nocyc])
next
  case ExternNew
  \<comment> \<open>A new extern type is a parameterless typedef whose target is well-kinded
     in every env.\<close>
  let ?target = "CoreTy_Extern (DT_Name dt) (alloc_level_to_core (DT_AllocLevel dt))"
  have dist: "distinct ([] :: string list)" by simp
  have nocap: "\<not> binder_captures env m []"
    unfolding binder_captures_def by simp
  have wk: "is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env
                                   |\<union>| fset_of_list [] \<rparr>) ?target"
    by simp
  show ?thesis
    unfolding ExternNew(6) ExternNew(7) ExternNew(8)
    by (rule elab_decls_invariant_add_typedef[OF inv dist nocap wk])
qed

(* ---- The dispatcher ---- *)

lemma elab_declaration_dispatch_invariant:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and fresh: "decl_tyvars_fresh_ok d"
      and elab: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env' elabEnv' m'"
proof (cases d)
  case (BabDecl_Const dc)
  then have e: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
    using elab by simp
  show ?thesis by (rule elab_const_decl_invariant[OF inv e])
next
  case (BabDecl_Function df)
  then have e: "elab_function_decl env elabEnv m df = Inr (env', elabEnv', m')"
    using elab by simp
  have f: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (DF_TyArgs df)"
    using fresh BabDecl_Function unfolding decl_tyvars_fresh_ok_def by simp
  show ?thesis by (rule elab_function_decl_invariant[OF inv f e])
next
  case (BabDecl_Datatype dd)
  then have e: "elab_datatype_decl env elabEnv ownAbstract m dd = Inr (env', elabEnv', m')"
    using elab by simp
  have f: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (DD_TyArgs dd)"
    using fresh BabDecl_Datatype unfolding decl_tyvars_fresh_ok_def by simp
  show ?thesis by (rule elab_datatype_decl_invariant[OF inv f e])
next
  case (BabDecl_Typedef dt)
  then have e: "elab_typedef_decl env elabEnv ownAbstract m dt = Inr (env', elabEnv', m')"
    using elab by simp
  have f: "list_all (\<lambda>n. tyvar_fresh_ok n 0) (DT_Name dt # DT_TyArgs dt)"
    using fresh BabDecl_Typedef unfolding decl_tyvars_fresh_ok_def by simp
  show ?thesis by (rule elab_typedef_decl_invariant[OF inv f e])
qed

(* Lifted through the array-dimension rewrite. *)
lemma elab_declaration_invariant:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and fresh: "decl_tyvars_fresh_ok d"
      and elab: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env' elabEnv' m'"
proof -
  from elab obtain d' where
    rw: "map_dims_declaration (eval_dim_term env elabEnv (ctxGlobals ++\<^sub>f CM_GlobalVars m)) d
           = Inr d'" and
    disp: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d'
             = Inr (env', elabEnv', m')"
    by (rule elab_declaration_Inr_elim)
  have fresh': "decl_tyvars_fresh_ok d'"
    using fresh map_dims_declaration_tyvars_fresh_ok[OF rw] by simp
  show ?thesis by (rule elab_declaration_dispatch_invariant[OF inv fresh' disp])
qed

(* Lifted to the declaration list. *)
lemma elab_declaration_list_invariant:
  assumes "elab_declaration_list env elabEnv ownAbstract ctxGlobals m ds = Inr (env', elabEnv', m')"
      and "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and "list_all decl_tyvars_fresh_ok ds"
  shows "elab_decls_invariant env0 ownAbstract ctxGlobals env' elabEnv' m'"
  using assms
proof (induction ds arbitrary: env elabEnv m)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  from Cons.prems(1) obtain env1 elabEnv1 m1 where
    step: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env1, elabEnv1, m1)" and
    rest: "elab_declaration_list env1 elabEnv1 ownAbstract ctxGlobals m1 ds = Inr (env', elabEnv', m')"
    by (auto split: sum.splits prod.splits)
  have fd: "decl_tyvars_fresh_ok d" and fds: "list_all decl_tyvars_fresh_ok ds"
    using Cons.prems(3) by simp_all
  have inv1: "elab_decls_invariant env0 ownAbstract ctxGlobals env1 elabEnv1 m1"
    using elab_declaration_invariant[OF Cons.prems(2) fd step] .
  show ?case
    using Cons.IH[OF rest inv1 fds] .
qed


(* ========================================================================== *)
(* Runtime-soundness of the recorded realizations                             *)
(* ========================================================================== *)

(* The linker's final gate, link_runtime_ok, re-checks that no *runtime*
   abstract type is realized by a ghost type. The links the pipeline derives
   but never executes (the implementation module linked
   against its interface context) need that gate discharged by proof, from
   the checks the elaborator ran at each realization site. This section
   carries those site checks to the end of the fold: every entry of
   CM_TypeSubst m whose name is a runtime abstract type of the *context* maps
   to a type that is runtime in the state env. The property is a parallel
   fold lemma rather than a new elab_decls_invariant conjunct: it consumes
   the invariant, but nothing in the invariant needs it.

   The name's runtime-ness is judged against the context env0: the state env
   forgets a name at the moment it is realized (apply_realization deletes it
   from the type-variable fields), but env0 - for the implementation run, the
   linked interface context - remembers it, and it is env0's
   TE_RuntimeTypeVars that the link-time check is keyed on. *)

definition subst_runtime_ok :: "CoreTyEnv \<Rightarrow> CoreTyEnv \<Rightarrow> CoreModule \<Rightarrow> bool" where
  "subst_runtime_ok env0 env m =
    (\<forall>n ty. fmlookup (CM_TypeSubst m) n = Some ty \<longrightarrow>
            n |\<in>| TE_RuntimeTypeVars env0 \<longrightarrow> is_runtime_type env ty)"

(* Counterpart of is_runtime_type_shrink_tyvar for a growing runtime set
   (the new-abstract-type step). *)
lemma is_runtime_type_grow_runtime_tyvars:
  assumes rt: "is_runtime_type env ty"
      and sub: "TE_RuntimeTypeVars env |\<subseteq>| TE_RuntimeTypeVars env'"
      and gd: "ghost_datatypes env' \<subseteq> ghost_datatypes env"
  shows "is_runtime_type env' ty"
proof (rule is_runtime_type_transfer[OF rt _ gd])
  have "type_tyvars ty \<subseteq> fset (TE_RuntimeTypeVars env)"
    by (rule is_runtime_type_tyvars_subset[OF rt])
  then show "type_tyvars ty \<subseteq> fset (TE_RuntimeTypeVars env')"
    using sub by (metis less_eq_fset.rep_eq subset_trans)
qed

(* Steps that touch neither the substitution nor the two env fields
   is_runtime_type reads (constants, functions, transparent typedefs). *)
lemma subst_runtime_ok_env_cong:
  assumes rtok: "subst_runtime_ok env0 env m"
      and subst_eq: "CM_TypeSubst m' = CM_TypeSubst m"
      and rtv: "TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env"
      and gd: "ghost_datatypes env' = ghost_datatypes env"
  shows "subst_runtime_ok env0 env' m'"
  using rtok is_runtime_type_cong_env[OF gd rtv]
  unfolding subst_runtime_ok_def subst_eq by blast

(* Adding a datatype may add a ghost datatype, but only at a name that was
   not previously a datatype; the recorded entries are well-kinded in the old
   env, so their datatype heads all resolve there and keep their ghost
   status (ghost_datatypes_r_add_datatype_local). *)
lemma subst_runtime_ok_add_datatype:
  assumes rtok: "subst_runtime_ok env0 env m"
      and wf: "tyenv_well_formed env"
      and tswk: "typesubst_well_kinded env (CM_TypeSubst m)"
      and fresh_dt: "name |\<notin>| fmdom (TE_Datatypes env)"
      and fresh_ctors: "\<And>cn. cn \<in> fst ` set ctors \<Longrightarrow> cn |\<notin>| fmdom (TE_DataCtors env)"
      and env'_eq: "env' = tyenv_add_datatype name tyvars ctors env"
      and subst_eq: "CM_TypeSubst m' = CM_TypeSubst m"
  shows "subst_runtime_ok env0 env' m'"
unfolding subst_runtime_ok_def proof (intro allI impI)
  fix n ty
  assume lk: "fmlookup (CM_TypeSubst m') n = Some ty"
     and n0: "n |\<in>| TE_RuntimeTypeVars env0"
  have pwk: "tyenv_payloads_well_kinded env"
   and btc: "tyenv_ctors_by_type_consistent env"
    using wf unfolding tyenv_well_formed_def by blast+
  have lk0: "fmlookup (CM_TypeSubst m) n = Some ty"
    using lk unfolding subst_eq .
  have rt: "is_runtime_type env ty"
    using rtok lk0 n0 unfolding subst_runtime_ok_def by blast
  have wk: "is_well_kinded env ty"
    using tswk lk0 unfolding typesubst_well_kinded_def by blast
  have abs_eq: "TE_AbstractTypes env' = TE_AbstractTypes env"
   and rtv_eq: "TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env"
    unfolding env'_eq tyenv_add_datatype_def by simp_all
  show "is_runtime_type env' ty"
  proof (rule is_runtime_type_transfer_mono[OF wk rt])
    show "fset (TE_RuntimeTypeVars env) \<subseteq> fset (TE_RuntimeTypeVars env')"
      unfolding rtv_eq by simp
  next
    fix nn assume nn_in: "nn |\<in>| fmdom (TE_Datatypes env)" and ng: "nn \<notin> ghost_datatypes env"
    show "nn \<notin> ghost_datatypes env'"
      unfolding abs_eq rtv_eq env'_eq
      using ghost_datatypes_r_add_datatype_local
        abs_eq assms(4,5,6) btc ng nn_in pwk rtv_eq by auto
  qed
qed

(* The realization step. The new entry is runtime by the site check
   (transported past the deletion of name, which it cannot mention); the old
   entries have the singleton substitution applied, which preserves
   runtime-ness because it replaces a runtime type variable by a runtime
   type (apply_subst_preserves_runtime). The realized env's ghost set is
   among the old one (apply_realization_ghost_datatypes), which needs the
   module-scope and capture facts of the site. *)
lemma apply_realization_subst_runtime:
  assumes rtok: "subst_runtime_ok env0 env m"
      and wf: "tyenv_well_formed env"
      and scope_env: "tyenv_module_scope env"
      and bridge: "name |\<in>| TE_RuntimeTypeVars env0 \<longrightarrow> name |\<in>| TE_RuntimeTypeVars env"
      and tgt: "name |\<in>| TE_RuntimeTypeVars env \<longrightarrow> is_runtime_type env target"
      and noself: "name \<notin> type_tyvars target"
      and nocap: "\<not> realization_captures env elabEnv name target"
      and res: "apply_realization name target env elabEnv m = (env', elabEnv', m')"
  shows "subst_runtime_ok env0 env' m'"
proof -
  let ?s = "fmupd name target fmempty"
  have env'_eq: "env' = (apply_subst_to_tyenv ?s env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
   and m'_eq: "m' = m \<lparr> CM_TypeSubst := fmupd name target
                          (fmmap (apply_subst ?s) (CM_TypeSubst m)) \<rparr>"
    using res unfolding apply_realization_def Let_def by auto
  have abs_tv: "TE_AbstractTypes env = TE_TypeVars env"
    using scope_env unfolding tyenv_module_scope_def by blast
  have rtv_sub: "TE_RuntimeTypeVars env |\<subseteq>| TE_TypeVars env"
    using wf unfolding tyenv_well_formed_def tyenv_runtime_tyvars_subset_def by blast
  have cap_new: "finsert name (fset_of_list (type_tyvars_list target))
                   |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using nocap unfolding realization_captures_def by blast
  have rtv': "TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env |-| {|name|}"
    unfolding env'_eq apply_subst_to_tyenv_def by simp
  have gd': "ghost_datatypes env' \<subseteq> ghost_datatypes env"
    by (rule apply_realization_ghost_datatypes
               [OF env'_eq abs_tv rtv_sub noself tgt[rule_format] cap_new])
  have tgt': "name |\<in>| TE_RuntimeTypeVars env \<longrightarrow> is_runtime_type env' target"
    using tgt is_runtime_type_shrink_tyvar[OF _ noself rtv' gd'] by blast
  show ?thesis
  unfolding subst_runtime_ok_def proof (intro allI impI)
    fix n ty
    assume lk: "fmlookup (CM_TypeSubst m') n = Some ty"
       and n0: "n |\<in>| TE_RuntimeTypeVars env0"
    show "is_runtime_type env' ty"
    proof (cases "n = name")
      case True
      then have "ty = target" using lk unfolding m'_eq by simp
      then show ?thesis using True n0 bridge tgt' by blast
    next
      case False
      then have "fmlookup (fmmap (apply_subst ?s) (CM_TypeSubst m)) n = Some ty"
        using lk unfolding m'_eq by simp
      then obtain ty0 where lk0: "fmlookup (CM_TypeSubst m) n = Some ty0"
                        and ty_eq: "ty = apply_subst ?s ty0"
        by auto
      have rt0: "is_runtime_type env ty0"
        using rtok lk0 n0 unfolding subst_runtime_ok_def by blast
      have "is_runtime_type env' (apply_subst ?s ty0)"
      proof (rule apply_subst_preserves_runtime[OF rt0 gd'])
        fix v assume v_rt: "v |\<in>| TE_RuntimeTypeVars env"
        show "case fmlookup ?s v of
                Some ty' \<Rightarrow> is_runtime_type env' ty'
              | None \<Rightarrow> v |\<in>| TE_RuntimeTypeVars env'"
          using v_rt tgt' rtv' by (cases "v = name") auto
      qed
      then show ?thesis using ty_eq by simp
    qed
  qed
qed

(* ---- The four declaration kinds ---- *)

lemma elab_const_decl_subst_runtime:
  assumes rtok: "subst_runtime_ok env0 env m"
      and e: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
  shows "subst_runtime_ok env0 env' m'"
proof -
  have "CM_TypeSubst m' = CM_TypeSubst m
        \<and> TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env
        \<and> ghost_datatypes env' = ghost_datatypes env"
  proof (cases "DC_Ghost dc")
    case Ghost
    from e Ghost show ?thesis
      by (cases rule: elab_const_decl_ghost_Inr_elim)
         (simp_all add: tyenv_add_function_def)
  next
    case NotGhost
    from e NotGhost show ?thesis
      by (cases rule: elab_const_decl_Inr_elim)
         (simp_all add: tyenv_add_global_def)
  qed
  then show ?thesis
    using subst_runtime_ok_env_cong[OF rtok] by blast
qed

lemma elab_function_decl_subst_runtime:
  assumes rtok: "subst_runtime_ok env0 env m"
      and e: "elab_function_decl env elabEnv m df = Inr (env', elabEnv', m')"
  shows "subst_runtime_ok env0 env' m'"
proof -
  have "CM_TypeSubst m' = CM_TypeSubst m
        \<and> TE_RuntimeTypeVars env' = TE_RuntimeTypeVars env
        \<and> ghost_datatypes env' = ghost_datatypes env"
    using e unfolding elab_function_decl_def tyenv_add_function_def Let_def
    by (auto split: option.splits sum.splits if_splits)
  then show ?thesis
    using subst_runtime_ok_env_cong[OF rtok] by blast
qed

(* The names of the elaborated constructors are the declared names. *)
lemma elab_data_ctors_names:
  assumes "elab_data_ctors penv pee dcs = Inr ctorInfo"
  shows "map fst ctorInfo = map (\<lambda>(_, n, _). n) dcs"
  using assms
proof (induction dcs arbitrary: ctorInfo)
  case Nil
  then show ?case by simp
next
  case (Cons dc rest)
  obtain cloc cname payloadOpt where dc_eq: "dc = (cloc, cname, payloadOpt)"
    by (cases dc) auto
  from Cons.prems obtain payloadTy rest' where
      "elab_data_ctors penv pee rest = Inr rest'"
      and "ctorInfo = (cname, payloadTy, payloadOpt = None) # rest'"
    unfolding dc_eq by (auto split: sum.splits option.splits)
  then show ?case using Cons.IH dc_eq by simp
qed

(* The elaborated constructor names are the declared names, which the
   duplicate check keeps out of the term namespace. *)
lemma elab_data_ctors_fresh:
  assumes ec: "elab_data_ctors penv pee dcs = Inr ctorInfo"
      and find_ck: "find (\<lambda>(_, n, _). term_name_in_scope env n) dcs = None"
      and mem: "cn \<in> fst ` set (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo)"
  shows "cn |\<notin>| fmdom (TE_DataCtors env)"
proof -
  have "cn \<in> set (map fst ctorInfo)"
    using mem by (force simp: case_prod_beta)
  then have "cn \<in> set (map (\<lambda>(_, n, _). n) dcs)"
    using elab_data_ctors_names[OF ec] by simp
  then obtain x where x_in: "x \<in> set dcs" and cn_eq: "cn = (\<lambda>(_, n, _). n) x"
    by auto
  obtain xl xn xp where x_eq: "x = (xl, xn, xp)" by (cases x) auto
  have "\<not> (\<lambda>(_, n, _). term_name_in_scope env n) x"
    using find_ck x_in unfolding find_None_iff by blast
  then have "\<not> term_name_in_scope env cn"
    using cn_eq x_eq by simp
  then show "cn |\<notin>| fmdom (TE_DataCtors env)"
    unfolding term_name_in_scope_def by blast
qed

lemma elab_datatype_decl_subst_runtime:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and rtok: "subst_runtime_ok env0 env m"
      and e: "elab_datatype_decl env elabEnv ownAbstract m dd = Inr (env', elabEnv', m')"
  shows "subst_runtime_ok env0 env' m'"
proof -
  let ?name = "DD_Name dd"
  have env_eq: "env = module_context_env env0 m"
   and tswk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast+
  from e show ?thesis
  proof (cases rule: elab_datatype_decl_Inr_elim)
    case (Plain ctorInfo)
    \<comment> \<open>A plain datatype: the substitution is untouched, and the (possibly
       ghost) new datatype is a fresh name.\<close>
    have fresh_dt: "?name |\<notin>| fmdom (TE_Datatypes env)"
      using Plain(2) unfolding type_name_in_scope_def by blast
    show ?thesis
      by (rule subst_runtime_ok_add_datatype
                 [OF rtok wf tswk fresh_dt elab_data_ctors_fresh[OF Plain(8) Plain(7)] Plain(9)])
         (simp_all add: Plain(11))
  next
    case (Realize ctorInfo)
    \<comment> \<open>The ADT realization: add the datatype (fresh as a datatype name, by
       the duplicate check), then realize name by it. If the abstract type
       was runtime, the guard checked the datatype runtime.\<close>
    note r = Realize(1) and fresh_dt = Realize(4) and ne_dcs = Realize(5)
     and dup_tvs = Realize(6) and nocap = Realize(7) and dup_ctors = Realize(8)
     and find_ck = Realize(9) and ec = Realize(10) and g11 = Realize(11)
     and g10 = Realize(12) and res = Realize(13)
    let ?ctors1 = "map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo"
    let ?env1 = "tyenv_add_datatype ?name (DD_TyArgs dd) ?ctors1 env"
    let ?ee1 = "elabEnv \<lparr> EE_NullaryDataCtors :=
                            fset_of_list
                              (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
                            |\<union>| EE_NullaryDataCtors elabEnv \<rparr>"
    let ?m1 = "m \<lparr> CM_TyEnv := tyenv_add_datatype ?name (DD_TyArgs dd) ?ctors1 (CM_TyEnv m) \<rparr>"
    have inv1: "elab_decls_invariant env0 ownAbstract ctxGlobals ?env1 ?ee1 ?m1"
      by (rule elab_decls_invariant_datatype_step[OF inv fresh_dt ne_dcs dup_tvs nocap
                dup_ctors find_ck ec])
    have wf1: "tyenv_well_formed ?env1"
      using inv1 unfolding elab_decls_invariant_def by blast
    have scope1: "tyenv_module_scope ?env1"
      by (rule elab_decls_invariant_module_scope[OF inv1])
    have rtok1: "subst_runtime_ok env0 ?env1 ?m1"
      by (rule subst_runtime_ok_add_datatype
                 [OF rtok wf tswk fresh_dt elab_data_ctors_fresh[OF ec find_ck] refl]) simp_all
    have rtv1: "TE_RuntimeTypeVars ?env1 = TE_RuntimeTypeVars env"
      unfolding tyenv_add_datatype_def by simp
    have tv_disj: "TE_TypeVars env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
      using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
    have ndom: "?name |\<notin>| fmdom (CM_TypeSubst m)"
      using r tv_disj by (metis fempty_iff finter_iff)
    have bridge: "?name |\<in>| TE_RuntimeTypeVars env0
                    \<longrightarrow> ?name |\<in>| TE_RuntimeTypeVars ?env1"
      unfolding rtv1 env_eq module_context_env_tyvar_fields(2)
      using ndom env_eq module_context_env_tyvar_fields(2) rtv1 by force
    have tgt: "?name |\<in>| TE_RuntimeTypeVars ?env1
                 \<longrightarrow> is_runtime_type ?env1 (CoreTy_Datatype ?name [])"
      unfolding rtv1 using g10 by blast
    have noself: "?name \<notin> type_tyvars (CoreTy_Datatype ?name [])"
      by simp
    have nocap1: "\<not> realization_captures ?env1 ?ee1 ?name (CoreTy_Datatype ?name [])"
      unfolding Realize(3) by (rule realization_captures_add_datatype_nil[OF g11]) simp
    show ?thesis
      by (rule apply_realization_subst_runtime[OF rtok1 wf1 scope1 bridge tgt noself nocap1 res])
  qed
qed

lemma elab_typedef_decl_subst_runtime:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and rtok: "subst_runtime_ok env0 env m"
      and e: "elab_typedef_decl env elabEnv ownAbstract m dt = Inr (env', elabEnv', m')"
  shows "subst_runtime_ok env0 env' m'"
  using e
proof (cases rule: elab_typedef_decl_Inr_elim)
  case (Realize ty target)
  \<comment> \<open>A realization: the site checks are exactly the hypotheses of the
     realization step.\<close>
  note noself = Realize(7) and rt_ok = Realize(8) and nocap = Realize(9)
   and res = Realize(10)
  have env_eq: "env = module_context_env env0 m"
   and wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope_env: "tyenv_module_scope env"
    by (rule elab_decls_invariant_module_scope[OF inv])
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  have ndom: "DT_Name dt |\<notin>| fmdom (CM_TypeSubst m)"
    using Realize(2) tv_disj by (metis fempty_iff finter_iff)
  have bridge: "DT_Name dt |\<in>| TE_RuntimeTypeVars env0
                  \<longrightarrow> DT_Name dt |\<in>| TE_RuntimeTypeVars env"
    unfolding env_eq module_context_env_tyvar_fields(2) using ndom by auto
  show ?thesis
    by (rule apply_realization_subst_runtime[OF rtok wf scope_env bridge rt_ok noself nocap res])
next
  case NewAbstract
  \<comment> \<open>A new abstract type: the runtime type variables can only grow, and
      with them the ghost set can only shrink.\<close>
  have grow: "TE_RuntimeTypeVars env |\<subseteq>| TE_RuntimeTypeVars env'"
    unfolding NewAbstract(7) tyenv_add_abstract_type_def by auto
  have gd: "ghost_datatypes env' \<subseteq> ghost_datatypes env"
    unfolding NewAbstract(7) by (rule ghost_datatypes_add_abstract_type_subset)
  have subst_eq: "CM_TypeSubst m' = CM_TypeSubst m"
    unfolding NewAbstract(9) by simp
  show ?thesis
    using rtok is_runtime_type_grow_runtime_tyvars[OF _ grow gd]
    unfolding subst_runtime_ok_def subst_eq by blast
next
  case (Transparent ty target)
  \<comment> \<open>A transparent typedef changes neither the env nor the module.\<close>
  show ?thesis using rtok unfolding Transparent(8) Transparent(10) .
next
  case ExternRealize
  \<comment> \<open>A realization by an extern type: as the Realize case, with the
     target's properties immediate.\<close>
  note nocap = ExternRealize(7) and res = ExternRealize(8)
  let ?target = "CoreTy_Extern (DT_Name dt) (alloc_level_to_core (DT_AllocLevel dt))"
  have env_eq: "env = module_context_env env0 m"
   and wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast+
  have scope_env: "tyenv_module_scope env"
    by (rule elab_decls_invariant_module_scope[OF inv])
  have tv_disj: "TE_TypeVars env |\<inter>| fmdom (CM_TypeSubst m) = {||}"
    using module_context_env_subst_disjoint(1)[of env0 m] env_eq by simp
  have ndom: "DT_Name dt |\<notin>| fmdom (CM_TypeSubst m)"
    using ExternRealize(4) tv_disj by (metis fempty_iff finter_iff)
  have bridge: "DT_Name dt |\<in>| TE_RuntimeTypeVars env0
                  \<longrightarrow> DT_Name dt |\<in>| TE_RuntimeTypeVars env"
    unfolding env_eq module_context_env_tyvar_fields(2) using ndom by auto
  have rt_ok: "DT_Name dt |\<in>| TE_RuntimeTypeVars env \<longrightarrow> is_runtime_type env ?target"
    by simp
  have noself: "DT_Name dt \<notin> type_tyvars ?target" by simp
  show ?thesis
    by (rule apply_realization_subst_runtime[OF rtok wf scope_env bridge rt_ok noself nocap res])
next
  case ExternNew
  \<comment> \<open>A new extern type changes neither the env nor the module.\<close>
  show ?thesis using rtok unfolding ExternNew(6) ExternNew(8) .
qed

(* ---- The dispatcher, the list, and the top-level fold ---- *)

lemma elab_declaration_dispatch_subst_runtime:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and rtok: "subst_runtime_ok env0 env m"
      and elab: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "subst_runtime_ok env0 env' m'"
proof (cases d)
  case (BabDecl_Const dc)
  then have e: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
    using elab by simp
  show ?thesis by (rule elab_const_decl_subst_runtime[OF rtok e])
next
  case (BabDecl_Function df)
  then have e: "elab_function_decl env elabEnv m df = Inr (env', elabEnv', m')"
    using elab by simp
  show ?thesis by (rule elab_function_decl_subst_runtime[OF rtok e])
next
  case (BabDecl_Datatype dd)
  then have e: "elab_datatype_decl env elabEnv ownAbstract m dd = Inr (env', elabEnv', m')"
    using elab by simp
  show ?thesis by (rule elab_datatype_decl_subst_runtime[OF inv rtok e])
next
  case (BabDecl_Typedef dt)
  then have e: "elab_typedef_decl env elabEnv ownAbstract m dt = Inr (env', elabEnv', m')"
    using elab by simp
  show ?thesis by (rule elab_typedef_decl_subst_runtime[OF inv rtok e])
qed

(* Lifted through the array-dimension rewrite. *)
lemma elab_declaration_subst_runtime:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and rtok: "subst_runtime_ok env0 env m"
      and elab: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "subst_runtime_ok env0 env' m'"
proof -
  from elab obtain d' where
    disp: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d'
             = Inr (env', elabEnv', m')"
    by (rule elab_declaration_Inr_elim)
  show ?thesis by (rule elab_declaration_dispatch_subst_runtime[OF inv rtok disp])
qed

lemma elab_declaration_list_subst_runtime:
  assumes "elab_declaration_list env elabEnv ownAbstract ctxGlobals m ds = Inr (env', elabEnv', m')"
      and "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and "subst_runtime_ok env0 env m"
      and "list_all decl_tyvars_fresh_ok ds"
  shows "subst_runtime_ok env0 env' m'"
  using assms
proof (induction ds arbitrary: env elabEnv m)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  from Cons.prems(1) obtain env1 elabEnv1 m1 where
    step: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env1, elabEnv1, m1)" and
    rest: "elab_declaration_list env1 elabEnv1 ownAbstract ctxGlobals m1 ds = Inr (env', elabEnv', m')"
    by (auto split: sum.splits prod.splits)
  have fd: "decl_tyvars_fresh_ok d" and fds: "list_all decl_tyvars_fresh_ok ds"
    using Cons.prems(4) by simp_all
  have inv1: "elab_decls_invariant env0 ownAbstract ctxGlobals env1 elabEnv1 m1"
    using elab_declaration_invariant[OF Cons.prems(2) fd step] .
  have rtok1: "subst_runtime_ok env0 env1 m1"
    using elab_declaration_subst_runtime[OF Cons.prems(2) Cons.prems(3) step] .
  show ?case
    using Cons.IH[OF rest inv1 rtok1 fds] .
qed

(* ========================================================================== *)
(* The alloc-level check of the realizations, carried through the fold        *)
(* ========================================================================== *)

(* The alloc-level analogue of subst_runtime_ok: every recorded realization
   n := ty of an abstract type whose declared level (in the context env env0)
   is l has, in the state env, a level compatible with l. The elaborator checks
   this at the realization site, in the state env of that moment; later
   realizations substitute into both the env's payloads and the recorded
   targets, which can only lower levels (alloc_level_of_type_singleton_subst_le),
   and later datatypes are fresh names the targets do not reach
   (alloc_level_of_type_local), so the fact survives to the end of the fold.
   There it is the link-time check link_alloc_ok of the implementation link
   (ElabModuleCorrect.thy). *)
definition subst_alloc_ok :: "CoreTyEnv \<Rightarrow> CoreTyEnv \<Rightarrow> CoreModule \<Rightarrow> bool" where
  "subst_alloc_ok env0 env m =
    (\<forall>n ty l. fmlookup (CM_TypeSubst m) n = Some ty \<longrightarrow>
              fmlookup (TE_AbstractAllocLevels env0) n = Some l \<longrightarrow>
              alloc_level_compatible env l ty)"

(* Steps that touch neither the substitution nor the four env fields the
   level computation reads (constants, functions, transparent typedefs). *)
lemma subst_alloc_ok_env_cong:
  assumes aok: "subst_alloc_ok env0 env m"
      and subst_eq: "CM_TypeSubst m' = CM_TypeSubst m"
      and fields: "alloc_fields_eq env env'"
  shows "subst_alloc_ok env0 env' m'"
  using aok alloc_level_compatible_cong_env[OF fields]
  unfolding subst_alloc_ok_def subst_eq by blast

(* The declared level of one of the module's own, still abstract, types is
   read from the context env: the state env's level map is the context's plus
   the module's own (disjoint from ownAbstract), minus the realized names. *)
lemma elab_decls_invariant_declared_level:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and own: "name |\<in>| ownAbstract"
      and tv: "name |\<in>| TE_TypeVars env"
  shows "fmlookup (TE_AbstractAllocLevels env) name = fmlookup (TE_AbstractAllocLevels env0) name"
proof -
  have env_eq: "env = module_context_env env0 m"
   and minv: "core_module_invariant m"
   and disj: "ownAbstract |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
    using inv unfolding elab_decls_invariant_def by blast+
  have abs_m: "TE_AbstractTypes (CM_TyEnv m) = TE_TypeVars (CM_TyEnv m)"
    using minv unfolding core_module_invariant_def tyenv_module_scope_def by blast
  have n_m: "name |\<notin>| fmdom (TE_AbstractAllocLevels (CM_TyEnv m))"
    using own disj abs_m by (metis fempty_iff finter_iff)
  have n_s: "name |\<notin>| fmdom (CM_TypeSubst m)"
    using tv module_context_env_subst_disjoint(1)[of env0 m] env_eq
    by (metis fempty_iff finter_iff)
  show ?thesis
    unfolding env_eq module_context_env_tyvar_fields(4)
    using n_s n_m[THEN fmdom_notD] by auto
qed

(* The elaborator's capture check gives the constructor-parameter freshness
   the substitution theorem needs. *)
lemma realization_captures_ctor_fresh:
  assumes "\<not> realization_captures env elabEnv name target"
  shows "realization_ctor_fresh env name target"
  unfolding realization_ctor_fresh_def
proof (intro allI impI)
  fix c dt tyvars p assume lk: "fmlookup (TE_DataCtors env) c = Some (dt, tyvars, p)"
  have sub: "fset_of_list tyvars |\<subseteq>| scope_bound_tyvars env elabEnv"
    by (rule scope_bound_tyvars_ctor_entry[OF lk])
  have disj: "finsert name (fset_of_list (type_tyvars_list target))
                |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using assms unfolding realization_captures_def by simp
  have nb: "\<And>v. v |\<in>| fset_of_list tyvars
              \<Longrightarrow> v |\<notin>| finsert name (fset_of_list (type_tyvars_list target))"
    using sub disj by (metis fempty_iff finter_iff fsubsetD)
  have "name \<notin> set tyvars"
    using nb[of name] by (metis finsertI1 fset_of_list.rep_eq)
  moreover have "type_tyvars target \<inter> set tyvars = {}"
  proof -
    have "\<And>v. v \<in> type_tyvars target \<Longrightarrow> v \<notin> set tyvars"
      using nb unfolding set_type_tyvars_list[symmetric] by (meson finsertI2 fset_of_list_elem)
    then show ?thesis by blast
  qed
  ultimately show "name \<notin> set tyvars \<and> type_tyvars target \<inter> set tyvars = {}" by blast
qed

(* A datatype with no type parameters adds constructors that bind nothing, so
   constructor-parameter freshness is preserved. *)
lemma realization_ctor_fresh_add_datatype:
  assumes "realization_ctor_fresh env name target"
  shows "realization_ctor_fresh (tyenv_add_datatype dtname [] ctors env) name target"
  unfolding realization_ctor_fresh_def
proof (intro allI impI)
  fix c dt tyvars p
  assume lk: "fmlookup (TE_DataCtors (tyenv_add_datatype dtname [] ctors env)) c
                = Some (dt, tyvars, p)"
  have lk': "fmlookup (fold (\<lambda>(cn, payload). fmupd cn (dtname, [], payload)) ctors
                         (TE_DataCtors env)) c = Some (dt, tyvars, p)"
    using lk unfolding tyenv_add_datatype_def by simp
  have "(\<exists>payload. (c, payload) \<in> set ctors \<and> (dt, tyvars, p) = (dtname, [], payload))
        \<or> fmlookup (TE_DataCtors env) c = Some (dt, tyvars, p)"
    by (rule fold_ctor_upd_lookup_cases[OF lk'])
  then show "name \<notin> set tyvars \<and> type_tyvars target \<inter> set tyvars = {}"
    using assms unfolding realization_ctor_fresh_def by auto
qed

(* Adding a fresh datatype (fresh name, fresh constructor names) changes no
   existing type's level: the recorded targets are well-kinded in the old env,
   so they reach only old datatypes, whose entries are unchanged. *)
lemma subst_alloc_ok_add_datatype:
  assumes aok: "subst_alloc_ok env0 env m"
      and wf: "tyenv_well_formed env"
      and tswk: "typesubst_well_kinded env (CM_TypeSubst m)"
      and fresh_dt: "name |\<notin>| fmdom (TE_Datatypes env)"
      and fresh_ctors: "\<And>cn. cn \<in> fst ` set ctors \<Longrightarrow> cn |\<notin>| fmdom (TE_DataCtors env)"
      and env'_eq: "env' = tyenv_add_datatype name tyvars ctors env"
      and subst_eq: "CM_TypeSubst m' = CM_TypeSubst m"
  shows "subst_alloc_ok env0 env' m'"
proof -
  have pwk: "tyenv_payloads_well_kinded env"
   and btc: "tyenv_ctors_by_type_consistent env"
    using wf unfolding tyenv_well_formed_def by blast+
  have agree: "env_local_agree env env'"
    unfolding env'_eq by (rule env_local_agree_add_datatype[OF pwk btc fresh_dt fresh_ctors])
  show ?thesis
    unfolding subst_alloc_ok_def subst_eq
  proof (intro allI impI)
    fix n ty l
    assume lk: "fmlookup (CM_TypeSubst m) n = Some ty"
       and ll: "fmlookup (TE_AbstractAllocLevels env0) n = Some l"
    have c0: "alloc_level_compatible env l ty"
      using aok lk ll unfolding subst_alloc_ok_def by blast
    have wk: "is_well_kinded env ty"
      using tswk lk unfolding typesubst_well_kinded_def by blast
    have "alloc_level_of_type env' ty = alloc_level_of_type env ty"
    proof (rule alloc_level_of_type_local[OF agree])
      show "type_datatypes ty \<subseteq> fset (fmdom (TE_Datatypes env))"
        by (rule is_well_kinded_type_datatypes_subset[OF wk])
    next
      fix v
      show "fmlookup (TE_AbstractAllocLevels env') v = fmlookup (TE_AbstractAllocLevels env) v"
        unfolding env'_eq tyenv_add_datatype_def by simp
    qed
    then show "alloc_level_compatible env' l ty"
      using c0 unfolding alloc_level_compatible_def by simp
  qed
qed

(* The realization step: the new entry is the site check itself (with the
   declared level read from the context env), and every entry, old and new,
   is transported through the substitution by the monotonicity theorem. *)
lemma apply_realization_subst_alloc:
  assumes aok: "subst_alloc_ok env0 env m"
      and lvl: "fmlookup (TE_AbstractAllocLevels env) name
                  = fmlookup (TE_AbstractAllocLevels env0) name"
      and tgt: "realization_alloc_ok env name target"
      and noself: "name \<notin> type_tyvars target"
      and fresh: "realization_ctor_fresh env name target"
      and res: "apply_realization name target env elabEnv m = (env', elabEnv', m')"
  shows "subst_alloc_ok env0 env' m'"
proof -
  let ?s = "fmupd name target fmempty"
  have env'_eq: "env' = (apply_subst_to_tyenv ?s env)
           \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
             TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
             TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>"
   and m'_eq: "m' = m \<lparr> CM_TypeSubst := fmupd name target
                          (fmmap (apply_subst ?s) (CM_TypeSubst m)) \<rparr>"
    using res unfolding apply_realization_def Let_def by auto
  have rel: "subst_env_rel name target env env'"
    unfolding subst_env_rel_def env'_eq by simp
  have tgt': "alloc_level_le (alloc_level_of_type env target) (declared_alloc_level env name)"
    using tgt unfolding realization_alloc_ok_def alloc_level_compatible_def .
  note mono = alloc_level_of_type_singleton_subst_le[OF rel tgt' noself fresh]
  have id: "apply_subst ?s target = target"
    by (rule apply_subst_disjoint_id) (use noself in auto)
  show ?thesis
    unfolding subst_alloc_ok_def
  proof (intro allI impI)
    fix n ty l
    assume lk: "fmlookup (CM_TypeSubst m') n = Some ty"
       and ll: "fmlookup (TE_AbstractAllocLevels env0) n = Some l"
    show "alloc_level_compatible env' l ty"
    proof (cases "n = name")
      case True
      then have ty_eq: "ty = target" using lk unfolding m'_eq by simp
      have decl: "declared_alloc_level env name = l"
        using ll lvl True unfolding declared_alloc_level_def by simp
      have "alloc_level_le (alloc_level_of_type env' target) (alloc_level_of_type env target)"
        using mono[of target] id by simp
      then show ?thesis
        using tgt' unfolding ty_eq alloc_level_compatible_def decl
        by (rule alloc_level_le_trans)
    next
      case False
      then have "fmlookup (fmmap (apply_subst ?s) (CM_TypeSubst m)) n = Some ty"
        using lk unfolding m'_eq by simp
      then obtain ty0 where lk0: "fmlookup (CM_TypeSubst m) n = Some ty0"
                        and ty_eq: "ty = apply_subst ?s ty0"
        by auto
      have c0: "alloc_level_le (alloc_level_of_type env ty0) l"
        using aok lk0 ll unfolding subst_alloc_ok_def alloc_level_compatible_def by blast
      show ?thesis
        unfolding ty_eq alloc_level_compatible_def
        by (rule alloc_level_le_trans[OF mono c0])
    qed
  qed
qed

(* ---- The four declaration kinds ---- *)

lemma elab_const_decl_subst_alloc:
  assumes aok: "subst_alloc_ok env0 env m"
      and e: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
  shows "subst_alloc_ok env0 env' m'"
proof -
  have "CM_TypeSubst m' = CM_TypeSubst m \<and> alloc_fields_eq env env'"
  proof (cases "DC_Ghost dc")
    case Ghost
    from e Ghost show ?thesis
      by (cases rule: elab_const_decl_ghost_Inr_elim)
         (simp_all add: tyenv_add_function_def alloc_fields_eq_def)
  next
    case NotGhost
    from e NotGhost show ?thesis
      by (cases rule: elab_const_decl_Inr_elim)
         (simp_all add: tyenv_add_global_def alloc_fields_eq_def)
  qed
  then show ?thesis
    using subst_alloc_ok_env_cong[OF aok] by blast
qed

lemma elab_function_decl_subst_alloc:
  assumes aok: "subst_alloc_ok env0 env m"
      and e: "elab_function_decl env elabEnv m df = Inr (env', elabEnv', m')"
  shows "subst_alloc_ok env0 env' m'"
proof -
  have "CM_TypeSubst m' = CM_TypeSubst m \<and> alloc_fields_eq env env'"
    using e unfolding elab_function_decl_def tyenv_add_function_def Let_def alloc_fields_eq_def
    by (auto split: option.splits sum.splits if_splits)
  then show ?thesis
    using subst_alloc_ok_env_cong[OF aok] by blast
qed

lemma elab_datatype_decl_subst_alloc:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and aok: "subst_alloc_ok env0 env m"
      and e: "elab_datatype_decl env elabEnv ownAbstract m dd = Inr (env', elabEnv', m')"
  shows "subst_alloc_ok env0 env' m'"
proof -
  let ?name = "DD_Name dd"
  have tswk: "typesubst_well_kinded env (CM_TypeSubst m)"
   and wf: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast+
  \<comment> \<open>The elaborated constructor names are the declared names, which the
     duplicate check keeps out of the term namespace.\<close>
  have fresh_ctors: "\<And>cn. cn \<in> fst ` set (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo)
                       \<Longrightarrow> cn |\<notin>| fmdom (TE_DataCtors env)"
    if ec: "elab_data_ctors penv pee (DD_Ctors dd) = Inr ctorInfo"
       and find_ck: "find (\<lambda>(_, n, _). term_name_in_scope env n) (DD_Ctors dd) = None"
    for penv pee ctorInfo
  proof -
    fix cn assume "cn \<in> fst ` set (map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo)"
    then have "cn \<in> set (map fst ctorInfo)"
      by (force simp: case_prod_beta)
    then have "cn \<in> set (map (\<lambda>(_, n, _). n) (DD_Ctors dd))"
      using elab_data_ctors_names[OF ec] by simp
    then obtain x where x_in: "x \<in> set (DD_Ctors dd)" and cn_eq: "cn = (\<lambda>(_, n, _). n) x"
      by auto
    obtain xl xn xp where x_eq: "x = (xl, xn, xp)" by (cases x) auto
    have "\<not> (\<lambda>(_, n, _). term_name_in_scope env n) x"
      using find_ck x_in unfolding find_None_iff by blast
    then have "\<not> term_name_in_scope env cn"
      using cn_eq x_eq by simp
    then show "cn |\<notin>| fmdom (TE_DataCtors env)"
      unfolding term_name_in_scope_def by blast
  qed
  from e show ?thesis
  proof (cases rule: elab_datatype_decl_Inr_elim)
    case (Plain ctorInfo)
    have fresh_dt: "?name |\<notin>| fmdom (TE_Datatypes env)"
      using Plain(2) unfolding type_name_in_scope_def by blast
    have ms: "CM_TypeSubst m' = CM_TypeSubst m"
      unfolding Plain(11) by simp
    \<comment> \<open>The instantiated @{text fresh_ctors} leaves a trivial side goal
       @{text "cn \<in> S \<Longrightarrow> cn \<in> S"}, discharged by @{text simp}.\<close>
    show ?thesis
      by (rule subst_alloc_ok_add_datatype[OF aok wf tswk fresh_dt fresh_ctors[OF Plain(8) Plain(7)]
                Plain(9) ms]) simp
  next
    case (Realize ctorInfo)
    note r = Realize(1) and own = Realize(2) and noargs = Realize(3)
     and fresh_dt = Realize(4) and nocap = Realize(11) and res = Realize(13)
     and aokR = Realize(14)
    let ?ctors1 = "map (\<lambda>(cn, pay, _). (cn, pay)) ctorInfo"
    let ?env1 = "tyenv_add_datatype ?name (DD_TyArgs dd) ?ctors1 env"
    let ?m1 = "m \<lparr> CM_TyEnv := tyenv_add_datatype ?name (DD_TyArgs dd) ?ctors1 (CM_TyEnv m) \<rparr>"
    have aok1: "subst_alloc_ok env0 ?env1 ?m1"
      by (rule subst_alloc_ok_add_datatype[OF aok wf tswk fresh_dt
                fresh_ctors[OF Realize(10) Realize(9)] refl]) simp_all
    have lvl0: "fmlookup (TE_AbstractAllocLevels env) ?name
                  = fmlookup (TE_AbstractAllocLevels env0) ?name"
      by (rule elab_decls_invariant_declared_level[OF inv own r])
    have lvl1: "fmlookup (TE_AbstractAllocLevels ?env1) ?name
                  = fmlookup (TE_AbstractAllocLevels env0) ?name"
      using lvl0 unfolding tyenv_add_datatype_def by simp
    have fresh0: "realization_ctor_fresh env ?name (CoreTy_Datatype ?name [])"
      by (rule realization_captures_ctor_fresh[OF nocap])
    have fresh1: "realization_ctor_fresh ?env1 ?name (CoreTy_Datatype ?name [])"
      using realization_ctor_fresh_add_datatype[OF fresh0] noargs by simp
    have noself: "?name \<notin> type_tyvars (CoreTy_Datatype ?name [])"
      by simp
    show ?thesis
      by (rule apply_realization_subst_alloc[OF aok1 lvl1 aokR noself fresh1 res])
  qed
qed

lemma elab_typedef_decl_subst_alloc:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and aok: "subst_alloc_ok env0 env m"
      and e: "elab_typedef_decl env elabEnv ownAbstract m dt = Inr (env', elabEnv', m')"
  shows "subst_alloc_ok env0 env' m'"
  using e
proof (cases rule: elab_typedef_decl_Inr_elim)
  case (Realize ty target)
  have lvl: "fmlookup (TE_AbstractAllocLevels env) (DT_Name dt)
               = fmlookup (TE_AbstractAllocLevels env0) (DT_Name dt)"
    by (rule elab_decls_invariant_declared_level[OF inv Realize(3) Realize(2)])
  have fresh: "realization_ctor_fresh env (DT_Name dt) target"
    by (rule realization_captures_ctor_fresh[OF Realize(9)])
  show ?thesis
    by (rule apply_realization_subst_alloc[OF aok lvl Realize(12) Realize(7) fresh Realize(10)])
next
  case NewAbstract
  \<comment> \<open>A new abstract type: a fresh name gets a level entry; nothing recorded
     so far mentions it, so no level changes.\<close>
  have wf: "tyenv_well_formed env"
   and tswk: "typesubst_well_kinded env (CM_TypeSubst m)"
    using inv unfolding elab_decls_invariant_def by blast+
  have notin: "DT_Name dt |\<notin>| TE_TypeVars env"
    using NewAbstract(3) unfolding type_name_in_scope_def by blast
  have pwk: "tyenv_payloads_well_kinded env"
   and abs_sub: "TE_AbstractTypes env |\<subseteq>| TE_TypeVars env"
    using wf unfolding tyenv_well_formed_def tyenv_abstract_types_subset_def by blast+
  have lv_other: "fmlookup (TE_AbstractAllocLevels env') v = fmlookup (TE_AbstractAllocLevels env) v"
    if "v \<noteq> DT_Name dt" for v
    using that unfolding NewAbstract(7) tyenv_add_abstract_type_def by simp
  have agree: "env_local_agree env env'"
    unfolding env_local_agree_def
  proof (intro conjI allI impI)
    fix d assume "d |\<in>| fmdom (TE_Datatypes env)"
    show "fmlookup (TE_Datatypes env') d = fmlookup (TE_Datatypes env) d"
      unfolding NewAbstract(7) tyenv_add_abstract_type_def by simp
    show "fmlookup (TE_DataCtorsByType env') d = fmlookup (TE_DataCtorsByType env) d"
      unfolding NewAbstract(7) tyenv_add_abstract_type_def by simp
  next
    fix d cs c
    assume "d |\<in>| fmdom (TE_Datatypes env)" "fmlookup (TE_DataCtorsByType env) d = Some cs" "c \<in> set cs"
    show "fmlookup (TE_DataCtors env') c = fmlookup (TE_DataCtors env) c"
      unfolding NewAbstract(7) tyenv_add_abstract_type_def by simp
  next
    fix c d tv p assume lk: "fmlookup (TE_DataCtors env) c = Some (d, tv, p)"
    have pwk_p: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tv \<rparr>) p"
      using pwk lk unfolding tyenv_payloads_well_kinded_def by blast
    show "type_datatypes p \<subseteq> fset (fmdom (TE_Datatypes env))"
      using is_well_kinded_type_datatypes_subset[OF pwk_p] by simp
  next
    fix c d tv p assume lk: "fmlookup (TE_DataCtors env) c = Some (d, tv, p)"
    have wk: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tv \<rparr>) p"
      using pwk lk unfolding tyenv_payloads_well_kinded_def by blast
    have "\<And>v. v \<in> type_tyvars p \<Longrightarrow> v \<notin> set tv \<Longrightarrow> v |\<in>| TE_AbstractTypes env"
      using is_well_kinded_type_tyvars_subset[OF wk] by (auto simp: fset_of_list_elem)
    then have "\<And>v. v \<in> type_tyvars p \<Longrightarrow> v \<notin> set tv \<Longrightarrow> v \<noteq> DT_Name dt"
      using abs_sub notin by (metis fsubsetD)
    then show "\<forall>v \<in> type_tyvars p. v \<notin> set tv \<longrightarrow>
                 fmlookup (TE_AbstractAllocLevels env') v = fmlookup (TE_AbstractAllocLevels env) v"
      using lv_other by blast
  qed
  show ?thesis
    unfolding subst_alloc_ok_def
  proof (intro allI impI)
    fix n ty l
    assume lk: "fmlookup (CM_TypeSubst m') n = Some ty"
       and ll: "fmlookup (TE_AbstractAllocLevels env0) n = Some l"
    have lk0: "fmlookup (CM_TypeSubst m) n = Some ty"
      using lk unfolding NewAbstract(9) by simp
    have c0: "alloc_level_compatible env l ty"
      using aok lk0 ll unfolding subst_alloc_ok_def by blast
    have wk: "is_well_kinded env ty"
      using tswk lk0 unfolding typesubst_well_kinded_def by blast
    have "alloc_level_of_type env' ty = alloc_level_of_type env ty"
    proof (rule alloc_level_of_type_local[OF agree])
      show "type_datatypes ty \<subseteq> fset (fmdom (TE_Datatypes env))"
        by (rule is_well_kinded_type_datatypes_subset[OF wk])
    next
      fix v assume "v \<in> type_tyvars ty"
      then have "v |\<in>| TE_TypeVars env"
        using is_well_kinded_type_tyvars_subset[OF wk] by auto
      then have "v \<noteq> DT_Name dt" using notin by blast
      then show "fmlookup (TE_AbstractAllocLevels env') v = fmlookup (TE_AbstractAllocLevels env) v"
        by (rule lv_other)
    qed
    then show "alloc_level_compatible env' l ty"
      using c0 unfolding alloc_level_compatible_def by simp
  qed
next
  case (Transparent ty target)
  show ?thesis using aok unfolding Transparent(8) Transparent(10) .
next
  case ExternRealize
  let ?target = "CoreTy_Extern (DT_Name dt) (alloc_level_to_core (DT_AllocLevel dt))"
  have lvl: "fmlookup (TE_AbstractAllocLevels env) (DT_Name dt)
               = fmlookup (TE_AbstractAllocLevels env0) (DT_Name dt)"
    by (rule elab_decls_invariant_declared_level[OF inv ExternRealize(5) ExternRealize(4)])
  have fresh: "realization_ctor_fresh env (DT_Name dt) ?target"
    by (rule realization_captures_ctor_fresh[OF ExternRealize(7)])
  have noself: "DT_Name dt \<notin> type_tyvars ?target" by simp
  show ?thesis
    by (rule apply_realization_subst_alloc[OF aok lvl ExternRealize(6) noself fresh ExternRealize(8)])
next
  case ExternNew
  show ?thesis using aok unfolding ExternNew(6) ExternNew(8) .
qed

(* ---- The dispatcher, the list, and the top-level fold ---- *)

lemma elab_declaration_dispatch_subst_alloc:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and aok: "subst_alloc_ok env0 env m"
      and elab: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "subst_alloc_ok env0 env' m'"
proof (cases d)
  case (BabDecl_Const dc)
  then have e: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
    using elab by simp
  show ?thesis by (rule elab_const_decl_subst_alloc[OF aok e])
next
  case (BabDecl_Function df)
  then have e: "elab_function_decl env elabEnv m df = Inr (env', elabEnv', m')"
    using elab by simp
  show ?thesis by (rule elab_function_decl_subst_alloc[OF aok e])
next
  case (BabDecl_Datatype dd)
  then have e: "elab_datatype_decl env elabEnv ownAbstract m dd = Inr (env', elabEnv', m')"
    using elab by simp
  show ?thesis by (rule elab_datatype_decl_subst_alloc[OF inv aok e])
next
  case (BabDecl_Typedef dt)
  then have e: "elab_typedef_decl env elabEnv ownAbstract m dt = Inr (env', elabEnv', m')"
    using elab by simp
  show ?thesis by (rule elab_typedef_decl_subst_alloc[OF inv aok e])
qed

lemma elab_declaration_subst_alloc:
  assumes inv: "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and aok: "subst_alloc_ok env0 env m"
      and elab: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "subst_alloc_ok env0 env' m'"
proof -
  from elab obtain d' where
    disp: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d'
             = Inr (env', elabEnv', m')"
    by (rule elab_declaration_Inr_elim)
  show ?thesis by (rule elab_declaration_dispatch_subst_alloc[OF inv aok disp])
qed

lemma elab_declaration_list_subst_alloc:
  assumes "elab_declaration_list env elabEnv ownAbstract ctxGlobals m ds = Inr (env', elabEnv', m')"
      and "elab_decls_invariant env0 ownAbstract ctxGlobals env elabEnv m"
      and "subst_alloc_ok env0 env m"
      and "list_all decl_tyvars_fresh_ok ds"
  shows "subst_alloc_ok env0 env' m'"
  using assms
proof (induction ds arbitrary: env elabEnv m)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  from Cons.prems(1) obtain env1 elabEnv1 m1 where
    step: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env1, elabEnv1, m1)" and
    rest: "elab_declaration_list env1 elabEnv1 ownAbstract ctxGlobals m1 ds = Inr (env', elabEnv', m')"
    by (auto split: sum.splits prod.splits)
  have fd: "decl_tyvars_fresh_ok d" and fds: "list_all decl_tyvars_fresh_ok ds"
    using Cons.prems(4) by simp_all
  have inv1: "elab_decls_invariant env0 ownAbstract ctxGlobals env1 elabEnv1 m1"
    using elab_declaration_invariant[OF Cons.prems(2) fd step] .
  have aok1: "subst_alloc_ok env0 env1 m1"
    using elab_declaration_subst_alloc[OF Cons.prems(2) Cons.prems(3) step] .
  show ?case
    using Cons.IH[OF rest inv1 aok1 fds] .
qed

(* Companion of elab_declarations_invariant (ElabModuleCorrect.thy): the same
   final state env additionally satisfies the runtime-soundness and the
   alloc-level soundness of the recorded substitution. *)
lemma elab_declarations_subst_runtime:
  assumes ctx: "elab_context_ok env0 ownAbstract"
      and ee: "elabenv_well_formed env0 elabEnv0"
      and gv: "module_globals_well_typed env0 ctxGlobals"
      and elab: "elab_declarations env0 elabEnv0 ownAbstract ctxGlobals decls = Inr (M, elabEnv')"
  obtains envF where "elab_decls_invariant env0 ownAbstract ctxGlobals envF elabEnv' M"
                 and "subst_runtime_ok env0 envF M"
                 and "subst_alloc_ok env0 envF M"
proof -
  have fresh: "list_all decl_tyvars_fresh_ok decls"
    using elab_declarations_decls_fresh[OF elab] .
  have init: "elab_decls_invariant env0 ownAbstract ctxGlobals env0 elabEnv0 empty_core_module"
    using elab_decls_invariant_init[OF ctx ee gv] .
  have init_rt: "subst_runtime_ok env0 env0 empty_core_module"
    unfolding subst_runtime_ok_def empty_core_module_def by simp
  have init_al: "subst_alloc_ok env0 env0 empty_core_module"
    unfolding subst_alloc_ok_def empty_core_module_def by simp
  from elab obtain envF where
    run: "elab_declaration_list env0 elabEnv0 ownAbstract ctxGlobals empty_core_module decls
            = Inr (envF, elabEnv', M)"
    unfolding elab_declarations_def Let_def
    by (auto split: sum.splits prod.splits if_splits)
  have "elab_decls_invariant env0 ownAbstract ctxGlobals envF elabEnv' M"
    using elab_declaration_list_invariant[OF run init fresh] .
  moreover have "subst_runtime_ok env0 envF M"
    using elab_declaration_list_subst_runtime[OF run init init_rt fresh] .
  moreover have "subst_alloc_ok env0 envF M"
    using elab_declaration_list_subst_alloc[OF run init init_al fresh] .
  ultimately show thesis by (rule that)
qed


(* ========================================================================== *)
(* Provenance of the module's own type variables                              *)
(* ========================================================================== *)

(* The abstract types a declaration list can introduce: the names of its
   definition-less, non-extern typedefs (an extern type is a concrete type,
   recorded in EE_Typedefs only). This is what connects the produced module's
   TE_TypeVars to the syntax - the whole-program composition (step 8) needs
   "every abstract type of a module's interface is realized by its own
   implementation", and check_completeness speaks about abstract typedef
   declarations while the module's env speaks about TE_TypeVars; the fold
   lemma below is the bridge. *)
fun decl_abstract_names :: "BabDeclaration \<Rightarrow> string fset" where
  "decl_abstract_names (BabDecl_Typedef dt) =
     (if DT_Definition dt = None \<and> \<not> DT_Extern dt then {|DT_Name dt|} else {||})"
| "decl_abstract_names _ = {||}"

definition decls_abstract_names :: "BabDeclaration list \<Rightarrow> string fset" where
  "decls_abstract_names ds = funion_list (map decl_abstract_names ds)"

(* A single declaration grows the module's TE_TypeVars by at most its own
   abstract-typedef name: only the new-abstract-type branch of
   elab_typedef_decl touches the module's type-variable field
   (tyenv_add_global, tyenv_add_function and tyenv_add_datatype record other
   fields; apply_realization does not rewrite the module's own CM_TyEnv at
   all). *)
lemma elab_declaration_dispatch_own_tyvars:
  assumes e: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "TE_TypeVars (CM_TyEnv m') |\<subseteq>| TE_TypeVars (CM_TyEnv m) |\<union>| decl_abstract_names d"
proof (cases d)
  case (BabDecl_Const dc)
  have e2: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
    using e by (simp add: BabDecl_Const)
  have "TE_TypeVars (CM_TyEnv m') = TE_TypeVars (CM_TyEnv m)"
  proof (cases "DC_Ghost dc")
    case Ghost
    from e2 Ghost show ?thesis
      by (cases rule: elab_const_decl_ghost_Inr_elim)
         (simp_all add: tyenv_add_function_def)
  next
    case NotGhost
    from e2 NotGhost show ?thesis
      by (cases rule: elab_const_decl_Inr_elim)
         (simp_all add: tyenv_add_global_def)
  qed
  then show ?thesis by (simp add: BabDecl_Const)
next
  case (BabDecl_Function df)
  have "TE_TypeVars (CM_TyEnv m') = TE_TypeVars (CM_TyEnv m)"
    using e unfolding BabDecl_Function elab_declaration_dispatch.simps
                      elab_function_decl_def tyenv_add_function_def Let_def
    by (auto split: option.splits sum.splits if_splits)
  then show ?thesis by (simp add: BabDecl_Function)
next
  case (BabDecl_Datatype dd)
  have "TE_TypeVars (CM_TyEnv m') = TE_TypeVars (CM_TyEnv m)"
    using e unfolding BabDecl_Datatype elab_declaration_dispatch.simps
                      elab_datatype_decl_def apply_realization_def
                      tyenv_add_datatype_def Let_def
    by (auto split: option.splits sum.splits if_splits)
  then show ?thesis by (simp add: BabDecl_Datatype)
next
  case (BabDecl_Typedef dt)
  show ?thesis
    using e unfolding BabDecl_Typedef elab_declaration_dispatch.simps
                      elab_typedef_decl_def apply_realization_def
                      tyenv_add_abstract_type_def Let_def
    by (auto split: option.splits sum.splits if_splits)
qed

(* The array-dimension rewrite keeps the abstract-typedef names. *)
lemma map_dims_declaration_abstract_names:
  assumes "map_dims_declaration f d = Inr d'"
  shows "decl_abstract_names d' = decl_abstract_names d"
  using assms by (cases rule: map_dims_declaration_Inr_cases) simp_all

(* Lifted through the array-dimension rewrite. *)
lemma elab_declaration_own_tyvars:
  assumes e: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "TE_TypeVars (CM_TyEnv m') |\<subseteq>| TE_TypeVars (CM_TyEnv m) |\<union>| decl_abstract_names d"
proof -
  from e obtain d' where
    rw: "map_dims_declaration (eval_dim_term env elabEnv (ctxGlobals ++\<^sub>f CM_GlobalVars m)) d
           = Inr d'" and
    disp: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d'
             = Inr (env', elabEnv', m')"
    by (rule elab_declaration_Inr_elim)
  show ?thesis
    using elab_declaration_dispatch_own_tyvars[OF disp]
          map_dims_declaration_abstract_names[OF rw]
    by simp
qed

(* Lifted to the declaration list. *)
lemma elab_declaration_list_own_tyvars:
  assumes "elab_declaration_list env elabEnv ownAbstract ctxGlobals m ds = Inr (env', elabEnv', m')"
  shows "TE_TypeVars (CM_TyEnv m') |\<subseteq>| TE_TypeVars (CM_TyEnv m) |\<union>| decls_abstract_names ds"
  using assms
proof (induction ds arbitrary: env elabEnv m)
  case Nil
  then show ?case by (simp add: decls_abstract_names_def)
next
  case (Cons d ds)
  from Cons.prems obtain env1 elabEnv1 m1 where
    step: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env1, elabEnv1, m1)" and
    rest: "elab_declaration_list env1 elabEnv1 ownAbstract ctxGlobals m1 ds = Inr (env', elabEnv', m')"
    by (auto split: sum.splits prod.splits)
  have s1: "TE_TypeVars (CM_TyEnv m1)
              |\<subseteq>| TE_TypeVars (CM_TyEnv m) |\<union>| decl_abstract_names d"
    using elab_declaration_own_tyvars[OF step] .
  have s2: "TE_TypeVars (CM_TyEnv m')
              |\<subseteq>| TE_TypeVars (CM_TyEnv m1) |\<union>| decls_abstract_names ds"
    using Cons.IH[OF rest] .
  show ?case
    using s1 s2 unfolding decls_abstract_names_def by auto
qed

(* The top-level form: the produced module's type variables all name abstract
   typedefs of the input list (the fold starts from the empty module). *)
lemma elab_declarations_own_tyvars:
  assumes "elab_declarations env elabEnv ownAbstract ctxGlobals decls = Inr (M, elabEnv')"
  shows "TE_TypeVars (CM_TyEnv M) |\<subseteq>| decls_abstract_names decls"
proof -
  from assms obtain envF where
    run: "elab_declaration_list env elabEnv ownAbstract ctxGlobals empty_core_module decls
            = Inr (envF, elabEnv', M)"
    unfolding elab_declarations_def Let_def
    by (auto split: sum.splits prod.splits if_splits)
  have "TE_TypeVars (CM_TyEnv empty_core_module) = {||}"
    by (simp add: empty_core_module_def empty_module_tyenv_def)
  then show ?thesis
    using elab_declaration_list_own_tyvars[OF run] by auto
qed

(* The collected names depend only on the multiset of declarations, so they
   survive the dependency sort. *)
lemma decls_abstract_names_mset_cong:
  assumes "mset ds = mset ds'"
  shows "decls_abstract_names ds = decls_abstract_names ds'"
  unfolding decls_abstract_names_def
  using funion_list_map_cong[OF assms] .


(* ========================================================================== *)
(* Provenance of the module's declared-but-undefined names                    *)
(* ========================================================================== *)

(* The global-variable (resp. function) names a declaration list can declare
   without defining: consts without a value, non-extern functions without a
   body. Whole-program closedness (step 8c) needs "everything the linked
   program declares is defined"; per module, the env speaks about the domains
   of TE_GlobalVars/TE_Functions versus CM_GlobalVars/CM_Functions, while
   check_completeness and check_impl_definitions speak about declarations -
   the fold lemmas below are the bridge. *)
fun decl_undefined_consts :: "BabDeclaration \<Rightarrow> string fset" where
  "decl_undefined_consts (BabDecl_Const dc) =
     (if DC_Value dc = None \<and> DC_Ghost dc = NotGhost then {|DC_Name dc|} else {||})"
| "decl_undefined_consts _ = {||}"

(* A declaration-only ghost constant is a declared-but-undefined *function*:
   its desugared FunInfo enters TE_Functions and the definition would enter
   CM_Functions. *)
fun decl_undefined_funs :: "BabDeclaration \<Rightarrow> string fset" where
  "decl_undefined_funs (BabDecl_Function df) =
     (if DF_Body df = None \<and> \<not> DF_Extern df then {|DF_Name df|} else {||})"
| "decl_undefined_funs (BabDecl_Const dc) =
     (if DC_Value dc = None \<and> DC_Ghost dc = Ghost then {|DC_Name dc|} else {||})"
| "decl_undefined_funs _ = {||}"

definition decls_undefined_consts :: "BabDeclaration list \<Rightarrow> string fset" where
  "decls_undefined_consts ds = funion_list (map decl_undefined_consts ds)"

definition decls_undefined_funs :: "BabDeclaration list \<Rightarrow> string fset" where
  "decls_undefined_funs ds = funion_list (map decl_undefined_funs ds)"

(* A single declaration grows the module's declared-but-undefined globals
   (the TE_GlobalVars names without a CM_GlobalVars entry) by at most its own
   undefined-const name: elab_const_decl adds the declaration and the
   definition together except in its no-value case, and definitions are never
   removed; no other declaration form touches either field. *)
lemma elab_declaration_dispatch_undefined_globals:
  assumes e: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "fmdom (TE_GlobalVars (CM_TyEnv m')) |-| fmdom (CM_GlobalVars m')
           |\<subseteq>| (fmdom (TE_GlobalVars (CM_TyEnv m)) |-| fmdom (CM_GlobalVars m))
                |\<union>| decl_undefined_consts d"
proof (cases d)
  case (BabDecl_Const dc)
  have e2: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
    using e by (simp add: BabDecl_Const)
  show ?thesis
  proof (cases "DC_Ghost dc")
    case Ghost
    \<comment> \<open>The ghost path touches neither TE_GlobalVars nor CM_GlobalVars.\<close>
    from e2 Ghost have "TE_GlobalVars (CM_TyEnv m') = TE_GlobalVars (CM_TyEnv m)
                        \<and> CM_GlobalVars m' = CM_GlobalVars m"
      by (cases rule: elab_const_decl_ghost_Inr_elim)
         (simp_all add: tyenv_add_function_def)
    then show ?thesis by auto
  next
    case NotGhost
    from e2 NotGhost show ?thesis
      by (cases rule: elab_const_decl_Inr_elim)
         (auto simp: BabDecl_Const NotGhost tyenv_add_global_def)
  qed
next
  case (BabDecl_Function df)
  have "TE_GlobalVars (CM_TyEnv m') = TE_GlobalVars (CM_TyEnv m)
        \<and> CM_GlobalVars m' = CM_GlobalVars m"
    using e unfolding BabDecl_Function elab_declaration_dispatch.simps
                      elab_function_decl_def tyenv_add_function_def Let_def
    by (auto split: option.splits sum.splits if_splits)
  then show ?thesis by (simp add: BabDecl_Function)
next
  case (BabDecl_Datatype dd)
  have "TE_GlobalVars (CM_TyEnv m') = TE_GlobalVars (CM_TyEnv m)
        \<and> CM_GlobalVars m' = CM_GlobalVars m"
    using e unfolding BabDecl_Datatype elab_declaration_dispatch.simps
                      elab_datatype_decl_def apply_realization_def
                      tyenv_add_datatype_def Let_def
    by (auto split: option.splits sum.splits if_splits)
  then show ?thesis by (simp add: BabDecl_Datatype)
next
  case (BabDecl_Typedef dt)
  have "TE_GlobalVars (CM_TyEnv m') = TE_GlobalVars (CM_TyEnv m)
        \<and> CM_GlobalVars m' = CM_GlobalVars m"
    using e unfolding BabDecl_Typedef elab_declaration_dispatch.simps
                      elab_typedef_decl_def apply_realization_def
                      tyenv_add_abstract_type_def Let_def
    by (auto split: option.splits sum.splits if_splits)
  then show ?thesis by (simp add: BabDecl_Typedef)
qed

(* The array-dimension rewrite keeps the undefined-const names: a constant's
   name, ghost flag and the presence of its initializer are unchanged. *)
lemma map_dims_declaration_undefined_consts:
  assumes "map_dims_declaration f d = Inr d'"
  shows "decl_undefined_consts d' = decl_undefined_consts d"
  using assms by (cases rule: map_dims_declaration_Inr_cases) simp_all

(* Lifted through the array-dimension rewrite. *)
lemma elab_declaration_undefined_globals:
  assumes e: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "fmdom (TE_GlobalVars (CM_TyEnv m')) |-| fmdom (CM_GlobalVars m')
           |\<subseteq>| (fmdom (TE_GlobalVars (CM_TyEnv m)) |-| fmdom (CM_GlobalVars m))
                |\<union>| decl_undefined_consts d"
proof -
  from e obtain d' where
    rw: "map_dims_declaration (eval_dim_term env elabEnv (ctxGlobals ++\<^sub>f CM_GlobalVars m)) d
           = Inr d'" and
    disp: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d'
             = Inr (env', elabEnv', m')"
    by (rule elab_declaration_Inr_elim)
  show ?thesis
    using elab_declaration_dispatch_undefined_globals[OF disp]
          map_dims_declaration_undefined_consts[OF rw]
    by simp
qed

(* The same for functions: only elab_function_decl touches TE_Functions or
   CM_Functions, and it withholds the CM_Functions entry exactly for a
   bodiless non-extern function (an extern declaration IS a definition - its
   entry carries CF_Body = None). *)
lemma elab_declaration_dispatch_undefined_funs:
  assumes e: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "fmdom (TE_Functions (CM_TyEnv m')) |-| fmdom (CM_Functions m')
           |\<subseteq>| (fmdom (TE_Functions (CM_TyEnv m)) |-| fmdom (CM_Functions m))
                |\<union>| decl_undefined_funs d"
proof (cases d)
  case (BabDecl_Const dc)
  \<comment> \<open>A non-ghost constant touches neither field; a ghost constant adds its
     desugared FunInfo (and, unless declaration-only, its CM_Functions entry),
     mirroring the function case.\<close>
  have e2: "elab_const_decl env elabEnv ctxGlobals m dc = Inr (env', elabEnv', m')"
    using e by (simp add: BabDecl_Const)
  show ?thesis
  proof (cases "DC_Ghost dc")
    case Ghost
    from e2 Ghost show ?thesis
      by (cases rule: elab_const_decl_ghost_Inr_elim)
         (auto simp: BabDecl_Const Ghost tyenv_add_function_def)
  next
    case NotGhost
    from e2 NotGhost have "TE_Functions (CM_TyEnv m') = TE_Functions (CM_TyEnv m)
                           \<and> CM_Functions m' = CM_Functions m"
      by (cases rule: elab_const_decl_Inr_elim)
         (simp_all add: tyenv_add_global_def)
    then show ?thesis by auto
  qed
next
  case (BabDecl_Function df)
  show ?thesis
    using e unfolding BabDecl_Function elab_declaration_dispatch.simps
                      elab_function_decl_def tyenv_add_function_def Let_def
    by (auto split: option.splits sum.splits if_splits)
next
  case (BabDecl_Datatype dd)
  have "TE_Functions (CM_TyEnv m') = TE_Functions (CM_TyEnv m)
        \<and> CM_Functions m' = CM_Functions m"
    using e unfolding BabDecl_Datatype elab_declaration_dispatch.simps
                      elab_datatype_decl_def apply_realization_def
                      tyenv_add_datatype_def Let_def
    by (auto split: option.splits sum.splits if_splits)
  then show ?thesis by (simp add: BabDecl_Datatype)
next
  case (BabDecl_Typedef dt)
  have "TE_Functions (CM_TyEnv m') = TE_Functions (CM_TyEnv m)
        \<and> CM_Functions m' = CM_Functions m"
    using e unfolding BabDecl_Typedef elab_declaration_dispatch.simps
                      elab_typedef_decl_def apply_realization_def
                      tyenv_add_abstract_type_def Let_def
    by (auto split: option.splits sum.splits if_splits)
  then show ?thesis by (simp add: BabDecl_Typedef)
qed

(* The array-dimension rewrite keeps the undefined-function names: a
   function's name, extern flag and the presence of its body are unchanged,
   as are a constant's name, ghost flag and initializer presence. *)
lemma map_dims_declaration_undefined_funs:
  assumes "map_dims_declaration f d = Inr d'"
  shows "decl_undefined_funs d' = decl_undefined_funs d"
  using assms by (cases rule: map_dims_declaration_Inr_cases) simp_all

(* Lifted through the array-dimension rewrite. *)
lemma elab_declaration_undefined_funs:
  assumes e: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env', elabEnv', m')"
  shows "fmdom (TE_Functions (CM_TyEnv m')) |-| fmdom (CM_Functions m')
           |\<subseteq>| (fmdom (TE_Functions (CM_TyEnv m)) |-| fmdom (CM_Functions m))
                |\<union>| decl_undefined_funs d"
proof -
  from e obtain d' where
    rw: "map_dims_declaration (eval_dim_term env elabEnv (ctxGlobals ++\<^sub>f CM_GlobalVars m)) d
           = Inr d'" and
    disp: "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d'
             = Inr (env', elabEnv', m')"
    by (rule elab_declaration_Inr_elim)
  show ?thesis
    using elab_declaration_dispatch_undefined_funs[OF disp]
          map_dims_declaration_undefined_funs[OF rw]
    by simp
qed

(* Lifted to the declaration list. *)
lemma elab_declaration_list_undefined_globals:
  assumes "elab_declaration_list env elabEnv ownAbstract ctxGlobals m ds = Inr (env', elabEnv', m')"
  shows "fmdom (TE_GlobalVars (CM_TyEnv m')) |-| fmdom (CM_GlobalVars m')
           |\<subseteq>| (fmdom (TE_GlobalVars (CM_TyEnv m)) |-| fmdom (CM_GlobalVars m))
                |\<union>| decls_undefined_consts ds"
  using assms
proof (induction ds arbitrary: env elabEnv m)
  case Nil
  then show ?case by (simp add: decls_undefined_consts_def)
next
  case (Cons d ds)
  from Cons.prems obtain env1 elabEnv1 m1 where
    step: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env1, elabEnv1, m1)" and
    rest: "elab_declaration_list env1 elabEnv1 ownAbstract ctxGlobals m1 ds = Inr (env', elabEnv', m')"
    by (auto split: sum.splits prod.splits)
  have s1: "fmdom (TE_GlobalVars (CM_TyEnv m1)) |-| fmdom (CM_GlobalVars m1)
              |\<subseteq>| (fmdom (TE_GlobalVars (CM_TyEnv m)) |-| fmdom (CM_GlobalVars m))
                   |\<union>| decl_undefined_consts d"
    using elab_declaration_undefined_globals[OF step] .
  have s2: "fmdom (TE_GlobalVars (CM_TyEnv m')) |-| fmdom (CM_GlobalVars m')
              |\<subseteq>| (fmdom (TE_GlobalVars (CM_TyEnv m1)) |-| fmdom (CM_GlobalVars m1))
                   |\<union>| decls_undefined_consts ds"
    using Cons.IH[OF rest] .
  show ?case
    using s1 s2 unfolding decls_undefined_consts_def by auto
qed

lemma elab_declaration_list_undefined_funs:
  assumes "elab_declaration_list env elabEnv ownAbstract ctxGlobals m ds = Inr (env', elabEnv', m')"
  shows "fmdom (TE_Functions (CM_TyEnv m')) |-| fmdom (CM_Functions m')
           |\<subseteq>| (fmdom (TE_Functions (CM_TyEnv m)) |-| fmdom (CM_Functions m))
                |\<union>| decls_undefined_funs ds"
  using assms
proof (induction ds arbitrary: env elabEnv m)
  case Nil
  then show ?case by (simp add: decls_undefined_funs_def)
next
  case (Cons d ds)
  from Cons.prems obtain env1 elabEnv1 m1 where
    step: "elab_declaration env elabEnv ownAbstract ctxGlobals m d = Inr (env1, elabEnv1, m1)" and
    rest: "elab_declaration_list env1 elabEnv1 ownAbstract ctxGlobals m1 ds = Inr (env', elabEnv', m')"
    by (auto split: sum.splits prod.splits)
  have s1: "fmdom (TE_Functions (CM_TyEnv m1)) |-| fmdom (CM_Functions m1)
              |\<subseteq>| (fmdom (TE_Functions (CM_TyEnv m)) |-| fmdom (CM_Functions m))
                   |\<union>| decl_undefined_funs d"
    using elab_declaration_undefined_funs[OF step] .
  have s2: "fmdom (TE_Functions (CM_TyEnv m')) |-| fmdom (CM_Functions m')
              |\<subseteq>| (fmdom (TE_Functions (CM_TyEnv m1)) |-| fmdom (CM_Functions m1))
                   |\<union>| decls_undefined_funs ds"
    using Cons.IH[OF rest] .
  show ?case
    using s1 s2 unfolding decls_undefined_funs_def by auto
qed

(* The top-level forms: the fold starts from the empty module, so every
   declared name of the produced module is either defined by the module or
   named by an undefined-const/-function declaration of the input list. *)
lemma elab_declarations_undefined_globals:
  assumes "elab_declarations env elabEnv ownAbstract ctxGlobals decls = Inr (M, elabEnv')"
  shows "fmdom (TE_GlobalVars (CM_TyEnv M))
           |\<subseteq>| fmdom (CM_GlobalVars M) |\<union>| decls_undefined_consts decls"
proof -
  from assms obtain envF where
    run: "elab_declaration_list env elabEnv ownAbstract ctxGlobals empty_core_module decls
            = Inr (envF, elabEnv', M)"
    unfolding elab_declarations_def Let_def
    by (auto split: sum.splits prod.splits if_splits)
  have "fmdom (TE_GlobalVars (CM_TyEnv empty_core_module)) = {||}"
    by (simp add: empty_core_module_def empty_module_tyenv_def)
  then show ?thesis
    using elab_declaration_list_undefined_globals[OF run] by auto
qed

lemma elab_declarations_undefined_funs:
  assumes "elab_declarations env elabEnv ownAbstract ctxGlobals decls = Inr (M, elabEnv')"
  shows "fmdom (TE_Functions (CM_TyEnv M))
           |\<subseteq>| fmdom (CM_Functions M) |\<union>| decls_undefined_funs decls"
proof -
  from assms obtain envF where
    run: "elab_declaration_list env elabEnv ownAbstract ctxGlobals empty_core_module decls
            = Inr (envF, elabEnv', M)"
    unfolding elab_declarations_def Let_def
    by (auto split: sum.splits prod.splits if_splits)
  have "fmdom (TE_Functions (CM_TyEnv empty_core_module)) = {||}"
    by (simp add: empty_core_module_def empty_module_tyenv_def)
  then show ?thesis
    using elab_declaration_list_undefined_funs[OF run] by auto
qed

(* The collected names depend only on the multiset of declarations, so they
   survive the dependency sort. *)
lemma decls_undefined_consts_mset_cong:
  assumes "mset ds = mset ds'"
  shows "decls_undefined_consts ds = decls_undefined_consts ds'"
  unfolding decls_undefined_consts_def
  using funion_list_map_cong[OF assms] .

lemma decls_undefined_funs_mset_cong:
  assumes "mset ds = mset ds'"
  shows "decls_undefined_funs ds = decls_undefined_funs ds'"
  unfolding decls_undefined_funs_def
  using funion_list_map_cong[OF assms] .


(* ========================================================================== *)
(* The link-step assembly                                                     *)
(* ========================================================================== *)

(* On a two-module link whose left operand carries no substitution, the merged
   substitution is the right operand's own: the raw union of the two input
   substitutions is the right one alone, and an idempotent substitution is its
   own (unique) closure. *)
lemma link_pair_subst:
  assumes link: "link_modules [i, m] = Inr l"
      and i_empty: "CM_TypeSubst i = fmempty"
      and idem: "idempotent_subst (CM_TypeSubst m)"
  shows "CM_TypeSubst l = CM_TypeSubst m"
proof -
  have u_eq: "fmlist_union (map CM_TypeSubst [i, m]) = CM_TypeSubst m"
    by (simp add: fmlist_union_def i_empty)
  have acyc: "acyclic_subst_deps (CM_TypeSubst m)"
    using link_modules_success_facts(3)[OF link] u_eq by simp
  have clos: "is_subst_closure (CM_TypeSubst m) (CM_TypeSubst l)"
    using link_modules_success_facts(4)[OF link] u_eq by simp
  show ?thesis
    using subst_closure_unique[OF acyc clos is_subst_closure_self[OF idem]] .
qed

(* On such a link (with the left operand at module scope), the normalized
   linked env is exactly the left env combined with the right module and
   resolved through its substitution - i.e. module_context_env. This equation
   is the M-side pivot of the assembly below: the fold invariant speaks about
   module_context_env, the linked result about CM_TyEnv (normalize_module l),
   and they are the same env. *)
lemma module_context_env_link_pair:
  assumes link: "link_modules [i, m] = Inr l"
      and i_empty: "CM_TypeSubst i = fmempty"
      and idem: "idempotent_subst (CM_TypeSubst m)"
      and scope_i: "tyenv_module_scope (CM_TyEnv i)"
  shows "CM_TyEnv (normalize_module l) = module_context_env (CM_TyEnv i) m"
proof -
  note fL = link_modules_result_fields[OF link]
  have subst_eq: "CM_TypeSubst l = CM_TypeSubst m"
    using link_pair_subst[OF link i_empty idem] .
  let ?pre = "(CM_TyEnv i) \<lparr>
          TE_GlobalVars := TE_GlobalVars (CM_TyEnv i) ++\<^sub>f TE_GlobalVars (CM_TyEnv m),
          TE_TypeVars := (TE_TypeVars (CM_TyEnv i) |\<union>| TE_TypeVars (CM_TyEnv m))
                           |-| fmdom (CM_TypeSubst m),
          TE_RuntimeTypeVars := (TE_RuntimeTypeVars (CM_TyEnv i)
                                 |\<union>| TE_RuntimeTypeVars (CM_TyEnv m))
                           |-| fmdom (CM_TypeSubst m),
          TE_AbstractAllocLevels :=
            fmdrop_fset (fmdom (CM_TypeSubst m))
              (TE_AbstractAllocLevels (CM_TyEnv i) ++\<^sub>f TE_AbstractAllocLevels (CM_TyEnv m)),
          TE_Functions := TE_Functions (CM_TyEnv i) ++\<^sub>f TE_Functions (CM_TyEnv m),
          TE_Datatypes := TE_Datatypes (CM_TyEnv i) ++\<^sub>f TE_Datatypes (CM_TyEnv m),
          TE_DataCtors := TE_DataCtors (CM_TyEnv i) ++\<^sub>f TE_DataCtors (CM_TyEnv m),
          TE_DataCtorsByType := TE_DataCtorsByType (CM_TyEnv i)
                                  ++\<^sub>f TE_DataCtorsByType (CM_TyEnv m)
        \<rparr>"
  have pre: "CM_TyEnv l = ?pre"
  proof (rule CoreTyEnv.equality)
    show "TE_LocalVars (CM_TyEnv l) = TE_LocalVars ?pre"
      using fL(1) scope_i unfolding tyenv_module_scope_def by simp
    show "TE_GlobalVars (CM_TyEnv l) = TE_GlobalVars ?pre"
      by (simp add: fL(2) fmlist_union_def)
    show "TE_GhostLocals (CM_TyEnv l) = TE_GhostLocals ?pre"
      using fL(3) scope_i unfolding tyenv_module_scope_def by simp
    show "TE_ConstLocals (CM_TyEnv l) = TE_ConstLocals ?pre"
      using fL(4) scope_i unfolding tyenv_module_scope_def by simp
    show "TE_TypeVars (CM_TyEnv l) = TE_TypeVars ?pre"
      by (simp add: fL(5) subst_eq funion_list_def funion_fempty_right)
    show "TE_RuntimeTypeVars (CM_TyEnv l) = TE_RuntimeTypeVars ?pre"
      by (simp add: fL(6) subst_eq funion_list_def funion_fempty_right)
    show "TE_AbstractAllocLevels (CM_TyEnv l) = TE_AbstractAllocLevels ?pre"
      by (simp add: fL(19) subst_eq fmlist_union_def)
    show "TE_ReturnType (CM_TyEnv l) = TE_ReturnType ?pre"
      using fL(8) scope_i unfolding tyenv_module_scope_def by simp
    show "TE_FunctionGhost (CM_TyEnv l) = TE_FunctionGhost ?pre"
      using fL(9) scope_i unfolding tyenv_module_scope_def by simp
    show "TE_FunctionImpure (CM_TyEnv l) = TE_FunctionImpure ?pre"
      using fL(18) scope_i unfolding tyenv_module_scope_def by simp
    show "TE_ProofGoal (CM_TyEnv l) = TE_ProofGoal ?pre"
      using fL(10) scope_i unfolding tyenv_module_scope_def by simp
    show "TE_ProofTopLevel (CM_TyEnv l) = TE_ProofTopLevel ?pre"
      using fL(11) scope_i unfolding tyenv_module_scope_def by simp
    show "TE_Functions (CM_TyEnv l) = TE_Functions ?pre"
      by (simp add: fL(12) fmlist_union_def)
    show "TE_Datatypes (CM_TyEnv l) = TE_Datatypes ?pre"
      by (simp add: fL(13) fmlist_union_def)
    show "TE_DataCtors (CM_TyEnv l) = TE_DataCtors ?pre"
      by (simp add: fL(14) fmlist_union_def)
    show "TE_DataCtorsByType (CM_TyEnv l) = TE_DataCtorsByType ?pre"
      by (simp add: fL(15) fmlist_union_def)
    show "CoreTyEnv.more (CM_TyEnv l) = CoreTyEnv.more ?pre"
      by simp
  qed
  show ?thesis
    unfolding normalize_module_def module_context_env_def
    using pre subst_eq by simp
qed

(* The typechecking-transfer halves of the assembly, one for globals and one
   for functions. Each splits a defined name of L between the two operands:
    - M side: the state env equation makes the fold invariant's typechecking
      conjunct literally a statement about the normalized linked env, so M's
      entries transfer by rewriting;
    - I side: I's own globals and functions, rewritten by M's substitution
      (which genuinely rewrites them - realizations resolve I's abstract
      types), re-typecheck in the wider linked env, via the
      substitution-preservation engine (TypeSubstModuleEnv) followed by the
      env-extension lemmas (TyEnvExtension). *)
(* The I-side typing transfer: a term well-typed in I's own env stays
   well-typed (with M's substitution applied to it and its type) in the
   normalized linked env. This is the substitution-preservation engine
   (TypeSubstModuleEnv) run over a mixed intermediate env in the style of
   link_mid_env, followed by its collapse onto the normalized linked env;
   asymmetric here because M is not well-typed on its own. The mixed env is
   not well-formed in general (its I-side payloads still mention the
   abstract types M realizes, so its ghost set is only an upper bound on the
   normalized env's); the engine needs only its binders to be distinct, which
   the I-side entries get from I's well-formedness and the M-side entries
   (the state env's own, verbatim) from the fold invariant. *)
lemma elab_link_mid_env_binders_distinct:
  assumes I_wt: "core_module_well_typed I"
      and I_norm: "CM_TypeSubst I = fmempty"
      and inv: "elab_decls_invariant (CM_TyEnv I) ownAbstract ctxGlobals env elabEnv M"
  shows "tyenv_binders_distinct (link_mid_env I M L)"
proof -
  let ?mid = "link_mid_env I M L"
  let ?\<sigma> = "CM_TypeSubst M"
  let ?envB = "CM_TyEnv (normalize_module M)"
  have env_def: "env = module_context_env (CM_TyEnv I) M"
    and wf_env: "tyenv_well_formed env"
    using inv unfolding elab_decls_invariant_def by blast+
  have I_nwt: "normalized_module_well_typed I"
    using core_module_well_typed_on_normalized[OF I_norm] I_wt by blast
  have wfI: "tyenv_well_formed (CM_TyEnv I)"
    using I_nwt unfolding normalized_module_well_typed_def by blast
  have normI: "normalize_module I = I"
    using normalize_module_id_when_empty[OF I_norm] .
  \<comment> \<open>Overlaid-family dichotomies: the I side is raw, the M side is
      normalize_module M's - i.e. exactly the state env's entries on
      M-declared names.\<close>
  have fn_cases: "\<And>name info. fmlookup (TE_Functions ?mid) name = Some info \<Longrightarrow>
                    fmlookup (TE_Functions (CM_TyEnv I)) name = Some info
                    \<or> fmlookup (TE_Functions ?envB) name = Some info"
    unfolding link_mid_env_simps normI using fmadd_drop_lookup_Some by fastforce
  have dc_cases: "\<And>name entry. fmlookup (TE_DataCtors ?mid) name = Some entry \<Longrightarrow>
                    fmlookup (TE_DataCtors (CM_TyEnv I)) name = Some entry
                    \<or> fmlookup (TE_DataCtors ?envB) name = Some entry"
    unfolding link_mid_env_simps normI using fmadd_drop_lookup_Some by fastforce
  have fn_env: "TE_Functions env
                  = fmmap (apply_subst_to_funinfo ?\<sigma>)
                          (TE_Functions (CM_TyEnv I) ++\<^sub>f TE_Functions (CM_TyEnv M))"
    unfolding env_def module_context_env_def by simp
  have dc_env: "TE_DataCtors env
                  = fmmap (apply_subst_to_datactor ?\<sigma>)
                          (TE_DataCtors (CM_TyEnv I) ++\<^sub>f TE_DataCtors (CM_TyEnv M))"
    unfolding env_def module_context_env_def by simp
  have fnB_env: "\<And>name info. fmlookup (TE_Functions ?envB) name = Some info \<Longrightarrow>
                   fmlookup (TE_Functions env) name = Some info"
    unfolding fn_env by (auto simp: fmlookup_dom_iff)
  have dcB_env: "\<And>name entry. fmlookup (TE_DataCtors ?envB) name = Some entry \<Longrightarrow>
                   fmlookup (TE_DataCtors env) name = Some entry"
    unfolding dc_env by (auto simp: fmlookup_dom_iff)
  show ?thesis
    unfolding tyenv_binders_distinct_def
  proof (intro conjI)
    show "tyenv_ctor_tyvars_distinct ?mid"
      unfolding tyenv_ctor_tyvars_distinct_def
    proof (intro allI impI)
      fix ctorName dtName tyVars payload
      assume lk: "fmlookup (TE_DataCtors ?mid) ctorName = Some (dtName, tyVars, payload)"
      from dc_cases[OF lk] show "distinct tyVars"
      proof
        assume "fmlookup (TE_DataCtors (CM_TyEnv I)) ctorName = Some (dtName, tyVars, payload)"
        then show ?thesis
          using wfI unfolding tyenv_well_formed_def tyenv_ctor_tyvars_distinct_def by blast
      next
        assume "fmlookup (TE_DataCtors ?envB) ctorName = Some (dtName, tyVars, payload)"
        then have "fmlookup (TE_DataCtors env) ctorName = Some (dtName, tyVars, payload)"
          by (rule dcB_env)
        then show ?thesis
          using wf_env unfolding tyenv_well_formed_def tyenv_ctor_tyvars_distinct_def by blast
      qed
    qed
    show "tyenv_fun_tyvars_distinct ?mid"
      unfolding tyenv_fun_tyvars_distinct_def
    proof (intro allI impI)
      fix funName info
      assume lk: "fmlookup (TE_Functions ?mid) funName = Some info"
      from fn_cases[OF lk] show "distinct (FI_TyArgs info)"
      proof
        assume "fmlookup (TE_Functions (CM_TyEnv I)) funName = Some info"
        then show ?thesis
          using wfI unfolding tyenv_well_formed_def tyenv_fun_tyvars_distinct_def by blast
      next
        assume "fmlookup (TE_Functions ?envB) funName = Some info"
        then have "fmlookup (TE_Functions env) funName = Some info"
          by (rule fnB_env)
        then show ?thesis
          using wf_env unfolding tyenv_well_formed_def tyenv_fun_tyvars_distinct_def by blast
      qed
    qed
  qed
qed

(* The substitution side conditions over the mixed intermediate env: the
   ranges are well-kinded in the target env (the fold invariant's
   typesubst_well_kinded clause, read through the state env equation), the
   unresolved type variables survive into the target env, and the mid env's
   binders avoid the substitution's names (the fold invariant's
   scope_bound_tyvars clause - every mid entry's binders appear verbatim on a
   state env entry). *)
lemma elab_link_mid_env_subst_ok:
  assumes I_wt: "core_module_well_typed I"
      and I_norm: "CM_TypeSubst I = fmempty"
      and inv: "elab_decls_invariant (CM_TyEnv I) ownAbstract ctxGlobals env elabEnv M"
      and link: "link_modules [I, M] = Inr L"
  shows "module_env_subst_ok (CM_TypeSubst L) (CM_TyEnv (normalize_module L))
                             (link_mid_env I M L)"
proof -
  have env_def: "env = module_context_env (CM_TyEnv I) M"
    and invM: "core_module_invariant M"
    and wk_env: "typesubst_well_kinded env (CM_TypeSubst M)"
    and cap_env: "subst_names (CM_TypeSubst M) |\<inter>| scope_bound_tyvars env elabEnv = {||}"
    using inv unfolding elab_decls_invariant_def by blast+
  have idemM: "idempotent_subst (CM_TypeSubst M)"
    using invM unfolding core_module_invariant_def by blast
  have I_nwt: "normalized_module_well_typed I"
    using core_module_well_typed_on_normalized[OF I_norm] I_wt by blast
  have scope_I: "tyenv_module_scope (CM_TyEnv I)"
    using I_nwt unfolding normalized_module_well_typed_def by blast
  have invI: "core_module_invariant I"
    using core_module_well_typed_invariant[OF I_wt] .
  have subst_eq: "CM_TypeSubst L = CM_TypeSubst M"
    using link_pair_subst[OF link I_norm idemM] .
  have env_eq: "CM_TyEnv (normalize_module L) = env"
    unfolding env_def
    by (rule module_context_env_link_pair[OF link I_norm idemM scope_I])
  note fL = link_modules_result_fields[OF link]
  have linkI: "link_modules [I] = Inr I"
    using link_modules_singleton_of_input[OF link _ invI] by simp
  have linkM1: "link_modules [M] = Inr M"
    using link_modules_singleton_of_input[OF link _ invM] by simp
  have setMS: "set [I, M] = set [I] \<union> set [M]" by auto

  \<comment> \<open>Intersecting with a subset of a disjoint set.\<close>
  have empty_inter: "\<And>A B C. A |\<inter>| C = {||} \<Longrightarrow> B |\<subseteq>| C \<Longrightarrow> A |\<inter>| B = ({||} :: string fset)"
    by (metis inf_mono le_bot order_refl)

  \<comment> \<open>The state env's tables, as substitution images of the two-sided unions.\<close>
  have fn_env: "TE_Functions env
                  = fmmap (apply_subst_to_funinfo (CM_TypeSubst M))
                          (TE_Functions (CM_TyEnv I) ++\<^sub>f TE_Functions (CM_TyEnv M))"
    unfolding env_def module_context_env_def by simp
  have dc_env: "TE_DataCtors env
                  = fmmap (apply_subst_to_datactor (CM_TypeSubst M))
                          (TE_DataCtors (CM_TyEnv I) ++\<^sub>f TE_DataCtors (CM_TyEnv M))"
    unfolding env_def module_context_env_def by simp
  have fnL: "TE_Functions (CM_TyEnv L)
               = TE_Functions (CM_TyEnv I) ++\<^sub>f TE_Functions (CM_TyEnv M)"
    by (simp add: fL(12) fmlist_union_def)
  have dcL: "TE_DataCtors (CM_TyEnv L)
               = TE_DataCtors (CM_TyEnv I) ++\<^sub>f TE_DataCtors (CM_TyEnv M)"
    by (simp add: fL(14) fmlist_union_def)

  \<comment> \<open>The table and tyvar clauses, as in link_mid_env_subst_ok.\<close>
  have dt: "TE_Datatypes (CM_TyEnv (normalize_module L)) = TE_Datatypes (link_mid_env I M L)"
    by simp
  have bt: "TE_DataCtorsByType (CM_TyEnv (normalize_module L))
              = TE_DataCtorsByType (link_mid_env I M L)"
    by simp
  have dc: "TE_DataCtors (CM_TyEnv (normalize_module L))
              = fmmap (apply_subst_to_datactor (CM_TypeSubst L))
                      (TE_DataCtors (link_mid_env I M L))"
    by (simp add: link_mid_env_family_collapse(3)[OF linkI linkM1 link setMS, symmetric])
  have abs: "TE_AbstractTypes (CM_TyEnv (normalize_module L))
               = TE_AbstractTypes (link_mid_env I M L) |-| fmdom (CM_TypeSubst L)"
  proof (rule fset_eqI)
    fix x
    show "x |\<in>| TE_AbstractTypes (CM_TyEnv (normalize_module L))
            \<longleftrightarrow> x |\<in>| TE_AbstractTypes (link_mid_env I M L) |-| fmdom (CM_TypeSubst L)"
      by (auto simp: link_pair_tyvar_split(3)[OF linkI linkM1 link setMS])
  qed
  have invL: "core_module_invariant L"
    by (rule link_modules_invariant[OF link]) (simp add: invI invM)
  have scopeL: "TE_RuntimeTypeVars (CM_TyEnv (normalize_module L))
                  |\<subseteq>| TE_AbstractTypes (CM_TyEnv (normalize_module L))"
  proof -
    have "TE_RuntimeTypeVars (CM_TyEnv L) |\<subseteq>| TE_TypeVars (CM_TyEnv L)"
     and "TE_AbstractTypes (CM_TyEnv L) = TE_TypeVars (CM_TyEnv L)"
      using invL unfolding core_module_invariant_def tyenv_module_scope_def by blast+
    then show ?thesis by (simp add: normalize_module_def apply_subst_to_tyenv_def)
  qed

  show ?thesis
    unfolding module_env_subst_ok_def
  proof (intro conjI)
    show "TE_Datatypes (CM_TyEnv (normalize_module L)) = TE_Datatypes (link_mid_env I M L)"
      by (rule dt)
    show "TE_DataCtorsByType (CM_TyEnv (normalize_module L))
            = TE_DataCtorsByType (link_mid_env I M L)"
      by (rule bt)
    show "TE_DataCtors (CM_TyEnv (normalize_module L))
            = fmmap (apply_subst_to_datactor (CM_TypeSubst L))
                    (TE_DataCtors (link_mid_env I M L))"
      by (rule dc)
    show "TE_AbstractTypes (CM_TyEnv (normalize_module L))
            = TE_AbstractTypes (link_mid_env I M L) |-| fmdom (CM_TypeSubst L)"
      by (rule abs)
    \<comment> \<open>The ghost clause: resolving runtime abstract types by runtime types
        (the linker's runtime gate) can only make datatypes runtime.\<close>
    show "ghost_datatypes (CM_TyEnv (normalize_module L))
            \<subseteq> ghost_datatypes (link_mid_env I M L)"
    proof (rule ghost_datatypes_subst_antitone[OF dt bt dc abs _
                                                 link_mid_env_runtime_ok[OF linkI linkM1 link setMS]
                                                 scopeL])
      fix ctorName dtName tyVars payload
      assume lk: "fmlookup (TE_DataCtors (link_mid_env I M L)) ctorName
                    = Some (dtName, tyVars, payload)"
      obtain payload0 where
        raw: "fmlookup (TE_DataCtors (CM_TyEnv L)) ctorName = Some (dtName, tyVars, payload0)"
        by (rule link_mid_env_ctors_lookup[OF linkI linkM1 link setMS lk])
      have env_lk: "fmlookup (TE_DataCtors env) ctorName
                      = Some (dtName, tyVars, apply_subst (CM_TypeSubst M) payload0)"
        unfolding dc_env using raw[unfolded dcL] by auto
      have sub: "fset_of_list tyVars |\<subseteq>| scope_bound_tyvars env elabEnv"
        by (rule scope_bound_tyvars_ctor_entry[OF env_lk])
      show "subst_names (CM_TypeSubst L) |\<inter>| fset_of_list tyVars = {||}"
        unfolding subst_eq
        by (rule empty_inter[OF cap_env sub])
    qed
    show "\<forall>n. n |\<in>| TE_TypeVars (link_mid_env I M L) \<longrightarrow>
            (case fmlookup (CM_TypeSubst L) n of
               Some ty' \<Rightarrow> is_well_kinded (CM_TyEnv (normalize_module L)) ty'
             | None \<Rightarrow> n |\<in>| TE_TypeVars (CM_TyEnv (normalize_module L)))"
    proof (intro allI impI)
      fix n assume n_in: "n |\<in>| TE_TypeVars (link_mid_env I M L)"
      show "case fmlookup (CM_TypeSubst L) n of
              Some ty' \<Rightarrow> is_well_kinded (CM_TyEnv (normalize_module L)) ty'
            | None \<Rightarrow> n |\<in>| TE_TypeVars (CM_TyEnv (normalize_module L))"
      proof (cases "fmlookup (CM_TypeSubst L) n")
        case None
        have n_union: "n |\<in>| TE_TypeVars (CM_TyEnv I) |\<union>| TE_TypeVars (CM_TyEnv M)"
          using n_in by simp
        have n_out: "n |\<notin>| fmdom (CM_TypeSubst L)"
          using fmdom_notI[OF None] .
        have "n |\<in>| TE_TypeVars (CM_TyEnv L)"
          using n_union n_out
          by (simp add: fL(5) funion_list_def funion_fempty_right)
        then show ?thesis using None by simp
      next
        case (Some ty')
        have "fmlookup (CM_TypeSubst M) n = Some ty'"
          using Some subst_eq by simp
        then have wk: "is_well_kinded env ty'"
          using wk_env unfolding typesubst_well_kinded_def by blast
        show ?thesis
          using Some wk unfolding env_eq[symmetric] by simp
      qed
    qed
    show "\<forall>funName info.
            fmlookup (TE_Functions (link_mid_env I M L)) funName = Some info \<longrightarrow>
            subst_names (CM_TypeSubst L) |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
    proof (intro allI impI)
      fix funName info
      assume lk: "fmlookup (TE_Functions (link_mid_env I M L)) funName = Some info"
      obtain info0 where
        raw: "fmlookup (TE_Functions (CM_TyEnv L)) funName = Some info0" and
        "info = apply_subst_to_funinfo (CM_TypeSubst I) info0
           \<or> info = apply_subst_to_funinfo (CM_TypeSubst M) info0" and
        tyargs: "FI_TyArgs info = FI_TyArgs info0" and
        "FI_Ghost info = FI_Ghost info0" and
        "apply_subst_to_funinfo (CM_TypeSubst L) info
           = apply_subst_to_funinfo (CM_TypeSubst L) info0"
        by (rule link_mid_env_functions_lookup[OF linkI linkM1 link setMS lk])
      have env_lk: "fmlookup (TE_Functions env) funName
                      = Some (apply_subst_to_funinfo (CM_TypeSubst M) info0)"
        unfolding fn_env using raw[unfolded fnL] by auto
      have ran: "apply_subst_to_funinfo (CM_TypeSubst M) info0 |\<in>| fmran (TE_Functions env)"
        using fmranI[OF env_lk] .
      have img: "fset_of_list (FI_TyArgs info0)
                   |\<in>| (\<lambda>info. fset_of_list (FI_TyArgs info)) |`| fmran (TE_Functions env)"
        using fimageI[OF ran, of "\<lambda>info. fset_of_list (FI_TyArgs info)"] by simp
      have "fset_of_list (FI_TyArgs info0)
              |\<subseteq>| ffUnion ((\<lambda>info. fset_of_list (FI_TyArgs info))
                            |`| fmran (TE_Functions env))"
        by (metis fequalityE ffUnion_fsubset_iff img)
      then have sub: "fset_of_list (FI_TyArgs info0) |\<subseteq>| scope_bound_tyvars env elabEnv"
        unfolding scope_bound_tyvars_def by auto
      show "subst_names (CM_TypeSubst L) |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
        unfolding subst_eq tyargs
        by (rule empty_inter[OF cap_env sub])
    qed
    show "\<forall>ctorName dtName tyVars payload.
            fmlookup (TE_DataCtors (link_mid_env I M L)) ctorName
              = Some (dtName, tyVars, payload) \<longrightarrow>
            subst_names (CM_TypeSubst L) |\<inter>| fset_of_list tyVars = {||}"
    proof (intro allI impI)
      fix ctorName dtName tyVars payload
      assume lk: "fmlookup (TE_DataCtors (link_mid_env I M L)) ctorName
                    = Some (dtName, tyVars, payload)"
      obtain payload0 where
        raw: "fmlookup (TE_DataCtors (CM_TyEnv L)) ctorName = Some (dtName, tyVars, payload0)"
        by (rule link_mid_env_ctors_lookup[OF linkI linkM1 link setMS lk])
      have env_lk: "fmlookup (TE_DataCtors env) ctorName
                      = Some (dtName, tyVars, apply_subst (CM_TypeSubst M) payload0)"
        unfolding dc_env using raw[unfolded dcL] by auto
      have ran: "(dtName, tyVars, apply_subst (CM_TypeSubst M) payload0)
                   |\<in>| fmran (TE_DataCtors env)"
        using fmranI[OF env_lk] .
      have img: "fset_of_list tyVars
                   |\<in>| (\<lambda>(_, tyVars, _). fset_of_list tyVars) |`| fmran (TE_DataCtors env)"
        using fimageI[OF ran, of "\<lambda>(_, tyVars, _). fset_of_list tyVars"] by simp
      have "fset_of_list tyVars
              |\<subseteq>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars)
                            |`| fmran (TE_DataCtors env))"
        by (metis ffUnion_fsubset_iff img verit_comp_simplify1(2))
      then have sub: "fset_of_list tyVars |\<subseteq>| scope_bound_tyvars env elabEnv"
        unfolding scope_bound_tyvars_def by auto
      show "subst_names (CM_TypeSubst L) |\<inter>| fset_of_list tyVars = {||}"
        unfolding subst_eq
        by (rule empty_inter[OF cap_env sub])
    qed
  qed
qed

lemma elab_link_term_transfer:
  assumes I_wt: "core_module_well_typed I"
      and I_norm: "CM_TypeSubst I = fmempty"
      and inv: "elab_decls_invariant (CM_TyEnv I) ownAbstract ctxGlobals env elabEnv M"
      and link: "link_modules [I, M] = Inr L"
      and t0: "core_term_type (CM_TyEnv I) ghost tm = Some ty"
  shows "core_term_type (CM_TyEnv (normalize_module L)) ghost
                        (apply_subst_to_term (CM_TypeSubst M) tm)
           = Some (apply_subst (CM_TypeSubst M) ty)"
proof -
  have invM: "core_module_invariant M"
    using inv unfolding elab_decls_invariant_def by blast
  have idemM: "idempotent_subst (CM_TypeSubst M)"
    using invM unfolding core_module_invariant_def by blast
  have I_nwt: "normalized_module_well_typed I"
    using core_module_well_typed_on_normalized[OF I_norm] I_wt by blast
  have wfI: "tyenv_well_formed (CM_TyEnv I)"
    using I_nwt unfolding normalized_module_well_typed_def by blast
  have invI: "core_module_invariant I"
    using core_module_well_typed_invariant[OF I_wt] .
  have subst_eq: "CM_TypeSubst L = CM_TypeSubst M"
    using link_pair_subst[OF link I_norm idemM] .
  have normI: "normalize_module I = I"
    using normalize_module_id_when_empty[OF I_norm] .
  have linkI: "link_modules [I] = Inr I"
    using link_modules_singleton_of_input[OF link _ invI] by simp
  have linkM1: "link_modules [M] = Inr M"
    using link_modules_singleton_of_input[OF link _ invM] by simp
  have setMS: "set [I, M] = set [I] \<union> set [M]" by auto
  have wfIn: "tyenv_well_formed (CM_TyEnv (normalize_module I))"
    unfolding normI by (rule wfI)

  let ?e1 = "(CM_TyEnv I)
               \<lparr> TE_TypeVars := TE_TypeVars (CM_TyEnv I) |\<union>| TE_TypeVars (CM_TyEnv M),
                 TE_RuntimeTypeVars :=
                   TE_RuntimeTypeVars (CM_TyEnv I)
                   |\<union>| TE_RuntimeTypeVars (CM_TyEnv M) \<rparr>"
  \<comment> \<open>Widen the tyvar fields by the M side's.\<close>
  have t1: "core_term_type ?e1 ghost tm = Some ty"
    using core_term_type_irrelevant_tyvar[OF t0,
            where extraTV = "TE_TypeVars (CM_TyEnv M)"
              and extraRT = "TE_RuntimeTypeVars (CM_TyEnv M)"]
    by simp
  \<comment> \<open>Extend along the declaration axis into the mid env.\<close>
  have ext: "tyenv_extends ?e1 (link_mid_env I M L)"
    using link_mid_env_extends[OF linkI linkM1 link setMS wfIn]
    unfolding normI .
  have cons1: "tyenv_ctors_consistent ?e1"
    using wfI unfolding tyenv_well_formed_def tyenv_ctors_consistent_def by simp
  have t2: "core_term_type (link_mid_env I M L) ghost tm = Some ty"
    using core_term_type_tyenv_extends[OF ext cons1 t1] .
  \<comment> \<open>Substitute with the link's substitution, then collapse the env.\<close>
  have cp_L: "\<forall>ty' \<in> fmran' (CM_TypeSubst L). is_complete_type ty'"
    using inv unfolding elab_decls_invariant_def typesubst_complete_def subst_eq by blast
  have t3: "core_term_type
              (apply_subst_to_module_env (CM_TypeSubst L)
                 (CM_TyEnv (normalize_module L)) (link_mid_env I M L))
              ghost (apply_subst_to_term (CM_TypeSubst L) tm)
              = Some (apply_subst (CM_TypeSubst L) ty)"
    using core_term_type_subst_module_env[OF t2
            elab_link_mid_env_binders_distinct[OF I_wt I_norm inv]
            elab_link_mid_env_subst_ok[OF I_wt I_norm inv link]]
          link_mid_env_runtime_ok[OF linkI linkM1 link setMS] cp_L
    by blast
  show ?thesis
    using t3
    unfolding link_mid_env_collapse[OF linkI linkM1 link setMS] subst_eq
    using
      \<open>apply_subst_to_module_env (CM_TypeSubst L) (CM_TyEnv (normalize_module L)) (link_mid_env I M L) = CM_TyEnv (normalize_module L)\<close>
      subst_eq by auto
qed

(* Value analogue of elab_link_term_transfer: an I-side value judgment moves
   to the normalized linked env. Values contain no types, so the tyvar-widening
   step of the term chain is unnecessary (value_has_type ignores the tyvar
   fields); one env_mono application along the declaration axis, then the
   value-side substitution engine, then the collapse equation. *)
lemma elab_link_value_transfer:
  assumes I_wt: "core_module_well_typed I"
      and I_norm: "CM_TypeSubst I = fmempty"
      and inv: "elab_decls_invariant (CM_TyEnv I) ownAbstract ctxGlobals env elabEnv M"
      and link: "link_modules [I, M] = Inr L"
      and v0: "value_has_type (CM_TyEnv I) v ty"
  shows "value_has_type (CM_TyEnv (normalize_module L)) v (apply_subst (CM_TypeSubst M) ty)"
proof -
  have invM: "core_module_invariant M"
    using inv unfolding elab_decls_invariant_def by blast
  have idemM: "idempotent_subst (CM_TypeSubst M)"
    using invM unfolding core_module_invariant_def by blast
  have I_nwt: "normalized_module_well_typed I"
    using core_module_well_typed_on_normalized[OF I_norm] I_wt by blast
  have wfI: "tyenv_well_formed (CM_TyEnv I)"
    using I_nwt unfolding normalized_module_well_typed_def by blast
  have invI: "core_module_invariant I"
    using core_module_well_typed_invariant[OF I_wt] .
  have subst_eq: "CM_TypeSubst L = CM_TypeSubst M"
    using link_pair_subst[OF link I_norm idemM] .
  have normI: "normalize_module I = I"
    using normalize_module_id_when_empty[OF I_norm] .
  have linkI: "link_modules [I] = Inr I"
    using link_modules_singleton_of_input[OF link _ invI] by simp
  have linkM1: "link_modules [M] = Inr M"
    using link_modules_singleton_of_input[OF link _ invM] by simp
  have setMS: "set [I, M] = set [I] \<union> set [M]" by auto
  have wfIn: "tyenv_well_formed (CM_TyEnv (normalize_module I))"
    unfolding normI by (rule wfI)
  let ?e1 = "(CM_TyEnv I)
               \<lparr> TE_TypeVars := TE_TypeVars (CM_TyEnv I) |\<union>| TE_TypeVars (CM_TyEnv M),
                 TE_RuntimeTypeVars :=
                   TE_RuntimeTypeVars (CM_TyEnv I)
                   |\<union>| TE_RuntimeTypeVars (CM_TyEnv M) \<rparr>"
  have ext: "tyenv_extends ?e1 (link_mid_env I M L)"
    using link_mid_env_extends[OF linkI linkM1 link setMS wfIn]
    unfolding normI .
  \<comment> \<open>One extension step: ?e1's datatype fields are exactly CM_TyEnv I's.\<close>
  have v_mid: "value_has_type (link_mid_env I M L) v ty"
  proof (rule value_has_type_env_mono[OF _ _ v0])
    fix c e assume "fmlookup (TE_DataCtors (CM_TyEnv I)) c = Some e"
    then have "fmlookup (TE_DataCtors ?e1) c = Some e" by simp
    then show "fmlookup (TE_DataCtors (link_mid_env I M L)) c = Some e"
      using ext unfolding tyenv_extends_def by blast
  next
    fix d n assume "fmlookup (TE_Datatypes (CM_TyEnv I)) d = Some n"
    then have "fmlookup (TE_Datatypes ?e1) d = Some n" by simp
    then show "fmlookup (TE_Datatypes (link_mid_env I M L)) d = Some n"
      using ext unfolding tyenv_extends_def by blast
  qed
  \<comment> \<open>Substitute with the link's substitution, then collapse the env.\<close>
  have v_subst: "value_has_type
                   (apply_subst_to_module_env (CM_TypeSubst L)
                      (CM_TyEnv (normalize_module L)) (link_mid_env I M L))
                   v (apply_subst (CM_TypeSubst L) ty)"
    by (rule value_has_type_subst_module_env[OF v_mid
              elab_link_mid_env_binders_distinct[OF I_wt I_norm inv]
              elab_link_mid_env_subst_ok[OF I_wt I_norm inv link]])
  show ?thesis
    using v_subst link_mid_env_collapse[OF linkI linkM1 link setMS] subst_eq by simp
qed

lemma elab_link_globals:
  assumes I_wt: "core_module_well_typed I"
      and I_norm: "CM_TypeSubst I = fmempty"
      and inv: "elab_decls_invariant (CM_TyEnv I) ownAbstract ctxGlobals env elabEnv M"
      and link: "link_modules [I, M] = Inr L"
  shows "module_globals_well_typed (CM_TyEnv (normalize_module L))
                                   (CM_GlobalVars (normalize_module L))"
proof -
  let ?\<sigma> = "CM_TypeSubst M"
  \<comment> \<open>Shared setup.\<close>
  have env_def: "env = module_context_env (CM_TyEnv I) M"
    and invM: "core_module_invariant M"
    and gwtM: "module_globals_well_typed env (CM_GlobalVars (normalize_module M))"
    using inv unfolding elab_decls_invariant_def by blast+
  have idemM: "idempotent_subst ?\<sigma>"
    using invM unfolding core_module_invariant_def by blast
  have I_nwt: "normalized_module_well_typed I"
    using core_module_well_typed_on_normalized[OF I_norm] I_wt by blast
  have scope_I: "tyenv_module_scope (CM_TyEnv I)"
    and gwtI: "module_globals_well_typed (CM_TyEnv I) (CM_GlobalVars I)"
    using I_nwt unfolding normalized_module_well_typed_def by blast+
  have invI: "core_module_invariant I"
    using core_module_well_typed_invariant[OF I_wt] .
  have subst_eq: "CM_TypeSubst L = ?\<sigma>"
    using link_pair_subst[OF link I_norm idemM] .
  have env_eq: "CM_TyEnv (normalize_module L) = env"
    unfolding env_def
    by (rule module_context_env_link_pair[OF link I_norm idemM scope_I])
  note fL = link_modules_result_fields[OF link]

  \<comment> \<open>Domain disjointness of the two operands' global tables.\<close>
  have disj: "link_fields_disjoint [I, M]"
    using link_modules_success_facts(1)[OF link] .
  have gv_decl_disj: "fmdom (TE_GlobalVars (CM_TyEnv I))
                        |\<inter>| fmdom (TE_GlobalVars (CM_TyEnv M)) = {||}"
    using disj unfolding link_fields_disjoint_def
    by (simp add: fmdisjoint_list_Cons fmdisjoint_def)

  show ?thesis
    unfolding module_globals_well_typed_def
  proof (intro allI impI)
    fix name v
    assume look': "fmlookup (CM_GlobalVars (normalize_module L)) name = Some v"
    have gvL: "CM_GlobalVars L = CM_GlobalVars I ++\<^sub>f CM_GlobalVars M"
      by (simp add: fL(16) fmlist_union_def)
    from look' have raw: "fmlookup (CM_GlobalVars L) name = Some v"
      by (simp add: normalize_module_def)
    show "\<exists>declTy.
            fmlookup (TE_GlobalVars (CM_TyEnv (normalize_module L))) name = Some declTy \<and>
            value_has_type (CM_TyEnv (normalize_module L)) v declTy"
    proof (cases "fmlookup (CM_GlobalVars M) name")
      case (Some vM)
      \<comment> \<open>M-side entry: the fold invariant's globals clause is already a
          statement about the normalized linked env.\<close>
      have inM: "name |\<in>| fmdom (CM_GlobalVars M)"
        using Some by (auto simp: fmlookup_dom_iff)
      have v_eq: "v = vM"
        using raw Some inM unfolding gvL by simp
      have "fmlookup (CM_GlobalVars (normalize_module M)) name = Some v"
        using Some v_eq by (simp add: normalize_module_def)
      then obtain declTy where
        declM: "fmlookup (TE_GlobalVars env) name = Some declTy" and
        vhtM: "value_has_type env v declTy"
        using gwtM unfolding module_globals_well_typed_def by blast
      show ?thesis
        using declM vhtM unfolding env_eq by blast
    next
      case None
      \<comment> \<open>I-side entry: transfer I's own value judgment across the
          declaration extension and the substitution.\<close>
      have inI: "fmlookup (CM_GlobalVars I) name = Some v"
        using raw None unfolding gvL by (auto simp: fmlookup_dom_iff split: if_splits)
      obtain declTy0 where
        declI: "fmlookup (TE_GlobalVars (CM_TyEnv I)) name = Some declTy0" and
        vhtI: "value_has_type (CM_TyEnv I) v declTy0"
        using gwtI inI unfolding module_globals_well_typed_def by blast
      \<comment> \<open>The declared type in the state env, via the I side of the union.\<close>
      have notinM: "name |\<notin>| fmdom (TE_GlobalVars (CM_TyEnv M))"
        using gv_decl_disj declI by (meson disjoint_iff_fnot_equal fmdomI)
      have declEnv: "fmlookup (TE_GlobalVars env) name = Some (apply_subst ?\<sigma> declTy0)"
        unfolding env_def module_context_env_def
        using declI notinM by simp
      have "value_has_type (CM_TyEnv (normalize_module L)) v (apply_subst ?\<sigma> declTy0)"
        using elab_link_value_transfer[OF I_wt I_norm inv link vhtI] .
      then show ?thesis
        using declEnv unfolding env_eq by blast
    qed
  qed
qed

(* Functions analogue of elab_link_globals. The M-side entries are covered by
   the fold invariant's own functions clause (already phrased over the
   normalized linked env). An I-side definition is transferred through the
   body-level chain of the whole-program proof - widen the body env's tyvar
   fields by M's, extend along the declaration axis into the mid env's body
   env, substitute, collapse - where the body-level transfer lemmas take the
   needed side conventions (Abs = TV, RTV |<=| TV) from the structural module
   invariants rather than from M's (unavailable) well-typedness. *)
lemma elab_link_functions:
  assumes I_wt: "core_module_well_typed I"
      and I_norm: "CM_TypeSubst I = fmempty"
      and inv: "elab_decls_invariant (CM_TyEnv I) ownAbstract ctxGlobals env elabEnv M"
      and link: "link_modules [I, M] = Inr L"
  shows "module_functions_well_typed (CM_TyEnv (normalize_module L))
                                     (CM_Functions (normalize_module L))"
proof -
  let ?\<sigma> = "CM_TypeSubst M"
  let ?mid = "link_mid_env I M L"
  \<comment> \<open>Shared setup.\<close>
  have env_def: "env = module_context_env (CM_TyEnv I) M"
    and invM: "core_module_invariant M"
    and fwtM: "module_functions_well_typed env (CM_Functions (normalize_module M))"
    using inv unfolding elab_decls_invariant_def by blast+
  have idemM: "idempotent_subst ?\<sigma>"
    using invM unfolding core_module_invariant_def by blast
  have I_nwt: "normalized_module_well_typed I"
    using core_module_well_typed_on_normalized[OF I_norm] I_wt by blast
  have wfI: "tyenv_well_formed (CM_TyEnv I)"
    and scope_I: "tyenv_module_scope (CM_TyEnv I)"
    and fwtI: "module_functions_well_typed (CM_TyEnv I) (CM_Functions I)"
    using I_nwt unfolding normalized_module_well_typed_def by blast+
  have invI: "core_module_invariant I"
    using core_module_well_typed_invariant[OF I_wt] .
  have subst_eq: "CM_TypeSubst L = ?\<sigma>"
    using link_pair_subst[OF link I_norm idemM] .
  have env_eq: "CM_TyEnv (normalize_module L) = env"
    unfolding env_def
    by (rule module_context_env_link_pair[OF link I_norm idemM scope_I])
  note fL = link_modules_result_fields[OF link]
  have normI: "normalize_module I = I"
    using normalize_module_id_when_empty[OF I_norm] .
  have linkI: "link_modules [I] = Inr I"
    using link_modules_singleton_of_input[OF link _ invI] by simp
  have linkM1: "link_modules [M] = Inr M"
    using link_modules_singleton_of_input[OF link _ invM] by simp
  have setMS: "set [I, M] = set [I] \<union> set [M]" by auto
  have subI: "set [I] \<subseteq> set [I, M]" by auto
  have wfIn: "tyenv_well_formed (CM_TyEnv (normalize_module I))"
    unfolding normI by (rule wfI)
  have mid_bd: "tyenv_binders_distinct ?mid"
    by (rule elab_link_mid_env_binders_distinct[OF I_wt I_norm inv])

  \<comment> \<open>Side and whole-link tyvar conventions, from the structural invariants.\<close>
  have absI: "TE_AbstractTypes (CM_TyEnv I) = TE_TypeVars (CM_TyEnv I)"
    using scope_I unfolding tyenv_module_scope_def by blast
  have rtvI: "TE_RuntimeTypeVars (CM_TyEnv I) |\<subseteq>| TE_TypeVars (CM_TyEnv I)"
    using invI unfolding core_module_invariant_def by blast
  have absM: "TE_AbstractTypes (CM_TyEnv M) = TE_TypeVars (CM_TyEnv M)"
    using invM unfolding core_module_invariant_def tyenv_module_scope_def by blast
  have rtvM: "TE_RuntimeTypeVars (CM_TyEnv M) |\<subseteq>| TE_TypeVars (CM_TyEnv M)"
    using invM unfolding core_module_invariant_def by blast
  have invL: "core_module_invariant L"
    by (rule link_modules_invariant[OF link]) (simp add: invI invM)
  have absL: "TE_AbstractTypes (CM_TyEnv L) = TE_TypeVars (CM_TyEnv L)"
    using invL unfolding core_module_invariant_def tyenv_module_scope_def by blast
  have rtvL: "TE_RuntimeTypeVars (CM_TyEnv L) |\<subseteq>| TE_TypeVars (CM_TyEnv L)"
    using invL unfolding core_module_invariant_def by blast

  \<comment> \<open>Domain disjointness of the two operands' function tables.\<close>
  have disj: "link_fields_disjoint [I, M]"
    using link_modules_success_facts(1)[OF link] .
  have fn_decl_disj: "fmdom (TE_Functions (CM_TyEnv I))
                        |\<inter>| fmdom (TE_Functions (CM_TyEnv M)) = {||}"
    using disj unfolding link_fields_disjoint_def
    by (simp add: fmdisjoint_list_Cons fmdisjoint_def)

  show ?thesis
    unfolding module_functions_well_typed_def
  proof (intro allI impI)
    fix name f'
    assume look': "fmlookup (CM_Functions (normalize_module L)) name = Some f'"
    have fnL: "CM_Functions L = CM_Functions I ++\<^sub>f CM_Functions M"
      by (simp add: fL(17) fmlist_union_def)
    from look' obtain f where
      raw: "fmlookup (CM_Functions L) name = Some f" and
      f'_eq: "f' = f \<lparr> CF_Body := map_option (apply_subst_to_statement_list ?\<sigma>)
                                              (CF_Body f),
                         CF_Decreases := map_option (apply_subst_to_term ?\<sigma>)
                                                    (CF_Decreases f) \<rparr>"
      by (auto simp: subst_eq)
    show "\<exists>info.
            fmlookup (TE_Functions (CM_TyEnv (normalize_module L))) name = Some info \<and>
            length (CF_Args f') = length (FI_TmArgs info) \<and>
            distinct (CF_Args f') \<and>
            (case CF_Body f' of
               None \<Rightarrow> True
             | Some body \<Rightarrow>
                 core_statement_list_type
                   (module_body_env_for (CM_TyEnv (normalize_module L))
                                        (CF_Args f') info)
                   (FI_Ghost info) body \<noteq> None) \<and>
            fun_contracts_well_typed (CM_TyEnv (normalize_module L)) info \<and>
            has_valid_decreases_type
              (module_body_env_for (CM_TyEnv (normalize_module L)) (CF_Args f') info)
              (CF_Decreases f')"
    proof (cases "fmlookup (CM_Functions M) name")
      case (Some fM)
      \<comment> \<open>M-side entry: the fold invariant's typechecking clause is already a
          statement about the normalized linked env.\<close>
      have inM: "name |\<in>| fmdom (CM_Functions M)"
        using Some by (auto simp: fmlookup_dom_iff)
      have f_eq: "f = fM"
        using raw Some inM unfolding fnL by simp
      have f'_isM: "fmlookup (CM_Functions (normalize_module M)) name = Some f'"
        using Some by (simp add: f'_eq f_eq)
      obtain info where
        declM: "fmlookup (TE_Functions env) name = Some info" and
        lenM: "length (CF_Args f') = length (FI_TmArgs info)" and
        distM: "distinct (CF_Args f')" and
        bodyM: "case CF_Body f' of
                  None \<Rightarrow> True
                | Some body \<Rightarrow>
                    core_statement_list_type
                      (module_body_env_for env (CF_Args f') info)
                      (FI_Ghost info) body \<noteq> None" and
        ctrM: "fun_contracts_well_typed env info" and
        decrM: "has_valid_decreases_type
                  (module_body_env_for env (CF_Args f') info) (CF_Decreases f')"
        using fwtM f'_isM unfolding module_functions_well_typed_def by blast
      show ?thesis
        unfolding env_eq using declM lenM distM bodyM ctrM decrM by simp
    next
      case None
      \<comment> \<open>I-side entry: transfer I's own body typing across the substitution
          and the env extension, at the body-env level.\<close>
      have inI: "fmlookup (CM_Functions I) name = Some f"
        using raw None unfolding fnL by (auto simp: fmlookup_dom_iff split: if_splits)
      obtain info0 where
        a_decl: "fmlookup (TE_Functions (CM_TyEnv I)) name = Some info0" and
        len0: "length (CF_Args f) = length (FI_TmArgs info0)" and
        dist0: "distinct (CF_Args f)" and
        body0_ok: "case CF_Body f of
                     None \<Rightarrow> True
                   | Some body \<Rightarrow>
                       core_statement_list_type
                         (module_body_env_for (CM_TyEnv I) (CF_Args f) info0)
                         (FI_Ghost info0) body \<noteq> None" and
        ctr0: "fun_contracts_well_typed (CM_TyEnv I) info0" and
        decr0: "has_valid_decreases_type
                  (module_body_env_for (CM_TyEnv I) (CF_Args f) info0) (CF_Decreases f)"
        using fwtI inI unfolding module_functions_well_typed_def by blast
      have m_raw: "fmlookup (TE_Functions (CM_TyEnv L)) name = Some info0"
        using link_modules_decl_submaps(2)[OF linkI link subI a_decl] .
      \<comment> \<open>The function's type parameters avoid every abstract type of the mid
          env (the link's capture check).\<close>
      have freshMid: "fset_of_list (FI_TyArgs info0) |\<inter>| TE_AbstractTypes ?mid = {||}"
        using link_side_binders_fresh(1)[OF linkI link subI a_decl]
        by (simp add: funion_list_def funion_fempty_right)
      let ?infoM = "apply_subst_to_funinfo ?\<sigma> info0"
      \<comment> \<open>The declared FunInfo in the state env, via the I side of the union.\<close>
      have notinM: "name |\<notin>| fmdom (TE_Functions (CM_TyEnv M))"
        using fn_decl_disj a_decl by (meson disjoint_iff_fnot_equal fmdomI)
      have m_decl: "fmlookup (TE_Functions env) name = Some ?infoM"
        unfolding env_def module_context_env_def
        using a_decl notinM by simp
      have lenM: "length (CF_Args f) = length (FI_TmArgs ?infoM)"
        using len0 by (simp add: apply_subst_to_funinfo_def)
      have ghost_pres: "FI_Ghost ?infoM = FI_Ghost info0"
        by (simp add: apply_subst_to_funinfo_def)
      \<comment> \<open>The body chain (if there is a body).\<close>
      have body_case: "case CF_Body f' of
                         None \<Rightarrow> True
                       | Some body' \<Rightarrow>
                           core_statement_list_type
                             (module_body_env_for env (CF_Args f) ?infoM)
                             (FI_Ghost ?infoM) body' \<noteq> None"
      proof (cases "CF_Body f")
        case None
        then have "CF_Body f' = None" by (simp add: f'_eq)
        then show ?thesis by simp
      next
        case (Some body0)
        let ?beI = "module_body_env_for (CM_TyEnv I) (CF_Args f) info0"
        let ?e1 = "?beI \<lparr> TE_TypeVars := TE_TypeVars ?beI |\<union>| TE_TypeVars (CM_TyEnv M),
                          TE_RuntimeTypeVars :=
                            TE_RuntimeTypeVars ?beI
                            |\<union>| TE_RuntimeTypeVars (CM_TyEnv M) \<rparr>"
        let ?sb = "module_body_env_for ?mid (CF_Args f) info0"
        let ?tb = "module_body_env_for (CM_TyEnv (normalize_module L))
                                       (CF_Args f) ?infoM"
        have "core_statement_list_type ?beI (FI_Ghost info0) body0 \<noteq> None"
          using body0_ok Some by simp
        then obtain envOut where
            t0: "core_statement_list_type ?beI (FI_Ghost info0) body0 = Some envOut"
          by blast
        \<comment> \<open>Widen the tyvar fields by the M side's.\<close>
        have t1: "core_statement_list_type ?e1 (FI_Ghost info0) body0
                    = Some (envOut
                        \<lparr> TE_TypeVars := TE_TypeVars envOut |\<union>| TE_TypeVars (CM_TyEnv M),
                          TE_RuntimeTypeVars :=
                            TE_RuntimeTypeVars envOut
                            |\<union>| TE_RuntimeTypeVars (CM_TyEnv M) \<rparr>)"
          using core_statement_list_type_irrelevant_tyvar[OF t0,
                  where extraTV = "TE_TypeVars (CM_TyEnv M)"
                    and extraRT = "TE_RuntimeTypeVars (CM_TyEnv M)"] .
        \<comment> \<open>Extend along the declaration axis into the mid env's body env.\<close>
        have body_ext: "tyenv_extends ?e1 ?sb"
          using link_mid_body_env_extends[OF linkI linkM1 link setMS wfIn
                                             absI rtvI absM rtvM,
                                           where names = "CF_Args f" and info = info0]
          unfolding normI .
        have cons1: "tyenv_ctors_consistent ?e1"
          using wfI unfolding tyenv_well_formed_def tyenv_ctors_consistent_def
          by (simp add: module_body_env_for_def)
        obtain envOut2 where
            t2: "core_statement_list_type ?sb (FI_Ghost info0) body0 = Some envOut2"
          using core_statement_list_type_tyenv_extends[OF t1 body_ext cons1] by blast
        \<comment> \<open>Substitute with the link's substitution, then collapse the env.\<close>
        have mid_lk: "fmlookup (TE_Functions ?mid) name = Some info0"
          unfolding link_mid_env_simps normI
          using a_decl fmdomI[OF a_decl] by (simp add: fmadd_drop_lookup)
        have bd_sb: "tyenv_binders_distinct ?sb"
          using mid_bd by simp
        have ok_sb: "module_env_subst_ok ?\<sigma> ?tb ?sb"
          using link_mid_body_env_subst_ok[OF link m_raw refl
                  elab_link_mid_env_subst_ok[OF I_wt I_norm inv link] absL refl absI absM
                  freshMid,
                  where names = "CF_Args f"]
          by (simp add: subst_eq)
        have rt_sb: "module_env_subst_runtime_ok ?\<sigma> ?tb ?sb"
          using link_mid_body_env_runtime_ok[OF linkI linkM1 link setMS m_raw
                                                refl refl absL rtvL,
                                             where names = "CF_Args f"]
          by (simp add: subst_eq)
        have cp_sb: "\<forall>ty' \<in> fmran' ?\<sigma>. is_complete_type ty'"
          using inv unfolding elab_decls_invariant_def typesubst_complete_def by blast
        have t3: "core_statement_list_type (apply_subst_to_module_env ?\<sigma> ?tb ?sb)
                    (FI_Ghost info0)
                    (apply_subst_to_statement_list ?\<sigma> body0)
                    = Some (apply_subst_to_module_env ?\<sigma> ?tb envOut2)"
          using core_statement_list_type_subst_module_env[OF cp_sb t2 bd_sb ok_sb] rt_sb
          by blast
        have info_rel: "info0 = apply_subst_to_funinfo (CM_TypeSubst I) info0"
          by (simp add: I_norm)
        have collapse: "apply_subst_to_module_env ?\<sigma> ?tb ?sb = ?tb"
          using link_mid_body_env_collapse[OF linkI linkM1 link setMS info_rel,
                                           where names = "CF_Args f"]
          by (simp add: subst_eq)
        have t4: "core_statement_list_type ?tb (FI_Ghost info0)
                    (apply_subst_to_statement_list ?\<sigma> body0)
                    = Some (apply_subst_to_module_env ?\<sigma> ?tb envOut2)"
          using t3 unfolding collapse .
        have cf': "CF_Body f' = Some (apply_subst_to_statement_list ?\<sigma> body0)"
          by (simp add: f'_eq Some)
        show ?thesis
          unfolding cf' using t4 env_eq by auto
      qed
      \<comment> \<open>The decreases-term (if there is one) goes the same way as the body.\<close>
      have decr_case: "has_valid_decreases_type
                         (module_body_env_for env (CF_Args f) ?infoM) (CF_Decreases f')"
      proof -
        let ?beI = "module_body_env_for (CM_TyEnv I) (CF_Args f) info0"
        let ?e1 = "?beI \<lparr> TE_TypeVars := TE_TypeVars ?beI |\<union>| TE_TypeVars (CM_TyEnv M),
                          TE_RuntimeTypeVars :=
                            TE_RuntimeTypeVars ?beI
                            |\<union>| TE_RuntimeTypeVars (CM_TyEnv M) \<rparr>"
        let ?sb = "module_body_env_for ?mid (CF_Args f) info0"
        let ?tb = "module_body_env_for (CM_TyEnv (normalize_module L))
                                       (CF_Args f) ?infoM"
        have d1: "has_valid_decreases_type ?e1 (CF_Decreases f)"
          using has_valid_decreases_type_irrelevant_tyvar[OF decr0] .
        have body_ext: "tyenv_extends ?e1 ?sb"
          using link_mid_body_env_extends[OF linkI linkM1 link setMS wfIn
                                             absI rtvI absM rtvM,
                                           where names = "CF_Args f" and info = info0]
          unfolding normI .
        have cons1: "tyenv_ctors_consistent ?e1"
          using wfI unfolding tyenv_well_formed_def tyenv_ctors_consistent_def
          by (simp add: module_body_env_for_def)
        have d2: "has_valid_decreases_type ?sb (CF_Decreases f)"
          using has_valid_decreases_type_tyenv_extends[OF body_ext cons1 d1] .
        have bd_sb: "tyenv_binders_distinct ?sb"
          using mid_bd by simp
        have ok_sb: "module_env_subst_ok ?\<sigma> ?tb ?sb"
          using link_mid_body_env_subst_ok[OF link m_raw refl
                  elab_link_mid_env_subst_ok[OF I_wt I_norm inv link] absL refl absI absM
                  freshMid,
                  where names = "CF_Args f"]
          by (simp add: subst_eq)
        have cp_sb: "\<forall>ty' \<in> fmran' ?\<sigma>. is_complete_type ty'"
          using inv unfolding elab_decls_invariant_def typesubst_complete_def by blast
        have d3: "has_valid_decreases_type (apply_subst_to_module_env ?\<sigma> ?tb ?sb)
                    (map_option (apply_subst_to_term ?\<sigma>) (CF_Decreases f))"
          using has_valid_decreases_type_subst_module_env[OF d2 bd_sb ok_sb cp_sb] .
        have info_rel: "info0 = apply_subst_to_funinfo (CM_TypeSubst I) info0"
          by (simp add: I_norm)
        have collapse: "apply_subst_to_module_env ?\<sigma> ?tb ?sb = ?tb"
          using link_mid_body_env_collapse[OF linkI linkM1 link setMS info_rel,
                                           where names = "CF_Args f"]
          by (simp add: subst_eq)
        have cd': "CF_Decreases f' = map_option (apply_subst_to_term ?\<sigma>) (CF_Decreases f)"
          by (simp add: f'_eq)
        show ?thesis
          unfolding cd' using d3[unfolded collapse, unfolded env_eq] .
      qed
      \<comment> \<open>The contract chain: widen and extend I's contract envs into the mid
          env's, then substitute and collapse, as for the body.\<close>
      have ctr_mid: "fun_contracts_well_typed ?mid info0"
      proof (rule fun_contracts_well_typed_mono[OF ctr0])
        fix names info' tm
        assume t0: "core_term_type (module_body_env_for (CM_TyEnv I) names info') Ghost tm
                      = Some CoreTy_Bool"
        let ?be = "module_body_env_for (CM_TyEnv I) names info'"
        let ?e1' = "?be \<lparr> TE_TypeVars := TE_TypeVars ?be |\<union>| TE_TypeVars (CM_TyEnv M),
                          TE_RuntimeTypeVars :=
                            TE_RuntimeTypeVars ?be |\<union>| TE_RuntimeTypeVars (CM_TyEnv M) \<rparr>"
        have t1: "core_term_type ?e1' Ghost tm = Some CoreTy_Bool"
          using core_term_type_irrelevant_tyvar[OF t0,
                  where extraTV = "TE_TypeVars (CM_TyEnv M)"
                    and extraRT = "TE_RuntimeTypeVars (CM_TyEnv M)"] .
        have ext1: "tyenv_extends ?e1' (module_body_env_for ?mid names info')"
          using link_mid_body_env_extends[OF linkI linkM1 link setMS wfIn
                                             absI rtvI absM rtvM,
                                           where names = names and info = info']
          unfolding normI .
        have cons1': "tyenv_ctors_consistent ?e1'"
          using wfI unfolding tyenv_well_formed_def tyenv_ctors_consistent_def
          by (simp add: module_body_env_for_def)
        show "core_term_type (module_body_env_for ?mid names info') Ghost tm
                = Some CoreTy_Bool"
          using core_term_type_tyenv_extends[OF ext1 cons1' t1] .
      qed
      have cp_L: "\<forall>ty' \<in> fmran' (CM_TypeSubst L). is_complete_type ty'"
        unfolding subst_eq
        using inv unfolding elab_decls_invariant_def typesubst_complete_def by blast
      have ctr_L: "fun_contracts_well_typed (CM_TyEnv (normalize_module L))
                     (apply_subst_to_funinfo (CM_TypeSubst L) info0)"
      proof (rule fun_contracts_well_typed_subst[OF ctr_mid])
        fix names info'' tm
        assume which: "info'' = info0 \<or> info'' = post_funinfo info0"
           and lenN: "length names = length (FI_TmArgs info'')"
           and typed: "core_term_type (module_body_env_for ?mid names info'') Ghost tm
                         = Some CoreTy_Bool"
        let ?sbN = "module_body_env_for ?mid names info''"
        let ?tbN = "module_body_env_for (CM_TyEnv (normalize_module L)) names
                      (apply_subst_to_funinfo (CM_TypeSubst L) info'')"
        have bd_n: "tyenv_binders_distinct ?sbN"
          using mid_bd by simp
        have tyargs1: "FI_TyArgs info'' = FI_TyArgs info0"
          using which by auto
        have freshMid'': "fset_of_list (FI_TyArgs info'') |\<inter>| TE_AbstractTypes ?mid = {||}"
          unfolding tyargs1 by (rule freshMid)
        have ok_n: "module_env_subst_ok (CM_TypeSubst L) ?tbN ?sbN"
          using link_mid_body_env_subst_ok[OF link m_raw refl
                  elab_link_mid_env_subst_ok[OF I_wt I_norm inv link] absL tyargs1 absI absM
                  freshMid'',
                  where names = names] .
        have info_rel'': "info'' = apply_subst_to_funinfo (CM_TypeSubst I) info''"
          by (simp add: I_norm)
        have coll: "apply_subst_to_module_env (CM_TypeSubst L) ?tbN ?sbN = ?tbN"
          using link_mid_body_env_collapse[OF linkI linkM1 link setMS info_rel'',
                                           where names = names] .
        show "core_term_type ?tbN Ghost (apply_subst_to_term (CM_TypeSubst L) tm)
                = Some CoreTy_Bool"
          using core_term_type_ghost_bool_subst_module_env[OF typed bd_n ok_n cp_L]
          unfolding coll .
      qed
      have ctrM: "fun_contracts_well_typed env ?infoM"
        using ctr_L unfolding env_eq subst_eq .
      have args_eq: "CF_Args f' = CF_Args f"
        by (simp add: f'_eq)
      show ?thesis
        unfolding env_eq args_eq
        using m_decl lenM dist0 body_case ctrM decr_case by simp
    qed
  qed
qed

(* From the final invariant instance, a successful link of I and M is
   well-typed: the structural invariant comes from link_modules_invariant,
   the substitution well-kindedness and env well-formedness transfer through
   the state env equation, and the two definition-typechecking clauses are the
   transfer lemmas above. *)
lemma elab_decls_invariant_link:
  assumes I_wt: "core_module_well_typed I"
      and I_norm: "CM_TypeSubst I = fmempty"
      and inv: "elab_decls_invariant (CM_TyEnv I) ownAbstract ctxGlobals env elabEnv M"
      and link: "link_modules [I, M] = Inr L"
  shows "core_module_well_typed L"
proof -
  \<comment> \<open>Unpack the conjuncts used here.\<close>
  have env_def: "env = module_context_env (CM_TyEnv I) M"
    and invM: "core_module_invariant M"
    and wf_env: "tyenv_well_formed env"
    and wk_env: "typesubst_well_kinded env (CM_TypeSubst M)"
    and cp_env: "typesubst_complete (CM_TypeSubst M)"
    using inv unfolding elab_decls_invariant_def by blast+
  have idemM: "idempotent_subst (CM_TypeSubst M)"
    using invM unfolding core_module_invariant_def by blast
  have I_nwt: "normalized_module_well_typed I"
    using core_module_well_typed_on_normalized[OF I_norm] I_wt by blast
  have scope_I: "tyenv_module_scope (CM_TyEnv I)"
    using I_nwt unfolding normalized_module_well_typed_def by blast

  \<comment> \<open>The two pivot equations.\<close>
  have subst_eq: "CM_TypeSubst L = CM_TypeSubst M"
    using link_pair_subst[OF link I_norm idemM] .
  have env_eq: "CM_TyEnv (normalize_module L) = env"
    unfolding env_def
    by (rule module_context_env_link_pair[OF link I_norm idemM scope_I])

  \<comment> \<open>The structural invariant of L.\<close>
  have invI: "core_module_invariant I"
    using core_module_well_typed_invariant[OF I_wt] .
  have A: "core_module_invariant L"
    by (rule link_modules_invariant[OF link]) (simp add: invI invM)

  \<comment> \<open>Substitution ranges well-kinded in CM_TyEnv L: the invariant states this
      over env, and env is the substitution image of CM_TyEnv L, which touches
      neither TE_TypeVars nor TE_Datatypes.\<close>
  have B: "typesubst_well_kinded (CM_TyEnv L) (CM_TypeSubst L)"
  proof -
    have tv: "TE_TypeVars (CM_TyEnv L) = TE_TypeVars env"
      unfolding env_eq[symmetric] by simp
    have dt: "TE_Datatypes (CM_TyEnv L) = TE_Datatypes env"
      unfolding env_eq[symmetric] by simp
    show ?thesis
      unfolding typesubst_well_kinded_def subst_eq
    proof (intro allI impI)
      fix n ty assume "fmlookup (CM_TypeSubst M) n = Some ty"
      then have "is_well_kinded env ty"
        using wk_env unfolding typesubst_well_kinded_def by blast
      then show "is_well_kinded (CM_TyEnv L) ty"
        using is_well_kinded_cong_env[OF tv dt] by blast
    qed
  qed

  \<comment> \<open>The normalized module.\<close>
  have C1: "tyenv_well_formed (CM_TyEnv (normalize_module L))"
    unfolding env_eq by (rule wf_env)
  have scope_L: "tyenv_module_scope (CM_TyEnv L)"
    using A unfolding core_module_invariant_def by blast
  have C2: "tyenv_module_scope (CM_TyEnv (normalize_module L))"
    using subst_preserves_tyenv_module_scope[OF scope_L] by simp
  have C3: "module_globals_well_typed (CM_TyEnv (normalize_module L))
                                      (CM_GlobalVars (normalize_module L))"
    using elab_link_globals[OF I_wt I_norm inv link] .
  have C4: "module_functions_well_typed (CM_TyEnv (normalize_module L))
                                        (CM_Functions (normalize_module L))"
    using elab_link_functions[OF I_wt I_norm inv link] .
  have C: "normalized_module_well_typed (normalize_module L)"
    unfolding normalized_module_well_typed_def
    using C1 C2 C3 C4 by blast

  \<comment> \<open>Substitution ranges complete: env-free, so it transfers directly.\<close>
  have B': "typesubst_complete (CM_TypeSubst L)"
    unfolding subst_eq by (rule cp_env)

  show ?thesis
    unfolding core_module_well_typed_def
    using A B B' C by blast
qed


(* ========================================================================== *)
(* The main theorem                                                           *)
(* ========================================================================== *)

theorem elab_link_well_typed:
  assumes I_wt: "core_module_well_typed I"
      and I_norm: "CM_TypeSubst I = fmempty"
      and ee_wf: "elabenv_well_formed (CM_TyEnv I) elabEnv0"
      and own: "ownAbstract |\<subseteq>| TE_TypeVars (CM_TyEnv I)"
      and ctx_fresh: "\<forall>n. n |\<in>| TE_TypeVars (CM_TyEnv I) \<longrightarrow> tyvar_fresh_ok n 0"
      and fun_fresh: "\<forall>name info. fmlookup (TE_Functions (CM_TyEnv I)) name = Some info \<longrightarrow>
                        list_all (\<lambda>n. tyvar_fresh_ok n 0) (FI_TyArgs info)"
      and ctx_gv: "module_globals_well_typed (CM_TyEnv I) ctxGlobals"
      and elab: "elab_declarations (CM_TyEnv I) elabEnv0 ownAbstract ctxGlobals decls = Inr (M, elabEnv')"
      and link: "link_modules [I, M] = Inr L"
  shows "core_module_well_typed L"
proof -
  have I_nwt: "normalized_module_well_typed I"
    using I_wt I_norm core_module_well_typed_on_normalized by blast
  have ctx: "elab_context_ok (CM_TyEnv I) ownAbstract"
    using I_nwt own ctx_fresh fun_fresh
    unfolding elab_context_ok_def normalized_module_well_typed_def by blast
  have init: "elab_decls_invariant (CM_TyEnv I) ownAbstract ctxGlobals (CM_TyEnv I) elabEnv0
                empty_core_module"
    using elab_decls_invariant_init[OF ctx ee_wf ctx_gv] .
  have decl_fresh: "list_all decl_tyvars_fresh_ok decls"
    using elab_declarations_decls_fresh[OF elab] .
  from elab obtain envF where
    run: "elab_declaration_list (CM_TyEnv I) elabEnv0 ownAbstract ctxGlobals empty_core_module decls
            = Inr (envF, elabEnv', M)"
    unfolding elab_declarations_def Let_def
    by (auto split: sum.splits prod.splits if_splits)
  have invF: "elab_decls_invariant (CM_TyEnv I) ownAbstract ctxGlobals envF elabEnv' M"
    using elab_declaration_list_invariant[OF run init decl_fresh] .
  show ?thesis
    using elab_decls_invariant_link[OF I_wt I_norm invF link] .
qed

end
