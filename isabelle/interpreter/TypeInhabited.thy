theory TypeInhabited
  imports TypeSoundnessHelpers3
begin

(* Every type has a value: in a well-formed environment with no abstract
   types, a ground, well-kinded type has a well-typed value
   (ground_type_inhabited, at the end).

   The value that is built is the one default_value computes, but the proof
   does not go through the interpreter, so no state is needed. It has the
   shape of the proof that default_value halts (DefaultValueOutcome.thy): an
   outer induction on the datatype name along first_ctor_deps, and an inner
   induction on the type.

   Without the hypothesis on abstract types the statement is false: with an
   abstract type T and "datatype D = C(T)", the ground type D has no value,
   because no value has the type T. *)


(* ========================================================================== *)
(* Inhabited types *)
(* ========================================================================== *)

definition type_inhabited :: "CoreTyEnv \<Rightarrow> CoreType \<Rightarrow> bool" where
  "type_inhabited env ty = (\<exists>v. value_has_type env v ty)"

lemma type_inhabitedI: "value_has_type env v ty \<Longrightarrow> type_inhabited env ty"
  unfolding type_inhabited_def by blast

(* An array type is inhabited when its element type is: by the array of the
   fixed sizes with the same element everywhere, or by the empty array. *)
lemma array_type_inhabited:
  assumes ev: "value_has_type env ev elemTy"
    and elem_wk: "is_well_kinded env elemTy"
    and elem_ground: "type_tyvars elemTy = {}"
    and dims_wk: "array_dims_well_kinded dims"
  shows "type_inhabited env (CoreTy_Array elemTy dims)"
proof (cases "list_all (\<lambda>d. dim_category d = DimCat_Fixed) dims")
  case True
  let ?sizes = "fixed_dim_sizes dims"
  let ?fm = "fmap_of_list (map (\<lambda>i. (i, ev)) (all_indices ?sizes))"
  have fms: "fmap_matches_sizes ?sizes ?fm"
    unfolding fmap_matches_sizes_def
    using fixed_dim_sizes_valid[OF dims_wk True] default_array_fmap_dom by simp
  have smd: "sizes_match_dims ?sizes dims"
    using fixed_dim_sizes_match_dims[OF True] .
  have typed: "\<forall>idx val. fmlookup ?fm idx = Some val \<longrightarrow> value_has_type env val elemTy"
    by (rule default_array_fmap_typed[OF ev])
  have "value_has_type env (CV_Array (allocatable_dims dims) ?sizes ?fm)
          (CoreTy_Array elemTy dims)"
    using elem_wk elem_ground typed dims_wk fms smd by simp
  then show ?thesis by (rule type_inhabitedI)
next
  case False
  from dims_wk have dims_nonempty: "dims \<noteq> []"
    unfolding array_dims_well_kinded_def by simp
  let ?sizes = "replicate (length dims) (0::int)"
  have fms: "fmap_matches_sizes ?sizes (fmempty :: (int list, CoreValue) fmap)"
    using fmap_matches_sizes_empty_replicate[OF dims_nonempty] .
  have smd: "sizes_match_dims ?sizes dims"
    using sizes_match_dims_replicate_zero[OF dims_wk False] .
  have "value_has_type env (CV_Array (allocatable_dims dims) ?sizes fmempty)
          (CoreTy_Array elemTy dims)"
    using elem_wk elem_ground dims_wk fms smd by simp
  then show ?thesis by (rule type_inhabitedI)
qed


(* ========================================================================== *)
(* The two inductions *)
(* ========================================================================== *)

(* The inner induction, on the type: if the datatypes of the set D are
   inhabited at all inhabited arguments, so is every ground, well-kinded type
   whose datatypes are in D. The statement is about a type under a
   substitution, because the payload of a constructor is typed with the type
   arguments substituted. *)
lemma type_inhabited_subst:
  assumes dts: "\<And>d args. d \<in> D \<Longrightarrow> is_well_kinded env (CoreTy_Datatype d args)
                  \<Longrightarrow> \<forall>a \<in> set args. type_tyvars a = {}
                  \<Longrightarrow> \<forall>a \<in> set args. type_inhabited env a
                  \<Longrightarrow> type_inhabited env (CoreTy_Datatype d args)"
    and good: "\<forall>a t. fmlookup \<sigma> a = Some t \<longrightarrow> type_inhabited env t"
  shows "set (type_datatype_list ty) \<subseteq> D
         \<Longrightarrow> is_well_kinded env (apply_subst \<sigma> ty)
         \<Longrightarrow> type_tyvars (apply_subst \<sigma> ty) = {}
         \<Longrightarrow> type_inhabited env (apply_subst \<sigma> ty)"
proof (induction ty)
  case (CoreTy_Datatype d args)
  let ?args = "map (apply_subst \<sigma>) args"
  from CoreTy_Datatype.prems(2) have wk: "is_well_kinded env (CoreTy_Datatype d ?args)"
    by simp
  then have wks: "\<forall>a \<in> set ?args. is_well_kinded env a"
    by (auto simp: list_all_iff split: option.splits)
  from CoreTy_Datatype.prems(3) have gr: "\<forall>a \<in> set ?args. type_tyvars a = {}"
    by auto
  have inh: "\<forall>a \<in> set ?args. type_inhabited env a"
  proof
    fix a assume "a \<in> set ?args"
    then obtain b where b: "b \<in> set args" and a: "a = apply_subst \<sigma> b" by auto
    have 1: "set (type_datatype_list b) \<subseteq> D" using CoreTy_Datatype.prems(1) b by auto
    have 2: "is_well_kinded env (apply_subst \<sigma> b)" using wks b by simp
    have 3: "type_tyvars (apply_subst \<sigma> b) = {}" using gr b by simp
    show "type_inhabited env a" unfolding a by (rule CoreTy_Datatype.IH[OF b 1 2 3])
  qed
  have "d \<in> D" using CoreTy_Datatype.prems(1) by simp
  from dts[OF this wk gr inh] show ?case by simp
next
  case (CoreTy_Record flds)
  let ?flds = "map (\<lambda>(name, ty). (name, apply_subst \<sigma> ty)) flds"
  from CoreTy_Record.prems(2) have dist: "distinct (map fst ?flds)"
    and wks: "list_all (is_well_kinded env) (map snd ?flds)"
    by simp_all
  have each: "type_inhabited env (apply_subst \<sigma> (snd fld))" if fld: "fld \<in> set flds" for fld
  proof -
    have 1: "set (type_datatype_list (snd fld)) \<subseteq> D"
      using CoreTy_Record.prems(1) fld by auto
    have 2: "is_well_kinded env (apply_subst \<sigma> (snd fld))"
      using wks fld by (force simp: list_all_iff case_prod_beta)
    have 3: "type_tyvars (apply_subst \<sigma> (snd fld)) = {}"
      using CoreTy_Record.prems(3) fld by (force simp: case_prod_beta)
    show ?thesis by (rule CoreTy_Record.IH[OF fld snds.intros 1 2 3])
  qed
  have "\<forall>fld. \<exists>v. fld \<in> set flds \<longrightarrow> value_has_type env v (apply_subst \<sigma> (snd fld))"
    using each unfolding type_inhabited_def by blast
  from choice[OF this] obtain f where
    f: "\<forall>fld. fld \<in> set flds \<longrightarrow> value_has_type env (f fld) (apply_subst \<sigma> (snd fld))" ..
  let ?vals = "map (\<lambda>fld. (fst fld, f fld)) flds"
  have "list_all2 (\<lambda>(n1, v) (n2, t). n1 = n2 \<and> value_has_type env v t) ?vals ?flds"
  proof -
    have "value_has_type env (f (flds ! i)) (apply_subst \<sigma> (snd (flds ! i)))"
      if "i < length flds" for i
      using f nth_mem[OF that] by blast
    then show ?thesis by (simp add: list_all2_conv_all_nth case_prod_beta)
  qed
  then have "value_has_type env (CV_Record ?vals) (CoreTy_Record ?flds)"
    using dist by simp
  from type_inhabitedI[OF this] show ?case by simp
next
  case (CoreTy_Array elemTy dims)
  let ?el = "apply_subst \<sigma> elemTy"
  from CoreTy_Array.prems(2) have wk: "is_well_kinded env ?el"
    and dims: "array_dims_well_kinded dims" by simp_all
  from CoreTy_Array.prems(3) have gr: "type_tyvars ?el = {}" by simp
  have sub: "set (type_datatype_list elemTy) \<subseteq> D" using CoreTy_Array.prems(1) by simp
  from CoreTy_Array.IH[OF sub wk gr] obtain ev where ev: "value_has_type env ev ?el"
    unfolding type_inhabited_def by blast
  from array_type_inhabited[OF ev wk gr dims] show ?case by simp
next
  case (CoreTy_Var a)
  show ?case
  proof (cases "fmlookup \<sigma> a")
    case None
    with CoreTy_Var.prems(3) show ?thesis by simp
  next
    case (Some t)
    with good show ?thesis by simp
  qed
next
  case CoreTy_Bool
  have "value_has_type env (CV_Bool False) CoreTy_Bool" by simp
  from type_inhabitedI[OF this] show ?case by simp
next
  case (CoreTy_FiniteInt sign bits)
  have "int_fits sign bits 0" by (cases sign; cases bits; simp)
  then have "value_has_type env (CV_FiniteInt sign bits 0) (CoreTy_FiniteInt sign bits)"
    by simp
  from type_inhabitedI[OF this] show ?case by simp
next
  case CoreTy_MathInt
  have "value_has_type env (CV_Int 0) CoreTy_MathInt" by simp
  from type_inhabitedI[OF this] show ?case by simp
next
  case CoreTy_MathReal
  have "value_has_type env (CV_Real 0) CoreTy_MathReal" by simp
  from type_inhabitedI[OF this] show ?case by simp
next
  case (CoreTy_Extern n l)
  have "value_has_type env (CV_Extern n l 0) (CoreTy_Extern n l)" by simp
  from type_inhabitedI[OF this] show ?case by simp
qed

(* The outer induction, on the datatype name in first_ctor_deps: a datatype
   is inhabited at all ground, inhabited arguments, by its first constructor. *)
lemma datatype_inhabited:
  assumes wf: "tyenv_well_formed env"
    and abs_empty: "TE_AbstractTypes env = {||}"
    and wfr: "wf (first_ctor_deps (TE_DataCtors env) (TE_DataCtorsByType env))"
  shows "is_well_kinded env (CoreTy_Datatype d args)
         \<Longrightarrow> \<forall>a \<in> set args. type_tyvars a = {}
         \<Longrightarrow> \<forall>a \<in> set args. type_inhabited env a
         \<Longrightarrow> type_inhabited env (CoreTy_Datatype d args)"
  using wfr
proof (induction d arbitrary: args rule: wf_induct_rule)
  case (less d)
  note wk = less.prems(1) and args_ground = less.prems(2) and args_inh = less.prems(3)
  from wk obtain n where
      dt_lookup: "fmlookup (TE_Datatypes env) d = Some n" and
      len_args: "length args = n" and
      args_wk: "list_all (is_well_kinded env) args"
    by (auto split: option.splits)

  \<comment> \<open>The first constructor of d, and its payload type.\<close>
  from wf have dt_ne: "tyenv_datatypes_nonempty env"
    unfolding tyenv_well_formed_def by simp
  from tyenv_datatypes_nonempty_first_ctor[OF dt_ne fmdomI[OF dt_lookup]]
  obtain c cs where byT: "fmlookup (TE_DataCtorsByType env) d = Some (c # cs)"
    by blast
  from tyenv_first_ctor_consistent[OF wf byT] obtain tyvars payload where
    lk: "fmlookup (TE_DataCtors env) c = Some (d, tyvars, payload)"
    by blast
  from wf have ctors_cons: "tyenv_ctors_consistent env"
    unfolding tyenv_well_formed_def by simp
  from ctors_cons lk dt_lookup have len_tyvars: "length tyvars = length args"
    using len_args unfolding tyenv_ctors_consistent_def by force
  from wf have pwk: "tyenv_payloads_well_kinded env"
    unfolding tyenv_well_formed_def by simp
  from pwk lk
  have payload_wk: "is_well_kinded (env \<lparr> TE_TypeVars := fset_of_list tyvars \<rparr>) payload"
    unfolding tyenv_payloads_well_kinded_def by (simp add: abs_empty)

  \<comment> \<open>The substituted payload type is well-kinded and ground.\<close>
  let ?subst = "fmap_of_list (zip tyvars args)"
  let ?substPayload = "apply_subst ?subst payload"
  have in_args: "t \<in> set args" if "fmlookup ?subst a = Some t" for a t
  proof -
    from that have "(a, t) \<in> set (zip tyvars args)" by (meson fmap_of_list_SomeD)
    then show ?thesis by (rule set_zip_rightD)
  qed
  have substPayload_wk: "is_well_kinded env ?substPayload"
    using abs_empty apply_subst_specializes_well_kinded args_wk len_tyvars payload_wk
    by auto
  have payload_tyvars: "type_tyvars payload \<subseteq> fset (fset_of_list tyvars)"
    using is_well_kinded_type_tyvars_subset[OF payload_wk] by simp
  have subst_dom: "fmdom ?subst = fset_of_list tyvars"
    using len_tyvars by simp
  have subst_range_ground: "subst_range_tyvars ?subst = {}"
  proof -
    have "type_tyvars ty' = {}" if "ty' \<in> fmran' ?subst" for ty'
    proof -
      from that obtain a where "fmlookup ?subst a = Some ty'" by (auto simp: fmran'_alt_def)
      from in_args[OF this] args_ground show ?thesis by simp
    qed
    then show ?thesis unfolding subst_range_tyvars_def by simp
  qed
  have substPayload_ground: "type_tyvars ?substPayload = {}"
  proof -
    have "type_tyvars ?substPayload
            \<subseteq> (type_tyvars payload - fset (fmdom ?subst)) \<union> subst_range_tyvars ?subst"
      by (rule apply_subst_tyvars_result)
    also have "\<dots> \<subseteq> {}"
      using payload_tyvars subst_dom subst_range_ground by auto
    finally show ?thesis by simp
  qed

  \<comment> \<open>The inner induction gives a value of it.\<close>
  let ?D = "{d'. (d', d) \<in> first_ctor_deps (TE_DataCtors env) (TE_DataCtorsByType env)}"
  have good: "\<forall>a t. fmlookup ?subst a = Some t \<longrightarrow> type_inhabited env t"
    using in_args args_inh by blast
  have sub: "set (type_datatype_list payload) \<subseteq> ?D"
    using first_ctor_depsI[OF byT lk] by blast
  have "type_inhabited env ?substPayload"
  proof (rule type_inhabited_subst[OF _ good sub substPayload_wk substPayload_ground])
    fix d' args'
    assume "d' \<in> ?D" and "is_well_kinded env (CoreTy_Datatype d' args')"
      and "\<forall>a \<in> set args'. type_tyvars a = {}"
      and "\<forall>a \<in> set args'. type_inhabited env a"
    then show "type_inhabited env (CoreTy_Datatype d' args')" using less.IH by blast
  qed
  then obtain v where v: "value_has_type env v ?substPayload"
    unfolding type_inhabited_def by blast
  have "list_all (\<lambda>a. type_tyvars a = {}) args"
    using args_ground by (simp add: list_all_iff)
  then have "value_has_type env (CV_Variant c v) (CoreTy_Datatype d args)"
    using lk len_tyvars args_wk v by simp
  then show ?case by (rule type_inhabitedI)
qed


(* ========================================================================== *)
(* The theorem *)
(* ========================================================================== *)

(* In a well-formed environment with no abstract types, every ground,
   well-kinded type has a value. *)
theorem ground_type_inhabited:
  assumes wf: "tyenv_well_formed env"
    and abs_empty: "TE_AbstractTypes env = {||}"
    and wk: "is_well_kinded env ty"
    and ground: "type_tyvars ty = {}"
  shows "\<exists>v. value_has_type env v ty"
proof -
  have wfr: "wf (first_ctor_deps (TE_DataCtors env) (TE_DataCtorsByType env))"
    using tyenv_well_formed_first_ctor_acyclic[OF wf]
    by (simp add: tyenv_first_ctor_acyclic_def first_ctor_acyclic_wf)
  have good: "\<forall>a t. fmlookup (fmempty :: TypeSubst) a = Some t \<longrightarrow> type_inhabited env t"
    by simp
  have "type_inhabited env (apply_subst fmempty ty)"
  proof (rule type_inhabited_subst[where D = UNIV, OF _ good])
    fix d args
    assume "is_well_kinded env (CoreTy_Datatype d args)"
      and "\<forall>a \<in> set args. type_tyvars a = {}"
      and "\<forall>a \<in> set args. type_inhabited env a"
    then show "type_inhabited env (CoreTy_Datatype d args)"
      by (rule datatype_inhabited[OF wf abs_empty wfr])
  qed (use wk ground in simp_all)
  then show ?thesis by (simp add: type_inhabited_def)
qed

end
