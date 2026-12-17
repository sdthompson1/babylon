theory FirstCtorAcyclic
  imports CoreTyEnv TypeSubst
begin

(* The property that datatypes are acyclic through their first constructor.
   E.g. 
     datatype IntList = Nil | Cons(int, IntList)     qualifies,
     datatype IntList = Cons(int, IntList) | Nil     does not.

   This is needed for default_value to terminate (because the default value is
   built from the first constructor). See also interpreter/DefaultValueOutcome.thy.

   The condition is stated about the two constructor tables only, so that a
   type environment and an interpreter state can both use it. *)


(* ========================================================================== *)
(* The datatypes mentioned in a type *)
(* ========================================================================== *)

(* Every datatype name that occurs anywhere in a type: also inside type
   arguments, record fields and array element types. *)
fun type_datatype_list :: "CoreType \<Rightarrow> string list" where
  "type_datatype_list (CoreTy_Datatype dtName args) = dtName # concat (map type_datatype_list args)"
| "type_datatype_list (CoreTy_Record flds) = concat (map (\<lambda>fld. type_datatype_list (snd fld)) flds)"
| "type_datatype_list (CoreTy_Array elemTy dims) = type_datatype_list elemTy"
| "type_datatype_list _ = []"

(* As a set it is type_datatypes (CoreFreeVars.thy). *)
lemma set_type_datatype_list: "set (type_datatype_list ty) = type_datatypes ty"
  by (induction ty) (auto simp: case_prod_beta)

(* Substitution only adds the datatypes of the substituted types. *)
lemma type_datatype_list_subst:
  "set (type_datatype_list (apply_subst subst ty))
   \<subseteq> set (type_datatype_list ty) \<union> (\<Union>t \<in> fmran' subst. set (type_datatype_list t))"
proof (induction ty)
  case (CoreTy_Datatype dtName args)
  show ?case
  proof
    fix d assume "d \<in> set (type_datatype_list (apply_subst subst (CoreTy_Datatype dtName args)))"
    then consider "d = dtName"
      | arg where "arg \<in> set args" "d \<in> set (type_datatype_list (apply_subst subst arg))"
      by auto
    then show "d \<in> set (type_datatype_list (CoreTy_Datatype dtName args))
               \<union> (\<Union>t \<in> fmran' subst. set (type_datatype_list t))"
    proof cases
      case 1 then show ?thesis by simp
    next
      case 2
      with CoreTy_Datatype.IH[OF 2(1)] show ?thesis by auto
    qed
  qed
next
  case (CoreTy_Record flds)
  have IH: "\<And>fld. fld \<in> set flds \<Longrightarrow>
       set (type_datatype_list (apply_subst subst (snd fld)))
       \<subseteq> set (type_datatype_list (snd fld)) \<union> (\<Union>t \<in> fmran' subst. set (type_datatype_list t))"
    using CoreTy_Record.IH snds.intros by blast
  show ?case
  proof
    fix d assume "d \<in> set (type_datatype_list (apply_subst subst (CoreTy_Record flds)))"
    then obtain fld where fld: "fld \<in> set flds"
      and d: "d \<in> set (type_datatype_list (apply_subst subst (snd fld)))"
      by (auto simp: case_prod_beta)
    with IH[OF fld] show "d \<in> set (type_datatype_list (CoreTy_Record flds))
                           \<union> (\<Union>t \<in> fmran' subst. set (type_datatype_list t))"
      by auto
  qed
next
  case (CoreTy_Array elemTy dims)
  then show ?case by simp
next
  case (CoreTy_Var v)
  show ?case
  proof (cases "fmlookup subst v")
    case None then show ?thesis by simp
  next
    case (Some t)
    hence "t \<in> fmran' subst" by (rule fmran'I)
    with Some show ?thesis by auto
  qed
qed simp_all


(* ========================================================================== *)
(* The condition *)
(* ========================================================================== *)

(* (d', d) is in the relation when d' is mentioned in the payload type of the
   first constructor of d. The arguments are the tables TE_DataCtors and
   TE_DataCtorsByType (or IS_DataCtors and IS_DataCtorsByType). *)
definition first_ctor_deps ::
    "(string, string \<times> string list \<times> CoreType) fmap \<Rightarrow> (string, string list) fmap
     \<Rightarrow> (string \<times> string) set" where
  "first_ctor_deps ctors byType =
    {(d', d). \<exists>c cs dt tyvars payloadTy.
        fmlookup byType d = Some (c # cs)
      \<and> fmlookup ctors c = Some (dt, tyvars, payloadTy)
      \<and> d' \<in> set (type_datatype_list payloadTy)}"

definition first_ctor_acyclic ::
    "(string, string \<times> string list \<times> CoreType) fmap \<Rightarrow> (string, string list) fmap \<Rightarrow> bool" where
  "first_ctor_acyclic ctors byType \<longleftrightarrow> acyclic (first_ctor_deps ctors byType)"

(* The condition for a type environment. *)
definition tyenv_first_ctor_acyclic :: "CoreTyEnv \<Rightarrow> bool" where
  "tyenv_first_ctor_acyclic env \<longleftrightarrow>
     first_ctor_acyclic (TE_DataCtors env) (TE_DataCtorsByType env)"

lemma first_ctor_depsI:
  assumes "fmlookup byType d = Some (c # cs)"
    and "fmlookup ctors c = Some (dt, tyvars, payloadTy)"
    and "d' \<in> set (type_datatype_list payloadTy)"
  shows "(d', d) \<in> first_ctor_deps ctors byType"
  using assms unfolding first_ctor_deps_def by blast

(* The relation is finite: there are finitely many datatypes, and a payload
   type mentions finitely many. *)
lemma finite_first_ctor_deps: "finite (first_ctor_deps ctors byType)"
proof -
  let ?S = "\<Union>d \<in> fset (fmdom byType). \<Union>c \<in> fset (fmdom ctors).
              (case fmlookup ctors c of
                 Some (dt, tyvars, payloadTy) \<Rightarrow> set (type_datatype_list payloadTy) \<times> {d}
               | None \<Rightarrow> {})"
  have "first_ctor_deps ctors byType \<subseteq> ?S"
  proof
    fix p assume "p \<in> first_ctor_deps ctors byType"
    then obtain d' d c cs dt tyvars payloadTy where p: "p = (d', d)"
      and d: "fmlookup byType d = Some (c # cs)"
      and c: "fmlookup ctors c = Some (dt, tyvars, payloadTy)"
      and d': "d' \<in> set (type_datatype_list payloadTy)"
      unfolding first_ctor_deps_def by blast
    have "d \<in> fset (fmdom byType)" using d by (simp add: fmdomI)
    moreover have "c \<in> fset (fmdom ctors)" using c by (simp add: fmdomI)
    moreover have "p \<in> (case fmlookup ctors c of
                          Some (dt, tyvars, payloadTy) \<Rightarrow> set (type_datatype_list payloadTy) \<times> {d}
                        | None \<Rightarrow> {})"
      using c d' by (simp add: p)
    ultimately show "p \<in> ?S" by blast
  qed
  moreover have "finite ?S"
    by (intro finite_UN_I finite_fset) (auto split: option.splits)
  ultimately show ?thesis by (rule finite_subset)
qed

(* Hence acyclic and well-founded are the same; the proofs use the latter. *)
lemma first_ctor_acyclic_wf:
  "first_ctor_acyclic ctors byType \<longleftrightarrow> wf (first_ctor_deps ctors byType)"
  unfolding first_ctor_acyclic_def
  using finite_acyclic_wf[OF finite_first_ctor_deps] wf_acyclic by blast

(* A rank that goes down from a datatype to every datatype in the payload of
   its first constructor shows the condition. *)
lemma first_ctor_acyclic_rankI:
  fixes r :: "string \<Rightarrow> nat"
  assumes "\<And>d c cs dt tyvars payloadTy d'.
             fmlookup byType d = Some (c # cs)
             \<Longrightarrow> fmlookup ctors c = Some (dt, tyvars, payloadTy)
             \<Longrightarrow> d' \<in> set (type_datatype_list payloadTy) \<Longrightarrow> r d' < r d"
  shows "first_ctor_acyclic ctors byType"
proof -
  have "first_ctor_deps ctors byType \<subseteq> inv_image less_than r"
    unfolding first_ctor_deps_def using assms by auto
  hence "wf (first_ctor_deps ctors byType)"
    by (rule wf_subset[rotated]) simp
  thus ?thesis by (simp add: first_ctor_acyclic_wf)
qed

(* ========================================================================== *)
(* What the condition depends on, and what preserves it *)
(* ========================================================================== *)

(* The condition of an environment depends on the two constructor tables only. *)
lemma tyenv_first_ctor_acyclic_cong:
  assumes "TE_DataCtors env' = TE_DataCtors env"
    and "TE_DataCtorsByType env' = TE_DataCtorsByType env"
  shows "tyenv_first_ctor_acyclic env' = tyenv_first_ctor_acyclic env"
  unfolding tyenv_first_ctor_acyclic_def assms ..

(* Tables with fewer entries, or with payloads that mention fewer datatypes,
   have fewer dependencies: every first constructor of the smaller tables is
   the first constructor of the same datatype in the larger ones, and its
   payload there mentions at least the same datatypes. *)
definition first_ctor_tables_le ::
    "(string, string \<times> string list \<times> CoreType) fmap \<Rightarrow> (string, string list) fmap
     \<Rightarrow> (string, string \<times> string list \<times> CoreType) fmap \<Rightarrow> (string, string list) fmap
     \<Rightarrow> bool" where
  "first_ctor_tables_le ctors byType ctors' byType' \<longleftrightarrow>
    (\<forall>d c cs dt tyvars payloadTy.
        fmlookup byType d = Some (c # cs) \<longrightarrow> fmlookup ctors c = Some (dt, tyvars, payloadTy)
        \<longrightarrow> (\<exists>cs' dt' tyvars' payloadTy'.
                fmlookup byType' d = Some (c # cs')
              \<and> fmlookup ctors' c = Some (dt', tyvars', payloadTy')
              \<and> set (type_datatype_list payloadTy) \<subseteq> set (type_datatype_list payloadTy')))"

lemma first_ctor_deps_mono:
  assumes "first_ctor_tables_le ctors byType ctors' byType'"
  shows "first_ctor_deps ctors byType \<subseteq> first_ctor_deps ctors' byType'"
proof
  fix p assume "p \<in> first_ctor_deps ctors byType"
  then obtain d' d c cs dt tyvars payloadTy where p: "p = (d', d)"
    and d: "fmlookup byType d = Some (c # cs)"
    and c: "fmlookup ctors c = Some (dt, tyvars, payloadTy)"
    and d': "d' \<in> set (type_datatype_list payloadTy)"
    unfolding first_ctor_deps_def by blast
  from assms[unfolded first_ctor_tables_le_def, rule_format, OF d c]
  obtain cs' dt' tyvars' payloadTy' where
    "fmlookup byType' d = Some (c # cs')"
    "fmlookup ctors' c = Some (dt', tyvars', payloadTy')"
    "set (type_datatype_list payloadTy) \<subseteq> set (type_datatype_list payloadTy')"
    by blast
  with d' show "p \<in> first_ctor_deps ctors' byType'"
    unfolding p by (blast intro: first_ctor_depsI)
qed

lemma first_ctor_acyclic_mono:
  assumes "first_ctor_acyclic ctors' byType'"
    and "first_ctor_tables_le ctors byType ctors' byType'"
  shows "first_ctor_acyclic ctors byType"
  using assms(1) acyclic_subset[OF _ first_ctor_deps_mono[OF assms(2)]]
  unfolding first_ctor_acyclic_def by blast

(* Substitution only adds datatypes to a type (type_datatype_list_subst is the
   bound in the other direction). *)
lemma type_datatype_list_subst_mono:
  "set (type_datatype_list ty) \<subseteq> set (type_datatype_list (apply_subst subst ty))"
proof (induction ty)
  case (CoreTy_Datatype dtName args)
  then show ?case by fastforce
next
  case (CoreTy_Record flds)
  have IH: "\<And>fld. fld \<in> set flds \<Longrightarrow>
       set (type_datatype_list (snd fld))
       \<subseteq> set (type_datatype_list (apply_subst subst (snd fld)))"
    using CoreTy_Record.IH snds.intros by blast
  show ?case
  proof
    fix d assume "d \<in> set (type_datatype_list (CoreTy_Record flds))"
    then obtain fld where fld: "fld \<in> set flds" and d: "d \<in> set (type_datatype_list (snd fld))"
      by auto
    with IH[OF fld] show "d \<in> set (type_datatype_list (apply_subst subst (CoreTy_Record flds)))"
      by (auto simp: case_prod_beta intro!: bexI[of _ fld])
  qed
qed simp_all

(* Hence the tables before a substitution into the payloads are below the
   tables after it. *)
lemma first_ctor_tables_le_subst:
  "first_ctor_tables_le ctors byType
     (fmmap (\<lambda>(dt, tyvars, payloadTy). (dt, tyvars, apply_subst subst payloadTy)) ctors) byType"
  unfolding first_ctor_tables_le_def
  by (auto simp: type_datatype_list_subst_mono)

lemma first_ctor_tables_le_refl: "first_ctor_tables_le ctors byType ctors byType"
  unfolding first_ctor_tables_le_def by auto

(* Tables from which entries are filtered out are below the full tables. *)
lemma first_ctor_tables_le_filter:
  "first_ctor_tables_le (fmfilter P ctors) (fmfilter Q byType) ctors byType"
  unfolding first_ctor_tables_le_def by (auto split: if_splits)

(* A new datatype that no first-constructor payload mentions, its own included,
   makes no cycle: nothing depends on it. The other datatypes keep their first
   constructors, with payloads that mention no more datatypes than before. *)
lemma first_ctor_acyclic_add_datatype:
  assumes acyc: "first_ctor_acyclic ctors byType"
    and old: "\<And>d c cs dt tyvars payloadTy.
                fmlookup byType' d = Some (c # cs) \<Longrightarrow> fmlookup ctors' c = Some (dt, tyvars, payloadTy)
                \<Longrightarrow> d \<noteq> name
                \<Longrightarrow> \<exists>cs' dt' tyvars' payloadTy'.
                      fmlookup byType d = Some (c # cs')
                    \<and> fmlookup ctors c = Some (dt', tyvars', payloadTy')
                    \<and> set (type_datatype_list payloadTy) \<subseteq> set (type_datatype_list payloadTy')"
    and unmentioned: "\<And>d c cs dt tyvars payloadTy.
                fmlookup byType' d = Some (c # cs) \<Longrightarrow> fmlookup ctors' c = Some (dt, tyvars, payloadTy)
                \<Longrightarrow> name \<notin> set (type_datatype_list payloadTy)"
  shows "first_ctor_acyclic ctors' byType'"
proof -
  let ?R = "first_ctor_deps ctors byType" and ?R' = "first_ctor_deps ctors' byType'"
  have no_out: "\<And>x. (name, x) \<notin> ?R'"
    unfolding first_ctor_deps_def using unmentioned by blast
  have into_old: "\<And>a b. (a, b) \<in> ?R' \<Longrightarrow> b \<noteq> name \<Longrightarrow> (a, b) \<in> ?R"
  proof -
    fix a b assume ab: "(a, b) \<in> ?R'" and b: "b \<noteq> name"
    from ab obtain c cs dt tyvars payloadTy where
      "fmlookup byType' b = Some (c # cs)" "fmlookup ctors' c = Some (dt, tyvars, payloadTy)"
      and a: "a \<in> set (type_datatype_list payloadTy)"
      unfolding first_ctor_deps_def by blast
    from old[OF this(1,2) b] a show "(a, b) \<in> ?R"
      by (blast intro: first_ctor_depsI)
  qed
  have lift: "(a, b) \<in> ?R'\<^sup>+ \<Longrightarrow> b \<noteq> name \<Longrightarrow> (a, b) \<in> ?R\<^sup>+" for a b
  proof (induction rule: trancl.induct)
    case (r_into_trancl a b)
    then show ?case using into_old by blast
  next
    case (trancl_into_trancl a b c)
    have "b \<noteq> name" using trancl_into_trancl.hyps(2) no_out by blast
    from trancl_into_trancl.IH[OF this] into_old[OF trancl_into_trancl.hyps(2) trancl_into_trancl.prems]
    show ?case by (rule trancl.trancl_into_trancl)
  qed
  show ?thesis
    unfolding first_ctor_acyclic_def
  proof (rule acyclicI, intro allI notI)
    fix z assume z: "(z, z) \<in> ?R'\<^sup>+"
    show False
    proof (cases "z = name")
      case True
      with z obtain x where "(name, x) \<in> ?R'" by (meson tranclD)
      with no_out show False by blast
    next
      case False
      from lift[OF z False] acyc show False
        unfolding first_ctor_acyclic_def acyclic_def by blast
    qed
  qed
qed

(* No datatypes: no dependencies. *)
lemma first_ctor_acyclic_empty [simp]: "first_ctor_acyclic ctors fmempty"
  unfolding first_ctor_acyclic_def first_ctor_deps_def by (simp add: acyclic_def)

lemma first_ctor_tables_le_trans:
  assumes "first_ctor_tables_le c1 b1 c2 b2" and "first_ctor_tables_le c2 b2 c3 b3"
  shows "first_ctor_tables_le c1 b1 c3 b3"
  unfolding first_ctor_tables_le_def
proof (intro allI impI)
  fix d c cs dt tyvars payloadTy
  assume d: "fmlookup b1 d = Some (c # cs)" and c: "fmlookup c1 c = Some (dt, tyvars, payloadTy)"
  from assms(1)[unfolded first_ctor_tables_le_def, rule_format, OF d c]
  obtain cs2 dt2 tyvars2 payloadTy2 where
    d2: "fmlookup b2 d = Some (c # cs2)" and c2: "fmlookup c2 c = Some (dt2, tyvars2, payloadTy2)"
    and s2: "set (type_datatype_list payloadTy) \<subseteq> set (type_datatype_list payloadTy2)"
    by blast
  from assms(2)[unfolded first_ctor_tables_le_def, rule_format, OF d2 c2] s2
  show "\<exists>cs' dt' tyvars' payloadTy'.
          fmlookup b3 d = Some (c # cs') \<and> fmlookup c3 c = Some (dt', tyvars', payloadTy')
          \<and> set (type_datatype_list payloadTy) \<subseteq> set (type_datatype_list payloadTy')"
    by blast
qed

end
