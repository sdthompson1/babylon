theory TypeSubst
  imports CoreSyntax CoreTypeProps "../util/FSetExtras"
begin

(* ========================================================================== *)
(* Type substitution definition and properties. *)
(* ========================================================================== *)

(* A TypeSubst maps type variable names to types. *)
type_synonym TypeSubst = "(string, CoreType) fmap"

(* The singleton substitution: maps n to ty. *)
definition singleton_subst :: "string \<Rightarrow> CoreType \<Rightarrow> TypeSubst" where
  "singleton_subst n ty = fmupd n ty fmempty"

(* Apply a type variable substitution to a type.
   This replaces CoreTy_Var n with subst(n) if defined, otherwise leaves it. *)
fun apply_subst :: "TypeSubst \<Rightarrow> CoreType \<Rightarrow> CoreType" where
  "apply_subst subst (CoreTy_Datatype name tyargs) =
    CoreTy_Datatype name (map (apply_subst subst) tyargs)"
| "apply_subst subst CoreTy_Bool = CoreTy_Bool"
| "apply_subst subst (CoreTy_FiniteInt sign bits) = CoreTy_FiniteInt sign bits"
| "apply_subst subst CoreTy_MathInt = CoreTy_MathInt"
| "apply_subst subst CoreTy_MathReal = CoreTy_MathReal"
| "apply_subst subst (CoreTy_Record flds) =
    CoreTy_Record (map (\<lambda>(name, ty). (name, apply_subst subst ty)) flds)"
| "apply_subst subst (CoreTy_Array elemTy dims) = CoreTy_Array (apply_subst subst elemTy) dims"
| "apply_subst subst (CoreTy_Var n) =
    (case fmlookup subst n of
      Some ty \<Rightarrow> ty
    | None \<Rightarrow> CoreTy_Var n)"
| "apply_subst subst (CoreTy_Extern n l) = CoreTy_Extern n l"

(* Find all type variables appearing in the range of a substitution *)
definition subst_range_tyvars :: "TypeSubst \<Rightarrow> string set" where
  "subst_range_tyvars subst = \<Union>(type_tyvars ` fmran' subst)"


(* ========================================================================== *)
(* General properties of substitutions *)
(* ========================================================================== *)

(* Effect of applying the empty subst *)
lemma apply_subst_empty [simp]:
  "apply_subst fmempty ty = ty"
proof (induction ty)
  case (CoreTy_Record flds)
  have "\<And>name ty. (name, ty) \<in> set flds \<Longrightarrow> apply_subst fmempty ty = ty"
    using CoreTy_Record.IH by auto
  hence "map (\<lambda>(name, ty). (name, apply_subst fmempty ty)) flds = flds"
    by (induction flds) auto
  thus ?case by simp
qed (auto simp: list.map_ident_strong)

lemma map_apply_subst_empty [simp]:
  "map (apply_subst fmempty) tys = tys"
  by (induction tys) auto

(* Effect of applying a singleton subst *)
lemma apply_subst_singleton:
  "apply_subst (singleton_subst n ty') (CoreTy_Var n) = ty'"
  by (simp add: singleton_subst_def)

lemma apply_subst_singleton_other:
  "n \<noteq> m \<Longrightarrow> apply_subst (singleton_subst n ty') (CoreTy_Var m) = CoreTy_Var m"
  by (simp add: singleton_subst_def)

(* The range of a singleton subst is just the given type. *)
lemma fmran'_singleton_subst: "fmran' (singleton_subst n ty) = {ty}"
  by (auto simp: singleton_subst_def fmran'_def split: if_splits)

(* Integer/numeric/etc. types are all closed under substitution (they only match
   on concrete, type-variable-free type constructors). *)
lemma is_integer_type_apply_subst:
  "is_integer_type ty \<Longrightarrow> apply_subst subst ty = ty"
  by (cases ty) auto

lemma is_numeric_type_apply_subst:
  "is_numeric_type ty \<Longrightarrow> apply_subst subst ty = ty"
  by (cases ty) auto

lemma is_signed_numeric_type_apply_subst:
  "is_signed_numeric_type ty \<Longrightarrow> apply_subst subst ty = ty"
  by (cases ty rule: is_signed_numeric_type.cases) auto

lemma is_finite_integer_type_apply_subst:
  "is_finite_integer_type ty \<Longrightarrow> apply_subst subst ty = ty"
  by (cases ty) auto

(* Type variables after applying a substitution come from:
   - type variables in ty that are not in dom(subst), OR
   - type variables in the range of subst (for substituted vars) *)
lemma apply_subst_tyvars_result:
  "type_tyvars (apply_subst subst ty) \<subseteq>
   (type_tyvars ty - fset (fmdom subst)) \<union> subst_range_tyvars subst"
proof (induction ty)
  case (CoreTy_Record flds)
  show ?case
  proof
    fix x assume "x \<in> type_tyvars (apply_subst subst (CoreTy_Record flds))"
    then obtain name ty where mem: "(name, ty) \<in> set flds"
      and x_in: "x \<in> type_tyvars (apply_subst subst ty)"
      by auto
    from CoreTy_Record.IH mem
    have "type_tyvars (apply_subst subst ty) \<subseteq>
          (type_tyvars ty - fset (fmdom subst)) \<union> subst_range_tyvars subst"
      by auto
    with x_in have "x \<in> (type_tyvars ty - fset (fmdom subst)) \<union> subst_range_tyvars subst"
      by auto
    moreover have "type_tyvars ty \<subseteq> type_tyvars (CoreTy_Record flds)"
      using mem by auto
    ultimately show "x \<in> (type_tyvars (CoreTy_Record flds) - fset (fmdom subst)) \<union> subst_range_tyvars subst"
      by auto
  qed
next
  case (CoreTy_Var n)
  then show ?case by (cases "fmlookup subst n"; auto simp: subst_range_tyvars_def fmran'I)
qed (auto)

(* Corollary: If n is in dom(subst) and not in range(subst), it's eliminated from result *)
corollary apply_subst_eliminates_dom:
  assumes "n \<in> fset (fmdom subst)"
      and "n \<notin> subst_range_tyvars subst"
  shows "n \<notin> type_tyvars (apply_subst subst ty)"
proof -
  have "type_tyvars (apply_subst subst ty) \<subseteq>
        (type_tyvars ty - fset (fmdom subst)) \<union> subst_range_tyvars subst"
    by (rule apply_subst_tyvars_result)
  thus ?thesis using assms by auto
qed

(* Decomposition (converse refinement of apply_subst_tyvars_result): every type
   variable of apply_subst subst ty either survives from ty untouched (in ty, outside
   dom subst), or arises by substituting some domain variable a that occurs in ty. *)
lemma type_tyvars_apply_subst_decompose:
  assumes "c \<in> type_tyvars (apply_subst subst ty)"
  shows "(c \<in> type_tyvars ty \<and> c |\<notin>| fmdom subst)
       \<or> (\<exists>a \<in> type_tyvars ty. a |\<in>| fmdom subst
              \<and> c \<in> type_tyvars (apply_subst subst (CoreTy_Var a)))"
  using assms
proof (induction ty)
  case (CoreTy_Var n)
  show ?case
  proof (cases "n |\<in>| fmdom subst")
    case True
    \<comment> \<open>n itself is the domain variable; c comes from substituting it. \<close>
    with CoreTy_Var show ?thesis by auto
  next
    case False
    then have "apply_subst subst (CoreTy_Var n) = CoreTy_Var n"
      by (simp add: fmdom_notD)
    with CoreTy_Var False show ?thesis by simp
  qed
next
  case (CoreTy_Datatype name tyargs)
  then obtain arg where arg: "arg \<in> set tyargs"
    and c_arg: "c \<in> type_tyvars (apply_subst subst arg)" by auto
  from CoreTy_Datatype.IH[OF arg c_arg] arg show ?case by force
next
  case (CoreTy_Record flds)
  then obtain nm t where mem: "(nm, t) \<in> set flds"
    and c_t: "c \<in> type_tyvars (apply_subst subst t)" by auto
  have snds: "t \<in> Basic_BNFs.snds (nm, t)" by simp
  have sub: "type_tyvars t \<subseteq> type_tyvars (CoreTy_Record flds)"
    using mem by auto
  from CoreTy_Record.IH[OF mem snds c_t] show ?case
  proof (elim disjE conjE bexE)
    assume "c \<in> type_tyvars t" and "c |\<notin>| fmdom subst"
    then show ?case using sub by auto
  next
    fix a assume "a \<in> type_tyvars t" and "a |\<in>| fmdom subst"
      and "c \<in> type_tyvars (apply_subst subst (CoreTy_Var a))"
    then show ?case using sub by auto
  qed
next
  case (CoreTy_Array elemTy dims)
  then show ?case by auto
qed auto

(* Substitution is identity when domain is disjoint from the type's type variables *)
lemma apply_subst_disjoint_id:
  "type_tyvars ty \<inter> fset (fmdom subst) = {} \<Longrightarrow> apply_subst subst ty = ty"
proof (induction ty)
  case (CoreTy_Datatype name tyargs)
  hence "\<forall>arg \<in> set tyargs. apply_subst subst arg = arg" by auto
  thus ?case using CoreTy_Datatype by (simp add: map_idI)
next
  case (CoreTy_Record flds)
  have disjoint: "\<And>name ty. (name, ty) \<in> set flds \<Longrightarrow> type_tyvars ty \<inter> fset (fmdom subst) = {}"
  proof -
    fix name ty assume "(name, ty) \<in> set flds"
    hence "type_tyvars ty \<subseteq> type_tyvars (CoreTy_Record flds)" by auto
    thus "type_tyvars ty \<inter> fset (fmdom subst) = {}"
      using CoreTy_Record.prems by auto
  qed
  hence "\<And>name ty. (name, ty) \<in> set flds \<Longrightarrow> apply_subst subst ty = ty"
    using CoreTy_Record.IH by auto
  hence "map (\<lambda>(name, ty). (name, apply_subst subst ty)) flds = flds"
    by (induction flds) auto
  thus ?case by simp
next
  case (CoreTy_Var n)
  thus ?case by (simp add: fmdom_notD)
qed (simp_all)

(* Special case: If n doesn't occur in ty, then applying singleton_subst n ty'
   leaves ty unchanged *)
corollary apply_subst_singleton_no_occurs:
  "\<not> occurs n ty \<Longrightarrow> apply_subst (singleton_subst n ty') ty = ty"
  using apply_subst_disjoint_id occurs_def singleton_subst_def by simp

(* If s1 and s2 have the same *effect* on each type variable of ty - that is,
   apply_subst s1 (Var v) = apply_subst s2 (Var v) - then they agree on ty. This is
   the most general congruence; note it does NOT require their fmlookups to agree
   (e.g. fmlookup None and fmlookup (Some (Var v)) differ but have the same effect). *)
lemma apply_subst_cong_on_tyvars_val:
  assumes "\<And>v. v \<in> type_tyvars ty \<Longrightarrow>
                apply_subst s1 (CoreTy_Var v) = apply_subst s2 (CoreTy_Var v)"
  shows "apply_subst s1 ty = apply_subst s2 ty"
  using assms
proof (induction ty)
  case (CoreTy_Datatype name tyargs)
  have "\<And>arg. arg \<in> set tyargs \<Longrightarrow> apply_subst s1 arg = apply_subst s2 arg"
    using CoreTy_Datatype.IH CoreTy_Datatype.prems by auto
  thus ?case by simp
next
  case (CoreTy_Record flds)
  have "\<And>nm t. (nm, t) \<in> set flds \<Longrightarrow> apply_subst s1 t = apply_subst s2 t"
  proof -
    fix nm t assume mem: "(nm, t) \<in> set flds"
    have "\<And>v. v \<in> type_tyvars t \<Longrightarrow>
              apply_subst s1 (CoreTy_Var v) = apply_subst s2 (CoreTy_Var v)"
      using CoreTy_Record.prems mem by force
    thus "apply_subst s1 t = apply_subst s2 t"
      using CoreTy_Record.IH mem by simp
  qed
  hence "map (\<lambda>(nm, t). (nm, apply_subst s1 t)) flds
       = map (\<lambda>(nm, t). (nm, apply_subst s2 t)) flds"
    by (induction flds) auto
  thus ?case by simp
next
  case (CoreTy_Array elemTy dims)
  thus ?case by simp
qed auto

(* If s1 and s2 agree (as fmaps) on every type variable that occurs in ty, then
   apply_subst s1 ty = apply_subst s2 ty. A corollary of the effect-based congruence
   above, since equal lookups give equal effect on each Var. *)
lemma apply_subst_cong_on_tyvars:
  assumes "\<And>v. v \<in> type_tyvars ty \<Longrightarrow> fmlookup s1 v = fmlookup s2 v"
  shows "apply_subst s1 ty = apply_subst s2 ty"
proof (rule apply_subst_cong_on_tyvars_val)
  fix v assume "v \<in> type_tyvars ty"
  thus "apply_subst s1 (CoreTy_Var v) = apply_subst s2 (CoreTy_Var v)"
    using assms by simp
qed

(* Substituting runtime types preserves runtime-ness (stated in terms of is_runtime_type_g).
   Here, ty is judged with ghost set G and runtime variables R, and the result with G'
   and R'. The substitution must map every variable of R to a type runtime in (G', R')
   or leave it in R', and the ghost datatypes G' must be among G. *)
lemma apply_subst_preserves_runtime_g:
  assumes "is_runtime_type_g G R ty"
    and "G' \<subseteq> G"
    and "\<And>n. n |\<in>| R \<Longrightarrow>
             (case fmlookup subst n of
                Some ty' \<Rightarrow> is_runtime_type_g G' R' ty'
              | None \<Rightarrow> n |\<in>| R')"
  shows "is_runtime_type_g G' R' (apply_subst subst ty)"
using assms proof (induction ty)
  case (CoreTy_Datatype name tyArgs)
  have not_ghost: "name \<notin> G'"
    using CoreTy_Datatype.prems(1,2) by auto
  have "list_all (is_runtime_type_g G R) tyArgs"
    using CoreTy_Datatype.prems(1) by simp
  hence "list_all (is_runtime_type_g G' R') (map (apply_subst subst) tyArgs)"
    using CoreTy_Datatype.IH CoreTy_Datatype.prems(2,3)
    by (simp add: list_all_iff)
  thus ?case using not_ghost by simp
next
  case (CoreTy_Record flds)
  have "list_all (is_runtime_type_g G R) (map snd flds)"
    using CoreTy_Record.prems(1) by simp
  hence "list_all (is_runtime_type_g G' R') (map (apply_subst subst \<circ> snd) flds)"
    using CoreTy_Record.IH CoreTy_Record.prems(2,3)
    by (simp add: comp_def list.pred_map list.pred_mono_strong snds.intros)
  moreover have "map (apply_subst subst \<circ> snd) flds =
                 map (snd \<circ> (\<lambda>(name, ty). (name, apply_subst subst ty))) flds"
    by (simp add: comp_def case_prod_beta)
  ultimately show ?case by simp
next
  case (CoreTy_Var n)
  from CoreTy_Var.prems(1) have n_in: "n |\<in>| R" by simp
  show ?case
  proof (cases "fmlookup subst n")
    case None
    from CoreTy_Var.prems(3)[OF n_in] None have "n |\<in>| R'" by simp
    thus ?thesis using None by simp
  next
    case (Some ty')
    from CoreTy_Var.prems(3)[OF n_in] Some have "is_runtime_type_g G' R' ty'" by simp
    thus ?thesis using Some by simp
  qed
qed simp_all

(* Substituting runtime types preserves runtime-ness (stated in terms of is_runtime_type).
   The source env (where ty lives) and target env (where the result lives) may differ:
   the substitution must map every runtime type variable in src that is not also in tgt
   to a type runtime in tgt, and any runtime type variables left over must still be in tgt.
   The ghost datatypes of tgt must be among those of src. *)
(* See also: apply_subst_preserves_well_kinded in CoreKindcheck.thy *)
lemma apply_subst_preserves_runtime:
  assumes "is_runtime_type src ty"
    and "ghost_datatypes tgt \<subseteq> ghost_datatypes src"
    and "\<And>n. n |\<in>| TE_RuntimeTypeVars src \<Longrightarrow>
             (case fmlookup subst n of
                Some ty' \<Rightarrow> is_runtime_type tgt ty'
              | None \<Rightarrow> n |\<in>| TE_RuntimeTypeVars tgt)"
  shows "is_runtime_type tgt (apply_subst subst ty)"
  using assms unfolding is_runtime_type_def
  by (rule apply_subst_preserves_runtime_g)

(* Substituting complete types into a complete type gives a complete type.
   No env is involved, since is_complete_type is purely syntactic. *)
lemma apply_subst_preserves_complete:
  assumes "is_complete_type ty"
    and "\<forall>t \<in> fmran' subst. is_complete_type t"
  shows "is_complete_type (apply_subst subst ty)"
using assms(1) proof (induction ty)
  case (CoreTy_Datatype name tyArgs)
  have "list_all is_complete_type tyArgs"
    using CoreTy_Datatype.prems by simp
  hence "list_all is_complete_type (map (apply_subst subst) tyArgs)"
    using CoreTy_Datatype.IH by (simp add: list_all_iff)
  thus ?case by simp
next
  case (CoreTy_Record flds)
  have IH: "\<And>nm t. (nm, t) \<in> set flds \<Longrightarrow> is_complete_type t \<Longrightarrow>
                    is_complete_type (apply_subst subst t)"
    using CoreTy_Record.IH by auto
  have "\<forall>(nm, t) \<in> set flds. is_complete_type t"
    using CoreTy_Record.prems by (auto simp: list_all_iff)
  thus ?case using IH by (auto simp: list_all_iff)
next
  case (CoreTy_Var n)
  show ?case
  proof (cases "fmlookup subst n")
    case None
    thus ?thesis by simp
  next
    case (Some ty')
    hence "ty' \<in> fmran' subst" by (rule fmran'I)
    with assms(2) have "is_complete_type ty'" by blast
    thus ?thesis using Some by simp
  qed
qed simp_all

lemma map_apply_subst_preserves_complete:
  assumes "list_all is_complete_type tys"
    and "\<forall>t \<in> fmran' subst. is_complete_type t"
  shows "list_all is_complete_type (map (apply_subst subst) tys)"
  using assms apply_subst_preserves_complete by (auto simp: list_all_iff)

(* Local form of apply_subst_preserves_complete: only the bindings of the type
   variables actually occurring in ty need to be complete. Follows from the global
   form by restricting the substitution to type_tyvars ty, which does not change
   the result (apply_subst_cong_on_tyvars). *)
lemma apply_subst_preserves_complete_local:
  assumes cp: "is_complete_type ty"
    and bindings: "\<And>n t. n \<in> type_tyvars ty \<Longrightarrow> fmlookup subst n = Some t \<Longrightarrow> is_complete_type t"
  shows "is_complete_type (apply_subst subst ty)"
proof -
  let ?s = "fmrestrict_set (type_tyvars ty) subst"
  have same: "apply_subst subst ty = apply_subst ?s ty"
    by (rule apply_subst_cong_on_tyvars) simp
  have "\<forall>t \<in> fmran' ?s. is_complete_type t"
  proof
    fix t assume "t \<in> fmran' ?s"
    then obtain n where "fmlookup ?s n = Some t" by (auto simp: fmran'_def)
    hence "n \<in> type_tyvars ty" and "fmlookup subst n = Some t"
      by (auto split: if_splits)
    thus "is_complete_type t" by (rule bindings)
  qed
  from apply_subst_preserves_complete[OF cp this] show ?thesis
    unfolding same .
qed

(* Conversely, a substitution never makes an incomplete type complete, because it
   never removes an unknown array dimension. *)
lemma apply_subst_reflects_complete:
  "is_complete_type (apply_subst subst ty) \<Longrightarrow> is_complete_type ty"
proof (induction ty)
  case (CoreTy_Datatype name tyArgs)
  have "\<forall>t \<in> set tyArgs. is_complete_type (apply_subst subst t)"
    using CoreTy_Datatype.prems by (simp add: list_all_iff)
  hence "\<forall>t \<in> set tyArgs. is_complete_type t"
    using CoreTy_Datatype.IH by blast
  thus ?case by (simp add: list_all_iff)
next
  case (CoreTy_Record flds)
  have IH: "\<And>nm t. (nm, t) \<in> set flds \<Longrightarrow> is_complete_type (apply_subst subst t) \<Longrightarrow>
                    is_complete_type t"
    using CoreTy_Record.IH by auto
  have "\<forall>(nm, t) \<in> set flds. is_complete_type (apply_subst subst t)"
    using CoreTy_Record.prems by (auto simp: list_all_iff)
  thus ?case using IH by (auto simp: list_all_iff)
qed simp_all

(* Specialization lemma:
   When substituting a type runtime-valid in "env with TypeVars/RuntimeTypeVars set to the
   module's abstract types together with the type parameters" by a fully-populated zip
   substitution mapping each type parameter to a runtime type in env, the result is
   runtime-valid in env. The abstract runtime tyvars (TE_AbstractTypes env |\<inter>|
   TE_RuntimeTypeVars env) remain in scope after substitution because they are runtime
   tyvars of env. The type parameters must not shadow abstract types, so that
   the source env has the same ghost datatypes as env. *)
lemma apply_subst_specializes_runtime:
  assumes src_rt: "is_runtime_type (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars,
                                           TE_RuntimeTypeVars := (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                                                  |\<union>| fset_of_list tyvars \<rparr>) ty"
    and tys_rt: "list_all (is_runtime_type env) tys"
    and len_eq: "length tyvars = length tys"
    and fresh: "fset_of_list tyvars |\<inter>| TE_AbstractTypes env = {||}"
  shows "is_runtime_type env (apply_subst (fmap_of_list (zip tyvars tys)) ty)"
proof (rule apply_subst_preserves_runtime[OF src_rt])
  show "ghost_datatypes env \<subseteq>
          ghost_datatypes (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars,
                                 TE_RuntimeTypeVars := (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                                        |\<union>| fset_of_list tyvars \<rparr>)"
    unfolding ghost_datatypes_scope_eq[OF fresh] by (rule subset_refl)
next
  fix n assume "n |\<in>| TE_RuntimeTypeVars (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars,
                  TE_RuntimeTypeVars := (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                         |\<union>| fset_of_list tyvars \<rparr>)"
  hence n_in: "n |\<in>| TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env \<or> n \<in> set tyvars"
    by (simp add: fset_of_list.rep_eq)
  show "case fmlookup (fmap_of_list (zip tyvars tys)) n of
          Some ty' \<Rightarrow> is_runtime_type env ty'
        | None \<Rightarrow> n |\<in>| TE_RuntimeTypeVars env"
  proof (cases "fmlookup (fmap_of_list (zip tyvars tys)) n")
    case None
    \<comment> \<open>n is not a substituted type parameter, so it is an abstract runtime tyvar, which
        is in TE_RuntimeTypeVars env. \<close>
    hence "n \<notin> fst ` set (zip tyvars tys)"
      by (simp add: fmap_of_list.rep_eq map_of_eq_None_iff)
    hence "n \<notin> set tyvars" using len_eq by (meson map_of_eq_None_iff map_of_zip_is_None)
    with n_in have "n |\<in>| TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env" by simp
    hence "n |\<in>| TE_RuntimeTypeVars env" by simp
    thus ?thesis using None by simp
  next
    case (Some ty')
    hence "ty' \<in> set tys"
      using fmap_of_list_SomeD by (metis in_set_zipE)
    with tys_rt have "is_runtime_type env ty'" by (simp add: list_all_iff)
    with Some show ?thesis by simp
  qed
qed

(* Helper: map_of on zipped lists with mapped second component *)
lemma map_of_zip_map:
  assumes "length vars = length tys"
  shows "map_of (zip vars (map f tys)) = map_option f \<circ> map_of (zip vars tys)"
proof
  fix n
  show "map_of (zip vars (map f tys)) n = (map_option f \<circ> map_of (zip vars tys)) n"
    using assms by (induction vars tys rule: list_induct2) auto
qed

lemma fmlookup_zip_map:
  assumes "length vars = length tys"
      and "fmlookup (fmap_of_list (zip vars tys)) n = Some ty"
  shows "fmlookup (fmap_of_list (zip vars (map f tys))) n = Some (f ty)"
  using assms map_of_zip_map[OF assms(1), of f]
  by (simp add: fmlookup_of_list)

(* Applying a substitution built from (vars -> map (apply_subst s) tys) is the same
   as first applying the (vars -> tys) substitution, then applying s.

   This is the capture-avoiding form: the type may mention type variables outside `vars`,
   provided `s` is the identity on them (they are not in s's domain). Concretely, a
   payload/signature type may mention module-level abstract types (outside the function/ctor's
   own type parameters `vars`), and as long as the outer substitution `s` does not touch those
   abstract types, the two substitution orders still commute.

   See also the specialized form, apply_subst_compose_zip, below. *)
lemma apply_subst_compose_zip_extra:
  assumes len_eq: "length vars = length tys"
      and tyvars_ok: "\<And>n. n \<in> type_tyvars ty \<Longrightarrow> n \<in> set vars \<or> n |\<notin>| fmdom s"
      and distinct_vars: "distinct vars"
  shows "apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) ty
       = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) ty)"
  using assms
proof (induction ty)
  case (CoreTy_Var n)
  show ?case
  proof (cases "n \<in> set vars")
    case True
    then obtain i where i_bound: "i < length vars" and vars_i: "vars ! i = n"
      by (metis in_set_conv_nth)
    with len_eq have i_bound_tys: "i < length tys" by simp
    have lookup_eq: "fmlookup (fmap_of_list (zip vars tys)) n = Some (tys ! i)"
      using i_bound i_bound_tys vars_i distinct_vars
      by (metis fmap_of_list.rep_eq len_eq map_of_zip_nth)
    hence "fmlookup (fmap_of_list (zip vars (map (apply_subst s) tys))) n
         = Some (apply_subst s (tys ! i))"
      by (simp add: len_eq fmlookup_zip_map)
    thus ?thesis using lookup_eq by simp
  next
    case False
    \<comment> \<open>n not among vars: not in either zip's domain, and s fixes it. \<close>
    from False have not_in_zip: "fmlookup (fmap_of_list (zip vars tys)) n = None"
      by (simp add: fmlookup_of_list len_eq)
    from False have not_in_zip2: "fmlookup (fmap_of_list (zip vars (map (apply_subst s) tys))) n = None"
      by (simp add: fmlookup_of_list len_eq)
    from CoreTy_Var.prems(2)[of n] False have "n |\<notin>| fmdom s" by simp
    hence "fmlookup s n = None" by (simp add: fmdom_notD)
    thus ?thesis using not_in_zip not_in_zip2 by simp
  qed
next
  case (CoreTy_Datatype name tyargs)
  have "\<And>arg. arg \<in> set tyargs \<Longrightarrow>
          apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) arg
        = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) arg)"
    using CoreTy_Datatype.IH CoreTy_Datatype.prems(2) distinct_vars len_eq by auto
  thus ?case by simp
next
  case (CoreTy_Record flds)
  have "\<And>nm t. (nm, t) \<in> set flds \<Longrightarrow>
          apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) t
        = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) t)"
  proof -
    fix nm t assume mem: "(nm, t) \<in> set flds"
    have "\<And>n. n \<in> type_tyvars t \<Longrightarrow> n \<in> set vars \<or> n |\<notin>| fmdom s"
      using CoreTy_Record.prems(2) mem by force
    thus "apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) t
        = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) t)"
      using CoreTy_Record.IH mem distinct_vars len_eq by simp
  qed
  hence "map (\<lambda>(nm, t). (nm, apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) t)) flds
       = map (\<lambda>(nm, t). (nm, apply_subst s (apply_subst (fmap_of_list (zip vars tys)) t))) flds"
    by (induction flds) auto
  also have "... = map ((\<lambda>(nm, t). (nm, apply_subst s t)) \<circ>
                        (\<lambda>(nm, t). (nm, apply_subst (fmap_of_list (zip vars tys)) t))) flds"
    by (simp add: case_prod_unfold comp_def)
  finally show ?case by simp
next
  case (CoreTy_Array elemTy dims)
  thus ?case by simp
qed simp_all

(* Corollary of apply_subst_compose_zip_extra for mapping over a list of types: each
   type may mention variables outside `vars` provided `s` fixes them. *)
lemma map_apply_subst_compose_zip_extra:
  assumes len_eq: "length vars = length tys"
      and tyvars_ok: "\<And>t n. t \<in> set ts \<Longrightarrow> n \<in> type_tyvars t \<Longrightarrow> n \<in> set vars \<or> n |\<notin>| fmdom s"
      and distinct_vars: "distinct vars"
  shows "map (apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys)))) ts
       = map (apply_subst s) (map (apply_subst (fmap_of_list (zip vars tys))) ts)"
proof -
  have "\<And>t. t \<in> set ts \<Longrightarrow>
          apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) t
          = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) t)"
  proof -
    fix t assume t_in: "t \<in> set ts"
    have "\<And>n. n \<in> type_tyvars t \<Longrightarrow> n \<in> set vars \<or> n |\<notin>| fmdom s"
      using tyvars_ok t_in by blast
    thus "apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) t
          = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) t)"
      using apply_subst_compose_zip_extra[OF len_eq _ distinct_vars] by blast
  qed
  thus ?thesis by simp
qed

(* Specialization of apply_subst_compose_zip_extra: when all type variables of ty are in vars,
   the side condition on s's domain is trivially satisfied. *)
lemma apply_subst_compose_zip:
  assumes "length vars = length tys"
      and "type_tyvars ty \<subseteq> set vars"
      and "distinct vars"
  shows "apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) ty
       = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) ty)"
  using assms apply_subst_compose_zip_extra[where vars = vars and tys = tys and ty = ty and s = s]
  by blast

(* Corollary for mapping over a list of types *)
lemma map_apply_subst_compose_zip:
  assumes "length vars = length tys"
      and "\<forall>t \<in> set ts. type_tyvars t \<subseteq> set vars"
      and "distinct vars"
  shows "map (apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys)))) ts
       = map (apply_subst s) (map (apply_subst (fmap_of_list (zip vars tys))) ts)"
  using assms by (induction ts) (auto simp: apply_subst_compose_zip)


(* ========================================================================== *)
(* type_datatypes / type_datatype_list and apply_subst *)
(* ========================================================================== *)

(* Substitution can only add datatypes, and the ones it adds come from the
   ranges of the substituted variables. *)
lemma type_datatypes_subset_apply_subst:
  "type_datatypes ty \<subseteq> type_datatypes (apply_subst s ty)"
proof (induction ty)
  case (CoreTy_Record flds)
  show ?case
  proof
    fix x assume "x \<in> type_datatypes (CoreTy_Record flds)"
    then obtain nm ty where in_f: "(nm, ty) \<in> set flds" and x_ty: "x \<in> type_datatypes ty"
      by auto
    have "x \<in> (type_datatypes \<circ> snd) (nm, apply_subst s ty)"
      using CoreTy_Record.IH[OF in_f] x_ty by auto
    moreover have "(nm, apply_subst s ty) \<in> (\<lambda>(name, ty). (name, apply_subst s ty)) ` set flds"
      using in_f by force
    ultimately show "x \<in> type_datatypes (apply_subst s (CoreTy_Record flds))"
      unfolding apply_subst.simps type_datatypes.simps set_map by blast
  qed
qed auto

(* Substitution only adds datatypes to a type (type_datatype_list_subst is the
   bound in the other direction). *)
lemma type_datatype_list_subst_mono:
  "set (type_datatype_list ty) \<subseteq> set (type_datatype_list (apply_subst subst ty))"
  using set_type_datatype_list type_datatypes_subset_apply_subst by auto

lemma type_datatypes_apply_subst_bound:
  "type_datatypes (apply_subst s ty)
     \<subseteq> type_datatypes ty \<union> (\<Union>v \<in> type_tyvars ty. type_datatypes (apply_subst s (CoreTy_Var v)))"
proof (induction ty)
  case (CoreTy_Record flds)
  show ?case
  proof
    fix x assume "x \<in> type_datatypes (apply_subst s (CoreTy_Record flds))"
    then obtain fld where fld_in: "fld \<in> set flds"
        and x_in: "x \<in> type_datatypes (apply_subst s (snd fld))"
      by (auto simp: comp_def case_prod_beta)
    have in2: "(fst fld, snd fld) \<in> set flds" using fld_in by simp
    have "x \<in> type_datatypes (snd fld)
            \<union> (\<Union>v \<in> type_tyvars (snd fld). type_datatypes (apply_subst s (CoreTy_Var v)))"
      using CoreTy_Record.IH[OF in2] x_in
      by (metis (no_types, lifting) CoreTy_Record fld_in in_mono snds.intros)
    then show "x \<in> type_datatypes (CoreTy_Record flds)
                 \<union> (\<Union>v \<in> type_tyvars (CoreTy_Record flds).
                      type_datatypes (apply_subst s (CoreTy_Var v)))"
      using fld_in by (auto simp: comp_def)
  qed
next
  case (CoreTy_Datatype dt args)
  show ?case
  proof
    fix x assume "x \<in> type_datatypes (apply_subst s (CoreTy_Datatype dt args))"
    then consider "x = dt"
      | arg where "arg \<in> set args" and "x \<in> type_datatypes (apply_subst s arg)"
      by auto
    then show "x \<in> type_datatypes (CoreTy_Datatype dt args)
                 \<union> (\<Union>v \<in> type_tyvars (CoreTy_Datatype dt args).
                      type_datatypes (apply_subst s (CoreTy_Var v)))"
    proof cases
      case 1
      then show ?thesis by simp
    next
      case (2 arg)
      have "x \<in> type_datatypes arg
              \<union> (\<Union>v \<in> type_tyvars arg. type_datatypes (apply_subst s (CoreTy_Var v)))"
        using CoreTy_Datatype.IH[OF 2(1)] 2(2) by blast
      then show ?thesis using 2(1) by auto
    qed
  qed
qed auto 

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
(* The names a substitution touches (executable form)                         *)
(* ========================================================================== *)

(* Executable fset counterpart of subst_range_tyvars. *)
definition subst_range_tyvars_fset :: "TypeSubst \<Rightarrow> string fset" where
  "subst_range_tyvars_fset s =
     ffUnion ((\<lambda>ty. fset_of_list (type_tyvars_list ty)) |`| fmran s)"

lemma subst_range_tyvars_fset_member:
  "n |\<in>| subst_range_tyvars_fset s \<longleftrightarrow> n \<in> subst_range_tyvars s"
proof
  assume "n |\<in>| subst_range_tyvars_fset s"
  then obtain X where "X |\<in>| (\<lambda>ty. fset_of_list (type_tyvars_list ty)) |`| fmran s"
                  and "n |\<in>| X"
    unfolding subst_range_tyvars_fset_def using fmember_ffUnion_iff by metis
  then obtain ty where "ty |\<in>| fmran s" and "n |\<in>| fset_of_list (type_tyvars_list ty)"
    by auto
  then have "ty \<in> fmran' s" and "n \<in> type_tyvars ty"
    by (simp_all add: fmran'_alt_def fset_of_list_elem set_type_tyvars_list)
  then show "n \<in> subst_range_tyvars s"
    unfolding subst_range_tyvars_def by auto
next
  assume "n \<in> subst_range_tyvars s"
  then obtain ty where ty_in: "ty \<in> fmran' s" and n_in: "n \<in> type_tyvars ty"
    unfolding subst_range_tyvars_def by auto
  have "ty |\<in>| fmran s" using ty_in by (simp add: fmran'_alt_def)
  then have "fset_of_list (type_tyvars_list ty)
               |\<in>| (\<lambda>ty. fset_of_list (type_tyvars_list ty)) |`| fmran s"
    by (rule fimageI)
  moreover have "n |\<in>| fset_of_list (type_tyvars_list ty)"
    using n_in by (simp add: fset_of_list_elem set_type_tyvars_list)
  ultimately show "n |\<in>| subst_range_tyvars_fset s"
    unfolding subst_range_tyvars_fset_def using fmember_ffUnion_iff by metis
qed

(* The names a substitution can rewrite (its domain) or introduce (the type
   variables of its range). A capture-avoidance check must keep bound type
   parameters away from BOTH: substituting a binder's name rewrites the
   binder's bound occurrences, and substituting a type that MENTIONS a
   binder's name places a free variable under that binder, where it is
   wrongly captured. *)
definition subst_names :: "TypeSubst \<Rightarrow> string fset" where
  "subst_names s = fmdom s |\<union>| subst_range_tyvars_fset s"

lemma subst_names_member:
  "n |\<in>| subst_names s \<longleftrightarrow> n |\<in>| fmdom s \<or> n \<in> subst_range_tyvars s"
  unfolding subst_names_def by (auto simp: subst_range_tyvars_fset_member)

lemma subst_names_empty [simp]:
  "subst_names fmempty = {||}"
  unfolding subst_names_def subst_range_tyvars_fset_def by simp


(* ========================================================================== *)
(* Composition of substitutions *)
(* ========================================================================== *)

(* Compose two substitutions *)
definition compose_subst :: "TypeSubst \<Rightarrow> TypeSubst \<Rightarrow> TypeSubst" where
  "compose_subst s2 s1 = s2 ++\<^sub>f fmmap (apply_subst s2) s1"

(* Composition of substitutions is correct *)
lemma compose_subst_correct:
  "apply_subst (compose_subst s2 s1) ty = apply_subst s2 (apply_subst s1 ty)"
  by (induction ty; auto simp: compose_subst_def split: option.splits)

(* How lookup works on composed substitution *)
lemma fmlookup_compose_subst:
  "fmlookup (compose_subst s2 s1) n =
   (case fmlookup s1 n of
      Some ty \<Rightarrow> Some (apply_subst s2 ty)
    | None \<Rightarrow> fmlookup s2 n)"
  using compose_subst_def by auto

lemma fmlookup_compose_subst_Some1:
  "fmlookup s1 n = Some ty1 \<Longrightarrow>
   fmlookup (compose_subst s2 s1) n = Some (apply_subst s2 ty1)"
  by (simp add: fmlookup_compose_subst)

lemma fmlookup_compose_subst_None1:
  "fmlookup s1 n = None \<Longrightarrow>
   fmlookup (compose_subst s2 s1) n = fmlookup s2 n"
  by (simp add: fmlookup_compose_subst)

(* The domain of the composed substitution is the union of the two component domains. *)
lemma fmdom_compose_subst:
  "fmdom (compose_subst s2 s1) = fmdom s2 |\<union>| fmdom s1"
proof (rule fset_eqI)
  fix n
  show "n |\<in>| fmdom (compose_subst s2 s1) \<longleftrightarrow> n |\<in>| fmdom s2 |\<union>| fmdom s1"
  proof (cases "fmlookup s1 n")
    case None
    hence "fmlookup (compose_subst s2 s1) n = fmlookup s2 n"
      by (rule fmlookup_compose_subst_None1)
    thus ?thesis using None
      by (auto simp: fmlookup_dom_iff)
  next
    case (Some ty1)
    hence "fmlookup (compose_subst s2 s1) n = Some (apply_subst s2 ty1)"
      by (rule fmlookup_compose_subst_Some1)
    thus ?thesis using Some
      by (auto simp: fmlookup_dom_iff)
  qed
qed

(* The range of the composed substitution *)
lemma compose_subst_range:
  "ty \<in> fmran' (compose_subst s2 s1) \<Longrightarrow>
   ty \<in> fmran' s2 \<or> (\<exists>ty1 \<in> fmran' s1. ty = apply_subst s2 ty1)"
proof -
  assume "ty \<in> fmran' (compose_subst s2 s1)"
  then obtain n where lookup: "fmlookup (compose_subst s2 s1) n = Some ty"
    by (auto simp: fmran'_def)
  show ?thesis
  proof (cases "fmlookup s1 n")
    case None
    hence "fmlookup s2 n = Some ty"
      using lookup by (simp add: fmlookup_compose_subst_None1)
    thus ?thesis by (auto simp: fmran'_def)
  next
    case (Some ty1)
    hence "ty = apply_subst s2 ty1"
      using lookup by (simp add: fmlookup_compose_subst_Some1)
    moreover have "ty1 \<in> fmran' s1" using Some by (auto simp: fmran'_def)
    ultimately show ?thesis by auto
  qed
qed

(* Empty substitution is identity for composition *)
lemma compose_subst_empty_left [simp]:
  "compose_subst fmempty s = s"
  unfolding compose_subst_def
  by (simp add: fmap.map_ident_strong)

lemma compose_subst_empty_right [simp]:
  "compose_subst s fmempty = s"
  unfolding compose_subst_def
  by (simp add: fmap.map_ident_strong)

(* Composition of substitutions is associative *)
lemma compose_subst_assoc:
  "compose_subst s3 (compose_subst s2 s1) = compose_subst (compose_subst s3 s2) s1"
proof (intro fmap_ext)
  fix n
  show "fmlookup (compose_subst s3 (compose_subst s2 s1)) n =
        fmlookup (compose_subst (compose_subst s3 s2) s1) n"
  proof (cases "fmlookup s1 n")
    case None
    \<comment> \<open>LHS: lookup in compose_subst s3 (compose_subst s2 s1)\<close>
    have lhs: "fmlookup (compose_subst s3 (compose_subst s2 s1)) n =
               (case fmlookup s2 n of
                  Some ty \<Rightarrow> Some (apply_subst s3 ty)
                | None \<Rightarrow> fmlookup s3 n)"
      using None by (simp add: fmlookup_compose_subst)
    \<comment> \<open>RHS: lookup in compose_subst (compose_subst s3 s2) s1\<close>
    have rhs: "fmlookup (compose_subst (compose_subst s3 s2) s1) n =
               fmlookup (compose_subst s3 s2) n"
      using None by (simp add: fmlookup_compose_subst)
    have rhs': "fmlookup (compose_subst s3 s2) n =
                (case fmlookup s2 n of
                   Some ty \<Rightarrow> Some (apply_subst s3 ty)
                 | None \<Rightarrow> fmlookup s3 n)"
      by (simp add: fmlookup_compose_subst)
    show ?thesis using lhs rhs rhs' by simp
  next
    case (Some ty1)
    \<comment> \<open>LHS: first lookup in compose_subst s2 s1, then apply s3\<close>
    have step1: "fmlookup (compose_subst s2 s1) n = Some (apply_subst s2 ty1)"
      using Some by (simp add: fmlookup_compose_subst)
    have lhs: "fmlookup (compose_subst s3 (compose_subst s2 s1)) n =
               Some (apply_subst s3 (apply_subst s2 ty1))"
      using step1 by (simp add: fmlookup_compose_subst)
    \<comment> \<open>RHS: lookup in s1, then apply compose_subst s3 s2\<close>
    have rhs: "fmlookup (compose_subst (compose_subst s3 s2) s1) n =
               Some (apply_subst (compose_subst s3 s2) ty1)"
      using Some by (simp add: fmlookup_compose_subst)
    \<comment> \<open>Now show these are equal using compose_subst_correct\<close>
    have eq: "apply_subst s3 (apply_subst s2 ty1) = apply_subst (compose_subst s3 s2) ty1"
      by (simp add: compose_subst_correct)
    show ?thesis using lhs rhs eq by simp
  qed
qed

(* Composition of substitutions preserves "runtime-ness" *)
lemma compose_subst_preserves_runtime:
  assumes "\<forall>ty \<in> fmran' s1. is_runtime_type env ty"
      and "\<forall>ty \<in> fmran' s2. is_runtime_type env ty"
    shows "\<forall>ty \<in> fmran' (compose_subst s2 s1). is_runtime_type env ty"
proof
  fix ty assume "ty \<in> fmran' (compose_subst s2 s1)"
  from compose_subst_range[OF this] show "is_runtime_type env ty"
  proof
    assume "ty \<in> fmran' s2"
    thus ?thesis using assms(2) by blast
  next
    assume "\<exists>ty1 \<in> fmran' s1. ty = apply_subst s2 ty1"
    then obtain ty1 where "ty1 \<in> fmran' s1" and "ty = apply_subst s2 ty1" by auto
    from \<open>ty1 \<in> fmran' s1\<close> assms(1) have "is_runtime_type env ty1" by blast
    thus ?thesis
      unfolding \<open>ty = apply_subst s2 ty1\<close>
    proof (rule apply_subst_preserves_runtime)
      show "ghost_datatypes env \<subseteq> ghost_datatypes env" by (rule subset_refl)
    next
      fix n assume "n |\<in>| TE_RuntimeTypeVars env"
      thus "case fmlookup s2 n of
              Some ty' \<Rightarrow> is_runtime_type env ty'
            | None \<Rightarrow> n |\<in>| TE_RuntimeTypeVars env"
        using assms(2) by (auto split: option.splits intro: fmran'I)
    qed
  qed
qed

(* Composition of substitutions preserves completeness of the range *)
lemma compose_subst_preserves_complete:
  assumes "\<forall>ty \<in> fmran' s1. is_complete_type ty"
      and "\<forall>ty \<in> fmran' s2. is_complete_type ty"
    shows "\<forall>ty \<in> fmran' (compose_subst s2 s1). is_complete_type ty"
proof
  fix ty assume "ty \<in> fmran' (compose_subst s2 s1)"
  from compose_subst_range[OF this] show "is_complete_type ty"
  proof
    assume "ty \<in> fmran' s2"
    thus ?thesis using assms(2) by blast
  next
    assume "\<exists>ty1 \<in> fmran' s1. ty = apply_subst s2 ty1"
    then obtain ty1 where ty1_in: "ty1 \<in> fmran' s1" and eq: "ty = apply_subst s2 ty1" by auto
    from ty1_in assms(1) have "is_complete_type ty1" by blast
    thus ?thesis using eq apply_subst_preserves_complete[OF _ assms(2)] by simp
  qed
qed


(* ========================================================================== *)
(* General fmap helpers about fmap_of_list and zip *)
(* ========================================================================== *)

lemma fmdom_fmap_of_list_zip:
  "length xs = length ys \<Longrightarrow> fset (fmdom (fmap_of_list (zip xs ys))) = set xs"
  by (induction xs ys rule: list_induct2) auto

lemma fmran'_fmupd_notin:
  "k |\<notin>| fmdom m \<Longrightarrow> fmran' (fmupd k v m) = insert v (fmran' m)"
proof (intro set_eqI iffI)
  fix x
  assume notin: "k |\<notin>| fmdom m"
  { assume "x \<in> fmran' (fmupd k v m)"
    then obtain a where "fmlookup (fmupd k v m) a = Some x"
      by (auto simp: fmran'_def)
    then have "x = v \<or> x \<in> fmran' m"
      by (cases "k = a") (auto simp: fmran'_def)
    thus "x \<in> insert v (fmran' m)" by auto
  }
  { assume "x \<in> insert v (fmran' m)"
    then have "x = v \<or> x \<in> fmran' m" by auto
    then show "x \<in> fmran' (fmupd k v m)"
    proof
      assume "x = v"
      thus ?thesis by (auto simp: fmran'_def)
    next
      assume "x \<in> fmran' m"
      then obtain a where lookup: "fmlookup m a = Some x"
        by (auto simp: fmran'_def)
      hence "a \<noteq> k" using notin by (auto dest: fmdomI)
      hence "fmlookup (fmupd k v m) a = Some x" using lookup by simp
      thus ?thesis
        by (simp add: fmran'I)
    qed
  }
qed

(* The range of fmap_of_list (zip xs ys) is exactly set ys when xs has distinct
   keys and the lengths match. Used downstream for substitution-range conditions
   over zip-built substitutions. *)
lemma fmran'_fmap_of_list_zip:
  "length xs = length ys \<Longrightarrow> distinct xs \<Longrightarrow> fmran' (fmap_of_list (zip xs ys)) = set ys"
proof (induction xs ys rule: list_induct2)
  case Nil
  then show ?case by (simp add: fmran'_def)
next
  case (Cons x xs y ys)
  from Cons.prems have x_notin: "x \<notin> set xs" and distinct_xs: "distinct xs" by simp_all
  from x_notin have x_notin_dom: "x |\<notin>| fmdom (fmap_of_list (zip xs ys))"
    using fmdom_fmap_of_list_zip[OF Cons.hyps] by simp
  have "fmran' (fmap_of_list (zip (x # xs) (y # ys))) =
        fmran' (fmupd x y (fmap_of_list (zip xs ys)))"
    by simp
  also have "... = insert y (fmran' (fmap_of_list (zip xs ys)))"
    using x_notin_dom by (rule fmran'_fmupd_notin)
  also have "... = insert y (set ys)"
    using Cons.IH distinct_xs by simp
  finally show ?case by simp
qed

(* A zip-built substitution over complete types has a complete range. No length or
   distinctness condition is needed, since the range is always a subset of the list. *)
lemma fmran'_fmap_of_list_zip_complete:
  assumes "list_all is_complete_type tys"
  shows "\<forall>t \<in> fmran' (fmap_of_list (zip tyvars tys)). is_complete_type t"
proof
  fix t assume "t \<in> fmran' (fmap_of_list (zip tyvars tys))"
  then obtain n where "fmlookup (fmap_of_list (zip tyvars tys)) n = Some t"
    by (auto simp: fmran'_def)
  hence "t \<in> set tys"
    using fmap_of_list_SomeD by (metis in_set_zipE)
  with assms show "is_complete_type t" by (simp add: list_all_iff)
qed


(* ========================================================================== *)
(* Another variant of apply_subst_compose_zip *)
(* ========================================================================== *)

(* A second capture-avoiding composition form, for types that are themselves
   rewritten by the outer substitution: instantiating the binders `vars` with
   the substituted type arguments, on the s-substituted type, agrees with
   instantiating first and substituting after. Unlike
   apply_subst_compose_zip_extra there is no condition on ty's type variables
   at all; instead the binders must avoid s entirely - both its domain (else
   s would rewrite a binder occurrence in ty) and its range's type variables
   (else the instantiation would capture a variable that s introduced).
   Used by the module-level substitution engine (TypeSubstModuleEnv.thy),
   where function signatures and constructor payloads are themselves
   substituted, unlike the callee-env engine (TypeSubstHelpers.thy) which
   keeps them fixed. *)
lemma apply_subst_compose_zip_subst:
  assumes len_eq: "length vars = length tys"
      and vars_dom: "\<And>n. n \<in> set vars \<Longrightarrow> n |\<notin>| fmdom s"
      and vars_rng: "\<And>n. n \<in> set vars \<Longrightarrow> n \<notin> subst_range_tyvars s"
      and distinct_vars: "distinct vars"
  shows "apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) (apply_subst s ty)
       = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) ty)"
proof (induction ty)
  case (CoreTy_Var n)
  show ?case
  proof (cases "n \<in> set vars")
    case True
    then obtain i where i_bound: "i < length vars" and vars_i: "vars ! i = n"
      by (metis in_set_conv_nth)
    with len_eq have i_bound_tys: "i < length tys" by simp
    have lookup_eq: "fmlookup (fmap_of_list (zip vars tys)) n = Some (tys ! i)"
      using i_bound i_bound_tys vars_i distinct_vars
      by (metis fmap_of_list.rep_eq len_eq map_of_zip_nth)
    hence lookup_eq2:
      "fmlookup (fmap_of_list (zip vars (map (apply_subst s) tys))) n
         = Some (apply_subst s (tys ! i))"
      by (simp add: len_eq fmlookup_zip_map)
    from True vars_dom have "fmlookup s n = None" by (simp add: fmdom_notD)
    thus ?thesis using lookup_eq lookup_eq2 by simp
  next
    case False
    from False have not_in_zip: "fmlookup (fmap_of_list (zip vars tys)) n = None"
      by (simp add: fmlookup_of_list len_eq)
    from False have not_in_zip2:
      "fmlookup (fmap_of_list (zip vars (map (apply_subst s) tys))) n = None"
      by (simp add: fmlookup_of_list len_eq)
    show ?thesis
    proof (cases "fmlookup s n")
      case None
      thus ?thesis using not_in_zip not_in_zip2 by simp
    next
      case (Some sn)
      \<comment> \<open>s rewrites n to the range type sn; sn's type variables avoid vars,
          so the zip substitution leaves sn untouched.\<close>
      have "sn \<in> fmran' s" using Some by (rule fmran'I)
      hence "type_tyvars sn \<subseteq> subst_range_tyvars s"
        unfolding subst_range_tyvars_def by auto
      hence "type_tyvars sn \<inter> set vars = {}"
        using vars_rng by auto
      hence "type_tyvars sn
               \<inter> fset (fmdom (fmap_of_list (zip vars (map (apply_subst s) tys)))) = {}"
        using fmdom_fmap_of_list_zip[of vars "map (apply_subst s) tys"] len_eq by simp
      hence "apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) sn = sn"
        by (rule apply_subst_disjoint_id)
      thus ?thesis using Some not_in_zip by simp
    qed
  qed
next
  case (CoreTy_Datatype name tyargs)
  have "\<And>arg. arg \<in> set tyargs \<Longrightarrow>
          apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) (apply_subst s arg)
        = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) arg)"
    using CoreTy_Datatype.IH by blast
  thus ?case by simp
next
  case (CoreTy_Record flds)
  have "\<And>nm t. (nm, t) \<in> set flds \<Longrightarrow>
          apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) (apply_subst s t)
        = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) t)"
    using CoreTy_Record.IH by force
  hence "map (\<lambda>(nm, t). (nm, apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys)))
                                (apply_subst s t))) flds
       = map (\<lambda>(nm, t). (nm, apply_subst s (apply_subst (fmap_of_list (zip vars tys)) t))) flds"
    by (induction flds) auto
  thus ?case by (simp add: case_prod_unfold comp_def)
next
  case (CoreTy_Array elemTy dims)
  thus ?case by simp
qed simp_all

(* The workhorse form of the above, with the binder-avoidance condition
   phrased as subst_names-disjointness - exactly the shape supplied by
   capture_avoiding (CoreModule.thy) / link_modules_capture_avoiding
   (LinkModules.thy). *)
lemma subst_names_avoid_compose:
  assumes len_eq: "length vars = length tys"
      and avoid: "subst_names s |\<inter>| fset_of_list vars = {||}"
      and distinct_vars: "distinct vars"
  shows "apply_subst (fmap_of_list (zip vars (map (apply_subst s) tys))) (apply_subst s ty)
       = apply_subst s (apply_subst (fmap_of_list (zip vars tys)) ty)"
proof -
  have n_avoid: "\<And>n. n \<in> set vars \<Longrightarrow> n |\<notin>| subst_names s"
  proof -
    fix n assume "n \<in> set vars"
    hence "n |\<in>| fset_of_list vars" by (simp add: fset_of_list_elem)
    thus "n |\<notin>| subst_names s" using avoid by auto
  qed
  show ?thesis
  proof (rule apply_subst_compose_zip_subst[OF len_eq _ _ distinct_vars])
    fix n assume "n \<in> set vars"
    thus "n |\<notin>| fmdom s" using n_avoid subst_names_member by metis
  next
    fix n assume "n \<in> set vars"
    thus "n \<notin> subst_range_tyvars s" using n_avoid subst_names_member by metis
  qed
qed


(* ========================================================================== *)
(* Idempotent substitutions                                                   *)
(* ========================================================================== *)

(* We define an "idempotent" substitution as one where no domain variable 
   occurs in any range type. This is strictly stronger than the "applying
   twice = applying once" definition, because it also rules out a redundant
   mapping T \<mapsto> T. *)
definition idempotent_subst :: "TypeSubst \<Rightarrow> bool" where
  "idempotent_subst s \<equiv> subst_range_tyvars s \<inter> fset (fmdom s) = {}"

(* fmempty is trivially idempotent (empty range). *)
lemma idempotent_subst_empty [simp]:
  "idempotent_subst fmempty"
  unfolding idempotent_subst_def subst_range_tyvars_def by simp

(* Applying an idempotent substitution produces a type whose type variables
   avoid the substitution's domain. *)
lemma apply_subst_idem_dom_free:
  assumes "idempotent_subst s"
  shows "type_tyvars (apply_subst s ty) \<inter> fset (fmdom s) = {}"
proof -
  have "type_tyvars (apply_subst s ty) \<subseteq>
        (type_tyvars ty - fset (fmdom s)) \<union> subst_range_tyvars s"
    by (rule apply_subst_tyvars_result)
  moreover have "subst_range_tyvars s \<inter> fset (fmdom s) = {}"
    using assms unfolding idempotent_subst_def .
  ultimately show ?thesis by auto
qed

(* Applying an idempotent substitution twice is the same as applying it once.
   (This is the "other" definition of idempotency.) *)
lemma idempotent_subst_twice:
  assumes "idempotent_subst s"
  shows "apply_subst s (apply_subst s ty) = apply_subst s ty"
  by (simp add: apply_subst_disjoint_id apply_subst_idem_dom_free assms)

(* Note: the converse, "s(s(T)) = s(T) \<Longrightarrow> idempotent_subst s", is true under the
   additional assumption that s has no "self-mappings" (s(T) = T), but the proof
   is a bit tricky so we omit it here. *)

(* Corollary of idempotent_subst_twice: if s maps T to ty, then s has no
   further effect on ty. *)
corollary idempotent_subst_fixes_range:
  assumes "idempotent_subst s"
      and "fmlookup s T = Some ty"
    shows "apply_subst s ty = ty"
proof -
  have "apply_subst s (CoreTy_Var T) = ty"
    using assms(2) by fastforce
  then show ?thesis
    using assms(1) idempotent_subst_twice by blast
qed

end
