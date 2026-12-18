theory CoreKindcheck
  imports CoreSyntax CoreTyEnv CoreTypeProps TypeSubst
begin

(* Defines kind-checking for Core types *)

(* Helper: classify dimensions into categories for uniformity checking *)
datatype DimCategory = DimCat_Unknown | DimCat_Allocatable | DimCat_Fixed

fun dim_category :: "CoreDimension \<Rightarrow> DimCategory" where
  "dim_category CoreDim_Unknown = DimCat_Unknown"
| "dim_category CoreDim_Allocatable = DimCat_Allocatable"
| "dim_category (CoreDim_Fixed _) = DimCat_Fixed"

(* True if there is an allocatable dimension. For well-kinded dimensions
   (array_dims_well_kinded below) this is the same as every dimension being
   allocatable. An array value records this about itself (the flag of
   CV_Array, CoreValue.thy). *)
definition allocatable_dims :: "CoreDimension list \<Rightarrow> bool" where
  "allocatable_dims dims = list_ex (\<lambda>d. d = CoreDim_Allocatable) dims"

(* Helper: check if all dimensions have the same category
   (and that there is at least one dimension) *)
fun dims_uniform :: "CoreDimension list \<Rightarrow> bool" where
  "dims_uniform [] = False"
| "dims_uniform [d] = True"
| "dims_uniform (d1 # d2 # ds) =
    (dim_category d1 = dim_category d2 \<and> dims_uniform (d2 # ds))"

(* Helper: check if a CoreDim_Fixed value is within uint64 range *)
fun dim_in_range :: "CoreDimension \<Rightarrow> bool" where
  "dim_in_range (CoreDim_Fixed n) = int_in_range (int_range Unsigned IntBits_64) n"
| "dim_in_range _ = True"

(* Check if array dimensions are well-kinded:
   - There must be at least one dimension
   - If multiple dimensions, they must all have the same category
   - All Fixed dimensions must be within uint64 range *)
definition array_dims_well_kinded :: "CoreDimension list \<Rightarrow> bool" where
  "array_dims_well_kinded dims \<equiv> dims \<noteq> [] \<and> dims_uniform dims \<and> list_all dim_in_range dims"

(* A non-empty list of identical dimensions is uniform. *)
lemma dims_uniform_cons_replicate: "dims_uniform (d # replicate n d)"
  by (induction n) simp_all

lemma dims_uniform_replicate: "n > 0 \<Longrightarrow> dims_uniform (replicate n d)"
  by (cases n) (simp_all add: dims_uniform_cons_replicate)

(* Replacing every dimension of a well-kinded dimension list by CoreDim_Unknown
   (i.e. forming the incomplete array type T[] / T[,] etc.) keeps it well-kinded. *)
lemma array_dims_well_kinded_replicate_unknown:
  "array_dims_well_kinded dims
   \<Longrightarrow> array_dims_well_kinded (replicate (length dims) CoreDim_Unknown)"
  by (auto simp: array_dims_well_kinded_def dims_uniform_replicate list_all_iff)

(* Definition of well-kindedness *)
fun is_well_kinded :: "CoreTyEnv \<Rightarrow> CoreType \<Rightarrow> bool" where
  "is_well_kinded env (CoreTy_Datatype typeName argTypes) =
    (case fmlookup (TE_Datatypes env) typeName of
       Some numTyVars \<Rightarrow> length argTypes = numTyVars
                         \<and> list_all (is_well_kinded env) argTypes
     | None \<Rightarrow> False)"
| "is_well_kinded env CoreTy_Bool = True"
| "is_well_kinded env (CoreTy_FiniteInt sign bits) = True"
| "is_well_kinded env CoreTy_MathInt = True"
| "is_well_kinded env CoreTy_MathReal = True"
| "is_well_kinded env (CoreTy_Record flds) =
    (distinct (map fst flds) \<and> list_all (is_well_kinded env) (map snd flds))"
| "is_well_kinded env (CoreTy_Array elemTy dims) =
    (is_well_kinded env elemTy \<and> array_dims_well_kinded dims)"
| "is_well_kinded env (CoreTy_Var n) = (n |\<in>| TE_TypeVars env)"
(* Note that in Core, all possible CoreTy_Extern types are considered well-kinded; unlike
   type variables, extern types are self-describing and there is no notion of "which extern
   types are in scope". *)
| "is_well_kinded env (CoreTy_Extern _ _) = True"

(* Integer types are always well-kinded *)
lemma is_integer_type_well_kinded:
  "is_integer_type ty \<Longrightarrow> is_well_kinded env ty"
  by (cases ty) auto

(* Numeric types are always well-kinded *)
lemma is_numeric_type_well_kinded:
  "is_numeric_type ty \<Longrightarrow> is_well_kinded env ty"
  by (cases ty) auto

(* A list of type variables (as types) is well-kinded, provided the variables are all in scope. *)
lemma list_all_tyvar_is_well_kinded:
  assumes "\<forall>n \<in> set nums. n |\<in>| TE_TypeVars env"
  shows "list_all (is_well_kinded env) (map CoreTy_Var nums)"
  using assms by (induction nums) auto

(* If ty is well-kinded in an env, then every type variable in ty is in the env's
   TE_TypeVars. *)
lemma is_well_kinded_type_tyvars_subset:
  assumes "is_well_kinded env ty"
  shows "type_tyvars ty \<subseteq> fset (TE_TypeVars env)"
using assms proof (induction ty)
  case (CoreTy_Datatype name argTypes)
  from CoreTy_Datatype.prems obtain numTyVars where
    "fmlookup (TE_Datatypes env) name = Some numTyVars"
    "length argTypes = numTyVars"
    and args_wk: "list_all (is_well_kinded env) argTypes"
    by (auto split: option.splits)
  show ?case
  proof
    fix x assume "x \<in> type_tyvars (CoreTy_Datatype name argTypes)"
    then obtain arg where arg_in: "arg \<in> set argTypes" and x_in: "x \<in> type_tyvars arg" by auto
    from arg_in args_wk have "is_well_kinded env arg" by (simp add: list_all_iff)
    with CoreTy_Datatype.IH arg_in x_in show "x \<in> fset (TE_TypeVars env)" by blast
  qed
next
  case (CoreTy_Record flds)
  from CoreTy_Record.prems have flds_wk: "\<forall>(nm, ty) \<in> set flds. is_well_kinded env ty"
    by (auto simp: list_all_iff)
  show ?case
  proof
    fix x assume "x \<in> type_tyvars (CoreTy_Record flds)"
    then obtain nm ty where nm_ty_in: "(nm, ty) \<in> set flds" and x_in: "x \<in> type_tyvars ty"
      by auto
    from nm_ty_in flds_wk have ty_wk: "is_well_kinded env ty" by blast
    from CoreTy_Record.IH[OF nm_ty_in] ty_wk x_in
    show "x \<in> fset (TE_TypeVars env)"
      by (simp add: subsetD)
  qed
next
  case (CoreTy_Array elemTy dims)
  thus ?case by auto
next
  case (CoreTy_Var n)
  thus ?case by force
qed simp_all

(* A well-kinded type mentions only declared datatypes. *)
lemma is_well_kinded_type_datatypes_subset:
  assumes "is_well_kinded env ty"
  shows "type_datatypes ty \<subseteq> fset (fmdom (TE_Datatypes env))"
  using assms
proof (induction ty)
  case (CoreTy_Datatype name argTypes)
  from CoreTy_Datatype.prems obtain n where
      lk: "fmlookup (TE_Datatypes env) name = Some n"
      and args_wk: "list_all (is_well_kinded env) argTypes"
    by (auto split: option.splits)
  have "name \<in> fset (fmdom (TE_Datatypes env))"
    using fmdomI[OF lk] by simp
  moreover have "\<And>arg. arg \<in> set argTypes
                   \<Longrightarrow> type_datatypes arg \<subseteq> fset (fmdom (TE_Datatypes env))"
    using CoreTy_Datatype.IH args_wk unfolding list_all_iff by blast
  ultimately show ?case by auto
next
  case (CoreTy_Record flds)
  have wk: "\<And>fld. fld \<in> set flds \<Longrightarrow> is_well_kinded env (snd fld)"
    using CoreTy_Record.prems by (auto simp: list_all_iff)
  have "\<And>fld. fld \<in> set flds
          \<Longrightarrow> type_datatypes (snd fld) \<subseteq> fset (fmdom (TE_Datatypes env))"
    using CoreTy_Record.IH wk by (simp add: snds.intros)
  then show ?case by (auto simp: comp_def)
qed auto

(* Adding type variables to the environment preserves well-kindedness.
   The TE_RuntimeTypeVars field may also be extended at the same time; is_well_kinded
   doesn't depend on it, but the combined form is convenient for callers. *)
lemma is_well_kinded_extend_tyvars:
  assumes "is_well_kinded env ty"
  shows "is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| extraTV,
                                TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| extraRT \<rparr>) ty"
using assms proof (induction ty)
  case (CoreTy_Datatype name argTypes)
  then obtain numTyVars where
    dt_lookup: "fmlookup (TE_Datatypes env) name = Some numTyVars" and
    len_eq: "length argTypes = numTyVars" and
    args_wk: "list_all (is_well_kinded env) argTypes"
    by (auto split: option.splits)
  have args_wk_ext: "list_all (is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| extraTV,
                                                     TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| extraRT \<rparr>)) argTypes"
    using CoreTy_Datatype.IH args_wk by (simp add: list_all_iff)
  thus ?case using dt_lookup len_eq by simp
next
  case (CoreTy_Record flds)
  have "\<And>a b. (a, b) \<in> set flds \<Longrightarrow>
              is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| extraTV,
                                     TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| extraRT \<rparr>) b"
  proof -
    fix a b assume mem: "(a, b) \<in> set flds"
    from mem CoreTy_Record.prems have "is_well_kinded env b"
      by (auto simp: list_all_iff)
    with CoreTy_Record.IH[OF mem] show "is_well_kinded (env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| extraTV,
                                                              TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>| extraRT \<rparr>) b"
      by (simp add: snds.intros)
  qed
  thus ?case using CoreTy_Record.prems by (auto simp: list_all_iff)
next
  case (CoreTy_Array elemTy dims)
  thus ?case by auto
next
  case (CoreTy_Var n)
  thus ?case by simp
qed (simp_all)


(* is_well_kinded only depends on TE_TypeVars and TE_Datatypes.
   Changing other fields of the environment (e.g. TE_LocalVars, TE_GlobalVars, TE_GhostLocals)
   does not affect well-kindedness. *)
lemma is_well_kinded_cong_env:
  assumes "TE_TypeVars env' = TE_TypeVars env"
    and "TE_Datatypes env' = TE_Datatypes env"
  shows "is_well_kinded env' ty = is_well_kinded env ty"
using assms proof (induction ty)
  case (CoreTy_Datatype name argTypes)
  hence IH: "\<And>x. x \<in> set argTypes \<Longrightarrow> is_well_kinded env' x = is_well_kinded env x" by simp
  hence "list_all (is_well_kinded env') argTypes = list_all (is_well_kinded env) argTypes"
    by (induction argTypes) auto
  then show ?case using CoreTy_Datatype.prems by (auto split: option.splits)
next
  case (CoreTy_Record flds)
  hence IH: "\<And>x. x \<in> snd ` set flds \<Longrightarrow> is_well_kinded env' x = is_well_kinded env x" by auto
  hence "list_all (is_well_kinded env') (map snd flds) = list_all (is_well_kinded env) (map snd flds)"
    by (induction flds) auto
  then show ?case by auto
next
  case (CoreTy_Array elemTy dims)
  then show ?case by auto
qed auto

(* For ground types, is_well_kinded doesn't consult TE_TypeVars at all — the
   CoreTy_Var case is unreachable. So changing that field is irrelevant.
   Only TE_Datatypes still matters. *)
lemma is_well_kinded_ground_cong_env:
  assumes ground: "type_tyvars ty = {}"
      and dt_eq:  "TE_Datatypes env' = TE_Datatypes env"
  shows "is_well_kinded env' ty = is_well_kinded env ty"
using ground proof (induction ty)
  case (CoreTy_Datatype name argTypes)
  from CoreTy_Datatype.prems have args_ground: "\<forall>t \<in> set argTypes. type_tyvars t = {}"
    by auto
  have IH: "\<And>t. t \<in> set argTypes \<Longrightarrow> is_well_kinded env' t = is_well_kinded env t"
    using CoreTy_Datatype.IH args_ground by auto
  hence "list_all (is_well_kinded env') argTypes = list_all (is_well_kinded env) argTypes"
    by (induction argTypes) auto
  thus ?case using dt_eq by (auto split: option.splits)
next
  case (CoreTy_Record flds)
  from CoreTy_Record.prems have flds_ground: "\<forall>(nm, t) \<in> set flds. type_tyvars t = {}"
    by (auto simp: case_prod_beta)
  have IH: "\<And>t. t \<in> snd ` set flds \<Longrightarrow> is_well_kinded env' t = is_well_kinded env t"
    using CoreTy_Record.IH flds_ground by auto
  hence "list_all (is_well_kinded env') (map snd flds) = list_all (is_well_kinded env) (map snd flds)"
    by (induction flds) auto
  thus ?case by auto
next
  case (CoreTy_Array elemTy dims) thus ?case by auto
next
  case (CoreTy_Var n) thus ?case by simp
qed auto

lemma is_well_kinded_TE_ConstLocals_irrelevant [simp]:
  "is_well_kinded (env \<lparr> TE_ConstLocals := c \<rparr>) ty = is_well_kinded env ty"
  using is_well_kinded_cong_env[of "env \<lparr> TE_ConstLocals := c \<rparr>" env] by simp

(* If ty is well-kinded in one env, and every type variable of ty is in scope in a
   second env (with the same TE_Datatypes), then ty is well-kinded in the second env. *)
lemma is_well_kinded_transfer:
  assumes wk: "is_well_kinded env1 ty"
    and mvs_in_env2: "type_tyvars ty \<subseteq> fset (TE_TypeVars env2)"
    and dt_eq: "TE_Datatypes env2 = TE_Datatypes env1"
  shows "is_well_kinded env2 ty"
  using wk mvs_in_env2 dt_eq
proof (induction ty)
  case (CoreTy_Datatype name argTypes)
  from CoreTy_Datatype.prems(1) obtain numTyVars where
    dt_lookup: "fmlookup (TE_Datatypes env1) name = Some numTyVars" and
    len_eq: "length argTypes = numTyVars" and
    args_wk: "list_all (is_well_kinded env1) argTypes"
    by (auto split: option.splits)
  from CoreTy_Datatype.prems(2) have
    args_tyvars: "\<And>arg. arg \<in> set argTypes \<Longrightarrow> type_tyvars arg \<subseteq> fset (TE_TypeVars env2)"
    by auto
  have args_wk': "list_all (is_well_kinded env2) argTypes"
    using CoreTy_Datatype.IH args_wk args_tyvars CoreTy_Datatype.prems(3)
    by (induction argTypes) (auto simp: list_all_iff)
  show ?case using dt_lookup len_eq args_wk' CoreTy_Datatype.prems(3) by simp
next
  case (CoreTy_Record flds)
  from CoreTy_Record.prems(1) have flds_wk: "list_all (is_well_kinded env1) (map snd flds)"
    by simp
  have "\<And>nm ty. (nm, ty) \<in> set flds \<Longrightarrow> is_well_kinded env2 ty"
  proof -
    fix nm ty assume mem: "(nm, ty) \<in> set flds"
    from mem flds_wk have ty_wk: "is_well_kinded env1 ty" by (auto simp: list_all_iff)
    have ty_tyvars: "type_tyvars ty \<subseteq> fset (TE_TypeVars env2)"
      using mem CoreTy_Record.prems(2) by force
    show "is_well_kinded env2 ty"
      using CoreTy_Record.IH dt_eq mem ty_tyvars ty_wk by auto
  qed
  thus ?case using CoreTy_Record.prems(1) by (auto simp: list_all_iff)
next
  case (CoreTy_Array elemTy dims)
  thus ?case by auto
next
  case (CoreTy_Var n)
  thus ?case by (auto simp: fset_of_list_elem)
qed simp_all

(* This predicate says that all types in the range of a TypeSubst are well-kinded. *)
definition typesubst_well_kinded :: "CoreTyEnv \<Rightarrow> TypeSubst \<Rightarrow> bool" where 
  "typesubst_well_kinded env subst =
    (\<forall>n ty. fmlookup subst n = Some ty \<longrightarrow> is_well_kinded env ty)"

(* Substitutions built from zip (on a list of well-kinded types) satisfy the above predicate. *)
lemma typesubst_well_kinded_from_zip:
  assumes "list_all (is_well_kinded env) tys"
  shows "typesubst_well_kinded env (fmap_of_list (zip tyvars tys))"
  unfolding typesubst_well_kinded_def
proof (intro allI impI)
  fix n ty
  assume "fmlookup (fmap_of_list (zip tyvars tys)) n = Some ty"
  then have "(n, ty) \<in> set (zip tyvars tys)"
    by (simp add: fmap_of_list_SomeD)
  then have "ty \<in> set tys"
    by (metis in_set_zipE)
  thus "is_well_kinded env ty"
    using assms by (simp add: list_all_iff)
qed

(* This predicate says that all types in the range of a TypeSubst are complete. *)
definition typesubst_complete :: "TypeSubst \<Rightarrow> bool" where
  "typesubst_complete subst = (\<forall>ty \<in> fmran' subst. is_complete_type ty)"

lemma typesubst_complete_empty [simp]:
  "typesubst_complete fmempty"
  unfolding typesubst_complete_def by auto

lemma typesubst_complete_lookup:
  "typesubst_complete subst \<Longrightarrow> fmlookup subst n = Some ty \<Longrightarrow> is_complete_type ty"
  unfolding typesubst_complete_def by (auto intro: fmran'I)

(* Substitution of well-kinded types preserves well-kindedness.
   The source env (where ty lives) and target env (where the result lives) may differ:
   the substitution must map every type variable in src that is not also in tgt to a
   type well-kinded in tgt, and any type variables left over must still be in tgt. *)
(* See also: apply_subst_preserves_runtime in TypeSubst.thy. *)
lemma apply_subst_preserves_well_kinded:
  assumes "is_well_kinded src ty"
    and "TE_Datatypes tgt = TE_Datatypes src"
    and "\<And>n. n |\<in>| TE_TypeVars src \<Longrightarrow>
             (case fmlookup subst n of
                Some ty' \<Rightarrow> is_well_kinded tgt ty'
              | None \<Rightarrow> n |\<in>| TE_TypeVars tgt)"
  shows "is_well_kinded tgt (apply_subst subst ty)"
using assms proof (induction ty)
  case (CoreTy_Datatype name tyargs)
  then obtain numTyVars where
    dt_lookup: "fmlookup (TE_Datatypes src) name = Some numTyVars" and
    len_eq: "length tyargs = numTyVars" and
    args_wk: "list_all (is_well_kinded src) tyargs"
    by (auto split: option.splits)
  have "list_all (is_well_kinded tgt) (map (apply_subst subst) tyargs)"
    using CoreTy_Datatype.IH args_wk CoreTy_Datatype.prems(2,3)
    by (simp add: list_all_iff)
  thus ?case using dt_lookup len_eq CoreTy_Datatype.prems(2) by simp
next
  case (CoreTy_Record flds)
  have "list_all (is_well_kinded src) (map snd flds)"
    using CoreTy_Record.prems(1) by simp
  hence "list_all (is_well_kinded tgt) (map (apply_subst subst \<circ> snd) flds)"
    using CoreTy_Record.IH CoreTy_Record.prems(2,3)
    by (simp add: comp_def list.pred_map list.pred_mono_strong snds.intros)
  moreover have "map (apply_subst subst \<circ> snd) flds =
                 map (snd \<circ> (\<lambda>(name, ty). (name, apply_subst subst ty))) flds"
    by (simp add: comp_def case_prod_beta)
  moreover have "map (fst \<circ> (\<lambda>(name, ty). (name, apply_subst subst ty))) flds = map fst flds"
    by (simp add: comp_def case_prod_beta)
  ultimately show ?case using CoreTy_Record.prems(1)
    by (metis apply_subst.simps(6) is_well_kinded.simps(6) list.map_comp)
next
  case (CoreTy_Var n)
  from CoreTy_Var.prems(1) have n_in_src: "n |\<in>| TE_TypeVars src" by simp
  show ?case
  proof (cases "fmlookup subst n")
    case None
    from CoreTy_Var.prems(3)[OF n_in_src] None have "n |\<in>| TE_TypeVars tgt" by simp
    thus ?thesis using None by simp
  next
    case (Some ty)
    from CoreTy_Var.prems(3)[OF n_in_src] Some have "is_well_kinded tgt ty" by simp
    thus ?thesis using Some by simp
  qed
qed (simp_all)

(* Specialization lemma. Take a type that is well-kinded in env, but with its TypeVars replaced
   by the module's abstract types together with a list of type parameters. Substitute each type
   parameter with a type well-kinded in env (via a fully-populated zip substitution). Then the
   result is well-kinded in env itself. This is the "call-site specialization" pattern for
   polymorphic functions and datatypes. The abstract types (TE_AbstractTypes env) stay in scope
   after substitution because they are already in TE_TypeVars env. *)
lemma apply_subst_specializes_well_kinded:
  assumes src_wk: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars \<rparr>) ty"
    and tys_wk: "list_all (is_well_kinded env) tys"
    and len_eq: "length tyvars = length tys"
    and abs_sub: "TE_AbstractTypes env |\<subseteq>| TE_TypeVars env"
  shows "is_well_kinded env (apply_subst (fmap_of_list (zip tyvars tys)) ty)"
proof (rule apply_subst_preserves_well_kinded[OF src_wk])
  show "TE_Datatypes env = TE_Datatypes (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars \<rparr>)"
    by simp
next
  fix n assume "n |\<in>| TE_TypeVars (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars \<rparr>)"
  hence n_in: "n |\<in>| TE_AbstractTypes env \<or> n \<in> set tyvars"
    by (simp add: fset_of_list.rep_eq)
  show "case fmlookup (fmap_of_list (zip tyvars tys)) n of
          Some ty' \<Rightarrow> is_well_kinded env ty'
        | None \<Rightarrow> n |\<in>| TE_TypeVars env"
  proof (cases "fmlookup (fmap_of_list (zip tyvars tys)) n")
    case None
    \<comment> \<open>n is not a substituted type parameter, so it must be an abstract type, which is
        in TE_TypeVars env. \<close>
    hence "n \<notin> fst ` set (zip tyvars tys)"
      by (simp add: fmap_of_list.rep_eq map_of_eq_None_iff)
    hence "n \<notin> set tyvars" using len_eq by (meson map_of_eq_None_iff map_of_zip_is_None)
    with n_in have "n |\<in>| TE_AbstractTypes env" by simp
    with abs_sub have "n |\<in>| TE_TypeVars env" by blast
    thus ?thesis using None by simp
  next
    case (Some ty')
    hence "ty' \<in> set tys"
      using fmap_of_list_SomeD by (metis in_set_zipE)
    with tys_wk have "is_well_kinded env ty'" by (simp add: list_all_iff)
    with Some show ?thesis by simp
  qed
qed

(* Composition of substitutions preserves well-kindedness *)
(* See also: compose_subst_preserves_runtime in TypeSubst.thy *)
lemma compose_subst_preserves_well_kinded:
  assumes "\<forall>ty \<in> fmran' s1. is_well_kinded env ty"
      and "\<forall>ty \<in> fmran' s2. is_well_kinded env ty"
    shows "\<forall>ty \<in> fmran' (compose_subst s2 s1). is_well_kinded env ty"
proof
  fix ty assume "ty \<in> fmran' (compose_subst s2 s1)"
  from compose_subst_range[OF this] show "is_well_kinded env ty"
  proof
    assume "ty \<in> fmran' s2"
    thus ?thesis using assms(2) by blast
  next
    assume "\<exists>ty1 \<in> fmran' s1. ty = apply_subst s2 ty1"
    then obtain ty1 where ty1_in: "ty1 \<in> fmran' s1" and ty_eq: "ty = apply_subst s2 ty1" by auto
    from ty1_in assms(1) have ty1_wk: "is_well_kinded env ty1" by blast
    have "is_well_kinded env (apply_subst s2 ty1)"
    proof (rule apply_subst_preserves_well_kinded[OF ty1_wk])
      show "TE_Datatypes env = TE_Datatypes env" by simp
    next
      fix n assume n_in: "n |\<in>| TE_TypeVars env"
      show "case fmlookup s2 n of
              Some ty' \<Rightarrow> is_well_kinded env ty'
            | None \<Rightarrow> n |\<in>| TE_TypeVars env"
        using n_in assms(2) by (auto simp: fmran'I split: option.splits)
    qed
    thus ?thesis using ty_eq by simp
  qed
qed

end
