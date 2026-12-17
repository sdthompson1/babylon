theory LinkModules
  imports CoreModule MergeAllSubsts CoreAllocLevel SubstAbsorption FirstCtorCycle
begin

(* The **link_modules** function merges a list of CoreModules into a single
   CoreModule. This is the linking step of separate compilation: each module
   carries its own declarations (CM_TyEnv), definitions (CM_GlobalVars,
   CM_Functions) and abstract-type resolutions (CM_TypeSubst), and linking
   combines them all, in one pass over the whole list.

   The semantics is "multiple definition is an error": it is a LinkConflict
   for the same name to be declared/defined by two of the input modules.
   Concretely:

   - CM_TypeSubst: the inputs' substitutions are combined by merge_all_substs
     (MergeAllSubsts.thy), which fails with LinkConflict if an abstract type
     is defined by two inputs, or LinkCycle if the combined definitions are
     cyclic; on success it returns the idempotent closure of their union.

   - The seven finite-map declaration/definition families (TE_GlobalVars,
     TE_Functions, TE_Datatypes, TE_DataCtors, TE_DataCtorsByType on the
     type environment; CM_GlobalVars, CM_Functions on the module) are each
     combined by disjoint union across the inputs (fmdisjoint_list /
     fmlist_union, util/FmapDisjointUnion.thy), failing with LinkConflict on
     a shared key.

   - The type-variable fields (TE_TypeVars, TE_RuntimeTypeVars,
     TE_AbstractAllocLevels) are combined by union, minus the domain of the
     merged substitution: an abstract type that has been given a definition is
     recorded in the substitution and removed from the in-scope type variables.
     (Linking performs NO substitution into types or terms; that is
     normalize_module's job, applied to the linked result later.)
      - If an abstract type is declared in more than one input, that is a
        LinkConflict, and is detected by checking that the TE_AbstractTypes sets
        from all the inputs are pairwise disjoint (recall that TE_AbstractTypes
        is an abbreviation for the domain of TE_AbstractAllocLevels).
      - In inputs satisfying core_module_invariant, TE_TypeVars equals
        TE_AbstractTypes and is a superset of TE_RuntimeTypeVars, so this check
        implies that those other sets were disjoint (in the inputs) as well.

   - The "current scope" fields of the result's type environment are inert,
     holding the module-level conventional values (no locals, no proof goal,
     return type CoreTy_Record [], non-ghost). Modules satisfying
     core_module_invariant carry exactly these values, so nothing is lost on
     such inputs.

   Additionally, linking checks capture-avoidance (LinkCapture on failure):
   no name TOUCHED by any input's CM_TypeSubst - a domain entry, or a type
   variable occurring in a resolution (subst_names, TypeSubst.thy) - may
   coincide with a bound type parameter (an FI_TyArgs entry or a data
   constructor's type-variable list) of any input.

   Linking also checks the runtime-resolution condition (LinkGhostResolution on
   failure): once the merged substitution \<sigma> is known, every resolved name that
   some input declared as a runtime abstract type (n |\<in>| TE_RuntimeTypeVars)
   must be resolved to a runtime type.

   Linking also checks the alloc-level condition (LinkAllocLevel on failure):
   if some input declares a name T to be an abstract type with level L, then
   the type that T resolves to must have alloc level \<le> L. This is checked by
   link_alloc_ok (with a separate executable version, link_alloc_ok_code).

   Linking also checks first-constructor acyclicity (LinkFirstCtorCycle on
   failure): in the normalized result, no datatype may be mentioned in the
   payload type of its own first constructor, directly or through the first
   constructors of other datatypes (tyenv_first_ctor_acyclic,
   FirstCtorAcyclic.thy). The inputs can each satisfy this while their link
   does not, because resolving an abstract type adds dependencies. This is
   checked by link_first_ctor_ok (executable version: link_first_ctor_ok_code).

   link_modules is **executable**. Its behaviour on success is specified by:

     link_modules_Inr_iff:
       link_modules ms = Inr m \<longleftrightarrow>
         link_fields_disjoint ms
         \<and> link_capture_ok ms
         \<and> (\<exists>\<sigma>. merge_all_substs (map CM_TypeSubst ms) = Inr \<sigma>
               \<and> link_runtime_ok ms \<sigma>
               \<and> link_alloc_ok ms \<sigma>
               \<and> link_first_ctor_ok ms \<sigma>
               \<and> m = link_result ms \<sigma>)

   (and link_modules_Inr_iff_closure, the same statement with merge_all_substs
   replaced by its own declarative characterization). We also prove:

    - link_modules_idempotent_subst, link_modules_capture_avoiding,
      link_modules_tyvars_fresh: a successful link's result satisfies the
      CoreModule invariants: idempotent CM_TypeSubst, capture_avoiding and
      module_tyvars_fresh).

    - link_modules_perm: the result is insensitive to the order of the input list
      (both orderings succeed with the same module, or both fail) - permutation-
      invariance, NOT de-duplication: link_modules [m, m] is a multiple-definition
      error for any non-empty m.

    - link_modules_singleton: link_modules [m] = Inr m, under the standing
      module invariant (core_module_invariant, CoreModule.thy) and
      first-constructor acyclicity of the normalized m.

   Note the raw result of link_modules is generally NOT independently
   well-kinded - its types may still mention abstract names that linking has
   removed from TE_TypeVars. Only normalize_module of the result is. *)


(* ========================================================================== *)
(* The union of a list of finite sets                                         *)
(* ========================================================================== *)

(* Unlike the finite-map case (fmlist_union) there is no disjointness
   requirement here: fset union is unconditionally order-independent. *)
definition funion_list :: "'a fset list \<Rightarrow> 'a fset" where
  "funion_list xs = foldr (|\<union>|) xs {||}"

lemma funion_list_Nil [simp]:
  "funion_list [] = {||}"
  unfolding funion_list_def by simp

lemma funion_list_Cons [simp]:
  "funion_list (x # xs) = x |\<union>| funion_list xs"
  unfolding funion_list_def by simp

(* Membership in the union is membership in some element - a property of the
   set of elements, with no reference to their order. *)
lemma funion_list_member:
  "x |\<in>| funion_list xs \<longleftrightarrow> (\<exists>s \<in> set xs. x |\<in>| s)"
  by (induction xs) auto

lemma funion_list_singleton [simp]:
  "funion_list [x] = x"
proof (rule fset_eqI)
  fix a
  show "a |\<in>| funion_list [x] \<longleftrightarrow> a |\<in>| x"
    by (simp add: funion_list_member)
qed

(* Hence the union depends only on the set of inputs. *)
lemma funion_list_set_cong:
  assumes "set xs = set ys"
  shows "funion_list xs = funion_list ys"
proof (rule fset_eqI)
  fix x
  show "x |\<in>| funion_list xs \<longleftrightarrow> x |\<in>| funion_list ys"
    using funion_list_member assms by metis
qed


(* ========================================================================== *)
(* Multiset/set congruences for mapped lists                                  *)
(*                                                                            *)
(* link_modules operates on per-field projections (map f ms) of the input     *)
(* module list. These lemmas transport a permutation (multiset equality) of   *)
(* the module list to each projection, feeding the mset_cong lemmas of        *)
(* util/FmapDisjointUnion.thy and merge_all_substs_perm.                      *)
(* ========================================================================== *)

lemma mset_map_perm_cong:
  assumes "mset xs = mset ys"
  shows "mset (map f xs) = mset (map f ys)"
  using assms by (metis mset_map)

lemma set_map_perm_cong:
  assumes "mset xs = mset ys"
  shows "set (map f xs) = set (map f ys)"
  using mset_map_perm_cong[OF assms] by (rule mset_eq_setD)

(* Under a permutation, the disjoint union of a projected family is unchanged
   (given disjointness, which makes the union order-immaterial)... *)
lemma fmlist_union_map_cong:
  assumes "mset ms = mset ms'"
      and "fmdisjoint_list (map f ms)"
  shows "fmlist_union (map f ms) = fmlist_union (map f ms')"
  using fmlist_union_mset_cong[OF mset_map_perm_cong[OF assms(1)] assms(2)] .

(* ...and so is the plain fset union of a projected family (unconditionally). *)
lemma funion_list_map_cong:
  assumes "mset ms = mset ms'"
  shows "funion_list (map f ms) = funion_list (map f ms')"
  using funion_list_set_cong[OF set_map_perm_cong[OF assms]] .


(* ========================================================================== *)
(* Disjointness of the declaration/definition families                       *)
(* ========================================================================== *)

(* The seven finite-map families that linking unions across the input modules:
   five declaration maps of the type environment, and the two definition maps
   of the module itself. A name in two inputs' domains is a multiple-definition
   error, decided on names alone.

   (No disjointness-checks are needed for TE_TypeVars and TE_RuntimeTypeVars: their
   disjointness is implied by the disjointness of TE_AbstractAllocLevels.) *)
definition link_fields_disjoint :: "CoreModule list \<Rightarrow> bool" where
  "link_fields_disjoint ms \<equiv>
       fmdisjoint_list (map (\<lambda>x. TE_GlobalVars (CM_TyEnv x)) ms)
     \<and> fmdisjoint_list (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms)
     \<and> fmdisjoint_list (map (\<lambda>x. TE_Datatypes (CM_TyEnv x)) ms)
     \<and> fmdisjoint_list (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms)
     \<and> fmdisjoint_list (map (\<lambda>x. TE_DataCtorsByType (CM_TyEnv x)) ms)
     \<and> fmdisjoint_list (map CM_GlobalVars ms)
     \<and> fmdisjoint_list (map CM_Functions ms)
     \<and> fmdisjoint_list (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms)"

(* Disjointness of every family depends only on the multiset of inputs. *)
lemma link_fields_disjoint_mset_cong:
  assumes m: "mset ms = mset ms'"
  shows "link_fields_disjoint ms = link_fields_disjoint ms'"
  unfolding link_fields_disjoint_def
  by (simp add: fmdisjoint_list_mset_cong[OF mset_map_perm_cong[OF m]])

(* The multiply-defined names, for the LinkConflict payload: the duplicate keys
   of each family, concatenated. Purely diagnostic (no theorem depends on its
   value). remdups because the same name can conflict in more than one family
   (e.g. a global constant defined by two modules conflicts in both
   TE_GlobalVars and CM_GlobalVars). *)
definition link_conflict_names :: "CoreModule list \<Rightarrow> string list" where
  "link_conflict_names ms =
     remdups
       (fmdup_keys (map (\<lambda>x. TE_GlobalVars (CM_TyEnv x)) ms)
      @ fmdup_keys (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms)
      @ fmdup_keys (map (\<lambda>x. TE_Datatypes (CM_TyEnv x)) ms)
      @ fmdup_keys (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms)
      @ fmdup_keys (map (\<lambda>x. TE_DataCtorsByType (CM_TyEnv x)) ms)
      @ fmdup_keys (map CM_GlobalVars ms)
      @ fmdup_keys (map CM_Functions ms)
      @ fmdup_keys (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms))"


(* ========================================================================== *)
(* The capture-avoidance check                                                *)
(* ========================================================================== *)

(* The union's domain is the union of the domains (no disjointness needed). *)
lemma fmdom_fmlist_union:
  "fmdom (fmlist_union ss) = funion_list (map fmdom ss)"
  by (induction ss) (simp_all add: fmlist_union_Cons)

(* The bound type-parameter names of a module: the FI_TyArgs of every declared
   function and the type-variable list of every data constructor. These names
   are binders - they appear in no linked map's domain, so the
   multiple-definition check never sees them. *)
definition module_bound_tyvars :: "CoreModule \<Rightarrow> string fset" where
  "module_bound_tyvars x =
     ffUnion ((\<lambda>info. fset_of_list (FI_TyArgs info)) |`| fmran (TE_Functions (CM_TyEnv x)))
     |\<union>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars) |`| fmran (TE_DataCtors (CM_TyEnv x)))"

lemma module_bound_tyvars_fun:
  assumes lk: "fmlookup (TE_Functions (CM_TyEnv x)) name = Some info"
      and n_in: "n \<in> set (FI_TyArgs info)"
  shows "n |\<in>| module_bound_tyvars x"
proof -
  have "info |\<in>| fmran (TE_Functions (CM_TyEnv x))"
    using lk by (rule fmranI)
  then have "fset_of_list (FI_TyArgs info)
               |\<in>| (\<lambda>info. fset_of_list (FI_TyArgs info)) |`| fmran (TE_Functions (CM_TyEnv x))"
    by (rule fimageI)
  moreover have "n |\<in>| fset_of_list (FI_TyArgs info)"
    using n_in by (simp add: fset_of_list_elem)
  ultimately show ?thesis
    unfolding module_bound_tyvars_def
    using fmember_ffUnion_iff by force
qed

lemma module_bound_tyvars_ctor:
  assumes lk: "fmlookup (TE_DataCtors (CM_TyEnv x)) ctorName = Some (dtName, tyVars, payload)"
      and n_in: "n \<in> set tyVars"
  shows "n |\<in>| module_bound_tyvars x"
proof -
  have "(dtName, tyVars, payload) |\<in>| fmran (TE_DataCtors (CM_TyEnv x))"
    using lk by (rule fmranI)
  then have "fset_of_list tyVars
               |\<in>| (\<lambda>(_, tyVars, _). fset_of_list tyVars) |`| fmran (TE_DataCtors (CM_TyEnv x))"
    using fimageI[of "(dtName, tyVars, payload)" _ "\<lambda>(_, tyVars, _). fset_of_list tyVars"]
    by simp
  moreover have "n |\<in>| fset_of_list tyVars"
    using n_in by (simp add: fset_of_list_elem)
  ultimately show ?thesis
    unfolding module_bound_tyvars_def
    using fmember_ffUnion_iff by force
qed

(* Elimination form: a bound tyvar comes from some function's FI_TyArgs or
   some constructor's type-variable list. *)
lemma module_bound_tyvars_E:
  assumes "n |\<in>| module_bound_tyvars x"
  shows "(\<exists>name info. fmlookup (TE_Functions (CM_TyEnv x)) name = Some info
                      \<and> n \<in> set (FI_TyArgs info))
       \<or> (\<exists>ctorName dtName tyVars payload.
            fmlookup (TE_DataCtors (CM_TyEnv x)) ctorName = Some (dtName, tyVars, payload)
            \<and> n \<in> set tyVars)"
proof -
  from assms consider
      (fn) "n |\<in>| ffUnion ((\<lambda>info. fset_of_list (FI_TyArgs info))
                            |`| fmran (TE_Functions (CM_TyEnv x)))"
    | (ct) "n |\<in>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars)
                            |`| fmran (TE_DataCtors (CM_TyEnv x)))"
    unfolding module_bound_tyvars_def by auto
  then show ?thesis
  proof cases
    case fn
    then obtain X where
      X_in: "X |\<in>| (\<lambda>info. fset_of_list (FI_TyArgs info)) |`| fmran (TE_Functions (CM_TyEnv x))" and
      n_X: "n |\<in>| X"
      using fmember_ffUnion_iff by (metis (no_types, lifting))
    from X_in obtain info where
      info_ran: "info |\<in>| fmran (TE_Functions (CM_TyEnv x))" and
      X_eq: "X = fset_of_list (FI_TyArgs info)"
      by auto
    from info_ran obtain name where
      "fmlookup (TE_Functions (CM_TyEnv x)) name = Some info"
      by (metis fmranE)
    moreover have "n \<in> set (FI_TyArgs info)"
      using n_X X_eq by (simp add: fset_of_list_elem)
    ultimately show ?thesis by blast
  next
    case ct
    then obtain X where
      X_in: "X |\<in>| (\<lambda>(_, tyVars, _). fset_of_list tyVars) |`| fmran (TE_DataCtors (CM_TyEnv x))" and
      n_X: "n |\<in>| X"
      using fmember_ffUnion_iff by (metis (no_types, lifting))
    from X_in obtain entry where
      entry_ran: "entry |\<in>| fmran (TE_DataCtors (CM_TyEnv x))" and
      X_eq: "X = (case entry of (_, tyVars, _) \<Rightarrow> fset_of_list tyVars)"
      by auto
    obtain dtName tyVars payload where entry_eq: "entry = (dtName, tyVars, payload)"
      by (cases entry) auto
    from entry_ran obtain ctorName where
      "fmlookup (TE_DataCtors (CM_TyEnv x)) ctorName = Some (dtName, tyVars, payload)"
      using entry_eq by (metis fmranE)
    moreover have "n \<in> set tyVars"
      using n_X X_eq entry_eq by (simp add: fset_of_list_elem)
    ultimately show ?thesis by blast
  qed
qed

(* The check: no name TOUCHED by any input's substitution (resolved by it, or
   occurring in one of its resolutions - subst_names, TypeSubst.thy), nor any
   abstract type of any input, is a bound type parameter of any input. Phrased
   over the unions, so it depends only on the set of inputs. *)
definition link_capture_ok :: "CoreModule list \<Rightarrow> bool" where
  "link_capture_ok ms =
     ((funion_list (map (\<lambda>x. subst_names (CM_TypeSubst x)) ms)
         |\<union>| funion_list (map (\<lambda>x. TE_AbstractTypes (CM_TyEnv x)) ms))
        |\<inter>| funion_list (map module_bound_tyvars ms) = {||})"

(* The colliding names, for the LinkCapture payload. Purely diagnostic. *)
definition link_capture_names :: "CoreModule list \<Rightarrow> string list" where
  "link_capture_names ms =
     sorted_list_of_fset
       ((funion_list (map (\<lambda>x. subst_names (CM_TypeSubst x)) ms)
         |\<union>| funion_list (map (\<lambda>x. TE_AbstractTypes (CM_TyEnv x)) ms))
        |\<inter>| funion_list (map module_bound_tyvars ms))"

(* The check depends only on the multiset of inputs. *)
lemma link_capture_ok_mset_cong:
  assumes m: "mset ms = mset ms'"
  shows "link_capture_ok ms = link_capture_ok ms'"
  unfolding link_capture_ok_def
  by (simp add: funion_list_map_cong[OF m])

(* The abstract type part of link_capture_ok, read at one input's binders against the
   union of the inputs' abstract types. *)
lemma link_capture_ok_bound_fresh:
  assumes cap: "link_capture_ok ms"
      and x_in: "x \<in> set ms"
      and nb: "n |\<in>| module_bound_tyvars x"
  shows "n |\<notin>| funion_list (map (\<lambda>y. TE_AbstractTypes (CM_TyEnv y)) ms)"
proof
  assume "n |\<in>| funion_list (map (\<lambda>y. TE_AbstractTypes (CM_TyEnv y)) ms)"
  moreover have "n |\<in>| funion_list (map module_bound_tyvars ms)"
    using x_in nb funion_list_member by fastforce
  ultimately have "n |\<in>| funion_list (map (\<lambda>y. TE_AbstractTypes (CM_TyEnv y)) ms)
                        |\<inter>| funion_list (map module_bound_tyvars ms)"
    by simp
  then show False using cap unfolding link_capture_ok_def by auto
qed


(* ========================================================================== *)
(* The linked module                                                          *)
(* ========================================================================== *)

(* The linked module, given the input list ms and the merged type substitution
   \<sigma> (the result of merge_all_substs on the inputs' CM_TypeSubsts):

   - every declaration/definition map is the (disjoint) union across the
     inputs;
   - the three type-variable fields lose the abstract types the merged
     substitution resolves (fmdom \<sigma> is the union of the inputs' CM_TypeSubst
     domains, by is_subst_closure);
   - the "current scope" fields are inert, holding the module-level
     conventional values;
   - CM_TypeSubst is \<sigma> itself; no substitution is applied to any type or term
     (normalize_module does that later).
*)
definition link_result :: "CoreModule list \<Rightarrow> TypeSubst \<Rightarrow> CoreModule" where
  "link_result ms \<sigma> =
     \<lparr> CM_TyEnv =
         \<lparr> TE_LocalVars = fmempty,
           TE_GlobalVars = fmlist_union (map (\<lambda>x. TE_GlobalVars (CM_TyEnv x)) ms),
           TE_GhostLocals = {||},
           TE_ConstLocals = {||},
           TE_TypeVars =
             funion_list (map (\<lambda>x. TE_TypeVars (CM_TyEnv x)) ms) |-| fmdom \<sigma>,
           TE_RuntimeTypeVars =
             funion_list (map (\<lambda>x. TE_RuntimeTypeVars (CM_TyEnv x)) ms) |-| fmdom \<sigma>,
           TE_ReturnType = CoreTy_Record [],
           TE_FunctionGhost = NotGhost,
           TE_FunctionImpure = False,
           TE_ProofGoal = None,
           TE_ProofTopLevel = False,
           TE_Functions = fmlist_union (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms),
           TE_Datatypes = fmlist_union (map (\<lambda>x. TE_Datatypes (CM_TyEnv x)) ms),
           TE_DataCtors = fmlist_union (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms),
           TE_DataCtorsByType = fmlist_union (map (\<lambda>x. TE_DataCtorsByType (CM_TyEnv x)) ms),
           TE_AbstractAllocLevels =
             fmdrop_fset (fmdom \<sigma>)
               (fmlist_union (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms)) \<rparr>,
       CM_TypeSubst = \<sigma>,
       CM_GlobalVars = fmlist_union (map CM_GlobalVars ms),
       CM_Functions = fmlist_union (map CM_Functions ms) \<rparr>"

(* On a permutation of the inputs, the linked module is unchanged (given
   disjointness of the map families, which makes their unions
   order-immaterial; the fset unions are unconditionally so). *)
lemma link_result_mset_cong:
  assumes m: "mset ms = mset ms'"
      and disj: "link_fields_disjoint ms"
  shows "link_result ms \<sigma> = link_result ms' \<sigma>"
proof -
  have d1: "fmdisjoint_list (map (\<lambda>x. TE_GlobalVars (CM_TyEnv x)) ms)"
   and d2: "fmdisjoint_list (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms)"
   and d3: "fmdisjoint_list (map (\<lambda>x. TE_Datatypes (CM_TyEnv x)) ms)"
   and d4: "fmdisjoint_list (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms)"
   and d5: "fmdisjoint_list (map (\<lambda>x. TE_DataCtorsByType (CM_TyEnv x)) ms)"
   and d6: "fmdisjoint_list (map CM_GlobalVars ms)"
   and d7: "fmdisjoint_list (map CM_Functions ms)"
   and d8: "fmdisjoint_list (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms)"
    using disj by (auto simp: link_fields_disjoint_def)
  show ?thesis
    unfolding link_result_def
    by (simp add: funion_list_map_cong[OF m]
                  fmlist_union_map_cong[OF m d1] fmlist_union_map_cong[OF m d2]
                  fmlist_union_map_cong[OF m d3] fmlist_union_map_cong[OF m d4]
                  fmlist_union_map_cong[OF m d5] fmlist_union_map_cong[OF m d6]
                  fmlist_union_map_cong[OF m d7] fmlist_union_map_cong[OF m d8])
qed


(* ========================================================================== *)
(* The runtime-resolution check                                               *)
(* ========================================================================== *)

(* After merge_all_substs succeeds with \<sigma>, every resolved name that SOME input
   lists in its TE_RuntimeTypeVars (i.e. declared as a runtime abstract type)
   must be resolved to an is_runtime_type in the linked result's env.

   Resolving a ghost abstract type by a ghost type remains legal (the check is
   keyed on the declarer's TE_RuntimeTypeVars). *)
definition link_runtime_ok :: "CoreModule list \<Rightarrow> TypeSubst \<Rightarrow> bool" where
  "link_runtime_ok ms \<sigma> =
     (\<forall>n. n |\<in>| fmdom \<sigma>
             |\<inter>| funion_list (map (\<lambda>x. TE_RuntimeTypeVars (CM_TyEnv x)) ms)
          \<comment> \<open>Note: The is_runtime_type check must be made in the normalized env, because
             runtime-ness depends on the data constructor payloads, which are not substituted
             until normalize_module is called.\<close>
          \<longrightarrow> is_runtime_type (CM_TyEnv (normalize_module (link_result ms \<sigma>)))
                              (the (fmlookup \<sigma> n)))"

(* Executable form of the above (needed for code generation: the definition
   quantifies over all strings, which the code generator cannot handle, so we
   restate it as a bounded quantification over a finite set). *)
lemma link_runtime_ok_code [code]:
  "link_runtime_ok ms \<sigma> =
     fBall (fmdom \<sigma> |\<inter>| funion_list (map (\<lambda>x. TE_RuntimeTypeVars (CM_TyEnv x)) ms))
           (\<lambda>n. is_runtime_type (CM_TyEnv (normalize_module (link_result ms \<sigma>)))
                                (the (fmlookup \<sigma> n)))"
  unfolding link_runtime_ok_def by auto

(* The offending names, for the LinkGhostResolution payload. Purely
   diagnostic. *)
definition link_ghost_resolution_names :: "CoreModule list \<Rightarrow> TypeSubst \<Rightarrow> string list" where
  "link_ghost_resolution_names ms \<sigma> =
     sorted_list_of_fset
       (ffilter (\<lambda>n. \<not> is_runtime_type (CM_TyEnv (normalize_module (link_result ms \<sigma>)))
                                       (the (fmlookup \<sigma> n)))
          (fmdom \<sigma>
           |\<inter>| funion_list (map (\<lambda>x. TE_RuntimeTypeVars (CM_TyEnv x)) ms)))"

(* The check depends only on the multiset of inputs (with a fixed \<sigma>): the
   TE_RuntimeTypeVars union and the linked env are both permutation-invariant
   (link_result_mset_cong needs the field-disjointness that a successful link
   supplies). *)
lemma link_runtime_ok_mset_cong:
  assumes m: "mset ms = mset ms'"
      and disj: "link_fields_disjoint ms"
  shows "link_runtime_ok ms \<sigma> = link_runtime_ok ms' \<sigma>"
  unfolding link_runtime_ok_def
  by (simp add: funion_list_map_cong[OF m] link_result_mset_cong[OF m disj])


(* ========================================================================== *)
(* The alloc-level check                                                      *)
(* ========================================================================== *)

(* After merge_all_substs succeeds with \<sigma>, every resolved name that SOME input
   declares as an abstract type with alloc level L must be resolved to a type
   whose alloc level is \<le> L (alloc_level_compatible, CoreAllocLevel.thy).

   Edge cases: A target mentioning a type variable that no input declares as
   an abstract type has level CoreAlloc_Unknown, so it is compatible only with
   a declared level of CoreAlloc_Unknown. A resolved name that no input declares
   is not checked. *)
definition link_alloc_ok :: "CoreModule list \<Rightarrow> TypeSubst \<Rightarrow> bool" where
  "link_alloc_ok ms \<sigma> =
     (\<forall>n ty l. fmlookup \<sigma> n = Some ty \<longrightarrow>
               fmlookup (fmlist_union (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms)) n
                 = Some l \<longrightarrow>
               \<comment> \<open>Note: Even though \<sigma> n only mentions unresolved type variables (because \<sigma>
                  is an idempotent closure), computing the alloc level of a type requires
                  looking at TE_DataCtors, which has not been substituted yet; so a call
                  to normalize_module is required here, to do the required substitutions.\<close>
               alloc_level_compatible (CM_TyEnv (normalize_module (link_result ms \<sigma>))) l ty)"

(* A bounded quantification over the substitution's domain. *)
lemma link_alloc_ok_fBall:
  "link_alloc_ok ms \<sigma> =
     fBall (fmdom \<sigma>)
       (\<lambda>n. case fmlookup (fmlist_union (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms)) n of
              None \<Rightarrow> True
            | Some l \<Rightarrow> alloc_level_compatible
                          (CM_TyEnv (normalize_module (link_result ms \<sigma>))) l (the (fmlookup \<sigma> n)))"
  (is "_ = fBall _ ?P")
proof
  assume ok: "link_alloc_ok ms \<sigma>"
  show "fBall (fmdom \<sigma>) ?P"
  proof (rule fBallI)
    fix n assume "n |\<in>| fmdom \<sigma>"
    then obtain ty where lk: "fmlookup \<sigma> n = Some ty"
      by (auto simp: fmlookup_dom_iff)
    show "?P n"
      using ok lk unfolding link_alloc_ok_def by (auto split: option.splits)
  qed
next
  assume ball: "fBall (fmdom \<sigma>) ?P"
  show "link_alloc_ok ms \<sigma>"
    unfolding link_alloc_ok_def
  proof (intro allI impI)
    fix n ty l
    assume lk: "fmlookup \<sigma> n = Some ty"
       and ll: "fmlookup (fmlist_union (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms)) n
                  = Some l"
    have "n |\<in>| fmdom \<sigma>" using lk by (rule fmdomI)
    then have "?P n" by (rule fbspec[OF ball])
    then show "alloc_level_compatible (CM_TyEnv (normalize_module (link_result ms \<sigma>))) l ty"
      using lk ll by simp
  qed
qed

(* Executable form: the linked env and its datatype summaries (the fixpoint
   of CoreAllocLevel.thy) are computed once, not once per binding. *)
lemma link_alloc_ok_code [code]:
  "link_alloc_ok ms \<sigma> =
     (let env = CM_TyEnv (normalize_module (link_result ms \<sigma>));
          info = datatype_alloc_info env
      in fBall (fmdom \<sigma>)
           (\<lambda>n. case fmlookup (fmlist_union (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms)) n of
                  None \<Rightarrow> True
                | Some l \<Rightarrow> alloc_level_compatible_info env info l (the (fmlookup \<sigma> n))))"
  unfolding Let_def alloc_level_compatible_info_eq[symmetric] by (rule link_alloc_ok_fBall)

(* The offending names, for the LinkAllocLevel payload. Purely diagnostic. *)
definition link_alloc_level_names :: "CoreModule list \<Rightarrow> TypeSubst \<Rightarrow> string list" where
  "link_alloc_level_names ms \<sigma> =
     sorted_list_of_fset
       (ffilter (\<lambda>n. case fmlookup (fmlist_union (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms)) n of
                       None \<Rightarrow> False
                     | Some l \<Rightarrow> \<not> alloc_level_compatible
                                    (CM_TyEnv (normalize_module (link_result ms \<sigma>))) l
                                    (the (fmlookup \<sigma> n)))
          (fmdom \<sigma>))"

(* The check depends only on the multiset of inputs (with a fixed \<sigma>): the level
   map union is permutation-invariant given its disjointness, and so is the
   linked env (both from the field-disjointness a successful link supplies). *)
lemma link_alloc_ok_mset_cong:
  assumes m: "mset ms = mset ms'"
      and disj: "link_fields_disjoint ms"
  shows "link_alloc_ok ms \<sigma> = link_alloc_ok ms' \<sigma>"
proof -
  have d8: "fmdisjoint_list (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms)"
    using disj unfolding link_fields_disjoint_def by blast
  show ?thesis
    unfolding link_alloc_ok_def
    by (simp add: fmlist_union_map_cong[OF m d8] link_result_mset_cong[OF m disj])
qed


(* ========================================================================== *)
(* The first-constructor check                                                *)
(* ========================================================================== *)

(* After merge_all_substs succeeds with \<sigma>, the datatypes of the normalized
   result must be acyclic through their first constructors
   (FirstCtorAcyclic.thy). As for the two checks above, the env is the
   normalized one: the dependencies of a datatype are read off its payload
   types, and resolving an abstract type adds to them. *)
definition link_first_ctor_ok :: "CoreModule list \<Rightarrow> TypeSubst \<Rightarrow> bool" where
  "link_first_ctor_ok ms \<sigma> =
     tyenv_first_ctor_acyclic (CM_TyEnv (normalize_module (link_result ms \<sigma>)))"

(* Executable form: the cycle search of FirstCtorCycle.thy. *)
lemma link_first_ctor_ok_code [code]:
  "link_first_ctor_ok ms \<sigma> =
     (let env = CM_TyEnv (normalize_module (link_result ms \<sigma>))
      in first_ctor_cycle (TE_DataCtors env) (TE_DataCtorsByType env) = None)"
  unfolding link_first_ctor_ok_def tyenv_first_ctor_acyclic_def Let_def
  by (simp add: first_ctor_cycle_None_iff)

(* The datatypes of a cycle, for the LinkFirstCtorCycle payload. Purely
   diagnostic. *)
definition link_first_ctor_cycle_names :: "CoreModule list \<Rightarrow> TypeSubst \<Rightarrow> string list" where
  "link_first_ctor_cycle_names ms \<sigma> =
     (let env = CM_TyEnv (normalize_module (link_result ms \<sigma>))
      in case first_ctor_cycle (TE_DataCtors env) (TE_DataCtorsByType env) of
           Some cycle \<Rightarrow> cycle
         | None \<Rightarrow> [])"

(* The check depends only on the multiset of inputs (with a fixed \<sigma>). *)
lemma link_first_ctor_ok_mset_cong:
  assumes m: "mset ms = mset ms'"
      and disj: "link_fields_disjoint ms"
  shows "link_first_ctor_ok ms \<sigma> = link_first_ctor_ok ms' \<sigma>"
  unfolding link_first_ctor_ok_def
  by (simp add: link_result_mset_cong[OF m disj])

(* The two constructor tables of the normalized result. *)
lemma normalize_link_result_DataCtors:
  "TE_DataCtors (CM_TyEnv (normalize_module (link_result ms \<sigma>)))
     = fmmap (apply_subst_to_datactor \<sigma>) (fmlist_union (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms))"
  by (simp add: normalize_module_def link_result_def apply_subst_to_tyenv_def)

lemma normalize_link_result_DataCtorsByType:
  "TE_DataCtorsByType (CM_TyEnv (normalize_module (link_result ms \<sigma>)))
     = fmlist_union (map (\<lambda>x. TE_DataCtorsByType (CM_TyEnv x)) ms)"
  by (simp add: normalize_module_def link_result_def apply_subst_to_tyenv_def)

(* The check passes from a list of inputs to a sub-list with a less resolving
   substitution: the sub-list has fewer datatypes, and its payloads mention
   fewer. *)
lemma link_first_ctor_ok_sublist:
  assumes ok: "link_first_ctor_ok ms \<sigma>"
      and disj: "link_fields_disjoint ms"
      and sub: "set as \<subseteq> set ms"
      and le: "\<And>ty. set (type_datatype_list (apply_subst \<sigma>' ty))
                     \<subseteq> set (type_datatype_list (apply_subst \<sigma> ty))"
  shows "link_first_ctor_ok as \<sigma>'"
proof -
  let ?C = "\<lambda>xs. fmlist_union (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) xs)"
  let ?B = "\<lambda>xs. fmlist_union (map (\<lambda>x. TE_DataCtorsByType (CM_TyEnv x)) xs)"
  have djC: "fmdisjoint_list (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms)"
   and djB: "fmdisjoint_list (map (\<lambda>x. TE_DataCtorsByType (CM_TyEnv x)) ms)"
    using disj unfolding link_fields_disjoint_def by blast+
  have subf: "set (map f as) \<subseteq> set (map f ms)" for f :: "CoreModule \<Rightarrow> 'b"
    using sub by auto
  have lkC: "\<And>k v. fmlookup (?C as) k = Some v \<Longrightarrow> fmlookup (?C ms) k = Some v"
    using fmlist_union_sublist_lookup[OF djC subf] .
  have lkB: "\<And>k v. fmlookup (?B as) k = Some v \<Longrightarrow> fmlookup (?B ms) k = Some v"
    using fmlist_union_sublist_lookup[OF djB subf] .
  have "first_ctor_tables_le (fmmap (apply_subst_to_datactor \<sigma>') (?C as)) (?B as)
                             (fmmap (apply_subst_to_datactor \<sigma>) (?C ms)) (?B ms)"
    unfolding first_ctor_tables_le_def
  proof (intro allI impI)
    fix d c cs dt tyvars payloadTy
    assume d: "fmlookup (?B as) d = Some (c # cs)"
       and c: "fmlookup (fmmap (apply_subst_to_datactor \<sigma>') (?C as)) c
                 = Some (dt, tyvars, payloadTy)"
    from c obtain entry where e: "fmlookup (?C as) c = Some entry"
        and e': "apply_subst_to_datactor \<sigma>' entry = (dt, tyvars, payloadTy)"
      by (cases "fmlookup (?C as) c") auto
    obtain dt0 tyvars0 payload0 where entry: "entry = (dt0, tyvars0, payload0)"
      by (cases entry) auto
    have p: "payloadTy = apply_subst \<sigma>' payload0" using e' entry by simp
    have "fmlookup (fmmap (apply_subst_to_datactor \<sigma>) (?C ms)) c
            = Some (dt0, tyvars0, apply_subst \<sigma> payload0)"
      using lkC[OF e] entry by simp
    with lkB[OF d] le[of payload0] p
    show "\<exists>cs' dt' tyvars' payloadTy'.
            fmlookup (?B ms) d = Some (c # cs')
          \<and> fmlookup (fmmap (apply_subst_to_datactor \<sigma>) (?C ms)) c
                = Some (dt', tyvars', payloadTy')
          \<and> set (type_datatype_list payloadTy) \<subseteq> set (type_datatype_list payloadTy')"
      by blast
  qed
  with ok show ?thesis
    unfolding link_first_ctor_ok_def tyenv_first_ctor_acyclic_def
              normalize_link_result_DataCtors normalize_link_result_DataCtorsByType
    by (rule first_ctor_acyclic_mono)
qed

(* The substitution condition of link_first_ctor_ok_sublist, for the merged
   substitutions of a list and of a sub-multiset of it: the larger closure
   absorbs the smaller one (closure_absorb_type_raw), and substitution only
   adds datatypes. *)
lemma merge_all_substs_sublist_absorb:
  assumes merge_ss: "merge_all_substs ss = Inr \<sigma>"
      and merge_us: "merge_all_substs us = Inr \<sigma>'"
      and sub: "mset us \<subseteq># mset ss"
  shows "apply_subst \<sigma> (apply_subst \<sigma>' ty) = apply_subst \<sigma> ty"
proof -
  have acyc_us: "acyclic_subst_deps (fmlist_union us)"
   and clos_us: "is_subst_closure (fmlist_union us) \<sigma>'"
    using merge_us merge_all_substs_Inr_iff[of us \<sigma>'] by blast+
  have disj_ss: "fmdisjoint_list ss"
   and clos_ss: "is_subst_closure (fmlist_union ss) \<sigma>"
    using merge_ss merge_all_substs_Inr_iff[of ss \<sigma>] by blast+
  have set_sub: "set us \<subseteq> set ss"
    using sub by (metis set_mset_mono set_mset_mset)
  have "fmlist_union ss ++\<^sub>f fmlist_union us = fmlist_union ss"
    using fmadd_absorb_submap fmlist_union_sublist_lookup[OF disj_ss set_sub] by blast
  then have clos_add: "is_subst_closure (fmlist_union ss ++\<^sub>f fmlist_union us) \<sigma>"
    using clos_ss by simp
  show ?thesis
    using closure_absorb_type_raw[OF acyc_us clos_us clos_add] .
qed

lemma merge_all_substs_sublist_datatypes:
  assumes "merge_all_substs ss = Inr \<sigma>"
      and "merge_all_substs us = Inr \<sigma>'"
      and "mset us \<subseteq># mset ss"
  shows "set (type_datatype_list (apply_subst \<sigma>' ty))
         \<subseteq> set (type_datatype_list (apply_subst \<sigma> ty))"
  using type_datatype_list_subst_mono[of "apply_subst \<sigma>' ty" \<sigma>]
  unfolding merge_all_substs_sublist_absorb[OF assms] .


(* ========================================================================== *)
(* Definition of link_modules                                                 *)
(* ========================================================================== *)

(* Executable link_modules function.

   First check that no name is declared/defined by two of the inputs
   (LinkConflict otherwise, with the offending names as payload); then check
   capture-avoidance (LinkCapture otherwise); then merge the abstract-type
   substitutions (a LinkConflict or LinkCycle from merge_all_substs propagates);
   then, with the merged \<sigma> in hand, check that no runtime (non-ghost) abstract
   type resolves to a ghost type (LinkGhostResolution otherwise), that every
   declared abstract type resolves to a type of a compatible alloc level
   (LinkAllocLevel otherwise), and that the datatypes of the normalized result
   are acyclic through their first constructors (LinkFirstCtorCycle otherwise);
   on success, assemble the field-wise union. *)
definition link_modules :: "CoreModule list \<Rightarrow> (LinkError, CoreModule) sum" where
  "link_modules ms =
     (if \<not> link_fields_disjoint ms
      then Inl (LinkConflict (link_conflict_names ms))
      else if \<not> link_capture_ok ms
      then Inl (LinkCapture (link_capture_names ms))
      else case merge_all_substs (map CM_TypeSubst ms) of
             Inl e \<Rightarrow> Inl e
           | Inr \<sigma> \<Rightarrow>
               if \<not> link_runtime_ok ms \<sigma>
               then Inl (LinkGhostResolution (link_ghost_resolution_names ms \<sigma>))
               else if \<not> link_alloc_ok ms \<sigma>
               then Inl (LinkAllocLevel (link_alloc_level_names ms \<sigma>))
               else if \<not> link_first_ctor_ok ms \<sigma>
               then Inl (LinkFirstCtorCycle (link_first_ctor_cycle_names ms \<sigma>))
               else Inr (link_result ms \<sigma>))"


(* ========================================================================== *)
(* The success characterization                                               *)
(* ========================================================================== *)

(* link_modules succeeds with result m exactly when the declaration/definition
   families are pairwise domain-disjoint, the capture check passes, the
   substitution merge succeeds (with some \<sigma>), the runtime and alloc-level
   checks pass for that \<sigma>, and m is the field-wise union with that \<sigma> and the
   type-variable subtraction. *)
theorem link_modules_Inr_iff:
  "link_modules ms = Inr m \<longleftrightarrow>
     link_fields_disjoint ms
     \<and> link_capture_ok ms
     \<and> (\<exists>\<sigma>. merge_all_substs (map CM_TypeSubst ms) = Inr \<sigma>
           \<and> link_runtime_ok ms \<sigma>
           \<and> link_alloc_ok ms \<sigma>
           \<and> link_first_ctor_ok ms \<sigma>
           \<and> m = link_result ms \<sigma>)"
proof (cases "link_fields_disjoint ms \<and> link_capture_ok ms")
  case False
  then show ?thesis unfolding link_modules_def by auto
next
  case True
  then have disj: "link_fields_disjoint ms" and cap: "link_capture_ok ms" by blast+
  show ?thesis
  proof (cases "merge_all_substs (map CM_TypeSubst ms)")
    case (Inl e)
    then show ?thesis unfolding link_modules_def using disj cap by auto
  next
    case (Inr \<sigma>)
    have lhs: "link_modules ms = Inr m \<longleftrightarrow>
                 link_runtime_ok ms \<sigma> \<and> link_alloc_ok ms \<sigma> \<and> link_first_ctor_ok ms \<sigma>
                 \<and> m = link_result ms \<sigma>"
      unfolding link_modules_def using disj cap Inr by auto
    show ?thesis unfolding lhs using disj cap Inr by auto
  qed
qed

(* The same, with merge_all_substs replaced by its own declarative
   characterization: the substitution part succeeds exactly when the inputs'
   substitutions are pairwise disjoint and the union's dependency relation is
   acyclic, and \<sigma> is the idempotent closure of that union. Every conjunct
   depends only on the (multi)set of inputs. *)
corollary link_modules_Inr_iff_closure:
  "link_modules ms = Inr m \<longleftrightarrow>
     link_fields_disjoint ms
     \<and> link_capture_ok ms
     \<and> fmdisjoint_list (map CM_TypeSubst ms)
     \<and> acyclic_subst_deps (fmlist_union (map CM_TypeSubst ms))
     \<and> (\<exists>\<sigma>. is_subst_closure (fmlist_union (map CM_TypeSubst ms)) \<sigma>
           \<and> link_runtime_ok ms \<sigma>
           \<and> link_alloc_ok ms \<sigma>
           \<and> link_first_ctor_ok ms \<sigma>
           \<and> m = link_result ms \<sigma>)"
  unfolding link_modules_Inr_iff merge_all_substs_Inr_iff by blast

(* The merged substitution of a successful link is idempotent: linking
   preserves the CoreModule invariant on CM_TypeSubst. (Immediate from the
   characterization - the result's substitution is the idempotent closure of
   the union of the inputs' substitutions.) *)
lemma link_modules_idempotent_subst:
  assumes "link_modules ms = Inr m"
  shows "idempotent_subst (CM_TypeSubst m)"
proof -
  obtain \<sigma> where clos: "is_subst_closure (fmlist_union (map CM_TypeSubst ms)) \<sigma>"
             and meq: "m = link_result ms \<sigma>"
    using assms link_modules_Inr_iff_closure by blast
  have "idempotent_subst \<sigma>"
    using clos unfolding is_subst_closure_def by blast
  moreover have "CM_TypeSubst m = \<sigma>"
    using meq by (simp add: link_result_def)
  ultimately show ?thesis by simp
qed


(* ========================================================================== *)
(* Permutation-invariance                                                     *)
(* ========================================================================== *)

(* link_modules is invariant under permuting its input list, directly off the
   success characterization - every conjunct of link_modules_Inr_iff depends
   only on the multiset of inputs. Both orderings succeed with the same linked
   module, or both fail. (Stated over Inr: we do NOT claim the same LinkError
   on failure - a different ordering may surface a different error first.)

   This is a sanity check on the definition, not machinery anything downstream
   consumes. Note it is invariance under REORDERING, not de-duplication:
   link_modules [m, m] is a LinkConflict for any non-empty m. *)
theorem link_modules_perm:
  assumes perm: "mset ms = mset ms'"
  shows "link_modules ms = Inr m \<longleftrightarrow> link_modules ms' = Inr m"
proof -
  have one: "link_modules ys = Inr m"
    if ok: "link_modules xs = Inr m" and eq: "mset xs = mset ys" for xs ys
  proof -
    obtain \<sigma> where disj: "link_fields_disjoint xs"
        and cap: "link_capture_ok xs"
        and mer: "merge_all_substs (map CM_TypeSubst xs) = Inr \<sigma>"
        and rok: "link_runtime_ok xs \<sigma>"
        and aok: "link_alloc_ok xs \<sigma>"
        and fok: "link_first_ctor_ok xs \<sigma>"
        and meq: "m = link_result xs \<sigma>"
      using ok link_modules_Inr_iff[of xs m] by blast
    have disj': "link_fields_disjoint ys"
      using link_fields_disjoint_mset_cong[OF eq] disj by simp
    have cap': "link_capture_ok ys"
      using link_capture_ok_mset_cong[OF eq] cap by simp
    have mer': "merge_all_substs (map CM_TypeSubst ys) = Inr \<sigma>"
      using merge_all_substs_perm[OF mset_map_perm_cong[OF eq]] mer by blast
    have rok': "link_runtime_ok ys \<sigma>"
      using link_runtime_ok_mset_cong[OF eq disj] rok by simp
    have aok': "link_alloc_ok ys \<sigma>"
      using link_alloc_ok_mset_cong[OF eq disj] aok by simp
    have fok': "link_first_ctor_ok ys \<sigma>"
      using link_first_ctor_ok_mset_cong[OF eq disj] fok by simp
    have meq': "m = link_result ys \<sigma>"
      using meq link_result_mset_cong[OF eq disj] by simp
    show ?thesis
      using disj' cap' mer' rok' aok' fok' meq' link_modules_Inr_iff[of ys m] by blast
  qed
  show ?thesis using one[OF _ perm] one[OF _ perm[symmetric]] by blast
qed

(* Failure-agreement form: two orderings of the same inputs either both
   succeed (necessarily with the same result, by link_modules_perm) or both
   fail. *)
corollary link_modules_perm_fails:
  assumes "mset ms = mset ms'"
  shows "(\<exists>m. link_modules ms = Inr m) \<longleftrightarrow> (\<exists>m. link_modules ms' = Inr m)"
  using link_modules_perm[OF assms] by blast


(* ========================================================================== *)
(* Singleton input                                                            *)
(* ========================================================================== *)

(* Linking a single module returns it unchanged, under the standing module
   invariant (core_module_invariant, CoreModule.thy):
   - CM_TypeSubst is idempotent, so merging the one-element substitution
     list returns it as-is;
   - the module is capture-avoiding, so the capture check passes;
   - the substitution's domain avoids the module's own type variables (a
     resolved abstract type is recorded in the substitution and removed from
     TE_TypeVars), so the type-variable subtraction is the identity, and so
     is the subtraction from the alloc-level map (whose domain is within
     TE_TypeVars); for the same reason the alloc-level check is vacuous;
   - the type env is at module scope, so the "current scope" fields hold
     their inert module-level values.
   The first-constructor check is of the normalized m itself, and is a
   hypothesis: the module invariant does not give it.
   The unconditional form is false: link_result pins the inert fields to
   their conventional values and subtracts the subst domain from the tyvar
   fields, so a module violating the invariant is not returned verbatim. *)
lemma link_modules_singleton:
  assumes inv: "core_module_invariant m"
      and acyc: "tyenv_first_ctor_acyclic (CM_TyEnv (normalize_module m))"
  shows "link_modules [m] = Inr m"
proof -
  have idem: "idempotent_subst (CM_TypeSubst m)"
   and cap:  "capture_avoiding m"
   and tv:   "fmdom (CM_TypeSubst m) |\<inter>| TE_TypeVars (CM_TyEnv m) = {||}"
   and rtv:  "TE_RuntimeTypeVars (CM_TyEnv m) |\<subseteq>| TE_TypeVars (CM_TyEnv m)"
    using inv unfolding core_module_invariant_def by blast+
  have abst: "TE_AbstractTypes (CM_TyEnv m) |\<subseteq>| TE_TypeVars (CM_TyEnv m)"
    using inv
    unfolding core_module_invariant_def tyenv_module_scope_def by auto
  have inert:
        "TE_LocalVars (CM_TyEnv m) = fmempty"
        "TE_GhostLocals (CM_TyEnv m) = {||}"
        "TE_ConstLocals (CM_TyEnv m) = {||}"
        "TE_ReturnType (CM_TyEnv m) = CoreTy_Record []"
        "TE_FunctionGhost (CM_TyEnv m) = NotGhost"
        "\<not> TE_FunctionImpure (CM_TyEnv m)"
        "TE_ProofGoal (CM_TyEnv m) = None"
        "TE_ProofTopLevel (CM_TyEnv m) = False"
    using inv
    unfolding core_module_invariant_def tyenv_module_scope_def by blast+
  \<comment> \<open>Any fset of in-scope type variables is untouched by the subtraction of
     the substitution's domain.\<close>
  have notin: "x |\<notin>| fmdom (CM_TypeSubst m)" if "x |\<in>| TE_TypeVars (CM_TyEnv m)" for x
    using tv that by auto
  have sub_id: "A |-| fmdom (CM_TypeSubst m) = A"
    if sub: "A |\<subseteq>| TE_TypeVars (CM_TyEnv m)" for A
  proof (rule fset_eqI)
    fix x
    show "x |\<in>| A |-| fmdom (CM_TypeSubst m) \<longleftrightarrow> x |\<in>| A"
      using notin sub by (auto dest: fsubsetD)
  qed
  have tv_sub: "TE_TypeVars (CM_TyEnv m) |-| fmdom (CM_TypeSubst m)
                  = TE_TypeVars (CM_TyEnv m)"
    by (rule sub_id) simp
  have rtv_sub: "TE_RuntimeTypeVars (CM_TyEnv m) |-| fmdom (CM_TypeSubst m)
                   = TE_RuntimeTypeVars (CM_TyEnv m)"
    using sub_id[OF rtv] .
  \<comment> \<open>The level map's domain is within TE_TypeVars, so dropping the
     substitution's domain from it is the identity too.\<close>
  have lv_sub: "fmdrop_fset (fmdom (CM_TypeSubst m)) (TE_AbstractAllocLevels (CM_TyEnv m))
                  = TE_AbstractAllocLevels (CM_TyEnv m)"
  proof (rule fmap_ext)
    fix n
    show "fmlookup (fmdrop_fset (fmdom (CM_TypeSubst m)) (TE_AbstractAllocLevels (CM_TyEnv m))) n
            = fmlookup (TE_AbstractAllocLevels (CM_TyEnv m)) n"
    proof (cases "n |\<in>| fmdom (CM_TypeSubst m)")
      case True
      have "n |\<notin>| TE_AbstractTypes (CM_TyEnv m)"
        using True notin abst by (auto dest: fsubsetD)
      then have "fmlookup (TE_AbstractAllocLevels (CM_TyEnv m)) n = None"
        by (rule fmdom_notD)
      then show ?thesis using True by simp
    next
      case False
      then show ?thesis by simp
    qed
  qed

  \<comment> \<open>The one-element substitution merge returns the substitution itself.\<close>
  have merge: "merge_all_substs (map CM_TypeSubst [m]) = Inr (CM_TypeSubst m)"
    using merge_all_substs_singleton[OF idem] by simp

  \<comment> \<open>The assembled module is m itself, field by field.\<close>
  have env_eq: "CM_TyEnv (link_result [m] (CM_TypeSubst m)) = CM_TyEnv m"
    by (rule CoreTyEnv.equality)
       (simp_all add: link_result_def inert tv_sub rtv_sub lv_sub)
  have mod_eq: "link_result [m] (CM_TypeSubst m) = m"
  proof (rule CoreModule.equality)
    show "CM_TyEnv (link_result [m] (CM_TypeSubst m)) = CM_TyEnv m"
      using env_eq .
    show "CM_TypeSubst (link_result [m] (CM_TypeSubst m)) = CM_TypeSubst m"
      by (simp add: link_result_def)
    show "CM_GlobalVars (link_result [m] (CM_TypeSubst m)) = CM_GlobalVars m"
      by (simp add: link_result_def)
    show "CM_Functions (link_result [m] (CM_TypeSubst m)) = CM_Functions m"
      by (simp add: link_result_def)
    show "CoreModule.more (link_result [m] (CM_TypeSubst m)) = CoreModule.more m"
      by (simp add: link_result_def)
  qed

  have disj: "link_fields_disjoint [m]"
    unfolding link_fields_disjoint_def by simp

  \<comment> \<open>The capture check on a single module is exactly its own capture-avoidance
     and binder freshness.\<close>
  have cap_ok: "link_capture_ok [m]"
  proof -
    have fresh: "module_tyvars_fresh m"
      using inv unfolding core_module_invariant_def by blast
    have "TE_AbstractTypes (CM_TyEnv m) |\<inter>| module_bound_tyvars m = {||}"
    proof (rule fset_eqI)
      fix n
      show "n |\<in>| TE_AbstractTypes (CM_TyEnv m) |\<inter>| module_bound_tyvars m \<longleftrightarrow> n |\<in>| {||}"
      proof
        assume "n |\<in>| TE_AbstractTypes (CM_TyEnv m) |\<inter>| module_bound_tyvars m"
        then have na: "n |\<in>| TE_AbstractTypes (CM_TyEnv m)"
              and nb: "n |\<in>| module_bound_tyvars m" by auto
        from module_bound_tyvars_E[OF nb] show "n |\<in>| {||}"
        proof
          assume "\<exists>name info. fmlookup (TE_Functions (CM_TyEnv m)) name = Some info
                              \<and> n \<in> set (FI_TyArgs info)"
          then obtain name info where
            lk: "fmlookup (TE_Functions (CM_TyEnv m)) name = Some info" and
            n_in: "n \<in> set (FI_TyArgs info)" by blast
          have "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
            using fresh lk unfolding module_tyvars_fresh_def tyenv_fun_tyvars_fresh_def by blast
          then show "n |\<in>| {||}"
            using na n_in by (auto simp: fset_of_list_elem)
        next
          assume "\<exists>ctorName dtName tyVars payload.
                    fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName
                      = Some (dtName, tyVars, payload) \<and> n \<in> set tyVars"
          then obtain ctorName dtName tyVars payload where
            lk: "fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName = Some (dtName, tyVars, payload)" and
            n_in: "n \<in> set tyVars" by blast
          have "fset_of_list tyVars |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
            using fresh lk unfolding module_tyvars_fresh_def tyenv_ctor_tyvars_fresh_def by blast
          then show "n |\<in>| {||}"
            using na n_in by (auto simp: fset_of_list_elem)
        qed
      qed simp
    qed
    moreover have "subst_names (CM_TypeSubst m) |\<inter>| module_bound_tyvars m = {||}"
    proof (rule fset_eqI)
      fix n
      show "n |\<in>| subst_names (CM_TypeSubst m) |\<inter>| module_bound_tyvars m \<longleftrightarrow> n |\<in>| {||}"
      proof
        assume "n |\<in>| subst_names (CM_TypeSubst m) |\<inter>| module_bound_tyvars m"
        then have nd: "n |\<in>| subst_names (CM_TypeSubst m)"
              and nb: "n |\<in>| module_bound_tyvars m" by auto
        from module_bound_tyvars_E[OF nb] show "n |\<in>| {||}"
        proof
          assume "\<exists>name info. fmlookup (TE_Functions (CM_TyEnv m)) name = Some info
                              \<and> n \<in> set (FI_TyArgs info)"
          then obtain name info where
            lk: "fmlookup (TE_Functions (CM_TyEnv m)) name = Some info" and
            n_in: "n \<in> set (FI_TyArgs info)" by blast
          have "subst_names (CM_TypeSubst m) |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
            using cap lk unfolding capture_avoiding_def by blast
          then show "n |\<in>| {||}"
            using nd n_in by (auto simp: fset_of_list_elem)
        next
          assume "\<exists>ctorName dtName tyVars payload.
                    fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName
                      = Some (dtName, tyVars, payload) \<and> n \<in> set tyVars"
          then obtain ctorName dtName tyVars payload where
            lk: "fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName = Some (dtName, tyVars, payload)" and
            n_in: "n \<in> set tyVars" by blast
          have "subst_names (CM_TypeSubst m) |\<inter>| fset_of_list tyVars = {||}"
            using cap lk unfolding capture_avoiding_def by blast
          then show "n |\<in>| {||}"
            using nd n_in by (auto simp: fset_of_list_elem)
        qed
      qed simp
    qed
    ultimately show ?thesis unfolding link_capture_ok_def by (simp add: inf_sup_distrib2)
  qed

  \<comment> \<open>The runtime-resolution check is vacuous on a single module: the
     substitution's domain avoids TE_TypeVars (hypothesis tv), and
     TE_RuntimeTypeVars is contained in TE_TypeVars (hypothesis rtv), so no
     resolved name is a runtime type variable to begin with.\<close>
  have runtime_ok: "link_runtime_ok [m] (CM_TypeSubst m)"
    unfolding link_runtime_ok_def
  proof (intro allI impI)
    fix n
    assume "n |\<in>| fmdom (CM_TypeSubst m)
              |\<inter>| funion_list (map (\<lambda>x. TE_RuntimeTypeVars (CM_TyEnv x)) [m])"
    then have nd: "n |\<in>| fmdom (CM_TypeSubst m)"
          and nr: "n |\<in>| TE_RuntimeTypeVars (CM_TyEnv m)" by auto
    from nr rtv have "n |\<in>| TE_TypeVars (CM_TyEnv m)" by (auto dest: fsubsetD)
    with nd have "n |\<in>| fmdom (CM_TypeSubst m) |\<inter>| TE_TypeVars (CM_TyEnv m)" by simp
    with tv have False by simp
    then show
      "is_runtime_type (CM_TyEnv (normalize_module (link_result [m] (CM_TypeSubst m))))
                       (the (fmlookup (CM_TypeSubst m) n))"
      by simp
  qed

  \<comment> \<open>The alloc-level check is vacuous for the same reason: a resolved name
     has no entry in the module's own level map, whose domain
     (TE_AbstractTypes) is within TE_TypeVars.\<close>
  have alloc_ok: "link_alloc_ok [m] (CM_TypeSubst m)"
    unfolding link_alloc_ok_def
  proof (intro allI impI)
    fix n ty l
    assume lk: "fmlookup (CM_TypeSubst m) n = Some ty"
       and ll: "fmlookup (fmlist_union (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) [m])) n
                  = Some l"
    have nd: "n |\<in>| fmdom (CM_TypeSubst m)" using lk by (rule fmdomI)
    have "fmlookup (TE_AbstractAllocLevels (CM_TyEnv m)) n = Some l" using ll by simp
    then have "n |\<in>| TE_AbstractTypes (CM_TyEnv m)" by (rule fmdomI)
    with abst have "n |\<in>| TE_TypeVars (CM_TyEnv m)" by (auto dest: fsubsetD)
    with nd have "n |\<in>| fmdom (CM_TypeSubst m) |\<inter>| TE_TypeVars (CM_TyEnv m)" by simp
    with tv have False by simp
    then show "alloc_level_compatible
                 (CM_TyEnv (normalize_module (link_result [m] (CM_TypeSubst m)))) l ty"
      by simp
  qed

  have first_ctor_ok: "link_first_ctor_ok [m] (CM_TypeSubst m)"
    unfolding link_first_ctor_ok_def mod_eq by (rule acyc)

  show ?thesis
    using disj cap_ok merge runtime_ok alloc_ok first_ctor_ok mod_eq link_modules_Inr_iff by simp
qed

(* The normalized result of a successful link is acyclic through first
   constructors: the last clause of tyenv_well_formed for a linked env. *)
lemma link_modules_first_ctor_acyclic:
  assumes "link_modules ms = Inr m"
  shows "tyenv_first_ctor_acyclic (CM_TyEnv (normalize_module m))"
  using assms link_modules_Inr_iff[of ms m] unfolding link_first_ctor_ok_def by blast

(* The hypothesis of link_modules_singleton holds of every input of a
   successful link: an input has fewer datatypes than the link, and its own
   substitution resolves less than the merged one. *)
lemma link_modules_input_first_ctor_acyclic:
  assumes ok: "link_modules ms = Inr L"
      and m_in: "m \<in> set ms"
      and idem: "idempotent_subst (CM_TypeSubst m)"
  shows "tyenv_first_ctor_acyclic (CM_TyEnv (normalize_module m))"
proof -
  obtain \<sigma> where disj: "link_fields_disjoint ms"
      and mer: "merge_all_substs (map CM_TypeSubst ms) = Inr \<sigma>"
      and fok: "link_first_ctor_ok ms \<sigma>"
    using ok link_modules_Inr_iff[of ms L] by blast
  have mer1: "merge_all_substs [CM_TypeSubst m] = Inr (CM_TypeSubst m)"
    using merge_all_substs_singleton[OF idem] .
  have sub: "mset [CM_TypeSubst m] \<subseteq># mset (map CM_TypeSubst ms)"
    using m_in by simp
  have "link_first_ctor_ok [m] (CM_TypeSubst m)"
    by (rule link_first_ctor_ok_sublist[OF fok disj _
              merge_all_substs_sublist_datatypes[OF mer mer1 sub]])
       (use m_in in simp)
  then show ?thesis
    unfolding link_first_ctor_ok_def tyenv_first_ctor_acyclic_def
              normalize_link_result_DataCtors normalize_link_result_DataCtorsByType
    by (simp add: normalize_module_def apply_subst_to_tyenv_def)
qed

(* Hence an input of a successful link links on its own. *)
lemma link_modules_singleton_of_input:
  assumes ok: "link_modules ms = Inr L"
      and m_in: "m \<in> set ms"
      and inv: "core_module_invariant m"
  shows "link_modules [m] = Inr m"
proof -
  have "idempotent_subst (CM_TypeSubst m)"
    using inv unfolding core_module_invariant_def by blast
  from link_modules_singleton[OF inv link_modules_input_first_ctor_acyclic[OF ok m_in this]]
  show ?thesis .
qed


(* ========================================================================== *)
(* A successful link is capture-avoiding                                      *)
(* ========================================================================== *)

(* The point of the capture check: a successful link's result satisfies
   capture_avoiding - against the MERGED substitution's whole name set
   (subst_names): its domain is the union of the inputs' domains, and its
   range's type variables are leftover names of the raw union
   (is_subst_closure_range_tyvars, MergeSubstsPrelims.thy), so both sides are
   covered by the input-side check. Downstream (the whole-program
   well-typedness theorem) this discharges normalize_module's
   capture-avoidance precondition from link success alone. *)
theorem link_modules_capture_avoiding:
  assumes ok: "link_modules ms = Inr m"
  shows "capture_avoiding m"
proof -
  obtain \<sigma> where
    disj: "link_fields_disjoint ms" and
    cap: "link_capture_ok ms" and
    sdisj: "fmdisjoint_list (map CM_TypeSubst ms)" and
    acyc: "acyclic_subst_deps (fmlist_union (map CM_TypeSubst ms))" and
    clos: "is_subst_closure (fmlist_union (map CM_TypeSubst ms)) \<sigma>" and
    meq: "m = link_result ms \<sigma>"
    using ok link_modules_Inr_iff_closure by blast
  have subst_eq: "CM_TypeSubst m = \<sigma>"
    using meq by (simp add: link_result_def)
  let ?u = "fmlist_union (map CM_TypeSubst ms)"
  \<comment> \<open>Every name the merged substitution touches is touched by some input's
      substitution: the closure's domain IS the union of the inputs' domains,
      and the closure's range tyvars are leftover names of the raw union.\<close>
  have names_sub: "\<exists>x \<in> set ms. n |\<in>| subst_names (CM_TypeSubst x)"
    if n_in: "n |\<in>| subst_names \<sigma>" for n
  proof -
    from n_in consider (dom) "n |\<in>| fmdom \<sigma>" | (rng) "n \<in> subst_range_tyvars \<sigma>"
      using subst_names_member by auto
    then show ?thesis
    proof cases
      case dom
      then have "n |\<in>| fmdom ?u"
        using clos unfolding is_subst_closure_def by simp
      then obtain ty where "fmlookup ?u n = Some ty"
        by (auto simp: fmlookup_dom_iff)
      then obtain s where s_in: "s \<in> set (map CM_TypeSubst ms)"
                      and s_lk: "fmlookup s n = Some ty"
        using fmlist_union_lookup[OF sdisj] by blast
      have "n |\<in>| fmdom s" using s_lk by (rule fmdomI)
      then show ?thesis
        using s_in by (auto simp: subst_names_member)
    next
      case rng
      then have "n \<in> subst_range_tyvars ?u"
        using is_subst_closure_range_tyvars[OF acyc clos] by auto
      then obtain ty where "ty \<in> fmran' ?u" and n_ty: "n \<in> type_tyvars ty"
        unfolding subst_range_tyvars_def by auto
      then obtain k where "fmlookup ?u k = Some ty"
        by (auto simp: fmlookup_ran'_iff)
      then obtain s where s_in: "s \<in> set (map CM_TypeSubst ms)"
                      and s_lk: "fmlookup s k = Some ty"
        using fmlist_union_lookup[OF sdisj] by blast
      have "ty \<in> fmran' s" using s_lk by (rule fmran'I)
      then have "n \<in> subst_range_tyvars s"
        using n_ty unfolding subst_range_tyvars_def by auto
      then show ?thesis
        using s_in by (auto simp: subst_names_member)
    qed
  qed
  \<comment> \<open>From the check: no bound tyvar of any input is touched by the merged
      substitution.\<close>
  have nocap: "\<And>n x. x \<in> set ms \<Longrightarrow> n |\<in>| module_bound_tyvars x
                 \<Longrightarrow> n |\<in>| subst_names \<sigma> \<Longrightarrow> False"
  proof -
    fix n x assume x_in: "x \<in> set ms" and nb: "n |\<in>| module_bound_tyvars x"
      and nd: "n |\<in>| subst_names \<sigma>"
    obtain y where y_in: "y \<in> set ms" and ny: "n |\<in>| subst_names (CM_TypeSubst y)"
      using names_sub[OF nd] by blast
    have "n |\<in>| funion_list (map module_bound_tyvars ms)"
      using x_in nb funion_list_member by fastforce
    moreover have "n |\<in>| funion_list (map (\<lambda>x. subst_names (CM_TypeSubst x)) ms)"
      using y_in ny funion_list_member by fastforce
    ultimately have "n |\<in>| funion_list (map (\<lambda>x. subst_names (CM_TypeSubst x)) ms)
                          |\<inter>| funion_list (map module_bound_tyvars ms)"
      by simp
    then show False using cap unfolding link_capture_ok_def by auto
  qed
  have djF: "fmdisjoint_list (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms)"
    and djC: "fmdisjoint_list (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms)"
    using disj unfolding link_fields_disjoint_def by blast+
  show ?thesis
    unfolding capture_avoiding_def
  proof (rule conjI)
    show "\<forall>funName info.
            fmlookup (TE_Functions (CM_TyEnv m)) funName = Some info \<longrightarrow>
            subst_names (CM_TypeSubst m) |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
    proof (intro allI impI)
      fix funName info
      assume lk: "fmlookup (TE_Functions (CM_TyEnv m)) funName = Some info"
      have "TE_Functions (CM_TyEnv m)
              = fmlist_union (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms)"
        using meq by (simp add: link_result_def)
      with lk have "\<exists>f \<in> set (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms).
                      fmlookup f funName = Some info"
        using fmlist_union_lookup[OF djF] by simp
      then obtain x where x_in: "x \<in> set ms"
          and x_lk: "fmlookup (TE_Functions (CM_TyEnv x)) funName = Some info"
        by auto
      show "subst_names (CM_TypeSubst m) |\<inter>| fset_of_list (FI_TyArgs info) = {||}"
      proof (rule fset_eqI)
        fix n
        show "n |\<in>| subst_names (CM_TypeSubst m) |\<inter>| fset_of_list (FI_TyArgs info)
                \<longleftrightarrow> n |\<in>| {||}"
        proof
          assume "n |\<in>| subst_names (CM_TypeSubst m) |\<inter>| fset_of_list (FI_TyArgs info)"
          then have nd: "n |\<in>| subst_names \<sigma>" and n_in: "n \<in> set (FI_TyArgs info)"
            using subst_eq by (auto simp: fset_of_list_elem)
          have "n |\<in>| module_bound_tyvars x"
            using module_bound_tyvars_fun[OF x_lk n_in] .
          then show "n |\<in>| {||}"
            using nocap[OF x_in _ nd] by blast
        qed simp
      qed
    qed
  next
    show "\<forall>ctorName dtName tyVars payload.
            fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName = Some (dtName, tyVars, payload)
            \<longrightarrow> subst_names (CM_TypeSubst m) |\<inter>| fset_of_list tyVars = {||}"
    proof (intro allI impI)
      fix ctorName dtName tyVars payload
      assume lk: "fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName
                    = Some (dtName, tyVars, payload)"
      have "TE_DataCtors (CM_TyEnv m)
              = fmlist_union (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms)"
        using meq by (simp add: link_result_def)
      with lk have "\<exists>f \<in> set (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms).
                      fmlookup f ctorName = Some (dtName, tyVars, payload)"
        using fmlist_union_lookup[OF djC] by simp
      then obtain x where x_in: "x \<in> set ms"
          and x_lk: "fmlookup (TE_DataCtors (CM_TyEnv x)) ctorName
                       = Some (dtName, tyVars, payload)"
        by auto
      show "subst_names (CM_TypeSubst m) |\<inter>| fset_of_list tyVars = {||}"
      proof (rule fset_eqI)
        fix n
        show "n |\<in>| subst_names (CM_TypeSubst m) |\<inter>| fset_of_list tyVars \<longleftrightarrow> n |\<in>| {||}"
        proof
          assume "n |\<in>| subst_names (CM_TypeSubst m) |\<inter>| fset_of_list tyVars"
          then have nd: "n |\<in>| subst_names \<sigma>" and n_in: "n \<in> set tyVars"
            using subst_eq by (auto simp: fset_of_list_elem)
          have "n |\<in>| module_bound_tyvars x"
            using module_bound_tyvars_ctor[OF x_lk n_in] .
          then show "n |\<in>| {||}"
            using nocap[OF x_in _ nd] by blast
        qed simp
      qed
    qed
  qed
qed

(* Likewise the binder freshness of a successful link's result: every binder
   of the result is a binder of some input, and the result's abstract types
   are among the inputs' (minus the resolved ones), so the second conjunct
   of the capture check gives both freshness clauses. *)
theorem link_modules_tyvars_fresh:
  assumes ok: "link_modules ms = Inr m"
  shows "module_tyvars_fresh m"
proof -
  obtain \<sigma> where
    disj: "link_fields_disjoint ms" and
    cap: "link_capture_ok ms" and
    meq: "m = link_result ms \<sigma>"
    using ok link_modules_Inr_iff by blast
  have djF: "fmdisjoint_list (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms)"
    and djC: "fmdisjoint_list (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms)"
    using disj unfolding link_fields_disjoint_def by blast+
  have abs_sub: "TE_AbstractTypes (CM_TyEnv m)
                   |\<subseteq>| funion_list (map (\<lambda>y. TE_AbstractTypes (CM_TyEnv y)) ms)"
  proof
    fix n assume "n |\<in>| TE_AbstractTypes (CM_TyEnv m)"
    then have "n |\<in>| fmdom (fmlist_union (map (\<lambda>x. TE_AbstractAllocLevels (CM_TyEnv x)) ms))"
      using meq by (simp add: link_result_def)
    then show "n |\<in>| funion_list (map (\<lambda>y. TE_AbstractTypes (CM_TyEnv y)) ms)"
      unfolding fmdom_fmlist_union by (simp add: comp_def)
  qed
  have fresh_n: "\<And>x n. x \<in> set ms \<Longrightarrow> n |\<in>| module_bound_tyvars x
                   \<Longrightarrow> n |\<notin>| TE_AbstractTypes (CM_TyEnv m)"
    using link_capture_ok_bound_fresh[OF cap] abs_sub by (blast dest: fsubsetD)
  show ?thesis
    unfolding module_tyvars_fresh_def
  proof (rule conjI)
    show "tyenv_ctor_tyvars_fresh (CM_TyEnv m)"
      unfolding tyenv_ctor_tyvars_fresh_def
    proof (intro allI impI)
      fix ctorName dtName tyVars payload
      assume lk: "fmlookup (TE_DataCtors (CM_TyEnv m)) ctorName
                    = Some (dtName, tyVars, payload)"
      have "TE_DataCtors (CM_TyEnv m)
              = fmlist_union (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms)"
        using meq by (simp add: link_result_def)
      with lk have "\<exists>f \<in> set (map (\<lambda>x. TE_DataCtors (CM_TyEnv x)) ms).
                      fmlookup f ctorName = Some (dtName, tyVars, payload)"
        using fmlist_union_lookup[OF djC] by simp
      then obtain x where x_in: "x \<in> set ms"
          and x_lk: "fmlookup (TE_DataCtors (CM_TyEnv x)) ctorName
                       = Some (dtName, tyVars, payload)"
        by auto
      show "fset_of_list tyVars |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
      proof (rule fset_eqI)
        fix n
        show "n |\<in>| fset_of_list tyVars |\<inter>| TE_AbstractTypes (CM_TyEnv m) \<longleftrightarrow> n |\<in>| {||}"
        proof
          assume "n |\<in>| fset_of_list tyVars |\<inter>| TE_AbstractTypes (CM_TyEnv m)"
          then have na: "n |\<in>| TE_AbstractTypes (CM_TyEnv m)" and n_in: "n \<in> set tyVars"
            by (auto simp: fset_of_list_elem)
          have "n |\<in>| module_bound_tyvars x"
            using module_bound_tyvars_ctor[OF x_lk n_in] .
          then show "n |\<in>| {||}"
            using fresh_n[OF x_in] na by blast
        qed simp
      qed
    qed
  next
    show "tyenv_fun_tyvars_fresh (CM_TyEnv m)"
      unfolding tyenv_fun_tyvars_fresh_def
    proof (intro allI impI)
      fix funName info
      assume lk: "fmlookup (TE_Functions (CM_TyEnv m)) funName = Some info"
      have "TE_Functions (CM_TyEnv m)
              = fmlist_union (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms)"
        using meq by (simp add: link_result_def)
      with lk have "\<exists>f \<in> set (map (\<lambda>x. TE_Functions (CM_TyEnv x)) ms).
                      fmlookup f funName = Some info"
        using fmlist_union_lookup[OF djF] by simp
      then obtain x where x_in: "x \<in> set ms"
          and x_lk: "fmlookup (TE_Functions (CM_TyEnv x)) funName = Some info"
        by auto
      show "fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes (CM_TyEnv m) = {||}"
      proof (rule fset_eqI)
        fix n
        show "n |\<in>| fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes (CM_TyEnv m)
                \<longleftrightarrow> n |\<in>| {||}"
        proof
          assume "n |\<in>| fset_of_list (FI_TyArgs info) |\<inter>| TE_AbstractTypes (CM_TyEnv m)"
          then have na: "n |\<in>| TE_AbstractTypes (CM_TyEnv m)"
                and n_in: "n \<in> set (FI_TyArgs info)"
            by (auto simp: fset_of_list_elem)
          have "n |\<in>| module_bound_tyvars x"
            using module_bound_tyvars_fun[OF x_lk n_in] .
          then show "n |\<in>| {||}"
            using fresh_n[OF x_in] na by blast
        qed simp
      qed
    qed
  qed
qed

end
