theory ElabDecl
  imports ElabStmt ConstFold "../core/CoreModuleTypecheck" "../core/CoreAllocLevel"
    "../core/FirstCtorCycle" BabContractRename BabMapDims
begin

(* Declaration elaborator.

   elab_declaration elaborates a single BabDeclaration:
     Inputs:
      - CoreTyEnv, containing the imported declarations, plus the types of
        everything declared so far in this module. Abstract type realizations
        are already substituted through.
  
      - ElabEnv, containing elaborator-only data (typedefs, etc).
         - Abstract types are represented here, as entries "name \<mapsto> ([], CoreTy_Var name)",
           which allows elab_type to resolve them.

      - ownAbstract, the set of abstract types that are allowed to be resolved here
        (empty when elaborating the interface, and when elaborating the implementation,
        contains the abstract types declared in the interface).

      - ctxGlobals, the values of globals imported from other modules (if visible) - this
        is needed for compile-time constant evaluation.

      - A CoreModule, containing the module's own declarations and definitions so far.
        Unlike the above CoreTyEnv, abstract types are *not* necessarily fully substituted
        here; instead, they are resolved lazily by normalize_module.

     Outputs:
      - The updated CoreTyEnv, ElabEnv and CoreModule, containing the new elaborated
        declaration; or a list of TypeErrors.

   elab_declarations elaborates a list of BabDeclarations in dependency order.
   It is a fold of elab_declaration over the list (together with an extra error
   check for illegal type variable names). The caller, elab_module, is responsible
   for sorting into dependency order and rejecting cyclic dependencies.
*)


(* ========================================================================== *)
(* Empty environments                                                         *)
(* ========================================================================== *)

(* The empty type environment (satisfies tyenv_module_scope). *)
definition empty_module_tyenv :: CoreTyEnv where
  "empty_module_tyenv =
     \<lparr> TE_LocalVars = fmempty,
       TE_GlobalVars = fmempty,
       TE_GhostLocals = {||},
       TE_ConstLocals = {||},
       TE_TypeVars = {||},
       TE_RuntimeTypeVars = {||},
       TE_ReturnType = CoreTy_Record [],
       TE_FunctionGhost = NotGhost,
       TE_FunctionImpure = False,
       TE_ProofGoal = None,
       TE_ProofTopLevel = False,
       TE_Functions = fmempty,
       TE_Datatypes = fmempty,
       TE_DataCtors = fmempty,
       TE_DataCtorsByType = fmempty,
       TE_AbstractAllocLevels = fmempty \<rparr>"

(* The empty module. *)
definition empty_core_module :: CoreModule where
  "empty_core_module =
     \<lparr> CM_TyEnv = empty_module_tyenv,
       CM_TypeSubst = fmempty,
       CM_GlobalVars = fmempty,
       CM_Functions = fmempty \<rparr>"


(* ========================================================================== *)
(* Term and type namespaces                                                   *)
(* ========================================================================== *)

(* The term namespace: global constants, functions, and data constructors. *)
definition term_name_in_scope :: "CoreTyEnv \<Rightarrow> string \<Rightarrow> bool" where
  "term_name_in_scope env name =
     (name |\<in>| fmdom (TE_GlobalVars env)
      \<or> name |\<in>| fmdom (TE_Functions env)
      \<or> name |\<in>| fmdom (TE_DataCtors env))"

(* The type namespace: typedefs, datatypes, and abstract types (type variables). *)
definition type_name_in_scope :: "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> string \<Rightarrow> bool" where
  "type_name_in_scope env elabEnv name =
     (name |\<in>| fmdom (EE_Typedefs elabEnv)
      \<or> name |\<in>| fmdom (TE_Datatypes env)
      \<or> name |\<in>| TE_TypeVars env)"


(* ========================================================================== *)
(* Capture-avoidance checks                                                   *)
(* ========================================================================== *)

(* Core type substitution (apply_subst) is a flat, binder-blind rewrite, so
   the module's accumulated type substitution must never touch a name that is
   used as a bound type parameter. The renamer ensures this automatically
   (abstract types are dotted, type parameters are undotted), but we nevertheless
   check it explicitly in the elaborator ("belt and braces" approach). *)

(* This checks if a new local type variable (type-parameter of a function,
   datatype or typedef) would be captured. *)
definition binder_captures :: "CoreTyEnv \<Rightarrow> CoreModule \<Rightarrow> string list \<Rightarrow> bool" where
  "binder_captures env m tyvars =
     (fset_of_list tyvars |\<inter>| (TE_TypeVars env |\<union>| subst_names (CM_TypeSubst m)) \<noteq> {||})"

(* All type-parameter names bound anywhere in scope: function type parameters,
   datatype constructor type parameters, and typedef parameters. *)
definition scope_bound_tyvars :: "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> string fset" where
  "scope_bound_tyvars env elabEnv =
     ffUnion ((\<lambda>info. fset_of_list (FI_TyArgs info)) |`| fmran (TE_Functions env))
     |\<union>| ffUnion ((\<lambda>(_, tyVars, _). fset_of_list tyVars) |`| fmran (TE_DataCtors env))
     |\<union>| ffUnion ((\<lambda>(tyVars, _). fset_of_list tyVars) |`| fmran (EE_Typedefs elabEnv))"

(* This checks if a new type realization "name \<mapsto> target" would be captured. *)
definition realization_captures :: "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> string \<Rightarrow> CoreType \<Rightarrow> bool" where
  "realization_captures env elabEnv name target =
     (finsert name (fset_of_list (type_tyvars_list target))
        |\<inter>| scope_bound_tyvars env elabEnv \<noteq> {||})"


(* ========================================================================== *)
(* Environment-extension helpers                                              *)
(* ========================================================================== *)

(* Register a list of type parameters in the Typedefs table: each maps to its
   own CoreTy_Var. *)
definition tyvar_typedef_entries :: "string list \<Rightarrow> Typedefs \<Rightarrow> Typedefs" where
  "tyvar_typedef_entries tyvars tds =
     fold (\<lambda>v. fmupd v ([], CoreTy_Var v)) tyvars tds"

(* Add a new global variable ("const" declaration) to the CoreTyEnv. *)
definition tyenv_add_global :: "string \<Rightarrow> CoreType \<Rightarrow> CoreTyEnv \<Rightarrow> CoreTyEnv" where
  "tyenv_add_global name ty env =
     env \<lparr> TE_GlobalVars := fmupd name ty (TE_GlobalVars env) \<rparr>"

(* Add a new function (and its FunInfo) to the CoreTyEnv. *)
definition tyenv_add_function :: "string \<Rightarrow> FunInfo \<Rightarrow> CoreTyEnv \<Rightarrow> CoreTyEnv" where
  "tyenv_add_function name info env =
     env \<lparr> TE_Functions := fmupd name info (TE_Functions env) \<rparr>"

(* Add a new abstract type ("type T;") to the CoreTyEnv, with its declared alloc
   level. Abstract types are added to TE_TypeVars and (with their level) to
   TE_AbstractAllocLevels, and also to TE_RuntimeTypeVars if NotGhost. *)
definition tyenv_add_abstract_type ::
  "string \<Rightarrow> GhostOrNot \<Rightarrow> CoreAllocLevel \<Rightarrow> CoreTyEnv \<Rightarrow> CoreTyEnv" where
  "tyenv_add_abstract_type name ghost level env =
     env \<lparr> TE_TypeVars := finsert name (TE_TypeVars env),
           TE_RuntimeTypeVars := (if ghost = NotGhost
                                  then finsert name (TE_RuntimeTypeVars env)
                                  else TE_RuntimeTypeVars env),
           TE_AbstractAllocLevels := fmupd name level (TE_AbstractAllocLevels env) \<rparr>"

(* Add a datatype to the CoreTyEnv, updating all relevant fields (TE_Datatypes,
   TE_DataCtors, TE_DataCtorsByType) accordingly. *)
definition tyenv_add_datatype ::
  "string \<Rightarrow> string list \<Rightarrow> (string \<times> CoreType) list \<Rightarrow> CoreTyEnv \<Rightarrow> CoreTyEnv" where
  "tyenv_add_datatype name tyvars ctors env =
     env \<lparr> TE_Datatypes := fmupd name (length tyvars) (TE_Datatypes env),
           TE_DataCtors := fold (\<lambda>(cn, payload). fmupd cn (name, tyvars, payload))
                                ctors (TE_DataCtors env),
           TE_DataCtorsByType := fmupd name (map fst ctors) (TE_DataCtorsByType env) \<rparr>"


(* ========================================================================== *)
(* Applying a realization                                                     *)
(* ========================================================================== *)

(* A realization is a typedef "type T = Foo;" in the implementation section of a
   module, following a previous "type T;" in the interface.

   The function `apply_realization` (below) updates the current CoreTyEnv, ElabEnv and
   CoreModule to add a new realization. The realization becomes visible to all later
   declarations in the same module (e.g. after "type T = Foo;", all future typechecking
   must treat T and Foo as equivalent).

   The specific changes are:
    - The substitution T := Foo is recorded in the module's CM_TypeSubst.
       - We also apply [T:=Foo] to all existing right-hand-side entries in the subst
         (this keeps the substitution idempotent).

    - EE_Typedefs is updated: the previous entry T \<mapsto> CoreTy_Var "T" is replaced
      with T \<mapsto> Foo, so that later occurrences of T elaborate directly to Foo.
       - Again, we also apply [T:=Foo] to any existing entries in EE_Typedefs.

    - The name "T" is no longer an abstract type, so it is removed from TE_TypeVars
      and related sets, and its entry is dropped from TE_AbstractAllocLevels.
       - We also apply [T:=Foo] to the type env itself (this updates the types of
         global vars, functions and data ctors to mention Foo instead of T everywhere).

   The CoreModule itself doesn't get rewritten (other than the changes to its CM_TypeSubst);
   the module continues to mention "T", with [T:=Foo] being applied lazily when needed, by
   normalize_module.
*)

(* Note: It is a rule of the language that a realizing type must have an equal or lower
   AllocLevel than the one that specified in the abstract type's declaration (i.e.,
   alloc_level_compatible must be true). This is checked by realization_alloc_ok, which
   the elaborator calls before apply_realization. *)
definition realization_alloc_ok :: "CoreTyEnv \<Rightarrow> string \<Rightarrow> CoreType \<Rightarrow> bool" where
  "realization_alloc_ok env name target =
     alloc_level_compatible env (declared_alloc_level env name) target"

(* Note: The realization "name \<mapsto> target" is substituted into every constructor
   payload of the env, so it can make a datatype depend on itself through first
   constructors (tyenv_first_ctor_acyclic, core/FirstCtorAcyclic.thy) where it did
   not before: e.g. "type T; datatype D = C(T);" followed by "type T = D;".
   ElabModule.thy (in sort_declarations) rejects such declarations beforehand, but
   that is not proved, so the elaborator checks the env that the realization
   would give ("belt and braces" again). The check is only made where the target
   can mention a datatype. *)
definition realization_cyclic :: "CoreTyEnv \<Rightarrow> string \<Rightarrow> CoreType \<Rightarrow> bool" where
  "realization_cyclic env name target =
     (\<not> tyenv_first_ctor_acyclic (apply_subst_to_tyenv (fmupd name target fmempty) env))"

(* Executable form: the cycle search of core/FirstCtorCycle.thy. *)
lemma realization_cyclic_code [code]:
  "realization_cyclic env name target =
     (let env' = apply_subst_to_tyenv (fmupd name target fmempty) env
      in first_ctor_cycle (TE_DataCtors env') (TE_DataCtorsByType env') \<noteq> None)"
  unfolding realization_cyclic_def Let_def
  by (simp add: tyenv_first_ctor_acyclic_iff_no_cycle)

definition apply_realization ::
  "string \<Rightarrow> CoreType \<Rightarrow> CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> CoreModule
   \<Rightarrow> CoreTyEnv \<times> ElabEnv \<times> CoreModule" where
  "apply_realization name target env elabEnv m =
     (let s = fmupd name target fmempty;
          env' = (apply_subst_to_tyenv s env)
                   \<lparr> TE_TypeVars := TE_TypeVars env |-| {|name|},
                     TE_RuntimeTypeVars := TE_RuntimeTypeVars env |-| {|name|},
                     TE_AbstractAllocLevels := fmdrop name (TE_AbstractAllocLevels env) \<rparr>;
          elabEnv' = elabEnv
                   \<lparr> EE_Typedefs := fmupd name ([], target)
                       (fmmap (\<lambda>(tyvars, ty). (tyvars, apply_subst s ty))
                              (EE_Typedefs elabEnv)) \<rparr>;
          m' = m \<lparr> CM_TypeSubst := fmupd name target
                       (fmmap (apply_subst s) (CM_TypeSubst m)) \<rparr>
      in (env', elabEnv', m'))"


(* ========================================================================== *)
(* Global Constants ("const" decls)                                           *)
(* ========================================================================== *)

(* Elaborate a "const" initializer against a known declared type.
   Elaborates the rhs, coerces it to the declared type, rejects any leftover
   metavariables, and checks the compile-time-constant restriction (non-ghost
   initializers must be a compile-time constant; ghost initializers can be any
   term). *)
definition elab_const_rhs ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> GhostOrNot \<Rightarrow> Location \<Rightarrow> CoreType \<Rightarrow> BabTerm
   \<Rightarrow> TypeError list + CoreTerm" where
  "elab_const_rhs env elabEnv ghost loc declTy rhs =
    (case elab_term env elabEnv ghost rhs 0 of
       Inl errs \<Rightarrow> Inl errs
     | Inr (coreTm, rhsTy, next_mv) \<Rightarrow>
         (case coerce_term_to_type env loc coreTm rhsTy declTy of
            Inl errs \<Rightarrow> Inl errs
          | Inr coreTm' \<Rightarrow>
              if \<not> term_inferred env coreTm'
              then Inl [TyErr_CannotInferType loc]
              else if ghost = NotGhost \<and> \<not> is_constant_term coreTm'
              then Inl [TyErr_NotCompileTimeConstant loc]
              else Inr coreTm'))"

(* As elab_const_rhs, but with no type annotation; the type is inferred from
   the rhs. The elaborated rhs must be free of unresolved metavariables
   (which makes its type metavariable-free too), and, for non-ghost constants, must
   be a runtime type. *)
definition elab_const_rhs_infer ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> GhostOrNot \<Rightarrow> Location \<Rightarrow> BabTerm
   \<Rightarrow> TypeError list + (CoreTerm \<times> CoreType)" where
  "elab_const_rhs_infer env elabEnv ghost loc rhs =
    (case elab_term env elabEnv ghost rhs 0 of
       Inl errs \<Rightarrow> Inl errs
     | Inr (coreTm, rhsTy, next_mv) \<Rightarrow>
         if \<not> term_inferred env coreTm
         then Inl [TyErr_CannotInferType loc]
         else if ghost = NotGhost \<and> \<not> is_runtime_type env rhsTy
         then Inl [TyErr_GhostTypeInNonGhost loc]
         else if ghost = NotGhost \<and> \<not> is_constant_term coreTm
         then Inl [TyErr_NotCompileTimeConstant loc]
         else Inr (coreTm, rhsTy))"

(* Elaborate a constant initializer against an optional type annotation:
   calls either elab_const_rhs_infer, or elab_type + elab_const_rhs, as applicable.
   Returns the final term together with the constant's type. *)
definition elab_const_rhs_annot ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> GhostOrNot \<Rightarrow> Location \<Rightarrow> BabType option \<Rightarrow> BabTerm
   \<Rightarrow> TypeError list + (CoreTerm \<times> CoreType)" where
  "elab_const_rhs_annot env elabEnv ghost loc optTy rhs =
    (case optTy of
       None \<Rightarrow> elab_const_rhs_infer env elabEnv ghost loc rhs
     | Some ty \<Rightarrow>
         (case elab_type env elabEnv ghost ty of
            Inl errs \<Rightarrow> Inl errs
          | Inr declTy \<Rightarrow>
              (case elab_const_rhs env elabEnv ghost loc declTy rhs of
                 Inl errs \<Rightarrow> Inl errs
               | Inr finalTm \<Rightarrow> Inr (finalTm, declTy))))"

(* Check that an optional type annotation, if present, elaborates to exactly
   the previously declared type. *)
definition check_const_type_annot ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> GhostOrNot \<Rightarrow> Location \<Rightarrow> CoreType \<Rightarrow> BabType option
   \<Rightarrow> TypeError list + unit" where
  "check_const_type_annot env elabEnv ghost loc declTy optTy =
    (case optTy of
       None \<Rightarrow> Inr ()
     | Some ty \<Rightarrow>
         (case elab_type env elabEnv ghost ty of
            Inl errs \<Rightarrow> Inl errs
          | Inr coreTy \<Rightarrow>
              if coreTy \<noteq> declTy
              then Inl [TyErr_TypeMismatch loc declTy coreTy]
              else Inr ()))"

(* Return a FunInfo to represent a ghost constant. *)
definition ghost_const_fun_info :: "CoreType \<Rightarrow> FunInfo" where
  "ghost_const_fun_info retTy =
     \<lparr> FI_TyArgs = [], FI_TmArgs = [], FI_ReturnType = retTy,
       FI_Ghost = Ghost, FI_Impure = False, FI_Requires = [], FI_Ensures = [] \<rparr>"

(* Return a CoreFunction to represent a ghost constant. *)
definition ghost_const_fun :: "CoreTerm \<Rightarrow> CoreFunction" where
  "ghost_const_fun tm =
     \<lparr> CF_Args = [], CF_Body = Some [CoreStmt_Return tm], CF_Decreases = None \<rparr>"

(* Ghost and non-ghost constants share the same elaboration logic, differing
   only in how the constant is represented:

    - A NotGhost constant elaborates directly to a Core global variable:
      declarations in TE_GlobalVars, definitions in CM_GlobalVars. The initializer
      term is evaluated directly at elaboration-time (by calling fold_const).

    - A Ghost constant elaborates to a Core nullary ghost function:
      `ghost const c: T = e;` becomes `ghost function c(): T { return e; }`.
      (Later references to `c` are rewritten to `c()` by elab_term.)
      Declarations go in TE_Functions (with the name recorded in EE_GhostConstants),
      and definitions in CM_Functions.
   
   The four points of difference are packaged in a ConstElabOps record:

    - CEO_LookupDecl: look up a prior declaration of the name, returning its
        declared type (Inr None if not previously declared).
    - CEO_AlreadyDefined: has the (previously-declared) name already been given
        a definition?
    - CEO_Declare: record a new declaration of the name with a given type
        (in the type env, elab env and module). Cannot fail.
    - CEO_Define: add a definition (an elaborated initializer term) to the
        module. May fail (compile-time evaluation of the initializer).

   elab_const_decl (below) contains the shared logic: it creates a suitable
   ConstElapOps (depending on ghostness) and then dispatches to one of three
   cases: declaration without a definition, definition of a previously-declared
   constant, or declaring and defining at once. *)

record ConstElabOps =
  CEO_LookupDecl :: "Location \<Rightarrow> string \<Rightarrow> CoreTyEnv \<Rightarrow> ElabEnv
                     \<Rightarrow> TypeError list + CoreType option"
  CEO_AlreadyDefined :: "string \<Rightarrow> CoreModule \<Rightarrow> bool"
  CEO_Declare :: "string \<Rightarrow> CoreType \<Rightarrow> CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> CoreModule
                  \<Rightarrow> CoreTyEnv \<times> ElabEnv \<times> CoreModule"
  CEO_Define :: "Location \<Rightarrow> string \<Rightarrow> CoreTerm \<Rightarrow> CoreModule
                 \<Rightarrow> TypeError list + CoreModule"

(* ConstElabOps for Ghost constants *)
definition ghost_const_ops :: ConstElabOps where
  "ghost_const_ops =
     \<lparr> CEO_LookupDecl = (\<lambda>loc name env elabEnv.
          if name |\<in>| EE_GhostConstants elabEnv
          then (case fmlookup (TE_Functions env) name of
                  None \<Rightarrow> Inl [TyErr_NameNotFound loc name]  \<comment> \<open>shouldn't happen\<close>
                | Some declInfo \<Rightarrow> Inr (Some (FI_ReturnType declInfo)))
          else Inr None),
       CEO_AlreadyDefined = (\<lambda>name m. name |\<in>| fmdom (CM_Functions m)),
       CEO_Declare = (\<lambda>name ty env elabEnv m.
          let funInfo = ghost_const_fun_info ty
          in (tyenv_add_function name funInfo env,
              elabEnv \<lparr> EE_GhostConstants := finsert name (EE_GhostConstants elabEnv) \<rparr>,
              m \<lparr> CM_TyEnv := tyenv_add_function name funInfo (CM_TyEnv m) \<rparr>)),
       CEO_Define = (\<lambda>loc name tm m.
          Inr (m \<lparr> CM_Functions := fmupd name (ghost_const_fun tm)
                                         (CM_Functions m) \<rparr>)) \<rparr>"

(* ConstElabOps for NotGhost constants *)
(* ctxGlobals holds constants that have been brought in via imports; together
   with the CM_GlobalVars of the module under construction, it forms the
   environment in which initializers are evaluated. *)
definition global_const_ops :: "(string, CoreValue) fmap \<Rightarrow> ConstElabOps" where
  "global_const_ops ctxGlobals =
     \<lparr> CEO_LookupDecl = (\<lambda>loc name env elabEnv.
          Inr (fmlookup (TE_GlobalVars env) name)),
       CEO_AlreadyDefined = (\<lambda>name m. name |\<in>| fmdom (CM_GlobalVars m)),
       CEO_Declare = (\<lambda>name ty env elabEnv m.
          (tyenv_add_global name ty env,
           elabEnv,
           m \<lparr> CM_TyEnv := tyenv_add_global name ty (CM_TyEnv m) \<rparr>)),
       CEO_Define = (\<lambda>loc name tm m.
          case fold_const (ctxGlobals ++\<^sub>f CM_GlobalVars m) loc tm of
            Inl errs \<Rightarrow> Inl errs
          | Inr v \<Rightarrow> Inr (m \<lparr> CM_GlobalVars := fmupd name v (CM_GlobalVars m) \<rparr>)) \<rparr>"

(* Declaration without a definition (the interface case): a type annotation is
   required; the constant is declared but no definition is added. *)
definition elab_const_declare_only ::
  "ConstElabOps \<Rightarrow> GhostOrNot \<Rightarrow> CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> CoreModule
   \<Rightarrow> Location \<Rightarrow> string \<Rightarrow> BabType option
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_const_declare_only ops ghost env elabEnv m loc name optTy =
    (if term_name_in_scope env name then Inl [TyErr_DuplicateName loc name]
     else case optTy of
            None \<Rightarrow> Inl [TyErr_ConstDeclNeedsType loc name]
          | Some ty \<Rightarrow>
              (case elab_type env elabEnv ghost ty of
                 Inl errs \<Rightarrow> Inl errs
               | Inr coreTy \<Rightarrow> Inr (CEO_Declare ops name coreTy env elabEnv m)))"

(* Definition of a constant previously declared with type declTy: check that
   it is not already defined and that the annotation (if any) matches the
   declared type, then elaborate the initializer and add the definition. *)
definition elab_const_define_declared ::
  "ConstElabOps \<Rightarrow> GhostOrNot \<Rightarrow> CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> CoreModule
   \<Rightarrow> Location \<Rightarrow> string \<Rightarrow> CoreType \<Rightarrow> BabType option \<Rightarrow> BabTerm
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_const_define_declared ops ghost env elabEnv m loc name declTy optTy rhs =
    (if CEO_AlreadyDefined ops name m then Inl [TyErr_DuplicateName loc name]
     else case check_const_type_annot env elabEnv ghost loc declTy optTy of
            Inl errs \<Rightarrow> Inl errs
          | Inr _ \<Rightarrow>
              (case elab_const_rhs env elabEnv ghost loc declTy rhs of
                 Inl errs \<Rightarrow> Inl errs
               | Inr finalTm \<Rightarrow>
                   (case CEO_Define ops loc name finalTm m of
                      Inl errs \<Rightarrow> Inl errs
                    | Inr m2 \<Rightarrow> Inr (env, elabEnv, m2))))"

(* Declaring and defining at once: elaborate the initializer (against the
   annotation if present, otherwise inferring the constant's type), then
   declare the constant and add its definition. *)
definition elab_const_declare_and_define ::
  "ConstElabOps \<Rightarrow> GhostOrNot \<Rightarrow> CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> CoreModule
   \<Rightarrow> Location \<Rightarrow> string \<Rightarrow> BabType option \<Rightarrow> BabTerm
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_const_declare_and_define ops ghost env elabEnv m loc name optTy rhs =
    (if term_name_in_scope env name then Inl [TyErr_DuplicateName loc name]
     else case elab_const_rhs_annot env elabEnv ghost loc optTy rhs of
            Inl errs \<Rightarrow> Inl errs
          | Inr (finalTm, declTy) \<Rightarrow>
              (let (env2, elabEnv2, m2) = CEO_Declare ops name declTy env elabEnv m
               in case CEO_Define ops loc name finalTm m2 of
                    Inl errs \<Rightarrow> Inl errs
                  | Inr m3 \<Rightarrow> Inr (env2, elabEnv2, m3)))"

(* Elaborate a `const` declaration: create appropriate ConstElabOps (depending on
   ghostness), then dispatch on whether the declaration has an initializer and whether
   the name was previously declared. *)
definition elab_const_decl ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> (string, CoreValue) fmap \<Rightarrow> CoreModule \<Rightarrow> DeclConst
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_const_decl env elabEnv ctxGlobals m dc =
    (let ghost = DC_Ghost dc;
         ops = (if ghost = Ghost then ghost_const_ops else global_const_ops ctxGlobals);
         loc = DC_Location dc;
         name = DC_Name dc
     in case DC_Value dc of
          None \<Rightarrow> elab_const_declare_only ops ghost env elabEnv m loc name (DC_Type dc)
        | Some rhs \<Rightarrow>
            \<comment> \<open>Check that ghostness agrees with any previous declaration of this
               name. Without this check the mismatch would still be rejected -
               the kind-specific CEO_LookupDecl below misses (ghost constants
               live in TE_Functions, non-ghost in TE_GlobalVars), so the code
               falls into elab_const_declare_and_define, whose duplicate-name
               check fires - but with a misleading 'duplicate name' error
               rather than a ghostness-mismatch error.\<close>
            if (ghost = Ghost \<and> name |\<in>| fmdom (TE_GlobalVars env))
               \<or> (ghost = NotGhost \<and> name |\<in>| EE_GhostConstants elabEnv)
            then Inl [TyErr_ConstGhostnessMismatch loc name]
            else (case CEO_LookupDecl ops loc name env elabEnv of
               Inl errs \<Rightarrow> Inl errs
             | Inr (Some declTy) \<Rightarrow>
                 elab_const_define_declared ops ghost env elabEnv m loc name declTy
                                            (DC_Type dc) rhs
             | Inr None \<Rightarrow>
                 elab_const_declare_and_define ops ghost env elabEnv m loc name
                                               (DC_Type dc) rhs))"


(* ========================================================================== *)
(* Functions                                                                  *)
(* ========================================================================== *)

(* Elaborate a list of types, each in its own mode. (Cf. elab_type_list, which
   elaborates every type in the same mode.) *)
fun elab_param_types ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> (GhostOrNot \<times> BabType) list
   \<Rightarrow> TypeError list + CoreType list" where
  "elab_param_types env elabEnv [] = Inr []"
| "elab_param_types env elabEnv ((mode, ty) # rest) =
    (case (elab_type env elabEnv mode ty, elab_param_types env elabEnv rest) of
      (Inl errs1, Inl errs2) \<Rightarrow> Inl (errs1 @ errs2)
    | (Inl errs, Inr _) \<Rightarrow> Inl errs
    | (Inr _, Inl errs) \<Rightarrow> Inl errs
    | (Inr ty', Inr tys') \<Rightarrow> Inr (ty' # tys'))"

(* Elaborate a function's signature to a FunInfo. The argument and return
   types are elaborated with the function's type parameters in scope; for a
   non-ghost function they are elaborated in NotGhost mode with the type
   parameters as runtime type variables (which enforces that the return value
   and the parameters that are not ghost have runtime types). The type of a
   ghost parameter is elaborated in Ghost mode.

   The ghost flag of each parameter is copied from the declaration. A
   parameter of a ghost function need not be marked: Core treats every
   parameter of a ghost function as ghost, whatever its flag. *)
definition elab_fun_signature ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> DeclFun \<Rightarrow> TypeError list + FunInfo" where
  "elab_fun_signature env elabEnv df =
    (let ghost = DF_Ghost df;
         tyvars = DF_TyArgs df;
         sigEnv = env \<lparr> TE_TypeVars := TE_TypeVars env |\<union>| fset_of_list tyvars,
                        TE_RuntimeTypeVars := TE_RuntimeTypeVars env |\<union>|
                          (if ghost = NotGhost then fset_of_list tyvars else {||}) \<rparr>;
         sigElabEnv = elabEnv \<lparr> EE_Typedefs :=
                          tyvar_typedef_entries tyvars (EE_Typedefs elabEnv) \<rparr>
     in case elab_param_types sigEnv sigElabEnv
               (map (\<lambda>(_, _, ty, gh). (param_mode ghost gh, ty)) (DF_TmArgs df)) of
          Inl errs \<Rightarrow> Inl errs
        | Inr argTys \<Rightarrow>
            (case (case DF_ReturnType df of
                     None \<Rightarrow> Inr (CoreTy_Record [])
                   | Some rty \<Rightarrow> elab_type sigEnv sigElabEnv ghost rty) of
               Inl errs \<Rightarrow> Inl errs
             | Inr retTy \<Rightarrow>
                 \<comment> \<open>Non-ghost functions must return a complete type\<close>
                 if ghost = NotGhost \<and> \<not> is_complete_type retTy
                 then Inl [TyErr_IncompleteArrayType (DF_Location df)]
                 \<comment> \<open>A ghost function cannot be impure\<close>
                 else if ghost = Ghost \<and> DF_Impure df
                 then Inl [TyErr_ImpureGhostFunction (DF_Location df) (DF_Name df)]
                 else
                 Inr \<lparr> FI_TyArgs = tyvars,
                       FI_TmArgs = zip argTys (map (\<lambda>(_, vor, _, gh). (vor, gh)) (DF_TmArgs df)),
                       FI_ReturnType = retTy,
                       FI_Ghost = ghost,
                       FI_Impure = DF_Impure df,
                       FI_Requires = [],
                       FI_Ensures = [] \<rparr>))"

(* Elaborate a function's contract attributes, returning the Core `requires`
   and `ensures` terms (and the next metavariable counter).

   The contract terms are stored in the FunInfo, which carries no parameter
   names, so they refer to the parameters positionally (ContractNames.thy):
   each attribute term is first renamed (BabContractRename.thy) with argMap
   (parameter name \<mapsto> arg@@i) outside `old`, and oldMap (parameter name
   \<mapsto> old@@i) inside `old`; `old` itself is dropped by the renaming.

   `requires` terms are then elaborated in preEnv (the body env with the
   parameters named arg@@i), and must have boolean type.
   `ensures` terms are elaborated in postEnv (the body env with the
   parameters named arg@@i, plus old@@i for each parameter and `return`),
   and must have boolean type. The `return` variable is bound in postEnv
   even for a void function (it then has the unit type), so that postEnv is
   the environment in which the contract is later re-typechecked
   (CoreContractTypecheck.thy); a void function's postcondition must not
   mention it, which is checked separately (isVoid).
   `decreases` and `invariant` attributes are not valid on a function.

   All attribute terms are elaborated in Ghost mode, and after unification, the term must
   not contain any unresolved metavariables. *)
fun elab_fun_contracts ::
  "CoreTyEnv \<Rightarrow> CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> (string \<Rightarrow> string) \<Rightarrow> (string \<Rightarrow> string)
   \<Rightarrow> bool \<Rightarrow> BabAttribute list \<Rightarrow> nat
   \<Rightarrow> TypeError list + (CoreTerm list \<times> CoreTerm list \<times> nat)" where
  "elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid [] next_mv =
    Inr ([], [], next_mv)"
| "elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid
     (BabAttr_Requires loc tm # rest) next_mv =
    (case elab_term preEnv elabEnv Ghost (rename_contract_term argMap argMap tm) next_mv of
       Inl errs \<Rightarrow> Inl errs
     | Inr (coreTm, ty, next_mv') \<Rightarrow>
         (case unify (\<lambda>n. n |\<notin>| TE_TypeVars preEnv) ty CoreTy_Bool of
            None \<Rightarrow> Inl [TyErr_TypeMismatch loc CoreTy_Bool ty]
          | Some subst \<Rightarrow>
              if \<not> term_inferred preEnv (apply_subst_to_term subst coreTm)
              then Inl [TyErr_CannotInferType loc]
              else (case elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid
                           rest next_mv' of
                      Inl errs \<Rightarrow> Inl errs
                    | Inr (reqs, enss, next_mv'') \<Rightarrow>
                        Inr (apply_subst_to_term subst coreTm # reqs, enss, next_mv''))))"
| "elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid
     (BabAttr_Ensures loc tm # rest) next_mv =
    (case elab_term postEnv elabEnv Ghost (rename_contract_term argMap oldMap tm) next_mv of
       Inl errs \<Rightarrow> Inl errs
     | Inr (coreTm, ty, next_mv') \<Rightarrow>
         (case unify (\<lambda>n. n |\<notin>| TE_TypeVars postEnv) ty CoreTy_Bool of
            None \<Rightarrow> Inl [TyErr_TypeMismatch loc CoreTy_Bool ty]
          | Some subst \<Rightarrow>
              if \<not> term_inferred postEnv (apply_subst_to_term subst coreTm)
              then Inl [TyErr_CannotInferType loc]
              \<comment> \<open>A void function has no return value to refer to.\<close>
              else if isVoid \<and> ''return'' |\<in>| core_term_free_vars coreTm
              then Inl [TyErr_NameNotFound loc ''return'']
              else (case elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid
                           rest next_mv' of
                      Inl errs \<Rightarrow> Inl errs
                    | Inr (reqs, enss, next_mv'') \<Rightarrow>
                        Inr (reqs, apply_subst_to_term subst coreTm # enss, next_mv''))))"
| "elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid
     (BabAttr_Invariant loc _ # rest) next_mv =
    Inl [TyErr_InvalidFunctionAttribute loc]"
| "elab_fun_contracts preEnv postEnv elabEnv argMap oldMap isVoid
     (BabAttr_Decreases loc tm # rest) next_mv =
    Inl [TyErr_InvalidFunctionAttribute loc]"

(* The ElabEnv in which a function's contracts and body are elaborated. *)
definition fun_body_elab_env :: "ElabEnv \<Rightarrow> DeclFun \<Rightarrow> ElabEnv" where
  "fun_body_elab_env elabEnv df =
    elabEnv \<lparr> EE_Typedefs := tyvar_typedef_entries (DF_TyArgs df) (EE_Typedefs elabEnv),
              EE_CurrentFunctionVoid := (DF_ReturnType df = None) \<rparr>"

(* Typecheck a function's contracts, returning the FunInfo with the contract
   fields filled in. (The input FunInfo's own contract fields are ignored.)

   The contracts are typechecked in the contract environments of
   CoreContractTypecheck.thy: the body env with the parameters renamed to
   arg@@i for `requires`, and the body env of post_funinfo (parameters
   arg@@i, entry values old@@i, and `return`) for `ensures`. *)
definition elab_fun_contracts_for ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> DeclFun \<Rightarrow> FunInfo \<Rightarrow> TypeError list + FunInfo" where
  "elab_fun_contracts_for env elabEnv df funInfo =
    (let paramNames = map (\<lambda>(n, _, _). n) (DF_TmArgs df);
         n = length (FI_TmArgs funInfo);
         preEnv = module_body_env_for env (contract_arg_names n) funInfo;
         postEnv = module_body_env_for env (contract_post_names n) (post_funinfo funInfo);
         argMap = rename_map paramNames (contract_arg_names n);
         oldMap = rename_map paramNames (contract_old_names n)
     in case elab_fun_contracts preEnv postEnv (fun_body_elab_env elabEnv df) argMap oldMap
               (DF_ReturnType df = None) (DF_Attributes df) 0 of
          Inl errs \<Rightarrow> Inl errs
        | Inr (reqs, enss, _) \<Rightarrow>
            Inr (funInfo \<lparr> FI_Requires := reqs, FI_Ensures := enss \<rparr>))"

(* Typecheck a function's body (if present), returning the elaborated body as
   a CoreStatement list.

   A Babylon void function may "fall off the end" of its body, but in Core
   every path through a function must end in an explicit return (the
   interpreter treats reaching the end of the body as an error). So for a void
   function, `return {}` is appended to the elaborated body. (If the body
   already always returns, the appended statement is simply unreachable.) *)
definition elab_fun_body ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> DeclFun \<Rightarrow> FunInfo
   \<Rightarrow> TypeError list + CoreStatement list option" where
  "elab_fun_body env elabEnv df funInfo =
    (let paramNames = map (\<lambda>(n, _, _). n) (DF_TmArgs df);
         bodyEnv = module_body_env_for env paramNames funInfo
     in case DF_Body df of
          None \<Rightarrow> Inr None
        | Some body \<Rightarrow>
            (case elab_statement_list bodyEnv (fun_body_elab_env elabEnv df) (DF_Ghost df)
                    body 0 of
               Inl errs \<Rightarrow> Inl errs
             | Inr (coreBody, _, _) \<Rightarrow>
                 Inr (Some (if DF_ReturnType df = None
                            then coreBody @ [CoreStmt_Return (CoreTm_Record [])]
                            else coreBody))))"

(* Elaborate a function declaration. 

   A function with a body, or marked extern, is a *definition* (an extern
   function's CF_Body is None; its implementation arrives when an interpreter
   state is built); a bodiless non-extern function is a declaration only.

   Defining a previously-declared function requires the FunInfo to match the
   declaration *literally*, other than the contract fields. This means that the
   type-parameter names must be equal (alpha-renaming is not accepted), the
   ghost/impure flags must be the same, and Babylon-level voidness (which is not
   recoverable from the Core return type) must match.

   For the contracts (Requires and Ensures): the definition's contracts are
   typechecked but then discarded, and the FunInfo keeps the contracts of the
   first declaration seen. (This may be changed in future.)

   Contracts are elaborated before the function is added to the env, so a
   contract cannot refer to the function itself (nor can a body - recursive
   functions are not yet supported). *)
definition elab_function_decl ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> CoreModule \<Rightarrow> DeclFun
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_function_decl env elabEnv m df =
    \<comment> \<open>Gather function info\<close>
    (let loc = DF_Location df; 
         name = DF_Name df;
         paramNames = map (\<lambda>(n, _, _). n) (DF_TmArgs df);
         isDefinition = (DF_Extern df \<or> DF_Body df \<noteq> None);
         isVoid = (DF_ReturnType df = None)
     \<comment> \<open>Check for duplicate type or term arg names\<close>
     in case first_duplicate_name (\<lambda>x. x) (DF_TyArgs df) of
          Some dup \<Rightarrow> Inl [TyErr_DuplicateName loc dup]
        | None \<Rightarrow>
        (case first_duplicate_name (\<lambda>(n, _, _). n) (DF_TmArgs df) of
           Some dup \<Rightarrow> Inl [TyErr_DuplicateName loc dup]
         | None \<Rightarrow>
           \<comment> \<open>Check for variable captures, or extern function with body\<close>
           if binder_captures env m (DF_TyArgs df)
           then Inl [TyErr_TypeVarCapture loc name]
           else if DF_Extern df \<and> DF_Body df \<noteq> None
           then Inl [TyErr_ExternFunctionWithBody loc name]
           \<comment> \<open>A ghost extern function is never code-generated, so it cannot
              name an external symbol\<close>
           else if DF_Ghost df = Ghost \<and> DF_ExternName df \<noteq> None
           then Inl [TyErr_ExternNameOnGhostFunction loc name]
           else
             \<comment> \<open>Elaborate the signature, create FunInfo\<close>
             (case elab_fun_signature env elabEnv df of
                Inl errs \<Rightarrow> Inl errs
              | Inr funInfo \<Rightarrow>
                  (case fmlookup (TE_Functions env) name of
                     Some declInfo \<Rightarrow>
                       \<comment> \<open>Already declared: this must be a matching definition (and must
                          not be overwriting an earlier definition).\<close>
                       (if \<not> isDefinition then Inl [TyErr_DuplicateName loc name]
                        else if name |\<in>| fmdom (CM_Functions m)
                        then Inl [TyErr_DuplicateName loc name]
                        \<comment> \<open>A name declared as a ghost constant cannot be defined by a
                           function definition (even though its desugared FunInfo may
                           match): a ghost const must be defined by a ghost const.\<close>
                        else if name |\<in>| EE_GhostConstants elabEnv
                        then Inl [TyErr_DuplicateName loc name]
                        else if funInfo \<noteq> declInfo \<lparr> FI_Requires := [], FI_Ensures := [] \<rparr>
                        then Inl [TyErr_FunctionSignatureMismatch loc name]
                        else if (name |\<in>| EE_VoidFunctions elabEnv) \<noteq> isVoid
                        then Inl [TyErr_FunctionSignatureMismatch loc name]
                        else
                          \<comment> \<open>Typecheck the definition's contracts (and discard them).\<close>
                          (case elab_fun_contracts_for env elabEnv df declInfo of
                             Inl errs \<Rightarrow> Inl errs
                           | Inr _ \<Rightarrow>
                          \<comment> \<open>The declaration's contracts were typechecked when it was
                             elaborated, and every later declaration preserves their
                             typing; but nothing in the elaboration state records this,
                             so re-check it here (cheaply), rather than carry an
                             invariant for it.\<close>
                          if \<not> fun_contracts_well_typed env declInfo
                          then Inl [TyErr_ContractRecheckFailed loc name]
                          else
                          \<comment> \<open>Elaborate the body; add to CM_Functions.\<close>
                          (case elab_fun_body env elabEnv df declInfo of
                             Inl errs \<Rightarrow> Inl errs
                           | Inr bodyOpt \<Rightarrow>
                               Inr (env, elabEnv,
                                    m \<lparr> CM_Functions :=
                                          fmupd name \<lparr> CF_Args = paramNames, CF_Body = bodyOpt,
                                                       CF_Decreases = None \<rparr>
                                                (CM_Functions m) \<rparr>))))
                   | None \<Rightarrow>
                       \<comment> \<open>Not previously declared. This is either a declaration only, or
                          a simultaneous declaration+definition. First, check that it isn't
                          a duplicate name.\<close>
                       (if term_name_in_scope env name then Inl [TyErr_DuplicateName loc name]
                        else
                          \<comment> \<open>Elaborate the contracts, giving the final FunInfo.\<close>
                          (case elab_fun_contracts_for env elabEnv df funInfo of
                             Inl errs \<Rightarrow> Inl errs
                           | Inr funInfo' \<Rightarrow>
                          \<comment> \<open>Add the function to the env before elaborating the body.
                             (Note: since recursion is not supported yet, this is not strictly
                             necessary - we could equally well wait until after elaborating
                             the body, before creating env' - but here we choose to do it
                             before.)\<close>
                          (let env' = tyenv_add_function name funInfo' env;
                               elabEnv' = (if isVoid
                                           then elabEnv \<lparr> EE_VoidFunctions :=
                                                  finsert name (EE_VoidFunctions elabEnv) \<rparr>
                                           else elabEnv);
                               m' = m \<lparr> CM_TyEnv := tyenv_add_function name funInfo' (CM_TyEnv m) \<rparr>
                           \<comment> \<open>Now elaborate the body, in this new env.\<close>
                           in case elab_fun_body env' elabEnv' df funInfo' of
                                Inl errs \<Rightarrow> Inl errs
                              | Inr bodyOpt \<Rightarrow>
                                  \<comment> \<open>If isDefinition, this is a simultaneous declaration +
                                     definition: update both env and CM_Functions. Otherwise,
                                     update the env only.\<close>
                                  Inr (env', elabEnv',
                                       (if isDefinition
                                        then m' \<lparr> CM_Functions :=
                                                    fmupd name \<lparr> CF_Args = paramNames,
                                                                 CF_Body = bodyOpt,
                                                                 CF_Decreases = None \<rparr>
                                                          (CM_Functions m') \<rparr>
                                        else m')))))))))"


(* ========================================================================== *)
(* Datatypes                                                                  *)
(* ========================================================================== *)

(* Elaborate a data constructor's payload type (unit if there is none).
   Payload types must be complete, even in ghost datatypes. *)
definition elab_ctor_payload ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> BabType option \<Rightarrow> TypeError list + CoreType" where
  "elab_ctor_payload env elabEnv payloadOpt =
    (case payloadOpt of
       None \<Rightarrow> Inr (CoreTy_Record [])
     | Some ty \<Rightarrow>
         (case elab_type env elabEnv Ghost ty of
            Inl errs \<Rightarrow> Inl errs
          | Inr payloadTy \<Rightarrow>
              if is_complete_type payloadTy then Inr payloadTy
              else Inl [TyErr_IncompleteArrayType (bab_type_location ty)]))"

(* Elaborate a list of data constructors.
   Returns, for each ctor, a tuple of: name, Core payload type, nullary flag.
   (For nullary ctors, the Core payload type is unit.) *)
fun elab_data_ctors ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> DataCtor list
   \<Rightarrow> TypeError list + (string \<times> CoreType \<times> bool) list" where
  "elab_data_ctors env elabEnv [] = Inr []"
| "elab_data_ctors env elabEnv ((cloc, cname, payloadOpt) # rest) =
    (case elab_ctor_payload env elabEnv payloadOpt of
       Inl errs \<Rightarrow> Inl errs
     | Inr payloadTy \<Rightarrow>
         (case elab_data_ctors env elabEnv rest of
            Inl errs \<Rightarrow> Inl errs
          | Inr rest' \<Rightarrow> Inr ((cname, payloadTy, payloadOpt = None) # rest')))"

(* Elaborate a datatype declaration. *)
definition elab_datatype_decl ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> string fset \<Rightarrow> CoreModule \<Rightarrow> DeclDatatype
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_datatype_decl env elabEnv ownAbstract m dd =
    (let loc = DD_Location dd;
         name = DD_Name dd;
         tyvars = DD_TyArgs dd;
         isRealization = (name |\<in>| TE_TypeVars env)
     \<comment> \<open>Basic error checks: can't realize imported type (not possible in renamer output),
        realizations can't have type variables, can't define the same name more than once,
        can't have an empty datatype.\<close>
     in if isRealization \<and> name |\<notin>| ownAbstract
        then Inl [TyErr_CannotRealizeImportedType loc name]
        else if isRealization \<and> tyvars \<noteq> []
        then Inl [TyErr_TypeArgsNotAllowed loc name]
        else if isRealization \<and> name |\<in>| fmdom (TE_Datatypes env)
        then Inl [TyErr_DuplicateName loc name]
        else if \<not> isRealization \<and> type_name_in_scope env elabEnv name
        then Inl [TyErr_DuplicateName loc name]
        else if DD_Ctors dd = [] then Inl [TyErr_EmptyDatatype loc name]
        else
          \<comment> \<open>Type variables and data ctor names can't have duplicates, variable capture not
             allowed, data ctor names can't duplicate existing term names.\<close>
          (case first_duplicate_name (\<lambda>x. x) tyvars of
             Some dup \<Rightarrow> Inl [TyErr_DuplicateName loc dup]
           | None \<Rightarrow>
             if binder_captures env m tyvars then Inl [TyErr_TypeVarCapture loc name]
             else
               (case first_duplicate_name (\<lambda>(_, n, _). n) (DD_Ctors dd) of
                  Some dup \<Rightarrow> Inl [TyErr_DuplicateName loc dup]
                | None \<Rightarrow>
                  (case find (\<lambda>(_, n, _). term_name_in_scope env n) (DD_Ctors dd) of
                     Some (cloc, cname, _) \<Rightarrow> Inl [TyErr_DuplicateName cloc cname]
                   | None \<Rightarrow>
                       \<comment> \<open>Elaborate data ctors in a temporary env where the datatype's type
                          variables are runtime. (This is valid, because the runtime-ness
                          of the type variables doesn't affect whether kind-checking of the
                          payload types will succeed; it only affects the payload types'
                          runtime-ness. See elab_type_TE_RuntimeTypeVars_irrelevant.)\<close>
                       (let payloadEnv = env
                              \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars,
                                TE_RuntimeTypeVars :=
                                  (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                  |\<union>| fset_of_list tyvars \<rparr>;
                            payloadElabEnv = elabEnv
                              \<lparr> EE_Typedefs :=
                                  tyvar_typedef_entries tyvars (EE_Typedefs elabEnv) \<rparr>
                        in case elab_data_ctors payloadEnv payloadElabEnv (DD_Ctors dd) of
                             Inl errs \<Rightarrow> Inl errs
                           | Inr ctorInfo \<Rightarrow>
                               \<comment> \<open>Another variable capture check.\<close>
                               (if isRealization \<and>
                                   realization_captures env elabEnv name
                                     (CoreTy_Datatype name [])
                                then Inl [TyErr_TypeVarCapture loc name]
                                else
                                  \<comment> \<open>Update the env and module with the new datatype
                                     (and realization if applicable).\<close>
                                  (let ctors = map (\<lambda>(cn, payload, _). (cn, payload)) ctorInfo;
                                       env1 = tyenv_add_datatype name tyvars ctors env;
                                       elabEnv1 = elabEnv
                                         \<lparr> EE_NullaryDataCtors :=
                                             fset_of_list
                                               (map fst (filter (\<lambda>(_, _, isNullary). isNullary) ctorInfo))
                                             |\<union>| EE_NullaryDataCtors elabEnv \<rparr>;
                                       m1 = m \<lparr> CM_TyEnv :=
                                                  tyenv_add_datatype name tyvars ctors
                                                    (CM_TyEnv m) \<rparr>
                                   \<comment> \<open>A realization must respect the alloc level, and runtime-ness,
                                      declared for the abstract type. (The datatype's alloc level
                                      and runtime-ness are computed in env1, where it is in scope.)\<close>
                                   in if isRealization \<and> name |\<in>| TE_RuntimeTypeVars env
                                         \<and> \<not> is_runtime_type env1 (CoreTy_Datatype name [])
                                      then Inl [TyErr_GhostRealizationOfRuntimeType loc name]
                                      else if isRealization \<and>
                                         \<not> realization_alloc_ok env1 name (CoreTy_Datatype name [])
                                      then Inl [TyErr_IncompatibleAllocLevel loc name]
                                      \<comment> \<open>The realization must not make a datatype contain itself
                                         (see realization_cyclic).\<close>
                                      else if isRealization \<and>
                                         realization_cyclic env1 name (CoreTy_Datatype name [])
                                      then Inl [TyErr_RecursiveDeclarations loc [name]]
                                      else if isRealization
                                      then Inr (apply_realization name
                                                  (CoreTy_Datatype name []) env1 elabEnv1 m1)
                                      else Inr (env1, elabEnv1, m1))))))))"


(* ========================================================================== *)
(* Typedefs                                                                   *)
(* ========================================================================== *)

(* Elaborate a typedef declaration. Cases:
    - A new extern type - `extern type T;` (with or without an alloc-level).
      This cannot be ghost and cannot have type variables. If T was previously declared
      as an abstract type then this also realizes the abstract type by the new extern type.

    - Realization - `type T = Foo;` after a previous `type T;` (or `ghost type T;`).
      Type variables are not allowed. If the type T was declared runtime (non-ghost), then
      `Foo` must also be runtime. Cyclic definitions are not allowed.

    - A new abstract type - `type T;` or `ghost type T;`.

    - An ordinary typedef - `type T = Foo;` where T was not previously declared.
      This is resolved entirely on the elaborator side (it is added to EE_Typedefs
      and never reaches Core).
*)
definition elab_typedef_decl ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> string fset \<Rightarrow> CoreModule \<Rightarrow> DeclTypedef
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_typedef_decl env elabEnv ownAbstract m dt =
    (let loc = DT_Location dt;
         name = DT_Name dt;
         tyvars = DT_TyArgs dt
     in if DT_Extern dt then
          \<comment> \<open>A new extern type. `ghost` or type variables are not allowed.\<close>
          (if DT_Ghost dt = Ghost then Inl [TyErr_GhostTypeMustBeAbstract loc]
           else if tyvars \<noteq> [] then Inl [TyErr_TypeArgsNotAllowed loc name]
           else let target = CoreTy_Extern name (alloc_level_to_core (DT_AllocLevel dt))
                in if name |\<in>| TE_TypeVars env then
                     \<comment> \<open>The new extern type is realizing an abstract type declaration.
                        Error checks: the abstract type must have been declared in this module
                        (not an import); the alloc level must be compatible with the
                        declaration; and no variable capture.\<close>
                     (if name |\<notin>| ownAbstract then Inl [TyErr_CannotRealizeImportedType loc name]
                      else if \<not> realization_alloc_ok env name target
                      then Inl [TyErr_IncompatibleAllocLevel loc name]
                      else if realization_captures env elabEnv name target
                      then Inl [TyErr_TypeVarCapture loc name]
                      else Inr (apply_realization name target env elabEnv m))
                   \<comment> \<open>Not a realization: just record it as a typedef with no parameters.\<close>
                   else if type_name_in_scope env elabEnv name
                   then Inl [TyErr_DuplicateName loc name]
                   else Inr (env,
                             elabEnv \<lparr> EE_Typedefs :=
                                 fmupd name ([], target) (EE_Typedefs elabEnv) \<rparr>,
                             m))
        else if name |\<in>| TE_TypeVars env then
          \<comment> \<open>Realization of an abstract type.\<close>
          \<comment> \<open>Check errors: realizing an imported type (not possible in renamer output),
             duplicate names, unexpected type arguments).\<close>
          (if name |\<notin>| ownAbstract then Inl [TyErr_CannotRealizeImportedType loc name]
           else case DT_Definition dt of
                  None \<Rightarrow> Inl [TyErr_DuplicateName loc name]
                | Some ty \<Rightarrow>
                    if tyvars \<noteq> [] then Inl [TyErr_TypeArgsNotAllowed loc name]
                    else
                      \<comment> \<open>Elaborate the provided RHS type.\<close>
                      (case elab_type env elabEnv Ghost ty of
                         Inl errs \<Rightarrow> Inl errs
                       | Inr target \<Rightarrow>
                           \<comment> \<open>If the target mentions the name being defined, this is circular
                              and not allowed (this should have been ruled out by earlier
                              checks, but it doesn't hurt to check it again).\<close>
                           if name \<in> type_tyvars target
                           then Inl [TyErr_SelfReferentialType loc name]
                           \<comment> \<open>Runtime abstract types must be realized by runtime types.\<close>
                           else if name |\<in>| TE_RuntimeTypeVars env
                                \<and> \<not> is_runtime_type env target
                           then Inl [TyErr_GhostRealizationOfRuntimeType loc name]
                           \<comment> \<open>Abstract types must be realized by complete types.\<close>
                           else if \<not> is_complete_type target
                           then Inl [TyErr_IncompleteTypeArgument loc]
                           \<comment> \<open>The realization must respect the declared alloc level.\<close>
                           else if \<not> realization_alloc_ok env name target
                           then Inl [TyErr_IncompatibleAllocLevel loc name]
                           \<comment> \<open>Variable capture check.\<close>
                           else if realization_captures env elabEnv name target
                           then Inl [TyErr_TypeVarCapture loc name]
                           \<comment> \<open>The realization must not make a datatype contain itself
                              (see realization_cyclic).\<close>
                           else if realization_cyclic env name target
                           then Inl [TyErr_RecursiveDeclarations loc [name]]
                           \<comment> \<open>Success: apply the realization.\<close>
                           else Inr (apply_realization name target env elabEnv m)))
        \<comment> \<open>Declaration of new abstract type, or a new ordinary typedef.
           Check for duplicate names.\<close>
        else if type_name_in_scope env elabEnv name then Inl [TyErr_DuplicateName loc name]
        else case DT_Definition dt of
               None \<Rightarrow>
                 \<comment> \<open>A new abstract type.\<close>
                 \<comment> \<open>Abstract types currently cannot have type variables.\<close>
                 (if tyvars \<noteq> [] then Inl [TyErr_TypeArgsNotAllowed loc name]
                  \<comment> \<open>An abstract type may not share its name with a bound type parameter anywhere
                     in scope. (This check should always pass on renamer output: abstract types are
                     dotted, type parameters undotted.)\<close>
                  else if name |\<in>| scope_bound_tyvars env elabEnv
                  then Inl [TyErr_TypeVarCapture loc name]
                  else
                    \<comment> \<open>Add the new abstract type to the env and module.\<close>
                    Inr (tyenv_add_abstract_type name (DT_Ghost dt)
                           (alloc_level_to_core (DT_AllocLevel dt)) env,
                         elabEnv \<lparr> EE_Typedefs :=
                             fmupd name ([], CoreTy_Var name) (EE_Typedefs elabEnv) \<rparr>,
                         m \<lparr> CM_TyEnv :=
                               tyenv_add_abstract_type name (DT_Ghost dt)
                                 (alloc_level_to_core (DT_AllocLevel dt)) (CM_TyEnv m) \<rparr>))
             | Some ty \<Rightarrow>
                 \<comment> \<open>An ordinary transparent typedef.\<close>
                 \<comment> \<open>Type variables allowed, so long as they are distinct.\<close>
                 (case first_duplicate_name (\<lambda>x. x) tyvars of
                    Some dup \<Rightarrow> Inl [TyErr_DuplicateName loc dup]
                  | None \<Rightarrow>
                      \<comment> \<open>Check variable capture.\<close>
                      if binder_captures env m tyvars
                      then Inl [TyErr_TypeVarCapture loc name]
                      else
                        \<comment> \<open>Elaborate the rhs type, in a suitable env, and in Ghost mode. Note
                           it doesn't matter whether the type vars are runtime or not here
                           (see elab_type_TE_RuntimeTypeVars_irrelevant).\<close>
                        (let tdEnv = env \<lparr> TE_TypeVars :=
                                             TE_TypeVars env |\<union>| fset_of_list tyvars \<rparr>;
                             tdElabEnv = elabEnv \<lparr> EE_Typedefs :=
                                             tyvar_typedef_entries tyvars (EE_Typedefs elabEnv) \<rparr>
                         in case elab_type tdEnv tdElabEnv Ghost ty of
                              Inl errs \<Rightarrow> Inl errs
                            | Inr target \<Rightarrow>
                                \<comment> \<open>Elaboration successful: add typedef to ElabEnv.\<close>
                                Inr (env,
                                     elabEnv \<lparr> EE_Typedefs :=
                                         fmupd name (tyvars, target) (EE_Typedefs elabEnv) \<rparr>,
                                     m))))"


(* ========================================================================== *)
(* Array dimensions                                                           *)
(* ========================================================================== *)

(* Evaluate a fixed array-dimension term to an integer literal.

   elab_dimension (ElabType.thy) accepts only integer literals, but Babylon
   allows any compile-time constant expression of type u64 as a dimension
   (e.g. "i32[SIZE]" where SIZE is a global constant). So, before a
   declaration is elaborated, every fixed-dimension term in it is passed
   through this function (via map_dims_declaration).

   An integer literal is returned unchanged. Any other term is elaborated as
   a non-ghost constant of type u64 (elab_const_rhs, which also checks that
   the term is a compile-time constant) and then evaluated with fold_const,
   against the global constants visible at this point (globalVals). The
   resulting value is turned back into a literal.

   The term is elaborated against the module-level env, so only global
   (non-ghost) constants can be mentioned; local variables and function
   parameters cannot. The renamer resolves such names successfully (they are
   in scope syntactically), so elab_const_rhs reports them as
   TyErr_NameNotFound; that is turned into TyErr_NotCompileTimeConstant
   here, since the real problem is that the dimension mentions something
   that isn't a compile-time constant. *)
definition dim_term_error :: "TypeError \<Rightarrow> TypeError" where
  "dim_term_error err =
    (case err of
       TyErr_NameNotFound nloc _ \<Rightarrow> TyErr_NotCompileTimeConstant nloc
     | _ \<Rightarrow> err)"

definition eval_dim_term ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> (string, CoreValue) fmap \<Rightarrow> BabTerm
   \<Rightarrow> TypeError list + BabTerm" where
  "eval_dim_term env elabEnv globalVals tm =
    (case tm of
       BabTm_Literal _ (BabLit_Int _) \<Rightarrow> Inr tm
     | _ \<Rightarrow>
       (let loc = bab_term_location tm
        in case elab_const_rhs env elabEnv NotGhost loc
                               (CoreTy_FiniteInt Unsigned IntBits_64) tm of
             Inl errs \<Rightarrow> Inl (map dim_term_error errs)
           | Inr coreTm \<Rightarrow>
               (case fold_const globalVals loc coreTm of
                  Inl errs \<Rightarrow> Inl errs
                | Inr (CV_FiniteInt Unsigned IntBits_64 n) \<Rightarrow>
                    Inr (BabTm_Literal loc (BabLit_Int n))
                | Inr _ \<Rightarrow> Inl [TyErr_InvalidArrayDimension loc])))"


(* ========================================================================== *)
(* The main fold                                                              *)
(* ========================================================================== *)

(* Elaborate a single (dimension-rewritten) declaration: dispatches to one of
   the above functions. ctxGlobals (the dependency context's global-constant
   values) is only needed by the const case, for compile-time initializer
   evaluation. *)
fun elab_declaration_dispatch ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> string fset \<Rightarrow> (string, CoreValue) fmap \<Rightarrow> CoreModule
   \<Rightarrow> BabDeclaration
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m (BabDecl_Const dc) =
     elab_const_decl env elabEnv ctxGlobals m dc"
| "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m (BabDecl_Function df) =
     elab_function_decl env elabEnv m df"
| "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m (BabDecl_Datatype dd) =
     elab_datatype_decl env elabEnv ownAbstract m dd"
| "elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m (BabDecl_Typedef dt) =
     elab_typedef_decl env elabEnv ownAbstract m dt"

(* Elaborate a single declaration: first rewrite its array dimensions to
   literals (eval_dim_term, evaluated against the imported constants together
   with the constants of this module elaborated so far), then dispatch. *)
definition elab_declaration ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> string fset \<Rightarrow> (string, CoreValue) fmap \<Rightarrow> CoreModule
   \<Rightarrow> BabDeclaration
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_declaration env elabEnv ownAbstract ctxGlobals m d =
    (case map_dims_declaration (eval_dim_term env elabEnv (ctxGlobals ++\<^sub>f CM_GlobalVars m)) d of
       Inl errs \<Rightarrow> Inl errs
     | Inr d' \<Rightarrow> elab_declaration_dispatch env elabEnv ownAbstract ctxGlobals m d')"

(* Elaborate a declaration list, threading the state triple and stopping at
   the first failing declaration. *)
fun elab_declaration_list ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> string fset \<Rightarrow> (string, CoreValue) fmap \<Rightarrow> CoreModule
   \<Rightarrow> BabDeclaration list
   \<Rightarrow> TypeError list + (CoreTyEnv \<times> ElabEnv \<times> CoreModule)" where
  "elab_declaration_list env elabEnv ownAbstract ctxGlobals m [] = Inr (env, elabEnv, m)"
| "elab_declaration_list env elabEnv ownAbstract ctxGlobals m (d # ds) =
    (case elab_declaration env elabEnv ownAbstract ctxGlobals m d of
       Inl errs1 \<Rightarrow>
         (case elab_declaration_list env elabEnv ownAbstract ctxGlobals m ds of
            Inl errs2 \<Rightarrow> Inl (errs1 @ errs2)
          | Inr _ \<Rightarrow> Inl errs1)
     | Inr (env', elabEnv', m') \<Rightarrow>
         elab_declaration_list env' elabEnv' ownAbstract ctxGlobals m' ds)"

(* ========================================================================== *)
(* Type-variable binder name check                                            *)
(* ========================================================================== *)

(* The type-variable names a declaration binds: a function's or datatype's
   type parameters; a typedef's parameters plus, for "type T;", the abstract
   type name itself (which enters TE_TypeVars). Constants bind none. *)
fun decl_tyvar_binders :: "BabDeclaration \<Rightarrow> string list" where
  "decl_tyvar_binders (BabDecl_Const dc) = []"
| "decl_tyvar_binders (BabDecl_Function df) = DF_TyArgs df"
| "decl_tyvar_binders (BabDecl_Datatype dd) = DD_TyArgs dd"
| "decl_tyvar_binders (BabDecl_Typedef dt) = DT_Name dt # DT_TyArgs dt"

(* Reject any declaration that binds a type variable that begins with a '?'.
   This is needed to establish `decl_tyvars_fresh_ok` in the proofs; the
   check should never fire on "real" input, because the parser never creates
   such names. *)
definition check_decl_tyvar_names :: "BabDeclaration \<Rightarrow> TypeError list" where
  "check_decl_tyvar_names d =
     concat (map (\<lambda>n. if n \<noteq> [] \<and> hd n = CHR ''?''
                      then [TyErr_UnexpectedNameClash (bab_declaration_location d)]
                      else [])
                 (decl_tyvar_binders d))"

(* Top-level entry point: elaborate a (dependency-ordered) declaration list in
   the given context, producing the elaborated CoreModule and the final ElabEnv.
   The type-variable names are also checked for '?' characters (check_decl_tyvar_names). *)
definition elab_declarations ::
  "CoreTyEnv \<Rightarrow> ElabEnv \<Rightarrow> string fset \<Rightarrow> (string, CoreValue) fmap \<Rightarrow> BabDeclaration list
   \<Rightarrow> TypeError list + (CoreModule \<times> ElabEnv)" where
  "elab_declarations env elabEnv ownAbstract ctxGlobals decls =
    (let nameErrs = concat (map check_decl_tyvar_names decls)
     in if nameErrs \<noteq> [] then Inl nameErrs
        else case elab_declaration_list env elabEnv ownAbstract ctxGlobals
                                        empty_core_module decls of
               Inl errs \<Rightarrow> Inl errs
             | Inr (_, elabEnv', m) \<Rightarrow> Inr (m, elabEnv'))"

end
