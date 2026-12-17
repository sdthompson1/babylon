theory CoreFreeVars
  imports CoreSyntax "HOL-Library.FSet"
begin

(* ========================================================================== *)
(* Datatypes mentioned by a type                                              *)
(* ========================================================================== *)

fun type_datatypes :: "CoreType \<Rightarrow> string set" where
  "type_datatypes (CoreTy_Datatype dt args) = insert dt (\<Union>(set (map type_datatypes args)))"
| "type_datatypes CoreTy_Bool = {}"
| "type_datatypes (CoreTy_FiniteInt _ _) = {}"
| "type_datatypes CoreTy_MathInt = {}"
| "type_datatypes CoreTy_MathReal = {}"
| "type_datatypes (CoreTy_Record flds) = \<Union>(set (map (type_datatypes \<circ> snd) flds))"
| "type_datatypes (CoreTy_Array elemTy dims) = type_datatypes elemTy"
| "type_datatypes (CoreTy_Var n) = {}"
| "type_datatypes (CoreTy_Extern _ _) = {}"

fun type_datatype_list :: "CoreType \<Rightarrow> string list" where
  "type_datatype_list (CoreTy_Datatype dtName args) = dtName # concat (map type_datatype_list args)"
| "type_datatype_list (CoreTy_Record flds) = concat (map (\<lambda>fld. type_datatype_list (snd fld)) flds)"
| "type_datatype_list (CoreTy_Array elemTy dims) = type_datatype_list elemTy"
| "type_datatype_list _ = []"

lemma set_type_datatype_list: "set (type_datatype_list ty) = type_datatypes ty"
  by (induction ty) (auto simp: case_prod_beta)


(* ========================================================================== *)
(* Type variables of a type                                                   *)
(* ========================================================================== *)

(* Type variables in a type *)
fun type_tyvars :: "CoreType \<Rightarrow> string set" where
  "type_tyvars (CoreTy_Datatype _ tyargs) = \<Union>(set (map type_tyvars tyargs))"
| "type_tyvars CoreTy_Bool = {}"
| "type_tyvars (CoreTy_FiniteInt _ _) = {}"
| "type_tyvars CoreTy_MathInt = {}"
| "type_tyvars CoreTy_MathReal = {}"
| "type_tyvars (CoreTy_Record flds) = \<Union>(set (map (type_tyvars \<circ> snd) flds))"
| "type_tyvars (CoreTy_Array elemTy dims) = type_tyvars elemTy"
| "type_tyvars (CoreTy_Var n) = {n}"
| "type_tyvars (CoreTy_Extern _ _) = {}"

(* Executable version of type_tyvars, returning a list (possibly with duplicates) *)
fun type_tyvars_list :: "CoreType \<Rightarrow> string list" where
  "type_tyvars_list (CoreTy_Datatype _ args) = concat (map type_tyvars_list args)"
| "type_tyvars_list CoreTy_Bool = []"
| "type_tyvars_list (CoreTy_FiniteInt _ _) = []"
| "type_tyvars_list CoreTy_MathInt = []"
| "type_tyvars_list CoreTy_MathReal = []"
| "type_tyvars_list (CoreTy_Record flds) = concat (map (type_tyvars_list \<circ> snd) flds)"
| "type_tyvars_list (CoreTy_Array elemTy _) = type_tyvars_list elemTy"
| "type_tyvars_list (CoreTy_Var n) = [n]"
| "type_tyvars_list (CoreTy_Extern _ _) = []"

(* Collect all type variables in a list of types *)
definition list_tyvars :: "CoreType list \<Rightarrow> string set" where
  "list_tyvars tys = \<Union>(set (map type_tyvars tys))"

(* Check if type variable n occurs in type ty *)
definition occurs :: "string \<Rightarrow> CoreType \<Rightarrow> bool" where
  "occurs n ty = (n \<in> type_tyvars ty)"

(* Type variables in a type are finite *)
lemma finite_type_tyvars: "finite (type_tyvars ty)"
  by (induct ty) auto

(* Type variables in a list of types are finite *)
lemma finite_list_tyvars: "finite (list_tyvars tys)"
  using list_tyvars_def finite_type_tyvars by auto

(* type_tyvars_list collects the same set as type_tyvars *)
lemma set_type_tyvars_list: "set (type_tyvars_list ty) = type_tyvars ty"
  by (induct ty) auto


(* ========================================================================== *)
(* Free (term) variables of a core term                                       *)
(* ========================================================================== *)

(* Free variables of a core term *)
fun core_term_free_vars :: "CoreTerm \<Rightarrow> string fset" where
  "core_term_free_vars (CoreTm_LitBool _) = {||}"
| "core_term_free_vars (CoreTm_LitInt _) = {||}"
| "core_term_free_vars (CoreTm_LitArray _ tms) = ffUnion (fset_of_list (map core_term_free_vars tms))"
| "core_term_free_vars (CoreTm_Var name) = {|name|}"
| "core_term_free_vars (CoreTm_Cast _ tm) = core_term_free_vars tm"
| "core_term_free_vars (CoreTm_Unop _ tm) = core_term_free_vars tm"
| "core_term_free_vars (CoreTm_Binop _ lhs rhs) =
    core_term_free_vars lhs |\<union>| core_term_free_vars rhs"
| "core_term_free_vars (CoreTm_Let var rhs body) =
    core_term_free_vars rhs |\<union>| (core_term_free_vars body |-| {|var|})"
| "core_term_free_vars (CoreTm_Quantifier _ var _ body) =
    core_term_free_vars body |-| {|var|}"
| "core_term_free_vars (CoreTm_FunctionCall _ _ tmArgs) =
    ffUnion (fset_of_list (map core_term_free_vars tmArgs))"
| "core_term_free_vars (CoreTm_VariantCtor _ _ payload) = core_term_free_vars payload"
| "core_term_free_vars (CoreTm_Record flds) =
    ffUnion (fset_of_list (map (core_term_free_vars \<circ> snd) flds))"
| "core_term_free_vars (CoreTm_RecordProj tm _) = core_term_free_vars tm"
| "core_term_free_vars (CoreTm_VariantProj tm _) = core_term_free_vars tm"
| "core_term_free_vars (CoreTm_ArrayProj arr idxs) =
    core_term_free_vars arr |\<union>| ffUnion (fset_of_list (map core_term_free_vars idxs))"
| "core_term_free_vars (CoreTm_Match scrut arms) =
    core_term_free_vars scrut |\<union>| ffUnion (fset_of_list (map (core_term_free_vars \<circ> snd) arms))"
| "core_term_free_vars (CoreTm_Sizeof tm) = core_term_free_vars tm"
| "core_term_free_vars (CoreTm_Allocated tm) = core_term_free_vars tm"
| "core_term_free_vars (CoreTm_Default _) = {||}"

(* Membership in ffUnion (f |`| fset_of_list xs) reduces to a list quantifier
   over the underlying list. Useful for case-splits on the recursive shapes
   used by core_term_free_vars (CoreTm_LitArray, CoreTm_FunctionCall,
   CoreTm_Record, CoreTm_ArrayProj, CoreTm_Match). The simp set normalises
   fset_of_list (map f xs) to f |`| fset_of_list xs, so we state the lemma
   in the normalised form. *)
lemma fmember_ffUnion_fimage_fset_of_list_iff:
  "x |\<in>| ffUnion (f |`| fset_of_list xs) \<longleftrightarrow> (\<exists>y \<in> set xs. x |\<in>| f y)"
  by (induction xs) auto


(* ========================================================================== *)
(* Free type variables of a core term                                         *)
(* ========================================================================== *)

(* Type variables appearing in the types syntactically embedded in a term.
   Only seven constructors carry an embedded type (the ones on which
   core_term_type runs is_well_kinded / is_runtime_type); the rest just
   recurse into subterms. *)
fun core_term_free_tyvars :: "CoreTerm \<Rightarrow> string set" where
  "core_term_free_tyvars (CoreTm_LitBool _) = {}"
| "core_term_free_tyvars (CoreTm_LitInt _) = {}"
| "core_term_free_tyvars (CoreTm_LitArray elemTy tms) =
    type_tyvars elemTy \<union> \<Union>(set (map core_term_free_tyvars tms))"
| "core_term_free_tyvars (CoreTm_Var _) = {}"
| "core_term_free_tyvars (CoreTm_Cast targetTy tm) =
    type_tyvars targetTy \<union> core_term_free_tyvars tm"
| "core_term_free_tyvars (CoreTm_Unop _ tm) = core_term_free_tyvars tm"
| "core_term_free_tyvars (CoreTm_Binop _ lhs rhs) =
    core_term_free_tyvars lhs \<union> core_term_free_tyvars rhs"
| "core_term_free_tyvars (CoreTm_Let _ rhs body) =
    core_term_free_tyvars rhs \<union> core_term_free_tyvars body"
| "core_term_free_tyvars (CoreTm_Quantifier _ _ varTy body) =
    type_tyvars varTy \<union> core_term_free_tyvars body"
| "core_term_free_tyvars (CoreTm_FunctionCall _ tyArgs tmArgs) =
    \<Union>(set (map type_tyvars tyArgs)) \<union> \<Union>(set (map core_term_free_tyvars tmArgs))"
| "core_term_free_tyvars (CoreTm_VariantCtor _ tyArgs payload) =
    \<Union>(set (map type_tyvars tyArgs)) \<union> core_term_free_tyvars payload"
| "core_term_free_tyvars (CoreTm_Record flds) =
    \<Union>(set (map (core_term_free_tyvars \<circ> snd) flds))"
| "core_term_free_tyvars (CoreTm_RecordProj tm _) = core_term_free_tyvars tm"
| "core_term_free_tyvars (CoreTm_VariantProj tm _) = core_term_free_tyvars tm"
| "core_term_free_tyvars (CoreTm_ArrayProj arr idxs) =
    core_term_free_tyvars arr \<union> \<Union>(set (map core_term_free_tyvars idxs))"
| "core_term_free_tyvars (CoreTm_Match scrut arms) =
    core_term_free_tyvars scrut \<union> \<Union>(set (map (core_term_free_tyvars \<circ> snd) arms))"
| "core_term_free_tyvars (CoreTm_Sizeof tm) = core_term_free_tyvars tm"
| "core_term_free_tyvars (CoreTm_Allocated tm) = core_term_free_tyvars tm"
| "core_term_free_tyvars (CoreTm_Default ty) = type_tyvars ty"

(* Executable version of core_term_free_tyvars, returning a list (possibly with duplicates). *)
fun core_term_free_tyvars_list :: "CoreTerm \<Rightarrow> string list" where
  "core_term_free_tyvars_list (CoreTm_LitBool _) = []"
| "core_term_free_tyvars_list (CoreTm_LitInt _) = []"
| "core_term_free_tyvars_list (CoreTm_LitArray elemTy tms) =
    type_tyvars_list elemTy @ concat (map core_term_free_tyvars_list tms)"
| "core_term_free_tyvars_list (CoreTm_Var _) = []"
| "core_term_free_tyvars_list (CoreTm_Cast targetTy tm) =
    type_tyvars_list targetTy @ core_term_free_tyvars_list tm"
| "core_term_free_tyvars_list (CoreTm_Unop _ tm) = core_term_free_tyvars_list tm"
| "core_term_free_tyvars_list (CoreTm_Binop _ lhs rhs) =
    core_term_free_tyvars_list lhs @ core_term_free_tyvars_list rhs"
| "core_term_free_tyvars_list (CoreTm_Let _ rhs body) =
    core_term_free_tyvars_list rhs @ core_term_free_tyvars_list body"
| "core_term_free_tyvars_list (CoreTm_Quantifier _ _ varTy body) =
    type_tyvars_list varTy @ core_term_free_tyvars_list body"
| "core_term_free_tyvars_list (CoreTm_FunctionCall _ tyArgs tmArgs) =
    concat (map type_tyvars_list tyArgs) @ concat (map core_term_free_tyvars_list tmArgs)"
| "core_term_free_tyvars_list (CoreTm_VariantCtor _ tyArgs payload) =
    concat (map type_tyvars_list tyArgs) @ core_term_free_tyvars_list payload"
| "core_term_free_tyvars_list (CoreTm_Record flds) =
    concat (map (core_term_free_tyvars_list \<circ> snd) flds)"
| "core_term_free_tyvars_list (CoreTm_RecordProj tm _) = core_term_free_tyvars_list tm"
| "core_term_free_tyvars_list (CoreTm_VariantProj tm _) = core_term_free_tyvars_list tm"
| "core_term_free_tyvars_list (CoreTm_ArrayProj arr idxs) =
    core_term_free_tyvars_list arr @ concat (map core_term_free_tyvars_list idxs)"
| "core_term_free_tyvars_list (CoreTm_Match scrut arms) =
    core_term_free_tyvars_list scrut @ concat (map (core_term_free_tyvars_list \<circ> snd) arms)"
| "core_term_free_tyvars_list (CoreTm_Sizeof tm) = core_term_free_tyvars_list tm"
| "core_term_free_tyvars_list (CoreTm_Allocated tm) = core_term_free_tyvars_list tm"
| "core_term_free_tyvars_list (CoreTm_Default ty) = type_tyvars_list ty"

(* core_term_free_tyvars_list collects the same set as core_term_free_tyvars. *)
lemma set_core_term_free_tyvars_list [simp]:
  "set (core_term_free_tyvars_list tm) = core_term_free_tyvars tm"
  by (induction tm) (auto simp: set_type_tyvars_list)


(* ========================================================================== *)
(* Free (term) variables of a core statement                                  *)
(* ========================================================================== *)

(* Variables bound by a statement for the subsequent statements in the
   enclosing statement list. These are exactly the statements for which
   core_statement_type extends the local-variable environment (VarDecl,
   VarDeclCall, Fix, Obtain). *)
fun core_statement_bound_vars :: "CoreStatement \<Rightarrow> string fset" where
  "core_statement_bound_vars (CoreStmt_VarDecl _ varName _ _ _) = {|varName|}"
| "core_statement_bound_vars (CoreStmt_VarDeclCall _ varName _ _ _ _ _) = {|varName|}"
| "core_statement_bound_vars (CoreStmt_Fix varName _) = {|varName|}"
| "core_statement_bound_vars (CoreStmt_Obtain _ varName _ _) = {|varName|}"
| "core_statement_bound_vars _ = {||}"

(* Free variables of a statement, and of a statement list. In a statement
   list, a variable bound by VarDecl/VarDeclCall/Fix/Obtain is in scope for
   the remaining statements, so it is removed from their free variables. *)
fun core_statement_free_vars :: "CoreStatement \<Rightarrow> string fset"
and core_statement_list_free_vars :: "CoreStatement list \<Rightarrow> string fset" where
  "core_statement_free_vars (CoreStmt_VarDecl _ _ _ _ initTm) = core_term_free_vars initTm"
| "core_statement_free_vars (CoreStmt_VarDeclCall _ _ _ _ _ _ argTms) =
    ffUnion (fset_of_list (map core_term_free_vars argTms))"
| "core_statement_free_vars (CoreStmt_Fix _ _) = {||}"
| "core_statement_free_vars (CoreStmt_Obtain _ varName _ condTm) =
    core_term_free_vars condTm |-| {|varName|}"
| "core_statement_free_vars (CoreStmt_Use witnessTm) = core_term_free_vars witnessTm"
| "core_statement_free_vars (CoreStmt_Assign _ lhsTm rhsTm) =
    core_term_free_vars lhsTm |\<union>| core_term_free_vars rhsTm"
| "core_statement_free_vars (CoreStmt_AssignCall _ lhsTm _ _ _ argTms) =
    core_term_free_vars lhsTm |\<union>| ffUnion (fset_of_list (map core_term_free_vars argTms))"
| "core_statement_free_vars (CoreStmt_Swap _ lhsTm rhsTm) =
    core_term_free_vars lhsTm |\<union>| core_term_free_vars rhsTm"
| "core_statement_free_vars (CoreStmt_Return tm) = core_term_free_vars tm"
| "core_statement_free_vars (CoreStmt_Assert condOpt proofBody) =
    (case condOpt of None \<Rightarrow> {||} | Some condTm \<Rightarrow> core_term_free_vars condTm)
    |\<union>| core_statement_list_free_vars proofBody"
| "core_statement_free_vars (CoreStmt_Assume tm) = core_term_free_vars tm"
| "core_statement_free_vars (CoreStmt_While _ condTm invars decrTm body) =
    core_term_free_vars condTm
    |\<union>| ffUnion (fset_of_list (map core_term_free_vars invars))
    |\<union>| (case decrTm of None \<Rightarrow> {||} | Some tm \<Rightarrow> core_term_free_vars tm)
    |\<union>| core_statement_list_free_vars body"
| "core_statement_free_vars (CoreStmt_Match _ scrut arms) =
    core_term_free_vars scrut
    |\<union>| ffUnion (fset_of_list (map (core_statement_list_free_vars \<circ> snd) arms))"
| "core_statement_free_vars (CoreStmt_ShowHide _ _) = {||}"
| "core_statement_free_vars (CoreStmt_Block body) = core_statement_list_free_vars body"

| "core_statement_list_free_vars [] = {||}"
| "core_statement_list_free_vars (stmt # stmts) =
    core_statement_free_vars stmt
    |\<union>| (core_statement_list_free_vars stmts |-| core_statement_bound_vars stmt)"

end
