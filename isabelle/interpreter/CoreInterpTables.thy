theory CoreInterpTables
  imports CoreInterpPreservation CoreInterpLvalueRel
begin

(* The interpreter and the constructor tables.

   The interpreter reads the tables IS_Datatypes, IS_DataCtors and
   IS_DataCtorsByType of the state in two places: default_value looks a
   datatype and its first constructor up (a failed lookup is a TypeError), and
   values_of_type (Quantifier terms and Obtain statements) reads the set of
   all values of a type off them.

   This theory compares a run in a state `big` with the run in a state `small`
   that differs from it only in having smaller tables (tables_sub). For code
   without Quantifier and Obtain (the "quantifier-free" predicates below), the
   run in `small` is either a TypeError or the same as the run in `big`,
   errors included (interp_tables). The forms for callers are at the end.

   These are facts about the interpreter alone; no typing is involved. *)


(* ========================================================================== *)
(* Quantifier-free code *)
(* ========================================================================== *)

(* A term is quantifier-free if no CoreTm_Quantifier occurs in it. *)
fun core_term_quantifier_free :: "CoreTerm \<Rightarrow> bool" where
  "core_term_quantifier_free (CoreTm_LitBool _) = True"
| "core_term_quantifier_free (CoreTm_LitInt _) = True"
| "core_term_quantifier_free (CoreTm_LitArray _ tms) =
    list_all core_term_quantifier_free tms"
| "core_term_quantifier_free (CoreTm_Var _) = True"
| "core_term_quantifier_free (CoreTm_Cast _ tm) = core_term_quantifier_free tm"
| "core_term_quantifier_free (CoreTm_Unop _ tm) = core_term_quantifier_free tm"
| "core_term_quantifier_free (CoreTm_Binop _ tm1 tm2) =
    (core_term_quantifier_free tm1 \<and> core_term_quantifier_free tm2)"
| "core_term_quantifier_free (CoreTm_Let _ rhs body) =
    (core_term_quantifier_free rhs \<and> core_term_quantifier_free body)"
| "core_term_quantifier_free (CoreTm_Quantifier _ _ _ _) = False"
| "core_term_quantifier_free (CoreTm_FunctionCall _ _ args) =
    list_all core_term_quantifier_free args"
| "core_term_quantifier_free (CoreTm_VariantCtor _ _ arg) = core_term_quantifier_free arg"
| "core_term_quantifier_free (CoreTm_Record flds) =
    list_all (\<lambda>(_, tm). core_term_quantifier_free tm) flds"
| "core_term_quantifier_free (CoreTm_RecordProj tm _) = core_term_quantifier_free tm"
| "core_term_quantifier_free (CoreTm_VariantProj tm _) = core_term_quantifier_free tm"
| "core_term_quantifier_free (CoreTm_ArrayProj tm idxs) =
    (core_term_quantifier_free tm \<and> list_all core_term_quantifier_free idxs)"
| "core_term_quantifier_free (CoreTm_Match scrut arms) =
    (core_term_quantifier_free scrut
     \<and> list_all (\<lambda>(_, body). core_term_quantifier_free body) arms)"
| "core_term_quantifier_free (CoreTm_Sizeof tm) = core_term_quantifier_free tm"
| "core_term_quantifier_free (CoreTm_Allocated tm) = core_term_quantifier_free tm"
| "core_term_quantifier_free (CoreTm_Default _) = True"

(* A statement is quantifier-free if no CoreStmt_Obtain occurs in it and
   every term in it is quantifier-free. *)
fun core_statement_quantifier_free :: "CoreStatement \<Rightarrow> bool"
and core_statement_list_quantifier_free :: "CoreStatement list \<Rightarrow> bool" where
  "core_statement_quantifier_free (CoreStmt_VarDecl _ _ _ _ initTm) =
    core_term_quantifier_free initTm"
| "core_statement_quantifier_free (CoreStmt_VarDeclCall _ _ _ _ _ _ argTms) =
    list_all core_term_quantifier_free argTms"
| "core_statement_quantifier_free (CoreStmt_Fix _ _) = True"
| "core_statement_quantifier_free (CoreStmt_Obtain _ _ _ _) = False"
| "core_statement_quantifier_free (CoreStmt_Use tm) = core_term_quantifier_free tm"
| "core_statement_quantifier_free (CoreStmt_Assign _ lhs rhs) =
    (core_term_quantifier_free lhs \<and> core_term_quantifier_free rhs)"
| "core_statement_quantifier_free (CoreStmt_AssignCall _ lhs _ _ _ argTms) =
    (core_term_quantifier_free lhs \<and> list_all core_term_quantifier_free argTms)"
| "core_statement_quantifier_free (CoreStmt_Swap _ lhs rhs) =
    (core_term_quantifier_free lhs \<and> core_term_quantifier_free rhs)"
| "core_statement_quantifier_free (CoreStmt_Return tm) = core_term_quantifier_free tm"
| "core_statement_quantifier_free (CoreStmt_Assert condOpt proofBody) =
    ((case condOpt of None \<Rightarrow> True | Some tm \<Rightarrow> core_term_quantifier_free tm)
     \<and> core_statement_list_quantifier_free proofBody)"
| "core_statement_quantifier_free (CoreStmt_Assume tm) = core_term_quantifier_free tm"
| "core_statement_quantifier_free (CoreStmt_While _ condTm invars decrTm body) =
    (core_term_quantifier_free condTm
     \<and> list_all core_term_quantifier_free invars
     \<and> (case decrTm of None \<Rightarrow> True | Some tm \<Rightarrow> core_term_quantifier_free tm)
     \<and> core_statement_list_quantifier_free body)"
| "core_statement_quantifier_free (CoreStmt_Match _ scrut arms) =
    (core_term_quantifier_free scrut
     \<and> list_all (\<lambda>(_, body). core_statement_list_quantifier_free body) arms)"
| "core_statement_quantifier_free (CoreStmt_ShowHide _ _) = True"
| "core_statement_quantifier_free (CoreStmt_Block body) =
    core_statement_list_quantifier_free body"

| "core_statement_list_quantifier_free [] = True"
| "core_statement_list_quantifier_free (stmt # stmts) =
    (core_statement_quantifier_free stmt \<and> core_statement_list_quantifier_free stmts)"

(* A function table is quantifier-free if every body in it is, and no function
   has a contract or a decreases-term. *)
definition funs_quantifier_free :: "(string, 'w InterpFun) fmap \<Rightarrow> bool" where
  "funs_quantifier_free funs \<longleftrightarrow>
     (\<forall>name f. fmlookup funs name = Some f
                \<longrightarrow> IF_Requires f = [] \<and> IF_Ensures f = [] \<and> IF_Decreases f = None
                  \<and> (\<forall>body. IF_Body f = Inl body
                             \<longrightarrow> core_statement_list_quantifier_free body))"

lemma funs_quantifier_freeD:
  assumes "funs_quantifier_free funs" and "fmlookup funs name = Some f"
  shows "IF_Requires f = []" and "IF_Ensures f = []" and "IF_Decreases f = None"
    and "\<And>body. IF_Body f = Inl body \<Longrightarrow> core_statement_list_quantifier_free body"
  using assms unfolding funs_quantifier_free_def by blast+

lemma core_term_quantifier_free_fields:
  "list_all (\<lambda>(_, tm). core_term_quantifier_free tm) flds
   \<Longrightarrow> list_all core_term_quantifier_free (map snd flds)"
  by (simp add: list_all_iff case_prod_unfold)

lemma core_term_quantifier_free_arm:
  "list_all (\<lambda>(_, body). core_term_quantifier_free body) arms \<Longrightarrow> armTm \<in> snd ` set arms
   \<Longrightarrow> core_term_quantifier_free armTm"
  by (auto simp: list_all_iff)

lemma core_statement_list_quantifier_free_arm:
  "list_all (\<lambda>(_, body). core_statement_list_quantifier_free body) arms
   \<Longrightarrow> armStmts \<in> snd ` set arms \<Longrightarrow> core_statement_list_quantifier_free armStmts"
  by (auto simp: list_all_iff)


(* ========================================================================== *)
(* A state with smaller tables *)
(* ========================================================================== *)

(* small is big with other tables, and the constructor tables of small are
   parts of those of big. (IS_Datatypes is only read by values_of_type, so
   nothing is asked of it.) *)
definition tables_sub :: "'w InterpState \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "tables_sub small big \<longleftrightarrow>
     small = big \<lparr> IS_Datatypes := IS_Datatypes small,
                   IS_DataCtors := IS_DataCtors small,
                   IS_DataCtorsByType := IS_DataCtorsByType small \<rparr>
   \<and> IS_DataCtors small \<subseteq>\<^sub>f IS_DataCtors big
   \<and> IS_DataCtorsByType small \<subseteq>\<^sub>f IS_DataCtorsByType big"

(* The proofs work with the three tables of the small state as a parameter T,
   and with the small state as a function of the big one. *)
type_synonym ctor_tables =
  "(string, nat) fmap \<times> (string, string \<times> string list \<times> CoreType) fmap
   \<times> (string, string list) fmap"

definition with_tables :: "ctor_tables \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState" where
  "with_tables T st = st \<lparr> IS_Datatypes := fst T,
                           IS_DataCtors := fst (snd T),
                           IS_DataCtorsByType := snd (snd T) \<rparr>"

(* The constructor tables of T are parts of those of the state. *)
definition tables_within :: "ctor_tables \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "tables_within T st \<longleftrightarrow>
     fst (snd T) \<subseteq>\<^sub>f IS_DataCtors st \<and> snd (snd T) \<subseteq>\<^sub>f IS_DataCtorsByType st"

lemma tables_sub_iff:
  "tables_sub small big \<longleftrightarrow> (\<exists>T. small = with_tables T big \<and> tables_within T big)"
proof
  assume ts: "tables_sub small big"
  let ?T = "(IS_Datatypes small, IS_DataCtors small, IS_DataCtorsByType small)"
  from ts have "small = with_tables ?T big" and "tables_within ?T big"
    by (simp_all add: tables_sub_def with_tables_def tables_within_def)
  thus "\<exists>T. small = with_tables T big \<and> tables_within T big" by blast
next
  assume "\<exists>T. small = with_tables T big \<and> tables_within T big"
  then obtain T where "small = with_tables T big" and "tables_within T big" by blast
  thus "tables_sub small big"
    by (simp add: tables_sub_def with_tables_def tables_within_def)
qed

lemma tables_sub_with_tables:
  "tables_within T big \<Longrightarrow> tables_sub (with_tables T big) big"
  unfolding tables_sub_iff by blast

lemma tables_sub_refl: "tables_sub st st"
  by (simp add: tables_sub_def fmsubset_alt_def fmpred_iff)

lemma with_tables_sel [simp]:
  "IS_Globals (with_tables T st) = IS_Globals st"
  "IS_Locals (with_tables T st) = IS_Locals st"
  "IS_Refs (with_tables T st) = IS_Refs st"
  "IS_Store (with_tables T st) = IS_Store st"
  "IS_Owned (with_tables T st) = IS_Owned st"
  "IS_ConstLocals (with_tables T st) = IS_ConstLocals st"
  "IS_TyArgs (with_tables T st) = IS_TyArgs st"
  "IS_Ghost (with_tables T st) = IS_Ghost st"
  "IS_Decreases (with_tables T st) = IS_Decreases st"
  "IS_Datatypes (with_tables T st) = fst T"
  "IS_DataCtors (with_tables T st) = fst (snd T)"
  "IS_DataCtorsByType (with_tables T st) = snd (snd T)"
  "IS_Functions (with_tables T st) = IS_Functions st"
  "IS_World (with_tables T st) = IS_World st"
  "IS_ExternAlloc (with_tables T st) = IS_ExternAlloc st"
  by (simp_all add: with_tables_def)

(* An update of another field can be made before the tables are replaced. *)
lemma with_tables_update [simp]:
  "IS_Locals_update f1 (with_tables T st) = with_tables T (IS_Locals_update f1 st)"
  "IS_Refs_update f2 (with_tables T st) = with_tables T (IS_Refs_update f2 st)"
  "IS_Store_update f3 (with_tables T st) = with_tables T (IS_Store_update f3 st)"
  "IS_ConstLocals_update f4 (with_tables T st) = with_tables T (IS_ConstLocals_update f4 st)"
  "IS_TyArgs_update f5 (with_tables T st) = with_tables T (IS_TyArgs_update f5 st)"
  "IS_Ghost_update f6 (with_tables T st) = with_tables T (IS_Ghost_update f6 st)"
  "IS_Decreases_update f7 (with_tables T st) = with_tables T (IS_Decreases_update f7 st)"
  "IS_World_update f8 (with_tables T st) = with_tables T (IS_World_update f8 st)"
  "IS_Owned_update f9 (with_tables T st) = with_tables T (IS_Owned_update f9 st)"
  by (simp_all add: with_tables_def)

lemma with_tables_bind [simp]:
  "bind_local x v (with_tables T st) = with_tables T (bind_local x v st)"
  "bind_const_local x v (with_tables T st) = with_tables T (bind_const_local x v st)"
  "bind_mutable_local x v (with_tables T st) = with_tables T (bind_mutable_local x v st)"
  "bind_var_local m x v (with_tables T st) = with_tables T (bind_var_local m x v st)"
  "bind_ref x l (with_tables T st) = with_tables T (bind_ref x l st)"
  by (simp_all add: Let_def)

lemma with_tables_restore_scope [simp]:
  "restore_scope (with_tables T st) (with_tables T st') = with_tables T (restore_scope st st')"
  by simp

lemma scope_leaks_with_tables [simp]:
  "scope_leaks (with_tables T st) (with_tables T st') = scope_leaks st st'"
  by (simp add: scope_leaks_def)

lemma leave_scope_with_tables [simp]:
  "leave_scope (with_tables T st) (with_tables T st')
   = map_sum id (with_tables T) (leave_scope st st')"
  by (simp add: leave_scope_def)

lemma with_tables_update_decreases_entry [simp]:
  "update_decreases_entry fnName m (with_tables T st)
   = with_tables T (update_decreases_entry fnName m st)"
  by (cases m) simp_all

lemma value_position_with_tables [simp]:
  "value_position (with_tables T st) r = value_position st r"
  "value_position_list (with_tables T st) rs = value_position_list st rs"
  by (cases r; simp add: value_position_def) (cases rs; simp add: value_position_list_def)

lemma overwrite_error_with_tables [simp]:
  "overwrite_error (with_tables T st) r = overwrite_error st r"
  by (cases r; simp add: overwrite_error_def)

lemma perform_swap_with_tables [simp]:
  "perform_swap (with_tables T st) l1 l2 = map_sum id (with_tables T) (perform_swap st l1 l2)"
  by (cases l1; cases l2) (simp add: Let_def split: sum.splits)

lemma apply_ref_updates_with_tables [simp]:
  "apply_ref_updates (with_tables T st) refs vals
   = map_sum id (with_tables T) (apply_ref_updates st refs vals)"
  by (induction st refs vals rule: apply_ref_updates.induct)
     (auto simp: Let_def split: sum.splits)

(* The results of a statement and of a call, with the tables replaced. *)
fun exec_with_tables :: "ctor_tables \<Rightarrow> 'w ExecResult \<Rightarrow> 'w ExecResult" where
  "exec_with_tables T (Continue st) = Continue (with_tables T st)"
| "exec_with_tables T (Return st v) = Return (with_tables T st) v"

(* The hypothesis of the induction: the tables of T are within those of the
   state, and the function table of the state is quantifier-free. Every state
   that a run reaches has it (the tables and the functions do not change). *)
definition tables_ok :: "ctor_tables \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "tables_ok T st \<longleftrightarrow> tables_within T st \<and> funs_quantifier_free (IS_Functions st)"

lemma tables_ok_static:
  "static_parts_eq st st' \<Longrightarrow> tables_ok T st' = tables_ok T st"
  by (simp add: tables_ok_def tables_within_def static_parts_eq_def)

lemma tables_ok_update [simp]:
  "tables_ok T (IS_Locals_update f1 st) = tables_ok T st"
  "tables_ok T (IS_Refs_update f2 st) = tables_ok T st"
  "tables_ok T (IS_Store_update f3 st) = tables_ok T st"
  "tables_ok T (IS_ConstLocals_update f4 st) = tables_ok T st"
  "tables_ok T (IS_TyArgs_update f5 st) = tables_ok T st"
  "tables_ok T (IS_Ghost_update f6 st) = tables_ok T st"
  "tables_ok T (IS_Decreases_update f7 st) = tables_ok T st"
  "tables_ok T (IS_World_update f8 st) = tables_ok T st"
  "tables_ok T (IS_Owned_update f9 st) = tables_ok T st"
  by (simp_all add: tables_ok_def tables_within_def)

lemma tables_ok_bind [simp]:
  "tables_ok T (bind_local x v st) = tables_ok T st"
  "tables_ok T (bind_const_local x v st) = tables_ok T st"
  "tables_ok T (bind_mutable_local x v st) = tables_ok T st"
  "tables_ok T (bind_var_local m x v st) = tables_ok T st"
  "tables_ok T (bind_ref x l st) = tables_ok T st"
  "tables_ok T (restore_scope st st') = tables_ok T st'"
  by (simp_all add: tables_ok_def tables_within_def Let_def)


(* ========================================================================== *)
(* The parts of the interpreter that are not in the mutual recursion *)
(* ========================================================================== *)

lemma fmsubset_lookup:
  "m \<subseteq>\<^sub>f n \<Longrightarrow> fmlookup m k = Some v \<Longrightarrow> fmlookup n k = Some v"
  by (auto simp: fmsubset_alt_def fmpred_iff)

(* The default value: a lookup that fails in the smaller tables is a
   TypeError, and one that succeeds gives what the larger tables give. *)
lemma default_value_tables:
  fixes st :: "'w InterpState"
  assumes tw: "tables_within T st"
  shows "default_value fuel (with_tables T st) ty = Inl TypeError
         \<or> default_value fuel (with_tables T st) ty = default_value fuel st ty"
    and "default_value_list fuel (with_tables T st) tys = Inl TypeError
         \<or> default_value_list fuel (with_tables T st) tys = default_value_list fuel st tys"
proof (induction fuel arbitrary: ty tys rule: nat.induct)
  case zero
  {
    case 1 show ?case by simp
  next
    case 2 show ?case by simp
  }
next
  case (Suc fuel)
  note IH_val = Suc.IH(1)
  note IH_list = Suc.IH(2)
  from tw have c: "fst (snd T) \<subseteq>\<^sub>f IS_DataCtors st"
    and b: "snd (snd T) \<subseteq>\<^sub>f IS_DataCtorsByType st"
    by (simp_all add: tables_within_def)
  {
    case (1 ty)
    show ?case
    proof (cases ty)
      case (CoreTy_Datatype dtName tyArgs)
      show ?thesis
      proof (cases "fmlookup (snd (snd T)) dtName")
        case None
        then show ?thesis by (simp add: CoreTy_Datatype)
      next
        case (Some ctors)
        from fmsubset_lookup[OF b Some]
        have big1: "fmlookup (IS_DataCtorsByType st) dtName = Some ctors" .
        show ?thesis
        proof (cases ctors)
          case Nil
          with Some big1 show ?thesis by (simp add: CoreTy_Datatype)
        next
          case (Cons ctorName rest)
          show ?thesis
          proof (cases "fmlookup (fst (snd T)) ctorName")
            case None
            with Some Cons show ?thesis by (simp add: CoreTy_Datatype)
          next
            case s2: (Some info)
            obtain dn tyvars payloadTy where info: "info = (dn, tyvars, payloadTy)"
              by (cases info)
            from fmsubset_lookup[OF c s2]
            have big2: "fmlookup (IS_DataCtors st) ctorName = Some info" .
            from IH_val[of "apply_subst (fmap_of_list (zip tyvars tyArgs)) payloadTy"]
            show ?thesis using Some Cons s2 big1 big2
              by (auto simp: CoreTy_Datatype info Let_def)
          qed
        qed
      qed
    next
      case (CoreTy_Record flds)
      from IH_list[of "map snd flds"] show ?thesis by (auto simp: CoreTy_Record)
    next
      case (CoreTy_Array elemTy dims)
      from IH_val[of elemTy] show ?thesis by (auto simp: CoreTy_Array Let_def)
    qed simp_all
  next
    case (2 tys)
    show ?case
    proof (cases tys)
      case Nil
      then show ?thesis by simp
    next
      case (Cons ty tys')
      from IH_val[of ty] IH_list[of tys'] show ?thesis
        by (auto simp: Cons split: sum.splits)
    qed
  }
qed

lemma eval_decreases_tables:
  assumes "\<And>tm. decr = Some tm \<Longrightarrow> evS tm = Inl TypeError \<or> evS tm = evB tm"
  shows "eval_decreases evS decr = Inl TypeError
         \<or> eval_decreases evS decr = eval_decreases evB decr"
proof (cases decr)
  case None
  then show ?thesis by simp
next
  case (Some tm)
  from assms[OF Some] show ?thesis by (auto simp: Some)
qed

(* Binding one argument. The results of evaluating the argument in the small
   state are TypeError or those of the big state; so is the state built so far. *)
lemma process_one_arg_tables:
  assumes "rS = Inl TypeError \<or> rS = rB"
    and "vS = Inl TypeError \<or> vS = vB"
    and "accS = Inl TypeError \<or> accS = map_sum id (with_tables T) accB"
  shows "process_one_arg (p, rS, vS) accS = Inl TypeError
         \<or> process_one_arg (p, rS, vS) accS
             = map_sum id (with_tables T) (process_one_arg (p, rB, vB) accB)"
proof -
  obtain name vr g where p: "p = (name, vr, g)" by (cases p)
  show ?thesis using assms unfolding p
    by (cases vr; cases accB; cases rB; cases vB) auto
qed

lemma fold_process_one_arg_tables:
  assumes "list_all2 (\<lambda>s b. s = Inl TypeError \<or> s = b) rsS rsB"
    and "list_all2 (\<lambda>s b. s = Inl TypeError \<or> s = b) vsS vsB"
    and "accS = Inl TypeError \<or> accS = map_sum id (with_tables T) accB"
  shows "fold process_one_arg (zip args (zip rsS vsS)) accS = Inl TypeError
         \<or> fold process_one_arg (zip args (zip rsS vsS)) accS
             = map_sum id (with_tables T) (fold process_one_arg (zip args (zip rsB vsB)) accB)"
  using assms
proof (induction args arbitrary: rsS rsB vsS vsB accS accB)
  case Nil
  then show ?case by simp
next
  case (Cons a args)
  show ?case
  proof (cases rsS)
    case Nil
    with Cons.prems(1) have "rsB = []" by simp
    with Nil Cons.prems(3) show ?thesis by simp
  next
    case rs: (Cons rS rsS')
    with Cons.prems(1) obtain rB rsB' where rb: "rsB = rB # rsB'"
      and r1: "rS = Inl TypeError \<or> rS = rB"
      and r2: "list_all2 (\<lambda>s b. s = Inl TypeError \<or> s = b) rsS' rsB'"
      by (auto simp: list_all2_Cons1)
    show ?thesis
    proof (cases vsS)
      case Nil
      with Cons.prems(2) have "vsB = []" by simp
      with Nil Cons.prems(3) show ?thesis by simp
    next
      case vs: (Cons vS vsS')
      with Cons.prems(2) obtain vB vsB' where vb: "vsB = vB # vsB'"
        and v1: "vS = Inl TypeError \<or> vS = vB"
        and v2: "list_all2 (\<lambda>s b. s = Inl TypeError \<or> s = b) vsS' vsB'"
        by (auto simp: list_all2_Cons1)
      note step = process_one_arg_tables[OF r1 v1 Cons.prems(3), of a]
      from Cons.IH[OF r2 v2 step] show ?thesis by (simp add: rs rb vs vb)
    qed
  qed
qed

(* The body of a call, given the two runs of a Core body (run) and that the
   argument results that an extern function reads are the same. *)
lemma call_body_tables:
  assumes run: "\<And>body. IF_Body f = Inl body
                  \<Longrightarrow> runS (with_tables T pre) body = Inl TypeError
                      \<or> runS (with_tables T pre) body
                          = map_sum id (exec_with_tables T) (runB pre body)"
    and vals: "valS = valB"
    and refs: "map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                   (zip (IF_Args f) refS)
               = map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                     (zip (IF_Args f) refB)"
  shows "call_body runS (with_tables T st) f tys refS valS (with_tables T pre) = Inl TypeError
         \<or> call_body runS (with_tables T st) f tys refS valS (with_tables T pre)
             = map_sum id (map_prod (with_tables T) id) (call_body runB st f tys refB valB pre)"
proof (cases "IF_Body f")
  case (Inl body)
  from run[OF Inl] show ?thesis
    by (auto simp: call_body_def Inl leave_scope_def split: sum.splits ExecResult.splits)
next
  case (Inr ext)
  show ?thesis using vals refs
    by (auto simp: call_body_def Inr Let_def split: option.splits sum.splits)
qed

(* The clause of interp_function_call for a function without a contract and
   without a decreases-term, past the checks of the function and the numbers
   of arguments. *)
lemma interp_function_call_plain:
  assumes "fmlookup (IS_Functions state) fnName = Some f"
    and "IF_Decreases f = None" and "IF_Requires f = []" and "IF_Ensures f = []"
    and "\<not> (IS_Ghost state = NotGhost \<and> IF_Ghost f = Ghost)"
    and "length argTms = length (IF_Args f)" and "length argTys = length (IF_TyArgs f)"
  shows "interp_function_call d (Suc fuel) state fnName argTys argTms =
    (case fold process_one_arg
            (zip (IF_Args f)
                 (zip (map_args (interp_lvalue d fuel True) state (IF_Args f) argTms)
                      (map_args (interp_term d fuel) state (IF_Args f) argTms)))
            (Inr (state \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                          IS_TyArgs := fmap_of_list (zip (IF_TyArgs f)
                                         (map (apply_subst (IS_TyArgs state)) argTys)) \<rparr>)) of
       Inl err \<Rightarrow> Inl err
     | Inr preCallState \<Rightarrow>
         (case call_args_alias (IF_Args f)
                 (map_args (interp_lvalue d fuel False) state (IF_Args f) argTms) of
            Some err \<Rightarrow> Inl err
          | None \<Rightarrow>
              call_body (interp_statement_list d fuel) state f
                (map (apply_subst (IS_TyArgs state)) argTys)
                (map_args (interp_lvalue d fuel True) state (IF_Args f) argTms)
                (map_args (interp_term d fuel) state (IF_Args f) argTms) preCallState))"
proof -
  from assms(5) have g: "(IS_Ghost state = NotGhost \<and> IF_Ghost f = Ghost) = False" by simp
  from assms(1-4,6,7) show ?thesis
    by (simp add: interp_function_call_no_decreases g Let_def checked_call_no_contract
             cong: sum.case_cong option.case_cong)
qed

(* The aliasing check resolves every argument in the non-writable mode. An
   argument that evaluates in both states resolves to the same lvalue in both
   (or to none in both): whether a term is an lvalue does not depend on the
   tables, and its index lists have the same values (idx). *)
lemma interp_lvalue_tables_arg:
  fixes st :: "'w InterpState"
  assumes idx: "\<And>tms. list_all core_term_quantifier_free tms
                  \<Longrightarrow> interp_term_list d fuel (with_tables T st) tms = Inl TypeError
                      \<or> interp_term_list d fuel (with_tables T st) tms
                          = interp_term_list d fuel st tms"
    and qf: "core_term_quantifier_free tm"
    and evS: "interp_term d fuel (with_tables T st) tm = Inr v"
    and evB: "interp_term d fuel st tm = Inr v'"
  shows "interp_lvalue d fuel False (with_tables T st) tm = interp_lvalue d fuel False st tm"
proof -
  have "(interp_lvalue d fuel False (with_tables T st) tm = Inl TypeError
          \<and> interp_lvalue d fuel False st (id tm) = Inl TypeError)
         \<or> (\<exists>a p a'. interp_lvalue d fuel False (with_tables T st) tm = Inr (a, p)
                  \<and> interp_lvalue d fuel False st (id tm) = Inr (a', p) \<and> a = a')"
  proof (rule interp_lvalue_rel[where tr = id and R = "(=)" and Q = core_term_quantifier_free
                                  and F = fuel and F' = fuel and fuel = fuel and fuel' = fuel
                                  and v = v and v' = v'])
    show "vs = vs'"
      if "list_all core_term_quantifier_free tms"
        and "interp_term_list d fuel (with_tables T st) tms = Inr vs"
        and "interp_term_list d fuel st (map id tms) = Inr vs'" for tms vs vs'
      using idx[OF that(1)] that(2,3) by simp
    show "rel_option (\<lambda>(a, p) (a', p'). a = a' \<and> p = p')
            (fmlookup (IS_Refs (with_tables T st)) x) (fmlookup (IS_Refs st) x)" for x
      by (auto intro!: option.rel_refl)
    show "interp_term d fuel (with_tables T st) tm = Inr v" by (rule evS)
    show "interp_term d fuel st (id tm) = Inr v'" using evB by simp
  qed (simp_all add: qf option.rel_eq)
  thus ?thesis by auto
qed


(* ========================================================================== *)
(* The induction *)
(* ========================================================================== *)

(* All six statements are proved simultaneously by induction on the fuel. The
   depth is fixed: without Quantifier and Obtain no call changes it. *)
lemma interp_tables:
  fixes T :: ctor_tables
  notes bind_local.simps [simp del] bind_const_local.simps [simp del]
    bind_mutable_local.simps [simp del] bind_ref.simps [simp del]
    restore_scope.simps [simp del] perform_swap.simps [simp del]
  shows "\<forall>(st :: 'w InterpState).
           tables_ok T st \<longrightarrow> core_term_quantifier_free tm \<longrightarrow>
             interp_term d fuel (with_tables T st) tm = Inl TypeError
             \<or> interp_term d fuel (with_tables T st) tm = interp_term d fuel st tm"
    and "\<forall>(st :: 'w InterpState).
           tables_ok T st \<longrightarrow> list_all core_term_quantifier_free tms \<longrightarrow>
             interp_term_list d fuel (with_tables T st) tms = Inl TypeError
             \<or> interp_term_list d fuel (with_tables T st) tms = interp_term_list d fuel st tms"
    and "\<forall>(st :: 'w InterpState) w.
           tables_ok T st \<longrightarrow> core_term_quantifier_free ltm \<longrightarrow>
             interp_lvalue d fuel w (with_tables T st) ltm = Inl TypeError
             \<or> interp_lvalue d fuel w (with_tables T st) ltm = interp_lvalue d fuel w st ltm"
    and "\<forall>(st :: 'w InterpState).
           tables_ok T st \<longrightarrow> core_statement_quantifier_free stmt \<longrightarrow>
             interp_statement d fuel (with_tables T st) stmt = Inl TypeError
             \<or> interp_statement d fuel (with_tables T st) stmt
                 = map_sum id (exec_with_tables T) (interp_statement d fuel st stmt)"
    and "\<forall>(st :: 'w InterpState).
           tables_ok T st \<longrightarrow> core_statement_list_quantifier_free stmts \<longrightarrow>
             interp_statement_list d fuel (with_tables T st) stmts = Inl TypeError
             \<or> interp_statement_list d fuel (with_tables T st) stmts
                 = map_sum id (exec_with_tables T) (interp_statement_list d fuel st stmts)"
    and "\<forall>(st :: 'w InterpState).
           tables_ok T st \<longrightarrow> list_all core_term_quantifier_free argTms \<longrightarrow>
             interp_function_call d fuel (with_tables T st) fnName argTys argTms = Inl TypeError
             \<or> interp_function_call d fuel (with_tables T st) fnName argTys argTms
                 = map_sum id (map_prod (with_tables T) id)
                     (interp_function_call d fuel st fnName argTys argTms)"
proof (induction fuel arbitrary: tm tms ltm stmt stmts fnName argTys argTms rule: nat.induct)
  case zero
  {
    case 1 show ?case by simp
  next
    case 2 show ?case by simp
  next
    case 3 show ?case by simp
  next
    case 4 show ?case by simp
  next
    case 5 show ?case by simp
  next
    case 6 show ?case by simp
  }
next
  case (Suc fuel)
  have IHt: "interp_term d fuel (with_tables T st) tm = Inl TypeError
             \<or> interp_term d fuel (with_tables T st) tm = interp_term d fuel st tm"
    if "tables_ok T st" and "core_term_quantifier_free tm"
    for st :: "'w InterpState" and tm
    using Suc.IH(1) that by blast
  have IHl: "interp_term_list d fuel (with_tables T st) tms = Inl TypeError
             \<or> interp_term_list d fuel (with_tables T st) tms = interp_term_list d fuel st tms"
    if "tables_ok T st" and "list_all core_term_quantifier_free tms"
    for st :: "'w InterpState" and tms
    using Suc.IH(2) that by blast
  have IHlv: "interp_lvalue d fuel w (with_tables T st) ltm = Inl TypeError
              \<or> interp_lvalue d fuel w (with_tables T st) ltm = interp_lvalue d fuel w st ltm"
    if "tables_ok T st" and "core_term_quantifier_free ltm"
    for st :: "'w InterpState" and w ltm
    using Suc.IH(3) that by blast
  have IHs: "interp_statement d fuel (with_tables T st) stmt = Inl TypeError
             \<or> interp_statement d fuel (with_tables T st) stmt
                 = map_sum id (exec_with_tables T) (interp_statement d fuel st stmt)"
    if "tables_ok T st" and "core_statement_quantifier_free stmt"
    for st :: "'w InterpState" and stmt
    using Suc.IH(4) that by blast
  have IHsl: "interp_statement_list d fuel (with_tables T st) stmts = Inl TypeError
              \<or> interp_statement_list d fuel (with_tables T st) stmts
                  = map_sum id (exec_with_tables T) (interp_statement_list d fuel st stmts)"
    if "tables_ok T st" and "core_statement_list_quantifier_free stmts"
    for st :: "'w InterpState" and stmts
    using Suc.IH(5) that by blast
  have IHc: "interp_function_call d fuel (with_tables T st) fnName argTys argTms = Inl TypeError
             \<or> interp_function_call d fuel (with_tables T st) fnName argTys argTms
                 = map_sum id (map_prod (with_tables T) id)
                     (interp_function_call d fuel st fnName argTys argTms)"
    if "tables_ok T st" and "list_all core_term_quantifier_free argTms"
    for st :: "'w InterpState" and fnName argTys argTms
    using Suc.IH(6) that by blast
  {
    (* ---------------------------------------------------------------------- *)
    (* Terms *)
    (* ---------------------------------------------------------------------- *)
    case (1 tm)
    show ?case
    proof (intro allI impI)
      fix st :: "'w InterpState"
      assume ok: "tables_ok T st" and qf: "core_term_quantifier_free tm"
      show "interp_term d (Suc fuel) (with_tables T st) tm = Inl TypeError
            \<or> interp_term d (Suc fuel) (with_tables T st) tm = interp_term d (Suc fuel) st tm"
      proof (cases tm)
        case (CoreTm_LitArray ty elems)
        from IHl[OF ok, of elems] qf show ?thesis by (auto simp: CoreTm_LitArray)
      next
        case (CoreTm_Cast ty tm1)
        from IHt[OF ok, of tm1] qf show ?thesis by (auto simp: CoreTm_Cast Let_def)
      next
        case (CoreTm_Unop op tm1)
        from IHt[OF ok, of tm1] qf show ?thesis by (auto simp: CoreTm_Unop)
      next
        case (CoreTm_Binop op lhs rhs)
        from IHt[OF ok, of lhs] IHt[OF ok, of rhs] qf show ?thesis
          by (auto simp: CoreTm_Binop split: sum.splits option.splits)
      next
        case (CoreTm_Let x rhs body)
        from qf have q1: "core_term_quantifier_free rhs" and q2: "core_term_quantifier_free body"
          by (simp_all add: CoreTm_Let)
        show ?thesis
        proof (cases "interp_term d fuel st rhs")
          case (Inl e)
          with IHt[OF ok q1] show ?thesis by (auto simp: CoreTm_Let)
        next
          case (Inr rv)
          have "tables_ok T (bind_const_local x rv st)" using ok by simp
          from IHt[OF this q2] IHt[OF ok q1] Inr show ?thesis by (auto simp: CoreTm_Let)
        qed
      next
        case (CoreTm_FunctionCall fn tys args)
        from qf have qa: "list_all core_term_quantifier_free args"
          by (simp add: CoreTm_FunctionCall)
        from IHc[OF ok qa, of fn tys] show ?thesis
          by (cases "interp_function_call d fuel st fn tys args")
             (auto simp: CoreTm_FunctionCall)
      next
        case (CoreTm_VariantCtor c tys payload)
        from IHt[OF ok, of payload] qf show ?thesis by (auto simp: CoreTm_VariantCtor)
      next
        case (CoreTm_Record flds)
        from qf have "list_all core_term_quantifier_free (map snd flds)"
          by (simp add: CoreTm_Record core_term_quantifier_free_fields)
        from IHl[OF ok this] show ?thesis by (auto simp: CoreTm_Record)
      next
        case (CoreTm_RecordProj tm1 fld)
        from IHt[OF ok, of tm1] qf show ?thesis by (auto simp: CoreTm_RecordProj)
      next
        case (CoreTm_VariantProj tm1 c)
        from IHt[OF ok, of tm1] qf show ?thesis by (auto simp: CoreTm_VariantProj)
      next
        case (CoreTm_ArrayProj arr idxs)
        from IHt[OF ok, of arr] IHl[OF ok, of idxs] qf show ?thesis
          by (auto simp: CoreTm_ArrayProj split: sum.splits CoreValue.splits)
      next
        case (CoreTm_Match scrut arms)
        from qf have q1: "core_term_quantifier_free scrut"
          and qa: "list_all (\<lambda>(_, body). core_term_quantifier_free body) arms"
          by (simp_all add: CoreTm_Match)
        show ?thesis
        proof (cases "interp_term d fuel st scrut")
          case (Inl e)
          with IHt[OF ok q1] show ?thesis by (auto simp: CoreTm_Match)
        next
          case (Inr sv)
          show ?thesis
          proof (cases "find_matching_arm sv arms")
            case fm: (Inl e)
            with IHt[OF ok q1] Inr show ?thesis by (auto simp: CoreTm_Match)
          next
            case fm: (Inr armTm)
            have "core_term_quantifier_free armTm"
              by (rule core_term_quantifier_free_arm[OF qa find_matching_arm_in_arms[OF fm]])
            from IHt[OF ok this] IHt[OF ok q1] Inr fm show ?thesis
              by (auto simp: CoreTm_Match)
          qed
        qed
      next
        case (CoreTm_Sizeof tm1)
        from IHt[OF ok, of tm1] qf show ?thesis by (auto simp: CoreTm_Sizeof)
      next
        case (CoreTm_Quantifier q x ty body)
        with qf show ?thesis by simp
      next
        case (CoreTm_Allocated tm1)
        from IHt[OF ok, of tm1] qf show ?thesis
          by (auto simp: CoreTm_Allocated split: sum.splits)
      next
        case (CoreTm_Default ty)
        from ok have tw: "tables_within T st" by (simp add: tables_ok_def)
        from default_value_tables(1)[OF tw, of fuel "apply_subst (IS_TyArgs st) ty"]
        show ?thesis by (auto simp: CoreTm_Default)
      next
        case (CoreTm_Var x)
        show ?thesis by (simp add: CoreTm_Var split: option.splits prod.splits)
      qed simp_all
    qed
  next
    (* ---------------------------------------------------------------------- *)
    (* Term lists *)
    (* ---------------------------------------------------------------------- *)
    case (2 tms)
    show ?case
    proof (intro allI impI)
      fix st :: "'w InterpState"
      assume ok: "tables_ok T st" and qf: "list_all core_term_quantifier_free tms"
      show "interp_term_list d (Suc fuel) (with_tables T st) tms = Inl TypeError
            \<or> interp_term_list d (Suc fuel) (with_tables T st) tms
                = interp_term_list d (Suc fuel) st tms"
      proof (cases tms)
        case Nil
        then show ?thesis by simp
      next
        case (Cons tm1 rest)
        from IHt[OF ok, of tm1] IHl[OF ok, of rest] qf show ?thesis
          by (auto simp: Cons split: sum.splits)
      qed
    qed
  next
    (* ---------------------------------------------------------------------- *)
    (* Lvalues *)
    (* ---------------------------------------------------------------------- *)
    case (3 ltm)
    show ?case
    proof (intro allI impI)
      fix st :: "'w InterpState" and w
      assume ok: "tables_ok T st" and qf: "core_term_quantifier_free ltm"
      show "interp_lvalue d (Suc fuel) w (with_tables T st) ltm = Inl TypeError
            \<or> interp_lvalue d (Suc fuel) w (with_tables T st) ltm
                = interp_lvalue d (Suc fuel) w st ltm"
      proof (cases ltm)
        case (CoreTm_RecordProj tm1 fld)
        from IHlv[OF ok, of tm1 w] qf show ?thesis by (auto simp: CoreTm_RecordProj)
      next
        case (CoreTm_VariantProj tm1 c)
        from IHlv[OF ok, of tm1 w] qf show ?thesis by (auto simp: CoreTm_VariantProj)
      next
        case (CoreTm_ArrayProj tm1 idxs)
        from IHlv[OF ok, of tm1 w] IHl[OF ok, of idxs] qf show ?thesis
          by (auto simp: CoreTm_ArrayProj split: sum.splits)
      next
        case (CoreTm_Cast ty tm1)
        from IHlv[OF ok, of tm1 w] qf show ?thesis
          by (cases ty) (auto simp: CoreTm_Cast)
      next
        case (CoreTm_Var x)
        show ?thesis by (simp add: CoreTm_Var split: option.splits prod.splits)
      qed simp_all
    qed
  next
    (* ---------------------------------------------------------------------- *)
    (* Statements *)
    (* ---------------------------------------------------------------------- *)
    case (4 stmt)
    show ?case
    proof (intro allI impI)
      fix st :: "'w InterpState"
      assume ok: "tables_ok T st" and qf: "core_statement_quantifier_free stmt"
      have okR: "tables_ok T (raise_mode st g)" for g using ok by simp
      have okG: "tables_ok T (st \<lparr> IS_Ghost := Ghost \<rparr>)" using ok by simp
      show "interp_statement d (Suc fuel) (with_tables T st) stmt = Inl TypeError
            \<or> interp_statement d (Suc fuel) (with_tables T st) stmt
                = map_sum id (exec_with_tables T) (interp_statement d (Suc fuel) st stmt)"
      proof (cases stmt)
        case (CoreStmt_VarDecl g x vr ty initTm)
        from qf have q: "core_term_quantifier_free initTm" by (simp add: CoreStmt_VarDecl)
        show ?thesis
        proof (cases vr)
          case Var
          from IHt[OF okR[of g] q] show ?thesis
            by (auto simp: CoreStmt_VarDecl Var split: sum.splits)
        next
          case Ref
          from IHt[OF okR[of g] q] IHlv[OF okR[of g] q, of True] show ?thesis
            by (auto simp: CoreStmt_VarDecl Ref split: sum.splits option.splits)
        qed
      next
        case (CoreStmt_VarDeclCall g x ty castOpt fn tys args)
        from qf have qa: "list_all core_term_quantifier_free args"
          by (simp add: CoreStmt_VarDeclCall)
        from IHc[OF okR[of g] qa, of fn tys] show ?thesis
          by (cases "interp_function_call d fuel (raise_mode st g) fn tys args")
             (auto simp: CoreStmt_VarDeclCall split: sum.splits)
      next
        case (CoreStmt_Assign g lhs rhs)
        from qf have q1: "core_term_quantifier_free lhs" and q2: "core_term_quantifier_free rhs"
          by (simp_all add: CoreStmt_Assign)
        from IHlv[OF okR[of g] q1, of True] IHt[OF okR[of g] q2] show ?thesis
          by (auto simp: CoreStmt_Assign Let_def split: sum.splits option.splits)
      next
        case (CoreStmt_AssignCall g lhs castOpt fn tys args)
        from qf have q1: "core_term_quantifier_free lhs"
          and qa: "list_all core_term_quantifier_free args"
          by (simp_all add: CoreStmt_AssignCall)
        show ?thesis
        proof (cases "interp_function_call d fuel (raise_mode st g) fn tys args")
          case (Inl e)
          with IHc[OF okR[of g] qa, of fn tys] show ?thesis
            by (auto simp: CoreStmt_AssignCall)
        next
          case (Inr r)
          obtain ns rv where r: "r = (ns, rv)" by (cases r)
          from interp_function_call_static[OF Inr[unfolded r]]
          have "tables_ok T ns" using okR[of g] by (simp add: tables_ok_static)
          from IHlv[OF this q1, of True] IHc[OF okR[of g] qa, of fn tys] Inr r show ?thesis
            by (auto simp: CoreStmt_AssignCall Let_def split: sum.splits option.splits)
        qed
      next
        case (CoreStmt_Swap g lhs rhs)
        from qf have q1: "core_term_quantifier_free lhs" and q2: "core_term_quantifier_free rhs"
          by (simp_all add: CoreStmt_Swap)
        from IHlv[OF okR[of g] q1, of True] IHlv[OF okR[of g] q2, of True] show ?thesis
          by (auto simp: CoreStmt_Swap split: sum.splits)
      next
        case (CoreStmt_Return tm1)
        from IHt[OF ok, of tm1] qf show ?thesis
          by (auto simp: CoreStmt_Return split: sum.splits)
      next
        case (CoreStmt_Assert condOpt proofBody)
        show ?thesis
        proof (cases condOpt)
          case None
          then show ?thesis by (simp add: CoreStmt_Assert)
        next
          case (Some condTm)
          with qf have q: "core_term_quantifier_free condTm" by (simp add: CoreStmt_Assert)
          from IHt[OF okG q] show ?thesis
            by (auto simp: CoreStmt_Assert Some split: sum.splits CoreValue.splits bool.splits)
        qed
      next
        case (CoreStmt_While g condTm invars decr body)
        note W = CoreStmt_While
        from qf have qc: "core_term_quantifier_free condTm"
          and qi: "list_all core_term_quantifier_free invars"
          and qd: "\<And>tm. decr = Some tm \<Longrightarrow> core_term_quantifier_free tm"
          and qb: "core_statement_list_quantifier_free body"
          by (simp_all add: W)
        note A1 = IHl[OF okG qi]
        note A2 = IHt[OF okR[of g] qc]
        have A3: "eval_decreases (interp_term d fuel (with_tables T (st \<lparr> IS_Ghost := Ghost \<rparr>))) decr
                    = Inl TypeError
                  \<or> eval_decreases (interp_term d fuel (with_tables T (st \<lparr> IS_Ghost := Ghost \<rparr>))) decr
                    = eval_decreases (interp_term d fuel (st \<lparr> IS_Ghost := Ghost \<rparr>)) decr"
          by (rule eval_decreases_tables) (rule IHt[OF okG qd])
        note A4 = IHsl[OF okR[of g] qb]
        show ?thesis
        proof (cases "interp_term_list d fuel (st \<lparr> IS_Ghost := Ghost \<rparr>) invars")
          case (Inl e)
          with A1 show ?thesis by (auto simp: W)
        next
          case I: (Inr ivs)
          show ?thesis
          proof (cases "conditions_error ivs")
            case (Some e)
            with A1 I show ?thesis by (auto simp: W)
          next
            case CE: None
            show ?thesis
            proof (cases "value_position (raise_mode st g)
                            (interp_term d fuel (raise_mode st g) condTm)")
              case (Inl e)
              with A1 A2 I CE show ?thesis by (auto simp: W)
            next
              case C: (Inr cv)
              show ?thesis
              proof (cases "cv = CV_Bool True")
                case False
                with A1 A2 I CE C show ?thesis by (cases cv) (auto simp: W)
              next
                case True
                note C = C[unfolded True]
                show ?thesis
                proof (cases "eval_decreases (interp_term d fuel (st \<lparr> IS_Ghost := Ghost \<rparr>)) decr")
                  case (Inl e)
                  with A1 A2 A3 I CE C show ?thesis by (auto simp: W)
                next
                  case D: (Inr dv)
                  show ?thesis
                  proof (cases "interp_statement_list d fuel (raise_mode st g) body")
                    case (Inl e)
                    with A1 A2 A3 A4 I CE C D show ?thesis by (auto simp: W)
                  next
                    case B: (Inr res)
                    show ?thesis
                    proof (cases res)
                      case (Return st' rv)
                      with A1 A2 A3 A4 I CE C D B show ?thesis
                        by (auto simp: W leave_scope_def)
                    next
                      case (Continue st')
                      from interp_statement_list_static[OF B] Continue
                      have ok': "tables_ok T st'"
                        using okR[of g] by (simp add: tables_ok_static)
                      hence okN: "tables_ok T (restore_scope st st')" by simp
                      hence okNG: "tables_ok T ((restore_scope st st') \<lparr> IS_Ghost := Ghost \<rparr>)"
                        by simp
                      have A5: "eval_decreases
                                  (interp_term d fuel
                                     (with_tables T ((restore_scope st st') \<lparr> IS_Ghost := Ghost \<rparr>)))
                                  decr = Inl TypeError
                                \<or> eval_decreases
                                    (interp_term d fuel
                                       (with_tables T ((restore_scope st st') \<lparr> IS_Ghost := Ghost \<rparr>)))
                                    decr
                                  = eval_decreases
                                      (interp_term d fuel
                                         ((restore_scope st st') \<lparr> IS_Ghost := Ghost \<rparr>)) decr"
                        by (rule eval_decreases_tables) (rule IHt[OF okNG qd])
                      note A6 = IHs[OF okN qf]
                      show ?thesis
                      proof (cases "eval_decreases
                                      (interp_term d fuel
                                         ((restore_scope st st') \<lparr> IS_Ghost := Ghost \<rparr>)) decr")
                        case (Inl e)
                        with A1 A2 A3 A4 A5 I CE C D B Continue show ?thesis
                          by (auto simp: W leave_scope_def)
                      next
                        case D2: (Inr dv')
                        show ?thesis
                        proof (cases "decreases_error (map_option DE_Value dv) dv'")
                          case (Some e)
                          with A1 A2 A3 A4 A5 I CE C D B Continue D2 show ?thesis
                            by (auto simp: W leave_scope_def)
                        next
                          case None
                          with A1 A2 A3 A4 A5 A6 I CE C D B Continue D2 show ?thesis
                            by (auto simp: W leave_scope_def)
                        qed
                      qed
                    qed
                  qed
                qed
              qed
            qed
          qed
        qed
      next
        case (CoreStmt_Match g scrut arms)
        from qf have q1: "core_term_quantifier_free scrut"
          and qa: "list_all (\<lambda>(_, body). core_statement_list_quantifier_free body) arms"
          by (simp_all add: CoreStmt_Match)
        show ?thesis
        proof (cases "interp_term d fuel (raise_mode st g) scrut")
          case (Inl e)
          with IHt[OF okR[of g] q1] show ?thesis by (auto simp: CoreStmt_Match)
        next
          case (Inr sv)
          show ?thesis
          proof (cases "find_matching_arm sv arms")
            case fm: (Inl e)
            with IHt[OF okR[of g] q1] Inr show ?thesis by (auto simp: CoreStmt_Match)
          next
            case fm: (Inr armStmts)
            have "core_statement_list_quantifier_free armStmts"
              by (rule core_statement_list_quantifier_free_arm
                         [OF qa find_matching_arm_in_arms[OF fm]])
            from IHsl[OF okR[of g] this] IHt[OF okR[of g] q1] Inr fm show ?thesis
              by (auto simp: CoreStmt_Match leave_scope_def split: sum.splits ExecResult.splits)
          qed
        qed
      next
        case (CoreStmt_Obtain loc x ty condTm)
        with qf show ?thesis by simp
      next
        case (CoreStmt_Block body)
        from IHsl[OF ok, of body] qf show ?thesis
          by (auto simp: CoreStmt_Block leave_scope_def split: sum.splits ExecResult.splits)
      qed simp_all
    qed
  next
    (* ---------------------------------------------------------------------- *)
    (* Statement lists *)
    (* ---------------------------------------------------------------------- *)
    case (5 stmts)
    show ?case
    proof (intro allI impI)
      fix st :: "'w InterpState"
      assume ok: "tables_ok T st" and qf: "core_statement_list_quantifier_free stmts"
      show "interp_statement_list d (Suc fuel) (with_tables T st) stmts = Inl TypeError
            \<or> interp_statement_list d (Suc fuel) (with_tables T st) stmts
                = map_sum id (exec_with_tables T) (interp_statement_list d (Suc fuel) st stmts)"
      proof (cases stmts)
        case Nil
        then show ?thesis by simp
      next
        case (Cons s rest)
        from qf have q1: "core_statement_quantifier_free s"
          and q2: "core_statement_list_quantifier_free rest"
          by (simp_all add: Cons)
        show ?thesis
        proof (cases "interp_statement d fuel st s")
          case (Inl e)
          with IHs[OF ok q1] show ?thesis by (auto simp: Cons)
        next
          case (Inr res)
          show ?thesis
          proof (cases res)
            case (Return st' rv)
            with Inr IHs[OF ok q1] show ?thesis by (auto simp: Cons)
          next
            case (Continue st')
            from interp_statement_static[OF Inr] Continue
            have "tables_ok T st'" using ok by (simp add: tables_ok_static)
            from IHsl[OF this q2] IHs[OF ok q1] Inr Continue show ?thesis
              by (auto simp: Cons)
          qed
        qed
      qed
    qed
  next
    (* ---------------------------------------------------------------------- *)
    (* Function calls *)
    (* ---------------------------------------------------------------------- *)
    case (6 fnName argTys argTms)
    show ?case
    proof (intro allI impI)
      fix st :: "'w InterpState"
      assume ok: "tables_ok T st" and qf: "list_all core_term_quantifier_free argTms"
      let ?S = "with_tables T st"
      show "interp_function_call d (Suc fuel) ?S fnName argTys argTms = Inl TypeError
            \<or> interp_function_call d (Suc fuel) ?S fnName argTys argTms
                = map_sum id (map_prod (with_tables T) id)
                    (interp_function_call d (Suc fuel) st fnName argTys argTms)"
      proof (cases "fmlookup (IS_Functions st) fnName")
        case None
        then show ?thesis by simp
      next
        case (Some f)
        from ok have fq: "funs_quantifier_free (IS_Functions st)" by (simp add: tables_ok_def)
        note nr = funs_quantifier_freeD(1)[OF fq Some]
        note ne = funs_quantifier_freeD(2)[OF fq Some]
        note nd = funs_quantifier_freeD(3)[OF fq Some]
        note qb = funs_quantifier_freeD(4)[OF fq Some]
        show ?thesis
        proof (cases "(IS_Ghost st = NotGhost \<and> IF_Ghost f = Ghost)
                      \<or> length argTms \<noteq> length (IF_Args f)
                      \<or> length argTys \<noteq> length (IF_TyArgs f)")
          case True
          with Some show ?thesis by auto
        next
          case False
          hence g: "\<not> (IS_Ghost st = NotGhost \<and> IF_Ghost f = Ghost)"
            and la: "length argTms = length (IF_Args f)"
            and lt: "length argTys = length (IF_TyArgs f)" by auto
          define args where "args = IF_Args f"
          define refS where "refS = map_args (interp_lvalue d fuel True) ?S args argTms"
          define refB where "refB = map_args (interp_lvalue d fuel True) st args argTms"
          define valS where "valS = map_args (interp_term d fuel) ?S args argTms"
          define valB where "valB = map_args (interp_term d fuel) st args argTms"
          define lvS where "lvS = map_args (interp_lvalue d fuel False) ?S args argTms"
          define lvB where "lvB = map_args (interp_lvalue d fuel False) st args argTms"
          define tys' where "tys' = map (apply_subst (IS_TyArgs st)) argTys"
          define clr where
            "clr = st \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                        IS_TyArgs := fmap_of_list (zip (IF_TyArgs f) tys') \<rparr>"
          have la': "length argTms = length args" using la by (simp add: args_def)
          have lens: "length refS = length args" "length refB = length args"
            "length valS = length args" "length valB = length args"
            "length lvS = length args" "length lvB = length args"
            by (simp_all add: refS_def refB_def valS_def valB_def lvS_def lvB_def la')
          have eqB: "interp_function_call d (Suc fuel) st fnName argTys argTms =
            (case fold process_one_arg (zip args (zip refB valB)) (Inr clr) of
               Inl err \<Rightarrow> Inl err
             | Inr pre \<Rightarrow>
                 (case call_args_alias args lvB of
                    Some err \<Rightarrow> Inl err
                  | None \<Rightarrow> call_body (interp_statement_list d fuel) st f tys' refB valB pre))"
            unfolding refB_def valB_def lvB_def clr_def tys'_def args_def
            by (rule interp_function_call_plain[OF Some nd nr ne g la lt])
          have SomeS: "fmlookup (IS_Functions ?S) fnName = Some f" using Some by simp
          have gS: "\<not> (IS_Ghost ?S = NotGhost \<and> IF_Ghost f = Ghost)" using g by simp
          have tyS: "map (apply_subst (IS_TyArgs ?S)) argTys = tys'" by (simp add: tys'_def)
          have clrS: "?S \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                           IS_TyArgs := fmap_of_list (zip (IF_TyArgs f) tys') \<rparr>
                      = with_tables T clr"
            by (simp add: clr_def)
          have "interp_function_call d (Suc fuel) ?S fnName argTys argTms =
            (case fold process_one_arg (zip args (zip refS valS))
                    (Inr (?S \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                                 IS_TyArgs := fmap_of_list (zip (IF_TyArgs f)
                                                (map (apply_subst (IS_TyArgs ?S)) argTys)) \<rparr>)) of
               Inl err \<Rightarrow> Inl err
             | Inr pre \<Rightarrow>
                 (case call_args_alias args lvS of
                    Some err \<Rightarrow> Inl err
                  | None \<Rightarrow> call_body (interp_statement_list d fuel) ?S f
                              (map (apply_subst (IS_TyArgs ?S)) argTys) refS valS pre))"
            unfolding refS_def valS_def lvS_def args_def
            by (rule interp_function_call_plain[OF SomeS nd nr ne gS la lt])
          hence eqS: "interp_function_call d (Suc fuel) ?S fnName argTys argTms =
            (case fold process_one_arg (zip args (zip refS valS)) (Inr (with_tables T clr)) of
               Inl err \<Rightarrow> Inl err
             | Inr pre \<Rightarrow>
                 (case call_args_alias args lvS of
                    Some err \<Rightarrow> Inl err
                  | None \<Rightarrow> call_body (interp_statement_list d fuel) ?S f tys' refS valS pre))"
            unfolding tyS clrS .

          \<comment> \<open>Each argument is evaluated in the state for its parameter.\<close>
          have arg_st: "arg_state ?S a = with_tables T (arg_state st a)" for a by simp
          have okA: "tables_ok T (arg_state st a)" for a using ok by simp
          have qfi: "core_term_quantifier_free (argTms ! i)" if "i < length args" for i
            using qf that la' by (simp add: list_all_length)
          have R: "list_all2 (\<lambda>s b. s = Inl TypeError \<or> s = b) refS refB"
            unfolding list_all2_conv_all_nth
          proof (intro conjI allI impI)
            show "length refS = length refB" by (simp add: lens)
          next
            fix i assume "i < length refS"
            hence i: "i < length args" by (simp add: lens)
            from IHlv[OF okA[of "args ! i"] qfi[OF i], of True] i la'
            show "refS ! i = Inl TypeError \<or> refS ! i = refB ! i"
              by (simp add: refS_def refB_def)
          qed
          have V: "list_all2 (\<lambda>s b. s = Inl TypeError \<or> s = b) valS valB"
            unfolding list_all2_conv_all_nth
          proof (intro conjI allI impI)
            show "length valS = length valB" by (simp add: lens)
          next
            fix i assume "i < length valS"
            hence i: "i < length args" by (simp add: lens)
            from IHt[OF okA[of "args ! i"] qfi[OF i]] i la'
            show "valS ! i = Inl TypeError \<or> valS ! i = valB ! i"
              by (simp add: valS_def valB_def)
          qed
          have F: "fold process_one_arg (zip args (zip refS valS)) (Inr (with_tables T clr))
                     = Inl TypeError
                   \<or> fold process_one_arg (zip args (zip refS valS)) (Inr (with_tables T clr))
                     = map_sum id (with_tables T)
                         (fold process_one_arg (zip args (zip refB valB)) (Inr clr))"
            by (rule fold_process_one_arg_tables[OF R V]) simp
          show ?thesis
          proof (cases "fold process_one_arg (zip args (zip refS valS)) (Inr (with_tables T clr))")
            case (Inl e)
            with F show ?thesis unfolding eqS eqB
              by (cases "fold process_one_arg (zip args (zip refB valB)) (Inr clr)") auto
          next
            case (Inr preS)
            with F obtain pre where
              fB: "fold process_one_arg (zip args (zip refB valB)) (Inr clr) = Inr pre"
              and preS: "preS = with_tables T pre"
              by (cases "fold process_one_arg (zip args (zip refB valB)) (Inr clr)") auto
            have l1: "length args = length refS" and l2: "length refS = length valS"
              by (simp_all add: lens)

            \<comment> \<open>The binding succeeded in the small state, so every argument has a
                value there, the one of the big state.\<close>
            have vInr: "\<exists>v. valS ! i = Inr v" if "i < length args" for i
            proof -
              from that have "valS ! i \<in> set valS" by (simp add: lens)
              from fold_process_one_arg_all_ok[OF Inr l1 l2 this] show ?thesis .
            qed
            have valEq: "valS = valB"
            proof (rule nth_equalityI)
              show "length valS = length valB" by (simp add: lens)
            next
              fix i assume "i < length valS"
              hence i: "i < length args" by (simp add: lens)
              from V i have "valS ! i = Inl TypeError \<or> valS ! i = valB ! i"
                by (simp add: list_all2_conv_all_nth lens)
              with vInr[OF i] show "valS ! i = valB ! i" by auto
            qed

            \<comment> \<open>So has every Ref argument an lvalue, the one of the big state.\<close>
            have refEq:
              "map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                   (zip args refS)
               = map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                     (zip args refB)"
            proof (rule nth_equalityI)
              show "length (map (\<lambda>((_, vr, _), refResult).
                                   if vr = Ref then refResult else Inl TypeError) (zip args refS))
                    = length (map (\<lambda>((_, vr, _), refResult).
                                     if vr = Ref then refResult else Inl TypeError) (zip args refB))"
                by (simp add: lens)
            next
              fix i
              assume "i < length (map (\<lambda>((_, vr, _), refResult).
                                         if vr = Ref then refResult else Inl TypeError)
                                      (zip args refS))"
              hence i: "i < length args" by (simp add: lens)
              obtain n vr gh where a: "args ! i = (n, vr, gh)" by (cases "args ! i")
              have "vr = Ref \<Longrightarrow> refS ! i = refB ! i"
              proof -
                assume vr: "vr = Ref"
                have "(i, (n, Ref, gh)) \<in> set (zip [0..<length args] args)"
                  using i a vr by (auto simp: set_zip intro!: exI[of _ i])
                from fold_process_one_arg_ref_ok[OF Inr l1 l2 this]
                obtain l where "refS ! i = Inr l" by blast
                moreover from R i have "refS ! i = Inl TypeError \<or> refS ! i = refB ! i"
                  by (simp add: list_all2_conv_all_nth lens)
                ultimately show "refS ! i = refB ! i" by auto
              qed
              with i a
              show "map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                        (zip args refS) ! i
                    = map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                          (zip args refB) ! i"
                by (simp add: lens)
            qed

            \<comment> \<open>The aliasing check sees the same lvalues.\<close>
            have lvEq: "lvS = lvB"
            proof (rule nth_equalityI)
              show "length lvS = length lvB" by (simp add: lens)
            next
              fix i assume "i < length lvS"
              hence i: "i < length args" by (simp add: lens)
              from vInr[OF i] obtain v where vS: "valS ! i = Inr v" by blast
              with valEq have vB: "valB ! i = Inr v" by simp
              from vS i la'
              have evS: "interp_term d fuel (with_tables T (arg_state st (args ! i))) (argTms ! i)
                         = Inr v"
                by (simp add: valS_def)
              from vB i la'
              have evB: "interp_term d fuel (arg_state st (args ! i)) (argTms ! i) = Inr v"
                by (simp add: valB_def)
              have "interp_lvalue d fuel False (with_tables T (arg_state st (args ! i))) (argTms ! i)
                    = interp_lvalue d fuel False (arg_state st (args ! i)) (argTms ! i)"
              proof (rule interp_lvalue_tables_arg[OF _ qfi[OF i] evS evB])
                fix tms assume "list_all core_term_quantifier_free tms"
                thus "interp_term_list d fuel (with_tables T (arg_state st (args ! i))) tms
                        = Inl TypeError
                      \<or> interp_term_list d fuel (with_tables T (arg_state st (args ! i))) tms
                        = interp_term_list d fuel (arg_state st (args ! i)) tms"
                  by (rule IHl[OF okA])
              qed
              with i la' show "lvS ! i = lvB ! i" by (simp add: lvS_def lvB_def)
            qed

            \<comment> \<open>The body.\<close>
            from fold_process_one_arg_preserves_globals_funs[OF fB]
            have okp: "tables_ok T pre"
              using ok by (simp add: tables_ok_def tables_within_def clr_def)
            have CB: "call_body (interp_statement_list d fuel) ?S f tys' refS valS (with_tables T pre)
                        = Inl TypeError
                      \<or> call_body (interp_statement_list d fuel) ?S f tys' refS valS (with_tables T pre)
                        = map_sum id (map_prod (with_tables T) id)
                            (call_body (interp_statement_list d fuel) st f tys' refB valB pre)"
              by (rule call_body_tables[OF _ valEq refEq[unfolded args_def]])
                 (rule IHsl[OF okp qb])
            show ?thesis using CB unfolding eqS eqB
              by (cases "call_args_alias args lvB") (auto simp: Inr preS fB lvEq)
          qed
        qed
      qed
    qed
  }
qed


(* ========================================================================== *)
(* The results, for two states related by tables_sub *)
(* ========================================================================== *)

(* The hypothesis on the code: the function table of the state is
   quantifier-free (funs_quantifier_free), and so is the term or statement
   that is run. A module from which the ghost code has been erased has such a
   function table (see ghost_erasure/GhostFreeQuantifierFree.thy). *)

lemma tables_sub_okE:
  assumes "tables_sub small big" and "funs_quantifier_free (IS_Functions big)"
  obtains T where "small = with_tables T big" and "tables_ok T big"
  using assms unfolding tables_sub_iff tables_ok_def by blast

(* Terms, term lists and lvalues: the run in the small state is a TypeError,
   or it is the run in the big state. *)
theorem interp_term_tables_sub:
  assumes "tables_sub small big" and "funs_quantifier_free (IS_Functions big)"
    and "core_term_quantifier_free tm"
  shows "interp_term d fuel small tm = Inl TypeError
         \<or> interp_term d fuel small tm = interp_term d fuel big tm"
proof -
  from assms(1,2) obtain T where s: "small = with_tables T big" and ok: "tables_ok T big"
    by (rule tables_sub_okE)
  from interp_tables(1)[rule_format, OF ok assms(3)] show ?thesis unfolding s .
qed

theorem interp_term_list_tables_sub:
  assumes "tables_sub small big" and "funs_quantifier_free (IS_Functions big)"
    and "list_all core_term_quantifier_free tms"
  shows "interp_term_list d fuel small tms = Inl TypeError
         \<or> interp_term_list d fuel small tms = interp_term_list d fuel big tms"
proof -
  from assms(1,2) obtain T where s: "small = with_tables T big" and ok: "tables_ok T big"
    by (rule tables_sub_okE)
  from interp_tables(2)[rule_format, OF ok assms(3)] show ?thesis unfolding s .
qed

theorem interp_lvalue_tables_sub:
  assumes "tables_sub small big" and "funs_quantifier_free (IS_Functions big)"
    and "core_term_quantifier_free tm"
  shows "interp_lvalue d fuel w small tm = Inl TypeError
         \<or> interp_lvalue d fuel w small tm = interp_lvalue d fuel w big tm"
proof -
  from assms(1,2) obtain T where s: "small = with_tables T big" and ok: "tables_ok T big"
    by (rule tables_sub_okE)
  from interp_tables(3)[rule_format, OF ok assms(3)] show ?thesis unfolding s .
qed

(* Statements, statement lists and calls return a state: the run in the small
   state is a TypeError, or it fails with the error of the run in the big state,
   or both succeed, with the same value and related states. *)
theorem interp_statement_tables_sub:
  assumes "tables_sub small big" and "funs_quantifier_free (IS_Functions big)"
    and "core_statement_quantifier_free stmt"
  shows "interp_statement d fuel small stmt = Inl TypeError
         \<or> rel_sum (=) (\<lambda>rs rb. (\<exists>s b. rs = Continue s \<and> rb = Continue b \<and> tables_sub s b)
                              \<or> (\<exists>s b v. rs = Return s v \<and> rb = Return b v \<and> tables_sub s b))
             (interp_statement d fuel small stmt) (interp_statement d fuel big stmt)"
proof -
  from assms(1,2) obtain T where s: "small = with_tables T big" and ok: "tables_ok T big"
    by (rule tables_sub_okE)
  from ok have tw: "tables_within T big" by (simp add: tables_ok_def)
  show ?thesis
  proof (cases "interp_statement d fuel big stmt")
    case (Inl e)
    with interp_tables(4)[rule_format, OF ok assms(3), of d fuel] show ?thesis
      unfolding s by auto
  next
    case (Inr res)
    from interp_statement_static[OF Inr]
    have "tables_within T (result_state res)"
      using tw by (simp add: tables_within_def static_parts_eq_def)
    hence "tables_sub (with_tables T (result_state res)) (result_state res)"
      by (rule tables_sub_with_tables)
    with Inr interp_tables(4)[rule_format, OF ok assms(3), of d fuel] show ?thesis
      unfolding s by (cases res) auto
  qed
qed

theorem interp_statement_list_tables_sub:
  assumes "tables_sub small big" and "funs_quantifier_free (IS_Functions big)"
    and "core_statement_list_quantifier_free stmts"
  shows "interp_statement_list d fuel small stmts = Inl TypeError
         \<or> rel_sum (=) (\<lambda>rs rb. (\<exists>s b. rs = Continue s \<and> rb = Continue b \<and> tables_sub s b)
                              \<or> (\<exists>s b v. rs = Return s v \<and> rb = Return b v \<and> tables_sub s b))
             (interp_statement_list d fuel small stmts) (interp_statement_list d fuel big stmts)"
proof -
  from assms(1,2) obtain T where s: "small = with_tables T big" and ok: "tables_ok T big"
    by (rule tables_sub_okE)
  from ok have tw: "tables_within T big" by (simp add: tables_ok_def)
  show ?thesis
  proof (cases "interp_statement_list d fuel big stmts")
    case (Inl e)
    with interp_tables(5)[rule_format, OF ok assms(3), of d fuel] show ?thesis
      unfolding s by auto
  next
    case (Inr res)
    from interp_statement_list_static[OF Inr]
    have "tables_within T (result_state res)"
      using tw by (simp add: tables_within_def static_parts_eq_def)
    hence "tables_sub (with_tables T (result_state res)) (result_state res)"
      by (rule tables_sub_with_tables)
    with Inr interp_tables(5)[rule_format, OF ok assms(3), of d fuel] show ?thesis
      unfolding s by (cases res) auto
  qed
qed

theorem interp_function_call_tables_sub_strong:
  assumes "tables_sub small big" and "funs_quantifier_free (IS_Functions big)"
    and "list_all core_term_quantifier_free argTms"
  shows "interp_function_call d fuel small fnName tyArgs argTms = Inl TypeError
         \<or> rel_sum (=) (\<lambda>(s, v) (b, v'). v = v' \<and> tables_sub s b)
             (interp_function_call d fuel small fnName tyArgs argTms)
             (interp_function_call d fuel big fnName tyArgs argTms)"
proof -
  from assms(1,2) obtain T where s: "small = with_tables T big" and ok: "tables_ok T big"
    by (rule tables_sub_okE)
  from ok have tw: "tables_within T big" by (simp add: tables_ok_def)
  show ?thesis
  proof (cases "interp_function_call d fuel big fnName tyArgs argTms")
    case (Inl e)
    with interp_tables(6)[rule_format, OF ok assms(3), of d fuel fnName tyArgs] show ?thesis
      unfolding s by auto
  next
    case (Inr r)
    obtain big' v where r: "r = (big', v)" by (cases r)
    from interp_function_call_static[OF Inr[unfolded r]]
    have "tables_within T big'"
      using tw by (simp add: tables_within_def static_parts_eq_def)
    hence "tables_sub (with_tables T big') big'" by (rule tables_sub_with_tables)
    with Inr r interp_tables(6)[rule_format, OF ok assms(3), of d fuel fnName tyArgs]
    show ?thesis unfolding s by auto
  qed
qed

(* The form for a call that succeeds in the big state. *)
theorem interp_function_call_tables_sub:
  assumes "tables_sub small big" and "funs_quantifier_free (IS_Functions big)"
    and "list_all core_term_quantifier_free argTms"
    and "interp_function_call d fuel big fnName tyArgs argTms = Inr (big', v)"
  shows "interp_function_call d fuel small fnName tyArgs argTms = Inl TypeError
         \<or> (\<exists>small'. interp_function_call d fuel small fnName tyArgs argTms = Inr (small', v)
                    \<and> tables_sub small' big')"
  using interp_function_call_tables_sub_strong[OF assms(1-3), of d fuel fnName tyArgs] assms(4)
  by (cases "interp_function_call d fuel small fnName tyArgs argTms") auto

end
