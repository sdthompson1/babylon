theory CoreInterpPreservation
  imports CoreInterpLemmas
begin

(* The interpreter never changes IS_Globals, IS_Functions or the datatype
   tables (IS_DataCtors, IS_DataCtorsByType), and a statement or a function
   call hands back the IS_TyArgs, the IS_Ghost and the IS_Decreases it was
   started with. *)


(* ========================================================================== *)
(* The helper functions *)
(* ========================================================================== *)

(* IS_Globals / IS_Functions / IS_TyArgs / IS_Ghost / datatype-table preservation
   for the leaf state transformers used inside the interpreter. *)

lemma alloc_store_preserves_globals_funs:
  "IS_Globals (fst (alloc_store state v)) = IS_Globals state"
  "IS_Functions (fst (alloc_store state v)) = IS_Functions state"
  "IS_TyArgs (fst (alloc_store state v)) = IS_TyArgs state"
  "IS_DataCtorsByType (fst (alloc_store state v)) = IS_DataCtorsByType state"
  "IS_DataCtors (fst (alloc_store state v)) = IS_DataCtors state"
  "IS_ExternAlloc (fst (alloc_store state v)) = IS_ExternAlloc state"
  "IS_Ghost (fst (alloc_store state v)) = IS_Ghost state"
  "IS_Decreases (fst (alloc_store state v)) = IS_Decreases state"
  by (simp_all add: Let_def)

lemma process_one_arg_preserves_globals_funs:
  assumes "process_one_arg arg (Inr state) = Inr state'"
  shows "IS_Globals state' = IS_Globals state \<and>
         IS_Functions state' = IS_Functions state \<and>
         IS_TyArgs state' = IS_TyArgs state \<and>
         IS_DataCtorsByType state' = IS_DataCtorsByType state \<and>
         IS_DataCtors state' = IS_DataCtors state \<and>
         IS_ExternAlloc state' = IS_ExternAlloc state \<and>
         IS_Ghost state' = IS_Ghost state \<and>
         IS_Decreases state' = IS_Decreases state"
proof -
  obtain name vr gh refRes valRes where arg_eq: "arg = ((name, vr, gh), refRes, valRes)"
    by (cases arg) auto
  show ?thesis
  proof (cases vr)
    case Var
    show ?thesis
    proof (cases valRes)
      case (Inl err)
      with arg_eq Var assms show ?thesis by simp
    next
      case (Inr val)
      let ?alloc = "alloc_store state val"
      from arg_eq Var Inr assms
      have state'_eq:
        "state' = (fst ?alloc) \<lparr> IS_Locals := fmupd name (snd ?alloc) (IS_Locals (fst ?alloc)),
                                  IS_Refs := fmdrop name (IS_Refs (fst ?alloc)),
                                  IS_ConstLocals := finsert name (IS_ConstLocals (fst ?alloc)) \<rparr>"
        by (simp add: case_prod_beta)
      have "IS_Globals (fst ?alloc) = IS_Globals state"
           "IS_Functions (fst ?alloc) = IS_Functions state"
           "IS_DataCtorsByType (fst ?alloc) = IS_DataCtorsByType state"
           "IS_DataCtors (fst ?alloc) = IS_DataCtors state"
           "IS_ExternAlloc (fst ?alloc) = IS_ExternAlloc state"
           "IS_Ghost (fst ?alloc) = IS_Ghost state"
           "IS_Decreases (fst ?alloc) = IS_Decreases state"
        by (simp_all add: alloc_store_preserves_globals_funs)
      with state'_eq show ?thesis by simp
    qed
  next
    case Ref
    show ?thesis
    proof (cases refRes)
      case (Inl err)
      with arg_eq Ref assms show ?thesis by simp
    next
      case (Inr addrPath)
      obtain addr path where addrPath_eq: "addrPath = (addr, path)" by (cases addrPath)
      show ?thesis
      proof (cases valRes)
        case Inl
        with arg_eq Ref Inr addrPath_eq assms show ?thesis by simp
      next
        case (Inr v)
        from arg_eq Ref \<open>refRes = Inr addrPath\<close> addrPath_eq Inr assms
        have "state' = state \<lparr> IS_Locals := fmdrop name (IS_Locals state),
                                IS_Refs := fmupd name (addr, path) (IS_Refs state),
                                IS_ConstLocals := fminus (IS_ConstLocals state) {|name|} \<rparr>"
          by simp
        then show ?thesis by simp
      qed
    qed
  qed
qed

lemma fold_process_one_arg_preserves_globals_funs:
  assumes "fold process_one_arg args (Inr state) = Inr state'"
  shows "IS_Globals state' = IS_Globals state \<and>
         IS_Functions state' = IS_Functions state \<and>
         IS_TyArgs state' = IS_TyArgs state \<and>
         IS_DataCtorsByType state' = IS_DataCtorsByType state \<and>
         IS_DataCtors state' = IS_DataCtors state \<and>
         IS_ExternAlloc state' = IS_ExternAlloc state \<and>
         IS_Ghost state' = IS_Ghost state \<and>
         IS_Decreases state' = IS_Decreases state"
  using assms
proof (induction args arbitrary: state)
  case Nil
  then show ?case by simp
next
  case (Cons arg args)
  show ?case
  proof (cases "process_one_arg arg (Inr state)")
    case (Inl err)
    then have "fold process_one_arg (arg # args) (Inr state) = Inl err"
      by (simp add: fold_process_one_arg_error)
    with Cons.prems show ?thesis by simp
  next
    case (Inr state1)
    from process_one_arg_preserves_globals_funs[OF Inr]
    have step: "IS_Globals state1 = IS_Globals state \<and>
                IS_Functions state1 = IS_Functions state \<and>
                IS_TyArgs state1 = IS_TyArgs state \<and>
                IS_DataCtorsByType state1 = IS_DataCtorsByType state \<and>
                IS_DataCtors state1 = IS_DataCtors state \<and>
                IS_ExternAlloc state1 = IS_ExternAlloc state \<and>
                IS_Ghost state1 = IS_Ghost state \<and>
                IS_Decreases state1 = IS_Decreases state" by simp
    from Inr Cons.prems have "fold process_one_arg args (Inr state1) = Inr state'"
      by simp
    from Cons.IH[OF this] step show ?thesis by simp
  qed
qed

lemma apply_ref_updates_preserves_globals_funs:
  assumes "apply_ref_updates state lvs vs = Inr state'"
  shows "IS_Globals state' = IS_Globals state \<and>
         IS_Functions state' = IS_Functions state \<and>
         IS_TyArgs state' = IS_TyArgs state \<and>
         IS_DataCtorsByType state' = IS_DataCtorsByType state \<and>
         IS_DataCtors state' = IS_DataCtors state \<and>
         IS_ExternAlloc state' = IS_ExternAlloc state \<and>
         IS_Ghost state' = IS_Ghost state \<and>
         IS_Decreases state' = IS_Decreases state"
  using assms
proof (induction state lvs vs arbitrary: state' rule: apply_ref_updates.induct)
  case (1 state)
  then show ?case by simp
next
  case (2 state addr path rest_lvals newVal rest_vals)
  show ?case
  proof (cases "update_value_at_path (IS_Store state ! addr) path newVal")
    case (Inl err)
    with 2 show ?thesis by simp
  next
    case (Inr updated_val)
    let ?state1 = "state \<lparr> IS_Store := (IS_Store state)[addr := updated_val] \<rparr>"
    from Inr 2(2) have rec: "apply_ref_updates ?state1 rest_lvals rest_vals = Inr state'"
      by simp
    show ?thesis using "2.IH" Inr local.rec by fastforce
  qed
qed simp_all

lemma perform_swap_preserves_globals_funs:
  assumes "perform_swap state lv1 lv2 = Inr state'"
  shows "IS_Globals state' = IS_Globals state \<and>
         IS_Functions state' = IS_Functions state \<and>
         IS_TyArgs state' = IS_TyArgs state \<and>
         IS_DataCtorsByType state' = IS_DataCtorsByType state \<and>
         IS_DataCtors state' = IS_DataCtors state \<and>
         IS_ExternAlloc state' = IS_ExternAlloc state \<and>
         IS_Ghost state' = IS_Ghost state \<and>
         IS_Decreases state' = IS_Decreases state"
proof -
  obtain addr1 path1 where lv1_eq: "lv1 = (addr1, path1)" by (cases lv1)
  obtain addr2 path2 where lv2_eq: "lv2 = (addr2, path2)" by (cases lv2)
  from assms lv1_eq lv2_eq
  show ?thesis
    by (auto simp: Let_def split: sum.splits)
qed

lemma restore_scope_preserves_globals_funs:
  "IS_Globals (restore_scope old_state new_state) = IS_Globals new_state"
  "IS_Functions (restore_scope old_state new_state) = IS_Functions new_state"
  "IS_TyArgs (restore_scope old_state new_state) = IS_TyArgs old_state"
  "IS_Ghost (restore_scope old_state new_state) = IS_Ghost old_state"
  "IS_Decreases (restore_scope old_state new_state) = IS_Decreases old_state"
  by simp_all


(* ========================================================================== *)
(* The relation between two states *)
(* ========================================================================== *)

(* state' has the same globals, functions, type arguments, datatype tables,
   ghost mode and decreases-entries as state. *)
definition static_parts_eq :: "'w InterpState \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "static_parts_eq state state' \<equiv>
    IS_Globals state' = IS_Globals state \<and>
    IS_Functions state' = IS_Functions state \<and>
    IS_TyArgs state' = IS_TyArgs state \<and>
    IS_DataCtorsByType state' = IS_DataCtorsByType state \<and>
    IS_DataCtors state' = IS_DataCtors state \<and>
    IS_ExternAlloc state' = IS_ExternAlloc state \<and>
    IS_Ghost state' = IS_Ghost state \<and>
    IS_Decreases state' = IS_Decreases state"

lemma static_parts_eqD:
  assumes "static_parts_eq state state'"
  shows "IS_Globals state' = IS_Globals state"
    and "IS_Functions state' = IS_Functions state"
    and "IS_TyArgs state' = IS_TyArgs state"
    and "IS_DataCtorsByType state' = IS_DataCtorsByType state"
    and "IS_DataCtors state' = IS_DataCtors state"
    and "IS_ExternAlloc state' = IS_ExternAlloc state"
    and "IS_Ghost state' = IS_Ghost state"
    and "IS_Decreases state' = IS_Decreases state"
  using assms by (simp_all add: static_parts_eq_def)

lemma static_parts_eq_refl:
  "static_parts_eq state state"
  by (simp add: static_parts_eq_def)

lemma static_parts_eq_trans:
  assumes "static_parts_eq s1 s2" and "static_parts_eq s2 s3"
  shows "static_parts_eq s1 s3"
  using assms by (simp add: static_parts_eq_def)

(* Leaving a scope puts the type arguments, the ghost mode and the
   decreases-entries of the outer state back, and keeps everything else. *)
lemma static_parts_eq_restore_scope:
  assumes "static_parts_eq state state'"
  shows "static_parts_eq state (restore_scope state state')"
  using assms by (simp add: static_parts_eq_def)

(* The same, when the scope was entered in another mode (the body of a ghost
   loop, or an arm of a ghost match, runs in Ghost mode). *)
lemma static_parts_eq_restore_scope_mode:
  assumes "static_parts_eq (state \<lparr> IS_Ghost := g \<rparr>) state'"
  shows "static_parts_eq state (restore_scope state state')"
  using assms by (simp add: static_parts_eq_def)

lemma static_parts_eq_bind_mutable_local:
  "static_parts_eq state (bind_mutable_local varName val state)"
  by (simp add: static_parts_eq_def Let_def)

(* A call statement makes its call in a state whose mode it has raised (g
   below), and puts the mode of the original state back afterwards. Without
   that reset the mode would not be preserved. *)
lemma static_parts_eq_reset_ghost:
  assumes "static_parts_eq (state \<lparr> IS_Ghost := g \<rparr>) state'"
  shows "static_parts_eq state (state' \<lparr> IS_Ghost := IS_Ghost state \<rparr>)"
  using assms by (simp add: static_parts_eq_def)


(* ========================================================================== *)
(* The main preservation lemma *)
(* ========================================================================== *)

(* The state in which a statement finished. *)
fun result_state :: "'w ExecResult \<Rightarrow> 'w InterpState" where
  "result_state (Continue state) = state"
| "result_state (Return state _) = state"

(* All three statements are proved simultaneously by induction on the fuel.
   The depth is fixed: the statement, statement-list and function-call
   functions only ever call each other at the same depth. (Terms do not return
   a state, so nothing needs to be proved about them.) *)
lemma interp_static:
  shows "\<forall>(state :: 'w InterpState) res.
           interp_statement d fuel state stmt = Inr res \<longrightarrow>
             static_parts_eq state (result_state res)"
    and "\<forall>(state :: 'w InterpState) res.
           interp_statement_list d fuel state stmts = Inr res \<longrightarrow>
             static_parts_eq state (result_state res)"
    and "\<forall>(state :: 'w InterpState) state' retVal.
           interp_function_call d fuel state fnName argTys argTms = Inr (state', retVal) \<longrightarrow>
             static_parts_eq state state'"
proof (induction fuel arbitrary: stmt stmts fnName argTys argTms rule: nat.induct)
  case zero
  {
    case 1 show ?case by simp
  next
    case 2 show ?case by simp
  next
    case 3 show ?case by simp
  }
next
  case (Suc fuel)
  note IH_stmt = Suc.IH(1)
  note IH_stmt_list = Suc.IH(2)
  note IH_call = Suc.IH(3)
  {
    case (1 stmt) show ?case
    proof (intro allI impI)
      fix state :: "'w InterpState" and res :: "'w ExecResult"
      assume H: "interp_statement d (Suc fuel) state stmt = Inr res"
      show "static_parts_eq state (result_state res)"
      proof (cases stmt)
        case (CoreStmt_VarDecl g varName vr ty initTm)
        show ?thesis
        proof (cases vr)
          case Var
          from Var H CoreStmt_VarDecl obtain initVal where
            vp: "value_position (raise_mode state g)
                   (interp_term d fuel (raise_mode state g) initTm) = Inr initVal"
            by (auto split: sum.splits)
          note iv = value_position_InrD[OF vp]
          note cc = vp[unfolded iv]
          from Var H[symmetric] CoreStmt_VarDecl iv cc show ?thesis
            by (simp add: static_parts_eq_def Let_def)
        next
          case Ref
          \<comment> \<open>Two branches: const-base (copy) or writable-base (alias). \<close>
          from Ref H CoreStmt_VarDecl obtain baseName where
            base: "lvalue_base_name initTm = Some baseName"
            by (cases "lvalue_base_name initTm") simp_all
          show ?thesis
          proof (cases "baseName |\<in>| IS_ConstLocals state
                        \<or> (fmlookup (IS_Locals state) baseName = None
                           \<and> fmlookup (IS_Refs state) baseName = None)")
            case True
            with Ref H CoreStmt_VarDecl base obtain val where
              iv: "interp_term d fuel (raise_mode state g) initTm = Inr val"
              by (auto split: sum.splits)
            from Ref H[symmetric] CoreStmt_VarDecl base True iv show ?thesis
              by (simp add: static_parts_eq_def Let_def)
          next
            case False
            with Ref H CoreStmt_VarDecl base obtain addrPath tmVal where
              lv: "interp_writable_lvalue d fuel (raise_mode state g) initTm = Inr addrPath" and
              tv: "interp_term d fuel (raise_mode state g) initTm = Inr tmVal"
              by (auto split: sum.splits)
            from Ref H[symmetric] CoreStmt_VarDecl base False lv tv show ?thesis
              by (simp add: static_parts_eq_def)
          qed
        qed
      next
        case (CoreStmt_VarDeclCall g varName varTy castOpt fnName argTys argTms)
        \<comment> \<open>Run the call (giving newState), apply the cast, then alloc and bind. \<close>
        from H CoreStmt_VarDeclCall obtain newState retVal where
          call: "interp_function_call d fuel (raise_mode state g) fnName argTys argTms
                   = Inr (newState, retVal)"
          by (auto split: sum.splits prod.splits)
        from IH_call call have "static_parts_eq (raise_mode state g) newState" by blast
        \<comment> \<open>The statement puts the mode of the original state back.\<close>
        hence call_eq: "static_parts_eq state (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>)"
          by (rule static_parts_eq_reset_ghost)
        from H CoreStmt_VarDeclCall call obtain initVal where
          vp0: "value_position (raise_mode state g) (apply_cast_opt castOpt retVal) = Inr initVal"
          by (auto split: sum.splits)
        note cast = value_position_InrD[OF vp0] vp0[unfolded value_position_InrD[OF vp0]]
        from H[symmetric] CoreStmt_VarDeclCall call cast
        have "static_parts_eq (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>) (result_state res)"
          by (simp add: static_parts_eq_def Let_def)
        with call_eq show ?thesis by (rule static_parts_eq_trans)
      next
        case (CoreStmt_Fix _ _) with H show ?thesis by simp
      next
        case (CoreStmt_Obtain obLoc varName varTy condTm)
        show ?thesis
        proof (cases d)
          case d_zero: QZero
          with H CoreStmt_Obtain show ?thesis by simp
        next
          case d_Suc: (QSup df)
          from H[symmetric] CoreStmt_Obtain d_Suc obtain witness where
            res_eq: "res = Continue (bind_mutable_local varName witness state)"
            by (auto simp del: bind_mutable_local.simps split: sum.splits)
          show ?thesis
            by (simp only: res_eq result_state.simps static_parts_eq_bind_mutable_local)
        qed
      next
        case (CoreStmt_Use _) with H show ?thesis by simp
      next
        case (CoreStmt_Assign g lhsLv rhsTm)
        from H CoreStmt_Assign obtain addr path where
          lv: "interp_writable_lvalue d fuel (raise_mode state g) lhsLv = Inr (addr, path)"
          by (auto split: sum.splits)
        from H CoreStmt_Assign lv obtain rhsVal where
          vp: "value_position (raise_mode state g)
                 (interp_term d fuel (raise_mode state g) rhsTm) = Inr rhsVal"
          by (auto split: sum.splits)
        note rv = value_position_InrD[OF vp]
        note cc = vp[unfolded rv]
        from H CoreStmt_Assign lv rv cc obtain newVal where
          upd: "update_value_at_path (IS_Store state ! addr) path rhsVal = Inr newVal"
          by (auto simp: Let_def split: sum.splits)
        from H[symmetric] CoreStmt_Assign lv rv cc upd show ?thesis
          by (simp add: static_parts_eq_def Let_def)
      next
        case (CoreStmt_AssignCall g lhsLv castOpt fnName argTys argTms)
        \<comment> \<open>Run the call (newState), apply cast, resolve lhs in newState, store. \<close>
        from H CoreStmt_AssignCall obtain newState retVal where
          call: "interp_function_call d fuel (raise_mode state g) fnName argTys argTms
                   = Inr (newState, retVal)"
          by (auto split: sum.splits prod.splits)
        from IH_call call have "static_parts_eq (raise_mode state g) newState" by blast
        \<comment> \<open>The statement puts the mode of the original state back.\<close>
        hence call_eq: "static_parts_eq state (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>)"
          by (rule static_parts_eq_reset_ghost)
        from H CoreStmt_AssignCall call obtain rhsVal where
          vp0: "value_position (raise_mode state g) (apply_cast_opt castOpt retVal) = Inr rhsVal"
          by (auto split: sum.splits)
        note cast = value_position_InrD[OF vp0] vp0[unfolded value_position_InrD[OF vp0]]
        from H CoreStmt_AssignCall call cast obtain addr path where
          lv: "interp_writable_lvalue d fuel newState lhsLv = Inr (addr, path)"
          by (auto split: sum.splits)
        from H CoreStmt_AssignCall lv call cast obtain newVal where
          upd: "update_value_at_path (IS_Store newState ! addr) path rhsVal = Inr newVal"
          by (auto simp: Let_def split: sum.splits)
        from H[symmetric] CoreStmt_AssignCall lv call cast upd
        have "static_parts_eq (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>) (result_state res)"
          by (simp add: static_parts_eq_def Let_def)
        with call_eq show ?thesis by (rule static_parts_eq_trans)
      next
        case (CoreStmt_Swap g lhsTm rhsTm)
        from H CoreStmt_Swap obtain lhsLv where
          lhs: "interp_writable_lvalue d fuel (raise_mode state g) lhsTm = Inr lhsLv"
          by (auto split: sum.splits)
        with H CoreStmt_Swap obtain rhsLv where
          rhs: "interp_writable_lvalue d fuel (raise_mode state g) rhsTm = Inr rhsLv"
          by (auto split: sum.splits)
        with H CoreStmt_Swap lhs obtain newState where
          sw: "perform_swap state lhsLv rhsLv = Inr newState"
          and res_eq: "res = Continue newState"
          by (auto split: sum.splits)
        from perform_swap_preserves_globals_funs[OF sw] res_eq show ?thesis
          by (simp add: static_parts_eq_def)
      next
        case (CoreStmt_Return tm)
        with H obtain val where
          "interp_term d fuel state tm = Inr val"
          and res_eq: "res = Return state val"
          by (auto split: sum.splits)
        then show ?thesis by (simp add: static_parts_eq_refl)
      next
        case (CoreStmt_Assert condOpt proofBody)
        show ?thesis
        proof (cases condOpt)
          case None
          with H CoreStmt_Assert show ?thesis by simp
        next
          case (Some condTm)
          from H CoreStmt_Assert Some obtain condVal where
            cv: "interp_term d fuel (state \<lparr> IS_Ghost := Ghost \<rparr>) condTm = Inr condVal"
            by (auto split: sum.splits)
          have "res = Continue state"
          proof (cases condVal)
            case (CV_Bool b)
            with H CoreStmt_Assert Some cv show ?thesis by (cases b) simp_all
          qed (use H CoreStmt_Assert Some cv in simp_all)
          then show ?thesis by (simp add: static_parts_eq_refl)
        qed
      next
        case (CoreStmt_Assume _) with H
        have "res = Continue state" by simp
        then show ?thesis by (simp add: static_parts_eq_refl)
      next
        case (CoreStmt_While g condTm invars decr bodyStmts)
        \<comment> \<open>The run succeeded, so the invariants were evaluated and all held. \<close>
        from H CoreStmt_While obtain invarVals where
          iv: "interp_term_list d fuel (state \<lparr> IS_Ghost := Ghost \<rparr>) invars = Inr invarVals" and
          ie: "conditions_error invarVals = None"
          by (auto split: sum.splits option.splits)
        note [simp] = iv ie
        from H CoreStmt_While obtain condVal where
          vp: "value_position (raise_mode state g)
                 (interp_term d fuel (raise_mode state g) condTm) = Inr condVal"
          by (auto split: sum.splits)
        note cv = value_position_InrD[OF vp] vp[unfolded value_position_InrD[OF vp]]
        show ?thesis
        proof (cases condVal)
          case (CV_Bool b)
          show ?thesis
          proof (cases b)
            case False
            with CoreStmt_While H cv CV_Bool
            have "res = Continue state" by simp
            then show ?thesis by (simp add: static_parts_eq_refl)
          next
            case True
            \<comment> \<open>The decreases-term (if any) was evaluated before the body. \<close>
            with CoreStmt_While H cv CV_Bool
            obtain decrVal where
              dv: "eval_decreases (interp_term d fuel (state \<lparr> IS_Ghost := Ghost \<rparr>)) decr = Inr decrVal"
              by (auto split: sum.splits)
            note [simp] = dv
            from CoreStmt_While H cv CV_Bool True
            obtain bodyRes where
              body: "interp_statement_list d fuel (raise_mode state g) bodyStmts = Inr bodyRes"
              by (auto split: sum.splits)
            from IH_stmt_list body
            have body_eq: "static_parts_eq (raise_mode state g) (result_state bodyRes)" by blast
            show ?thesis
            proof (cases bodyRes)
              case (Continue state1)
              let ?rs = "restore_scope state state1"
              from body_eq Continue have eq1: "static_parts_eq (raise_mode state g) state1" by simp
              have eq_rs: "static_parts_eq state ?rs"
                by (rule static_parts_eq_restore_scope_mode[OF eq1])
              \<comment> \<open>The decreases-term was evaluated again after the body, and the
                  check passed. \<close>
              from CoreStmt_While H cv CV_Bool True body Continue
              obtain decrVal' where
                dv': "eval_decreases (interp_term d fuel (?rs \<lparr> IS_Ghost := Ghost \<rparr>)) decr
                        = Inr decrVal'" and
                de: "decreases_error (map_option DE_Value decrVal) decrVal' = None"
                by (auto split: sum.splits option.splits)
              from CoreStmt_While H cv CV_Bool True body Continue dv' de
              have rec_eq: "interp_statement d fuel ?rs
                               (CoreStmt_While g condTm invars decr bodyStmts) = Inr res"
                by simp
              from IH_stmt rec_eq
              have "static_parts_eq ?rs (result_state res)" by blast
              with eq_rs show ?thesis by (rule static_parts_eq_trans)
            next
              case (Return state1 v)
              from body_eq Return have eq1: "static_parts_eq (raise_mode state g) state1" by simp
              from CoreStmt_While H cv CV_Bool True body Return
              have res_eq: "res = Return (restore_scope state state1) v"
                by simp
              show ?thesis
                by (simp only: res_eq result_state.simps static_parts_eq_restore_scope_mode[OF eq1])
            qed
          qed
        \<comment> \<open>Non-bool cond value: TypeError, contradicts H. \<close>
        qed (use CoreStmt_While H cv in simp_all)
      next
        case (CoreStmt_Match g scrutTm arms)
        from H CoreStmt_Match obtain scrutVal where
          sv: "interp_term d fuel (raise_mode state g) scrutTm = Inr scrutVal"
          by (auto split: sum.splits)
        from H CoreStmt_Match sv obtain armStmts where
          arm: "find_matching_arm scrutVal arms = Inr armStmts"
          by (auto split: sum.splits)
        from H CoreStmt_Match sv arm obtain bodyRes where
          body: "interp_statement_list d fuel (raise_mode state g) armStmts = Inr bodyRes"
          by (auto split: sum.splits)
        from IH_stmt_list body
        have body_eq: "static_parts_eq (raise_mode state g) (result_state bodyRes)" by blast
        show ?thesis
        proof (cases bodyRes)
          case (Continue state1)
          from body_eq Continue have eq1: "static_parts_eq (raise_mode state g) state1" by simp
          from CoreStmt_Match H sv arm body Continue
          have res_eq: "res = Continue (restore_scope state state1)" by simp
          show ?thesis
            by (simp only: res_eq result_state.simps static_parts_eq_restore_scope_mode[OF eq1])
        next
          case (Return state1 v)
          from body_eq Return have eq1: "static_parts_eq (raise_mode state g) state1" by simp
          from CoreStmt_Match H sv arm body Return
          have res_eq: "res = Return (restore_scope state state1) v" by simp
          show ?thesis
            by (simp only: res_eq result_state.simps static_parts_eq_restore_scope_mode[OF eq1])
        qed
      next
        case (CoreStmt_ShowHide _ _) with H
        have "res = Continue state" by simp
        then show ?thesis by (simp add: static_parts_eq_refl)
      next
        case (CoreStmt_Block body)
        from H CoreStmt_Block obtain bodyRes where
          body: "interp_statement_list d fuel state body = Inr bodyRes"
          by (auto split: sum.splits)
        from IH_stmt_list body
        have body_eq: "static_parts_eq state (result_state bodyRes)" by blast
        show ?thesis
        proof (cases bodyRes)
          case (Continue state1)
          from body_eq Continue have eq1: "static_parts_eq state state1" by simp
          from CoreStmt_Block H body Continue
          have res_eq: "res = Continue (restore_scope state state1)" by simp
          show ?thesis
            by (simp only: res_eq result_state.simps static_parts_eq_restore_scope[OF eq1])
        next
          case (Return state1 v)
          from body_eq Return have eq1: "static_parts_eq state state1" by simp
          from CoreStmt_Block H body Return
          have res_eq: "res = Return (restore_scope state state1) v" by simp
          show ?thesis
            by (simp only: res_eq result_state.simps static_parts_eq_restore_scope[OF eq1])
        qed
      qed
    qed
  next
    case (2 stmts) show ?case
    proof (intro allI impI)
      fix state :: "'w InterpState" and res :: "'w ExecResult"
      assume H: "interp_statement_list d (Suc fuel) state stmts = Inr res"
      show "static_parts_eq state (result_state res)"
      proof (cases stmts)
        case Nil
        with H have "res = Continue state" by simp
        then show ?thesis by (simp add: static_parts_eq_refl)
      next
        case (Cons stmt1 rest)
        with H obtain res1 where
          r1: "interp_statement d fuel state stmt1 = Inr res1"
          by (auto split: sum.splits)
        from IH_stmt r1 have eq1: "static_parts_eq state (result_state res1)" by blast
        show ?thesis
        proof (cases res1)
          case (Continue state1)
          from eq1 Continue have step1: "static_parts_eq state state1" by simp
          from Cons H r1 Continue
          have rec: "interp_statement_list d fuel state1 rest = Inr res" by simp
          from IH_stmt_list rec have step2: "static_parts_eq state1 (result_state res)" by blast
          from step1 step2 show ?thesis by (rule static_parts_eq_trans)
        next
          case (Return state1 v)
          from Cons H r1 Return have "res = Return state1 v" by simp
          with eq1 Return show ?thesis by simp
        qed
      qed
    qed
  next
    case (3 fnName argTys argTms) show ?case
    proof (intro allI impI)
      fix state :: "'w InterpState" and state' :: "'w InterpState" and retVal
      assume H0: "interp_function_call d (Suc fuel) state fnName argTys argTms = Inr (state', retVal)"
      \<comment> \<open>Take the call apart: the function, the state with the arguments bound, and
          the body's result. The contract checks passed and did not change the state,
          so the body's result is the call's result. \<close>
      let ?refResults = "\<lambda>f. map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms"
      let ?valResults = "\<lambda>f. map_args (interp_term d fuel) state (IF_Args f) argTms"
      from interp_function_call_InrE[OF H0] obtain f preCallState m where
        f_lookup: "fmlookup (IS_Functions state) fnName = Some f" and
        len_eq: "length argTms = length (IF_Args f)" and
        tyLen_eq: "length argTys = length (IF_TyArgs f)" and
        fold_eq: "fold process_one_arg (zip (IF_Args f) (zip (?refResults f) (?valResults f)))
                    (Inr (state \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||},
                                  IS_TyArgs := fmap_of_list (zip (IF_TyArgs f)
                                                 (map (apply_subst (IS_TyArgs state)) argTys)) \<rparr>))
                  = Inr preCallState" and
        body: "call_body (interp_statement_list d fuel) state f
                 (map (apply_subst (IS_TyArgs state)) argTys)
                 (?refResults f) (?valResults f) (update_decreases_entry fnName m preCallState)
               = Inr (state', retVal)"
        by blast
      \<comment> \<open>Binding the arguments installs the callee's type arguments, so IS_TyArgs
          is not preserved at this point; restore_scope puts the caller's back. \<close>
      from fold_process_one_arg_preserves_globals_funs[OF fold_eq]
      have pre_gf: "IS_Globals preCallState = IS_Globals state \<and>
                    IS_Functions preCallState = IS_Functions state \<and>
                    IS_DataCtorsByType preCallState = IS_DataCtorsByType state \<and>
                    IS_DataCtors preCallState = IS_DataCtors state \<and>
                    IS_ExternAlloc preCallState = IS_ExternAlloc state"
        by simp
      \<comment> \<open>The body runs with the decreases-entry of the function set; restore_scope
          puts the caller's entries back as well. \<close>
      let ?enterState = "update_decreases_entry fnName m preCallState"

      show "static_parts_eq state state'"
      proof (cases "IF_Body f")
        case (Inl bodyStmts)
        \<comment> \<open>Babylon body. \<close>
        from body Inl
        obtain bodyRes where bodyEval:
          "interp_statement_list d fuel ?enterState bodyStmts = Inr bodyRes"
          by (cases "interp_statement_list d fuel ?enterState bodyStmts")
             (simp_all add: call_body_def)
        show ?thesis
        proof (cases bodyRes)
          case (Continue _)
          with body Inl bodyEval show ?thesis
            by (simp add: call_body_def)
        next
          case (Return postCallState bodyRetVal)
          from IH_stmt_list bodyEval
          have "static_parts_eq ?enterState (result_state bodyRes)" by blast
          with Return have body_eq: "static_parts_eq ?enterState postCallState" by simp
          from body Inl bodyEval Return
          have state'_eq: "state' = restore_scope state postCallState"
            by (simp add: call_body_def split: sum.splits)
          from state'_eq static_parts_eqD[OF body_eq] pre_gf show ?thesis
            by (simp add: static_parts_eq_def)
        qed
      next
        case (Inr externFun)
        \<comment> \<open>Extern function. \<close>
        let ?tys = "map (apply_subst (IS_TyArgs state)) argTys"
        let ?vals = "rights (?valResults f)"
        let ?refs = "rights (map (\<lambda>((_, vr, _), refResult).
                                      if vr = Ref then refResult else Inl TypeError)
                                 (zip (IF_Args f) (?refResults f)))"
        from call_body_extern_InrD[OF Inr body]
        obtain newWorld refUpdates where
          ext_eq: "externFun (IS_World state) ?tys ?vals = Some (newWorld, refUpdates, retVal)" and
          final_eq: "apply_ref_updates (state \<lparr> IS_World := newWorld \<rparr>) ?refs refUpdates
                       = Inr state'"
          by (elim exE conjE)
        let ?stateW = "state \<lparr> IS_World := newWorld \<rparr>"
        from apply_ref_updates_preserves_globals_funs[OF final_eq] show ?thesis
          by (simp add: static_parts_eq_def)
      qed
    qed
  }
qed


(* ========================================================================== *)
(* Corollaries, in the form that callers use *)
(* ========================================================================== *)

theorem interp_statement_static:
  assumes "interp_statement d fuel state stmt = Inr res"
  shows "static_parts_eq state (result_state res)"
  by (rule interp_static(1)[rule_format, OF assms])

theorem interp_statement_list_static:
  assumes "interp_statement_list d fuel state stmts = Inr res"
  shows "static_parts_eq state (result_state res)"
  by (rule interp_static(2)[rule_format, OF assms])

theorem interp_function_call_static:
  assumes "interp_function_call d fuel state fnName argTys argTms = Inr (state', retVal)"
  shows "static_parts_eq state state'"
  by (rule interp_static(3)[rule_format, OF assms])

end
