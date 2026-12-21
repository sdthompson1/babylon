theory CoreInterpOwned
  imports CoreInterpFrame
begin

(* Facts about the owners of a state (IS_Owned): the store cells made by an
   executable `var` declaration. *)


(* ========================================================================== *)
(* A call hands back the caller's owners *)
(* ========================================================================== *)

lemma apply_ref_updates_owned:
  assumes "apply_ref_updates state lvs vals = Inr state'"
  shows "IS_Owned state' = IS_Owned state"
  using assms
proof (induction lvs arbitrary: state vals)
  case Nil
  then show ?case by (cases vals) simp_all
next
  case (Cons lv rest)
  obtain addr path where lv_eq: "lv = (addr, path)" by (cases lv)
  from Cons.prems obtain v vs where vals_eq: "vals = v # vs"
    by (cases vals) (simp_all add: lv_eq)
  from Cons.prems obtain updated where
    rest_eq: "apply_ref_updates (state \<lparr> IS_Store := (IS_Store state)[addr := updated] \<rparr>)
                rest vs = Inr state'"
    unfolding lv_eq vals_eq by (auto simp: Let_def split: sum.splits)
  from Cons.IH[OF rest_eq] show ?case by simp
qed

lemma call_body_owned:
  assumes "call_body run state f tyArgs refResults valResults preCallState = Inr (state', v)"
  shows "IS_Owned state' = IS_Owned state"
proof (cases "IF_Body f")
  case (Inl body)
  with assms show ?thesis
    by (auto simp: call_body_def split: sum.splits ExecResult.splits)
next
  case (Inr ext)
  with assms obtain w refs upds where
    "apply_ref_updates (state \<lparr> IS_World := w \<rparr>) refs upds = Inr state'"
    by (auto simp: call_body_def Let_def split: option.splits sum.splits)
  from apply_ref_updates_owned[OF this] show ?thesis by simp
qed

(* A successful call hands back the caller's owners. *)
theorem interp_function_call_owned:
  assumes "interp_function_call d fuel state fnName argTys argTms = Inr (state', v)"
  shows "IS_Owned state' = IS_Owned state"
proof (cases fuel)
  case 0
  with assms show ?thesis by simp
next
  case (Suc fuel')
  from assms[unfolded Suc] show ?thesis
    by (rule interp_function_call_InrE) (rule call_body_owned)
qed


(* Binding the arguments of a call makes no owner. *)
lemma process_one_arg_owned:
  assumes "process_one_arg arg (Inr state) = Inr state'"
  shows "IS_Owned state' = IS_Owned state"
proof -
  obtain name vr gh refRes valRes where arg_eq: "arg = ((name, vr, gh), refRes, valRes)"
    by (cases arg) auto
  from assms show ?thesis
    unfolding arg_eq by (cases vr; cases refRes; cases valRes) (auto simp: Let_def)
qed

lemma fold_process_one_arg_owned:
  assumes "fold process_one_arg args (Inr state) = Inr state'"
  shows "IS_Owned state' = IS_Owned state"
  using assms
proof (induction args arbitrary: state)
  case Nil
  then show ?case by simp
next
  case (Cons arg rest)
  show ?case
  proof (cases "process_one_arg arg (Inr state)")
    case (Inl err)
    with Cons.prems show ?thesis by (simp add: fold_process_one_arg_error)
  next
    case (Inr mid)
    with Cons.prems have "fold process_one_arg rest (Inr mid) = Inr state'" by simp
    from Cons.IH[OF this] process_one_arg_owned[OF Inr] show ?thesis by simp
  qed
qed

lemma perform_swap_owned:
  assumes "perform_swap state lv1 lv2 = Inr state'"
  shows "IS_Owned state' = IS_Owned state"
proof -
  obtain a1 p1 a2 p2 where "lv1 = (a1, p1)" "lv2 = (a2, p2)" by (cases lv1; cases lv2) auto
  with assms[symmetric] show ?thesis by (auto simp: Let_def split: sum.splits)
qed


(* ========================================================================== *)
(* What a statement does to the owners *)
(* ========================================================================== *)

(* state' can be reached from state by running statements: the store has not
   shrunk, the cells of state are owners in state' exactly when they were in
   state, and an owner that is new is a cell of state'. *)
definition owned_step :: "'w InterpState \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "owned_step state state' \<longleftrightarrow>
     length (IS_Store state) \<le> length (IS_Store state') \<and>
     (\<forall>a < length (IS_Store state). a |\<in>| IS_Owned state' \<longleftrightarrow> a |\<in>| IS_Owned state) \<and>
     (\<forall>a. a |\<in>| IS_Owned state' \<longrightarrow> a |\<in>| IS_Owned state \<or> a < length (IS_Store state'))"

lemma owned_stepD:
  assumes "owned_step state state'"
  shows "length (IS_Store state) \<le> length (IS_Store state')"
    and "\<And>a. a < length (IS_Store state) \<Longrightarrow> a |\<in>| IS_Owned state' \<longleftrightarrow> a |\<in>| IS_Owned state"
    and "\<And>a. a |\<in>| IS_Owned state' \<Longrightarrow> a |\<in>| IS_Owned state \<or> a < length (IS_Store state')"
  using assms unfolding owned_step_def by blast+

lemma owned_step_same:
  assumes "IS_Owned state' = IS_Owned state"
    and "length (IS_Store state) \<le> length (IS_Store state')"
  shows "owned_step state state'"
  using assms unfolding owned_step_def by simp

lemma owned_step_trans:
  assumes "owned_step s1 s2" and "owned_step s2 s3"
  shows "owned_step s1 s3"
  unfolding owned_step_def
proof (intro conjI allI impI)
  show "length (IS_Store s1) \<le> length (IS_Store s3)"
    using owned_stepD(1)[OF assms(1)] owned_stepD(1)[OF assms(2)] by simp
next
  fix a assume lt: "a < length (IS_Store s1)"
  then have lt2: "a < length (IS_Store s2)" using owned_stepD(1)[OF assms(1)] by simp
  show "a |\<in>| IS_Owned s3 \<longleftrightarrow> a |\<in>| IS_Owned s1"
    using owned_stepD(2)[OF assms(2) lt2] owned_stepD(2)[OF assms(1) lt] by simp
next
  fix a assume "a |\<in>| IS_Owned s3"
  from owned_stepD(3)[OF assms(2) this]
  show "a |\<in>| IS_Owned s1 \<or> a < length (IS_Store s3)"
  proof
    assume "a |\<in>| IS_Owned s2"
    from owned_stepD(3)[OF assms(1) this] owned_stepD(1)[OF assms(2)] show ?thesis by auto
  qed simp
qed

(* The declaration of a var: the new cell, and nothing else, may become an
   owner. *)
lemma owned_step_bind_var_local:
  assumes "IS_Owned state1 = IS_Owned state"
    and "length (IS_Store state1) = length (IS_Store state)"
  shows "owned_step state (bind_var_local mode varName val state1)"
  using assms unfolding owned_step_def by (auto simp: Let_def)

(* Both statements are proved together by induction on the fuel, at a fixed
   depth. Calls need no induction: interp_function_call_owned. *)
lemma interp_owned:
  shows "\<forall>(state :: 'w InterpState) res.
           interp_statement d fuel state stmt = Inr res \<longrightarrow>
             owned_step state (result_state res)"
    and "\<forall>(state :: 'w InterpState) res.
           interp_statement_list d fuel state stmts = Inr res \<longrightarrow>
             owned_step state (result_state res)"
proof (induction fuel arbitrary: stmt stmts rule: nat.induct)
  case zero
  {
    case 1 show ?case by simp
  next
    case 2 show ?case by simp
  }
next
  case (Suc fuel)
  note IH_stmt = Suc.IH(1)[rule_format]
  note IH_list = Suc.IH(2)[rule_format]
  {
    case (1 stmt) show ?case
    proof (intro allI impI)
      fix state :: "'w InterpState" and res :: "'w ExecResult"
      assume H: "interp_statement d (Suc fuel) state stmt = Inr res"
      note len = frame_stepD(1)[OF interp_statement_frame[OF H]]
      \<comment> \<open>Most statements hand back the owners they started with.\<close>
      note same = owned_step_same[OF _ len]
      show "owned_step state (result_state res)"
      proof (cases stmt)
        case (CoreStmt_VarDecl g varName vr ty initTm)
        show ?thesis
        proof (cases vr)
          case Var
          from Var H CoreStmt_VarDecl obtain mode initVal where
            "res = Continue (bind_var_local mode varName initVal state)"
            by (auto split: sum.splits simp del: bind_var_local.simps)
          then show ?thesis by (simp add: owned_step_bind_var_local del: bind_var_local.simps)
        next
          case Ref
          from Ref H[symmetric] CoreStmt_VarDecl
          have "IS_Owned (result_state res) = IS_Owned state"
            by (auto simp: Let_def split: option.splits sum.splits if_splits)
          then show ?thesis by (rule same)
        qed
      next
        case (CoreStmt_VarDeclCall g varName varTy castOpt fnName argTys argTms)
        from H CoreStmt_VarDeclCall obtain newState retVal mode initVal where
          call: "interp_function_call d fuel (raise_mode state g) fnName argTys argTms
                   = Inr (newState, retVal)" and
          res_eq: "res = Continue (bind_var_local mode varName initVal
                                     (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>))"
          by (auto split: sum.splits prod.splits simp del: bind_var_local.simps)
        have "IS_Owned (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>) = IS_Owned state"
          using interp_function_call_owned[OF call] by simp
        moreover have "length (IS_Store (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>))
                         = length (IS_Store state)"
          using interp_function_call_frame(5)[OF call] by simp
        ultimately show ?thesis
          unfolding res_eq result_state.simps by (rule owned_step_bind_var_local)
      next
        case (CoreStmt_Assign g lhsLv rhsTm)
        from H[symmetric] CoreStmt_Assign
        have "IS_Owned (result_state res) = IS_Owned state"
          by (auto simp: Let_def split: sum.splits prod.splits)
        then show ?thesis by (rule same)
      next
        case (CoreStmt_AssignCall g lhsLv castOpt fnName argTys argTms)
        from H CoreStmt_AssignCall obtain newState retVal where
          call: "interp_function_call d fuel (raise_mode state g) fnName argTys argTms
                   = Inr (newState, retVal)"
          by (auto split: sum.splits prod.splits)
        from H[symmetric] CoreStmt_AssignCall call
        have "IS_Owned (result_state res) = IS_Owned newState"
          by (auto simp: Let_def split: sum.splits prod.splits)
        with interp_function_call_owned[OF call]
        have "IS_Owned (result_state res) = IS_Owned state" by simp
        then show ?thesis by (rule same)
      next
        case (CoreStmt_Swap g lhsTm rhsTm)
        from H CoreStmt_Swap obtain lhsLv rhsLv newState where
          sw: "perform_swap state lhsLv rhsLv = Inr newState" and
          res_eq: "res = Continue newState"
          by (auto split: sum.splits)
        from perform_swap_owned[OF sw] res_eq
        have "IS_Owned (result_state res) = IS_Owned state" by simp
        then show ?thesis by (rule same)
      next
        case (CoreStmt_Return tm)
        with H have "IS_Owned (result_state res) = IS_Owned state"
          by (auto split: sum.splits)
        then show ?thesis by (rule same)
      next
        case (CoreStmt_Assert condOpt proofBody)
        with H have "IS_Owned (result_state res) = IS_Owned state"
          by (cases condOpt) (auto split: sum.splits CoreValue.splits bool.splits)
        then show ?thesis by (rule same)
      next
        case (CoreStmt_Assume tm)
        with H have "IS_Owned (result_state res) = IS_Owned state" by auto
        then show ?thesis by (rule same)
      next
        case (CoreStmt_ShowHide sh name)
        with H have "IS_Owned (result_state res) = IS_Owned state" by auto
        then show ?thesis by (rule same)
      next
        case (CoreStmt_Fix x ty) with H show ?thesis by simp
      next
        case (CoreStmt_Use tm) with H show ?thesis by simp
      next
        case (CoreStmt_Obtain obLoc varName varTy condTm)
        show ?thesis
        proof (cases d)
          case QZero
          with H CoreStmt_Obtain show ?thesis by simp
        next
          case (QSup df)
          from H[symmetric] CoreStmt_Obtain QSup obtain witness where
            "res = Continue (bind_mutable_local varName witness state)"
            by (auto simp del: bind_mutable_local.simps split: sum.splits)
          then have "IS_Owned (result_state res) = IS_Owned state" by (simp add: Let_def)
          then show ?thesis by (rule same)
        qed
      next
        case (CoreStmt_Block body)
        from H CoreStmt_Block have "IS_Owned (result_state res) = IS_Owned state"
          by (auto split: sum.splits ExecResult.splits)
        then show ?thesis by (rule same)
      next
        case (CoreStmt_Match g scrutTm arms)
        from H CoreStmt_Match have "IS_Owned (result_state res) = IS_Owned state"
          by (auto split: sum.splits ExecResult.splits)
        then show ?thesis by (rule same)
      next
        case (CoreStmt_While g condTm invars decr bodyStmts)
        \<comment> \<open>Either the loop ends here, in a state with the owners it started
            with, or the scope of the body is left (which puts the owners
            back) and the loop runs again from there.\<close>
        from H CoreStmt_While
        have "IS_Owned (result_state res) = IS_Owned state
              \<or> (\<exists>state1. length (IS_Store state) \<le> length (IS_Store state1)
                    \<and> interp_statement d fuel (restore_scope state state1) stmt = Inr res)"
        proof -
          from H CoreStmt_While obtain condVal where
            vp: "value_position (raise_mode state g)
                   (interp_term d fuel (raise_mode state g) condTm) = Inr condVal"
            by (auto split: sum.splits option.splits)
          show ?thesis
          proof (cases "condVal = CV_Bool True")
            case False
            with H CoreStmt_While vp have "res = Continue state"
              by (auto split: sum.splits option.splits CoreValue.splits bool.splits)
            then show ?thesis by simp
          next
            case True
            with H CoreStmt_While vp obtain bodyRes where
              body: "interp_statement_list d fuel (raise_mode state g) bodyStmts = Inr bodyRes"
              by (auto split: sum.splits option.splits)
            have len1: "length (IS_Store state) \<le> length (IS_Store (result_state bodyRes))"
              using frame_stepD(1)[OF interp_statement_list_frame[OF body]] by simp
            show ?thesis
            proof (cases bodyRes)
              case (Return state1 v)
              with H CoreStmt_While vp True body
              have "res = Return (restore_scope state state1) v"
                by (auto split: sum.splits option.splits)
              then show ?thesis by simp
            next
              case (Continue state1)
              with H CoreStmt_While vp True body
              have "interp_statement d fuel (restore_scope state state1) stmt = Inr res"
                by (auto split: sum.splits option.splits)
              with len1 Continue show ?thesis by auto
            qed
          qed
        qed
        then show ?thesis
        proof (elim disjE exE conjE)
          assume "IS_Owned (result_state res) = IS_Owned state"
          then show ?thesis by (rule same)
        next
          fix state1
          assume len1: "length (IS_Store state) \<le> length (IS_Store state1)"
            and rec: "interp_statement d fuel (restore_scope state state1) stmt = Inr res"
          have "owned_step state (restore_scope state state1)"
            by (rule owned_step_same) (use len1 in simp_all)
          moreover have "owned_step (restore_scope state state1) (result_state res)"
            by (rule IH_stmt[OF rec])
          ultimately show ?thesis by (rule owned_step_trans)
        qed
      qed
    qed
  next
    case (2 stmts) show ?case
    proof (intro allI impI)
      fix state :: "'w InterpState" and res :: "'w ExecResult"
      assume H: "interp_statement_list d (Suc fuel) state stmts = Inr res"
      show "owned_step state (result_state res)"
      proof (cases stmts)
        case Nil
        with H show ?thesis by (auto simp: owned_step_same)
      next
        case (Cons stmt rest)
        from H Cons obtain r1 where
          s1: "interp_statement d fuel state stmt = Inr r1"
          by (auto split: sum.splits)
        note o1 = IH_stmt[OF s1]
        show ?thesis
        proof (cases r1)
          case (Return state1 v)
          with H Cons s1 have "res = r1" by simp
          with o1 show ?thesis by simp
        next
          case (Continue state1)
          with H Cons s1 have "interp_statement_list d fuel state1 rest = Inr res" by simp
          from IH_list[OF this] o1 Continue show ?thesis
            by (auto intro: owned_step_trans)
        qed
      qed
    qed
  }
qed

theorem interp_statement_owned:
  assumes "interp_statement d fuel state stmt = Inr res"
  shows "owned_step state (result_state res)"
  by (rule interp_owned(1)[rule_format, OF assms])

theorem interp_statement_list_owned:
  assumes "interp_statement_list d fuel state stmts = Inr res"
  shows "owned_step state (result_state res)"
  by (rule interp_owned(2)[rule_format, OF assms])

(* A successful statement or statement list hands back a set of owners that
   agrees with the old one below the old store length. *)
corollary interp_statement_owned_below:
  assumes "interp_statement d fuel state stmt = Inr res"
    and "a < length (IS_Store state)"
  shows "a |\<in>| IS_Owned (result_state res) \<longleftrightarrow> a |\<in>| IS_Owned state"
  by (rule owned_stepD(2)[OF interp_statement_owned[OF assms(1)] assms(2)])

corollary interp_statement_list_owned_below:
  assumes "interp_statement_list d fuel state stmts = Inr res"
    and "a < length (IS_Store state)"
  shows "a |\<in>| IS_Owned (result_state res) \<longleftrightarrow> a |\<in>| IS_Owned state"
  by (rule owned_stepD(2)[OF interp_statement_list_owned[OF assms(1)] assms(2)])


(* ========================================================================== *)
(* Every owner is a cell of the store *)
(* ========================================================================== *)

definition owned_in_bounds :: "'w InterpState \<Rightarrow> bool" where
  "owned_in_bounds state \<longleftrightarrow> (\<forall>a. a |\<in>| IS_Owned state \<longrightarrow> a < length (IS_Store state))"

lemma owned_step_in_bounds:
  assumes "owned_step state state'" and "owned_in_bounds state"
  shows "owned_in_bounds state'"
  unfolding owned_in_bounds_def
proof (intro allI impI)
  fix a assume "a |\<in>| IS_Owned state'"
  from owned_stepD(3)[OF assms(1) this] assms(2) owned_stepD(1)[OF assms(1)]
  show "a < length (IS_Store state')" by (auto simp: owned_in_bounds_def)
qed

(* The property is kept by statements and by calls. *)
corollary interp_statement_owned_in_bounds:
  assumes "interp_statement d fuel state stmt = Inr res" and "owned_in_bounds state"
  shows "owned_in_bounds (result_state res)"
  by (rule owned_step_in_bounds[OF interp_statement_owned[OF assms(1)] assms(2)])

corollary interp_statement_list_owned_in_bounds:
  assumes "interp_statement_list d fuel state stmts = Inr res" and "owned_in_bounds state"
  shows "owned_in_bounds (result_state res)"
  by (rule owned_step_in_bounds[OF interp_statement_list_owned[OF assms(1)] assms(2)])

corollary interp_function_call_owned_in_bounds:
  assumes "interp_function_call d fuel state fnName argTys argTms = Inr (state', v)"
    and "owned_in_bounds state"
  shows "owned_in_bounds state'"
  using assms(2) interp_function_call_owned[OF assms(1)] interp_function_call_frame(5)[OF assms(1)]
  by (simp add: owned_in_bounds_def)



(* ========================================================================== *)
(* What the two leak rules say about a run that succeeds *)
(* ========================================================================== *)

(* Rule L1. A scope that was left held no allocated owner among the cells
   that the exit dropped; the state after the exit is that of restore_scope. *)
theorem leave_scope_Inr:
  assumes "leave_scope old new = Inr s"
  shows "s = restore_scope old new"
    and "\<And>a. a |\<in>| IS_Owned new \<Longrightarrow> length (IS_Store old) \<le> a
              \<Longrightarrow> a < length (IS_Store new)
              \<Longrightarrow> \<not> is_allocated (IS_ExternAlloc new) (IS_Store new ! a)"
  using assms by (auto simp: leave_scope_Inr_iff scope_leaks_def)

(* Rule L2. An assignment that succeeded read the value at its left-hand
   side before replacing it, and when the mode of the statement is NotGhost
   that value was not allocated. *)
theorem interp_Assign_InrE:
  assumes "interp_statement d (Suc fuel) state (CoreStmt_Assign g lhs rhs) = Inr res"
  obtains addr path rhsVal oldVal newVal where
    "interp_writable_lvalue d fuel (raise_mode state g) lhs = Inr (addr, path)"
    and "value_position (raise_mode state g) (interp_term d fuel (raise_mode state g) rhs)
           = Inr rhsVal"
    and "get_value_at_path (IS_Store state ! addr) path = Inr oldVal"
    and "param_mode (IS_Ghost state) g = NotGhost
           \<Longrightarrow> \<not> is_allocated (IS_ExternAlloc state) oldVal"
    and "update_value_at_path (IS_Store state ! addr) path rhsVal = Inr newVal"
    and "res = Continue (state \<lparr> IS_Store := (IS_Store state)[addr := newVal] \<rparr>)"
proof -
  from assms obtain addr path where
    lv: "interp_writable_lvalue d fuel (raise_mode state g) lhs = Inr (addr, path)"
    by (auto split: sum.splits)
  from assms lv obtain rhsVal where
    vp: "value_position (raise_mode state g) (interp_term d fuel (raise_mode state g) rhs)
           = Inr rhsVal"
    by (auto split: sum.splits)
  from assms lv vp obtain newVal where
    ow: "overwrite_error (raise_mode state g) (get_value_at_path (IS_Store state ! addr) path)
           = None" and
    upd: "update_value_at_path (IS_Store state ! addr) path rhsVal = Inr newVal" and
    res_eq: "res = Continue (state \<lparr> IS_Store := (IS_Store state)[addr := newVal] \<rparr>)"
    by (auto simp: Let_def split: sum.splits)
  from ow obtain oldVal where
    rd: "get_value_at_path (IS_Store state ! addr) path = Inr oldVal" and
    na: "param_mode (IS_Ghost state) g = NotGhost
           \<Longrightarrow> \<not> is_allocated (IS_ExternAlloc state) oldVal"
    by (auto simp: overwrite_error_None_iff)
  show thesis by (rule that[OF lv vp rd na upd res_eq])
qed

(* The same for an assignment from a call: the value that is replaced is the
   one that the call left at the left-hand side. *)
theorem interp_AssignCall_InrE:
  assumes "interp_statement d (Suc fuel) state
             (CoreStmt_AssignCall g lhs castOpt fnName argTys argTms) = Inr res"
  obtains newState retVal rhsVal addr path oldVal newVal where
    "interp_function_call d fuel (raise_mode state g) fnName argTys argTms
       = Inr (newState, retVal)"
    and "value_position (raise_mode state g) (apply_cast_opt castOpt retVal) = Inr rhsVal"
    and "interp_writable_lvalue d fuel newState lhs = Inr (addr, path)"
    and "get_value_at_path (IS_Store newState ! addr) path = Inr oldVal"
    and "param_mode (IS_Ghost state) g = NotGhost
           \<Longrightarrow> \<not> is_allocated (IS_ExternAlloc state) oldVal"
    and "update_value_at_path (IS_Store newState ! addr) path rhsVal = Inr newVal"
    and "res = Continue (newState \<lparr> IS_Store := (IS_Store newState)[addr := newVal],
                                    IS_Ghost := IS_Ghost state \<rparr>)"
proof -
  from assms obtain newState retVal where
    call: "interp_function_call d fuel (raise_mode state g) fnName argTys argTms
             = Inr (newState, retVal)"
    by (auto split: sum.splits prod.splits)
  from assms call obtain rhsVal where
    vp: "value_position (raise_mode state g) (apply_cast_opt castOpt retVal) = Inr rhsVal"
    by (auto split: sum.splits)
  from assms call vp obtain addr path where
    lv: "interp_writable_lvalue d fuel newState lhs = Inr (addr, path)"
    by (auto split: sum.splits)
  from assms call vp lv obtain newVal where
    ow: "overwrite_error (raise_mode state g)
           (get_value_at_path (IS_Store newState ! addr) path) = None" and
    upd: "update_value_at_path (IS_Store newState ! addr) path rhsVal = Inr newVal" and
    res_eq: "res = Continue (newState \<lparr> IS_Store := (IS_Store newState)[addr := newVal],
                                        IS_Ghost := IS_Ghost state \<rparr>)"
    by (auto simp: Let_def split: sum.splits)
  from ow obtain oldVal where
    rd: "get_value_at_path (IS_Store newState ! addr) path = Inr oldVal" and
    na: "param_mode (IS_Ghost state) g = NotGhost
           \<Longrightarrow> \<not> is_allocated (IS_ExternAlloc state) oldVal"
    by (auto simp: overwrite_error_None_iff)
  show thesis by (rule that[OF call vp lv rd na upd res_eq])
qed


(* ========================================================================== *)
(* An executable var declaration makes an owner *)
(* ========================================================================== *)

(* The cell that bind_var_local binds is the next cell of the store; in
   NotGhost mode it is an owner, and in Ghost mode the owners are unchanged. *)
lemma bind_var_local_cell:
  "fmlookup (IS_Locals (bind_var_local mode x v state)) x = Some (length (IS_Store state))"
  "IS_Store (bind_var_local mode x v state) = IS_Store state @ [v]"
  by (simp_all add: Let_def)

lemma bind_var_local_owned:
  "IS_Owned (bind_var_local NotGhost x v state)
     = finsert (length (IS_Store state)) (IS_Owned state)"
  "IS_Owned (bind_var_local Ghost x v state) = IS_Owned state"
  by (simp_all add: Let_def)

(* A Var declaration with the flag NotGhost, run in a state in NotGhost mode,
   makes the cell it binds an owner. (So in a ghost-free function body that
   runs in NotGhost mode, the owners are the cells of the var declarations.) *)
theorem interp_VarDecl_owner:
  assumes "interp_statement d (Suc fuel) state (CoreStmt_VarDecl NotGhost x Var ty tm) = Inr res"
    and "IS_Ghost state = NotGhost"
  obtains state' where "res = Continue state'"
    and "fmlookup (IS_Locals state') x = Some (length (IS_Store state))"
    and "length (IS_Store state) |\<in>| IS_Owned state'"
proof -
  from assms obtain v where
    "res = Continue (bind_var_local NotGhost x v state)"
    by (auto simp: param_mode_def split: sum.splits simp del: bind_var_local.simps)
  then show thesis
    by (rule that) (simp_all add: bind_var_local_cell bind_var_local_owned
                             del: bind_var_local.simps)
qed

(* The same for a declaration from a call. The call keeps the length of the
   store, so the new cell is again the next cell of the state the statement
   started in. *)
theorem interp_VarDeclCall_owner:
  assumes "interp_statement d (Suc fuel) state
             (CoreStmt_VarDeclCall NotGhost x ty castOpt fnName argTys argTms) = Inr res"
    and "IS_Ghost state = NotGhost"
  obtains state' where "res = Continue state'"
    and "fmlookup (IS_Locals state') x = Some (length (IS_Store state))"
    and "length (IS_Store state) |\<in>| IS_Owned state'"
proof -
  from assms obtain newState retVal v where
    call: "interp_function_call d fuel state fnName argTys argTms = Inr (newState, retVal)" and
    res_eq: "res = Continue (bind_var_local NotGhost x v
                               (newState \<lparr> IS_Ghost := NotGhost \<rparr>))"
    by (auto simp: param_mode_def IS_Ghost_update_same[OF assms(2)]
             split: sum.splits prod.splits simp del: bind_var_local.simps)
  note len = interp_function_call_frame(5)[OF call]
  show thesis
    by (rule that[OF res_eq])
       (simp_all add: bind_var_local_cell bind_var_local_owned len del: bind_var_local.simps)
qed

end
