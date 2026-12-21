theory TerminationStmts
  imports TerminationTerms
begin

(* This theory proves, for each clause of interp_statement and interp_statement_list,
   that if evaluations made by the clause halt, then so does the clause itself.

   The loop (stmt_halts_While) is the one clause that calls itself on the same
   statement. Its lemma is for a loop with a decreases-term, and is proved by
   well-founded induction on the value of that term (decreases_lt_wf). 

   Used in the Core termination proof (CoreTermination.thy). *)

context
  notes [simp del] = bind_const_local.simps bind_mutable_local.simps bind_ref.simps
                     restore_scope.simps
begin

(* ========================================================================== *)
(* Statements other than the loop *)
(* ========================================================================== *)

lemma stmt_halts_VarDecl_Var:
  assumes "term_halts (raise_mode s g) init"
  shows "stmt_halts s (CoreStmt_VarDecl g x Var ty init)"
proof -
  from assms obtain d f
    where "interp_term d f (raise_mode s g) init \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_statement d (Suc f) s (CoreStmt_VarDecl g x Var ty init)
               \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule stmt_haltsI)
qed

lemma stmt_halts_VarDecl_Ref:
  assumes "term_halts (raise_mode s g) lv" and "lvalue_halts True (raise_mode s g) lv"
  shows "stmt_halts s (CoreStmt_VarDecl g x Ref ty lv)"
proof -
  from assms(1) obtain d1 f1
    where 1: "interp_term d1 f1 (raise_mode s g) lv \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  from assms(2) obtain d2 f2
    where 2: "interp_lvalue d2 f2 True (raise_mode s g) lv \<noteq> Inl InsufficientFuel"
    by (rule lvalue_haltsE)
  note u1 = term_up[OF 1 join_le(1,3)] and u2 = lvalue_up[OF 2 join_le(2,4)]
  have "interp_statement (qsup d1 d2) (Suc (max f1 f2)) s (CoreStmt_VarDecl g x Ref ty lv)
          \<noteq> Inl InsufficientFuel"
    using 1 2 by (auto simp: u1 u2 split: sum.splits option.splits)
  then show ?thesis by (rule stmt_haltsI)
qed

lemma stmt_halts_VarDeclCall:
  assumes "call_halts (raise_mode s g) fn tys tms"
  shows "stmt_halts s (CoreStmt_VarDeclCall g x ty castOpt fn tys tms)"
proof -
  from assms obtain d f
    where "interp_function_call d f (raise_mode s g) fn tys tms \<noteq> Inl InsufficientFuel"
    by (rule call_haltsE)
  then have "interp_statement d (Suc f) s (CoreStmt_VarDeclCall g x ty castOpt fn tys tms)
               \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule stmt_haltsI)
qed

lemma stmt_halts_Assign:
  assumes "lvalue_halts True (raise_mode s g) lhs" and "term_halts (raise_mode s g) rhs"
  shows "stmt_halts s (CoreStmt_Assign g lhs rhs)"
proof -
  from assms(1) obtain d1 f1
    where 1: "interp_lvalue d1 f1 True (raise_mode s g) lhs \<noteq> Inl InsufficientFuel"
    by (rule lvalue_haltsE)
  from assms(2) obtain d2 f2
    where 2: "interp_term d2 f2 (raise_mode s g) rhs \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  note u1 = lvalue_up[OF 1 join_le(1,3)] and u2 = term_up[OF 2 join_le(2,4)]
  have "interp_statement (qsup d1 d2) (Suc (max f1 f2)) s (CoreStmt_Assign g lhs rhs)
          \<noteq> Inl InsufficientFuel"
    using 1 2 by (auto simp: u1 u2 Let_def split: sum.splits option.splits)
  then show ?thesis by (rule stmt_haltsI)
qed

(* The left-hand side is resolved in the state that the call returns. *)
lemma stmt_halts_AssignCall:
  assumes "call_halts (raise_mode s g) fn tys tms"
    and "\<And>d f s' v. interp_function_call d f (raise_mode s g) fn tys tms = Inr (s', v)
                    \<Longrightarrow> lvalue_halts True s' lhs"
  shows "stmt_halts s (CoreStmt_AssignCall g lhs castOpt fn tys tms)"
proof -
  let ?stmt = "CoreStmt_AssignCall g lhs castOpt fn tys tms"
  from assms(1) obtain d1 f1
    where 1: "interp_function_call d1 f1 (raise_mode s g) fn tys tms \<noteq> Inl InsufficientFuel"
    by (rule call_haltsE)
  show ?thesis
  proof (cases "interp_function_call d1 f1 (raise_mode s g) fn tys tms")
    case (Inl e)
    with 1 have "interp_statement d1 (Suc f1) s ?stmt \<noteq> Inl InsufficientFuel" by simp
    then show ?thesis by (rule stmt_haltsI)
  next
    case (Inr res)
    obtain s' v where res: "res = (s', v)" by (cases res)
    from assms(2)[OF Inr[unfolded res]] obtain d2 f2
      where 2: "interp_lvalue d2 f2 True s' lhs \<noteq> Inl InsufficientFuel"
      by (rule lvalue_haltsE)
    note u1 = call_up[OF 1 join_le(1,3)] and u2 = lvalue_up[OF 2 join_le(2,4)]
    have "interp_statement (qsup d1 d2) (Suc (max f1 f2)) s ?stmt \<noteq> Inl InsufficientFuel"
      using 2 by (auto simp: u1 u2 Inr res Let_def split: sum.splits option.splits)
    then show ?thesis by (rule stmt_haltsI)
  qed
qed

lemma stmt_halts_Swap:
  assumes "lvalue_halts True (raise_mode s g) lhs" and "lvalue_halts True (raise_mode s g) rhs"
  shows "stmt_halts s (CoreStmt_Swap g lhs rhs)"
proof -
  from assms(1) obtain d1 f1
    where 1: "interp_lvalue d1 f1 True (raise_mode s g) lhs \<noteq> Inl InsufficientFuel"
    by (rule lvalue_haltsE)
  from assms(2) obtain d2 f2
    where 2: "interp_lvalue d2 f2 True (raise_mode s g) rhs \<noteq> Inl InsufficientFuel"
    by (rule lvalue_haltsE)
  note u1 = lvalue_up[OF 1 join_le(1,3)] and u2 = lvalue_up[OF 2 join_le(2,4)]
  have "interp_statement (qsup d1 d2) (Suc (max f1 f2)) s (CoreStmt_Swap g lhs rhs)
          \<noteq> Inl InsufficientFuel"
    using 1 2 by (auto simp: u1 u2 split: sum.splits simp del: perform_swap.simps)
  then show ?thesis by (rule stmt_haltsI)
qed

lemma stmt_halts_Return:
  assumes "term_halts s tm"
  shows "stmt_halts s (CoreStmt_Return tm)"
proof -
  from assms obtain d f where "interp_term d f s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_statement d (Suc f) s (CoreStmt_Return tm) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule stmt_haltsI)
qed

(* Whichever arm is chosen, it has an outcome. *)
lemma stmt_halts_Match:
  assumes "term_halts (raise_mode s g) scrut"
    and "\<And>arm. arm \<in> set arms \<Longrightarrow> stmts_halt (raise_mode s g) (snd arm)"
  shows "stmt_halts s (CoreStmt_Match g scrut arms)"
proof -
  let ?stmt = "CoreStmt_Match g scrut arms"
  from assms(1) obtain d1 f1
    where 1: "interp_term d1 f1 (raise_mode s g) scrut \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  show ?thesis
  proof (cases "interp_term d1 f1 (raise_mode s g) scrut")
    case (Inl e)
    with 1 have "interp_statement d1 (Suc f1) s ?stmt \<noteq> Inl InsufficientFuel" by simp
    then show ?thesis by (rule stmt_haltsI)
  next
    case (Inr v)
    note sv = Inr
    show ?thesis
    proof (cases "find_matching_arm v arms")
      case (Inl e)
      with find_matching_arm_not_fuel[of v arms] sv
      have "interp_statement d1 (Suc f1) s ?stmt \<noteq> Inl InsufficientFuel" by simp
      then show ?thesis by (rule stmt_haltsI)
    next
      case (Inr armStmts)
      from find_matching_arm_in_arms[OF Inr] assms(2)
      have "stmts_halt (raise_mode s g) armStmts" by auto
      then obtain d2 f2
        where 2: "interp_statement_list d2 f2 (raise_mode s g) armStmts \<noteq> Inl InsufficientFuel"
        by (rule stmts_haltE)
      note u1 = term_up[OF 1 join_le(1,3)] and u2 = stmts_up[OF 2 join_le(2,4)]
      have "interp_statement (qsup d1 d2) (Suc (max f1 f2)) s ?stmt \<noteq> Inl InsufficientFuel"
        using 2 by (auto simp: u1 u2 sv Inr split: sum.splits ExecResult.splits)
      then show ?thesis by (rule stmt_haltsI)
    qed
  qed
qed

lemma stmt_halts_Assert_Some:
  assumes "term_halts (s \<lparr> IS_Ghost := Ghost \<rparr>) cond"
  shows "stmt_halts s (CoreStmt_Assert (Some cond) proof)"
proof -
  from assms obtain d f
    where "interp_term d f (s \<lparr> IS_Ghost := Ghost \<rparr>) cond \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_statement d (Suc f) s (CoreStmt_Assert (Some cond) proof)
               \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits CoreValue.splits bool.splits)
  then show ?thesis by (rule stmt_haltsI)
qed

lemma stmt_halts_Assert_None: "stmt_halts s (CoreStmt_Assert None proof)"
  by (rule stmt_haltsI[where d = QZero and fuel = "Suc 0"]) simp

lemma stmt_halts_Assume: "stmt_halts s (CoreStmt_Assume tm)"
  by (rule stmt_haltsI[where d = QZero and fuel = "Suc 0"]) simp

lemma stmt_halts_ShowHide: "stmt_halts s (CoreStmt_ShowHide sh name)"
  by (rule stmt_haltsI[where d = QZero and fuel = "Suc 0"]) simp

lemma stmt_halts_Fix: "stmt_halts s (CoreStmt_Fix x ty)"
  by (rule stmt_haltsI[where d = QZero and fuel = "Suc 0"]) simp

lemma stmt_halts_Use: "stmt_halts s (CoreStmt_Use tm)"
  by (rule stmt_haltsI[where d = QZero and fuel = "Suc 0"]) simp

(* The condition has an outcome at every value of the variable. *)
lemma stmt_halts_Obtain:
  assumes "\<And>v. term_halts ((bind_mutable_local x v s) \<lparr> IS_Ghost := Ghost \<rparr>) cond"
  shows "stmt_halts s (CoreStmt_Obtain loc x ty cond)"
proof -
  have "\<forall>v. \<exists>r. term_outcome ((bind_mutable_local x v s) \<lparr> IS_Ghost := Ghost \<rparr>) cond r"
    using assms by (simp add: term_halts_outcome)
  then obtain r
    where r: "\<And>v. term_outcome ((bind_mutable_local x v s) \<lparr> IS_Ghost := Ghost \<rparr>) cond (r v)"
    by metis
  have "statement_outcome s (CoreStmt_Obtain loc x ty cond)
          (obtain_result s loc x (values_of_type s (apply_subst (IS_TyArgs s) ty)) r)"
    by (rule obtain_outcomeI) (rule r)
  then show ?thesis unfolding stmt_halts_outcome by blast
qed

lemma stmt_halts_Block:
  assumes "stmts_halt s body"
  shows "stmt_halts s (CoreStmt_Block body)"
proof -
  from assms obtain d f where "interp_statement_list d f s body \<noteq> Inl InsufficientFuel"
    by (rule stmts_haltE)
  then have "interp_statement d (Suc f) s (CoreStmt_Block body) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits ExecResult.splits)
  then show ?thesis by (rule stmt_haltsI)
qed


(* ========================================================================== *)
(* Statement lists *)
(* ========================================================================== *)

lemma stmts_halt_Nil: "stmts_halt s []"
  by (rule stmts_haltI[where d = QZero and fuel = "Suc 0"]) simp

(* The rest of the list runs in the state that the first statement leaves. *)
lemma stmts_halt_Cons:
  assumes "stmt_halts s stmt"
    and "\<And>d f s'. interp_statement d f s stmt = Inr (Continue s') \<Longrightarrow> stmts_halt s' stmts"
  shows "stmts_halt s (stmt # stmts)"
proof -
  from assms(1) obtain d1 f1 where 1: "interp_statement d1 f1 s stmt \<noteq> Inl InsufficientFuel"
    by (rule stmt_haltsE)
  show ?thesis
  proof (cases "interp_statement d1 f1 s stmt")
    case (Inl e)
    with 1 have "interp_statement_list d1 (Suc f1) s (stmt # stmts) \<noteq> Inl InsufficientFuel"
      by simp
    then show ?thesis by (rule stmts_haltI)
  next
    case (Inr res)
    show ?thesis
    proof (cases res)
      case (Return s' v)
      with Inr have "interp_statement_list d1 (Suc f1) s (stmt # stmts) \<noteq> Inl InsufficientFuel"
        by simp
      then show ?thesis by (rule stmts_haltI)
    next
      case (Continue s')
      from assms(2)[OF Inr[unfolded Continue]] obtain d2 f2
        where 2: "interp_statement_list d2 f2 s' stmts \<noteq> Inl InsufficientFuel"
        by (rule stmts_haltE)
      note u1 = stmt_up[OF 1 join_le(1,3)] and u2 = stmts_up[OF 2 join_le(2,4)]
      have "interp_statement_list (qsup d1 d2) (Suc (max f1 f2)) s (stmt # stmts)
              \<noteq> Inl InsufficientFuel"
        using 2 by (simp add: u1 u2 Inr Continue)
      then show ?thesis by (rule stmts_haltI)
    qed
  qed
qed


(* ========================================================================== *)
(* The loop *)
(* ========================================================================== *)

(* At depth d and fuel f, an iteration of the loop in the state t gets as far
   as the end of its body: the invariants hold, the condition is true, the
   decreases-term has the checked value u, and the body leaves the state t'
   without returning. *)
definition while_continues ::
    "QDepth \<Rightarrow> nat \<Rightarrow> 'w InterpState \<Rightarrow> GhostOrNot \<Rightarrow> CoreTerm \<Rightarrow> CoreTerm list \<Rightarrow> CoreTerm
     \<Rightarrow> CoreStatement list \<Rightarrow> CoreValue \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "while_continues d f t g condTm invars decrTm body u t' \<longleftrightarrow>
     (\<exists>vals. interp_term_list d f (t \<lparr> IS_Ghost := Ghost \<rparr>) invars = Inr vals
             \<and> conditions_error vals = None)
   \<and> value_position (raise_mode t g) (interp_term d f (raise_mode t g) condTm)
       = Inr (CV_Bool True)
   \<and> interp_term d f (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm = Inr u
   \<and> decreases_value_error u = None
   \<and> interp_statement_list d f (raise_mode t g) body = Inr (Continue t')"

lemma while_continues_up:
  assumes "while_continues d f t g condTm invars decrTm body u t'"
    and "d \<le> d'" and "f \<le> f'"
  shows "while_continues d' f' t g condTm invars decrTm body u t'"
proof -
  from assms(1) obtain vals where
    a: "interp_term_list d f (t \<lparr> IS_Ghost := Ghost \<rparr>) invars = Inr vals"
      "conditions_error vals = None"
    and b: "value_position (raise_mode t g) (interp_term d f (raise_mode t g) condTm)
              = Inr (CV_Bool True)"
    and c: "interp_term d f (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm = Inr u"
      "decreases_value_error u = None"
    and e: "interp_statement_list d f (raise_mode t g) body = Inr (Continue t')"
    unfolding while_continues_def by blast
  have b': "interp_term d f (raise_mode t g) condTm \<noteq> Inl InsufficientFuel"
    using b by auto
  have "interp_term_list d' f' (t \<lparr> IS_Ghost := Ghost \<rparr>) invars = Inr vals"
    using terms_up[OF _ assms(2,3), of "t \<lparr> IS_Ghost := Ghost \<rparr>" invars] a(1) by simp
  moreover have "interp_term d' f' (raise_mode t g) condTm = interp_term d f (raise_mode t g) condTm"
    by (rule term_up[OF b' assms(2,3)])
  moreover have "interp_term d' f' (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm = Inr u"
    using term_up[OF _ assms(2,3), of "t \<lparr> IS_Ghost := Ghost \<rparr>" decrTm] c(1) by simp
  moreover have "interp_statement_list d' f' (raise_mode t g) body = Inr (Continue t')"
    using stmts_up[OF _ assms(2,3), of "raise_mode t g" body] e by simp
  ultimately show ?thesis using a(2) b c(2) unfolding while_continues_def by simp
qed

(* When the iteration gets that far and the scope of the body is left without
   a leak: the rest of the clause. *)
lemma while_continues_step:
  assumes "while_continues d f t g condTm invars decrTm body u t'"
    and "\<not> scope_leaks t t'"
  shows "interp_statement d (Suc f) t (CoreStmt_While g condTm invars (Some decrTm) body)
       = (case interp_term d f ((restore_scope t t') \<lparr> IS_Ghost := Ghost \<rparr>) decrTm of
            Inl err \<Rightarrow> Inl err
          | Inr u' \<Rightarrow>
              (case decreases_value_error u' of
                 Some err \<Rightarrow> Inl err
               | None \<Rightarrow>
                   if decreases_lt u' u
                   then interp_statement d f (restore_scope t t')
                          (CoreStmt_While g condTm invars (Some decrTm) body)
                   else Inl RuntimeError))"
  using assms unfolding while_continues_def
  by (auto simp: leave_scope_def split: sum.splits option.splits)

(* When the exit from the scope of the body finds a leak, that is the outcome. *)
lemma while_continues_leak:
  assumes "while_continues d f t g condTm invars decrTm body u t'"
    and "scope_leaks t t'"
  shows "interp_statement d (Suc f) t (CoreStmt_While g condTm invars (Some decrTm) body)
       = Inl RuntimeError"
  using assms unfolding while_continues_def
  by (auto simp: leave_scope_def split: sum.splits option.splits)

(* When it does not, and the four evaluations have outcomes, the loop has one. *)
lemma while_not_continues:
  assumes "interp_term_list d f (t \<lparr> IS_Ghost := Ghost \<rparr>) invars \<noteq> Inl InsufficientFuel"
    and "interp_term d f (raise_mode t g) condTm \<noteq> Inl InsufficientFuel"
    and "interp_term d f (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm \<noteq> Inl InsufficientFuel"
    and "interp_statement_list d f (raise_mode t g) body \<noteq> Inl InsufficientFuel"
    and "\<And>u t'. \<not> while_continues d f t g condTm invars decrTm body u t'"
  shows "interp_statement d (Suc f) t (CoreStmt_While g condTm invars (Some decrTm) body)
           \<noteq> Inl InsufficientFuel"
proof (cases "interp_term_list d f (t \<lparr> IS_Ghost := Ghost \<rparr>) invars")
  case (Inl e)
  with assms(1) show ?thesis by simp
next
  case (Inr vals)
  note iv = Inr
  show ?thesis
  proof (cases "conditions_error vals")
    case (Some e)
    with iv conditions_error_not_fuel[of vals] show ?thesis by auto
  next
    case None
    note ce = None
    show ?thesis
    proof (cases "value_position (raise_mode t g) (interp_term d f (raise_mode t g) condTm)
                    = Inr (CV_Bool True)")
      case False
      with iv ce assms(2) show ?thesis
        by (auto split: sum.splits CoreValue.splits bool.splits)
    next
      case True
      note cv = True
      show ?thesis
      proof (cases "interp_term d f (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm")
        case (Inl e)
        with iv ce cv assms(3) show ?thesis by simp
      next
        case (Inr u)
        note dv = Inr
        show ?thesis
        proof (cases "decreases_value_error u")
          case (Some e)
          with iv ce cv dv decreases_value_error_not_fuel(1)[of u] show ?thesis by auto
        next
          case None
          have "\<And>t'. interp_statement_list d f (raise_mode t g) body \<noteq> Inr (Continue t')"
            using assms(5) iv ce cv dv None unfolding while_continues_def by blast
          with iv ce cv dv None assms(4) show ?thesis
            by (auto split: sum.splits ExecResult.splits)
        qed
      qed
    qed
  qed
qed

context
  fixes I :: "'w InterpState \<Rightarrow> bool"
    and g :: GhostOrNot and condTm :: CoreTerm and invars :: "CoreTerm list"
    and decrTm :: CoreTerm and body :: "CoreStatement list"
  assumes step: "\<And>t d f t'. I t
                   \<Longrightarrow> interp_statement_list d f (raise_mode t g) body = Inr (Continue t')
                   \<Longrightarrow> I (restore_scope t t')"
    and invs: "\<And>t. I t \<Longrightarrow> terms_halt (t \<lparr> IS_Ghost := Ghost \<rparr>) invars"
    and cond: "\<And>t. I t \<Longrightarrow> term_halts (raise_mode t g) condTm"
    and decr: "\<And>t. I t \<Longrightarrow> term_halts (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm"
    and bdy: "\<And>t. I t \<Longrightarrow> stmts_halt (raise_mode t g) body"
begin

private abbreviation (input) "loop \<equiv> CoreStmt_While g condTm invars (Some decrTm) body"

(* The decreases-term has the value u in the state t. *)
private definition dec_val :: "'w InterpState \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "dec_val t u \<longleftrightarrow> (\<exists>d f. interp_term d f (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm = Inr u)"

(* One iteration: either the loop has an outcome, or the next iteration
   starts in a state where the decreases-term has a smaller, checked value,
   and the loop has an outcome if it has one from there. *)
private lemma while_iteration:
  assumes "I t"
  shows "stmt_halts t loop
       \<or> (\<exists>u u' t''. I t'' \<and> dec_val t u \<and> dec_val t'' u'
              \<and> decreases_lt u' u \<and> decreases_value_error u' = None
              \<and> (stmt_halts t'' loop \<longrightarrow> stmt_halts t loop))"
proof -
  from invs[OF assms] obtain d1 f1
    where 1: "interp_term_list d1 f1 (t \<lparr> IS_Ghost := Ghost \<rparr>) invars \<noteq> Inl InsufficientFuel"
    by (rule terms_haltE)
  from cond[OF assms] obtain d2 f2
    where 2: "interp_term d2 f2 (raise_mode t g) condTm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  from decr[OF assms] obtain d3 f3
    where 3: "interp_term d3 f3 (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  from bdy[OF assms] obtain d4 f4
    where 4: "interp_statement_list d4 f4 (raise_mode t g) body \<noteq> Inl InsufficientFuel"
    by (rule stmts_haltE)
  define D where "D = qsup (qsup d1 d2) (qsup d3 d4)"
  define F where "F = max (max f1 f2) (max f3 f4)"
  have le: "d1 \<le> D" "d2 \<le> D" "d3 \<le> D" "d4 \<le> D" "f1 \<le> F" "f2 \<le> F" "f3 \<le> F" "f4 \<le> F"
    unfolding D_def F_def
    by (auto intro: order_trans[OF qsup_ge1 qsup_ge1] order_trans[OF qsup_ge2 qsup_ge1]
                    order_trans[OF qsup_ge1 qsup_ge2] order_trans[OF qsup_ge2 qsup_ge2])
  have n1: "interp_term_list D F (t \<lparr> IS_Ghost := Ghost \<rparr>) invars \<noteq> Inl InsufficientFuel"
    using terms_up[OF 1 le(1,5)] 1 by simp
  have n2: "interp_term D F (raise_mode t g) condTm \<noteq> Inl InsufficientFuel"
    using term_up[OF 2 le(2,6)] 2 by simp
  have n3: "interp_term D F (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm \<noteq> Inl InsufficientFuel"
    using term_up[OF 3 le(3,7)] 3 by simp
  have n4: "interp_statement_list D F (raise_mode t g) body \<noteq> Inl InsufficientFuel"
    using stmts_up[OF 4 le(4,8)] 4 by simp
  show ?thesis
  proof (cases "\<exists>u t'. while_continues D F t g condTm invars decrTm body u t'")
    case False
    then have "interp_statement D (Suc F) t loop \<noteq> Inl InsufficientFuel"
      by (intro while_not_continues[OF n1 n2 n3 n4]) blast
    then have "stmt_halts t loop" by (rule stmt_haltsI)
    then show ?thesis ..
  next
    case True
    then obtain u t' where wc: "while_continues D F t g condTm invars decrTm body u t'"
      by blast
    show ?thesis
    proof (cases "scope_leaks t t'")
      case leak: True
      have "interp_statement D (Suc F) t loop = Inl RuntimeError"
        by (rule while_continues_leak[OF wc leak])
      then have "interp_statement D (Suc F) t loop \<noteq> Inl InsufficientFuel" by simp
      then have "stmt_halts t loop" by (rule stmt_haltsI)
      then show ?thesis ..
    next
    case no_leak: False
    let ?t = "restore_scope t t'"
    from wc have "interp_statement_list D F (raise_mode t g) body = Inr (Continue t')"
      unfolding while_continues_def by blast
    from step[OF assms this] have It: "I ?t" .
    have du: "dec_val t u" using wc unfolding while_continues_def dec_val_def by blast
    from decr[OF It] obtain d5 f5
      where 5: "interp_term d5 f5 (?t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm \<noteq> Inl InsufficientFuel"
      by (rule term_haltsE)
    \<comment> \<open>The loop at a depth and fuel above those of this iteration and of the
        decreases-term after it.\<close>
    have run: "interp_statement (qsup (qsup D d5) d') (Suc (max (max F f5) f')) t loop
             = (case interp_term d5 f5 (?t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm of
                  Inl err \<Rightarrow> Inl err
                | Inr u' \<Rightarrow>
                    (case decreases_value_error u' of
                       Some err \<Rightarrow> Inl err
                     | None \<Rightarrow>
                         if decreases_lt u' u
                         then interp_statement (qsup (qsup D d5) d') (max (max F f5) f') ?t loop
                         else Inl RuntimeError))" for d' f'
    proof -
      have leD: "D \<le> qsup (qsup D d5) d'" "d5 \<le> qsup (qsup D d5) d'"
        by (auto intro: order_trans[OF qsup_ge1 qsup_ge1] order_trans[OF qsup_ge2 qsup_ge1])
      have leF: "F \<le> max (max F f5) f'" "f5 \<le> max (max F f5) f'" by simp_all
      have e5: "interp_term (qsup (qsup D d5) d') (max (max F f5) f') (?t \<lparr> IS_Ghost := Ghost \<rparr>)
                  decrTm
                = interp_term d5 f5 (?t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm"
        by (rule term_up[OF 5 leD(2) leF(2)])
      show ?thesis
        unfolding while_continues_step[OF while_continues_up[OF wc leD(1) leF(1)] no_leak] e5 ..
    qed
    show ?thesis
    proof (cases "interp_term d5 f5 (?t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm")
      case (Inl e)
      with 5 run[of QZero 0] have "interp_statement (qsup (qsup D d5) QZero)
          (Suc (max (max F f5) 0)) t loop \<noteq> Inl InsufficientFuel"
        by simp
      then have "stmt_halts t loop" by (rule stmt_haltsI)
      then show ?thesis ..
    next
      case (Inr u')
      note r5 = Inr
      show ?thesis
      proof (cases "decreases_value_error u' = None \<and> decreases_lt u' u")
        case False
        with r5 run[of QZero 0] decreases_value_error_not_fuel(1)[of u']
        have "interp_statement (qsup (qsup D d5) QZero)
            (Suc (max (max F f5) 0)) t loop \<noteq> Inl InsufficientFuel"
          by (auto split: option.splits)
        then have "stmt_halts t loop" by (rule stmt_haltsI)
        then show ?thesis ..
      next
        case True
        have du': "dec_val ?t u'" using r5 unfolding dec_val_def by blast
        have "stmt_halts t loop" if "stmt_halts ?t loop"
        proof -
          from that obtain d6 f6
            where 6: "interp_statement d6 f6 ?t loop \<noteq> Inl InsufficientFuel"
            by (rule stmt_haltsE)
          have "interp_statement (qsup (qsup D d5) d6) (max (max F f5) f6) ?t loop
                  = interp_statement d6 f6 ?t loop"
            by (rule stmt_up[OF 6 qsup_ge2]) simp
          with run[of d6 f6] r5 True 6
          have "interp_statement (qsup (qsup D d5) d6) (Suc (max (max F f5) f6)) t loop
                  \<noteq> Inl InsufficientFuel"
            by simp
          then show ?thesis by (rule stmt_haltsI)
        qed
        with It du du' True show ?thesis by blast
      qed
    qed
    qed
  qed
qed

(* The induction on the value of the decreases-term. *)
private lemma while_from_value:
  "I t \<Longrightarrow> dec_val t u \<Longrightarrow> stmt_halts t loop"
proof (induction u arbitrary: t rule: wf_induct_rule[OF decreases_lt_wf])
  case (1 u)
  from while_iteration[OF "1.prems"(1)] show ?case
  proof (elim disjE exE conjE)
    assume "stmt_halts t loop"
    then show ?thesis .
  next
    fix u0 u' t''
    assume It: "I t''" and d0: "dec_val t u0" and d': "dec_val t'' u'"
      and lt: "decreases_lt u' u0" and chk: "decreases_value_error u' = None"
      and imp: "stmt_halts t'' loop \<longrightarrow> stmt_halts t loop"
    have "u0 = u"
    proof -
      from d0 obtain da fa
        where a: "interp_term da fa (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm = Inr u0"
        unfolding dec_val_def by blast
      from "1.prems"(2) obtain db fb
        where b: "interp_term db fb (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm = Inr u"
        unfolding dec_val_def by blast
      from interp_term_unique[OF a _ b] show ?thesis by simp
    qed
    with lt chk have "(u', u) \<in> {(v, u). decreases_lt v u \<and> decreases_value_error v = None}"
      by simp
    from "1.IH"[OF this It d'] imp show ?thesis by blast
  qed
qed

(* A loop with a decreases-term has an outcome in every state of I, if the
   invariants, the condition, the decreases-term and the body have outcomes in
   the states of I, and the state after an iteration is in I again. *)
lemma stmt_halts_While:
  assumes "I s"
  shows "stmt_halts s (CoreStmt_While g condTm invars (Some decrTm) body)"
  using while_iteration[OF assms] while_from_value by blast

end

end

end
