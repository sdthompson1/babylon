theory CoreTermination
  imports TerminationTerms TerminationStmts TerminationCall
begin

(* The termination theorem of the Core interpreter (core_termination):

     If every function of the state has a decreases-term, every while loop
     that can run has a decreases-term, and the datatypes are acyclic through
     their first constructor (termination_conditions, and stmt_loops_decrease
     for the statement in hand), then every term, statement and call has an
     outcome: at some depth and fuel, the interpreter's result is not
     InsufficientFuel.

   The outcome may be an error: a decreases-value that fails to go down is a
   RuntimeError, and an ill-typed program has a TypeError. There is no
   hypothesis about types, and none about the decreases-entries of the state.

   The proof is three inductions, one inside the other:
    - on the table of decreases-entries, in the order table_lt
      (DecreasesTableOrder.thy): a call evaluates its decreases-term, its
      contract and its body at smaller tables (TerminationCall.thy);
    - at one table, on the term and then on the statement, with one lemma for
      each clause of the interpreter (TerminationTerms.thy,
      TerminationStmts.thy);
    - for a loop, on the value of its decreases-term (stmt_halts_While). *)


(* ========================================================================== *)
(* At one table *)
(* ========================================================================== *)

(* The hypothesis of the induction on the table: at every table below M,
   every term, term list and statement list (whose loops have decreases-terms)
   has an outcome. *)
definition below_halt ::
    "'w InterpState \<Rightarrow> (string, DecreasesEntry) fmap \<Rightarrow> bool" where
  "below_halt s0 M \<longleftrightarrow>
     (\<forall>M' st. (M', M) \<in> table_lt (fmdom (IS_Functions s0)) \<longrightarrow> at_table s0 M' st \<longrightarrow>
        (\<forall>tm. term_halts st tm) \<and> (\<forall>tms. terms_halt st tms)
      \<and> (\<forall>stmts. stmts_loops_decrease stmts \<longrightarrow> stmts_halt st stmts))"

context
  fixes s0 :: "'w InterpState" and M :: "(string, DecreasesEntry) fmap"
  assumes tc: "termination_conditions s0" and below: "below_halt s0 M"
  notes [simp del] = bind_const_local.simps bind_mutable_local.simps bind_ref.simps
                     restore_scope.simps
begin

(* A call whose arguments have outcomes at M. *)
lemma call_halts_at:
  assumes at: "at_table s0 M s"
    and args: "\<And>tm g. tm \<in> set tms \<Longrightarrow>
                 term_halts (raise_mode s g) tm \<and> lvalue_halts True (raise_mode s g) tm
               \<and> lvalue_halts False (raise_mode s g) tm"
  shows "call_halts s fn tys tms"
proof (rule call_halts_table[OF tc at])
  fix M' st tm
  assume "(M', M) \<in> table_lt (fmdom (IS_Functions s0))" and "at_table s0 M' st"
  with below show "term_halts st tm" unfolding below_halt_def by blast
next
  fix M' st tms'
  assume "(M', M) \<in> table_lt (fmdom (IS_Functions s0))" and "at_table s0 M' st"
  with below show "terms_halt st tms'" unfolding below_halt_def by blast
next
  fix M' st stmts
  assume "(M', M) \<in> table_lt (fmdom (IS_Functions s0))" and "at_table s0 M' st"
    and "stmts_loops_decrease stmts"
  with below show "stmts_halt st stmts" unfolding below_halt_def by blast
next
  fix tm g assume "tm \<in> set tms"
  then show "term_halts (raise_mode s g) tm \<and> lvalue_halts True (raise_mode s g) tm
           \<and> lvalue_halts False (raise_mode s g) tm"
    by (rule args)
qed

(* Terms, as terms and as lvalues, by induction on the term. *)
lemma term_halts_at:
  "\<forall>s wr. at_table s0 M s \<longrightarrow> term_halts s tm \<and> lvalue_halts wr s tm"
proof (induction tm)
  case (CoreTm_LitBool b)
  show ?case
    by (auto intro: term_halts_LitBool lvalue_halts_not_shape)
next
  case (CoreTm_LitInt i)
  show ?case
    by (auto intro: term_halts_LitInt lvalue_halts_not_shape)
next
  case (CoreTm_LitArray ty tms)
  have "terms_halt s tms" if "at_table s0 M s" for s
    by (rule terms_halt_all) (use CoreTm_LitArray.IH that in blast)
  then show ?case
    by (auto intro: term_halts_LitArray lvalue_halts_not_shape)
next
  case (CoreTm_Var x)
  show ?case
    by (auto intro: term_halts_Var lvalue_halts_Var)
next
  case (CoreTm_Cast ty tm)
  then show ?case
    by (auto intro: term_halts_Cast lvalue_halts_Cast)
next
  case (CoreTm_Unop op tm)
  then show ?case
    by (auto intro: term_halts_Unop lvalue_halts_not_shape)
next
  case (CoreTm_Binop op a b)
  then show ?case
    by (auto intro: term_halts_Binop lvalue_halts_not_shape)
next
  case (CoreTm_Let x rhs body)
  have "term_halts s (CoreTm_Let x rhs body)" if "at_table s0 M s" for s
    by (rule term_halts_Let) (use CoreTm_Let.IH that in auto)
  then show ?case
    by (auto intro: lvalue_halts_not_shape)
next
  case (CoreTm_Quantifier q x ty body)
  have "term_halts s (CoreTm_Quantifier q x ty body)" if "at_table s0 M s" for s
    by (rule term_halts_Quantifier) (use CoreTm_Quantifier.IH that in auto)
  then show ?case
    by (auto intro: lvalue_halts_not_shape)
next
  case (CoreTm_FunctionCall fn tys tms)
  have "term_halts s (CoreTm_FunctionCall fn tys tms)" if at: "at_table s0 M s" for s
  proof (rule term_halts_FunctionCall, rule call_halts_at[OF at])
    fix tm g assume "tm \<in> set tms"
    with CoreTm_FunctionCall.IH at
    show "term_halts (raise_mode s g) tm \<and> lvalue_halts True (raise_mode s g) tm
        \<and> lvalue_halts False (raise_mode s g) tm"
      by simp
  qed
  then show ?case
    by (auto intro: lvalue_halts_not_shape)
next
  case (CoreTm_VariantCtor c tys tm)
  then show ?case
    by (auto intro: term_halts_VariantCtor lvalue_halts_not_shape)
next
  case (CoreTm_Record flds)
  have "terms_halt s (map snd flds)" if "at_table s0 M s" for s
  proof (rule terms_halt_all)
    fix tm assume "tm \<in> set (map snd flds)"
    then obtain fld where "fld \<in> set flds" and "tm = snd fld" by auto
    with CoreTm_Record.IH[OF this(1) snds.intros] that show "term_halts s tm" by simp
  qed
  then show ?case
    by (auto intro: term_halts_Record lvalue_halts_not_shape)
next
  case (CoreTm_RecordProj tm fld)
  then show ?case
    by (auto intro: term_halts_RecordProj lvalue_halts_RecordProj)
next
  case (CoreTm_VariantProj tm c)
  then show ?case
    by (auto intro: term_halts_VariantProj lvalue_halts_VariantProj)
next
  case (CoreTm_ArrayProj tm idxs)
  have "terms_halt s idxs" if "at_table s0 M s" for s
    by (rule terms_halt_all) (use CoreTm_ArrayProj.IH(2) that in blast)
  with CoreTm_ArrayProj.IH(1) show ?case
    by (auto intro: term_halts_ArrayProj lvalue_halts_ArrayProj)
next
  case (CoreTm_Match scrut arms)
  have "term_halts s (CoreTm_Match scrut arms)" if at: "at_table s0 M s" for s
  proof (rule term_halts_Match)
    show "term_halts s scrut" using CoreTm_Match.IH(1) at by blast
  next
    fix arm assume "arm \<in> set arms"
    from CoreTm_Match.IH(2)[OF this snds.intros] at show "term_halts s (snd arm)" by blast
  qed
  then show ?case
    by (auto intro: lvalue_halts_not_shape)
next
  case (CoreTm_Sizeof tm)
  then show ?case
    by (auto intro: term_halts_Sizeof lvalue_halts_not_shape)
next
  case (CoreTm_Allocated tm)
  then show ?case
    by (auto intro: term_halts_Allocated lvalue_halts_not_shape)
next
  case (CoreTm_Default ty)
  have "term_halts s (CoreTm_Default ty)" if "at_table s0 M s" for s
    by (rule term_halts_Default)
       (rule termination_conditions_acyclic[OF at_table_termination_conditions[OF that tc]])
  then show ?case
    by (auto intro: lvalue_halts_not_shape)
qed

lemma term_at: "at_table s0 M s \<Longrightarrow> term_halts s tm"
  and lvalue_at: "at_table s0 M s \<Longrightarrow> lvalue_halts wr s tm"
  using term_halts_at by blast+

lemma terms_at: "at_table s0 M s \<Longrightarrow> terms_halt s tms"
  by (rule terms_halt_all) (rule term_at)

lemma call_at: "at_table s0 M s \<Longrightarrow> call_halts s fn tys tms"
  by (rule call_halts_at) (simp_all add: term_at lvalue_at)

(* A statement list, from its statements: each runs in the state that the one
   before it leaves, which is a state at M. *)
lemma stmts_halt_at_list:
  assumes "\<And>stmt. stmt \<in> set stmts \<Longrightarrow> stmt_loops_decrease stmt
             \<Longrightarrow> (\<forall>s. at_table s0 M s \<longrightarrow> stmt_halts s stmt)"
    and "stmts_loops_decrease stmts" and "at_table s0 M s"
  shows "stmts_halt s stmts"
  using assms
proof (induction stmts arbitrary: s)
  case Nil
  show ?case by (rule stmts_halt_Nil)
next
  case (Cons stmt stmts)
  show ?case
  proof (rule stmts_halt_Cons)
    show "stmt_halts s stmt" using Cons.prems by simp
  next
    fix d f s' assume run: "interp_statement d f s stmt = Inr (Continue s')"
    from interp_statement_static[OF run] have "static_parts_eq s s'" by simp
    from at_table_static[OF Cons.prems(3) this] have at': "at_table s0 M s'" .
    show "stmts_halt s' stmts"
      by (rule Cons.IH) (use Cons.prems at' in auto)
  qed
qed

(* Statements, by induction on the statement. *)
lemma stmt_halts_at:
  "stmt_loops_decrease stmt \<longrightarrow> (\<forall>s. at_table s0 M s \<longrightarrow> stmt_halts s stmt)"
proof (induction stmt)
  case (CoreStmt_VarDecl g x vr ty tm)
  have "stmt_halts s (CoreStmt_VarDecl g x vr ty tm)" if at: "at_table s0 M s" for s
  proof -
    have a: "at_table s0 M (raise_mode s g)" using at by simp
    show ?thesis
      by (cases vr)
         (auto intro: stmt_halts_VarDecl_Var stmt_halts_VarDecl_Ref term_at[OF a] lvalue_at[OF a])
  qed
  then show ?case by blast
next
  case (CoreStmt_VarDeclCall g x ty castOpt fn tys tms)
  have "stmt_halts s (CoreStmt_VarDeclCall g x ty castOpt fn tys tms)"
    if at: "at_table s0 M s" for s
    by (rule stmt_halts_VarDeclCall, rule call_at) (use at in simp)
  then show ?case by blast
next
  case (CoreStmt_Fix x ty)
  show ?case by (auto intro: stmt_halts_Fix)
next
  case (CoreStmt_Obtain loc x ty cond)
  have "stmt_halts s (CoreStmt_Obtain loc x ty cond)" if at: "at_table s0 M s" for s
    by (rule stmt_halts_Obtain, rule term_at) (use at in simp)
  then show ?case by blast
next
  case (CoreStmt_Use tm)
  show ?case by (auto intro: stmt_halts_Use)
next
  case (CoreStmt_Assign g lhs rhs)
  have "stmt_halts s (CoreStmt_Assign g lhs rhs)" if at: "at_table s0 M s" for s
  proof -
    have a: "at_table s0 M (raise_mode s g)" using at by simp
    show ?thesis by (rule stmt_halts_Assign[OF lvalue_at[OF a] term_at[OF a]])
  qed
  then show ?case by blast
next
  case (CoreStmt_AssignCall g lhs castOpt fn tys tms)
  have "stmt_halts s (CoreStmt_AssignCall g lhs castOpt fn tys tms)" if at: "at_table s0 M s" for s
  proof (rule stmt_halts_AssignCall)
    show "call_halts (raise_mode s g) fn tys tms" by (rule call_at) (use at in simp)
  next
    fix d f s' v
    assume run: "interp_function_call d f (raise_mode s g) fn tys tms = Inr (s', v)"
    have "at_table s0 M (raise_mode s g)" using at by simp
    from at_table_static[OF this interp_function_call_static[OF run]]
    show "lvalue_halts True s' lhs" by (rule lvalue_at)
  qed
  then show ?case by blast
next
  case (CoreStmt_Swap g lhs rhs)
  have "stmt_halts s (CoreStmt_Swap g lhs rhs)" if at: "at_table s0 M s" for s
  proof -
    have a: "at_table s0 M (raise_mode s g)" using at by simp
    show ?thesis by (rule stmt_halts_Swap[OF lvalue_at[OF a] lvalue_at[OF a]])
  qed
  then show ?case by blast
next
  case (CoreStmt_Return tm)
  show ?case
    by (auto intro: stmt_halts_Return term_at)
next
  case (CoreStmt_Assert condOpt pbody)
  have "stmt_halts s (CoreStmt_Assert condOpt pbody)" if at: "at_table s0 M s" for s
  proof (cases condOpt)
    case None
    then show ?thesis by (simp add: stmt_halts_Assert_None)
  next
    case (Some condTm)
    have a: "at_table s0 M (s \<lparr> IS_Ghost := Ghost \<rparr>)" using at by simp
    show ?thesis unfolding Some by (rule stmt_halts_Assert_Some[OF term_at[OF a]])
  qed
  then show ?case by blast
next
  case (CoreStmt_Assume tm)
  show ?case by (auto intro: stmt_halts_Assume)
next
  case (CoreStmt_While g condTm invars decr body)
  show ?case
  proof (intro impI allI)
    fix s assume loops: "stmt_loops_decrease (CoreStmt_While g condTm invars decr body)"
      and at: "at_table s0 M s"
    from loops obtain decrTm where decr: "decr = Some decrTm"
      and body: "stmts_loops_decrease body" by auto
    show "stmt_halts s (CoreStmt_While g condTm invars decr body)"
      unfolding decr
    proof (rule stmt_halts_While[where I = "at_table s0 M"])
      fix t d f t'
      assume t: "at_table s0 M t"
        and run: "interp_statement_list d f (raise_mode t g) body = Inr (Continue t')"
      from interp_statement_list_static[OF run]
      have "static_parts_eq (raise_mode t g) t'" by simp
      from at_table_restore_scope[OF t this] show "at_table s0 M (restore_scope t t')" .
    next
      fix t assume "at_table s0 M t"
      then show "terms_halt (t \<lparr> IS_Ghost := Ghost \<rparr>) invars" by (intro terms_at) simp
    next
      fix t assume "at_table s0 M t"
      then show "term_halts (raise_mode t g) condTm" by (intro term_at) simp
    next
      fix t assume "at_table s0 M t"
      then show "term_halts (t \<lparr> IS_Ghost := Ghost \<rparr>) decrTm" by (intro term_at) simp
    next
      fix t assume t: "at_table s0 M t"
      show "stmts_halt (raise_mode t g) body"
        by (rule stmts_halt_at_list[OF _ body]) (use CoreStmt_While.IH t in auto)
    next
      show "at_table s0 M s" by (rule at)
    qed
  qed
next
  case (CoreStmt_Match g scrut arms)
  show ?case
  proof (intro impI allI)
    fix s assume loops: "stmt_loops_decrease (CoreStmt_Match g scrut arms)"
      and at: "at_table s0 M s"
    show "stmt_halts s (CoreStmt_Match g scrut arms)"
    proof (rule stmt_halts_Match)
      show "term_halts (raise_mode s g) scrut" by (rule term_at) (use at in simp)
    next
      fix arm assume arm: "arm \<in> set arms"
      with loops have body: "stmts_loops_decrease (snd arm)" by auto
      show "stmts_halt (raise_mode s g) (snd arm)"
        by (rule stmts_halt_at_list[OF _ body])
           (use CoreStmt_Match.IH[OF arm snds.intros] at in auto)
    qed
  qed
next
  case (CoreStmt_ShowHide sh name)
  show ?case by (auto intro: stmt_halts_ShowHide)
next
  case (CoreStmt_Block body)
  show ?case
  proof (intro impI allI)
    fix s assume loops: "stmt_loops_decrease (CoreStmt_Block body)"
      and at: "at_table s0 M s"
    from loops have body: "stmts_loops_decrease body" by simp
    show "stmt_halts s (CoreStmt_Block body)"
      by (rule stmt_halts_Block, rule stmts_halt_at_list[OF _ body at])
         (use CoreStmt_Block.IH in auto)
  qed
qed

lemma stmt_at: "at_table s0 M s \<Longrightarrow> stmt_loops_decrease stmt \<Longrightarrow> stmt_halts s stmt"
  using stmt_halts_at by blast

lemma stmts_at: "at_table s0 M s \<Longrightarrow> stmts_loops_decrease stmts \<Longrightarrow> stmts_halt s stmts"
  by (rule stmts_halt_at_list) (use stmt_halts_at in auto)

end


(* ========================================================================== *)
(* At every table *)
(* ========================================================================== *)

lemma below_halt_all:
  fixes s0 :: "'w InterpState"
  assumes tc: "termination_conditions s0"
  shows "below_halt s0 M"
proof (induction M rule: wf_induct_rule[OF wf_table_lt[of "fmdom (IS_Functions s0)"]])
  case (1 M)
  show ?case
    unfolding below_halt_def
  proof (intro allI impI)
    fix M' st
    assume lt: "(M', M) \<in> table_lt (fmdom (IS_Functions s0))" and at: "at_table s0 M' st"
    note b = "1.IH"[OF lt]
    show "(\<forall>tm. term_halts st tm) \<and> (\<forall>tms. terms_halt st tms)
        \<and> (\<forall>stmts. stmts_loops_decrease stmts \<longrightarrow> stmts_halt st stmts)"
      using term_at[OF tc b at] terms_at[OF tc b at] stmts_at[OF tc b at] by blast
  qed
qed


(* ========================================================================== *)
(* The theorem *)
(* ========================================================================== *)

theorem core_termination:
  fixes state :: "'w InterpState"
  assumes "termination_conditions state"
  shows "\<exists>d fuel. interp_term d fuel state tm \<noteq> Inl InsufficientFuel"
    and "\<exists>d fuel. interp_term_list d fuel state tms \<noteq> Inl InsufficientFuel"
    and "\<exists>d fuel. interp_lvalue d fuel wr state tm \<noteq> Inl InsufficientFuel"
    and "stmt_loops_decrease stmt \<Longrightarrow>
           \<exists>d fuel. interp_statement d fuel state stmt \<noteq> Inl InsufficientFuel"
    and "stmts_loops_decrease stmts \<Longrightarrow>
           \<exists>d fuel. interp_statement_list d fuel state stmts \<noteq> Inl InsufficientFuel"
    and "\<exists>d fuel. interp_function_call d fuel state fnName argTys argTms
                    \<noteq> Inl InsufficientFuel"
proof -
  note b = below_halt_all[OF assms, of "IS_Decreases state"]
  note at = at_table_refl[of state]
  show "\<exists>d fuel. interp_term d fuel state tm \<noteq> Inl InsufficientFuel"
    using term_at[OF assms b at] unfolding term_halts_def .
  show "\<exists>d fuel. interp_term_list d fuel state tms \<noteq> Inl InsufficientFuel"
    using terms_at[OF assms b at] unfolding terms_halt_def .
  show "\<exists>d fuel. interp_lvalue d fuel wr state tm \<noteq> Inl InsufficientFuel"
    using lvalue_at[OF assms b at] unfolding lvalue_halts_def .
  show "\<exists>d fuel. interp_statement d fuel state stmt \<noteq> Inl InsufficientFuel"
    if "stmt_loops_decrease stmt"
    using stmt_at[OF assms b at that] unfolding stmt_halts_def .
  show "\<exists>d fuel. interp_statement_list d fuel state stmts \<noteq> Inl InsufficientFuel"
    if "stmts_loops_decrease stmts"
    using stmts_at[OF assms b at that] unfolding stmts_halt_def .
  show "\<exists>d fuel. interp_function_call d fuel state fnName argTys argTms
                   \<noteq> Inl InsufficientFuel"
    using call_at[OF assms b at] unfolding call_halts_def .
qed

(* The same for the two notions of outcome of CoreInterpQuantifier.thy. *)
corollary term_has_outcome:
  "termination_conditions state \<Longrightarrow> \<exists>r. term_outcome state tm r"
  using core_termination(1)[of state tm] unfolding term_outcome_def by blast

corollary statement_has_outcome:
  "termination_conditions state \<Longrightarrow> stmt_loops_decrease stmt
     \<Longrightarrow> \<exists>r. statement_outcome state stmt r"
  using core_termination(4)[of state stmt] unfolding statement_outcome_def by blast

end
