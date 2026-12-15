theory TerminationCall
  imports TerminationBasics
begin

(* Termination lemma for calls (call_halts_table). Given a table M of
   decreases-entries, a call halts if:
    - its function has a decreases-term (termination_conditions);
    - its arguments have outcomes, as terms and as lvalues, at M; and
    - every term, term list and statement list has an outcome at every table
      below M (table_lt): the decreases-term, the contract and the body are
      evaluated at such tables (DecreasesTableOrder.thy).

   The clause is first restated with its evaluators as parameters
   (call_rest), so that "it does not run out of fuel if the evaluations that
   it makes do not" is a statement about arbitrary evaluators.

   Used in the termination proof (CoreTermination.thy). *)

context
  notes [simp del] = bind_const_local.simps bind_ref.simps restore_scope.simps
                     update_decreases_entry.simps
begin

(* ========================================================================== *)
(* The clause, with the evaluators as parameters *)
(* ========================================================================== *)

(* The type arguments of the callee, and the cleared state of the call. *)
definition call_tyargs ::
    "'w InterpState \<Rightarrow> 'w InterpFun \<Rightarrow> CoreType list \<Rightarrow> (string, CoreType) fmap" where
  "call_tyargs state f argTys =
     fmap_of_list (zip (IF_TyArgs f) (map (apply_subst (IS_TyArgs state)) argTys))"

definition call_cleared ::
    "'w InterpState \<Rightarrow> 'w InterpFun \<Rightarrow> CoreType list \<Rightarrow> 'w InterpState" where
  "call_cleared state f argTys =
     state \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
             IS_TyArgs := call_tyargs state f argTys \<rparr>"

(* What a call does once its function is found and its arguments are
   evaluated (refResults, valResults, and lvs for the aliasing check). *)
definition call_rest ::
    "('w InterpState \<Rightarrow> CoreTerm \<Rightarrow> InterpError + CoreValue)
     \<Rightarrow> ('w InterpState \<Rightarrow> CoreTerm list \<Rightarrow> InterpError + CoreValue list)
     \<Rightarrow> ('w InterpState \<Rightarrow> CoreStatement list \<Rightarrow> InterpError + 'w ExecResult)
     \<Rightarrow> 'w InterpState \<Rightarrow> string \<Rightarrow> 'w InterpFun \<Rightarrow> CoreType list
     \<Rightarrow> (InterpError + nat \<times> LValuePath list) list \<Rightarrow> (InterpError + CoreValue) list
     \<Rightarrow> (InterpError + nat \<times> LValuePath list) list
     \<Rightarrow> InterpError + ('w InterpState \<times> CoreValue)" where
  "call_rest evT evL run state fnName f argTys refResults valResults lvs =
    (case fold process_one_arg (zip (IF_Args f) (zip refResults valResults))
            (Inr (call_cleared state f argTys)) of
       Inl err \<Rightarrow> Inl err
     | Inr preCallState \<Rightarrow>
         (case call_args_alias (IF_Args f) lvs of
            Some err \<Rightarrow> Inl err
          | None \<Rightarrow>
              (case call_decreases evT fnName (IF_Decreases f) preCallState of
                 Inl err \<Rightarrow> Inl err
               | Inr m \<Rightarrow>
                   checked_call evL fnName m f refResults valResults
                     (call_tyargs state f argTys) (call_cleared state f argTys)
                     (call_body run state f (map (apply_subst (IS_TyArgs state)) argTys)
                        refResults valResults
                        (update_decreases_entry fnName m preCallState)))))"

lemma interp_function_call_rest:
  "interp_function_call d (Suc fuel) state fnName argTys argTms =
    (case fmlookup (IS_Functions state) fnName of
       None \<Rightarrow> Inl TypeError
     | Some f \<Rightarrow>
         if (IS_Ghost state = NotGhost \<and> IF_Ghost f = Ghost)
            \<or> length argTms \<noteq> length (IF_Args f) \<or> length argTys \<noteq> length (IF_TyArgs f)
         then Inl TypeError
         else call_rest (interp_term d fuel) (interp_term_list d fuel)
                (interp_statement_list d fuel) state fnName f argTys
                (map_args (interp_lvalue d fuel True) state (IF_Args f) argTms)
                (map_args (interp_term d fuel) state (IF_Args f) argTms)
                (map_args (interp_lvalue d fuel False) state (IF_Args f) argTms))"
proof (cases "fmlookup (IS_Functions state) fnName")
  case None
  then show ?thesis by simp
next
  case (Some f)
  show ?thesis
  proof (cases "(IS_Ghost state = NotGhost \<and> IF_Ghost f = Ghost)
                \<or> length argTms \<noteq> length (IF_Args f) \<or> length argTys \<noteq> length (IF_TyArgs f)")
    case True
    with Some show ?thesis by auto
  next
    case False
    hence len_args: "length argTms = length (IF_Args f)"
      and len_tys: "length argTys = length (IF_TyArgs f)"
      and ngh: "(IS_Ghost state = NotGhost \<and> IF_Ghost f = Ghost) = False" by auto
    show ?thesis
      unfolding call_rest_def call_cleared_def call_tyargs_def
      by (simp add: Some len_args len_tys ngh Let_def)
  qed
qed


(* ========================================================================== *)
(* The parts of the clause do not run out of fuel if their evaluations do not *)
(* ========================================================================== *)

lemma call_decreases_not_fuel:
  assumes "\<And>tm. decr = Some tm \<Longrightarrow> fmlookup (IS_Decreases st) fn \<noteq> Some DE_Bottom
             \<Longrightarrow> ev (st \<lparr> IS_Ghost := Ghost,
                           IS_Decreases := fmupd fn DE_Bottom (IS_Decreases st) \<rparr>) tm
                   \<noteq> Inl InsufficientFuel"
  shows "call_decreases ev fn decr st \<noteq> Inl InsufficientFuel"
proof (cases decr)
  case None
  then show ?thesis by simp
next
  case (Some tm)
  show ?thesis
  proof (cases "fmlookup (IS_Decreases st) fn = Some DE_Bottom")
    case True
    with Some show ?thesis by (simp add: call_decreases_def)
  next
    case False
    from assms[OF Some False] Some False decreases_value_error_not_fuel(1)
      decreases_error_not_fuel
    show ?thesis
      by (auto simp: call_decreases_def split: sum.splits option.splits)
  qed
qed

lemma check_conditions_not_fuel:
  assumes "\<And>x. x \<in> set args \<Longrightarrow> fst (snd x) \<noteq> Inl InsufficientFuel
                                  \<and> snd (snd x) \<noteq> Inl InsufficientFuel"
    and "\<And>st'. tms \<noteq> [] \<Longrightarrow> fold process_one_arg args (Inr st) = Inr st'
                \<Longrightarrow> ev st' tms \<noteq> Inl InsufficientFuel"
  shows "check_conditions ev tms args st \<noteq> Some InsufficientFuel"
proof (cases "tms = []")
  case True
  then show ?thesis by simp
next
  case False
  have "fold process_one_arg args (Inr st) \<noteq> Inl InsufficientFuel"
    by (rule fold_process_one_arg_not_fuel) (use assms(1) in auto)
  with False assms(2) conditions_error_not_fuel show ?thesis
    by (auto simp: check_conditions_def split: sum.splits)
qed

lemma contract_pre_args_results:
  assumes "x \<in> set (contract_pre_args args refs vals)"
  shows "fst (snd x) \<in> set refs" and "snd (snd x) \<in> set vals"
proof -
  obtain a r v where x: "x = (a, r, v)" by (cases x) auto
  from assms have "(r, v) \<in> set (zip refs vals)"
    unfolding contract_pre_args_def x by (rule set_zip_rightD)
  then show "fst (snd x) \<in> set refs" and "snd (snd x) \<in> set vals"
    unfolding x by (auto dest: set_zip_leftD set_zip_rightD)
qed

lemma contract_post_args_results:
  assumes "x \<in> set (contract_post_args args refs vals retVal)"
  shows "fst (snd x) \<in> set refs \<union> {Inl TypeError}"
    and "snd (snd x) \<in> set vals \<union> {Inr retVal}"
proof -
  obtain a r v where x: "x = (a, r, v)" by (cases x) auto
  from assms have "(r, v) \<in> set (zip (refs @ replicate (Suc (length args)) (Inl TypeError))
                                     (vals @ vals @ [Inr retVal]))"
    unfolding contract_post_args_def x by (rule set_zip_rightD)
  then have "r \<in> set (refs @ replicate (Suc (length args)) (Inl TypeError))"
    and "v \<in> set (vals @ vals @ [Inr retVal])"
    by (auto dest: set_zip_leftD set_zip_rightD)
  then show "fst (snd x) \<in> set refs \<union> {Inl TypeError}"
    and "snd (snd x) \<in> set vals \<union> {Inr retVal}"
    unfolding x by auto
qed

lemma call_body_not_fuel:
  assumes "\<And>body. IF_Body f = Inl body \<Longrightarrow> run pre body \<noteq> Inl InsufficientFuel"
  shows "call_body run state f tyArgs refs vals pre \<noteq> Inl InsufficientFuel"
proof (cases "IF_Body f")
  case (Inl body)
  with assms[OF Inl] show ?thesis
    by (auto simp: call_body_def split: sum.splits ExecResult.splits)
next
  case (Inr ext)
  then show ?thesis
    by (auto simp: call_body_def Let_def split: option.splits sum.splits prod.splits)
qed

lemma checked_call_not_fuel:
  assumes "check_conditions ev (IF_Requires f)
             (contract_pre_args (IF_Args f) refs vals)
             (update_decreases_entry fn m (cleared \<lparr> IS_Ghost := Ghost \<rparr>))
           \<noteq> Some InsufficientFuel"
    and "bodyResult \<noteq> Inl InsufficientFuel"
    and "\<And>newState retVal. bodyResult = Inr (newState, retVal)
           \<Longrightarrow> check_conditions ev (IF_Ensures f)
                 (contract_post_args (IF_Args f) refs vals retVal)
                 (update_decreases_entry fn m
                    (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                IS_ConstLocals := {||}, IS_TyArgs := tyArgs,
                                IS_Ghost := Ghost \<rparr>))
               \<noteq> Some InsufficientFuel"
  shows "checked_call ev fn m f refs vals tyArgs cleared bodyResult \<noteq> Inl InsufficientFuel"
  using assms by (auto simp: checked_call_def split: option.splits sum.splits)

(* The whole of call_rest. The hypotheses are about the evaluations that it
   makes, each in the state that the earlier ones lead to. *)
lemma call_rest_not_fuel:
  fixes state :: "'w InterpState"
  assumes refs: "\<And>r. r \<in> set refs \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
    and vals: "\<And>r. r \<in> set vals \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
    and lvs: "\<And>r. r \<in> set lvs \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
    and dec: "\<And>pre. fold process_one_arg (zip (IF_Args f) (zip refs vals))
                       (Inr (call_cleared state f argTys)) = Inr pre
                \<Longrightarrow> call_decreases evT fn (IF_Decreases f) pre \<noteq> Inl InsufficientFuel"
    and req: "\<And>pre m st. fold process_one_arg (zip (IF_Args f) (zip refs vals))
                            (Inr (call_cleared state f argTys)) = Inr pre
                \<Longrightarrow> call_decreases evT fn (IF_Decreases f) pre = Inr m
                \<Longrightarrow> fold process_one_arg (contract_pre_args (IF_Args f) refs vals)
                      (Inr (update_decreases_entry fn m
                              ((call_cleared state f argTys) \<lparr> IS_Ghost := Ghost \<rparr>))) = Inr st
                \<Longrightarrow> evL st (IF_Requires f) \<noteq> Inl InsufficientFuel"
    and bod: "\<And>pre m body. fold process_one_arg (zip (IF_Args f) (zip refs vals))
                              (Inr (call_cleared state f argTys)) = Inr pre
                \<Longrightarrow> call_decreases evT fn (IF_Decreases f) pre = Inr m
                \<Longrightarrow> IF_Body f = Inl body
                \<Longrightarrow> run (update_decreases_entry fn m pre) body \<noteq> Inl InsufficientFuel"
    and ens: "\<And>pre m newState retVal st.
                fold process_one_arg (zip (IF_Args f) (zip refs vals))
                  (Inr (call_cleared state f argTys)) = Inr pre
                \<Longrightarrow> call_decreases evT fn (IF_Decreases f) pre = Inr m
                \<Longrightarrow> call_body run state f (map (apply_subst (IS_TyArgs state)) argTys) refs vals
                      (update_decreases_entry fn m pre) = Inr (newState, retVal)
                \<Longrightarrow> fold process_one_arg (contract_post_args (IF_Args f) refs vals retVal)
                      (Inr (update_decreases_entry fn m
                              (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                          IS_ConstLocals := {||},
                                          IS_TyArgs := call_tyargs state f argTys,
                                          IS_Ghost := Ghost \<rparr>))) = Inr st
                \<Longrightarrow> evL st (IF_Ensures f) \<noteq> Inl InsufficientFuel"
  shows "call_rest evT evL run state fn f argTys refs vals lvs \<noteq> Inl InsufficientFuel"
proof (cases "fold process_one_arg (zip (IF_Args f) (zip refs vals))
                (Inr (call_cleared state f argTys))")
  case (Inl err)
  have "fold process_one_arg (zip (IF_Args f) (zip refs vals))
          (Inr (call_cleared state f argTys)) \<noteq> Inl InsufficientFuel"
  proof (rule fold_process_one_arg_not_fuel)
    fix x assume "x \<in> set (zip (IF_Args f) (zip refs vals))"
    then have sx: "snd x \<in> set (zip refs vals)"
      using set_zip_rightD[of "fst x" "snd x"] by simp
    have "fst (snd x) \<in> set refs" and "snd (snd x) \<in> set vals"
      using set_zip_leftD[of "fst (snd x)" "snd (snd x)" refs vals]
            set_zip_rightD[of "fst (snd x)" "snd (snd x)" refs vals] sx by simp_all
    with refs vals
    show "fst (snd x) \<noteq> Inl InsufficientFuel \<and> snd (snd x) \<noteq> Inl InsufficientFuel"
      by blast
  qed simp
  with Inl show ?thesis by (simp add: call_rest_def)
next
  case (Inr pre)
  note fold = Inr
  show ?thesis
  proof (cases "call_args_alias (IF_Args f) lvs")
    case (Some err)
    have "call_args_alias (IF_Args f) lvs \<noteq> Some InsufficientFuel"
      using lvs by (auto simp: call_args_alias_def list_ex_iff)
    with Some fold show ?thesis by (simp add: call_rest_def)
  next
    case None
    note noal = None
    show ?thesis
    proof (cases "call_decreases evT fn (IF_Decreases f) pre")
      case (Inl err)
      with dec[OF fold] fold noal show ?thesis by (simp add: call_rest_def)
    next
      case (Inr m)
      note cd = Inr
      let ?body = "call_body run state f (map (apply_subst (IS_TyArgs state)) argTys) refs vals
                     (update_decreases_entry fn m pre)"
      have "checked_call evL fn m f refs vals (call_tyargs state f argTys)
              (call_cleared state f argTys) ?body \<noteq> Inl InsufficientFuel"
      proof (rule checked_call_not_fuel)
        show "check_conditions evL (IF_Requires f) (contract_pre_args (IF_Args f) refs vals)
                (update_decreases_entry fn m ((call_cleared state f argTys) \<lparr> IS_Ghost := Ghost \<rparr>))
              \<noteq> Some InsufficientFuel"
        proof (rule check_conditions_not_fuel)
          fix x assume x: "x \<in> set (contract_pre_args (IF_Args f) refs vals)"
          from contract_pre_args_results[OF x] refs vals
          show "fst (snd x) \<noteq> Inl InsufficientFuel \<and> snd (snd x) \<noteq> Inl InsufficientFuel"
            by blast
        next
          fix st'
          assume "fold process_one_arg (contract_pre_args (IF_Args f) refs vals)
                    (Inr (update_decreases_entry fn m
                            ((call_cleared state f argTys) \<lparr> IS_Ghost := Ghost \<rparr>))) = Inr st'"
          from req[OF fold cd this]
          show "evL st' (IF_Requires f) \<noteq> Inl InsufficientFuel" .
        qed
      next
        show "?body \<noteq> Inl InsufficientFuel"
          by (rule call_body_not_fuel) (rule bod[OF fold cd])
      next
        fix newState retVal assume b: "?body = Inr (newState, retVal)"
        show "check_conditions evL (IF_Ensures f)
                (contract_post_args (IF_Args f) refs vals retVal)
                (update_decreases_entry fn m
                   (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                               IS_ConstLocals := {||}, IS_TyArgs := call_tyargs state f argTys,
                               IS_Ghost := Ghost \<rparr>))
              \<noteq> Some InsufficientFuel"
        proof (rule check_conditions_not_fuel)
          fix x assume x: "x \<in> set (contract_post_args (IF_Args f) refs vals retVal)"
          from contract_post_args_results[OF x] refs vals
          show "fst (snd x) \<noteq> Inl InsufficientFuel \<and> snd (snd x) \<noteq> Inl InsufficientFuel"
            by auto
        next
          fix st'
          assume "fold process_one_arg (contract_post_args (IF_Args f) refs vals retVal)
                    (Inr (update_decreases_entry fn m
                            (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                        IS_ConstLocals := {||},
                                        IS_TyArgs := call_tyargs state f argTys,
                                        IS_Ghost := Ghost \<rparr>))) = Inr st'"
          from ens[OF fold cd b this]
          show "evL st' (IF_Ensures f) \<noteq> Inl InsufficientFuel" .
        qed
      qed
      with fold noal cd show ?thesis by (simp add: call_rest_def)
    qed
  qed
qed


(* ========================================================================== *)
(* The arguments *)
(* ========================================================================== *)

(* At depth d and fuel f, no evaluation of an argument (as a term, as a
   writable lvalue, as an lvalue) is out of fuel. *)
definition args_ready ::
    "QDepth \<Rightarrow> nat \<Rightarrow> 'w InterpState \<Rightarrow> (string \<times> VarOrRef \<times> GhostOrNot) list
     \<Rightarrow> CoreTerm list \<Rightarrow> bool" where
  "args_ready d f s args tms \<longleftrightarrow>
     (\<forall>arg tm. (arg, tm) \<in> set (zip args tms) \<longrightarrow>
        interp_term d f (arg_state s arg) tm \<noteq> Inl InsufficientFuel
      \<and> interp_lvalue d f True (arg_state s arg) tm \<noteq> Inl InsufficientFuel
      \<and> interp_lvalue d f False (arg_state s arg) tm \<noteq> Inl InsufficientFuel)"

lemma args_readyD:
  assumes "args_ready d f s args tms" and "(arg, tm) \<in> set (zip args tms)"
  shows "interp_term d f (arg_state s arg) tm \<noteq> Inl InsufficientFuel"
    and "interp_lvalue d f wr (arg_state s arg) tm \<noteq> Inl InsufficientFuel"
proof -
  from assms have a: "interp_term d f (arg_state s arg) tm \<noteq> Inl InsufficientFuel
      \<and> interp_lvalue d f True (arg_state s arg) tm \<noteq> Inl InsufficientFuel
      \<and> interp_lvalue d f False (arg_state s arg) tm \<noteq> Inl InsufficientFuel"
    unfolding args_ready_def by blast
  from a show "interp_term d f (arg_state s arg) tm \<noteq> Inl InsufficientFuel" by blast
  from a show "interp_lvalue d f wr (arg_state s arg) tm \<noteq> Inl InsufficientFuel"
    by (cases wr) simp_all
qed

(* From there on, the results of the arguments do not change. *)
lemma args_ready_up:
  assumes "args_ready d f s args tms" and "d \<le> d'" and "f \<le> f'"
  shows "map_args (interp_term d' f') s args tms = map_args (interp_term d f) s args tms"
    and "map_args (interp_lvalue d' f' wr) s args tms = map_args (interp_lvalue d f wr) s args tms"
    and "args_ready d' f' s args tms"
proof -
  have t: "interp_term d' f' (arg_state s arg) tm = interp_term d f (arg_state s arg) tm"
    if "(arg, tm) \<in> set (zip args tms)" for arg tm
    by (rule term_up[OF args_readyD(1)[OF assms(1) that] assms(2,3)])
  have l: "interp_lvalue d' f' wr' (arg_state s arg) tm = interp_lvalue d f wr' (arg_state s arg) tm"
    if "(arg, tm) \<in> set (zip args tms)" for arg tm wr'
    by (rule lvalue_up[OF args_readyD(2)[OF assms(1) that] assms(2,3)])
  show "map_args (interp_term d' f') s args tms = map_args (interp_term d f) s args tms"
    by (rule map_args_cong[OF refl refl refl]) (rule t)
  show "map_args (interp_lvalue d' f' wr) s args tms = map_args (interp_lvalue d f wr) s args tms"
    by (rule map_args_cong[OF refl refl refl]) (rule l)
  show "args_ready d' f' s args tms"
    unfolding args_ready_def
  proof (intro allI impI)
    fix arg tm assume a: "(arg, tm) \<in> set (zip args tms)"
    show "interp_term d' f' (arg_state s arg) tm \<noteq> Inl InsufficientFuel
        \<and> interp_lvalue d' f' True (arg_state s arg) tm \<noteq> Inl InsufficientFuel
        \<and> interp_lvalue d' f' False (arg_state s arg) tm \<noteq> Inl InsufficientFuel"
      unfolding t[OF a] l[OF a]
      using args_readyD(1)[OF assms(1) a] args_readyD(2)[OF assms(1) a] by blast
  qed
qed

lemma args_ready_results:
  assumes "args_ready d f s args tms"
  shows "\<And>r. r \<in> set (map_args (interp_term d f) s args tms) \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
    and "\<And>r. r \<in> set (map_args (interp_lvalue d f wr) s args tms) \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
proof -
  fix r assume "r \<in> set (map_args (interp_term d f) s args tms)"
  then obtain arg tm where "(arg, tm) \<in> set (zip args tms)"
    and "r = interp_term d f (arg_state s arg) tm"
    unfolding map_args_def by auto
  with args_readyD(1)[OF assms] show "r \<noteq> Inl InsufficientFuel" by simp
next
  fix r assume "r \<in> set (map_args (interp_lvalue d f wr) s args tms)"
  then obtain arg tm where "(arg, tm) \<in> set (zip args tms)"
    and "r = interp_lvalue d f wr (arg_state s arg) tm"
    unfolding map_args_def by auto
  with args_readyD(2)[OF assms] show "r \<noteq> Inl InsufficientFuel" by simp
qed

(* The arguments are all evaluated, whatever the results of the earlier ones,
   so there has to be one depth and fuel for all of them. *)
lemma args_ready_ex:
  assumes "\<And>tm g. tm \<in> set tms \<Longrightarrow>
             term_halts (raise_mode s g) tm \<and> lvalue_halts True (raise_mode s g) tm
           \<and> lvalue_halts False (raise_mode s g) tm"
  shows "\<exists>d f. args_ready d f s args tms"
  using assms
proof (induction tms arbitrary: args)
  case Nil
  show ?case by (simp add: args_ready_def)
next
  case (Cons tm tms)
  show ?case
  proof (cases args)
    case Nil
    then show ?thesis by (simp add: args_ready_def)
  next
    case (Cons arg args')
    let ?s = "arg_state s arg"
    from Cons.prems[of tm "snd (snd arg)"] obtain d1 f1 d2 f2 d3 f3
      where 1: "interp_term d1 f1 ?s tm \<noteq> Inl InsufficientFuel"
        and 2: "interp_lvalue d2 f2 True ?s tm \<noteq> Inl InsufficientFuel"
        and 3: "interp_lvalue d3 f3 False ?s tm \<noteq> Inl InsufficientFuel"
      unfolding term_halts_def lvalue_halts_def by auto
    from Cons.IH[of args'] Cons.prems obtain d4 f4 where 4: "args_ready d4 f4 s args' tms"
      by auto
    define D where "D = qsup (qsup d1 d2) (qsup d3 d4)"
    define F where "F = max (max f1 f2) (max f3 f4)"
    have le: "d1 \<le> D" "d2 \<le> D" "d3 \<le> D" "d4 \<le> D" "f1 \<le> F" "f2 \<le> F" "f3 \<le> F" "f4 \<le> F"
      unfolding D_def F_def
      by (auto intro: order_trans[OF qsup_ge1 qsup_ge1] order_trans[OF qsup_ge2 qsup_ge1]
                      order_trans[OF qsup_ge1 qsup_ge2] order_trans[OF qsup_ge2 qsup_ge2])
    have r4: "args_ready D F s args' tms" by (rule args_ready_up(3)[OF 4 le(4,8)])
    have r1: "interp_term D F ?s tm \<noteq> Inl InsufficientFuel"
      using term_up[OF 1 le(1,5)] 1 by simp
    have r2: "interp_lvalue D F True ?s tm \<noteq> Inl InsufficientFuel"
      using lvalue_up[OF 2 le(2,6)] 2 by simp
    have r3: "interp_lvalue D F False ?s tm \<noteq> Inl InsufficientFuel"
      using lvalue_up[OF 3 le(3,7)] 3 by simp
    have "args_ready D F s (arg # args') (tm # tms)"
      unfolding args_ready_def
    proof (intro allI impI)
      fix a t assume "(a, t) \<in> set (zip (arg # args') (tm # tms))"
      then consider "a = arg" "t = tm" | "(a, t) \<in> set (zip args' tms)" by auto
      then show "interp_term D F (arg_state s a) t \<noteq> Inl InsufficientFuel
               \<and> interp_lvalue D F True (arg_state s a) t \<noteq> Inl InsufficientFuel
               \<and> interp_lvalue D F False (arg_state s a) t \<noteq> Inl InsufficientFuel"
      proof cases
        case 1
        with r1 r2 r3 show ?thesis by simp
      next
        case 2
        from args_readyD(1)[OF r4 2] args_readyD(2)[OF r4 2] show ?thesis by blast
      qed
    qed
    then show ?thesis unfolding Cons by blast
  qed
qed

(* ========================================================================== *)
(* The call *)
(* ========================================================================== *)

lemma at_table_update_decreases_entry:
  "at_table s0 M st
     \<Longrightarrow> at_table s0 (fmupd fn (DE_Value v) M) (update_decreases_entry fn (Some v) st)"
  by (simp add: at_table_def update_decreases_entry.simps)

(* The state that a call hands back is at the table of the caller. *)
lemma call_body_at_table:
  fixes s0 :: "'w InterpState"
  assumes at: "at_table s0 M s" and pre: "at_table s0 M' pre"
    and res: "call_body (interp_statement_list d f) s fi tyl refs vals pre = Inr (s', v)"
  shows "at_table s0 M s'"
proof (cases "IF_Body fi")
  case (Inl body)
  from res Inl obtain post where run: "interp_statement_list d f pre body = Inr (Return post v)"
    and s': "s' = restore_scope s post"
    by (auto simp: call_body_def split: sum.splits ExecResult.splits)
  from interp_statement_list_static[OF run] have "static_parts_eq pre post" by simp
  with at pre show ?thesis
    unfolding s' by (simp add: at_table_def static_parts_eq_def restore_scope.simps)
next
  case (Inr ext)
  from call_body_extern_InrD[OF Inr res] obtain w upd where
    "apply_ref_updates (s \<lparr> IS_World := w \<rparr>)
       (rights (map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                    (zip (IF_Args fi) refs))) upd = Inr s'"
    by blast
  from apply_ref_updates_preserves_globals_funs[OF this] at show ?thesis
    by (simp add: at_table_def)
qed

(* The call, at the table M: the induction hypotheses are for the tables below
   M, and the arguments have outcomes at M. *)
lemma call_halts_table:
  fixes s0 :: "'w InterpState"
  assumes tc: "termination_conditions s0"
    and at: "at_table s0 M s"
    and IH_tm: "\<And>M' st tm. (M', M) \<in> table_lt (fmdom (IS_Functions s0))
                  \<Longrightarrow> at_table s0 M' st \<Longrightarrow> term_halts st tm"
    and IH_tms: "\<And>M' st tms. (M', M) \<in> table_lt (fmdom (IS_Functions s0))
                  \<Longrightarrow> at_table s0 M' st \<Longrightarrow> terms_halt st tms"
    and IH_stmts: "\<And>M' st stmts. (M', M) \<in> table_lt (fmdom (IS_Functions s0))
                  \<Longrightarrow> at_table s0 M' st \<Longrightarrow> stmts_loops_decrease stmts
                  \<Longrightarrow> stmts_halt st stmts"
    and args: "\<And>tm g. tm \<in> set tms \<Longrightarrow>
                 term_halts (raise_mode s g) tm \<and> lvalue_halts True (raise_mode s g) tm
               \<and> lvalue_halts False (raise_mode s g) tm"
  shows "call_halts s fn tys tms"
proof (cases "fmlookup (IS_Functions s) fn")
  case None
  have "interp_function_call QZero (Suc 0) s fn tys tms \<noteq> Inl InsufficientFuel"
    unfolding interp_function_call_rest None by simp
  then show ?thesis by (rule call_haltsI)
next
  case (Some f)
  note look = Some
  let ?names = "fmdom (IS_Functions s0)"
  have look0: "fmlookup (IS_Functions s0) fn = Some f"
    using look at by (simp add: at_table_def)
  have fn_in: "fn |\<in>| ?names" using look0 by (rule fmdomI)
  from termination_conditions_decreases[OF tc look0]
  obtain dtm where dtm: "IF_Decreases f = Some dtm" .
  show ?thesis
  proof (cases "(IS_Ghost s = NotGhost \<and> IF_Ghost f = Ghost)
                \<or> length tms \<noteq> length (IF_Args f) \<or> length tys \<noteq> length (IF_TyArgs f)")
    case True
    have "interp_function_call QZero (Suc 0) s fn tys tms \<noteq> Inl InsufficientFuel"
      unfolding interp_function_call_rest look option.case if_P[OF True] by simp
    then show ?thesis by (rule call_haltsI)
  next
    case False
    note guard = False
    let ?args = "IF_Args f"
    let ?cl = "call_cleared s f tys"
    let ?tyl = "map (apply_subst (IS_TyArgs s)) tys"
    have at_cl: "at_table s0 M ?cl" using at by (simp add: at_table_def call_cleared_def)

    \<comment> \<open>The arguments.\<close>
    from args_ready_ex[OF args] obtain D0 F0 where r0: "args_ready D0 F0 s ?args tms" by blast
    define refs where "refs = map_args (interp_lvalue D0 F0 True) s ?args tms"
    define vals where "vals = map_args (interp_term D0 F0) s ?args tms"
    define lvs where "lvs = map_args (interp_lvalue D0 F0 False) s ?args tms"
    have up0: "map_args (interp_lvalue D F True) s ?args tms = refs"
              "map_args (interp_term D F) s ?args tms = vals"
              "map_args (interp_lvalue D F False) s ?args tms = lvs"
      if "D0 \<le> D" "F0 \<le> F" for D F
      unfolding refs_def vals_def lvs_def using args_ready_up(1,2)[OF r0 that] by simp_all
    have nf: "\<And>r. r \<in> set refs \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
             "\<And>r. r \<in> set vals \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
             "\<And>r. r \<in> set lvs \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
      unfolding refs_def vals_def lvs_def using args_ready_results[OF r0] by blast+

    define P0 where "P0 = fold process_one_arg (zip ?args (zip refs vals)) (Inr ?cl)"
    have at_pre: "at_table s0 M pre" if "P0 = Inr pre" for pre
      using at_table_fold_process_one_arg[OF that[unfolded P0_def]] at_cl by simp

    \<comment> \<open>Stage 1: the decreases-term, at the table with the entry of fn at DE_Bottom.\<close>
    have "\<exists>d1 f1. \<forall>pre. P0 = Inr pre \<longrightarrow> fmlookup (IS_Decreases pre) fn \<noteq> Some DE_Bottom \<longrightarrow>
            interp_term d1 f1 (pre \<lparr> IS_Ghost := Ghost,
                                      IS_Decreases := fmupd fn DE_Bottom (IS_Decreases pre) \<rparr>) dtm
              \<noteq> Inl InsufficientFuel"
    proof (cases "\<exists>pre. P0 = Inr pre \<and> fmlookup (IS_Decreases pre) fn \<noteq> Some DE_Bottom")
      case False
      then show ?thesis by blast
    next
      case True
      then obtain pre where pre: "P0 = Inr pre"
        and nb: "fmlookup (IS_Decreases pre) fn \<noteq> Some DE_Bottom" by blast
      let ?st = "pre \<lparr> IS_Ghost := Ghost,
                        IS_Decreases := fmupd fn DE_Bottom (IS_Decreases pre) \<rparr>"
      have Mp: "IS_Decreases pre = M" using at_pre[OF pre] by (simp add: at_table_def)
      have "at_table s0 (fmupd fn DE_Bottom M) ?st"
        using at_pre[OF pre] by (simp add: at_table_def)
      moreover have "(fmupd fn DE_Bottom M, M) \<in> table_lt ?names"
        by (rule table_lt_Bottom[OF fn_in]) (use nb Mp in simp)
      ultimately have "term_halts ?st dtm" using IH_tm by blast
      then obtain d1 f1 where "interp_term d1 f1 ?st dtm \<noteq> Inl InsufficientFuel"
        by (rule term_haltsE)
      with pre show ?thesis by (intro exI[of _ d1] exI[of _ f1]) auto
    qed
    then obtain d1 f1 where s1: "\<And>pre. P0 = Inr pre
        \<Longrightarrow> fmlookup (IS_Decreases pre) fn \<noteq> Some DE_Bottom
        \<Longrightarrow> interp_term d1 f1 (pre \<lparr> IS_Ghost := Ghost,
                                      IS_Decreases := fmupd fn DE_Bottom (IS_Decreases pre) \<rparr>) dtm
              \<noteq> Inl InsufficientFuel"
      by blast
    \<comment> \<open>The result of the decreases check, which is the same from (d1, f1) on.\<close>
    define CD where "CD = (\<lambda>pre :: 'w InterpState. call_decreases (interp_term d1 f1) fn (IF_Decreases f) pre)"
    have cd_ne: "call_decreases (interp_term D F) fn (IF_Decreases f) pre \<noteq> Inl InsufficientFuel"
      if "P0 = Inr pre" "d1 \<le> D" "f1 \<le> F" for pre D F
    proof (rule call_decreases_not_fuel)
      fix tm assume "IF_Decreases f = Some tm"
        and nb: "fmlookup (IS_Decreases pre) fn \<noteq> Some DE_Bottom"
      then have tm: "tm = dtm" using dtm by simp
      from term_up[OF s1[OF that(1) nb] that(2,3)] s1[OF that(1) nb]
      show "interp_term D F (pre \<lparr> IS_Ghost := Ghost,
                                    IS_Decreases := fmupd fn DE_Bottom (IS_Decreases pre) \<rparr>) tm
              \<noteq> Inl InsufficientFuel"
        unfolding tm by simp
    qed
    have cd_eq: "call_decreases (interp_term D F) fn (IF_Decreases f) pre = CD pre"
      if "P0 = Inr pre" "d1 \<le> D" "f1 \<le> F" for pre D F
      unfolding CD_def
      by (rule call_decreases_agree[OF cd_ne[OF that(1) order_refl order_refl]])
         (rule term_up[OF _ that(2,3)])
    \<comment> \<open>After a successful check, the entry of fn is at a value, and the table is below M.\<close>
    have below: "\<exists>v. m = Some v \<and> (fmupd fn (DE_Value v) M, M) \<in> table_lt ?names"
      if "P0 = Inr pre" "CD pre = Inr m" for pre m
    proof -
      have Mp: "IS_Decreases pre = M" using at_pre[OF that(1)] by (simp add: at_table_def)
      from table_lt_call[OF fn_in that(2)[unfolded CD_def dtm]] show ?thesis
        unfolding Mp by blast
    qed

    \<comment> \<open>Stage 2: the preconditions.\<close>
    have "\<exists>d2 f2. \<forall>pre m st. P0 = Inr pre \<longrightarrow> CD pre = Inr m \<longrightarrow>
            fold process_one_arg (contract_pre_args ?args refs vals)
              (Inr (update_decreases_entry fn m (?cl \<lparr> IS_Ghost := Ghost \<rparr>))) = Inr st \<longrightarrow>
            interp_term_list d2 f2 st (IF_Requires f) \<noteq> Inl InsufficientFuel"
    proof (cases "\<exists>pre m st. P0 = Inr pre \<and> CD pre = Inr m
                    \<and> fold process_one_arg (contract_pre_args ?args refs vals)
                        (Inr (update_decreases_entry fn m (?cl \<lparr> IS_Ghost := Ghost \<rparr>))) = Inr st")
      case False
      then show ?thesis by blast
    next
      case True
      then obtain pre m st where pre: "P0 = Inr pre" and cd: "CD pre = Inr m"
        and fo: "fold process_one_arg (contract_pre_args ?args refs vals)
                   (Inr (update_decreases_entry fn m (?cl \<lparr> IS_Ghost := Ghost \<rparr>))) = Inr st"
        by blast
      from below[OF pre cd] obtain v where m: "m = Some v"
        and lt: "(fmupd fn (DE_Value v) M, M) \<in> table_lt ?names" by blast
      have "at_table s0 (fmupd fn (DE_Value v) M)
              (update_decreases_entry fn m (?cl \<lparr> IS_Ghost := Ghost \<rparr>))"
        unfolding m by (rule at_table_update_decreases_entry) (use at_cl in simp)
      with at_table_fold_process_one_arg[OF fo]
      have "at_table s0 (fmupd fn (DE_Value v) M) st" by simp
      with IH_tms lt have "terms_halt st (IF_Requires f)" by blast
      then obtain d2 f2 where "interp_term_list d2 f2 st (IF_Requires f) \<noteq> Inl InsufficientFuel"
        by (rule terms_haltE)
      with pre cd fo show ?thesis by (intro exI[of _ d2] exI[of _ f2]) auto
    qed
    then obtain d2 f2 where s2: "\<And>pre m st. P0 = Inr pre \<Longrightarrow> CD pre = Inr m
        \<Longrightarrow> fold process_one_arg (contract_pre_args ?args refs vals)
              (Inr (update_decreases_entry fn m (?cl \<lparr> IS_Ghost := Ghost \<rparr>))) = Inr st
        \<Longrightarrow> interp_term_list d2 f2 st (IF_Requires f) \<noteq> Inl InsufficientFuel"
      by blast

    \<comment> \<open>Stage 3: the body.\<close>
    have "\<exists>d3 f3. \<forall>pre m body. P0 = Inr pre \<longrightarrow> CD pre = Inr m \<longrightarrow> IF_Body f = Inl body \<longrightarrow>
            interp_statement_list d3 f3 (update_decreases_entry fn m pre) body
              \<noteq> Inl InsufficientFuel"
    proof (cases "\<exists>pre m body. P0 = Inr pre \<and> CD pre = Inr m \<and> IF_Body f = Inl body")
      case False
      then show ?thesis by blast
    next
      case True
      then obtain pre m body where pre: "P0 = Inr pre" and cd: "CD pre = Inr m"
        and body: "IF_Body f = Inl body" by blast
      from below[OF pre cd] obtain v where m: "m = Some v"
        and lt: "(fmupd fn (DE_Value v) M, M) \<in> table_lt ?names" by blast
      have "at_table s0 (fmupd fn (DE_Value v) M) (update_decreases_entry fn m pre)"
        unfolding m by (rule at_table_update_decreases_entry[OF at_pre[OF pre]])
      with IH_stmts lt termination_conditions_body[OF tc look0 body]
      have "stmts_halt (update_decreases_entry fn m pre) body" by blast
      then obtain d3 f3
        where "interp_statement_list d3 f3 (update_decreases_entry fn m pre) body
                 \<noteq> Inl InsufficientFuel"
        by (rule stmts_haltE)
      with pre cd body show ?thesis by (intro exI[of _ d3] exI[of _ f3]) auto
    qed
    then obtain d3 f3 where s3: "\<And>pre m body. P0 = Inr pre \<Longrightarrow> CD pre = Inr m
        \<Longrightarrow> IF_Body f = Inl body
        \<Longrightarrow> interp_statement_list d3 f3 (update_decreases_entry fn m pre) body
              \<noteq> Inl InsufficientFuel"
      by blast
    \<comment> \<open>The result of the body, which is the same from (d3, f3) on.\<close>
    define CB where "CB = (\<lambda>(pre :: 'w InterpState) m. call_body (interp_statement_list d3 f3) s f ?tyl refs vals
                                      (update_decreases_entry fn m pre))"
    have cb_eq: "call_body (interp_statement_list D F) s f ?tyl refs vals
                   (update_decreases_entry fn m pre) = CB pre m"
      if "P0 = Inr pre" "CD pre = Inr m" "d3 \<le> D" "f3 \<le> F" for pre m D F
      unfolding CB_def
      by (rule call_body_cong[OF refl refl refl refl refl refl])
         (rule stmts_up[OF s3[OF that(1,2)] that(3,4)])

    \<comment> \<open>Stage 4: the postconditions.\<close>
    have "\<exists>d4 f4. \<forall>pre m newState retVal st.
            P0 = Inr pre \<longrightarrow> CD pre = Inr m \<longrightarrow> CB pre m = Inr (newState, retVal) \<longrightarrow>
            fold process_one_arg (contract_post_args ?args refs vals retVal)
              (Inr (update_decreases_entry fn m
                      (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||}, IS_TyArgs := call_tyargs s f tys,
                                  IS_Ghost := Ghost \<rparr>))) = Inr st \<longrightarrow>
            interp_term_list d4 f4 st (IF_Ensures f) \<noteq> Inl InsufficientFuel"
    proof (cases "\<exists>pre m newState retVal st.
            P0 = Inr pre \<and> CD pre = Inr m \<and> CB pre m = Inr (newState, retVal) \<and>
            fold process_one_arg (contract_post_args ?args refs vals retVal)
              (Inr (update_decreases_entry fn m
                      (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||}, IS_TyArgs := call_tyargs s f tys,
                                  IS_Ghost := Ghost \<rparr>))) = Inr st")
      case False
      then show ?thesis by blast
    next
      case True
      then obtain pre m newState retVal st where pre: "P0 = Inr pre" and cd: "CD pre = Inr m"
        and cb: "CB pre m = Inr (newState, retVal)"
        and fo: "fold process_one_arg (contract_post_args ?args refs vals retVal)
              (Inr (update_decreases_entry fn m
                      (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||}, IS_TyArgs := call_tyargs s f tys,
                                  IS_Ghost := Ghost \<rparr>))) = Inr st"
        by blast
      from below[OF pre cd] obtain v where m: "m = Some v"
        and lt: "(fmupd fn (DE_Value v) M, M) \<in> table_lt ?names" by blast
      have atp: "at_table s0 (fmupd fn (DE_Value v) M) (update_decreases_entry fn m pre)"
        unfolding m by (rule at_table_update_decreases_entry[OF at_pre[OF pre]])
      from call_body_at_table[OF at atp cb[unfolded CB_def]]
      have "at_table s0 M newState" .
      then have "at_table s0 M (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||}, IS_TyArgs := call_tyargs s f tys,
                                  IS_Ghost := Ghost \<rparr>)"
        by (simp add: at_table_def)
      then have "at_table s0 (fmupd fn (DE_Value v) M)
                   (update_decreases_entry fn m
                      (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||}, IS_TyArgs := call_tyargs s f tys,
                                  IS_Ghost := Ghost \<rparr>))"
        unfolding m by (rule at_table_update_decreases_entry)
      with at_table_fold_process_one_arg[OF fo]
      have "at_table s0 (fmupd fn (DE_Value v) M) st" by simp
      with IH_tms lt have "terms_halt st (IF_Ensures f)" by blast
      then obtain d4 f4 where "interp_term_list d4 f4 st (IF_Ensures f) \<noteq> Inl InsufficientFuel"
        by (rule terms_haltE)
      with pre cd cb fo show ?thesis by (intro exI[of _ d4] exI[of _ f4]) auto
    qed
    then obtain d4 f4 where s4: "\<And>pre m newState retVal st.
            P0 = Inr pre \<Longrightarrow> CD pre = Inr m \<Longrightarrow> CB pre m = Inr (newState, retVal)
        \<Longrightarrow> fold process_one_arg (contract_post_args ?args refs vals retVal)
              (Inr (update_decreases_entry fn m
                      (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||}, IS_TyArgs := call_tyargs s f tys,
                                  IS_Ghost := Ghost \<rparr>))) = Inr st
        \<Longrightarrow> interp_term_list d4 f4 st (IF_Ensures f) \<noteq> Inl InsufficientFuel"
      by blast

    \<comment> \<open>One depth and one fuel above all of them.\<close>
    define D where "D = qsup (qsup D0 d1) (qsup (qsup d2 d3) d4)"
    define F where "F = max (max F0 f1) (max (max f2 f3) f4)"
    have leD: "D0 \<le> D" "d1 \<le> D" "d2 \<le> D" "d3 \<le> D" "d4 \<le> D"
      unfolding D_def
      by (rule order_trans[OF qsup_ge1 qsup_ge1], rule order_trans[OF qsup_ge2 qsup_ge1],
          rule order_trans[OF order_trans[OF qsup_ge1 qsup_ge1] qsup_ge2],
          rule order_trans[OF order_trans[OF qsup_ge2 qsup_ge1] qsup_ge2],
          rule order_trans[OF qsup_ge2 qsup_ge2])
    have leF: "F0 \<le> F" "f1 \<le> F" "f2 \<le> F" "f3 \<le> F" "f4 \<le> F"
      unfolding F_def by simp_all
    have "call_rest (interp_term D F) (interp_term_list D F) (interp_statement_list D F)
            s fn f tys refs vals lvs \<noteq> Inl InsufficientFuel"
    proof (rule call_rest_not_fuel)
      fix r assume "r \<in> set refs"
      then show "r \<noteq> Inl InsufficientFuel" by (rule nf(1))
    next
      fix r assume "r \<in> set vals"
      then show "r \<noteq> Inl InsufficientFuel" by (rule nf(2))
    next
      fix r assume "r \<in> set lvs"
      then show "r \<noteq> Inl InsufficientFuel" by (rule nf(3))
    next
      fix pre
      assume "fold process_one_arg (zip ?args (zip refs vals)) (Inr ?cl) = Inr pre"
      then have pre: "P0 = Inr pre" by (simp add: P0_def)
      show "call_decreases (interp_term D F) fn (IF_Decreases f) pre \<noteq> Inl InsufficientFuel"
        by (rule cd_ne[OF pre leD(2) leF(2)])
    next
      fix pre m st
      assume "fold process_one_arg (zip ?args (zip refs vals)) (Inr ?cl) = Inr pre"
        and cd: "call_decreases (interp_term D F) fn (IF_Decreases f) pre = Inr m"
        and fo: "fold process_one_arg (contract_pre_args ?args refs vals)
                   (Inr (update_decreases_entry fn m (?cl \<lparr> IS_Ghost := Ghost \<rparr>))) = Inr st"
      then have pre: "P0 = Inr pre" by (simp add: P0_def)
      have cd': "CD pre = Inr m" using cd_eq[OF pre leD(2) leF(2)] cd by simp
      from terms_up[OF s2[OF pre cd' fo] leD(3) leF(3)] s2[OF pre cd' fo]
      show "interp_term_list D F st (IF_Requires f) \<noteq> Inl InsufficientFuel" by simp
    next
      fix pre m body
      assume "fold process_one_arg (zip ?args (zip refs vals)) (Inr ?cl) = Inr pre"
        and cd: "call_decreases (interp_term D F) fn (IF_Decreases f) pre = Inr m"
        and body: "IF_Body f = Inl body"
      then have pre: "P0 = Inr pre" by (simp add: P0_def)
      have cd': "CD pre = Inr m" using cd_eq[OF pre leD(2) leF(2)] cd by simp
      from stmts_up[OF s3[OF pre cd' body] leD(4) leF(4)] s3[OF pre cd' body]
      show "interp_statement_list D F (update_decreases_entry fn m pre) body
              \<noteq> Inl InsufficientFuel" by simp
    next
      fix pre m newState retVal st
      assume "fold process_one_arg (zip ?args (zip refs vals)) (Inr ?cl) = Inr pre"
        and cd: "call_decreases (interp_term D F) fn (IF_Decreases f) pre = Inr m"
        and cb: "call_body (interp_statement_list D F) s f ?tyl refs vals
                   (update_decreases_entry fn m pre) = Inr (newState, retVal)"
        and fo: "fold process_one_arg (contract_post_args ?args refs vals retVal)
              (Inr (update_decreases_entry fn m
                      (newState \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||}, IS_TyArgs := call_tyargs s f tys,
                                  IS_Ghost := Ghost \<rparr>))) = Inr st"
      then have pre: "P0 = Inr pre" by (simp add: P0_def)
      have cd': "CD pre = Inr m" using cd_eq[OF pre leD(2) leF(2)] cd by simp
      have cb': "CB pre m = Inr (newState, retVal)"
        using cb_eq[OF pre cd' leD(4) leF(4)] cb by simp
      from terms_up[OF s4[OF pre cd' cb' fo] leD(5) leF(5)] s4[OF pre cd' cb' fo]
      show "interp_term_list D F st (IF_Ensures f) \<noteq> Inl InsufficientFuel" by simp
    qed
    then have "interp_function_call D (Suc F) s fn tys tms \<noteq> Inl InsufficientFuel"
      unfolding interp_function_call_rest look option.case if_not_P[OF guard]
                up0[OF leD(1) leF(1)] .
    then show ?thesis by (rule call_haltsI)
  qed
qed

end

end
