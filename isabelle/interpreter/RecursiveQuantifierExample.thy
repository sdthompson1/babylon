theory RecursiveQuantifierExample
  imports CoreInterpQuantifier
begin

(* An example of a quantifier over a recursive function whose instances need
   depths without a bound. In the notation of Babylon (the front end rejects
   the recursion, so the function is written in Core directly):

     ghost function f(n: int): bool
     {
         if n <= 0 { return true; }
         return forall b: bool. f(n - 1);
     }

     forall n: int. f(n)

   The call f(n) is true for every n, and needs a depth with n nested levels.
   The term has the outcome true (forall_f_true): each instance is evaluated at
   its own depth. *)


(* ========================================================================== *)
(* The function and the term *)
(* ========================================================================== *)

(* An integer literal at type int. *)
definition int_lit :: "int \<Rightarrow> CoreTerm" where
  "int_lit i = CoreTm_Cast CoreTy_MathInt (CoreTm_LitInt i)"

definition f_call :: "CoreTerm \<Rightarrow> CoreTerm" where
  "f_call arg = CoreTm_FunctionCall ''f'' [] [arg]"

(* n <= 0 *)
definition f_cond :: CoreTerm where
  "f_cond = CoreTm_Binop CoreBinop_LessEqual (CoreTm_Var ''n'') (int_lit 0)"

(* n - 1 *)
definition f_pred :: CoreTerm where
  "f_pred = CoreTm_Binop CoreBinop_Subtract (CoreTm_Var ''n'') (int_lit 1)"

(* forall b: bool. f(n - 1) *)
definition f_rec :: CoreTerm where
  "f_rec = CoreTm_Quantifier Quant_Forall ''b'' CoreTy_Bool (f_call f_pred)"

(* The body, as the elaborator translates an if statement. *)
definition f_body :: "CoreStatement list" where
  "f_body =
    [CoreStmt_Match Ghost f_cond
       [(CorePat_Bool True, [CoreStmt_Return (CoreTm_LitBool True)]),
        (CorePat_Bool False, [])],
     CoreStmt_Return f_rec]"

definition f_fun :: "'w InterpFun" where
  "f_fun = \<lparr> IF_TyArgs = [],
             IF_Args = [(''n'', Var, NotGhost)],
             IF_Body = Inl f_body,
             IF_Impure = False,
             IF_Ghost = Ghost,
             IF_Requires = [],
             IF_Ensures = [] \<rparr>"

(* forall n: int. f(n) *)
definition forall_f :: CoreTerm where
  "forall_f = CoreTm_Quantifier Quant_Forall ''n'' CoreTy_MathInt (f_call (CoreTm_Var ''n''))"

(* A state that has the function, with nothing else in it. *)
definition f_state :: "unit InterpState" where
  "f_state = \<lparr> IS_Globals = fmempty,
               IS_Locals = fmempty,
               IS_Refs = fmempty,
               IS_Store = [],
               IS_ConstLocals = {||},
               IS_TyArgs = fmempty,
               IS_Ghost = Ghost,
               IS_Datatypes = fmempty,
               IS_DataCtors = fmempty,
               IS_DataCtorsByType = fmempty,
               IS_Functions = fmupd ''f'' f_fun fmempty,
               IS_World = (),
               IS_ExternAlloc = (\<lambda>_ _ _. False) \<rparr>"


(* ========================================================================== *)
(* The states in which the function is called and its body runs *)
(* ========================================================================== *)

(* A ghost state that has the function. *)
definition has_f :: "'w InterpState \<Rightarrow> bool" where
  "has_f s \<longleftrightarrow> fmlookup (IS_Functions s) ''f'' = Some f_fun \<and> IS_Ghost s = Ghost"

(* Such a state in which the local variable n has the value i. *)
definition n_is :: "'w InterpState \<Rightarrow> int \<Rightarrow> bool" where
  "n_is s i \<longleftrightarrow> has_f s
     \<and> (\<exists>a. fmlookup (IS_Locals s) ''n'' = Some a \<and> a < length (IS_Store s)
            \<and> IS_Store s ! a = CV_Int i)"

lemma n_is_has_f: "n_is s i \<Longrightarrow> has_f s"
  by (simp add: n_is_def)

lemma has_f_ghost: "has_f s \<Longrightarrow> IS_Ghost s = Ghost"
  by (simp add: has_f_def)

lemma has_f_ghost_same: "has_f s \<Longrightarrow> s \<lparr> IS_Ghost := Ghost \<rparr> = s"
  by (simp add: has_f_def)

(* Binding n to an integer gives such a state, whatever the locals were. *)
lemma n_is_bind_n:
  assumes "has_f s"
  shows "n_is (bind_const_local ''n'' (CV_Int i) s) i"
  using assms by (simp add: n_is_def has_f_def Let_def)

lemma n_is_bind_n_cleared:
  assumes "has_f s"
  shows "n_is (bind_const_local ''n'' (CV_Int i)
                 (s \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                      IS_TyArgs := tyArgs \<rparr>)) i"
  using assms by (simp add: n_is_def has_f_def Let_def)

(* Binding another variable keeps it. *)
lemma n_is_bind_b:
  assumes "n_is s i"
  shows "n_is (bind_const_local ''b'' v s) i"
  using assms by (auto simp: n_is_def has_f_def Let_def nth_append)


(* ========================================================================== *)
(* The terms of the body *)
(* ========================================================================== *)

lemma interp_n:
  "n_is s i \<Longrightarrow> interp_term d (Suc m) s (CoreTm_Var ''n'') = Inr (CV_Int i)"
  by (auto simp: n_is_def)

lemma interp_int_lit_0:
  "has_f s \<Longrightarrow> interp_term d (Suc (Suc m)) s (int_lit 0) = Inr (CV_Int 0)"
  by (simp add: int_lit_def has_f_def)

lemma interp_int_lit_1:
  "has_f s \<Longrightarrow> interp_term d (Suc (Suc m)) s (int_lit 1) = Inr (CV_Int 1)"
  by (simp add: int_lit_def has_f_def)

lemma interp_f_cond:
  assumes "n_is s i"
  shows "interp_term d (Suc (Suc (Suc m))) s f_cond = Inr (CV_Bool (i \<le> 0))"
  using interp_n[OF assms] interp_int_lit_0[OF n_is_has_f[OF assms]]
        has_f_ghost[OF n_is_has_f[OF assms]]
  by (simp add: f_cond_def)

lemma interp_f_pred:
  assumes "n_is s i"
  shows "interp_term d (Suc (Suc (Suc m))) s f_pred = Inr (CV_Int (i - 1))"
  using interp_n[OF assms] interp_int_lit_1[OF n_is_has_f[OF assms]]
        has_f_ghost[OF n_is_has_f[OF assms]]
  by (simp add: f_pred_def)


(* ========================================================================== *)
(* A call of f, from a run of its body *)
(* ========================================================================== *)

(* If the argument has the value j, and the body returns true in every state
   where n is j, then the call returns true. The argument is evaluated, and
   the body run, at the same fuel. *)
lemma f_call_true:
  fixes s :: "'w InterpState"
  assumes hf: "has_f s"
    and arg: "interp_term d fuel s arg = Inr (CV_Int j)"
    and lv: "interp_lvalue d fuel False s arg \<noteq> Inl InsufficientFuel"
    and body: "\<And>p :: 'w InterpState. n_is p j \<Longrightarrow>
                 \<exists>p'. interp_statement_list d fuel p f_body = Inr (Return p' (CV_Bool True))"
  shows "interp_term d (Suc (Suc fuel)) s (f_call arg) = Inr (CV_Bool True)"
proof -
  from hf have lk: "fmlookup (IS_Functions s) ''f'' = Some f_fun"
    and gh: "IS_Ghost s = Ghost"
    by (simp_all add: has_f_def)
  let ?cleared = "s \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                      IS_TyArgs := fmap_of_list (zip (IF_TyArgs (f_fun :: 'w InterpFun))
                                     (map (apply_subst (IS_TyArgs s)) [])) \<rparr>"
  let ?pre = "bind_const_local ''n'' (CV_Int j) ?cleared"
  have fold_eq: "fold process_one_arg
                (zip (IF_Args (f_fun :: 'w InterpFun))
                     (zip (map (interp_writable_lvalue d fuel s) [arg])
                          (map (interp_term d fuel s) [arg])))
                (Inr c) = Inr (bind_const_local ''n'' (CV_Int j) c)" for c :: "'w InterpState"
    by (simp add: f_fun_def arg del: bind_const_local.simps)
  have no_alias: "call_args_alias (IF_Args (f_fun :: 'w InterpFun))
                 (map (interp_lvalue d fuel False s) [arg]) = None"
    by (rule call_args_alias_NoneI)
       (use lv in \<open>simp_all add: f_fun_def args_alias_iff pair_alias_def\<close>)
  have "n_is ?pre j" by (rule n_is_bind_n_cleared[OF hf])
  from body[OF this] obtain p' where
    run: "interp_statement_list d fuel ?pre f_body = Inr (Return p' (CV_Bool True))"
    by blast
  have f_body_eq: "IF_Body (f_fun :: 'w InterpFun) = Inl f_body"
    by (simp add: f_fun_def)
  have cb: "call_body (interp_statement_list d fuel) s f_fun
              (map (apply_subst (IS_TyArgs s)) [])
              (map (interp_writable_lvalue d fuel s) [arg])
              (map (interp_term d fuel s) [arg]) ?pre
            = Inr (restore_scope s p', CV_Bool True)"
    by (simp only: call_body_def f_body_eq sum.case run ExecResult.case
                   value_position_Ghost[OF gh])
  have call: "interp_function_call d (Suc fuel) s ''f'' [] [arg]
                = Inr (restore_scope s p', CV_Bool True)"
    by (rule interp_function_call_I[OF lk _ _ _ _ fold_eq no_alias _ _ cb])
       (simp_all add: f_fun_def gh)
  have pure: "is_pure_fun s ''f''"
    by (simp add: lk f_fun_def)
  show ?thesis
    by (simp add: f_call_def pure call del: interp_function_call.simps is_pure_fun.simps)
qed


(* ========================================================================== *)
(* The body *)
(* ========================================================================== *)

lemma restore_scope_same: "restore_scope s s = s"
  by simp

(* At n <= 0, the body returns true at once. *)
lemma f_body_base:
  assumes n: "n_is s i" and le: "i \<le> 0"
  shows "\<exists>s'. interp_statement_list d (Suc (Suc (Suc (Suc (Suc m))))) s f_body
               = Inr (Return s' (CV_Bool True))"
proof -
  note same = has_f_ghost_same[OF n_is_has_f[OF n]]
  have c: "interp_term d (Suc (Suc (Suc m))) s f_cond = Inr (CV_Bool True)"
    using interp_f_cond[OF n] le by simp
  have m1: "interp_statement d (Suc (Suc (Suc (Suc m)))) s
          (CoreStmt_Match Ghost f_cond
             [(CorePat_Bool True, [CoreStmt_Return (CoreTm_LitBool True)]),
              (CorePat_Bool False, [])])
        = Inr (Return s (CV_Bool True))"
    by (simp add: same c restore_scope_same del: restore_scope.simps)
  show ?thesis by (simp add: f_body_def m1 del: interp_statement.simps)
qed

(* At n > 0, the body returns the value of the quantifier. *)
lemma f_body_step:
  assumes n: "n_is s i" and gt: "\<not> i \<le> 0"
    and r: "interp_term d (Suc m) s f_rec = Inr (CV_Bool True)"
  shows "\<exists>s'. interp_statement_list d (Suc (Suc (Suc (Suc (Suc m))))) s f_body
               = Inr (Return s' (CV_Bool True))"
proof -
  note same = has_f_ghost_same[OF n_is_has_f[OF n]]
  have c: "interp_term d (Suc (Suc (Suc m))) s f_cond = Inr (CV_Bool False)"
    using interp_f_cond[OF n] gt by simp
  have m1: "interp_statement d (Suc (Suc (Suc (Suc m)))) s
          (CoreStmt_Match Ghost f_cond
             [(CorePat_Bool True, [CoreStmt_Return (CoreTm_LitBool True)]),
              (CorePat_Bool False, [])])
        = Inr (Continue s)"
    by (simp add: same c restore_scope_same del: restore_scope.simps)
  have r': "interp_term d (Suc (Suc m)) s f_rec = Inr (CV_Bool True)"
    by (rule interp_term_more_fuel[OF r]) simp_all
  have ret: "interp_statement d (Suc (Suc (Suc m))) s (CoreStmt_Return f_rec)
               = Inr (Return s (CV_Bool True))"
    by (simp add: r')
  show ?thesis by (simp add: f_body_def m1 ret del: interp_statement.simps)
qed

(* The quantifier of the body is true at the depth QSup df if the call f(n - 1)
   is true at the depth df v, for every value v of b. *)
lemma f_rec_true:
  fixes s :: "'w InterpState"
  assumes "\<And>v. interp_term (df v) fuel (bind_const_local ''b'' v s) (f_call f_pred)
                 = Inr (CV_Bool True)"
  shows "interp_term (QSup df) (Suc m) s f_rec = Inr (CV_Bool True)"
proof -
  have "converged (\<lambda>k. interp_term (df v) k (bind_const_local ''b'' v s) (f_call f_pred))
          = Inr (CV_Bool True)" for v
    by (rule converged_outcome[OF assms]) simp
  thus ?thesis
    unfolding f_rec_def interp_term.simps eval_quantifier_forall_True_iff by blast
qed

(* The depth that f(n) needs, for n up to k. *)
fun f_depth :: "nat \<Rightarrow> QDepth" where
  "f_depth 0 = QZero"
| "f_depth (Suc k) = QSup (\<lambda>_. f_depth k)"

(* The body returns true wherever n is an integer: by induction on a bound of n. *)
lemma f_body_true:
  fixes s :: "'w InterpState"
  assumes "n_is s i" and "i \<le> int k"
  shows "\<exists>s'. interp_statement_list (f_depth k) (Suc (Suc (Suc (Suc (Suc 0))))) s f_body
               = Inr (Return s' (CV_Bool True))"
  using assms
proof (induction k arbitrary: s i)
  case 0
  show ?case by (rule f_body_base[OF "0.prems"(1)]) (use "0.prems"(2) in simp)
next
  case (Suc k)
  show ?case
  proof (cases "i \<le> 0")
    case True
    show ?thesis by (rule f_body_base[OF Suc.prems(1) True])
  next
    case False
    let ?fuel = "Suc (Suc (Suc (Suc (Suc 0))))"
    have call: "interp_term (f_depth k) (Suc (Suc ?fuel)) (bind_const_local ''b'' v s)
                  (f_call f_pred) = Inr (CV_Bool True)" for v
    proof (rule f_call_true)
      let ?sb = "bind_const_local ''b'' v s"
      have nb: "n_is ?sb i" by (rule n_is_bind_b[OF Suc.prems(1)])
      show "has_f ?sb" by (rule n_is_has_f[OF nb])
      show "interp_term (f_depth k) ?fuel ?sb f_pred = Inr (CV_Int (i - 1))"
        by (rule interp_f_pred[OF nb])
      show "interp_lvalue (f_depth k) ?fuel False ?sb f_pred \<noteq> Inl InsufficientFuel"
        by (simp add: f_pred_def del: bind_const_local.simps)
      fix p :: "'w InterpState" assume "n_is p (i - 1)"
      moreover have "i - 1 \<le> int k" using Suc.prems(2) by simp
      ultimately show "\<exists>p'. interp_statement_list (f_depth k) ?fuel p f_body
                             = Inr (Return p' (CV_Bool True))"
        by (rule Suc.IH)
    qed
    have "interp_term (f_depth (Suc k)) (Suc 0) s f_rec = Inr (CV_Bool True)"
      unfolding f_depth.simps by (rule f_rec_true[OF call])
    from f_body_step[OF Suc.prems(1) False this] show ?thesis .
  qed
qed


(* ========================================================================== *)
(* Every call is true, and so is the quantifier *)
(* ========================================================================== *)

(* f(n) is true at every integer n. *)
lemma f_true:
  fixes s :: "'w InterpState"
  assumes "n_is s i"
  shows "term_outcome s (f_call (CoreTm_Var ''n'')) (Inr (CV_Bool True))"
proof -
  let ?fuel = "Suc (Suc (Suc (Suc (Suc 0))))"
  have "interp_term (f_depth (nat i)) (Suc (Suc ?fuel)) s (f_call (CoreTm_Var ''n''))
          = Inr (CV_Bool True)"
  proof (rule f_call_true)
    show "has_f s" by (rule n_is_has_f[OF assms])
    show "interp_term (f_depth (nat i)) ?fuel s (CoreTm_Var ''n'') = Inr (CV_Int i)"
      by (rule interp_n[OF assms])
    show "interp_lvalue (f_depth (nat i)) ?fuel False s (CoreTm_Var ''n'')
            \<noteq> Inl InsufficientFuel"
      using assms by (auto simp: n_is_def)
    fix p :: "'w InterpState" assume "n_is p i"
    thus "\<exists>p'. interp_statement_list (f_depth (nat i)) ?fuel p f_body
                 = Inr (Return p' (CV_Bool True))"
      by (rule f_body_true) simp
  qed
  thus ?thesis by (rule term_outcomeI) simp
qed

(* The values of type int are the integers. *)
lemma values_of_type_MathInt:
  assumes "v \<in> values_of_type s CoreTy_MathInt"
  obtains i where "v = CV_Int i"
proof -
  from assms obtain env where "value_has_type env v CoreTy_MathInt"
    unfolding values_of_type_def by blast
  thus ?thesis by (cases v) (auto intro: that)
qed

(* forall n: int. f(n) is true, in every ghost state that has the function. *)
theorem forall_f_true:
  fixes s :: "'w InterpState"
  assumes "has_f s"
  shows "term_outcome s forall_f (Inr (CV_Bool True))"
  unfolding forall_f_def
proof (rule forall_TrueI)
  fix v assume "v \<in> values_of_type s (apply_subst (IS_TyArgs s) CoreTy_MathInt)"
  hence "v \<in> values_of_type s CoreTy_MathInt" by simp
  then obtain i where v: "v = CV_Int i" by (rule values_of_type_MathInt)
  show "term_outcome (bind_const_local ''n'' v s) (f_call (CoreTm_Var ''n''))
          (Inr (CV_Bool True))"
    unfolding v by (rule f_true[OF n_is_bind_n[OF assms]])
qed

(* In particular in the state that has nothing but the function. *)
corollary forall_f_true_f_state:
  "term_outcome f_state forall_f (Inr (CV_Bool True))"
  by (rule forall_f_true) (simp add: has_f_def f_state_def)

end
