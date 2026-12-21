theory RecursiveQuantifierExample
  imports CoreInterpQuantifier
begin

(* This theory explains why the interpreter's "depth" argument needs to be a tree
   (QDepth.thy) rather than a simple nat.

   Consider the following example:

       ghost function f(n: int): bool
       {
           if n <= 0 { return true; }
           return forall b: bool. f(n - 1);
       }

       forall n: int. f(n)

   Observe that f(n) evaluates to true for all n, so we would expect
   "forall n:int. f(n)" to evaluate to true. Yet, this cannot be done at any
   fixed depth, because f(n) makes n recursive calls, each under a quantifier,
   and n is unbounded. Instead, each instance of f(n) must be evaluated at
   its own depth.

   The theorems below show:
    - the interpreter evaluates "forall n:int. f(n)" correctly, at some depth
      and fuel (forall_f_true);
    - no "natural number" depth would be enough (forall_f_no_nat_depth);
    - no tree of at most k levels would be enough either (forall_f_no_bounded_depth).

   [The above is "pseudo-code"; the example is actually written directly in Core.]
*)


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

(* The body, using Match to represent the if-statement. *)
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
             IF_Decreases = None,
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
               IS_Owned = {||},
               IS_ConstLocals = {||},
               IS_TyArgs = fmempty,
               IS_Ghost = Ghost,
               IS_Decreases = fmempty,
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
(* The values of the two types *)
(* ========================================================================== *)

(* The values of type int are the integers. *)
lemma values_of_type_MathInt:
  assumes "v \<in> values_of_type s CoreTy_MathInt"
  obtains i where "v = CV_Int i"
proof -
  from assms obtain env where "value_has_type env v CoreTy_MathInt"
    unfolding values_of_type_def by blast
  thus ?thesis by (cases v) (auto intro: that)
qed

(* Every integer is one, and true is a value of type bool. *)
lemma values_of_type_members:
  "CV_Int i \<in> values_of_type s CoreTy_MathInt"
  "CV_Bool True \<in> values_of_type s CoreTy_Bool"
proof -
  let ?env = "undefined \<lparr> TE_Datatypes := IS_Datatypes s, TE_DataCtors := IS_DataCtors s \<rparr>
                :: CoreTyEnv"
  have "value_has_type ?env (CV_Int i) CoreTy_MathInt"
    and "value_has_type ?env (CV_Bool True) CoreTy_Bool"
    by simp_all
  thus "CV_Int i \<in> values_of_type s CoreTy_MathInt"
    and "CV_Bool True \<in> values_of_type s CoreTy_Bool"
    unfolding values_of_type_def by (auto intro!: exI[of _ ?env])
qed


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

(* A call of f whose argument has the value j is a run of the body in a state
   where n is j. The argument is evaluated, and the body run, at the same fuel.
   The scope of the body is left when it returns; leaving it from the state p
   in which the body started finds no leak (the only new cell holds an
   integer). *)
lemma f_call_body:
  fixes s :: "'w InterpState"
  assumes hf: "has_f s"
    and arg: "interp_term d fuel s arg = Inr (CV_Int j)"
    and lv: "interp_lvalue d fuel False s arg \<noteq> Inl InsufficientFuel"
  obtains p :: "'w InterpState" where "n_is p j" and "\<not> scope_leaks s p"
    and "interp_term d (Suc (Suc fuel)) s (f_call arg)
           = (case interp_statement_list d fuel p f_body of
                Inl err \<Rightarrow> Inl err
              | Inr (Continue _) \<Rightarrow> Inl RuntimeError
              | Inr (Return p' v) \<Rightarrow> if scope_leaks s p' then Inl RuntimeError else Inr v)"
proof -
  from hf have lk: "fmlookup (IS_Functions s) ''f'' = Some f_fun"
    and gh: "IS_Ghost s = Ghost"
    by (simp_all add: has_f_def)
  let ?cleared = "s \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                      IS_TyArgs := fmap_of_list (zip (IF_TyArgs (f_fun :: 'w InterpFun))
                                     (map (apply_subst (IS_TyArgs s)) [])) \<rparr>"
  let ?pre = "bind_const_local ''n'' (CV_Int j) ?cleared"
  let ?run = "interp_statement_list d fuel ?pre f_body"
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
  have f_body_eq: "IF_Body (f_fun :: 'w InterpFun) = Inl f_body"
    by (simp add: f_fun_def)
  have cb: "call_body (interp_statement_list d fuel) s f_fun
              (map (apply_subst (IS_TyArgs s)) [])
              (map (interp_writable_lvalue d fuel s) [arg])
              (map (interp_term d fuel s) [arg]) ?pre
            = (case ?run of
                 Inl err \<Rightarrow> Inl err
               | Inr (Continue _) \<Rightarrow> Inl RuntimeError
               | Inr (Return p' v) \<Rightarrow>
                   if scope_leaks s p' then Inl RuntimeError
                   else Inr (restore_scope s p', v))"
  proof (cases ?run)
    case (Inl err)
    thus ?thesis by (simp only: call_body_def f_body_eq sum.case)
  next
    case (Inr res)
    thus ?thesis
      by (cases res)
         (simp_all add: call_body_def f_body_eq value_position_Ghost[OF gh] leave_scope_def
                   del: restore_scope.simps bind_const_local.simps)
  qed
  have call: "interp_function_call d (Suc fuel) s ''f'' [] [arg]
                = (case ?run of
                     Inl err \<Rightarrow> Inl err
                   | Inr (Continue _) \<Rightarrow> Inl RuntimeError
                   | Inr (Return p' v) \<Rightarrow>
                       if scope_leaks s p' then Inl RuntimeError
                       else Inr (restore_scope s p', v))"
    by (rule interp_function_call_I[OF lk _ _ _ _ fold_eq no_alias _ _ cb])
       (simp_all add: f_fun_def gh)
  have pure: "is_pure_fun s ''f''"
    by (simp add: lk f_fun_def)
  have tm: "interp_term d (Suc (Suc fuel)) s (f_call arg)
              = (case interp_function_call d (Suc fuel) s ''f'' [] [arg] of
                   Inl err \<Rightarrow> Inl err
                 | Inr (_, v) \<Rightarrow> Inr v)"
    by (simp add: f_call_def pure del: interp_function_call.simps is_pure_fun.simps
             split: sum.splits)
  have eq: "interp_term d (Suc (Suc fuel)) s (f_call arg)
          = (case ?run of
               Inl err \<Rightarrow> Inl err
             | Inr (Continue _) \<Rightarrow> Inl RuntimeError
             | Inr (Return p' v) \<Rightarrow> if scope_leaks s p' then Inl RuntimeError else Inr v)"
    unfolding tm call
    by (simp del: bind_const_local.simps restore_scope.simps
             split: sum.split ExecResult.split)
  have npre: "n_is ?pre j" by (rule n_is_bind_n_cleared[OF hf])
  have nl: "\<not> scope_leaks s ?pre"
    by (simp add: scope_leaks_def Let_def nth_append)
  show thesis by (rule that[OF npre nl eq])
qed

(* If the body returns true, in the state it started in, in every state where
   n is j, the call returns true. *)
lemma f_call_true:
  fixes s :: "'w InterpState"
  assumes hf: "has_f s"
    and arg: "interp_term d fuel s arg = Inr (CV_Int j)"
    and lv: "interp_lvalue d fuel False s arg \<noteq> Inl InsufficientFuel"
    and body: "\<And>p :: 'w InterpState. n_is p j \<Longrightarrow>
                 interp_statement_list d fuel p f_body = Inr (Return p (CV_Bool True))"
  shows "interp_term d (Suc (Suc fuel)) s (f_call arg) = Inr (CV_Bool True)"
proof -
  from f_call_body[OF hf arg lv] obtain p :: "'w InterpState" where np: "n_is p j"
    and nl: "\<not> scope_leaks s p"
    and eq: "interp_term d (Suc (Suc fuel)) s (f_call arg)
               = (case interp_statement_list d fuel p f_body of
                    Inl err \<Rightarrow> Inl err
                  | Inr (Continue _) \<Rightarrow> Inl RuntimeError
                  | Inr (Return p' v) \<Rightarrow> if scope_leaks s p' then Inl RuntimeError else Inr v)"
    by blast
  show ?thesis unfolding eq body[OF np] using nl by simp
qed

(* If the body is out of fuel, at every fuel, in every state where n is j, so
   is the call. *)
lemma f_call_stuck:
  fixes s :: "'w InterpState"
  assumes hf: "has_f s"
    and arg: "\<And>m. interp_term d (Suc (Suc (Suc m))) s arg = Inr (CV_Int j)"
    and lv: "\<And>m. interp_lvalue d (Suc (Suc (Suc m))) False s arg \<noteq> Inl InsufficientFuel"
    and body: "\<And>(p :: 'w InterpState) m. n_is p j \<Longrightarrow>
                 interp_statement_list d m p f_body = Inl InsufficientFuel"
  shows "interp_term d fuel s (f_call arg) = Inl InsufficientFuel"
proof (rule ccontr)
  assume ne: "interp_term d fuel s (f_call arg) \<noteq> Inl InsufficientFuel"
  let ?m = "Suc (Suc (Suc fuel))"
  from f_call_body[OF hf arg[of fuel] lv[of fuel]] obtain p :: "'w InterpState"
    where np: "n_is p j"
    and eq: "interp_term d (Suc (Suc ?m)) s (f_call arg)
               = (case interp_statement_list d ?m p f_body of
                    Inl err \<Rightarrow> Inl err
                  | Inr (Continue _) \<Rightarrow> Inl RuntimeError
                  | Inr (Return p' v) \<Rightarrow> if scope_leaks s p' then Inl RuntimeError else Inr v)"
    by blast
  have "interp_term d (Suc (Suc ?m)) s (f_call arg) = Inl InsufficientFuel"
    unfolding eq body[OF np] by simp
  moreover have "interp_term d (Suc (Suc ?m)) s (f_call arg) = interp_term d fuel s (f_call arg)"
    by (rule interp_term_more_fuel[OF refl ne]) simp
  ultimately show False using ne by simp
qed


(* ========================================================================== *)
(* The body *)
(* ========================================================================== *)

lemma restore_scope_same: "restore_scope s s = s"
  by simp

(* At n <= 0, the body returns true at once (in the state it started in). *)
lemma f_body_base:
  assumes n: "n_is s i" and le: "i \<le> 0"
  shows "interp_statement_list d (Suc (Suc (Suc (Suc (Suc m))))) s f_body
               = Inr (Return s (CV_Bool True))"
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

(* At n > 0, the body returns the result of the quantifier. *)
lemma f_body_pos:
  assumes n: "n_is s i" and gt: "\<not> i \<le> 0"
  shows "interp_statement_list d (Suc (Suc (Suc (Suc (Suc m))))) s f_body
           = (case interp_term d (Suc (Suc m)) s f_rec of
                Inl err \<Rightarrow> Inl err
              | Inr v \<Rightarrow> Inr (Return s v))"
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
  show ?thesis
    by (simp add: f_body_def m1 del: interp_statement.simps interp_term.simps
             split: sum.splits)
       (simp split: sum.splits)
qed

(* So, if the quantifier is out of fuel at every fuel, the body is too. *)
lemma f_body_stuck_step:
  assumes n: "n_is s i" and gt: "\<not> i \<le> 0"
    and r: "\<And>m. interp_term d m s f_rec = Inl InsufficientFuel"
  shows "interp_statement_list d fuel s f_body = Inl InsufficientFuel"
proof (rule ccontr)
  assume ne: "interp_statement_list d fuel s f_body \<noteq> Inl InsufficientFuel"
  let ?m = "Suc (Suc (Suc (Suc (Suc fuel))))"
  have "interp_statement_list d ?m s f_body = Inl InsufficientFuel"
    unfolding f_body_pos[OF n gt] r by simp
  moreover have "interp_statement_list d ?m s f_body = interp_statement_list d fuel s f_body"
    by (rule interp_statement_list_more_fuel[OF refl ne]) simp
  ultimately show False using ne by simp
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

(* It is out of fuel at the depth QSup df if the call f(n - 1) is out of fuel,
   at every fuel, at the depth df v. *)
lemma f_rec_stuck:
  fixes s :: "'w InterpState"
  assumes "\<And>v m. interp_term (df v) m (bind_const_local ''b'' v s) (f_call f_pred)
                   = Inl InsufficientFuel"
  shows "interp_term (QSup df) fuel s f_rec = Inl InsufficientFuel"
proof (cases fuel)
  case 0
  thus ?thesis by simp
next
  case (Suc m)
  have mem: "CV_Bool True \<in> values_of_type s (apply_subst (IS_TyArgs s) CoreTy_Bool)"
    by (simp add: values_of_type_members)
  have "converged (\<lambda>m. interp_term (df v) m (bind_const_local ''b'' v s) (f_call f_pred))
          = Inl InsufficientFuel" for v
    unfolding converged_def assms by simp
  with mem show ?thesis
    unfolding Suc f_rec_def interp_term.simps eval_quantifier_fuel_iff by blast
qed


(* ========================================================================== *)
(* The depths that a nat would give *)
(* ========================================================================== *)

(* The depth that corresponds to the nat k: every instance of a quantifier
   gets the same depth, the one that corresponds to k - 1. (An interpreter with
   a nat for its depth would evaluate every instance of a quantifier at depth
   Suc k at depth k, and none at depth 0: our interpreter at nat_depth k does
   what that interpreter would do at depth k.) *)
fun nat_depth :: "nat \<Rightarrow> QDepth" where
  "nat_depth 0 = QZero"
| "nat_depth (Suc k) = QSup (\<lambda>_. nat_depth k)"

(* f(n) can be evaluated at nat_depth k when n <= k: the body returns true.
   By induction on k. *)
lemma f_body_true:
  fixes s :: "'w InterpState"
  assumes "n_is s i" and "i \<le> int k"
  shows "interp_statement_list (nat_depth k) (Suc (Suc (Suc (Suc (Suc 0))))) s f_body
               = Inr (Return s (CV_Bool True))"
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
    have call: "interp_term (nat_depth k) (Suc (Suc ?fuel)) (bind_const_local ''b'' v s)
                  (f_call f_pred) = Inr (CV_Bool True)" for v
    proof (rule f_call_true)
      let ?sb = "bind_const_local ''b'' v s"
      have nb: "n_is ?sb i" by (rule n_is_bind_b[OF Suc.prems(1)])
      show "has_f ?sb" by (rule n_is_has_f[OF nb])
      show "interp_term (nat_depth k) ?fuel ?sb f_pred = Inr (CV_Int (i - 1))"
        by (rule interp_f_pred[OF nb])
      show "interp_lvalue (nat_depth k) ?fuel False ?sb f_pred \<noteq> Inl InsufficientFuel"
        by (simp add: f_pred_def del: bind_const_local.simps)
      fix p :: "'w InterpState" assume "n_is p (i - 1)"
      moreover have "i - 1 \<le> int k" using Suc.prems(2) by simp
      ultimately show "interp_statement_list (nat_depth k) ?fuel p f_body
                             = Inr (Return p (CV_Bool True))"
        by (rule Suc.IH)
    qed
    have rec: "interp_term (nat_depth (Suc k)) (Suc (Suc 0)) s f_rec = Inr (CV_Bool True)"
      unfolding nat_depth.simps by (rule f_rec_true[OF call])
    show "interp_statement_list (nat_depth (Suc k)) ?fuel s f_body
            = Inr (Return s (CV_Bool True))"
      unfolding f_body_pos[OF Suc.prems(1) False] rec by simp
  qed
qed

(* f(n) cannot be evaluated at nat_depth k when n > k: the body is out of fuel,
   at every fuel. By induction on k. *)
lemma f_body_stuck:
  fixes s :: "'w InterpState"
  assumes "n_is s i" and "int k < i"
  shows "interp_statement_list (nat_depth k) fuel s f_body = Inl InsufficientFuel"
  using assms
proof (induction k arbitrary: s i fuel)
  case 0
  show ?case
  proof (rule f_body_stuck_step[OF "0.prems"(1)])
    show "\<not> i \<le> 0" using "0.prems"(2) by simp
    show "interp_term (nat_depth 0) m s f_rec = Inl InsufficientFuel" for m
      by (cases m) (simp_all add: f_rec_def)
  qed
next
  case (Suc k)
  show ?case
  proof (rule f_body_stuck_step[OF Suc.prems(1)])
    show "\<not> i \<le> 0" using Suc.prems(2) by simp
    have call: "interp_term (nat_depth k) m (bind_const_local ''b'' v s) (f_call f_pred)
                  = Inl InsufficientFuel" for v m
    proof (rule f_call_stuck)
      let ?sb = "bind_const_local ''b'' v s"
      have nb: "n_is ?sb i" by (rule n_is_bind_b[OF Suc.prems(1)])
      show "has_f ?sb" by (rule n_is_has_f[OF nb])
      show "interp_term (nat_depth k) (Suc (Suc (Suc m'))) ?sb f_pred = Inr (CV_Int (i - 1))"
        for m'
        by (rule interp_f_pred[OF nb])
      show "interp_lvalue (nat_depth k) (Suc (Suc (Suc m'))) False ?sb f_pred
              \<noteq> Inl InsufficientFuel" for m'
        by (simp add: f_pred_def del: bind_const_local.simps)
      fix p :: "'w InterpState" and m'
      assume "n_is p (i - 1)"
      moreover have "int k < i - 1" using Suc.prems(2) by simp
      ultimately show "interp_statement_list (nat_depth k) m' p f_body = Inl InsufficientFuel"
        by (rule Suc.IH)
    qed
    show "interp_term (nat_depth (Suc k)) m s f_rec = Inl InsufficientFuel" for m
      unfolding nat_depth.simps by (rule f_rec_stuck[OF call])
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
  have "interp_term (nat_depth (nat i)) (Suc (Suc ?fuel)) s (f_call (CoreTm_Var ''n''))
          = Inr (CV_Bool True)"
  proof (rule f_call_true)
    show "has_f s" by (rule n_is_has_f[OF assms])
    show "interp_term (nat_depth (nat i)) ?fuel s (CoreTm_Var ''n'') = Inr (CV_Int i)"
      by (rule interp_n[OF assms])
    show "interp_lvalue (nat_depth (nat i)) ?fuel False s (CoreTm_Var ''n'')
            \<noteq> Inl InsufficientFuel"
      using assms by (auto simp: n_is_def)
    fix p :: "'w InterpState" assume "n_is p i"
    thus "interp_statement_list (nat_depth (nat i)) ?fuel p f_body
                 = Inr (Return p (CV_Bool True))"
      by (rule f_body_true) simp
  qed
  thus ?thesis by (rule term_outcomeI) simp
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


(* ========================================================================== *)
(* But the quantifier has no outcome at a depth that a nat would give *)
(* ========================================================================== *)

(* f(n) is out of fuel at nat_depth k, at every fuel, when n > k. *)
lemma f_stuck:
  fixes s :: "'w InterpState"
  assumes "n_is s i" and "int k < i"
  shows "interp_term (nat_depth k) fuel s (f_call (CoreTm_Var ''n'')) = Inl InsufficientFuel"
proof (rule f_call_stuck)
  show "has_f s" by (rule n_is_has_f[OF assms(1)])
  show "interp_term (nat_depth k) (Suc (Suc (Suc m))) s (CoreTm_Var ''n'') = Inr (CV_Int i)"
    for m
    by (rule interp_n[OF assms(1)])
  show "interp_lvalue (nat_depth k) (Suc (Suc (Suc m))) False s (CoreTm_Var ''n'')
          \<noteq> Inl InsufficientFuel" for m
    using assms(1) by (auto simp: n_is_def)
  fix p :: "'w InterpState" and m
  assume "n_is p i"
  thus "interp_statement_list (nat_depth k) m p f_body = Inl InsufficientFuel"
    using assms(2) by (rule f_body_stuck)
qed

(* forall n: int. f(n) is out of fuel at nat_depth k, for every k and at every
   fuel: at nat_depth (Suc k) the instance n = k + 1 is evaluated at nat_depth k,
   where it is out of fuel. *)
theorem forall_f_no_nat_depth:
  fixes s :: "'w InterpState"
  assumes "has_f s"
  shows "interp_term (nat_depth k) fuel s forall_f = Inl InsufficientFuel"
proof (cases fuel)
  case 0
  thus ?thesis by simp
next
  case fl: (Suc m)
  show ?thesis
  proof (cases k)
    case 0
    thus ?thesis unfolding fl forall_f_def by simp
  next
    case kd: (Suc k')
    let ?v = "CV_Int (int k' + 1)"
    have "interp_term (nat_depth k') j (bind_const_local ''n'' ?v s) (f_call (CoreTm_Var ''n''))
            = Inl InsufficientFuel" for j
      by (rule f_stuck[OF n_is_bind_n[OF assms]]) simp
    hence "converged (\<lambda>j. interp_term (nat_depth k') j (bind_const_local ''n'' ?v s)
                            (f_call (CoreTm_Var ''n''))) = Inl InsufficientFuel"
      unfolding converged_def by simp
    moreover have "?v \<in> values_of_type s (apply_subst (IS_TyArgs s) CoreTy_MathInt)"
      by (simp add: values_of_type_members)
    ultimately show ?thesis
      unfolding fl kd forall_f_def nat_depth.simps interp_term.simps eval_quantifier_fuel_iff
      by blast
  qed
qed

(* Nor does it have an outcome at a depth below some nat_depth k, that is, at a
   tree with at most k levels: an outcome there would be one at nat_depth k. *)
corollary forall_f_no_bounded_depth:
  fixes s :: "'w InterpState"
  assumes "has_f s" and "d \<le> nat_depth k"
  shows "interp_term d fuel s forall_f = Inl InsufficientFuel"
proof (rule ccontr)
  assume ne: "interp_term d fuel s forall_f \<noteq> Inl InsufficientFuel"
  have "interp_term (nat_depth k) fuel s forall_f = interp_term d fuel s forall_f"
    by (rule interp_term_more_depth[OF refl ne assms(2)])
  with forall_f_no_nat_depth[OF assms(1)] ne show False by simp
qed

corollary forall_f_no_nat_depth_f_state:
  "interp_term (nat_depth k) fuel f_state forall_f = Inl InsufficientFuel"
  by (rule forall_f_no_nat_depth) (simp add: has_f_def f_state_def)

end
