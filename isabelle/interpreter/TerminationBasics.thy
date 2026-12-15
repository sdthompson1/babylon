theory TerminationBasics
  imports CoreInterpQuantifier CoreInterpPreservation DecreasesTableOrder
          DefaultValueOutcome "../core/LoopsDecrease"
begin

(* The hypothesis of the termination theorem (termination_conditions), and
   what the proof of the theorem (CoreTermination.thy) is built from:
    - "the interpreter has an outcome at ...", for each of its six functions
      (term_halts and its companions), and the fact that a result that is not
      InsufficientFuel stays the same at every greater depth and fuel;
    - the helper functions of the interpreter never return InsufficientFuel;
    - the states that have the function table and the constructor tables of a
      given state, and a given table of decreases-entries (at_table). *)


(* ========================================================================== *)
(* The hypothesis *)
(* ========================================================================== *)

(* Every function of the state has a decreases-term, every loop that can run
   in a function body has one, and the datatypes are acyclic through their
   first constructor. Under these conditions every term, statement and call
   has an outcome (core_termination, CoreTermination.thy). Nothing is asked of
   IS_Decreases. *)
definition termination_conditions :: "'w InterpState \<Rightarrow> bool" where
  "termination_conditions state \<longleftrightarrow>
      (\<forall>name f. fmlookup (IS_Functions state) name = Some f \<longrightarrow>
           IF_Decreases f \<noteq> None
         \<and> (\<forall>body. IF_Body f = Inl body \<longrightarrow> stmts_loops_decrease body))
    \<and> first_ctor_acyclic (IS_DataCtors state) (IS_DataCtorsByType state)"

lemma termination_conditions_decreases:
  assumes "termination_conditions state" and "fmlookup (IS_Functions state) name = Some f"
  obtains tm where "IF_Decreases f = Some tm"
  using assms unfolding termination_conditions_def by blast

lemma termination_conditions_body:
  assumes "termination_conditions state" and "fmlookup (IS_Functions state) name = Some f"
    and "IF_Body f = Inl body"
  shows "stmts_loops_decrease body"
  using assms unfolding termination_conditions_def by blast

lemma termination_conditions_acyclic:
  "termination_conditions state
     \<Longrightarrow> first_ctor_acyclic (IS_DataCtors state) (IS_DataCtorsByType state)"
  unfolding termination_conditions_def by blast

(* The condition reads the function table and the two constructor tables only. *)
lemma termination_conditions_cong:
  assumes "IS_Functions state' = IS_Functions state"
    and "IS_DataCtors state' = IS_DataCtors state"
    and "IS_DataCtorsByType state' = IS_DataCtorsByType state"
  shows "termination_conditions state' = termination_conditions state"
  unfolding termination_conditions_def assms ..


(* ========================================================================== *)
(* The states at a table of decreases-entries *)
(* ========================================================================== *)

(* The state s has the function table and the constructor tables of s0, and
   the decreases-entries M. Everything that the interpreter does to a state
   keeps the three tables. *)
definition at_table ::
    "'w InterpState \<Rightarrow> (string, DecreasesEntry) fmap \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "at_table s0 M s \<longleftrightarrow>
     IS_Functions s = IS_Functions s0 \<and> IS_DataCtors s = IS_DataCtors s0
   \<and> IS_DataCtorsByType s = IS_DataCtorsByType s0 \<and> IS_Decreases s = M"

lemma at_table_refl: "at_table s (IS_Decreases s) s"
  by (simp add: at_table_def)

lemma at_tableD:
  assumes "at_table s0 M s"
  shows "IS_Functions s = IS_Functions s0" and "IS_DataCtors s = IS_DataCtors s0"
    and "IS_DataCtorsByType s = IS_DataCtorsByType s0" and "IS_Decreases s = M"
  using assms by (simp_all add: at_table_def)

lemma at_table_termination_conditions:
  "at_table s0 M s \<Longrightarrow> termination_conditions s0 \<Longrightarrow> termination_conditions s"
  by (simp add: at_table_def termination_conditions_cong[of s s0])

(* A state with the static parts of a state at M is at M. *)
lemma at_table_static:
  "at_table s0 M s \<Longrightarrow> static_parts_eq s s' \<Longrightarrow> at_table s0 M s'"
  by (simp add: at_table_def static_parts_eq_def)

lemma at_table_mode [simp]: "at_table s0 M (s \<lparr> IS_Ghost := g \<rparr>) = at_table s0 M s"
  by (simp add: at_table_def)

lemma at_table_store [simp]: "at_table s0 M (s \<lparr> IS_Store := st \<rparr>) = at_table s0 M s"
  by (simp add: at_table_def)

lemma at_table_bind_const_local [simp]:
  "at_table s0 M (bind_const_local x v s) = at_table s0 M s"
  by (simp add: at_table_def Let_def)

lemma at_table_bind_mutable_local [simp]:
  "at_table s0 M (bind_mutable_local x v s) = at_table s0 M s"
  by (simp add: at_table_def Let_def)

lemma at_table_bind_ref [simp]:
  "at_table s0 M (bind_ref x ap s) = at_table s0 M s"
  by (simp add: at_table_def)

(* Leaving a scope that was entered in the mode g. *)
lemma at_table_restore_scope:
  assumes "at_table s0 M s" and "static_parts_eq (s \<lparr> IS_Ghost := g \<rparr>) s'"
  shows "at_table s0 M (restore_scope s s')"
  using assms by (simp add: at_table_def static_parts_eq_def)

(* The state of a call statement after its call, with the mode put back. *)
lemma at_table_reset_ghost:
  assumes "at_table s0 M s" and "static_parts_eq (s \<lparr> IS_Ghost := g \<rparr>) s'"
  shows "at_table s0 M (s' \<lparr> IS_Ghost := g' \<rparr>)"
  using assms by (simp add: at_table_def static_parts_eq_def)

(* Another table: the state with its decreases-entries replaced. *)
lemma at_table_decreases:
  "at_table s0 M s \<Longrightarrow> at_table s0 M' (s \<lparr> IS_Decreases := M' \<rparr>)"
  by (simp add: at_table_def)

lemma at_table_process_one_arg:
  fixes s :: "'w InterpState"
  assumes "process_one_arg x (Inr s) = Inr s'"
  shows "at_table s0 M s' = at_table s0 M s"
proof -
  obtain name vr g r v where x: "x = ((name, vr, g), r, v)" by (cases x) auto
  show ?thesis
    using assms unfolding x
    by (cases vr; cases r; cases v) (auto simp del: bind_const_local.simps bind_ref.simps)
qed

lemma at_table_fold_process_one_arg:
  "fold process_one_arg xs (Inr s) = Inr s' \<Longrightarrow> at_table s0 M s' = at_table s0 M s"
proof (induction xs arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "process_one_arg x (Inr s)")
    case (Inl err)
    with Cons.prems show ?thesis by (simp add: fold_process_one_arg_error)
  next
    case (Inr s1)
    with Cons.prems have "fold process_one_arg xs (Inr s1) = Inr s'" by simp
    from Cons.IH[OF this] at_table_process_one_arg[OF Inr] show ?thesis by simp
  qed
qed


(* ========================================================================== *)
(* Having an outcome *)
(* ========================================================================== *)

(* The interpreter has an outcome: at some depth and fuel its result is not
   InsufficientFuel. One predicate for each of its six functions. *)
definition term_halts :: "'w InterpState \<Rightarrow> CoreTerm \<Rightarrow> bool" where
  "term_halts s tm \<longleftrightarrow> (\<exists>d fuel. interp_term d fuel s tm \<noteq> Inl InsufficientFuel)"

definition terms_halt :: "'w InterpState \<Rightarrow> CoreTerm list \<Rightarrow> bool" where
  "terms_halt s tms \<longleftrightarrow> (\<exists>d fuel. interp_term_list d fuel s tms \<noteq> Inl InsufficientFuel)"

definition lvalue_halts :: "bool \<Rightarrow> 'w InterpState \<Rightarrow> CoreTerm \<Rightarrow> bool" where
  "lvalue_halts wr s tm \<longleftrightarrow> (\<exists>d fuel. interp_lvalue d fuel wr s tm \<noteq> Inl InsufficientFuel)"

definition stmt_halts :: "'w InterpState \<Rightarrow> CoreStatement \<Rightarrow> bool" where
  "stmt_halts s stmt \<longleftrightarrow> (\<exists>d fuel. interp_statement d fuel s stmt \<noteq> Inl InsufficientFuel)"

definition stmts_halt :: "'w InterpState \<Rightarrow> CoreStatement list \<Rightarrow> bool" where
  "stmts_halt s stmts \<longleftrightarrow>
     (\<exists>d fuel. interp_statement_list d fuel s stmts \<noteq> Inl InsufficientFuel)"

definition call_halts ::
    "'w InterpState \<Rightarrow> string \<Rightarrow> CoreType list \<Rightarrow> CoreTerm list \<Rightarrow> bool" where
  "call_halts s fn tys tms \<longleftrightarrow>
     (\<exists>d fuel. interp_function_call d fuel s fn tys tms \<noteq> Inl InsufficientFuel)"

lemma term_haltsI: "interp_term d fuel s tm \<noteq> Inl InsufficientFuel \<Longrightarrow> term_halts s tm"
  unfolding term_halts_def by blast

lemma terms_haltI: "interp_term_list d fuel s tms \<noteq> Inl InsufficientFuel \<Longrightarrow> terms_halt s tms"
  unfolding terms_halt_def by blast

lemma lvalue_haltsI:
  "interp_lvalue d fuel wr s tm \<noteq> Inl InsufficientFuel \<Longrightarrow> lvalue_halts wr s tm"
  unfolding lvalue_halts_def by blast

lemma stmt_haltsI: "interp_statement d fuel s stmt \<noteq> Inl InsufficientFuel \<Longrightarrow> stmt_halts s stmt"
  unfolding stmt_halts_def by blast

lemma stmts_haltI:
  "interp_statement_list d fuel s stmts \<noteq> Inl InsufficientFuel \<Longrightarrow> stmts_halt s stmts"
  unfolding stmts_halt_def by blast

lemma call_haltsI:
  "interp_function_call d fuel s fn tys tms \<noteq> Inl InsufficientFuel \<Longrightarrow> call_halts s fn tys tms"
  unfolding call_halts_def by blast

lemma term_haltsE:
  assumes "term_halts s tm"
  obtains d fuel where "interp_term d fuel s tm \<noteq> Inl InsufficientFuel"
  using assms unfolding term_halts_def by blast

lemma terms_haltE:
  assumes "terms_halt s tms"
  obtains d fuel where "interp_term_list d fuel s tms \<noteq> Inl InsufficientFuel"
  using assms unfolding terms_halt_def by blast

lemma lvalue_haltsE:
  assumes "lvalue_halts wr s tm"
  obtains d fuel where "interp_lvalue d fuel wr s tm \<noteq> Inl InsufficientFuel"
  using assms unfolding lvalue_halts_def by blast

lemma stmt_haltsE:
  assumes "stmt_halts s stmt"
  obtains d fuel where "interp_statement d fuel s stmt \<noteq> Inl InsufficientFuel"
  using assms unfolding stmt_halts_def by blast

lemma stmts_haltE:
  assumes "stmts_halt s stmts"
  obtains d fuel where "interp_statement_list d fuel s stmts \<noteq> Inl InsufficientFuel"
  using assms unfolding stmts_halt_def by blast

lemma call_haltsE:
  assumes "call_halts s fn tys tms"
  obtains d fuel where "interp_function_call d fuel s fn tys tms \<noteq> Inl InsufficientFuel"
  using assms unfolding call_halts_def by blast

lemma term_halts_outcome: "term_halts s tm \<longleftrightarrow> (\<exists>r. term_outcome s tm r)"
  unfolding term_halts_def term_outcome_def by blast

lemma stmt_halts_outcome: "stmt_halts s stmt \<longleftrightarrow> (\<exists>r. statement_outcome s stmt r)"
  unfolding stmt_halts_def statement_outcome_def by blast


(* ========================================================================== *)
(* A result that is not InsufficientFuel stays, at greater depth and fuel *)
(* ========================================================================== *)

lemma term_up:
  assumes "interp_term d f s tm \<noteq> Inl InsufficientFuel" and "d \<le> d'" and "f \<le> f'"
  shows "interp_term d' f' s tm = interp_term d f s tm"
  by (rule interp_term_more_depth_fuel[OF refl assms])

lemma terms_up:
  assumes "interp_term_list d f s tms \<noteq> Inl InsufficientFuel" and "d \<le> d'" and "f \<le> f'"
  shows "interp_term_list d' f' s tms = interp_term_list d f s tms"
proof -
  have a: "interp_term_list d' f s tms = interp_term_list d f s tms"
    using interp_term_list_depth_mono[OF assms(1)] assms(2) by blast
  with assms(1) have "interp_term_list d' f s tms \<noteq> Inl InsufficientFuel" by simp
  from interp_term_list_fuel_mono[OF this] assms(3) a show ?thesis by simp
qed

lemma lvalue_up:
  assumes "interp_lvalue d f wr s tm \<noteq> Inl InsufficientFuel" and "d \<le> d'" and "f \<le> f'"
  shows "interp_lvalue d' f' wr s tm = interp_lvalue d f wr s tm"
proof -
  have a: "interp_lvalue d' f wr s tm = interp_lvalue d f wr s tm"
    using interp_lvalue_depth_mono[OF assms(1)] assms(2) by blast
  with assms(1) have "interp_lvalue d' f wr s tm \<noteq> Inl InsufficientFuel" by simp
  from interp_lvalue_fuel_mono[OF this] assms(3) a show ?thesis by simp
qed

lemma stmt_up:
  assumes "interp_statement d f s stmt \<noteq> Inl InsufficientFuel" and "d \<le> d'" and "f \<le> f'"
  shows "interp_statement d' f' s stmt = interp_statement d f s stmt"
  by (rule interp_statement_more_depth_fuel[OF refl assms])

lemma stmts_up:
  assumes "interp_statement_list d f s stmts \<noteq> Inl InsufficientFuel" and "d \<le> d'" and "f \<le> f'"
  shows "interp_statement_list d' f' s stmts = interp_statement_list d f s stmts"
  by (rule interp_statement_list_more_depth_fuel[OF refl assms])

lemma call_up:
  assumes "interp_function_call d f s fn tys tms \<noteq> Inl InsufficientFuel"
    and "d \<le> d'" and "f \<le> f'"
  shows "interp_function_call d' f' s fn tys tms = interp_function_call d f s fn tys tms"
  by (rule interp_function_call_more_depth_fuel[OF refl assms])

(* The upper bound of two depths and two fuels, in the form the proofs use. *)
lemma join_le:
  "d1 \<le> qsup d1 d2" "d2 \<le> qsup d1 d2" "(f1 :: nat) \<le> max f1 f2" "f2 \<le> max f1 f2"
  by (simp_all add: qsup_ge1 qsup_ge2)


(* ========================================================================== *)
(* The helper functions never return InsufficientFuel *)
(* ========================================================================== *)

lemma get_value_at_path_not_fuel [simp]:
  "get_value_at_path v path \<noteq> Inl InsufficientFuel"
  by (induction v path rule: get_value_at_path.induct) (auto split: option.splits)

lemma update_value_at_path_not_fuel [simp]:
  "update_value_at_path v path new \<noteq> Inl InsufficientFuel"
  by (induction v path new rule: update_value_at_path.induct)
     (auto split: option.splits sum.splits CoreValue.splits)

lemma cast_value_not_fuel [simp]: "cast_value ty v \<noteq> Inl InsufficientFuel"
  by (cases "(ty, v)" rule: cast_value.cases) auto

lemma apply_cast_opt_not_fuel [simp]: "apply_cast_opt castOpt v \<noteq> Inl InsufficientFuel"
  by (cases castOpt) auto

lemma eval_unop_not_fuel [simp]: "eval_unop op v \<noteq> Inl InsufficientFuel"
  by (cases op; cases v) auto

lemma generic_finite_int_binop_not_fuel [simp]:
  "generic_finite_int_binop f v1 v2 \<noteq> Inl InsufficientFuel"
  by (cases "(f, v1, v2)" rule: generic_finite_int_binop.cases) (auto simp: Let_def)

lemma generic_finite_int_cmp_binop_not_fuel [simp]:
  "generic_finite_int_cmp_binop f v1 v2 \<noteq> Inl InsufficientFuel"
  by (cases "(f, v1, v2)" rule: generic_finite_int_cmp_binop.cases) auto

lemma generic_integer_binop_not_fuel [simp]:
  "generic_integer_binop f v1 v2 \<noteq> Inl InsufficientFuel"
  by (cases "(f, v1, v2)" rule: generic_integer_binop.cases) auto

lemma generic_numeric_binop_not_fuel [simp]:
  "generic_numeric_binop fi fr v1 v2 \<noteq> Inl InsufficientFuel"
  by (cases "(fi, fr, v1, v2)" rule: generic_numeric_binop.cases) auto

lemma generic_numeric_cmp_binop_not_fuel [simp]:
  "generic_numeric_cmp_binop fi fr v1 v2 \<noteq> Inl InsufficientFuel"
  by (cases "(fi, fr, v1, v2)" rule: generic_numeric_cmp_binop.cases) auto

lemma generic_bool_binop_not_fuel [simp]:
  "generic_bool_binop f v1 v2 \<noteq> Inl InsufficientFuel"
  by (cases "(f, v1, v2)" rule: generic_bool_binop.cases) auto

lemma eval_binop_not_fuel [simp]: "eval_binop op v1 v2 \<noteq> Inl InsufficientFuel"
  by (cases op) (auto split: sum.splits)

lemma interpret_index_vals_not_fuel [simp]:
  "interpret_index_vals vs \<noteq> Inl InsufficientFuel"
  by (induction vs rule: interpret_index_vals.induct) (auto split: sum.splits)

lemma find_matching_arm_not_fuel [simp]:
  "find_matching_arm v arms \<noteq> Inl InsufficientFuel"
  by (induction v arms rule: find_matching_arm.induct) auto

lemma perform_swap_not_fuel [simp]: "perform_swap s lv1 lv2 \<noteq> Inl InsufficientFuel"
  by (cases lv1; cases lv2) (auto simp: Let_def split: sum.splits)

lemma apply_ref_updates_not_fuel [simp]:
  "apply_ref_updates s lvs vs \<noteq> Inl InsufficientFuel"
  by (induction s lvs vs rule: apply_ref_updates.induct) (auto simp: Let_def split: sum.splits)

lemma conditions_error_not_fuel [simp]: "conditions_error vals \<noteq> Some InsufficientFuel"
  by (simp add: conditions_error_def)

lemma decreases_value_error_not_fuel [simp]:
  "decreases_value_error v \<noteq> Some InsufficientFuel"
  "decreases_fields_error flds \<noteq> Some InsufficientFuel"
  by (induction v and flds rule: decreases_value_error_decreases_fields_error.induct)
     (auto split: option.splits)

lemma decreases_error_not_fuel [simp]:
  "decreases_error entry newVal \<noteq> Some InsufficientFuel"
  using decreases_error_SomeD[of entry newVal InsufficientFuel] by auto

(* Binding the arguments is out of fuel only if the evaluation of one of them
   was. *)
lemma process_one_arg_not_fuel:
  assumes "fst (snd x) \<noteq> Inl InsufficientFuel" and "snd (snd x) \<noteq> Inl InsufficientFuel"
    and "acc \<noteq> Inl InsufficientFuel"
  shows "process_one_arg x acc \<noteq> Inl InsufficientFuel"
  using assms by (cases "(x, acc)" rule: process_one_arg.cases) auto

lemma fold_process_one_arg_not_fuel:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> fst (snd x) \<noteq> Inl InsufficientFuel
                               \<and> snd (snd x) \<noteq> Inl InsufficientFuel"
    and "acc \<noteq> Inl InsufficientFuel"
  shows "fold process_one_arg xs acc \<noteq> Inl InsufficientFuel"
  using assms
proof (induction xs arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have "process_one_arg x acc \<noteq> Inl InsufficientFuel"
    by (rule process_one_arg_not_fuel) (use Cons.prems in auto)
  with Cons show ?case by simp
qed

end
