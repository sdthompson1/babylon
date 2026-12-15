theory TerminationTerms
  imports TerminationBasics
begin

(* This theory proves, for each clause of interp_term, interp_term_list and
   interp_lvalue, that if the evaluations made by that clause halt, then so does
   the clause itself.

   No hypothesis on the state is required, except for CoreTm_Default, which needs that
   the datatypes are acyclic through their first constructors.

   Used in the Core termination proof (CoreTermination.thy). *)

context
  notes [simp del] = bind_const_local.simps
begin

(* ========================================================================== *)
(* Terms *)
(* ========================================================================== *)

lemma term_halts_LitBool: "term_halts s (CoreTm_LitBool b)"
  by (rule term_haltsI[where d = QZero and fuel = "Suc 0"]) simp

lemma term_halts_LitInt: "term_halts s (CoreTm_LitInt i)"
  by (rule term_haltsI[where d = QZero and fuel = "Suc 0"]) (simp split: option.splits)

lemma term_halts_Var: "term_halts s (CoreTm_Var x)"
  by (rule term_haltsI[where d = QZero and fuel = "Suc 0"]) (simp split: option.splits)

lemma term_halts_LitArray:
  assumes "terms_halt s tms"
  shows "term_halts s (CoreTm_LitArray ty tms)"
proof -
  from assms obtain d f where "interp_term_list d f s tms \<noteq> Inl InsufficientFuel"
    by (rule terms_haltE)
  then have "interp_term d (Suc f) s (CoreTm_LitArray ty tms) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule term_haltsI)
qed

lemma term_halts_Cast:
  assumes "term_halts s tm"
  shows "term_halts s (CoreTm_Cast ty tm)"
proof -
  from assms obtain d f where "interp_term d f s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_term d (Suc f) s (CoreTm_Cast ty tm) \<noteq> Inl InsufficientFuel"
    by (auto simp: Let_def split: sum.splits)
  then show ?thesis by (rule term_haltsI)
qed

lemma term_halts_Unop:
  assumes "term_halts s tm"
  shows "term_halts s (CoreTm_Unop op tm)"
proof -
  from assms obtain d f where "interp_term d f s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_term d (Suc f) s (CoreTm_Unop op tm) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule term_haltsI)
qed

lemma term_halts_Binop:
  assumes "term_halts s a" and "term_halts s b"
  shows "term_halts s (CoreTm_Binop op a b)"
proof -
  from assms(1) obtain d1 f1 where 1: "interp_term d1 f1 s a \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  from assms(2) obtain d2 f2 where 2: "interp_term d2 f2 s b \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  note u1 = term_up[OF 1 join_le(1,3)] and u2 = term_up[OF 2 join_le(2,4)]
  have "interp_term (qsup d1 d2) (Suc (max f1 f2)) s (CoreTm_Binop op a b)
          \<noteq> Inl InsufficientFuel"
    using 1 2 by (auto simp: u1 u2 split: sum.splits option.splits)
  then show ?thesis by (rule term_haltsI)
qed

(* The body is evaluated with the variable bound to the value of the
   right-hand side. *)
lemma term_halts_Let:
  assumes "term_halts s rhs" and "\<And>v. term_halts (bind_const_local x v s) body"
  shows "term_halts s (CoreTm_Let x rhs body)"
proof -
  from assms(1) obtain d1 f1 where 1: "interp_term d1 f1 s rhs \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  show ?thesis
  proof (cases "interp_term d1 f1 s rhs")
    case (Inl e)
    with 1 have "interp_term d1 (Suc f1) s (CoreTm_Let x rhs body) \<noteq> Inl InsufficientFuel"
      by simp
    then show ?thesis by (rule term_haltsI)
  next
    case (Inr v)
    from assms(2)[of v] obtain d2 f2
      where 2: "interp_term d2 f2 (bind_const_local x v s) body \<noteq> Inl InsufficientFuel"
      by (rule term_haltsE)
    note u1 = term_up[OF 1 join_le(1,3)] and u2 = term_up[OF 2 join_le(2,4)]
    have "interp_term (qsup d1 d2) (Suc (max f1 f2)) s (CoreTm_Let x rhs body)
            \<noteq> Inl InsufficientFuel"
      using 2 by (simp add: u1 u2 Inr)
    then show ?thesis by (rule term_haltsI)
  qed
qed

lemma term_halts_FunctionCall:
  assumes "call_halts s fn tys tms"
  shows "term_halts s (CoreTm_FunctionCall fn tys tms)"
proof -
  from assms obtain d f
    where "interp_function_call d f s fn tys tms \<noteq> Inl InsufficientFuel"
    by (rule call_haltsE)
  then have "interp_term d (Suc f) s (CoreTm_FunctionCall fn tys tms) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits simp del: is_pure_fun.simps)
  then show ?thesis by (rule term_haltsI)
qed

lemma term_halts_VariantCtor:
  assumes "term_halts s tm"
  shows "term_halts s (CoreTm_VariantCtor c tys tm)"
proof -
  from assms obtain d f where "interp_term d f s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_term d (Suc f) s (CoreTm_VariantCtor c tys tm) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule term_haltsI)
qed

lemma term_halts_Record:
  assumes "terms_halt s (map snd flds)"
  shows "term_halts s (CoreTm_Record flds)"
proof -
  from assms obtain d f where "interp_term_list d f s (map snd flds) \<noteq> Inl InsufficientFuel"
    by (rule terms_haltE)
  then have "interp_term d (Suc f) s (CoreTm_Record flds) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule term_haltsI)
qed

lemma term_halts_RecordProj:
  assumes "term_halts s tm"
  shows "term_halts s (CoreTm_RecordProj tm fld)"
proof -
  from assms obtain d f where "interp_term d f s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_term d (Suc f) s (CoreTm_RecordProj tm fld) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits CoreValue.splits option.splits)
  then show ?thesis by (rule term_haltsI)
qed

lemma term_halts_VariantProj:
  assumes "term_halts s tm"
  shows "term_halts s (CoreTm_VariantProj tm c)"
proof -
  from assms obtain d f where "interp_term d f s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_term d (Suc f) s (CoreTm_VariantProj tm c) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits CoreValue.splits)
  then show ?thesis by (rule term_haltsI)
qed

lemma term_halts_ArrayProj:
  assumes "term_halts s tm" and "terms_halt s idxs"
  shows "term_halts s (CoreTm_ArrayProj tm idxs)"
proof -
  from assms(1) obtain d1 f1 where 1: "interp_term d1 f1 s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  from assms(2) obtain d2 f2 where 2: "interp_term_list d2 f2 s idxs \<noteq> Inl InsufficientFuel"
    by (rule terms_haltE)
  note u1 = term_up[OF 1 join_le(1,3)] and u2 = terms_up[OF 2 join_le(2,4)]
  have "interp_term (qsup d1 d2) (Suc (max f1 f2)) s (CoreTm_ArrayProj tm idxs)
          \<noteq> Inl InsufficientFuel"
    using 1 2 by (auto simp: u1 u2 split: sum.splits CoreValue.splits option.splits)
  then show ?thesis by (rule term_haltsI)
qed

(* Whichever arm is chosen, it has an outcome. *)
lemma term_halts_Match:
  assumes "term_halts s scrut" and "\<And>arm. arm \<in> set arms \<Longrightarrow> term_halts s (snd arm)"
  shows "term_halts s (CoreTm_Match scrut arms)"
proof -
  from assms(1) obtain d1 f1 where 1: "interp_term d1 f1 s scrut \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  show ?thesis
  proof (cases "interp_term d1 f1 s scrut")
    case (Inl e)
    with 1 have "interp_term d1 (Suc f1) s (CoreTm_Match scrut arms) \<noteq> Inl InsufficientFuel"
      by simp
    then show ?thesis by (rule term_haltsI)
  next
    case (Inr v)
    note sv = Inr
    show ?thesis
    proof (cases "find_matching_arm v arms")
      case (Inl e)
      with find_matching_arm_not_fuel[of v arms] sv
      have "interp_term d1 (Suc f1) s (CoreTm_Match scrut arms) \<noteq> Inl InsufficientFuel"
        by simp
      then show ?thesis by (rule term_haltsI)
    next
      case (Inr armTm)
      from find_matching_arm_in_arms[OF Inr] assms(2) have "term_halts s armTm" by auto
      then obtain d2 f2 where 2: "interp_term d2 f2 s armTm \<noteq> Inl InsufficientFuel"
        by (rule term_haltsE)
      note u1 = term_up[OF 1 join_le(1,3)] and u2 = term_up[OF 2 join_le(2,4)]
      have "interp_term (qsup d1 d2) (Suc (max f1 f2)) s (CoreTm_Match scrut arms)
              \<noteq> Inl InsufficientFuel"
        using 2 by (simp add: u1 u2 sv Inr)
      then show ?thesis by (rule term_haltsI)
    qed
  qed
qed

lemma term_halts_Sizeof:
  assumes "term_halts s tm"
  shows "term_halts s (CoreTm_Sizeof tm)"
proof -
  from assms obtain d f where "interp_term d f s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_term d (Suc f) s (CoreTm_Sizeof tm) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits CoreValue.splits)
  then show ?thesis by (rule term_haltsI)
qed

lemma term_halts_Allocated:
  assumes "term_halts s tm"
  shows "term_halts s (CoreTm_Allocated tm)"
proof -
  from assms obtain d f where "interp_term d f s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  then have "interp_term d (Suc f) s (CoreTm_Allocated tm) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule term_haltsI)
qed

(* The body has an outcome at every value of the variable (also at the values
   outside the variable's type, which the quantifier does not look at). *)
lemma term_halts_Quantifier:
  assumes "\<And>v. term_halts (bind_const_local x v s) body"
  shows "term_halts s (CoreTm_Quantifier q x ty body)"
proof -
  have "\<forall>v. \<exists>r. term_outcome (bind_const_local x v s) body r"
    using assms by (simp add: term_halts_outcome)
  then obtain r where r: "\<And>v. term_outcome (bind_const_local x v s) body (r v)" by metis
  have "term_outcome s (CoreTm_Quantifier q x ty body)
          (eval_quantifier q (values_of_type s (apply_subst (IS_TyArgs s) ty)) r)"
    by (rule quantifier_outcomeI) (rule r)
  then show ?thesis unfolding term_halts_outcome by blast
qed

lemma term_halts_Default:
  assumes "first_ctor_acyclic (IS_DataCtors s) (IS_DataCtorsByType s)"
  shows "term_halts s (CoreTm_Default ty)"
proof -
  from default_value_has_outcome[OF assms]
  obtain f where "default_value f s (apply_subst (IS_TyArgs s) ty) \<noteq> Inl InsufficientFuel"
    by blast
  then have "interp_term QZero (Suc f) s (CoreTm_Default ty) \<noteq> Inl InsufficientFuel"
    by simp
  then show ?thesis by (rule term_haltsI)
qed


(* ========================================================================== *)
(* Term lists *)
(* ========================================================================== *)

lemma terms_halt_Nil: "terms_halt s []"
  by (rule terms_haltI[where d = QZero and fuel = "Suc 0"]) simp

lemma terms_halt_Cons:
  assumes "term_halts s tm" and "terms_halt s tms"
  shows "terms_halt s (tm # tms)"
proof -
  from assms(1) obtain d1 f1 where 1: "interp_term d1 f1 s tm \<noteq> Inl InsufficientFuel"
    by (rule term_haltsE)
  from assms(2) obtain d2 f2 where 2: "interp_term_list d2 f2 s tms \<noteq> Inl InsufficientFuel"
    by (rule terms_haltE)
  note u1 = term_up[OF 1 join_le(1,3)] and u2 = terms_up[OF 2 join_le(2,4)]
  have "interp_term_list (qsup d1 d2) (Suc (max f1 f2)) s (tm # tms) \<noteq> Inl InsufficientFuel"
    using 1 2 by (auto simp: u1 u2 split: sum.splits)
  then show ?thesis by (rule terms_haltI)
qed

lemma terms_halt_all:
  "(\<And>tm. tm \<in> set tms \<Longrightarrow> term_halts s tm) \<Longrightarrow> terms_halt s tms"
  by (induction tms) (auto intro: terms_halt_Nil terms_halt_Cons)


(* ========================================================================== *)
(* Lvalues *)
(* ========================================================================== *)

lemma lvalue_halts_Var: "lvalue_halts wr s (CoreTm_Var x)"
  by (rule lvalue_haltsI[where d = QZero and fuel = "Suc 0"]) (simp split: option.splits)

(* A term that does not have the shape of an lvalue is a TypeError. *)
lemma lvalue_halts_not_shape:
  assumes "\<not> lvalue_shape tm"
  shows "lvalue_halts wr s tm"
proof -
  have "interp_lvalue QZero (Suc 0) wr s tm \<noteq> Inl InsufficientFuel"
    unfolding interp_lvalue_not_shape[OF assms] by simp
  then show ?thesis by (rule lvalue_haltsI)
qed

lemma lvalue_halts_RecordProj:
  assumes "lvalue_halts wr s tm"
  shows "lvalue_halts wr s (CoreTm_RecordProj tm fld)"
proof -
  from assms obtain d f where "interp_lvalue d f wr s tm \<noteq> Inl InsufficientFuel"
    by (rule lvalue_haltsE)
  then have "interp_lvalue d (Suc f) wr s (CoreTm_RecordProj tm fld) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule lvalue_haltsI)
qed

lemma lvalue_halts_VariantProj:
  assumes "lvalue_halts wr s tm"
  shows "lvalue_halts wr s (CoreTm_VariantProj tm c)"
proof -
  from assms obtain d f where "interp_lvalue d f wr s tm \<noteq> Inl InsufficientFuel"
    by (rule lvalue_haltsE)
  then have "interp_lvalue d (Suc f) wr s (CoreTm_VariantProj tm c) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits)
  then show ?thesis by (rule lvalue_haltsI)
qed

lemma lvalue_halts_ArrayProj:
  assumes "lvalue_halts wr s tm" and "terms_halt s idxs"
  shows "lvalue_halts wr s (CoreTm_ArrayProj tm idxs)"
proof -
  from assms(1) obtain d1 f1 where 1: "interp_lvalue d1 f1 wr s tm \<noteq> Inl InsufficientFuel"
    by (rule lvalue_haltsE)
  from assms(2) obtain d2 f2 where 2: "interp_term_list d2 f2 s idxs \<noteq> Inl InsufficientFuel"
    by (rule terms_haltE)
  note u1 = lvalue_up[OF 1 join_le(1,3)] and u2 = terms_up[OF 2 join_le(2,4)]
  have "interp_lvalue (qsup d1 d2) (Suc (max f1 f2)) wr s (CoreTm_ArrayProj tm idxs)
          \<noteq> Inl InsufficientFuel"
    using 1 2 by (auto simp: u1 u2 split: sum.splits)
  then show ?thesis by (rule lvalue_haltsI)
qed

lemma lvalue_halts_Cast:
  assumes "lvalue_halts wr s tm"
  shows "lvalue_halts wr s (CoreTm_Cast ty tm)"
proof -
  from assms obtain d f where "interp_lvalue d f wr s tm \<noteq> Inl InsufficientFuel"
    by (rule lvalue_haltsE)
  then have "interp_lvalue d (Suc f) wr s (CoreTm_Cast ty tm) \<noteq> Inl InsufficientFuel"
    by (auto split: sum.splits CoreType.splits)
  then show ?thesis by (rule lvalue_haltsI)
qed

end

end
