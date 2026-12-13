theory NonLvalueUnallocated
  imports DeepUnallocated TypeSoundness CoreInterpLemmas
begin

(* ========================================================================== *)
(* A term that is not an lvalue is not allocated                              *)
(* ========================================================================== *)

(* In executable code (IS_Ghost state = NotGhost), a well-typed term that is
   not an lvalue evaluates to a value that is not allocated.

   The reason is the check of value positions (value_position in
   CoreInterp.thy, the place/value rules). A term that is not an lvalue is
   one of the following.
    - A form whose result, or whose every component, went through that check:
      a Let, a Match and a Default check their result; a call checks the value
      that the callee returns (call_body); a record, a constructor and an
      array literal are built from components that were checked.
    - A form whose value has nothing allocatable in it: a literal, an
      operator, a cast that is not an array cast, a Sizeof.
    - A projection or an array cast whose base is not an lvalue. Its value is
      a part of the value of the base, or the value of the base with another
      flag.
   Quantifier and Allocated have no type in executable code.

   "Not allocated" does not pass from a value to its parts by itself, so the
   induction over the last kind carries the hereditary property
   deep_unallocated (DeepUnallocated.thy). At the forms of the first kind it
   follows from "not allocated" because the value is well typed
   (value_has_type_deep_unallocated, with type_soundness for the type).

   A variable is an lvalue, a global constant included, and the theorem says
   nothing about it.

   The theory is about the interpreter and the typing only. The code
   generator uses the fact for by-value arguments that are not lvalues
   (minic/DESIGN.md, sections 3.4 and 4). *)


section \<open>The result of a call\<close>

(* A call checks the value that the body returns as a value position (R4),
   in the state of the caller. *)
lemma call_body_value_position:
  assumes "call_body run state f tys refResults valResults preCallState = Inr (state', v)"
  shows "\<exists>v'. value_position state (Inr v) = Inr v'"
  using assms
  by (auto simp: call_body_def Let_def split: sum.splits ExecResult.splits prod.splits option.splits)

lemma call_result_not_allocated:
  fixes state :: "'w InterpState"
  assumes "interp_function_call d fuel state fnName tyArgs argTms = Inr (state', v)"
    and "IS_Ghost state = NotGhost"
  shows "\<not> is_allocated (IS_ExternAlloc state) v"
proof (cases fuel)
  case 0
  with assms(1) show ?thesis by simp
next
  case (Suc n)
  show ?thesis
  proof (rule interp_function_call_InrE[OF assms(1)[unfolded Suc]])
    fix f preCallState m
    assume "call_body (interp_statement_list d n) state f
              (map (apply_subst (IS_TyArgs state)) tyArgs)
              (map_args (interp_writable_lvalue d n) state (IF_Args f) argTms)
              (map_args (interp_term d n) state (IF_Args f) argTms)
              (update_decreases_entry fnName m preCallState) = Inr (state', v)"
    from call_body_value_position[OF this] assms(2) show ?thesis
      by (auto simp: value_position_Inr_iff)
  qed
qed


section \<open>Values built from checked components\<close>

lemma make_1d_array_not_allocated:
  assumes "\<forall>v \<in> set vs. \<not> is_allocated extAlloc v"
  shows "\<not> is_allocated extAlloc (make_1d_array vs)"
proof -
  have "\<And>idx v. fmlookup (fmap_of_list (zip (map (\<lambda>i. [int i]) [0..<length vs]) vs)) idx = Some v
          \<Longrightarrow> v \<in> set vs"
    by (auto simp: fmlookup_of_list dest!: map_of_SomeD set_zip_rightD)
  with assms show ?thesis by (auto simp: list_ex_iff split: option.splits)
qed

lemma record_not_allocated:
  assumes "\<forall>v \<in> set vs. \<not> is_allocated extAlloc v"
  shows "\<not> is_allocated extAlloc (CV_Record (zip names vs))"
  using assms by (auto simp: list_ex_iff dest: set_zip_rightD)


section \<open>The theorem\<close>

theorem non_lvalue_deep_unallocated:
  assumes sm: "state_matches_env (st :: 'w InterpState) env storeTyping" and wf: "tyenv_well_formed env"
    and mode: "IS_Ghost st = NotGhost"
    and ty: "core_term_type env NotGhost tm = Some ty"
    and ev: "interp_term d fuel st tm = Inr v"
    and nl: "\<not> is_lvalue tm"
  shows "deep_unallocated (IS_ExternAlloc st) v"
proof -
  \<comment> \<open>the value of a typed term is typed\<close>
  have typed: "value_has_type env v (apply_subst (IS_TyArgs st) ty)"
    if t: "core_term_type env NotGhost tm = Some ty" and e: "interp_term d fuel st tm = Inr v"
    for tm ty fuel v
  proof -
    have "sound_term_result st env ty (interp_term d fuel st tm)"
      by (rule interp_term_sound[OF sm wf, rule_format, OF conjI[OF t mode]])
    then show ?thesis unfolding e by simp
  qed
  \<comment> \<open>so, if it is not allocated, no part of it is\<close>
  have leaf: "deep_unallocated (IS_ExternAlloc st) v"
    if t: "core_term_type env NotGhost tm = Some ty" and e: "interp_term d fuel st tm = Inr v"
      and na: "\<not> is_allocated (IS_ExternAlloc st) v"
    for tm ty fuel v
    by (rule value_has_type_deep_unallocated[OF typed[OF t e] na])
  \<comment> \<open>a value that passed the check of a value position is not allocated\<close>
  have checked: "\<not> is_allocated (IS_ExternAlloc st) v"
    if "value_position st r = Inr v" for r v
    using that mode by (simp add: value_position_Inr_iff)
  have checked_list: "\<forall>v \<in> set vs. \<not> is_allocated (IS_ExternAlloc st) v"
    if "value_position_list st r = Inr vs" for r vs
    using that mode by (simp add: value_position_list_Inr_iff)
  have main: "core_term_type env NotGhost tm = Some ty \<Longrightarrow> interp_term d fuel st tm = Inr v
              \<Longrightarrow> \<not> is_lvalue tm \<Longrightarrow> deep_unallocated (IS_ExternAlloc st) v" for tm ty fuel v
  proof (induction tm arbitrary: ty fuel v)
    case (CoreTm_LitBool b)
    from CoreTm_LitBool.prems(2) show ?case by (cases fuel) auto
  next
    case (CoreTm_LitInt i)
    from CoreTm_LitInt.prems(2) show ?case by (cases fuel) (auto split: option.splits)
  next
    case (CoreTm_LitArray ety ts)
    from CoreTm_LitArray.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_LitArray.prems(2)[unfolded fuel] obtain vals where
      vp: "value_position_list st (interp_term_list d k st ts) = Inr vals"
      and v: "v = make_1d_array vals"
      by (auto split: sum.splits simp del: make_1d_array.simps)
    have "\<not> is_allocated (IS_ExternAlloc st) v"
      unfolding v by (rule make_1d_array_not_allocated[OF checked_list[OF vp]])
    then show ?case by (rule leaf[OF CoreTm_LitArray.prems(1) CoreTm_LitArray.prems(2)])
  next
    case (CoreTm_Var x)
    from CoreTm_Var.prems(3) show ?case by simp
  next
    case (CoreTm_Cast ty0 t)
    from CoreTm_Cast.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_Cast.prems(1) obtain fromTy where ty1: "core_term_type env NotGhost t = Some fromTy"
      by (auto split: option.splits if_splits)
    show ?case
    proof (cases "is_array_type ty0")
      case True
      \<comment> \<open>an array cast of a term that is not an lvalue: the value of the base with another flag\<close>
      with CoreTm_Cast.prems(3) have nl1: "\<not> is_lvalue t" by simp
      from CoreTm_Cast.prems(2)[unfolded fuel] True obtain v1 where
        ev1: "interp_term d k st t = Inr v1" and cv: "cast_value ty0 v1 = Inr v"
        by (auto simp: Let_def split: sum.splits)
      have "deep_unallocated (IS_ExternAlloc st) v1" by (rule CoreTm_Cast.IH[OF ty1 ev1 nl1])
      then show ?thesis by (rule cast_value_deep_unallocated[OF cv])
    next
      case False
      \<comment> \<open>any other cast: the operand is in a value position\<close>
      from CoreTm_Cast.prems(2)[unfolded fuel] False obtain v1 where
        vp: "value_position st (interp_term d k st t) = Inr v1" and cv: "cast_value ty0 v1 = Inr v"
        by (auto simp: Let_def split: sum.splits)
      have "deep_unallocated (IS_ExternAlloc st) v1"
        by (rule leaf[OF ty1 value_position_InrD[OF vp] checked[OF vp]])
      then show ?thesis by (rule cast_value_deep_unallocated[OF cv])
    qed
  next
    case (CoreTm_Unop op t)
    from CoreTm_Unop.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_Unop.prems(2)[unfolded fuel] obtain v1 where "eval_unop op v1 = Inr v"
      by (auto split: sum.splits)
    then show ?case by (rule eval_unop_deep_unallocated)
  next
    case (CoreTm_Binop op t1 t2)
    from CoreTm_Binop.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_Binop.prems(2)[unfolded fuel]
    have "(\<exists>l. short_circuit op l = Some v) \<or> (\<exists>l r. eval_binop op l r = Inr v)"
      by (auto split: sum.splits option.splits)
    then show ?case
      using short_circuit_deep_unallocated[where extAlloc = "IS_ExternAlloc st"]
            eval_binop_deep_unallocated[where extAlloc = "IS_ExternAlloc st"]
      by blast
  next
    case (CoreTm_Let x t1 t2)
    from CoreTm_Let.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_Let.prems(2)[unfolded fuel] obtain v1 where
      vp: "value_position (bind_const_local x v1 st)
             (interp_term d k (bind_const_local x v1 st) t2) = Inr v"
      by (auto split: sum.splits simp del: bind_const_local.simps)
    have "\<not> is_allocated (IS_ExternAlloc st) v"
      by (rule checked[OF vp[unfolded value_position_bind_const_local]])
    then show ?case by (rule leaf[OF CoreTm_Let.prems(1) CoreTm_Let.prems(2)])
  next
    case (CoreTm_Quantifier q x qty t)
    from CoreTm_Quantifier.prems(1) show ?case by simp
  next
    case (CoreTm_FunctionCall f tys args)
    from CoreTm_FunctionCall.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_FunctionCall.prems(2)[unfolded fuel] obtain st' where
      "interp_function_call d k st f tys args = Inr (st', v)"
      by (auto split: if_splits sum.splits)
    then have "\<not> is_allocated (IS_ExternAlloc st) v" using mode by (rule call_result_not_allocated)
    then show ?case by (rule leaf[OF CoreTm_FunctionCall.prems(1) CoreTm_FunctionCall.prems(2)])
  next
    case (CoreTm_VariantCtor c tys t)
    from CoreTm_VariantCtor.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_VariantCtor.prems(2)[unfolded fuel] obtain p where
      vp: "value_position st (interp_term d k st t) = Inr p" and v: "v = CV_Variant c p"
      by (auto split: sum.splits)
    have "\<not> is_allocated (IS_ExternAlloc st) v" unfolding v using checked[OF vp] by simp
    then show ?case by (rule leaf[OF CoreTm_VariantCtor.prems(1) CoreTm_VariantCtor.prems(2)])
  next
    case (CoreTm_Record flds)
    from CoreTm_Record.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_Record.prems(2)[unfolded fuel] obtain vals where
      vp: "value_position_list st (interp_term_list d k st (map snd flds)) = Inr vals"
      and v: "v = CV_Record (zip (map fst flds) vals)"
      by (auto split: sum.splits)
    have "\<not> is_allocated (IS_ExternAlloc st) v"
      unfolding v by (rule record_not_allocated[OF checked_list[OF vp]])
    then show ?case by (rule leaf[OF CoreTm_Record.prems(1) CoreTm_Record.prems(2)])
  next
    case (CoreTm_RecordProj t f)
    \<comment> \<open>a field of the value of a base that is not an lvalue\<close>
    from CoreTm_RecordProj.prems(3) have nl1: "\<not> is_lvalue t" by simp
    from CoreTm_RecordProj.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_RecordProj.prems(1) obtain bty where ty1: "core_term_type env NotGhost t = Some bty"
      by (auto split: option.splits)
    from CoreTm_RecordProj.prems(2)[unfolded fuel] obtain fvs where
      ev1: "interp_term d k st t = Inr (CV_Record fvs)" and mo: "map_of fvs f = Some v"
      by (auto split: sum.splits CoreValue.splits option.splits)
    have "deep_unallocated (IS_ExternAlloc st) (CV_Record fvs)"
      by (rule CoreTm_RecordProj.IH[OF ty1 ev1 nl1])
    then show ?case using map_of_SomeD[OF mo] by (auto simp: list_all_iff)
  next
    case (CoreTm_VariantProj t c)
    from CoreTm_VariantProj.prems(3) have nl1: "\<not> is_lvalue t" by simp
    from CoreTm_VariantProj.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_VariantProj.prems(1) obtain bty where ty1: "core_term_type env NotGhost t = Some bty"
      by (auto split: option.splits)
    from CoreTm_VariantProj.prems(2)[unfolded fuel] obtain c' where
      ev1: "interp_term d k st t = Inr (CV_Variant c' v)"
      by (auto split: sum.splits CoreValue.splits if_splits)
    have "deep_unallocated (IS_ExternAlloc st) (CV_Variant c' v)"
      by (rule CoreTm_VariantProj.IH[OF ty1 ev1 nl1])
    then show ?case by simp
  next
    case (CoreTm_ArrayProj t idxs)
    from CoreTm_ArrayProj.prems(3) have nl1: "\<not> is_lvalue t" by simp
    from CoreTm_ArrayProj.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_ArrayProj.prems(1) obtain bty where ty1: "core_term_type env NotGhost t = Some bty"
      by (auto split: option.splits)
    from CoreTm_ArrayProj.prems(2)[unfolded fuel] obtain al sizes elems idx where
      ev1: "interp_term d k st t = Inr (CV_Array al sizes elems)" and lk: "fmlookup elems idx = Some v"
      by (auto split: sum.splits CoreValue.splits option.splits)
    have "deep_unallocated (IS_ExternAlloc st) (CV_Array al sizes elems)"
      by (rule CoreTm_ArrayProj.IH(1)[OF ty1 ev1 nl1])
    then show ?case using lk by simp
  next
    case (CoreTm_Match s arms)
    from CoreTm_Match.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_Match.prems(2)[unfolded fuel] obtain armTm where
      vp: "value_position st (interp_term d k st armTm) = Inr v"
      by (auto split: sum.splits)
    from checked[OF vp] show ?case by (rule leaf[OF CoreTm_Match.prems(1) CoreTm_Match.prems(2)])
  next
    case (CoreTm_Sizeof t)
    from CoreTm_Sizeof.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_Sizeof.prems(2)[unfolded fuel] obtain sizes where v: "v = array_size_to_value sizes"
      by (auto split: sum.splits CoreValue.splits)
    show ?case unfolding v by (rule array_size_to_value_deep_unallocated)
  next
    case (CoreTm_Allocated t)
    from CoreTm_Allocated.prems(1) show ?case by simp
  next
    case (CoreTm_Default ty0)
    from CoreTm_Default.prems(2) obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
    from CoreTm_Default.prems(2)[unfolded fuel]
    have vp: "value_position st (default_value k st (apply_subst (IS_TyArgs st) ty0)) = Inr v" by simp
    from checked[OF vp] show ?case by (rule leaf[OF CoreTm_Default.prems(1) CoreTm_Default.prems(2)])
  qed
  show ?thesis by (rule main[OF ty ev nl])
qed

(* I1: in executable code, a term that is not an lvalue is not allocated. *)
corollary non_lvalue_not_allocated:
  assumes "state_matches_env (st :: 'w InterpState) env storeTyping" and "tyenv_well_formed env"
    and "IS_Ghost st = NotGhost"
    and "core_term_type env NotGhost tm = Some ty"
    and "interp_term d fuel st tm = Inr v"
    and "\<not> is_lvalue tm"
  shows "\<not> is_allocated (IS_ExternAlloc st) v"
  by (rule deep_unallocated_not_allocated[OF non_lvalue_deep_unallocated[OF assms]])

end
