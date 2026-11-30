theory SimLower
  imports CodeGenTypingTerm
begin

(* ========================================================================== *)
(* The simulation proof: the lowering functions only add names                *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* Every lowering function threads the generator's state, and the set of
   names in use (CS_Used) only grows. Stage 5 has this as a part of
   lowered_ok, under the typing invariant cg_ok; the simulation needs it
   with no hypothesis, for a term that is lowered but not executed (the
   arms of a Match that are not taken): the names of the MiniC state are
   still in use after it. *)


section \<open>Helpers: computations that only add names\<close>

(* cg_grows m: whenever the computation m succeeds, every name in use
   before it is in use after it. The property is closed under the
   combinators of the generator monad (the rules below), so that it is
   proved for a lowering function by following the syntax of its defining
   equation. The rule for a bind gives the continuation the fact that the
   first computation succeeded, in the form in which the induction rule of
   the lowering functions states the conditions of its hypotheses. *)
definition cg_grows :: "'a CG \<Rightarrow> bool" where
  "cg_grows m = (\<forall>s r s'. m s = Inr (r, s') \<longrightarrow> used_le s s')"

lemma cg_growsI: "(\<And>s r s'. m s = Inr (r, s') \<Longrightarrow> used_le s s') \<Longrightarrow> cg_grows m"
  unfolding cg_grows_def by blast

lemma cg_growsD: "cg_grows m \<Longrightarrow> m s = Inr (r, s') \<Longrightarrow> used_le s s'"
  unfolding cg_grows_def by blast

lemma cg_grows_return: "cg_grows (cg_return x)"
  by (rule cg_growsI) simp

lemma cg_grows_fail: "cg_grows (cg_fail e)"
  by (rule cg_growsI) simp

lemma cg_grows_internal: "cg_grows (internal cg msg)"
  unfolding internal_def by (rule cg_grows_fail)

lemma cg_grows_lift: "cg_grows (cg_lift f msg opt)"
  unfolding cg_lift_def by (cases opt) (simp_all add: cg_grows_return cg_grows_fail)

lemma cg_grows_ty_of: "cg_grows (ty_of cg tm)"
  unfolding ty_of_def by (rule cg_grows_lift)

lemma cg_grows_lookup_var: "cg_grows (CodeGenTerm.lookup_var cg x)"
  unfolding CodeGenTerm.lookup_var_def by (rule cg_grows_lift)

lemma cg_grows_bind:
  assumes "cg_grows m" and "\<And>x s s'. m s = Inr (x, s') \<Longrightarrow> cg_grows (f x)"
  shows "cg_grows (cg_bind m f)"
proof (rule cg_growsI)
  fix s r s'' assume "cg_bind m f s = Inr (r, s'')"
  then obtain x s' where m: "m s = Inr (x, s')" and f: "f x s' = Inr (r, s'')"
    by (rule cg_bind_InrE)
  show "used_le s s''"
    by (rule used_le_trans[OF cg_growsD[OF assms(1) m] cg_growsD[OF assms(2)[OF m] f]])
qed

lemma cg_grows_mapM:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> cg_grows (f x)"
  shows "cg_grows (cg_mapM f xs)"
proof (rule cg_growsI)
  fix s r s' assume m: "cg_mapM f xs s = Inr (r, s')"
  show "used_le s s'"
  proof (rule cg_mapM_fresh_used_le[OF m])
    fix x st1 y st2 assume "x \<in> set xs" and "f x st1 = Inr (y, st2)"
    then show "used_le st1 st2" by (rule cg_growsD[OF assms])
  qed
qed

(* A pattern binding and a let, with the equation between the bound
   variables and the value in the orientation of the induction rule. *)
lemma cg_grows_prod:
  assumes "\<And>a b. (a, b) = p \<Longrightarrow> cg_grows (f a b)"
  shows "cg_grows (case p of (a, b) \<Rightarrow> f a b)"
  using assms[of "fst p" "snd p"] by (simp add: case_prod_beta)

lemma cg_grows_Let:
  assumes "\<And>y. y = e \<Longrightarrow> cg_grows (f y)"
  shows "cg_grows (Let e f)"
  using assms by (simp add: Let_def)

(* The case distinctions that occur in the lowering functions. *)
lemmas cg_grows_splits =
  if_split[where P = cg_grows, THEN iffD2]
  option.split[where P = cg_grows, THEN iffD2]
  list.split[where P = cg_grows, THEN iffD2]
  CoreType.split[where P = cg_grows, THEN iffD2]
  CorePattern.split[where P = cg_grows, THEN iffD2]
  CTy.split[where P = cg_grows, THEN iffD2]
  RetKind.split[where P = cg_grows, THEN iffD2]
  VarRep.split[where P = cg_grows, THEN iffD2]

lemmas cg_grows_monad =
  cg_grows_return cg_grows_fail cg_grows_internal cg_grows_lift cg_grows_ty_of cg_grows_lookup_var
  cg_grows_bind cg_grows_mapM cg_grows_prod cg_grows_Let
  cg_grows_splits conjI allI impI


section \<open>The helpers of the generator\<close>

lemma used_le_fresh_name: "fresh_name f hint s = Inr (n, s') \<Longrightarrow> used_le s s'"
  using fresh_name_Inr(2)[of f hint s n s'] by (auto simp: used_le_def)

lemma used_le_local_name: "local_name f x s = Inr (n, s') \<Longrightarrow> used_le s s'"
  using local_name_Inr(2)[of f x s n s'] by (auto simp: used_le_def)

lemma cg_grows_fresh_name: "cg_grows (fresh_name f hint)"
  by (rule cg_growsI) (rule used_le_fresh_name)

lemma cg_grows_local_name: "cg_grows (local_name f x)"
  by (rule cg_growsI) (rule used_le_local_name)

lemma cg_grows_temp_for: "cg_grows (temp_for cg hint ty)"
  unfolding temp_for_def by (intro cg_grows_monad cg_grows_fresh_name)

lemma used_le_temp_for: "temp_for cg hint ty s = Inr (r, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF cg_grows_temp_for])

lemma cg_grows_build_desc: "cg_grows (build_desc cg dimsF toTy p)"
  unfolding build_desc_def by (intro cg_grows_monad cg_grows_fresh_name)

lemma used_le_build_desc: "build_desc cg dimsF toTy p s = Inr (r, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF cg_grows_build_desc])

lemma cg_grows_cast_place: "cg_grows (cast_place cg fromTy toTy p)"
  unfolding cast_place_def by (intro cg_grows_monad cg_grows_build_desc)

lemma used_le_cast_place: "cast_place cg fromTy toTy p s = Inr (r, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF cg_grows_cast_place])

lemma cg_grows_cast_result: "cg_grows (cast_result cg fromTy toTy e)"
  unfolding cast_result_def by (intro cg_grows_monad cg_grows_cast_place)

lemma used_le_cast_result: "cast_result cg fromTy toTy e s = Inr (r, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF cg_grows_cast_result])

lemma cg_grows_lazy_addr: "cg_grows (lazy_addr cg ll)"
proof (induction cg ll rule: lazy_addr.induct)
  case (1 cg rep uu)
  show ?case by (subst lazy_addr.simps) (intro cg_grows_monad)
next
  case (2 cg ll f uv)
  show ?case by (subst lazy_addr.simps) (intro cg_grows_monad "2.IH")
next
  case (3 cg ll c uw)
  show ?case by (subst lazy_addr.simps) (intro cg_grows_monad "3.IH")
next
  case (4 cg ll vs ux)
  show ?case by (subst lazy_addr.simps) (intro cg_grows_monad "4.IH")
next
  case (5 cg ll ty)
  show ?case by (subst lazy_addr.simps) (intro cg_grows_monad cg_grows_cast_place "5.IH")
qed

lemma used_le_lazy_addr: "lazy_addr cg ll s = Inr (r, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF cg_grows_lazy_addr])

lemma cg_grows_read_rep: "cg_grows (read_rep cg rep ty)"
  unfolding read_rep_def by (intro cg_grows_monad cg_grows_lazy_addr)

lemma used_le_read_rep: "read_rep cg rep ty s = Inr (r, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF cg_grows_read_rep])

lemma cg_grows_addr_rep: "cg_grows (addr_rep cg rep)"
  unfolding addr_rep_def by (intro cg_grows_monad cg_grows_lazy_addr)

lemma used_le_addr_rep: "addr_rep cg rep s = Inr (r, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF cg_grows_addr_rep])

lemma cg_grows_match_tag: "cg_grows (match_tag cg scrutTy es)"
  unfolding match_tag_def by (intro cg_grows_monad cg_grows_fresh_name)

lemma used_le_match_tag: "match_tag cg scrutTy es s = Inr (r, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF cg_grows_match_tag])

(* The condition of an arm is computed without a new name. *)
lemma arm_cond_state: "arm_cond cg scrutTy tag pat s = Inr (r, s') \<Longrightarrow> s' = s"
  by (auto simp: arm_cond_def internal_def split: CorePattern.splits CoreType.splits if_splits)

lemma cg_grows_arm_cond: "cg_grows (arm_cond cg scrutTy tag pat)"
  by (rule cg_growsI) (auto dest: arm_cond_state)

lemmas cg_grows_intros =
  cg_grows_monad cg_grows_fresh_name cg_grows_local_name cg_grows_temp_for cg_grows_cast_place
  cg_grows_cast_result cg_grows_read_rep cg_grows_addr_rep cg_grows_match_tag cg_grows_arm_cond


section \<open>Terms, addresses and calls\<close>

(* The mutual induction over the lowering functions. In every case the
   defining equation is followed by the rules of cg_grows down to the
   recursive calls; each of these is an induction hypothesis, whose
   conditions (the computations before the call succeeded) are among the
   facts that the rules for bind, pattern bindings and case distinctions
   left in the goal. *)
theorem lower_grows:
  shows "cg_grows (lower_term cg tm)"
    and "cg_grows (lower_addr cg tm)"
    and "cg_grows (lower_call cg f tys args)"
proof (induction rule: lower_term_lower_addr_lower_call.induct)
  case 1 \<comment> \<open>lower_term: LitBool\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros)
next
  case 2 \<comment> \<open>LitInt\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros)
next
  case 3 \<comment> \<open>LitArray\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "3.IH"; assumption))
next
  case 4 \<comment> \<open>Var\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros)
next
  case 5 \<comment> \<open>Cast\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "5.IH"; assumption))
next
  case 6 \<comment> \<open>Unop\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "6.IH"; assumption))
next
  case 7 \<comment> \<open>Binop\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "7.IH"; assumption))
next
  case 8 \<comment> \<open>Let\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "8.IH"; assumption))
next
  case 9 \<comment> \<open>Quantifier\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros)
next
  case 10 \<comment> \<open>FunctionCall\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "10.IH"; assumption))
next
  case 11 \<comment> \<open>VariantCtor\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "11.IH"; assumption))
next
  case 12 \<comment> \<open>Record\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "12.IH"; assumption))
next
  case 13 \<comment> \<open>RecordProj\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "13.IH"; assumption))
next
  case 14 \<comment> \<open>VariantProj\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "14.IH"; assumption))
next
  case 15 \<comment> \<open>ArrayProj\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "15.IH"; assumption))
next
  case 16 \<comment> \<open>Match\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "16.IH"; assumption))
next
  case 17 \<comment> \<open>Sizeof\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros; (rule "17.IH"; assumption))
next
  case 18 \<comment> \<open>Allocated\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros)
next
  case 19 \<comment> \<open>Default\<close>
  show ?case by (subst lower_term.simps) (intro cg_grows_intros)
next
  case 20 \<comment> \<open>lower_addr: Var\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros)
next
  case 21 \<comment> \<open>RecordProj\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "21.IH"; assumption))
next
  case 22 \<comment> \<open>VariantProj\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "22.IH"; assumption))
next
  case 23 \<comment> \<open>ArrayProj\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "23.IH"; assumption))
next
  case 24 \<comment> \<open>Cast\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "24.IH"; assumption))
next
  case 25 \<comment> \<open>LitBool\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "25.IH"; assumption))
next
  case 26 \<comment> \<open>LitInt\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "26.IH"; assumption))
next
  case 27 \<comment> \<open>LitArray\<close>
  show ?case by (subst lower_addr.simps) (rule "27.IH")
next
  case 28 \<comment> \<open>Unop\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "28.IH"; assumption))
next
  case 29 \<comment> \<open>Binop\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "29.IH"; assumption))
next
  case 30 \<comment> \<open>Let\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "30.IH"; assumption))
next
  case 31 \<comment> \<open>Quantifier\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros)
next
  case 32 \<comment> \<open>FunctionCall\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "32.IH"; assumption))
next
  case 33 \<comment> \<open>VariantCtor\<close>
  show ?case by (subst lower_addr.simps) (rule "33.IH")
next
  case 34 \<comment> \<open>Record\<close>
  show ?case by (subst lower_addr.simps) (rule "34.IH")
next
  case 35 \<comment> \<open>Match\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "35.IH"; assumption))
next
  case 36 \<comment> \<open>Sizeof\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "36.IH"; assumption))
next
  case 37 \<comment> \<open>Allocated\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros)
next
  case 38 \<comment> \<open>Default\<close>
  show ?case by (subst lower_addr.simps) (intro cg_grows_intros; (rule "38.IH"; assumption))
next
  case 39 \<comment> \<open>lower_call\<close>
  show ?case by (subst lower_call.simps) (intro cg_grows_intros; (rule "39.IH"; assumption))
qed

theorem lower_used_le:
  shows "lower_term cg tm s = Inr (r, s') \<Longrightarrow> used_le s s'"
    and "lower_addr cg tm s = Inr (r, s') \<Longrightarrow> used_le s s'"
    and "lower_call cg f tys args s = Inr (rc, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF lower_grows(1)], assumption,
      rule cg_growsD[OF lower_grows(2)], assumption,
      rule cg_growsD[OF lower_grows(3)], assumption)

(* A list of terms lowered one after the other. *)
lemma used_le_lower_terms: "cg_mapM (lower_term cg) tms s = Inr (rs, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF cg_grows_mapM[OF lower_grows(1)]])

end
