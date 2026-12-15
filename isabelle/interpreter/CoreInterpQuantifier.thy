theory CoreInterpQuantifier
  imports CoreInterpFuelMono
begin

(* This theory confirms that the interpreter's semantics for Quantifier terms and
   Obtain statements has the properties we expect:
    - a Quantifier or Obtain has an outcome exactly when its body does;
    - the outcome is then eval_quantifier or choose_witness of the outcomes of the
      instances.

   Here, "has an outcome" means that there exists some fuel and depth for which
   the interpreter's result is not InsufficientFuel.

   No hypotheses about typing, recursion or the functions of the state are needed
   for the above.

   Whether the body (or any term or statement) has an outcome at all is another
   matter: see core_termination, CoreTermination.thy. *)


(* ========================================================================== *)
(* Outcomes *)
(* ========================================================================== *)

(* "The term (statement) has the outcome r in the state": the interpreter
   returns r at some depth and fuel, and r is not InsufficientFuel. *)
definition term_outcome ::
    "'w InterpState \<Rightarrow> CoreTerm \<Rightarrow> InterpError + CoreValue \<Rightarrow> bool" where
  "term_outcome state tm r \<longleftrightarrow>
     r \<noteq> Inl InsufficientFuel \<and> (\<exists>d fuel. interp_term d fuel state tm = r)"

definition statement_outcome ::
    "'w InterpState \<Rightarrow> CoreStatement \<Rightarrow> InterpError + 'w ExecResult \<Rightarrow> bool" where
  "statement_outcome state stmt r \<longleftrightarrow>
     r \<noteq> Inl InsufficientFuel \<and> (\<exists>d fuel. interp_statement d fuel state stmt = r)"

lemma term_outcomeI:
  "interp_term d fuel state tm = r \<Longrightarrow> r \<noteq> Inl InsufficientFuel \<Longrightarrow> term_outcome state tm r"
  unfolding term_outcome_def by blast

lemma statement_outcomeI:
  "interp_statement d fuel state stmt = r \<Longrightarrow> r \<noteq> Inl InsufficientFuel
     \<Longrightarrow> statement_outcome state stmt r"
  unfolding statement_outcome_def by blast

lemma term_outcome_not_fuel [simp]: "\<not> term_outcome state tm (Inl InsufficientFuel)"
  unfolding term_outcome_def by simp

lemma statement_outcome_not_fuel [simp]:
  "\<not> statement_outcome state stmt (Inl InsufficientFuel)"
  unfolding statement_outcome_def by simp

(* A term or a statement has at most one outcome. *)
lemma term_outcome_unique:
  assumes "term_outcome state tm r1" and "term_outcome state tm r2"
  shows "r1 = r2"
proof -
  from assms(1) obtain d1 f1 where a: "interp_term d1 f1 state tm = r1"
    and a_ne: "r1 \<noteq> Inl InsufficientFuel"
    unfolding term_outcome_def by blast
  from assms(2) obtain d2 f2 where b: "interp_term d2 f2 state tm = r2"
    and b_ne: "r2 \<noteq> Inl InsufficientFuel"
    unfolding term_outcome_def by blast
  show ?thesis by (rule interp_term_unique[OF a a_ne b b_ne])
qed

lemma statement_outcome_unique:
  assumes "statement_outcome state stmt r1" and "statement_outcome state stmt r2"
  shows "r1 = r2"
proof -
  from assms(1) obtain d1 f1 where a: "interp_statement d1 f1 state stmt = r1"
    and a_ne: "r1 \<noteq> Inl InsufficientFuel"
    unfolding statement_outcome_def by blast
  from assms(2) obtain d2 f2 where b: "interp_statement d2 f2 state stmt = r2"
    and b_ne: "r2 \<noteq> Inl InsufficientFuel"
    unfolding statement_outcome_def by blast
  show ?thesis by (rule interp_statement_unique[OF a a_ne b b_ne])
qed


(* ========================================================================== *)
(* The instances *)
(* ========================================================================== *)

(* If the term has the outcome r, the converged result at a depth where it has
   an outcome is r. *)
lemma converged_outcome:
  assumes run: "interp_term d fuel state tm = r" and ne: "r \<noteq> Inl InsufficientFuel"
  shows "converged (\<lambda>m. interp_term d m state tm) = r"
proof -
  let ?f = "\<lambda>m. interp_term d m state tm"
  have ex: "\<exists>m. ?f m \<noteq> Inl InsufficientFuel"
    using run ne by blast
  have least: "?f (LEAST m. ?f m \<noteq> Inl InsufficientFuel) \<noteq> Inl InsufficientFuel"
    using ex by (rule LeastI_ex)
  have "?f (LEAST m. ?f m \<noteq> Inl InsufficientFuel) = r"
    by (rule interp_term_unique[OF refl least run ne])
  thus ?thesis using ex by (simp add: converged_def)
qed

(* Conversely, a converged result that is not InsufficientFuel is an outcome. *)
lemma converged_term_outcome:
  assumes "converged (\<lambda>m. interp_term d m state tm) \<noteq> Inl InsufficientFuel"
  shows "term_outcome state tm (converged (\<lambda>m. interp_term d m state tm))"
proof -
  let ?f = "\<lambda>m. interp_term d m state tm"
  have ex: "\<exists>m. ?f m \<noteq> Inl InsufficientFuel"
    using assms by (auto simp: converged_def split: if_splits)
  hence "converged ?f = ?f (LEAST m. ?f m \<noteq> Inl InsufficientFuel)"
    by (simp add: converged_def)
  thus ?thesis using assms unfolding term_outcome_def by metis
qed

(* A family of depths at which every instance of a body has its outcome. *)
lemma instance_depths:
  assumes "\<And>v. v \<in> vals \<Longrightarrow> term_outcome (st v) tm (r v)"
  shows "\<exists>df. \<forall>v \<in> vals. converged (\<lambda>m. interp_term (df v) m (st v) tm) = r v"
proof -
  have "\<forall>v \<in> vals. \<exists>d. converged (\<lambda>m. interp_term d m (st v) tm) = r v"
  proof
    fix v assume "v \<in> vals"
    from assms[OF this] obtain d fuel where run: "interp_term d fuel (st v) tm = r v"
      and ne: "r v \<noteq> Inl InsufficientFuel"
      unfolding term_outcome_def by blast
    from converged_outcome[OF run ne]
    show "\<exists>d. converged (\<lambda>m. interp_term d m (st v) tm) = r v" ..
  qed
  thus ?thesis by (rule bchoice)
qed

(* eval_quantifier and choose_witness read the instances at the values of the
   domain only, and are out of fuel only if an instance is. *)
lemma instances_error_cong:
  assumes "\<And>v. v \<in> vals \<Longrightarrow> r v = r' v"
  shows "instances_error vals r = instances_error vals r'"
  unfolding instances_error_def using assms by (simp cong: if_cong)

lemma eval_quantifier_cong:
  assumes "\<And>v. v \<in> vals \<Longrightarrow> r v = r' v"
  shows "eval_quantifier quant vals r = eval_quantifier quant vals r'"
proof -
  have ie: "instances_error vals r = instances_error vals r'"
    by (rule instances_error_cong) (rule assms)
  have all: "(\<forall>v \<in> vals. r v = Inr (CV_Bool True)) = (\<forall>v \<in> vals. r' v = Inr (CV_Bool True))"
    using assms by simp
  have ex: "(\<exists>v \<in> vals. r v = Inr (CV_Bool True)) = (\<exists>v \<in> vals. r' v = Inr (CV_Bool True))"
    using assms by simp
  show ?thesis
    unfolding eval_quantifier_def ie all ex by (rule refl)
qed

lemma choose_witness_cong:
  assumes "\<And>v. v \<in> vals \<Longrightarrow> r v = r' v"
  shows "choose_witness loc vals r = choose_witness loc vals r'"
proof -
  have ie: "instances_error vals r = instances_error vals r'"
    by (rule instances_error_cong) (rule assms)
  have some: "(SOME (l, v). l = loc \<and> v \<in> vals \<and> r v = Inr (CV_Bool True))
                = (SOME (l, v). l = loc \<and> v \<in> vals \<and> r' v = Inr (CV_Bool True))"
    using assms by (simp cong: conj_cong)
  have ex: "(\<exists>v \<in> vals. r v = Inr (CV_Bool True)) = (\<exists>v \<in> vals. r' v = Inr (CV_Bool True))"
    using assms by simp
  show ?thesis
    unfolding choose_witness_def ie some ex by (rule refl)
qed

lemma instances_error_fuel_iff:
  "instances_error vals r = Some InsufficientFuel
     \<longleftrightarrow> (\<exists>v \<in> vals. r v = Inl InsufficientFuel)"
  by (auto simp: instances_error_def)

lemma eval_quantifier_fuel_iff:
  "eval_quantifier quant vals r = Inl InsufficientFuel
     \<longleftrightarrow> (\<exists>v \<in> vals. r v = Inl InsufficientFuel)"
  unfolding eval_quantifier_def instances_error_fuel_iff[symmetric]
  by (simp split: option.splits)

lemma choose_witness_fuel_iff:
  "choose_witness loc vals r = Inl InsufficientFuel
     \<longleftrightarrow> (\<exists>v \<in> vals. r v = Inl InsufficientFuel)"
  unfolding choose_witness_def instances_error_fuel_iff[symmetric]
  by (simp split: option.splits)


(* ========================================================================== *)
(* eval_quantifier, by the outcomes of the instances *)
(* ========================================================================== *)

lemma instances_error_None_iff:
  "instances_error vals r = None \<longleftrightarrow> (\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b))"
proof
  assume none: "instances_error vals r = None"
  show "\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)"
  proof
    fix v assume v: "v \<in> vals"
    show "\<exists>b. r v = Inr (CV_Bool b)"
    proof (cases "r v")
      case (Inl e)
      with none v show ?thesis
        by (cases e) (auto simp: instances_error_def split: if_splits)
    next
      case (Inr w)
      with none v show ?thesis
        by (auto simp: instances_error_def split: if_splits)
    qed
  qed
next
  assume "\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)"
  thus "instances_error vals r = None"
    by (fastforce simp: instances_error_def)
qed

lemma eval_quantifier_forall_True_iff:
  "eval_quantifier Quant_Forall vals r = Inr (CV_Bool True)
     \<longleftrightarrow> (\<forall>v \<in> vals. r v = Inr (CV_Bool True))"
proof
  assume "eval_quantifier Quant_Forall vals r = Inr (CV_Bool True)"
  thus "\<forall>v \<in> vals. r v = Inr (CV_Bool True)"
    by (simp add: eval_quantifier_def split: option.splits)
next
  assume all: "\<forall>v \<in> vals. r v = Inr (CV_Bool True)"
  hence "instances_error vals r = None"
    unfolding instances_error_None_iff by blast
  thus "eval_quantifier Quant_Forall vals r = Inr (CV_Bool True)"
    using all by (simp add: eval_quantifier_def)
qed

lemma eval_quantifier_forall_False_iff:
  "eval_quantifier Quant_Forall vals r = Inr (CV_Bool False)
     \<longleftrightarrow> (\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)) \<and> (\<exists>v \<in> vals. r v = Inr (CV_Bool False))"
proof
  assume ev: "eval_quantifier Quant_Forall vals r = Inr (CV_Bool False)"
  hence none: "instances_error vals r = None"
    and nall: "\<not> (\<forall>v \<in> vals. r v = Inr (CV_Bool True))"
    by (simp_all add: eval_quantifier_def split: option.splits)
  from none have bools: "\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)"
    unfolding instances_error_None_iff .
  from nall obtain v where v: "v \<in> vals" and "r v \<noteq> Inr (CV_Bool True)" by blast
  with bools have "r v = Inr (CV_Bool False)" by (metis (full_types))
  with bools v show "(\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)) \<and> (\<exists>v \<in> vals. r v = Inr (CV_Bool False))"
    by blast
next
  assume a: "(\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)) \<and> (\<exists>v \<in> vals. r v = Inr (CV_Bool False))"
  hence none: "instances_error vals r = None"
    unfolding instances_error_None_iff by blast
  from a obtain v where v: "v \<in> vals" and f: "r v = Inr (CV_Bool False)" by blast
  from f have "r v \<noteq> Inr (CV_Bool True)" by simp
  with v have "\<not> (\<forall>v \<in> vals. r v = Inr (CV_Bool True))" by blast
  thus "eval_quantifier Quant_Forall vals r = Inr (CV_Bool False)"
    using none by (simp add: eval_quantifier_def)
qed

lemma eval_quantifier_exists_True_iff:
  "eval_quantifier Quant_Exists vals r = Inr (CV_Bool True)
     \<longleftrightarrow> (\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)) \<and> (\<exists>v \<in> vals. r v = Inr (CV_Bool True))"
proof
  assume ev: "eval_quantifier Quant_Exists vals r = Inr (CV_Bool True)"
  hence none: "instances_error vals r = None"
    and ex: "\<exists>v \<in> vals. r v = Inr (CV_Bool True)"
    by (simp_all add: eval_quantifier_def split: option.splits)
  from none ex
  show "(\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)) \<and> (\<exists>v \<in> vals. r v = Inr (CV_Bool True))"
    unfolding instances_error_None_iff by blast
next
  assume a: "(\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)) \<and> (\<exists>v \<in> vals. r v = Inr (CV_Bool True))"
  hence none: "instances_error vals r = None"
    unfolding instances_error_None_iff by blast
  thus "eval_quantifier Quant_Exists vals r = Inr (CV_Bool True)"
    using a by (simp add: eval_quantifier_def)
qed

lemma eval_quantifier_exists_False_iff:
  "eval_quantifier Quant_Exists vals r = Inr (CV_Bool False)
     \<longleftrightarrow> (\<forall>v \<in> vals. r v = Inr (CV_Bool False))"
proof
  assume ev: "eval_quantifier Quant_Exists vals r = Inr (CV_Bool False)"
  hence none: "instances_error vals r = None"
    and nex: "\<not> (\<exists>v \<in> vals. r v = Inr (CV_Bool True))"
    by (simp_all add: eval_quantifier_def split: option.splits)
  from none have bools: "\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)"
    unfolding instances_error_None_iff .
  show "\<forall>v \<in> vals. r v = Inr (CV_Bool False)"
  proof
    fix v assume v: "v \<in> vals"
    with bools obtain b where b: "r v = Inr (CV_Bool b)" by blast
    with nex v have "\<not> b" by auto
    with b show "r v = Inr (CV_Bool False)" by simp
  qed
next
  assume all: "\<forall>v \<in> vals. r v = Inr (CV_Bool False)"
  hence none: "instances_error vals r = None"
    unfolding instances_error_None_iff by blast
  have "r v \<noteq> Inr (CV_Bool True)" if "v \<in> vals" for v
    using all[rule_format, OF that] by simp
  hence "\<not> (\<exists>v \<in> vals. r v = Inr (CV_Bool True))" by blast
  thus "eval_quantifier Quant_Exists vals r = Inr (CV_Bool False)"
    using none by (simp add: eval_quantifier_def)
qed

(* An instance "is a type error" when its outcome is TypeError or a value that
   is not a boolean. *)
lemma eval_quantifier_TypeError_iff:
  "eval_quantifier quant vals r = Inl TypeError
     \<longleftrightarrow> (\<forall>v \<in> vals. r v \<noteq> Inl InsufficientFuel)
         \<and> (\<exists>v \<in> vals. r v = Inl TypeError \<or> (\<exists>w. r v = Inr w \<and> (\<forall>b. w \<noteq> CV_Bool b)))"
  by (auto simp: eval_quantifier_def instances_error_def split: option.splits if_splits)

lemma eval_quantifier_RuntimeError_iff:
  "eval_quantifier quant vals r = Inl RuntimeError
     \<longleftrightarrow> (\<forall>v \<in> vals. r v = Inl RuntimeError \<or> (\<exists>b. r v = Inr (CV_Bool b)))
         \<and> (\<exists>v \<in> vals. r v = Inl RuntimeError)"
proof -
  have shape: "r v = Inl RuntimeError \<or> (\<exists>b. r v = Inr (CV_Bool b))"
    if "r v \<noteq> Inl InsufficientFuel" "r v \<noteq> Inl TypeError"
       "\<not> (\<exists>w. r v = Inr w \<and> (\<forall>b. w \<noteq> CV_Bool b))" for v
  proof (cases "r v")
    case (Inl e) with that show ?thesis by (cases e) auto
  next
    case (Inr w) with that show ?thesis by auto
  qed
  show ?thesis
  proof
    assume "eval_quantifier quant vals r = Inl RuntimeError"
    hence ie: "instances_error vals r = Some RuntimeError"
      by (simp add: eval_quantifier_def split: option.splits)
    hence a: "\<forall>v \<in> vals. r v \<noteq> Inl InsufficientFuel"
      and b: "\<forall>v \<in> vals. r v \<noteq> Inl TypeError \<and> \<not> (\<exists>w. r v = Inr w \<and> (\<forall>b. w \<noteq> CV_Bool b))"
      and c: "\<exists>v \<in> vals. r v = Inl RuntimeError"
      by (auto simp: instances_error_def split: if_splits)
    from a b have "\<forall>v \<in> vals. r v = Inl RuntimeError \<or> (\<exists>b. r v = Inr (CV_Bool b))"
      using shape by blast
    with c show "(\<forall>v \<in> vals. r v = Inl RuntimeError \<or> (\<exists>b. r v = Inr (CV_Bool b)))
                   \<and> (\<exists>v \<in> vals. r v = Inl RuntimeError)" by blast
  next
    assume a: "(\<forall>v \<in> vals. r v = Inl RuntimeError \<or> (\<exists>b. r v = Inr (CV_Bool b)))
                 \<and> (\<exists>v \<in> vals. r v = Inl RuntimeError)"
    hence "instances_error vals r = Some RuntimeError"
      by (fastforce simp: instances_error_def)
    thus "eval_quantifier quant vals r = Inl RuntimeError"
      by (simp add: eval_quantifier_def)
  qed
qed


(* ========================================================================== *)
(* The quantifier *)
(* ========================================================================== *)

context
  fixes state :: "'w InterpState" and varName :: string and varTy :: CoreType
    and bodyTm :: CoreTerm
begin

(* The values of the variable, and "the instance of the body at v has the
   outcome r". *)
private abbreviation (input) "vals \<equiv> values_of_type state (apply_subst (IS_TyArgs state) varTy)"
private abbreviation (input) "inst v r \<equiv> term_outcome (bind_const_local varName v state) bodyTm r"
private abbreviation (input) "quantifier quant \<equiv> CoreTm_Quantifier quant varName varTy bodyTm"

(* From the instances: if the body has an outcome at every value of the
   variable's type, the quantifier has the outcome that eval_quantifier gives
   for them. *)
theorem quantifier_outcomeI:
  assumes inst: "\<And>v. v \<in> vals \<Longrightarrow> inst v (r v)"
  shows "term_outcome state (quantifier quant) (eval_quantifier quant vals r)"
proof -
  from instance_depths[of vals "\<lambda>v. bind_const_local varName v state" bodyTm r, OF inst]
  obtain df where df: "\<forall>v \<in> vals.
      converged (\<lambda>m. interp_term (df v) m (bind_const_local varName v state) bodyTm) = r v"
    by blast
  have run: "interp_term (QSup df) (Suc 0) state (CoreTm_Quantifier quant varName varTy bodyTm)
               = eval_quantifier quant vals r"
    unfolding interp_term.simps
    by (rule eval_quantifier_cong) (rule df[rule_format])
  have "r v \<noteq> Inl InsufficientFuel" if "v \<in> vals" for v
    using inst[OF that] by (auto simp: term_outcome_def)
  hence ne: "eval_quantifier quant vals r \<noteq> Inl InsufficientFuel"
    unfolding eval_quantifier_fuel_iff by blast
  show ?thesis by (rule term_outcomeI[OF run ne])
qed

(* The converse: an outcome of the quantifier comes from outcomes of all the
   instances. *)
theorem quantifier_outcomeD:
  assumes out: "term_outcome state (quantifier quant) res"
  shows "\<exists>r. (\<forall>v \<in> vals. inst v (r v)) \<and> res = eval_quantifier quant vals r"
proof -
  from out obtain d fuel where
    run: "interp_term d fuel state (CoreTm_Quantifier quant varName varTy bodyTm) = res"
    and ne: "res \<noteq> Inl InsufficientFuel"
    unfolding term_outcome_def by blast
  from run ne obtain fuel' where fuel: "fuel = Suc fuel'" by (cases fuel) auto
  from run ne fuel obtain df where d: "d = QSup df" by (cases d) auto
  let ?r = "\<lambda>v. converged (\<lambda>m. interp_term (df v) m (bind_const_local varName v state) bodyTm)"
  have res: "res = eval_quantifier quant vals ?r"
    using run unfolding fuel d interp_term.simps by (rule sym)
  have all: "\<forall>v \<in> vals. inst v (?r v)"
  proof
    fix v assume v: "v \<in> vals"
    have "?r v \<noteq> Inl InsufficientFuel"
      using ne v unfolding res eval_quantifier_fuel_iff by blast
    thus "inst v (?r v)" by (rule converged_term_outcome)
  qed
  show ?thesis by (rule exI[of _ ?r], rule conjI[OF all res])
qed

(* Both directions as one rule. *)
theorem quantifier_outcome_iff:
  "term_outcome state (quantifier quant) res
     \<longleftrightarrow> (\<exists>r. (\<forall>v \<in> vals. inst v (r v)) \<and> res = eval_quantifier quant vals r)"
proof
  assume "term_outcome state (quantifier quant) res"
  thus "\<exists>r. (\<forall>v \<in> vals. inst v (r v)) \<and> res = eval_quantifier quant vals r"
    by (rule quantifier_outcomeD)
next
  assume "\<exists>r. (\<forall>v \<in> vals. inst v (r v)) \<and> res = eval_quantifier quant vals r"
  then obtain r where r: "\<forall>v \<in> vals. inst v (r v)"
    and res: "res = eval_quantifier quant vals r" by blast
  show "term_outcome state (quantifier quant) res"
    unfolding res by (rule quantifier_outcomeI) (rule r[rule_format])
qed


(* The quantifier: corollaries for particular outcomes. *)

(* A forall is true exactly when every instance is true. *)
theorem forall_True_iff:
  "term_outcome state (quantifier Quant_Forall) (Inr (CV_Bool True))
     \<longleftrightarrow> (\<forall>v \<in> vals. inst v (Inr (CV_Bool True)))"
proof
  assume "term_outcome state (quantifier Quant_Forall) (Inr (CV_Bool True))"
  from quantifier_outcomeD[OF this] obtain r where
    r: "\<forall>v \<in> vals. inst v (r v)"
    and ev: "Inr (CV_Bool True) = eval_quantifier Quant_Forall vals r"
    by blast
  from ev[symmetric] have "\<forall>v \<in> vals. r v = Inr (CV_Bool True)"
    unfolding eval_quantifier_forall_True_iff .
  with r show "\<forall>v \<in> vals. inst v (Inr (CV_Bool True))" by metis
next
  assume all: "\<forall>v \<in> vals. inst v (Inr (CV_Bool True))"
  have "term_outcome state (quantifier Quant_Forall)
          (eval_quantifier Quant_Forall vals (\<lambda>_. Inr (CV_Bool True)))"
    by (rule quantifier_outcomeI) (rule all[rule_format])
  moreover have "eval_quantifier Quant_Forall vals (\<lambda>_. Inr (CV_Bool True)) = Inr (CV_Bool True)"
    unfolding eval_quantifier_forall_True_iff by simp
  ultimately show "term_outcome state (quantifier Quant_Forall) (Inr (CV_Bool True))"
    by simp
qed

(* The two directions, as rules. *)
corollary forall_TrueI:
  assumes "\<And>v. v \<in> vals \<Longrightarrow> inst v (Inr (CV_Bool True))"
  shows "term_outcome state (quantifier Quant_Forall) (Inr (CV_Bool True))"
  unfolding forall_True_iff using assms by blast

corollary forall_TrueD:
  assumes "term_outcome state (quantifier Quant_Forall) (Inr (CV_Bool True))"
    and "v \<in> vals"
  shows "inst v (Inr (CV_Bool True))"
  using assms unfolding forall_True_iff by blast

(* A family of outcomes for instances that all evaluate to a boolean. *)
lemma bool_instances:
  assumes "\<forall>v \<in> vals. \<exists>b. inst v (Inr (CV_Bool b))"
  shows "\<exists>r. (\<forall>v \<in> vals. inst v (r v)) \<and> (\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b))"
proof -
  from bchoice[OF assms] obtain bf where bf: "\<forall>v \<in> vals. inst v (Inr (CV_Bool (bf v)))"
    by blast
  show ?thesis
    by (rule exI[of _ "\<lambda>v. Inr (CV_Bool (bf v))"]) (use bf in blast)
qed

(* A forall is false exactly when every instance is a boolean and one of them
   is false. *)
theorem forall_False_iff:
  "term_outcome state (quantifier Quant_Forall) (Inr (CV_Bool False))
     \<longleftrightarrow> (\<forall>v \<in> vals. \<exists>b. inst v (Inr (CV_Bool b)))
         \<and> (\<exists>v \<in> vals. inst v (Inr (CV_Bool False)))"
proof
  assume "term_outcome state (quantifier Quant_Forall) (Inr (CV_Bool False))"
  from quantifier_outcomeD[OF this] obtain r where
    r: "\<forall>v \<in> vals. inst v (r v)"
    and ev: "Inr (CV_Bool False) = eval_quantifier Quant_Forall vals r"
    by blast
  from ev[symmetric] have "(\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b))
      \<and> (\<exists>v \<in> vals. r v = Inr (CV_Bool False))"
    unfolding eval_quantifier_forall_False_iff .
  with r show "(\<forall>v \<in> vals. \<exists>b. inst v (Inr (CV_Bool b)))
                 \<and> (\<exists>v \<in> vals. inst v (Inr (CV_Bool False)))" by metis
next
  assume a: "(\<forall>v \<in> vals. \<exists>b. inst v (Inr (CV_Bool b)))
               \<and> (\<exists>v \<in> vals. inst v (Inr (CV_Bool False)))"
  from bool_instances[OF a[THEN conjunct1]] obtain r where
    r: "\<forall>v \<in> vals. inst v (r v)" and bools: "\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)"
    by blast
  from a obtain v0 where v0: "v0 \<in> vals" and f0: "inst v0 (Inr (CV_Bool False))" by blast
  have "r v0 = Inr (CV_Bool False)"
    by (rule term_outcome_unique[OF r[rule_format, OF v0] f0])
  with v0 bools have "eval_quantifier Quant_Forall vals r = Inr (CV_Bool False)"
    unfolding eval_quantifier_forall_False_iff by blast
  moreover have "term_outcome state (quantifier Quant_Forall)
                   (eval_quantifier Quant_Forall vals r)"
    by (rule quantifier_outcomeI) (rule r[rule_format])
  ultimately show "term_outcome state (quantifier Quant_Forall) (Inr (CV_Bool False))"
    by simp
qed

(* An exists is true exactly when every instance is a boolean and one of them
   is true. *)
theorem exists_True_iff:
  "term_outcome state (quantifier Quant_Exists) (Inr (CV_Bool True))
     \<longleftrightarrow> (\<forall>v \<in> vals. \<exists>b. inst v (Inr (CV_Bool b)))
         \<and> (\<exists>v \<in> vals. inst v (Inr (CV_Bool True)))"
proof
  assume "term_outcome state (quantifier Quant_Exists) (Inr (CV_Bool True))"
  from quantifier_outcomeD[OF this] obtain r where
    r: "\<forall>v \<in> vals. inst v (r v)"
    and ev: "Inr (CV_Bool True) = eval_quantifier Quant_Exists vals r"
    by blast
  from ev[symmetric] have "(\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b))
      \<and> (\<exists>v \<in> vals. r v = Inr (CV_Bool True))"
    unfolding eval_quantifier_exists_True_iff .
  with r show "(\<forall>v \<in> vals. \<exists>b. inst v (Inr (CV_Bool b)))
                 \<and> (\<exists>v \<in> vals. inst v (Inr (CV_Bool True)))" by metis
next
  assume a: "(\<forall>v \<in> vals. \<exists>b. inst v (Inr (CV_Bool b)))
               \<and> (\<exists>v \<in> vals. inst v (Inr (CV_Bool True)))"
  from bool_instances[OF a[THEN conjunct1]] obtain r where
    r: "\<forall>v \<in> vals. inst v (r v)" and bools: "\<forall>v \<in> vals. \<exists>b. r v = Inr (CV_Bool b)"
    by blast
  from a obtain v0 where v0: "v0 \<in> vals" and t0: "inst v0 (Inr (CV_Bool True))" by blast
  have "r v0 = Inr (CV_Bool True)"
    by (rule term_outcome_unique[OF r[rule_format, OF v0] t0])
  with v0 bools have "eval_quantifier Quant_Exists vals r = Inr (CV_Bool True)"
    unfolding eval_quantifier_exists_True_iff by blast
  moreover have "term_outcome state (quantifier Quant_Exists)
                   (eval_quantifier Quant_Exists vals r)"
    by (rule quantifier_outcomeI) (rule r[rule_format])
  ultimately show "term_outcome state (quantifier Quant_Exists) (Inr (CV_Bool True))"
    by simp
qed

corollary exists_TrueI:
  assumes "\<And>v. v \<in> vals \<Longrightarrow> \<exists>b. inst v (Inr (CV_Bool b))"
    and "v0 \<in> vals" and "inst v0 (Inr (CV_Bool True))"
  shows "term_outcome state (quantifier Quant_Exists) (Inr (CV_Bool True))"
  unfolding exists_True_iff using assms by blast

(* An exists is false exactly when every instance is false. *)
theorem exists_False_iff:
  "term_outcome state (quantifier Quant_Exists) (Inr (CV_Bool False))
     \<longleftrightarrow> (\<forall>v \<in> vals. inst v (Inr (CV_Bool False)))"
proof
  assume "term_outcome state (quantifier Quant_Exists) (Inr (CV_Bool False))"
  from quantifier_outcomeD[OF this] obtain r where
    r: "\<forall>v \<in> vals. inst v (r v)"
    and ev: "Inr (CV_Bool False) = eval_quantifier Quant_Exists vals r"
    by blast
  from ev[symmetric] have "\<forall>v \<in> vals. r v = Inr (CV_Bool False)"
    unfolding eval_quantifier_exists_False_iff .
  with r show "\<forall>v \<in> vals. inst v (Inr (CV_Bool False))" by metis
next
  assume all: "\<forall>v \<in> vals. inst v (Inr (CV_Bool False))"
  have "term_outcome state (quantifier Quant_Exists)
          (eval_quantifier Quant_Exists vals (\<lambda>_. Inr (CV_Bool False)))"
    by (rule quantifier_outcomeI) (rule all[rule_format])
  moreover have "eval_quantifier Quant_Exists vals (\<lambda>_. Inr (CV_Bool False)) = Inr (CV_Bool False)"
    unfolding eval_quantifier_exists_False_iff by simp
  ultimately show "term_outcome state (quantifier Quant_Exists) (Inr (CV_Bool False))"
    by simp
qed

(* An erroring instance. If every instance has an outcome and one of them is a
   TypeError or a value that is not a boolean, the quantifier is a TypeError. *)
theorem quantifier_TypeErrorI:
  assumes all: "\<And>v. v \<in> vals \<Longrightarrow> \<exists>r. inst v r"
    and v0: "v0 \<in> vals"
    and bad: "inst v0 (Inl TypeError) \<or> (\<exists>w. inst v0 (Inr w) \<and> (\<forall>b. w \<noteq> CV_Bool b))"
  shows "term_outcome state (quantifier quant) (Inl TypeError)"
proof -
  have "\<forall>v \<in> vals. \<exists>r. inst v r" using all by blast
  from bchoice[OF this] obtain r where r: "\<forall>v \<in> vals. inst v (r v)" by blast
  have ne: "\<forall>v \<in> vals. r v \<noteq> Inl InsufficientFuel"
    using r by (auto simp: term_outcome_def)
  from bad have "r v0 = Inl TypeError \<or> (\<exists>w. r v0 = Inr w \<and> (\<forall>b. w \<noteq> CV_Bool b))"
    using term_outcome_unique[OF r[rule_format, OF v0]] by metis
  with v0 ne have "eval_quantifier quant vals r = Inl TypeError"
    unfolding eval_quantifier_TypeError_iff by blast
  moreover have "term_outcome state (quantifier quant) (eval_quantifier quant vals r)"
    by (rule quantifier_outcomeI) (rule r[rule_format])
  ultimately show ?thesis by simp
qed

(* If every instance is a boolean or a RuntimeError, and one of them is a
   RuntimeError, the quantifier is a RuntimeError. *)
theorem quantifier_RuntimeErrorI:
  assumes all: "\<And>v. v \<in> vals \<Longrightarrow> inst v (Inl RuntimeError) \<or> (\<exists>b. inst v (Inr (CV_Bool b)))"
    and v0: "v0 \<in> vals"
    and bad: "inst v0 (Inl RuntimeError)"
  shows "term_outcome state (quantifier quant) (Inl RuntimeError)"
proof -
  have "\<forall>v \<in> vals. \<exists>r. inst v r \<and> (r = Inl RuntimeError \<or> (\<exists>b. r = Inr (CV_Bool b)))"
    using all by blast
  from bchoice[OF this] obtain r where r: "\<forall>v \<in> vals. inst v (r v)"
    and shape: "\<forall>v \<in> vals. r v = Inl RuntimeError \<or> (\<exists>b. r v = Inr (CV_Bool b))"
    by blast
  have "r v0 = Inl RuntimeError"
    by (rule term_outcome_unique[OF r[rule_format, OF v0] bad])
  with v0 shape have "eval_quantifier quant vals r = Inl RuntimeError"
    unfolding eval_quantifier_RuntimeError_iff by blast
  moreover have "term_outcome state (quantifier quant) (eval_quantifier quant vals r)"
    by (rule quantifier_outcomeI) (rule r[rule_format])
  ultimately show ?thesis by simp
qed

end


(* ========================================================================== *)
(* Obtain *)
(* ========================================================================== *)

(* The outcome of an Obtain, given the outcomes r of the instances of its
   condition: the state with the variable bound to the witness that
   choose_witness picks (for the tag of the Obtain), or the error of
   choose_witness. *)
definition obtain_result ::
    "'w InterpState \<Rightarrow> Location \<Rightarrow> string \<Rightarrow> CoreValue set
       \<Rightarrow> (CoreValue \<Rightarrow> InterpError + CoreValue) \<Rightarrow> InterpError + 'w ExecResult" where
  "obtain_result state loc varName vals r =
    (case choose_witness loc vals r of
       Inr w \<Rightarrow> Inr (Continue (bind_mutable_local varName w state))
     | Inl err \<Rightarrow> Inl err)"

lemma obtain_result_witness:
  "choose_witness loc vals r = Inr w
     \<Longrightarrow> obtain_result state loc varName vals r = Inr (Continue (bind_mutable_local varName w state))"
  by (simp add: obtain_result_def)

lemma obtain_result_error:
  "choose_witness loc vals r = Inl err \<Longrightarrow> obtain_result state loc varName vals r = Inl err"
  by (simp add: obtain_result_def)

lemma obtain_result_fuel_iff:
  "obtain_result state loc varName vals r = Inl InsufficientFuel
     \<longleftrightarrow> (\<exists>v \<in> vals. r v = Inl InsufficientFuel)"
  unfolding choose_witness_fuel_iff[where loc = loc, symmetric] obtain_result_def
  by (simp split: sum.splits)

context
  fixes state :: "'w InterpState" and obLoc :: Location and varName :: string
    and varTy :: CoreType and condTm :: CoreTerm
begin

(* The values of the variable, and "the instance of the condition at v (in
   ghost mode) has the outcome r". *)
private abbreviation (input) "wvals \<equiv> values_of_type state (apply_subst (IS_TyArgs state) varTy)"
private abbreviation (input) "cond v r \<equiv>
  term_outcome ((bind_mutable_local varName v state) \<lparr> IS_Ghost := Ghost \<rparr>) condTm r"

(* From the instances: if the condition (in ghost mode) has an outcome at every
   value of the variable's type, the Obtain has the outcome that choose_witness
   gives for them. *)
theorem obtain_outcomeI:
  assumes cond: "\<And>v. v \<in> wvals \<Longrightarrow> cond v (r v)"
  shows "statement_outcome state (CoreStmt_Obtain obLoc varName varTy condTm)
           (obtain_result state obLoc varName wvals r)"
proof -
  from instance_depths[of wvals "\<lambda>v. (bind_mutable_local varName v state) \<lparr> IS_Ghost := Ghost \<rparr>"
                          condTm r, OF cond]
  obtain df where df: "\<forall>v \<in> wvals.
      converged (\<lambda>m. interp_term (df v) m
                       ((bind_mutable_local varName v state) \<lparr> IS_Ghost := Ghost \<rparr>) condTm) = r v"
    by blast
  have cw: "choose_witness obLoc wvals
              (\<lambda>v. converged (\<lambda>m. interp_term (df v) m
                       ((bind_mutable_local varName v state) \<lparr> IS_Ghost := Ghost \<rparr>) condTm))
              = choose_witness obLoc wvals r"
    by (rule choose_witness_cong) (rule df[rule_format])
  have run: "interp_statement (QSup df) (Suc 0) state (CoreStmt_Obtain obLoc varName varTy condTm)
               = obtain_result state obLoc varName wvals r"
    unfolding interp_statement.simps cw obtain_result_def by (rule refl)
  have "r v \<noteq> Inl InsufficientFuel" if "v \<in> wvals" for v
    using cond[OF that] by (auto simp: term_outcome_def)
  hence ne: "obtain_result state obLoc varName wvals r \<noteq> Inl InsufficientFuel"
    unfolding obtain_result_fuel_iff by blast
  show ?thesis by (rule statement_outcomeI[OF run ne])
qed

(* The converse. *)
theorem obtain_outcomeD:
  assumes out: "statement_outcome state (CoreStmt_Obtain obLoc varName varTy condTm) res"
  shows "\<exists>r. (\<forall>v \<in> wvals. cond v (r v)) \<and> res = obtain_result state obLoc varName wvals r"
proof -
  from out obtain d fuel where
    run: "interp_statement d fuel state (CoreStmt_Obtain obLoc varName varTy condTm) = res"
    and ne: "res \<noteq> Inl InsufficientFuel"
    unfolding statement_outcome_def by blast
  from run ne obtain fuel' where fuel: "fuel = Suc fuel'" by (cases fuel) auto
  from run ne fuel obtain df where d: "d = QSup df" by (cases d) auto
  let ?st = "\<lambda>v. (bind_mutable_local varName v state) \<lparr> IS_Ghost := Ghost \<rparr>"
  let ?r = "\<lambda>v. converged (\<lambda>m. interp_term (df v) m (?st v) condTm)"
  have res: "res = obtain_result state obLoc varName wvals ?r"
    using run unfolding fuel d interp_statement.simps obtain_result_def
    by (rule sym)
  have all: "\<forall>v \<in> wvals. cond v (?r v)"
  proof
    fix v assume v: "v \<in> wvals"
    have "?r v \<noteq> Inl InsufficientFuel"
      using ne v unfolding res obtain_result_fuel_iff by blast
    thus "cond v (?r v)" by (rule converged_term_outcome)
  qed
  show ?thesis by (rule exI[of _ ?r], rule conjI[OF all res])
qed

(* Both directions as one rule. *)
theorem obtain_outcome_iff:
  "statement_outcome state (CoreStmt_Obtain obLoc varName varTy condTm) res
     \<longleftrightarrow> (\<exists>r. (\<forall>v \<in> wvals. cond v (r v)) \<and> res = obtain_result state obLoc varName wvals r)"
proof
  assume "statement_outcome state (CoreStmt_Obtain obLoc varName varTy condTm) res"
  thus "\<exists>r. (\<forall>v \<in> wvals. cond v (r v)) \<and> res = obtain_result state obLoc varName wvals r"
    by (rule obtain_outcomeD)
next
  assume "\<exists>r. (\<forall>v \<in> wvals. cond v (r v)) \<and> res = obtain_result state obLoc varName wvals r"
  then obtain r where r: "\<forall>v \<in> wvals. cond v (r v)"
    and res: "res = obtain_result state obLoc varName wvals r" by blast
  show "statement_outcome state (CoreStmt_Obtain obLoc varName varTy condTm) res"
    unfolding res by (rule obtain_outcomeI) (rule r[rule_format])
qed

end

end
