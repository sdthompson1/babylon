theory DefaultValueOutcome
  imports CoreInterpFuelMono "../core/FirstCtorAcyclic"
begin

(* If the datatypes of a state are acyclic through their first constructor,
   then default_value halts, at some fuel. *)


(* ========================================================================== *)
(* Types with a default value *)
(* ========================================================================== *)

(* This predicate says that default_value (at a given type) terminates, in the
   given InterpState. *)
definition dv_term :: "'w InterpState \<Rightarrow> CoreType \<Rightarrow> bool" where
  "dv_term st ty = (\<exists>f. default_value f st ty \<noteq> Inl InsufficientFuel)"

(* Properties of the definition *)
lemma dv_termI: "default_value f st ty \<noteq> Inl InsufficientFuel \<Longrightarrow> dv_term st ty"
  unfolding dv_term_def by blast

lemma dv_list_term:
  assumes "\<And>ty. ty \<in> set tys \<Longrightarrow> dv_term st ty"
  shows "\<exists>f. default_value_list f st tys \<noteq> Inl InsufficientFuel"
  using assms
proof (induction tys)
  case Nil
  have "default_value_list (Suc 0) st [] \<noteq> Inl InsufficientFuel" by simp
  then show ?case by blast
next
  case (Cons ty tys)
  from Cons.prems obtain f1 where f1: "default_value f1 st ty \<noteq> Inl InsufficientFuel"
    unfolding dv_term_def by auto
  from Cons.IH Cons.prems obtain f2 where f2: "default_value_list f2 st tys \<noteq> Inl InsufficientFuel"
    by auto
  have e1: "default_value (max f1 f2) st ty = default_value f1 st ty"
    by (rule default_value_mono[OF f1, rule_format]) simp
  have e2: "default_value_list (max f1 f2) st tys = default_value_list f2 st tys"
    by (rule default_value_list_mono[OF f2, rule_format]) simp
  have "default_value_list (Suc (max f1 f2)) st (ty # tys) \<noteq> Inl InsufficientFuel"
    using f1 f2 by (auto simp: e1 e2 split: sum.splits)
  then show ?case by blast
qed

(* A substitution is "good" if default<T> terminates for all types T in its range. *)
definition good_subst :: "'w InterpState \<Rightarrow> TypeSubst \<Rightarrow> bool" where
  "good_subst st \<sigma> = (\<forall>a t. fmlookup \<sigma> a = Some t \<longrightarrow> dv_term st t)"


(* ========================================================================== *)
(* The two inductions *)
(* ========================================================================== *)

(* The inner induction, on the type: if the datatypes of the set D have a
   default value at all arguments that have one, so has every type whose
   datatypes are in D. The statement is about a type under a substitution,
   because the payload of a datatype is evaluated with the type arguments
   substituted. *)
lemma dv_term_type:
  fixes st :: "'w InterpState"
  assumes dts: "\<And>d args. d \<in> D \<Longrightarrow> (\<forall>a \<in> set args. dv_term st a)
                  \<Longrightarrow> dv_term st (CoreTy_Datatype d args)"
    and good: "good_subst st \<sigma>"
  shows "set (type_datatype_list ty) \<subseteq> D \<Longrightarrow> dv_term st (apply_subst \<sigma> ty)"
proof (induction ty)
  case (CoreTy_Datatype d args)
  have "\<forall>a \<in> set (map (apply_subst \<sigma>) args). dv_term st a"
    using CoreTy_Datatype.IH CoreTy_Datatype.prems by auto
  moreover have "d \<in> D" using CoreTy_Datatype.prems by simp
  ultimately show ?case using dts by simp
next
  case (CoreTy_Record flds)
  have flds: "\<And>fld. fld \<in> set flds \<Longrightarrow> dv_term st (apply_subst \<sigma> (snd fld))"
  proof -
    fix fld assume fld: "fld \<in> set flds"
    have "set (type_datatype_list (snd fld)) \<subseteq> D" using CoreTy_Record.prems fld by auto
    with CoreTy_Record.IH[OF fld snds.intros] show "dv_term st (apply_subst \<sigma> (snd fld))" .
  qed
  let ?tys = "map snd (map (\<lambda>(name, ty). (name, apply_subst \<sigma> ty)) flds)"
  have "\<And>ty. ty \<in> set ?tys \<Longrightarrow> dv_term st ty" using flds by auto
  from dv_list_term[OF this] obtain f where
    f: "default_value_list f st ?tys \<noteq> Inl InsufficientFuel" by blast
  have "default_value (Suc f) st (apply_subst \<sigma> (CoreTy_Record flds)) \<noteq> Inl InsufficientFuel"
    using f by (auto split: sum.splits)
  then show ?case by (rule dv_termI)
next
  case (CoreTy_Array elemTy dims)
  from CoreTy_Array.IH CoreTy_Array.prems
  obtain f where f: "default_value f st (apply_subst \<sigma> elemTy) \<noteq> Inl InsufficientFuel"
    unfolding dv_term_def by auto
  have "default_value (Suc f) st (apply_subst \<sigma> (CoreTy_Array elemTy dims)) \<noteq> Inl InsufficientFuel"
    using f by (auto simp: Let_def split: sum.splits)
  then show ?case by (rule dv_termI)
next
  case (CoreTy_Var a)
  show ?case
  proof (cases "fmlookup \<sigma> a")
    case None
    have "default_value (Suc 0) st (apply_subst \<sigma> (CoreTy_Var a)) \<noteq> Inl InsufficientFuel"
      by (simp add: None)
    then show ?thesis by (rule dv_termI)
  next
    case (Some t)
    with good show ?thesis by (simp add: good_subst_def)
  qed
qed (auto intro: dv_termI[where f = "Suc 0"])

(* The outer induction, on the datatype name in first_ctor_deps: a datatype
   has a default value at all arguments that have one. *)
lemma dv_term_datatype:
  fixes st :: "'w InterpState"
  assumes wf: "wf (first_ctor_deps (IS_DataCtors st) (IS_DataCtorsByType st))"
  shows "(\<forall>a \<in> set args. dv_term st a) \<Longrightarrow> dv_term st (CoreTy_Datatype d args)"
  using wf
proof (induction d arbitrary: args rule: wf_induct_rule)
  case (less d)
  note args = less.prems
  show ?case
  proof (cases "fmlookup (IS_DataCtorsByType st) d")
    case None
    have "default_value (Suc 0) st (CoreTy_Datatype d args) \<noteq> Inl InsufficientFuel"
      by (simp add: None)
    then show ?thesis by (rule dv_termI)
  next
    case (Some cs)
    note byT = Some
    show ?thesis
    proof (cases cs)
      case Nil
      have "default_value (Suc 0) st (CoreTy_Datatype d args) \<noteq> Inl InsufficientFuel"
        by (simp add: byT Nil)
      then show ?thesis by (rule dv_termI)
    next
      case (Cons c cs')
      show ?thesis
      proof (cases "fmlookup (IS_DataCtors st) c")
        case None
        have "default_value (Suc 0) st (CoreTy_Datatype d args) \<noteq> Inl InsufficientFuel"
          by (simp add: byT Cons None)
        then show ?thesis by (rule dv_termI)
      next
        case (Some trip)
        obtain x tyvars payloadTy where trip: "trip = (x, tyvars, payloadTy)" by (cases trip) auto
        note lk = Some[unfolded trip]
        show ?thesis
        proof (cases "length tyvars = length args")
          case False
          have "default_value (Suc 0) st (CoreTy_Datatype d args) \<noteq> Inl InsufficientFuel"
            using False by (simp add: byT Cons lk)
          then show ?thesis by (rule dv_termI)
        next
          case True
          let ?s = "fmap_of_list (zip tyvars args)"
          let ?D = "{d'. (d', d) \<in> first_ctor_deps (IS_DataCtors st) (IS_DataCtorsByType st)}"
          have good: "good_subst st ?s"
            unfolding good_subst_def
          proof (intro allI impI)
            fix a t assume "fmlookup ?s a = Some t"
            then have "(a, t) \<in> set (zip tyvars args)"
              by (simp add: fmlookup_of_list map_of_SomeD)
            then have "t \<in> set args" by (rule set_zip_rightD)
            then show "dv_term st t" using args by auto
          qed
          have sub: "set (type_datatype_list payloadTy) \<subseteq> ?D"
            using first_ctor_depsI[OF byT[unfolded Cons] lk] by blast
          have "dv_term st (apply_subst ?s payloadTy)"
          proof (rule dv_term_type[OF _ good sub])
            fix d' args' assume "d' \<in> ?D" and "\<forall>a \<in> set args'. dv_term st a"
            then show "dv_term st (CoreTy_Datatype d' args')" using less.IH by blast
          qed
          then obtain f where
            f: "default_value f st (apply_subst ?s payloadTy) \<noteq> Inl InsufficientFuel"
            unfolding dv_term_def by blast
          have "default_value (Suc f) st (CoreTy_Datatype d args) \<noteq> Inl InsufficientFuel"
            using f True by (auto simp: byT Cons lk Let_def split: sum.splits)
          then show ?thesis by (rule dv_termI)
        qed
      qed
    qed
  qed
qed


(* ========================================================================== *)
(* The theorem *)
(* ========================================================================== *)

(* If the datatypes in the state are acyclic through their first constructors,  
   then default_value terminates (at every type). *)
theorem default_value_has_outcome:
  fixes state :: "'w InterpState"
  assumes "first_ctor_acyclic (IS_DataCtors state) (IS_DataCtorsByType state)"
  shows "\<exists>fuel. default_value fuel state ty \<noteq> Inl InsufficientFuel"
proof -
  have wf: "wf (first_ctor_deps (IS_DataCtors state) (IS_DataCtorsByType state))"
    using assms by (simp add: first_ctor_acyclic_wf)
  have "dv_term state (apply_subst fmempty ty)"
    by (rule dv_term_type[where D = UNIV])
       (auto simp: good_subst_def intro: dv_term_datatype[OF wf])
  then show ?thesis by (simp add: dv_term_def)
qed

end
