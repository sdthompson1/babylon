theory DefaultValue
  imports RepValDefault "../interpreter/CoreInterpFuelMono"
          "../interpreter/TypeSoundnessHelpers3" "../interpreter/ExternContractExample"
begin

(* ========================================================================== *)
(* A default value for every type                                             *)
(* (minic/DESIGN.md, section 6.2)                                             *)
(* ========================================================================== *)

(* default_value (CoreInterp.thy) takes fuel, and the fuel that it needs
   grows with the type. With acyclic datatypes it succeeds at some fuel for
   every ground, well-kinded type; dflt_of st ty is its result at the least
   such fuel. This is the total function that the Core side of an
   allocating extern function needs (alloc_array_core,
   ExternContractExample.thy). The state is read only for its datatype
   tables. *)

section \<open>default_value does not run out of fuel, for some fuel\<close>

definition dv_term :: "'w InterpState \<Rightarrow> CoreType \<Rightarrow> bool" where
  "dv_term st ty = (\<exists>f. default_value f st ty \<noteq> Inl InsufficientFuel)"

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

(* A substitution all of whose types have a default value. *)
definition good_subst :: "'w InterpState \<Rightarrow> TypeSubst \<Rightarrow> bool" where
  "good_subst st \<sigma> = (\<forall>a t. fmlookup \<sigma> a = Some t \<longrightarrow> dv_term st t)"

(* The inner induction, on the type. The payloads are the hypothesis `pay`.
   The statement is about a type under a substitution, because the payload
   of a datatype is evaluated with the type arguments substituted, and they
   may mention datatypes of any rank. *)
lemma dv_term_step:
  fixes st :: "'w InterpState"
  assumes ctors: "IS_DataCtors st = TE_DataCtors env"
    and bytype: "IS_DataCtorsByType st = TE_DataCtorsByType env"
    and pay: "\<And>d args c x tyvars payloadTy \<sigma>'.
                dt_bounded r n (CoreTy_Datatype d args) \<Longrightarrow> c \<in> set (dt_ctors env d)
                \<Longrightarrow> fmlookup (TE_DataCtors env) c = Some (x, tyvars, payloadTy)
                \<Longrightarrow> good_subst st \<sigma>' \<Longrightarrow> dv_term st (apply_subst \<sigma>' payloadTy)"
    and good: "good_subst st \<sigma>"
  shows "dt_bounded r n ty \<Longrightarrow> dv_term st (apply_subst \<sigma> ty)"
proof (induction ty)
  case (CoreTy_Datatype d args)
  let ?args = "map (apply_subst \<sigma>) args"
  have args: "\<And>a. a \<in> set args \<Longrightarrow> dv_term st (apply_subst \<sigma> a)"
    using CoreTy_Datatype.IH dt_bounded_args[OF CoreTy_Datatype.prems] by blast
  show ?case
  proof (cases "fmlookup (TE_DataCtorsByType env) d")
    case None
    have "default_value (Suc 0) st (CoreTy_Datatype d ?args) \<noteq> Inl InsufficientFuel"
      by (simp add: bytype None)
    then show ?thesis by (simp add: dv_term_def del: default_value.simps) blast
  next
    case (Some cs)
    note byT = Some
    show ?thesis
    proof (cases cs)
      case Nil
      have "default_value (Suc 0) st (CoreTy_Datatype d ?args) \<noteq> Inl InsufficientFuel"
        by (simp add: bytype byT Nil)
      then show ?thesis by (simp add: dv_term_def del: default_value.simps) blast
    next
      case (Cons c cs')
      have cin: "c \<in> set (dt_ctors env d)" by (simp add: dt_ctors_def byT Cons)
      show ?thesis
      proof (cases "fmlookup (TE_DataCtors env) c")
        case None
        have "default_value (Suc 0) st (CoreTy_Datatype d ?args) \<noteq> Inl InsufficientFuel"
          by (simp add: bytype ctors byT Cons None)
        then show ?thesis by (simp add: dv_term_def del: default_value.simps) blast
      next
        case (Some trip)
        obtain x tyvars payloadTy where trip: "trip = (x, tyvars, payloadTy)" by (cases trip) auto
        note lk = Some[unfolded trip]
        show ?thesis
        proof (cases "length tyvars = length args")
          case False
          have "default_value (Suc 0) st (CoreTy_Datatype d ?args) \<noteq> Inl InsufficientFuel"
            using False by (simp add: bytype ctors byT Cons lk)
          then show ?thesis by (simp add: dv_term_def del: default_value.simps) blast
        next
          case True
          let ?s = "fmap_of_list (zip tyvars ?args)"
          have "good_subst st ?s"
            unfolding good_subst_def
          proof (intro allI impI)
            fix a t assume "fmlookup ?s a = Some t"
            then have "(a, t) \<in> set (zip tyvars ?args)"
              by (simp add: fmlookup_of_list map_of_SomeD)
            then have "t \<in> set ?args" by (rule set_zip_rightD)
            then show "dv_term st t" using args by auto
          qed
          from pay[OF CoreTy_Datatype.prems cin lk this]
          obtain f where f: "default_value f st (apply_subst ?s payloadTy) \<noteq> Inl InsufficientFuel"
            unfolding dv_term_def by blast
          have "default_value (Suc f) st (CoreTy_Datatype d ?args) \<noteq> Inl InsufficientFuel"
            using f True by (auto simp: bytype ctors byT Cons lk Let_def split: sum.splits)
          then show ?thesis by (simp add: dv_term_def del: default_value.simps) blast
        qed
      qed
    qed
  qed
next
  case (CoreTy_Record flds)
  have flds: "\<And>fld. fld \<in> set flds \<Longrightarrow> dv_term st (apply_subst \<sigma> (snd fld))"
    by (rule record_fld_IH2[OF CoreTy_Record.IH]) (auto intro: dt_bounded_fld[OF CoreTy_Record.prems])
  let ?tys = "map snd (map (\<lambda>(name, ty). (name, apply_subst \<sigma> ty)) flds)"
  have "\<And>ty. ty \<in> set ?tys \<Longrightarrow> dv_term st ty" using flds by auto
  from dv_list_term[OF this] obtain f where
    f: "default_value_list f st ?tys \<noteq> Inl InsufficientFuel" by blast
  have "default_value (Suc f) st (apply_subst \<sigma> (CoreTy_Record flds)) \<noteq> Inl InsufficientFuel"
    using f by (auto split: sum.splits)
  then show ?case by (rule dv_termI)
next
  case (CoreTy_Array elemTy dims)
  from CoreTy_Array.IH[OF dt_bounded_elem[OF CoreTy_Array.prems]]
  obtain f where f: "default_value f st (apply_subst \<sigma> elemTy) \<noteq> Inl InsufficientFuel"
    unfolding dv_term_def by blast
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

(* The outer induction, on the bound of the ranks. *)
lemma dv_term_subst:
  fixes st :: "'w InterpState"
  assumes rank: "dt_rank_ok env r"
    and ctors: "IS_DataCtors st = TE_DataCtors env"
    and bytype: "IS_DataCtorsByType st = TE_DataCtorsByType env"
  shows "dt_bounded r n ty \<Longrightarrow> good_subst st \<sigma> \<Longrightarrow> dv_term st (apply_subst \<sigma> ty)"
proof (induction n arbitrary: ty \<sigma>)
  case 0
  show ?case
  proof (rule dv_term_step[OF ctors bytype _ 0(2) 0(1)])
    fix d args c x tyvars payloadTy and \<sigma>' :: TypeSubst
    assume b0: "dt_bounded r 0 (CoreTy_Datatype d args)"
    have False using b0[unfolded dt_bounded_def, THEN bspec, of d] by simp
    then show "dv_term st (apply_subst \<sigma>' payloadTy)" ..
  qed
next
  case (Suc n)
  show ?case
  proof (rule dv_term_step[OF ctors bytype _ Suc(3) Suc(2)])
    fix d args c x tyvars payloadTy and \<sigma>' :: TypeSubst
    assume b: "dt_bounded r (Suc n) (CoreTy_Datatype d args)" and c: "c \<in> set (dt_ctors env d)"
      and lk: "fmlookup (TE_DataCtors env) c = Some (x, tyvars, payloadTy)"
      and g: "good_subst st \<sigma>'"
    show "dv_term st (apply_subst \<sigma>' payloadTy)"
      by (rule Suc.IH[OF dt_bounded_payload[OF rank b c lk] g])
  qed
qed

theorem default_value_terminates:
  fixes st :: "'w InterpState"
  assumes "datatypes_acyclic env"
    and "IS_DataCtors st = TE_DataCtors env" and "IS_DataCtorsByType st = TE_DataCtorsByType env"
  shows "\<exists>f. default_value f st ty \<noteq> Inl InsufficientFuel"
proof -
  from datatypes_acyclic_rank[OF assms(1)] obtain r where
    rank: "dt_rank_ok env r" and bnd: "\<forall>d. r d \<le> length (dt_known env)" by blast
  have "dv_term st (apply_subst fmempty ty)"
    by (rule dv_term_subst[OF rank assms(2,3) dt_bounded_dt_fuel[OF bnd]]) (simp add: good_subst_def)
  then show ?thesis by (simp add: dv_term_def)
qed


section \<open>A total default, and the contract of alloc_array_core at it\<close>

lemma dv_no_runtime:
  shows "default_value f (st :: 'w InterpState) ty \<noteq> Inl RuntimeError"
    and "default_value_list f st tys \<noteq> Inl RuntimeError"
  by (induction rule: default_value_default_value_list.induct)
     (auto simp: Let_def split: sum.splits option.splits list.splits prod.splits if_splits)

definition dflt_of :: "'w InterpState \<Rightarrow> CoreType \<Rightarrow> CoreValue" where
  "dflt_of st ty =
    (case default_value (LEAST f. default_value f st ty \<noteq> Inl InsufficientFuel) st ty of
       Inr v \<Rightarrow> v | Inl _ \<Rightarrow> undefined)"

theorem dflt_of_typed:
  fixes st :: "'w InterpState"
  assumes acyc: "datatypes_acyclic env"
    and sme: "state_matches_env st env storeTyping" and wf: "tyenv_well_formed env"
    and wk: "is_well_kinded env ty" and gr: "type_tyvars ty = {}"
  shows "value_has_type env (dflt_of st ty) ty"
proof -
  from sme have dc: "IS_DataCtors st = TE_DataCtors env"
    and bt: "IS_DataCtorsByType st = TE_DataCtorsByType env"
    unfolding state_matches_env_def tables_match_def by simp_all
  let ?f = "LEAST f. default_value f st ty \<noteq> Inl InsufficientFuel"
  have ne: "default_value ?f st ty \<noteq> Inl InsufficientFuel"
    by (rule LeastI_ex[OF default_value_terminates[OF acyc dc bt]])
  from default_value_sound_main[OF sme wf wk gr, of ?f] ne dv_no_runtime(1)[of ?f st ty]
  show ?thesis
    unfolding dflt_of_def by (cases "default_value ?f st ty") (auto elim: sound_error_result.elims)
qed

(* The Core function for alloc_array, with the interpreter's default values,
   has the contract. *)
theorem alloc_array_default_contract:
  fixes st :: "'w InterpState"
  assumes "datatypes_acyclic env"
    and "state_matches_env st env storeTyping" and "tyenv_well_formed env"
    and "FI_TyArgs info = [''T'']"
    and "FI_TmArgs info = [(CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable], Ref, NotGhost),
                           (CoreTy_FiniteInt Unsigned IntBits_64, Var, NotGhost)]"
    and "FI_ReturnType info = CoreTy_Record []"
  shows "extern_fun_contract env info (alloc_array_core (dflt_of st) :: 'w ExternFunc)"
  by (rule alloc_array_core_contract[OF dflt_of_typed[OF assms(1-3)] assms(4-6)])

end
