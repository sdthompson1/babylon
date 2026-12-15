theory DefaultValue
  imports RepValDefault "../interpreter/DefaultValueOutcome"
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

(* From default_value_has_outcome (interpreter/DefaultValueOutcome.thy):
   datatypes that are acyclic are acyclic through their first constructors
   (datatypes_acyclic_first_ctor). *)
theorem default_value_terminates:
  fixes st :: "'w InterpState"
  assumes "datatypes_acyclic env"
    and "IS_DataCtors st = TE_DataCtors env" and "IS_DataCtorsByType st = TE_DataCtorsByType env"
  shows "\<exists>f. default_value f st ty \<noteq> Inl InsufficientFuel"
proof (rule default_value_has_outcome)
  show "first_ctor_acyclic (IS_DataCtors st) (IS_DataCtorsByType st)"
    using datatypes_acyclic_first_ctor[OF assms(1)]
    unfolding tyenv_first_ctor_acyclic_def assms(2,3) .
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
