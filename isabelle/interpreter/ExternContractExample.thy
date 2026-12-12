theory ExternContractExample
  imports ExternContract
begin

(* This example shows that

     extern function alloc_array<T>(ref array: T[*], dim: u64)

   can satisfy `extern_fun_contract`. This function resizes `array` to size
   `dim`, filling any new values with the default value of T.

   The default value of T depends on T (e.g. `CV_Bool False` for a bool,
   `CV_FiniteInt sign bits 0` for an integer, etc.), so the function has to
   know T, and it does -- an ExternFunc is passed the world, the type args,
   and the term args as its three inputs.

   The example is abstract in the default values: `dflt ty` is any value of
   the type `ty`, for every ground, well-kinded `ty`. *)

(* Given the type argument [ty] and the arguments [a, n], this function hands
   back the allocatable array of n elements `dflt ty` (as the new value of the
   ref parameter) and the unit value. The world is not changed. (On any other
   input it hands back the empty array.) *)
definition alloc_array_core :: "(CoreType \<Rightarrow> CoreValue) \<Rightarrow> 'w ExternFunc" where
  "alloc_array_core dflt w tys vals =
    (case (tys, vals) of
       ([ty], [_, CV_FiniteInt _ _ n]) \<Rightarrow>
         Some (w, [CV_Array True [n] (fmap_of_list (map (\<lambda>idx. (idx, dflt ty)) (all_indices [n])))],
               CV_Record [])
     | _ \<Rightarrow> Some (w, [CV_Array True [0] fmempty], CV_Record []))"

(* The function is defined on every input: it hands back the world it was
   given, one ref update and the unit value. *)
lemma alloc_array_core_shape:
  "\<exists>u. alloc_array_core dflt w tys vals = Some (w, [u], CV_Record [])"
  unfolding alloc_array_core_def
  by (simp split: list.split CoreValue.split)

(* The array of n elements `v` has the type ty[*], when v has the type ty. *)
lemma alloc_array_value_typed:
  assumes v: "value_has_type env v ty"
    and wk: "is_well_kinded env ty" and gr: "type_tyvars ty = {}"
    and n: "int_fits Unsigned IntBits_64 n"
  shows "value_has_type env
           (CV_Array True [n] (fmap_of_list (map (\<lambda>idx. (idx, v)) (all_indices [n]))))
           (CoreTy_Array ty [CoreDim_Allocatable])"
proof -
  let ?elems = "fmap_of_list (map (\<lambda>idx. (idx, v)) (all_indices [n]))"
  have el: "val = v" if "fmlookup ?elems idx = Some val" for idx val
    using that by (auto simp: fmlookup_of_list dest!: map_of_SomeD)
  have dom: "fmdom ?elems = fset_of_list (all_indices [n])"
    by (simp add: comp_def)
  from n have sv: "sizes_valid [n]"
    by (simp add: sizes_valid_def)
  show ?thesis
    using v wk gr el dom sv
    by (auto simp: allocatable_dims_def array_dims_well_kinded_def fmap_matches_sizes_def)
qed

(* The contract holds of alloc_array_core, for the signature of alloc_array
   (pure or impure, ghost or not). *)
lemma alloc_array_core_contract:
  fixes dflt :: "CoreType \<Rightarrow> CoreValue"
  assumes dflt: "\<And>ty. type_tyvars ty = {} \<Longrightarrow> is_well_kinded env ty
                       \<Longrightarrow> value_has_type env (dflt ty) ty"
    and ta: "FI_TyArgs info = [''T'']"
    and tm: "FI_TmArgs info = [(CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable], Ref, NotGhost),
                               (CoreTy_FiniteInt Unsigned IntBits_64, Var, NotGhost)]"
    and rt: "FI_ReturnType info = CoreTy_Record []"
  shows "extern_fun_contract env info (alloc_array_core dflt :: 'w ExternFunc)"
  unfolding extern_fun_contract_def
proof (intro conjI)
  show "extern_fun_well_typed env info (alloc_array_core dflt :: 'w ExternFunc)"
    unfolding extern_fun_well_typed_def Let_def
  proof (intro allI impI, elim conjE)
    fix world :: 'w and tys :: "CoreType list" and vals :: "CoreValue list"
      and newWorld :: 'w and refUpdates :: "CoreValue list" and retVal :: CoreValue
    let ?s = "fmap_of_list (zip (FI_TyArgs info) tys)"
    assume len: "length tys = length (FI_TyArgs info)"
      and tys_ok: "\<forall>ty' \<in> set tys. type_tyvars ty' = {} \<and> is_well_kinded env ty'"
      and vals_ok: "list_all2 (value_has_type env) vals
                      (map (\<lambda>(ty, _). apply_subst ?s ty) (FI_TmArgs info))"
      and call: "alloc_array_core dflt world tys vals = Some (newWorld, refUpdates, retVal)"
    from len ta obtain ty where tys: "tys = [ty]"
      by (auto simp: length_Suc_conv)
    from tys_ok tys have gr: "type_tyvars ty = {}" and wk: "is_well_kinded env ty"
      by simp_all
    from vals_ok obtain a n where vals: "vals = [a, CV_FiniteInt Unsigned IntBits_64 n]"
      and n: "int_fits Unsigned IntBits_64 n"
      unfolding tm
    proof -
      assume r: "\<And>a n. vals = [a, CV_FiniteInt Unsigned IntBits_64 n]
                       \<Longrightarrow> int_fits Unsigned IntBits_64 n \<Longrightarrow> thesis"
      from vals_ok obtain a b where ab: "vals = [a, b]"
        and b: "value_has_type env b (CoreTy_FiniteInt Unsigned IntBits_64)"
        unfolding tm by (auto simp: list_all2_Cons2)
      from b obtain n where "b = CV_FiniteInt Unsigned IntBits_64 n"
        and "int_fits Unsigned IntBits_64 n"
        by (cases b) auto
      with ab show thesis by (auto intro: r)
    qed
    have res: "alloc_array_core dflt world tys vals
                 = Some (world,
                    [CV_Array True [n] (fmap_of_list (map (\<lambda>idx. (idx, dflt ty)) (all_indices [n])))],
                    CV_Record [])"
      unfolding alloc_array_core_def tys vals by simp
    have arr: "value_has_type env
                 (CV_Array True [n] (fmap_of_list (map (\<lambda>idx. (idx, dflt ty)) (all_indices [n]))))
                 (CoreTy_Array ty [CoreDim_Allocatable])"
      by (rule alloc_array_value_typed[OF dflt[OF gr wk] wk gr n])
    show "value_has_type env retVal (apply_subst ?s (FI_ReturnType info)) \<and>
          list_all2 (value_has_type env) refUpdates
            (map (\<lambda>(ty, _). apply_subst ?s ty)
                 (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs info)))"
      using call[unfolded res] arr by (auto simp: ta tm rt tys)
  qed
next
  show "extern_fun_respects_purity info (alloc_array_core dflt :: 'w ExternFunc)"
    unfolding extern_fun_respects_purity_def
  proof (intro allI impI)
    fix world newWorld :: 'w and tys :: "CoreType list" and vals refUpdates :: "CoreValue list"
      and retVal :: CoreValue
    assume "alloc_array_core dflt world tys vals = Some (newWorld, refUpdates, retVal)"
    with alloc_array_core_shape[of dflt world tys vals] show "newWorld = world" by auto
  qed
next
  show "extern_fun_ghost_independent info (alloc_array_core dflt :: 'w ExternFunc)"
    unfolding extern_fun_ghost_independent_def
  proof (intro allI impI)
    fix world newWorld :: 'w and tys :: "CoreType list" and vals refUpdates :: "CoreValue list"
      and retVal :: CoreValue
    assume call: "alloc_array_core dflt world tys vals = Some (newWorld, refUpdates, retVal)"
    assume "length vals = length (FI_TmArgs info)"
    then obtain a b where vals: "vals = [a, b]"
      unfolding tm by (auto simp: length_Suc_conv)
    have dv: "drop_ghost (param_ghost_flags info) vals = vals"
      unfolding vals by (simp add: drop_ghost_def param_ghost_flags_def tm)
    have du: "drop_ghost (ref_param_ghost_flags info) [u] = [u]" for u :: CoreValue
      by (simp add: drop_ghost_def ref_param_ghost_flags_def tm)
    obtain u where res: "alloc_array_core dflt world tys vals = Some (world, [u], CV_Record [])"
      using alloc_array_core_shape[of dflt world tys vals] by blast
    show "alloc_array_core dflt world tys (drop_ghost (param_ghost_flags info) vals)
            = Some (newWorld, drop_ghost (ref_param_ghost_flags info) refUpdates, retVal)"
      using call[unfolded res] unfolding dv res by (auto simp: du)
  qed
qed

end
