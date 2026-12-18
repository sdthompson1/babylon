theory ExternContractErasure
  imports EraseGhostValueTyping "../interpreter/TypeInhabited" "../interpreter/ExternContract"
begin

(* The extern contract at the erased signature.

   An extern function that has the contract (ExternContract.thy) at the
   signature of a function that is not ghost, in an environment with no
   abstract types, also has it at the ghost-erased signature in the
   ghost-erased environment (extern_fun_contract_erase_ghost, at the end).

   The typing clause is the one with content. A call at the erased signature
   has no ghost arguments. They are filled in with some value of the right
   type (every type has one, TypeInhabited.thy); by ghost independence the
   call with them has the same result, up to the ghost ref updates; the
   typing clause at the full signature types that result; and the types
   involved are well-kinded in the erased environment, so the typing moves
   there (EraseGhostValueTyping.thy).

   The hypothesis on abstract types is needed. A ghost parameter whose type is
   an abstract type has no value, so the typing clause at the full signature
   says nothing, while the clause at the erased signature still constrains
   the result. *)


(* ========================================================================== *)
(* Lists and drop_ghost *)
(* ========================================================================== *)

(* With no ghost flag, nothing is dropped. *)
lemma drop_ghost_all_NotGhost:
  assumes "\<forall>g \<in> set flags. g = NotGhost" and "length xs \<le> length flags"
  shows "drop_ghost flags xs = xs"
  using assms
proof (induction flags arbitrary: xs)
  case Nil
  then show ?case by simp
next
  case (Cons g flags)
  then show ?case by (cases xs) simp_all
qed

(* At most as many elements are kept as there are NotGhost parameters,
   whatever the length of the list. *)
lemma length_drop_ghost_params_le:
  "length (drop_ghost (map (\<lambda>(_, _, gh). gh) params) xs)
     \<le> length (filter (\<lambda>(_, _, gh). gh = NotGhost) params)"
proof (induction params arbitrary: xs)
  case Nil
  show ?case by simp
next
  case (Cons p params)
  obtain ty vor gh where p: "p = (ty, vor, gh)" by (cases p)
  show ?case using Cons.IH by (cases xs; cases gh) (simp_all add: p le_SucI)
qed

(* Dropping at the same positions of two related lists. *)
lemma list_all2_drop_ghost:
  "list_all2 P xs ys \<Longrightarrow> list_all2 P (drop_ghost flags xs) (drop_ghost flags ys)"
proof (induction flags arbitrary: xs ys)
  case Nil
  show ?case by simp
next
  case (Cons gh flags)
  note IH = Cons.IH and all2 = Cons.prems
  show ?case
  proof (cases xs)
    case Nil
    with all2 show ?thesis by simp
  next
    case xs_eq: (Cons x xs')
    with all2 obtain y ys' where ys_eq: "ys = y # ys'" and xy: "P x y"
        and rest: "list_all2 P xs' ys'"
      by (auto simp: list_all2_Cons1)
    from IH[OF rest] xy show ?thesis by (cases gh) (simp_all add: xs_eq ys_eq)
  qed
qed

(* The converse of dropping: a list that is related to what drop_ghost keeps
   of ts extends to a list related to all of ts, if every element of ts has
   something related to it. *)
lemma drop_ghost_extend:
  assumes "list_all2 P xs (drop_ghost flags ts)"
    and "length ts = length flags"
    and "\<forall>t \<in> set ts. \<exists>x. P x t"
  shows "\<exists>ys. list_all2 P ys ts \<and> drop_ghost flags ys = xs"
  using assms
proof (induction flags arbitrary: xs ts)
  case Nil
  then show ?case by simp
next
  case (Cons gh flags)
  note IH = Cons.IH and all2 = Cons.prems(1) and inh = Cons.prems(3)
  from Cons.prems(2) obtain t ts' where ts: "ts = t # ts'"
      and len: "length ts' = length flags"
    by (cases ts) auto
  have inh': "\<forall>t \<in> set ts'. \<exists>x. P x t" using inh ts by simp
  show ?case
  proof (cases gh)
    case NotGhost
    from all2 obtain x xs' where xs: "xs = x # xs'" and px: "P x t"
        and rest: "list_all2 P xs' (drop_ghost flags ts')"
      by (auto simp: ts NotGhost list_all2_Cons2)
    from IH[OF rest len inh'] obtain ys' where
      ys': "list_all2 P ys' ts'" "drop_ghost flags ys' = xs'" by blast
    have "list_all2 P (x # ys') ts \<and> drop_ghost (gh # flags) (x # ys') = xs"
      using px ys' by (simp add: ts xs NotGhost)
    then show ?thesis by blast
  next
    case Ghost
    from all2 have rest: "list_all2 P xs (drop_ghost flags ts')"
      by (simp add: ts Ghost)
    from IH[OF rest len inh'] obtain ys' where
      ys': "list_all2 P ys' ts'" "drop_ghost flags ys' = xs" by blast
    from inh ts obtain x where px: "P x t" by auto
    have "list_all2 P (x # ys') ts \<and> drop_ghost (gh # flags) (x # ys') = xs"
      using px ys' by (simp add: ts Ghost)
    then show ?thesis by blast
  qed
qed

(* The Ref parameters among the NotGhost ones are the NotGhost parameters
   among the Ref ones. *)
lemma filter_ref_nonghost_commute:
  fixes params :: "(CoreType \<times> VarOrRef \<times> GhostOrNot) list"
  shows "filter (\<lambda>(_, vor, _). vor = Ref) (filter (\<lambda>(_, _, gh). gh = NotGhost) params)
           = filter (\<lambda>(_, _, gh). gh = NotGhost) (filter (\<lambda>(_, vor, _). vor = Ref) params)"
  by (induction params) auto

(* A type whose variables are all type parameters is ground once ground type
   arguments are substituted for the parameters. *)
lemma apply_subst_zip_ground:
  assumes "type_tyvars ty \<subseteq> set tyvars"
    and "length tyvars = length tys"
    and "\<forall>t \<in> set tys. type_tyvars t = {}"
  shows "type_tyvars (apply_subst (fmap_of_list (zip tyvars tys)) ty) = {}"
proof -
  let ?s = "fmap_of_list (zip tyvars tys)"
  have "type_tyvars (apply_subst ?s (CoreTy_Var v)) = {}" if v: "v \<in> type_tyvars ty" for v
  proof -
    from v assms(1) have "v \<in> set tyvars" by blast
    then obtain t where t: "map_of (zip tyvars tys) v = Some t"
      using map_of_zip_is_Some[OF assms(2)] by blast
    then have "(v, t) \<in> set (zip tyvars tys)" by (rule map_of_SomeD)
    then have "t \<in> set tys" by (rule set_zip_rightD)
    with t assms(3) show ?thesis by (simp add: fmlookup_of_list)
  qed
  then have "(\<Union>v \<in> type_tyvars ty. type_tyvars (apply_subst ?s (CoreTy_Var v))) = {}"
    by blast
  then show ?thesis unfolding type_tyvars_apply_subst[of ?s ty] .
qed


(* ========================================================================== *)
(* The typing clause, read and shown *)
(* ========================================================================== *)

lemma extern_fun_well_typedD:
  assumes "extern_fun_well_typed env info E"
    and "length tys = length (FI_TyArgs info)"
    and "\<forall>ty' \<in> set tys. type_tyvars ty' = {} \<and> is_well_kinded env ty'"
    and "list_all2 (value_has_type env) vals
           (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) ty)
                (FI_TmArgs info))"
    and "E world tys vals = Some (newWorld, refUpdates, retVal)"
  shows "value_has_type env retVal
           (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
    and "list_all2 (value_has_type env) refUpdates
           (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) ty)
                (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs info)))"
  using assms unfolding extern_fun_well_typed_def Let_def by blast+

lemma extern_fun_well_typedI:
  assumes "\<And>world tys vals newWorld refUpdates retVal.
      length tys = length (FI_TyArgs info)
      \<Longrightarrow> \<forall>ty' \<in> set tys. type_tyvars ty' = {} \<and> is_well_kinded env ty'
      \<Longrightarrow> list_all2 (value_has_type env) vals
            (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) ty)
                 (FI_TmArgs info))
      \<Longrightarrow> E world tys vals = Some (newWorld, refUpdates, retVal)
      \<Longrightarrow> value_has_type env retVal
            (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))
          \<and> list_all2 (value_has_type env) refUpdates
              (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) ty)
                   (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs info)))"
  shows "extern_fun_well_typed env info E"
  unfolding extern_fun_well_typed_def Let_def using assms by blast


(* ========================================================================== *)
(* The contract at the erased signature *)
(* ========================================================================== *)

lemma extern_fun_contract_erase_ghost:
  fixes E :: "'w ExternFunc"
  assumes wf: "tyenv_well_formed env"
      and abs_empty: "TE_AbstractTypes env = {||}"
      and lk: "fmlookup (TE_Functions env) f = Some info"
      and ng: "FI_Ghost info = NotGhost"
      and contract: "extern_fun_contract env info E"
  shows "extern_fun_contract (erase_ghost_tyenv env) (erase_ghost_funinfo info) E"
proof -
  let ?E = "erase_ghost_tyenv env"
  let ?infoE = "erase_ghost_funinfo info"
  let ?params = "FI_TmArgs info"
  let ?tyvars = "FI_TyArgs info"
  from contract have typed: "extern_fun_well_typed env info E"
      and pure: "extern_fun_respects_purity info E"
      and gi: "extern_fun_ghost_independent info E"
    unfolding extern_fun_contract_def by simp_all

  \<comment> \<open>What well-formedness says about the signature: the parameter types and the
      return type are well-kinded, and the return type and the types of the
      parameters that are not ghost are runtime types.\<close>
  let ?fenvK = "env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list ?tyvars \<rparr>"
  let ?fenvR = "env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list ?tyvars,
                      TE_RuntimeTypeVars := (TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env)
                                             |\<union>| fset_of_list ?tyvars \<rparr>"
  from wf have ftwk: "tyenv_fun_types_well_kinded env"
      and fgc: "tyenv_fun_ghost_constraint env"
    unfolding tyenv_well_formed_def by simp_all
  have params_wk: "is_well_kinded ?fenvK ty" if "(ty, vor, gh) \<in> set ?params" for ty vor gh
    using ftwk lk that unfolding tyenv_fun_types_well_kinded_def by force
  have ret_wk: "is_well_kinded ?fenvK (FI_ReturnType info)"
    using ftwk lk unfolding tyenv_fun_types_well_kinded_def by blast
  have params_rt: "is_runtime_type ?fenvR ty" if "(ty, vor, NotGhost) \<in> set ?params" for ty vor
    using fgc lk ng that unfolding tyenv_fun_ghost_constraint_def Let_def by blast
  have ret_rt: "is_runtime_type ?fenvR (FI_ReturnType info)"
    using fgc lk ng unfolding tyenv_fun_ghost_constraint_def Let_def by blast
  have no_ghost_dt: "type_datatypes ty \<inter> ghost_datatypes env = {}"
    if rt: "is_runtime_type ?fenvR ty" for ty
  proof -
    from rt have "type_datatypes ty \<inter> ghost_datatypes ?fenvR = {}"
      unfolding is_runtime_type_def by (rule is_runtime_type_g_datatypes)
    then show ?thesis by (simp add: abs_empty)
  qed

  \<comment> \<open>The erased signature has no ghost flag.\<close>
  have flagsE: "\<forall>g \<in> set (param_ghost_flags ?infoE). g = NotGhost"
    by (auto simp: param_ghost_flags_def)
  have refFlagsE: "\<forall>g \<in> set (ref_param_ghost_flags ?infoE). g = NotGhost"
    by (auto simp: ref_param_ghost_flags_def)
  have len_refFlagsE: "length (ref_param_ghost_flags ?infoE)
      = length (filter (\<lambda>(_, _, gh). gh = NotGhost) (filter (\<lambda>(_, vor, _). vor = Ref) ?params))"
    unfolding ref_param_ghost_flags_def erase_ghost_funinfo_simps length_map
              filter_ref_nonghost_commute
    by (rule refl)

  show ?thesis
    unfolding extern_fun_contract_def
  proof (intro conjI)
    \<comment> \<open>Purity: the flag is not changed by erasure.\<close>
    show "extern_fun_respects_purity ?infoE E"
      using pure unfolding extern_fun_respects_purity_def by simp
  next
    \<comment> \<open>Ghost independence: there is no ghost parameter, so the clause says
        only that a result has no more ref updates than there are Ref
        parameters. A result is the result of a call at the full signature,
        with its ghost ref updates dropped.\<close>
    show "extern_fun_ghost_independent ?infoE E"
      unfolding extern_fun_ghost_independent_def
    proof (intro allI impI)
      fix world :: 'w and tys :: "CoreType list" and vals :: "CoreValue list"
      assume "length vals = length (FI_TmArgs ?infoE)"
      then have len: "length vals = length (filter (\<lambda>(_, _, gh). gh = NotGhost) ?params)"
        by simp
      have e1: "drop_ghost (param_ghost_flags ?infoE) vals = vals"
        by (rule drop_ghost_all_NotGhost[OF flagsE]) (simp add: param_ghost_flags_def len)
      show "E world tys (drop_ghost (param_ghost_flags ?infoE) vals)
              = map_option (\<lambda>(newWorld, refUpdates, retVal).
                    (newWorld, drop_ghost (ref_param_ghost_flags ?infoE) refUpdates, retVal))
                  (E world tys vals)"
      proof (cases "E world tys vals")
        case None
        then show ?thesis by (simp add: e1)
      next
        case (Some res)
        obtain w us r where res: "res = (w, us, r)" by (cases res)
        have "list_all2 (\<lambda>_ _. True) vals (drop_ghost (param_ghost_flags info) ?params)"
          by (simp add: list_all2_conv_all_nth param_ghost_flags_def drop_ghost_params len)
        then have "\<exists>full. list_all2 (\<lambda>_ _. True) full ?params
                     \<and> drop_ghost (param_ghost_flags info) full = vals"
          by (rule drop_ghost_extend) (simp_all add: param_ghost_flags_def)
        then obtain full where full_rel: "list_all2 (\<lambda>_ _. True) full ?params"
            and full_drop: "drop_ghost (param_ghost_flags info) full = vals"
          by blast
        have full_len: "length full = length ?params"
          using full_rel by (rule list_all2_lengthD)
        have call: "E world tys (drop_ghost (param_ghost_flags info) full) = Some (w, us, r)"
          using Some res full_drop by simp
        obtain usF where us: "us = drop_ghost (ref_param_ghost_flags info) usF"
          by (rule extern_fun_ghost_independent_SomeE[OF gi full_len call])
        have "length us \<le> length (filter (\<lambda>(_, _, gh). gh = NotGhost)
                                  (filter (\<lambda>(_, vor, _). vor = Ref) ?params))"
          unfolding us ref_param_ghost_flags_def by (rule length_drop_ghost_params_le)
        then have "length us \<le> length (ref_param_ghost_flags ?infoE)"
          unfolding len_refFlagsE .
        then have e2: "drop_ghost (ref_param_ghost_flags ?infoE) us = us"
          by (rule drop_ghost_all_NotGhost[OF refFlagsE])
        show ?thesis unfolding e1 Some res by (simp add: e2)
      qed
    qed
  next
    \<comment> \<open>Typing.\<close>
    show "extern_fun_well_typed ?E ?infoE E"
    proof (rule extern_fun_well_typedI)
      fix world newWorld :: 'w and tys :: "CoreType list"
        and vals refUpdates :: "CoreValue list" and retVal :: CoreValue
      let ?s = "fmap_of_list (zip ?tyvars tys)"
      let ?f = "\<lambda>(ty, _). apply_subst ?s ty"
      assume len_tys: "length tys = length (FI_TyArgs ?infoE)"
        and tys_ok: "\<forall>ty' \<in> set tys. type_tyvars ty' = {} \<and> is_well_kinded ?E ty'"
        and vals_typed: "list_all2 (value_has_type ?E) vals
               (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs ?infoE) tys)) ty)
                    (FI_TmArgs ?infoE))"
        and call: "E world tys vals = Some (newWorld, refUpdates, retVal)"
      have len: "length ?tyvars = length tys" using len_tys by simp
      have tys_ground: "\<forall>t \<in> set tys. type_tyvars t = {}" using tys_ok by blast
      have tys_wkE: "\<forall>t \<in> set tys. is_well_kinded ?E t" using tys_ok by blast
      have tys_wk: "list_all (is_well_kinded env) tys"
        using tys_wkE is_well_kinded_erase_ghost_tyenvD by (auto simp: list_all_iff)
      have abs_sub: "TE_AbstractTypes env |\<subseteq>| TE_TypeVars env" by (simp add: abs_empty)

      \<comment> \<open>A type of the signature, with the type arguments substituted, is ground
          and well-kinded; and well-kinded in the erased environment if it is
          a runtime type of the signature.\<close>
      have sub_ground: "type_tyvars (apply_subst ?s ty) = {}"
        if wk: "is_well_kinded ?fenvK ty" for ty
      proof -
        have "type_tyvars ty \<subseteq> set ?tyvars"
          using is_well_kinded_type_tyvars_subset[OF wk]
          by (simp add: abs_empty fset_of_list.rep_eq)
        then show ?thesis by (rule apply_subst_zip_ground[OF _ len tys_ground])
      qed
      have sub_wk: "is_well_kinded env (apply_subst ?s ty)"
        if wk: "is_well_kinded ?fenvK ty" for ty
        by (rule apply_subst_specializes_well_kinded[OF wk tys_wk len abs_sub])
      have sub_wkE: "is_well_kinded ?E (apply_subst ?s ty)"
        if wk: "is_well_kinded ?fenvK ty" and rt: "is_runtime_type ?fenvR ty" for ty
      proof -
        have "type_datatypes t \<inter> ghost_datatypes env = {}" if t: "t \<in> set tys" for t
        proof -
          from tys_wkE t have "is_well_kinded ?E t" by blast
          then show ?thesis by (rule is_well_kinded_erase_ghost_tyenv_datatypes)
        qed
        with no_ghost_dt[OF rt] type_datatypes_apply_subst_zip[of ?tyvars tys ty]
        have "type_datatypes (apply_subst ?s ty) \<inter> ghost_datatypes env = {}" by blast
        then show ?thesis
          by (rule is_well_kinded_erase_ghost_tyenv_ground[OF sub_ground[OF wk] sub_wk[OF wk]])
      qed

      \<comment> \<open>1. Extend the arguments to a full list, with a well-typed value at
          each ghost position.\<close>
      have vals_typed': "list_all2 (value_has_type env) vals
                           (drop_ghost (param_ghost_flags info) (map ?f ?params))"
      proof -
        from vals_typed have "list_all2 (value_has_type ?E) vals
            (map ?f (filter (\<lambda>(_, _, gh). gh = NotGhost) ?params))"
          by simp
        then have "list_all2 (value_has_type env) vals
            (map ?f (filter (\<lambda>(_, _, gh). gh = NotGhost) ?params))"
          by (rule list_all2_mono) (rule value_has_type_erase_ghost_tyenvD)
        then show ?thesis
          by (simp add: param_ghost_flags_def drop_ghost_map drop_ghost_params)
      qed
      have inh: "\<forall>t \<in> set (map ?f ?params). \<exists>v. value_has_type env v t"
      proof
        fix t assume "t \<in> set (map ?f ?params)"
        then obtain ty vor gh where p: "(ty, vor, gh) \<in> set ?params"
            and t: "t = apply_subst ?s ty"
          by auto
        note wk = params_wk[OF p]
        show "\<exists>v. value_has_type env v t"
          unfolding t
          by (rule ground_type_inhabited[OF wf abs_empty sub_wk[OF wk] sub_ground[OF wk]])
      qed
      have "\<exists>full. list_all2 (value_has_type env) full (map ?f ?params)
                 \<and> drop_ghost (param_ghost_flags info) full = vals"
        by (rule drop_ghost_extend[OF vals_typed' _ inh]) (simp add: param_ghost_flags_def)
      then obtain full where full_typed: "list_all2 (value_has_type env) full (map ?f ?params)"
          and full_drop: "drop_ghost (param_ghost_flags info) full = vals"
        by blast
      have full_len: "length full = length ?params"
        using list_all2_lengthD[OF full_typed] by simp

      \<comment> \<open>2. By ghost independence the full call is defined, and has the same
          result up to the ghost ref updates.\<close>
      have call': "E world tys (drop_ghost (param_ghost_flags info) full)
                     = Some (newWorld, refUpdates, retVal)"
        using call full_drop by simp
      obtain usF where full_call: "E world tys full = Some (newWorld, usF, retVal)"
          and us: "refUpdates = drop_ghost (ref_param_ghost_flags info) usF"
        by (rule extern_fun_ghost_independent_SomeE[OF gi full_len call'])

      \<comment> \<open>3. The typing clause at the full signature types the full result.\<close>
      have tys_ok_full: "\<forall>ty' \<in> set tys. type_tyvars ty' = {} \<and> is_well_kinded env ty'"
        using tys_ground tys_wk by (simp add: list_all_iff)
      note res = extern_fun_well_typedD[OF typed len[symmetric] tys_ok_full full_typed full_call]

      \<comment> \<open>4. Move the typing of the result to the erased environment.\<close>
      have ret: "value_has_type ?E retVal (apply_subst ?s (FI_ReturnType info))"
        by (rule value_has_type_erase_ghost_tyenv[OF wf res(1) sub_wkE[OF ret_wk ret_rt]])
      have refs: "list_all2 (value_has_type ?E) refUpdates
                    (map ?f (filter (\<lambda>(_, vor, _). vor = Ref)
                               (filter (\<lambda>(_, _, gh). gh = NotGhost) ?params)))"
      proof -
        have "list_all2 (value_has_type env) refUpdates
                (drop_ghost (ref_param_ghost_flags info)
                   (map ?f (filter (\<lambda>(_, vor, _). vor = Ref) ?params)))"
          unfolding us by (rule list_all2_drop_ghost[OF res(2)])
        from this[unfolded ref_param_ghost_flags_def drop_ghost_map drop_ghost_params]
        have a: "list_all2 (value_has_type env) refUpdates
                   (map ?f (filter (\<lambda>(_, _, gh). gh = NotGhost)
                              (filter (\<lambda>(_, vor, _). vor = Ref) ?params)))" .
        show ?thesis
          unfolding filter_ref_nonghost_commute
        proof (rule list.rel_mono_strong[OF a])
          fix u t
          assume "t \<in> set (map ?f (filter (\<lambda>(_, _, gh). gh = NotGhost)
                                     (filter (\<lambda>(_, vor, _). vor = Ref) ?params)))"
            and vt: "value_has_type env u t"
          then obtain ty vor where p: "(ty, vor, NotGhost) \<in> set ?params"
              and t: "t = apply_subst ?s ty"
            by auto
          show "value_has_type ?E u t"
            unfolding t
            by (rule value_has_type_erase_ghost_tyenv[OF wf vt[unfolded t]
                       sub_wkE[OF params_wk[OF p] params_rt[OF p]]])
        qed
      qed
      show "value_has_type ?E retVal
              (apply_subst (fmap_of_list (zip (FI_TyArgs ?infoE) tys)) (FI_ReturnType ?infoE))
            \<and> list_all2 (value_has_type ?E) refUpdates
                (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs ?infoE) tys)) ty)
                     (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs ?infoE)))"
        using ret refs by simp
    qed
  qed
qed

end
