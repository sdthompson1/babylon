theory EraseGhostValueTyping
  imports EraseGhost "../core/CoreValueTransfer"
begin

(* Typing of values across ghost erasure of the environment.

   A value typed in the erased environment is typed in the full one
   (value_has_type_erase_ghost_tyenvD). A value typed in the full environment,
   at a type that is well-kinded in the erased one, is typed in the erased one
   (value_has_type_erase_ghost_tyenv). The condition on the type is needed:
   a value of a ghost datatype has no type in the erased environment. *)


(* ========================================================================== *)
(* Well-kinded types of the erased environment *)
(* ========================================================================== *)

(* A runtime type mentions no ghost datatype. *)
lemma is_runtime_type_g_datatypes:
  "is_runtime_type_g G R ty \<Longrightarrow> type_datatypes ty \<inter> G = {}"
proof (induction ty)
  case (CoreTy_Datatype nm args)
  from CoreTy_Datatype.prems have ng: "nm \<notin> G"
    and rts: "list_all (is_runtime_type_g G R) args" by simp_all
  have "type_datatypes a \<inter> G = {}" if a: "a \<in> set args" for a
  proof -
    have "is_runtime_type_g G R a" using rts a by (simp add: list_all_iff)
    then show ?thesis by (rule CoreTy_Datatype.IH[OF a])
  qed
  with ng show ?case by auto
next
  case (CoreTy_Record flds)
  have "type_datatypes (snd fld) \<inter> G = {}" if fld: "fld \<in> set flds" for fld
  proof -
    have "is_runtime_type_g G R (snd fld)"
      using CoreTy_Record.prems fld by (simp add: list_all_iff)
    then show ?thesis by (rule CoreTy_Record.IH[OF fld snds.intros])
  qed
  then show ?case by auto
qed simp_all

(* The datatypes that a substitution of type arguments for type parameters
   adds to a type are those of the arguments. *)
lemma type_datatypes_apply_subst_zip:
  "type_datatypes (apply_subst (fmap_of_list (zip tyvars tys)) ty)
     \<subseteq> type_datatypes ty \<union> (\<Union>t \<in> set tys. type_datatypes t)"
proof -
  let ?s = "fmap_of_list (zip tyvars tys)"
  have "type_datatypes (apply_subst ?s (CoreTy_Var v)) \<subseteq> (\<Union>t \<in> set tys. type_datatypes t)"
    for v
  proof (cases "fmlookup ?s v")
    case None
    then show ?thesis by simp
  next
    case (Some t)
    then have "(v, t) \<in> set (zip tyvars tys)" by (meson fmap_of_list_SomeD)
    then have "t \<in> set tys" by (rule set_zip_rightD)
    with Some show ?thesis by auto
  qed
  with type_datatypes_apply_subst_bound[of ?s ty] show ?thesis by blast
qed

(* A type that is well-kinded in the erased environment is well-kinded in
   the full one... *)
lemma is_well_kinded_erase_ghost_tyenvD:
  "is_well_kinded (erase_ghost_tyenv env) ty \<Longrightarrow> is_well_kinded env ty"
proof (induction ty)
  case (CoreTy_Datatype nm args)
  from CoreTy_Datatype.prems obtain n where
      lkE: "fmlookup (TE_Datatypes (erase_ghost_tyenv env)) nm = Some n" and
      len: "length args = n" and
      wks: "list_all (is_well_kinded (erase_ghost_tyenv env)) args"
    by (auto split: option.splits)
  from lkE have lk: "fmlookup (TE_Datatypes env) nm = Some n"
    by (simp split: if_splits)
  have "list_all (is_well_kinded env) args"
    using wks CoreTy_Datatype.IH by (simp add: list_all_iff)
  with lk len show ?case by simp
next
  case (CoreTy_Record flds)
  have "is_well_kinded env (snd fld)" if fld: "fld \<in> set flds" for fld
  proof -
    have "is_well_kinded (erase_ghost_tyenv env) (snd fld)"
      using CoreTy_Record.prems fld by (simp add: list_all_iff)
    then show ?thesis by (rule CoreTy_Record.IH[OF fld snds.intros])
  qed
  with CoreTy_Record.prems show ?case by (simp add: list_all_iff)
qed simp_all

(* ...and it mentions no ghost datatype. *)
lemma is_well_kinded_erase_ghost_tyenv_datatypes:
  assumes "is_well_kinded (erase_ghost_tyenv env) ty"
  shows "type_datatypes ty \<inter> ghost_datatypes env = {}"
proof -
  have "d \<notin> ghost_datatypes env" if "d \<in> type_datatypes ty" for d
  proof -
    from is_well_kinded_type_datatypes_subset[OF assms] that
    have "d |\<in>| fmdom (TE_Datatypes (erase_ghost_tyenv env))" by blast
    then obtain n where "fmlookup (TE_Datatypes (erase_ghost_tyenv env)) d = Some n"
      by (meson fmlookup_dom_iff)
    then show ?thesis by (simp split: if_splits)
  qed
  then show ?thesis by blast
qed

(* Conversely, a ground type of the full environment that mentions no ghost
   datatype is well-kinded in the erased one. *)
lemma is_well_kinded_erase_ghost_tyenv_ground:
  "type_tyvars ty = {} \<Longrightarrow> is_well_kinded env ty
   \<Longrightarrow> type_datatypes ty \<inter> ghost_datatypes env = {}
   \<Longrightarrow> is_well_kinded (erase_ghost_tyenv env) ty"
proof (induction ty)
  case (CoreTy_Datatype nm args)
  from CoreTy_Datatype.prems(2) obtain n where
      lk: "fmlookup (TE_Datatypes env) nm = Some n" and
      len: "length args = n" and
      wks: "list_all (is_well_kinded env) args"
    by (auto split: option.splits)
  from CoreTy_Datatype.prems(3) have ng: "nm \<notin> ghost_datatypes env" by simp
  have lkE: "fmlookup (TE_Datatypes (erase_ghost_tyenv env)) nm = Some n"
    unfolding erase_ghost_tyenv_datatype_lookup using lk ng by simp
  have "is_well_kinded (erase_ghost_tyenv env) a" if a: "a \<in> set args" for a
  proof -
    have 1: "type_tyvars a = {}" using CoreTy_Datatype.prems(1) a by auto
    have 2: "is_well_kinded env a" using wks a by (simp add: list_all_iff)
    have 3: "type_datatypes a \<inter> ghost_datatypes env = {}"
      using CoreTy_Datatype.prems(3) a by auto
    show ?thesis by (rule CoreTy_Datatype.IH[OF a 1 2 3])
  qed
  then have "list_all (is_well_kinded (erase_ghost_tyenv env)) args"
    by (simp add: list_all_iff)
  with len show ?case unfolding is_well_kinded.simps lkE by simp
next
  case (CoreTy_Record flds)
  have "is_well_kinded (erase_ghost_tyenv env) (snd fld)" if fld: "fld \<in> set flds" for fld
  proof -
    have 1: "type_tyvars (snd fld) = {}" using CoreTy_Record.prems(1) fld by auto
    have 2: "is_well_kinded env (snd fld)"
      using CoreTy_Record.prems(2) fld by (simp add: list_all_iff)
    have 3: "type_datatypes (snd fld) \<inter> ghost_datatypes env = {}"
      using CoreTy_Record.prems(3) fld by auto
    show ?thesis by (rule CoreTy_Record.IH[OF fld snds.intros 1 2 3])
  qed
  with CoreTy_Record.prems(2) show ?case by (simp add: list_all_iff)
qed simp_all


(* ========================================================================== *)
(* Values *)
(* ========================================================================== *)

(* A value typed in the erased environment is typed in the full one: the
   tables of the erased environment are parts of the full ones. *)
lemma value_has_type_erase_ghost_tyenvD:
  assumes "value_has_type (erase_ghost_tyenv env) v ty"
  shows "value_has_type env v ty"
proof (rule value_has_type_env_mono[OF _ _ assms])
  fix c e assume "fmlookup (TE_DataCtors (erase_ghost_tyenv env)) c = Some e"
  then show "fmlookup (TE_DataCtors env) c = Some e"
    by (simp split: if_splits)
next
  fix d n assume "fmlookup (TE_Datatypes (erase_ghost_tyenv env)) d = Some n"
  then show "fmlookup (TE_Datatypes env) d = Some n"
    by (simp split: if_splits)
qed

(* The typing rule of a variant, as an introduction rule. *)
lemma value_has_type_VariantI:
  assumes "fmlookup (TE_DataCtors env) ctor = Some (d, tyvars, payloadTy)"
    and "length tyvars = length args"
    and "list_all (is_well_kinded env) args"
    and "list_all (\<lambda>a. type_tyvars a = {}) args"
    and "value_has_type env payload (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)"
  shows "value_has_type env (CV_Variant ctor payload) (CoreTy_Datatype d args)"
  using assms by simp

(* The payload type of a constructor of a datatype that is not ghost is a
   runtime type, with respect to the ghost datatypes of the environment. *)
lemma nonghost_ctor_payload_runtime:
  assumes wf: "tyenv_well_formed env"
    and lk: "fmlookup (TE_DataCtors env) ctor = Some (d, tyvars, payloadTy)"
    and ng: "d \<notin> ghost_datatypes env"
  shows "is_runtime_type_g (ghost_datatypes env)
           ((TE_AbstractTypes env |\<inter>| TE_RuntimeTypeVars env) |\<union>| fset_of_list tyvars)
           payloadTy"
proof -
  from wf have cons: "tyenv_ctors_consistent env"
    and bt: "tyenv_ctors_by_type_consistent env"
    and ne: "tyenv_datatypes_nonempty env"
    unfolding tyenv_well_formed_def by simp_all
  from cons lk have dt: "fmlookup (TE_Datatypes env) d = Some (length tyvars)"
    unfolding tyenv_ctors_consistent_def by blast
  then have dom: "d |\<in>| fmdom (TE_Datatypes env)" by (rule fmdomI)
  with ne have "d |\<in>| fmdom (TE_DataCtorsByType env)"
    unfolding tyenv_datatypes_nonempty_def by blast
  then obtain ctors where byT: "fmlookup (TE_DataCtorsByType env) d = Some ctors"
    by (meson fmlookup_dom_iff)
  from bt byT lk have c_in: "ctor \<in> set ctors"
    unfolding tyenv_ctors_by_type_consistent_def by blast
  have mem: "(tyvars, payloadTy) \<in> set (datatype_ctor_entries env d)"
    unfolding datatype_ctor_entries_def byT option.case set_concat set_map
    using c_in lk by force
  show ?thesis by (rule ghost_datatypes_r_payload_runtime[OF dom ng mem])
qed

(* A value typed in the full environment, at a type that is well-kinded in
   the erased environment, is typed in the erased environment. *)
lemma value_has_type_erase_ghost_tyenv:
  assumes wf: "tyenv_well_formed env"
  shows "value_has_type env v ty \<Longrightarrow> is_well_kinded (erase_ghost_tyenv env) ty
         \<Longrightarrow> value_has_type (erase_ghost_tyenv env) v ty"
proof (induction v arbitrary: ty)
  case (CV_Bool b)
  then show ?case by simp
next
  case (CV_FiniteInt sign bits i)
  then show ?case by simp
next
  case (CV_Record fieldValues)
  let ?E = "erase_ghost_tyenv env"
  from CV_Record.prems(1) obtain fieldTypes where
      ty: "ty = CoreTy_Record fieldTypes" and
      dist: "distinct (map fst fieldTypes)" and
      all2: "list_all2 (\<lambda>(n1, v) (n2, t). n1 = n2 \<and> value_has_type env v t)
               fieldValues fieldTypes"
    by (cases ty) auto
  from CV_Record.prems(2) have wks: "list_all (is_well_kinded ?E) (map snd fieldTypes)"
    by (simp add: ty)
  have "list_all2 (\<lambda>(n1, v) (n2, t). n1 = n2 \<and> value_has_type ?E v t)
          fieldValues fieldTypes"
  proof (rule list.rel_mono_strong[OF all2])
    fix fv ft
    assume fv: "fv \<in> set fieldValues" and ft: "ft \<in> set fieldTypes"
      and r: "(case fv of (n1, v) \<Rightarrow> \<lambda>(n2, t). n1 = n2 \<and> value_has_type env v t) ft"
    obtain n1 v where fv_eq: "fv = (n1, v)" by (cases fv)
    obtain n2 t where ft_eq: "ft = (n2, t)" by (cases ft)
    from r have n: "n1 = n2" and vt: "value_has_type env v t"
      by (simp_all add: fv_eq ft_eq)
    have wk: "is_well_kinded ?E t" using wks ft by (force simp: list_all_iff ft_eq)
    have sn: "v \<in> Basic_BNFs.snds (n1, v)" by simp
    have "value_has_type ?E v t"
      by (rule CV_Record.IH[OF fv[unfolded fv_eq] sn vt wk])
    with n show "(case fv of (n1, v) \<Rightarrow> \<lambda>(n2, t). n1 = n2 \<and> value_has_type ?E v t) ft"
      by (simp add: fv_eq ft_eq)
  qed
  with dist show ?case by (simp add: ty)
next
  case (CV_Variant ctor payload)
  let ?E = "erase_ghost_tyenv env"
  from CV_Variant.prems(1) obtain d args tyvars payloadTy where
      ty: "ty = CoreTy_Datatype d args" and
      lk: "fmlookup (TE_DataCtors env) ctor = Some (d, tyvars, payloadTy)" and
      len: "length tyvars = length args" and
      grs: "list_all (\<lambda>a. type_tyvars a = {}) args" and
      pv: "value_has_type env payload
             (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)"
    by (cases ty) (auto split: option.splits)
  let ?pt = "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
  from CV_Variant.prems(2) obtain n where
      lkE: "fmlookup (TE_Datatypes ?E) d = Some n" and
      wksE: "list_all (is_well_kinded ?E) args"
    unfolding ty is_well_kinded.simps by (auto split: option.splits)
  from lkE have ng: "d \<notin> ghost_datatypes env"
    by (simp split: if_splits)
  have lkC: "fmlookup (TE_DataCtors ?E) ctor = Some (d, tyvars, payloadTy)"
    unfolding erase_ghost_tyenv_ctor_lookup using lk ng by simp

  \<comment> \<open>The payload type is well-kinded in the erased environment: it is ground,
      and neither the declared payload type nor a type argument mentions a
      ghost datatype.\<close>
  have pt_ground: "type_tyvars ?pt = {}" by (rule value_has_type_ground[OF pv])
  have pt_wk: "is_well_kinded env ?pt" by (rule value_has_type_well_kinded[OF pv wf])
  have "type_datatypes payloadTy \<inter> ghost_datatypes env = {}"
    by (rule is_runtime_type_g_datatypes[OF nonghost_ctor_payload_runtime[OF wf lk ng]])
  moreover have "type_datatypes t \<inter> ghost_datatypes env = {}" if "t \<in> set args" for t
  proof -
    have "is_well_kinded ?E t" using wksE that by (simp add: list_all_iff)
    then show ?thesis by (rule is_well_kinded_erase_ghost_tyenv_datatypes)
  qed
  ultimately have pt_dts: "type_datatypes ?pt \<inter> ghost_datatypes env = {}"
    using type_datatypes_apply_subst_zip[of tyvars args payloadTy] by blast
  have pt_wkE: "is_well_kinded ?E ?pt"
    by (rule is_well_kinded_erase_ghost_tyenv_ground[OF pt_ground pt_wk pt_dts])
  have "value_has_type ?E payload ?pt" by (rule CV_Variant.IH[OF pv pt_wkE])
  from value_has_type_VariantI[OF lkC len wksE grs this] show ?case unfolding ty .
next
  case (CV_Array al sizes valuesMap)
  let ?E = "erase_ghost_tyenv env"
  from CV_Array.prems(1) obtain elemTy dims where
      ty: "ty = CoreTy_Array elemTy dims" and
      rest: "al = allocatable_dims dims" "type_tyvars elemTy = {}"
            "array_dims_well_kinded dims" "fmap_matches_sizes sizes valuesMap"
            "sizes_match_dims sizes dims" and
      elems: "\<forall>idx val. fmlookup valuesMap idx = Some val \<longrightarrow> value_has_type env val elemTy"
    by (cases ty) auto
  from CV_Array.prems(2) have wkE: "is_well_kinded ?E elemTy" by (simp add: ty)
  have "\<forall>idx val. fmlookup valuesMap idx = Some val \<longrightarrow> value_has_type ?E val elemTy"
  proof (intro allI impI)
    fix idx val assume lk: "fmlookup valuesMap idx = Some val"
    then have "val \<in> fmran' valuesMap" by (rule fmran'I)
    moreover have "value_has_type env val elemTy" using elems lk by blast
    ultimately show "value_has_type ?E val elemTy" using CV_Array.IH wkE by blast
  qed
  with rest wkE show ?case by (simp add: ty)
next
  case (CV_Int i)
  then show ?case by simp
next
  case (CV_Real r)
  then show ?case by simp
next
  case (CV_Extern n l k)
  then show ?case by simp
qed

end
