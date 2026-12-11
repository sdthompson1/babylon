theory SizeFitsPayload
  imports RepValDefault
begin

(* ========================================================================== *)
(* The payload of a datatype that fits also fits                              *)
(* ========================================================================== *)

(* size_fits of a datatype instance speaks of the payload of a constructor
   uninstantiated, under the sizes of the type arguments. This theory shows
   that the payload instantiated by substitution, as value_has_type and
   init_value have it, fits too (size_fits_payload). *)


section \<open>Substitution\<close>

(* A substituted type fits when the type fits under the sizes of the
   substituted variables and the types substituted for its variables fit. *)
lemma tsz_fits_subst:
  "tsz_fits fuel env P (subst_sizes fuel env P sz subst) ty
   \<Longrightarrow> (\<And>v t. v \<in> type_tyvars ty \<Longrightarrow> fmlookup subst v = Some t \<Longrightarrow> tsz_fits fuel env P sz t)
   \<Longrightarrow> tsz_fits fuel env P sz (apply_subst subst ty)"
proof (induction ty)
  case (CoreTy_Datatype dtName args)
  let ?sz' = "subst_sizes fuel env P sz subst"
  have e: "map (tsz fuel env P sz) (map (apply_subst subst) args) = map (tsz fuel env P ?sz') args"
    unfolding map_map by (intro map_cong refl) (simp add: tsz_subst)
  have s: "tsz fuel env P sz (CoreTy_Datatype dtName (map (apply_subst subst) args))
           = tsz fuel env P ?sz' (CoreTy_Datatype dtName args)"
    using tsz_subst[of fuel env P sz subst "CoreTy_Datatype dtName args"] by simp
  have args_fit: "list_all (tsz_fits fuel env P sz) (map (apply_subst subst) args)"
    unfolding list_all_iff
  proof
    fix a assume "a \<in> set (map (apply_subst subst) args)"
    then obtain x where x: "x \<in> set args" and a: "a = apply_subst subst x" by auto
    have fx: "tsz_fits fuel env P ?sz' x" by (rule tsz_fits_Datatype_arg[OF CoreTy_Datatype.prems(1) x])
    show "tsz_fits fuel env P sz a"
      unfolding a by (rule CoreTy_Datatype.IH[OF x fx]) (rule CoreTy_Datatype.prems(2), use x in auto)
  qed
  show ?case
    using CoreTy_Datatype.prems(1) args_fit
    unfolding apply_subst.simps tsz_fits.simps(1) e s by simp
next
  case (CoreTy_Record flds)
  let ?sz' = "subst_sizes fuel env P sz subst"
  have s: "tsz fuel env P sz (apply_subst subst (CoreTy_Record flds)) = tsz fuel env P ?sz' (CoreTy_Record flds)"
    by (rule tsz_subst)
  have lt: "tsz fuel env P sz (apply_subst subst (CoreTy_Record flds)) < u64_max"
    unfolding s using CoreTy_Record.prems(1) by simp
  have flds_fit: "tsz_fits fuel env P sz (apply_subst subst (snd fld))" if fld: "fld \<in> set flds" for fld
  proof (rule CoreTy_Record.IH[OF fld snds.intros])
    show "tsz_fits fuel env P ?sz' (snd fld)" by (rule tsz_fits_Record_fld[OF CoreTy_Record.prems(1) fld])
  next
    fix v t assume "v \<in> type_tyvars (snd fld)" and lk: "fmlookup subst v = Some t"
    then have "v \<in> type_tyvars (CoreTy_Record flds)" using fld by (cases fld) force
    then show "tsz_fits fuel env P sz t" using lk by (rule CoreTy_Record.prems(2))
  qed
  show ?case
    using lt flds_fit by (simp add: list_all_iff case_prod_beta)
next
  case (CoreTy_Array elemTy dims)
  have s: "tsz fuel env P sz (apply_subst subst elemTy) = tsz fuel env P (subst_sizes fuel env P sz subst) elemTy"
    by (rule tsz_subst)
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    have "tsz_fits fuel env P sz (apply_subst subst elemTy)"
      by (rule CoreTy_Array.IH) (use CoreTy_Array.prems True in auto)
    then show ?thesis using CoreTy_Array.prems(1) True by (simp add: s)
  next
    case False
    then show ?thesis using CoreTy_Array.prems(1) by simp
  qed
next
  case (CoreTy_Var v)
  show ?case
  proof (cases "fmlookup subst v")
    case None
    then show ?thesis using CoreTy_Var.prems(1) by (simp add: subst_sizes_def)
  next
    case (Some t)
    have "tsz_fits fuel env P sz t" by (rule CoreTy_Var.prems(2)[OF _ Some]) simp
    then show ?thesis using Some by simp
  qed
qed simp_all


section \<open>Enough fuel\<close>

lemma ctor_tsz_fits_cong:
  assumes "\<And>x tyvars payloadTy. fmlookup (TE_DataCtors env) ctor = Some (x, tyvars, payloadTy)
             \<Longrightarrow> tsz_fits fuel env P (tyvar_sizes tyvars as) payloadTy = tsz_fits fuel' env P (tyvar_sizes tyvars as) payloadTy"
  shows "ctor_tsz_fits fuel env P as ctor = ctor_tsz_fits fuel' env P as ctor"
  using assms unfolding ctor_tsz_fits_def by (auto split: option.splits)

(* One more unit of fuel changes nothing once the fuel exceeds every rank
   (cf. tsz_Suc_stable). *)
lemma tsz_fits_Suc_stable:
  assumes rank: "dt_rank_ok env r"
  shows "dt_bounded r fuel ty \<Longrightarrow> tsz_fits (Suc fuel) env P sz ty = tsz_fits fuel env P sz ty"
proof (induction fuel arbitrary: ty sz)
  case 0
  then show ?case
  proof (induction ty)
    case (CoreTy_Datatype dtName args)
    then show ?case using CoreTy_Datatype.prems[unfolded dt_bounded_def, THEN bspec, of dtName] by simp
  next
    case (CoreTy_Record flds)
    have s: "tsz (Suc 0) env P sz (CoreTy_Record flds) = tsz 0 env P sz (CoreTy_Record flds)"
      by (rule tsz_Suc_stable[OF rank CoreTy_Record.prems])
    have "\<And>fld. fld \<in> set flds \<Longrightarrow> tsz_fits (Suc 0) env P sz (snd fld) = tsz_fits 0 env P sz (snd fld)"
      by (rule record_fld_IH2[OF CoreTy_Record.IH]) (auto intro: dt_bounded_fld[OF CoreTy_Record.prems])
    then show ?case unfolding tsz_fits.simps s by (simp add: list_all_iff)
  next
    case (CoreTy_Array elemTy dims)
    have b: "dt_bounded r 0 elemTy" by (rule dt_bounded_elem[OF CoreTy_Array.prems])
    have s: "tsz (Suc 0) env P sz elemTy = tsz 0 env P sz elemTy" by (rule tsz_Suc_stable[OF rank b])
    show ?case unfolding tsz_fits.simps s CoreTy_Array.IH[OF b] ..
  qed simp_all
next
  case (Suc fuel)
  note IH_fuel = Suc.IH
  from Suc.prems show ?case
  proof (induction ty)
    case (CoreTy_Datatype dtName args)
    define as where "as = map (tsz (Suc fuel) env P sz) args"
    have args_eq: "map (tsz (Suc (Suc fuel)) env P sz) args = as"
      unfolding as_def using CoreTy_Datatype.prems dt_bounded_args tsz_Suc_stable[OF rank]
      by (intro map_cong) auto
    have s: "tsz (Suc (Suc fuel)) env P sz (CoreTy_Datatype dtName args)
             = tsz (Suc fuel) env P sz (CoreTy_Datatype dtName args)"
      by (rule tsz_Suc_stable[OF rank CoreTy_Datatype.prems])
    have args_fit: "list_all (tsz_fits (Suc (Suc fuel)) env P sz) args = list_all (tsz_fits (Suc fuel) env P sz) args"
      unfolding list_all_iff using CoreTy_Datatype.IH dt_bounded_args[OF CoreTy_Datatype.prems] by blast
    have ctors: "\<And>ctor. ctor \<in> set (dt_ctors env dtName) \<Longrightarrow>
            ctor_tsz_fits (Suc fuel) env P as ctor = ctor_tsz_fits fuel env P as ctor"
    proof -
      fix ctor assume c: "ctor \<in> set (dt_ctors env dtName)"
      show "ctor_tsz_fits (Suc fuel) env P as ctor = ctor_tsz_fits fuel env P as ctor"
      proof (rule ctor_tsz_fits_cong)
        fix x tyvars payloadTy
        assume lk: "fmlookup (TE_DataCtors env) ctor = Some (x, tyvars, payloadTy)"
        show "tsz_fits (Suc fuel) env P (tyvar_sizes tyvars as) payloadTy = tsz_fits fuel env P (tyvar_sizes tyvars as) payloadTy"
          by (rule IH_fuel[OF dt_bounded_payload[OF rank CoreTy_Datatype.prems c lk]])
      qed
    qed
    have ctors_fit: "list_all (ctor_tsz_fits (Suc fuel) env P as) (dt_ctors env dtName)
                     = list_all (ctor_tsz_fits fuel env P as) (dt_ctors env dtName)"
      unfolding list_all_iff using ctors by blast
    show ?case
      unfolding tsz_fits_Suc_Datatype[of "Suc fuel"] tsz_fits_Suc_Datatype[of fuel] args_eq as_def[symmetric]
                s args_fit ctors_fit ..
  next
    case (CoreTy_Record flds)
    have s: "tsz (Suc (Suc fuel)) env P sz (CoreTy_Record flds) = tsz (Suc fuel) env P sz (CoreTy_Record flds)"
      by (rule tsz_Suc_stable[OF rank CoreTy_Record.prems])
    have "\<And>fld. fld \<in> set flds \<Longrightarrow> tsz_fits (Suc (Suc fuel)) env P sz (snd fld) = tsz_fits (Suc fuel) env P sz (snd fld)"
      by (rule record_fld_IH2[OF CoreTy_Record.IH]) (auto intro: dt_bounded_fld[OF CoreTy_Record.prems])
    then show ?case unfolding tsz_fits.simps s by (simp add: list_all_iff)
  next
    case (CoreTy_Array elemTy dims)
    have b: "dt_bounded r (Suc fuel) elemTy" by (rule dt_bounded_elem[OF CoreTy_Array.prems])
    have s: "tsz (Suc (Suc fuel)) env P sz elemTy = tsz (Suc fuel) env P sz elemTy" by (rule tsz_Suc_stable[OF rank b])
    show ?case unfolding tsz_fits.simps s CoreTy_Array.IH[OF b] ..
  qed simp_all
qed


section \<open>The payload\<close>

(* The instantiated payload of a constructor of a datatype that fits. *)
theorem size_fits_payload:
  assumes acyc: "datatypes_acyclic env" and tabs: "dt_tables_ok env"
    and sf: "size_fits env P sz (CoreTy_Datatype dt args)"
    and ctor: "ctor \<in> set (dt_ctors env dt)"
    and lk: "fmlookup (TE_DataCtors env) ctor = Some (dt', tyvars, payloadTy)"
    and len: "length tyvars = length args"
  shows "size_fits env P sz (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)"
proof -
  from datatypes_acyclic_rank[OF acyc] obtain r where
    rank: "dt_rank_ok env r" and bnd: "\<forall>d. r d \<le> length (dt_known env)" by blast
  obtain n where n: "dt_fuel env = Suc n" using dt_fuel_pos[of env] by (cases "dt_fuel env") auto
  have bnd_ty: "dt_bounded r (Suc n) (CoreTy_Datatype dt args)"
    using dt_bounded_dt_fuel[OF bnd] n by simp
  have dist: "distinct tyvars"
    using tabs lk unfolding dt_tables_ok_def tyenv_ctor_tyvars_distinct_def by blast
  have wk: "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars \<rparr>) payloadTy"
    using tabs lk unfolding dt_tables_ok_def tyenv_payloads_well_kinded_def by blast
  have sub: "type_tyvars payloadTy \<subseteq> set tyvars"
    using is_well_kinded_type_tyvars_subset[OF wk] tabs unfolding dt_tables_ok_def
    by (simp add: fset_of_list.rep_eq)
  let ?as = "map (tsz (Suc n) env P sz) args"
  let ?sub = "fmap_of_list (zip tyvars args)"
  have sf': "tsz_fits (Suc n) env P sz (CoreTy_Datatype dt args)" using sf unfolding size_fits_def n .
  have pay: "tsz_fits n env P (tyvar_sizes tyvars ?as) payloadTy"
    by (rule tsz_fits_Datatype_payload[OF sf' ctor lk])
  have pb: "dt_bounded r n payloadTy" by (rule dt_bounded_payload[OF rank bnd_ty ctor lk])
  have pay': "tsz_fits (Suc n) env P (tyvar_sizes tyvars ?as) payloadTy"
    unfolding tsz_fits_Suc_stable[OF rank pb] by (rule pay)
  have eq: "subst_sizes (Suc n) env P sz ?sub v = tyvar_sizes tyvars ?as v" if v: "v \<in> type_tyvars payloadTy" for v
  proof -
    from v sub have "v \<in> set tyvars" by blast
    then obtain i where i: "i < length tyvars" "tyvars ! i = v" by (meson in_set_conv_nth)
    have lk1: "map_of (zip tyvars args) v = Some (args ! i)"
      using map_of_zip_nth[OF len dist, of i] i len by simp
    have lk2: "map_of (zip tyvars ?as) v = Some (tsz (Suc n) env P sz (args ! i))"
      using map_of_zip_nth[of tyvars ?as i] i len dist by simp
    show ?thesis using lk1 lk2 by (simp add: subst_sizes_def tyvar_sizes_def fmlookup_of_list)
  qed
  have c: "tsz_fits (Suc n) env P (subst_sizes (Suc n) env P sz ?sub) payloadTy
           = tsz_fits (Suc n) env P (tyvar_sizes tyvars ?as) payloadTy"
    by (rule tsz_fits_cong_sz) (rule eq)
  have pay'': "tsz_fits (Suc n) env P (subst_sizes (Suc n) env P sz ?sub) payloadTy"
    unfolding c by (rule pay')
  have "tsz_fits (Suc n) env P sz (apply_subst ?sub payloadTy)"
  proof (rule tsz_fits_subst[OF pay''])
    fix v t assume "fmlookup ?sub v = Some t"
    then have "(v, t) \<in> set (zip tyvars args)" by (simp add: fmlookup_of_list map_of_SomeD)
    then have "t \<in> set args" by (rule set_zip_rightD)
    then show "tsz_fits (Suc n) env P sz t" by (rule tsz_fits_Datatype_arg[OF sf'])
  qed
  then show ?thesis unfolding size_fits_def n .
qed

end
