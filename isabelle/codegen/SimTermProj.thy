theory SimTermProj
  imports SimPlace
begin

(* ========================================================================== *)
(* The simulation of terms: projections and casts *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

(* The cases of the three projections (of a record field, of a variant
   payload, of an array element) and of the cast, for the three claims
   about them: term_sim (lower_term), place_sim (lower_addr, the place of a
   value) and lvalue_sim (lower_addr, the location of an lvalue).

   All of them have the same shape. The base is lowered with lower_addr
   (lower_term for the cast in lower_term), which gives a place of the
   base's value; one step lemma of SimPlace.thy gives the place of the
   part; the term claim loads from it (load_at). *)


section \<open>Helpers: the type of one step of a path\<close>

(* The type that type_at_path gives for one step from an instantiated type,
   for each of the four steps, in terms of the static types. *)
lemma step_type_field:
  "map_of flds f = Some fty \<Longrightarrow>
   type_at_path env (apply_subst \<sigma> (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (apply_subst \<sigma> fty)"
  by (simp add: map_of_map)

lemma step_type_payload:
  assumes wf: "tyenv_well_formed env" and na: "TE_AbstractTypes env = {||}"
    and ct: "fmlookup (TE_DataCtors env) c = Some (dtName, tyvars, payloadTy)"
    and len: "length targs = length tyvars"
  shows "type_at_path env (apply_subst \<sigma> (CoreTy_Datatype dtName targs)) [LVPath_VariantProj c]
         = Some (apply_subst \<sigma> (apply_subst (fmap_of_list (zip tyvars targs)) payloadTy))"
proof -
  have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars \<rparr>) payloadTy"
    using wf ct unfolding tyenv_well_formed_def tyenv_payloads_well_kinded_def by blast
  then have pwk: "is_well_kinded (env \<lparr> TE_TypeVars := fset_of_list tyvars \<rparr>) payloadTy"
    by (simp add: na)
  have sub: "type_tyvars payloadTy \<subseteq> set tyvars"
    using is_well_kinded_type_tyvars_subset[OF pwk] by (simp add: fset_of_list.rep_eq)
  have dist: "distinct tyvars"
    using wf ct unfolding tyenv_well_formed_def tyenv_ctor_tyvars_distinct_def by blast
  have "apply_subst (fmap_of_list (zip tyvars (map (apply_subst \<sigma>) targs))) payloadTy
        = apply_subst \<sigma> (apply_subst (fmap_of_list (zip tyvars targs)) payloadTy)"
    by (rule apply_subst_compose_zip[OF len[symmetric] sub dist])
  then show ?thesis using ct by simp
qed

lemma step_type_index:
  "type_at_path env (apply_subst \<sigma> (CoreTy_Array elemTy dims)) [LVPath_ArrayProj idx] = Some (apply_subst \<sigma> elemTy)"
  by simp

lemma step_type_cast:
  assumes "cast_ok env (CoreTy_Array elemTy dims) (CoreTy_Array elemTy' dims')"
  shows "elemTy' = elemTy"
    and "type_at_path env (apply_subst \<sigma> (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
         = Some (apply_subst \<sigma> (CoreTy_Array elemTy dims'))"
proof -
  from assms have e: "elemTy' = elemTy" and dc: "list_all2 dim_cast_ok dims dims'"
    and wk: "is_well_kinded env (CoreTy_Array elemTy' dims')"
    by (cases rule: cast_ok_cases; simp)+
  show "elemTy' = elemTy" by (rule e)
  have "array_dims_well_kinded dims'" using wk by simp
  moreover have "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
    using dim_cast_ok_allocatable_dims[OF dc] by blast
  ultimately show "type_at_path env (apply_subst \<sigma> (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
         = Some (apply_subst \<sigma> (CoreTy_Array elemTy dims'))"
    by simp
qed


section \<open>Helpers: typing\<close>

(* variant_proj_typed with the number of the type arguments. *)
lemma variant_proj_typed_len:
  assumes "core_term_type env NotGhost (CoreTm_VariantProj t c) = Some ty"
  obtains dtName args tyvars payloadTy where "core_term_type env NotGhost t = Some (CoreTy_Datatype dtName args)"
    and "fmlookup (TE_DataCtors env) c = Some (dtName, tyvars, payloadTy)"
    and "length args = length tyvars"
    and "ty = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
  using assms by (auto split: option.splits CoreType.splits if_splits intro: that)

(* A cast to an array type is a cast between array types with the same
   element type. *)
lemma array_cast_typed:
  assumes "core_term_type env NotGhost (CoreTm_Cast ty t) = Some ty'"
    and "core_term_type env NotGhost t = Some fromTy" and "is_array_type ty"
  obtains elemTy dims dims' where "fromTy = CoreTy_Array elemTy dims" and "ty = CoreTy_Array elemTy dims'"
    and "ty' = ty" and "cast_ok env (CoreTy_Array elemTy dims) (CoreTy_Array elemTy dims')"
proof -
  from cast_typed[OF assms(1)] assms(2) have ty': "ty' = ty" and co: "cast_ok env fromTy ty" by auto
  from co show thesis
  proof (cases rule: cast_ok_cases)
    case Num
    with assms(3) show ?thesis by (cases ty) auto
  next
    case (Array elemTy dims dims')
    show ?thesis by (rule that[OF Array(1,2) ty' co[unfolded Array(1,2)]])
  qed
qed

(* The path that interp_lvalue gives for a typed lvalue (in either mode)
   leads, in the store typing, to the instantiated static type of the
   lvalue. (interp_writable_lvalue_sound of TypeSoundness.thy is this for
   writable lvalues.) *)
lemma interp_lvalue_path_type:
  fixes st :: "'w InterpState"
  assumes sme: "state_matches_env st env storeTyping" and wf: "tyenv_well_formed env"
  shows "interp_lvalue d fuel w st tm = Inr (adr, path) \<Longrightarrow> core_term_type env NotGhost tm = Some ty
         \<Longrightarrow> adr < length (IS_Store st)
             \<and> type_at_path env (storeTyping ! adr) path = Some (apply_subst (IS_TyArgs st) ty)"
proof (induction fuel arbitrary: tm adr path ty)
  case 0
  then show ?case by simp
next
  case (Suc k)
  note ev = Suc.prems(1) and ty = Suc.prems(2)
  let ?\<sigma> = "IS_TyArgs st"
  have na: "TE_AbstractTypes env = {||}" using sme unfolding state_matches_env_def by blast
  \<comment> \<open>a projection or a cast: one more step from the base's path\<close>
  have snoc: "adr < length (IS_Store st)
              \<and> type_at_path env (storeTyping ! adr) (path1 @ [s]) = Some (apply_subst ?\<sigma> rty)"
    if l1: "interp_lvalue d k w st t1 = Inr (adr, path1)" and t1: "core_term_type env NotGhost t1 = Some bty"
      and stp: "type_at_path env (apply_subst ?\<sigma> bty) [s] = Some (apply_subst ?\<sigma> rty)"
    for t1 path1 bty s rty
  proof -
    from Suc.IH[OF l1 t1] have a: "adr < length (IS_Store st)"
      and tp: "type_at_path env (storeTyping ! adr) path1 = Some (apply_subst ?\<sigma> bty)" by simp_all
    show ?thesis using TypeSoundnessHelpers1.type_at_path_append[OF tp, of "[s]"] stp a by simp
  qed
  show ?case
  proof (cases tm)
    case (CoreTm_Var x)
    from var_typed[OF ty[unfolded CoreTm_Var]] have lk: "tyenv_lookup_var env x = Some ty" .
    from ev have cs: "(fmlookup (IS_Locals st) x = Some adr \<and> path = [])
                      \<or> (fmlookup (IS_Locals st) x = None \<and> fmlookup (IS_Refs st) x = Some (adr, path))"
      unfolding CoreTm_Var by (auto split: if_splits option.splits)
    have "fmlookup (TE_LocalVars env) x \<noteq> None"
      using cs sme unfolding state_matches_env_def no_extra_local_vars_def by auto
    then have "fmlookup (TE_LocalVars env) x = Some ty" using lk unfolding tyenv_lookup_var_def by auto
    then have "local_var_in_state_with_type st env storeTyping x ty"
      using sme unfolding state_matches_env_def local_vars_exist_in_state_def by blast
    then show ?thesis using cs unfolding local_var_in_state_with_type_def by (auto simp: Let_def)
  next
    case (CoreTm_RecordProj t f)
    from ev obtain path1 where l1: "interp_lvalue d k w st t = Inr (adr, path1)"
      and p: "path = path1 @ [LVPath_RecordProj f]"
      unfolding CoreTm_RecordProj by (auto split: sum.splits)
    from record_proj_typed[OF ty[unfolded CoreTm_RecordProj]] obtain flds where
      t1: "core_term_type env NotGhost t = Some (CoreTy_Record flds)" and mo: "map_of flds f = Some ty"
      by blast
    show ?thesis unfolding p by (rule snoc[OF l1 t1 step_type_field[OF mo]])
  next
    case (CoreTm_VariantProj t c)
    from ev obtain path1 where l1: "interp_lvalue d k w st t = Inr (adr, path1)"
      and p: "path = path1 @ [LVPath_VariantProj c]"
      unfolding CoreTm_VariantProj by (auto split: sum.splits)
    from variant_proj_typed_len[OF ty[unfolded CoreTm_VariantProj]] obtain dtName args tyvars payloadTy where
      t1: "core_term_type env NotGhost t = Some (CoreTy_Datatype dtName args)"
      and ct: "fmlookup (TE_DataCtors env) c = Some (dtName, tyvars, payloadTy)"
      and len: "length args = length tyvars"
      and tyeq: "ty = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
      by blast
    show ?thesis unfolding p tyeq by (rule snoc[OF l1 t1 step_type_payload[OF wf na ct len]])
  next
    case (CoreTm_ArrayProj t idxs)
    from ev obtain path1 idx where l1: "interp_lvalue d k w st t = Inr (adr, path1)"
      and p: "path = path1 @ [LVPath_ArrayProj idx]"
      unfolding CoreTm_ArrayProj by (auto split: sum.splits)
    from array_proj_typed[OF ty[unfolded CoreTm_ArrayProj]] obtain dims where
      t1: "core_term_type env NotGhost t = Some (CoreTy_Array ty dims)"
      by blast
    show ?thesis unfolding p by (rule snoc[OF l1 t1 step_type_index])
  next
    case (CoreTm_Cast cty t)
    from ev obtain ety' dims' path1 where c: "cty = CoreTy_Array ety' dims'"
      and l1: "interp_lvalue d k w st t = Inr (adr, path1)"
      and p: "path = path1 @ [LVPath_ArrayCast dims']"
      unfolding CoreTm_Cast by (auto split: sum.splits CoreType.splits)
    from cast_typed[OF ty[unfolded CoreTm_Cast]] obtain fromTy where
      t1: "core_term_type env NotGhost t = Some fromTy" by blast
    have arr: "is_array_type cty" unfolding c by simp
    from array_cast_typed[OF ty[unfolded CoreTm_Cast] t1 arr] obtain ety dims dims2 where
      f: "fromTy = CoreTy_Array ety dims" and c2: "cty = CoreTy_Array ety dims2" and tyeq: "ty = cty"
      and co: "cast_ok env (CoreTy_Array ety dims) (CoreTy_Array ety dims2)"
      by blast
    have d2: "dims2 = dims'" using c c2 by simp
    show ?thesis unfolding p tyeq c2 d2
      by (rule snoc[OF l1 t1[unfolded f] step_type_cast(2)[OF co[unfolded d2]]])
  qed (use ev in simp_all)
qed

(* The index list of a path step, from the Core index values. *)
lemma interpret_index_vals_nth:
  "interpret_index_vals vs = Inr idx \<Longrightarrow>
   length idx = length vs \<and> (\<forall>i < length vs. vs ! i = CV_FiniteInt Unsigned IntBits_64 (idx ! i))"
proof (induction vs arbitrary: idx rule: interpret_index_vals.induct)
  case 1
  then show ?case by simp
next
  case (2 i rest)
  from "2.prems" obtain r where r: "interpret_index_vals rest = Inr r" and idx: "idx = i # r"
    by (auto split: sum.splits)
  from "2.IH"[OF r] show ?case unfolding idx by (auto simp: nth_Cons split: nat.splits)
qed simp_all


section \<open>Helpers: the interpreter on an array projection\<close>

(* A successful evaluation of an array projection, taken apart. *)
lemma interp_ArrayProj_InrE:
  assumes "interp_term d (Suc k) st (CoreTm_ArrayProj t idxs) = Inr v"
  obtains al sizes elems ivs idx where "interp_term d k st t = Inr (CV_Array al sizes elems)"
    and "interp_term_list d k st idxs = Inr ivs" and "interpret_index_vals ivs = Inr idx"
    and "fmlookup elems idx = Some v"
proof -
  from assms obtain al sizes elems where ev1: "interp_term d k st t = Inr (CV_Array al sizes elems)"
    by (auto split: sum.splits CoreValue.splits)
  from assms ev1 obtain ivs where vpl: "value_position_list st (interp_term_list d k st idxs) = Inr ivs"
    by (auto split: sum.splits)
  from assms ev1 vpl obtain idx where iv: "interpret_index_vals ivs = Inr idx"
    by (auto split: sum.splits)
  from assms ev1 vpl iv have lk: "fmlookup elems idx = Some v"
    by (auto split: option.splits)
  show thesis by (rule that[OF ev1 value_position_list_InrD[OF vpl] iv lk])
qed

(* The location of an array projection, taken apart. *)
lemma interp_lvalue_ArrayProj_InrE:
  assumes "interp_lvalue d (Suc k) w st (CoreTm_ArrayProj t idxs) = Inr (adr, path)"
  obtains path1 ivs idx where "interp_lvalue d k w st t = Inr (adr, path1)"
    and "interp_term_list d k st idxs = Inr ivs" and "interpret_index_vals ivs = Inr idx"
    and "path = path1 @ [LVPath_ArrayProj idx]"
proof -
  from assms obtain path1 where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
    by (auto split: sum.splits)
  from assms lv1 obtain ivs where vpl: "value_position_list st (interp_term_list d k st idxs) = Inr ivs"
    by (auto split: sum.splits)
  from assms lv1 vpl obtain idx where iv: "interpret_index_vals ivs = Inr idx"
    by (auto split: sum.splits)
  from assms lv1 vpl iv have p: "path = path1 @ [LVPath_ArrayProj idx]" by simp
  show thesis by (rule that[OF lv1 value_position_list_InrD[OF vpl] iv p])
qed


context codegen_sim
begin

section \<open>Helpers: the relation\<close>

lemma term_szok_type:
  assumes "term_szok cg st t" and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty"
  shows "szok st ty"
  by (rule term_all_type[OF assms(1)]) (use assms(2) in simp)

(* The location of a typed lvalue: its cell exists, and its path leads to
   its instantiated static type in the frame map's typing of the cell. *)
lemma fr_lvalue_typed:
  assumes fr: "frame_rel cg fm st ms" and ty: "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty"
    and lv: "interp_lvalue d fuel w st tm = Inr (adr, path)"
  shows "adr < length (IS_Store st)" and "type_at_path genv (FM_Typing fm ! adr) path = Some (ity st ty)"
    and "type_at_path genv (cell_ty fm adr) (cell_pfx fm adr @ path) = Some (ity st ty)"
proof -
  note r = interp_lvalue_path_type[OF fr_matches[OF fr] fr_wf[OF fr] lv ty]
  show a: "adr < length (IS_Store st)" using r by simp
  have "type_at_path genv (FM_Typing fm ! adr) path = type_at_path (CG_TyEnv cg) (FM_Typing fm ! adr) path"
    by (rule type_at_path_cong_env[OF same_tablesD(2)[OF fr_tables[OF fr]]])
  then show t: "type_at_path genv (FM_Typing fm ! adr) path = Some (ity st ty)" using r by simp
  from frame_rel_cell_loc[OF fr a] obtain r0 ty0 pfx v0 where
    cl: "\<And>path. cell_loc fm adr path = (r0, ty0, pfx @ path)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r0) ty0 v0"
    and gv: "get_value_at_path v0 pfx = Inr (IS_Store st ! adr)"
    and tb: "type_at_path genv ty0 pfx = Some (FM_Typing fm ! adr)"
    and vt: "value_has_type genv v0 ty0" by blast
  show "type_at_path genv (cell_ty fm adr) (cell_pfx fm adr @ path) = Some (ity st ty)"
    unfolding cell_parts_loc[OF cl] cell_loc_path(2)[OF gv tb] by (rule t)
qed

(* The value at the place of an lvalue whose path is valid. *)
lemma lvalue_base_val:
  assumes fr: "frame_rel cg fm st ms" and ty: "core_term_type (CG_TyEnv cg) NotGhost t = Some ty"
    and lv: "interp_lvalue d k w st t = Inr (adr, path)"
    and gp: "get_value_at_path (IS_Store st ! adr) path = Inr v1"
    and sub: "FM_Foot fm \<subseteq> F"
    and po: "place_of F genv enc (MS_Mem ms) (cell_ty fm adr) (cell_ptr fm adr) (cell_pfx fm adr @ path) q1"
  shows "val_at F ms q1 (ity st ty) v1"
proof -
  note lt = fr_lvalue_typed[OF fr ty lv]
  from frame_rel_cell_loc[OF fr lt(1)] obtain r0 ty0 pfx v0 where
    cl: "\<And>path. cell_loc fm adr path = (r0, ty0, pfx @ path)"
    and va0: "val_at (FM_Foot fm) ms (region_ptr r0) ty0 v0"
    and gv: "get_value_at_path v0 pfx = Inr (IS_Store st ! adr)"
    and tb: "type_at_path genv ty0 pfx = Some (FM_Typing fm ! adr)"
    and vt: "value_has_type genv v0 ty0" by blast
  note parts = cell_parts_loc[OF cl]
  have c: "val_at F ms (cell_ptr fm adr) (cell_ty fm adr) v0"
    unfolding parts by (rule val_at_mono[OF va0 sub])
  have gp': "get_value_at_path v0 (cell_pfx fm adr @ path) = Inr v1"
    unfolding parts cell_loc_path(1)[OF gv tb] by (rule gp)
  from place_of_val_at[OF c po gp'] obtain ty' where
    t': "type_at_path genv (cell_ty fm adr) (cell_pfx fm adr @ path) = Some ty'" and va: "val_at F ms q1 ty' v1"
    by blast
  from t' lt(3) have "ty' = ity st ty" by simp
  with va show ?thesis by simp
qed

(* A place of a path, established after the first of two runs, in the state
   after the second. *)
lemma place_of_later:
  assumes "frame_rel cg fm st ms" and "mext ms ms1" and "mext ms1 ms2"
    and "place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) ty q0 path q"
  shows "place_of (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) ty q0 path q"
  by (rule place_of_mono[OF place_of_agree[OF keeps_agree[OF later_keeps[OF assms(1-3)]] assms(4)]
                            later_sub1[OF assms(2,3)]])

(* An address expression, established after the first of two runs, in the
   state after the second. *)
lemma ptr_later:
  assumes fr: "frame_rel cg fm st ms" and ext1: "mext ms ms1" and ext2: "mext ms1 ms2"
    and stb: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
    and ev: "eval_expr enc ms1 p = Some (MV_Ptr q)"
  shows "stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 p" and "eval_expr enc ms2 p = Some (MV_Ptr q)"
proof -
  note k = later_keeps[OF fr ext1 ext2]
  show "stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 p"
    by (rule stable_mono[OF stable_keeps(1)[OF stb k] later_sub1[OF ext1 ext2]])
  show "eval_expr enc ms2 p = Some (MV_Ptr q)" unfolding stable_keeps(2)[OF stb k] by (rule ev)
qed

(* The place claim's two conclusions in one: the value is at the place with
   respect to a set G of blocks inside the result's footprint, which is the
   set N of the term's own blocks unless the term is an lvalue. *)
lemma place_ok_own:
  assumes po: "place_ok F st ms p ty v"
    and own: "\<not> lv \<Longrightarrow> \<exists>q. eval_expr enc ms p = Some (MV_Ptr q) \<and> val_at N ms q (ity st ty) v"
    and N: "N \<subseteq> F"
  obtains G q where "G \<subseteq> F" and "eval_expr enc ms p = Some (MV_Ptr q)" and "stable F ms p"
    and "val_at G ms q (ity st ty) v" and "\<not> lv \<Longrightarrow> G = N"
proof -
  from po obtain q where ev: "eval_expr enc ms p = Some (MV_Ptr q)" and va: "val_at F ms q (ity st ty) v"
    and stb: "stable F ms p" by (rule place_okE)
  show thesis
  proof (cases lv)
    case True
    show ?thesis by (rule that[of F q]) (use ev va stb True in simp_all)
  next
    case False
    from own[OF False] ev have "val_at N ms q (ity st ty) v" by auto
    then show ?thesis by (rule that[OF N ev stb]) simp
  qed
qed

(* From one step to the place of the part. *)
lemma step_place_ok:
  assumes ev: "eval_expr enc ms a = Some (MV_Ptr q)" and stb: "stable F ms a"
    and stp: "step_place G genv enc (MS_Mem ms) ty1 q1 s q"
    and tp: "type_at_path genv ty1 [s] = Some (ity st ty)"
    and va: "val_at G ms q1 ty1 v1" and sg: "step_get v1 s = Some v" and sub: "G \<subseteq> F"
  shows "val_at G ms q (ity st ty) v" and "place_ok F st ms a ty v"
proof -
  show va': "val_at G ms q (ity st ty) v" by (rule step_place_val_at[OF va stp tp sg])
  show "place_ok F st ms a ty v" by (rule place_okI[OF ev val_at_mono[OF va' sub] stb])
qed


section \<open>The projection of a record field\<close>

(* The address of the field, from a place of the record. *)
lemma field_place:
  assumes fr: "frame_rel cg fm st ms"
    and tyt: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Record flds)" and sz: "term_szok cg st t"
    and mo: "map_of flds f = Some fty"
    and ev: "eval_expr enc ms p = Some (MV_Ptr q1)" and stb: "stable F ms p"
    and foot: "FM_Foot fm \<subseteq> F" and sub: "G \<subseteq> F"
    and va: "val_at G ms q1 (ity st (CoreTy_Record flds)) v1"
    and sg: "step_get v1 (LVPath_RecordProj f) = Some v"
  obtains q where "eval_expr enc ms (CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)) = Some (MV_Ptr q)"
    and "stable F ms (CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f))"
    and "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Record flds)) q1 (LVPath_RecordProj f) q"
    and "type_at_path genv (ity st (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (ity st fty)"
    and "val_at G ms q (ity st fty) v"
    and "place_ok F st ms (CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)) fty v"
proof -
  let ?a = "CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)"
  from step_field[OF fr fr_type_wk[OF fr tyt] term_szok_type[OF sz tyt] ev stb foot sub va mo] obtain q where
    ev': "eval_expr enc ms ?a = Some (MV_Ptr q)" and stb': "stable F ms ?a"
    and stp: "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Record flds)) q1 (LVPath_RecordProj f) q"
    and tp: "type_at_path genv (ity st (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (ity st fty)"
    by blast
  note r = step_place_ok[OF ev' stb' stp tp va sg sub]
  show thesis by (rule that[OF ev' stb' stp tp r])
qed

lemma term_sim_RecordProj:
  assumes IH: "place_sim k t"
  shows "term_sim (Suc k) (CoreTm_RecordProj t f)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_RecordProj t f) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_RecordProj t f) = Some ty"
    and sz: "term_szok cg st (CoreTm_RecordProj t f)"
    and ev: "interp_term d (Suc k) st (CoreTm_RecordProj t f) = Inr v"
  from record_proj_typed[OF ty] obtain flds where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Record flds)" and mo: "map_of flds f = Some ty"
    by blast
  let ?a = "\<lambda>p. CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)"
  from low ty1 mo obtain p where low1: "lower_addr cg t s = Inr ((S, p), s')" and e: "e = load_at ty (?a p)"
    by (auto simp: lower_term.simps ty_of_Inr cg_lift_Inr elim!: cg_bind_InrE split: prod.splits)
  from ev obtain vflds where ev1: "interp_term d k st t = Inr (CV_Record vflds)" and mv: "map_of vflds f = Some v"
    by (auto split: sum.splits CoreValue.splits option.splits)
  have sg: "step_get (CV_Record vflds) (LVPath_RecordProj f) = Some v" using mv by simp
  note sz1 = term_all_RecordProj[OF sz]
  from place_simD[OF IH low1 fr nm ty1 sz1 ev1] obtain ms' where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' p (CoreTy_Record flds) (CV_Record vflds)"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms'"
  have fr': "frame_rel cg fm st ms'" by (rule frame_rel_mext[OF fr ext])
  from po obtain q1 where evp: "eval_expr enc ms' p = Some (MV_Ptr q1)"
    and va: "val_at ?F ms' q1 (ity st (CoreTy_Record flds)) (CV_Record vflds)" and stb: "stable ?F ms' p"
    by (rule place_okE)
  from field_place[OF fr' ty1 sz1 mo evp stb _ subset_refl va sg] obtain q where
    po': "place_ok ?F st ms' (?a p) ty v"
    by blast
  have r: "res_ok ?F st ms' e ty v" unfolding e by (rule place_ok_load_at[OF po'])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    using run ext nm' r by blast
qed

lemma place_sim_RecordProj:
  assumes IH: "place_sim k t"
  shows "place_sim (Suc k) (CoreTm_RecordProj t f)"
proof (rule place_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_addr cg (CoreTm_RecordProj t f) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_RecordProj t f) = Some ty"
    and sz: "term_szok cg st (CoreTm_RecordProj t f)"
    and ev: "interp_term d (Suc k) st (CoreTm_RecordProj t f) = Inr v"
  from record_proj_typed[OF ty] obtain flds where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Record flds)" and mo: "map_of flds f = Some ty"
    by blast
  from low ty1 obtain p where low1: "lower_addr cg t s = Inr ((S, p), s')"
    and a: "a = CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from ev obtain vflds where ev1: "interp_term d k st t = Inr (CV_Record vflds)" and mv: "map_of vflds f = Some v"
    by (auto split: sum.splits CoreValue.splits option.splits)
  have sg: "step_get (CV_Record vflds) (LVPath_RecordProj f) = Some v" using mv by simp
  note sz1 = term_all_RecordProj[OF sz]
  from place_simD[OF IH low1 fr nm ty1 sz1 ev1] obtain ms' where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' p (CoreTy_Record flds) (CV_Record vflds)"
    and own: "\<not> is_lvalue t \<Longrightarrow>
           \<exists>q. eval_expr enc ms' p = Some (MV_Ptr q)
               \<and> val_at (new_blocks ms ms') ms' q (ity st (CoreTy_Record flds)) (CV_Record vflds)"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms'"
  have fr': "frame_rel cg fm st ms'" by (rule frame_rel_mext[OF fr ext])
  from place_ok_own[OF po own] obtain G q1 where G: "G \<subseteq> ?F" and evp: "eval_expr enc ms' p = Some (MV_Ptr q1)"
    and stb: "stable ?F ms' p" and va: "val_at G ms' q1 (ity st (CoreTy_Record flds)) (CV_Record vflds)"
    and Gown: "\<not> is_lvalue t \<Longrightarrow> G = new_blocks ms ms'"
    by blast
  from field_place[OF fr' ty1 sz1 mo evp stb _ G va sg] obtain q where
    eva: "eval_expr enc ms' a = Some (MV_Ptr q)" and va': "val_at G ms' q (ity st ty) v"
    and po': "place_ok ?F st ms' a ty v"
    unfolding a by blast
  have own': "\<not> is_lvalue (CoreTm_RecordProj t f) \<longrightarrow>
        (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v)"
    using eva va' Gown by auto
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue (CoreTm_RecordProj t f) \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    using run ext nm' po' own' by blast
qed

lemma lvalue_sim_RecordProj:
  assumes IH: "lvalue_sim k t"
  shows "lvalue_sim (Suc k) (CoreTm_RecordProj t f)"
proof (rule lvalue_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty w adr path v
  assume low: "lower_addr cg (CoreTm_RecordProj t f) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_RecordProj t f) = Some ty"
    and sz: "term_szok cg st (CoreTm_RecordProj t f)"
    and lv: "interp_lvalue d (Suc k) w st (CoreTm_RecordProj t f) = Inr (adr, path)"
    and gp: "get_value_at_path (IS_Store st ! adr) path = Inr v"
  from record_proj_typed[OF ty] obtain flds where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Record flds)" and mo: "map_of flds f = Some ty"
    by blast
  from low ty1 obtain p where low1: "lower_addr cg t s = Inr ((S, p), s')"
    and a: "a = CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from lv obtain path1 where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
    and path: "path = path1 @ [LVPath_RecordProj f]"
    by (auto split: sum.splits)
  from gp[unfolded path get_value_at_path_snoc] obtain v1 where
    gp1: "get_value_at_path (IS_Store st ! adr) path1 = Inr v1" and sg: "step_get v1 (LVPath_RecordProj f) = Some v"
    by blast
  note sz1 = term_all_RecordProj[OF sz]
  let ?T = "cell_ty fm adr" and ?R = "cell_ptr fm adr" and ?P = "cell_pfx fm adr"
  from lvalue_simD[OF IH low1 fr nm ty1 sz1 lv1 gp1, unfolded lv_place_def] obtain ms' q1 where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and adr: "adr < length (IS_Store st)"
    and stb: "stable (FM_Foot fm \<union> new_blocks ms ms') ms' p"
    and evp: "eval_expr enc ms' p = Some (MV_Ptr q1)"
    and pl: "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') ?T ?R (?P @ path1) q1"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms'"
  have fr': "frame_rel cg fm st ms'" by (rule frame_rel_mext[OF fr ext])
  have va: "val_at ?F ms' q1 (ity st (CoreTy_Record flds)) v1"
    by (rule lvalue_base_val[OF fr' ty1 lv1 gp1 _ pl]) simp
  from field_place[OF fr' ty1 sz1 mo evp stb _ subset_refl va sg] obtain q where
    eva: "eval_expr enc ms' a = Some (MV_Ptr q)" and stb': "stable ?F ms' a"
    and stp: "step_place ?F genv enc (MS_Mem ms') (ity st (CoreTy_Record flds)) q1 (LVPath_RecordProj f) q"
    and tp: "type_at_path genv (ity st (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (ity st ty)"
    unfolding a by blast
  have pl': "lv_place ?F fm ms' adr path q"
    unfolding path lv_place_def append_assoc[symmetric]
    by (rule place_of_step(1)[OF pl fr_lvalue_typed(3)[OF fr' ty1 lv1] stp tp])
  show "\<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> adr < length (IS_Store st)
              \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
              \<and> eval_expr enc ms' a = Some (MV_Ptr q)
              \<and> lv_place (FM_Foot fm \<union> new_blocks ms ms') fm ms' adr path q"
    using run ext nm' adr stb' eva pl' by blast
qed


section \<open>The payload of a variant\<close>

(* The address of the payload, from a place of the variant. *)
lemma payload_place:
  assumes fr: "frame_rel cg fm st ms"
    and ct: "fmlookup (TE_DataCtors (CG_TyEnv cg)) c = Some (dtName, tyvars, payloadTy)"
    and len: "length args = length tyvars"
    and tyeq: "ty = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
    and ev: "eval_expr enc ms p = Some (MV_Ptr q1)" and stb: "stable F ms p"
    and foot: "FM_Foot fm \<subseteq> F" and sub: "G \<subseteq> F"
    and va: "val_at G ms q1 (ity st (CoreTy_Datatype dtName args)) v1"
    and sg: "step_get v1 (LVPath_VariantProj c) = Some v"
  obtains q where "eval_expr enc ms (CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)) = Some (MV_Ptr q)"
    and "stable F ms (CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName))"
    and "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Datatype dtName args)) q1 (LVPath_VariantProj c) q"
    and "type_at_path genv (ity st (CoreTy_Datatype dtName args)) [LVPath_VariantProj c] = Some (ity st ty)"
    and "val_at G ms q (ity st ty) v"
    and "place_ok F st ms (CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)) ty v"
proof -
  let ?a = "CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)"
  let ?D = "ity st (CoreTy_Datatype dtName args)"
  have na: "TE_AbstractTypes (CG_TyEnv cg) = {||}"
    using fr_matches[OF fr] unfolding state_matches_env_def by blast
  have tpe: "type_at_path (CG_TyEnv cg) ?D [LVPath_VariantProj c] = Some (ity st ty)"
    unfolding tyeq by (rule step_type_payload[OF fr_wf[OF fr] na ct len])
  have "type_at_path genv ?D [LVPath_VariantProj c] = type_at_path (CG_TyEnv cg) ?D [LVPath_VariantProj c]"
    by (rule type_at_path_cong_env[OF same_tablesD(2)[OF fr_tables[OF fr]]])
  then have tp: "type_at_path genv ?D [LVPath_VariantProj c] = Some (ity st ty)" using tpe by simp
  from step_payload[OF fr ev stb foot sub va sg] obtain q ty' where
    ev': "eval_expr enc ms ?a = Some (MV_Ptr q)" and stb': "stable F ms ?a"
    and stp: "step_place G genv enc (MS_Mem ms) ?D q1 (LVPath_VariantProj c) q"
    and tp': "type_at_path genv ?D [LVPath_VariantProj c] = Some ty'"
    by blast
  note r = step_place_ok[OF ev' stb' stp tp va sg sub]
  show thesis by (rule that[OF ev' stb' stp tp r])
qed

lemma term_sim_VariantProj:
  assumes IH: "place_sim k t"
  shows "term_sim (Suc k) (CoreTm_VariantProj t c)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_VariantProj t c) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_VariantProj t c) = Some ty"
    and sz: "term_szok cg st (CoreTm_VariantProj t c)"
    and ev: "interp_term d (Suc k) st (CoreTm_VariantProj t c) = Inr v"
  from variant_proj_typed_len[OF ty] obtain dtName args tyvars payloadTy where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Datatype dtName args)"
    and ct: "fmlookup (TE_DataCtors (CG_TyEnv cg)) c = Some (dtName, tyvars, payloadTy)"
    and len: "length args = length tyvars"
    and tyeq: "ty = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
    by blast
  let ?a = "\<lambda>p. CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)"
  from low ty1 ty obtain p where low1: "lower_addr cg t s = Inr ((S, p), s')" and e: "e = load_at ty (?a p)"
    by (auto simp: lower_term.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from ev have ev1: "interp_term d k st t = Inr (CV_Variant c v)"
    by (auto split: sum.splits CoreValue.splits if_splits)
  have sg: "step_get (CV_Variant c v) (LVPath_VariantProj c) = Some v" by simp
  note sz1 = term_all_VariantProj[OF sz]
  from place_simD[OF IH low1 fr nm ty1 sz1 ev1] obtain ms' where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' p (CoreTy_Datatype dtName args) (CV_Variant c v)"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms'"
  have fr': "frame_rel cg fm st ms'" by (rule frame_rel_mext[OF fr ext])
  from po obtain q1 where evp: "eval_expr enc ms' p = Some (MV_Ptr q1)"
    and va: "val_at ?F ms' q1 (ity st (CoreTy_Datatype dtName args)) (CV_Variant c v)" and stb: "stable ?F ms' p"
    by (rule place_okE)
  from payload_place[OF fr' ct len tyeq evp stb _ subset_refl va sg] obtain q where
    po': "place_ok ?F st ms' (?a p) ty v"
    by blast
  have r: "res_ok ?F st ms' e ty v" unfolding e by (rule place_ok_load_at[OF po'])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    using run ext nm' r by blast
qed

lemma place_sim_VariantProj:
  assumes IH: "place_sim k t"
  shows "place_sim (Suc k) (CoreTm_VariantProj t c)"
proof (rule place_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_addr cg (CoreTm_VariantProj t c) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_VariantProj t c) = Some ty"
    and sz: "term_szok cg st (CoreTm_VariantProj t c)"
    and ev: "interp_term d (Suc k) st (CoreTm_VariantProj t c) = Inr v"
  from variant_proj_typed_len[OF ty] obtain dtName args tyvars payloadTy where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Datatype dtName args)"
    and ct: "fmlookup (TE_DataCtors (CG_TyEnv cg)) c = Some (dtName, tyvars, payloadTy)"
    and len: "length args = length tyvars"
    and tyeq: "ty = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
    by blast
  from low ty1 obtain p where low1: "lower_addr cg t s = Inr ((S, p), s')"
    and a: "a = CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from ev have ev1: "interp_term d k st t = Inr (CV_Variant c v)"
    by (auto split: sum.splits CoreValue.splits if_splits)
  have sg: "step_get (CV_Variant c v) (LVPath_VariantProj c) = Some v" by simp
  note sz1 = term_all_VariantProj[OF sz]
  from place_simD[OF IH low1 fr nm ty1 sz1 ev1] obtain ms' where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' p (CoreTy_Datatype dtName args) (CV_Variant c v)"
    and own: "\<not> is_lvalue t \<Longrightarrow>
           \<exists>q. eval_expr enc ms' p = Some (MV_Ptr q)
               \<and> val_at (new_blocks ms ms') ms' q (ity st (CoreTy_Datatype dtName args)) (CV_Variant c v)"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms'"
  have fr': "frame_rel cg fm st ms'" by (rule frame_rel_mext[OF fr ext])
  from place_ok_own[OF po own] obtain G q1 where G: "G \<subseteq> ?F" and evp: "eval_expr enc ms' p = Some (MV_Ptr q1)"
    and stb: "stable ?F ms' p"
    and va: "val_at G ms' q1 (ity st (CoreTy_Datatype dtName args)) (CV_Variant c v)"
    and Gown: "\<not> is_lvalue t \<Longrightarrow> G = new_blocks ms ms'"
    by blast
  from payload_place[OF fr' ct len tyeq evp stb _ G va sg] obtain q where
    eva: "eval_expr enc ms' a = Some (MV_Ptr q)" and va': "val_at G ms' q (ity st ty) v"
    and po': "place_ok ?F st ms' a ty v"
    unfolding a by blast
  have own': "\<not> is_lvalue (CoreTm_VariantProj t c) \<longrightarrow>
        (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v)"
    using eva va' Gown by auto
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue (CoreTm_VariantProj t c) \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    using run ext nm' po' own' by blast
qed

lemma lvalue_sim_VariantProj:
  assumes IH: "lvalue_sim k t"
  shows "lvalue_sim (Suc k) (CoreTm_VariantProj t c)"
proof (rule lvalue_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty w adr path v
  assume low: "lower_addr cg (CoreTm_VariantProj t c) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_VariantProj t c) = Some ty"
    and sz: "term_szok cg st (CoreTm_VariantProj t c)"
    and lv: "interp_lvalue d (Suc k) w st (CoreTm_VariantProj t c) = Inr (adr, path)"
    and gp: "get_value_at_path (IS_Store st ! adr) path = Inr v"
  from variant_proj_typed_len[OF ty] obtain dtName args tyvars payloadTy where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Datatype dtName args)"
    and ct: "fmlookup (TE_DataCtors (CG_TyEnv cg)) c = Some (dtName, tyvars, payloadTy)"
    and len: "length args = length tyvars"
    and tyeq: "ty = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
    by blast
  from low ty1 obtain p where low1: "lower_addr cg t s = Inr ((S, p), s')"
    and a: "a = CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from lv obtain path1 where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
    and path: "path = path1 @ [LVPath_VariantProj c]"
    by (auto split: sum.splits)
  from gp[unfolded path get_value_at_path_snoc] obtain v1 where
    gp1: "get_value_at_path (IS_Store st ! adr) path1 = Inr v1" and sg: "step_get v1 (LVPath_VariantProj c) = Some v"
    by blast
  note sz1 = term_all_VariantProj[OF sz]
  let ?T = "cell_ty fm adr" and ?R = "cell_ptr fm adr" and ?P = "cell_pfx fm adr"
  let ?D = "CoreTy_Datatype dtName args"
  from lvalue_simD[OF IH low1 fr nm ty1 sz1 lv1 gp1, unfolded lv_place_def] obtain ms' q1 where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and adr: "adr < length (IS_Store st)"
    and stb: "stable (FM_Foot fm \<union> new_blocks ms ms') ms' p"
    and evp: "eval_expr enc ms' p = Some (MV_Ptr q1)"
    and pl: "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') ?T ?R (?P @ path1) q1"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms'"
  have fr': "frame_rel cg fm st ms'" by (rule frame_rel_mext[OF fr ext])
  have va: "val_at ?F ms' q1 (ity st ?D) v1"
    by (rule lvalue_base_val[OF fr' ty1 lv1 gp1 _ pl]) simp
  from payload_place[OF fr' ct len tyeq evp stb _ subset_refl va sg] obtain q where
    eva: "eval_expr enc ms' a = Some (MV_Ptr q)" and stb': "stable ?F ms' a"
    and stp: "step_place ?F genv enc (MS_Mem ms') (ity st ?D) q1 (LVPath_VariantProj c) q"
    and tp: "type_at_path genv (ity st ?D) [LVPath_VariantProj c] = Some (ity st ty)"
    unfolding a by blast
  have pl': "lv_place ?F fm ms' adr path q"
    unfolding path lv_place_def append_assoc[symmetric]
    by (rule place_of_step(1)[OF pl fr_lvalue_typed(3)[OF fr' ty1 lv1] stp tp])
  show "\<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> adr < length (IS_Store st)
              \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
              \<and> eval_expr enc ms' a = Some (MV_Ptr q)
              \<and> lv_place (FM_Foot fm \<union> new_blocks ms ms') fm ms' adr path q"
    using run ext nm' adr stb' eva pl' by blast
qed


section \<open>An element of an array\<close>

(* The address of the element, from a place of the array and the values of
   the index expressions. *)
lemma elem_place:
  assumes fr: "frame_rel cg fm st ms"
    and tyt: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Array elemTy dims)" and sz: "term_szok cg st t"
    and ev: "eval_expr enc ms p = Some (MV_Ptr q1)" and stb: "stable F ms p"
    and foot: "FM_Foot fm \<subseteq> F" and sub: "G \<subseteq> F"
    and va: "val_at G ms q1 (ity st (CoreTy_Array elemTy dims)) v1"
    and es: "list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i) \<and> stable F ms e) es idx"
    and sg: "step_get v1 (LVPath_ArrayProj idx) = Some v"
    and sze: "szok st elemTy"
  obtains q where "eval_expr enc ms (elem_addr (CG_TyEnv cg) elemTy dims p es) = Some (MV_Ptr q)"
    and "stable F ms (elem_addr (CG_TyEnv cg) elemTy dims p es)"
    and "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayProj idx) q"
    and "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayProj idx] = Some (ity st elemTy)"
    and "val_at G ms q (ity st elemTy) v"
    and "place_ok F st ms (elem_addr (CG_TyEnv cg) elemTy dims p es) elemTy v"
proof -
  let ?a = "elem_addr (CG_TyEnv cg) elemTy dims p es"
  from step_index[OF fr fr_type_wk[OF fr tyt] term_szok_type[OF sz tyt] ev stb foot sub va es sg sze] obtain q where
    ev': "eval_expr enc ms ?a = Some (MV_Ptr q)" and stb': "stable F ms ?a"
    and stp: "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayProj idx) q"
    and tp: "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayProj idx] = Some (ity st elemTy)"
    by blast
  note r = step_place_ok[OF ev' stb' stp tp va sg sub]
  show thesis by (rule that[OF ev' stb' stp tp r])
qed

(* The statements of the index terms, which run after those of the base
   (from ms to ms1): the index expressions evaluate to the indices of the
   path step. *)
lemma index_run:
  assumes IH: "terms_sim k idxs"
    and low: "cg_mapM (lower_term cg) idxs s1 = Inr (rs, s')"
    and fr: "frame_rel cg fm st ms" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and ityp: "\<forall>i \<in> set idxs. core_term_type (CG_TyEnv cg) NotGhost i = Some (CoreTy_FiniteInt Unsigned IntBits_64)"
    and szi: "\<forall>i \<in> set idxs. term_szok cg st i"
    and ev: "interp_term_list d k st idxs = Inr ivs" and iv: "interpret_index_vals ivs = Inr idx"
  obtains ms2 where "runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal" and "mext ms1 ms2" and "names_ok ms2 s'"
    and "list_all2 (\<lambda>e i. eval_expr enc ms2 e = Some (MV_U64 i) \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 e)
           (map snd rs) idx"
proof -
  let ?u = "CoreTy_FiniteInt Unsigned IntBits_64"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have tys: "list_all2 (\<lambda>tm ty. core_term_type (CG_TyEnv cg) NotGhost tm = Some ty) idxs (replicate (length idxs) ?u)"
    using ityp by (simp add: list_all2_conv_all_nth)
  from terms_simD[OF IH low fr1 nm1 tys szi ev] obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and len1: "length rs = length idxs" and len2: "length ivs = length idxs"
    and res2: "\<And>i. i < length idxs \<Longrightarrow>
                 res_ok (FM_Foot fm \<union> new_blocks ms1 ms2) st ms2 (snd (rs ! i)) (replicate (length idxs) ?u ! i) (ivs ! i)"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
  note ivn = interpret_index_vals_nth[OF iv]
  have sc: "scalar_ty ?u = Some (CTy_Int Unsigned IntBits_64)" by simp
  have "list_all2 (\<lambda>e i. eval_expr enc ms2 e = Some (MV_U64 i) \<and> stable ?F ms2 e) (map snd rs) idx"
  proof (rule list_all2_all_nthI)
    show "length (map snd rs) = length idx" using len1 len2 ivn by simp
  next
    fix i assume "i < length (map snd rs)"
    then have i: "i < length idxs" using len1 by simp
    have r: "res_ok ?F st ms2 (snd (rs ! i)) ?u (ivs ! i)"
      using res_ok_shift[OF ext1 ext2 res2[OF i]] i by simp
    have vi: "ivs ! i = CV_FiniteInt Unsigned IntBits_64 (idx ! i)" using ivn i len2 by simp
    from res_ok_scalarD[OF r sc] obtain mv where sv: "scalar_val hmap (ivs ! i) = Some mv"
      and evi: "eval_expr enc ms2 (snd (rs ! i)) = Some mv" and sti: "stable ?F ms2 (snd (rs ! i))"
      by blast
    have mv: "mv = MV_U64 (idx ! i)" using sv unfolding vi by simp
    show "eval_expr enc ms2 (map snd rs ! i) = Some (MV_U64 (idx ! i)) \<and> stable ?F ms2 (map snd rs ! i)"
      using evi sti i len1 unfolding mv by simp
  qed
  then show thesis by (rule that[OF run2 ext2 nm2])
qed

(* The place of the array is computed first and the statements of the index
   terms run after it: it has to survive them. *)
lemma term_sim_ArrayProj:
  assumes IH1: "place_sim k t" and IH2: "terms_sim k idxs"
  shows "term_sim (Suc k) (CoreTm_ArrayProj t idxs)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_ArrayProj t idxs) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_ArrayProj t idxs) = Some ty"
    and sz: "term_szok cg st (CoreTm_ArrayProj t idxs)"
    and ev: "interp_term d (Suc k) st (CoreTm_ArrayProj t idxs) = Inr v"
  from array_proj_typed[OF ty] obtain dims where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Array ty dims)"
    and ityp: "\<forall>i \<in> set idxs. core_term_type (CG_TyEnv cg) NotGhost i = Some (CoreTy_FiniteInt Unsigned IntBits_64)"
    by blast
  let ?A = "CoreTy_Array ty dims"
  from low ty1 obtain S1 p s1 rs where low1: "lower_addr cg t s = Inr ((S1, p), s1)"
    and low2: "cg_mapM (lower_term cg) idxs s1 = Inr (rs, s')"
    and S: "S = S1 @ concat (map fst rs)"
    and e: "e = load_at ty (elem_addr (CG_TyEnv cg) ty dims p (map snd rs))"
    by (auto simp: lower_term.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from ev obtain al sizes elems ivs idx where ev1: "interp_term d k st t = Inr (CV_Array al sizes elems)"
    and ev2: "interp_term_list d k st idxs = Inr ivs" and iv: "interpret_index_vals ivs = Inr idx"
    and lk: "fmlookup elems idx = Some v"
    by (rule interp_ArrayProj_InrE)
  let ?V = "CV_Array al sizes elems"
  have sg: "step_get ?V (LVPath_ArrayProj idx) = Some v" using lk by simp
  note szs = term_all_ArrayProj[OF sz]
  note sz1 = conjunct1[OF szs]
  \<comment> \<open>the base\<close>
  from place_simD[OF IH1 low1 fr nm ty1 sz1 ev1] obtain ms1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and po1: "place_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 p ?A ?V"
    by blast
  \<comment> \<open>the index terms\<close>
  from index_run[OF IH2 low2 fr ext1 nm1 ityp conjunct2[OF szs] ev2 iv] obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and es: "list_all2 (\<lambda>e i. eval_expr enc ms2 e = Some (MV_U64 i) \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 e)
               (map snd rs) idx"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr ext])
  have po: "place_ok ?F st ms2 p ?A ?V" by (rule place_ok_later[OF fr ext1 ext2 po1])
  from po obtain q1 where evp: "eval_expr enc ms2 p = Some (MV_Ptr q1)"
    and va: "val_at ?F ms2 q1 (ity st ?A) ?V" and stb: "stable ?F ms2 p"
    by (rule place_okE)
  from elem_place[OF fr2 ty1 sz1 evp stb _ subset_refl va es sg term_szok_type[OF sz ty]] obtain q where
    po': "place_ok ?F st ms2 (elem_addr (CG_TyEnv cg) ty dims p (map snd rs)) ty v"
    by blast
  have r: "res_ok ?F st ms2 e ty v" unfolding e by (rule place_ok_load_at[OF po'])
  have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    using run ext nm2 r by blast
qed

lemma place_sim_ArrayProj:
  assumes IH1: "place_sim k t" and IH2: "terms_sim k idxs"
  shows "place_sim (Suc k) (CoreTm_ArrayProj t idxs)"
proof (rule place_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_addr cg (CoreTm_ArrayProj t idxs) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_ArrayProj t idxs) = Some ty"
    and sz: "term_szok cg st (CoreTm_ArrayProj t idxs)"
    and ev: "interp_term d (Suc k) st (CoreTm_ArrayProj t idxs) = Inr v"
  from array_proj_typed[OF ty] obtain dims where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Array ty dims)"
    and ityp: "\<forall>i \<in> set idxs. core_term_type (CG_TyEnv cg) NotGhost i = Some (CoreTy_FiniteInt Unsigned IntBits_64)"
    by blast
  let ?A = "CoreTy_Array ty dims"
  from low ty1 obtain S1 p s1 rs where low1: "lower_addr cg t s = Inr ((S1, p), s1)"
    and low2: "cg_mapM (lower_term cg) idxs s1 = Inr (rs, s')"
    and S: "S = S1 @ concat (map fst rs)"
    and a: "a = elem_addr (CG_TyEnv cg) ty dims p (map snd rs)"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from ev obtain al sizes elems ivs idx where ev1: "interp_term d k st t = Inr (CV_Array al sizes elems)"
    and ev2: "interp_term_list d k st idxs = Inr ivs" and iv: "interpret_index_vals ivs = Inr idx"
    and lk: "fmlookup elems idx = Some v"
    by (rule interp_ArrayProj_InrE)
  let ?V = "CV_Array al sizes elems"
  have sg: "step_get ?V (LVPath_ArrayProj idx) = Some v" using lk by simp
  note szs = term_all_ArrayProj[OF sz]
  note sz1 = conjunct1[OF szs]
  \<comment> \<open>the base: its value is at a set G of blocks, its own unless it is an lvalue\<close>
  from place_simD[OF IH1 low1 fr nm ty1 sz1 ev1] obtain ms1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and po1: "place_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 p ?A ?V"
    and own1: "\<not> is_lvalue t \<Longrightarrow>
           \<exists>q. eval_expr enc ms1 p = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms1) ms1 q (ity st ?A) ?V"
    by blast
  let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1"
  from place_ok_own[OF po1 own1] obtain G q1 where G1: "G \<subseteq> ?F1"
    and evp1: "eval_expr enc ms1 p = Some (MV_Ptr q1)" and stb1: "stable ?F1 ms1 p"
    and va1: "val_at G ms1 q1 (ity st ?A) ?V"
    and Gown: "\<not> is_lvalue t \<Longrightarrow> G = new_blocks ms ms1"
    by blast
  \<comment> \<open>the index terms\<close>
  from index_run[OF IH2 low2 fr ext1 nm1 ityp conjunct2[OF szs] ev2 iv] obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and es: "list_all2 (\<lambda>e i. eval_expr enc ms2 e = Some (MV_U64 i) \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 e)
               (map snd rs) idx"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr ext])
  \<comment> \<open>the place of the array after the statements of the index terms\<close>
  note pl = ptr_later[OF fr ext1 ext2 stb1 evp1]
  have G: "G \<subseteq> ?F" using G1 later_sub1[OF ext1 ext2, of fm] by blast
  have va: "val_at G ms2 q1 (ity st ?A) ?V"
    by (rule val_at_keeps[OF va1 keeps_mono[OF later_keeps[OF fr ext1 ext2] G1]])
  from elem_place[OF fr2 ty1 sz1 pl(2) pl(1) _ G va es sg term_szok_type[OF sz ty]] obtain q where
    eva: "eval_expr enc ms2 a = Some (MV_Ptr q)" and va': "val_at G ms2 q (ity st ty) v"
    and po': "place_ok ?F st ms2 a ty v"
    unfolding a by blast
  have own': "\<not> is_lvalue (CoreTm_ArrayProj t idxs) \<longrightarrow>
        (\<exists>q. eval_expr enc ms2 a = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms2) ms2 q (ity st ty) v)"
  proof
    assume "\<not> is_lvalue (CoreTm_ArrayProj t idxs)"
    then have "G = new_blocks ms ms1" using Gown by simp
    then have "G \<subseteq> new_blocks ms ms2" using new_blocks_mono[OF order_refl mext_next[OF ext2], of ms] by simp
    from val_at_mono[OF va' this] eva
    show "\<exists>q. eval_expr enc ms2 a = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms2) ms2 q (ity st ty) v"
      by blast
  qed
  have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue (CoreTm_ArrayProj t idxs) \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    using run ext nm2 po' own' by blast
qed

lemma lvalue_sim_ArrayProj:
  assumes IH1: "lvalue_sim k t" and IH2: "terms_sim k idxs"
  shows "lvalue_sim (Suc k) (CoreTm_ArrayProj t idxs)"
proof (rule lvalue_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty w adr path v
  assume low: "lower_addr cg (CoreTm_ArrayProj t idxs) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_ArrayProj t idxs) = Some ty"
    and sz: "term_szok cg st (CoreTm_ArrayProj t idxs)"
    and lv: "interp_lvalue d (Suc k) w st (CoreTm_ArrayProj t idxs) = Inr (adr, path)"
    and gp: "get_value_at_path (IS_Store st ! adr) path = Inr v"
  from array_proj_typed[OF ty] obtain dims where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Array ty dims)"
    and ityp: "\<forall>i \<in> set idxs. core_term_type (CG_TyEnv cg) NotGhost i = Some (CoreTy_FiniteInt Unsigned IntBits_64)"
    by blast
  let ?A = "CoreTy_Array ty dims"
  from low ty1 obtain S1 p s1 rs where low1: "lower_addr cg t s = Inr ((S1, p), s1)"
    and low2: "cg_mapM (lower_term cg) idxs s1 = Inr (rs, s')"
    and S: "S = S1 @ concat (map fst rs)"
    and a: "a = elem_addr (CG_TyEnv cg) ty dims p (map snd rs)"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from lv obtain path1 ivs idx where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
    and ev2: "interp_term_list d k st idxs = Inr ivs" and iv: "interpret_index_vals ivs = Inr idx"
    and path: "path = path1 @ [LVPath_ArrayProj idx]"
    by (rule interp_lvalue_ArrayProj_InrE)
  from gp[unfolded path get_value_at_path_snoc] obtain v1 where
    gp1: "get_value_at_path (IS_Store st ! adr) path1 = Inr v1" and sg: "step_get v1 (LVPath_ArrayProj idx) = Some v"
    by blast
  note szs = term_all_ArrayProj[OF sz]
  note sz1 = conjunct1[OF szs]
  let ?T = "cell_ty fm adr" and ?R = "cell_ptr fm adr" and ?P = "cell_pfx fm adr"
  \<comment> \<open>the base\<close>
  from lvalue_simD[OF IH1 low1 fr nm ty1 sz1 lv1 gp1, unfolded lv_place_def] obtain ms1 q1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and adr: "adr < length (IS_Store st)"
    and stb1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
    and evp1: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
    and pl1: "place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) ?T ?R (?P @ path1) q1"
    by blast
  \<comment> \<open>the index terms\<close>
  from index_run[OF IH2 low2 fr ext1 nm1 ityp conjunct2[OF szs] ev2 iv] obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and es: "list_all2 (\<lambda>e i. eval_expr enc ms2 e = Some (MV_U64 i) \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 e)
               (map snd rs) idx"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr ext])
  \<comment> \<open>the location of the array after the statements of the index terms\<close>
  note pt = ptr_later[OF fr ext1 ext2 stb1 evp1]
  have pl: "place_of ?F genv enc (MS_Mem ms2) ?T ?R (?P @ path1) q1" by (rule place_of_later[OF fr ext1 ext2 pl1])
  have va: "val_at ?F ms2 q1 (ity st ?A) v1"
    by (rule lvalue_base_val[OF fr2 ty1 lv1 gp1 _ pl]) simp
  from elem_place[OF fr2 ty1 sz1 pt(2) pt(1) _ subset_refl va es sg term_szok_type[OF sz ty]] obtain q where
    eva: "eval_expr enc ms2 a = Some (MV_Ptr q)" and stb': "stable ?F ms2 a"
    and stp: "step_place ?F genv enc (MS_Mem ms2) (ity st ?A) q1 (LVPath_ArrayProj idx) q"
    and tp: "type_at_path genv (ity st ?A) [LVPath_ArrayProj idx] = Some (ity st ty)"
    unfolding a by blast
  have pl': "lv_place ?F fm ms2 adr path q"
    unfolding path lv_place_def append_assoc[symmetric]
    by (rule place_of_step(1)[OF pl fr_lvalue_typed(3)[OF fr2 ty1 lv1] stp tp])
  have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
  show "\<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> adr < length (IS_Store st)
              \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
              \<and> eval_expr enc ms' a = Some (MV_Ptr q)
              \<and> lv_place (FM_Foot fm \<union> new_blocks ms ms') fm ms' adr path q"
    using run ext nm2 adr stb' eva pl' by blast
qed

end

end
