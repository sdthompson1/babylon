theory RepValUpdate
  imports RepValPath
begin

(* ========================================================================== *)
(* Paths without casts, and what an update keeps                              *)
(* (minic/DESIGN.md, sections 4 and 12.8)                                     *)
(* ========================================================================== *)

(* The simulation of an assignment (stage 6b) uses path_update_sound
   (RepValPath.thy) for the representation of the updated cell. This theory
   has what it needs besides: that a valid path without array casts has a
   location (path_loc is defined, and path_casts_ok holds); how the location
   of a path splits at a prefix; and that an update with a value that
   reaches no block (the right-hand side of an assignment is in a value
   position, so it is not allocated) leaves the cell reaching no more than
   before, and owning what it reaches. *)


section \<open>Paths without casts\<close>

definition no_cast :: "LValuePath list \<Rightarrow> bool" where
  "no_cast path \<longleftrightarrow> (\<forall>s \<in> set path. \<forall>dims. s \<noteq> LVPath_ArrayCast dims)"

lemma no_cast_Nil [simp]: "no_cast []"
  by (simp add: no_cast_def)

lemma no_cast_Cons: "no_cast (s # rest) \<longleftrightarrow> (\<forall>dims. s \<noteq> LVPath_ArrayCast dims) \<and> no_cast rest"
  by (auto simp: no_cast_def)

lemma no_cast_append: "no_cast (p @ q) \<longleftrightarrow> no_cast p \<and> no_cast q"
  by (auto simp: no_cast_def)

(* A path without casts is its own stripped form. *)
lemma no_cast_strip: "no_cast path \<Longrightarrow> strip_casts path = path"
  unfolding strip_casts_def no_cast_def filter_id_conv
  by (auto split: LValuePath.splits)

(* One step that is not a cast, in a represented value, has a location. *)
lemma path_step_defined:
  assumes "valid_encoding enc" and "rep_val env enc hmap mem ty v bs"
    and "step_get v s = Some v1" and "\<And>dims. s \<noteq> LVPath_ArrayCast dims"
  shows "\<exists>ty1 bs1 l1. path_step env enc mem ty bs s = Some (ty1, bs1, l1)"
proof (cases s)
  case (LVPath_RecordProj f)
  from assms(3) obtain fvs where v: "v = CV_Record fvs" and fv: "map_of fvs f = Some v1"
    unfolding LVPath_RecordProj by (cases v) auto
  from rep_val_Record_E[OF assms(2)[unfolded v]] obtain ftys where
    ty: "ty = CoreTy_Record ftys" and dist: "distinct (map fst ftys)"
    and len: "length bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) fvs ftys"
    by blast
  from map_of_SomeD[OF fv] obtain i where i: "i < length fvs" and fvi: "fvs ! i = (f, v1)"
    by (auto simp: in_set_conv_nth)
  have lens: "length fvs = length ftys" using flds by (rule list_all2_lengthD)
  obtain n2 fty2 where ftyi: "ftys ! i = (n2, fty2)" by (cases "ftys ! i")
  from list_all2_nthD[OF flds i] fvi ftyi have n2: "n2 = f" by auto
  have "map_of ftys f = Some fty2"
    using ftyi n2 i lens dist by (metis map_of_eq_Some_iff nth_mem)
  thus ?thesis unfolding LVPath_RecordProj ty by simp
next
  case (LVPath_VariantProj c)
  from assms(3) obtain ctor payload where v: "v = CV_Variant ctor payload"
    unfolding LVPath_VariantProj by (cases v) auto
  from assms(3) have c: "ctor = c" unfolding LVPath_VariantProj v by (auto split: if_splits)
  from rep_val_Variant_E[OF assms(2)[unfolded v]] obtain dt args tyvars payloadTy where
    ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)"
    and "length tyvars = length args" "ctor \<in> set (dt_ctors env dt)"
      "length bs = gsz env enc (CoreTy_Datatype dt args)"
      "take (tag_size env dt) bs = encode_val enc (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor)))"
      "rep_val env enc hmap mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    by blast
  show ?thesis unfolding LVPath_VariantProj ty using lk c by simp
next
  case (LVPath_ArrayProj idx)
  from assms(3) obtain al sizes elems where v: "v = CV_Array al sizes elems"
    and lk: "fmlookup elems idx = Some v1"
    unfolding LVPath_ArrayProj by (cases v) auto
  from rep_val_Array_E[OF assms(2)[unfolded v]] obtain elemTy dims where
    ty: "ty = CoreTy_Array elemTy dims"
    and match: "sizes_match_dims sizes dims" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    by blast
  have inb: "index_in_bounds sizes idx"
    using lk dom by (metis fmdomI fset_of_list_elem in_all_indices_iff)
  let ?esz = "gsz env enc elemTy"
  show ?thesis
  proof (cases "dims_all_fixed dims")
    case True
    have sz: "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF assms(2)[unfolded ty v] True])
    show ?thesis unfolding LVPath_ArrayProj ty using True inb[unfolded sz] by simp
  next
    case False
    from rep_val_Desc_E[OF assms(2)[unfolded ty v] False] obtain p where
      D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
         "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
         "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
         "take (enc_ptr_size enc) bs = encode_ptr enc p"
      and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
      and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                         (?esz * sizes_count sizes) data
                         \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                              rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
      by blast
    have cnt: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb] by simp
    have ptr: "desc_ptr enc bs = Some p" by (rule desc_ptr_of_take[OF assms(1) D(8)])
    have szs: "desc_sizes enc (length dims) bs = Some sizes"
      using desc_sizes_of_dims_ok[OF assms(1) D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
    from nonempty[OF cnt] obtain data where
      reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data" by blast
    have rd: "mem_read mem p (?esz * sizes_count sizes) = Some data" using reg by (simp add: data_region_ok_def)
    note rd1 = mem_read_sub[OF rd elem_offset_bound[OF inb]]
    show ?thesis unfolding LVPath_ArrayProj ty using False ptr szs inb rd1 by simp
  qed
next
  case (LVPath_ArrayCast dims)
  with assms(4) show ?thesis by blast
qed

(* A valid path without casts in a represented value has a location. *)
lemma path_loc_defined:
  assumes "valid_encoding enc" and "rep_val env enc hmap mem ty v bs"
    and "get_value_at_path v path = Inr v'" and "no_cast path"
  shows "\<exists>ty' bs' l. path_loc env enc mem ty bs path = Some (ty', bs', l)"
  using assms(2-4)
proof (induction path arbitrary: ty v bs)
  case Nil
  show ?case by simp
next
  case (Cons s rest)
  from Cons.prems(2) obtain v1 where sg: "step_get v s = Some v1" and g: "get_value_at_path v1 rest = Inr v'"
    by (auto simp: get_value_at_path_Cons)
  from Cons.prems(3) have nc: "\<And>dims. s \<noteq> LVPath_ArrayCast dims" and nr: "no_cast rest"
    by (simp_all add: no_cast_Cons)
  from path_step_defined[OF assms(1) Cons.prems(1) sg nc] obtain ty1 bs1 l1 where
    st: "path_step env enc mem ty bs s = Some (ty1, bs1, l1)" by blast
  note rep1 = path_step_rep[OF assms(1) Cons.prems(1) st sg]
  from Cons.IH[OF rep1 g nr] obtain ty' bs' l' where
    pl: "path_loc env enc mem ty1 bs1 rest = Some (ty', bs', l')" by blast
  show ?case using st pl by simp
qed

(* It has no cast that an update could not go through. *)
lemma path_casts_ok_no_cast:
  "no_cast path \<Longrightarrow> path_casts_ok env enc mem ty bs path"
proof (induction path arbitrary: ty bs)
  case Nil
  show ?case by simp
next
  case (Cons s rest)
  from Cons.prems have nc: "\<And>dims. s \<noteq> LVPath_ArrayCast dims" and nr: "no_cast rest"
    by (simp_all add: no_cast_Cons)
  show ?case
  proof (cases "path_step env enc mem ty bs s")
    case None
    thus ?thesis by simp
  next
    case (Some x)
    obtain ty1 bs1 l1 where x: "x = (ty1, bs1, l1)" by (cases x) auto
    show ?thesis
    proof (cases s)
      case (LVPath_ArrayCast d)
      with nc show ?thesis by blast
    qed (use Some x Cons.IH[OF nr] in simp_all)
  qed
qed


section \<open>The location of a path with a prefix\<close>

lemma loc_compose_assoc: "loc_compose (loc_compose l1 l2) l3 = loc_compose l1 (loc_compose l2 l3)"
  by (cases l1; cases l2; cases l3) (simp_all add: ptr_off_add)

lemma path_loc_append:
  "path_loc env enc mem ty bs (p @ rest) = Some (ty', bs', l) \<longleftrightarrow>
   (\<exists>ty1 bs1 l1 l2. path_loc env enc mem ty bs p = Some (ty1, bs1, l1)
       \<and> path_loc env enc mem ty1 bs1 rest = Some (ty', bs', l2) \<and> l = loc_compose l1 l2)"
proof (induction p arbitrary: ty bs l)
  case Nil
  show ?case by auto
next
  case (Cons s p)
  show ?case (is "?lhs \<longleftrightarrow> ?rhs")
  proof
    assume ?lhs
    then obtain tya bsa la l' where st: "path_step env enc mem ty bs s = Some (tya, bsa, la)"
      and pl: "path_loc env enc mem tya bsa (p @ rest) = Some (ty', bs', l')" and l: "l = loc_compose la l'"
      unfolding append_Cons path_loc_Cons by blast
    from pl[unfolded Cons.IH] obtain ty1 bs1 l1 l2 where
      p1: "path_loc env enc mem tya bsa p = Some (ty1, bs1, l1)"
      and p2: "path_loc env enc mem ty1 bs1 rest = Some (ty', bs', l2)" and l': "l' = loc_compose l1 l2"
      by blast
    have a: "path_loc env enc mem ty bs (s # p) = Some (ty1, bs1, loc_compose la l1)"
      unfolding path_loc_Cons using st p1 by blast
    have b: "l = loc_compose (loc_compose la l1) l2" unfolding l l' loc_compose_assoc ..
    show ?rhs using a p2 b by blast
  next
    assume ?rhs
    then obtain ty1 bs1 l1 l2 where a: "path_loc env enc mem ty bs (s # p) = Some (ty1, bs1, l1)"
      and p2: "path_loc env enc mem ty1 bs1 rest = Some (ty', bs', l2)" and l: "l = loc_compose l1 l2"
      by blast
    from a[unfolded path_loc_Cons] obtain tya bsa la lb where
      st: "path_step env enc mem ty bs s = Some (tya, bsa, la)"
      and p1: "path_loc env enc mem tya bsa p = Some (ty1, bs1, lb)" and l1: "l1 = loc_compose la lb"
      by blast
    have pl: "path_loc env enc mem tya bsa (p @ rest) = Some (ty', bs', loc_compose lb l2)"
      unfolding Cons.IH using p1 p2 by blast
    have b: "l = loc_compose la (loc_compose lb l2)" unfolding l l1 loc_compose_assoc ..
    show ?lhs unfolding append_Cons path_loc_Cons using st pl b by blast
  qed
qed


section \<open>Values that reach no block\<close>

(* A value whose representation reaches no block owns what it reaches. *)
lemma reach_empty_owned:
  "reach_blocks env enc mem ty v bs = {} \<Longrightarrow> val_owned env enc mem ty v bs"
  sorry

(* After the update of path_update_sound with a new sub-value that reaches
   no block: the updated value reaches no more than the old one did, and
   owns what it reaches. *)
theorem path_update_unalloc:
  assumes "valid_encoding enc"
    and "rep_val env enc hmap mem ty v bs" and "val_owned env enc mem ty v bs"
    and "path_loc env enc mem ty bs path = Some (ty', bs0, l)"
    and "path_casts_ok env enc mem ty bs path"
    and "get_value_at_path v path = Inr vold"
    and "update_value_at_path v path v' = Inr w"
    and "rep_val env enc hmap mem' ty' v' bs'"
    and "update_at env enc mem mem' ty v bs ty' vold bs0 l bs' bs''"
    and "reach_blocks env enc mem' ty' v' bs' = {}"
  shows "reach_blocks env enc mem' ty w bs'' \<subseteq> reach_blocks env enc mem ty v bs"
    and "val_owned env enc mem' ty w bs''"
  sorry

end
