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
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  show ?case
  proof (cases ty)
    case (CoreTy_Record ftys)
    let ?fo = "field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys"
    note empty = CV_Record.prems[unfolded CoreTy_Record]
    have e: "reach_blocks env enc mem fty v (slice (?fo n2) (gsz env enc fty) bs) = {}"
      if x: "((n1, v), (n2, fty)) \<in> set (zip fvs ftys)" for n1 v n2 fty
    proof -
      have "reach_blocks env enc mem fty v (slice (?fo n2) (gsz env enc fty) bs)
            \<subseteq> reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
        by (rule reach_blocks_Record_fld[OF x])
      thus ?thesis unfolding empty by simp
    qed
    have e': "fld_reach env enc mem ftys bs x = {}" if x: "x \<in> set (zip fvs ftys)" for x
    proof -
      obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (cases x) auto
      show ?thesis unfolding xe fld_reach_def prod.case by (rule e[OF x[unfolded xe]])
    qed
    show ?thesis unfolding CoreTy_Record val_owned.simps CoreType.case
    proof (intro conjI allI impI ballI)
      fix i j assume i: "i < length (zip fvs ftys)"
      show "fld_reach env enc mem ftys bs (zip fvs ftys ! i) \<inter> fld_reach env enc mem ftys bs (zip fvs ftys ! j) = {}"
        unfolding e'[OF nth_mem[OF i]] by simp
    next
      fix x assume x: "x \<in> set (zip fvs ftys)"
      obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (cases x) auto
      have in_fvs: "(n1, v) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
      show "case x of ((n1, v), (n2, fty)) \<Rightarrow> val_owned env enc mem fty v (slice (?fo n2) (gsz env enc fty) bs)"
        unfolding xe prod.case by (rule CV_Record.IH[OF in_fvs snds_pair e[OF x[unfolded xe]]])
    qed
  qed simp_all
next
  case (CV_Variant ctor payload)
  show ?case
  proof (cases ty)
    case (CoreTy_Datatype dt args)
    show ?thesis
    proof (cases "fmlookup (TE_DataCtors env) ctor")
      case None
      then show ?thesis unfolding CoreTy_Datatype by simp
    next
      case (Some x)
      then obtain dt2 tyvars payloadTy where lk: "fmlookup (TE_DataCtors env) ctor = Some (dt2, tyvars, payloadTy)"
        by (cases x) auto
      show ?thesis unfolding CoreTy_Datatype
        using CV_Variant.IH[of "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"]
              CV_Variant.prems unfolding CoreTy_Datatype by (simp add: lk)
    qed
  qed simp_all
next
  case (CV_Array al sizes elems)
  show ?case
  proof (cases ty)
    case (CoreTy_Array elemTy dims)
    let ?esz = "gsz env enc elemTy"
    note empty = CV_Array.prems[unfolded CoreTy_Array]
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case True
      have e: "reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs) = {}"
        if lk: "fmlookup elems idx = Some v" for idx v
      proof -
        have "reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
              \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
          by (rule reach_blocks_FixedArray_elem[OF True lk])
        thus ?thesis unfolding empty by simp
      qed
      have o: "val_owned env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
        if lk: "fmlookup elems idx = Some v" for idx v
        by (rule CV_Array.IH[OF fmran'I[OF lk] e[OF lk]])
      show ?thesis unfolding CoreTy_Array using True e o by simp
    next
      case False
      show ?thesis
      proof (cases "decode_ptr enc (take (enc_ptr_size enc) bs)")
        case None
        then show ?thesis unfolding CoreTy_Array using False by simp
      next
        case (Some p)
        show ?thesis
        proof (cases p)
          case MP_Null
          then show ?thesis unfolding CoreTy_Array using False Some by simp
        next
          case (MP_Addr blk off)
          have "blk \<in> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
            using False Some MP_Addr by simp
          thus ?thesis unfolding empty by simp
        qed
      qed
    qed
  qed simp_all
qed simp_all


section \<open>Ownership and the frame\<close>

(* val_owned depends on the memory only through the reachable blocks. *)
lemma pairwise_disj_cong:
  assumes "\<And>i. i < n \<Longrightarrow> F' i = F i"
  shows "(\<forall>i j. i < n \<longrightarrow> j < n \<longrightarrow> i \<noteq> j \<longrightarrow> F' i \<inter> F' j = {}) = (\<forall>i j. i < n \<longrightarrow> j < n \<longrightarrow> i \<noteq> j \<longrightarrow> F i \<inter> F j = {})"
  using assms by simp

lemma val_owned_agree:
  assumes "blocks_agree mem mem' (reach_blocks env enc mem ty v bs)"
  shows "val_owned env enc mem' ty v bs = val_owned env enc mem ty v bs"
  using assms
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  show ?case
  proof (cases ty)
    case (CoreTy_Record ftys)
    let ?fo = "field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys"
    have sub: "reach_blocks env enc mem fty v (slice (?fo n2) (gsz env enc fty) bs)
               \<subseteq> reach_blocks env enc mem ty (CV_Record fvs) bs"
      if x: "((n1, v), (n2, fty)) \<in> set (zip fvs ftys)" for n1 v n2 fty
      unfolding CoreTy_Record by (rule reach_blocks_Record_fld[OF x])
    have R: "fld_reach env enc mem' ftys bs x = fld_reach env enc mem ftys bs x"
      if x: "x \<in> set (zip fvs ftys)" for x
    proof -
      obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (cases x) auto
      show ?thesis unfolding xe fld_reach_def prod.case
        by (rule reach_blocks_agree[OF blocks_agree_subset[OF CV_Record.prems sub[OF x[unfolded xe]]]])
    qed
    have O: "(case x of ((n1, v), (n2, fty)) \<Rightarrow> val_owned env enc mem' fty v (slice (?fo n2) (gsz env enc fty) bs))
           = (case x of ((n1, v), (n2, fty)) \<Rightarrow> val_owned env enc mem fty v (slice (?fo n2) (gsz env enc fty) bs))"
      if x: "x \<in> set (zip fvs ftys)" for x
    proof -
      obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (cases x) auto
      have in_fvs: "(n1, v) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
      show ?thesis unfolding xe prod.case
        by (rule CV_Record.IH[OF in_fvs snds_pair blocks_agree_subset[OF CV_Record.prems sub[OF x[unfolded xe]]]])
    qed
    have D: "(\<forall>i j. i < length (zip fvs ftys) \<longrightarrow> j < length (zip fvs ftys) \<longrightarrow> i \<noteq> j \<longrightarrow>
                fld_reach env enc mem' ftys bs (zip fvs ftys ! i) \<inter> fld_reach env enc mem' ftys bs (zip fvs ftys ! j) = {})
           = (\<forall>i j. i < length (zip fvs ftys) \<longrightarrow> j < length (zip fvs ftys) \<longrightarrow> i \<noteq> j \<longrightarrow>
                fld_reach env enc mem ftys bs (zip fvs ftys ! i) \<inter> fld_reach env enc mem ftys bs (zip fvs ftys ! j) = {})"
      by (rule pairwise_disj_cong[where F' = "\<lambda>i. fld_reach env enc mem' ftys bs (zip fvs ftys ! i)"
                                    and F = "\<lambda>i. fld_reach env enc mem ftys bs (zip fvs ftys ! i)"])
         (rule R[OF nth_mem])
    have E: "(\<forall>x \<in> set (zip fvs ftys). case x of ((n1, v), (n2, fty)) \<Rightarrow>
                val_owned env enc mem' fty v (slice (?fo n2) (gsz env enc fty) bs))
           = (\<forall>x \<in> set (zip fvs ftys). case x of ((n1, v), (n2, fty)) \<Rightarrow>
                val_owned env enc mem fty v (slice (?fo n2) (gsz env enc fty) bs))"
      by (rule ball_cong[OF refl O])
    show ?thesis unfolding CoreTy_Record val_owned.simps CoreType.case D E ..
  qed simp_all
next
  case (CV_Variant ctor payload)
  show ?case
  proof (cases ty)
    case (CoreTy_Datatype dt args)
    show ?thesis
    proof (cases "fmlookup (TE_DataCtors env) ctor")
      case None
      then show ?thesis unfolding CoreTy_Datatype by simp
    next
      case (Some x)
      then obtain dt2 tyvars payloadTy where lk: "fmlookup (TE_DataCtors env) ctor = Some (dt2, tyvars, payloadTy)"
        by (cases x) auto
      show ?thesis unfolding CoreTy_Datatype
        using CV_Variant.IH[of "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"]
              CV_Variant.prems unfolding CoreTy_Datatype by (simp add: lk)
    qed
  qed simp_all
next
  case (CV_Array al sizes elems)
  show ?case
  proof (cases ty)
    case (CoreTy_Array elemTy dims)
    let ?esz = "gsz env enc elemTy"
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case True
      have sub: "reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
                 \<subseteq> reach_blocks env enc mem ty (CV_Array al sizes elems) bs"
        if lk: "fmlookup elems idx = Some v" for idx v
        unfolding CoreTy_Array by (rule reach_blocks_FixedArray_elem[OF True lk])
      have R: "reach_blocks env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
               = reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
        if lk: "fmlookup elems idx = Some v" for idx v
        by (rule reach_blocks_agree[OF blocks_agree_subset[OF CV_Array.prems sub[OF lk]]])
      have O: "val_owned env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
               = val_owned env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
        if lk: "fmlookup elems idx = Some v" for idx v
        by (rule CV_Array.IH[OF fmran'I[OF lk] blocks_agree_subset[OF CV_Array.prems sub[OF lk]]])
      show ?thesis unfolding CoreTy_Array using True R O by simp
    next
      case False
      show ?thesis
      proof (cases "decode_ptr enc (take (enc_ptr_size enc) bs)")
        case None
        then show ?thesis unfolding CoreTy_Array using False by simp
      next
        case (Some p)
        note dec = Some
        show ?thesis
        proof (cases p)
          case MP_Null
          then show ?thesis unfolding CoreTy_Array using False dec by simp
        next
          case (MP_Addr blk off)
          have blk_in: "blk \<in> reach_blocks env enc mem ty (CV_Array al sizes elems) bs"
            unfolding CoreTy_Array using False dec MP_Addr by simp
          have rd: "mem_read mem' (MP_Addr blk off) n = mem_read mem (MP_Addr blk off) n" for n
            by (rule blocks_agree_read[OF CV_Array.prems blk_in])
          show ?thesis
          proof (cases "mem_read mem (MP_Addr blk off) (?esz * sizes_count sizes)")
            case None
            then show ?thesis unfolding CoreTy_Array using False dec MP_Addr rd by simp
          next
            case (Some data)
            have sub: "reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                       \<subseteq> reach_blocks env enc mem ty (CV_Array al sizes elems) bs"
              if lk: "fmlookup elems idx = Some v" for idx v
              unfolding CoreTy_Array using False dec MP_Addr Some lk by auto
            have R: "reach_blocks env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                     = reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
              if lk: "fmlookup elems idx = Some v" for idx v
              by (rule reach_blocks_agree[OF blocks_agree_subset[OF CV_Array.prems sub[OF lk]]])
            have O: "val_owned env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                     = val_owned env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
              if lk: "fmlookup elems idx = Some v" for idx v
              by (rule CV_Array.IH[OF fmran'I[OF lk] blocks_agree_subset[OF CV_Array.prems sub[OF lk]]])
            show ?thesis unfolding CoreTy_Array using False dec MP_Addr Some rd R O by simp
          qed
        qed
      qed
    qed
  qed simp_all
qed simp_all


section \<open>Reassembling the reach and the ownership after an update\<close>

(* The reachable blocks of a record are those of its fields. *)
lemma reach_blocks_Record_UN:
  "reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs
   = (\<Union>x \<in> set (zip fvs ftys). fld_reach env enc mem ftys bs x)"
proof -
  have "(\<lambda>x. fld_reach env enc mem ftys bs x)
        = (\<lambda>((n1, v), (n2, fty)). reach_blocks env enc mem fty v
              (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs))"
    by (rule ext) (simp add: fld_reach_def split: prod.splits)
  thus ?thesis unfolding reach_blocks.simps CoreType.case set_map by simp
qed

(* The record with field f replaced by a value that reaches no more than
   the old field did: the frame (the memory agrees on the blocks of the
   other fields) and the bytes outside the field are as inplace_step_bytes
   gives them. *)
lemma unalloc_Record_step:
  assumes old: "rep_val env enc hmap mem (CoreTy_Record ftys) (CV_Record fvs) bs"
    and own: "val_owned env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
    and fty: "map_of ftys f = Some fty"
    and fv: "map_of fvs f = Some v1"
    and frame: "\<And>S. S \<subseteq> reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs \<Longrightarrow>
                  S \<inter> reach_blocks env enc mem fty v1
                        (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs) = {} \<Longrightarrow>
                  blocks_agree mem mem' S"
    and same: "\<And>ofs n. ofs + n \<le> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f
                    \<or> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f + gsz env enc fty \<le> ofs \<Longrightarrow>
                 ofs + n \<le> length bs \<Longrightarrow> slice ofs n bs'' = slice ofs n bs"
    and new: "reach_blocks env enc mem' fty w1
                (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs'')
              \<subseteq> reach_blocks env enc mem fty v1
                  (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs)"
    and newo: "val_owned env enc mem' fty w1
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs'')"
  shows "reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record (AList.update f w1 fvs)) bs''
           \<subseteq> reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs
         \<and> val_owned env enc mem' (CoreTy_Record ftys) (CV_Record (AList.update f w1 fvs)) bs''"
proof -
  let ?fo = "field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys"
  let ?fvs' = "AList.update f w1 fvs"
  let ?F = "\<lambda>k. fld_reach env enc mem ftys bs (zip fvs ftys ! k)"
  let ?F' = "\<lambda>k. fld_reach env enc mem' ftys bs'' (zip ?fvs' ftys ! k)"
  from rep_val_Record_E[OF old] obtain
    dist: "distinct (map fst ftys)" and lenbs: "length bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v (slice (?fo n2) (gsz env enc fty) bs)) fvs ftys"
    by auto
  have lens: "length fvs = length ftys" using flds by (rule list_all2_lengthD)
  have names: "\<And>i. i < length ftys \<Longrightarrow> fst (fvs ! i) = fst (ftys ! i)"
  proof -
    fix i assume i: "i < length ftys"
    from list_all2_nthD[OF flds, of i] i lens show "fst (fvs ! i) = fst (ftys ! i)"
      by (cases "fvs ! i"; cases "ftys ! i") auto
  qed
  have distv: "distinct (map fst fvs)"
    using dist names lens by (simp add: distinct_conv_nth)
  from map_of_SomeD[OF fv] obtain i where i: "i < length fvs" and fvi: "fvs ! i = (f, v1)"
    by (auto simp: in_set_conv_nth)
  have i': "i < length ftys" using i lens by simp
  have "fst (ftys ! i) = f" using names[OF i'] fvi by simp
  hence ftyi: "ftys ! i = (f, fty)" using map_of_nth_distinct[OF dist i'] fty by simp
  have fin: "f \<in> fst ` set fvs" using map_of_SomeD[OF fv] by (metis fst_conv imageI)
  note U = AList_update_nth[OF distv fin, of w1]
  have len': "length ?fvs' = length ftys" using U lens by simp
  have lz: "length (zip fvs ftys) = length ftys" using lens by simp
  have lz': "length (zip ?fvs' ftys) = length ftys" using len' by simp
  note own_d = conjunct1[OF own[unfolded val_owned.simps CoreType.case lz], rule_format]
  note own_o = conjunct2[OF own[unfolded val_owned.simps CoreType.case lz]]
  \<comment> \<open>The updated field.\<close>
  have zi0: "zip fvs ftys ! i = ((f, v1), (f, fty))" using i i' fvi ftyi by simp
  have upd_i: "?fvs' ! i = (f, w1)" using U i fvi by simp
  have zi: "zip ?fvs' ftys ! i = ((f, w1), (f, fty))" using i' len' upd_i ftyi by simp
  have Fi: "?F i = reach_blocks env enc mem fty v1 (slice (?fo f) (gsz env enc fty) bs)"
    unfolding fld_reach_def zi0 by simp
  have F'i: "?F' i = reach_blocks env enc mem' fty w1 (slice (?fo f) (gsz env enc fty) bs'')"
    unfolding fld_reach_def zi by simp
  \<comment> \<open>The other fields: the same bytes, the same blocks.\<close>
  have sibs: "?F' j = ?F j
              \<and> (\<exists>nj vj gty. zip ?fvs' ftys ! j = ((nj, vj), (nj, gty))
                    \<and> val_owned env enc mem' gty vj (slice (?fo nj) (gsz env enc gty) bs''))"
    if j: "j < length ftys" and ji: "j \<noteq> i" for j
  proof -
    obtain nj gty where ftyj: "ftys ! j = (nj, gty)" by (cases "ftys ! j")
    have nj: "fst (ftys ! j) = nj" using ftyj by simp
    obtain vj where fvj: "fvs ! j = (nj, vj)" using names[OF j] nj by (cases "fvs ! j") simp
    have njf: "nj \<noteq> f" using distinct_fst_nth_eq[OF dist j i'] ftyj ftyi ji by auto
    have fvj': "?fvs' ! j = (nj, vj)" using U j lens fvj njf by simp
    have moj: "map_of ftys nj = Some gty"
      unfolding map_of_eq_Some_iff[OF dist] using nth_mem[OF j] ftyj by simp
    have bnd: "?fo nj + gsz env enc gty \<le> length bs"
      using field_offset_bound[OF moj, of env "enc_ptr_size enc" "\<lambda>_. 0"] lenbs by simp
    have disj: "?fo nj + gsz env enc gty \<le> ?fo f \<or> ?fo f + gsz env enc fty \<le> ?fo nj"
      using field_offset_disjoint[OF dist j i' ji, where env = env and P = "enc_ptr_size enc" and sz = "\<lambda>_. 0"]
            ftyi ftyj by simp
    have sm: "slice (?fo nj) (gsz env enc gty) bs'' = slice (?fo nj) (gsz env enc gty) bs"
      by (rule same[OF disj bnd])
    let ?Rj = "reach_blocks env enc mem gty vj (slice (?fo nj) (gsz env enc gty) bs)"
    have zj: "zip fvs ftys ! j = ((nj, vj), (nj, gty))" using j lens fvj ftyj by simp
    have zj': "zip ?fvs' ftys ! j = ((nj, vj), (nj, gty))" using j len' fvj' ftyj by simp
    have Rj: "?F j = ?Rj" unfolding fld_reach_def zj by simp
    have sub: "?Rj \<subseteq> reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
      by (rule reach_blocks_Record_fld_nth[OF _ j fvj ftyj]) (use j lens in simp)
    have disjR: "?Rj \<inter> reach_blocks env enc mem fty v1 (slice (?fo f) (gsz env enc fty) bs) = {}"
      using own_d[OF j i' ji] unfolding Rj Fi .
    have agree: "blocks_agree mem mem' ?Rj" by (rule frame[OF sub disjR])
    have r: "reach_blocks env enc mem' gty vj (slice (?fo nj) (gsz env enc gty) bs'') = ?Rj"
      unfolding sm by (rule reach_blocks_agree[OF agree])
    have "zip fvs ftys ! j \<in> set (zip fvs ftys)" by (rule nth_mem) (unfold lz, rule j)
    hence o: "val_owned env enc mem gty vj (slice (?fo nj) (gsz env enc gty) bs)"
      using bspec[OF own_o, of "zip fvs ftys ! j"] unfolding zj by simp
    have o': "val_owned env enc mem' gty vj (slice (?fo nj) (gsz env enc gty) bs'')"
      unfolding sm val_owned_agree[OF agree] by (rule o)
    have "?F' j = ?F j" unfolding Rj unfolding fld_reach_def zj' using r by simp
    thus ?thesis using zj' o' by blast
  qed
  have mono: "?F' k \<subseteq> ?F k" if k: "k < length ftys" for k
  proof (cases "k = i")
    case True
    show ?thesis unfolding True F'i Fi by (rule new)
  next
    case False
    from sibs[OF k False] show ?thesis by simp
  qed
  have reach: "reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record ?fvs') bs''
               \<subseteq> reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
  proof
    fix b assume "b \<in> reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record ?fvs') bs''"
    then obtain x where x: "x \<in> set (zip ?fvs' ftys)" and b: "b \<in> fld_reach env enc mem' ftys bs'' x"
      unfolding reach_blocks_Record_UN by blast
    from x[unfolded in_set_conv_nth lz'] obtain k where k: "k < length ftys" and xk: "zip ?fvs' ftys ! k = x"
      by blast
    have bk: "b \<in> ?F k" using mono[OF k] b xk by blast
    have "zip fvs ftys ! k \<in> set (zip fvs ftys)" by (rule nth_mem) (unfold lz, rule k)
    with bk show "b \<in> reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
      unfolding reach_blocks_Record_UN by blast
  qed
  have owned: "val_owned env enc mem' (CoreTy_Record ftys) (CV_Record ?fvs') bs''"
    unfolding val_owned.simps CoreType.case lz'
  proof (intro conjI allI impI ballI)
    fix a b assume a: "a < length ftys" and b: "b < length ftys" and ab: "a \<noteq> b"
    have "?F a \<inter> ?F b = {}" by (rule own_d[OF a b ab])
    thus "?F' a \<inter> ?F' b = {}" using mono[OF a] mono[OF b] by blast
  next
    fix x assume x: "x \<in> set (zip ?fvs' ftys)"
    from x[unfolded in_set_conv_nth lz'] obtain k where k: "k < length ftys" and xk: "zip ?fvs' ftys ! k = x"
      by blast
    show "case x of ((n1, v), (n2, fty)) \<Rightarrow> val_owned env enc mem' fty v (slice (?fo n2) (gsz env enc fty) bs'')"
    proof (cases "k = i")
      case True
      have "x = ((f, w1), (f, fty))" using xk True zi by simp
      thus ?thesis using newo by simp
    next
      case False
      from sibs[OF k False] obtain nj vj gty where "zip ?fvs' ftys ! k = ((nj, vj), (nj, gty))"
        and "val_owned env enc mem' gty vj (slice (?fo nj) (gsz env enc gty) bs'')" by blast
      thus ?thesis using xk by auto
    qed
  qed
  show ?thesis using reach owned ..
qed

(* The elements of an array with element idx replaced, d the bytes that
   hold the elements before (the array's own bytes or its data block) and
   d' after: each new element reaches no more than the old one at its
   index, the elements reach disjoint blocks, and each owns what it
   reaches. *)
lemma unalloc_elems:
  fixes d d' :: "MByte list"
  assumes lk: "fmlookup elems idx = Some v1"
    and disj: "\<And>i1 u1 i2 u2. fmlookup elems i1 = Some u1 \<Longrightarrow> fmlookup elems i2 = Some u2 \<Longrightarrow> i1 \<noteq> i2 \<Longrightarrow>
                 reach_blocks env enc mem elemTy u1 (slice (elem_offset esz sizes i1) esz d)
                 \<inter> reach_blocks env enc mem elemTy u2 (slice (elem_offset esz sizes i2) esz d) = {}"
    and owns: "\<And>i u. fmlookup elems i = Some u \<Longrightarrow>
                 val_owned env enc mem elemTy u (slice (elem_offset esz sizes i) esz d)"
    and sib: "\<And>i u. i \<noteq> idx \<Longrightarrow> fmlookup elems i = Some u \<Longrightarrow>
                slice (elem_offset esz sizes i) esz d' = slice (elem_offset esz sizes i) esz d
                \<and> blocks_agree mem mem' (reach_blocks env enc mem elemTy u (slice (elem_offset esz sizes i) esz d))"
    and new: "reach_blocks env enc mem' elemTy w1 (slice (elem_offset esz sizes idx) esz d')
              \<subseteq> reach_blocks env enc mem elemTy v1 (slice (elem_offset esz sizes idx) esz d)"
    and newo: "val_owned env enc mem' elemTy w1 (slice (elem_offset esz sizes idx) esz d')"
  shows "\<And>i u. fmlookup (fmupd idx w1 elems) i = Some u \<Longrightarrow>
           \<exists>u0. fmlookup elems i = Some u0
              \<and> reach_blocks env enc mem' elemTy u (slice (elem_offset esz sizes i) esz d')
                \<subseteq> reach_blocks env enc mem elemTy u0 (slice (elem_offset esz sizes i) esz d)"
    and "\<And>i1 u1 i2 u2. fmlookup (fmupd idx w1 elems) i1 = Some u1 \<Longrightarrow> fmlookup (fmupd idx w1 elems) i2 = Some u2 \<Longrightarrow>
           i1 \<noteq> i2 \<Longrightarrow>
           reach_blocks env enc mem' elemTy u1 (slice (elem_offset esz sizes i1) esz d')
           \<inter> reach_blocks env enc mem' elemTy u2 (slice (elem_offset esz sizes i2) esz d') = {}"
    and "\<And>i u. fmlookup (fmupd idx w1 elems) i = Some u \<Longrightarrow>
           val_owned env enc mem' elemTy u (slice (elem_offset esz sizes i) esz d')"
proof -
  have A: "\<exists>u0. fmlookup elems i = Some u0
              \<and> reach_blocks env enc mem' elemTy u (slice (elem_offset esz sizes i) esz d')
                \<subseteq> reach_blocks env enc mem elemTy u0 (slice (elem_offset esz sizes i) esz d)
              \<and> val_owned env enc mem' elemTy u (slice (elem_offset esz sizes i) esz d')"
    if l: "fmlookup (fmupd idx w1 elems) i = Some u" for i u
  proof (cases "i = idx")
    case True
    with l have u: "u = w1" by simp
    show ?thesis unfolding True u using lk new newo by blast
  next
    case False
    with l have l0: "fmlookup elems i = Some u" by simp
    note S = sib[OF False l0]
    have r: "reach_blocks env enc mem' elemTy u (slice (elem_offset esz sizes i) esz d')
             = reach_blocks env enc mem elemTy u (slice (elem_offset esz sizes i) esz d)"
      unfolding conjunct1[OF S] by (rule reach_blocks_agree[OF conjunct2[OF S]])
    have o: "val_owned env enc mem' elemTy u (slice (elem_offset esz sizes i) esz d')"
      unfolding conjunct1[OF S] val_owned_agree[OF conjunct2[OF S]] by (rule owns[OF l0])
    show ?thesis using l0 r o by blast
  qed
  show "\<exists>u0. fmlookup elems i = Some u0
              \<and> reach_blocks env enc mem' elemTy u (slice (elem_offset esz sizes i) esz d')
                \<subseteq> reach_blocks env enc mem elemTy u0 (slice (elem_offset esz sizes i) esz d)"
    if "fmlookup (fmupd idx w1 elems) i = Some u" for i u
    using A[OF that] by blast
  show "val_owned env enc mem' elemTy u (slice (elem_offset esz sizes i) esz d')"
    if "fmlookup (fmupd idx w1 elems) i = Some u" for i u
    using A[OF that] by blast
  show "reach_blocks env enc mem' elemTy u1 (slice (elem_offset esz sizes i1) esz d')
        \<inter> reach_blocks env enc mem' elemTy u2 (slice (elem_offset esz sizes i2) esz d') = {}"
    if l1: "fmlookup (fmupd idx w1 elems) i1 = Some u1" and l2: "fmlookup (fmupd idx w1 elems) i2 = Some u2"
      and ne: "i1 \<noteq> i2" for i1 u1 i2 u2
  proof -
    from A[OF l1] obtain a1 where a1: "fmlookup elems i1 = Some a1"
      and s1: "reach_blocks env enc mem' elemTy u1 (slice (elem_offset esz sizes i1) esz d')
               \<subseteq> reach_blocks env enc mem elemTy a1 (slice (elem_offset esz sizes i1) esz d)" by blast
    from A[OF l2] obtain a2 where a2: "fmlookup elems i2 = Some a2"
      and s2: "reach_blocks env enc mem' elemTy u2 (slice (elem_offset esz sizes i2) esz d')
               \<subseteq> reach_blocks env enc mem elemTy a2 (slice (elem_offset esz sizes i2) esz d)" by blast
    from disj[OF a1 a2 ne] s1 s2 show ?thesis by blast
  qed
qed

(* A fixed array with new elements, each reaching no more than the old
   element at its index. *)
lemma unalloc_FixedArray:
  assumes fixed: "dims_all_fixed dims"
    and E1: "\<And>i u. fmlookup elems' i = Some u \<Longrightarrow>
               \<exists>u0. fmlookup elems i = Some u0
                  \<and> reach_blocks env enc mem' elemTy u (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs'')
                    \<subseteq> reach_blocks env enc mem elemTy u0 (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs)"
    and E2: "\<And>i1 u1 i2 u2. fmlookup elems' i1 = Some u1 \<Longrightarrow> fmlookup elems' i2 = Some u2 \<Longrightarrow> i1 \<noteq> i2 \<Longrightarrow>
               reach_blocks env enc mem' elemTy u1 (slice (elem_offset (gsz env enc elemTy) sizes i1) (gsz env enc elemTy) bs'')
               \<inter> reach_blocks env enc mem' elemTy u2 (slice (elem_offset (gsz env enc elemTy) sizes i2) (gsz env enc elemTy) bs'') = {}"
    and E3: "\<And>i u. fmlookup elems' i = Some u \<Longrightarrow>
               val_owned env enc mem' elemTy u (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs'')"
  shows "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs''
           \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
         \<and> val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs''"
proof
  let ?esz = "gsz env enc elemTy"
  show "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs''
        \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
  proof
    fix b assume "b \<in> reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs''"
    then obtain i u where l: "fmlookup elems' i = Some u"
      and b: "b \<in> reach_blocks env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz bs'')"
      using fixed by auto
    from E1[OF l] b obtain u0 where l0: "fmlookup elems i = Some u0"
      and b0: "b \<in> reach_blocks env enc mem elemTy u0 (slice (elem_offset ?esz sizes i) ?esz bs)" by blast
    from reach_blocks_FixedArray_elem[OF fixed l0] b0
    show "b \<in> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs" by blast
  qed
  show "val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs''"
    using fixed E2 E3 by simp
qed

(* A descriptor whose data region holds data before and data' after, with
   new elements, each reaching no more than the old element at its index. *)
lemma unalloc_Desc:
  assumes nf: "\<not> dims_all_fixed dims"
    and dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)"
    and rd: "mem_read mem (MP_Addr blk od) (gsz env enc elemTy * sizes_count sizes) = Some data"
    and rd': "mem_read mem' (MP_Addr blk od) (gsz env enc elemTy * sizes_count sizes) = Some data'"
    and notin: "\<And>i u. fmlookup elems i = Some u \<Longrightarrow>
                  blk \<notin> reach_blocks env enc mem elemTy u (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) data)"
    and E1: "\<And>i u. fmlookup elems' i = Some u \<Longrightarrow>
               \<exists>u0. fmlookup elems i = Some u0
                  \<and> reach_blocks env enc mem' elemTy u (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) data')
                    \<subseteq> reach_blocks env enc mem elemTy u0 (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) data)"
    and E2: "\<And>i1 u1 i2 u2. fmlookup elems' i1 = Some u1 \<Longrightarrow> fmlookup elems' i2 = Some u2 \<Longrightarrow> i1 \<noteq> i2 \<Longrightarrow>
               reach_blocks env enc mem' elemTy u1 (slice (elem_offset (gsz env enc elemTy) sizes i1) (gsz env enc elemTy) data')
               \<inter> reach_blocks env enc mem' elemTy u2 (slice (elem_offset (gsz env enc elemTy) sizes i2) (gsz env enc elemTy) data') = {}"
    and E3: "\<And>i u. fmlookup elems' i = Some u \<Longrightarrow>
               val_owned env enc mem' elemTy u (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) data')"
  shows "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs
           \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
         \<and> val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs"
proof
  let ?esz = "gsz env enc elemTy"
  have blk_in: "blk \<in> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    using nf dec by simp
  have el_in: "reach_blocks env enc mem elemTy u0 (slice (elem_offset ?esz sizes i) ?esz data)
               \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    if "fmlookup elems i = Some u0" for i u0
    using nf dec rd that by auto
  show "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs
        \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
  proof
    fix b assume "b \<in> reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs"
    hence "b = blk \<or> (\<exists>i u. fmlookup elems' i = Some u
              \<and> b \<in> reach_blocks env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz data'))"
      using nf dec rd' by auto
    thus "b \<in> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    proof
      assume "b = blk"
      thus ?thesis using blk_in by simp
    next
      assume "\<exists>i u. fmlookup elems' i = Some u
              \<and> b \<in> reach_blocks env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz data')"
      then obtain i u where l: "fmlookup elems' i = Some u"
        and b: "b \<in> reach_blocks env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz data')" by blast
      from E1[OF l] b obtain u0 where l0: "fmlookup elems i = Some u0"
        and b0: "b \<in> reach_blocks env enc mem elemTy u0 (slice (elem_offset ?esz sizes i) ?esz data)" by blast
      from el_in[OF l0] b0 show ?thesis by blast
    qed
  qed
  have notin': "blk \<notin> reach_blocks env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz data')"
    if l: "fmlookup elems' i = Some u" for i u
  proof -
    from E1[OF l] obtain u0 where l0: "fmlookup elems i = Some u0"
      and s: "reach_blocks env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz data')
              \<subseteq> reach_blocks env enc mem elemTy u0 (slice (elem_offset ?esz sizes i) ?esz data)" by blast
    from notin[OF l0] s show ?thesis by blast
  qed
  show "val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes elems') bs"
    using nf dec rd' notin' E2 E3 by simp
qed


section \<open>An update with a value that reaches no block\<close>

(* The induction on the path, of the same shape as path_update_sound: one
   step goes into a component; the updated component reaches no more than
   the old one (induction hypothesis), the other components keep their
   bytes and their blocks. (The casts of the path need no hypothesis here:
   the reach and the ownership of an array do not depend on its dimension
   kinds beyond fixed versus descriptor.) *)
lemma path_update_unalloc_conj:
  assumes enc: "valid_encoding enc"
    and rep': "rep_val env enc hmap mem' ty' v' bs'"
    and r0: "reach_blocks env enc mem' ty' v' bs' = {}"
  shows "rep_val env enc hmap mem ty v bs \<Longrightarrow> val_owned env enc mem ty v bs
    \<Longrightarrow> path_loc env enc mem ty bs path = Some (ty', bs0, l)
    \<Longrightarrow> get_value_at_path v path = Inr vold
    \<Longrightarrow> update_value_at_path v path v' = Inr w
    \<Longrightarrow> update_at env enc mem mem' ty v bs ty' vold bs0 l bs' bs''
    \<Longrightarrow> reach_blocks env enc mem' ty w bs'' \<subseteq> reach_blocks env enc mem ty v bs
        \<and> val_owned env enc mem' ty w bs''"
proof (induction path arbitrary: ty v bs bs0 l vold w bs'')
  case Nil
  hence e: "ty' = ty" "bs0 = bs" "l = PL_Here 0" "vold = v" "w = v'" by simp_all
  have len: "length bs' = gsz env enc ty" using rep_val_length[OF enc rep'] e(1) by simp
  have "bs'' = splice 0 bs' bs" using Nil.prems(6) unfolding update_at_def e by simp
  also have "\<dots> = bs'" using len rep_val_length[OF enc Nil.prems(1)] by (simp add: splice_all)
  finally have bs'': "bs'' = bs'" .
  have r: "reach_blocks env enc mem' ty w bs'' = {}" unfolding bs'' e(5) by (rule r0[unfolded e(1)])
  show ?case unfolding r using reach_empty_owned[OF r] by simp
next
  case (Cons s rest)
  from path_loc_ConsD[OF Cons.prems(3)] obtain ty1 bs1 l1 l' where
    st: "path_step env enc mem ty bs s = Some (ty1, bs1, l1)"
    and pl: "path_loc env enc mem ty1 bs1 rest = Some (ty', bs0, l')" and l: "l = loc_compose l1 l'"
    by blast
  from Cons.prems(4) obtain v1 where sg: "step_get v s = Some v1" and g: "get_value_at_path v1 rest = Inr vold"
    by (auto simp: get_value_at_path_Cons)
  from Cons.prems(5) obtain v1' w1 where sg': "step_get v s = Some v1'"
    and u: "update_value_at_path v1' rest v' = Inr w1" and sp: "step_put v s w1 = Some w"
    by (auto simp: update_value_at_path_Cons)
  have v1': "v1' = v1" using sg sg' by simp
  note u = u[unfolded v1']
  note rep1 = path_step_rep[OF enc Cons.prems(1) st sg]
  note reach1 = path_step_reach[OF enc Cons.prems(1) st sg]
  note own1 = val_owned_step[OF enc Cons.prems(1,2) st sg]
  note reach_old = path_loc_reach[OF enc rep1 pl g]
  have len': "length bs' = gsz env enc ty'" by (rule rep_val_length[OF enc rep'])
  have len1: "length bs1 = gsz env enc ty1" by (rule rep_val_length[OF enc rep1])
  have inside': "\<And>o2. l' = PL_Here o2 \<Longrightarrow> o2 + gsz env enc ty' \<le> gsz env enc ty1"
    using path_loc_Here[OF enc rep1 _ g] pl len1 by metis
  have memq': "\<And>q. l' = PL_Mem q \<Longrightarrow> \<exists>blk ofs. q = MP_Addr blk ofs \<and> blk \<in> reach_blocks env enc mem ty1 v1 bs1"
    using path_loc_Mem_reach[OF enc rep1 _ g] pl by metis
  define bs1'' where "bs1'' = (case l' of PL_Here o2 \<Rightarrow> splice o2 bs' bs1 | PL_Mem _ \<Rightarrow> bs1)"
  let ?Rv = "reach_blocks env enc mem ty v bs"
  let ?Rc = "reach_blocks env enc mem ty1 v1 bs1"
  let ?Rold = "reach_blocks env enc mem ty' vold bs0"
  \<comment> \<open>The in-place steps share the byte-level reasoning of inplace_step_bytes.\<close>
  have inplace: "\<And>o1. l1 = PL_Here o1 \<Longrightarrow>
       reach_blocks env enc mem' ty1 w1 (slice o1 (gsz env enc ty1) bs'') \<subseteq> ?Rc
       \<and> val_owned env enc mem' ty1 w1 (slice o1 (gsz env enc ty1) bs'')
       \<and> (\<forall>S. S \<subseteq> ?Rv \<longrightarrow> S \<inter> ?Rc = {} \<longrightarrow> blocks_agree mem mem' S)
       \<and> length bs'' = length bs
       \<and> (\<forall>ofs n. ofs + n \<le> o1 \<or> o1 + gsz env enc ty1 \<le> ofs \<longrightarrow> ofs + n \<le> length bs \<longrightarrow> slice ofs n bs'' = slice ofs n bs)"
  proof -
    fix o1 assume l1: "l1 = PL_Here o1"
    from path_step_Here[OF enc Cons.prems(1) st[unfolded l1] sg]
    have bs1: "bs1 = slice o1 (gsz env enc ty1) bs" and comp: "o1 + gsz env enc ty1 \<le> length bs" by auto
    have upd: "case loc_compose (PL_Here o1) l' of
                PL_Here off \<Rightarrow> blocks_agree mem mem' (?Rv - ?Rold) \<and> bs'' = splice off bs' bs
              | PL_Mem q \<Rightarrow> (\<exists>blk ofs. q = MP_Addr blk ofs) \<and> mem_write mem q bs' = Some mem' \<and> bs'' = bs"
      using Cons.prems(6) unfolding update_at_def l l1 by simp
    note B = inplace_step_bytes[OF reach1 reach_old comp bs1 len' inside' memq' upd bs1''_def]
    have IH_pre: "update_at env enc mem mem' ty1 v1 bs1 ty' vold bs0 l' bs' bs1''"
      unfolding update_at_def using B(1) by (cases l') simp_all
    note IH = Cons.IH[OF rep1 own1 pl g u IH_pre]
    show "reach_blocks env enc mem' ty1 w1 (slice o1 (gsz env enc ty1) bs'') \<subseteq> ?Rc
       \<and> val_owned env enc mem' ty1 w1 (slice o1 (gsz env enc ty1) bs'')
       \<and> (\<forall>S. S \<subseteq> ?Rv \<longrightarrow> S \<inter> ?Rc = {} \<longrightarrow> blocks_agree mem mem' S)
       \<and> length bs'' = length bs
       \<and> (\<forall>ofs n. ofs + n \<le> o1 \<or> o1 + gsz env enc ty1 \<le> ofs \<longrightarrow> ofs + n \<le> length bs \<longrightarrow> slice ofs n bs'' = slice ofs n bs)"
    proof (intro conjI allI impI)
      show "reach_blocks env enc mem' ty1 w1 (slice o1 (gsz env enc ty1) bs'') \<subseteq> ?Rc"
        using conjunct1[OF IH] by (simp only: B(4))
      show "val_owned env enc mem' ty1 w1 (slice o1 (gsz env enc ty1) bs'')"
        using conjunct2[OF IH] by (simp only: B(4))
      show "length bs'' = length bs" by (rule B(3))
    qed (rule B(2) B(5); assumption)+
  qed
  show ?case
  proof (cases s)
    case (LVPath_RecordProj f)
    from st sg obtain ftys fvs where ty: "ty = CoreTy_Record ftys" and v: "v = CV_Record fvs"
      unfolding LVPath_RecordProj by (cases ty; cases v) (auto split: option.splits)
    from st obtain fty where fty: "map_of ftys f = Some fty" and ty1: "ty1 = fty"
      and bs1: "bs1 = slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs"
      and l1: "l1 = PL_Here (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f)"
      unfolding LVPath_RecordProj ty by (auto split: option.splits)
    from sg have fv: "map_of fvs f = Some v1" unfolding LVPath_RecordProj v by simp
    from sp have w: "w = CV_Record (AList.update f w1 fvs)" unfolding LVPath_RecordProj v using fv by simp
    let ?fo = "field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys"
    note I = inplace[OF l1, unfolded ty1 bs1 ty v]
    have frame: "\<And>S. S \<subseteq> reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs \<Longrightarrow>
                   S \<inter> reach_blocks env enc mem fty v1 (slice (?fo f) (gsz env enc fty) bs) = {} \<Longrightarrow>
                   blocks_agree mem mem' S"
      using conjunct1[OF conjunct2[OF conjunct2[OF I]]] by blast
    have same: "\<And>ofs n. ofs + n \<le> ?fo f \<or> ?fo f + gsz env enc fty \<le> ofs \<Longrightarrow> ofs + n \<le> length bs \<Longrightarrow>
                  slice ofs n bs'' = slice ofs n bs"
      using conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF I]]]] by blast
    show ?thesis unfolding w ty v
      by (rule unalloc_Record_step[OF Cons.prems(1)[unfolded ty v] Cons.prems(2)[unfolded ty v] fty fv
                frame same conjunct1[OF I] conjunct1[OF conjunct2[OF I]]])
  next
    case (LVPath_VariantProj c)
    from sg obtain ctor payload where v: "v = CV_Variant ctor payload"
      unfolding LVPath_VariantProj by (cases v) auto
    from sg have c: "ctor = c" and v1: "v1 = payload" unfolding LVPath_VariantProj v by (auto split: if_splits)
    from st obtain dt args where ty: "ty = CoreTy_Datatype dt args" unfolding LVPath_VariantProj by (cases ty) auto
    from st obtain tyvars payloadTy where lk: "fmlookup (TE_DataCtors env) c = Some (dt, tyvars, payloadTy)"
      and ty1: "ty1 = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
      and bs1: "bs1 = slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs"
      and l1: "l1 = PL_Here (tag_size env dt)"
      unfolding LVPath_VariantProj ty by (auto split: option.splits if_splits)
    from sp have w: "w = CV_Variant ctor w1" unfolding LVPath_VariantProj v using c by simp
    note lk' = lk[unfolded c[symmetric]]
    note I = inplace[OF l1, unfolded ty1 bs1 v1]
    have o: "val_owned env enc mem' (CoreTy_Datatype dt args) (CV_Variant ctor w1) bs''
             = val_owned env enc mem' (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) w1
                 (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs'')"
      using lk' by simp
    show ?thesis unfolding w ty v o reach_blocks_Variant_payload[OF lk']
      using conjunct1[OF I] conjunct1[OF conjunct2[OF I]] ..
  next
    case (LVPath_ArrayProj idx)
    from st sg obtain elemTy dims al sizes elems where ty: "ty = CoreTy_Array elemTy dims"
      and v: "v = CV_Array al sizes elems"
      unfolding LVPath_ArrayProj by (cases ty; cases v) (auto split: option.splits)
    from sg have lk: "fmlookup elems idx = Some v1" unfolding LVPath_ArrayProj v by simp
    from sp have w: "w = CV_Array al sizes (fmupd idx w1 elems)" unfolding LVPath_ArrayProj v using lk by simp
    let ?esz = "gsz env enc elemTy"
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case True
      note E = rep_val_FixedArray_E[OF Cons.prems(1)[unfolded ty v] True]
      from st have ty1: "ty1 = elemTy"
        and l1: "l1 = PL_Here (elem_offset ?esz (dims_sizes dims) idx)"
        and inb: "index_in_bounds (dims_sizes dims) idx"
        unfolding LVPath_ArrayProj ty using True by (auto split: if_splits)
      have bs1: "bs1 = slice (elem_offset ?esz sizes idx) ?esz bs"
        using conjunct1[OF path_step_Here[OF enc Cons.prems(1) st[unfolded l1] sg]] unfolding ty1 E(1) .
      note I = inplace[OF l1, unfolded ty1 bs1 E(1)[symmetric] ty v]
      note I2 = conjunct1[OF conjunct2[OF conjunct2[OF I]]]
      note I5 = conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF I]]]]
      note own_f = Cons.prems(2)[unfolded ty v val_owned.simps CoreType.case if_P[OF True]]
      note disj = conjunct1[OF own_f, rule_format]
      note owns = conjunct2[OF own_f, rule_format]
      have sib: "slice (elem_offset ?esz sizes idx') ?esz bs'' = slice (elem_offset ?esz sizes idx') ?esz bs
                 \<and> blocks_agree mem mem' (reach_blocks env enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz bs))"
        if ne: "idx' \<noteq> idx" and lkj: "fmlookup elems idx' = Some vj" for idx' vj
      proof -
        have inb': "index_in_bounds sizes idx'" using lkj E(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
        have bnd: "elem_offset ?esz sizes idx' + ?esz \<le> length bs"
          using elem_offset_bound[OF inb', of ?esz] E(3) by simp
        have disjo: "elem_offset ?esz sizes idx' + ?esz \<le> elem_offset ?esz sizes idx
                    \<or> elem_offset ?esz sizes idx + ?esz \<le> elem_offset ?esz sizes idx'"
          using elem_offset_disjoint[OF inb' inb[unfolded E(1)[symmetric]] ne] .
        have same: "slice (elem_offset ?esz sizes idx') ?esz bs'' = slice (elem_offset ?esz sizes idx') ?esz bs"
          using I5 disjo bnd by blast
        have sub: "reach_blocks env enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz bs)
                   \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
          by (rule reach_blocks_FixedArray_elem[OF True lkj])
        have disjR: "reach_blocks env enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz bs)
                     \<inter> reach_blocks env enc mem elemTy v1 (slice (elem_offset ?esz sizes idx) ?esz bs) = {}"
          by (rule disj[OF lkj lk ne])
        have "blocks_agree mem mem' (reach_blocks env enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz bs))"
          using I2 sub disjR by blast
        with same show ?thesis ..
      qed
      note El = unalloc_elems[OF lk disj owns sib conjunct1[OF I] conjunct1[OF conjunct2[OF I]]]
      show ?thesis unfolding w ty v by (rule unalloc_FixedArray[OF True El])
    next
      case False
      \<comment> \<open>The descriptor step: the component lives in the data block.\<close>
      from rep_val_Desc_E[OF Cons.prems(1)[unfolded ty v] False] obtain pd where
        D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
           "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
           "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
           "take (enc_ptr_size enc) bs = encode_ptr enc pd"
        and empty: "sizes_count sizes = 0 \<Longrightarrow> pd = MP_Null"
        and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) pd
                           (?esz * sizes_count sizes) data
                           \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                                rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
        by blast
      have inb: "index_in_bounds sizes idx" using lk D(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
      have cnt: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb] by simp
      have ptr: "desc_ptr enc bs = Some pd" by (rule desc_ptr_of_take[OF enc D(8)])
      have szs: "desc_sizes enc (length dims) bs = Some sizes"
        using desc_sizes_of_dims_ok[OF enc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
      let ?eo = "elem_offset ?esz sizes idx"
      let ?n = "?esz * sizes_count sizes"
      from st have ty1: "ty1 = elemTy"
        and rd1: "mem_read mem (ptr_off pd ?eo) ?esz = Some bs1"
        and l1: "l1 = PL_Mem (ptr_off pd ?eo)"
        unfolding LVPath_ArrayProj ty using False ptr szs inb by (auto split: option.splits if_splits)
      from nonempty[OF cnt] obtain data where
        reg: "data_region_ok mem (allocatable_dims dims) pd ?n data" by blast
      have rd: "mem_read mem pd ?n = Some data" using reg by (simp add: data_region_ok_def)
      from rd obtain blk od where pd: "pd = MP_Addr blk od" by (cases pd) (auto simp: mem_read_def)
      have lendata: "length data = ?n" using mem_read_Some_block[OF rd] by (auto simp: length_slice_le)
      have bs1: "bs1 = slice ?eo ?esz data" using mem_read_sub[OF rd elem_offset_bound[OF inb]] rd1 by simp
      have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)"
        unfolding D(8) pd by (rule decode_ptr_encode_ptr[OF enc])
      \<comment> \<open>The ownership facts of the descriptor.\<close>
      have own: "(\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow> blk \<notin> reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))
                 \<and> (\<forall>idx1 v1 idx2 v2. fmlookup elems idx1 = Some v1 \<longrightarrow> fmlookup elems idx2 = Some v2 \<longrightarrow> idx1 \<noteq> idx2 \<longrightarrow>
                      reach_blocks env enc mem elemTy v1 (slice (elem_offset ?esz sizes idx1) ?esz data)
                      \<inter> reach_blocks env enc mem elemTy v2 (slice (elem_offset ?esz sizes idx2) ?esz data) = {})
                 \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                      val_owned env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
        using Cons.prems(2) unfolding ty v val_owned.simps CoreType.case using False dec cnt rd[unfolded pd] by simp
      note notin = conjunct1[OF own, rule_format]
      note disj = conjunct1[OF conjunct2[OF own], rule_format]
      note owns = conjunct2[OF conjunct2[OF own], rule_format]
      have blk_notc: "blk \<notin> ?Rc" using notin[OF lk] unfolding ty1 bs1 .
      have eo_bnd: "?eo + ?esz \<le> ?n" by (rule elem_offset_bound[OF inb])
      \<comment> \<open>After the update: the data region holds data', the descriptor bytes are unchanged.\<close>
      have "\<exists>data'. bs'' = bs \<and> mem_read mem' pd ?n = Some data'
             \<and> reach_blocks env enc mem' ty1 w1 (slice ?eo ?esz data') \<subseteq> ?Rc
             \<and> val_owned env enc mem' ty1 w1 (slice ?eo ?esz data')
             \<and> (\<forall>idx' v. idx' \<noteq> idx \<longrightarrow> fmlookup elems idx' = Some v \<longrightarrow>
                  slice (elem_offset ?esz sizes idx') ?esz data' = slice (elem_offset ?esz sizes idx') ?esz data
                  \<and> blocks_agree mem mem' (reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx') ?esz data)))"
      proof (cases l')
        case (PL_Here o2)
        with l l1 have lm: "l = PL_Mem (ptr_off pd (?eo + o2))" by (simp add: ptr_off_add)
        from Cons.prems(6) have wr: "mem_write mem (ptr_off pd (?eo + o2)) bs' = Some mem'" and bs'': "bs'' = bs"
          unfolding update_at_def lm by auto
        have in2: "o2 + gsz env enc ty' \<le> ?esz" using inside'[OF PL_Here] unfolding ty1 .
        have rng: "?eo + o2 + length bs' \<le> ?n" using in2 eo_bnd len' by simp
        \<comment> \<open>The component's update, seen from the component: in place, the data block untouched.\<close>
        have agree_c: "blocks_agree mem mem' (?Rc - ?Rold)"
          by (rule mem_write_agree_other[OF wr[unfolded pd ptr_off.simps]]) (use blk_notc in blast)
        have IH_pre: "update_at env enc mem mem' ty1 v1 bs1 ty' vold bs0 l' bs' bs1''"
          unfolding update_at_def PL_Here bs1''_def using agree_c by simp
        note IH = Cons.IH[OF rep1 own1 pl g u IH_pre]
        have data': "mem_read mem' pd ?n = Some (splice (?eo + o2) bs' data)"
          by (rule mem_read_after_write_sub[OF rd rng wr])
        have sl: "slice ?eo ?esz (splice (?eo + o2) bs' data) = bs1''"
          unfolding bs1''_def PL_Here PathLoc.case bs1
          by (subst slice_splice_inside) (use in2 eo_bnd lendata len' in simp_all)
        have newc: "reach_blocks env enc mem' ty1 w1 (slice ?eo ?esz (splice (?eo + o2) bs' data)) \<subseteq> ?Rc
                    \<and> val_owned env enc mem' ty1 w1 (slice ?eo ?esz (splice (?eo + o2) bs' data))"
          unfolding sl by (rule IH)
        have sibs: "\<And>idx' v. idx' \<noteq> idx \<Longrightarrow> fmlookup elems idx' = Some v \<Longrightarrow>
                  slice (elem_offset ?esz sizes idx') ?esz (splice (?eo + o2) bs' data) = slice (elem_offset ?esz sizes idx') ?esz data
                  \<and> blocks_agree mem mem' (reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx') ?esz data))"
        proof -
          fix idx' vj assume ne: "idx' \<noteq> idx" and lkj: "fmlookup elems idx' = Some vj"
          have inb': "index_in_bounds sizes idx'" using lkj D(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
          have disjo: "elem_offset ?esz sizes idx' + ?esz \<le> ?eo \<or> ?eo + ?esz \<le> elem_offset ?esz sizes idx'"
            using elem_offset_disjoint[OF inb' inb ne] .
          have "slice (elem_offset ?esz sizes idx') ?esz (splice (?eo + o2) bs' data) = slice (elem_offset ?esz sizes idx') ?esz data"
            using disjo in2 len' by (intro slice_splice_disjoint) (use rng lendata in auto)
          moreover have "blocks_agree mem mem' (reach_blocks env enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz data))"
            by (rule mem_write_agree_other[OF wr[unfolded pd ptr_off.simps]]) (rule notin[OF lkj])
          ultimately show "slice (elem_offset ?esz sizes idx') ?esz (splice (?eo + o2) bs' data) = slice (elem_offset ?esz sizes idx') ?esz data
                  \<and> blocks_agree mem mem' (reach_blocks env enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz data))" ..
        qed
        show ?thesis using bs'' data' newc sibs by blast
      next
        case (PL_Mem q)
        with l l1 have lm: "l = PL_Mem q" by simp
        from Cons.prems(6) obtain qb qo where q: "q = MP_Addr qb qo"
          and wr: "mem_write mem q bs' = Some mem'" and bs'': "bs'' = bs"
          unfolding update_at_def lm by auto
        from memq'[OF PL_Mem] q have qb: "qb \<in> ?Rc" by simp
        have qb_blk: "qb \<noteq> blk" using qb blk_notc by auto
        have IH_pre: "update_at env enc mem mem' ty1 v1 bs1 ty' vold bs0 l' bs' bs1''"
          unfolding update_at_def PL_Mem bs1''_def using q wr by simp
        note IH = Cons.IH[OF rep1 own1 pl g u IH_pre]
        have data': "mem_read mem' pd ?n = Some data"
          using mem_read_write_other_block[OF wr[unfolded q] qb_blk[symmetric]] rd unfolding pd by simp
        have b1: "bs1'' = slice ?eo ?esz data" unfolding bs1''_def PL_Mem PathLoc.case bs1 ..
        have newc: "reach_blocks env enc mem' ty1 w1 (slice ?eo ?esz data) \<subseteq> ?Rc
                    \<and> val_owned env enc mem' ty1 w1 (slice ?eo ?esz data)"
          unfolding b1[symmetric] by (rule IH)
        have sibs: "\<And>idx' v. idx' \<noteq> idx \<Longrightarrow> fmlookup elems idx' = Some v \<Longrightarrow>
                  slice (elem_offset ?esz sizes idx') ?esz data = slice (elem_offset ?esz sizes idx') ?esz data
                  \<and> blocks_agree mem mem' (reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx') ?esz data))"
        proof -
          fix idx' vj assume ne: "idx' \<noteq> idx" and lkj: "fmlookup elems idx' = Some vj"
          have "reach_blocks env enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz data) \<inter> ?Rc = {}"
            unfolding ty1 bs1 by (rule disj[OF lkj lk ne])
          hence "qb \<notin> reach_blocks env enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz data)"
            using qb by blast
          thus "slice (elem_offset ?esz sizes idx') ?esz data = slice (elem_offset ?esz sizes idx') ?esz data
                  \<and> blocks_agree mem mem' (reach_blocks env enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz data))"
            using mem_write_agree_other[OF wr[unfolded q]] by blast
        qed
        show ?thesis using bs'' data' newc sibs by blast
      qed
      then obtain data' where bs'': "bs'' = bs" and rd': "mem_read mem' pd ?n = Some data'"
        and new: "reach_blocks env enc mem' ty1 w1 (slice ?eo ?esz data') \<subseteq> ?Rc"
        and newo: "val_owned env enc mem' ty1 w1 (slice ?eo ?esz data')"
        and sibs: "\<And>idx' v. idx' \<noteq> idx \<Longrightarrow> fmlookup elems idx' = Some v \<Longrightarrow>
                  slice (elem_offset ?esz sizes idx') ?esz data' = slice (elem_offset ?esz sizes idx') ?esz data
                  \<and> blocks_agree mem mem' (reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx') ?esz data))"
        by blast
      note El = unalloc_elems[OF lk disj owns sibs new[unfolded ty1 bs1] newo[unfolded ty1]]
      show ?thesis unfolding w ty v bs''
        by (rule unalloc_Desc[OF False dec rd[unfolded pd] rd'[unfolded pd] notin El])
    qed
  next
    case (LVPath_ArrayCast dims')
    from st sg obtain elemTy dims al sizes elems where ty: "ty = CoreTy_Array elemTy dims"
      and v: "v = CV_Array al sizes elems"
      unfolding LVPath_ArrayCast by (cases ty; cases v) (auto split: option.splits)
    from sg have match: "sizes_match_dims sizes dims'"
      and v1: "v1 = CV_Array (allocatable_dims dims') sizes elems"
      unfolding LVPath_ArrayCast v by (auto split: if_splits)
    from st have cat: "dims_all_fixed dims' = dims_all_fixed dims"
      and ty1: "ty1 = CoreTy_Array elemTy dims'" and bs1: "bs1 = bs" and l1: "l1 = PL_Here 0"
      unfolding LVPath_ArrayCast ty by (auto split: if_splits)
    from sp obtain al1 elems' where w1: "w1 = CV_Array al1 sizes elems'"
      and w: "w = CV_Array al sizes elems'"
      unfolding LVPath_ArrayCast v using match by (auto split: CoreValue.splits if_splits)
    \<comment> \<open>The cast changes neither the bytes nor what they reach.\<close>
    note I = inplace[OF l1]
    have lenbs: "length bs = gsz env enc ty1" using len1 unfolding bs1 .
    have I3: "length bs'' = length bs" by (rule conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF I]]]])
    have sl: "slice 0 (gsz env enc ty1) bs'' = bs''" using I3 lenbs by (simp add: slice_0)
    have a: "reach_blocks env enc mem' ty w bs'' = reach_blocks env enc mem' ty1 w1 bs''"
      unfolding ty w ty1 w1 using cat by simp
    have b: "?Rv = ?Rc" unfolding ty v ty1 v1 bs1 using cat by simp
    have c: "val_owned env enc mem' ty w bs'' = val_owned env enc mem' ty1 w1 bs''"
      unfolding ty w ty1 w1 using cat by simp
    show ?thesis unfolding a b c
      using conjunct1[OF I, unfolded sl] conjunct1[OF conjunct2[OF I], unfolded sl] ..
  qed
qed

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
proof -
  note C = path_update_unalloc_conj[OF assms(1) assms(8) assms(10) assms(2) assms(3) assms(4) assms(6) assms(7) assms(9)]
  show "reach_blocks env enc mem' ty w bs'' \<subseteq> reach_blocks env enc mem ty v bs" by (rule conjunct1[OF C])
  show "val_owned env enc mem' ty w bs''" by (rule conjunct2[OF C])
qed

end
