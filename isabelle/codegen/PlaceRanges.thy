theory PlaceRanges
  imports PlaceOf RepValRanges
begin

(* ========================================================================== *)
(* The byte ranges of a value along a walk, and what the bytes determine      *)
(* (minic/DESIGN.md, section 12.4: anchored and frozen)                       *)
(* ========================================================================== *)

(* reach_ranges (RepValRanges.thy) is the set of byte ranges that the
   representation of a value reads outside its own bytes. This theory has
   what the notion `frozen` of SimClaims.thy needs of it, for any environment
   and encoding:

    - covered: every range of one set lies inside a range of another, so
      that two memories that agree on the second agree on the first;
    - one step of a walk (path_step, step_place): the bytes and the ranges
      of the component lie inside the bytes and the ranges of the whole;
    - the ranges are determined by the bytes (reach_ranges_bytes): two
      values that the same bytes represent at one type have the same
      ranges, although rep_val is not injective (the flag of an array
      value, the handle of an extern value);
    - the ranges of a represented value are in live blocks
      (reach_ranges_live). ranges_agree mem mem' says nothing of a block
      that is dead in mem, so it is this that turns two agreements with one
      memory into an agreement of the two others (ranges_agree_via). *)


section \<open>Ranges inside ranges\<close>

(* Every range of Rs that is at an address lies inside a range of Rs0. *)
definition covered :: "(MPtr \<times> nat) set \<Rightarrow> (MPtr \<times> nat) set \<Rightarrow> bool" where
  "covered Rs Rs0 \<longleftrightarrow>
     (\<forall>(p, n) \<in> Rs. \<forall>b off. p = MP_Addr b off \<longrightarrow>
        (\<exists>off0 n0. (MP_Addr b off0, n0) \<in> Rs0 \<and> off0 \<le> off \<and> off + n \<le> off0 + n0))"

lemma covered_subset: "Rs \<subseteq> Rs0 \<Longrightarrow> covered Rs Rs0"
  unfolding covered_def by fastforce

lemma covered_Un: "covered A C \<Longrightarrow> covered B C \<Longrightarrow> covered (A \<union> B) C"
  unfolding covered_def by auto

lemma covered_insert: "covered {r} C \<Longrightarrow> covered B C \<Longrightarrow> covered (insert r B) C"
  using covered_Un[of "{r}" C B] by simp

lemma covered_empty [simp]: "covered {} C"
  unfolding covered_def by simp

lemma covered_single_sub:
  assumes "(MP_Addr b off0, n0) \<in> C" and "off0 \<le> off" and "off + n \<le> off0 + n0"
  shows "covered {(MP_Addr b off, n)} C"
  unfolding covered_def using assms by auto

lemma covered_single_null [simp]: "covered {(MP_Null, n)} C"
  unfolding covered_def by simp

lemma ranges_agree_covered:
  assumes ag: "ranges_agree mem mem' Rs0" and cov: "covered Rs Rs0"
  shows "ranges_agree mem mem' Rs"
proof (rule ranges_agreeI)
  fix b off n d assume rin: "(MP_Addr b off, n) \<in> Rs" and lk: "fmlookup (MM_Blocks mem) b = Some d"
  from cov rin obtain off0 n0 where r0: "(MP_Addr b off0, n0) \<in> Rs0" and le: "off0 \<le> off" "off + n \<le> off0 + n0"
    unfolding covered_def by fast
  from ranges_agreeD[OF ag r0 lk] obtain d' where lk': "fmlookup (MM_Blocks mem') b = Some d'"
    and len: "length d' = length d"
    and same: "\<And>k. off0 \<le> k \<Longrightarrow> k < off0 + n0 \<Longrightarrow> k < length d \<Longrightarrow> d' ! k = d ! k" by blast
  have "\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k"
    using same le by auto
  with lk' len show "\<exists>d'. fmlookup (MM_Blocks mem') b = Some d' \<and> length d' = length d
                  \<and> (\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k)"
    by blast
qed

lemma ranges_agree_Un:
  "ranges_agree mem mem' A \<Longrightarrow> ranges_agree mem mem' B \<Longrightarrow> ranges_agree mem mem' (A \<union> B)"
  unfolding ranges_agree_def by blast


section \<open>The ranges of a component\<close>

(* One step of path_step: the ranges of the component are among those of
   the whole, and an element of a descriptor lies inside the data range. *)
lemma path_step_ranges:
  assumes enc: "valid_encoding enc"
    and rep: "rep_val env enc hmap mem ty v bs"
    and ps: "path_step env enc mem ty bs s = Some (ty1, bs1, l1)"
    and sg: "step_get v s = Some v1"
  shows "reach_ranges env enc mem ty1 v1 bs1 \<subseteq> reach_ranges env enc mem ty v bs
         \<and> (\<forall>p. l1 = PL_Mem p \<longrightarrow>
              (\<exists>b off n0 dlt. (MP_Addr b off, n0) \<in> reach_ranges env enc mem ty v bs
                  \<and> p = MP_Addr b (off + dlt) \<and> dlt + gsz env enc ty1 \<le> n0))"
proof (cases s)
  case (LVPath_RecordProj f)
  from ps sg obtain ftys fvs where ty: "ty = CoreTy_Record ftys" and v: "v = CV_Record fvs"
    unfolding LVPath_RecordProj by (cases ty; cases v) (auto split: option.splits)
  from ps obtain fty where fty: "map_of ftys f = Some fty"
    and ty1: "ty1 = fty"
    and bs1: "bs1 = slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs"
    and l1: "l1 = PL_Here (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f)"
    unfolding LVPath_RecordProj ty by (auto split: option.splits)
  from sg have fv: "map_of fvs f = Some v1" unfolding LVPath_RecordProj v by simp
  from rep_val_Record_E[OF rep[unfolded v]] ty obtain
    dist: "distinct (map fst ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) fvs ftys"
    by auto
  from map_of_SomeD[OF fv] obtain i where i: "i < length fvs" and fvi: "fvs ! i = (f, v1)"
    by (auto simp: in_set_conv_nth)
  have lens: "length fvs = length ftys" using flds by (rule list_all2_lengthD)
  obtain n2 fty2 where ftyi: "ftys ! i = (n2, fty2)" by (cases "ftys ! i")
  from list_all2_nthD[OF flds i] fvi ftyi have n2: "n2 = f" by auto
  have "map_of ftys f = Some fty2"
    using ftyi n2 i lens dist by (metis map_of_eq_Some_iff nth_mem)
  with fty have fty2: "fty2 = fty" by simp
  have i': "i < length ftys" using i lens by simp
  have sub: "reach_ranges env enc mem ty1 v1 bs1 \<subseteq> reach_ranges env enc mem ty v bs"
    unfolding ty1 bs1 ty v by (rule reach_ranges_Record_fld_nth[OF i i' fvi ftyi[unfolded n2 fty2]])
  show ?thesis using sub l1 by simp
next
  case (LVPath_VariantProj c)
  from sg obtain ctor payload where v: "v = CV_Variant ctor payload"
    unfolding LVPath_VariantProj by (cases v) auto
  from sg have c: "ctor = c" and v1: "v1 = payload" unfolding LVPath_VariantProj v by (auto split: if_splits)
  from rep_val_Variant_E[OF rep[unfolded v]] obtain dt args tyvars payloadTy where
    ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)"
    and "length tyvars = length args" "ctor \<in> set (dt_ctors env dt)"
      "length bs = gsz env enc (CoreTy_Datatype dt args)"
      "take (tag_size env dt) bs = encode_val enc (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor)))"
    and r: "rep_val env enc hmap mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    by blast
  from ps have ty1: "ty1 = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
    and bs1: "bs1 = slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs"
    and l1: "l1 = PL_Here (tag_size env dt)"
    unfolding LVPath_VariantProj ty using lk c by auto
  have sub: "reach_ranges env enc mem ty1 v1 bs1 \<subseteq> reach_ranges env enc mem ty v bs"
    unfolding ty v ty1 bs1 v1 reach_ranges_Variant_payload[OF lk] by simp
  show ?thesis using sub l1 by simp
next
  case (LVPath_ArrayProj idx)
  from ps sg obtain elemTy dims al sizes elems where ty: "ty = CoreTy_Array elemTy dims"
    and v: "v = CV_Array al sizes elems"
    unfolding LVPath_ArrayProj by (cases ty; cases v) (auto split: option.splits)
  from sg have lk: "fmlookup elems idx = Some v1" unfolding LVPath_ArrayProj v by simp
  let ?esz = "gsz env enc elemTy"
  show ?thesis
  proof (cases "dims_all_fixed dims")
    case True
    note E = rep_val_FixedArray_E[OF rep[unfolded ty v] True]
    from ps have ty1: "ty1 = elemTy"
      and bs1: "bs1 = slice (elem_offset ?esz (dims_sizes dims) idx) ?esz bs"
      and l1: "l1 = PL_Here (elem_offset ?esz (dims_sizes dims) idx)"
      unfolding LVPath_ArrayProj ty using True by (auto split: if_splits)
    have sub: "reach_ranges env enc mem ty1 v1 bs1 \<subseteq> reach_ranges env enc mem ty v bs"
      unfolding ty v ty1 bs1 E(1) by (rule reach_ranges_FixedArray_elem[OF True lk])
    show ?thesis using sub l1 by simp
  next
    case False
    from rep_val_Desc_E[OF rep[unfolded ty v] False] obtain p where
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
    have inb: "index_in_bounds sizes idx"
      using lk D(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
    have cnt: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb] by simp
    have ptr: "desc_ptr enc bs = Some p" by (rule desc_ptr_of_take[OF enc D(8)])
    have szs: "desc_sizes enc (length dims) bs = Some sizes"
      using desc_sizes_of_dims_ok[OF enc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
    from ps have ty1: "ty1 = elemTy"
      and rd1: "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz = Some bs1"
      and l1: "l1 = PL_Mem (ptr_off p (elem_offset ?esz sizes idx))"
      unfolding LVPath_ArrayProj ty using False ptr szs inb by (auto split: option.splits if_splits)
    from nonempty[OF cnt] obtain data where
      reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data"
      by blast
    have rd: "mem_read mem p (?esz * sizes_count sizes) = Some data" using reg by (simp add: data_region_ok_def)
    from mem_read_sub[OF rd elem_offset_bound[OF inb]] rd1
    have bs1: "bs1 = slice (elem_offset ?esz sizes idx) ?esz data" by simp
    from rd obtain blk off where p: "p = MP_Addr blk off" by (cases p) (auto simp: mem_read_def)
    have sub: "reach_ranges env enc mem ty1 v1 bs1 \<subseteq> reach_ranges env enc mem ty v bs"
      unfolding ty v ty1 bs1 by (rule reach_ranges_Desc_elem[OF enc False D(8)[unfolded p] rd[unfolded p] lk])
    have rin: "(MP_Addr blk off, ?esz * sizes_count sizes) \<in> reach_ranges env enc mem ty v bs"
      unfolding ty v by (rule reach_ranges_Desc[OF enc False D(8)[unfolded p]])
    have le: "elem_offset ?esz sizes idx + gsz env enc ty1 \<le> ?esz * sizes_count sizes"
      unfolding ty1 by (rule elem_offset_bound[OF inb])
    have "\<exists>b off' n0 dlt. (MP_Addr b off', n0) \<in> reach_ranges env enc mem ty v bs
            \<and> ptr_off p (elem_offset ?esz sizes idx) = MP_Addr b (off' + dlt) \<and> dlt + gsz env enc ty1 \<le> n0"
      using rin le unfolding p by auto
    then show ?thesis using sub l1 by simp
  qed
next
  case (LVPath_ArrayCast dims')
  from ps sg obtain elemTy dims al sizes elems where ty: "ty = CoreTy_Array elemTy dims"
    and v: "v = CV_Array al sizes elems"
    unfolding LVPath_ArrayCast by (cases ty; cases v) (auto split: option.splits)
  from sg have v1: "v1 = CV_Array (allocatable_dims dims') sizes elems"
    unfolding LVPath_ArrayCast v by (auto split: if_splits)
  from ps have cat: "dims_all_fixed dims' = dims_all_fixed dims"
    and ty1: "ty1 = CoreTy_Array elemTy dims'" and bs1: "bs1 = bs" and l1: "l1 = PL_Here 0"
    unfolding LVPath_ArrayCast ty by (auto split: if_splits)
  have sub: "reach_ranges env enc mem ty1 v1 bs1 \<subseteq> reach_ranges env enc mem ty v bs"
    unfolding ty1 bs1 v1 v ty using cat by simp
  show ?thesis using sub l1 by simp
qed

(* One step of step_place (casts included): the ranges of the component, and
   its own bytes, lie inside the bytes and the ranges of the whole. The one
   exception is the descriptor that a cast of a fixed array to a descriptor
   type makes: its own bytes are somewhere else (in a new block). *)
lemma step_place_ranges:
  assumes enc: "valid_encoding enc"
    and rep: "rep_val env enc hmap mem ty v bs" and rd: "mem_read mem q1 (gsz env enc ty) = Some bs"
    and stp: "step_place G env enc mem ty q1 s q" and tps: "type_at_path env ty [s] = Some ty'"
    and sg: "step_get v s = Some v'"
    and rd': "mem_read mem q (gsz env enc ty') = Some bs'"
  shows "covered (reach_ranges env enc mem ty' v' bs') (insert (q1, gsz env enc ty) (reach_ranges env enc mem ty v bs))"
    and "\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
              \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims')
         \<Longrightarrow> covered {(q, gsz env enc ty')} (insert (q1, gsz env enc ty) (reach_ranges env enc mem ty v bs))"
proof -
  let ?C = "insert (q1, gsz env enc ty) (reach_ranges env enc mem ty v bs)"
  have "covered (reach_ranges env enc mem ty' v' bs') ?C
        \<and> (\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
              \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims')
           \<longrightarrow> covered {(q, gsz env enc ty')} ?C)"
  proof (cases "\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'")
    case True
    then obtain elemTy dims dims' where ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayCast dims'"
      by blast
    let ?esz = "gsz env enc elemTy" and ?P = "enc_ptr_size enc"
    from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems"
      by (cases v) auto
    from sg[unfolded s v] have match: "sizes_match_dims sizes dims'"
      and v': "v' = CV_Array (allocatable_dims dims') sizes elems"
      by (auto split: if_splits)
    from tps[unfolded ty s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
      and ty': "ty' = CoreTy_Array elemTy dims'"
      by (auto split: if_splits)
    note sp = stp[unfolded ty s step_place_cast]
    from sp have in1: "ptr_in G q1" by blast
    then obtain b1 off1 where q1: "q1 = MP_Addr b1 off1" by (rule ptr_in_AddrE)
    note repA = rep[unfolded ty v] and rdA = rd[unfolded ty]
    show ?thesis
    proof (cases "dims_all_fixed dims' = dims_all_fixed dims")
      case same: True
      with sp have q: "q = q1" by simp
      note S = step_place_sound_cast_same[OF enc repA match same alloc, of "allocatable_dims dims'"]
      have gs: "gsz env enc ty' = gsz env enc ty" unfolding ty' ty by (rule conjunct1[OF conjunct2[OF S]])
      have bb: "bs' = bs" using rd' rd unfolding q gs by simp
      have e: "reach_ranges env enc mem ty' v' bs' = reach_ranges env enc mem ty v bs"
        unfolding bb ty' v' ty v using same by simp
      have c1: "covered (reach_ranges env enc mem ty' v' bs') ?C" unfolding e by (rule covered_subset) blast
      have c2: "covered {(q, gsz env enc ty')} ?C" unfolding q gs by (rule covered_subset) simp
      show ?thesis using c1 c2 by simp
    next
      case diff: False
      show ?thesis
      proof (cases "dims_all_fixed dims")
        case fx: True
        have nfx: "\<not> dims_all_fixed dims'" using diff fx by simp
        from sp diff fx have view: "view_desc env enc mem elemTy dims (length dims') q1 q" by simp
        note E = rep_val_FixedArray_E[OF repA fx]
        have cnt: "sizes_count sizes = dims_count dims" unfolding E(1) by simp
        from view[unfolded view_desc_def] obtain bsd where
          rdd: "mem_read mem q (desc_size ?P (length dims')) = Some bsd"
          and tk: "take ?P bsd = encode_ptr enc (if dims_count dims = 0 then MP_Null else q1)"
          by blast
        have gs': "gsz env enc ty' = desc_size ?P (length dims')" unfolding ty' using nfx by simp
        have bb: "bs' = bsd" using rd' rdd unfolding gs' by simp
        have rdq1: "mem_read mem q1 (?esz * sizes_count sizes) = Some bs" using rdA fx cnt by simp
        have gs1: "gsz env enc ty = ?esz * sizes_count sizes" unfolding ty using fx cnt by simp
        have "reach_ranges env enc mem ty' v' bs' \<subseteq> ?C"
        proof (cases "dims_count dims = 0")
          case True
          have pn: "(if dims_count dims = 0 then MP_Null else q1) = MP_Null" using True by simp
          have "decode_ptr enc (take ?P bsd) = Some MP_Null"
            unfolding tk pn by (rule decode_ptr_encode_ptr[OF enc])
          then show ?thesis unfolding bb ty' v' using nfx by simp
        next
          case False
          have pa: "(if dims_count dims = 0 then MP_Null else q1) = MP_Addr b1 off1" using False q1 by simp
          have dp: "decode_ptr enc (take ?P bsd) = Some (MP_Addr b1 off1)"
            unfolding tk pa by (rule decode_ptr_encode_ptr[OF enc])
          let ?U = "\<Union> {reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)
                        | idx w. fmlookup elems idx = Some w}"
          have L: "reach_ranges env enc mem (CoreTy_Array elemTy dims') (CV_Array (allocatable_dims dims') sizes elems) bsd
                   = insert (MP_Addr b1 off1, ?esz * sizes_count sizes) ?U"
            using nfx dp rdq1[unfolded q1] by simp
          have Rr: "reach_ranges env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs = ?U"
            using fx by simp
          have g1: "gsz env enc (CoreTy_Array elemTy dims) = ?esz * sizes_count sizes" using fx cnt by simp
          show ?thesis unfolding bb ty' v' ty v q1 L Rr g1 by (rule subset_refl)
        qed
        then have "covered (reach_ranges env enc mem ty' v' bs') ?C" by (rule covered_subset)
        moreover have "\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
              \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims'" using ty s fx nfx by blast
        ultimately show ?thesis by blast
      next
        case nfx: False
        have fx: "dims_all_fixed dims'" using diff nfx by simp
        have sz: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF match fx])
        have cnt: "sizes_count sizes = dims_count dims'" unfolding sz by simp
        have gs': "gsz env enc ty' = ?esz * sizes_count sizes" unfolding ty' using fx cnt by simp
        have gs: "gsz env enc ty = desc_size ?P (length dims)" unfolding ty using nfx by simp
        from rep_val_Desc_E[OF repA nfx] obtain p where
          D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
             "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
             "length bs = desc_size ?P (length dims)" "desc_dims_ok enc sizes bs"
             "take ?P bs = encode_ptr enc p"
          and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
          and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                             (?esz * sizes_count sizes) data
                             \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                                  rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
          by blast
        show ?thesis
        proof (cases "sizes_count sizes = 0")
          case True
          have q: "q = q1" using sp diff nfx True cnt by simp
          have noel: "\<And>idx. fmlookup elems idx = None" by (rule no_elems_of_count_0[OF D(2) True])
          have r0: "reach_ranges env enc mem ty' v' bs' = {}" unfolding ty' v' using fx noel by simp
          have own: "covered {(q, gsz env enc ty')} ?C"
            unfolding q q1 gs' True by (rule covered_single_sub[where ?off0.0 = off1 and ?n0.0 = "gsz env enc ty"])
                                           (simp_all add: q1)
          show ?thesis unfolding r0 using own by simp
        next
          case nz: False
          from sp diff nfx nz cnt obtain bsd where
            rdd: "mem_read mem q1 (desc_size ?P (length dims)) = Some bsd"
            and tk: "take ?P bsd = encode_ptr enc q" by auto
          have bsd: "bsd = bs" using rdd rdA nfx by simp
          have "encode_ptr enc q = encode_ptr enc p" using tk D(8) unfolding bsd by simp
          hence pq: "p = q"
            using decode_ptr_encode_ptr[OF enc, of p] decode_ptr_encode_ptr[OF enc, of q] by simp
          from rd'[unfolded gs'] obtain b off where qa: "q = MP_Addr b off" by (cases q) (auto simp: mem_read_def)
          have dp: "decode_ptr enc (take ?P bs) = Some (MP_Addr b off)"
            unfolding D(8) pq qa by (rule decode_ptr_encode_ptr[OF enc])
          let ?U = "\<Union> {reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs')
                        | idx w. fmlookup elems idx = Some w}"
          have L: "reach_ranges env enc mem (CoreTy_Array elemTy dims') (CV_Array (allocatable_dims dims') sizes elems) bs' = ?U"
            using fx by simp
          have Rr: "reach_ranges env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
                    = insert (MP_Addr b off, ?esz * sizes_count sizes) ?U"
            using nfx dp rd'[unfolded gs' qa] by simp
          have sub: "reach_ranges env enc mem ty' v' bs' \<subseteq> reach_ranges env enc mem ty v bs"
            unfolding ty' v' ty v L Rr by blast
          have own: "(q, gsz env enc ty') \<in> reach_ranges env enc mem ty v bs"
            unfolding ty v gs' qa Rr by simp
          have c1: "covered (reach_ranges env enc mem ty' v' bs') ?C"
            by (rule covered_subset) (use sub in blast)
          have c2: "covered {(q, gsz env enc ty')} ?C"
            by (rule covered_subset) (use own in blast)
          show ?thesis using c1 c2 by simp
        qed
      qed
    qed
  next
    case False
    from stp[unfolded step_place_other[OF False]] obtain bs1 ty1 bsx l where
      rd1: "mem_read mem q1 (gsz env enc ty) = Some bs1"
      and st0: "path_step env enc mem ty bs1 s = Some (ty1, bsx, l)" and q: "q = loc_ptr q1 l" by blast
    have bs1: "bs1 = bs" using rd1 rd by simp
    note st = st0[unfolded bs1]
    have ty1: "ty1 = ty'" using path_step_type[OF st, of "[]"] tps by simp
    note st' = st[unfolded ty1]
    have "mem_read mem q (gsz env enc ty') = Some bsx"
      unfolding q by (rule path_step_read[OF enc rep rd st' sg])
    with rd' have bb: "bs' = bsx" by simp
    note R = path_step_ranges[OF enc rep st' sg]
    have c1: "covered (reach_ranges env enc mem ty' v' bs') ?C"
      by (rule covered_subset) (use R[THEN conjunct1] bb in blast)
    have c2: "covered {(q, gsz env enc ty')} ?C"
    proof (cases l)
      case (PL_Here dlt)
      from path_step_Here[OF enc rep st'[unfolded PL_Here] sg]
      have i: "dlt + gsz env enc ty' \<le> length bs" by simp
      have len: "length bs = gsz env enc ty" by (rule rep_val_length[OF enc rep])
      show ?thesis
      proof (cases q1)
        case MP_Null
        then show ?thesis unfolding q PL_Here by simp
      next
        case (MP_Addr b1 off1)
        show ?thesis unfolding q PL_Here MP_Addr loc_ptr.simps ptr_off.simps
          by (rule covered_single_sub[where ?off0.0 = off1 and ?n0.0 = "gsz env enc ty"])
             (use i len in simp_all)
      qed
    next
      case (PL_Mem p)
      from R[THEN conjunct2, rule_format, OF PL_Mem] obtain b off n0 dlt where
        rin: "(MP_Addr b off, n0) \<in> reach_ranges env enc mem ty v bs"
        and p: "p = MP_Addr b (off + dlt)" and le: "dlt + gsz env enc ty' \<le> n0" by blast
      show ?thesis unfolding q PL_Mem loc_ptr.simps p
        by (rule covered_single_sub[where ?off0.0 = off and ?n0.0 = n0]) (use rin le in simp_all)
    qed
    show ?thesis using c1 c2 by simp
  qed
  then show "covered (reach_ranges env enc mem ty' v' bs') ?C"
    and "\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
              \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims')
         \<Longrightarrow> covered {(q, gsz env enc ty')} ?C"
    by blast+
qed


(* path_step in another memory: only the element of a descriptor is read. *)
lemma path_step_other_mem:
  assumes ps: "path_step env enc mem ty bs s = Some (ty1, bs1, l)"
    and rd: "\<And>p. l = PL_Mem p \<Longrightarrow> \<exists>bs1'. mem_read mem' p (gsz env enc ty1) = Some bs1'"
  shows "\<exists>bs1'. path_step env enc mem' ty bs s = Some (ty1, bs1', l)"
proof (cases "\<exists>elemTy dims idx. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayProj idx \<and> \<not> dims_all_fixed dims")
  case False
  hence "path_step env enc mem' ty bs s = path_step env enc mem ty bs s"
    by (cases ty; cases s) simp_all
  with ps show ?thesis by simp
next
  case True
  then obtain elemTy dims idx where ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayProj idx"
    and nf: "\<not> dims_all_fixed dims" by blast
  let ?esz = "gsz env enc elemTy"
  note ps' = ps[unfolded ty s]
  obtain p where dp: "desc_ptr enc bs = Some p"
    using ps' nf by (cases "desc_ptr enc bs") simp_all
  obtain sizes where ds: "desc_sizes enc (length dims) bs = Some sizes"
    using ps' nf dp by (cases "desc_sizes enc (length dims) bs") simp_all
  have inb: "index_in_bounds sizes idx"
    using ps' nf dp ds by (simp split: if_splits)
  obtain bsx where rdx: "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz = Some bsx"
    using ps' nf dp ds inb by (cases "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz") simp_all
  from ps' nf dp ds inb rdx have ty1: "ty1 = elemTy"
    and l: "l = PL_Mem (ptr_off p (elem_offset ?esz sizes idx))" by auto
  from rd[OF l] obtain bs1' where "mem_read mem' (ptr_off p (elem_offset ?esz sizes idx)) ?esz = Some bs1'"
    unfolding ty1 by blast
  thus ?thesis unfolding ty s ty1 l using nf dp ds inb by simp
qed


section \<open>The ranges are determined by the bytes\<close>

(* Two element maps with one domain: the unions over their entries are equal
   when the entries at each index give the same set. *)
lemma UN_fmlookup_two:
  assumes dom: "fmdom elems = fmdom elems'"
    and eq: "\<And>idx v v'. fmlookup elems idx = Some v \<Longrightarrow> fmlookup elems' idx = Some v' \<Longrightarrow> f idx v = f idx v'"
  shows "\<Union> {f idx v | idx v. fmlookup elems idx = Some v} = \<Union> {f idx v | idx v. fmlookup elems' idx = Some v}"
proof -
  have "{f idx v | idx v. fmlookup elems idx = Some v} = {f idx v | idx v. fmlookup elems' idx = Some v}"
  proof (intro set_eqI iffI)
    fix S assume "S \<in> {f idx v | idx v. fmlookup elems idx = Some v}"
    then obtain idx v where S: "S = f idx v" and lk: "fmlookup elems idx = Some v" by blast
    from lk have "idx |\<in>| fmdom elems'" unfolding dom[symmetric] by (rule fmdomI)
    then obtain v' where lk': "fmlookup elems' idx = Some v'" by (rule fmdomE)
    have "S = f idx v'" unfolding S by (rule eq[OF lk lk'])
    with lk' show "S \<in> {f idx v | idx v. fmlookup elems' idx = Some v}" by blast
  next
    fix S assume "S \<in> {f idx v | idx v. fmlookup elems' idx = Some v}"
    then obtain idx v' where S: "S = f idx v'" and lk': "fmlookup elems' idx = Some v'" by blast
    from lk' have "idx |\<in>| fmdom elems" unfolding dom by (rule fmdomI)
    then obtain v where lk: "fmlookup elems idx = Some v" by (rule fmdomE)
    have "S = f idx v" unfolding S by (rule eq[OF lk lk', symmetric])
    with lk show "S \<in> {f idx v | idx v. fmlookup elems idx = Some v}" by blast
  qed
  then show ?thesis by simp
qed

(* rep_val is not injective: the flag of an array value and the handle of an
   extern value are not in the bytes. What the ranges depend on is: the
   fields are aligned with the field types; the tag gives the constructor;
   the sizes of an array come from its dimensions or from its descriptor,
   and the element map has all the indices of the sizes. *)
lemma reach_ranges_bytes:
  assumes enc: "valid_encoding enc" and tags: "\<And>dt. dt_tags_fit env dt"
  shows "rep_val env enc hmap mem ty v bs \<Longrightarrow> rep_val env enc hmap mem ty v' bs
         \<Longrightarrow> reach_ranges env enc mem ty v bs = reach_ranges env enc mem ty v' bs"
proof (induction v arbitrary: ty bs v')
  case (CV_Record fvs)
  from rep_val_Record_E[OF CV_Record.prems(1)] obtain ftys where ty: "ty = CoreTy_Record ftys"
    and dist: "distinct (map fst ftys)" and len: "length bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) fvs ftys"
    by blast
  from CV_Record.prems(2) obtain fvs' where v': "v' = CV_Record fvs'" unfolding ty by (cases v') auto
  from rep_val_Record_E[OF CV_Record.prems(2)[unfolded v']] ty have
    flds': "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) fvs' ftys"
    by auto
  let ?f = "\<lambda>((n1 :: string, v), (n2, fty)). reach_ranges env enc mem fty v
              (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
  have l1: "length fvs = length ftys" using flds by (rule list_all2_lengthD)
  have l2: "length fvs' = length ftys" using flds' by (rule list_all2_lengthD)
  have "map ?f (zip fvs ftys) = map ?f (zip fvs' ftys)"
  proof (rule nth_equalityI)
    show "length (map ?f (zip fvs ftys)) = length (map ?f (zip fvs' ftys))" using l1 l2 by simp
  next
    fix i assume "i < length (map ?f (zip fvs ftys))"
    then have i: "i < length fvs" and i': "i < length fvs'" and it: "i < length ftys" using l1 l2 by simp_all
    obtain n1 w where fi: "fvs ! i = (n1, w)" by (cases "fvs ! i")
    obtain n1' w' where fi': "fvs' ! i = (n1', w')" by (cases "fvs' ! i")
    obtain n2 fty where ti: "ftys ! i = (n2, fty)" by (cases "ftys ! i")
    let ?sl = "slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs"
    from list_all2_nthD[OF flds i] fi ti have r: "rep_val env enc hmap mem fty w ?sl" by simp
    from list_all2_nthD[OF flds' i'] fi' ti have r': "rep_val env enc hmap mem fty w' ?sl" by simp
    have in_fvs: "(n1, w) \<in> set fvs" using fi i by (metis nth_mem)
    have "reach_ranges env enc mem fty w ?sl = reach_ranges env enc mem fty w' ?sl"
      by (rule CV_Record.IH[OF in_fvs snds_pair r r'])
    then show "map ?f (zip fvs ftys) ! i = map ?f (zip fvs' ftys) ! i"
      using i i' it fi fi' ti by simp
  qed
  then have "\<Union> (set (map ?f (zip fvs ftys))) = \<Union> (set (map ?f (zip fvs' ftys)))" by simp
  then show ?case unfolding ty v' reach_ranges.simps(1) CoreType.case .
next
  case (CV_Variant ctor payload)
  from rep_val_Variant_E[OF CV_Variant.prems(1)] obtain dt args tyvars payloadTy where
    ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)"
    and lt: "length tyvars = length args" and cin: "ctor \<in> set (dt_ctors env dt)"
    and len: "length bs = gsz env enc (CoreTy_Datatype dt args)"
    and tag: "take (tag_size env dt) bs = encode_val enc (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor)))"
    and r: "rep_val env enc hmap mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    by blast
  from CV_Variant.prems(2) obtain ctor' payload' where v': "v' = CV_Variant ctor' payload'"
    unfolding ty by (cases v') auto
  from rep_val_Variant_E[OF CV_Variant.prems(2)[unfolded v']] obtain dt' args' tyvars' payloadTy' where
    ty': "ty = CoreTy_Datatype dt' args'"
    and lk0': "fmlookup (TE_DataCtors env) ctor' = Some (dt', tyvars', payloadTy')"
    and lt': "length tyvars' = length args'" and cin0': "ctor' \<in> set (dt_ctors env dt')"
    and len': "length bs = gsz env enc (CoreTy_Datatype dt' args')"
    and tag0': "take (tag_size env dt') bs = encode_val enc (MV_Int Unsigned (tag_bits env dt') (int (ctor_tag env dt' ctor')))"
    and r0': "rep_val env enc hmap mem (apply_subst (fmap_of_list (zip tyvars' args')) payloadTy') payload'
           (slice (tag_size env dt') (gsz env enc (apply_subst (fmap_of_list (zip tyvars' args')) payloadTy')) bs)"
    by blast
  from ty ty' have dd: "dt' = dt" and aa: "args' = args" by simp_all
  note lk' = lk0'[unfolded dd] and cin' = cin0'[unfolded dd] and tag' = tag0'[unfolded dd]
  have vt: "val_has_ty (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor))) (CTy_Int Unsigned (tag_bits env dt))"
    using ctor_tag_fits[OF cin tags] by simp
  have vt': "val_has_ty (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor'))) (CTy_Int Unsigned (tag_bits env dt))"
    using ctor_tag_fits[OF cin' tags] by simp
  have "Some (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor)))
        = Some (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor')))"
    using decode_val_encode_val[OF enc vt] decode_val_encode_val[OF enc vt'] tag tag' by simp
  then have "ctor_tag env dt ctor = ctor_tag env dt ctor'" by simp
  then have cc: "ctor' = ctor" using ctor_tag_inj[OF cin cin'] by simp
  from lk' lk have tv: "tyvars' = tyvars" and pt: "payloadTy' = payloadTy" unfolding cc by simp_all
  note r' = r0'[unfolded dd aa tv pt]
  have "reach_ranges env enc mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)
        = reach_ranges env enc mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload'
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    by (rule CV_Variant.IH[OF r r'])
  then show ?case unfolding ty v' cc reach_ranges_Variant_payload[OF lk] .
next
  case (CV_Array al sizes elems)
  from rep_val_Array_E[OF CV_Array.prems(1)] obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims"
    and smd: "sizes_match_dims sizes dims" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    by blast
  from CV_Array.prems(2) obtain al' sizes' elems' where v': "v' = CV_Array al' sizes' elems'"
    unfolding ty by (cases v') auto
  note rep = CV_Array.prems(1)[unfolded ty] and rep' = CV_Array.prems(2)[unfolded ty v']
  let ?esz = "gsz env enc elemTy"
  have IH: "\<And>idx w w' bs. fmlookup elems idx = Some w \<Longrightarrow> rep_val env enc hmap mem elemTy w bs
              \<Longrightarrow> rep_val env enc hmap mem elemTy w' bs
              \<Longrightarrow> reach_ranges env enc mem elemTy w bs = reach_ranges env enc mem elemTy w' bs"
    by (rule CV_Array.IH[OF fmran'I])
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    note E = rep_val_FixedArray_E[OF rep True] and E' = rep_val_FixedArray_E[OF rep' True]
    have ss: "sizes' = sizes" unfolding E(1) E'(1) ..
    have dd: "fmdom elems = fmdom elems'" unfolding E(2) E'(2) ss ..
    have "\<Union> {reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)
              | idx w. fmlookup elems idx = Some w}
          = \<Union> {reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)
              | idx w. fmlookup elems' idx = Some w}"
    proof (rule UN_fmlookup_two[OF dd])
      fix idx w w' assume lk: "fmlookup elems idx = Some w" and lk': "fmlookup elems' idx = Some w'"
      show "reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)
            = reach_ranges env enc mem elemTy w' (slice (elem_offset ?esz sizes idx) ?esz bs)"
        by (rule IH[OF lk E(4)[OF lk] E'(4)[OF lk', unfolded ss]])
    qed
    then show ?thesis unfolding ty v' ss using True by simp
  next
    case nfx: False
    from rep_val_Desc_E[OF rep nfx] obtain p where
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
    from rep_val_Desc_E[OF rep' nfx] obtain p' where
      D': "sizes_match_dims sizes' dims" "fmdom elems' = fset_of_list (all_indices sizes')"
         "sizes_valid sizes'" "sizes_count sizes' < u64_max" "?esz * sizes_count sizes' < u64_max"
         "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes' bs"
         "take (enc_ptr_size enc) bs = encode_ptr enc p'"
      and empty': "sizes_count sizes' = 0 \<Longrightarrow> p' = MP_Null"
      and nonempty': "sizes_count sizes' \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p'
                         (?esz * sizes_count sizes') data
                         \<and> (\<forall>idx v. fmlookup elems' idx = Some v \<longrightarrow>
                              rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes' idx) ?esz data))"
      by blast
    have s1: "desc_sizes enc (length dims) bs = Some sizes"
      using desc_sizes_of_dims_ok[OF enc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
    have s2: "desc_sizes enc (length dims) bs = Some sizes'"
      using desc_sizes_of_dims_ok[OF enc D'(3) D'(7)] sizes_match_dims_length[OF D'(1)] by simp
    from s1 s2 have ss: "sizes' = sizes" by simp
    have dp: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some p"
      unfolding D(8) by (rule decode_ptr_encode_ptr[OF enc])
    have dp': "decode_ptr enc (take (enc_ptr_size enc) bs) = Some p'"
      unfolding D'(8) by (rule decode_ptr_encode_ptr[OF enc])
    from dp dp' have pp: "p' = p" by simp
    have dd: "fmdom elems = fmdom elems'" unfolding D(2) D'(2) ss ..
    show ?thesis
    proof (cases "sizes_count sizes = 0")
      case True
      have dn: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some MP_Null" using dp empty[OF True] by simp
      show ?thesis unfolding ty v' using nfx dn by simp
    next
      case nz: False
      from nonempty[OF nz] obtain data where
        reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data"
        and els: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                    rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
        by blast
      from nonempty'[unfolded ss pp, OF nz] obtain data' where
        reg': "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data'"
        and els': "\<forall>idx v. fmlookup elems' idx = Some v \<longrightarrow>
                    rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data')"
        by blast
      have rd: "mem_read mem p (?esz * sizes_count sizes) = Some data" using reg by (simp add: data_region_ok_def)
      have rd': "mem_read mem p (?esz * sizes_count sizes) = Some data'" using reg' by (simp add: data_region_ok_def)
      from rd rd' have dd': "data' = data" by simp
      from rd obtain blk off where pa: "p = MP_Addr blk off" by (cases p) (auto simp: mem_read_def)
      have U: "\<Union> {reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data)
                | idx w. fmlookup elems idx = Some w}
            = \<Union> {reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data)
                | idx w. fmlookup elems' idx = Some w}"
      proof (rule UN_fmlookup_two[OF dd])
        fix idx w w' assume lk: "fmlookup elems idx = Some w" and lk': "fmlookup elems' idx = Some w'"
        show "reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data)
              = reach_ranges env enc mem elemTy w' (slice (elem_offset ?esz sizes idx) ?esz data)"
          by (rule IH[OF lk els[rule_format, OF lk] els'[rule_format, OF lk', unfolded dd']])
      qed
      show ?thesis unfolding ty v' ss using nfx dp[unfolded pa] rd[unfolded pa] U by simp
    qed
  qed
next
  case (CV_Bool b)
  then show ?case by (cases v') auto
next
  case (CV_FiniteInt s b i)
  then show ?case by (cases v') auto
next
  case (CV_Int i)
  then show ?case by simp
next
  case (CV_Real r)
  then show ?case by simp
next
  case (CV_Extern n l h)
  then show ?case by (cases v') auto
qed


section \<open>The ranges are in live blocks\<close>

(* A descriptor with no elements has the null pointer and no range; one with
   elements has its data readable (data_region_ok). *)
lemma reach_ranges_live:
  assumes enc: "valid_encoding enc"
  shows "rep_val env enc hmap mem ty v bs \<Longrightarrow> (MP_Addr b off, n) \<in> reach_ranges env enc mem ty v bs
         \<Longrightarrow> fmlookup (MM_Blocks mem) b \<noteq> None"
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  from rep_val_Record_E[OF CV_Record.prems(1)] obtain ftys where ty: "ty = CoreTy_Record ftys"
    and dist: "distinct (map fst ftys)" and len: "length bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) fvs ftys"
    by blast
  let ?fr = "\<lambda>((n1 :: string, v), (n2, fty)). reach_ranges env enc mem fty v
               (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
  from CV_Record.prems(2) have "(MP_Addr b off, n) \<in> \<Union> (?fr ` set (zip fvs ftys))"
    unfolding ty by simp
  then obtain x where x: "x \<in> set (zip fvs ftys)" and pin: "(MP_Addr b off, n) \<in> ?fr x" by blast
  obtain n1 w n2 fty where xe: "x = ((n1, w), (n2, fty))" by (cases x) auto
  have in_fvs: "(n1, w) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
  from x[unfolded xe] obtain i where i: "i < length fvs" "i < length ftys"
    and fi: "fvs ! i = (n1, w)" and ti: "ftys ! i = (n2, fty)"
    by (auto simp: set_zip)
  from list_all2_nthD[OF flds i(1)] fi ti have r: "rep_val env enc hmap mem fty w
      (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)" by simp
  from pin have pin': "(MP_Addr b off, n) \<in> reach_ranges env enc mem fty w
      (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
    unfolding xe by simp
  show ?case by (rule CV_Record.IH[OF in_fvs snds_pair r pin'])
next
  case (CV_Variant ctor payload)
  from rep_val_Variant_E[OF CV_Variant.prems(1)] obtain dt args tyvars payloadTy where
    ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)"
    and lt: "length tyvars = length args" and cin: "ctor \<in> set (dt_ctors env dt)"
    and len: "length bs = gsz env enc (CoreTy_Datatype dt args)"
    and tag: "take (tag_size env dt) bs = encode_val enc (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor)))"
    and r: "rep_val env enc hmap mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    by blast
  note pin = CV_Variant.prems(2)[unfolded ty reach_ranges_Variant_payload[OF lk]]
  show ?case by (rule CV_Variant.IH[OF r pin])
next
  case (CV_Array al sizes elems)
  from rep_val_Array_E[OF CV_Array.prems(1)] obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims"
    and smd: "sizes_match_dims sizes dims" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    by blast
  note rep = CV_Array.prems(1)[unfolded ty] and pin = CV_Array.prems(2)[unfolded ty]
  let ?esz = "gsz env enc elemTy"
  have IH: "\<And>idx w bs. fmlookup elems idx = Some w \<Longrightarrow> rep_val env enc hmap mem elemTy w bs
              \<Longrightarrow> (MP_Addr b off, n) \<in> reach_ranges env enc mem elemTy w bs
              \<Longrightarrow> fmlookup (MM_Blocks mem) b \<noteq> None"
    by (rule CV_Array.IH[OF fmran'I])
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    note E = rep_val_FixedArray_E[OF rep True]
    from pin have "\<exists>idx w. fmlookup elems idx = Some w
          \<and> (MP_Addr b off, n) \<in> reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)"
      using True by auto
    then obtain idx w where lk: "fmlookup elems idx = Some w"
      and pw: "(MP_Addr b off, n) \<in> reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)"
      by blast
    show ?thesis by (rule IH[OF lk E(4)[OF lk] pw])
  next
    case nfx: False
    from rep_val_Desc_E[OF rep nfx] obtain p where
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
    have dp: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some p"
      unfolding D(8) by (rule decode_ptr_encode_ptr[OF enc])
    show ?thesis
    proof (cases "sizes_count sizes = 0")
      case True
      have dn: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some MP_Null" using dp empty[OF True] by simp
      from pin show ?thesis using nfx dn by simp
    next
      case nz: False
      from nonempty[OF nz] obtain data where
        reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data"
        and els: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                    rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
        by blast
      have rd: "mem_read mem p (?esz * sizes_count sizes) = Some data" using reg by (simp add: data_region_ok_def)
      from rd obtain blk off0 where pa: "p = MP_Addr blk off0" by (cases p) (auto simp: mem_read_def)
      have live: "fmlookup (MM_Blocks mem) blk \<noteq> None"
        using rd unfolding pa by (auto simp: mem_read_def split: option.splits)
      from pin have "b = blk
          \<or> (\<exists>idx w. fmlookup elems idx = Some w
               \<and> (MP_Addr b off, n) \<in> reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data))"
        using nfx dp[unfolded pa] rd[unfolded pa] by auto
      then show ?thesis
      proof
        assume "b = blk"
        with live show ?thesis by simp
      next
        assume "\<exists>idx w. fmlookup elems idx = Some w
               \<and> (MP_Addr b off, n) \<in> reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data)"
        then obtain idx w where lk: "fmlookup elems idx = Some w"
          and pw: "(MP_Addr b off, n) \<in> reach_ranges env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data)"
          by blast
        show ?thesis by (rule IH[OF lk els[rule_format, OF lk] pw])
      qed
    qed
  qed
qed simp_all

(* Two memories that agree with a third on a set of ranges in live blocks
   of the third agree with each other there, up to the direction:
   ranges_agree mem1 mem2 is about the blocks that are live in mem1, and
   those are the blocks that are live in mem0. *)
lemma ranges_agree_via:
  assumes a1: "ranges_agree mem0 mem1 Rs" and a2: "ranges_agree mem0 mem2 Rs"
    and live: "\<And>b off n. (MP_Addr b off, n) \<in> Rs \<Longrightarrow> fmlookup (MM_Blocks mem0) b \<noteq> None"
  shows "ranges_agree mem1 mem2 Rs"
proof (rule ranges_agreeI)
  fix b off n d1 assume rin: "(MP_Addr b off, n) \<in> Rs" and lk1: "fmlookup (MM_Blocks mem1) b = Some d1"
  from live[OF rin] obtain d0 where lk0: "fmlookup (MM_Blocks mem0) b = Some d0" by blast
  from ranges_agreeD[OF a1 rin lk0] obtain e1 where e1: "fmlookup (MM_Blocks mem1) b = Some e1"
    and len1: "length e1 = length d0"
    and same1: "\<And>k. off \<le> k \<Longrightarrow> k < off + n \<Longrightarrow> k < length d0 \<Longrightarrow> e1 ! k = d0 ! k" by blast
  from ranges_agreeD[OF a2 rin lk0] obtain d2 where lk2: "fmlookup (MM_Blocks mem2) b = Some d2"
    and len2: "length d2 = length d0"
    and same2: "\<And>k. off \<le> k \<Longrightarrow> k < off + n \<Longrightarrow> k < length d0 \<Longrightarrow> d2 ! k = d0 ! k" by blast
  from e1 lk1 have ee: "e1 = d1" by simp
  have "\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length d1 \<longrightarrow> d2 ! k = d1 ! k"
    using same1 same2 len1 unfolding ee by simp
  with lk2 len2 len1 ee show "\<exists>d'. fmlookup (MM_Blocks mem2) b = Some d' \<and> length d' = length d1
                  \<and> (\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length d1 \<longrightarrow> d' ! k = d1 ! k)"
    by simp
qed

(* Agreement on ranges and agreement on blocks (mem_agree: the blocks of a
   set are the same in two memories). *)
lemma mem_agree_ranges:
  assumes "mem_agree S mem mem'" and "\<And>b off n. (MP_Addr b off, n) \<in> Rs \<Longrightarrow> b \<in> S"
  shows "ranges_agree mem mem' Rs"
proof (rule blocks_agree_ranges[where S = S])
  show "blocks_agree mem mem' S" using assms(1) unfolding mem_agree_def blocks_agree_def .
  show "\<And>p n b off. (p, n) \<in> Rs \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<in> S" using assms(2) by blast
qed

lemma ranges_agree_after:
  assumes ag: "ranges_agree mem0 mem Rs" and same: "mem_agree S mem mem'"
    and inS: "\<And>b off n. (MP_Addr b off, n) \<in> Rs \<Longrightarrow> b \<in> S"
  shows "ranges_agree mem0 mem' Rs"
proof (rule ranges_agreeI)
  fix b off n d assume rin: "(MP_Addr b off, n) \<in> Rs" and lk: "fmlookup (MM_Blocks mem0) b = Some d"
  from ranges_agreeD[OF ag rin lk] obtain d' where lk': "fmlookup (MM_Blocks mem) b = Some d'"
    and len: "length d' = length d"
    and eq: "\<And>k. off \<le> k \<Longrightarrow> k < off + n \<Longrightarrow> k < length d \<Longrightarrow> d' ! k = d ! k" by blast
  have "fmlookup (MM_Blocks mem') b = Some d'" using same inS[OF rin] lk' unfolding mem_agree_def by simp
  with len eq show "\<exists>d'. fmlookup (MM_Blocks mem') b = Some d' \<and> length d' = length d
                  \<and> (\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k)"
    by blast
qed

lemma ranges_agree_before:
  assumes ag: "ranges_agree mem1 mem3 Rs" and same: "mem_agree S mem1 mem2"
    and inS: "\<And>b off n. (MP_Addr b off, n) \<in> Rs \<Longrightarrow> b \<in> S"
  shows "ranges_agree mem2 mem3 Rs"
proof (rule ranges_agreeI)
  fix b off n d assume rin: "(MP_Addr b off, n) \<in> Rs" and lk: "fmlookup (MM_Blocks mem2) b = Some d"
  have lk1: "fmlookup (MM_Blocks mem1) b = Some d" using same inS[OF rin] lk unfolding mem_agree_def by simp
  from ranges_agreeD[OF ag rin lk1] obtain d' where "fmlookup (MM_Blocks mem3) b = Some d'"
    and "length d' = length d"
    and "\<And>k. off \<le> k \<Longrightarrow> k < off + n \<Longrightarrow> k < length d \<Longrightarrow> d' ! k = d ! k" by blast
  then show "\<exists>d'. fmlookup (MM_Blocks mem3) b = Some d' \<and> length d' = length d
                  \<and> (\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k)"
    by blast
qed

end
