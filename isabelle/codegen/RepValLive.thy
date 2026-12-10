theory RepValLive
  imports RepVal "../minic/MiniCExec"
begin

(* ========================================================================== *)
(* What a represented value reaches is live                                   *)
(* ========================================================================== *)

(* A block that a represented value reaches is a block of the memory: it is
   the block of the data pointer of a descriptor with elements, and
   rep_val reads the data there. (In a well formed memory it is therefore
   below MM_Next.) *)
lemma rep_val_reach_live:
  assumes "valid_encoding enc"
  shows "rep_val env enc hmap mem ty v bs \<Longrightarrow> b \<in> reach_blocks env enc mem ty v bs
         \<Longrightarrow> fmlookup (MM_Blocks mem) b \<noteq> None"
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  from rep_val_Record_E[OF CV_Record.prems(1)] obtain ftys where
    ty: "ty = CoreTy_Record ftys" and dist: "distinct (map fst ftys)"
    and len: "length bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) fvs ftys"
    by blast
  from CV_Record.prems(2)[unfolded ty] obtain x where x: "x \<in> set (zip fvs ftys)"
    and bin: "b \<in> (\<lambda>((n1, v), (n2, fty)). reach_blocks env enc mem fty v
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) x"
    by auto
  obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (metis prod.collapse)
  from x[unfolded xe] obtain i where i: "i < length fvs" "i < length ftys" "fvs ! i = (n1, v)" "ftys ! i = (n2, fty)"
    by (auto simp: set_zip)
  from list_all2_nthD[OF flds i(1)] i(3,4)
  have r: "rep_val env enc hmap mem fty v
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)" by auto
  have in_fvs: "(n1, v) \<in> set fvs" using i(1,3) by (metis nth_mem)
  show ?case by (rule CV_Record.IH[OF in_fvs snds_pair r]) (use bin xe in simp)
next
  case (CV_Variant ctor payload)
  from rep_val_Variant_E[OF CV_Variant.prems(1)] obtain dt args tyvars payloadTy where
    ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)"
    and rest: "length tyvars = length args" "ctor \<in> set (dt_ctors env dt)"
      "length bs = gsz env enc (CoreTy_Datatype dt args)"
      "take (tag_size env dt) bs = encode_val enc (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor)))"
    and r: "rep_val env enc hmap mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    by blast
  show ?case
    by (rule CV_Variant.IH[OF r CV_Variant.prems(2)[unfolded ty reach_blocks_Variant_payload[OF lk]]])
next
  case (CV_Array al sizes elems)
  from rep_val_Array_E[OF CV_Array.prems(1)] obtain elemTy dims where
    ty: "ty = CoreTy_Array elemTy dims" by blast
  let ?esz = "gsz env enc elemTy"
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    note E = rep_val_FixedArray_E[OF CV_Array.prems(1)[unfolded ty] True]
    from CV_Array.prems(2)[unfolded ty] True obtain idx v where lk: "fmlookup elems idx = Some v"
      and bin: "b \<in> reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
      by auto
    show ?thesis by (rule CV_Array.IH[OF fmran'I[OF lk] E(4)[OF lk] bin])
  next
    case False
    from rep_val_Desc_E[OF CV_Array.prems(1)[unfolded ty] False] obtain p where
      D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
         "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
         "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
         "take (enc_ptr_size enc) bs = encode_ptr enc p"
      and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
      and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
      by blast
    have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some p"
      unfolding D(8) by (rule decode_ptr_encode_ptr[OF assms])
    show ?thesis
    proof (cases p)
      case MP_Null
      with CV_Array.prems(2)[unfolded ty] False dec show ?thesis by simp
    next
      case (MP_Addr blk off)
      have cnt: "sizes_count sizes \<noteq> 0" using empty MP_Addr by auto
      from nonempty[OF cnt] obtain data where
        reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data"
        and elems_r: "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow>
                        rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
        by blast
      have rd: "mem_read mem (MP_Addr blk off) (?esz * sizes_count sizes) = Some data"
        using reg unfolding data_region_ok_def MP_Addr by simp
      have live: "fmlookup (MM_Blocks mem) blk \<noteq> None"
        using rd by (auto simp: mem_read_def split: option.splits)
      from CV_Array.prems(2)[unfolded ty] False dec MP_Addr rd
      have "b = blk \<or> (\<exists>idx v. fmlookup elems idx = Some v
                \<and> b \<in> reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
        by auto
      then show ?thesis
      proof
        assume "b = blk"
        with live show ?thesis by simp
      next
        assume "\<exists>idx v. fmlookup elems idx = Some v
                \<and> b \<in> reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
        then obtain idx v where lk: "fmlookup elems idx = Some v"
          and bin: "b \<in> reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)" by blast
        show ?thesis by (rule CV_Array.IH[OF fmran'I[OF lk] elems_r[OF lk] bin])
      qed
    qed
  qed
qed simp_all

(* In a well formed memory it is below MM_Next. *)
lemma rep_val_reach_below:
  assumes "valid_encoding enc" and "rep_val env enc hmap mem ty v bs" and "mem_wf mem"
  shows "reach_blocks env enc mem ty v bs \<subseteq> {..<MM_Next mem}"
proof
  fix b assume "b \<in> reach_blocks env enc mem ty v bs"
  from rep_val_reach_live[OF assms(1,2) this] assms(3) show "b \<in> {..<MM_Next mem}"
    unfolding mem_wf_def by (metis fmdom'I lessThan_iff not_None_eq)
qed

end
