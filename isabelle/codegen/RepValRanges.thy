theory RepValRanges
  imports StateRep "../minic/MiniCExec"
begin

(* ========================================================================== *)
(* The byte ranges that a representation reads                                *)
(* (minic/DESIGN.md, sections 4 and 12.4)                                     *)
(* ========================================================================== *)

(* reach_blocks (RepVal.thy) is the set of blocks that the representation of
   a value refers to: for a descriptor, the block that the data pointer
   points into, whatever part of the block the data are. That granularity is
   right for ownership (an allocatable array owns a whole block) and for the
   footprint. It is too coarse for the sharing clause of the statement
   invariant: a value of type T[] can be a view of one part of a block
   (r.a, a field of a record) while a reference writes another part of the
   same block (r.n), and the representation of the view does not depend on
   the bytes written.

   reach_ranges is the finer notion: the byte ranges that the representation
   reads outside its own bytes. For a descriptor with elements it is the
   range of the data (the pointer and the size of all the elements) and,
   recursively, the ranges of the elements. The recursion is that of
   reach_blocks, and the blocks of the ranges are the reachable blocks
   (reach_ranges_blocks).

   The frame lemma (rep_val_ranges_frame): the representation, the ranges
   and the reachable blocks are the same in every memory that agrees with
   the given one on the ranges (ranges_agree: the blocks of the ranges have
   the same length, and the same bytes inside the ranges). So a write that
   is disjoint from the bytes of a value and from its ranges leaves its
   representation alone (rep_val_ranges_write). *)


section \<open>The ranges\<close>

function reach_ranges :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MByte list
                            \<Rightarrow> (MPtr \<times> nat) set" where
  "reach_ranges env enc mem ty (CV_Record fvs) bs =
    (case ty of
       CoreTy_Record ftys \<Rightarrow>
         \<Union> (set (map (\<lambda>((n1, v), (n2, fty)).
               reach_ranges env enc mem fty v
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs))
             (zip fvs ftys)))
     | _ \<Rightarrow> {})"
| "reach_ranges env enc mem ty (CV_Variant ctor payload) bs =
    (case ty of
       CoreTy_Datatype dt args \<Rightarrow>
         (case fmlookup (TE_DataCtors env) ctor of
            Some (dt2, tyvars, payloadTy) \<Rightarrow>
              reach_ranges env enc mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
                (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)
          | None \<Rightarrow> {})
     | _ \<Rightarrow> {})"
| "reach_ranges env enc mem ty (CV_Array _ sizes elems) bs =
    (case ty of
       CoreTy_Array elemTy dims \<Rightarrow>
         (if dims_all_fixed dims then
            \<Union> {reach_ranges env enc mem elemTy v (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs)
                | idx v. fmlookup elems idx = Some v}
          else
            (case decode_ptr enc (take (enc_ptr_size enc) bs) of
               Some (MP_Addr blk off) \<Rightarrow>
                 insert (MP_Addr blk off, gsz env enc elemTy * sizes_count sizes)
                   (case mem_read mem (MP_Addr blk off) (gsz env enc elemTy * sizes_count sizes) of
                      Some data \<Rightarrow>
                        \<Union> {reach_ranges env enc mem elemTy v
                              (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) data)
                            | idx v. fmlookup elems idx = Some v}
                    | None \<Rightarrow> {})
             | _ \<Rightarrow> {}))
     | _ \<Rightarrow> {})"
| "reach_ranges env enc mem ty (CV_Bool _) bs = {}"
| "reach_ranges env enc mem ty (CV_FiniteInt _ _ _) bs = {}"
| "reach_ranges env enc mem ty (CV_Int _) bs = {}"
| "reach_ranges env enc mem ty (CV_Real _) bs = {}"
| "reach_ranges env enc mem ty (CV_Extern _ _ _) bs = {}"
  by pat_completeness auto

termination
  by (relation "measure (\<lambda>(env, enc, mem, ty, v, bs). size v)")
     (auto dest!: set_zip_leftD intro: size_record_field' size_array_lookup')

(* The ranges of the components. *)
lemma reach_ranges_Record_fld:
  assumes "((n1, v), (n2, fty)) \<in> set (zip fvs ftys)"
  shows "reach_ranges env enc mem fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)
         \<subseteq> reach_ranges env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
proof -
  let ?f = "\<lambda>((n1, v), (n2, fty)). reach_ranges env enc mem fty v
              (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
  have "?f ((n1, v), (n2, fty)) \<in> set (map ?f (zip fvs ftys))"
    using assms unfolding set_map by (rule imageI)
  hence "?f ((n1, v), (n2, fty)) \<subseteq> \<Union> (set (map ?f (zip fvs ftys)))" by (rule Union_upper)
  thus ?thesis unfolding reach_ranges.simps(1) CoreType.case by simp
qed

lemma reach_ranges_Record_fld_nth:
  assumes "i < length fvs" and "i < length ftys" and "fvs ! i = (n1, v)" and "ftys ! i = (n2, fty)"
  shows "reach_ranges env enc mem fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)
         \<subseteq> reach_ranges env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
proof (rule reach_ranges_Record_fld)
  have "zip fvs ftys ! i = ((n1, v), (n2, fty))" using assms by simp
  thus "((n1, v), (n2, fty)) \<in> set (zip fvs ftys)" using assms(1,2) by (metis nth_mem length_zip min_less_iff_conj)
qed

lemma reach_ranges_Variant_payload:
  assumes "fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)"
  shows "reach_ranges env enc mem (CoreTy_Datatype dt args) (CV_Variant ctor payload) bs
         = reach_ranges env enc mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
             (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
  using assms by simp

lemma reach_ranges_FixedArray_elem:
  assumes "dims_all_fixed dims" and "fmlookup elems idx = Some v"
  shows "reach_ranges env enc mem elemTy v (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs)
         \<subseteq> reach_ranges env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
  using assms by auto

(* The range of the data of a descriptor. *)
lemma reach_ranges_Desc:
  assumes "valid_encoding enc" and "\<not> dims_all_fixed dims"
    and "take (enc_ptr_size enc) bs = encode_ptr enc (MP_Addr blk off)"
  shows "(MP_Addr blk off, gsz env enc elemTy * sizes_count sizes)
         \<in> reach_ranges env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
proof -
  have "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk off)"
    unfolding assms(3) by (rule decode_ptr_encode_ptr[OF assms(1)])
  thus ?thesis using assms(2) by simp
qed

lemma reach_ranges_Desc_elem:
  assumes "valid_encoding enc" and "\<not> dims_all_fixed dims"
    and "take (enc_ptr_size enc) bs = encode_ptr enc (MP_Addr blk off)"
    and "mem_read mem (MP_Addr blk off) (gsz env enc elemTy * sizes_count sizes) = Some data"
    and "fmlookup elems idx = Some v"
  shows "reach_ranges env enc mem elemTy v (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) data)
         \<subseteq> reach_ranges env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
proof -
  have "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk off)"
    unfolding assms(3) by (rule decode_ptr_encode_ptr[OF assms(1)])
  thus ?thesis using assms(2,4,5) by auto
qed

(* The blocks of the ranges of the elements, from the blocks of the ranges
   of each. *)
lemma ranges_blocks_elems:
  assumes "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow> fb idx v = {b. \<exists>off n. (MP_Addr b off, n) \<in> fr idx v}"
  shows "\<Union> {fb idx v | idx v. fmlookup elems idx = Some v}
         = {b. \<exists>off n. (MP_Addr b off, n) \<in> \<Union> {fr idx v | idx v. fmlookup elems idx = Some v}}"
proof -
  have "\<Union> {fb idx v | idx v. fmlookup elems idx = Some v}
        = \<Union> {{b. \<exists>off n. (MP_Addr b off, n) \<in> fr idx v} | idx v. fmlookup elems idx = Some v}"
    by (rule UN_fmlookup_cong[OF refl]) (rule assms)
  also have "\<dots> = {b. \<exists>off n. (MP_Addr b off, n) \<in> \<Union> {fr idx v | idx v. fmlookup elems idx = Some v}}"
    by blast
  finally show ?thesis .
qed

lemma ranges_blocks_insert:
  "{b. \<exists>off n. (MP_Addr b off, n) \<in> insert (MP_Addr blk off0, n0) Rs}
   = insert blk {b. \<exists>off n. (MP_Addr b off, n) \<in> Rs}"
  by auto

(* The blocks of the ranges are the reachable blocks. *)
lemma reach_ranges_blocks:
  "reach_blocks env enc mem ty v bs = {b. \<exists>off n. (MP_Addr b off, n) \<in> reach_ranges env enc mem ty v bs}"
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  show ?case
  proof (cases ty)
    case (CoreTy_Record ftys)
    let ?B = "\<lambda>Rs :: (MPtr \<times> nat) set. {b. \<exists>off n. (MP_Addr b off, n) \<in> Rs}"
    let ?fb = "\<lambda>((n1, v), (n2, fty)). reach_blocks env enc mem fty v
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
    let ?fr = "\<lambda>((n1, v), (n2, fty)). reach_ranges env enc mem fty v
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
    have eq: "\<And>x. x \<in> set (zip fvs ftys) \<Longrightarrow> ?fb x = ?B (?fr x)"
    proof -
      fix x assume x: "x \<in> set (zip fvs ftys)"
      obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (cases x) auto
      have in_fvs: "(n1, v) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
      show "?fb x = ?B (?fr x)" unfolding xe using CV_Record.IH[OF in_fvs snds_pair] by simp
    qed
    have "reach_blocks env enc mem ty (CV_Record fvs) bs = \<Union> (?fb ` set (zip fvs ftys))"
      unfolding CoreTy_Record by simp
    also have "\<dots> = \<Union> ((\<lambda>x. ?B (?fr x)) ` set (zip fvs ftys))"
      by (rule SUP_cong[OF refl]) (rule eq)
    also have "\<dots> = ?B (\<Union> (?fr ` set (zip fvs ftys)))" by blast
    also have "\<Union> (?fr ` set (zip fvs ftys)) = reach_ranges env enc mem ty (CV_Record fvs) bs"
      unfolding CoreTy_Record by simp
    finally show ?thesis .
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
        by (simp add: lk)
    qed
  qed simp_all
next
  case (CV_Array al sizes elems)
  show ?case
  proof (cases ty)
    case (CoreTy_Array elemTy dims)
    let ?esz = "gsz env enc elemTy"
    have IH: "\<And>idx v bs. fmlookup elems idx = Some v \<Longrightarrow>
                reach_blocks env enc mem elemTy v bs
                = {b. \<exists>off n. (MP_Addr b off, n) \<in> reach_ranges env enc mem elemTy v bs}"
      by (rule CV_Array.IH[OF fmran'I])
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case True
      have "\<Union> {reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
                | idx v. fmlookup elems idx = Some v}
            = {b. \<exists>off n. (MP_Addr b off, n)
                   \<in> \<Union> {reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
                         | idx v. fmlookup elems idx = Some v}}"
        by (rule ranges_blocks_elems) (rule IH)
      thus ?thesis unfolding CoreTy_Array using True by simp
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
          note dec = Some[unfolded MP_Addr]
          show ?thesis
          proof (cases "mem_read mem (MP_Addr blk off) (?esz * sizes_count sizes)")
            case None
            then show ?thesis unfolding CoreTy_Array using False dec by auto
          next
            case (Some data)
            have "\<Union> {reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                      | idx v. fmlookup elems idx = Some v}
                  = {b. \<exists>off n. (MP_Addr b off, n)
                         \<in> \<Union> {reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                               | idx v. fmlookup elems idx = Some v}}"
              by (rule ranges_blocks_elems) (rule IH)
            hence "insert blk (\<Union> {reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                                    | idx v. fmlookup elems idx = Some v})
                   = {b. \<exists>off' n. (MP_Addr b off', n)
                         \<in> insert (MP_Addr blk off, ?esz * sizes_count sizes)
                             (\<Union> {reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                                  | idx v. fmlookup elems idx = Some v})}"
              unfolding ranges_blocks_insert by (rule arg_cong)
            thus ?thesis unfolding CoreTy_Array using False dec Some by simp
          qed
        qed
      qed
    qed
  qed simp_all
qed simp_all

(* A range is at an address. *)
lemma reach_ranges_Addr:
  "(p, n) \<in> reach_ranges env enc mem ty v bs \<Longrightarrow> \<exists>b off. p = MP_Addr b off"
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  show ?case
  proof (cases ty)
    case (CoreTy_Record ftys)
    let ?fr = "\<lambda>((n1, v), (n2, fty)). reach_ranges env enc mem fty v
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
    from CV_Record.prems have "(p, n) \<in> \<Union> (?fr ` set (zip fvs ftys))"
      unfolding CoreTy_Record by simp
    then obtain x where x: "x \<in> set (zip fvs ftys)" and pin: "(p, n) \<in> ?fr x" by blast
    obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (cases x) auto
    have in_fvs: "(n1, v) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
    from pin show ?thesis unfolding xe using CV_Record.IH[OF in_fvs snds_pair] by simp
  qed (use CV_Record.prems in simp_all)
next
  case (CV_Variant ctor payload)
  show ?case
  proof (cases ty)
    case (CoreTy_Datatype dt args)
    show ?thesis
    proof (cases "fmlookup (TE_DataCtors env) ctor")
      case None
      with CV_Variant.prems show ?thesis unfolding CoreTy_Datatype by simp
    next
      case (Some x)
      then obtain dt2 tyvars payloadTy where lk: "fmlookup (TE_DataCtors env) ctor = Some (dt2, tyvars, payloadTy)"
        by (cases x) auto
      from CV_Variant.prems show ?thesis unfolding CoreTy_Datatype
        using CV_Variant.IH[of "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"]
        by (simp add: lk)
    qed
  qed (use CV_Variant.prems in simp_all)
next
  case (CV_Array al sizes elems)
  show ?case
  proof (cases ty)
    case (CoreTy_Array elemTy dims)
    let ?esz = "gsz env enc elemTy"
    have IH: "\<And>idx v bs. fmlookup elems idx = Some v \<Longrightarrow> (p, n) \<in> reach_ranges env enc mem elemTy v bs
                \<Longrightarrow> \<exists>b off. p = MP_Addr b off"
      by (rule CV_Array.IH[OF fmran'I])
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case True
      from CV_Array.prems have "\<exists>idx v. fmlookup elems idx = Some v
            \<and> (p, n) \<in> reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
        unfolding CoreTy_Array using True by auto
      then obtain idx v where lk: "fmlookup elems idx = Some v"
        and pin: "(p, n) \<in> reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
        by blast
      show ?thesis by (rule IH[OF lk pin])
    next
      case False
      show ?thesis
      proof (cases "decode_ptr enc (take (enc_ptr_size enc) bs)")
        case None
        with CV_Array.prems show ?thesis unfolding CoreTy_Array using False by simp
      next
        case (Some p0)
        show ?thesis
        proof (cases p0)
          case MP_Null
          with CV_Array.prems show ?thesis unfolding CoreTy_Array using False Some by simp
        next
          case (MP_Addr blk off)
          note dec = Some[unfolded MP_Addr]
          from CV_Array.prems have "p = MP_Addr blk off
              \<or> (\<exists>data idx v. fmlookup elems idx = Some v
                   \<and> (p, n) \<in> reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
            unfolding CoreTy_Array using False dec by (auto split: option.splits)
          thus ?thesis
          proof
            assume "p = MP_Addr blk off"
            thus ?thesis by blast
          next
            assume "\<exists>data idx v. fmlookup elems idx = Some v
                   \<and> (p, n) \<in> reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
            then obtain data idx v where lk: "fmlookup elems idx = Some v"
              and pin: "(p, n) \<in> reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
              by blast
            show ?thesis by (rule IH[OF lk pin])
          qed
        qed
      qed
    qed
  qed (use CV_Array.prems in simp_all)
qed simp_all


section \<open>Agreement on ranges\<close>

(* Two memories agree on a set of byte ranges: a block of a range that is
   live in the first is live in the second, with the same length and the
   same bytes inside the range. *)
definition ranges_agree :: "MMem \<Rightarrow> MMem \<Rightarrow> (MPtr \<times> nat) set \<Rightarrow> bool" where
  "ranges_agree mem mem' Rs \<longleftrightarrow>
     (\<forall>(p, n) \<in> Rs. \<forall>b off d. p = MP_Addr b off \<longrightarrow> fmlookup (MM_Blocks mem) b = Some d \<longrightarrow>
        (\<exists>d'. fmlookup (MM_Blocks mem') b = Some d' \<and> length d' = length d
              \<and> (\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k)))"

lemma ranges_agree_refl [simp]: "ranges_agree mem mem Rs"
  unfolding ranges_agree_def by auto

lemma ranges_agree_subset: "ranges_agree mem mem' Rs \<Longrightarrow> Rs' \<subseteq> Rs \<Longrightarrow> ranges_agree mem mem' Rs'"
  unfolding ranges_agree_def by blast

lemma ranges_agreeI:
  assumes "\<And>b off n d. (MP_Addr b off, n) \<in> Rs \<Longrightarrow> fmlookup (MM_Blocks mem) b = Some d \<Longrightarrow>
             \<exists>d'. fmlookup (MM_Blocks mem') b = Some d' \<and> length d' = length d
                  \<and> (\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k)"
  shows "ranges_agree mem mem' Rs"
  unfolding ranges_agree_def using assms by auto

lemma ranges_agreeD:
  assumes "ranges_agree mem mem' Rs" and "(MP_Addr b off, n) \<in> Rs"
    and "fmlookup (MM_Blocks mem) b = Some d"
  obtains d' where "fmlookup (MM_Blocks mem') b = Some d'" and "length d' = length d"
    and "\<And>k. off \<le> k \<Longrightarrow> k < off + n \<Longrightarrow> k < length d \<Longrightarrow> d' ! k = d ! k"
proof -
  from assms(1,2) have "\<forall>b' off' d. MP_Addr b off = MP_Addr b' off' \<longrightarrow> fmlookup (MM_Blocks mem) b' = Some d \<longrightarrow>
        (\<exists>d'. fmlookup (MM_Blocks mem') b' = Some d' \<and> length d' = length d
              \<and> (\<forall>k. off' \<le> k \<longrightarrow> k < off' + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k))"
    unfolding ranges_agree_def by fast
  from this[rule_format, OF refl assms(3)] that show thesis by blast
qed

(* What is read in a part of a range is read in the other memory. *)
lemma ranges_agree_read_sub:
  assumes "ranges_agree mem mem' Rs" and "(MP_Addr b off, n) \<in> Rs"
    and "off \<le> off'" and "off' + n' \<le> off + n"
    and "mem_read mem (MP_Addr b off') n' = Some data"
  shows "mem_read mem' (MP_Addr b off') n' = Some data"
proof -
  from assms(5) obtain d where lk: "fmlookup (MM_Blocks mem) b = Some d"
    and le: "off' + n' \<le> length d" and data: "data = take n' (drop off' d)"
    by (auto simp: mem_read_def split: option.splits if_splits)
  from ranges_agreeD[OF assms(1,2) lk] obtain d' where lk': "fmlookup (MM_Blocks mem') b = Some d'"
    and len': "length d' = length d"
    and same: "\<And>k. off \<le> k \<Longrightarrow> k < off + n \<Longrightarrow> k < length d \<Longrightarrow> d' ! k = d ! k"
    by blast
  have "take n' (drop off' d') = take n' (drop off' d)"
  proof (rule nth_equalityI)
    show "length (take n' (drop off' d')) = length (take n' (drop off' d))" using len' by simp
  next
    fix i assume "i < length (take n' (drop off' d'))"
    hence i: "i < n'" "off' + i < length d" using len' by auto
    have "d' ! (off' + i) = d ! (off' + i)"
      by (rule same) (use i assms(3,4) in simp_all)
    thus "take n' (drop off' d') ! i = take n' (drop off' d) ! i" using i le len' by simp
  qed
  thus ?thesis using lk' len' le data by (simp add: mem_read_def)
qed

(* The same for a whole range. *)
lemma ranges_agree_read:
  assumes "ranges_agree mem mem' Rs" and "(MP_Addr b off, n) \<in> Rs"
    and "mem_read mem (MP_Addr b off) n = Some data"
  shows "mem_read mem' (MP_Addr b off) n = Some data"
  by (rule ranges_agree_read_sub[OF assms(1,2) _ _ assms(3)]) simp_all

(* Blocks that are the same are the same in every range. *)
lemma blocks_agree_ranges:
  assumes "blocks_agree mem mem' S" and "\<And>p n b off. (p, n) \<in> Rs \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<in> S"
  shows "ranges_agree mem mem' Rs"
proof (rule ranges_agreeI)
  fix b off n d assume rin: "(MP_Addr b off, n) \<in> Rs" and lk: "fmlookup (MM_Blocks mem) b = Some d"
  have "b \<in> S" by (rule assms(2)[OF rin refl])
  with assms(1) have "fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks mem) b"
    by (simp add: blocks_agree_def)
  with lk show "\<exists>d'. fmlookup (MM_Blocks mem') b = Some d' \<and> length d' = length d
                  \<and> (\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k)"
    by simp
qed


section \<open>The frame lemma\<close>

(* The representation and the ranges together: the element case of each
   needs the other (the ranges of a descriptor in mem' read the data through
   mem_read mem', which is mem_read mem because the representation says the
   data are readable and the memories agree on their range). *)
lemma rep_val_ranges_frame_both:
  assumes "valid_encoding enc"
  shows "rep_val env enc hmap mem ty v bs \<Longrightarrow> ranges_agree mem mem' (reach_ranges env enc mem ty v bs)
         \<Longrightarrow> rep_val env enc hmap mem' ty v bs
             \<and> reach_ranges env enc mem' ty v bs = reach_ranges env enc mem ty v bs"
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  from rep_val_Record_E[OF CV_Record.prems(1)] obtain ftys where
    ty: "ty = CoreTy_Record ftys" and dist: "distinct (map fst ftys)"
    and len: "length bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) fvs ftys"
    by blast
  have lens: "length fvs = length ftys" using flds by (rule list_all2_lengthD)
  have each: "\<And>i n1 v n2 fty. i < length fvs \<Longrightarrow> fvs ! i = (n1, v) \<Longrightarrow> ftys ! i = (n2, fty) \<Longrightarrow>
       n1 = n2
       \<and> rep_val env enc hmap mem' fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)
       \<and> reach_ranges env enc mem' fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)
         = reach_ranges env enc mem fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
  proof -
    fix i n1 v n2 fty assume i: "i < length fvs" and fvi: "fvs ! i = (n1, v)" and ftyi: "ftys ! i = (n2, fty)"
    from list_all2_nthD[OF flds i] fvi ftyi have eq: "n1 = n2"
      and r: "rep_val env enc hmap mem fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
      by auto
    have in_fvs: "(n1, v) \<in> set fvs" using i fvi by (metis nth_mem)
    have sub: "reach_ranges env enc mem fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)
               \<subseteq> reach_ranges env enc mem ty (CV_Record fvs) bs"
      unfolding ty by (rule reach_ranges_Record_fld_nth[OF i _ fvi ftyi]) (use i lens in simp)
    from CV_Record.IH[OF in_fvs snds_pair r ranges_agree_subset[OF CV_Record.prems(2) sub]] eq
    show "n1 = n2
       \<and> rep_val env enc hmap mem' fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)
       \<and> reach_ranges env enc mem' fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)
         = reach_ranges env enc mem fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
      by simp
  qed
  have R: "rep_val env enc hmap mem' ty (CV_Record fvs) bs"
  proof -
    let ?P = "\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
             rep_val env enc hmap mem' fty v
               (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
    have "list_all2 ?P fvs ftys"
    proof (rule list_all2_all_nthI[OF lens])
      fix i assume i: "i < length fvs"
      obtain n1 v where fvi: "fvs ! i = (n1, v)" by (cases "fvs ! i")
      obtain n2 fty where ftyi: "ftys ! i = (n2, fty)" by (cases "ftys ! i")
      from each[OF i fvi ftyi] show "?P (fvs ! i) (ftys ! i)" unfolding fvi ftyi by simp
    qed
    with dist len ty show ?thesis by simp
  qed
  have E: "reach_ranges env enc mem' ty (CV_Record fvs) bs = reach_ranges env enc mem ty (CV_Record fvs) bs"
  proof -
    let ?f = "\<lambda>m. \<lambda>((n1, v), (n2, fty)). reach_ranges env enc m fty v
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
    have "\<And>x. x \<in> set (zip fvs ftys) \<Longrightarrow> ?f mem' x = ?f mem x"
    proof -
      fix x assume x: "x \<in> set (zip fvs ftys)"
      obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (cases x) auto
      from x obtain i where i: "i < length (zip fvs ftys)" and xi: "zip fvs ftys ! i = x"
        by (auto simp: in_set_conv_nth)
      have i': "i < length fvs" and fvi: "fvs ! i = (n1, v)" and ftyi: "ftys ! i = (n2, fty)"
        using i xi xe by auto
      from each[OF i' fvi ftyi] show "?f mem' x = ?f mem x" unfolding xe by simp
    qed
    hence eq: "map (?f mem') (zip fvs ftys) = map (?f mem) (zip fvs ftys)" by (rule map_cong[OF refl])
    show ?thesis unfolding ty reach_ranges.simps(1) CoreType.case eq ..
  qed
  from R E show ?case ..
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
  have agree: "ranges_agree mem mem' (reach_ranges env enc mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs))"
    using CV_Variant.prems(2) unfolding ty reach_ranges_Variant_payload[OF lk] .
  from CV_Variant.IH[OF r agree] rest lk show ?case unfolding ty by simp
next
  case (CV_Array al sizes elems)
  from rep_val_Array_E[OF CV_Array.prems(1)] obtain elemTy dims where
    ty: "ty = CoreTy_Array elemTy dims" by blast
  let ?esz = "gsz env enc elemTy"
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    note E = rep_val_FixedArray_E[OF CV_Array.prems(1)[unfolded ty] True]
    have each: "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow>
            rep_val env enc hmap mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
            \<and> reach_ranges env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
              = reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
    proof -
      fix idx v assume lk: "fmlookup elems idx = Some v"
      have sub: "reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
                 \<subseteq> reach_ranges env enc mem ty (CV_Array al sizes elems) bs"
        unfolding ty by (rule reach_ranges_FixedArray_elem[OF True lk])
      show "rep_val env enc hmap mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
            \<and> reach_ranges env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
              = reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
        by (rule CV_Array.IH[OF fmran'I[OF lk] E(4)[OF lk] ranges_agree_subset[OF CV_Array.prems(2) sub]])
    qed
    have R: "rep_val env enc hmap mem' ty (CV_Array al sizes elems) bs"
      using each[THEN conjunct1] CV_Array.prems(1) True unfolding ty by simp
    have Eq: "reach_ranges env enc mem' ty (CV_Array al sizes elems) bs
              = reach_ranges env enc mem ty (CV_Array al sizes elems) bs"
    proof -
      have "\<Union> {reach_ranges env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
                | idx v. fmlookup elems idx = Some v}
            = \<Union> {reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
                  | idx v. fmlookup elems idx = Some v}"
        by (rule UN_fmlookup_cong[OF refl]) (rule each[THEN conjunct2])
      thus ?thesis unfolding ty using True by simp
    qed
    from R Eq show ?thesis ..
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
      \<comment> \<open>A null pointer: no elements, no ranges, no memory dependence.\<close>
      have "sizes_count sizes = 0"
      proof (rule ccontr)
        assume "sizes_count sizes \<noteq> 0"
        from nonempty[OF this] obtain data where "mem_read mem p (?esz * sizes_count sizes) = Some data"
          by (auto simp: data_region_ok_def)
        thus False using MP_Null by (simp add: mem_read_def)
      qed
      with D MP_Null have R: "rep_val env enc hmap mem' ty (CV_Array al sizes elems) bs"
        unfolding ty using False by simp
      have Eq: "reach_ranges env enc mem' ty (CV_Array al sizes elems) bs
                = reach_ranges env enc mem ty (CV_Array al sizes elems) bs"
        unfolding ty using False dec MP_Null by simp
      from R Eq show ?thesis ..
    next
      case (MP_Addr blk off)
      let ?n = "?esz * sizes_count sizes"
      note dec' = dec[unfolded MP_Addr]
      have rng_in: "(MP_Addr blk off, ?n) \<in> reach_ranges env enc mem ty (CV_Array al sizes elems) bs"
        unfolding ty by (rule reach_ranges_Desc[OF assms False D(8)[unfolded MP_Addr]])
      show ?thesis
      proof (cases "sizes_count sizes = 0")
        case True
        \<comment> \<open>An empty descriptor has a null pointer.\<close>
        from empty[OF True] MP_Addr show ?thesis by simp
      next
        case cnt: False
        from nonempty[OF cnt] obtain data where
          reg: "data_region_ok mem (allocatable_dims dims) p ?n data"
          and elems_r: "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow>
                          rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
          by blast
        have rd: "mem_read mem (MP_Addr blk off) ?n = Some data"
          using reg unfolding data_region_ok_def MP_Addr by simp
        have rd': "mem_read mem' (MP_Addr blk off) ?n = Some data"
          by (rule ranges_agree_read[OF CV_Array.prems(2) rng_in rd])
        \<comment> \<open>An owned block is the data, and the memories agree on the range of the data.\<close>
        have own: "off = 0 \<and> fmlookup (MM_Blocks mem') blk = Some data" if al: "allocatable_dims dims"
        proof -
          from reg al have off: "off = 0" and lk: "fmlookup (MM_Blocks mem) blk = Some data"
            unfolding data_region_ok_def MP_Addr by auto
          have len: "length data = ?n" using rd by (rule mem_read_length)
          have rng0: "(MP_Addr blk 0, ?n) \<in> reach_ranges env enc mem ty (CV_Array al sizes elems) bs"
            using rng_in off by simp
          from ranges_agreeD[OF CV_Array.prems(2) rng0 lk] obtain d' where
            lk': "fmlookup (MM_Blocks mem') blk = Some d'" and len': "length d' = length data"
            and same: "\<And>k. 0 \<le> k \<Longrightarrow> k < 0 + ?n \<Longrightarrow> k < length data \<Longrightarrow> d' ! k = data ! k"
            by blast
          have "d' = data"
          proof (rule nth_equalityI[OF len'])
            fix k assume "k < length d'"
            thus "d' ! k = data ! k" using same[of k] len len' by simp
          qed
          with lk' off show ?thesis by simp
        qed
        have reg': "data_region_ok mem' (allocatable_dims dims) p ?n data"
          unfolding data_region_ok_def MP_Addr using rd' own by simp
        have each: "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow>
                rep_val env enc hmap mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                \<and> reach_ranges env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                  = reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
        proof -
          fix idx v assume lk: "fmlookup elems idx = Some v"
          have sub: "reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                     \<subseteq> reach_ranges env enc mem ty (CV_Array al sizes elems) bs"
            unfolding ty by (rule reach_ranges_Desc_elem[OF assms False D(8)[unfolded MP_Addr] rd lk])
          show "rep_val env enc hmap mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                \<and> reach_ranges env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                  = reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
            by (rule CV_Array.IH[OF fmran'I[OF lk] elems_r[OF lk] ranges_agree_subset[OF CV_Array.prems(2) sub]])
        qed
        have R: "rep_val env enc hmap mem' ty (CV_Array al sizes elems) bs"
          using each[THEN conjunct1] D cnt reg' unfolding ty using False by auto
        have Eq: "reach_ranges env enc mem' ty (CV_Array al sizes elems) bs
                  = reach_ranges env enc mem ty (CV_Array al sizes elems) bs"
        proof -
          have "\<Union> {reach_ranges env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                    | idx v. fmlookup elems idx = Some v}
                = \<Union> {reach_ranges env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                      | idx v. fmlookup elems idx = Some v}"
            by (rule UN_fmlookup_cong[OF refl]) (rule each[THEN conjunct2])
          thus ?thesis unfolding ty using False dec' rd rd' by simp
        qed
        from R Eq show ?thesis ..
      qed
    qed
  qed
qed simp_all

theorem rep_val_ranges_frame:
  assumes "valid_encoding enc"
    and "rep_val env enc hmap mem ty v bs"
    and "ranges_agree mem mem' (reach_ranges env enc mem ty v bs)"
  shows "rep_val env enc hmap mem' ty v bs"
    and "reach_ranges env enc mem' ty v bs = reach_ranges env enc mem ty v bs"
    and "reach_blocks env enc mem' ty v bs = reach_blocks env enc mem ty v bs"
proof -
  note both = rep_val_ranges_frame_both[OF assms]
  show "rep_val env enc hmap mem' ty v bs" by (rule both[THEN conjunct1])
  show eq: "reach_ranges env enc mem' ty v bs = reach_ranges env enc mem ty v bs"
    by (rule both[THEN conjunct2])
  show "reach_blocks env enc mem' ty v bs = reach_blocks env enc mem ty v bs"
    unfolding reach_ranges_blocks eq ..
qed

(* A byte outside the replaced range is unchanged. *)
lemma splice_nth_outside:
  assumes "off + length new \<le> length xs" and "k < off \<or> off + length new \<le> k"
  shows "splice off new xs ! k = xs ! k"
  using assms by (auto simp: splice_def nth_append)

(* A write is seen only by the ranges it overlaps. *)
lemma mem_write_ranges_agree:
  assumes "mem_write mem (MP_Addr b off) new = Some mem'"
    and "\<And>p n. (p, n) \<in> Rs \<Longrightarrow> ptr_regions_disjoint (p, n) (MP_Addr b off, length new)"
  shows "ranges_agree mem mem' Rs"
proof (rule ranges_agreeI)
  fix b' off' n d assume rin: "(MP_Addr b' off', n) \<in> Rs" and lk: "fmlookup (MM_Blocks mem) b' = Some d"
  have dj: "b' \<noteq> b \<or> off' + n \<le> off \<or> off + length new \<le> off'"
    using assms(2)[OF rin] by (simp add: ptr_regions_disjoint_def)
  note L = mem_write_lookup[OF assms(1), of b']
  show "\<exists>d'. fmlookup (MM_Blocks mem') b' = Some d' \<and> length d' = length d
             \<and> (\<forall>k. off' \<le> k \<longrightarrow> k < off' + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k)"
  proof (cases "b' = b")
    case False
    with L lk show ?thesis by simp
  next
    case True
    from assms(1) lk True have le: "off + length new \<le> length d"
      by (auto simp: mem_write_def split: if_splits)
    have lk': "fmlookup (MM_Blocks mem') b' = Some (splice off new d)" using L lk True by simp
    have same: "\<forall>k. off' \<le> k \<longrightarrow> k < off' + n \<longrightarrow> k < length d \<longrightarrow> splice off new d ! k = d ! k"
    proof (intro allI impI)
      fix k assume "off' \<le> k" "k < off' + n" "k < length d"
      with dj True have "k < off \<or> off + length new \<le> k" by auto
      thus "splice off new d ! k = d ! k" by (rule splice_nth_outside[OF le])
    qed
    from lk' length_splice[OF le] same show ?thesis by simp
  qed
qed

(* The form in which the statement cases use it (the isolated lemma for the
   view shape of DESIGN.md 12.6): a write that is disjoint from the bytes of
   a value at q and from the ranges it reads leaves the bytes where they
   are and the representation valid, also when the value is a descriptor
   whose data are in the block that is written. *)
theorem rep_val_ranges_write:
  assumes "valid_encoding enc"
    and "mem_read mem q (gsz env enc ty) = Some bs"
    and "rep_val env enc hmap mem ty v bs"
    and "mem_write mem (MP_Addr b off) new = Some mem'"
    and "ptr_regions_disjoint (q, gsz env enc ty) (MP_Addr b off, length new)"
    and "\<And>p n. (p, n) \<in> reach_ranges env enc mem ty v bs \<Longrightarrow> ptr_regions_disjoint (p, n) (MP_Addr b off, length new)"
  shows "mem_read mem' q (gsz env enc ty) = Some bs"
    and "rep_val env enc hmap mem' ty v bs"
    and "reach_ranges env enc mem' ty v bs = reach_ranges env enc mem ty v bs"
    and "reach_blocks env enc mem' ty v bs = reach_blocks env enc mem ty v bs"
proof -
  have ag: "ranges_agree mem mem' (reach_ranges env enc mem ty v bs)"
    by (rule mem_write_ranges_agree[OF assms(4)]) (rule assms(6))
  note F = rep_val_ranges_frame[OF assms(1,3) ag]
  show "rep_val env enc hmap mem' ty v bs" by (rule F(1))
  show "reach_ranges env enc mem' ty v bs = reach_ranges env enc mem ty v bs" by (rule F(2))
  show "reach_blocks env enc mem' ty v bs = reach_blocks env enc mem ty v bs" by (rule F(3))
  show "mem_read mem' q (gsz env enc ty) = Some bs"
  proof -
    from assms(2) obtain qb qoff where q: "q = MP_Addr qb qoff"
      by (cases q) (auto simp: mem_read_def)
    have "ranges_agree mem mem' {(q, gsz env enc ty)}"
      by (rule mem_write_ranges_agree[OF assms(4)]) (use assms(5) in simp)
    from ranges_agree_read[OF this[unfolded q] _ assms(2)[unfolded q]] show ?thesis
      unfolding q by simp
  qed
qed

end
