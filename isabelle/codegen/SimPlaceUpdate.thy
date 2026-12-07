theory SimPlaceUpdate
  imports SimStmtPlace RepValOwn
begin

(* ========================================================================== *)
(* The update of a value at a place, through any path                         *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

(* path_update_sound (RepValPath.thy) is stated over path_loc, which has no
   location for an array cast that changes the category of the array, and
   its memory clause is one write at the location. Here the same fact is
   proved along place_of, for every path that a Core run can produce, and
   against a description of the change of the memory that does not say how
   it was made: one byte range (the leaf) may have changed, everything else
   is as it was.

   The proof goes up the path one node at a time. A node is a value at a
   place that owns what it reaches (own_at). A descriptor that is a view
   (the type T[]: made by a cast, at a place that may be a temporary) is not
   a node: the fixed array of its data is, so that a cast to T[] and back,
   or a cast to T[] and an index, is the fixed array underneath. *)

context codegen_sim
begin

section \<open>A value at a place that owns what it reaches\<close>

definition own_at :: "MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> bool" where
  "own_at mem ty q v bs \<longleftrightarrow>
     mem_read mem q (gsz genv enc ty) = Some bs \<and> rep_val genv enc hmap mem ty v bs
     \<and> val_owned genv enc mem ty v bs
     \<and> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty v bs)"

lemma own_atI:
  assumes "mem_read mem q (gsz genv enc ty) = Some bs" and "rep_val genv enc hmap mem ty v bs"
    and "val_owned genv enc mem ty v bs"
    and "\<And>b off. q = MP_Addr b off \<Longrightarrow> b \<notin> reach_blocks genv enc mem ty v bs"
  shows "own_at mem ty q v bs"
  unfolding own_at_def using assms by blast

lemma own_atD:
  assumes "own_at mem ty q v bs"
  shows "mem_read mem q (gsz genv enc ty) = Some bs" and "rep_val genv enc hmap mem ty v bs"
    and "val_owned genv enc mem ty v bs"
    and "\<And>b off. q = MP_Addr b off \<Longrightarrow> b \<notin> reach_blocks genv enc mem ty v bs"
  using assms unfolding own_at_def by blast+

(* The flag of an array value is not read. *)
lemma own_at_flag:
  "own_at mem ty q (CV_Array al sizes elems) bs = own_at mem ty q (CV_Array al' sizes elems) bs"
  unfolding own_at_def by simp

(* What the update of a node says: the changed range (bH, offH, nH) is inside
   the node (in its bytes or in a block it reaches) or empty; and after the
   change the bytes at the place represent the new value, which owns what it
   reaches and reaches no more than the old value did. *)
definition upd_at :: "MMem \<Rightarrow> MMem \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> MByte list
                      \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "upd_at mem mem' bH offH nH ty q v bs w \<longleftrightarrow>
     (nH = 0 \<or> bH \<in> reach_blocks genv enc mem ty v bs
        \<or> (\<exists>off. q = MP_Addr bH off \<and> off \<le> offH \<and> offH + nH \<le> off + gsz genv enc ty))
     \<and> (\<exists>bs''. mem_read mem' q (gsz genv enc ty) = Some bs'' \<and> rep_val genv enc hmap mem' ty w bs''
            \<and> reach_blocks genv enc mem' ty w bs'' \<subseteq> reach_blocks genv enc mem ty v bs
            \<and> val_owned genv enc mem' ty w bs'')"

lemma upd_at_flag:
  "upd_at mem mem' bH offH nH ty q (CV_Array al sizes elems) bs (CV_Array al1 sizes1 elems1)
   = upd_at mem mem' bH offH nH ty q (CV_Array al' sizes elems) bs (CV_Array al1' sizes1 elems1)"
  unfolding upd_at_def by simp

(* The general form. The memory may also have changed in the blocks of Z,
   which the node reaches. The new value may reach blocks that the old one
   did not: X' is what the new leaf reaches, L is what the old leaf
   reached, both given from outside. If X' is apart from what the node
   reaches otherwise, the new value owns what it reaches, which is what
   the old value reached without L, and X'. The bytes represent the new
   value in any case.

   upd_at is the instance with nothing changed outside the range and a new
   leaf that reaches no block (Z, L and X' empty). A value that owns blocks
   is stored with L the reach of the old leaf (place_update_own). And a
   change below an inner node A that leaves A a node (the exchange of two
   of its parts) is carried up to the root with the range the bytes of A
   and Z, L and X' the reach of A. *)
definition upd_gen :: "MMem \<Rightarrow> MMem \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat set
                       \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "upd_gen mem mem' bH offH nH Z L X' ty q v bs w \<longleftrightarrow>
     Z \<union> L \<subseteq> reach_blocks genv enc mem ty v bs
     \<and> (nH = 0 \<or> bH \<in> reach_blocks genv enc mem ty v bs
        \<or> (\<exists>off. q = MP_Addr bH off \<and> off \<le> offH \<and> offH + nH \<le> off + gsz genv enc ty))
     \<and> (\<exists>bs''. mem_read mem' q (gsz genv enc ty) = Some bs'' \<and> rep_val genv enc hmap mem' ty w bs''
            \<and> (X' \<inter> (reach_blocks genv enc mem ty v bs - L) = {} \<longrightarrow>
                  reach_blocks genv enc mem' ty w bs'' \<subseteq> (reach_blocks genv enc mem ty v bs - L) \<union> X'
                  \<and> val_owned genv enc mem' ty w bs''))"

lemma upd_at_gen:
  "upd_at mem mem' bH offH nH ty q v bs w = upd_gen mem mem' bH offH nH {} {} {} ty q v bs w"
  unfolding upd_at_def upd_gen_def by simp

lemma upd_gen_flag:
  "upd_gen mem mem' bH offH nH Z L X' ty q (CV_Array al sizes elems) bs (CV_Array al1 sizes1 elems1)
   = upd_gen mem mem' bH offH nH Z L X' ty q (CV_Array al' sizes elems) bs (CV_Array al1' sizes1 elems1)"
  unfolding upd_gen_def by simp

(* What it gives when X' is apart. *)
lemma upd_genD:
  assumes "upd_gen mem mem' bH offH nH Z L X' ty q v bs w"
  shows "Z \<union> L \<subseteq> reach_blocks genv enc mem ty v bs"
    and "nH = 0 \<or> bH \<in> reach_blocks genv enc mem ty v bs
         \<or> (\<exists>off. q = MP_Addr bH off \<and> off \<le> offH \<and> offH + nH \<le> off + gsz genv enc ty)"
    and "\<exists>bs''. mem_read mem' q (gsz genv enc ty) = Some bs'' \<and> rep_val genv enc hmap mem' ty w bs''
            \<and> (X' \<inter> (reach_blocks genv enc mem ty v bs - L) = {} \<longrightarrow>
                  reach_blocks genv enc mem' ty w bs'' \<subseteq> (reach_blocks genv enc mem ty v bs - L) \<union> X'
                  \<and> val_owned genv enc mem' ty w bs'')"
  using assms unfolding upd_gen_def by blast+


section \<open>List and memory helpers\<close>

lemma splice_eqI:
  assumes len: "length ys = length xs" and le: "off + length new \<le> length xs"
    and pre: "take off ys = take off xs" and mid: "slice off (length new) ys = new"
    and post: "drop (off + length new) ys = drop (off + length new) xs"
  shows "ys = splice off new xs"
proof -
  have a: "drop off ys = new @ drop (off + length new) xs"
  proof -
    have "drop off ys = take (length new) (drop off ys) @ drop (length new) (drop off ys)"
      by (rule append_take_drop_id[symmetric])
    also have "take (length new) (drop off ys) = new" using mid by (simp add: slice_def)
    also have "drop (length new) (drop off ys) = drop (off + length new) xs" using post by (simp add: add.commute)
    finally show ?thesis .
  qed
  have "take off ys @ drop off ys = take off xs @ new @ drop (off + length new) xs" by (simp only: a pre)
  then show ?thesis by (simp add: splice_def)
qed

lemma mem_read_len: "mem_read mem p n = Some bs \<Longrightarrow> length bs = n"
  by (auto simp: mem_read_def split: MPtr.splits option.splits if_splits)


section \<open>A descriptor and the fixed array of its data\<close>

(* What a descriptor reaches and owns, in terms of the fixed array of its
   data: it reaches the block of the data and what the array reaches; it
   owns what it reaches when the array does and does not reach the block of
   the data. *)
lemma reach_desc_fixed:
  assumes "\<not> dims_all_fixed dims" and "dims_all_fixed dimsF"
    and "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)"
    and "mem_read mem (MP_Addr blk od) (gsz genv enc elemTy * sizes_count sizes) = Some data"
  shows "reach_blocks genv enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
         = insert blk (reach_blocks genv enc mem (CoreTy_Array elemTy dimsF) (CV_Array al' sizes elems) data)"
  using assms by simp

lemma owned_desc_fixed:
  assumes "\<not> dims_all_fixed dims" and "dims_all_fixed dimsF"
    and "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)"
    and "mem_read mem (MP_Addr blk od) (gsz genv enc elemTy * sizes_count sizes) = Some data"
    and "sizes_count sizes \<noteq> 0"
  shows "val_owned genv enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
         \<longleftrightarrow> blk \<notin> reach_blocks genv enc mem (CoreTy_Array elemTy dimsF) (CV_Array al' sizes elems) data
             \<and> val_owned genv enc mem (CoreTy_Array elemTy dimsF) (CV_Array al' sizes elems) data"
  using assms by auto

(* The parts of a descriptor of an array that has elements. *)
lemma desc_parts:
  assumes rep: "rep_val genv enc hmap mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and nf: "\<not> dims_all_fixed dims" and nz: "sizes_count sizes \<noteq> 0"
  shows "\<exists>blk od data. desc_ptr enc bs = Some (MP_Addr blk od)
           \<and> take (enc_ptr_size enc) bs = encode_ptr enc (MP_Addr blk od)
           \<and> decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)
           \<and> data_region_ok mem (allocatable_dims dims) (MP_Addr blk od) (gsz genv enc elemTy * sizes_count sizes) data
           \<and> mem_read mem (MP_Addr blk od) (gsz genv enc elemTy * sizes_count sizes) = Some data
           \<and> desc_sizes enc (length dims) bs = Some sizes"
proof -
  let ?esz = "gsz genv enc elemTy"
  from rep_val_Desc_E[OF rep nf] obtain p where
    D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
       "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
       "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
       "take (enc_ptr_size enc) bs = encode_ptr enc p"
    and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
    and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                       (?esz * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
    by blast
  from nonempty[OF nz] obtain data where
    reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data" by blast
  have rd: "mem_read mem p (?esz * sizes_count sizes) = Some data" using reg by (simp add: data_region_ok_def)
  from mem_read_Some_block[OF rd] obtain blk od where p: "p = MP_Addr blk od" by blast
  have dp: "desc_ptr enc bs = Some (MP_Addr blk od)" using desc_ptr_of_take[OF venc D(8)] p by simp
  have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)"
    unfolding D(8) p by (rule decode_ptr_encode_ptr[OF venc])
  have szs: "desc_sizes enc (length dims) bs = Some sizes"
    using desc_sizes_of_dims_ok[OF venc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
  show ?thesis using dp D(8)[unfolded p] dec reg[unfolded p] rd[unfolded p] szs by blast
qed

(* The fixed array of the data of a descriptor that owns what it reaches is
   a node: at the data pointer, which is in a block that the descriptor
   reaches and the array does not. *)
lemma own_at_desc_data:
  assumes rd: "mem_read mem q1 (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs"
    and rep: "rep_val genv enc hmap mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and vo: "val_owned genv enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and nf: "\<not> dims_all_fixed dims" and nz: "sizes_count sizes \<noteq> 0"
    and fxF: "dims_all_fixed dimsF" and mF: "sizes_match_dims sizes dimsF"
  shows "\<exists>blk od data. desc_ptr enc bs = Some (MP_Addr blk od)
           \<and> own_at mem (CoreTy_Array elemTy dimsF) (MP_Addr blk od) (CV_Array al' sizes elems) data
           \<and> reach_blocks genv enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
               = insert blk (reach_blocks genv enc mem (CoreTy_Array elemTy dimsF) (CV_Array al' sizes elems) data)"
proof -
  let ?esz = "gsz genv enc elemTy"
  from desc_parts[OF rep nf nz] obtain blk od data where
    dp: "desc_ptr enc bs = Some (MP_Addr blk od)"
    and dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)"
    and rdd: "mem_read mem (MP_Addr blk od) (?esz * sizes_count sizes) = Some data"
    by blast
  have sz: "sizes = dims_sizes dimsF" by (rule sizes_match_dims_fixed[OF mF fxF])
  have gs: "gsz genv enc (CoreTy_Array elemTy dimsF) = ?esz * sizes_count sizes" using fxF sz by simp
  note re = reach_desc_fixed[OF nf fxF dec rdd, of al elems al']
  note oe = owned_desc_fixed[OF nf fxF dec rdd nz, of al elems al']
  from rep_val_Desc_E[OF rep nf] obtain p where
    D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
       "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
       "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
       "take (enc_ptr_size enc) bs = encode_ptr enc p"
    and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
    and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                       (?esz * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
    by blast
  note fd = D(2) and tk = D(8)
  have p: "p = MP_Addr blk od" using desc_ptr_of_take[OF venc tk] dp by simp
  from nonempty[OF nz] obtain data0 where
    reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data0"
    and els0: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                 rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data0)" by blast
  have d0: "data0 = data" using reg rdd unfolding p by (simp add: data_region_ok_def)
  have repF: "rep_val genv enc hmap mem (CoreTy_Array elemTy dimsF) (CV_Array al' sizes elems) data"
    by (rule rep_val_FixedArray_I[OF fxF mF fd]) (use mem_read_len[OF rdd] els0 d0 in auto)
  note voF = vo[unfolded oe]
  have "own_at mem (CoreTy_Array elemTy dimsF) (MP_Addr blk od) (CV_Array al' sizes elems) data"
  proof (rule own_atI)
    show "mem_read mem (MP_Addr blk od) (gsz genv enc (CoreTy_Array elemTy dimsF)) = Some data"
      unfolding gs by (rule rdd)
    show "rep_val genv enc hmap mem (CoreTy_Array elemTy dimsF) (CV_Array al' sizes elems) data" by (rule repF)
    show "val_owned genv enc mem (CoreTy_Array elemTy dimsF) (CV_Array al' sizes elems) data"
      by (rule conjunct2[OF voF])
  next
    fix b off assume "MP_Addr blk od = MP_Addr b off"
    then have e: "b = blk" by simp
    show "b \<notin> reach_blocks genv enc mem (CoreTy_Array elemTy dimsF) (CV_Array al' sizes elems) data"
      unfolding e by (rule conjunct1[OF voF])
  qed
  with dp re show ?thesis by blast
qed


section \<open>Dimensions\<close>

lemma pu_alloc_not_fixed: "allocatable_dims dims \<Longrightarrow> \<not> dims_all_fixed dims"
  using dims_all_fixed_not_allocatable by blast

lemma pu_no_unknown_fixed:
  "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims \<Longrightarrow> \<not> allocatable_dims dims \<Longrightarrow> dims_all_fixed dims"
proof (induction dims)
  case Nil
  show ?case by (simp add: dims_all_fixed_def)
next
  case (Cons a dims)
  then show ?case by (cases a) (auto simp: dims_all_fixed_def allocatable_dims_def)
qed

lemma pu_fixed_no_unknown: "dims_all_fixed dims \<Longrightarrow> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims"
  by (auto simp: dims_all_fixed_def list_all_iff)

(* The fixed dimensions with the given sizes. *)
lemma pu_fixed_of_sizes: "dims_all_fixed (map CoreDim_Fixed sizes)"
  by (induction sizes) (simp_all add: dims_all_fixed_def)

lemma pu_match_of_sizes: "sizes_match_dims sizes (map CoreDim_Fixed sizes)"
  by (induction sizes) simp_all

lemma pu_fixed_dims_eq:
  "dims_all_fixed d1 \<Longrightarrow> dims_all_fixed d2 \<Longrightarrow> dims_sizes d1 = dims_sizes d2 \<Longrightarrow> d1 = d2"
proof (induction d1 arbitrary: d2)
  case Nil
  then show ?case by (simp add: dims_sizes_def)
next
  case (Cons a d1)
  from Cons.prems(3) obtain b d2' where d2: "d2 = b # d2'" by (cases d2) (auto simp: dims_sizes_def)
  from Cons.prems(1,2) d2 obtain n k where "a = CoreDim_Fixed n" "b = CoreDim_Fixed k"
    by (cases a; cases b) (auto simp: dims_all_fixed_def)
  with Cons d2 show ?case by (auto simp: dims_all_fixed_def dims_sizes_def)
qed

(* A type at which a value has bytes of its own in memory that can be
   written: a complete type, or an array type with an allocatable dimension
   (a descriptor that owns its data). The other array types that are not
   fixed are views. *)
definition solid :: "CoreType \<Rightarrow> bool" where
  "solid ty \<longleftrightarrow> is_complete_type ty
     \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> allocatable_dims dims \<and> is_complete_type elemTy)"

lemma solid_complete: "is_complete_type ty \<Longrightarrow> solid ty"
  by (simp add: solid_def)

lemma solid_array:
  assumes "solid (CoreTy_Array elemTy dims)"
  shows "is_complete_type elemTy" and "dims_all_fixed dims \<or> allocatable_dims dims"
  using assms pu_no_unknown_fixed[of dims] unfolding solid_def by auto

lemma solid_fixed: "dims_all_fixed dims \<Longrightarrow> is_complete_type elemTy \<Longrightarrow> solid (CoreTy_Array elemTy dims)"
  unfolding solid_def using pu_fixed_no_unknown by simp

lemma solid_alloc: "allocatable_dims dims \<Longrightarrow> is_complete_type elemTy \<Longrightarrow> solid (CoreTy_Array elemTy dims)"
  unfolding solid_def by simp


section \<open>An array at another array type of the same category\<close>

lemma own_at_retype:
  assumes own: "own_at mem0 (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) bs"
    and match: "sizes_match_dims sizes dims'" and cat: "dims_all_fixed dims' = dims_all_fixed dims"
    and alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
  shows "own_at mem0 (CoreTy_Array elemTy dims') q (CV_Array al' sizes elems) bs"
proof -
  note o = own_atD[OF own]
  note S = step_place_sound_cast_same[OF venc o(2) match cat alloc, of al']
  have vo: "val_owned genv enc mem0 (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs"
    using o(3) cat by simp
  show ?thesis
  proof (rule own_atI)
    show "mem_read mem0 q (gsz genv enc (CoreTy_Array elemTy dims')) = Some bs"
      unfolding conjunct1[OF conjunct2[OF S]] by (rule o(1))
    show "rep_val genv enc hmap mem0 (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs"
      by (rule conjunct1[OF S])
    show "val_owned genv enc mem0 (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs" by (rule vo)
  next
    fix b off assume "q = MP_Addr b off"
    from o(4)[OF this] show "b \<notin> reach_blocks genv enc mem0 (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs"
      unfolding conjunct2[OF conjunct2[OF S]] .
  qed
qed

lemma upd_gen_retype:
  assumes rep: "rep_val genv enc hmap mem0 (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and match: "sizes_match_dims sizes dims'" and cat: "dims_all_fixed dims' = dims_all_fixed dims"
    and alloc: "allocatable_dims dims' = allocatable_dims dims"
    and ua: "upd_gen mem0 mem1 b0 off0 n0 Z L X' (CoreTy_Array elemTy dims') q (CV_Array al' sizes elems) bs
               (CV_Array al1 sizes elems1)"
  shows "upd_gen mem0 mem1 b0 off0 n0 Z L X' (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) bs
               (CV_Array al2 sizes elems1)"
proof -
  let ?D = "CoreTy_Array elemTy dims" and ?D' = "CoreTy_Array elemTy dims'"
  let ?R = "reach_blocks genv enc mem0 ?D (CV_Array al sizes elems) bs"
  have a1: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims" using alloc by simp
  note S = step_place_sound_cast_same[OF venc rep match cat a1, of al']
  note gs = conjunct1[OF conjunct2[OF S]] and re = conjunct2[OF conjunct2[OF S]]
  have match0: "sizes_match_dims sizes dims" using rep by simp
  from ua[unfolded upd_gen_def gs re] obtain bs'' where
    ZL: "Z \<union> L \<subseteq> ?R"
    and W: "n0 = 0 \<or> b0 \<in> ?R
          \<or> (\<exists>off. q = MP_Addr b0 off \<and> off \<le> off0 \<and> off0 + n0 \<le> off + gsz genv enc ?D)"
    and rd'': "mem_read mem1 q (gsz genv enc ?D) = Some bs''"
    and rep'': "rep_val genv enc hmap mem1 ?D' (CV_Array al1 sizes elems1) bs''"
    and imp: "X' \<inter> (?R - L) = {} \<longrightarrow>
                reach_blocks genv enc mem1 ?D' (CV_Array al1 sizes elems1) bs'' \<subseteq> (?R - L) \<union> X'
                \<and> val_owned genv enc mem1 ?D' (CV_Array al1 sizes elems1) bs''" by blast
  have a2: "allocatable_dims dims \<longrightarrow> allocatable_dims dims'" using alloc by simp
  note S2 = step_place_sound_cast_same[OF venc rep'' match0 cat[symmetric] a2, of al2]
  have r1: "rep_val genv enc hmap mem1 ?D (CV_Array al2 sizes elems1) bs''" by (rule conjunct1[OF S2])
  have r23: "X' \<inter> (?R - L) = {} \<longrightarrow>
               reach_blocks genv enc mem1 ?D (CV_Array al2 sizes elems1) bs'' \<subseteq> (?R - L) \<union> X'
               \<and> val_owned genv enc mem1 ?D (CV_Array al2 sizes elems1) bs''"
  proof
    assume ap: "X' \<inter> (?R - L) = {}"
    note i = imp[rule_format, OF ap]
    have r2: "reach_blocks genv enc mem1 ?D (CV_Array al2 sizes elems1) bs'' \<subseteq> (?R - L) \<union> X'"
      unfolding conjunct2[OF conjunct2[OF S2]] by (rule conjunct1[OF i])
    have r3: "val_owned genv enc mem1 ?D (CV_Array al2 sizes elems1) bs''" using conjunct2[OF i] cat by simp
    show "reach_blocks genv enc mem1 ?D (CV_Array al2 sizes elems1) bs'' \<subseteq> (?R - L) \<union> X'
          \<and> val_owned genv enc mem1 ?D (CV_Array al2 sizes elems1) bs''" using r2 r3 by (rule conjI)
  qed
  show ?thesis unfolding upd_gen_def using ZL W rd'' r1 r23 by blast
qed


section \<open>An array with no elements\<close>

(* An update below an array with no elements, at a type that is not
   allocatable, goes through array casts only: what is written has no
   bytes, and the array is as it was. *)
lemma zero_update:
  assumes cnt: "sizes_count sizes = 0" and noel: "\<And>idx. fmlookup elems idx = None"
    and ct: "is_complete_type ty'" and rep': "rep_val genv enc hmap mem0 ty' v' bs'"
  shows "type_at_path genv (CoreTy_Array elemTy dims) rest = Some ty'
     \<Longrightarrow> \<not> allocatable_dims dims \<Longrightarrow> sizes_match_dims sizes dims
     \<Longrightarrow> update_value_at_path (CV_Array al sizes elems) rest v' = Inr w
     \<Longrightarrow> gsz genv enc ty' = 0 \<and> (\<exists>al1. w = CV_Array al1 sizes fmempty)"
proof (induction rest arbitrary: dims al w)
  case Nil
  from Nil.prems(1) have ty': "ty' = CoreTy_Array elemTy dims" by simp
  from Nil.prems(4) have w: "w = v'" by simp
  from ct ty' have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by simp
  from pu_no_unknown_fixed[OF this Nil.prems(2)] have fx: "dims_all_fixed dims" .
  have sz: "sizes = dims_sizes dims" by (rule sizes_match_dims_fixed[OF Nil.prems(3) fx])
  have g: "gsz genv enc ty' = 0" unfolding ty' using fx cnt[unfolded sz] by simp
  from rep'[unfolded ty' w[symmetric]] obtain al1 sizes1 elems1 where e: "w = CV_Array al1 sizes1 elems1"
    by (cases w) simp_all
  have s1: "sizes1 = sizes" using rep_val_FixedArray_E(1)[OF rep'[unfolded ty' w[symmetric] e] fx] sz by simp
  have "elems1 = fmempty"
  proof -
    from rep'[unfolded ty' w[symmetric] e s1] have fd: "fmdom elems1 = fset_of_list (all_indices sizes)" by simp
    have "fmlookup elems1 idx = None" for idx by (rule no_elems_of_count_0[OF fd cnt])
    then show ?thesis by (intro fmap_ext) simp
  qed
  with g e s1 show ?case by blast
next
  case (Cons s rest)
  from Cons.prems(4)[unfolded update_value_at_path_Cons] obtain va wa where
    sg: "step_get (CV_Array al sizes elems) s = Some va"
    and u: "update_value_at_path va rest v' = Inr wa"
    and sp: "step_put (CV_Array al sizes elems) s wa = Some w" by blast
  from sg noel obtain dims' where s: "s = LVPath_ArrayCast dims'" by (cases s) auto
  from sg[unfolded s] have match: "sizes_match_dims sizes dims'"
    and va: "va = CV_Array (allocatable_dims dims') sizes elems" by (auto split: if_splits)
  from Cons.prems(1)[unfolded s] have al': "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
    and tp: "type_at_path genv (CoreTy_Array elemTy dims') rest = Some ty'" by (auto split: if_splits)
  from al' Cons.prems(2) have na: "\<not> allocatable_dims dims'" by blast
  note IH = Cons.IH[OF tp na match u[unfolded va]]
  from sp[unfolded s] obtain al1 elems1 where wa: "wa = CV_Array al1 sizes elems1"
    and w: "w = CV_Array al sizes elems1"
    using match by (auto split: CoreValue.splits if_splits)
  from IH wa have "elems1 = fmempty" by auto
  with IH w show ?case by simp
qed

(* The value at such a path is the array, at a fixed type. *)
lemma zero_get:
  assumes noel: "\<And>idx. fmlookup elems idx = None" and ct: "is_complete_type ty'"
  shows "type_at_path genv (CoreTy_Array elemTy dims) rest = Some ty'
     \<Longrightarrow> \<not> allocatable_dims dims \<Longrightarrow> sizes_match_dims sizes dims
     \<Longrightarrow> get_value_at_path (CV_Array al sizes elems) rest = Inr vo
     \<Longrightarrow> \<exists>al1 dimsF. vo = CV_Array al1 sizes elems \<and> ty' = CoreTy_Array elemTy dimsF
                     \<and> dims_all_fixed dimsF \<and> sizes_match_dims sizes dimsF"
proof (induction rest arbitrary: dims al)
  case Nil
  from Nil.prems(1) have ty': "ty' = CoreTy_Array elemTy dims" by simp
  from Nil.prems(4) have vo: "vo = CV_Array al sizes elems" by simp
  from ct ty' have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by simp
  from pu_no_unknown_fixed[OF this Nil.prems(2)] have fx: "dims_all_fixed dims" .
  show ?case using ty' vo fx Nil.prems(3) by blast
next
  case (Cons s rest)
  from Cons.prems(4)[unfolded get_value_at_path_Cons] obtain va where
    sg: "step_get (CV_Array al sizes elems) s = Some va" and g: "get_value_at_path va rest = Inr vo" by blast
  from sg noel obtain dims' where s: "s = LVPath_ArrayCast dims'" by (cases s) auto
  from sg[unfolded s] have va: "va = CV_Array (allocatable_dims dims') sizes elems"
    and match: "sizes_match_dims sizes dims'" by (auto split: if_splits)
  from Cons.prems(1)[unfolded s] have al': "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
    and tp: "type_at_path genv (CoreTy_Array elemTy dims') rest = Some ty'" by (auto split: if_splits)
  from al' Cons.prems(2) have na: "\<not> allocatable_dims dims'" by blast
  show ?case by (rule Cons.IH[OF tp na match g[unfolded va]])
qed

(* An update with the value that is there changes nothing. *)
lemma update_self:
  "get_value_at_path v p = Inr x \<Longrightarrow> update_value_at_path v p x = Inr v"
proof (induction p arbitrary: v)
  case Nil
  then show ?case by simp
next
  case (Cons s r)
  from Cons.prems[unfolded get_value_at_path_Cons] obtain v1 where
    sg: "step_get v s = Some v1" and g: "get_value_at_path v1 r = Inr x" by blast
  note IH = Cons.IH[OF g]
  have "step_put v s v1 = Some v"
  proof (cases s)
    case (LVPath_RecordProj f)
    from sg obtain flds where v: "v = CV_Record flds" and lk: "map_of flds f = Some v1"
      unfolding LVPath_RecordProj by (cases v) auto
    show ?thesis unfolding LVPath_RecordProj v using lk by (simp add: update_triv)
  next
    case (LVPath_VariantProj c)
    from sg show ?thesis unfolding LVPath_VariantProj by (cases v) (auto split: if_splits)
  next
    case (LVPath_ArrayProj idx)
    from sg obtain al sizes elems where v: "v = CV_Array al sizes elems" and lk: "fmlookup elems idx = Some v1"
      unfolding LVPath_ArrayProj by (cases v) auto
    have "fmupd idx v1 elems = elems" by (rule fmap_ext) (use lk in auto)
    then show ?thesis unfolding LVPath_ArrayProj v using lk by simp
  next
    case (LVPath_ArrayCast dims)
    from sg show ?thesis unfolding LVPath_ArrayCast by (cases v) (auto split: if_splits)
  qed
  then show ?case unfolding update_value_at_path_Cons using sg IH by blast
qed


section \<open>Nodes\<close>

(* A component inside the bytes of a node is a node. *)
lemma own_at_step:
  assumes own: "own_at mem0 ty q1 v bs"
    and st: "path_step genv enc mem0 ty bs s = Some (tya, bsa, PL_Here o1)" and sg: "step_get v s = Some va"
  shows "own_at mem0 tya (ptr_off q1 o1) va bsa"
proof -
  note o = own_atD[OF own]
  from mem_read_Some_block[OF o(1)] obtain b1 off1 where q1: "q1 = MP_Addr b1 off1" by blast
  have sub: "reach_blocks genv enc mem0 tya va bsa \<subseteq> reach_blocks genv enc mem0 ty v bs"
    by (rule path_step_reach[OF venc o(2) st sg])
  show ?thesis
  proof (rule own_atI)
    show "mem_read mem0 (ptr_off q1 o1) (gsz genv enc tya) = Some bsa"
      using path_step_read[OF venc o(2) o(1) st sg] by simp
    show "rep_val genv enc hmap mem0 tya va bsa" by (rule path_step_rep[OF venc o(2) st sg])
    show "val_owned genv enc mem0 tya va bsa" by (rule val_owned_step[OF venc o(2) o(3) st sg])
  next
    fix b off assume "ptr_off q1 o1 = MP_Addr b off"
    then have "b = b1" unfolding q1 by simp
    with o(4)[OF q1] sub show "b \<notin> reach_blocks genv enc mem0 tya va bsa" by blast
  qed
qed

(* The step to an element of a fixed array. *)
lemma fixed_elem_step:
  assumes rep: "rep_val genv enc hmap mem0 (CoreTy_Array elemTy dimsF) (CV_Array al sizes elems) data"
    and fxF: "dims_all_fixed dimsF" and lk: "fmlookup elems idx = Some va"
  shows "path_step genv enc mem0 (CoreTy_Array elemTy dimsF) data (LVPath_ArrayProj idx)
         = Some (elemTy, slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) data,
                 PL_Here (elem_offset (gsz genv enc elemTy) sizes idx))"
proof -
  note E = rep_val_FixedArray_E[OF rep fxF]
  have inb: "index_in_bounds sizes idx" using lk E(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
  show ?thesis using fxF inb[unfolded E(1)] unfolding E(1) by simp
qed

(* The state of the walk along a path: the type ty, the place q and the
   value v that the path has reached, and the node (tyN, qN, bsN) that
   stands for it. At a solid type the node is the value at its place. At a
   view (an array type that is neither fixed nor allocatable, which only a
   cast makes) the node is the fixed array of the data: the descriptor at q
   holds its place. *)
definition node :: "MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> MByte list \<Rightarrow> bool" where
  "node mem0 ty q v tyN qN bsN \<longleftrightarrow>
     own_at mem0 tyN qN v bsN
     \<and> ((solid ty \<and> tyN = ty \<and> qN = q)
        \<or> (\<exists>elemTy dims dimsN bs. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims
              \<and> is_complete_type elemTy \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN
              \<and> dims_count dimsN \<noteq> 0
              \<and> mem_read mem0 q (gsz genv enc ty) = Some bs \<and> rep_val genv enc hmap mem0 ty v bs
              \<and> desc_ptr enc bs = Some qN))"

lemma node_solid: "solid ty \<Longrightarrow> own_at mem0 ty q v bs \<Longrightarrow> node mem0 ty q v ty q bs"
  unfolding node_def by blast

lemma node_view:
  assumes "\<not> dims_all_fixed dims" and "\<not> allocatable_dims dims" and "is_complete_type elemTy"
    and "dims_all_fixed dimsN" and "dims_count dimsN \<noteq> 0"
    and "own_at mem0 (CoreTy_Array elemTy dimsN) qN v bsN"
    and "mem_read mem0 q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs"
    and "rep_val genv enc hmap mem0 (CoreTy_Array elemTy dims) v bs" and "desc_ptr enc bs = Some qN"
  shows "node mem0 (CoreTy_Array elemTy dims) q v (CoreTy_Array elemTy dimsN) qN bsN"
  unfolding node_def using assms by blast


section \<open>A change of the memory in one byte range\<close>

(* The memory mem' is mem except possibly in the byte range of nH bytes at
   offset offH of block bH, and in the blocks of Z: what is read outside
   the range, in a block that is not in Z, is read again; every other block
   is the same; and no block changes its length. (When the range and Z are
   empty nothing has changed.) A write of nH bytes at the range is such a
   change, with Z empty. The sets L and X' are those of upd_gen. *)
context
  fixes mem mem' :: MMem and bH offH nH :: nat and Z L X' :: "nat set"
  assumes F1: "\<And>qu n bsu. mem_read mem qu n = Some bsu
                 \<Longrightarrow> nH = 0 \<or> ptr_regions_disjoint (qu, n) (MP_Addr bH offH, nH)
                 \<Longrightarrow> \<not> ptr_in Z qu
                 \<Longrightarrow> mem_read mem' qu n = Some bsu"
    and F2: "\<And>S. nH = 0 \<or> bH \<notin> S \<Longrightarrow> S \<inter> Z = {} \<Longrightarrow> blocks_agree mem mem' S"
    and F3: "\<And>b dd. fmlookup (MM_Blocks mem) b = Some dd
                 \<Longrightarrow> \<exists>dd'. fmlookup (MM_Blocks mem') b = Some dd' \<and> length dd' = length dd"
begin

abbreviation U :: "CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "U ty q v bs w \<equiv> upd_gen mem mem' bH offH nH Z L X' ty q v bs w"

(* A value that reaches neither the block of the range nor a block of Z is
   as it was. *)
lemma kept_val:
  assumes rep: "rep_val genv enc hmap mem tu u bsu"
    and nb: "nH = 0 \<or> bH \<notin> reach_blocks genv enc mem tu u bsu"
    and nz: "reach_blocks genv enc mem tu u bsu \<inter> Z = {}"
  shows "rep_val genv enc hmap mem' tu u bsu"
    and "reach_blocks genv enc mem' tu u bsu = reach_blocks genv enc mem tu u bsu"
    and "val_owned genv enc mem' tu u bsu = val_owned genv enc mem tu u bsu"
proof -
  have ag: "blocks_agree mem mem' (reach_blocks genv enc mem tu u bsu)" by (rule F2[OF nb nz])
  show "rep_val genv enc hmap mem' tu u bsu" by (rule rep_val_frame[OF venc rep ag])
  show "reach_blocks genv enc mem' tu u bsu = reach_blocks genv enc mem tu u bsu" by (rule reach_blocks_agree[OF ag])
  show "val_owned genv enc mem' tu u bsu = val_owned genv enc mem tu u bsu" by (rule val_owned_agree[OF ag])
qed

(* What can be read can be read after the change. *)
lemma read_ex:
  assumes "mem_read mem p n = Some bs"
  shows "\<exists>bs''. mem_read mem' p n = Some bs''"
proof -
  from assms obtain b off dd where p: "p = MP_Addr b off" and lk: "fmlookup (MM_Blocks mem) b = Some dd"
    and le: "off + n \<le> length dd"
    by (auto simp: mem_read_def split: MPtr.splits option.splits if_splits)
  from F3[OF lk] obtain dd' where "fmlookup (MM_Blocks mem') b = Some dd'" and "length dd' = length dd" by blast
  with le show ?thesis unfolding p by (simp add: mem_read_def)
qed

(* A range, in a block that is not in Z, that contains a sub-range in which
   the change is, if it is in the block at all: after the change it holds
   the old bytes with the bytes of the sub-range replaced. *)
lemma read_splice:
  assumes rd: "mem_read mem q1 n = Some bs" and q1: "q1 = MP_Addr b1 off1"
    and le: "o1 + na \<le> n"
    and rda: "mem_read mem' (ptr_off q1 o1) na = Some bsa''"
    and inside: "nH = 0 \<or> bH \<noteq> b1 \<or> (off1 + o1 \<le> offH \<and> offH + nH \<le> off1 + o1 + na)"
    and nz: "b1 \<notin> Z"
  shows "mem_read mem' q1 n = Some (splice o1 bsa'' bs)"
proof -
  have nzp: "\<not> ptr_in Z (ptr_off q1 k)" for k using nz unfolding q1 by simp
  from read_ex[OF rd] obtain bs'' where rd'': "mem_read mem' q1 n = Some bs''" by blast
  have len: "length bs = n" by (rule mem_read_len[OF rd])
  have len'': "length bs'' = n" by (rule mem_read_len[OF rd''])
  have lena: "length bsa'' = na" by (rule mem_read_len[OF rda])
  \<comment> \<open>before the sub-range\<close>
  have r1: "mem_read mem (ptr_off q1 0) o1 = Some (slice 0 o1 bs)"
    by (rule mem_read_sub[OF rd]) (use le in simp)
  have d1: "nH = 0 \<or> ptr_regions_disjoint (ptr_off q1 0, o1) (MP_Addr bH offH, nH)"
    using inside unfolding q1 ptr_regions_disjoint_def by auto
  have "mem_read mem' (ptr_off q1 0) o1 = Some (slice 0 o1 bs)" by (rule F1[OF r1 d1 nzp])
  moreover have "mem_read mem' (ptr_off q1 0) o1 = Some (slice 0 o1 bs'')"
    by (rule mem_read_sub[OF rd'']) (use le in simp)
  ultimately have pre: "take o1 bs'' = take o1 bs" by (simp add: slice_def)
  \<comment> \<open>the sub-range\<close>
  have "mem_read mem' (ptr_off q1 o1) na = Some (slice o1 na bs'')" by (rule mem_read_sub[OF rd'' le])
  with rda have mid: "slice o1 (length bsa'') bs'' = bsa''" unfolding lena by simp
  \<comment> \<open>after it\<close>
  let ?k = "n - (o1 + na)"
  have r3: "mem_read mem (ptr_off q1 (o1 + na)) ?k = Some (slice (o1 + na) ?k bs)"
    by (rule mem_read_sub[OF rd]) (use le in simp)
  have d3: "nH = 0 \<or> ptr_regions_disjoint (ptr_off q1 (o1 + na), ?k) (MP_Addr bH offH, nH)"
    using inside unfolding q1 ptr_regions_disjoint_def by auto
  have "mem_read mem' (ptr_off q1 (o1 + na)) ?k = Some (slice (o1 + na) ?k bs)" by (rule F1[OF r3 d3 nzp])
  moreover have "mem_read mem' (ptr_off q1 (o1 + na)) ?k = Some (slice (o1 + na) ?k bs'')"
    by (rule mem_read_sub[OF rd'']) (use le in simp)
  ultimately have "slice (o1 + na) ?k bs'' = slice (o1 + na) ?k bs" by simp
  then have post: "drop (o1 + length bsa'') bs'' = drop (o1 + length bsa'') bs"
    unfolding lena using len len'' by (simp add: slice_def)
  have "bs'' = splice o1 bsa'' bs"
    by (rule splice_eqI[OF _ _ pre mid post]) (use len len'' lena le in simp_all)
  with rd'' show ?thesis by simp
qed

(* Nothing has changed when the range and Z are empty. *)
lemma upd_at_same:
  assumes z: "nH = 0" and zz: "Z = {}" and ll: "L = {}" and own: "own_at mem ty q v bs"
  shows "U ty q v bs v"
proof -
  note o = own_atD[OF own]
  have rd: "mem_read mem' q (gsz genv enc ty) = Some bs" by (rule F1[OF o(1) disjI1[OF z]]) (cases q; simp add: zz)
  note k = kept_val[OF o(2) disjI1[OF z]]
  have k1: "rep_val genv enc hmap mem' ty v bs" by (rule k(1)) (simp add: zz)
  have k2: "reach_blocks genv enc mem' ty v bs = reach_blocks genv enc mem ty v bs" by (rule k(2)) (simp add: zz)
  have k3: "val_owned genv enc mem' ty v bs" using k(3) o(3) by (simp add: zz)
  show ?thesis unfolding upd_gen_def using z zz ll rd k1 k2 k3 by auto
qed

(* The leaf: the range is the place of the node, and the new bytes there
   represent a value that owns what it reaches, inside X'. Z and L are
   inside what the old leaf reached. *)
lemma upd_at_leaf:
  assumes q: "q = MP_Addr bH offH" and n: "nH = gsz genv enc ty"
    and rd': "mem_read mem' q (gsz genv enc ty) = Some bs'"
    and rep': "rep_val genv enc hmap mem' ty v' bs'"
    and re': "reach_blocks genv enc mem' ty v' bs' \<subseteq> X'"
    and ow': "val_owned genv enc mem' ty v' bs'"
    and zl: "Z \<union> L \<subseteq> reach_blocks genv enc mem ty v bs"
  shows "U ty q v bs v'"
  unfolding upd_gen_def using q n rd' rep' re' ow' zl by auto


section \<open>A component inside the bytes of a node\<close>

(* The node is a record, a variant or a fixed array, and the component (a
   field, the payload, an element) has been updated. *)
lemma upd_at_inplace:
  assumes own: "own_at mem ty q1 v bs"
    and st: "path_step genv enc mem ty bs s = Some (tya, bsa, PL_Here o1)"
    and sg: "step_get v s = Some va" and sp: "step_put v s wa = Some w"
    and nocast: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
    and ua: "U tya (ptr_off q1 o1) va bsa wa"
  shows "U ty q1 v bs w"
proof -
  note o = own_atD[OF own]
  note rd = o(1) and rep = o(2) and vo = o(3)
  from mem_read_Some_block[OF rd] obtain b1 off1 where q1: "q1 = MP_Addr b1 off1" by blast
  have nb1: "b1 \<notin> reach_blocks genv enc mem ty v bs" by (rule o(4)[OF q1])
  let ?Rv = "reach_blocks genv enc mem ty v bs" and ?Rc = "reach_blocks genv enc mem tya va bsa"
  let ?na = "gsz genv enc tya"
  have len: "length bs = gsz genv enc ty" by (rule rep_val_length[OF venc rep])
  from path_step_Here[OF venc rep st sg] have bsa: "bsa = slice o1 ?na bs" and le: "o1 + ?na \<le> length bs"
    by blast+
  have sub: "?Rc \<subseteq> ?Rv" by (rule path_step_reach[OF venc rep st sg])
  from ua[unfolded upd_gen_def] obtain bsa'' where
    ZL: "Z \<union> L \<subseteq> ?Rc"
    and W: "nH = 0 \<or> bH \<in> ?Rc \<or> (\<exists>off. ptr_off q1 o1 = MP_Addr bH off \<and> off \<le> offH \<and> offH + nH \<le> off + ?na)"
    and rda: "mem_read mem' (ptr_off q1 o1) ?na = Some bsa''"
    and repa: "rep_val genv enc hmap mem' tya wa bsa''"
    and imp: "X' \<inter> (?Rc - L) = {} \<longrightarrow>
                reach_blocks genv enc mem' tya wa bsa'' \<subseteq> (?Rc - L) \<union> X' \<and> val_owned genv enc mem' tya wa bsa''"
    by blast
  have lena: "length bsa'' = ?na" by (rule mem_read_len[OF rda])
  have ZLv: "Z \<union> L \<subseteq> ?Rv" using ZL sub by blast
  have nz1: "b1 \<notin> Z" using ZLv nb1 by blast
  \<comment> \<open>where the range is\<close>
  have W3: "nH = 0 \<or> bH \<in> ?Rc \<or> (bH = b1 \<and> off1 + o1 \<le> offH \<and> offH + nH \<le> off1 + o1 + ?na)"
    using W unfolding q1 by auto
  have inside: "nH = 0 \<or> bH \<noteq> b1 \<or> (off1 + o1 \<le> offH \<and> offH + nH \<le> off1 + o1 + ?na)"
    using W3 sub nb1 by auto
  have Wt: "nH = 0 \<or> bH \<in> ?Rv \<or> (\<exists>off. q1 = MP_Addr bH off \<and> off \<le> offH \<and> offH + nH \<le> off + gsz genv enc ty)"
    using W3 sub le len unfolding q1 by auto
  \<comment> \<open>the bytes of the node after the change\<close>
  let ?bs'' = "splice o1 bsa'' bs"
  have rd'': "mem_read mem' q1 (gsz genv enc ty) = Some ?bs''"
    by (rule read_splice[OF rd q1 _ rda inside nz1]) (use le len in simp)
  have frame: "blocks_agree mem mem' S" if "S \<subseteq> ?Rv" and "S \<inter> ?Rc = {}" for S
    by (rule F2) (use W3 that nb1 ZL in auto)
  have same: "slice ofs n ?bs'' = slice ofs n bs" if "ofs + n \<le> o1 \<or> o1 + ?na \<le> ofs" and "ofs + n \<le> length bs" for ofs n
    by (rule slice_splice_disjoint) (use that lena le in auto)
  have mid: "slice o1 ?na ?bs'' = bsa''"
    using slice_splice_same[of o1 bsa'' bs] le lena by simp
  \<comment> \<open>the representation, by the update lemma for the path of one step\<close>
  have pl: "path_loc genv enc mem ty bs [s] = Some (tya, bsa, PL_Here o1)" using st by simp
  have casts: "path_casts_ok genv enc mem ty bs [s]" using st nocast by (cases s) simp_all
  have gv: "get_value_at_path v [s] = Inr va" unfolding get_value_at_path_Cons using sg by simp
  have upd: "update_value_at_path v [s] wa = Inr w" unfolding update_value_at_path_Cons using sg sp by simp
  have "blocks_agree mem mem' (?Rv - ?Rc)" by (rule frame) auto
  then have uat: "update_at genv enc mem mem' ty v bs tya va bsa (PL_Here o1) bsa'' ?bs''"
    unfolding update_at_def by simp
  have rep'': "rep_val genv enc hmap mem' ty w ?bs''"
    by (rule path_update_sound[OF venc rep vo pl casts gv upd repa uat])
  \<comment> \<open>what the new value reaches and owns, by the form of the node\<close>
  let ?Y = "(?Rc - L) \<union> X'"
  have ro: "reach_blocks genv enc mem' ty w ?bs'' \<subseteq> (?Rv - L) \<union> X' \<and> val_owned genv enc mem' ty w ?bs''"
    if ap: "X' \<inter> (?Rv - L) = {}"
  proof -
    have apc: "X' \<inter> (?Rc - L) = {}" using ap sub by blast
    note rea = conjunct1[OF imp[rule_format, OF apc]] and owa = conjunct2[OF imp[rule_format, OF apc]]
    have rea': "reach_blocks genv enc mem' tya wa (slice o1 ?na ?bs'') \<subseteq> ?Y" unfolding mid by (rule rea)
    have owa': "val_owned genv enc mem' tya wa (slice o1 ?na ?bs'')" unfolding mid by (rule owa)
    have apY: "?Y \<inter> (?Rv - ?Rc) = {}" using ap ZL by blast
    have up: "(?Rv - ?Rc) \<union> ?Y \<subseteq> (?Rv - L) \<union> X'" using ZL sub by blast
    show ?thesis
  proof (cases s)
    case (LVPath_RecordProj f)
    from st sg obtain ftys fvs where ty: "ty = CoreTy_Record ftys" and v: "v = CV_Record fvs"
      unfolding LVPath_RecordProj by (cases ty; cases v) (auto split: option.splits)
    from st obtain fty where fty: "map_of ftys f = Some fty" and tya: "tya = fty"
      and o1: "o1 = field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys f"
      unfolding LVPath_RecordProj ty by (auto split: option.splits)
    from sg have fv: "map_of fvs f = Some va" unfolding LVPath_RecordProj v by simp
    from sp have w: "w = CV_Record (AList.update f wa fvs)" unfolding LVPath_RecordProj v using fv by simp
    note R = own_Record_step[OF rep[unfolded ty v] vo[unfolded ty v] fty fv
                frame[unfolded ty v tya bsa o1] same[unfolded tya o1]
                rea'[unfolded tya bsa o1] apY[unfolded ty v tya bsa o1] owa'[unfolded tya o1]]
    show ?thesis unfolding w ty v o1 using R up[unfolded ty v tya bsa o1] by blast
  next
    case (LVPath_VariantProj c)
    from sg obtain ctor payload where v: "v = CV_Variant ctor payload"
      unfolding LVPath_VariantProj by (cases v) auto
    from sg have c: "ctor = c" and va: "va = payload" unfolding LVPath_VariantProj v by (auto split: if_splits)
    from st obtain dt args where ty: "ty = CoreTy_Datatype dt args" unfolding LVPath_VariantProj by (cases ty) auto
    from st obtain tyvars payloadTy where lk: "fmlookup (TE_DataCtors genv) c = Some (dt, tyvars, payloadTy)"
      and tya: "tya = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
      and o1: "o1 = tag_size genv dt"
      unfolding LVPath_VariantProj ty by (auto split: option.splits if_splits)
    from sp have w: "w = CV_Variant ctor wa" unfolding LVPath_VariantProj v using c by simp
    note lk' = lk[unfolded c[symmetric]]
    have oe: "val_owned genv enc mem' (CoreTy_Datatype dt args) (CV_Variant ctor wa) bsx
             = val_owned genv enc mem' (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) wa
                 (slice (tag_size genv dt) (gsz genv enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bsx)" for bsx
      using lk' by simp
    have RvRc: "?Rv = ?Rc" unfolding ty v tya bsa o1 va reach_blocks_Variant_payload[OF lk'] ..
    show ?thesis
      unfolding w oe[unfolded ty[symmetric]] RvRc
      unfolding ty reach_blocks_Variant_payload[OF lk'] o1
      using rea'[unfolded tya o1] owa'[unfolded tya o1] by (simp add: tya)
  next
    case (LVPath_ArrayProj idx)
    from st sg obtain elemTy dims al sizes elems where ty: "ty = CoreTy_Array elemTy dims"
      and v: "v = CV_Array al sizes elems"
      unfolding LVPath_ArrayProj by (cases ty; cases v) (auto split: option.splits)
    from sg have lk: "fmlookup elems idx = Some va" unfolding LVPath_ArrayProj v by simp
    from sp have w: "w = CV_Array al sizes (fmupd idx wa elems)" unfolding LVPath_ArrayProj v using lk by simp
    let ?esz = "gsz genv enc elemTy"
    have fx: "dims_all_fixed dims"
    proof (rule ccontr)
      assume "\<not> dims_all_fixed dims"
      with st show False unfolding LVPath_ArrayProj ty by (auto split: option.splits if_splits)
    qed
    note E = rep_val_FixedArray_E[OF rep[unfolded ty v] fx]
    from st have tya: "tya = elemTy" and o1: "o1 = elem_offset ?esz (dims_sizes dims) idx"
      and inb: "index_in_bounds (dims_sizes dims) idx"
      unfolding LVPath_ArrayProj ty using fx by (auto split: if_splits)
    note o1' = o1[folded E(1)]
    note own_f = vo[unfolded ty v val_owned.simps CoreType.case if_P[OF fx]]
    note disj = conjunct1[OF own_f, rule_format]
    note owns = conjunct2[OF own_f, rule_format]
    have sib: "slice (elem_offset ?esz sizes idx') ?esz ?bs'' = slice (elem_offset ?esz sizes idx') ?esz bs
               \<and> blocks_agree mem mem' (reach_blocks genv enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz bs))"
      if ne: "idx' \<noteq> idx" and lkj: "fmlookup elems idx' = Some vj" for idx' vj
    proof -
      have inb': "index_in_bounds sizes idx'" using lkj E(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
      have bnd: "elem_offset ?esz sizes idx' + ?esz \<le> length bs"
        using elem_offset_bound[OF inb', of ?esz] E(3) by simp
      have disjo: "elem_offset ?esz sizes idx' + ?esz \<le> elem_offset ?esz sizes idx
                  \<or> elem_offset ?esz sizes idx + ?esz \<le> elem_offset ?esz sizes idx'"
        using elem_offset_disjoint[OF inb' inb[unfolded E(1)[symmetric]] ne] .
      have s1: "slice (elem_offset ?esz sizes idx') ?esz ?bs'' = slice (elem_offset ?esz sizes idx') ?esz bs"
        by (rule same) (use disjo bnd in \<open>simp_all add: tya o1'\<close>)
      have sub': "reach_blocks genv enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz bs) \<subseteq> ?Rv"
        unfolding ty v by (rule reach_blocks_FixedArray_elem[OF fx lkj])
      have disjR: "reach_blocks genv enc mem elemTy vj (slice (elem_offset ?esz sizes idx') ?esz bs) \<inter> ?Rc = {}"
        unfolding tya bsa o1' by (rule disj[OF lkj lk ne])
      from frame[OF sub' disjR] s1 show ?thesis by blast
    qed
    note R = own_FixedArray_step[OF fx lk disj owns sib[unfolded o1'] rea'[unfolded tya bsa o1']
                apY[unfolded ty v tya bsa o1'] owa'[unfolded tya o1']]
    show ?thesis unfolding w ty v o1' using R up[unfolded ty v tya bsa o1'] by blast
  next
    case (LVPath_ArrayCast dims)
    with nocast show ?thesis by simp
  qed
  qed
  show ?thesis unfolding upd_gen_def using ZLv Wt rd'' rep'' ro by blast
qed


section \<open>A descriptor whose data have been updated\<close>

(* The node is a descriptor (T[*], or T[] at a place that is not written),
   and the fixed array of its data has been updated. *)
lemma upd_at_desc:
  assumes own: "own_at mem (CoreTy_Array elemTy dims) q1 (CV_Array al sizes elems) bs"
    and nf: "\<not> dims_all_fixed dims" and nz: "sizes_count sizes \<noteq> 0"
    and fxF: "dims_all_fixed dimsF" and mF: "sizes_match_dims sizes dimsF"
    and dp: "desc_ptr enc bs = Some p"
    and rdd: "mem_read mem p (gsz genv enc (CoreTy_Array elemTy dimsF)) = Some data"
    and ua: "U (CoreTy_Array elemTy dimsF) p (CV_Array al0 sizes elems) data (CV_Array al1 sizes1 elems1)"
  shows "U (CoreTy_Array elemTy dims) q1 (CV_Array al sizes elems) bs (CV_Array al2 sizes elems1)"
proof -
  let ?esz = "gsz genv enc elemTy" and ?D = "CoreTy_Array elemTy dims" and ?F = "CoreTy_Array elemTy dimsF"
  let ?n = "?esz * sizes_count sizes"
  note o = own_atD[OF own]
  note rd = o(1) and rep = o(2) and vo = o(3)
  from mem_read_Some_block[OF rd] obtain b1 off1 where q1: "q1 = MP_Addr b1 off1" by blast
  have nb1: "b1 \<notin> reach_blocks genv enc mem ?D (CV_Array al sizes elems) bs" by (rule o(4)[OF q1])
  from own_at_desc_data[OF rd rep vo nf nz fxF mF, of al0] obtain blk od data0 where
    dp0: "desc_ptr enc bs = Some (MP_Addr blk od)"
    and ownF: "own_at mem ?F (MP_Addr blk od) (CV_Array al0 sizes elems) data0"
    and re: "reach_blocks genv enc mem ?D (CV_Array al sizes elems) bs
             = insert blk (reach_blocks genv enc mem ?F (CV_Array al0 sizes elems) data0)"
    by blast
  have p: "p = MP_Addr blk od" using dp dp0 by simp
  note oF = own_atD[OF ownF]
  have sz: "sizes = dims_sizes dimsF" by (rule sizes_match_dims_fixed[OF mF fxF])
  have gs: "gsz genv enc ?F = ?n" using fxF sz by simp
  from desc_parts[OF rep nf nz] obtain blk' od' data1 where
    dp1: "desc_ptr enc bs = Some (MP_Addr blk' od')"
    and tk1: "take (enc_ptr_size enc) bs = encode_ptr enc (MP_Addr blk' od')"
    and dec1: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk' od')"
    and reg1: "data_region_ok mem (allocatable_dims dims) (MP_Addr blk' od') ?n data1"
    by blast
  from dp0 dp1 have e: "blk' = blk" "od' = od" by simp_all
  note tk = tk1[unfolded e] and dec = dec1[unfolded e] and reg = reg1[unfolded e]
  \<comment> \<open>the data of the node in ua are the data\<close>
  let ?RD = "reach_blocks genv enc mem ?D (CV_Array al sizes elems) bs"
  let ?RF = "reach_blocks genv enc mem ?F (CV_Array al0 sizes elems) data"
  from ua[unfolded upd_gen_def p] obtain data'' where
    ZL: "Z \<union> L \<subseteq> ?RF"
    and W: "nH = 0 \<or> bH \<in> ?RF
          \<or> (\<exists>off. MP_Addr blk od = MP_Addr bH off \<and> off \<le> offH \<and> offH + nH \<le> off + gsz genv enc ?F)"
    and rd'': "mem_read mem' (MP_Addr blk od) (gsz genv enc ?F) = Some data''"
    and rep'': "rep_val genv enc hmap mem' ?F (CV_Array al1 sizes1 elems1) data''"
    and imp: "X' \<inter> (?RF - L) = {} \<longrightarrow>
                reach_blocks genv enc mem' ?F (CV_Array al1 sizes1 elems1) data'' \<subseteq> (?RF - L) \<union> X'
                \<and> val_owned genv enc mem' ?F (CV_Array al1 sizes1 elems1) data''" by blast
  have d0: "data0 = data" using oF(1) rdd p by simp
  have s1: "sizes1 = sizes" using rep_val_FixedArray_E(1)[OF rep'' fxF] sz by simp
  note rep2 = rep''[unfolded s1] and imp2 = imp[unfolded s1]
  have nbF: "blk \<notin> ?RF" using oF(4)[OF refl] d0 by simp
  have reD: "?RD = insert blk ?RF" unfolding re d0 ..
  have ZLd: "Z \<union> L \<subseteq> ?RD" using ZL unfolding reD by blast
  have Wd: "nH = 0 \<or> bH \<in> ?RD" using W unfolding reD by auto
  have bne: "nH = 0 \<or> bH \<noteq> b1" using Wd nb1 by auto
  have nz1: "\<not> ptr_in Z q1" using ZLd nb1 unfolding q1 by auto
  \<comment> \<open>the descriptor is not written\<close>
  have rd1': "mem_read mem' q1 (gsz genv enc ?D) = Some bs"
    by (rule F1[OF rd _ nz1]) (use bne in \<open>auto simp: q1 ptr_regions_disjoint_def\<close>)
  have rdd'': "mem_read mem' (MP_Addr blk od) ?n = Some data''" using rd'' gs by simp
  note re' = reach_desc_fixed[OF nf fxF dec rdd'', of al2 elems1 al1]
  note oe' = owned_desc_fixed[OF nf fxF dec rdd'' nz, of al2 elems1 al1]
  have r12: "reach_blocks genv enc mem' ?D (CV_Array al2 sizes elems1) bs \<subseteq> (?RD - L) \<union> X'
             \<and> val_owned genv enc mem' ?D (CV_Array al2 sizes elems1) bs"
    if ap: "X' \<inter> (?RD - L) = {}"
  proof -
    have apF: "X' \<inter> (?RF - L) = {}" using ap unfolding reD by blast
    note re2 = conjunct1[OF imp2[rule_format, OF apF]] and ow2 = conjunct2[OF imp2[rule_format, OF apF]]
    have bL: "blk \<notin> L" using ZL nbF by blast
    have bX: "blk \<notin> X'" using ap bL unfolding reD by blast
    have r1: "reach_blocks genv enc mem' ?D (CV_Array al2 sizes elems1) bs \<subseteq> (?RD - L) \<union> X'"
      unfolding re' reD using re2 bL by blast
    have r2: "val_owned genv enc mem' ?D (CV_Array al2 sizes elems1) bs"
      unfolding oe' using re2 nbF bX ow2 by blast
    show ?thesis using r1 r2 by (rule conjI)
  qed
  \<comment> \<open>the descriptor represents the new value\<close>
  from rep_val_Desc_E[OF rep nf] obtain p0 where
    D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
       "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
       "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
       "take (enc_ptr_size enc) bs = encode_ptr enc p0"
    and empty: "sizes_count sizes = 0 \<Longrightarrow> p0 = MP_Null"
    and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p0
                       (?esz * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
    by blast
  note EF = rep_val_FixedArray_E[OF rep2 fxF]
  have reg': "data_region_ok mem' (allocatable_dims dims) (MP_Addr blk od) ?n data''"
  proof (cases "allocatable_dims dims")
    case False
    then show ?thesis using rdd'' by (simp add: data_region_ok_def)
  next
    case True
    with reg have od: "od = 0" and lk: "fmlookup (MM_Blocks mem) blk = Some data1"
      and rd1: "mem_read mem (MP_Addr blk od) ?n = Some data1"
      by (auto simp: data_region_ok_def)
    from F3[OF lk] obtain dd' where lk': "fmlookup (MM_Blocks mem') blk = Some dd'"
      and len': "length dd' = length data1" by blast
    have "length data1 = ?n" by (rule mem_read_len[OF rd1])
    with rdd'' lk' len' have "data'' = dd'" unfolding od by (simp add: mem_read_def)
    then show ?thesis using rdd'' lk' od by (simp add: data_region_ok_def)
  qed
  have r3: "rep_val genv enc hmap mem' ?D (CV_Array al2 sizes elems1) bs"
  proof (rule rep_val_Desc_I[OF nf D(1) EF(2) D(3) D(4) D(5) D(6) D(7) tk])
    assume "sizes_count sizes = 0"
    with nz show "MP_Addr blk od = MP_Null" by simp
  next
    show "\<exists>data. data_region_ok mem' (allocatable_dims dims) (MP_Addr blk od) ?n data
            \<and> (\<forall>idx v. fmlookup elems1 idx = Some v \<longrightarrow>
                   rep_val genv enc hmap mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
      using reg' EF(4) by blast
  qed
  show ?thesis unfolding upd_gen_def using ZLd Wd rd1' r3 r12 by blast
qed


section \<open>The update along a path\<close>

(* The leaf is at the place q of the path: the changed range is its bytes,
   which after the change represent the new value v', a value that owns
   what it reaches, inside X'. The old leaf vo, with the bytes bso, reached
   Z and L. Then the node of the start of the path is updated: its bytes
   represent the value that Core's update gives. *)
theorem place_update_node:
  assumes q: "q = MP_Addr bH offH" and n: "nH = gsz genv enc ty'" and ct: "is_complete_type ty'"
    and rd': "mem_read mem' q (gsz genv enc ty') = Some bs'" and rep': "rep_val genv enc hmap mem' ty' v' bs'"
    and re': "reach_blocks genv enc mem' ty' v' bs' \<subseteq> X'" and ow': "val_owned genv enc mem' ty' v' bs'"
    and rdo: "mem_read mem q (gsz genv enc ty') = Some bso"
    and zl: "Z \<union> L \<subseteq> reach_blocks genv enc mem ty' vo bso"
  shows "node mem ty1 q1 v1 tyN qN bsN \<Longrightarrow> place_of G genv enc mem ty1 q1 rest q
         \<Longrightarrow> type_at_path genv ty1 rest = Some ty' \<Longrightarrow> update_value_at_path v1 rest v' = Inr w1
         \<Longrightarrow> get_value_at_path v1 rest = Inr vo
         \<Longrightarrow> U tyN qN v1 bsN w1 \<and> own_at mem ty' q vo bso"
proof (induction rest arbitrary: ty1 q1 v1 tyN qN bsN w1)
  case Nil
  from Nil.prems(2) have q1: "q = q1" by simp
  from Nil.prems(3) have ty1: "ty1 = ty'" by simp
  from Nil.prems(4) have w1: "w1 = v'" by simp
  from Nil.prems(5) have vo: "vo = v1" by simp
  have "tyN = ty' \<and> qN = q"
  proof -
    from Nil.prems(1)[unfolded node_def ty1] have
      "(solid ty' \<and> tyN = ty' \<and> qN = q1)
       \<or> (\<exists>elemTy dims. ty' = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims)"
      by blast
    moreover have "\<not> (\<exists>elemTy dims. ty' = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims)"
      using ct pu_no_unknown_fixed by auto
    ultimately show ?thesis using q1 by blast
  qed
  then have tyN: "tyN = ty'" and qN: "qN = q" by blast+
  from own_atD(1)[OF conjunct1[OF Nil.prems(1)[unfolded node_def]], unfolded tyN qN] rdo
  have bsN: "bsN = bso" by simp
  have ol: "own_at mem ty' q vo bso"
    using conjunct1[OF Nil.prems(1)[unfolded node_def]] unfolding tyN qN bsN vo .
  show ?case unfolding w1 tyN qN bsN vo[symmetric]
    by (rule conjI[OF upd_at_leaf[OF q n rd' rep' re' ow' zl] ol])
next
  case (Cons s rest)
  from Cons.prems(2) obtain qa tya where sp0: "step_place G genv enc mem ty1 q1 s qa"
    and t1: "type_at_path genv ty1 [s] = Some tya" and po: "place_of G genv enc mem tya qa rest q" by auto
  have tpa: "type_at_path genv tya rest = Some ty'"
    using Cons.prems(3) unfolding type_at_path_Cons1_Some[OF t1] .
  from Cons.prems(4)[unfolded update_value_at_path_Cons] obtain va wa where
    sg: "step_get v1 s = Some va" and u: "update_value_at_path va rest v' = Inr wa"
    and sp: "step_put v1 s wa = Some w1" by blast
  from Cons.prems(5)[unfolded get_value_at_path_Cons] sg have gva: "get_value_at_path va rest = Inr vo" by auto
  note own = conjunct1[OF Cons.prems(1)[unfolded node_def]]
  note IHc = Cons.IH[OF _ po tpa u gva]
  have IH: "U tyN' qN' va bsN' wa" if "node mem tya qa va tyN' qN' bsN'" for tyN' qN' bsN'
    by (rule conjunct1[OF IHc[OF that]])
  have IHo: "own_at mem ty' q vo bso" if "node mem tya qa va tyN' qN' bsN'" for tyN' qN' bsN'
    by (rule conjunct2[OF IHc[OF that]])
  from Cons.prems(1)[unfolded node_def] consider
     (real) "solid ty1" "tyN = ty1" "qN = q1"
   | (view) elemTy dims dimsN bs where "ty1 = CoreTy_Array elemTy dims" "\<not> dims_all_fixed dims"
        "\<not> allocatable_dims dims" "is_complete_type elemTy" "tyN = CoreTy_Array elemTy dimsN"
        "dims_all_fixed dimsN" "dims_count dimsN \<noteq> 0"
        "mem_read mem q1 (gsz genv enc ty1) = Some bs" "rep_val genv enc hmap mem ty1 v1 bs"
        "desc_ptr enc bs = Some qN"
    by blast
  then show ?case
  proof cases
    case real
    note own1 = own[unfolded real(2,3)]
    note o1 = own_atD[OF own1]
    show ?thesis
    proof (cases "\<exists>elemTy dims dims'. ty1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'")
      case True
      then obtain elemTy dims dims' where ty1: "ty1 = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayCast dims'"
        by blast
      from sg[unfolded s] obtain al sizes elems where v1: "v1 = CV_Array al sizes elems" by (cases v1) auto
      from sg[unfolded s v1] have match: "sizes_match_dims sizes dims'"
        and va: "va = CV_Array (allocatable_dims dims') sizes elems" by (auto split: if_splits)
      from t1[unfolded ty1 s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
        and tya: "tya = CoreTy_Array elemTy dims'" by (auto split: if_splits)
      from sp[unfolded s v1] obtain al1 elems1 where wa: "wa = CV_Array al1 sizes elems1"
        and w1: "w1 = CV_Array al sizes elems1" using match by (auto split: CoreValue.splits if_splits)
      note spc = sp0[unfolded ty1 s step_place_cast]
      note sa = solid_array[OF real(1)[unfolded ty1]]
      note ownA = own1[unfolded ty1 v1] and oA = o1[unfolded ty1 v1]
      let ?D = "CoreTy_Array elemTy dims" and ?D' = "CoreTy_Array elemTy dims'"
      show ?thesis
      proof (cases "dims_all_fixed dims' = dims_all_fixed dims \<and> allocatable_dims dims' = allocatable_dims dims")
        case R: True
        \<comment> \<open>the same bytes at an array type of the same kind\<close>
        from spc R have qa: "qa = q1" by simp
        have sol: "solid ?D'"
        proof (cases "dims_all_fixed dims'")
          case True
          then show ?thesis by (rule solid_fixed[OF _ sa(1)])
        next
          case False
          with R sa(2) have "allocatable_dims dims'" by auto
          then show ?thesis by (rule solid_alloc[OF _ sa(1)])
        qed
        have ownC: "own_at mem ?D' q1 (CV_Array (allocatable_dims dims') sizes elems) bsN"
          by (rule own_at_retype[OF ownA match conjunct1[OF R] alloc])
        have nd: "node mem tya qa va tya qa bsN" unfolding tya qa va by (rule node_solid[OF sol ownC])
        note ua = IH[OF nd, unfolded tya qa va wa]
        show ?thesis unfolding real(2,3) ty1 v1 w1
          by (rule conjI[OF upd_gen_retype[OF oA(2) match conjunct1[OF R] conjunct2[OF R] ua] IHo[OF nd]])
      next
        case nR: False
        have na': "\<not> allocatable_dims dims'"
        proof
          assume a: "allocatable_dims dims'"
          with alloc have "allocatable_dims dims" by blast
          with a pu_alloc_not_fixed nR show False by blast
        qed
        show ?thesis
        proof (cases "sizes_count sizes = 0")
          case z: True
          \<comment> \<open>no elements: nothing is written, and the array is as it was\<close>
          have fd: "fmdom elems = fset_of_list (all_indices sizes)" using oA(2) by simp
          have noel: "fmlookup elems idx = None" for idx by (rule no_elems_of_count_0[OF fd z])
          note Z = zero_update[OF z noel ct rep' tpa[unfolded tya] na' match u[unfolded va]]
          from Z wa have e1: "elems1 = fmempty" by auto
          have e0: "elems = fmempty" by (intro fmap_ext) (simp add: noel)
          have nz0: "nH = 0" using Z n by simp
          from zero_get[OF noel ct tpa[unfolded tya] na' match gva[unfolded va]] obtain al0 dimsF where
            voe: "vo = CV_Array al0 sizes elems" and ty'e: "ty' = CoreTy_Array elemTy dimsF"
            and fxF: "dims_all_fixed dimsF" and mF: "sizes_match_dims sizes dimsF" by blast
          have re0: "reach_blocks genv enc mem ty' vo bso = {}" unfolding voe ty'e using fxF noel by simp
          with zl have zz: "Z = {}" and ll: "L = {}" by blast+
          have szF: "sizes = dims_sizes dimsF" by (rule sizes_match_dims_fixed[OF mF fxF])
          have "length bso = gsz genv enc ty'" by (rule mem_read_len[OF rdo])
          then have lno: "length bso = gsz genv enc elemTy * sizes_count sizes" unfolding ty'e using fxF szF by simp
          have repo: "rep_val genv enc hmap mem ty' vo bso" unfolding voe ty'e
            by (rule rep_val_FixedArray_I[OF fxF mF fd lno]) (simp add: noel)
          have ol: "own_at mem ty' q vo bso"
            by (rule own_atI[OF rdo repo reach_empty_owned[OF re0]]) (simp add: re0)
          have "w1 = v1" unfolding w1 v1 e1 e0 ..
          then show ?thesis unfolding real(2,3) using upd_at_same[OF nz0 zz ll own1] ol by simp
        next
          case nz: False
          show ?thesis
          proof (cases "dims_all_fixed dims")
            case fx: True
            \<comment> \<open>a view of the fixed array: the node stays\<close>
            have nfx': "\<not> dims_all_fixed dims'" using nR fx na' dims_all_fixed_not_allocatable[OF fx] by auto
            from spc fx nfx' have view: "view_desc genv enc mem elemTy dims (length dims') q1 qa"
              and in1: "ptr_in G q1" by auto
            from step_place_sound_cast_view[OF venc oA(2) oA(1) fx nfx' match alloc view in1, of "allocatable_dims dims'"]
            obtain bsd where rdd: "mem_read mem qa (gsz genv enc ?D') = Some bsd"
              and repd: "rep_val genv enc hmap mem ?D' (CV_Array (allocatable_dims dims') sizes elems) bsd" by blast
            have sz: "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF oA(2) fx])
            have cnt: "dims_count dims \<noteq> 0" using nz unfolding sz by simp
            have gs: "gsz genv enc ?D' = desc_size (enc_ptr_size enc) (length dims')" using nfx' by simp
            from view[unfolded view_desc_def] rdd[unfolded gs] cnt
            have tk: "take (enc_ptr_size enc) bsd = encode_ptr enc q1" by auto
            have dp: "desc_ptr enc bsd = Some q1" by (rule desc_ptr_of_take[OF venc tk])
            have nd: "node mem tya qa va ?D q1 bsN" unfolding tya va
              by (rule node_view[OF nfx' na' sa(1) fx cnt iffD1[OF own_at_flag ownA] rdd repd dp])
            note ua = IH[OF nd, unfolded va wa]
            show ?thesis unfolding real(2,3) ty1 v1 w1 by (rule conjI[OF iffD1[OF upd_gen_flag ua] IHo[OF nd]])
          next
            case nfx: False
            \<comment> \<open>a descriptor that owns its data: the node is the fixed array of the data\<close>
            define dimsF where "dimsF = (if dims_all_fixed dims' then dims' else map CoreDim_Fixed sizes)"
            have fxF: "dims_all_fixed dimsF" and mF: "sizes_match_dims sizes dimsF"
              unfolding dimsF_def using match pu_fixed_of_sizes[of sizes] pu_match_of_sizes[of sizes] by auto
            from own_at_desc_data[OF oA(1) oA(2) oA(3) nfx nz fxF mF, of "allocatable_dims dims'"]
            obtain blk od data where dp: "desc_ptr enc bsN = Some (MP_Addr blk od)"
              and ownF: "own_at mem (CoreTy_Array elemTy dimsF) (MP_Addr blk od)
                           (CV_Array (allocatable_dims dims') sizes elems) data"
              by blast
            have szF: "sizes = dims_sizes dimsF" by (rule sizes_match_dims_fixed[OF mF fxF])
            have cntF: "dims_count dimsF \<noteq> 0" using nz unfolding szF by simp
            have nd: "node mem tya qa va (CoreTy_Array elemTy dimsF) (MP_Addr blk od) data"
            proof (cases "dims_all_fixed dims'")
              case fx': True
              then have dF: "dimsF = dims'" by (simp add: dimsF_def)
              have dc: "dims_count dims' \<noteq> 0" using cntF dF by simp
              from spc nfx fx' dc obtain bs0 where
                r0: "mem_read mem q1 (desc_size (enc_ptr_size enc) (length dims)) = Some bs0"
                and tk: "take (enc_ptr_size enc) bs0 = encode_ptr enc qa" by auto
              have "bs0 = bsN" using r0 oA(1) nfx by simp
              with tk have "desc_ptr enc bsN = Some qa" using desc_ptr_of_take[OF venc] by simp
              with dp have qa: "qa = MP_Addr blk od" by simp
              have "node mem (CoreTy_Array elemTy dimsF) (MP_Addr blk od) (CV_Array (allocatable_dims dims') sizes elems)
                      (CoreTy_Array elemTy dimsF) (MP_Addr blk od) data"
                by (rule node_solid[OF solid_fixed[OF fxF sa(1)] ownF])
              then show ?thesis unfolding tya qa va dF .
            next
              case nfx': False
              from spc nfx nfx' have qa: "qa = q1" by simp
              have cat: "dims_all_fixed dims' = dims_all_fixed dims" using nfx nfx' by simp
              note S = step_place_sound_cast_same[OF venc oA(2) match cat alloc, of "allocatable_dims dims'"]
              have rdv: "mem_read mem q1 (gsz genv enc ?D') = Some bsN"
                unfolding conjunct1[OF conjunct2[OF S]] by (rule oA(1))
              show ?thesis unfolding tya qa va
                by (rule node_view[OF nfx' na' sa(1) fxF cntF ownF rdv conjunct1[OF S] dp])
            qed
            note ua = IH[OF nd, unfolded va wa]
            have rdd: "mem_read mem (MP_Addr blk od) (gsz genv enc (CoreTy_Array elemTy dimsF)) = Some data"
              by (rule own_atD(1)[OF ownF])
            show ?thesis unfolding real(2,3) ty1 v1 w1
              by (rule conjI[OF upd_at_desc[OF ownA nfx nz fxF mF dp rdd ua] IHo[OF nd]])
          qed
        qed
      qed
    next
      case False
      from sp0[unfolded step_place_other[OF False]] obtain bs1 tyx bsa l where
        rd1: "mem_read mem q1 (gsz genv enc ty1) = Some bs1"
        and st0: "path_step genv enc mem ty1 bs1 s = Some (tyx, bsa, l)" and qa: "qa = loc_ptr q1 l" by blast
      have "bs1 = bsN" using rd1 o1(1) by simp
      note st1 = st0[unfolded this]
      have tyx: "tyx = tya" using path_step_type[OF st1, of "[]"] t1 by simp
      note st = st1[unfolded tyx]
      have nocast: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
      proof (intro allI notI)
        fix dims assume "s = LVPath_ArrayCast dims"
        with st False show False by (cases ty1) auto
      qed
      show ?thesis
      proof (cases l)
        case (PL_Here o1x)
        \<comment> \<open>a field, the payload, an element of a fixed array\<close>
        have c1: "is_complete_type ty1"
        proof (rule ccontr)
          assume "\<not> is_complete_type ty1"
          with real(1) obtain elemTy dims where "ty1 = CoreTy_Array elemTy dims" and "allocatable_dims dims"
            unfolding solid_def by blast
          with st PL_Here pu_alloc_not_fixed[of dims] nocast show False
            by (cases s) (auto split: option.splits if_splits)
        qed
        have ca: "is_complete_type tya"
          by (rule type_at_step_complete[OF c1 t1 nocast])
        have ownC: "own_at mem tya (ptr_off q1 o1x) va bsa" by (rule own_at_step[OF own1 st[unfolded PL_Here] sg])
        have nd: "node mem tya qa va tya qa bsa" unfolding qa PL_Here loc_ptr.simps
          by (rule node_solid[OF solid_complete[OF ca] ownC])
        note ua = IH[OF nd, unfolded qa PL_Here loc_ptr.simps]
        show ?thesis unfolding real(2,3)
          by (rule conjI[OF upd_at_inplace[OF own1 st[unfolded PL_Here] sg sp nocast ua] IHo[OF nd]])
      next
        case (PL_Mem pm)
        \<comment> \<open>an element of a descriptor that owns its data: through the fixed array of the data\<close>
        from st PL_Mem obtain elemTy dims idx where ty1: "ty1 = CoreTy_Array elemTy dims"
          and s: "s = LVPath_ArrayProj idx" and nf: "\<not> dims_all_fixed dims"
          by (cases ty1; cases s) (auto split: option.splits if_splits)
        from sg[unfolded s] obtain al sizes elems where v1: "v1 = CV_Array al sizes elems" by (cases v1) auto
        from sg[unfolded s v1] have lk: "fmlookup elems idx = Some va" by simp
        from sp[unfolded s v1] lk have w1: "w1 = CV_Array al sizes (fmupd idx wa elems)" by simp
        note oA = o1[unfolded ty1 v1] and ownA = own1[unfolded ty1 v1]
        note sa = solid_array[OF real(1)[unfolded ty1]]
        let ?esz = "gsz genv enc elemTy"
        let ?eo = "elem_offset ?esz sizes idx"
        have fd: "fmdom elems = fset_of_list (all_indices sizes)" using oA(2) by simp
        have inb: "index_in_bounds sizes idx" using lk fd by (metis fmdomI fset_of_list_elem in_all_indices_iff)
        have nz: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb] by simp
        define dimsF where "dimsF = map CoreDim_Fixed sizes"
        have fxF: "dims_all_fixed dimsF" and mF: "sizes_match_dims sizes dimsF"
          unfolding dimsF_def by (rule pu_fixed_of_sizes, rule pu_match_of_sizes)
        from own_at_desc_data[OF oA(1) oA(2) oA(3) nf nz fxF mF, of al] obtain blk od data where
          dp: "desc_ptr enc bsN = Some (MP_Addr blk od)"
          and ownF: "own_at mem (CoreTy_Array elemTy dimsF) (MP_Addr blk od) (CV_Array al sizes elems) data"
          by blast
        from desc_parts[OF oA(2) nf nz] obtain blk' od' data' where
          szs: "desc_sizes enc (length dims) bsN = Some sizes" by blast
        from st[unfolded ty1 s PL_Mem] nf dp szs inb have tya: "tya = elemTy"
          and pm: "pm = ptr_off (MP_Addr blk od) ?eo"
          by (auto split: option.splits if_splits)
        note stF = fixed_elem_step[OF own_atD(2)[OF ownF] fxF lk]
        have sgF: "step_get (CV_Array al sizes elems) (LVPath_ArrayProj idx) = Some va" using lk by simp
        have spF: "step_put (CV_Array al sizes elems) (LVPath_ArrayProj idx) wa
                   = Some (CV_Array al sizes (fmupd idx wa elems))" using lk by simp
        have ownC: "own_at mem elemTy (ptr_off (MP_Addr blk od) ?eo) va (slice ?eo ?esz data)"
          by (rule own_at_step[OF ownF stF sgF])
        have nd: "node mem tya qa va elemTy (ptr_off (MP_Addr blk od) ?eo) (slice ?eo ?esz data)"
          unfolding qa PL_Mem pm tya loc_ptr.simps by (rule node_solid[OF solid_complete[OF sa(1)] ownC])
        note ua = IH[OF nd]
        have uaF: "U (CoreTy_Array elemTy dimsF) (MP_Addr blk od) (CV_Array al sizes elems) data
                     (CV_Array al sizes (fmupd idx wa elems))"
          by (rule upd_at_inplace[OF ownF stF sgF spF _ ua]) simp
        have rdd: "mem_read mem (MP_Addr blk od) (gsz genv enc (CoreTy_Array elemTy dimsF)) = Some data"
          by (rule own_atD(1)[OF ownF])
        show ?thesis unfolding real(2,3) ty1 v1 w1
          by (rule conjI[OF upd_at_desc[OF ownA nf nz fxF mF dp rdd uaF] IHo[OF nd]])
      qed
    qed
  next
    case (view elemTy dims dimsN bs)
    note ty1 = view(1) and nf = view(2) and na = view(3) and ce = view(4) and tyN = view(5)
      and fxN = view(6) and cntN = view(7) and rdv = view(8) and repv = view(9) and dpN = view(10)
    from repv[unfolded ty1] obtain al sizes elems where v1: "v1 = CV_Array al sizes elems" by (cases v1) simp_all
    note ownN = own[unfolded tyN v1]
    note oN = own_atD[OF ownN]
    have szN: "sizes = dims_sizes dimsN" by (rule rep_val_FixedArray_E(1)[OF oN(2) fxN])
    have nz: "sizes_count sizes \<noteq> 0" using cntN unfolding szN by simp
    note repD = repv[unfolded ty1 v1] and rdD = rdv[unfolded ty1]
    let ?esz = "gsz genv enc elemTy"
    show ?thesis
    proof (cases "\<exists>dims'. s = LVPath_ArrayCast dims'")
      case True
      then obtain dims' where s: "s = LVPath_ArrayCast dims'" by blast
      from sg[unfolded s v1] have match: "sizes_match_dims sizes dims'"
        and va: "va = CV_Array (allocatable_dims dims') sizes elems" by (auto split: if_splits)
      from t1[unfolded ty1 s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
        and tya: "tya = CoreTy_Array elemTy dims'" by (auto split: if_splits)
      from sp[unfolded s v1] obtain al1 elems1 where wa: "wa = CV_Array al1 sizes elems1"
        and w1: "w1 = CV_Array al sizes elems1" using match by (auto split: CoreValue.splits if_splits)
      from alloc na have na': "\<not> allocatable_dims dims'" by blast
      note spc = sp0[unfolded ty1 s step_place_cast]
      have nd: "node mem tya qa va (CoreTy_Array elemTy dimsN) qN bsN"
      proof (cases "dims_all_fixed dims'")
        case fx': True
        \<comment> \<open>back to the fixed array\<close>
        have sz': "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF match fx'])
        have dd: "dims' = dimsN" by (rule pu_fixed_dims_eq[OF fx' fxN]) (use sz' szN in simp)
        have dc: "dims_count dims' \<noteq> 0" using cntN dd by simp
        from spc nf fx' dc obtain bs0 where
          r0: "mem_read mem q1 (desc_size (enc_ptr_size enc) (length dims)) = Some bs0"
          and tk: "take (enc_ptr_size enc) bs0 = encode_ptr enc qa" by auto
        have "bs0 = bs" using r0 rdD nf by simp
        with tk have "desc_ptr enc bs = Some qa" using desc_ptr_of_take[OF venc] by simp
        with dpN have qa: "qa = qN" by simp
        have "node mem (CoreTy_Array elemTy dimsN) qN (CV_Array (allocatable_dims dimsN) sizes elems)
                (CoreTy_Array elemTy dimsN) qN bsN"
          by (rule node_solid[OF solid_fixed[OF fxN ce] iffD1[OF own_at_flag ownN]])
        then show ?thesis unfolding tya qa va dd .
      next
        case nfx': False
        \<comment> \<open>another view of the same data\<close>
        from spc nf nfx' have qa: "qa = q1" by simp
        have cat: "dims_all_fixed dims' = dims_all_fixed dims" using nf nfx' by simp
        note S = step_place_sound_cast_same[OF venc repD match cat alloc, of "allocatable_dims dims'"]
        have rdv': "mem_read mem q1 (gsz genv enc (CoreTy_Array elemTy dims')) = Some bs"
          unfolding conjunct1[OF conjunct2[OF S]] by (rule rdD)
        show ?thesis unfolding tya qa va
          by (rule node_view[OF nfx' na' ce fxN cntN iffD1[OF own_at_flag ownN] rdv' conjunct1[OF S] dpN])
      qed
      note ua = IH[OF nd, unfolded va wa]
      show ?thesis unfolding tyN v1 w1 by (rule conjI[OF iffD1[OF upd_gen_flag ua] IHo[OF nd]])
    next
      case False
      \<comment> \<open>an element: of the fixed array of the data\<close>
      have nc: "\<not> (\<exists>elemTy dims dims'. ty1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims')"
        using False by blast
      from sp0[unfolded step_place_other[OF nc]] obtain bs1 tyx bsa l where
        rd1: "mem_read mem q1 (gsz genv enc ty1) = Some bs1"
        and st0: "path_step genv enc mem ty1 bs1 s = Some (tyx, bsa, l)" and qa: "qa = loc_ptr q1 l" by blast
      have "bs1 = bs" using rd1 rdv by simp
      note st = st0[unfolded this ty1]
      from st False obtain idx where s: "s = LVPath_ArrayProj idx" by (cases s) auto
      from sg[unfolded s v1] have lk: "fmlookup elems idx = Some va" by simp
      from sp[unfolded s v1] lk have w1: "w1 = CV_Array al sizes (fmupd idx wa elems)" by simp
      let ?eo = "elem_offset ?esz sizes idx"
      from desc_parts[OF repD nf nz] obtain blk od data0 where
        dp0: "desc_ptr enc bs = Some (MP_Addr blk od)"
        and szs: "desc_sizes enc (length dims) bs = Some sizes" by blast
      from dp0 dpN have qN: "qN = MP_Addr blk od" by simp
      have fd: "fmdom elems = fset_of_list (all_indices sizes)" using oN(2) by simp
      have inb: "index_in_bounds sizes idx" using lk fd by (metis fmdomI fset_of_list_elem in_all_indices_iff)
      from st[unfolded s] nf dp0 szs inb have l: "l = PL_Mem (ptr_off (MP_Addr blk od) ?eo)"
        by (auto split: option.splits if_splits)
      have tya: "tya = elemTy" using t1[unfolded ty1 s] by simp
      note stF = fixed_elem_step[OF oN(2) fxN lk]
      have sgF: "step_get (CV_Array al sizes elems) (LVPath_ArrayProj idx) = Some va" using lk by simp
      have spF: "step_put (CV_Array al sizes elems) (LVPath_ArrayProj idx) wa
                 = Some (CV_Array al sizes (fmupd idx wa elems))" using lk by simp
      have ownC: "own_at mem elemTy (ptr_off qN ?eo) va (slice ?eo ?esz bsN)"
        by (rule own_at_step[OF ownN stF sgF])
      have nd: "node mem tya qa va elemTy (ptr_off qN ?eo) (slice ?eo ?esz bsN)"
        unfolding qa l tya loc_ptr.simps qN[symmetric] by (rule node_solid[OF solid_complete[OF ce] ownC])
      note ua = IH[OF nd]
      show ?thesis unfolding tyN v1 w1 by (rule conjI[OF upd_at_inplace[OF ownN stF sgF spF _ ua] IHo[OF nd]]) simp
    qed
  qed
qed

end


section \<open>A write\<close>

(* One mem_write is a change of the memory in one byte range. A write of no
   bytes changes nothing. *)

lemma write_empty:
  assumes "mem_write mem0 p [] = Some mem1"
  shows "mem1 = mem0"
proof -
  from assms obtain b off bs where lk: "fmlookup (MM_Blocks mem0) b = Some bs"
    and m1: "mem1 = mem0 \<lparr> MM_Blocks := fmupd b (take off bs @ drop off bs) (MM_Blocks mem0) \<rparr>"
    by (auto simp: mem_write_def split: MPtr.splits option.splits if_splits)
  have "fmupd b bs (MM_Blocks mem0) = MM_Blocks mem0" by (rule fmap_ext) (use lk in auto)
  then show ?thesis unfolding m1 by simp
qed

lemma write_read_apart:
  assumes wr: "mem_write mem0 (MP_Addr b off) new = Some mem1"
    and rd: "mem_read mem0 qu n = Some bsu"
    and dj: "length new = 0 \<or> ptr_regions_disjoint (qu, n) (MP_Addr b off, length new)"
  shows "mem_read mem1 qu n = Some bsu"
proof (cases "new = []")
  case True
  have "mem1 = mem0" by (rule write_empty[OF wr[unfolded True]])
  with rd show ?thesis by simp
next
  case False
  with dj have dj': "ptr_regions_disjoint (qu, n) (MP_Addr b off, length new)" by simp
  from rd obtain qb qoff where q: "qu = MP_Addr qb qoff" by (cases qu) (auto simp: mem_read_def)
  have "ranges_agree mem0 mem1 {(qu, n)}" by (rule mem_write_ranges_agree[OF wr]) (use dj' in simp)
  from ranges_agree_read[OF this[unfolded q] _ rd[unfolded q]] show ?thesis unfolding q by simp
qed

lemma write_blocks_agree:
  assumes wr: "mem_write mem0 (MP_Addr b off) new = Some mem1" and nb: "length new = 0 \<or> b \<notin> S"
  shows "blocks_agree mem0 mem1 S"
proof (cases "new = []")
  case True
  have "mem1 = mem0" by (rule write_empty[OF wr[unfolded True]])
  then show ?thesis by (simp add: blocks_agree_def)
next
  case False
  with nb have "b \<notin> S" by simp
  then show ?thesis by (rule mem_write_agree_other[OF wr])
qed

(* The flag of the new value is not read either. *)
lemma upd_at_flag_eq:
  assumes "flag_eq w2 w1" and "upd_at mem0 mem1 b0 off0 n0 ty q v bs w1"
  shows "upd_at mem0 mem1 b0 off0 n0 ty q v bs w2"
proof -
  from assms(1)[unfolded flag_eq_def] show ?thesis
  proof (elim disjE exE conjE)
    assume "w2 = w1"
    with assms(2) show ?thesis by simp
  next
    fix al al' sz el assume "w2 = CV_Array al sz el" "w1 = CV_Array al' sz el"
    with assms(2) show ?thesis unfolding upd_at_def by simp
  qed
qed

lemma upd_gen_flag_eq:
  assumes "flag_eq w2 w1" and "upd_gen mem0 mem1 b0 off0 n0 Z L X' ty q v bs w1"
  shows "upd_gen mem0 mem1 b0 off0 n0 Z L X' ty q v bs w2"
proof -
  from assms(1)[unfolded flag_eq_def] show ?thesis
  proof (elim disjE exE conjE)
    assume "w2 = w1"
    with assms(2) show ?thesis by simp
  next
    fix al al' sz el assume "w2 = CV_Array al sz el" "w1 = CV_Array al' sz el"
    with assms(2) show ?thesis unfolding upd_gen_def by simp
  qed
qed

(* With a new leaf that reaches no block, the general form gives the plain
   one. *)
lemma upd_gen_plain:
  assumes "upd_gen mem0 mem1 b0 off0 n0 Z L {} ty q v bs w"
  shows "upd_at mem0 mem1 b0 off0 n0 ty q v bs w"
  using assms unfolding upd_gen_def upd_at_def by blast

(* place_update_node for a write: the bytes bs' of the value v', which
   reaches no block, are written at a place of the path. *)
theorem place_update_write:
  assumes wr: "mem_write mem0 (MP_Addr b off) bs' = Some mem1"
    and ct: "is_complete_type ty'" and rep': "rep_val genv enc hmap mem0 ty' v' bs'"
    and re': "reach_blocks genv enc mem0 ty' v' bs' = {}"
    and nd: "node mem0 ty1 q1 v1 tyN qN bsN" and po: "place_of G genv enc mem0 ty1 q1 rest (MP_Addr b off)"
    and tp: "type_at_path genv ty1 rest = Some ty'" and upd: "update_value_at_path v1 rest v' = Inr w1"
  shows "upd_at mem0 mem1 b off (length bs') tyN qN v1 bsN w1"
proof -
  have len: "length bs' = gsz genv enc ty'" by (rule rep_val_length[OF venc rep'])
  have rd': "mem_read mem1 (MP_Addr b off) (gsz genv enc ty') = Some bs'"
    unfolding len[symmetric] by (rule mem_read_mem_write[OF wr])
  have ag: "blocks_agree mem0 mem1 (reach_blocks genv enc mem0 ty' v' bs')"
    unfolding re' by (simp add: blocks_agree_def)
  have rep1: "rep_val genv enc hmap mem1 ty' v' bs'" by (rule rep_val_frame[OF venc rep' ag])
  have re1: "reach_blocks genv enc mem1 ty' v' bs' = {}" using reach_blocks_agree[OF ag] re' by simp
  have ow1: "val_owned genv enc mem1 ty' v' bs'" by (rule reach_empty_owned[OF re1])
  from wr obtain bso where rdo: "mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso"
    unfolding len[symmetric] by (auto simp: mem_write_def mem_read_def split: option.splits if_splits)
  from update_get_prefix[of v1 rest "[]" v' w1] upd obtain vo where go: "get_value_at_path v1 rest = Inr vo"
    by auto
  show ?thesis unfolding upd_at_gen
  proof (rule conjunct1[OF place_update_node[where mem = mem0 and mem' = mem1 and bH = b and offH = off and nH = "length bs'"
             and Z = "{}" and L = "{}" and X' = "{}" and vo = vo and bso = bso,
           OF _ _ _ refl len ct rd' rep1 _ ow1 rdo _ nd po tp upd go]])
    fix qu n bsu assume "mem_read mem0 qu n = Some bsu"
      and "length bs' = 0 \<or> ptr_regions_disjoint (qu, n) (MP_Addr b off, length bs')"
    then show "mem_read mem1 qu n = Some bsu" by (rule write_read_apart[OF wr])
  next
    fix S assume "length bs' = 0 \<or> b \<notin> S"
    then show "blocks_agree mem0 mem1 S" by (rule write_blocks_agree[OF wr])
  next
    fix b1 dd assume "fmlookup (MM_Blocks mem0) b1 = Some dd"
    then show "\<exists>dd'. fmlookup (MM_Blocks mem1) b1 = Some dd' \<and> length dd' = length dd"
      by (rule mem_write_block_length_any[OF wr])
  next
    show "reach_blocks genv enc mem1 ty' v' bs' \<subseteq> {}" using re1 by simp
  next
    show "{} \<union> {} \<subseteq> reach_blocks genv enc mem0 ty' vo bso" by simp
  qed
qed


(* place_update_node for a write of the bytes of a value that owns the
   blocks it reaches: X' is what it reaches, L is what the old value at the
   place reached. The block that is written is not one of X'. *)
theorem place_update_own:
  assumes wr: "mem_write mem0 (MP_Addr b off) bs' = Some mem1"
    and ct: "is_complete_type ty'" and rep': "rep_val genv enc hmap mem0 ty' v' bs'"
    and ow': "val_owned genv enc mem0 ty' v' bs'"
    and nb: "bs' = [] \<or> b \<notin> reach_blocks genv enc mem0 ty' v' bs'"
    and nd: "node mem0 ty1 q1 v1 tyN qN bsN" and po: "place_of G genv enc mem0 ty1 q1 rest (MP_Addr b off)"
    and tp: "type_at_path genv ty1 rest = Some ty'" and upd: "update_value_at_path v1 rest v' = Inr w1"
    and go: "get_value_at_path v1 rest = Inr vo"
    and rdo: "mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso"
  shows "upd_gen mem0 mem1 b off (length bs') {} (reach_blocks genv enc mem0 ty' vo bso)
           (reach_blocks genv enc mem0 ty' v' bs') tyN qN v1 bsN w1"
proof -
  have len: "length bs' = gsz genv enc ty'" by (rule rep_val_length[OF venc rep'])
  have rd': "mem_read mem1 (MP_Addr b off) (gsz genv enc ty') = Some bs'"
    unfolding len[symmetric] by (rule mem_read_mem_write[OF wr])
  have ag: "blocks_agree mem0 mem1 (reach_blocks genv enc mem0 ty' v' bs')"
    by (rule write_blocks_agree[OF wr]) (use nb in auto)
  have rep1: "rep_val genv enc hmap mem1 ty' v' bs'" by (rule rep_val_frame[OF venc rep' ag])
  have re1: "reach_blocks genv enc mem1 ty' v' bs' = reach_blocks genv enc mem0 ty' v' bs'"
    by (rule reach_blocks_agree[OF ag])
  have ow1: "val_owned genv enc mem1 ty' v' bs'" using val_owned_agree[OF ag] ow' by simp
  show ?thesis
  proof (rule conjunct1[OF place_update_node[where mem = mem0 and mem' = mem1 and bH = b and offH = off and nH = "length bs'"
             and Z = "{}" and vo = vo and bso = bso,
           OF _ _ _ refl len ct rd' rep1 _ ow1 rdo _ nd po tp upd go]])
    fix qu n bsu assume "mem_read mem0 qu n = Some bsu"
      and "length bs' = 0 \<or> ptr_regions_disjoint (qu, n) (MP_Addr b off, length bs')"
    then show "mem_read mem1 qu n = Some bsu" by (rule write_read_apart[OF wr])
  next
    fix S assume "length bs' = 0 \<or> b \<notin> S"
    then show "blocks_agree mem0 mem1 S" by (rule write_blocks_agree[OF wr])
  next
    fix b1 dd assume "fmlookup (MM_Blocks mem0) b1 = Some dd"
    then show "\<exists>dd'. fmlookup (MM_Blocks mem1) b1 = Some dd' \<and> length dd' = length dd"
      by (rule mem_write_block_length_any[OF wr])
  next
    show "reach_blocks genv enc mem1 ty' v' bs' \<subseteq> reach_blocks genv enc mem0 ty' v' bs'" using re1 by simp
  next
    show "{} \<union> reach_blocks genv enc mem0 ty' vo bso \<subseteq> reach_blocks genv enc mem0 ty' vo bso" by simp
  qed
qed


section \<open>Two walks of one path\<close>

(* place_of is a relation: the place of a cast of a fixed array to a
   descriptor type is any descriptor of the array (a temporary). Two walks
   of one path from one place end at the same place; or at two descriptors
   with the same data pointer (two views of one array); or at two places of
   a fixed array with no elements (the cast of a view with no elements to a
   fixed type stays at the descriptor). *)
definition twin :: "MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> MPtr \<Rightarrow> bool" where
  "twin mem0 ty qa qb \<longleftrightarrow>
     qa = qb
     \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> allocatable_dims dims
          \<and> ((dims_all_fixed dims \<and> dims_count dims = 0)
             \<or> (\<not> dims_all_fixed dims
                 \<and> (\<exists>bsa bsb p. mem_read mem0 qa (gsz genv enc ty) = Some bsa
                        \<and> mem_read mem0 qb (gsz genv enc ty) = Some bsb
                        \<and> desc_ptr enc bsa = Some p \<and> desc_ptr enc bsb = Some p))))"

lemma twin_refl [simp]: "twin mem0 ty q q"
  by (simp add: twin_def)

lemma twin_zeroI:
  "dims_all_fixed dims \<Longrightarrow> dims_count dims = 0 \<Longrightarrow> twin mem0 (CoreTy_Array elemTy dims) qa qb"
  unfolding twin_def using dims_all_fixed_not_allocatable by blast

lemma twin_viewI:
  assumes "\<not> dims_all_fixed dims" and "\<not> allocatable_dims dims"
    and "mem_read mem0 qa (gsz genv enc (CoreTy_Array elemTy dims)) = Some bsa"
    and "mem_read mem0 qb (gsz genv enc (CoreTy_Array elemTy dims)) = Some bsb"
    and "desc_ptr enc bsa = Some p" and "desc_ptr enc bsb = Some p"
  shows "twin mem0 (CoreTy_Array elemTy dims) qa qb"
  unfolding twin_def using assms by blast

lemma twin_arrayE:
  assumes "twin mem0 (CoreTy_Array elemTy dims) qa qb"
  obtains (same) "qa = qb"
   | (zero) "\<not> allocatable_dims dims" "dims_all_fixed dims" "dims_count dims = 0"
   | (view) bsa bsb p where "\<not> allocatable_dims dims" "\<not> dims_all_fixed dims"
       "mem_read mem0 qa (gsz genv enc (CoreTy_Array elemTy dims)) = Some bsa"
       "mem_read mem0 qb (gsz genv enc (CoreTy_Array elemTy dims)) = Some bsb"
       "desc_ptr enc bsa = Some p" "desc_ptr enc bsb = Some p"
  using assms unfolding twin_def by (elim disjE exE conjE; clarify; blast)

lemma twin_arrayD: "twin mem0 ty qa qb \<Longrightarrow> qa \<noteq> qb \<Longrightarrow> \<exists>elemTy dims. ty = CoreTy_Array elemTy dims"
  unfolding twin_def by blast

(* Two descriptors of one fixed array (or of two arrays with no elements). *)
lemma twin_views:
  assumes nfx': "\<not> dims_all_fixed dims'" and na': "\<not> allocatable_dims dims'"
    and va: "view_desc genv enc mem0 elemTy dims (length dims') qx qa1"
    and vb: "view_desc genv enc mem0 elemTy dims (length dims') qy qb1"
    and pq: "dims_count dims = 0 \<or> qx = qy"
  shows "twin mem0 (CoreTy_Array elemTy dims') qa1 qb1"
proof -
  let ?P = "enc_ptr_size enc"
  let ?p = "if dims_count dims = 0 then MP_Null else qx"
  have gs: "gsz genv enc (CoreTy_Array elemTy dims') = desc_size ?P (length dims')" using nfx' by simp
  from va[unfolded view_desc_def] obtain bsa where
    ra: "mem_read mem0 qa1 (desc_size ?P (length dims')) = Some bsa"
    and ta: "take ?P bsa = encode_ptr enc ?p" by blast
  from vb[unfolded view_desc_def] obtain bsb where
    rb: "mem_read mem0 qb1 (desc_size ?P (length dims')) = Some bsb"
    and tb: "take ?P bsb = encode_ptr enc (if dims_count dims = 0 then MP_Null else qy)" by blast
  have tb': "take ?P bsb = encode_ptr enc ?p" using tb pq by auto
  show ?thesis
    by (rule twin_viewI[OF nfx' na' ra[folded gs] rb[folded gs]
               desc_ptr_of_take[OF venc ta] desc_ptr_of_take[OF venc tb']])
qed

(* The sizes in a descriptor are those of the value. *)
lemma desc_sizes_rep:
  assumes rep: "rep_val genv enc hmap mem0 (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and nf: "\<not> dims_all_fixed dims"
  shows "desc_sizes enc (length dims) bs = Some sizes"
proof -
  let ?esz = "gsz genv enc elemTy"
  from rep_val_Desc_E[OF rep nf] obtain p where
    D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
       "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
       "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
       "take (enc_ptr_size enc) bs = encode_ptr enc p"
    and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
    and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem0 (allocatable_dims dims) p
                       (?esz * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val genv enc hmap mem0 elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
    by blast
  show ?thesis using desc_sizes_of_dims_ok[OF venc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
qed

lemma twin_step:
  assumes tw: "twin mem0 ty qa qb"
    and rda: "mem_read mem0 qa (gsz genv enc ty) = Some bsa" and repa: "rep_val genv enc hmap mem0 ty v bsa"
    and rdb: "mem_read mem0 qb (gsz genv enc ty) = Some bsb" and repb: "rep_val genv enc hmap mem0 ty v bsb"
    and spa: "step_place G genv enc mem0 ty qa s qa1" and spb: "step_place G' genv enc mem0 ty qb s qb1"
    and t1: "type_at_path genv ty [s] = Some ty1" and sg: "step_get v s = Some v1"
  shows "twin mem0 ty1 qa1 qb1"
proof (cases "\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'")
  case True
  then obtain elemTy dims dims' where ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayCast dims'"
    by blast
  from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
  from sg[unfolded s v] have match: "sizes_match_dims sizes dims'" by (auto split: if_splits)
  from t1[unfolded ty s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
    and ty1: "ty1 = CoreTy_Array elemTy dims'" by (auto split: if_splits)
  note ca = spa[unfolded ty s step_place_cast] and cb = spb[unfolded ty s step_place_cast]
  note repA = repa[unfolded ty v]
  let ?P = "enc_ptr_size enc"
  from tw[unfolded ty] show ?thesis
  proof (cases rule: twin_arrayE)
    case same
    note cb' = cb[unfolded same[symmetric]]
    show ?thesis
    proof (cases "dims_all_fixed dims' = dims_all_fixed dims")
      case True
      with ca cb' have "qa1 = qb1" by simp
      then show ?thesis by simp
    next
      case nsame: False
      show ?thesis
      proof (cases "dims_all_fixed dims")
        case fx: True
        with nsame have nfx': "\<not> dims_all_fixed dims'" by simp
        from ca nsame fx have va: "view_desc genv enc mem0 elemTy dims (length dims') qa qa1" by simp
        from cb' nsame fx have vb: "view_desc genv enc mem0 elemTy dims (length dims') qa qb1" by simp
        have na': "\<not> allocatable_dims dims'" using alloc dims_all_fixed_not_allocatable[OF fx] by blast
        show ?thesis unfolding ty1 by (rule twin_views[OF nfx' na' va vb disjI2[OF refl]])
      next
        case nfx: False
        with nsame have fx': "dims_all_fixed dims'" by simp
        show ?thesis
        proof (cases "dims_count dims' = 0")
          case True
          with ca cb' nsame nfx have "qa1 = qb1" by simp
          then show ?thesis by simp
        next
          case False
          from ca nsame nfx False obtain bs0 where
            r0: "mem_read mem0 qa (desc_size ?P (length dims)) = Some bs0"
            and t0: "take ?P bs0 = encode_ptr enc qa1" by auto
          from cb' nsame nfx False obtain bs0' where
            r0': "mem_read mem0 qa (desc_size ?P (length dims)) = Some bs0'"
            and t0': "take ?P bs0' = encode_ptr enc qb1" by auto
          from r0 r0' have "bs0' = bs0" by simp
          with desc_ptr_of_take[OF venc t0] desc_ptr_of_take[OF venc t0'] have "qa1 = qb1" by simp
          then show ?thesis by simp
        qed
      qed
    qed
  next
    case zero
    note fx = zero(2) and c0 = zero(3)
    show ?thesis
    proof (cases "dims_all_fixed dims'")
      case fx': True
      have sz: "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF repA fx])
      have sz': "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF match fx'])
      have c1: "sizes_count sizes = 0" unfolding sz using c0 by simp
      have "dims_count dims' = 0" using c1[unfolded sz'] by simp
      then show ?thesis unfolding ty1 by (rule twin_zeroI[OF fx'])
    next
      case nfx': False
      from ca fx nfx' have va: "view_desc genv enc mem0 elemTy dims (length dims') qa qa1" by simp
      from cb fx nfx' have vb: "view_desc genv enc mem0 elemTy dims (length dims') qb qb1" by simp
      have na': "\<not> allocatable_dims dims'" using alloc dims_all_fixed_not_allocatable[OF fx] by blast
      show ?thesis unfolding ty1 by (rule twin_views[OF nfx' na' va vb disjI1[OF c0]])
    qed
  next
    case (view bsa' bsb' p)
    note na = view(1) and nfx = view(2)
    have gs: "gsz genv enc (CoreTy_Array elemTy dims) = desc_size ?P (length dims)" using nfx by simp
    show ?thesis
    proof (cases "dims_all_fixed dims'")
      case fx': True
      show ?thesis
      proof (cases "dims_count dims' = 0")
        case True
        show ?thesis unfolding ty1 by (rule twin_zeroI[OF fx' True])
      next
        case False
        from ca nfx fx' False obtain bs0 where
          r0: "mem_read mem0 qa (desc_size ?P (length dims)) = Some bs0"
          and t0: "take ?P bs0 = encode_ptr enc qa1" by auto
        from cb nfx fx' False obtain bs1 where
          r1: "mem_read mem0 qb (desc_size ?P (length dims)) = Some bs1"
          and t1': "take ?P bs1 = encode_ptr enc qb1" by auto
        have e0: "bs0 = bsa'" using r0 view(3)[unfolded gs] by simp
        have e1: "bs1 = bsb'" using r1 view(4)[unfolded gs] by simp
        from desc_ptr_of_take[OF venc t0] desc_ptr_of_take[OF venc t1'] view(5,6) have "qa1 = qb1"
          unfolding e0 e1 by simp
        then show ?thesis by simp
      qed
    next
      case nfx': False
      have cat: "dims_all_fixed dims' = dims_all_fixed dims" using nfx nfx' by simp
      from ca cb cat have qa1: "qa1 = qa" and qb1: "qb1 = qb" by simp_all
      note S = step_place_sound_cast_same[OF venc repA match cat alloc, of al]
      note g = conjunct1[OF conjunct2[OF S]]
      have na': "\<not> allocatable_dims dims'" using alloc na by blast
      show ?thesis unfolding ty1 qa1 qb1
        by (rule twin_viewI[OF nfx' na' view(3)[folded g] view(4)[folded g] view(5) view(6)])
    qed
  qed
next
  case False
  from spa[unfolded step_place_other[OF False]] obtain bs1a tya bsxa la where
    ra: "mem_read mem0 qa (gsz genv enc ty) = Some bs1a"
    and sa: "path_step genv enc mem0 ty bs1a s = Some (tya, bsxa, la)" and qa1: "qa1 = loc_ptr qa la" by blast
  from spb[unfolded step_place_other[OF False]] obtain bs1b tyb bsxb lb where
    rb: "mem_read mem0 qb (gsz genv enc ty) = Some bs1b"
    and sb: "path_step genv enc mem0 ty bs1b s = Some (tyb, bsxb, lb)" and qb1: "qb1 = loc_ptr qb lb" by blast
  have ea: "bs1a = bsa" using ra rda by simp
  have eb: "bs1b = bsb" using rb rdb by simp
  note sa' = sa[unfolded ea] and sb' = sb[unfolded eb]
  show ?thesis
  proof (cases "qa = qb")
    case True
    then have "bsb = bsa" using rda rdb by simp
    with sa' sb' have "la = lb" by simp
    with True qa1 qb1 show ?thesis by simp
  next
    case ne: False
    from twin_arrayD[OF tw ne] obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" by blast
    from sa'[unfolded ty] False ty obtain idx where s: "s = LVPath_ArrayProj idx" by (cases s) auto
    from tw[unfolded ty] show ?thesis
    proof (cases rule: twin_arrayE)
      case same
      with ne show ?thesis by simp
    next
      case zero
      from sa'[unfolded ty s] zero(2) have "index_in_bounds (dims_sizes dims) idx" by (auto split: if_splits)
      from index_in_bounds_count_pos[OF this] zero(3) show ?thesis by simp
    next
      case (view bsa' bsb' p)
      note nf = view(2)
      have ea': "bsa' = bsa" using view(3) rda[unfolded ty] by simp
      have eb': "bsb' = bsb" using view(4) rdb[unfolded ty] by simp
      from repa[unfolded ty] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) simp_all
      note za = desc_sizes_rep[OF repa[unfolded ty v] nf] and zb = desc_sizes_rep[OF repb[unfolded ty v] nf]
      from sa'[unfolded ty s] nf view(5)[unfolded ea'] za
      have la: "la = PL_Mem (ptr_off p (elem_offset (gsz genv enc elemTy) sizes idx))"
        by (auto split: option.splits if_splits)
      from sb'[unfolded ty s] nf view(6)[unfolded eb'] zb
      have lb: "lb = PL_Mem (ptr_off p (elem_offset (gsz genv enc elemTy) sizes idx))"
        by (auto split: option.splits if_splits)
      show ?thesis unfolding qa1 qb1 la lb by simp
    qed
  qed
qed

theorem twin_walk:
  "twin mem0 ty qa qb
   \<Longrightarrow> mem_read mem0 qa (gsz genv enc ty) = Some bsa \<Longrightarrow> rep_val genv enc hmap mem0 ty v bsa
   \<Longrightarrow> mem_read mem0 qb (gsz genv enc ty) = Some bsb \<Longrightarrow> rep_val genv enc hmap mem0 ty v bsb
   \<Longrightarrow> place_of G genv enc mem0 ty qa path qa' \<Longrightarrow> place_of G' genv enc mem0 ty qb path qb'
   \<Longrightarrow> get_value_at_path v path = Inr v' \<Longrightarrow> type_at_path genv ty path = Some ty'
   \<Longrightarrow> twin mem0 ty' qa' qb'"
proof (induction path arbitrary: ty qa qb bsa bsb v)
  case Nil
  then show ?case by simp
next
  case (Cons s path)
  from Cons.prems(6) obtain qa1 ty1 where spa: "step_place G genv enc mem0 ty qa s qa1"
    and t1: "type_at_path genv ty [s] = Some ty1" and poa: "place_of G genv enc mem0 ty1 qa1 path qa'" by auto
  from Cons.prems(7) t1 obtain qb1 where spb: "step_place G' genv enc mem0 ty qb s qb1"
    and pob: "place_of G' genv enc mem0 ty1 qb1 path qb'" by auto
  from Cons.prems(8)[unfolded get_value_at_path_Cons] obtain v1 where sg: "step_get v s = Some v1"
    and g1: "get_value_at_path v1 path = Inr v'" by blast
  have tp: "type_at_path genv ty1 path = Some ty'"
    using Cons.prems(9) unfolding type_at_path_Cons1_Some[OF t1] .
  from step_place_sound[OF venc Cons.prems(3) Cons.prems(2) spa t1 sg] obtain bsa1 where
    ra1: "mem_read mem0 qa1 (gsz genv enc ty1) = Some bsa1" and repa1: "rep_val genv enc hmap mem0 ty1 v1 bsa1"
    by blast
  from step_place_sound[OF venc Cons.prems(5) Cons.prems(4) spb t1 sg] obtain bsb1 where
    rb1: "mem_read mem0 qb1 (gsz genv enc ty1) = Some bsb1" and repb1: "rep_val genv enc hmap mem0 ty1 v1 bsb1"
    by blast
  have tw1: "twin mem0 ty1 qa1 qb1"
    by (rule twin_step[OF Cons.prems(1) Cons.prems(2) Cons.prems(3) Cons.prems(4) Cons.prems(5) spa spb t1 sg])
  show ?case by (rule Cons.IH[OF tw1 ra1 repa1 rb1 repb1 poa pob g1 tp])
qed


section \<open>The types along a path\<close>

lemma dims_uniform_same:
  "dims_uniform dims \<Longrightarrow> x \<in> set dims \<Longrightarrow> y \<in> set dims \<Longrightarrow> dim_category x = dim_category y"
proof (induction dims arbitrary: x y rule: dims_uniform.induct)
  case (3 d1 d2 ds)
  from "3.prems"(1) have e: "dim_category d1 = dim_category d2" and u: "dims_uniform (d2 # ds)" by simp_all
  have a: "dim_category z = dim_category d2" if "z \<in> set (d1 # d2 # ds)" for z
  proof (cases "z = d1")
    case True
    with e show ?thesis by simp
  next
    case False
    with that have "z \<in> set (d2 # ds)" by simp
    from "3.IH"[OF u this, of d2] show ?thesis by simp
  qed
  from a[OF "3.prems"(2)] a[OF "3.prems"(3)] show ?case by simp
qed simp_all

(* An incomplete array type with well-kinded dimensions and a complete
   element type is a view: all its dimensions are unknown. *)
lemma view_dims:
  assumes wk: "array_dims_well_kinded dims" and inc: "\<not> is_complete_type (CoreTy_Array elemTy dims)"
    and ce: "is_complete_type elemTy"
  shows "\<not> dims_all_fixed dims" and "\<not> allocatable_dims dims"
proof -
  from inc ce obtain d0 where d0: "d0 \<in> set dims" "d0 = CoreDim_Unknown" by (auto simp: list_all_iff)
  from wk have u: "dims_uniform dims" by (simp add: array_dims_well_kinded_def)
  have c: "dim_category z = DimCat_Unknown" if "z \<in> set dims" for z
    using dims_uniform_same[OF u that d0(1)] d0(2) by simp
  show "\<not> dims_all_fixed dims"
    using d0 by (auto simp: dims_all_fixed_def list_all_iff intro!: bexI[of _ CoreDim_Unknown])
  show "\<not> allocatable_dims dims"
  proof
    assume "allocatable_dims dims"
    then have "CoreDim_Allocatable \<in> set dims" by (auto simp: allocatable_dims_def list_ex_iff)
    from c[OF this] show False by simp
  qed
qed

(* The type at a path from a complete type is complete, or it is the type
   of an array cast: an array type with well-kinded dimensions and a
   complete element type. *)
lemma type_at_path_kind:
  "is_complete_type ty
     \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy \<and> array_dims_well_kinded dims)
   \<Longrightarrow> type_at_path genv ty p = Some ty1
   \<Longrightarrow> is_complete_type ty1
     \<or> (\<exists>elemTy dims. ty1 = CoreTy_Array elemTy dims \<and> is_complete_type elemTy \<and> array_dims_well_kinded dims)"
proof (induction p arbitrary: ty)
  case Nil
  then show ?case by simp
next
  case (Cons s p)
  from Cons.prems(2) obtain tya where t1: "type_at_path genv ty [s] = Some tya"
    and tp: "type_at_path genv tya p = Some ty1"
    by (auto simp: type_at_path_Cons1[of genv ty s p] split: option.splits)
  have "is_complete_type tya
        \<or> (\<exists>elemTy dims. tya = CoreTy_Array elemTy dims \<and> is_complete_type elemTy \<and> array_dims_well_kinded dims)"
  proof (cases "\<exists>dims'. s = LVPath_ArrayCast dims'")
    case True
    then obtain dims' where s: "s = LVPath_ArrayCast dims'" by blast
    from t1[unfolded s] obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" by (cases ty) auto
    from t1[unfolded s ty] have wk: "array_dims_well_kinded dims'" and tya: "tya = CoreTy_Array elemTy dims'"
      by (auto split: if_splits)
    from Cons.prems(1)[unfolded ty] have "is_complete_type elemTy" by auto
    with wk tya show ?thesis by blast
  next
    case False
    then have nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" by blast
    from Cons.prems(1) show ?thesis
    proof
      assume "is_complete_type ty"
      from type_at_step_complete[OF this t1 nc] show ?thesis by blast
    next
      assume "\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy \<and> array_dims_well_kinded dims"
      then obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" and ce: "is_complete_type elemTy" by blast
      from t1[unfolded ty] nc have "tya = elemTy" by (cases s) auto
      with ce show ?thesis by blast
    qed
  qed
  from Cons.IH[OF this tp] show ?case .
qed


section \<open>A store seen from a target\<close>

lemma place_of_appendD:
  "place_of G genv enc mem0 ty q0 (p1 @ p2) q
   \<Longrightarrow> \<exists>q1 ty1. place_of G genv enc mem0 ty q0 p1 q1 \<and> type_at_path genv ty p1 = Some ty1
                \<and> place_of G genv enc mem0 ty1 q1 p2 q"
proof (induction p1 arbitrary: ty q0)
  case Nil
  then show ?case by simp
next
  case (Cons s p1)
  from Cons.prems obtain qa tya where sp: "step_place G genv enc mem0 ty q0 s qa"
    and t1: "type_at_path genv ty [s] = Some tya"
    and po: "place_of G genv enc mem0 tya qa (p1 @ p2) q" by auto
  from Cons.IH[OF po] obtain q1 ty1 where a: "place_of G genv enc mem0 tya qa p1 q1"
    and b: "type_at_path genv tya p1 = Some ty1" and c: "place_of G genv enc mem0 ty1 q1 p2 q" by blast
  have "place_of G genv enc mem0 ty q0 (s # p1) q1" using sp t1 a by auto
  moreover have "type_at_path genv ty (s # p1) = Some ty1" using b unfolding type_at_path_Cons1_Some[OF t1] .
  ultimately show ?case using c by blast
qed

(* What a view reaches apart from the block of its data is what the fixed
   array of the data reaches. *)
lemma view_reach_sub:
  assumes nf: "\<not> dims_all_fixed dims" and fxN: "dims_all_fixed dimsN"
    and dp: "desc_ptr enc bs1 = Some (MP_Addr blk od)"
    and rdd: "mem_read mem1 (MP_Addr blk od) (gsz genv enc (CoreTy_Array elemTy dimsN)) = Some data"
    and rep: "rep_val genv enc hmap mem1 (CoreTy_Array elemTy dimsN) wp data"
  shows "reach_blocks genv enc mem1 (CoreTy_Array elemTy dims) wp bs1 - {blk}
         \<subseteq> reach_blocks genv enc mem1 (CoreTy_Array elemTy dimsN) wp data"
proof -
  from rep obtain al sizes elems where wp: "wp = CV_Array al sizes elems" by (cases wp) simp_all
  have sz: "sizes = dims_sizes dimsN" by (rule rep_val_FixedArray_E(1)[OF rep[unfolded wp] fxN])
  have gs: "gsz genv enc (CoreTy_Array elemTy dimsN) = gsz genv enc elemTy * sizes_count sizes"
    using fxN sz by simp
  note re = reach_desc_fixed[OF nf fxN dp[unfolded desc_ptr_def] rdd[unfolded gs], of al elems al]
  show ?thesis unfolding wp re by blast
qed

(* A store through a path that extends the path p0 of a target of the
   frame, whose recorded place is q00 (the walk of the store need not pass
   q00: twin_walk). The target is an array with no elements, and then
   nothing is written and the array is as it was; or it has a complete type
   and is updated as a node at q00; or it is a view, and the fixed array of
   its data is updated as a node: the range and the reach of the piece are
   those of that array. In each case the value at p0 after the update is
   the updated value. *)
theorem target_update_own:
  assumes wr: "mem_write mem0 (MP_Addr b off) bs' = Some mem1"
    and ct: "is_complete_type ty'" and rep': "rep_val genv enc hmap mem0 ty' v' bs'"
    and ow': "val_owned genv enc mem0 ty' v' bs'"
    and nb: "bs' = [] \<or> b \<notin> reach_blocks genv enc mem0 ty' v' bs'"
    and go: "get_value_at_path vc (p0 @ rest) = Inr vo"
    and rdo: "mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso"
    and cT: "is_complete_type tyc"
    and rdc: "mem_read mem0 qc (gsz genv enc tyc) = Some bsc" and repc: "rep_val genv enc hmap mem0 tyc vc bsc"
    and ownc: "val_owned genv enc mem0 tyc vc bsc"
    and nbc: "\<forall>bc offc. qc = MP_Addr bc offc \<longrightarrow> bc \<notin> reach_blocks genv enc mem0 tyc vc bsc"
    and po: "place_of G genv enc mem0 tyc qc (p0 @ rest) (MP_Addr b off)"
    and tp: "type_at_path genv tyc (p0 @ rest) = Some ty'"
    and upd: "update_value_at_path vc (p0 @ rest) v' = Inr w"
    and pop: "place_of G' genv enc mem0 tyc qc p0 q00"
    and tp1: "type_at_path genv tyc p0 = Some ty1"
    and g1: "get_value_at_path vc p0 = Inr v1"
    and rd1: "mem_read mem0 q00 (gsz genv enc ty1) = Some bs1"
    and nb1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc mem0 ty1 v1 bs1)"
  shows "\<exists>wp. get_value_at_path w p0 = Inr wp
     \<and> ((bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
        \<or> (is_complete_type ty1 \<and> upd_gen mem0 mem1 b off (length bs') {} (reach_blocks genv enc mem0 ty' vo bso)
                (reach_blocks genv enc mem0 ty' v' bs') ty1 q00 v1 bs1 wp)
        \<or> (\<exists>elemTy dims dimsN blk od data.
              ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
              \<and> dims_all_fixed dimsN
              \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
              \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) v1 data
              \<and> upd_gen mem0 mem1 b off (length bs') {} (reach_blocks genv enc mem0 ty' vo bso)
                (reach_blocks genv enc mem0 ty' v' bs') (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp))"
proof -
  let ?q = "MP_Addr b off"
  \<comment> \<open>the walk of the store passes a place of the path of the target\<close>
  from place_of_appendD[OF po] tp1 obtain q0 where po0: "place_of G genv enc mem0 tyc qc p0 q0"
    and por: "place_of G genv enc mem0 ty1 q0 rest ?q" by auto
  have tpr: "type_at_path genv ty1 rest = Some ty'" using tp tp1 by (simp add: type_at_path_append)
  have gor: "get_value_at_path v1 rest = Inr vo" using go g1 by (simp add: get_value_at_path_append)
  let ?L = "reach_blocks genv enc mem0 ty' vo bso" and ?X = "reach_blocks genv enc mem0 ty' v' bs'"
  from update_get_prefix[OF upd] g1 obtain wp wp' where ur: "update_value_at_path v1 rest v' = Inr wp"
    and gw: "get_value_at_path w p0 = Inr wp'" and fe: "flag_eq wp' wp" by auto
  \<comment> \<open>the value at the two places\<close>
  from place_of_sound[OF venc repc rdc pop g1] tp1 rd1 have rep1: "rep_val genv enc hmap mem0 ty1 v1 bs1" by auto
  have own1: "val_owned genv enc mem0 ty1 v1 bs1"
    by (rule place_of_owned[OF repc rdc ownc _ pop g1 tp1 rd1]) (use nbc in blast)
  from place_of_sound[OF venc repc rdc po0 g1] tp1 obtain bs0 where
    rd0: "mem_read mem0 q0 (gsz genv enc ty1) = Some bs0" and rep0: "rep_val genv enc hmap mem0 ty1 v1 bs0" by auto
  have tw: "twin mem0 ty1 q0 q00" by (rule twin_walk[OF twin_refl rdc repc rdc repc po0 pop g1 tp1])
  note kind = type_at_path_kind[OF disjI1[OF cT] tp1]
  have len: "length bs' = gsz genv enc ty'" by (rule rep_val_length[OF venc rep'])
  \<comment> \<open>an array with no elements at the target\<close>
  have Z: ?thesis if arr: "ty1 = CoreTy_Array elemTy dims" and na: "\<not> allocatable_dims dims"
      and v1e: "v1 = CV_Array al sizes elems" and cnt: "sizes_count sizes = 0" for elemTy dims al sizes elems
  proof -
    have fd: "fmdom elems = fset_of_list (all_indices sizes)" and match: "sizes_match_dims sizes dims"
      using rep1[unfolded arr v1e] by simp_all
    have noel: "fmlookup elems idx = None" for idx by (rule no_elems_of_count_0[OF fd cnt])
    have e0: "elems = fmempty" by (intro fmap_ext) (simp add: noel)
    from zero_update[OF cnt noel ct rep' tpr[unfolded arr] na match ur[unfolded v1e]]
    obtain al1 where g0: "gsz genv enc ty' = 0" and wpe: "wp = CV_Array al1 sizes fmempty" by blast
    have b0: "bs' = []" using len g0 by simp
    from fe[unfolded flag_eq_def wpe] obtain al2 where wpe': "wp' = CV_Array al2 sizes fmempty" by auto
    show ?thesis
      by (rule exI[of _ wp'], rule conjI[OF gw], rule disjI1) (use b0 v1e e0 wpe' in blast)
  qed
  show ?thesis
  proof (cases "is_complete_type ty1")
    case c1: True
    show ?thesis
    proof (cases "q0 = q00")
      case True
      have own: "own_at mem0 ty1 q00 v1 bs1" by (rule own_atI[OF rd1 rep1 own1]) (use nb1 c1 in blast)
      have nd: "node mem0 ty1 q0 v1 ty1 q00 bs1" unfolding True by (rule node_solid[OF solid_complete[OF c1] own])
      have ua: "upd_gen mem0 mem1 b off (length bs') {} ?L ?X ty1 q00 v1 bs1 wp"
        by (rule place_update_own[OF wr ct rep' ow' nb nd por tpr ur gor rdo])
      note ua' = upd_gen_flag_eq[OF fe ua]
      show ?thesis
        by (rule exI[of _ wp'], rule conjI[OF gw], rule disjI2, rule disjI1, rule conjI[OF c1 ua'])
    next
      case False
      from twin_arrayD[OF tw False] obtain elemTy dims where arr: "ty1 = CoreTy_Array elemTy dims" by blast
      from rep1[unfolded arr] obtain al sizes elems where v1e: "v1 = CV_Array al sizes elems"
        by (cases v1) simp_all
      from tw[unfolded arr] show ?thesis
      proof (cases rule: twin_arrayE)
        case same
        with False show ?thesis by simp
      next
        case zero
        have sz: "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF rep1[unfolded arr v1e] zero(2)])
        have cnt: "sizes_count sizes = 0" unfolding sz using zero(3) by simp
        show ?thesis by (rule Z[OF arr zero(1) v1e cnt])
      next
        case (view bsa bsb p)
        from c1[unfolded arr] have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by simp
        from pu_no_unknown_fixed[OF this view(1)] view(2) show ?thesis by simp
      qed
    qed
  next
    case inc: False
    from kind inc obtain elemTy dims where arr: "ty1 = CoreTy_Array elemTy dims"
      and ce: "is_complete_type elemTy" and wk: "array_dims_well_kinded dims" by blast
    note vd = view_dims[OF wk inc[unfolded arr] ce]
    from rep1[unfolded arr] obtain al sizes elems where v1e: "v1 = CV_Array al sizes elems"
      by (cases v1) simp_all
    show ?thesis
    proof (cases "sizes_count sizes = 0")
      case True
      show ?thesis by (rule Z[OF arr vd(2) v1e True])
    next
      case nz: False
      define dimsN where "dimsN = map CoreDim_Fixed sizes"
      have fxN: "dims_all_fixed dimsN" and mN: "sizes_match_dims sizes dimsN"
        unfolding dimsN_def by (rule pu_fixed_of_sizes, rule pu_match_of_sizes)
      let ?R = "reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) (CV_Array al sizes elems) data"
      from own_at_desc_data[OF rd1[unfolded arr] rep1[unfolded arr v1e] own1[unfolded arr v1e] vd(1) nz fxN mN, of al]
      obtain blk od data where dp: "desc_ptr enc bs1 = Some (MP_Addr blk od)"
        and ownN: "own_at mem0 (CoreTy_Array elemTy dimsN) (MP_Addr blk od) (CV_Array al sizes elems) data"
        and re: "reach_blocks genv enc mem0 (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs1
                 = insert blk (reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) (CV_Array al sizes elems) data)"
        by blast
      have szN: "sizes = dims_sizes dimsN" by (rule sizes_match_dims_fixed[OF mN fxN])
      have cntN: "dims_count dimsN \<noteq> 0" using nz unfolding szN by simp
      \<comment> \<open>the descriptor at the place of the walk has the same data pointer\<close>
      have dp0: "desc_ptr enc bs0 = Some (MP_Addr blk od)"
      proof (cases "q0 = q00")
        case True
        with rd0 rd1 dp show ?thesis by simp
      next
        case False
        from tw[unfolded arr] show ?thesis
        proof (cases rule: twin_arrayE)
          case same
          with False show ?thesis by simp
        next
          case zero
          with vd(1) show ?thesis by simp
        next
          case (view bsa bsb p)
          from view(3) rd0[unfolded arr] have "bsa = bs0" by simp
          moreover from view(4) rd1[unfolded arr] have "bsb = bs1" by simp
          ultimately show ?thesis using view(5,6) dp by simp
        qed
      qed
      have nd: "node mem0 ty1 q0 v1 (CoreTy_Array elemTy dimsN) (MP_Addr blk od) data" unfolding arr v1e
        by (rule node_view[OF vd(1) vd(2) ce fxN cntN ownN rd0[unfolded arr] rep0[unfolded arr v1e] dp0])
      have ua: "upd_gen mem0 mem1 b off (length bs') {} ?L ?X (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp"
        by (rule place_update_own[OF wr ct rep' ow' nb nd por tpr ur gor rdo])
      note ua' = upd_gen_flag_eq[OF fe ua]
      \<comment> \<open>the piece\<close>
      have szs: "desc_sizes enc (length dims) bs1 = Some sizes"
        by (rule desc_sizes_rep[OF rep1[unfolded arr v1e] vd(1)])
      have gN: "gsz genv enc (CoreTy_Array elemTy dimsN) = gsz genv enc elemTy * sizes_count sizes"
        using fxN szN by simp
      have nl: "\<not> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" using inc ce unfolding arr by simp
      have rg: "wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))"
        unfolding gN using nl dp szs by (simp add: wr_range_def arr)
      have nbN: "blk \<notin> reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) (CV_Array al sizes elems) data"
        using own_atD(4)[OF ownN] by blast
      have r1: "wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 ty1 v1 bs1 - {blk}"
        using inc dp by (simp add: wr_reach_def)
      have r2: "reach_blocks genv enc mem0 ty1 v1 bs1
                = insert blk (reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) (CV_Array al sizes elems) data)"
        unfolding arr v1e by (rule re)
      have rr: "wr_reach mem0 ty1 v1 bs1
                = reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) (CV_Array al sizes elems) data"
        unfolding r1 r2 using nbN by simp
      have C: "\<exists>elemTy dims dimsN blk od data.
              ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
              \<and> dims_all_fixed dimsN
              \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
              \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) v1 data
              \<and> upd_gen mem0 mem1 b off (length bs') {} ?L ?X (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp'"
        using arr inc vd(1) fxN dp rg rr[folded v1e] ua' by (intro exI conjI)
      show ?thesis
        by (rule exI[of _ wp'], rule conjI[OF gw], rule disjI2, rule disjI2, rule C)
    qed
  qed
qed


(* The same for a value that reaches no block: the plain form. *)
theorem target_update:
  assumes wr: "mem_write mem0 (MP_Addr b off) bs' = Some mem1"
    and ct: "is_complete_type ty'" and rep': "rep_val genv enc hmap mem0 ty' v' bs'"
    and re': "reach_blocks genv enc mem0 ty' v' bs' = {}"
    and cT: "is_complete_type tyc"
    and rdc: "mem_read mem0 qc (gsz genv enc tyc) = Some bsc" and repc: "rep_val genv enc hmap mem0 tyc vc bsc"
    and ownc: "val_owned genv enc mem0 tyc vc bsc"
    and nbc: "\<forall>bc offc. qc = MP_Addr bc offc \<longrightarrow> bc \<notin> reach_blocks genv enc mem0 tyc vc bsc"
    and po: "place_of G genv enc mem0 tyc qc (p0 @ rest) (MP_Addr b off)"
    and tp: "type_at_path genv tyc (p0 @ rest) = Some ty'"
    and upd: "update_value_at_path vc (p0 @ rest) v' = Inr w"
    and pop: "place_of G' genv enc mem0 tyc qc p0 q00"
    and tp1: "type_at_path genv tyc p0 = Some ty1"
    and g1: "get_value_at_path vc p0 = Inr v1"
    and rd1: "mem_read mem0 q00 (gsz genv enc ty1) = Some bs1"
    and nb1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc mem0 ty1 v1 bs1)"
  shows "\<exists>wp. get_value_at_path w p0 = Inr wp
     \<and> ((bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
        \<or> (is_complete_type ty1 \<and> upd_at mem0 mem1 b off (length bs') ty1 q00 v1 bs1 wp)
        \<or> (\<exists>elemTy dims dimsN blk od data.
              ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
              \<and> dims_all_fixed dimsN
              \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
              \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) v1 data
              \<and> upd_at mem0 mem1 b off (length bs') (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp))"
proof -
  have len: "length bs' = gsz genv enc ty'" by (rule rep_val_length[OF venc rep'])
  from wr obtain bso where rdo: "mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso"
    unfolding len[symmetric] by (auto simp: mem_write_def mem_read_def split: option.splits if_splits)
  from update_get_prefix[of vc "p0 @ rest" "[]" v' w] upd obtain vo where
    go: "get_value_at_path vc (p0 @ rest) = Inr vo" by auto
  have ow': "val_owned genv enc mem0 ty' v' bs'" by (rule reach_empty_owned[OF re'])
  have nb: "bs' = [] \<or> b \<notin> reach_blocks genv enc mem0 ty' v' bs'" using re' by simp
  note T = target_update_own[OF wr ct rep' ow' nb go rdo cT rdc repc ownc nbc po tp upd pop tp1 g1 rd1 nb1,
              unfolded re']
  from T obtain wp where gw: "get_value_at_path w p0 = Inr wp"
    and D: "(bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
        \<or> (is_complete_type ty1
            \<and> upd_gen mem0 mem1 b off (length bs') {} (reach_blocks genv enc mem0 ty' vo bso) {} ty1 q00 v1 bs1 wp)
        \<or> (\<exists>elemTy dims dimsN blk od data.
              ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
              \<and> dims_all_fixed dimsN
              \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
              \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) v1 data
              \<and> upd_gen mem0 mem1 b off (length bs') {} (reach_blocks genv enc mem0 ty' vo bso) {}
                    (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp)"
    by (elim exE conjE)
  from D consider
     (z) "bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty)"
   | (c) "is_complete_type ty1"
         "upd_gen mem0 mem1 b off (length bs') {} (reach_blocks genv enc mem0 ty' vo bso) {} ty1 q00 v1 bs1 wp"
   | (v) elemTy dims dimsN blk od data where
         "ty1 = CoreTy_Array elemTy dims" "\<not> is_complete_type ty1" "\<not> dims_all_fixed dims"
         "dims_all_fixed dimsN" "desc_ptr enc bs1 = Some (MP_Addr blk od)"
         "wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))"
         "wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) v1 data"
         "upd_gen mem0 mem1 b off (length bs') {} (reach_blocks genv enc mem0 ty' vo bso) {}
                    (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp"
    by (elim disjE exE conjE) blast+
  then show ?thesis
  proof cases
    case z
    show ?thesis by (rule exI[of _ wp], rule conjI[OF gw], rule disjI1, rule z)
  next
    case c
    note u = upd_gen_plain[OF c(2)]
    show ?thesis by (rule exI[of _ wp], rule conjI[OF gw], rule disjI2, rule disjI1, rule conjI[OF c(1) u])
  next
    case (v elemTy dims dimsN blk od data)
    note u = upd_gen_plain[OF v(8)]
    have C: "\<exists>elemTy dims dimsN blk od data.
              ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
              \<and> dims_all_fixed dimsN
              \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
              \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) v1 data
              \<and> upd_at mem0 mem1 b off (length bs') (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp"
      using v(1-7) u by (intro exI conjI)
    show ?thesis by (rule exI[of _ wp], rule conjI[OF gw], rule disjI2, rule disjI2, rule C)
  qed
qed

end

end
