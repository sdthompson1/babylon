theory SimPlaceUpdate
  imports SimStmtStore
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


section \<open>A change of the memory in one byte range\<close>

(* The memory mem' is mem except possibly in the byte range of nH bytes at
   offset offH of block bH: what is read outside the range is read again,
   every other block is the same, and no block changes its length. (When the
   range is empty nothing has changed.) A write of nH bytes at the range is
   such a change. *)
context
  fixes mem mem' :: MMem and bH offH nH :: nat
  assumes F1: "\<And>qu n bsu. mem_read mem qu n = Some bsu
                 \<Longrightarrow> nH = 0 \<or> ptr_regions_disjoint (qu, n) (MP_Addr bH offH, nH)
                 \<Longrightarrow> mem_read mem' qu n = Some bsu"
    and F2: "\<And>S. nH = 0 \<or> bH \<notin> S \<Longrightarrow> blocks_agree mem mem' S"
    and F3: "\<And>b dd. fmlookup (MM_Blocks mem) b = Some dd
                 \<Longrightarrow> \<exists>dd'. fmlookup (MM_Blocks mem') b = Some dd' \<and> length dd' = length dd"
begin

abbreviation U :: "CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "U ty q v bs w \<equiv> upd_at mem mem' bH offH nH ty q v bs w"

(* A value that does not reach the block of the range is as it was. *)
lemma kept_val:
  assumes rep: "rep_val genv enc hmap mem tu u bsu"
    and nb: "nH = 0 \<or> bH \<notin> reach_blocks genv enc mem tu u bsu"
  shows "rep_val genv enc hmap mem' tu u bsu"
    and "reach_blocks genv enc mem' tu u bsu = reach_blocks genv enc mem tu u bsu"
    and "val_owned genv enc mem' tu u bsu = val_owned genv enc mem tu u bsu"
proof -
  have ag: "blocks_agree mem mem' (reach_blocks genv enc mem tu u bsu)" by (rule F2[OF nb])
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

(* A range that contains a sub-range in which the change is, if it is in the
   block at all: after the change it holds the old bytes with the bytes of
   the sub-range replaced. *)
lemma read_splice:
  assumes rd: "mem_read mem q1 n = Some bs" and q1: "q1 = MP_Addr b1 off1"
    and le: "o1 + na \<le> n"
    and rda: "mem_read mem' (ptr_off q1 o1) na = Some bsa''"
    and inside: "nH = 0 \<or> bH \<noteq> b1 \<or> (off1 + o1 \<le> offH \<and> offH + nH \<le> off1 + o1 + na)"
  shows "mem_read mem' q1 n = Some (splice o1 bsa'' bs)"
proof -
  from read_ex[OF rd] obtain bs'' where rd'': "mem_read mem' q1 n = Some bs''" by blast
  have len: "length bs = n" by (rule mem_read_len[OF rd])
  have len'': "length bs'' = n" by (rule mem_read_len[OF rd''])
  have lena: "length bsa'' = na" by (rule mem_read_len[OF rda])
  \<comment> \<open>before the sub-range\<close>
  have r1: "mem_read mem (ptr_off q1 0) o1 = Some (slice 0 o1 bs)"
    by (rule mem_read_sub[OF rd]) (use le in simp)
  have d1: "nH = 0 \<or> ptr_regions_disjoint (ptr_off q1 0, o1) (MP_Addr bH offH, nH)"
    using inside unfolding q1 ptr_regions_disjoint_def by auto
  have "mem_read mem' (ptr_off q1 0) o1 = Some (slice 0 o1 bs)" by (rule F1[OF r1 d1])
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
  have "mem_read mem' (ptr_off q1 (o1 + na)) ?k = Some (slice (o1 + na) ?k bs)" by (rule F1[OF r3 d3])
  moreover have "mem_read mem' (ptr_off q1 (o1 + na)) ?k = Some (slice (o1 + na) ?k bs'')"
    by (rule mem_read_sub[OF rd'']) (use le in simp)
  ultimately have "slice (o1 + na) ?k bs'' = slice (o1 + na) ?k bs" by simp
  then have post: "drop (o1 + length bsa'') bs'' = drop (o1 + length bsa'') bs"
    unfolding lena using len len'' by (simp add: slice_def)
  have "bs'' = splice o1 bsa'' bs"
    by (rule splice_eqI[OF _ _ pre mid post]) (use len len'' lena le in simp_all)
  with rd'' show ?thesis by simp
qed

(* Nothing has changed when the range is empty. *)
lemma upd_at_same:
  assumes z: "nH = 0" and own: "own_at mem ty q v bs"
  shows "U ty q v bs v"
proof -
  note o = own_atD[OF own]
  have rd: "mem_read mem' q (gsz genv enc ty) = Some bs" by (rule F1[OF o(1) disjI1[OF z]])
  note k = kept_val[OF o(2) disjI1[OF z]]
  show ?thesis unfolding upd_at_def using z rd k o(3) by auto
qed

(* The leaf: the range is the place of the node, and the new bytes there
   represent a value that reaches no block. *)
lemma upd_at_leaf:
  assumes q: "q = MP_Addr bH offH" and n: "nH = gsz genv enc ty"
    and rd': "mem_read mem' q (gsz genv enc ty) = Some bs'"
    and rep': "rep_val genv enc hmap mem' ty v' bs'"
    and re': "reach_blocks genv enc mem' ty v' bs' = {}"
  shows "U ty q v bs v'"
proof -
  have "val_owned genv enc mem' ty v' bs'" by (rule reach_empty_owned[OF re'])
  then show ?thesis unfolding upd_at_def using q n rd' rep' re' by auto
qed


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
  from ua[unfolded upd_at_def] obtain bsa'' where
    W: "nH = 0 \<or> bH \<in> ?Rc \<or> (\<exists>off. ptr_off q1 o1 = MP_Addr bH off \<and> off \<le> offH \<and> offH + nH \<le> off + ?na)"
    and rda: "mem_read mem' (ptr_off q1 o1) ?na = Some bsa''"
    and repa: "rep_val genv enc hmap mem' tya wa bsa''"
    and rea: "reach_blocks genv enc mem' tya wa bsa'' \<subseteq> ?Rc"
    and owa: "val_owned genv enc mem' tya wa bsa''" by blast
  have lena: "length bsa'' = ?na" by (rule mem_read_len[OF rda])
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
    by (rule read_splice[OF rd q1 _ rda inside]) (use le len in simp)
  have frame: "blocks_agree mem mem' S" if "S \<subseteq> ?Rv" and "S \<inter> ?Rc = {}" for S
    by (rule F2) (use W3 that nb1 in auto)
  have same: "slice ofs n ?bs'' = slice ofs n bs" if "ofs + n \<le> o1 \<or> o1 + ?na \<le> ofs" and "ofs + n \<le> length bs" for ofs n
    by (rule slice_splice_disjoint) (use that lena le in auto)
  have mid: "slice o1 ?na ?bs'' = bsa''"
    using slice_splice_same[of o1 bsa'' bs] le lena by simp
  have rea': "reach_blocks genv enc mem' tya wa (slice o1 ?na ?bs'') \<subseteq> ?Rc" unfolding mid by (rule rea)
  have owa': "val_owned genv enc mem' tya wa (slice o1 ?na ?bs'')" unfolding mid by (rule owa)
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
  have ro: "reach_blocks genv enc mem' ty w ?bs'' \<subseteq> ?Rv \<and> val_owned genv enc mem' ty w ?bs''"
  proof (cases s)
    case (LVPath_RecordProj f)
    from st sg obtain ftys fvs where ty: "ty = CoreTy_Record ftys" and v: "v = CV_Record fvs"
      unfolding LVPath_RecordProj by (cases ty; cases v) (auto split: option.splits)
    from st obtain fty where fty: "map_of ftys f = Some fty" and tya: "tya = fty"
      and o1: "o1 = field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys f"
      unfolding LVPath_RecordProj ty by (auto split: option.splits)
    from sg have fv: "map_of fvs f = Some va" unfolding LVPath_RecordProj v by simp
    from sp have w: "w = CV_Record (AList.update f wa fvs)" unfolding LVPath_RecordProj v using fv by simp
    show ?thesis unfolding w ty v o1
      by (rule unalloc_Record_step[OF rep[unfolded ty v] vo[unfolded ty v] fty fv
                frame[unfolded ty v tya bsa o1] same[unfolded tya o1]
                rea'[unfolded tya bsa o1] owa'[unfolded tya o1]])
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
    show ?thesis
      unfolding w ty v oe reach_blocks_Variant_payload[OF lk'] o1
      using rea'[unfolded tya o1 va bsa] owa'[unfolded tya o1] by simp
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
    note El = unalloc_elems[OF lk disj owns sib[unfolded o1'] rea'[unfolded tya bsa o1'] owa'[unfolded tya o1']]
    show ?thesis unfolding w ty v o1' by (rule unalloc_FixedArray[OF fx El])
  next
    case (LVPath_ArrayCast dims)
    with nocast show ?thesis by simp
  qed
  show ?thesis unfolding upd_at_def using Wt rd'' rep'' ro by blast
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
  from ua[unfolded upd_at_def p] obtain data'' where
    W: "nH = 0 \<or> bH \<in> reach_blocks genv enc mem ?F (CV_Array al0 sizes elems) data
          \<or> (\<exists>off. MP_Addr blk od = MP_Addr bH off \<and> off \<le> offH \<and> offH + nH \<le> off + gsz genv enc ?F)"
    and rd'': "mem_read mem' (MP_Addr blk od) (gsz genv enc ?F) = Some data''"
    and rep'': "rep_val genv enc hmap mem' ?F (CV_Array al1 sizes1 elems1) data''"
    and re'': "reach_blocks genv enc mem' ?F (CV_Array al1 sizes1 elems1) data''
               \<subseteq> reach_blocks genv enc mem ?F (CV_Array al0 sizes elems) data"
    and ow'': "val_owned genv enc mem' ?F (CV_Array al1 sizes1 elems1) data''" by blast
  have d0: "data0 = data" using oF(1) rdd p by simp
  have s1: "sizes1 = sizes" using rep_val_FixedArray_E(1)[OF rep'' fxF] sz by simp
  note rep2 = rep''[unfolded s1] and re2 = re''[unfolded s1] and ow2 = ow''[unfolded s1]
  have nbF: "blk \<notin> reach_blocks genv enc mem ?F (CV_Array al0 sizes elems) data"
    using oF(4)[OF refl] d0 by simp
  have Wd: "nH = 0 \<or> bH \<in> reach_blocks genv enc mem ?D (CV_Array al sizes elems) bs"
    using W unfolding re d0 by auto
  have bne: "nH = 0 \<or> bH \<noteq> b1" using Wd nb1 by auto
  \<comment> \<open>the descriptor is not written\<close>
  have rd1': "mem_read mem' q1 (gsz genv enc ?D) = Some bs"
    by (rule F1[OF rd]) (use bne in \<open>auto simp: q1 ptr_regions_disjoint_def\<close>)
  have rdd'': "mem_read mem' (MP_Addr blk od) ?n = Some data''" using rd'' gs by simp
  note re' = reach_desc_fixed[OF nf fxF dec rdd'', of al2 elems1 al1]
  note oe' = owned_desc_fixed[OF nf fxF dec rdd'' nz, of al2 elems1 al1]
  have r1: "reach_blocks genv enc mem' ?D (CV_Array al2 sizes elems1) bs
            \<subseteq> reach_blocks genv enc mem ?D (CV_Array al sizes elems) bs"
    unfolding re' re d0 using re2 by (rule insert_mono)
  have r2: "val_owned genv enc mem' ?D (CV_Array al2 sizes elems1) bs"
    unfolding oe' using re2 nbF ow2 by blast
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
  show ?thesis unfolding upd_at_def using Wd rd1' r3 r1 r2 by blast
qed

end

end

end
