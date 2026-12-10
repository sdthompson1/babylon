theory SimCallGeom
  imports SimCallEnterRef
begin

(* ========================================================================== *)
(* Stage 6c: locations in mutable cells, as pieces                            *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* The targets of a callee are locations (a cell and a path) in mutable
   cells of the callers. piece (SimClaims.thy) of a tag WT_Target a p q does
   not ask that (a, p, q) be a target of the frame map: it is what can be
   written through the place q of the path p of the cell a. This theory has
   what ownership of the cells says of such pieces:

     gnode, gnode_step,  the walk from an owned value of complete type,
     gnode_walk          node by node: the piece of every component (its
                         wr_range and wr_reach) is inside the piece of the
                         value it is a component of;
     children_apart      two components by different steps are apart;
     twin_piece          the piece is the same at the two places at which
                         two walks of one path end;
     loc_piece_in_cell   so the piece of a location is inside the piece of
                         its cell: its range in the cell's bytes or in a
                         block that the cell reaches, its blocks among
                         those that the cell reaches; and its range is in
                         none of its own blocks;
     loc_pieces_apart    two locations of one cell that do not alias have
                         disjoint ranges, reach disjoint blocks, and the
                         range of the one is in no block of the other;
     cells_pieces_apart  the same of locations in two cells (from the two
                         lemmas above and mut_owned);
     pieces_ok_targets   so a frame whose write set is its targets has
                         pieces_ok. *)

context codegen_sim
begin

section \<open>A range inside a range, or in a reached block\<close>

(* inside rg' rg W: the range rg', if it is at an address, lies in a block
   of W or inside the range rg. *)
definition inside :: "MPtr \<times> nat \<Rightarrow> MPtr \<times> nat \<Rightarrow> nat set \<Rightarrow> bool" where
  "inside rg' rg W \<longleftrightarrow>
     (\<forall>b off. fst rg' = MP_Addr b off \<longrightarrow>
        b \<in> W \<or> (\<exists>off1. fst rg = MP_Addr b off1 \<and> off1 \<le> off \<and> off + snd rg' \<le> off1 + snd rg))"

lemma inside_refl: "inside rg rg W"
  unfolding inside_def by auto

lemma inside_null: "fst rg' = MP_Null \<Longrightarrow> inside rg' rg W"
  unfolding inside_def by simp

lemma inside_blockI: "(\<And>b off. fst rg' = MP_Addr b off \<Longrightarrow> b \<in> W) \<Longrightarrow> inside rg' rg W"
  unfolding inside_def by blast

lemma inside_trans:
  assumes i32: "inside r3 r2 W2" and sub: "W2 \<subseteq> W1" and i21: "inside r2 r1 W1"
  shows "inside r3 r1 W1"
  unfolding inside_def
proof (intro allI impI)
  fix b0 off assume e: "fst r3 = MP_Addr b0 off"
  from i32[unfolded inside_def, rule_format, OF e]
  show "b0 \<in> W1 \<or> (\<exists>off1. fst r1 = MP_Addr b0 off1 \<and> off1 \<le> off \<and> off + snd r3 \<le> off1 + snd r1)"
  proof
    assume "b0 \<in> W2"
    with sub show ?thesis by blast
  next
    assume "\<exists>off1. fst r2 = MP_Addr b0 off1 \<and> off1 \<le> off \<and> off + snd r3 \<le> off1 + snd r2"
    then obtain off2 where e2: "fst r2 = MP_Addr b0 off2" and l1: "off2 \<le> off"
      and l2: "off + snd r3 \<le> off2 + snd r2" by blast
    from i21[unfolded inside_def, rule_format, OF e2] show ?thesis
    proof
      assume "b0 \<in> W1"
      then show ?thesis by blast
    next
      assume "\<exists>off1. fst r1 = MP_Addr b0 off1 \<and> off1 \<le> off2 \<and> off2 + snd r2 \<le> off1 + snd r1"
      then obtain off1 where f1: "fst r1 = MP_Addr b0 off1" and m1: "off1 \<le> off2"
        and m2: "off2 + snd r2 \<le> off1 + snd r1" by blast
      from l1 l2 m1 m2 have "off1 \<le> off \<and> off + snd r3 \<le> off1 + snd r1" by simp
      with f1 show ?thesis by blast
    qed
  qed
qed

(* Two ranges that are apart, each with its reached blocks: whatever is
   inside the one is apart from whatever is inside the other. *)
lemma apart_inside:
  assumes dj: "ptr_regions_disjoint c1 c2" and w: "W1 \<inter> W2 = {}"
    and n1: "\<not> ptr_in W2 (fst c1)" and n2: "\<not> ptr_in W1 (fst c2)"
    and i1: "inside rg1 c1 W1" and i2: "inside rg2 c2 W2"
  shows "ptr_regions_disjoint rg1 rg2" and "\<not> ptr_in W2 (fst rg1)"
proof -
  show "\<not> ptr_in W2 (fst rg1)"
  proof
    assume "ptr_in W2 (fst rg1)"
    then obtain b off where e: "fst rg1 = MP_Addr b off" and bW: "b \<in> W2" by (rule ptr_in_AddrE)
    from i1[unfolded inside_def, rule_format, OF e] show False
    proof
      assume "b \<in> W1"
      with bW w show False by blast
    next
      assume "\<exists>off1. fst c1 = MP_Addr b off1 \<and> off1 \<le> off \<and> off + snd rg1 \<le> off1 + snd c1"
      then obtain off1 where "fst c1 = MP_Addr b off1" by blast
      with n1 bW show False by simp
    qed
  qed
  show "ptr_regions_disjoint rg1 rg2"
  proof (cases "fst rg1")
    case MP_Null
    then show ?thesis by (simp add: ptr_regions_disjoint_def)
  next
    case (MP_Addr b1 o1)
    note e1 = this
    show ?thesis
    proof (cases "fst rg2")
      case MP_Null
      then show ?thesis by (simp add: ptr_regions_disjoint_def e1)
    next
      case (MP_Addr b2 o2)
      note e2 = this
      show ?thesis
      proof (cases "b1 = b2")
        case False
        then show ?thesis by (simp add: ptr_regions_disjoint_def e1 e2)
      next
        case True
        then have b2e: "b2 = b1" by simp
        note A = i1[unfolded inside_def, rule_format, OF e1]
          and B = i2[unfolded inside_def, rule_format, OF e2[unfolded b2e]]
        from A show ?thesis
        proof
          assume a1: "b1 \<in> W1"
          from B show ?thesis
          proof
            assume "b1 \<in> W2"
            with a1 w show ?thesis by blast
          next
            assume "\<exists>off1. fst c2 = MP_Addr b1 off1 \<and> off1 \<le> o2 \<and> o2 + snd rg2 \<le> off1 + snd c2"
            then obtain x where "fst c2 = MP_Addr b1 x" by blast
            with n2 a1 show ?thesis by simp
          qed
        next
          assume "\<exists>off1. fst c1 = MP_Addr b1 off1 \<and> off1 \<le> o1 \<and> o1 + snd rg1 \<le> off1 + snd c1"
          then obtain x1 where c1e: "fst c1 = MP_Addr b1 x1" and l1: "x1 \<le> o1"
            and l2: "o1 + snd rg1 \<le> x1 + snd c1" by blast
          from B show ?thesis
          proof
            assume "b1 \<in> W2"
            with n1 c1e show ?thesis by simp
          next
            assume "\<exists>off1. fst c2 = MP_Addr b1 off1 \<and> off1 \<le> o2 \<and> o2 + snd rg2 \<le> off1 + snd c2"
            then obtain x2 where c2e: "fst c2 = MP_Addr b1 x2" and m1: "x2 \<le> o2"
              and m2: "o2 + snd rg2 \<le> x2 + snd c2" by blast
            from dj have "x1 + snd c1 \<le> x2 \<or> x2 + snd c2 \<le> x1"
              unfolding ptr_regions_disjoint_def c1e c2e by simp
            with l1 l2 m1 m2 show ?thesis unfolding ptr_regions_disjoint_def e1 e2 b2e by auto
          qed
        qed
      qed
    qed
  qed
qed


section \<open>The nodes of a walk in an owned value\<close>

(* The state of a walk from an owned value of complete type: the bytes at
   the place represent the value there, which owns what it reaches; the
   type is complete or a view of complete elements; and at a complete type
   the block of the place is not reached by the value. (place_apart,
   SimStmtPlace.thy, exempts every descriptor; here a descriptor of a
   complete type, T[*], is not exempt: no cast made it, so it lies in the
   bytes of the value around it.) *)
definition gnode :: "MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> bool" where
  "gnode mem ty q v bs \<longleftrightarrow>
     mem_read mem q (gsz genv enc ty) = Some bs \<and> rep_val genv enc hmap mem ty v bs
     \<and> val_owned genv enc mem ty v bs
     \<and> (is_complete_type ty
        \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy \<and> array_dims_well_kinded dims))
     \<and> (is_complete_type ty \<longrightarrow> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty v bs))"

lemma gnodeD:
  assumes "gnode mem ty q v bs"
  shows "mem_read mem q (gsz genv enc ty) = Some bs" and "rep_val genv enc hmap mem ty v bs"
    and "val_owned genv enc mem ty v bs"
    and "is_complete_type ty
         \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy \<and> array_dims_well_kinded dims)"
    and "\<And>b off. is_complete_type ty \<Longrightarrow> q = MP_Addr b off \<Longrightarrow> b \<notin> reach_blocks genv enc mem ty v bs"
  using assms unfolding gnode_def by blast+

(* An incomplete type on the way is a view. *)
lemma gnode_view:
  assumes nd: "gnode mem ty q v bs" and inc: "\<not> is_complete_type ty"
  shows "\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy
            \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims"
proof -
  from gnodeD(4)[OF nd] inc obtain elemTy dims where a: "ty = CoreTy_Array elemTy dims"
    and ce: "is_complete_type elemTy" and wk: "array_dims_well_kinded dims" by blast
  from view_dims[OF wk inc[unfolded a] ce] a ce show ?thesis by blast
qed

(* The range of a node is in no block that the node reaches. *)
lemma gnode_range_apart:
  assumes nd: "gnode mem ty q v bs"
  shows "\<not> ptr_in (wr_reach mem ty v bs) (fst (wr_range ty q bs))"
proof (cases "is_complete_type ty")
  case c: True
  show ?thesis
  proof (cases "empty_array ty")
    case True
    show ?thesis unfolding wr_range_empty[OF c True] by simp
  next
    case False
    have wr: "wr_reach mem ty v bs = reach_blocks genv enc mem ty v bs" unfolding wr_reach_def if_P[OF c] ..
    show ?thesis unfolding wr_range_complete[OF c False] wr using gnodeD(5)[OF nd c] by (cases q) auto
  qed
next
  case inc: False
  from gnode_view[OF nd inc] obtain elemTy dims where a: "ty = CoreTy_Array elemTy dims" by blast
  have "wr_range ty q bs = (case ty of CoreTy_Array elemTy dims \<Rightarrow>
                (case (desc_ptr enc bs, desc_sizes enc (length dims) bs) of
                   (Some p, Some sizes) \<Rightarrow> (p, gsz genv enc elemTy * sizes_count sizes)
                 | _ \<Rightarrow> (MP_Null, 0))
            | _ \<Rightarrow> (MP_Null, 0))"
    unfolding wr_range_def if_not_P[OF inc] ..
  then have r: "wr_range ty q bs = (case (desc_ptr enc bs, desc_sizes enc (length dims) bs) of
                   (Some p, Some sizes) \<Rightarrow> (p, gsz genv enc elemTy * sizes_count sizes)
                 | _ \<Rightarrow> (MP_Null, 0))"
    unfolding a by simp
  have x: "wr_reach mem ty v bs = reach_blocks genv enc mem ty v bs
             - (case desc_ptr enc bs of Some (MP_Addr blk off) \<Rightarrow> {blk} | _ \<Rightarrow> {})"
    unfolding wr_reach_def if_not_P[OF inc] ..
  show ?thesis unfolding r x by (auto split: option.splits MPtr.splits)
qed

(* A step that is no cast is taken as path_step takes it. *)
lemma step_pathD:
  assumes nd: "gnode mem ty q0 v bs"
    and sp: "step_place G genv enc mem ty q0 s qa" and t1: "type_at_path genv ty [s] = Some tya"
    and sg: "step_get v s = Some va" and nc: "\<not> is_cast s"
    and rda: "mem_read mem qa (gsz genv enc tya) = Some bsa"
  shows "\<exists>l. path_step genv enc mem ty bs s = Some (tya, bsa, l) \<and> qa = loc_ptr q0 l"
proof -
  note rd = gnodeD(1)[OF nd] and rep = gnodeD(2)[OF nd]
  have F: "\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims')" using nc by auto
  from sp[unfolded step_place_other[OF F]] obtain bx tx cx l where
    rx: "mem_read mem q0 (gsz genv enc ty) = Some bx"
    and sx: "path_step genv enc mem ty bx s = Some (tx, cx, l)" and qa: "qa = loc_ptr q0 l" by blast
  have bxe: "bx = bs" using rx rd by simp
  have txe: "tx = tya" using path_step_type[OF sx, of "[]"] t1 by simp
  note sx' = sx[unfolded bxe txe]
  have "mem_read mem qa (gsz genv enc tya) = Some cx" unfolding qa by (rule path_step_read[OF venc rep rd sx' sg])
  with rda have "cx = bsa" by simp
  with sx' qa show ?thesis by blast
qed

(* A step inside the bytes of a value: the value is no descriptor, so its
   type is complete, and so is the type of the component. *)
lemma here_step:
  assumes nd: "gnode mem ty q0 v bs"
    and st: "path_step genv enc mem ty bs s = Some (ty', bs', PL_Here o1)" and sg: "step_get v s = Some v'"
    and nc: "\<not> is_cast s"
  shows "is_complete_type ty" and "is_complete_type ty'" and "\<not> empty_array ty"
    and "o1 + gsz genv enc ty' \<le> gsz genv enc ty"
    and "\<not> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims)"
proof -
  note rep = gnodeD(2)[OF nd]
  show nd': "\<not> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims)"
  proof
    assume "\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims"
    then obtain elemTy dims where tya: "ty = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims" by blast
    from st nf nc show False unfolding tya by (cases s) (auto split: option.splits if_splits)
  qed
  show cty: "is_complete_type ty" using gnode_view[OF nd] nd' by blast
  have t1: "type_at_path genv ty [s] = Some ty'" using path_step_type[OF st, of "[]"] by simp
  have ncast: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" using nc by auto
  show "is_complete_type ty'" by (rule type_at_step_complete[OF cty t1 ncast])
  from path_step_Here[OF venc rep st sg] have "o1 + gsz genv enc ty' \<le> length bs" by blast
  then show "o1 + gsz genv enc ty' \<le> gsz genv enc ty" unfolding rep_val_length[OF venc rep] .
  show "\<not> empty_array ty"
  proof
    assume em: "empty_array ty"
    from empty_array_rep(5)[OF rep em] obtain al sizes where "v = CV_Array al sizes fmempty" by blast
    with sg ncast show False by (cases s) auto
  qed
qed

(* A step to an element of a descriptor: the element is in the block of the
   data, which no element reaches, and two elements reach disjoint blocks. *)
lemma desc_elem_step:
  assumes rep: "rep_val genv enc hmap mem ty v bs" and own: "val_owned genv enc mem ty v bs"
    and st: "path_step genv enc mem ty bs s = Some (ty', bs', PL_Mem p')" and sg: "step_get v s = Some v'"
  shows "\<exists>elemTy dims idx al sizes elems blk off data.
           ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayProj idx \<and> \<not> dims_all_fixed dims
           \<and> v = CV_Array al sizes elems \<and> fmlookup elems idx = Some v' \<and> index_in_bounds sizes idx
           \<and> ty' = elemTy
           \<and> desc_ptr enc bs = Some (MP_Addr blk off) \<and> desc_sizes enc (length dims) bs = Some sizes
           \<and> p' = MP_Addr blk (off + elem_offset (gsz genv enc elemTy) sizes idx)
           \<and> mem_read mem (MP_Addr blk off) (gsz genv enc elemTy * sizes_count sizes) = Some data
           \<and> bs' = slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) data
           \<and> blk \<notin> reach_blocks genv enc mem elemTy v' bs'
           \<and> (\<forall>idx2 v2. fmlookup elems idx2 = Some v2 \<longrightarrow> idx2 \<noteq> idx \<longrightarrow>
                reach_blocks genv enc mem elemTy v' bs'
                \<inter> reach_blocks genv enc mem elemTy v2
                    (slice (elem_offset (gsz genv enc elemTy) sizes idx2) (gsz genv enc elemTy) data) = {})"
proof -
  from st obtain elemTy dims idx where ty: "ty = CoreTy_Array elemTy dims"
    and s: "s = LVPath_ArrayProj idx" and nf: "\<not> dims_all_fixed dims"
    by (cases ty; cases s) (auto split: option.splits if_splits)
  from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
  from sg[unfolded s v] have lk: "fmlookup elems idx = Some v'" by simp
  let ?esz = "gsz genv enc elemTy"
  from rep_val_Desc_E[OF rep[unfolded ty v] nf] obtain p where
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
  have inb: "index_in_bounds sizes idx"
    using lk D(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
  have cnt: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb] by simp
  have ptr: "desc_ptr enc bs = Some p" by (rule desc_ptr_of_take[OF venc D(8)])
  have szs: "desc_sizes enc (length dims) bs = Some sizes"
    using desc_sizes_of_dims_ok[OF venc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
  from st have ty1e: "ty' = elemTy"
    and rde: "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz = Some bs'"
    and le: "p' = ptr_off p (elem_offset ?esz sizes idx)"
    unfolding s ty using nf ptr szs inb by (auto split: option.splits if_splits)
  from nonempty[OF cnt] obtain data where
    reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data" by blast
  have rdd: "mem_read mem p (?esz * sizes_count sizes) = Some data" using reg by (simp add: data_region_ok_def)
  from mem_read_sub[OF rdd elem_offset_bound[OF inb]] rde
  have bse: "bs' = slice (elem_offset ?esz sizes idx) ?esz data" by simp
  from rdd obtain blk off where p: "p = MP_Addr blk off" by (cases p) (auto simp: mem_read_def)
  have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk off)"
    unfolding D(8) p by (rule decode_ptr_encode_ptr[OF venc])
  from own[unfolded ty v] nf dec cnt rdd[unfolded p] have
    a1: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
            blk \<notin> reach_blocks genv enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
    and a2: "\<forall>idx1 v1 idx2 v2. fmlookup elems idx1 = Some v1 \<longrightarrow> fmlookup elems idx2 = Some v2
           \<longrightarrow> idx1 \<noteq> idx2 \<longrightarrow>
           reach_blocks genv enc mem elemTy v1 (slice (elem_offset ?esz sizes idx1) ?esz data)
           \<inter> reach_blocks genv enc mem elemTy v2 (slice (elem_offset ?esz sizes idx2) ?esz data) = {}"
    by simp_all
  have c1: "desc_ptr enc bs = Some (MP_Addr blk off)" using ptr p by simp
  have c2: "p' = MP_Addr blk (off + elem_offset ?esz sizes idx)" unfolding le p by simp
  have c3: "mem_read mem (MP_Addr blk off) (?esz * sizes_count sizes) = Some data" using rdd p by simp
  have c4: "blk \<notin> reach_blocks genv enc mem elemTy v' bs'" unfolding bse using a1 lk by blast
  have c5: "\<forall>idx2 v2. fmlookup elems idx2 = Some v2 \<longrightarrow> idx2 \<noteq> idx \<longrightarrow>
                reach_blocks genv enc mem elemTy v' bs'
                \<inter> reach_blocks genv enc mem elemTy v2 (slice (elem_offset ?esz sizes idx2) ?esz data) = {}"
    unfolding bse using a2 lk by blast
  show ?thesis
    using ty s nf v lk inb ty1e c1 szs c2 c3 bse c4 c5 by (intro exI conjI)
qed

(* One step. The piece of the component (wr_range, wr_reach) is inside the
   piece of the value: what it reaches is reached by the value, and its
   range is inside the value's range or in a block that the value reaches.
   The one place of a walk that the value does not determine, a fixed array
   without elements seen through a view, has no range (wr_range). *)
lemma gnode_step:
  assumes nd: "gnode mem ty q1 v bs"
    and sp: "step_place G genv enc mem ty q1 s q" and t1: "type_at_path genv ty [s] = Some ty'"
    and sg: "step_get v s = Some v'"
  shows "\<exists>bs'. gnode mem ty' q v' bs'
           \<and> wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs
           \<and> inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
proof -
  note rd = gnodeD(1)[OF nd] and rep = gnodeD(2)[OF nd] and own = gnodeD(3)[OF nd] and kind = gnodeD(4)[OF nd]
    and ap = gnodeD(5)[OF nd]
  have pa: "place_apart mem ty v bs q1"
  proof (cases "is_complete_type ty")
    case True
    then show ?thesis unfolding place_apart_def using ap by blast
  next
    case False
    from gnode_view[OF nd False] show ?thesis unfolding place_apart_def by blast
  qed
  from step_place_owned[OF rep rd own pa sp t1 sg] obtain bs' where
    rd': "mem_read mem q (gsz genv enc ty') = Some bs'" and rep': "rep_val genv enc hmap mem ty' v' bs'"
    and own': "val_owned genv enc mem ty' v' bs'" and pa': "place_apart mem ty' v' bs' q" by blast
  note kind' = type_at_path_kind[OF kind t1]
  from mem_read_Some_block[OF rd] obtain b1 o0 where q1: "q1 = MP_Addr b1 o0" by blast
  have main: "(is_complete_type ty' \<longrightarrow> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs'))
              \<and> wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs
              \<and> inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
  proof (cases "is_cast s")
    case True
    then obtain dims' where s: "s = LVPath_ArrayCast dims'" unfolding is_cast_iff by blast
    from t1[unfolded s] obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" by (cases ty) auto
    from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
    from sg[unfolded s v] have match: "sizes_match_dims sizes dims'"
      and v': "v' = CV_Array (allocatable_dims dims') sizes elems"
      by (auto split: if_splits)
    from t1[unfolded ty s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
      and ty': "ty' = CoreTy_Array elemTy dims'"
      by (auto split: if_splits)
    note spc = sp[unfolded ty s step_place_cast]
    note rep1 = rep[unfolded ty v] and rd1 = rd[unfolded ty]
    note rep1' = rep'[unfolded ty' v'] and rd1' = rd'[unfolded ty']
    let ?esz = "gsz genv enc elemTy" and ?P = "enc_ptr_size enc"
    let ?v' = "CV_Array (allocatable_dims dims') sizes elems" and ?v = "CV_Array al sizes elems"
    let ?T = "CoreTy_Array elemTy dims" and ?T' = "CoreTy_Array elemTy dims'"
    have ce: "is_complete_type elemTy" using kind unfolding ty by auto
    show ?thesis
    proof (cases "dims_all_fixed dims' = dims_all_fixed dims")
      case same: True
      (* the same bytes at the same place *)
      with spc have q: "q = q1" by simp
      note S = step_place_sound_cast_same[OF venc rep1 match same alloc, of "allocatable_dims dims'"]
      have gs: "gsz genv enc ?T' = gsz genv enc ?T" by (rule conjunct1[OF conjunct2[OF S]])
      have rr: "reach_blocks genv enc mem ?T' ?v' bs = reach_blocks genv enc mem ?T ?v bs"
        by (rule conjunct2[OF conjunct2[OF S]])
      have be: "bs' = bs" using rd1' rd1 unfolding q gs by simp
      show ?thesis
      proof (cases "dims_all_fixed dims")
        case fx: True
        with same have fx': "dims_all_fixed dims'" by simp
        have cty: "is_complete_type ?T" using ce dims_fixed_no_unknown[OF fx] by simp
        have cty': "is_complete_type ?T'" using ce dims_fixed_no_unknown[OF fx'] by simp
        have "dims_sizes dims' = dims_sizes dims"
          using sizes_match_dims_fixed[OF match fx'] rep_val_FixedArray_E(1)[OF rep1 fx] by simp
        then have "sizes_count (dims_sizes dims') = sizes_count (dims_sizes dims)" by simp
        then have dc: "dims_count dims' = dims_count dims" by simp
        have wrg: "wr_range ?T' q1 bs = wr_range ?T q1 bs"
          unfolding wr_range_def if_P[OF cty] if_P[OF cty'] using fx fx' dc gs by simp
        have wrr: "wr_reach mem ?T' ?v' bs = wr_reach mem ?T ?v bs"
          unfolding wr_reach_def if_P[OF cty] if_P[OF cty'] by (rule rr)
        have K: "is_complete_type ty' \<longrightarrow> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs')"
          unfolding ty' v' be q rr using ap[unfolded ty v, OF cty] by blast
        have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs" unfolding ty' v' ty v be wrr by simp
        have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
          unfolding ty' ty be q wrg by (rule inside_refl)
        show ?thesis using K W I by blast
      next
        case nf: False
        with same have nf': "\<not> dims_all_fixed dims'" by simp
        from rep_val_Desc_E[OF rep1 nf] obtain p where
          D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
             "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
             "length bs = desc_size ?P (length dims)" "desc_dims_ok enc sizes bs"
             "take ?P bs = encode_ptr enc p"
          and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
          and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                             (?esz * sizes_count sizes) data
                             \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                                  rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
          by blast
        have dptr: "desc_ptr enc bs = Some p" by (rule desc_ptr_of_take[OF venc D(8)])
        have dsz: "desc_sizes enc (length dims) bs = Some sizes" by (rule desc_sizes_rep[OF rep1 nf])
        have dsz': "desc_sizes enc (length dims') bs = Some sizes" by (rule desc_sizes_rep[OF rep1'[unfolded be] nf'])
        (* a complete type of the same category comes from a complete type *)
        have cc: "is_complete_type ?T" if c': "is_complete_type ?T'"
        proof (rule ccontr)
          assume inc: "\<not> is_complete_type ?T"
          from gnode_view[OF nd inc[folded ty]] ty have "\<not> allocatable_dims dims" by auto
          with alloc have "\<not> allocatable_dims dims'" by blast
          from complete_fixed[OF c' this] nf' show False by simp
        qed
        have K: "is_complete_type ty' \<longrightarrow> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs')"
        proof
          assume c': "is_complete_type ty'"
          note c = cc[OF c'[unfolded ty']]
          from ap[unfolded ty v, OF c]
          show "\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs'"
            unfolding ty' v' be q rr by blast
        qed
        have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs"
        proof (cases "is_complete_type ?T")
          case True
          have "wr_reach mem ty v bs = reach_blocks genv enc mem ?T ?v bs"
            unfolding ty v wr_reach_def if_P[OF True] ..
          moreover have "wr_reach mem ty' v' bs' \<subseteq> reach_blocks genv enc mem ?T' ?v' bs"
            unfolding ty' v' be by (rule wr_reach_sub)
          ultimately show ?thesis unfolding rr by simp
        next
          case False
          then have inc': "\<not> is_complete_type ?T'" using cc by blast
          show ?thesis unfolding ty' v' ty v be wr_reach_def if_not_P[OF False] if_not_P[OF inc'] rr
            by (rule order_refl)
        qed
        have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
        proof (cases "is_complete_type ?T'")
          case c': True
          note c = cc[OF c']
          have "wr_range ?T' q1 bs = (q1, gsz genv enc ?T')" by (rule wr_range_complete[OF c']) (use nf' in simp)
          moreover have "wr_range ?T q1 bs = (q1, gsz genv enc ?T)" by (rule wr_range_complete[OF c]) (use nf in simp)
          ultimately have "wr_range ?T' q1 bs = wr_range ?T q1 bs" using gs by simp
          then show ?thesis unfolding ty' ty be q by (simp add: inside_refl)
        next
          case inc': False
          have w': "wr_range ?T' q1 bs = (p, ?esz * sizes_count sizes)" by (rule wr_range_desc[OF inc' dptr dsz'])
          show ?thesis
          proof (cases "is_complete_type ?T")
            case inc: False
            have "wr_range ?T q1 bs = (p, ?esz * sizes_count sizes)" by (rule wr_range_desc[OF inc dptr dsz])
            with w' have "wr_range ?T' q1 bs = wr_range ?T q1 bs" by simp
            then show ?thesis unfolding ty' ty be q by (simp add: inside_refl)
          next
            case c: True
            have wr: "wr_reach mem ty v bs = reach_blocks genv enc mem ?T ?v bs"
              unfolding ty v wr_reach_def if_P[OF c] ..
            show ?thesis unfolding ty' be q w'
            proof (rule inside_blockI)
              fix b off assume "fst (p, ?esz * sizes_count sizes) = MP_Addr b off"
              then have dp: "desc_ptr enc bs = Some (MP_Addr b off)" using dptr by simp
              show "b \<in> wr_reach mem ty v bs" unfolding wr by (rule desc_ptr_reach[OF rep1 nf dp])
            qed
          qed
        qed
        show ?thesis using K W I by blast
      qed
    next
      case diff: False
      show ?thesis
      proof (cases "dims_all_fixed dims")
        case fx: True
        (* a view of a fixed array: the data range is the array *)
        have nfx': "\<not> dims_all_fixed dims'" using diff fx by simp
        have cty: "is_complete_type ?T" using ce dims_fixed_no_unknown[OF fx] by simp
        have na': "\<not> allocatable_dims dims'" using alloc dims_all_fixed_not_allocatable[OF fx] by blast
        have inc': "\<not> is_complete_type ?T'" using complete_fixed[OF _ na'] nfx' by blast
        from spc diff fx have vw: "view_desc genv enc mem elemTy dims (length dims') q1 q" by simp
        have in1': "ptr_in {b1} q1" unfolding q1 by simp
        from step_place_sound_cast_view[OF venc rep1 rd1 fx nfx' match alloc vw in1', of "allocatable_dims dims'"]
        obtain bsd where rdd: "mem_read mem q (gsz genv enc ?T') = Some bsd"
          and rsub: "reach_blocks genv enc mem ?T' ?v' bsd \<subseteq> reach_blocks genv enc mem ?T ?v bs \<union> {b1}" by blast
        have bd: "bsd = bs'" using rdd rd1' by simp
        note E = rep_val_FixedArray_E[OF rep1 fx]
        have cnt: "sizes_count sizes = dims_count dims" unfolding E(1) by simp
        have gsd: "gsz genv enc ?T' = desc_size ?P (length dims')" using nfx' by simp
        from vw[unfolded view_desc_def] rd1'[unfolded gsd]
        have tk: "take ?P bs' = encode_ptr enc (if dims_count dims = 0 then MP_Null else q1)" by auto
        have dptr: "desc_ptr enc bs' = Some (if dims_count dims = 0 then MP_Null else q1)"
          by (rule desc_ptr_of_take[OF venc tk])
        have dsz: "desc_sizes enc (length dims') bs' = Some sizes" by (rule desc_sizes_rep[OF rep1' nfx'])
        have wrg': "wr_range ?T' q bs' = (if dims_count dims = 0 then MP_Null else q1, ?esz * sizes_count sizes)"
          by (rule wr_range_desc[OF inc' dptr dsz])
        have wr: "wr_reach mem ty v bs = reach_blocks genv enc mem ?T ?v bs"
          unfolding ty v wr_reach_def if_P[OF cty] ..
        have K: "is_complete_type ty' \<longrightarrow> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs')"
        proof
          assume c: "is_complete_type ty'"
          from c[unfolded ty'] inc' show "\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs'"
            by blast
        qed
        show ?thesis
        proof (cases "dims_count dims = 0")
          case z: True
          have "decode_ptr enc (take ?P bs') = Some MP_Null"
            unfolding tk if_P[OF z] by (rule decode_ptr_encode_ptr[OF venc])
          then have r0: "reach_blocks genv enc mem ?T' ?v' bs' = {}" using nfx' by simp
          have "wr_reach mem ?T' ?v' bs' \<subseteq> {}" using wr_reach_sub[of mem ?T' ?v' bs'] unfolding r0 .
          then have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs" unfolding ty' v' by blast
          have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
            unfolding ty' wrg' if_P[OF z] by (rule inside_null) simp
          show ?thesis using K W I by blast
        next
          case nz: False
          have dq: "desc_ptr enc bs' = Some (MP_Addr b1 o0)" using dptr nz q1 by simp
          have "wr_reach mem ?T' ?v' bs' = reach_blocks genv enc mem ?T' ?v' bs' - {b1}"
            unfolding wr_reach_def if_not_P[OF inc'] dq by simp
          with rsub[unfolded bd] have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs"
            unfolding ty' v' wr by blast
          have nem: "\<not> empty_array ?T" using nz by simp
          have wrg: "wr_range ?T q1 bs = (q1, gsz genv enc ?T)" by (rule wr_range_complete[OF cty nem])
          have gse: "gsz genv enc ?T = ?esz * sizes_count sizes" using fx cnt by simp
          have "wr_range ?T' q bs' = wr_range ?T q1 bs" unfolding wrg' wrg gse if_not_P[OF nz] ..
          then have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
            unfolding ty' ty by (simp add: inside_refl)
          show ?thesis using K W I by blast
        qed
      next
        case nfx: False
        (* the data of a descriptor, as a fixed array *)
        have fx': "dims_all_fixed dims'" using diff nfx by simp
        have cty': "is_complete_type ?T'" using ce dims_fixed_no_unknown[OF fx'] by simp
        from spc diff nfx have place:
          "if dims_count dims' = 0 then q = q1
           else (\<exists>bsd. mem_read mem q1 (desc_size ?P (length dims)) = Some bsd
                    \<and> take ?P bsd = encode_ptr enc q)" by simp
        have sz: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF match fx'])
        have cnt: "sizes_count sizes = dims_count dims'" unfolding sz by simp
        have gs': "gsz genv enc ?T' = ?esz * sizes_count sizes" using fx' cnt by simp
        have gs: "gsz genv enc ?T = desc_size ?P (length dims)" using nfx by simp
        have wr': "wr_reach mem ty' v' bs' = reach_blocks genv enc mem ?T' ?v' bs'"
          unfolding ty' v' wr_reach_def if_P[OF cty'] ..
        show ?thesis
        proof (cases "dims_count dims' = 0")
          case z: True
          (* no elements: the place is the descriptor, and there is no range *)
          have em: "empty_array ?T'" using fx' z by simp
          have r0: "reach_blocks genv enc mem ?T' ?v' bs' = {}" by (rule empty_array_rep(2)[OF rep1' em])
          have K: "is_complete_type ty' \<longrightarrow> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs')"
            unfolding ty' v' r0 by simp
          have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs" unfolding wr' r0 by simp
          have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
            unfolding ty' wr_range_empty[OF cty' em] by (rule inside_null) simp
          show ?thesis using K W I by blast
        next
          case nz: False
          from place nz obtain bsd where rdd: "mem_read mem q1 (desc_size ?P (length dims)) = Some bsd"
            and tk: "take ?P bsd = encode_ptr enc q" by auto
          have bsd: "bsd = bs" using rdd rd1 unfolding gs by simp
          from mem_read_Some_block[OF rd1'] obtain blk off where qa: "q = MP_Addr blk off" by blast
          have dptr: "desc_ptr enc bs = Some (MP_Addr blk off)"
            by (rule desc_ptr_of_take[OF venc tk[unfolded bsd qa]])
          have dsz: "desc_sizes enc (length dims) bs = Some sizes" by (rule desc_sizes_rep[OF rep1 nfx])
          from step_place_sound_cast_data[OF venc rep1 rd1 nfx fx' match place, of "allocatable_dims dims'"]
          obtain bsf where rdf: "mem_read mem q (gsz genv enc ?T') = Some bsf"
            and rsub: "reach_blocks genv enc mem ?T' ?v' bsf \<subseteq> reach_blocks genv enc mem ?T ?v bs" by blast
          have bf: "bsf = bs'" using rdf rd1' by simp
          have nb: "blk \<notin> reach_blocks genv enc mem ?T' ?v' bs'"
            using pa'[unfolded place_apart_def ty' v'] fx' qa by simp
          have K: "is_complete_type ty' \<longrightarrow> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs')"
            unfolding ty' v' qa using nb by simp
          have nem: "\<not> empty_array ?T'" using nz by simp
          have wrg': "wr_range ?T' q bs' = (MP_Addr blk off, ?esz * sizes_count sizes)"
            unfolding wr_range_complete[OF cty' nem] qa gs' ..
          show ?thesis
          proof (cases "is_complete_type ?T")
            case c: True
            have wr: "wr_reach mem ty v bs = reach_blocks genv enc mem ?T ?v bs"
              unfolding ty v wr_reach_def if_P[OF c] ..
            have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs" unfolding wr' wr using rsub[unfolded bf] .
            have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
              unfolding ty' wrg'
            proof (rule inside_blockI)
              fix b off' assume "fst (MP_Addr blk off, ?esz * sizes_count sizes) = MP_Addr b off'"
              then have "b = blk" by simp
              then show "b \<in> wr_reach mem ty v bs" unfolding wr using desc_ptr_reach[OF rep1 nfx dptr] by simp
            qed
            show ?thesis using K W I by blast
          next
            case inc: False
            have "wr_reach mem ty v bs = reach_blocks genv enc mem ?T ?v bs - {blk}"
              unfolding ty v wr_reach_def if_not_P[OF inc] dptr by simp
            then have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs"
              unfolding wr' using rsub[unfolded bf] nb by blast
            have wrg: "wr_range ?T q1 bs = (MP_Addr blk off, ?esz * sizes_count sizes)"
              by (rule wr_range_desc[OF inc dptr dsz])
            have "wr_range ?T' q bs' = wr_range ?T q1 bs" unfolding wrg' wrg ..
            then have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
              unfolding ty' ty by (simp add: inside_refl)
            show ?thesis using K W I by blast
          qed
        qed
      qed
    qed
  next
    case nocast: False
    from step_pathD[OF nd sp t1 sg nocast rd'] obtain l where
      st: "path_step genv enc mem ty bs s = Some (ty', bs', l)" and q: "q = loc_ptr q1 l" by blast
    have sub: "reach_blocks genv enc mem ty' v' bs' \<subseteq> reach_blocks genv enc mem ty v bs"
      by (rule path_step_reach[OF venc rep st sg])
    show ?thesis
    proof (cases l)
      case (PL_Here o1)
      (* a component inside the bytes of a value of complete type *)
      note H = here_step[OF nd st[unfolded PL_Here] sg nocast]
      have qe: "q = MP_Addr b1 (o0 + o1)" unfolding q PL_Here q1 by simp
      have wrg: "wr_range ty q1 bs = (q1, gsz genv enc ty)" by (rule wr_range_complete[OF H(1) H(3)])
      have wr: "wr_reach mem ty v bs = reach_blocks genv enc mem ty v bs" unfolding wr_reach_def if_P[OF H(1)] ..
      have wr': "wr_reach mem ty' v' bs' = reach_blocks genv enc mem ty' v' bs'"
        unfolding wr_reach_def if_P[OF H(2)] ..
      have K: "is_complete_type ty' \<longrightarrow> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs')"
        using ap[OF H(1) q1] sub unfolding qe by auto
      have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs" unfolding wr wr' by (rule sub)
      have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
      proof (cases "empty_array ty'")
        case True
        show ?thesis unfolding wr_range_empty[OF H(2) True] by (rule inside_null) simp
      next
        case False
        show ?thesis unfolding wr_range_complete[OF H(2) False] wrg[unfolded q1] qe q1 inside_def using H(4) by auto
      qed
      show ?thesis using K W I by blast
    next
      case (PL_Mem p')
      (* an element of a descriptor *)
      from desc_elem_step[OF rep own st[unfolded PL_Mem] sg]
      obtain elemTy dims idx al sizes elems blk off data where
        tya: "ty = CoreTy_Array elemTy dims" and se: "s = LVPath_ArrayProj idx" and nf: "\<not> dims_all_fixed dims"
        and ve: "v = CV_Array al sizes elems" and lk: "fmlookup elems idx = Some v'"
        and inb: "index_in_bounds sizes idx" and te: "ty' = elemTy"
        and dptr: "desc_ptr enc bs = Some (MP_Addr blk off)"
        and dsz: "desc_sizes enc (length dims) bs = Some sizes"
        and pe: "p' = MP_Addr blk (off + elem_offset (gsz genv enc elemTy) sizes idx)"
        and rdd: "mem_read mem (MP_Addr blk off) (gsz genv enc elemTy * sizes_count sizes) = Some data"
        and bse: "bs' = slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) data"
        and nb: "blk \<notin> reach_blocks genv enc mem elemTy v' bs'"
        and pw: "\<forall>idx2 v2. fmlookup elems idx2 = Some v2 \<longrightarrow> idx2 \<noteq> idx \<longrightarrow>
                reach_blocks genv enc mem elemTy v' bs'
                \<inter> reach_blocks genv enc mem elemTy v2
                    (slice (elem_offset (gsz genv enc elemTy) sizes idx2) (gsz genv enc elemTy) data) = {}"
        by (elim exE conjE)
      let ?esz = "gsz genv enc elemTy"
      have qe: "q = MP_Addr blk (off + elem_offset ?esz sizes idx)" unfolding q PL_Mem pe by simp
      have cty': "is_complete_type ty'" using kind unfolding tya te by auto
      have wr': "wr_reach mem ty' v' bs' = reach_blocks genv enc mem ty' v' bs'"
        unfolding wr_reach_def if_P[OF cty'] ..
      have nb': "blk \<notin> reach_blocks genv enc mem ty' v' bs'" unfolding te by (rule nb)
      have K: "is_complete_type ty' \<longrightarrow> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty' v' bs')"
        unfolding qe using nb' by simp
      have bin: "blk \<in> reach_blocks genv enc mem ty v bs"
        unfolding tya by (rule desc_ptr_reach[OF rep[unfolded tya] nf dptr])
      show ?thesis
      proof (cases "is_complete_type ty")
        case c: True
        have wr: "wr_reach mem ty v bs = reach_blocks genv enc mem ty v bs" unfolding wr_reach_def if_P[OF c] ..
        have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs" unfolding wr wr' by (rule sub)
        have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
        proof (rule inside_blockI)
          fix b off' assume e: "fst (wr_range ty' q bs') = MP_Addr b off'"
          have "b = blk"
          proof (cases "empty_array ty'")
            case True
            with e wr_range_empty[OF cty' True, of q bs'] show ?thesis by simp
          next
            case False
            with e wr_range_complete[OF cty' False, of q bs'] qe show ?thesis by simp
          qed
          then show "b \<in> wr_reach mem ty v bs" unfolding wr using bin by simp
        qed
        show ?thesis using K W I by blast
      next
        case inc: False
        have "wr_reach mem ty v bs = reach_blocks genv enc mem ty v bs - {blk}"
          unfolding wr_reach_def if_not_P[OF inc] dptr by simp
        then have W: "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs" unfolding wr' using sub nb' by blast
        have wrg: "wr_range ty q1 bs = (MP_Addr blk off, ?esz * sizes_count sizes)"
          unfolding tya by (rule wr_range_desc[OF inc[unfolded tya] dptr dsz])
        have I: "inside (wr_range ty' q bs') (wr_range ty q1 bs) (wr_reach mem ty v bs)"
        proof (cases "empty_array ty'")
          case True
          show ?thesis unfolding wr_range_empty[OF cty' True] by (rule inside_null) simp
        next
          case False
          show ?thesis unfolding wr_range_complete[OF cty' False] wrg qe inside_def
            using elem_offset_bound[OF inb, of ?esz] by (auto simp: te)
        qed
        show ?thesis using K W I by blast
      qed
    qed
  qed
  have "gnode mem ty' q v' bs'" unfolding gnode_def using rd' rep' own' kind' main by blast
  with main show ?thesis by blast
qed

(* A walk. *)
lemma gnode_walk:
  "gnode mem ty q0 v bs \<Longrightarrow> place_of G genv enc mem ty q0 path q \<Longrightarrow> get_value_at_path v path = Inr v'
   \<Longrightarrow> \<exists>ty' bs'. type_at_path genv ty path = Some ty' \<and> gnode mem ty' q v' bs'
          \<and> wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs
          \<and> inside (wr_range ty' q bs') (wr_range ty q0 bs) (wr_reach mem ty v bs)"
proof (induction path arbitrary: ty q0 v bs)
  case Nil
  from Nil.prems(2,3) have e: "q = q0" "v' = v" by simp_all
  show ?case unfolding e
    by (rule exI[of _ ty], rule exI[of _ bs]) (simp add: Nil.prems(1) inside_refl)
next
  case (Cons s rest)
  from Cons.prems(2) obtain qa tya where sp: "step_place G genv enc mem ty q0 s qa"
    and t1: "type_at_path genv ty [s] = Some tya"
    and po: "place_of G genv enc mem tya qa rest q" by auto
  from Cons.prems(3) obtain va where sg: "step_get v s = Some va"
    and g: "get_value_at_path va rest = Inr v'"
    by (auto simp: get_value_at_path_Cons)
  from gnode_step[OF Cons.prems(1) sp t1 sg] obtain bsa where na: "gnode mem tya qa va bsa"
    and wa: "wr_reach mem tya va bsa \<subseteq> wr_reach mem ty v bs"
    and ia: "inside (wr_range tya qa bsa) (wr_range ty q0 bs) (wr_reach mem ty v bs)" by blast
  from Cons.IH[OF na po g] obtain ty' bs' where tp: "type_at_path genv tya rest = Some ty'"
    and n': "gnode mem ty' q v' bs'" and w': "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem tya va bsa"
    and i': "inside (wr_range ty' q bs') (wr_range tya qa bsa) (wr_reach mem tya va bsa)" by blast
  have "type_at_path genv ty (s # rest) = Some ty'"
    unfolding type_at_path_Cons1_Some[OF t1] by (rule tp)
  moreover have "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty v bs" using w' wa by blast
  moreover have "inside (wr_range ty' q bs') (wr_range ty q0 bs) (wr_reach mem ty v bs)"
    by (rule inside_trans[OF i' wa ia])
  ultimately show ?case using n' by blast
qed

(* Two components of one node, by two different steps that are no casts,
   are apart. *)
lemma children_apart:
  assumes nd: "gnode mem ty q0 v bs"
    and sp1: "step_place G1 genv enc mem ty q0 s1 qa" and t1: "type_at_path genv ty [s1] = Some tya"
    and sg1: "step_get v s1 = Some va" and n1: "gnode mem tya qa va bsa"
    and sp2: "step_place G2 genv enc mem ty q0 s2 qb" and t2: "type_at_path genv ty [s2] = Some tyb"
    and sg2: "step_get v s2 = Some vb" and n2: "gnode mem tyb qb vb bsb"
    and ne: "s1 \<noteq> s2" and nc1: "\<not> is_cast s1" and nc2: "\<not> is_cast s2"
  shows "ptr_regions_disjoint (wr_range tya qa bsa) (wr_range tyb qb bsb)
         \<and> wr_reach mem tya va bsa \<inter> wr_reach mem tyb vb bsb = {}
         \<and> \<not> ptr_in (wr_reach mem tyb vb bsb) (fst (wr_range tya qa bsa))
         \<and> \<not> ptr_in (wr_reach mem tya va bsa) (fst (wr_range tyb qb bsb))"
proof -
  note rd = gnodeD(1)[OF nd] and rep = gnodeD(2)[OF nd] and own = gnodeD(3)[OF nd]
  from step_pathD[OF nd sp1 t1 sg1 nc1 gnodeD(1)[OF n1]] obtain l1 where
    st1: "path_step genv enc mem ty bs s1 = Some (tya, bsa, l1)" and qa: "qa = loc_ptr q0 l1" by blast
  from step_pathD[OF nd sp2 t2 sg2 nc2 gnodeD(1)[OF n2]] obtain l2 where
    st2: "path_step genv enc mem ty bs s2 = Some (tyb, bsb, l2)" and qb: "qb = loc_ptr q0 l2" by blast
  from mem_read_Some_block[OF rd] obtain b0 o0 where q0: "q0 = MP_Addr b0 o0" by blast
  show ?thesis
  proof (cases l1)
    case h1: (PL_Here o1)
    note H1 = here_step[OF nd st1[unfolded h1] sg1 nc1]
    show ?thesis
    proof (cases l2)
      case h2: (PL_Here o2)
      note H2 = here_step[OF nd st2[unfolded h2] sg2 nc2]
      note tp = two_parts_apart[OF rep own st1[unfolded h1] sg1 st2[unfolded h2] sg2 ne
                  nc1[unfolded not_is_cast_iff] nc2[unfolded not_is_cast_iff]]
      have wa: "wr_reach mem tya va bsa = reach_blocks genv enc mem tya va bsa"
        unfolding wr_reach_def if_P[OF H1(2)] ..
      have wb: "wr_reach mem tyb vb bsb = reach_blocks genv enc mem tyb vb bsb"
        unfolding wr_reach_def if_P[OF H2(2)] ..
      have sa: "reach_blocks genv enc mem tya va bsa \<subseteq> reach_blocks genv enc mem ty v bs"
        by (rule path_step_reach[OF venc rep st1 sg1])
      have sb: "reach_blocks genv enc mem tyb vb bsb \<subseteq> reach_blocks genv enc mem ty v bs"
        by (rule path_step_reach[OF venc rep st2 sg2])
      have nb0: "b0 \<notin> reach_blocks genv enc mem ty v bs" by (rule gnodeD(5)[OF nd H1(1) q0])
      have qae: "qa = MP_Addr b0 (o0 + o1)" unfolding qa h1 q0 by simp
      have qbe: "qb = MP_Addr b0 (o0 + o2)" unfolding qb h2 q0 by simp
      have fa: "fst (wr_range tya qa bsa) = MP_Null
                \<or> wr_range tya qa bsa = (MP_Addr b0 (o0 + o1), gsz genv enc tya)"
        using wr_range_empty[OF H1(2), of qa bsa] wr_range_complete[OF H1(2), of qa bsa] unfolding qae
        by (cases "empty_array tya") auto
      have fb: "fst (wr_range tyb qb bsb) = MP_Null
                \<or> wr_range tyb qb bsb = (MP_Addr b0 (o0 + o2), gsz genv enc tyb)"
        using wr_range_empty[OF H2(2), of qb bsb] wr_range_complete[OF H2(2), of qb bsb] unfolding qbe
        by (cases "empty_array tyb") auto
      have c1: "ptr_regions_disjoint (wr_range tya qa bsa) (wr_range tyb qb bsb)"
        using fa fb tp(1) by (auto simp: ptr_regions_disjoint_def split: MPtr.splits)
      have c2: "wr_reach mem tya va bsa \<inter> wr_reach mem tyb vb bsb = {}" unfolding wa wb by (rule tp(2))
      have c3: "\<not> ptr_in (wr_reach mem tyb vb bsb) (fst (wr_range tya qa bsa))"
        unfolding wb using fa nb0 sb by auto
      have c4: "\<not> ptr_in (wr_reach mem tya va bsa) (fst (wr_range tyb qb bsb))"
        unfolding wa using fb nb0 sa by auto
      show ?thesis using c1 c2 c3 c4 by blast
    next
      case m2: (PL_Mem pb)
      from desc_elem_step[OF rep own st2[unfolded m2] sg2] H1(5) show ?thesis by blast
    qed
  next
    case m1: (PL_Mem pa)
    from desc_elem_step[OF rep own st1[unfolded m1] sg1]
    obtain elemTy dims idx1 al sizes elems blk off data where
      tye: "ty = CoreTy_Array elemTy dims" and s1e: "s1 = LVPath_ArrayProj idx1" and nf: "\<not> dims_all_fixed dims"
      and ve: "v = CV_Array al sizes elems" and lk1: "fmlookup elems idx1 = Some va"
      and inb1: "index_in_bounds sizes idx1" and te1: "tya = elemTy"
      and dptr: "desc_ptr enc bs = Some (MP_Addr blk off)"
      and dsz: "desc_sizes enc (length dims) bs = Some sizes"
      and pae: "pa = MP_Addr blk (off + elem_offset (gsz genv enc elemTy) sizes idx1)"
      and rdd: "mem_read mem (MP_Addr blk off) (gsz genv enc elemTy * sizes_count sizes) = Some data"
      and bsae: "bsa = slice (elem_offset (gsz genv enc elemTy) sizes idx1) (gsz genv enc elemTy) data"
      and nba: "blk \<notin> reach_blocks genv enc mem elemTy va bsa"
      and pw: "\<forall>idx2 v2. fmlookup elems idx2 = Some v2 \<longrightarrow> idx2 \<noteq> idx1 \<longrightarrow>
              reach_blocks genv enc mem elemTy va bsa
              \<inter> reach_blocks genv enc mem elemTy v2
                  (slice (elem_offset (gsz genv enc elemTy) sizes idx2) (gsz genv enc elemTy) data) = {}"
      by (elim exE conjE)
    let ?esz = "gsz genv enc elemTy"
    show ?thesis
    proof (cases l2)
      case h2: (PL_Here o2)
      from here_step(5)[OF nd st2[unfolded h2] sg2 nc2] tye nf show ?thesis by blast
    next
      case m2: (PL_Mem pb)
      from desc_elem_step[OF rep own st2[unfolded m2] sg2]
      obtain elemTy' dims' idx2 al' sizes' elems' blk' off' data' where
        tye': "ty = CoreTy_Array elemTy' dims'" and s2e: "s2 = LVPath_ArrayProj idx2"
        and ve': "v = CV_Array al' sizes' elems'" and lk2: "fmlookup elems' idx2 = Some vb"
        and inb2: "index_in_bounds sizes' idx2" and te2: "tyb = elemTy'"
        and dptr': "desc_ptr enc bs = Some (MP_Addr blk' off')"
        and pbe: "pb = MP_Addr blk' (off' + elem_offset (gsz genv enc elemTy') sizes' idx2)"
        and rdd': "mem_read mem (MP_Addr blk' off') (gsz genv enc elemTy' * sizes_count sizes') = Some data'"
        and bsbe: "bsb = slice (elem_offset (gsz genv enc elemTy') sizes' idx2) (gsz genv enc elemTy') data'"
        and nbb: "blk' \<notin> reach_blocks genv enc mem elemTy' vb bsb"
        by (elim exE conjE)
      have e1: "elemTy' = elemTy" "dims' = dims" using tye tye' by simp_all
      have e2: "sizes' = sizes" "elems' = elems" using ve ve' by simp_all
      have e3: "blk' = blk" "off' = off" using dptr dptr' by simp_all
      have e4: "data' = data" using rdd rdd' unfolding e1 e2 e3 by simp
      have idne: "idx2 \<noteq> idx1" using ne s1e s2e by auto
      note dj = elem_offset_disjoint[OF inb1 inb2[unfolded e2] idne[symmetric], of ?esz]
      have ce: "is_complete_type elemTy" using gnodeD(4)[OF nd] unfolding tye by auto
      have wa: "wr_reach mem tya va bsa = reach_blocks genv enc mem elemTy va bsa"
        unfolding te1 wr_reach_def if_P[OF ce] ..
      have wb: "wr_reach mem tyb vb bsb = reach_blocks genv enc mem elemTy vb bsb"
        unfolding te2 e1 wr_reach_def if_P[OF ce] ..
      have rj: "reach_blocks genv enc mem elemTy va bsa \<inter> reach_blocks genv enc mem elemTy vb bsb = {}"
        using pw[rule_format, OF lk2[unfolded e2] idne] unfolding bsbe e1 e2 e4 .
      have qae: "qa = MP_Addr blk (off + elem_offset ?esz sizes idx1)" unfolding qa m1 pae by simp
      have qbe: "qb = MP_Addr blk (off + elem_offset ?esz sizes idx2)" unfolding qb m2 pbe e1 e2 e3 by simp
      have fa: "fst (wr_range tya qa bsa) = MP_Null
                \<or> wr_range tya qa bsa = (MP_Addr blk (off + elem_offset ?esz sizes idx1), ?esz)"
        using wr_range_empty[OF ce, of qa bsa] wr_range_complete[OF ce, of qa bsa] unfolding qae te1
        by (cases "empty_array elemTy") auto
      have fb: "fst (wr_range tyb qb bsb) = MP_Null
                \<or> wr_range tyb qb bsb = (MP_Addr blk (off + elem_offset ?esz sizes idx2), ?esz)"
        using wr_range_empty[OF ce, of qb bsb] wr_range_complete[OF ce, of qb bsb] unfolding qbe te2 e1
        by (cases "empty_array elemTy") auto
      have c1: "ptr_regions_disjoint (wr_range tya qa bsa) (wr_range tyb qb bsb)"
        using fa fb dj by (auto simp: ptr_regions_disjoint_def split: MPtr.splits)
      have c2: "wr_reach mem tya va bsa \<inter> wr_reach mem tyb vb bsb = {}" unfolding wa wb by (rule rj)
      have c3: "\<not> ptr_in (wr_reach mem tyb vb bsb) (fst (wr_range tya qa bsa))"
        unfolding wb using fa nbb[unfolded e1 e3] by auto
      have c4: "\<not> ptr_in (wr_reach mem tya va bsa) (fst (wr_range tyb qb bsb))"
        unfolding wa using fb nba by auto
      show ?thesis using c1 c2 c3 c4 by blast
    qed
  qed
qed


section \<open>The piece does not depend on the walk\<close>

(* place_of is a relation: two walks of one path can end at two places
   (twin, SimPlaceUpdate.thy). The piece is the same at both: two views
   have the same data pointer and sizes, and a fixed array with no
   elements has no range and reaches nothing. *)
lemma twin_piece:
  assumes tw: "twin mem ty q q'"
    and rd: "mem_read mem q (gsz genv enc ty) = Some bs" and rep: "rep_val genv enc hmap mem ty v bs"
    and rd': "mem_read mem q' (gsz genv enc ty) = Some bs'" and rep': "rep_val genv enc hmap mem ty v bs'"
    and kind: "is_complete_type ty
               \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy
                     \<and> array_dims_well_kinded dims)"
  shows "wr_range ty q bs = wr_range ty q' bs'" and "wr_reach mem ty v bs = wr_reach mem ty v bs'"
proof -
  have "wr_range ty q bs = wr_range ty q' bs' \<and> wr_reach mem ty v bs = wr_reach mem ty v bs'"
  proof (cases "q = q'")
    case True
    with rd rd' have "bs = bs'" by simp
    with True show ?thesis by simp
  next
    case False
    from twin_arrayD[OF tw False] obtain elemTy dims where a: "ty = CoreTy_Array elemTy dims" by blast
    from rep[unfolded a] obtain al sizes elems where ve: "v = CV_Array al sizes elems" by (cases v) simp_all
    have ce: "is_complete_type elemTy" using kind unfolding a by auto
    from tw[unfolded a] show ?thesis
    proof (cases rule: twin_arrayE)
      case same
      with False show ?thesis by simp
    next
      case zero
      have em: "empty_array ty" unfolding a using zero(2,3) by simp
      have c: "is_complete_type ty" unfolding a using ce dims_fixed_no_unknown[OF zero(2)] by simp
      have "wr_reach mem ty v bs = {}" unfolding wr_reach_def if_P[OF c] by (rule empty_array_rep(2)[OF rep em])
      moreover have "wr_reach mem ty v bs' = {}"
        unfolding wr_reach_def if_P[OF c] by (rule empty_array_rep(2)[OF rep' em])
      ultimately show ?thesis unfolding wr_range_empty[OF c em] by simp
    next
      case (view bsa bsb p)
      have ea: "bsa = bs" using view(3) rd unfolding a by simp
      have eb: "bsb = bs'" using view(4) rd' unfolding a by simp
      note dpa = view(5)[unfolded ea] and dpb = view(6)[unfolded eb]
      have inc: "\<not> is_complete_type (CoreTy_Array elemTy dims)"
        using complete_fixed[OF _ view(1)] view(2) by blast
      have dsa: "desc_sizes enc (length dims) bs = Some sizes" by (rule desc_sizes_rep[OF rep[unfolded a ve] view(2)])
      have dsb: "desc_sizes enc (length dims) bs' = Some sizes" by (rule desc_sizes_rep[OF rep'[unfolded a ve] view(2)])
      have rg: "wr_range ty q bs = wr_range ty q' bs'"
        unfolding a wr_range_desc[OF inc dpa dsa] wr_range_desc[OF inc dpb dsb] ..
      have rr: "reach_blocks genv enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
                = reach_blocks genv enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs'"
        using view(2) dpa dpb by (simp add: desc_ptr_def)
      have "wr_reach mem ty v bs = wr_reach mem ty v bs'"
        unfolding a ve wr_reach_def if_not_P[OF inc] rr dpa dpb ..
      with rg show ?thesis by blast
    qed
  qed
  then show "wr_range ty q bs = wr_range ty q' bs'" and "wr_reach mem ty v bs = wr_reach mem ty v bs'" by blast+
qed


section \<open>Locations in a mutable cell\<close>

(* The cell is the first node. *)
lemma gnode_cell:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and mut: "a \<in> FM_Mut fm"
  shows "\<exists>bsc. gnode (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store st ! a) bsc
           \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
               = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
proof -
  from mut_cell_bytes[OF fr mut] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a)) (gsz genv enc (FM_Typing fm ! a)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and nbc: "fst (FM_Regions fm ! a) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and cr: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
               = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    by (elim exE conjE)
  note cT = mut_complete[OF fr_owned[OF fr] mut]
  have "gnode (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store st ! a) bsc"
    unfolding gnode_def using rdc repc ownc cT nbc by (simp add: region_ptr_def)
  with cr show ?thesis by blast
qed

lemma piece_targetE:
  assumes "piece fm st ms (WT_Target a p q) = Some (rg, X)"
  obtains ty v bs where "type_at_path genv (FM_Typing fm ! a) p = Some ty"
    and "get_value_at_path (IS_Store st ! a) p = Inr v"
    and "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs"
    and "rg = wr_range ty q bs" and "X = wr_reach (MS_Mem ms) ty v bs"
  using assms by (auto simp: piece_def split: option.splits sum.splits)

lemma loc_piece_in_cell:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and mut: "a \<in> FM_Mut fm"
    and lp: "lv_place G fm ms a p q"
    and pc: "piece fm st ms (WT_Target a p q) = Some (rg, X)"
  shows "X \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
    and "\<forall>b off. fst rg = MP_Addr b off \<longrightarrow>
           b \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
           \<or> (b = fst (FM_Regions fm ! a) \<and> snd (FM_Regions fm ! a) \<le> off
               \<and> off + snd rg \<le> snd (FM_Regions fm ! a) + gsz genv enc (FM_Typing fm ! a))"
    and "\<not> ptr_in X (fst rg)"
proof -
  let ?T = "FM_Typing fm ! a" and ?r = "FM_Regions fm ! a" and ?v0 = "IS_Store st ! a"
  let ?C = "cell_reach genv enc (MS_Mem ms) ?T ?v0 ?r"
  from gnode_cell[OF fr mut] obtain bsc where n0: "gnode (MS_Mem ms) ?T (region_ptr ?r) ?v0 bsc"
    and cr: "?C = reach_blocks genv enc (MS_Mem ms) ?T ?v0 bsc" by blast
  note cT = mut_complete[OF fr_owned[OF fr] mut]
  have w0: "wr_reach (MS_Mem ms) ?T ?v0 bsc = ?C" unfolding cr wr_reach_def if_P[OF cT] ..
  from pc obtain ty v bs where tp: "type_at_path genv ?T p = Some ty"
    and gv: "get_value_at_path ?v0 p = Inr v"
    and rdq: "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs"
    and rge: "rg = wr_range ty q bs" and Xe: "X = wr_reach (MS_Mem ms) ty v bs" by (rule piece_targetE)
  from lp have po: "place_of G genv enc (MS_Mem ms) ?T (region_ptr ?r) p q"
    by (simp add: lv_place_plain[OF mut_plain[OF fr_owned[OF fr] mut]])
  from gnode_walk[OF n0 po gv] obtain ty' bs' where tp': "type_at_path genv ?T p = Some ty'"
    and n': "gnode (MS_Mem ms) ty' q v bs'"
    and w': "wr_reach (MS_Mem ms) ty' v bs' \<subseteq> wr_reach (MS_Mem ms) ?T ?v0 bsc"
    and i': "inside (wr_range ty' q bs') (wr_range ?T (region_ptr ?r) bsc) (wr_reach (MS_Mem ms) ?T ?v0 bsc)"
    by blast
  have te: "ty' = ty" using tp tp' by simp
  have be: "bs' = bs" using gnodeD(1)[OF n'] rdq unfolding te by simp
  show "X \<subseteq> ?C" unfolding Xe using w'[unfolded te be w0] .
  show "\<not> ptr_in X (fst rg)" unfolding Xe rge using gnode_range_apart[OF n'[unfolded te be]] .
  show "\<forall>b off. fst rg = MP_Addr b off \<longrightarrow>
           b \<in> ?C \<or> (b = fst ?r \<and> snd ?r \<le> off \<and> off + snd rg \<le> snd ?r + gsz genv enc ?T)"
  proof (intro allI impI)
    fix b off assume e: "fst rg = MP_Addr b off"
    from i'[unfolded te be w0 inside_def, rule_format, OF e[unfolded rge]]
    show "b \<in> ?C \<or> (b = fst ?r \<and> snd ?r \<le> off \<and> off + snd rg \<le> snd ?r + gsz genv enc ?T)"
    proof
      assume "b \<in> ?C"
      then show ?thesis by blast
    next
      assume "\<exists>off1. fst (wr_range ?T (region_ptr ?r) bsc) = MP_Addr b off1 \<and> off1 \<le> off
                \<and> off + snd (wr_range ty q bs) \<le> off1 + snd (wr_range ?T (region_ptr ?r) bsc)"
      then obtain off1 where f: "fst (wr_range ?T (region_ptr ?r) bsc) = MP_Addr b off1" and l1: "off1 \<le> off"
        and l2: "off + snd (wr_range ty q bs) \<le> off1 + snd (wr_range ?T (region_ptr ?r) bsc)" by blast
      have nem: "\<not> empty_array ?T" using f wr_range_empty[OF cT, of "region_ptr ?r" bsc] by auto
      from f l1 l2 show ?thesis unfolding rge wr_range_complete[OF cT nem] region_ptr_def by simp
    qed
  qed
qed

lemma loc_pieces_apart:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and mut: "a \<in> FM_Mut fm"
    and lp1: "lv_place G fm ms a p1 q1" and lp2: "lv_place G fm ms a p2 q2"
    and na: "\<not> lvalues_alias (a, p1) (a, p2)"
    and pc1: "piece fm st ms (WT_Target a p1 q1) = Some (rg1, X1)"
    and pc2: "piece fm st ms (WT_Target a p2 q2) = Some (rg2, X2)"
  shows "ptr_regions_disjoint rg1 rg2" and "X1 \<inter> X2 = {}" and "\<not> ptr_in X2 (fst rg1)"
proof -
  let ?T = "FM_Typing fm ! a" and ?r = "FM_Regions fm ! a" and ?v0 = "IS_Store st ! a"
  let ?rp = "region_ptr ?r" and ?M = "MS_Mem ms"
  from gnode_cell[OF fr mut] obtain bsc where n0: "gnode ?M ?T ?rp ?v0 bsc" by blast
  note rdc = gnodeD(1)[OF n0] and repc = gnodeD(2)[OF n0]
  note pl = mut_plain[OF fr_owned[OF fr] mut]
  from pc1 obtain ty1 v1 bs1 where tp1: "type_at_path genv ?T p1 = Some ty1"
    and gv1: "get_value_at_path ?v0 p1 = Inr v1"
    and rdq1: "mem_read ?M q1 (gsz genv enc ty1) = Some bs1"
    and rge1: "rg1 = wr_range ty1 q1 bs1" and Xe1: "X1 = wr_reach ?M ty1 v1 bs1" by (rule piece_targetE)
  from pc2 obtain ty2 v2 bs2 where tp2: "type_at_path genv ?T p2 = Some ty2"
    and gv2: "get_value_at_path ?v0 p2 = Inr v2"
    and rdq2: "mem_read ?M q2 (gsz genv enc ty2) = Some bs2"
    and rge2: "rg2 = wr_range ty2 q2 bs2" and Xe2: "X2 = wr_reach ?M ty2 v2 bs2" by (rule piece_targetE)
  from lp1 have po1: "place_of G genv enc ?M ?T ?rp p1 q1" by (simp add: lv_place_plain[OF pl])
  from lp2 have po2: "place_of G genv enc ?M ?T ?rp p2 q2" by (simp add: lv_place_plain[OF pl])
  from na have ap1: "\<not> path_prefix (strip_casts p1) (strip_casts p2)"
    and ap2: "\<not> path_prefix (strip_casts p2) (strip_casts p1)"
    unfolding lvalues_alias_def by simp_all
  (* the two paths, without the casts that do not matter, part at a node *)
  from norm_paths_apart[OF ap1 ap2] obtain k s1 r1 s2 r2 where e1: "norm_path p1 = k @ s1 # r1"
    and e2: "norm_path p2 = k @ s2 # r2" and ne: "s1 \<noteq> s2" and nc1: "\<not> is_cast s1" and nc2: "\<not> is_cast s2"
    and nk: "\<forall>s \<in> set k. \<not> is_cast s" by blast
  note P1 = place_of_norm[OF repc rdc po1 gv1, unfolded e1] and P2 = place_of_norm[OF repc rdc po2 gv2, unfolded e2]
  note T1 = type_at_norm_path[OF tp1, unfolded e1] and T2 = type_at_norm_path[OF tp2, unfolded e2]
  note V1 = get_at_norm_path[OF gv1, unfolded e1] and V2 = get_at_norm_path[OF gv2, unfolded e2]
  from place_of_appendD[OF P1] obtain qk tyk where pk: "place_of G genv enc ?M ?T ?rp k qk"
    and tk: "type_at_path genv ?T k = Some tyk"
    and pr1: "place_of G genv enc ?M tyk qk (s1 # r1) q1" by blast
  from place_of_appendD[OF P2] obtain qk' tyk' where pk': "place_of G genv enc ?M ?T ?rp k qk'"
    and tk': "type_at_path genv ?T k = Some tyk'"
    and pr2: "place_of G genv enc ?M tyk' qk' (s2 # r2) q2" by blast
  have tke: "tyk' = tyk" using tk tk' by simp
  from get_value_at_path_appendD[OF V1] obtain vk where gk: "get_value_at_path ?v0 k = Inr vk"
    and gr1: "get_value_at_path vk (s1 # r1) = Inr v1" by blast
  from get_value_at_path_appendD[OF V2] obtain vk' where gk': "get_value_at_path ?v0 k = Inr vk'"
    and gr2: "get_value_at_path vk' (s2 # r2) = Inr v2" by blast
  have vke: "vk' = vk" using gk gk' by simp
  (* the walk to the node has no cast, so it has one place *)
  have nck: "no_cast k" unfolding no_cast_def using nk by (auto simp: is_cast_iff)
  from place_path_loc[OF rdc repc nck gk pk] obtain tyx bsx lx where
    plx: "path_loc genv enc ?M ?T bsc k = Some (tyx, bsx, lx)" and qke: "qk = loc_ptr ?rp lx" by blast
  from place_path_loc[OF rdc repc nck gk pk'] plx have qke': "qk' = qk" unfolding qke by auto
  from gnode_walk[OF n0 pk gk] obtain tyk2 bsk where tk2: "type_at_path genv ?T k = Some tyk2"
    and nk0: "gnode ?M tyk2 qk vk bsk" by blast
  have "tyk2 = tyk" using tk tk2 by simp
  note nS = nk0[unfolded this]
  (* the two components *)
  from pr1 obtain qa tya where spa: "step_place G genv enc ?M tyk qk s1 qa"
    and ta: "type_at_path genv tyk [s1] = Some tya"
    and pa: "place_of G genv enc ?M tya qa r1 q1" by auto
  from pr2[unfolded tke qke'] obtain qb tyb where spb: "step_place G genv enc ?M tyk qk s2 qb"
    and tb: "type_at_path genv tyk [s2] = Some tyb"
    and pb: "place_of G genv enc ?M tyb qb r2 q2" by auto
  from gr1 obtain va where sga: "step_get vk s1 = Some va" and ga: "get_value_at_path va r1 = Inr v1"
    by (auto simp: get_value_at_path_Cons)
  from gr2[unfolded vke] obtain vb where sgb: "step_get vk s2 = Some vb" and gb: "get_value_at_path vb r2 = Inr v2"
    by (auto simp: get_value_at_path_Cons)
  from gnode_step[OF nS spa ta sga] obtain bsa where na': "gnode ?M tya qa va bsa" by blast
  from gnode_step[OF nS spb tb sgb] obtain bsb where nb': "gnode ?M tyb qb vb bsb" by blast
  note C = children_apart[OF nS spa ta sga na' spb tb sgb nb' ne nc1 nc2]
  (* each location is inside its component *)
  from gnode_walk[OF na' pa ga] obtain ty1' bs1' where a1: "type_at_path genv tya r1 = Some ty1'"
    and a2: "gnode ?M ty1' q1 v1 bs1'"
    and a3: "wr_reach ?M ty1' v1 bs1' \<subseteq> wr_reach ?M tya va bsa"
    and a4: "inside (wr_range ty1' q1 bs1') (wr_range tya qa bsa) (wr_reach ?M tya va bsa)" by blast
  from gnode_walk[OF nb' pb gb] obtain ty2' bs2' where b1: "type_at_path genv tyb r2 = Some ty2'"
    and b2: "gnode ?M ty2' q2 v2 bs2'"
    and b3: "wr_reach ?M ty2' v2 bs2' \<subseteq> wr_reach ?M tyb vb bsb"
    and b4: "inside (wr_range ty2' q2 bs2') (wr_range tyb qb bsb) (wr_reach ?M tyb vb bsb)" by blast
  have "type_at_path genv ?T (k @ s1 # r1) = Some ty1'"
    by (simp add: type_at_path_append tk type_at_path_Cons1_Some[OF ta] a1)
  with T1 have t1e: "ty1' = ty1" by simp
  have "type_at_path genv ?T (k @ s2 # r2) = Some ty2'"
    by (simp add: type_at_path_append tk type_at_path_Cons1_Some[OF tb] b1)
  with T2 have t2e: "ty2' = ty2" by simp
  have b1e: "bs1' = bs1" using gnodeD(1)[OF a2] rdq1 unfolding t1e by simp
  have b2e: "bs2' = bs2" using gnodeD(1)[OF b2] rdq2 unfolding t2e by simp
  note I1 = a4[unfolded t1e b1e] and I2 = b4[unfolded t2e b2e]
  note W1 = a3[unfolded t1e b1e] and W2 = b3[unfolded t2e b2e]
  note A = apart_inside[OF C[THEN conjunct1] C[THEN conjunct2, THEN conjunct1]
             C[THEN conjunct2, THEN conjunct2, THEN conjunct1] C[THEN conjunct2, THEN conjunct2, THEN conjunct2] I1 I2]
  show "ptr_regions_disjoint rg1 rg2" unfolding rge1 rge2 by (rule A(1))
  show "X1 \<inter> X2 = {}" unfolding Xe1 Xe2 using W1 W2 C[THEN conjunct2, THEN conjunct1] by blast
  show "\<not> ptr_in X2 (fst rg1)"
  proof
    assume "ptr_in X2 (fst rg1)"
    then have "ptr_in (wr_reach ?M tyb vb bsb) (fst (wr_range ty1 q1 bs1))"
      unfolding Xe2 rge1 by (rule ptr_in_mono[OF _ W2])
    with A(2) show False by simp
  qed
qed

lemma cells_pieces_apart:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and m1: "a1 \<in> FM_Mut fm" and m2: "a2 \<in> FM_Mut fm" and ne: "a1 \<noteq> a2"
    and lp1: "lv_place G fm ms a1 p1 q1" and lp2: "lv_place G fm ms a2 p2 q2"
    and pc1: "piece fm st ms (WT_Target a1 p1 q1) = Some (rg1, X1)"
    and pc2: "piece fm st ms (WT_Target a2 p2 q2) = Some (rg2, X2)"
  shows "ptr_regions_disjoint rg1 rg2" and "X1 \<inter> X2 = {}" and "\<not> ptr_in X2 (fst rg1)"
proof -
  let ?c1 = "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) (FM_Regions fm ! a1)"
  let ?c2 = "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a2) (IS_Store st ! a2) (FM_Regions fm ! a2)"
  let ?r1 = "FM_Regions fm ! a1" and ?r2 = "FM_Regions fm ! a2"
  note A = loc_piece_in_cell[OF fr m1 lp1 pc1] and B = loc_piece_in_cell[OF fr m2 lp2 pc2]
  note mo = fr_owned[OF fr, unfolded mut_owned_def, THEN conjunct2, rule_format]
  from mo[OF m1 m2 ne] have rd: "regions_disjoint ?r1 (gsz genv enc (FM_Typing fm ! a1)) ?r2 (gsz genv enc (FM_Typing fm ! a2))"
    and cc: "?c1 \<inter> ?c2 = {}" and r1c2: "fst ?r1 \<notin> ?c2" by blast+
  from mo[OF m2 m1 ne[symmetric]] have r2c1: "fst ?r2 \<notin> ?c1" by blast
  show x: "X1 \<inter> X2 = {}" using A(1) B(1) cc by blast
  show "\<not> ptr_in X2 (fst rg1)"
  proof
    assume "ptr_in X2 (fst rg1)"
    then obtain b off where e: "fst rg1 = MP_Addr b off" and bX: "b \<in> X2" by (rule ptr_in_AddrE)
    from A(2)[rule_format, OF e] have "b \<in> ?c1 \<or> b = fst ?r1" by blast
    with bX B(1) cc r1c2 show False by blast
  qed
  show "ptr_regions_disjoint rg1 rg2"
  proof (cases "fst rg1")
    case MP_Null
    then show ?thesis by (simp add: ptr_regions_disjoint_def)
  next
    case (MP_Addr b1 o1)
    note e1 = this
    show ?thesis
    proof (cases "fst rg2")
      case MP_Null
      then show ?thesis by (simp add: ptr_regions_disjoint_def e1)
    next
      case (MP_Addr b2 o2)
      from A(2)[rule_format, OF e1] B(2)[rule_format, OF MP_Addr] rd cc r1c2 r2c1
      show ?thesis unfolding ptr_regions_disjoint_def e1 MP_Addr regions_disjoint_def by auto
    qed
  qed
qed

(* A frame with no mutable cell of its own (a callee at its entry): its
   pieces are its targets, which are apart from each other. *)
lemma pieces_ok_targets:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and own: "fm_own fm st = {}" and tg: "targets_ok fm st"
    and lp: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> lv_place G fm ms a p q"
  shows "pieces_ok fm st ms"
proof -
  have tags: "wr_tags fm st = {WT_Target a p q | a p q. (a, p, q) \<in> FM_Wr fm}" unfolding wr_tags_def own by simp
  have mut: "a \<in> FM_Mut fm" if "(a, p, q) \<in> FM_Wr fm" for a p q
    using tg[unfolded targets_ok_def, THEN conjunct1, rule_format, OF that] by simp
  have apart: "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {} \<and> \<not> ptr_in X2 (fst rg1)"
    if t1: "(a1, p1, q1) \<in> FM_Wr fm" and t2: "(a2, p2, q2) \<in> FM_Wr fm" and ne: "(a1, p1, q1) \<noteq> (a2, p2, q2)"
      and pc1: "piece fm st ms (WT_Target a1 p1 q1) = Some (rg1, X1)"
      and pc2: "piece fm st ms (WT_Target a2 p2 q2) = Some (rg2, X2)"
    for a1 p1 q1 a2 p2 q2 rg1 X1 rg2 X2
  proof (cases "a1 = a2")
    case True
    with ne have ne': "(p1, q1) \<noteq> (p2, q2)" by simp
    have na: "\<not> lvalues_alias (a1, p1) (a1, p2)"
      by (rule tg[unfolded targets_ok_def, THEN conjunct2, rule_format, OF t1 t2[folded True] ne'])
    note L = loc_pieces_apart[OF fr mut[OF t1] lp[OF t1] lp[OF t2[folded True]] na pc1 pc2[folded True]]
    show ?thesis using L by blast
  next
    case False
    note L = cells_pieces_apart[OF fr mut[OF t1] mut[OF t2] False lp[OF t1] lp[OF t2] pc1 pc2]
    show ?thesis using L by blast
  qed
  show ?thesis
    unfolding pieces_ok_def tags
  proof (intro conjI ballI allI impI)
    fix t rg X assume t: "t \<in> {WT_Target a p q | a p q. (a, p, q) \<in> FM_Wr fm}" and pc: "piece fm st ms t = Some (rg, X)"
    from t obtain a p q where te: "t = WT_Target a p q" and tw: "(a, p, q) \<in> FM_Wr fm" by blast
    note A = loc_piece_in_cell[OF fr mut[OF tw] lp[OF tw] pc[unfolded te]]
    show "X \<subseteq> FM_Heap fm" using A(1) mut_heap[OF fr_owned[OF fr] mut[OF tw]] by blast
    show "\<not> ptr_in (frame_X fm st ms) (fst rg)"
    proof
      assume "ptr_in (frame_X fm st ms) (fst rg)"
      then obtain b off where e: "fst rg = MP_Addr b off" and bX: "b \<in> frame_X fm st ms" by (rule ptr_in_AddrE)
      from bX obtain t' rg' X' where t': "t' \<in> wr_tags fm st" and pc': "piece fm st ms t' = Some (rg', X')"
        and bX': "b \<in> X'" by (rule frame_X_E)
      from t'[unfolded tags] obtain a' p' q' where te': "t' = WT_Target a' p' q'" and tw': "(a', p', q') \<in> FM_Wr fm"
        by blast
      have pin: "ptr_in X' (fst rg)" unfolding e using bX' by simp
      show False
      proof (cases "(a, p, q) = (a', p', q')")
        case True
        then have "X' = X" using pc pc' te te' by simp
        with pin A(3) show False by simp
      next
        case False
        from apart[OF tw tw' False pc[unfolded te] pc'[unfolded te']] pin show False by blast
      qed
    qed
  next
    fix t1 t2 rg1 X1 rg2 X2
    assume t1: "t1 \<in> {WT_Target a p q | a p q. (a, p, q) \<in> FM_Wr fm}"
      and t2: "t2 \<in> {WT_Target a p q | a p q. (a, p, q) \<in> FM_Wr fm}" and ne: "t1 \<noteq> t2"
      and pc1: "piece fm st ms t1 = Some (rg1, X1)" and pc2: "piece fm st ms t2 = Some (rg2, X2)"
    from t1 obtain a1 p1 q1 where te1: "t1 = WT_Target a1 p1 q1" and tw1: "(a1, p1, q1) \<in> FM_Wr fm" by blast
    from t2 obtain a2 p2 q2 where te2: "t2 = WT_Target a2 p2 q2" and tw2: "(a2, p2, q2) \<in> FM_Wr fm" by blast
    have ne': "(a1, p1, q1) \<noteq> (a2, p2, q2)" using ne te1 te2 by auto
    note L = apart[OF tw1 tw2 ne' pc1[unfolded te1] pc2[unfolded te2]]
    show "ptr_regions_disjoint rg1 rg2" using L by blast
    show "X1 \<inter> X2 = {}" using L by blast
  qed
qed

end

end
