theory SimPlaceSwap
  imports SimPlaceUpdate RepValTwo CoreTypeAcyclic CorePathNorm
begin

(* ========================================================================== *)
(* The exchange of two parts of a value                                       *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* A swap writes at two places of the store the bytes that were at the
   other. Between the two writes the value that holds both places does not
   own what it reaches (both parts are the same value), so the update of a
   node along one path (SimPlaceUpdate.thy) cannot be used twice. Here the
   two writes are taken together.

   This theory has the parts of that argument that are about one node:

    - two writes at disjoint ranges commute (mem_write_commute), so that
      each of the two parts can be updated by its own write from the start
      memory, where both places were found;
    - a leaf at the place of a path from a node: it is a node, it reaches
      no more than the node, and it lies in the bytes of the node or in a
      block that the node reaches (node_leaf);
    - two paths of one type from one value are the same up to casts or
      apart (genv_same_type_paths). *)


section \<open>Two writes at disjoint ranges\<close>

lemma nth_splice:
  assumes "off + length new \<le> length xs" and "i < length xs"
  shows "splice off new xs ! i = (if i < off then xs ! i else if i < off + length new then new ! (i - off) else xs ! i)"
  using assms by (auto simp: splice_def nth_append min_def)

lemma splice_commute:
  assumes a: "o1 + length n1 \<le> o2" and b: "o2 + length n2 \<le> length xs"
  shows "splice o2 n2 (splice o1 n1 xs) = splice o1 n1 (splice o2 n2 xs)"
proof (rule nth_equalityI)
  have l1: "length (splice o1 n1 xs) = length xs" by (rule length_splice) (use a b in simp)
  have l2: "length (splice o2 n2 xs) = length xs" by (rule length_splice[OF b])
  show "length (splice o2 n2 (splice o1 n1 xs)) = length (splice o1 n1 (splice o2 n2 xs))"
    using l1 l2 a b by (simp add: length_splice)
  fix i assume "i < length (splice o2 n2 (splice o1 n1 xs))"
  then have i: "i < length xs" using l1 b by (simp add: length_splice)
  have e1: "splice o2 n2 (splice o1 n1 xs) ! i
            = (if i < o2 then splice o1 n1 xs ! i else if i < o2 + length n2 then n2 ! (i - o2) else splice o1 n1 xs ! i)"
    by (rule nth_splice) (use l1 b i in simp_all)
  have e2: "splice o1 n1 (splice o2 n2 xs) ! i
            = (if i < o1 then splice o2 n2 xs ! i else if i < o1 + length n1 then n1 ! (i - o1) else splice o2 n2 xs ! i)"
    by (rule nth_splice) (use l2 a b i in simp_all)
  have e3: "splice o1 n1 xs ! i = (if i < o1 then xs ! i else if i < o1 + length n1 then n1 ! (i - o1) else xs ! i)"
    by (rule nth_splice) (use a b i in simp_all)
  have e4: "splice o2 n2 xs ! i = (if i < o2 then xs ! i else if i < o2 + length n2 then n2 ! (i - o2) else xs ! i)"
    by (rule nth_splice[OF b i])
  show "splice o2 n2 (splice o1 n1 xs) ! i = splice o1 n1 (splice o2 n2 xs) ! i"
    unfolding e1 e2 e3 e4 using a by auto
qed

lemma mem_write_splice:
  "mem_write m (MP_Addr b off) new = Some m'
   \<longleftrightarrow> (\<exists>bs. fmlookup (MM_Blocks m) b = Some bs \<and> off + length new \<le> length bs
            \<and> m' = m \<lparr> MM_Blocks := fmupd b (splice off new bs) (MM_Blocks m) \<rparr>)"
  by (auto simp: mem_write_def splice_def split: option.splits)

(* Two writes at disjoint ranges can be made in either order. *)
lemma mem_write_commute:
  assumes w1: "mem_write m (MP_Addr b1 o1) n1 = Some m1" and w2: "mem_write m1 (MP_Addr b2 o2) n2 = Some m12"
    and dj: "ptr_regions_disjoint (MP_Addr b1 o1, length n1) (MP_Addr b2 o2, length n2)"
  shows "\<exists>m2. mem_write m (MP_Addr b2 o2) n2 = Some m2 \<and> mem_write m2 (MP_Addr b1 o1) n1 = Some m12"
proof -
  from w1[unfolded mem_write_splice] obtain bs1 where lk1: "fmlookup (MM_Blocks m) b1 = Some bs1"
    and le1: "o1 + length n1 \<le> length bs1"
    and m1: "m1 = m \<lparr> MM_Blocks := fmupd b1 (splice o1 n1 bs1) (MM_Blocks m) \<rparr>" by blast
  from w2[unfolded mem_write_splice] obtain bs2 where lk2: "fmlookup (MM_Blocks m1) b2 = Some bs2"
    and le2: "o2 + length n2 \<le> length bs2"
    and m12: "m12 = m1 \<lparr> MM_Blocks := fmupd b2 (splice o2 n2 bs2) (MM_Blocks m1) \<rparr>" by blast
  show ?thesis
  proof (cases "b1 = b2")
    case False
    from lk2 False have lk2': "fmlookup (MM_Blocks m) b2 = Some bs2" unfolding m1 by simp
    let ?m2 = "m \<lparr> MM_Blocks := fmupd b2 (splice o2 n2 bs2) (MM_Blocks m) \<rparr>"
    have a: "mem_write m (MP_Addr b2 o2) n2 = Some ?m2" unfolding mem_write_splice using lk2' le2 by blast
    have lk1': "fmlookup (MM_Blocks ?m2) b1 = Some bs1" using lk1 False by simp
    have "fmupd b1 (splice o1 n1 bs1) (fmupd b2 (splice o2 n2 bs2) (MM_Blocks m))
          = fmupd b2 (splice o2 n2 bs2) (fmupd b1 (splice o1 n1 bs1) (MM_Blocks m))"
      using False by (rule fmupd_reorder_neq)
    then have e: "m12 = ?m2 \<lparr> MM_Blocks := fmupd b1 (splice o1 n1 bs1) (MM_Blocks ?m2) \<rparr>"
      unfolding m12 m1 by simp
    have b: "mem_write ?m2 (MP_Addr b1 o1) n1 = Some m12" unfolding mem_write_splice using lk1' le1 e by blast
    show ?thesis using a b by blast
  next
    case True
    from lk2 have bs2: "bs2 = splice o1 n1 bs1" unfolding m1 True[symmetric] by simp
    have len2: "length bs2 = length bs1" unfolding bs2 by (rule length_splice[OF le1])
    from dj True have ord: "o1 + length n1 \<le> o2 \<or> o2 + length n2 \<le> o1" by (simp add: ptr_regions_disjoint_def)
    have com: "splice o2 n2 (splice o1 n1 bs1) = splice o1 n1 (splice o2 n2 bs1)"
      using ord
    proof
      assume "o1 + length n1 \<le> o2"
      then show ?thesis by (rule splice_commute) (use le2 len2 in simp)
    next
      assume "o2 + length n2 \<le> o1"
      then show ?thesis by (rule splice_commute[symmetric]) (rule le1)
    qed
    let ?m2 = "m \<lparr> MM_Blocks := fmupd b1 (splice o2 n2 bs1) (MM_Blocks m) \<rparr>"
    have a: "mem_write m (MP_Addr b2 o2) n2 = Some ?m2"
      unfolding mem_write_splice True[symmetric] using lk1 le2 len2 by simp
    have lk1': "fmlookup (MM_Blocks ?m2) b1 = Some (splice o2 n2 bs1)" by simp
    have le1': "o1 + length n1 \<le> length (splice o2 n2 bs1)" using le1 le2 len2 by (simp add: length_splice)
    have e: "m12 = ?m2 \<lparr> MM_Blocks := fmupd b1 (splice o1 n1 (splice o2 n2 bs1)) (MM_Blocks ?m2) \<rparr>"
      unfolding m12 m1 True[symmetric] bs2 com by simp
    have b: "mem_write ?m2 (MP_Addr b1 o1) n1 = Some m12" unfolding mem_write_splice using lk1' le1' e by blast
    show ?thesis using a b by blast
  qed
qed

(* What can be read can be written. *)
lemma mem_read_write_ex:
  assumes "mem_read m (MP_Addr b off) n = Some bs0" and "length new = n"
  shows "\<exists>m'. mem_write m (MP_Addr b off) new = Some m'"
  using assms by (auto simp: mem_read_def mem_write_def split: option.splits if_splits)


context codegen_sim
begin

section \<open>Two paths of one type\<close>

lemma genv_same_type_paths:
  assumes "type_at_path genv t p1 = Some u" and "type_at_path genv t p2 = Some u"
  shows "strip_casts p1 = strip_casts p2
         \<or> (\<not> path_prefix (strip_casts p1) (strip_casts p2) \<and> \<not> path_prefix (strip_casts p2) (strip_casts p1))"
proof -
  from datatypes_acyclic_rank[OF genv_acyclic] obtain r where rk: "dt_rank_ok genv r" by blast
  show ?thesis by (rule same_type_paths[OF rk ctor_in_dt_ctors[OF genv_wf] assms])
qed


section \<open>A leaf of a node\<close>

(* The state of a walk that has a node is represented and owns what it
   reaches. *)
lemma node_state:
  assumes nd: "node mem0 ty1 q1 v1 tyN qN bsN"
  shows "\<exists>bs. mem_read mem0 q1 (gsz genv enc ty1) = Some bs \<and> rep_val genv enc hmap mem0 ty1 v1 bs
              \<and> val_owned genv enc mem0 ty1 v1 bs \<and> place_apart mem0 ty1 v1 bs q1"
proof -
  note own = conjunct1[OF nd[unfolded node_def]]
  from nd[unfolded node_def] consider
     (real) "solid ty1" "tyN = ty1" "qN = q1"
   | (view) elemTy dims dimsN bs where "ty1 = CoreTy_Array elemTy dims" "\<not> dims_all_fixed dims"
        "\<not> allocatable_dims dims" "is_complete_type elemTy" "tyN = CoreTy_Array elemTy dimsN"
        "dims_all_fixed dimsN" "dims_count dimsN \<noteq> 0"
        "mem_read mem0 q1 (gsz genv enc ty1) = Some bs" "rep_val genv enc hmap mem0 ty1 v1 bs"
        "desc_ptr enc bs = Some qN"
    by blast
  then show ?thesis
  proof cases
    case real
    note o = own_atD[OF own[unfolded real(2,3)]]
    have "place_apart mem0 ty1 v1 bsN q1" unfolding place_apart_def using o(4) by blast
    with o(1,2,3) show ?thesis by blast
  next
    case (view elemTy dims dimsN bs)
    from view(9)[unfolded view(1)] obtain al sizes elems where v1: "v1 = CV_Array al sizes elems"
      by (cases v1) simp_all
    note oN = own_atD[OF own[unfolded view(5) v1]]
    have szN: "sizes = dims_sizes dimsN" by (rule rep_val_FixedArray_E(1)[OF oN(2) view(6)])
    have nz: "sizes_count sizes \<noteq> 0" using view(7) unfolding szN by simp
    from desc_parts[OF view(9)[unfolded view(1) v1] view(2) nz] obtain blk od data where
      dp: "desc_ptr enc bs = Some (MP_Addr blk od)"
      and dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)"
      and rdd: "mem_read mem0 (MP_Addr blk od) (gsz genv enc elemTy * sizes_count sizes) = Some data"
      by blast
    from dp view(10) have qN: "qN = MP_Addr blk od" by simp
    have gs: "gsz genv enc (CoreTy_Array elemTy dimsN) = gsz genv enc elemTy * sizes_count sizes"
      using view(6) szN by simp
    have d: "bsN = data" using oN(1)[unfolded qN gs] rdd by simp
    note oe = owned_desc_fixed[OF view(2) view(6) dec rdd nz, of al elems al]
    have vo: "val_owned genv enc mem0 ty1 v1 bs" unfolding view(1) v1 oe
      using oN(3) oN(4)[OF qN] unfolding d by blast
    have ap: "place_apart mem0 ty1 v1 bs q1" unfolding place_apart_def using view(1,2) by blast
    show ?thesis using view(8,9) vo ap by blast
  qed
qed

(* The leaf at the place of a path from a node, at a complete type: it is a
   node; it reaches no more than the node of the start; and its bytes are in
   the bytes of that node or in a block that it reaches. *)
lemma node_leaf:
  assumes nd: "node mem0 ty1 q1 v1 tyN qN bsN" and po: "place_of G genv enc mem0 ty1 q1 rest (MP_Addr b off)"
    and tp: "type_at_path genv ty1 rest = Some ty'" and ct: "is_complete_type ty'"
    and go: "get_value_at_path v1 rest = Inr vo"
  shows "\<exists>bso. mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso
           \<and> own_at mem0 ty' (MP_Addr b off) vo bso
           \<and> reach_blocks genv enc mem0 ty' vo bso \<subseteq> reach_blocks genv enc mem0 tyN v1 bsN
           \<and> (gsz genv enc ty' = 0 \<or> b \<in> reach_blocks genv enc mem0 tyN v1 bsN
               \<or> (\<exists>off0. qN = MP_Addr b off0 \<and> off0 \<le> off \<and> off + gsz genv enc ty' \<le> off0 + gsz genv enc tyN))"
proof -
  from node_state[OF nd] obtain bs where rd: "mem_read mem0 q1 (gsz genv enc ty1) = Some bs"
    and rep: "rep_val genv enc hmap mem0 ty1 v1 bs" and own: "val_owned genv enc mem0 ty1 v1 bs"
    and ap: "place_apart mem0 ty1 v1 bs q1" by blast
  from place_of_sound[OF venc rep rd po go] tp obtain bso where
    rdo: "mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso"
    and repo: "rep_val genv enc hmap mem0 ty' vo bso" by auto
  from place_of_owned_gen[OF rep rd own ap po go] tp rdo have owno: "val_owned genv enc mem0 ty' vo bso" by auto
  note us = update_self[OF go]
  let ?L = "reach_blocks genv enc mem0 ty' vo bso"
  have T: "upd_gen mem0 mem0 b off (gsz genv enc ty') {} ?L ?L tyN qN v1 bsN v1
           \<and> own_at mem0 ty' (MP_Addr b off) vo bso"
  proof (rule place_update_node[where mem = mem0 and mem' = mem0 and bH = b and offH = off
             and nH = "gsz genv enc ty'" and Z = "{}" and vo = vo and bso = bso and bs' = bso,
           OF _ _ _ refl refl ct rdo repo _ owno rdo _ nd po tp us go])
    fix S show "blocks_agree mem0 mem0 S" by (simp add: blocks_agree_def)
  qed simp_all
  note U = upd_genD[OF conjunct1[OF T]]
  show ?thesis using rdo conjunct2[OF T] U(1) U(2) by (intro exI conjI) simp_all
qed

section \<open>A write apart from a value\<close>

(* A write that is apart from the bytes of a value and from the blocks that
   it reaches, or that writes nothing, leaves it as it was. *)
lemma own_at_write_apart:
  assumes rd: "mem_read mem q (gsz genv enc ty) = Some bs" and rep: "rep_val genv enc hmap mem ty v bs"
    and wr: "mem_write mem (MP_Addr b off) new = Some mem'"
    and dj: "new = [] \<or> ptr_regions_disjoint (q, gsz genv enc ty) (MP_Addr b off, length new)"
    and nb: "new = [] \<or> b \<notin> reach_blocks genv enc mem ty v bs"
  shows "mem_read mem' q (gsz genv enc ty) = Some bs"
    and "rep_val genv enc hmap mem' ty v bs"
    and "reach_blocks genv enc mem' ty v bs = reach_blocks genv enc mem ty v bs"
    and "val_owned genv enc mem' ty v bs = val_owned genv enc mem ty v bs"
proof -
  have ag: "blocks_agree mem mem' (reach_blocks genv enc mem ty v bs)"
    by (rule write_blocks_agree[OF wr]) (use nb in auto)
  show "mem_read mem' q (gsz genv enc ty) = Some bs" by (rule write_read_apart[OF wr rd]) (use dj in auto)
  show "rep_val genv enc hmap mem' ty v bs" by (rule rep_val_frame[OF venc rep ag])
  show "reach_blocks genv enc mem' ty v bs = reach_blocks genv enc mem ty v bs" by (rule reach_blocks_agree[OF ag])
  show "val_owned genv enc mem' ty v bs = val_owned genv enc mem ty v bs" by (rule val_owned_agree[OF ag])
qed


section \<open>A part that is updated, and then a write apart from it\<close>

(* The value c at qc owns what it reaches. The bytes of a value v' that owns
   what it reaches are written at the place of a path from it, where the old
   leaf vo was; what v' reaches is apart from what c reaches otherwise. Then
   a second write is made, apart from the bytes of c, from what it reached
   and from what v' reaches. After both, c is the updated value dv: it owns
   what it reaches, which is what c reached without the old leaf, and what
   v' reaches. *)
lemma part_update:
  assumes own: "own_at mem0 tyc qc c bsc" and ctc: "is_complete_type tyc"
    and po: "place_of G genv enc mem0 tyc qc r (MP_Addr b off)"
    and tp: "type_at_path genv tyc r = Some ty'" and ct: "is_complete_type ty'"
    and go: "get_value_at_path c r = Inr vo"
    and rdo: "mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso"
    and upd: "update_value_at_path c r v' = Inr dv"
    and rep': "rep_val genv enc hmap mem0 ty' v' bs'" and ow': "val_owned genv enc mem0 ty' v' bs'"
    and nb: "bs' = [] \<or> b \<notin> reach_blocks genv enc mem0 ty' v' bs'"
    and ap: "reach_blocks genv enc mem0 ty' v' bs'
             \<inter> (reach_blocks genv enc mem0 tyc c bsc - reach_blocks genv enc mem0 ty' vo bso) = {}"
    and wr: "mem_write mem0 (MP_Addr b off) bs' = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr b2 off2) new = Some mem2"
    and dj: "new = [] \<or> ptr_regions_disjoint (qc, gsz genv enc tyc) (MP_Addr b2 off2, length new)"
    and nb2: "new = [] \<or> (b2 \<notin> reach_blocks genv enc mem0 tyc c bsc \<and> b2 \<notin> reach_blocks genv enc mem0 ty' v' bs')"
  shows "\<exists>bs''. mem_read mem2 qc (gsz genv enc tyc) = Some bs'' \<and> rep_val genv enc hmap mem2 tyc dv bs''
           \<and> reach_blocks genv enc mem2 tyc dv bs''
               \<subseteq> (reach_blocks genv enc mem0 tyc c bsc - reach_blocks genv enc mem0 ty' vo bso)
                  \<union> reach_blocks genv enc mem0 ty' v' bs'
           \<and> val_owned genv enc mem2 tyc dv bs''"
proof -
  let ?Y = "(reach_blocks genv enc mem0 tyc c bsc - reach_blocks genv enc mem0 ty' vo bso)
            \<union> reach_blocks genv enc mem0 ty' v' bs'"
  note nd = node_solid[OF solid_complete[OF ctc] own]
  note U = upd_genD[OF place_update_own[OF wr ct rep' ow' nb nd po tp upd go rdo]]
  from U(3) obtain bs1 where rd1: "mem_read mem1 qc (gsz genv enc tyc) = Some bs1"
    and rep1: "rep_val genv enc hmap mem1 tyc dv bs1"
    and imp: "reach_blocks genv enc mem0 ty' v' bs'
                \<inter> (reach_blocks genv enc mem0 tyc c bsc - reach_blocks genv enc mem0 ty' vo bso) = {}
              \<longrightarrow> reach_blocks genv enc mem1 tyc dv bs1 \<subseteq> ?Y \<and> val_owned genv enc mem1 tyc dv bs1"
    by (elim exE conjE)
  note re1 = conjunct1[OF imp[rule_format, OF ap]] and ow1 = conjunct2[OF imp[rule_format, OF ap]]
  have nb3: "new = [] \<or> b2 \<notin> reach_blocks genv enc mem1 tyc dv bs1" using nb2 re1 by blast
  note K = own_at_write_apart[OF rd1 rep1 wr2 dj nb3]
  have re2: "reach_blocks genv enc mem2 tyc dv bs1 \<subseteq> ?Y" unfolding K(3) by (rule re1)
  have ow2: "val_owned genv enc mem2 tyc dv bs1" unfolding K(4) by (rule ow1)
  show ?thesis using K(1) K(2) re2 ow2 by blast
qed


section \<open>Two parts of a value\<close>

(* Two different components inside the bytes of a value that owns what it
   reaches: their bytes are apart, and they reach different blocks. *)
lemma two_parts_apart:
  assumes rep: "rep_val genv enc hmap mem0 ty v bs" and vo: "val_owned genv enc mem0 ty v bs"
    and st1: "path_step genv enc mem0 ty bs s1 = Some (ty1, bs1, PL_Here o1)" and sg1: "step_get v s1 = Some c1"
    and st2: "path_step genv enc mem0 ty bs s2 = Some (ty2, bs2, PL_Here o2)" and sg2: "step_get v s2 = Some c2"
    and ne: "s1 \<noteq> s2"
    and nc1: "\<forall>dims. s1 \<noteq> LVPath_ArrayCast dims" and nc2: "\<forall>dims. s2 \<noteq> LVPath_ArrayCast dims"
  shows "o1 + gsz genv enc ty1 \<le> o2 \<or> o2 + gsz genv enc ty2 \<le> o1"
    and "reach_blocks genv enc mem0 ty1 c1 bs1 \<inter> reach_blocks genv enc mem0 ty2 c2 bs2 = {}"
proof -
  have "(o1 + gsz genv enc ty1 \<le> o2 \<or> o2 + gsz genv enc ty2 \<le> o1)
        \<and> reach_blocks genv enc mem0 ty1 c1 bs1 \<inter> reach_blocks genv enc mem0 ty2 c2 bs2 = {}"
  proof (cases s1)
    case (LVPath_RecordProj f)
    from st1 sg1 obtain ftys fvs where ty: "ty = CoreTy_Record ftys" and v: "v = CV_Record fvs"
      unfolding LVPath_RecordProj by (cases ty; cases v) (auto split: option.splits)
    from st2[unfolded ty] obtain g where s2: "s2 = LVPath_RecordProj g" by (cases s2) auto
    from st1 have fty1: "map_of ftys f = Some ty1"
      and o1: "o1 = field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys f"
      and bs1: "bs1 = slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz genv enc ty1) bs"
      unfolding LVPath_RecordProj ty by (auto split: option.splits)
    from st2 have fty2: "map_of ftys g = Some ty2"
      and o2: "o2 = field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys g"
      and bs2: "bs2 = slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys g) (gsz genv enc ty2) bs"
      unfolding s2 ty by (auto split: option.splits)
    from sg1 have fv1: "map_of fvs f = Some c1" unfolding LVPath_RecordProj v by simp
    from sg2 have fv2: "map_of fvs g = Some c2" unfolding s2 v by simp
    from ne have fg: "f \<noteq> g" unfolding LVPath_RecordProj s2 by simp
    note T = two_fields_apart[OF rep[unfolded ty v] vo[unfolded ty v] fty1 fv1 fty2 fv2 fg]
    show ?thesis unfolding o1 o2 bs1 bs2 using T by blast
  next
    case (LVPath_VariantProj c)
    from sg1 obtain ctor payload where v: "v = CV_Variant ctor payload"
      unfolding LVPath_VariantProj by (cases v) auto
    from sg1 have c: "ctor = c" unfolding LVPath_VariantProj v by (auto split: if_splits)
    from st1 obtain dt args where ty: "ty = CoreTy_Datatype dt args" unfolding LVPath_VariantProj by (cases ty) auto
    from st2[unfolded ty] obtain c2' where s2: "s2 = LVPath_VariantProj c2'" by (cases s2) auto
    from sg2 have "ctor = c2'" unfolding s2 v by (auto split: if_splits)
    with c ne show ?thesis unfolding LVPath_VariantProj s2 by simp
  next
    case (LVPath_ArrayProj i1)
    from st1 sg1 obtain elemTy dims al sizes elems where ty: "ty = CoreTy_Array elemTy dims"
      and v: "v = CV_Array al sizes elems"
      unfolding LVPath_ArrayProj by (cases ty; cases v) (auto split: option.splits)
    from st2[unfolded ty] nc2 obtain i2 where s2: "s2 = LVPath_ArrayProj i2" by (cases s2) auto
    let ?esz = "gsz genv enc elemTy"
    have fx: "dims_all_fixed dims"
    proof (rule ccontr)
      assume "\<not> dims_all_fixed dims"
      with st1 show False unfolding LVPath_ArrayProj ty by (auto split: option.splits if_splits)
    qed
    note E = rep_val_FixedArray_E[OF rep[unfolded ty v] fx]
    from st1 have ty1: "ty1 = elemTy" and o1: "o1 = elem_offset ?esz sizes i1"
      and bs1: "bs1 = slice (elem_offset ?esz sizes i1) ?esz bs" and inb1: "index_in_bounds sizes i1"
      unfolding LVPath_ArrayProj ty E(1) using fx by (auto split: if_splits)
    from st2 have ty2: "ty2 = elemTy" and o2: "o2 = elem_offset ?esz sizes i2"
      and bs2: "bs2 = slice (elem_offset ?esz sizes i2) ?esz bs" and inb2: "index_in_bounds sizes i2"
      unfolding s2 ty E(1) using fx by (auto split: if_splits)
    from sg1 have lk1: "fmlookup elems i1 = Some c1" unfolding LVPath_ArrayProj v by simp
    from sg2 have lk2: "fmlookup elems i2 = Some c2" unfolding s2 v by simp
    from ne have i12: "i1 \<noteq> i2" unfolding LVPath_ArrayProj s2 by simp
    note own_f = vo[unfolded ty v val_owned.simps CoreType.case if_P[OF fx]]
    note disj = conjunct1[OF own_f, rule_format]
    show ?thesis unfolding ty1 ty2 o1 o2 bs1 bs2
      using elem_offset_disjoint[OF inb1 inb2 i12, of ?esz] disj[OF lk1 lk2 i12] by blast
  next
    case (LVPath_ArrayCast dims)
    with nc1 show ?thesis by simp
  qed
  then show "o1 + gsz genv enc ty1 \<le> o2 \<or> o2 + gsz genv enc ty2 \<le> o1"
    and "reach_blocks genv enc mem0 ty1 c1 bs1 \<inter> reach_blocks genv enc mem0 ty2 c2 bs2 = {}" by blast+
qed


section \<open>The exchange of two parts of a node\<close>

(* The node F (a record or a fixed array) owns what it reaches. Two of its
   components, c1 and c2, hold the leaves va and vb, of one complete type,
   at the places of the paths r1 and r2. The bytes of each leaf are written
   at the place of the other. After both writes the bytes of F represent F
   with the two leaves exchanged, which owns what it reaches and reaches no
   more than F did.

   Each component is updated by its own write from the start memory, in
   which both places were found (the two writes commute), and the other
   write is apart from it; then the node is put together from its
   components (RepValTwo.thy). The state between the two writes is not
   used: in it both leaves are the same value. *)
theorem exchange_parts:
  assumes own: "own_at mem0 ty qF v bs" and cty: "is_complete_type ty"
    and st1: "path_step genv enc mem0 ty bs s1 = Some (ty1, bs1, PL_Here o1)" and sg1: "step_get v s1 = Some c1"
    and st2: "path_step genv enc mem0 ty bs s2 = Some (ty2, bs2, PL_Here o2)" and sg2: "step_get v s2 = Some c2"
    and ne: "s1 \<noteq> s2"
    and nc1: "\<forall>dims. s1 \<noteq> LVPath_ArrayCast dims" and nc2: "\<forall>dims. s2 \<noteq> LVPath_ArrayCast dims"
    and po1: "place_of G1 genv enc mem0 ty1 (ptr_off qF o1) r1 (MP_Addr ba offa)"
    and po2: "place_of G2 genv enc mem0 ty2 (ptr_off qF o2) r2 (MP_Addr bb offb)"
    and tp1: "type_at_path genv ty1 r1 = Some ty'" and tp2: "type_at_path genv ty2 r2 = Some ty'"
    and ct: "is_complete_type ty'"
    and go1: "get_value_at_path c1 r1 = Inr va" and go2: "get_value_at_path c2 r2 = Inr vb"
    and rda: "mem_read mem0 (MP_Addr ba offa) (gsz genv enc ty') = Some Ba"
    and rdb: "mem_read mem0 (MP_Addr bb offb) (gsz genv enc ty') = Some Bb"
    and wr1: "mem_write mem0 (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and u1: "update_value_at_path c1 r1 vb = Inr d1" and u2: "update_value_at_path c2 r2 va = Inr d2"
    and sp1: "step_put v s1 d1 = Some w1" and sp2: "step_put w1 s2 d2 = Some w"
  shows "\<exists>bs''. mem_read mem2 qF (gsz genv enc ty) = Some bs'' \<and> rep_val genv enc hmap mem2 ty w bs''
           \<and> reach_blocks genv enc mem2 ty w bs'' \<subseteq> reach_blocks genv enc mem0 ty v bs
           \<and> val_owned genv enc mem2 ty w bs''"
    and "gsz genv enc ty' = 0 \<or> ba \<in> reach_blocks genv enc mem0 ty v bs
         \<or> (\<exists>off0. qF = MP_Addr ba off0 \<and> off0 \<le> offa \<and> offa + gsz genv enc ty' \<le> off0 + gsz genv enc ty)"
    and "gsz genv enc ty' = 0 \<or> bb \<in> reach_blocks genv enc mem0 ty v bs
         \<or> (\<exists>off0. qF = MP_Addr bb off0 \<and> off0 \<le> offb \<and> offb + gsz genv enc ty' \<le> off0 + gsz genv enc ty)"
proof -
  note o = own_atD[OF own]
  from mem_read_Some_block[OF o(1)] obtain bF offF where qF: "qF = MP_Addr bF offF" by blast
  let ?n = "gsz genv enc ty'" and ?n1 = "gsz genv enc ty1" and ?n2 = "gsz genv enc ty2"
  let ?RF = "reach_blocks genv enc mem0 ty v bs"
  let ?R1 = "reach_blocks genv enc mem0 ty1 c1 bs1" and ?R2 = "reach_blocks genv enc mem0 ty2 c2 bs2"
  have nbF: "bF \<notin> ?RF" by (rule o(4)[OF qF])
  have t1: "type_at_path genv ty [s1] = Some ty1" using path_step_type[OF st1, of "[]"] by simp
  have t2: "type_at_path genv ty [s2] = Some ty2" using path_step_type[OF st2, of "[]"] by simp
  have cty1: "is_complete_type ty1" by (rule type_at_step_complete[OF cty t1 nc1])
  have cty2: "is_complete_type ty2" by (rule type_at_step_complete[OF cty t2 nc2])
  note own1 = own_at_step[OF own st1 sg1] and own2 = own_at_step[OF own st2 sg2]
  from path_step_Here[OF venc o(2) st1 sg1] have bs1: "bs1 = slice o1 ?n1 bs" and le1: "o1 + ?n1 \<le> length bs"
    by blast+
  from path_step_Here[OF venc o(2) st2 sg2] have bs2: "bs2 = slice o2 ?n2 bs" and le2: "o2 + ?n2 \<le> length bs"
    by blast+
  have len: "length bs = gsz genv enc ty" by (rule rep_val_length[OF venc o(2)])
  have sub1: "?R1 \<subseteq> ?RF" by (rule path_step_reach[OF venc o(2) st1 sg1])
  have sub2: "?R2 \<subseteq> ?RF" by (rule path_step_reach[OF venc o(2) st2 sg2])
  note A = two_parts_apart[OF o(2) o(3) st1 sg1 st2 sg2 ne nc1 nc2]
  \<comment> \<open>the two leaves\<close>
  have "\<exists>bso. mem_read mem0 (MP_Addr ba offa) ?n = Some bso \<and> own_at mem0 ty' (MP_Addr ba offa) va bso
          \<and> reach_blocks genv enc mem0 ty' va bso \<subseteq> ?R1
          \<and> (?n = 0 \<or> ba \<in> ?R1 \<or> (\<exists>off0. ptr_off qF o1 = MP_Addr ba off0 \<and> off0 \<le> offa \<and> offa + ?n \<le> off0 + ?n1))"
    by (rule node_leaf[OF node_solid[OF solid_complete[OF cty1] own1] po1 tp1 ct go1])
  then obtain Ba' where rda': "mem_read mem0 (MP_Addr ba offa) ?n = Some Ba'"
    and ownA': "own_at mem0 ty' (MP_Addr ba offa) va Ba'"
    and subA': "reach_blocks genv enc mem0 ty' va Ba' \<subseteq> ?R1"
    and whA: "?n = 0 \<or> ba \<in> ?R1 \<or> (\<exists>off0. ptr_off qF o1 = MP_Addr ba off0 \<and> off0 \<le> offa \<and> offa + ?n \<le> off0 + ?n1)"
    by (elim exE conjE)
  have eA: "Ba' = Ba" using rda rda' by simp
  note ownA = ownA'[unfolded eA] and subA = subA'[unfolded eA]
  have "\<exists>bso. mem_read mem0 (MP_Addr bb offb) ?n = Some bso \<and> own_at mem0 ty' (MP_Addr bb offb) vb bso
          \<and> reach_blocks genv enc mem0 ty' vb bso \<subseteq> ?R2
          \<and> (?n = 0 \<or> bb \<in> ?R2 \<or> (\<exists>off0. ptr_off qF o2 = MP_Addr bb off0 \<and> off0 \<le> offb \<and> offb + ?n \<le> off0 + ?n2))"
    by (rule node_leaf[OF node_solid[OF solid_complete[OF cty2] own2] po2 tp2 ct go2])
  then obtain Bb' where rdb': "mem_read mem0 (MP_Addr bb offb) ?n = Some Bb'"
    and ownB': "own_at mem0 ty' (MP_Addr bb offb) vb Bb'"
    and subB': "reach_blocks genv enc mem0 ty' vb Bb' \<subseteq> ?R2"
    and whB: "?n = 0 \<or> bb \<in> ?R2 \<or> (\<exists>off0. ptr_off qF o2 = MP_Addr bb off0 \<and> off0 \<le> offb \<and> offb + ?n \<le> off0 + ?n2)"
    by (elim exE conjE)
  have eB: "Bb' = Bb" using rdb rdb' by simp
  note ownB = ownB'[unfolded eB] and subB = subB'[unfolded eB]
  let ?Xa = "reach_blocks genv enc mem0 ty' va Ba" and ?Xb = "reach_blocks genv enc mem0 ty' vb Bb"
  note oA = own_atD[OF ownA] and oB = own_atD[OF ownB]
  have lenA: "length Ba = ?n" by (rule mem_read_len[OF rda])
  have lenB: "length Bb = ?n" by (rule mem_read_len[OF rdb])
  have whA': "?n = 0 \<or> ba \<in> ?R1 \<or> (ba = bF \<and> offF + o1 \<le> offa \<and> offa + ?n \<le> offF + o1 + ?n1)"
    using whA unfolding qF by auto
  have whB': "?n = 0 \<or> bb \<in> ?R2 \<or> (bb = bF \<and> offF + o2 \<le> offb \<and> offb + ?n \<le> offF + o2 + ?n2)"
    using whB unfolding qF by auto
  have nbaXa: "ba \<notin> ?Xa" by (rule oA(4)[OF refl])
  have nbbXb: "bb \<notin> ?Xb" by (rule oB(4)[OF refl])
  have a_notR2: "?n = 0 \<or> ba \<notin> ?R2" using whA' A(2) sub2 nbF by blast
  have b_notR1: "?n = 0 \<or> bb \<notin> ?R1" using whB' A(2) sub1 nbF by blast
  have ord: "?n = 0 \<or> ba \<noteq> bb \<or> offa + ?n \<le> offb \<or> offb + ?n \<le> offa"
  proof (cases "?n = 0 \<or> ba \<noteq> bb")
    case True
    then show ?thesis by blast
  next
    case False
    then have nz: "?n \<noteq> 0" and e: "ba = bb" by simp_all
    from whA' nz b_notR1 e have ia: "ba = bF \<and> offF + o1 \<le> offa \<and> offa + ?n \<le> offF + o1 + ?n1" by auto
    from whB' nz a_notR2 e have ib: "bb = bF \<and> offF + o2 \<le> offb \<and> offb + ?n \<le> offF + o2 + ?n2" by auto
    from ia ib A(1) show ?thesis by auto
  qed
  have djab: "?n = 0 \<or> ptr_regions_disjoint (MP_Addr ba offa, ?n) (MP_Addr bb offb, ?n)"
    using ord unfolding ptr_regions_disjoint_def by auto
  \<comment> \<open>the bytes of each component and the other leaf\<close>
  have dj1b: "?n = 0 \<or> ptr_regions_disjoint (ptr_off qF o1, ?n1) (MP_Addr bb offb, ?n)"
  proof (cases "?n = 0 \<or> bb \<noteq> bF")
    case True
    then show ?thesis unfolding qF ptr_regions_disjoint_def by auto
  next
    case False
    then have nz: "?n \<noteq> 0" and e: "bb = bF" by simp_all
    from whB' nz e sub2 nbF have "offF + o2 \<le> offb \<and> offb + ?n \<le> offF + o2 + ?n2" by auto
    with A(1) show ?thesis unfolding qF ptr_regions_disjoint_def by auto
  qed
  have dj2a: "?n = 0 \<or> ptr_regions_disjoint (ptr_off qF o2, ?n2) (MP_Addr ba offa, ?n)"
  proof (cases "?n = 0 \<or> ba \<noteq> bF")
    case True
    then show ?thesis unfolding qF ptr_regions_disjoint_def by auto
  next
    case False
    then have nz: "?n \<noteq> 0" and e: "ba = bF" by simp_all
    from whA' nz e sub1 nbF have "offF + o1 \<le> offa \<and> offa + ?n \<le> offF + o1 + ?n1" by auto
    with A(1) show ?thesis unfolding qF ptr_regions_disjoint_def by auto
  qed
  \<comment> \<open>the two writes in the other order\<close>
  have com: "\<exists>m2'. mem_write mem0 (MP_Addr bb offb) Ba = Some m2' \<and> mem_write m2' (MP_Addr ba offa) Bb = Some mem2"
  proof (cases "?n = 0")
    case True
    have a0: "Ba = []" and b0: "Bb = []" using lenA lenB True by simp_all
    have m1: "mem1 = mem0" by (rule write_empty[OF wr1[unfolded b0]])
    have m2: "mem2 = mem1" by (rule write_empty[OF wr2[unfolded a0]])
    from wr2 wr1 show ?thesis unfolding m2 m1 by blast
  next
    case False
    with djab have "ptr_regions_disjoint (MP_Addr ba offa, length Bb) (MP_Addr bb offb, length Ba)"
      unfolding lenA lenB by simp
    from mem_write_commute[OF wr1 wr2 this] show ?thesis .
  qed
  then obtain m2' where wr2': "mem_write mem0 (MP_Addr bb offb) Ba = Some m2'"
    and wr1': "mem_write m2' (MP_Addr ba offa) Bb = Some mem2" by blast
  have z: "Ba = [] \<longleftrightarrow> ?n = 0" "Bb = [] \<longleftrightarrow> ?n = 0" using lenA lenB by auto
  \<comment> \<open>the first component: the first write, then the second apart from it\<close>
  have nb1: "Bb = [] \<or> ba \<notin> ?Xb" using a_notR2 subB z by blast
  have ap1: "?Xb \<inter> (?R1 - ?Xa) = {}" using subB A(2) by blast
  have dj1: "Ba = [] \<or> ptr_regions_disjoint (ptr_off qF o1, ?n1) (MP_Addr bb offb, length Ba)"
    using dj1b z unfolding lenA by blast
  have nb1': "Ba = [] \<or> (bb \<notin> ?R1 \<and> bb \<notin> ?Xb)" using b_notR1 nbbXb z by blast
  have "\<exists>bs''. mem_read mem2 (ptr_off qF o1) ?n1 = Some bs'' \<and> rep_val genv enc hmap mem2 ty1 d1 bs''
           \<and> reach_blocks genv enc mem2 ty1 d1 bs'' \<subseteq> (?R1 - ?Xa) \<union> ?Xb \<and> val_owned genv enc mem2 ty1 d1 bs''"
    by (rule part_update[OF own1 cty1 po1 tp1 ct go1 rda u1 oB(2) oB(3) nb1 ap1 wr1 wr2 dj1 nb1'])
  then obtain bs1'' where rd1'': "mem_read mem2 (ptr_off qF o1) ?n1 = Some bs1''"
    and rep1'': "rep_val genv enc hmap mem2 ty1 d1 bs1''"
    and re1'': "reach_blocks genv enc mem2 ty1 d1 bs1'' \<subseteq> (?R1 - ?Xa) \<union> ?Xb"
    and ow1'': "val_owned genv enc mem2 ty1 d1 bs1''" by (elim exE conjE)
  \<comment> \<open>the second component: the second write, then the first apart from it\<close>
  have nb2: "Ba = [] \<or> bb \<notin> ?Xa" using b_notR1 subA z by blast
  have ap2: "?Xa \<inter> (?R2 - ?Xb) = {}" using subA A(2) by blast
  have dj2: "Bb = [] \<or> ptr_regions_disjoint (ptr_off qF o2, ?n2) (MP_Addr ba offa, length Bb)"
    using dj2a z unfolding lenB by blast
  have nb2': "Bb = [] \<or> (ba \<notin> ?R2 \<and> ba \<notin> ?Xa)" using a_notR2 nbaXa z by blast
  have "\<exists>bs''. mem_read mem2 (ptr_off qF o2) ?n2 = Some bs'' \<and> rep_val genv enc hmap mem2 ty2 d2 bs''
           \<and> reach_blocks genv enc mem2 ty2 d2 bs'' \<subseteq> (?R2 - ?Xb) \<union> ?Xa \<and> val_owned genv enc mem2 ty2 d2 bs''"
    by (rule part_update[OF own2 cty2 po2 tp2 ct go2 rdb u2 oA(2) oA(3) nb2 ap2 wr2' wr1' dj2 nb2'])
  then obtain bs2'' where rd2'': "mem_read mem2 (ptr_off qF o2) ?n2 = Some bs2''"
    and rep2'': "rep_val genv enc hmap mem2 ty2 d2 bs2''"
    and re2'': "reach_blocks genv enc mem2 ty2 d2 bs2'' \<subseteq> (?R2 - ?Xb) \<union> ?Xa"
    and ow2'': "val_owned genv enc mem2 ty2 d2 bs2''" by (elim exE conjE)
  \<comment> \<open>the bytes of the node after both writes\<close>
  from write_read_ex[OF wr1 o(1)] obtain bsm where rdm: "mem_read mem1 qF (gsz genv enc ty) = Some bsm" by blast
  from write_read_ex[OF wr2 rdm] obtain bs'' where rd'': "mem_read mem2 qF (gsz genv enc ty) = Some bs''" by blast
  have len'': "length bs'' = length bs" using mem_read_len[OF rd''] len by simp
  have mid1: "slice o1 ?n1 bs'' = bs1''"
  proof -
    have "mem_read mem2 (ptr_off qF o1) ?n1 = Some (slice o1 ?n1 bs'')"
      by (rule mem_read_sub[OF rd'']) (use le1 len in simp)
    with rd1'' show ?thesis by simp
  qed
  have mid2: "slice o2 ?n2 bs'' = bs2''"
  proof -
    have "mem_read mem2 (ptr_off qF o2) ?n2 = Some (slice o2 ?n2 bs'')"
      by (rule mem_read_sub[OF rd'']) (use le2 len in simp)
    with rd2'' show ?thesis by simp
  qed
  have same: "slice ofs k bs'' = slice ofs k bs"
    if x1: "ofs + k \<le> o1 \<or> o1 + ?n1 \<le> ofs" and x2: "ofs + k \<le> o2 \<or> o2 + ?n2 \<le> ofs" and x3: "ofs + k \<le> length bs"
    for ofs k
  proof -
    have r0: "mem_read mem0 (ptr_off qF ofs) k = Some (slice ofs k bs)"
      by (rule mem_read_sub[OF o(1)]) (use x3 len in simp)
    have da: "length Bb = 0 \<or> ptr_regions_disjoint (ptr_off qF ofs, k) (MP_Addr ba offa, length Bb)"
    proof (cases "?n = 0 \<or> ba \<noteq> bF")
      case True
      then show ?thesis unfolding qF lenB ptr_regions_disjoint_def by auto
    next
      case False
      then have nz: "?n \<noteq> 0" and e: "ba = bF" by simp_all
      from whA' nz e sub1 nbF have "offF + o1 \<le> offa \<and> offa + ?n \<le> offF + o1 + ?n1" by auto
      with x1 show ?thesis unfolding qF lenB ptr_regions_disjoint_def by auto
    qed
    have r1: "mem_read mem1 (ptr_off qF ofs) k = Some (slice ofs k bs)" by (rule write_read_apart[OF wr1 r0 da])
    have db: "length Ba = 0 \<or> ptr_regions_disjoint (ptr_off qF ofs, k) (MP_Addr bb offb, length Ba)"
    proof (cases "?n = 0 \<or> bb \<noteq> bF")
      case True
      then show ?thesis unfolding qF lenA ptr_regions_disjoint_def by auto
    next
      case False
      then have nz: "?n \<noteq> 0" and e: "bb = bF" by simp_all
      from whB' nz e sub2 nbF have "offF + o2 \<le> offb \<and> offb + ?n \<le> offF + o2 + ?n2" by auto
      with x2 show ?thesis unfolding qF lenA ptr_regions_disjoint_def by auto
    qed
    have r2: "mem_read mem2 (ptr_off qF ofs) k = Some (slice ofs k bs)" by (rule write_read_apart[OF wr2 r1 db])
    have "mem_read mem2 (ptr_off qF ofs) k = Some (slice ofs k bs'')"
      by (rule mem_read_sub[OF rd'']) (use x3 len in simp)
    with r2 show ?thesis by simp
  qed
  have frame: "blocks_agree mem0 mem2 S" if s0: "S \<subseteq> ?RF" and s1: "S \<inter> ?R1 = {}" and s2: "S \<inter> ?R2 = {}" for S
  proof -
    have "length Bb = 0 \<or> ba \<notin> S" using whA' s0 s1 nbF unfolding lenB by blast
    then have a: "blocks_agree mem0 mem1 S" by (rule write_blocks_agree[OF wr1])
    have "length Ba = 0 \<or> bb \<notin> S" using whB' s0 s2 nbF unfolding lenA by blast
    then have b: "blocks_agree mem1 mem2 S" by (rule write_blocks_agree[OF wr2])
    from a b show ?thesis unfolding blocks_agree_def by simp
  qed
  let ?Y1 = "(?R1 - ?Xa) \<union> ?Xb" and ?Y2 = "(?R2 - ?Xb) \<union> ?Xa"
  have y12: "?Y1 \<inter> ?Y2 = {}" using A(2) subA subB by blast
  have apart: "(?Y1 \<union> ?Y2) \<inter> (?RF - ?R1 - ?R2) = {}" using subA subB by blast
  have up: "(?RF - ?R1 - ?R2) \<union> ?Y1 \<union> ?Y2 \<subseteq> ?RF" using sub1 sub2 subA subB by blast
  note rep1 = rep1''[folded mid1] and ow1 = ow1''[folded mid1] and re1 = re1''[folded mid1]
  note rep2 = rep2''[folded mid2] and ow2 = ow2''[folded mid2] and re2 = re2''[folded mid2]
  have "rep_val genv enc hmap mem2 ty w bs'' \<and> val_owned genv enc mem2 ty w bs''
        \<and> reach_blocks genv enc mem2 ty w bs'' \<subseteq> (?RF - ?R1 - ?R2) \<union> ?Y1 \<union> ?Y2"
  proof (cases s1)
    case (LVPath_RecordProj f)
    from st1 sg1 obtain ftys fvs where ty: "ty = CoreTy_Record ftys" and v: "v = CV_Record fvs"
      unfolding LVPath_RecordProj by (cases ty; cases v) (auto split: option.splits)
    from st2[unfolded ty] obtain g where s2: "s2 = LVPath_RecordProj g" by (cases s2) auto
    let ?fo = "field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys"
    from st1 have fty1: "map_of ftys f = Some ty1" and o1: "o1 = ?fo f"
      unfolding LVPath_RecordProj ty by (auto split: option.splits)
    from st2 have fty2: "map_of ftys g = Some ty2" and o2: "o2 = ?fo g"
      unfolding s2 ty by (auto split: option.splits)
    from sg1 have fv1: "map_of fvs f = Some c1" unfolding LVPath_RecordProj v by simp
    from sg2 have fv2: "map_of fvs g = Some c2" unfolding s2 v by simp
    from ne have fg: "f \<noteq> g" unfolding LVPath_RecordProj s2 by simp
    from sp1 have w1: "w1 = CV_Record (AList.update f d1 fvs)" unfolding LVPath_RecordProj v using fv1 by simp
    from sp2 have w: "w = CV_Record (AList.update g d2 (AList.update f d1 fvs))"
      unfolding s2 w1 by (auto split: if_splits)
    note R = two_Record_step[OF venc o(2)[unfolded ty v] o(3)[unfolded ty v] fty1 fv1 fty2 fv2 fg refl refl refl
                frame[unfolded ty v bs1 bs2 o1 o2] same[unfolded o1 o2] len''
                rep1[unfolded o1] ow1[unfolded o1] re1[unfolded bs1 o1]
                rep2[unfolded o2] ow2[unfolded o2] re2[unfolded bs2 o2]
                y12[unfolded bs1 bs2 o1 o2] apart[unfolded ty v bs1 bs2 o1 o2]]
    show ?thesis unfolding w ty v bs1 bs2 o1 o2 using R by blast
  next
    case (LVPath_VariantProj c)
    from sg1 obtain ctor payload where v: "v = CV_Variant ctor payload"
      unfolding LVPath_VariantProj by (cases v) auto
    from sg1 have c: "ctor = c" unfolding LVPath_VariantProj v by (auto split: if_splits)
    from st1 obtain dt args where ty: "ty = CoreTy_Datatype dt args" unfolding LVPath_VariantProj by (cases ty) auto
    from st2[unfolded ty] obtain c2' where s2: "s2 = LVPath_VariantProj c2'" by (cases s2) auto
    from sg2 have "ctor = c2'" unfolding s2 v by (auto split: if_splits)
    with c ne show ?thesis unfolding LVPath_VariantProj s2 by simp
  next
    case (LVPath_ArrayProj i1)
    from st1 sg1 obtain elemTy dims al sizes elems where ty: "ty = CoreTy_Array elemTy dims"
      and v: "v = CV_Array al sizes elems"
      unfolding LVPath_ArrayProj by (cases ty; cases v) (auto split: option.splits)
    from st2[unfolded ty] nc2 obtain i2 where s2: "s2 = LVPath_ArrayProj i2" by (cases s2) auto
    let ?esz = "gsz genv enc elemTy"
    have fx: "dims_all_fixed dims"
    proof (rule ccontr)
      assume "\<not> dims_all_fixed dims"
      with st1 show False unfolding LVPath_ArrayProj ty by (auto split: option.splits if_splits)
    qed
    note E = rep_val_FixedArray_E[OF o(2)[unfolded ty v] fx]
    from st1 have ty1: "ty1 = elemTy" and o1: "o1 = elem_offset ?esz sizes i1" and inb1: "index_in_bounds sizes i1"
      unfolding LVPath_ArrayProj ty E(1) using fx by (auto split: if_splits)
    from st2 have ty2: "ty2 = elemTy" and o2: "o2 = elem_offset ?esz sizes i2" and inb2: "index_in_bounds sizes i2"
      unfolding s2 ty E(1) using fx by (auto split: if_splits)
    from sg1 have lk1: "fmlookup elems i1 = Some c1" unfolding LVPath_ArrayProj v by simp
    from sg2 have lk2: "fmlookup elems i2 = Some c2" unfolding s2 v by simp
    from ne have i12: "i1 \<noteq> i2" unfolding LVPath_ArrayProj s2 by simp
    from sp1 have w1: "w1 = CV_Array al sizes (fmupd i1 d1 elems)" unfolding LVPath_ArrayProj v using lk1 by simp
    from sp2 have w: "w = CV_Array al sizes (fmupd i2 d2 (fmupd i1 d1 elems))"
      unfolding s2 w1 by (auto split: if_splits)
    note own_f = o(3)[unfolded ty v val_owned.simps CoreType.case if_P[OF fx]]
    note disj = conjunct1[OF own_f, rule_format]
    have sib: "slice (elem_offset ?esz sizes i) ?esz bs'' = slice (elem_offset ?esz sizes i) ?esz bs
               \<and> blocks_agree mem0 mem2 (reach_blocks genv enc mem0 elemTy u (slice (elem_offset ?esz sizes i) ?esz bs))"
      if n1: "i \<noteq> i1" and n2: "i \<noteq> i2" and lki: "fmlookup elems i = Some u" for i u
    proof -
      have inb: "index_in_bounds sizes i" using lki E(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
      have bnd: "elem_offset ?esz sizes i + ?esz \<le> length bs"
        using elem_offset_bound[OF inb, of ?esz] E(3) by simp
      note e1 = elem_offset_disjoint[OF inb inb1 n1, of ?esz]
      note e2 = elem_offset_disjoint[OF inb inb2 n2, of ?esz]
      have sm: "slice (elem_offset ?esz sizes i) ?esz bs'' = slice (elem_offset ?esz sizes i) ?esz bs"
        by (rule same) (use e1 e2 bnd in \<open>simp_all add: ty1 ty2 o1 o2\<close>)
      have sb: "reach_blocks genv enc mem0 elemTy u (slice (elem_offset ?esz sizes i) ?esz bs) \<subseteq> ?RF"
        unfolding ty v by (rule reach_blocks_FixedArray_elem[OF fx lki])
      have dR1: "reach_blocks genv enc mem0 elemTy u (slice (elem_offset ?esz sizes i) ?esz bs) \<inter> ?R1 = {}"
        unfolding ty1 bs1 o1 by (rule disj[OF lki lk1 n1])
      have dR2: "reach_blocks genv enc mem0 elemTy u (slice (elem_offset ?esz sizes i) ?esz bs) \<inter> ?R2 = {}"
        unfolding ty2 bs2 o2 by (rule disj[OF lki lk2 n2])
      from frame[OF sb dR1 dR2] sm show ?thesis by blast
    qed
    note R = two_FixedArray_step[OF venc o(2)[unfolded ty v] o(3)[unfolded ty v] fx lk1 lk2 i12 refl refl refl
                sib len''
                rep1[unfolded ty1 o1] ow1[unfolded ty1 o1] re1[unfolded ty1 bs1 o1]
                rep2[unfolded ty2 o2] ow2[unfolded ty2 o2] re2[unfolded ty2 bs2 o2]
                y12[unfolded ty1 ty2 bs1 bs2 o1 o2] apart[unfolded ty v ty1 ty2 bs1 bs2 o1 o2], of al]
    show ?thesis unfolding w ty v ty1 ty2 bs1 bs2 o1 o2 using R by blast
  next
    case (LVPath_ArrayCast dims)
    with nc1 show ?thesis by simp
  qed
  with rd'' up show "\<exists>bs''. mem_read mem2 qF (gsz genv enc ty) = Some bs'' \<and> rep_val genv enc hmap mem2 ty w bs''
           \<and> reach_blocks genv enc mem2 ty w bs'' \<subseteq> reach_blocks genv enc mem0 ty v bs
           \<and> val_owned genv enc mem2 ty w bs''" by blast
  show "?n = 0 \<or> ba \<in> ?RF \<or> (\<exists>off0. qF = MP_Addr ba off0 \<and> off0 \<le> offa \<and> offa + ?n \<le> off0 + gsz genv enc ty)"
    using whA' sub1 le1 len unfolding qF by auto
  show "?n = 0 \<or> bb \<in> ?RF \<or> (\<exists>off0. qF = MP_Addr bb off0 \<and> off0 \<le> offb \<and> offb + ?n \<le> off0 + gsz genv enc ty)"
    using whB' sub2 le2 len unfolding qF by auto
qed


section \<open>Two writes as one change of the memory\<close>

(* Two writes that are inside a byte range or in blocks of Z are a change
   of the memory in that range and in the blocks of Z: the three facts of
   the context of SimPlaceUpdate.thy. *)
lemma two_writes_change:
  assumes wr1: "mem_write mem0 (MP_Addr ba offa) n1 = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) n2 = Some mem2"
    and whA: "length n1 = 0 \<or> ba \<in> Z \<or> (ba = bH \<and> offH \<le> offa \<and> offa + length n1 \<le> offH + nH)"
    and whB: "length n2 = 0 \<or> bb \<in> Z \<or> (bb = bH \<and> offH \<le> offb \<and> offb + length n2 \<le> offH + nH)"
  shows "\<And>qu n bsu. mem_read mem0 qu n = Some bsu
                 \<Longrightarrow> nH = 0 \<or> ptr_regions_disjoint (qu, n) (MP_Addr bH offH, nH)
                 \<Longrightarrow> \<not> ptr_in Z qu
                 \<Longrightarrow> mem_read mem2 qu n = Some bsu"
    and "\<And>S. nH = 0 \<or> bH \<notin> S \<Longrightarrow> S \<inter> Z = {} \<Longrightarrow> blocks_agree mem0 mem2 S"
    and "\<And>b dd. fmlookup (MM_Blocks mem0) b = Some dd
                 \<Longrightarrow> \<exists>dd'. fmlookup (MM_Blocks mem2) b = Some dd' \<and> length dd' = length dd"
proof -
  define k1 where "k1 = length n1"
  define k2 where "k2 = length n2"
  note whA' = whA[folded k1_def] and whB' = whB[folded k2_def]
  fix qu n bsu assume rd: "mem_read mem0 qu n = Some bsu"
    and dj: "nH = 0 \<or> ptr_regions_disjoint (qu, n) (MP_Addr bH offH, nH)" and nz: "\<not> ptr_in Z qu"
  from mem_read_Some_block[OF rd] obtain b' o' where qu: "qu = MP_Addr b' o'" by blast
  have d1: "k1 = 0 \<or> ptr_regions_disjoint (qu, n) (MP_Addr ba offa, k1)"
    using whA' dj nz unfolding qu ptr_regions_disjoint_def by auto
  have r1: "mem_read mem1 qu n = Some bsu" by (rule write_read_apart[OF wr1 rd d1[unfolded k1_def]])
  have d2: "k2 = 0 \<or> ptr_regions_disjoint (qu, n) (MP_Addr bb offb, k2)"
    using whB' dj nz unfolding qu ptr_regions_disjoint_def by auto
  show "mem_read mem2 qu n = Some bsu" by (rule write_read_apart[OF wr2 r1 d2[unfolded k2_def]])
next
  define k1 where "k1 = length n1"
  define k2 where "k2 = length n2"
  note whA' = whA[folded k1_def] and whB' = whB[folded k2_def]
  fix S assume a: "nH = 0 \<or> bH \<notin> S" and b: "S \<inter> Z = {}"
  have "k1 = 0 \<or> ba \<notin> S" using whA' a b by auto
  then have x: "blocks_agree mem0 mem1 S" unfolding k1_def by (rule write_blocks_agree[OF wr1])
  have "k2 = 0 \<or> bb \<notin> S" using whB' a b by auto
  then have y: "blocks_agree mem1 mem2 S" unfolding k2_def by (rule write_blocks_agree[OF wr2])
  from x y show "blocks_agree mem0 mem2 S" unfolding blocks_agree_def by simp
next
  fix b dd assume lk: "fmlookup (MM_Blocks mem0) b = Some dd"
  from mem_write_block_length_any[OF wr1 lk] obtain dd1 where lk1: "fmlookup (MM_Blocks mem1) b = Some dd1"
    and l1: "length dd1 = length dd" by blast
  from mem_write_block_length_any[OF wr2 lk1] obtain dd2 where "fmlookup (MM_Blocks mem2) b = Some dd2"
    and "length dd2 = length dd1" by blast
  with l1 show "\<exists>dd'. fmlookup (MM_Blocks mem2) b = Some dd' \<and> length dd' = length dd" by simp
qed


section \<open>The exchange at the state where the two paths part\<close>

(* The type at the end of a path without casts that is not empty. *)
lemma nocast_path_complete:
  "k \<noteq> [] \<Longrightarrow> \<forall>s \<in> set k. \<not> is_cast s \<Longrightarrow> type_at_path genv ty k = Some tyF
   \<Longrightarrow> is_complete_type ty \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy)
   \<Longrightarrow> is_complete_type tyF"
proof (induction k arbitrary: ty)
  case Nil
  then show ?case by simp
next
  case (Cons s k)
  from Cons.prems(3) obtain tya where t1: "type_at_path genv ty [s] = Some tya"
    and tk: "type_at_path genv tya k = Some tyF"
    by (auto simp: type_at_path_Cons1[of genv ty s k] split: option.splits)
  from Cons.prems(2) have nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" and nk: "\<forall>s \<in> set k. \<not> is_cast s"
    by (simp_all add: not_is_cast_iff)
  have ca: "is_complete_type tya"
  proof (cases "is_complete_type ty")
    case True
    then show ?thesis by (rule type_at_step_complete[OF _ t1 nc])
  next
    case False
    with Cons.prems(4) obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims"
      and ce: "is_complete_type elemTy" by blast
    from t1[unfolded ty] nc have "tya = elemTy" by (cases s) (auto split: if_splits)
    with ce show ?thesis by simp
  qed
  show ?case
  proof (cases "k = []")
    case True
    with tk ca show ?thesis by simp
  next
    case False
    show ?thesis by (rule Cons.IH[OF False nk tk]) (use ca in simp)
  qed
qed

lemma node_type_kind:
  assumes "node mem0 ty1 q1 v1 tyN qN bsN"
  shows "is_complete_type ty1 \<or> (\<exists>elemTy dims. ty1 = CoreTy_Array elemTy dims \<and> is_complete_type elemTy)"
  using assms unfolding node_def solid_def by blast

(* Two places of one state with the same node: they are the same place, or
   the state is a view and they are two descriptors with one data pointer. *)
lemma node_pair:
  assumes nd: "node mem0 ty q v tyN qN bsN" and nd2: "node mem0 ty q' v tyN qN bsN"
  shows "q' = q
         \<or> (\<exists>elemTy dims bs bs2. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims
               \<and> mem_read mem0 q (gsz genv enc ty) = Some bs \<and> rep_val genv enc hmap mem0 ty v bs
               \<and> desc_ptr enc bs = Some qN
               \<and> mem_read mem0 q' (gsz genv enc ty) = Some bs2 \<and> rep_val genv enc hmap mem0 ty v bs2
               \<and> desc_ptr enc bs2 = Some qN)"
proof (cases "\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims")
  case False
  from nd[unfolded node_def] False have "qN = q" by blast
  moreover from nd2[unfolded node_def] False have "qN = q'" by blast
  ultimately show ?thesis by simp
next
  case True
  then obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims"
    and na: "\<not> allocatable_dims dims" by blast
  have ns: "\<not> solid ty" unfolding ty solid_def using nf na pu_no_unknown_fixed[of dims] by auto
  from nd[unfolded node_def] ns obtain bs where "mem_read mem0 q (gsz genv enc ty) = Some bs"
    "rep_val genv enc hmap mem0 ty v bs" "desc_ptr enc bs = Some qN" by blast
  moreover from nd2[unfolded node_def] ns obtain bs2 where "mem_read mem0 q' (gsz genv enc ty) = Some bs2"
    "rep_val genv enc hmap mem0 ty v bs2" "desc_ptr enc bs2 = Some qN" by blast
  ultimately show ?thesis using ty nf na by blast
qed

lemma node_pair_twin:
  assumes nd: "node mem0 ty q v tyN qN bsN" and nd2: "node mem0 ty q' v tyN qN bsN"
  shows "twin mem0 ty q q'"
  using node_pair[OF nd nd2]
proof
  assume "q' = q"
  then show ?thesis by simp
next
  assume "\<exists>elemTy dims bs bs2. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims
               \<and> mem_read mem0 q (gsz genv enc ty) = Some bs \<and> rep_val genv enc hmap mem0 ty v bs
               \<and> desc_ptr enc bs = Some qN
               \<and> mem_read mem0 q' (gsz genv enc ty) = Some bs2 \<and> rep_val genv enc hmap mem0 ty v bs2
               \<and> desc_ptr enc bs2 = Some qN"
  then obtain elemTy dims bs bs2 where ty: "ty = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims"
    and na: "\<not> allocatable_dims dims" and rd: "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and dp: "desc_ptr enc bs = Some qN" and rd2: "mem_read mem0 q' (gsz genv enc ty) = Some bs2"
    and dp2: "desc_ptr enc bs2 = Some qN" by blast
  show ?thesis unfolding ty by (rule twin_viewI[OF nf na rd[unfolded ty] rd2[unfolded ty] dp dp2])
qed

(* The two paths start with two different steps that are not casts, from a
   state that has a node (the two walks may start at two places of the
   state: two descriptors of one view). The node is the state itself and the components
   are in its bytes (a record, a fixed array); or it is a descriptor that
   owns its data, and the components are elements of the fixed array of the
   data; or the state is a view and the node is the fixed array, of which
   the components are elements. In each case the node after the two writes
   is the node with the two leaves exchanged, and the two writes are in its
   bytes or in blocks that it reaches. *)
theorem exchange_here:
  assumes nd: "node mem0 tyS qS vS tyN qN bsN" and nd2: "node mem0 tyS qS' vS tyN qN bsN"
    and po1: "place_of G1 genv enc mem0 tyS qS (s1 # r1) (MP_Addr ba offa)"
    and po2: "place_of G2 genv enc mem0 tyS qS' (s2 # r2) (MP_Addr bb offb)"
    and tp1: "type_at_path genv tyS (s1 # r1) = Some ty'" and tp2: "type_at_path genv tyS (s2 # r2) = Some ty'"
    and ct: "is_complete_type ty'"
    and go1: "get_value_at_path vS (s1 # r1) = Inr va" and go2: "get_value_at_path vS (s2 # r2) = Inr vb"
    and rda: "mem_read mem0 (MP_Addr ba offa) (gsz genv enc ty') = Some Ba"
    and rdb: "mem_read mem0 (MP_Addr bb offb) (gsz genv enc ty') = Some Bb"
    and wr1: "mem_write mem0 (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and ne: "s1 \<noteq> s2" and nc1: "\<not> is_cast s1" and nc2: "\<not> is_cast s2"
    and u1: "update_value_at_path vS (s1 # r1) vb = Inr u" and u2: "update_value_at_path u (s2 # r2) va = Inr w"
  shows "\<exists>bs''. mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN w bs''
           \<and> reach_blocks genv enc mem2 tyN w bs'' \<subseteq> reach_blocks genv enc mem0 tyN vS bsN
           \<and> val_owned genv enc mem2 tyN w bs''"
    and "gsz genv enc ty' = 0 \<or> ba \<in> reach_blocks genv enc mem0 tyN vS bsN
         \<or> (\<exists>off0. qN = MP_Addr ba off0 \<and> off0 \<le> offa \<and> offa + gsz genv enc ty' \<le> off0 + gsz genv enc tyN)"
    and "gsz genv enc ty' = 0 \<or> bb \<in> reach_blocks genv enc mem0 tyN vS bsN
         \<or> (\<exists>off0. qN = MP_Addr bb off0 \<and> off0 \<le> offb \<and> offb + gsz genv enc ty' \<le> off0 + gsz genv enc tyN)"
proof -
  let ?n = "gsz genv enc ty'"
  let ?C = "\<lambda>tyX qX vX bsX. \<exists>bs''. mem_read mem2 qX (gsz genv enc tyX) = Some bs'' \<and> rep_val genv enc hmap mem2 tyX w bs''
           \<and> reach_blocks genv enc mem2 tyX w bs'' \<subseteq> reach_blocks genv enc mem0 tyX vX bsX
           \<and> val_owned genv enc mem2 tyX w bs''"
  let ?W = "\<lambda>tyX qX vX bsX b off. ?n = 0 \<or> b \<in> reach_blocks genv enc mem0 tyX vX bsX
         \<or> (\<exists>off0. qX = MP_Addr b off0 \<and> off0 \<le> off \<and> off + ?n \<le> off0 + gsz genv enc tyX)"
  note nc1' = nc1[unfolded not_is_cast_iff] and nc2' = nc2[unfolded not_is_cast_iff]
  \<comment> \<open>the Core side\<close>
  from go1[unfolded get_value_at_path_Cons] obtain c1 where sg1: "step_get vS s1 = Some c1"
    and g1: "get_value_at_path c1 r1 = Inr va" by blast
  from go2[unfolded get_value_at_path_Cons] obtain c2 where sg2: "step_get vS s2 = Some c2"
    and g2: "get_value_at_path c2 r2 = Inr vb" by blast
  from u1[unfolded update_value_at_path_Cons] sg1 obtain d1 where ud1: "update_value_at_path c1 r1 vb = Inr d1"
    and sp1: "step_put vS s1 d1 = Some u" by auto
  have sg2u: "step_get u s2 = Some c2" using step_get_put_other[OF sp1 ne nc1 nc2] sg2 by simp
  from u2[unfolded update_value_at_path_Cons] sg2u obtain d2 where ud2: "update_value_at_path c2 r2 va = Inr d2"
    and sp2: "step_put u s2 d2 = Some w" by auto
  \<comment> \<open>the first step of each walk\<close>
  from po1 obtain qa1 tya where spl1: "step_place G1 genv enc mem0 tyS qS s1 qa1"
    and t1: "type_at_path genv tyS [s1] = Some tya"
    and por1: "place_of G1 genv enc mem0 tya qa1 r1 (MP_Addr ba offa)" by auto
  from po2 obtain qa2 tyb where spl2: "step_place G2 genv enc mem0 tyS qS' s2 qa2"
    and t2: "type_at_path genv tyS [s2] = Some tyb"
    and por2: "place_of G2 genv enc mem0 tyb qa2 r2 (MP_Addr bb offb)" by auto
  have tpr1: "type_at_path genv tya r1 = Some ty'" using tp1 unfolding type_at_path_Cons1_Some[OF t1] .
  have tpr2: "type_at_path genv tyb r2 = Some ty'" using tp2 unfolding type_at_path_Cons1_Some[OF t2] .
  have ncS1: "\<not> (\<exists>elemTy dims dims'. tyS = CoreTy_Array elemTy dims \<and> s1 = LVPath_ArrayCast dims')"
    using nc1' by blast
  have ncS2: "\<not> (\<exists>elemTy dims dims'. tyS = CoreTy_Array elemTy dims \<and> s2 = LVPath_ArrayCast dims')"
    using nc2' by blast
  from spl1[unfolded step_place_other[OF ncS1]] obtain bsS tyx1 bsa1 l1 where
    rdS: "mem_read mem0 qS (gsz genv enc tyS) = Some bsS"
    and stS1: "path_step genv enc mem0 tyS bsS s1 = Some (tyx1, bsa1, l1)" and qa1: "qa1 = loc_ptr qS l1" by blast
  from spl2[unfolded step_place_other[OF ncS2]] obtain bsS' tyx2 bsa2 l2 where
    rdS': "mem_read mem0 qS' (gsz genv enc tyS) = Some bsS'"
    and stS2: "path_step genv enc mem0 tyS bsS' s2 = Some (tyx2, bsa2, l2)" and qa2: "qa2 = loc_ptr qS' l2" by blast
  have tyx1: "tyx1 = tya" using path_step_type[OF stS1, of "[]"] t1 by simp
  have tyx2: "tyx2 = tyb" using path_step_type[OF stS2, of "[]"] t2 by simp
  have lenA: "length Ba = ?n" by (rule mem_read_len[OF rda])
  have lenB: "length Bb = ?n" by (rule mem_read_len[OF rdb])
  have "?C tyN qN vS bsN \<and> ?W tyN qN vS bsN ba offa \<and> ?W tyN qN vS bsN bb offb"
  proof (cases "\<exists>elemTy dims. tyS = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims")
    case False
    \<comment> \<open>the components are in the bytes of the state, which is its node\<close>
    from nd[unfolded node_def] False have real: "solid tyS \<and> tyN = tyS \<and> qN = qS" by blast
    then have tyN: "tyN = tyS" and qN: "qN = qS" by blast+
    from nd2[unfolded node_def] False qN have qe: "qS' = qS" by blast
    note own = conjunct1[OF nd[unfolded node_def], unfolded tyN qN]
    have bsS: "bsS = bsN" using rdS own_atD(1)[OF own] by simp
    have bsS2: "bsS' = bsN" using rdS'[unfolded qe] own_atD(1)[OF own] by simp
    have cS: "is_complete_type tyS" using real False pu_alloc_not_fixed unfolding solid_def by blast
    from stS1 False nc1' obtain o1 where l1: "l1 = PL_Here o1"
      by (cases tyS; cases s1) (auto split: option.splits if_splits)
    from stS2 False nc2' obtain o2 where l2: "l2 = PL_Here o2"
      by (cases tyS; cases s2) (auto split: option.splits if_splits)
    note st1 = stS1[unfolded bsS tyx1 l1] and st2 = stS2[unfolded bsS2 tyx2 l2]
    have por1': "place_of G1 genv enc mem0 tya (ptr_off qS o1) r1 (MP_Addr ba offa)"
      using por1 unfolding qa1 l1 by simp
    have por2': "place_of G2 genv enc mem0 tyb (ptr_off qS o2) r2 (MP_Addr bb offb)"
      using por2 unfolding qa2 l2 qe by simp
    note R = exchange_parts[OF own cS st1 sg1 st2 sg2 ne nc1' nc2' por1' por2' tpr1 tpr2 ct g1 g2 rda rdb wr1 wr2
                 ud1 ud2 sp1 sp2]
    show ?thesis unfolding tyN qN using R by blast
  next
    case True
    then obtain elemTy dims where tyS: "tyS = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims" by blast
    from stS1[unfolded tyS] nc1' obtain i1 where s1: "s1 = LVPath_ArrayProj i1" by (cases s1) auto
    from stS2[unfolded tyS] nc2' obtain i2 where s2: "s2 = LVPath_ArrayProj i2" by (cases s2) auto
    from sg1[unfolded s1] obtain al sizes elems where vS: "vS = CV_Array al sizes elems" by (cases vS) auto
    from sg1 have lk1: "fmlookup elems i1 = Some c1" unfolding s1 vS by simp
    from sg2 have lk2: "fmlookup elems i2 = Some c2" unfolding s2 vS by simp
    let ?esz = "gsz genv enc elemTy"
    let ?eo1 = "elem_offset ?esz sizes i1" and ?eo2 = "elem_offset ?esz sizes i2"
    have tya: "tya = elemTy" using t1[unfolded tyS s1] by simp
    have tyb: "tyb = elemTy" using t2[unfolded tyS s2] by simp
    \<comment> \<open>the components are elements of the fixed array of the data of the descriptor at the state\<close>
    have X: "?C (CoreTy_Array elemTy dimsF) qF vS bsF \<and> ?W (CoreTy_Array elemTy dimsF) qF vS bsF ba offa
             \<and> ?W (CoreTy_Array elemTy dimsF) qF vS bsF bb offb"
      if ownF: "own_at mem0 (CoreTy_Array elemTy dimsF) qF vS bsF" and fxF: "dims_all_fixed dimsF"
        and ce: "is_complete_type elemTy"
        and rdD: "mem_read mem0 qS (gsz genv enc tyS) = Some bsD" and repD: "rep_val genv enc hmap mem0 tyS vS bsD"
        and dpF: "desc_ptr enc bsD = Some qF"
        and rdD': "mem_read mem0 qS' (gsz genv enc tyS) = Some bsD'" and repD': "rep_val genv enc hmap mem0 tyS vS bsD'"
        and dpF': "desc_ptr enc bsD' = Some qF"
      for qF dimsF bsF bsD bsD'
    proof -
      note oF = own_atD[OF ownF[unfolded vS]]
      have fd: "fmdom elems = fset_of_list (all_indices sizes)" using oF(2) by simp
      have inb1: "index_in_bounds sizes i1" using lk1 fd by (metis fmdomI fset_of_list_elem in_all_indices_iff)
      have inb2: "index_in_bounds sizes i2" using lk2 fd by (metis fmdomI fset_of_list_elem in_all_indices_iff)
      have nz: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb1] by simp
      from desc_parts[OF repD[unfolded tyS vS] nf nz] obtain blk od data0 where
        dp0: "desc_ptr enc bsD = Some (MP_Addr blk od)"
        and szs: "desc_sizes enc (length dims) bsD = Some sizes" by blast
      have qF: "qF = MP_Addr blk od" using dp0 dpF by simp
      have dp0': "desc_ptr enc bsD' = Some (MP_Addr blk od)" using dpF' qF by simp
      have szs': "desc_sizes enc (length dims) bsD' = Some sizes"
        by (rule desc_sizes_rep[OF repD'[unfolded tyS vS] nf])
      have bsS: "bsS = bsD" using rdS rdD by simp
      have bsS2: "bsS' = bsD'" using rdS' rdD' by simp
      from stS1[unfolded bsS tyS s1] nf dp0 szs inb1 have l1: "l1 = PL_Mem (ptr_off (MP_Addr blk od) ?eo1)"
        by (auto split: option.splits if_splits)
      from stS2[unfolded bsS2 tyS s2] nf dp0' szs' inb2 have l2: "l2 = PL_Mem (ptr_off (MP_Addr blk od) ?eo2)"
        by (auto split: option.splits if_splits)
      note stF1 = fixed_elem_step[OF oF(2) fxF lk1] and stF2 = fixed_elem_step[OF oF(2) fxF lk2]
      have cF: "is_complete_type (CoreTy_Array elemTy dimsF)" using pu_fixed_no_unknown[OF fxF] ce by simp
      have por1': "place_of G1 genv enc mem0 elemTy (ptr_off qF ?eo1) r1 (MP_Addr ba offa)"
        using por1 unfolding qa1 l1 tya qF by simp
      have por2': "place_of G2 genv enc mem0 elemTy (ptr_off qF ?eo2) r2 (MP_Addr bb offb)"
        using por2 unfolding qa2 l2 tyb qF by simp
      have ncp: "\<forall>dims. LVPath_ArrayProj i \<noteq> LVPath_ArrayCast dims" for i by simp
      note R = exchange_parts[OF ownF[unfolded vS] cF stF1 sg1[unfolded s1 vS] stF2 sg2[unfolded s2 vS]
                   ne[unfolded s1 s2] ncp ncp por1' por2' tpr1[unfolded tya] tpr2[unfolded tyb] ct g1 g2 rda rdb wr1 wr2
                   ud1 ud2 sp1[unfolded s1 vS] sp2[unfolded s2]]
      show ?thesis unfolding vS using R by blast
    qed
    from nd[unfolded node_def] consider
       (real) "solid tyS" "tyN = tyS" "qN = qS"
     | (view) elemTy' dims' dimsN bs where "tyS = CoreTy_Array elemTy' dims'" "\<not> dims_all_fixed dims'"
          "\<not> allocatable_dims dims'" "is_complete_type elemTy'" "tyN = CoreTy_Array elemTy' dimsN"
          "dims_all_fixed dimsN" "dims_count dimsN \<noteq> 0"
          "mem_read mem0 qS (gsz genv enc tyS) = Some bs" "rep_val genv enc hmap mem0 tyS vS bs"
          "desc_ptr enc bs = Some qN"
      by blast
    then show ?thesis
    proof cases
      case (view elemTy' dims' dimsN bs)
      from view(1) tyS have e: "elemTy' = elemTy" and e2: "dims' = dims" by simp_all
      note ownN = conjunct1[OF nd[unfolded node_def], unfolded view(5) e]
      have ns: "\<not> solid tyS" unfolding tyS solid_def using nf view(3)[unfolded e2] pu_no_unknown_fixed[of dims] by auto
      from nd2[unfolded node_def] ns obtain bs2 where rdv2: "mem_read mem0 qS' (gsz genv enc tyS) = Some bs2"
        and repv2: "rep_val genv enc hmap mem0 tyS vS bs2" and dpv2: "desc_ptr enc bs2 = Some qN" by blast
      show ?thesis unfolding view(5) e
        by (rule X[OF ownN view(6) view(4)[unfolded e] view(8) view(9) view(10) rdv2 repv2 dpv2])
    next
      case real
      \<comment> \<open>a descriptor that owns its data: from the fixed array of the data to the descriptor\<close>
      note ownD = conjunct1[OF nd[unfolded node_def], unfolded real(2,3) tyS vS]
      note oD = own_atD[OF ownD]
      note sa = solid_array[OF real(1)[unfolded tyS]]
      from nd2[unfolded node_def] real(3) sa(2) nf tyS have qe: "qS' = qS" by auto
      have fd: "fmdom elems = fset_of_list (all_indices sizes)" using oD(2) by simp
      have inb1: "index_in_bounds sizes i1" using lk1 fd by (metis fmdomI fset_of_list_elem in_all_indices_iff)
      have nz: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb1] by simp
      define dimsF where "dimsF = map CoreDim_Fixed sizes"
      have fxF: "dims_all_fixed dimsF" and mF: "sizes_match_dims sizes dimsF"
        unfolding dimsF_def by (rule pu_fixed_of_sizes, rule pu_match_of_sizes)
      let ?D = "CoreTy_Array elemTy dims" and ?F = "CoreTy_Array elemTy dimsF"
      from own_at_desc_data[OF oD(1) oD(2) oD(3) nf nz fxF mF, of al] obtain blk od data where
        dp: "desc_ptr enc bsN = Some (MP_Addr blk od)"
        and ownF: "own_at mem0 ?F (MP_Addr blk od) (CV_Array al sizes elems) data"
        and re: "reach_blocks genv enc mem0 ?D (CV_Array al sizes elems) bsN
                 = insert blk (reach_blocks genv enc mem0 ?F (CV_Array al sizes elems) data)"
        by blast
      let ?RF = "reach_blocks genv enc mem0 ?F (CV_Array al sizes elems) data"
      note XF = X[OF ownF[folded vS] fxF sa(1) oD(1)[folded tyS] oD(2)[folded tyS vS] dp
                    oD(1)[folded tyS, folded qe] oD(2)[folded tyS vS] dp, unfolded vS]
      from XF obtain bsF'' where rdF'': "mem_read mem2 (MP_Addr blk od) (gsz genv enc ?F) = Some bsF''"
        and repF'': "rep_val genv enc hmap mem2 ?F w bsF''"
        and reF'': "reach_blocks genv enc mem2 ?F w bsF'' \<subseteq> ?RF"
        and owF'': "val_owned genv enc mem2 ?F w bsF''" by (elim exE conjE)
      from XF have wA: "?n = 0 \<or> ba \<in> ?RF \<or> (ba = blk \<and> od \<le> offa \<and> offa + ?n \<le> od + gsz genv enc ?F)"
        and wB: "?n = 0 \<or> bb \<in> ?RF \<or> (bb = blk \<and> od \<le> offb \<and> offb + ?n \<le> od + gsz genv enc ?F)" by auto
      from sp1 lk1 have uu: "u = CV_Array al sizes (fmupd i1 d1 elems)" unfolding s1 vS by simp
      from sp2 have ww: "w = CV_Array al sizes (fmupd i2 d2 (fmupd i1 d1 elems))"
        unfolding s2 uu by (auto split: if_splits)
      note C = two_writes_change[OF wr1 wr2 wA[folded lenB] wB[folded lenA]]
      have ua: "upd_gen mem0 mem2 blk od (gsz genv enc ?F) ?RF ?RF ?RF ?F (MP_Addr blk od)
                  (CV_Array al sizes elems) data (CV_Array al sizes (fmupd i2 d2 (fmupd i1 d1 elems)))"
        unfolding upd_gen_def using rdF'' repF'' reF'' owF'' unfolding ww by auto
      have UD: "upd_gen mem0 mem2 blk od (gsz genv enc ?F) ?RF ?RF ?RF ?D qS
                  (CV_Array al sizes elems) bsN (CV_Array al sizes (fmupd i2 d2 (fmupd i1 d1 elems)))"
        by (rule upd_at_desc[where mem = mem0 and mem' = mem2 and bH = blk and offH = od
                   and nH = "gsz genv enc ?F" and Z = "?RF" and L = "?RF" and X' = "?RF",
                 OF _ _ _ ownD nf nz fxF mF dp own_atD(1)[OF ownF] ua])
           ((rule C(1); assumption), (rule C(2); assumption), (rule C(3); assumption))
      from upd_genD(3)[OF UD] re obtain bs'' where
        rd'': "mem_read mem2 qS (gsz genv enc ?D) = Some bs''" and rep'': "rep_val genv enc hmap mem2 ?D w bs''"
        and re'': "reach_blocks genv enc mem2 ?D w bs'' \<subseteq> reach_blocks genv enc mem0 ?D (CV_Array al sizes elems) bsN"
        and ow'': "val_owned genv enc mem2 ?D w bs''" unfolding ww by auto
      have c: "?C tyN qN vS bsN" unfolding real(2,3) tyS vS using rd'' rep'' re'' ow'' by blast
      have a: "?W tyN qN vS bsN ba offa" unfolding real(2,3) tyS vS re using wA by auto
      have b: "?W tyN qN vS bsN bb offb" unfolding real(2,3) tyS vS re using wB by auto
      from c a b show ?thesis by blast
    qed
  qed
  then show "\<exists>bs''. mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN w bs''
           \<and> reach_blocks genv enc mem2 tyN w bs'' \<subseteq> reach_blocks genv enc mem0 tyN vS bsN
           \<and> val_owned genv enc mem2 tyN w bs''"
    and "gsz genv enc ty' = 0 \<or> ba \<in> reach_blocks genv enc mem0 tyN vS bsN
         \<or> (\<exists>off0. qN = MP_Addr ba off0 \<and> off0 \<le> offa \<and> offa + gsz genv enc ty' \<le> off0 + gsz genv enc tyN)"
    and "gsz genv enc ty' = 0 \<or> bb \<in> reach_blocks genv enc mem0 tyN vS bsN
         \<or> (\<exists>off0. qN = MP_Addr bb off0 \<and> off0 \<le> offb \<and> offb + gsz genv enc ty' \<le> off0 + gsz genv enc tyN)"
    by blast+
qed


section \<open>The exchange below a common prefix\<close>

(* The two paths are a common prefix without casts, two different steps
   that are not casts, and two rests. The state at the end of the prefix is
   a node (exchange_here), and its update is carried up to the node of the
   start by the update along the prefix (place_update_node), with the
   bytes of that state as the range of the change and what it reaches as
   the blocks in which the memory may have changed. *)
theorem exchange_split:
  assumes nd: "node mem0 ty1 q1 v1 tyN qN bsN" and nd2: "node mem0 ty1 q1' v1 tyN qN bsN"
    and po1: "place_of G1 genv enc mem0 ty1 q1 (k @ s1 # r1) (MP_Addr ba offa)"
    and po2: "place_of G2 genv enc mem0 ty1 q1' (k @ s2 # r2) (MP_Addr bb offb)"
    and tp1: "type_at_path genv ty1 (k @ s1 # r1) = Some ty'" and tp2: "type_at_path genv ty1 (k @ s2 # r2) = Some ty'"
    and ct: "is_complete_type ty'"
    and go1: "get_value_at_path v1 (k @ s1 # r1) = Inr va" and go2: "get_value_at_path v1 (k @ s2 # r2) = Inr vb"
    and rda: "mem_read mem0 (MP_Addr ba offa) (gsz genv enc ty') = Some Ba"
    and rdb: "mem_read mem0 (MP_Addr bb offb) (gsz genv enc ty') = Some Bb"
    and wr1: "mem_write mem0 (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and ne: "s1 \<noteq> s2" and nc1: "\<not> is_cast s1" and nc2: "\<not> is_cast s2" and nk: "\<forall>s \<in> set k. \<not> is_cast s"
    and u1: "update_value_at_path v1 (k @ s1 # r1) vb = Inr u"
    and u2: "update_value_at_path u (k @ s2 # r2) va = Inr w"
  shows "\<exists>bs''. mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN w bs''
           \<and> reach_blocks genv enc mem2 tyN w bs'' \<subseteq> reach_blocks genv enc mem0 tyN v1 bsN
           \<and> val_owned genv enc mem2 tyN w bs''"
proof (cases "k = []")
  case True
  show ?thesis
    by (rule exchange_here(1)[OF nd nd2 po1[unfolded True append_Nil] po2[unfolded True append_Nil]
               tp1[unfolded True append_Nil] tp2[unfolded True append_Nil] ct
               go1[unfolded True append_Nil] go2[unfolded True append_Nil] rda rdb wr1 wr2 ne nc1 nc2
               u1[unfolded True append_Nil] u2[unfolded True append_Nil]])
next
  case False
  let ?n = "gsz genv enc ty'"
  from place_of_appendD[OF po1] obtain qF1 tyF where pk1: "place_of G1 genv enc mem0 ty1 q1 k qF1"
    and tk: "type_at_path genv ty1 k = Some tyF"
    and pr1: "place_of G1 genv enc mem0 tyF qF1 (s1 # r1) (MP_Addr ba offa)" by blast
  from place_of_appendD[OF po2] tk obtain qF2 where pk2: "place_of G2 genv enc mem0 ty1 q1' k qF2"
    and pr2: "place_of G2 genv enc mem0 tyF qF2 (s2 # r2) (MP_Addr bb offb)" by auto
  from type_at_path_appendD[OF tp1] tk have tr1: "type_at_path genv tyF (s1 # r1) = Some ty'" by auto
  from type_at_path_appendD[OF tp2] tk have tr2: "type_at_path genv tyF (s2 # r2) = Some ty'" by auto
  from get_value_at_path_appendD[OF go1] obtain vF where gk: "get_value_at_path v1 k = Inr vF"
    and gr1: "get_value_at_path vF (s1 # r1) = Inr va" by blast
  from get_value_at_path_appendD[OF go2] gk have gr2: "get_value_at_path vF (s2 # r2) = Inr vb" by auto
  have cF: "is_complete_type tyF" by (rule nocast_path_complete[OF False nk tk node_type_kind[OF nd]])
  \<comment> \<open>the two walks of the prefix end at one place\<close>
  from node_state[OF nd] obtain bs1 where rd1: "mem_read mem0 q1 (gsz genv enc ty1) = Some bs1"
    and rep1: "rep_val genv enc hmap mem0 ty1 v1 bs1" by blast
  from node_state[OF nd2] obtain bs1' where rd1': "mem_read mem0 q1' (gsz genv enc ty1) = Some bs1'"
    and rep1': "rep_val genv enc hmap mem0 ty1 v1 bs1'" by blast
  have tw: "twin mem0 tyF qF1 qF2"
    by (rule twin_walk[OF node_pair_twin[OF nd nd2] rd1 rep1 rd1' rep1' pk1 pk2 gk tk])
  from place_of_sound[OF venc rep1 rd1 pk1 gk] tk obtain bsF where
    rdF: "mem_read mem0 qF1 (gsz genv enc tyF) = Some bsF" and repF: "rep_val genv enc hmap mem0 tyF vF bsF"
    by auto
  have qeq: "qF2 = qF1"
  proof (rule ccontr)
    assume neq: "qF2 \<noteq> qF1"
    then have neq': "qF1 \<noteq> qF2" by simp
    from twin_arrayD[OF tw neq'] obtain elemTy dims where tyFa: "tyF = CoreTy_Array elemTy dims" by blast
    from tw[unfolded tyFa] show False
    proof (cases rule: twin_arrayE)
      case same
      with neq show False by simp
    next
      case zero
      from gr1[unfolded get_value_at_path_Cons] obtain c1 where sg: "step_get vF s1 = Some c1" by blast
      from repF[unfolded tyFa] obtain al sizes elems where vF: "vF = CV_Array al sizes elems"
        by (cases vF) simp_all
      note E = rep_val_FixedArray_E[OF repF[unfolded tyFa vF] zero(2)]
      from sg nc1 obtain idx where lk: "fmlookup elems idx = Some c1" unfolding vF by (cases s1) auto
      have inb: "index_in_bounds sizes idx" using lk E(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
      from index_in_bounds_count_pos[OF inb] zero(3) E(1) show False by simp
    next
      case (view bsa bsb p)
      from cF[unfolded tyFa] have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by simp
      from pu_no_unknown_fixed[OF this view(1)] view(2) show False by simp
    qed
  qed
  from mem_read_Some_block[OF rdF] obtain bq oq where qF: "qF1 = MP_Addr bq oq" by blast
  note pr1' = pr1[unfolded qF] and pr2' = pr2[unfolded qeq qF] and pk1' = pk1[unfolded qF]
  \<comment> \<open>the state at the end of the prefix is a node\<close>
  have "\<exists>bso. mem_read mem0 (MP_Addr bq oq) (gsz genv enc tyF) = Some bso \<and> own_at mem0 tyF (MP_Addr bq oq) vF bso
          \<and> reach_blocks genv enc mem0 tyF vF bso \<subseteq> reach_blocks genv enc mem0 tyN v1 bsN
          \<and> (gsz genv enc tyF = 0 \<or> bq \<in> reach_blocks genv enc mem0 tyN v1 bsN
               \<or> (\<exists>off0. qN = MP_Addr bq off0 \<and> off0 \<le> oq \<and> oq + gsz genv enc tyF \<le> off0 + gsz genv enc tyN))"
    by (rule node_leaf[OF nd pk1' tk cF gk])
  then obtain bsF' where rdF': "mem_read mem0 (MP_Addr bq oq) (gsz genv enc tyF) = Some bsF'"
    and ownF': "own_at mem0 tyF (MP_Addr bq oq) vF bsF'" by (elim exE conjE)
  have "bsF' = bsF" using rdF rdF' unfolding qF by simp
  note ownF = ownF'[unfolded this]
  note ndF = node_solid[OF solid_complete[OF cF] ownF]
  let ?RF = "reach_blocks genv enc mem0 tyF vF bsF"
  \<comment> \<open>the Core side\<close>
  from update_value_at_path_appendD[OF u1] gk obtain uF where
    ur1: "update_value_at_path vF (s1 # r1) vb = Inr uF" and uk1: "update_value_at_path v1 k uF = Inr u" by auto
  have gku: "get_value_at_path u k = Inr uF" by (rule update_get_same[OF uk1 nk])
  from update_value_at_path_appendD[OF u2] gku obtain wF where
    ur2: "update_value_at_path uF (s2 # r2) va = Inr wF" and uk2: "update_value_at_path u k wF = Inr w" by auto
  have ukw: "update_value_at_path v1 k wF = Inr w" by (rule update_update_same_rev[OF uk1 nk uk2])
  \<comment> \<open>the exchange at that state\<close>
  note X = exchange_here[OF ndF ndF pr1' pr2' tr1 tr2 ct gr1 gr2 rda rdb wr1 wr2 ne nc1 nc2 ur1 ur2]
  from X(1) obtain bsF'' where rdF'': "mem_read mem2 (MP_Addr bq oq) (gsz genv enc tyF) = Some bsF''"
    and repF'': "rep_val genv enc hmap mem2 tyF wF bsF''"
    and reF'': "reach_blocks genv enc mem2 tyF wF bsF'' \<subseteq> ?RF"
    and owF'': "val_owned genv enc mem2 tyF wF bsF''" by (elim exE conjE)
  have lenA: "length Ba = ?n" by (rule mem_read_len[OF rda])
  have lenB: "length Bb = ?n" by (rule mem_read_len[OF rdb])
  have whA: "length Bb = 0 \<or> ba \<in> ?RF \<or> (ba = bq \<and> oq \<le> offa \<and> offa + length Bb \<le> oq + gsz genv enc tyF)"
    using X(2) unfolding lenB by auto
  have whB: "length Ba = 0 \<or> bb \<in> ?RF \<or> (bb = bq \<and> oq \<le> offb \<and> offb + length Ba \<le> oq + gsz genv enc tyF)"
    using X(3) unfolding lenA by auto
  note C = two_writes_change[OF wr1 wr2 whA whB]
  \<comment> \<open>up the prefix\<close>
  have T: "upd_gen mem0 mem2 bq oq (gsz genv enc tyF) ?RF ?RF ?RF tyN qN v1 bsN w
           \<and> own_at mem0 tyF (MP_Addr bq oq) vF bsF"
    by (rule place_update_node[where mem = mem0 and mem' = mem2 and bH = bq and offH = oq
               and nH = "gsz genv enc tyF" and Z = "?RF" and L = "?RF" and X' = "?RF" and vo = vF and bso = bsF
               and bs' = bsF'',
             OF _ _ _ refl refl cF rdF'' repF'' reF'' owF'' rdF[unfolded qF] _ nd pk1' tk ukw gk])
       ((rule C(1); assumption), (rule C(2); assumption), (rule C(3); assumption), simp)
  note U = upd_genD[OF conjunct1[OF T]]
  from U(3) obtain bs'' where rd'': "mem_read mem2 qN (gsz genv enc tyN) = Some bs''"
    and rep'': "rep_val genv enc hmap mem2 tyN w bs''"
    and imp: "?RF \<inter> (reach_blocks genv enc mem0 tyN v1 bsN - ?RF) = {}
              \<longrightarrow> reach_blocks genv enc mem2 tyN w bs'' \<subseteq> (reach_blocks genv enc mem0 tyN v1 bsN - ?RF) \<union> ?RF
                  \<and> val_owned genv enc mem2 tyN w bs''" by (elim exE conjE)
  have e: "?RF \<inter> (reach_blocks genv enc mem0 tyN v1 bsN - ?RF) = {}" by blast
  note i = imp[rule_format, OF e]
  have "reach_blocks genv enc mem2 tyN w bs'' \<subseteq> reach_blocks genv enc mem0 tyN v1 bsN"
    using conjunct1[OF i] U(1) by blast
  with rd'' rep'' conjunct2[OF i] show ?thesis by blast
qed


section \<open>The place of a path at its normal form\<close>

(* A cast before an index: the index from the place of the array is the
   index from the place that the cast gives. (A view of a fixed array has
   the place of the array as its data pointer; the fixed array of the data
   of a descriptor is at the data pointer.) *)
lemma place_drop_cast:
  assumes rep: "rep_val genv enc hmap mem0 ty v bs" and rd: "mem_read mem0 q0 (gsz genv enc ty) = Some bs"
    and po: "place_of G genv enc mem0 ty q0 (LVPath_ArrayCast dc # t # r) q" and nc: "\<not> is_cast t"
    and sg: "step_get v (LVPath_ArrayCast dc) = Some v1" and sg2: "step_get v1 t = Some v2"
  shows "place_of G genv enc mem0 ty q0 (t # r) q"
proof -
  from po obtain q1 ty1 q2 ty2 where sp1: "step_place G genv enc mem0 ty q0 (LVPath_ArrayCast dc) q1"
    and t1: "type_at_path genv ty [LVPath_ArrayCast dc] = Some ty1"
    and sp2: "step_place G genv enc mem0 ty1 q1 t q2" and t2: "type_at_path genv ty1 [t] = Some ty2"
    and por: "place_of G genv enc mem0 ty2 q2 r q" by auto
  from t1 obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" by (cases ty) auto
  from t1[unfolded ty] have ty1: "ty1 = CoreTy_Array elemTy dc"
    and alloc: "allocatable_dims dc \<longrightarrow> allocatable_dims dims" by (auto split: if_splits)
  from sg obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
  from sg[unfolded v] have match: "sizes_match_dims sizes dc"
    and v1: "v1 = CV_Array (allocatable_dims dc) sizes elems" by (auto split: if_splits)
  from sg2 nc obtain idx where t: "t = LVPath_ArrayProj idx" unfolding v1 by (cases t) auto
  from sg2 have lk: "fmlookup elems idx = Some v2" unfolding v1 t by simp
  from t2 have ty2: "ty2 = elemTy" unfolding ty1 t by simp
  let ?esz = "gsz genv enc elemTy"
  let ?eo = "elem_offset ?esz sizes idx"
  note repA = rep[unfolded ty v] and rdA = rd[unfolded ty]
  have fd: "fmdom elems = fset_of_list (all_indices sizes)" using repA by simp
  have match0: "sizes_match_dims sizes dims" using repA by simp
  have inb: "index_in_bounds sizes idx" using lk fd by (metis fmdomI fset_of_list_elem in_all_indices_iff)
  have nz: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb] by simp
  \<comment> \<open>the array at the type of the cast\<close>
  from step_place_sound[OF venc rep rd sp1 t1 sg] obtain bs1 where
    rd1: "mem_read mem0 q1 (gsz genv enc ty1) = Some bs1" and rep1: "rep_val genv enc hmap mem0 ty1 v1 bs1" by blast
  have ncS: "\<not> (\<exists>elemTy' dims' dims''. ty1 = CoreTy_Array elemTy' dims' \<and> t = LVPath_ArrayCast dims'')"
    unfolding t by simp
  from sp2[unfolded step_place_other[OF ncS]] obtain bsx tyx bsy l2 where
    rdx: "mem_read mem0 q1 (gsz genv enc ty1) = Some bsx"
    and stx0: "path_step genv enc mem0 ty1 bsx t = Some (tyx, bsy, l2)" and q2: "q2 = loc_ptr q1 l2" by blast
  have "bsx = bs1" using rdx rd1 by simp
  note stx = stx0[unfolded this]
  have tyx: "tyx = elemTy" using path_step_type[OF stx, of "[]"] t2 ty2 by simp
  have rdq2: "mem_read mem0 q2 ?esz = Some bsy"
    using path_step_read[OF venc rep1 rd1 stx sg2] unfolding q2 tyx .
  note spc = sp1[unfolded ty step_place_cast]
  note in0 = conjunct1[OF step_place_ptr_in[OF sp1]] and in2 = conjunct2[OF step_place_ptr_in[OF sp2]]
  note stx' = stx[unfolded ty1 t tyx] and rep1' = rep1[unfolded ty1 v1] and rd1' = rd1[unfolded ty1]
  have "\<exists>bs' l. path_step genv enc mem0 (CoreTy_Array elemTy dims) bs (LVPath_ArrayProj idx) = Some (elemTy, bs', l)
               \<and> q2 = loc_ptr q0 l"
  proof (cases "dims_all_fixed dims")
    case fx: True
    have sz: "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF repA fx])
    have st: "path_step genv enc mem0 (CoreTy_Array elemTy dims) bs (LVPath_ArrayProj idx)
              = Some (elemTy, slice ?eo ?esz bs, PL_Here ?eo)"
      using fx inb unfolding sz by simp
    have "q2 = ptr_off q0 ?eo"
    proof (cases "dims_all_fixed dc")
      case fxc: True
      from spc fx fxc have q1: "q1 = q0" by simp
      have szc: "sizes = dims_sizes dc" by (rule sizes_match_dims_fixed[OF match fxc])
      from stx' fxc inb have "l2 = PL_Here ?eo" unfolding szc by (auto split: if_splits)
      then show ?thesis unfolding q2 q1 by simp
    next
      case nfc: False
      from spc fx nfc have view: "view_desc genv enc mem0 elemTy dims (length dc) q0 q1" by auto
      have cnt: "dims_count dims \<noteq> 0" using nz unfolding sz by simp
      have gs: "gsz genv enc (CoreTy_Array elemTy dc) = desc_size (enc_ptr_size enc) (length dc)" using nfc by simp
      from view[unfolded view_desc_def] rd1'[unfolded gs] cnt
      have tk: "take (enc_ptr_size enc) bs1 = encode_ptr enc q0" by auto
      have dp: "desc_ptr enc bs1 = Some q0" by (rule desc_ptr_of_take[OF venc tk])
      from desc_parts[OF rep1' nfc nz] obtain blk od data0 where
        dp0: "desc_ptr enc bs1 = Some (MP_Addr blk od)"
        and szs: "desc_sizes enc (length dc) bs1 = Some sizes" by blast
      from stx' nfc dp szs inb have "l2 = PL_Mem (ptr_off q0 ?eo)" by (auto split: option.splits if_splits)
      then show ?thesis unfolding q2 by simp
    qed
    with st show ?thesis by simp
  next
    case nf: False
    from desc_parts[OF repA nf nz] obtain blk od data0 where
      dp0: "desc_ptr enc bs = Some (MP_Addr blk od)"
      and szs0: "desc_sizes enc (length dims) bs = Some sizes" by blast
    have gs0: "gsz genv enc (CoreTy_Array elemTy dims) = desc_size (enc_ptr_size enc) (length dims)" using nf by simp
    have q2e: "q2 = ptr_off (MP_Addr blk od) ?eo"
    proof (cases "dims_all_fixed dc")
      case nfc: False
      from spc nf nfc have q1: "q1 = q0" by simp
      have cat: "dims_all_fixed dc = dims_all_fixed dims" using nf nfc by simp
      note S = step_place_sound_cast_same[OF venc repA match cat alloc, of "allocatable_dims dc"]
      have "bs1 = bs" using rd1' rdA unfolding q1 conjunct1[OF conjunct2[OF S]] by simp
      note stx'' = stx'[unfolded this]
      have ln: "length dc = length dims"
        using sizes_match_dims_length[OF match] sizes_match_dims_length[OF match0] by simp
      have szsc: "desc_sizes enc (length dc) bs = Some sizes" using szs0 unfolding ln .
      from stx'' nfc dp0 szsc inb have "l2 = PL_Mem (ptr_off (MP_Addr blk od) ?eo)"
        by (auto split: option.splits if_splits)
      then show ?thesis unfolding q2 by simp
    next
      case fxc: True
      have szc: "sizes = dims_sizes dc" by (rule sizes_match_dims_fixed[OF match fxc])
      have dc0: "dims_count dc \<noteq> 0" using nz unfolding szc by simp
      from spc nf fxc dc0 obtain bs0 where
        r0: "mem_read mem0 q0 (desc_size (enc_ptr_size enc) (length dims)) = Some bs0"
        and tk: "take (enc_ptr_size enc) bs0 = encode_ptr enc q1" by auto
      have "bs0 = bs" using r0 rdA unfolding gs0 by simp
      with tk have "desc_ptr enc bs = Some q1" using desc_ptr_of_take[OF venc] by simp
      with dp0 have q1: "q1 = MP_Addr blk od" by simp
      from stx' fxc inb have "l2 = PL_Here ?eo" unfolding szc by (auto split: if_splits)
      then show ?thesis unfolding q2 q1 by simp
    qed
    have "mem_read mem0 (ptr_off (MP_Addr blk od) ?eo) ?esz = Some bsy" using rdq2 unfolding q2e .
    then have "path_step genv enc mem0 (CoreTy_Array elemTy dims) bs (LVPath_ArrayProj idx)
               = Some (elemTy, bsy, PL_Mem (ptr_off (MP_Addr blk od) ?eo))"
      using nf dp0 szs0 inb by simp
    with q2e show ?thesis by simp
  qed
  then obtain bs' l where st: "path_step genv enc mem0 (CoreTy_Array elemTy dims) bs (LVPath_ArrayProj idx)
                                = Some (elemTy, bs', l)" and q2l: "q2 = loc_ptr q0 l" by blast
  have nc0: "\<not> (\<exists>elemTy' dims' dims''. ty = CoreTy_Array elemTy' dims' \<and> t = LVPath_ArrayCast dims'')"
    unfolding t by simp
  have sp: "step_place G genv enc mem0 ty q0 t q2"
    unfolding step_place_other[OF nc0] using in0 in2 rd st q2l unfolding ty t by blast
  have tt: "type_at_path genv ty [t] = Some ty2" unfolding ty t ty2 by simp
  show ?thesis using sp tt por by auto
qed

lemma place_of_norm:
  "rep_val genv enc hmap mem0 ty v bs \<Longrightarrow> mem_read mem0 q0 (gsz genv enc ty) = Some bs
   \<Longrightarrow> place_of G genv enc mem0 ty q0 p q \<Longrightarrow> get_value_at_path v p = Inr x
   \<Longrightarrow> place_of G genv enc mem0 ty q0 (norm_path p) q"
proof (induction p arbitrary: ty q0 v bs)
  case Nil
  then show ?case by simp
next
  case (Cons s r)
  from Cons.prems(3) obtain q1 ty1 where sp: "step_place G genv enc mem0 ty q0 s q1"
    and t1: "type_at_path genv ty [s] = Some ty1" and por: "place_of G genv enc mem0 ty1 q1 r q" by auto
  from Cons.prems(4)[unfolded get_value_at_path_Cons] obtain v1 where
    sg: "step_get v s = Some v1" and g: "get_value_at_path v1 r = Inr x" by blast
  from step_place_sound[OF venc Cons.prems(1) Cons.prems(2) sp t1 sg] obtain bs1 where
    rd1: "mem_read mem0 q1 (gsz genv enc ty1) = Some bs1" and rep1: "rep_val genv enc hmap mem0 ty1 v1 bs1" by blast
  have a: "place_of G genv enc mem0 ty q0 (s # norm_path r) q"
    using sp t1 Cons.IH[OF rep1 rd1 por g] by auto
  show ?case
  proof (cases "is_cast s \<and> strip_casts r \<noteq> []")
    case False
    then show ?thesis using a by auto
  next
    case True
    then obtain dc where s: "s = LVPath_ArrayCast dc" by (auto simp: is_cast_iff)
    from norm_path_head[of r] True obtain t r' where n: "norm_path r = t # r'" and nc: "\<not> is_cast t" by blast
    from get_at_norm_path[OF g, unfolded n get_value_at_path_Cons] obtain v2 where sg2: "step_get v1 t = Some v2"
      by blast
    have "place_of G genv enc mem0 ty q0 (t # r') q"
      by (rule place_drop_cast[OF Cons.prems(1) Cons.prems(2) a[unfolded s n] nc sg[unfolded s] sg2])
    then show ?thesis using True n by simp
  qed
qed


section \<open>The exchange of two leaves of a node\<close>

(* Two paths from a state that has a node, apart from each other (neither
   is a prefix of the other, casts aside), to two leaves of one complete
   type. The two walks may start at two places of the state with the same
   node (two descriptors of one view: the recorded place of a target of a
   ref and the place at which a walk from the cell passes it). The bytes of each leaf are written at the place of the other. Then
   the bytes of the node represent the value that Core's two updates give,
   which owns what it reaches and reaches no more than the node did. *)
theorem exchange_node:
  assumes nd: "node mem0 ty1 q1 v1 tyN qN bsN" and nd2: "node mem0 ty1 q1' v1 tyN qN bsN"
    and po1: "place_of G1 genv enc mem0 ty1 q1 p1 (MP_Addr ba offa)"
    and po2: "place_of G2 genv enc mem0 ty1 q1' p2 (MP_Addr bb offb)"
    and tp1: "type_at_path genv ty1 p1 = Some ty'" and tp2: "type_at_path genv ty1 p2 = Some ty'"
    and ct: "is_complete_type ty'"
    and go1: "get_value_at_path v1 p1 = Inr va" and go2: "get_value_at_path v1 p2 = Inr vb"
    and rda: "mem_read mem0 (MP_Addr ba offa) (gsz genv enc ty') = Some Ba"
    and rdb: "mem_read mem0 (MP_Addr bb offb) (gsz genv enc ty') = Some Bb"
    and wr1: "mem_write mem0 (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and ap1: "\<not> path_prefix (strip_casts p1) (strip_casts p2)"
    and ap2: "\<not> path_prefix (strip_casts p2) (strip_casts p1)"
    and u1: "update_value_at_path v1 p1 vb = Inr u" and u2: "update_value_at_path u p2 va = Inr w"
  shows "\<exists>bs''. mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN w bs''
           \<and> reach_blocks genv enc mem2 tyN w bs'' \<subseteq> reach_blocks genv enc mem0 tyN v1 bsN
           \<and> val_owned genv enc mem2 tyN w bs''"
proof -
  from norm_paths_apart[OF ap1 ap2] obtain k s1 r1 s2 r2 where n1: "norm_path p1 = k @ s1 # r1"
    and n2: "norm_path p2 = k @ s2 # r2" and ne: "s1 \<noteq> s2" and nc1: "\<not> is_cast s1" and nc2: "\<not> is_cast s2"
    and nk: "\<forall>s \<in> set k. \<not> is_cast s" by blast
  from node_state[OF nd] obtain bs1 where rd: "mem_read mem0 q1 (gsz genv enc ty1) = Some bs1"
    and rep: "rep_val genv enc hmap mem0 ty1 v1 bs1" by blast
  from node_state[OF nd2] obtain bs1' where rd': "mem_read mem0 q1' (gsz genv enc ty1) = Some bs1'"
    and rep': "rep_val genv enc hmap mem0 ty1 v1 bs1'" by blast
  note P1 = place_of_norm[OF rep rd po1 go1, unfolded n1] and P2 = place_of_norm[OF rep' rd' po2 go2, unfolded n2]
  show ?thesis
    by (rule exchange_split[OF nd nd2 P1 P2 type_at_norm_path[OF tp1, unfolded n1] type_at_norm_path[OF tp2, unfolded n2] ct
               get_at_norm_path[OF go1, unfolded n1] get_at_norm_path[OF go2, unfolded n2] rda rdb wr1 wr2
               ne nc1 nc2 nk update_at_norm_path[OF u1, unfolded n1] update_at_norm_path[OF u2, unfolded n2]])
qed


section \<open>The node of a target\<close>

(* A target of a ref is a path p0 in a cell of complete type and a recorded
   place q00 of it, of type ty1, with the value v1 and the bytes bs1. Either
   it is an array without elements, at a type that is not allocatable; or
   it has a node that is the same for every place at which a walk from the
   cell passes the path: the target itself when its type is complete, the
   fixed array of its data when it is a view. The bytes and the reach of
   that node are the piece of the target in the write set (wr_range,
   wr_reach). *)
lemma target_node:
  assumes cT: "is_complete_type tyc"
    and rdc: "mem_read mem0 qc (gsz genv enc tyc) = Some bsc" and repc: "rep_val genv enc hmap mem0 tyc vc bsc"
    and ownc: "val_owned genv enc mem0 tyc vc bsc"
    and nbc: "\<forall>bc offc. qc = MP_Addr bc offc \<longrightarrow> bc \<notin> reach_blocks genv enc mem0 tyc vc bsc"
    and pop: "place_of G' genv enc mem0 tyc qc p0 q00"
    and tp1: "type_at_path genv tyc p0 = Some ty1"
    and g1: "get_value_at_path vc p0 = Inr v1"
    and rd1: "mem_read mem0 q00 (gsz genv enc ty1) = Some bs1"
    and nb1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc mem0 ty1 v1 bs1)"
  shows "(\<exists>elemTy dims al sizes. ty1 = CoreTy_Array elemTy dims \<and> \<not> allocatable_dims dims
            \<and> sizes_match_dims sizes dims \<and> v1 = CV_Array al sizes fmempty \<and> sizes_count sizes = 0)
       \<or> (\<exists>tyN qN bsN. is_complete_type tyN
            \<and> wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)
            \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN
            \<and> (is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1)
            \<and> (\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
                 \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                        \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN))
            \<and> (\<forall>G q0. place_of G genv enc mem0 tyc qc p0 q0 \<longrightarrow> node mem0 ty1 q0 v1 tyN qN bsN))"
proof -
  let ?Z = "\<exists>elemTy dims al sizes. ty1 = CoreTy_Array elemTy dims \<and> \<not> allocatable_dims dims
            \<and> sizes_match_dims sizes dims \<and> v1 = CV_Array al sizes fmempty \<and> sizes_count sizes = 0"
  from place_of_sound[OF venc repc rdc pop g1] tp1 rd1 have rep1: "rep_val genv enc hmap mem0 ty1 v1 bs1" by auto
  have own1: "val_owned genv enc mem0 ty1 v1 bs1"
    by (rule place_of_owned[OF repc rdc ownc _ pop g1 tp1 rd1]) (use nbc in blast)
  note kind = type_at_path_kind[OF disjI1[OF cT] tp1]
  \<comment> \<open>an array with no elements\<close>
  have Z: ?Z if arr: "ty1 = CoreTy_Array elemTy dims" and na: "\<not> allocatable_dims dims"
      and v1e: "v1 = CV_Array al sizes elems" and cnt: "sizes_count sizes = 0" for elemTy dims al sizes elems
  proof -
    have fd: "fmdom elems = fset_of_list (all_indices sizes)" and match: "sizes_match_dims sizes dims"
      using rep1[unfolded arr v1e] by simp_all
    have noel: "fmlookup elems idx = None" for idx by (rule no_elems_of_count_0[OF fd cnt])
    have e0: "elems = fmempty" by (intro fmap_ext) (simp add: noel)
    show ?thesis using arr na match v1e[unfolded e0] cnt by blast
  qed
  show ?thesis
  proof (cases ?Z)
    case True
    then show ?thesis by (rule disjI1)
  next
    case nZ: False
    show ?thesis
    proof (cases "is_complete_type ty1")
      case c1: True
      have own: "own_at mem0 ty1 q00 v1 bs1" by (rule own_atI[OF rd1 rep1 own1]) (use nb1 c1 in blast)
      have nodes: "node mem0 ty1 q0 v1 ty1 q00 bs1" if po0: "place_of G genv enc mem0 tyc qc p0 q0" for G q0
      proof -
        have tw: "twin mem0 ty1 q0 q00" by (rule twin_walk[OF twin_refl rdc repc rdc repc po0 pop g1 tp1])
        have "q0 = q00"
        proof (rule ccontr)
          assume neq: "q0 \<noteq> q00"
          from twin_arrayD[OF tw neq] obtain elemTy dims where arr: "ty1 = CoreTy_Array elemTy dims" by blast
          from rep1[unfolded arr] obtain al sizes elems where v1e: "v1 = CV_Array al sizes elems"
            by (cases v1) simp_all
          from tw[unfolded arr] show False
          proof (cases rule: twin_arrayE)
            case same
            with neq show False by simp
          next
            case zero
            have sz: "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF rep1[unfolded arr v1e] zero(2)])
            have cnt: "sizes_count sizes = 0" unfolding sz using zero(3) by simp
            from Z[OF arr zero(1) v1e cnt] nZ show False by simp
          next
            case (view bsa bsb pd)
            from c1[unfolded arr] have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by simp
            from pu_no_unknown_fixed[OF this view(1)] view(2) show False by simp
          qed
        qed
        then show ?thesis using node_solid[OF solid_complete[OF c1] own] by simp
      qed
      have nem: "\<not> empty_array ty1"
      proof
        assume em: "empty_array ty1"
        then obtain elemTy dims where arr: "ty1 = CoreTy_Array elemTy dims" and fx: "dims_all_fixed dims"
          and z: "dims_count dims = 0" unfolding empty_array_def by blast
        from rep1[unfolded arr] obtain al sizes elems where v1e: "v1 = CV_Array al sizes elems"
          by (cases v1) simp_all
        have sz: "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF rep1[unfolded arr v1e] fx])
        have cnt: "sizes_count sizes = 0" unfolding sz using z by simp
        from Z[OF arr dims_all_fixed_not_allocatable[OF fx] v1e cnt] nZ show False by simp
      qed
      have rg: "wr_range ty1 q00 bs1 = (q00, gsz genv enc ty1)" by (rule wr_range_complete[OF c1 nem])
      have rr: "wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 ty1 v1 bs1" using c1 by (simp add: wr_reach_def)
      have "is_complete_type ty1
            \<and> wr_range ty1 q00 bs1 = (q00, gsz genv enc ty1)
            \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 ty1 v1 bs1
            \<and> (is_complete_type ty1 \<longrightarrow> ty1 = ty1 \<and> q00 = q00 \<and> bs1 = bs1)
            \<and> (\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some q00
                 \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                        \<and> ty1 = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN))
            \<and> (\<forall>G q0. place_of G genv enc mem0 tyc qc p0 q0 \<longrightarrow> node mem0 ty1 q0 v1 ty1 q00 bs1)"
        using c1 rg rr nodes by blast
      then show ?thesis by blast
    next
      case inc: False
      from kind inc obtain elemTy dims where arr: "ty1 = CoreTy_Array elemTy dims"
        and ce: "is_complete_type elemTy" and wk: "array_dims_well_kinded dims" by blast
      note vd = view_dims[OF wk inc[unfolded arr] ce]
      from rep1[unfolded arr] obtain al sizes elems where v1e: "v1 = CV_Array al sizes elems"
        by (cases v1) simp_all
      have nz: "sizes_count sizes \<noteq> 0" using Z[OF arr vd(2) v1e] nZ by blast
      define dimsN where "dimsN = map CoreDim_Fixed sizes"
      have fxN: "dims_all_fixed dimsN" and mN: "sizes_match_dims sizes dimsN"
        unfolding dimsN_def by (rule pu_fixed_of_sizes, rule pu_match_of_sizes)
      from own_at_desc_data[OF rd1[unfolded arr] rep1[unfolded arr v1e] own1[unfolded arr v1e] vd(1) nz fxN mN, of al]
      obtain blk od data where dp: "desc_ptr enc bs1 = Some (MP_Addr blk od)"
        and ownN: "own_at mem0 (CoreTy_Array elemTy dimsN) (MP_Addr blk od) (CV_Array al sizes elems) data"
        and re: "reach_blocks genv enc mem0 (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs1
                 = insert blk (reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) (CV_Array al sizes elems) data)"
        by blast
      have szN: "sizes = dims_sizes dimsN" by (rule sizes_match_dims_fixed[OF mN fxN])
      have cntN: "dims_count dimsN \<noteq> 0" using nz unfolding szN by simp
      have nodes: "node mem0 ty1 q0 v1 (CoreTy_Array elemTy dimsN) (MP_Addr blk od) data"
        if po0: "place_of G genv enc mem0 tyc qc p0 q0" for G q0
      proof -
        from place_of_sound[OF venc repc rdc po0 g1] tp1 obtain bs0 where
          rd0: "mem_read mem0 q0 (gsz genv enc ty1) = Some bs0" and rep0: "rep_val genv enc hmap mem0 ty1 v1 bs0"
          by auto
        have tw: "twin mem0 ty1 q0 q00" by (rule twin_walk[OF twin_refl rdc repc rdc repc po0 pop g1 tp1])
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
            case (view bsa bsb pd)
            from view(3) rd0[unfolded arr] have "bsa = bs0" by simp
            moreover from view(4) rd1[unfolded arr] have "bsb = bs1" by simp
            ultimately show ?thesis using view(5,6) dp by simp
          qed
        qed
        show ?thesis unfolding arr v1e
          by (rule node_view[OF vd(1) vd(2) ce fxN cntN ownN rd0[unfolded arr] rep0[unfolded arr v1e] dp0])
      qed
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
      have rr0: "wr_reach mem0 ty1 v1 bs1
                = reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) (CV_Array al sizes elems) data"
        unfolding r1 r2 using nbN by simp
      note rr = rr0[folded v1e]
      have cN: "is_complete_type (CoreTy_Array elemTy dimsN)" using pu_fixed_no_unknown[OF fxN] ce by simp
      have "is_complete_type (CoreTy_Array elemTy dimsN)
            \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
            \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 (CoreTy_Array elemTy dimsN) v1 data
            \<and> (is_complete_type ty1 \<longrightarrow> CoreTy_Array elemTy dimsN = ty1 \<and> MP_Addr blk od = q00 \<and> data = bs1)
            \<and> (\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some (MP_Addr blk od)
                 \<and> (\<exists>elemTy' dims' dimsN'. ty1 = CoreTy_Array elemTy' dims' \<and> \<not> dims_all_fixed dims'
                        \<and> CoreTy_Array elemTy dimsN = CoreTy_Array elemTy' dimsN' \<and> dims_all_fixed dimsN'))
            \<and> (\<forall>G q0. place_of G genv enc mem0 tyc qc p0 q0
                  \<longrightarrow> node mem0 ty1 q0 v1 (CoreTy_Array elemTy dimsN) (MP_Addr blk od) data)"
        using cN rg rr inc dp nodes arr vd(1) fxN by blast
      then show ?thesis by blast
    qed
  qed
qed


section \<open>The exchange of two leaves below a target\<close>

(* Both paths of a swap extend the path p0 of a target of a ref. Seen from
   the target: it has no elements and nothing is written; or its node (the
   target itself, or the fixed array of the data of a view) holds after the
   two writes the value at p0 of Core's result, which owns what it reaches
   and reaches no more than the node did. *)
theorem exchange_target:
  assumes cT: "is_complete_type tyc"
    and rdc: "mem_read mem0 qc (gsz genv enc tyc) = Some bsc" and repc: "rep_val genv enc hmap mem0 tyc vc bsc"
    and ownc: "val_owned genv enc mem0 tyc vc bsc"
    and nbc: "\<forall>bc offc. qc = MP_Addr bc offc \<longrightarrow> bc \<notin> reach_blocks genv enc mem0 tyc vc bsc"
    and po1: "place_of G1 genv enc mem0 tyc qc (p0 @ r1) (MP_Addr ba offa)"
    and po2: "place_of G2 genv enc mem0 tyc qc (p0 @ r2) (MP_Addr bb offb)"
    and tpa: "type_at_path genv tyc (p0 @ r1) = Some ty'" and tpb: "type_at_path genv tyc (p0 @ r2) = Some ty'"
    and ct: "is_complete_type ty'"
    and go1: "get_value_at_path vc (p0 @ r1) = Inr va" and go2: "get_value_at_path vc (p0 @ r2) = Inr vb"
    and rda: "mem_read mem0 (MP_Addr ba offa) (gsz genv enc ty') = Some Ba"
    and rdb: "mem_read mem0 (MP_Addr bb offb) (gsz genv enc ty') = Some Bb"
    and wr1: "mem_write mem0 (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and ap1: "\<not> path_prefix (strip_casts (p0 @ r1)) (strip_casts (p0 @ r2))"
    and ap2: "\<not> path_prefix (strip_casts (p0 @ r2)) (strip_casts (p0 @ r1))"
    and u1: "update_value_at_path vc (p0 @ r1) vb = Inr u" and u2: "update_value_at_path u (p0 @ r2) va = Inr w"
    and pop: "place_of G' genv enc mem0 tyc qc p0 q00"
    and tp1: "type_at_path genv tyc p0 = Some ty1"
    and g1: "get_value_at_path vc p0 = Inr v1"
    and rd1: "mem_read mem0 q00 (gsz genv enc ty1) = Some bs1"
    and nb1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc mem0 ty1 v1 bs1)"
  shows "\<exists>wp. get_value_at_path w p0 = Inr wp
     \<and> ((gsz genv enc ty' = 0 \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
        \<or> (\<exists>tyN qN bsN bs''. is_complete_type tyN
              \<and> wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN
              \<and> (is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1)
              \<and> (\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
                 \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                        \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN))
              \<and> mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN wp bs''
              \<and> reach_blocks genv enc mem2 tyN wp bs'' \<subseteq> reach_blocks genv enc mem0 tyN v1 bsN
              \<and> val_owned genv enc mem2 tyN wp bs''))"
proof -
  \<comment> \<open>the two rests are apart\<close>
  have a1: "\<not> path_prefix (strip_casts r1) (strip_casts r2)"
  proof
    assume "path_prefix (strip_casts r1) (strip_casts r2)"
    then obtain x where "strip_casts r2 = strip_casts r1 @ x" unfolding path_prefix_append_iff by blast
    then have "strip_casts (p0 @ r2) = strip_casts (p0 @ r1) @ x" by (simp add: strip_casts_append)
    with ap1 show False unfolding path_prefix_append_iff by blast
  qed
  have a2: "\<not> path_prefix (strip_casts r2) (strip_casts r1)"
  proof
    assume "path_prefix (strip_casts r2) (strip_casts r1)"
    then obtain x where "strip_casts r1 = strip_casts r2 @ x" unfolding path_prefix_append_iff by blast
    then have "strip_casts (p0 @ r1) = strip_casts (p0 @ r2) @ x" by (simp add: strip_casts_append)
    with ap2 show False unfolding path_prefix_append_iff by blast
  qed
  have r1ne: "r1 \<noteq> []" using a1 by (auto simp: path_prefix_def strip_casts_def)
  have r2ne: "r2 \<noteq> []" using a2 by (auto simp: path_prefix_def strip_casts_def)
  \<comment> \<open>the two walks pass the path of the target\<close>
  from place_of_appendD[OF po1] tp1 obtain q0 where po0: "place_of G1 genv enc mem0 tyc qc p0 q0"
    and por1: "place_of G1 genv enc mem0 ty1 q0 r1 (MP_Addr ba offa)" by auto
  from place_of_appendD[OF po2] tp1 obtain q0' where po0': "place_of G2 genv enc mem0 tyc qc p0 q0'"
    and por2: "place_of G2 genv enc mem0 ty1 q0' r2 (MP_Addr bb offb)" by auto
  from type_at_path_appendD[OF tpa] tp1 have tr1: "type_at_path genv ty1 r1 = Some ty'" by auto
  from type_at_path_appendD[OF tpb] tp1 have tr2: "type_at_path genv ty1 r2 = Some ty'" by auto
  from get_value_at_path_appendD[OF go1] g1 have gr1: "get_value_at_path v1 r1 = Inr va" by auto
  from get_value_at_path_appendD[OF go2] g1 have gr2: "get_value_at_path v1 r2 = Inr vb" by auto
  \<comment> \<open>the Core side\<close>
  from update_get_prefix_exact[OF u1 r1ne] g1 obtain up where ur1: "update_value_at_path v1 r1 vb = Inr up"
    and gu: "get_value_at_path u p0 = Inr up" by auto
  from update_get_prefix_exact[OF u2 r2ne] gu obtain wp where ur2: "update_value_at_path up r2 va = Inr wp"
    and gw: "get_value_at_path w p0 = Inr wp" by auto
  from target_node[OF cT rdc repc ownc nbc pop tp1 g1 rd1 nb1] show ?thesis
  proof (elim disjE exE conjE)
    fix elemTy dims al sizes
    assume arr: "ty1 = CoreTy_Array elemTy dims" and na: "\<not> allocatable_dims dims"
      and match: "sizes_match_dims sizes dims" and v1e: "v1 = CV_Array al sizes fmempty"
      and cnt: "sizes_count sizes = 0"
    from place_of_sound[OF venc repc rdc po2 go2] tpb rdb have repb: "rep_val genv enc hmap mem0 ty' vb Bb" by auto
    from place_of_sound[OF venc repc rdc po1 go1] tpa rda have repa: "rep_val genv enc hmap mem0 ty' va Ba" by auto
    from zero_update[OF cnt fmempty_lookup ct repb tr1[unfolded arr] na match ur1[unfolded v1e]]
    obtain al1 where g0: "gsz genv enc ty' = 0" and upe: "up = CV_Array al1 sizes fmempty" by blast
    from zero_update[OF cnt fmempty_lookup ct repa tr2[unfolded arr] na match ur2[unfolded upe]]
    obtain al2 where wpe: "wp = CV_Array al2 sizes fmempty" by blast
    show ?thesis using gw g0 v1e wpe by blast
  next
    fix tyN qN bsN
    assume cN: "is_complete_type tyN" and rg: "wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)"
      and rr: "wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN"
      and k1: "is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1"
      and k2: "\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
                 \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                        \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN)"
      and nodes: "\<forall>G q0. place_of G genv enc mem0 tyc qc p0 q0 \<longrightarrow> node mem0 ty1 q0 v1 tyN qN bsN"
    note nd = nodes[rule_format, OF po0] and nd2 = nodes[rule_format, OF po0']
    from exchange_node[OF nd nd2 por1 por2 tr1 tr2 ct gr1 gr2 rda rdb wr1 wr2 a1 a2 ur1 ur2]
    obtain bs'' where rd'': "mem_read mem2 qN (gsz genv enc tyN) = Some bs''"
      and rep'': "rep_val genv enc hmap mem2 tyN wp bs''"
      and re'': "reach_blocks genv enc mem2 tyN wp bs'' \<subseteq> reach_blocks genv enc mem0 tyN v1 bsN"
      and ow'': "val_owned genv enc mem2 tyN wp bs''" by (elim exE conjE)
    have "\<exists>tyN qN bsN bs''. is_complete_type tyN
              \<and> wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN
              \<and> (is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1)
              \<and> (\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
                 \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                        \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN))
              \<and> mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN wp bs''
              \<and> reach_blocks genv enc mem2 tyN wp bs'' \<subseteq> reach_blocks genv enc mem0 tyN v1 bsN
              \<and> val_owned genv enc mem2 tyN wp bs''"
      using cN rg rr k1 k2 rd'' rep'' re'' ow'' by (intro exI conjI)
    with gw show ?thesis by blast
  qed
qed


section \<open>One leaf below a node or a target, and then a write apart\<close>

(* The flag of an array value is read by none of the three. *)
lemma flag_eq_rep:
  assumes "flag_eq w2 w1"
  shows "rep_val genv enc hmap mem ty w2 bs = rep_val genv enc hmap mem ty w1 bs"
    and "reach_blocks genv enc mem ty w2 bs = reach_blocks genv enc mem ty w1 bs"
    and "val_owned genv enc mem ty w2 bs = val_owned genv enc mem ty w1 bs"
proof -
  from assms[unfolded flag_eq_def]
  have "rep_val genv enc hmap mem ty w2 bs = rep_val genv enc hmap mem ty w1 bs
        \<and> reach_blocks genv enc mem ty w2 bs = reach_blocks genv enc mem ty w1 bs
        \<and> val_owned genv enc mem ty w2 bs = val_owned genv enc mem ty w1 bs"
  proof (elim disjE exE conjE)
    assume "w2 = w1"
    then show ?thesis by simp
  next
    fix al al' sz el assume "w2 = CV_Array al sz el" "w1 = CV_Array al' sz el"
    then show ?thesis by simp
  qed
  then show "rep_val genv enc hmap mem ty w2 bs = rep_val genv enc hmap mem ty w1 bs"
    and "reach_blocks genv enc mem ty w2 bs = reach_blocks genv enc mem ty w1 bs"
    and "val_owned genv enc mem ty w2 bs = val_owned genv enc mem ty w1 bs" by blast+
qed

(* part_update for a state with a node (the walk may start at the
   descriptor of a view; the node is then the fixed array of the data). *)
lemma node_part_update:
  assumes nd: "node mem0 ty1 q1 c tyN qN bsN"
    and po: "place_of G genv enc mem0 ty1 q1 r (MP_Addr b off)"
    and tp: "type_at_path genv ty1 r = Some ty'" and ct: "is_complete_type ty'"
    and go: "get_value_at_path c r = Inr vo"
    and rdo: "mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso"
    and upd: "update_value_at_path c r v' = Inr dv"
    and rep': "rep_val genv enc hmap mem0 ty' v' bs'" and ow': "val_owned genv enc mem0 ty' v' bs'"
    and nb: "bs' = [] \<or> b \<notin> reach_blocks genv enc mem0 ty' v' bs'"
    and ap: "reach_blocks genv enc mem0 ty' v' bs'
             \<inter> (reach_blocks genv enc mem0 tyN c bsN - reach_blocks genv enc mem0 ty' vo bso) = {}"
    and wr: "mem_write mem0 (MP_Addr b off) bs' = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr b2 off2) new = Some mem2"
    and dj: "new = [] \<or> ptr_regions_disjoint (qN, gsz genv enc tyN) (MP_Addr b2 off2, length new)"
    and nb2: "new = [] \<or> (b2 \<notin> reach_blocks genv enc mem0 tyN c bsN \<and> b2 \<notin> reach_blocks genv enc mem0 ty' v' bs')"
  shows "\<exists>bs''. mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN dv bs''
           \<and> reach_blocks genv enc mem2 tyN dv bs''
               \<subseteq> (reach_blocks genv enc mem0 tyN c bsN - reach_blocks genv enc mem0 ty' vo bso)
                  \<union> reach_blocks genv enc mem0 ty' v' bs'
           \<and> val_owned genv enc mem2 tyN dv bs''"
proof -
  let ?Y = "(reach_blocks genv enc mem0 tyN c bsN - reach_blocks genv enc mem0 ty' vo bso)
            \<union> reach_blocks genv enc mem0 ty' v' bs'"
  note U = upd_genD[OF place_update_own[OF wr ct rep' ow' nb nd po tp upd go rdo]]
  from U(3) obtain bs1 where rd1: "mem_read mem1 qN (gsz genv enc tyN) = Some bs1"
    and rep1: "rep_val genv enc hmap mem1 tyN dv bs1"
    and imp: "reach_blocks genv enc mem0 ty' v' bs'
                \<inter> (reach_blocks genv enc mem0 tyN c bsN - reach_blocks genv enc mem0 ty' vo bso) = {}
              \<longrightarrow> reach_blocks genv enc mem1 tyN dv bs1 \<subseteq> ?Y \<and> val_owned genv enc mem1 tyN dv bs1"
    by (elim exE conjE)
  note re1 = conjunct1[OF imp[rule_format, OF ap]] and ow1 = conjunct2[OF imp[rule_format, OF ap]]
  have nb3: "new = [] \<or> b2 \<notin> reach_blocks genv enc mem1 tyN dv bs1" using nb2 re1 by blast
  note K = own_at_write_apart[OF rd1 rep1 wr2 dj nb3]
  have re2: "reach_blocks genv enc mem2 tyN dv bs1 \<subseteq> ?Y" unfolding K(3) by (rule re1)
  have ow2: "val_owned genv enc mem2 tyN dv bs1" unfolding K(4) by (rule ow1)
  show ?thesis using K(1) K(2) re2 ow2 by blast
qed

(* One leaf below a target of a ref is overwritten by the bytes of a value
   that owns blocks apart from the rest of the target's piece, and then a
   second write is made apart from the piece. Seen from the target, whose
   value v1 becomes wq by Core's update along the rest of the path (wp is
   wq up to the flag of an array): it has no elements and the first write
   is empty; or its node holds wp after both writes, and wp owns what it
   reaches: what the piece reached without the old leaf, and what the new
   leaf reaches. *)
lemma target_part_gen:
  assumes cT: "is_complete_type tyc"
    and rdc: "mem_read mem0 qc (gsz genv enc tyc) = Some bsc" and repc: "rep_val genv enc hmap mem0 tyc vc bsc"
    and ownc: "val_owned genv enc mem0 tyc vc bsc"
    and nbc: "\<forall>bc offc. qc = MP_Addr bc offc \<longrightarrow> bc \<notin> reach_blocks genv enc mem0 tyc vc bsc"
    and po: "place_of G genv enc mem0 tyc qc (p0 @ rest) (MP_Addr b off)"
    and tp: "type_at_path genv tyc (p0 @ rest) = Some ty'" and ct: "is_complete_type ty'"
    and go: "get_value_at_path vc (p0 @ rest) = Inr vo"
    and rdo: "mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso"
    and ur: "update_value_at_path v1 rest v' = Inr wq" and fe: "flag_eq wp wq"
    and rep': "rep_val genv enc hmap mem0 ty' v' bs'" and ow': "val_owned genv enc mem0 ty' v' bs'"
    and nb: "bs' = [] \<or> b \<notin> reach_blocks genv enc mem0 ty' v' bs'"
    and pop: "place_of G' genv enc mem0 tyc qc p0 q00"
    and tp1: "type_at_path genv tyc p0 = Some ty1"
    and g1: "get_value_at_path vc p0 = Inr v1"
    and rd1: "mem_read mem0 q00 (gsz genv enc ty1) = Some bs1"
    and nb1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc mem0 ty1 v1 bs1)"
    and ap: "reach_blocks genv enc mem0 ty' v' bs'
             \<inter> (wr_reach mem0 ty1 v1 bs1 - reach_blocks genv enc mem0 ty' vo bso) = {}"
    and wr: "mem_write mem0 (MP_Addr b off) bs' = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr b2 off2) new = Some mem2"
    and dj: "new = [] \<or> ptr_regions_disjoint (wr_range ty1 q00 bs1) (MP_Addr b2 off2, length new)"
    and nb2: "new = [] \<or> (b2 \<notin> wr_reach mem0 ty1 v1 bs1 \<and> b2 \<notin> reach_blocks genv enc mem0 ty' v' bs')"
  shows "(bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
        \<or> (\<exists>tyN qN bsN bs''. is_complete_type tyN
              \<and> wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN
              \<and> (is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1)
              \<and> (\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
                 \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                        \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN))
              \<and> mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN wp bs''
              \<and> reach_blocks genv enc mem2 tyN wp bs''
                  \<subseteq> (reach_blocks genv enc mem0 tyN v1 bsN - reach_blocks genv enc mem0 ty' vo bso)
                     \<union> reach_blocks genv enc mem0 ty' v' bs'
              \<and> val_owned genv enc mem2 tyN wp bs'')"
proof -
  from place_of_appendD[OF po] tp1 obtain q0 where po0: "place_of G genv enc mem0 tyc qc p0 q0"
    and por: "place_of G genv enc mem0 ty1 q0 rest (MP_Addr b off)" by auto
  from type_at_path_appendD[OF tp] tp1 have tpr: "type_at_path genv ty1 rest = Some ty'" by auto
  from get_value_at_path_appendD[OF go] g1 have gor: "get_value_at_path v1 rest = Inr vo" by auto
  have len: "length bs' = gsz genv enc ty'" by (rule rep_val_length[OF venc rep'])
  from target_node[OF cT rdc repc ownc nbc pop tp1 g1 rd1 nb1] show ?thesis
  proof (elim disjE exE conjE)
    fix elemTy dims al sizes
    assume arr: "ty1 = CoreTy_Array elemTy dims" and na: "\<not> allocatable_dims dims"
      and match: "sizes_match_dims sizes dims" and v1e: "v1 = CV_Array al sizes fmempty"
      and cnt: "sizes_count sizes = 0"
    from zero_update[OF cnt fmempty_lookup ct rep' tpr[unfolded arr] na match ur[unfolded v1e]]
    obtain al1 where g0: "gsz genv enc ty' = 0" and wqe: "wq = CV_Array al1 sizes fmempty" by blast
    have b0: "bs' = []" using len g0 by simp
    from fe[unfolded flag_eq_def wqe] obtain al2 where wpe: "wp = CV_Array al2 sizes fmempty" by auto
    show ?thesis by (rule disjI1) (use b0 v1e wpe in blast)
  next
    fix tyN qN bsN
    assume cN: "is_complete_type tyN" and rg: "wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)"
      and rr: "wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN"
      and k1: "is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1"
      and k2: "\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
                 \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                        \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN)"
      and nodes: "\<forall>G q0. place_of G genv enc mem0 tyc qc p0 q0 \<longrightarrow> node mem0 ty1 q0 v1 tyN qN bsN"
    note nd = nodes[rule_format, OF po0]
    from node_part_update[OF nd por tpr ct gor rdo ur rep' ow' nb ap[unfolded rr] wr wr2 dj[unfolded rg] nb2[unfolded rr]]
    obtain bs'' where rd'': "mem_read mem2 qN (gsz genv enc tyN) = Some bs''"
      and rep'': "rep_val genv enc hmap mem2 tyN wq bs''"
      and re'': "reach_blocks genv enc mem2 tyN wq bs''
                  \<subseteq> (reach_blocks genv enc mem0 tyN v1 bsN - reach_blocks genv enc mem0 ty' vo bso)
                     \<union> reach_blocks genv enc mem0 ty' v' bs'"
      and ow'': "val_owned genv enc mem2 tyN wq bs''" by (elim exE conjE)
    note F = flag_eq_rep[OF fe, of mem2 tyN bs'']
    have "\<exists>tyN qN bsN bs''. is_complete_type tyN
              \<and> wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN
              \<and> (is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1)
              \<and> (\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
                 \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                        \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN))
              \<and> mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN wp bs''
              \<and> reach_blocks genv enc mem2 tyN wp bs''
                  \<subseteq> (reach_blocks genv enc mem0 tyN v1 bsN - reach_blocks genv enc mem0 ty' vo bso)
                     \<union> reach_blocks genv enc mem0 ty' v' bs'
              \<and> val_owned genv enc mem2 tyN wp bs''"
      using cN rg rr k1 k2 rd'' rep''[folded F(1)] re''[folded F(2)] ow''[folded F(3)] by (intro exI conjI)
    then show ?thesis by (rule disjI2)
  qed
qed

(* The same for Core's update of the cell: the value at p0 of the result. *)
theorem target_part_update:
  assumes cT: "is_complete_type tyc"
    and rdc: "mem_read mem0 qc (gsz genv enc tyc) = Some bsc" and repc: "rep_val genv enc hmap mem0 tyc vc bsc"
    and ownc: "val_owned genv enc mem0 tyc vc bsc"
    and nbc: "\<forall>bc offc. qc = MP_Addr bc offc \<longrightarrow> bc \<notin> reach_blocks genv enc mem0 tyc vc bsc"
    and po: "place_of G genv enc mem0 tyc qc (p0 @ rest) (MP_Addr b off)"
    and tp: "type_at_path genv tyc (p0 @ rest) = Some ty'" and ct: "is_complete_type ty'"
    and go: "get_value_at_path vc (p0 @ rest) = Inr vo"
    and rdo: "mem_read mem0 (MP_Addr b off) (gsz genv enc ty') = Some bso"
    and upd: "update_value_at_path vc (p0 @ rest) v' = Inr w"
    and rep': "rep_val genv enc hmap mem0 ty' v' bs'" and ow': "val_owned genv enc mem0 ty' v' bs'"
    and nb: "bs' = [] \<or> b \<notin> reach_blocks genv enc mem0 ty' v' bs'"
    and pop: "place_of G' genv enc mem0 tyc qc p0 q00"
    and tp1: "type_at_path genv tyc p0 = Some ty1"
    and g1: "get_value_at_path vc p0 = Inr v1"
    and rd1: "mem_read mem0 q00 (gsz genv enc ty1) = Some bs1"
    and nb1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc mem0 ty1 v1 bs1)"
    and ap: "reach_blocks genv enc mem0 ty' v' bs'
             \<inter> (wr_reach mem0 ty1 v1 bs1 - reach_blocks genv enc mem0 ty' vo bso) = {}"
    and wr: "mem_write mem0 (MP_Addr b off) bs' = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr b2 off2) new = Some mem2"
    and dj: "new = [] \<or> ptr_regions_disjoint (wr_range ty1 q00 bs1) (MP_Addr b2 off2, length new)"
    and nb2: "new = [] \<or> (b2 \<notin> wr_reach mem0 ty1 v1 bs1 \<and> b2 \<notin> reach_blocks genv enc mem0 ty' v' bs')"
  shows "\<exists>wp. get_value_at_path w p0 = Inr wp
     \<and> ((bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
        \<or> (\<exists>tyN qN bsN bs''. is_complete_type tyN
              \<and> wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)
              \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN
              \<and> (is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1)
              \<and> (\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
                 \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                        \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN))
              \<and> mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN wp bs''
              \<and> reach_blocks genv enc mem2 tyN wp bs''
                  \<subseteq> (reach_blocks genv enc mem0 tyN v1 bsN - reach_blocks genv enc mem0 ty' vo bso)
                     \<union> reach_blocks genv enc mem0 ty' v' bs'
              \<and> val_owned genv enc mem2 tyN wp bs''))"
proof -
  from update_get_prefix[OF upd] g1 obtain wq wp where ur: "update_value_at_path v1 rest v' = Inr wq"
    and gw: "get_value_at_path w p0 = Inr wp" and fe: "flag_eq wp wq" by auto
  note T = target_part_gen[OF cT rdc repc ownc nbc po tp ct go rdo ur fe rep' ow' nb pop tp1 g1 rd1 nb1 ap wr wr2 dj nb2]
  show ?thesis by (rule exI[of _ wp], rule conjI[OF gw T])
qed


section \<open>A target that neither write is below\<close>

(* Two writes apart from the piece of a target (from its range, and in no
   block that it reaches) leave the piece as it was. For a view the bytes
   of the descriptor are assumed to be unchanged (the place of a
   descriptor is not in the write set; SimStmtSwapFrame has it from the
   stability of what the frame's variables say). *)
lemma target_untouched:
  assumes cT: "is_complete_type tyc"
    and rdc: "mem_read mem0 qc (gsz genv enc tyc) = Some bsc" and repc: "rep_val genv enc hmap mem0 tyc vc bsc"
    and ownc: "val_owned genv enc mem0 tyc vc bsc"
    and nbc: "\<forall>bc offc. qc = MP_Addr bc offc \<longrightarrow> bc \<notin> reach_blocks genv enc mem0 tyc vc bsc"
    and pop: "place_of G' genv enc mem0 tyc qc p0 q00"
    and tp1: "type_at_path genv tyc p0 = Some ty1"
    and g1: "get_value_at_path vc p0 = Inr v1"
    and rd1: "mem_read mem0 q00 (gsz genv enc ty1) = Some bs1"
    and nb1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc mem0 ty1 v1 bs1)"
    and wr1: "mem_write mem0 (MP_Addr ba offa) n1 = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) n2 = Some mem2"
    and dj1: "n1 = [] \<or> ptr_regions_disjoint (wr_range ty1 q00 bs1) (MP_Addr ba offa, length n1)"
    and nx1: "n1 = [] \<or> ba \<notin> wr_reach mem0 ty1 v1 bs1"
    and dj2: "n2 = [] \<or> ptr_regions_disjoint (wr_range ty1 q00 bs1) (MP_Addr bb offb, length n2)"
    and nx2: "n2 = [] \<or> bb \<notin> wr_reach mem0 ty1 v1 bs1"
    and dsc: "\<not> is_complete_type ty1 \<longrightarrow> mem_read mem2 q00 (gsz genv enc ty1) = Some bs1"
  shows "mem_read mem2 q00 (gsz genv enc ty1) = Some bs1
         \<and> wr_reach mem2 ty1 v1 bs1 = wr_reach mem0 ty1 v1 bs1"
  using target_node[OF cT rdc repc ownc nbc pop tp1 g1 rd1 nb1]
proof (elim disjE exE conjE)
  fix elemTy dims al sizes
  assume arr: "ty1 = CoreTy_Array elemTy dims" and na: "\<not> allocatable_dims dims"
    and match: "sizes_match_dims sizes dims" and v1e: "v1 = CV_Array al sizes fmempty"
    and cnt: "sizes_count sizes = 0"
  have re: "reach_blocks genv enc mx ty1 v1 bs1 = reach_blocks genv enc mem0 ty1 v1 bs1" for mx
    unfolding arr v1e by (auto split: option.splits MPtr.splits)
  have wre: "wr_reach mem2 ty1 v1 bs1 = wr_reach mem0 ty1 v1 bs1" unfolding wr_reach_def re[of mem2] ..
  have rd: "mem_read mem2 q00 (gsz genv enc ty1) = Some bs1"
  proof (cases "is_complete_type ty1")
    case False
    with dsc show ?thesis by blast
  next
    case True
    then have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" unfolding arr by simp
    from pu_no_unknown_fixed[OF this na] have fx: "dims_all_fixed dims" .
    have sz: "sizes = dims_sizes dims" by (rule sizes_match_dims_fixed[OF match fx])
    have g0: "gsz genv enc ty1 = 0" unfolding arr using fx cnt[unfolded sz] by simp
    have b0: "bs1 = []" using mem_read_len[OF rd1] g0 by simp
    from write_read_ex[OF wr1 rd1] obtain bx where rx: "mem_read mem1 q00 (gsz genv enc ty1) = Some bx" by blast
    from write_read_ex[OF wr2 rx] obtain by' where ry: "mem_read mem2 q00 (gsz genv enc ty1) = Some by'" by blast
    have "by' = []" using mem_read_len[OF ry] g0 by simp
    with ry b0 show ?thesis by simp
  qed
  from rd wre show ?thesis by blast
next
  fix tyN qN bsN
  assume cN: "is_complete_type tyN" and rg: "wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)"
    and rr: "wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN"
    and k1: "is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1"
    and k2: "\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
               \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                      \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN)"
    and nodes: "\<forall>G q0. place_of G genv enc mem0 tyc qc p0 q0 \<longrightarrow> node mem0 ty1 q0 v1 tyN qN bsN"
  note nd = nodes[rule_format, OF pop]
  note oN = own_atD[OF conjunct1[OF nd[unfolded node_def]]]
  note K1 = own_at_write_apart[OF oN(1) oN(2) wr1 dj1[unfolded rg] nx1[unfolded rr]]
  have nx2': "n2 = [] \<or> bb \<notin> reach_blocks genv enc mem1 tyN v1 bsN" unfolding K1(3) using nx2[unfolded rr] .
  note K2 = own_at_write_apart[OF K1(1) K1(2) wr2 dj2[unfolded rg] nx2']
  have reN: "reach_blocks genv enc mem2 tyN v1 bsN = reach_blocks genv enc mem0 tyN v1 bsN"
    unfolding K2(3) K1(3) ..
  show ?thesis
  proof (cases "is_complete_type ty1")
    case c1: True
    with k1 have e: "tyN = ty1" "qN = q00" "bsN = bs1" by blast+
    have "wr_reach mem2 ty1 v1 bs1 = wr_reach mem0 ty1 v1 bs1"
      using c1 reN[unfolded e] by (simp add: wr_reach_def)
    with K2(1)[unfolded e] show ?thesis by blast
  next
    case inc: False
    from k2 inc obtain elemTy dims dimsN where dp: "desc_ptr enc bs1 = Some qN"
      and arr: "ty1 = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims"
      and tyN: "tyN = CoreTy_Array elemTy dimsN" and fxN: "dims_all_fixed dimsN" by blast
    from mem_read_Some_block[OF oN(1)] obtain blk od where qN: "qN = MP_Addr blk od" by blast
    from oN(2)[unfolded tyN] obtain al sizes elems where v1e: "v1 = CV_Array al sizes elems"
      by (cases v1) simp_all
    have sz: "sizes = dims_sizes dimsN" by (rule rep_val_FixedArray_E(1)[OF oN(2)[unfolded tyN v1e] fxN])
    have gs: "gsz genv enc tyN = gsz genv enc elemTy * sizes_count sizes" unfolding tyN using fxN sz by simp
    have dec: "decode_ptr enc (take (enc_ptr_size enc) bs1) = Some (MP_Addr blk od)"
      using dp unfolding desc_ptr_def qN .
    have R0: "reach_blocks genv enc mem0 ty1 v1 bs1 = insert blk (reach_blocks genv enc mem0 tyN v1 bsN)"
      unfolding arr tyN v1e by (rule reach_desc_fixed[OF nf fxN dec oN(1)[unfolded qN gs]])
    have R2: "reach_blocks genv enc mem2 ty1 v1 bs1 = insert blk (reach_blocks genv enc mem2 tyN v1 bsN)"
      unfolding arr tyN v1e by (rule reach_desc_fixed[OF nf fxN dec K2(1)[unfolded qN gs]])
    have "wr_reach mem2 ty1 v1 bs1 = wr_reach mem0 ty1 v1 bs1"
      using inc dp unfolding wr_reach_def R0 R2 reN qN by simp
    with dsc inc show ?thesis by blast
  qed
qed


end

end
