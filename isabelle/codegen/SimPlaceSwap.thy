theory SimPlaceSwap
  imports SimPlaceUpdate RepValTwo CoreTypeAcyclic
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

end

end
