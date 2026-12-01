theory SimPlace
  imports SimTermBase
begin

(* ========================================================================== *)
(* The simulation of terms: the place of a part of a value                    *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

(* The generator computes the address of a field, of a payload, of an array
   element and of an array cast from the address of the whole: in
   lower_addr and lower_term for the three projections and the cast, and in
   lazy_addr for a lazy reference. This theory has one lemma for each of
   the four steps. Each says that the generated expression evaluates to a
   pointer q that is one step of place_of (step_place, PlaceOf.thy) from
   the pointer q1 of the whole, and that it keeps its value.

   Two sets of blocks occur. G is where the value is: its place and what it
   reaches (val_at G). F is what the address expression may read: it has G
   and the footprint of the relation (the size parameters are read for the
   offsets). For an lvalue the two are the same; for a term that is not an
   lvalue G is the set of the blocks that the term's own statements
   allocated, which is how the place claim's clause about such terms goes
   through the projections.

   From a step, the value at q follows by step_place_val_at, and the place
   of a longer path by place_of_step. *)

context codegen_sim
begin

section \<open>Helpers\<close>

(* p + off in the generator's folded form (CodeGenEnv.ptr_add), for an
   offset inside a readable range at the pointer. *)
lemma eval_cg_ptr_add:
  fixes ms :: "'w MState"
  assumes "eval_expr enc ms p = Some (MV_Ptr q1)" and "eval_expr enc ms off = Some (MV_U64 (int n))"
    and "mem_read (MS_Mem ms) q1 k = Some bs" and "n \<le> k"
  shows "eval_expr enc ms (CodeGenEnv.ptr_add p off) = Some (MV_Ptr (ptr_off q1 n))"
proof (cases "off = u64_lit 0")
  case True
  have "eval_expr enc ms (u64_lit 0) = Some (MV_U64 (int 0))"
    by (rule eval_u64_lit_Some) simp
  with assms(2)[unfolded True] have n: "n = 0" by simp
  show ?thesis unfolding CodeGenEnv.ptr_add_def if_P[OF True] n using assms(1) by simp
next
  case False
  have pa: "MiniCMemory.ptr_add (MS_Mem ms) q1 (int n) = Some (ptr_off q1 n)"
    by (rule ptr_add_off[OF assms(3,4)])
  show ?thesis unfolding CodeGenEnv.ptr_add_def if_not_P[OF False] using assms(1,2) pa by simp
qed

(* The unfolded sum and product of two uint64_t expressions (what
   flat_index_raw and elem_offset_raw are made of), when the result fits. *)
lemma eval_raw_add:
  fixes ms :: "'w MState"
  assumes "eval_expr enc ms a = Some (MV_U64 x)" and "eval_expr enc ms b = Some (MV_U64 y)"
    and "0 \<le> x" and "0 \<le> y" and "x + y < int u64_max"
  shows "eval_expr enc ms (ME_Binop CB_Add a b) = Some (MV_U64 (x + y))"
  using assms by (simp add: eval_binop_u64_add)

lemma eval_raw_mul:
  fixes ms :: "'w MState"
  assumes "eval_expr enc ms a = Some (MV_U64 x)" and "eval_expr enc ms b = Some (MV_U64 y)"
    and "0 \<le> x" and "0 \<le> y" and "x * y < int u64_max"
  shows "eval_expr enc ms (ME_Binop CB_Mul a b) = Some (MV_U64 (x * y))"
  using assms mult_nonneg_nonneg[of x y] by (simp add: eval_binop_u64_mul)

(* The sizes of an array that has an element are positive, and each is at
   most the element count. *)
lemma in_bounds_sizes_fit:
  assumes "index_in_bounds sizes idx" and "sizes_count sizes < u64_max"
  shows "\<forall>n \<in> set sizes. 0 < n \<and> n < int u64_max"
  using assms
proof (induction sizes arbitrary: idx)
  case Nil
  show ?case by simp
next
  case (Cons n ns)
  from Cons.prems(1) obtain i is' where idx: "idx = i # is'" and b: "0 \<le> i" "i < n"
    and rest: "index_in_bounds ns is'"
    by (auto simp: index_in_bounds_Cons)
  have count: "sizes_count (n # ns) = nat n * sizes_count ns" by (simp add: sizes_count_def)
  have cp: "0 < sizes_count ns" by (rule index_in_bounds_count_pos[OF rest])
  have n0: "0 \<le> n" using b by linarith
  have np: "0 < nat n" using b by simp
  have le1: "sizes_count ns \<le> nat n * sizes_count ns" using np by (cases "nat n") simp_all
  have rl: "sizes_count ns < u64_max" by (rule le_less_trans[OF le1 Cons.prems(2)[unfolded count]])
  have le2: "nat n \<le> nat n * sizes_count ns" using cp by (cases "sizes_count ns") simp_all
  have "nat n < u64_max" by (rule le_less_trans[OF le2 Cons.prems(2)[unfolded count]])
  hence nl: "n < int u64_max" using nat_less_iff[OF n0] by simp
  from Cons.IH[OF rest rl] have ih: "\<forall>k \<in> set ns. 0 < k \<and> k < int u64_max" .
  show ?case using ih nl b by auto
qed

(* The value of the generator's unfolded flat index and element offset
   (CodeGenEnv.thy) for an index in bounds: every partial result is below
   the element count, respectively the size of the array. The counterpart
   of flat_index_expr_eval and elem_offset_expr_eval (SizeExpr.thy) for the
   forms without literal folding. *)
lemma flat_index_raw_eval:
  fixes ms :: "'w MState"
  assumes "list_all2 (\<lambda>e n. eval_expr enc ms e = Some (MV_U64 n)) ns sizes"
    and "list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i)) is idx"
    and "index_in_bounds sizes idx"
    and "sizes_count sizes < u64_max"
  shows "eval_expr enc ms (flat_index_raw ns is) = Some (MV_U64 (flat_index sizes idx))"
  using assms
proof (induction ns sizes arbitrary: "is" idx rule: list_all2_induct)
  case Nil
  then show ?case by simp
next
  case (Cons n' ns' n ns)
  from Cons.prems(2) obtain i is' where idx: "idx = i # is'" and bnds: "0 \<le> i" "i < n"
    and rest_ok: "index_in_bounds ns is'" by (auto simp: index_in_bounds_Cons)
  from Cons.prems(1) idx obtain i' is'' where "is": "is = i' # is''"
    and ei: "eval_expr enc ms i' = Some (MV_U64 i)"
    and rest_e: "list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i)) is'' is'"
    by (auto simp: list_all2_Cons2)
  show ?case
  proof (cases "ns' = []")
    case True
    with Cons.hyps(2) have ns: "ns = []" by simp
    with rest_ok have is': "is' = []" by simp
    with rest_e have is'': "is'' = []" by simp
    show ?thesis unfolding "is" idx True ns is' is'' using ei by simp
  next
    case False
    then obtain n2 ns2 where ns': "ns' = n2 # ns2" by (cases ns') auto
    have eq: "flat_index_raw (n' # ns') (i' # is'')
              = ME_Binop CB_Add i' (ME_Binop CB_Mul n' (flat_index_raw ns' is''))"
      unfolding ns' by (cases is'') simp_all
    have count: "sizes_count (n # ns) = nat n * sizes_count ns" by (simp add: sizes_count_def)
    have "1 \<le> nat n" using bnds by simp
    hence "1 * sizes_count ns \<le> nat n * sizes_count ns" by (rule mult_le_mono1)
    hence rest_le: "sizes_count ns \<le> sizes_count (n # ns)" unfolding count by simp
    have rest_lt: "sizes_count ns < u64_max" using rest_le Cons.prems(3) by (rule le_less_trans)
    have ih: "eval_expr enc ms (flat_index_raw ns' is'') = Some (MV_U64 (flat_index ns is'))"
      by (rule Cons.IH[OF rest_e rest_ok rest_lt])
    from flat_index_bounds[OF rest_ok]
    have fb: "0 \<le> flat_index ns is'" "flat_index ns is' < int (sizes_count ns)" by auto
    have lt: "i + n * flat_index ns is' < int (sizes_count (n # ns))"
    proof -
      have "flat_index ns is' + 1 \<le> int (sizes_count ns)" using fb by simp
      hence "n * (flat_index ns is' + 1) \<le> n * int (sizes_count ns)" using bnds by (intro mult_left_mono) auto
      thus ?thesis using bnds count by (simp add: algebra_simps)
    qed
    have lt_max: "int (sizes_count (n # ns)) \<le> int u64_max" using Cons.prems(3) by simp
    have n_nonneg: "0 \<le> n" using bnds by linarith
    have nn: "0 \<le> n * flat_index ns is'" using n_nonneg fb(1) by (rule mult_nonneg_nonneg)
    have mul_lt: "n * flat_index ns is' < int u64_max" using lt lt_max bnds(1) by linarith
    have mul: "eval_expr enc ms (ME_Binop CB_Mul n' (flat_index_raw ns' is''))
               = Some (MV_U64 (n * flat_index ns is'))"
      by (rule eval_raw_mul[OF Cons.hyps(1) ih n_nonneg fb(1) mul_lt])
    have sum_lt: "i + n * flat_index ns is' < int u64_max" using lt lt_max by linarith
    show ?thesis
      unfolding "is" idx eq flat_index.simps
      by (rule eval_raw_add[OF ei mul bnds(1) nn sum_lt])
  qed
qed

lemma elem_offset_raw_eval:
  fixes ms :: "'w MState"
  assumes "eval_expr enc ms se = Some (MV_U64 (int esz))"
    and "list_all2 (\<lambda>e n. eval_expr enc ms e = Some (MV_U64 n)) ns sizes"
    and "list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i)) is idx"
    and "index_in_bounds sizes idx"
    and "sizes_count sizes < u64_max"
    and "esz * sizes_count sizes < u64_max"
  shows "eval_expr enc ms (elem_offset_raw se ns is) = Some (MV_U64 (int (elem_offset esz sizes idx)))"
proof -
  have fi: "eval_expr enc ms (flat_index_raw ns is) = Some (MV_U64 (flat_index sizes idx))"
    by (rule flat_index_raw_eval[OF assms(2-5)])
  from flat_index_bounds[OF assms(4)]
  have fb: "0 \<le> flat_index sizes idx" "flat_index sizes idx < int (sizes_count sizes)" by auto
  have lt: "nat (flat_index sizes idx) < sizes_count sizes" using fb by (simp add: nat_less_iff)
  from mult_le_mono2[OF less_imp_le[OF lt], of esz] assms(6)
  have fits: "esz * nat (flat_index sizes idx) < u64_max" by (rule le_less_trans)
  have eq: "int (elem_offset esz sizes idx) = int esz * flat_index sizes idx"
    using fb unfolding elem_offset_def by simp
  have "int (esz * nat (flat_index sizes idx)) < int u64_max"
    using fits by (rule of_nat_less_iff[THEN iffD2])
  hence lt': "int esz * flat_index sizes idx < int u64_max" using fb(1) by simp
  show ?thesis
    unfolding elem_offset_raw_def eq by (rule eval_raw_mul[OF assms(1) fi _ fb(1) lt']) simp
qed

(* The flat index keeps its value when the sizes and the indices do. *)
lemma stable_flat_index_raw:
  fixes ms :: "'w MState"
  assumes "list_all (stable F ms) ns" and "list_all (stable F ms) is"
  shows "stable F ms (flat_index_raw ns is)"
  using assms by (induction ns "is" rule: flat_index_raw.induct) (simp_all add: stable_Binop)


section \<open>From a step to a value and to a path\<close>

lemma step_place_val_at:
  assumes "val_at G ms q1 ty1 v1" and "step_place G genv enc (MS_Mem ms) ty1 q1 s q"
    and "type_at_path genv ty1 [s] = Some ty'" and "step_get v1 s = Some v'"
  shows "val_at G ms q ty' v'"
proof -
  from assms(1) obtain b off bs where q1: "q1 = MP_Addr b off" and b: "b \<in> G"
    and rd: "mem_read (MS_Mem ms) q1 (gsz genv enc ty1) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ty1 v1 bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) ty1 v1 bs \<subseteq> G"
    by (rule val_atE)
  from step_place_sound[OF venc rep rd assms(2,3,4)] obtain bs' where
    rd': "mem_read (MS_Mem ms) q (gsz genv enc ty') = Some bs'"
    and rep': "rep_val genv enc hmap (MS_Mem ms) ty' v' bs'"
    and reach': "reach_blocks genv enc (MS_Mem ms) ty' v' bs'
                 \<subseteq> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs \<union> G"
    by blast
  have pin: "ptr_in G q" using step_place_ptr_in[OF assms(2)] by blast
  have sub: "reach_blocks genv enc (MS_Mem ms) ty' v' bs' \<subseteq> G" using reach' reach by blast
  show ?thesis by (rule val_atI[OF pin rd' rep' sub])
qed

lemma place_of_step:
  assumes "place_of F genv enc (MS_Mem ms) ty0 q0 path q1" and "type_at_path genv ty0 path = Some ty1"
    and "step_place F genv enc (MS_Mem ms) ty1 q1 s q" and "type_at_path genv ty1 [s] = Some ty2"
  shows "place_of F genv enc (MS_Mem ms) ty0 q0 (path @ [s]) q"
    and "type_at_path genv ty0 (path @ [s]) = Some ty2"
proof -
  show "place_of F genv enc (MS_Mem ms) ty0 q0 (path @ [s]) q"
    unfolding place_of_snoc using assms by blast
  show "type_at_path genv ty0 (path @ [s]) = Some ty2"
    using assms(2,4) by (simp add: type_at_path_append)
qed


section \<open>A field of a record\<close>

lemma step_field:
  assumes "frame_rel cg fm st ms"
    and "is_well_kinded (CG_TyEnv cg) (CoreTy_Record flds)" and "szok st (CoreTy_Record flds)"
    and "eval_expr enc ms p = Some (MV_Ptr q1)" and "stable F ms p"
    and "FM_Foot fm \<subseteq> F" and "G \<subseteq> F"
    and "val_at G ms q1 (ity st (CoreTy_Record flds)) v1"
    and "map_of flds f = Some fty"
  obtains q where
        "eval_expr enc ms (CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)) = Some (MV_Ptr q)"
    and "stable F ms (CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f))"
    and "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Record flds)) q1 (LVPath_RecordProj f) q"
    and "type_at_path genv (ity st (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (ity st fty)"
proof -
  let ?ftys = "map (\<lambda>(n, t). (n, ity st t)) flds"
  let ?off = "field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ?ftys f"
  let ?e = "CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)"
  from assms(8)[unfolded ity_Record] obtain b off bs where q1: "q1 = MP_Addr b off" and bG: "b \<in> G"
    and rd: "mem_read (MS_Mem ms) q1 (gsz genv enc (CoreTy_Record ?ftys)) = Some bs"
    by (rule val_atE)
  have mo: "map_of ?ftys f = Some (ity st fty)" using assms(9) by (induction flds) auto
  have bound: "?off + gsz genv enc (ity st fty) \<le> gsz genv enc (CoreTy_Record ?ftys)"
    by (rule field_offset_bound[OF mo])
  have le: "?off \<le> gsz genv enc (CoreTy_Record ?ftys)" using bound by simp
  note eo = eval_field_off[OF assms(1,2,3), of f]
  have ev': "eval_expr enc ms ?e = Some (MV_Ptr (ptr_off q1 ?off))"
    by (rule eval_cg_ptr_add[OF assms(4) eo(1) rd le])
  have pinG: "ptr_in G q1" unfolding q1 using bG by simp
  have pinF: "ptr_in F q1" by (rule ptr_in_mono[OF pinG assms(7)])
  have st': "stable F ms ?e"
    by (rule stable_ptr_add[OF assms(5) stable_mono[OF eo(2) assms(6)] assms(4) pinF])
  have ps: "path_step genv enc (MS_Mem ms) (CoreTy_Record ?ftys) bs (LVPath_RecordProj f)
            = Some (ity st fty, slice ?off (gsz genv enc (ity st fty)) bs, PL_Here ?off)"
    using mo by simp
  have "step_place G genv enc (MS_Mem ms) (CoreTy_Record ?ftys) q1 (LVPath_RecordProj f)
          (loc_ptr q1 (PL_Here ?off))"
    by (rule path_step_step_place[OF rd ps pinG]) (simp add: pinG)
  hence sp: "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Record flds)) q1 (LVPath_RecordProj f)
               (ptr_off q1 ?off)"
    unfolding ity_Record by simp
  have ty: "type_at_path genv (ity st (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (ity st fty)"
    unfolding ity_Record using mo by simp
  show thesis by (rule that[OF ev' st' sp ty])
qed


section \<open>The payload of a variant\<close>

lemma step_payload:
  assumes "frame_rel cg fm st ms"
    and "eval_expr enc ms p = Some (MV_Ptr q1)" and "stable F ms p"
    and "FM_Foot fm \<subseteq> F" and "G \<subseteq> F"
    and "val_at G ms q1 (ity st (CoreTy_Datatype dtName targs)) v1"
    and "step_get v1 (LVPath_VariantProj c) = Some v'"
  obtains q ty' where
        "eval_expr enc ms (CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)) = Some (MV_Ptr q)"
    and "stable F ms (CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName))"
    and "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Datatype dtName targs)) q1 (LVPath_VariantProj c) q"
    and "type_at_path genv (ity st (CoreTy_Datatype dtName targs)) [LVPath_VariantProj c] = Some ty'"
proof -
  let ?targs = "map (ity st) targs"
  let ?dty = "CoreTy_Datatype dtName ?targs"
  let ?n = "tag_size genv dtName"
  let ?e = "CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)"
  have ity: "ity st (CoreTy_Datatype dtName targs) = ?dty" by simp
  from assms(7) have v1: "v1 = CV_Variant c v'" by (cases v1) (auto split: if_splits)
  from assms(6)[unfolded ity] obtain b off bs where q1: "q1 = MP_Addr b off" and bG: "b \<in> G"
    and rd: "mem_read (MS_Mem ms) q1 (gsz genv enc ?dty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ?dty v1 bs"
    by (rule val_atE)
  have "\<exists>dt args tyvars payloadTy. ?dty = CoreTy_Datatype dt args
          \<and> fmlookup (TE_DataCtors genv) c = Some (dt, tyvars, payloadTy)"
    by (rule rep_val_Variant_E[OF rep[unfolded v1]]) (intro exI conjI)
  then obtain dt args tyvars payloadTy where
    dty: "?dty = CoreTy_Datatype dt args"
    and lk0: "fmlookup (TE_DataCtors genv) c = Some (dt, tyvars, payloadTy)"
    by (elim exE conjE)
  from dty have dt: "dt = dtName" by simp
  note lk = lk0[unfolded dt]
  let ?pty = "apply_subst (fmap_of_list (zip tyvars ?targs)) payloadTy"
  have ts: "tag_size (CG_TyEnv cg) dtName = ?n"
    unfolding tag_size_def tag_bits_def dt_ctors_def same_tablesD(3)[OF fr_tables[OF assms(1)]] ..
  have le: "?n \<le> gsz genv enc ?dty" by (rule tag_size_le_type_size)
  have lt: "?n < u64_max" using tag_size_le_4[of genv dtName] by (simp add: u64_max_def)
  have eo: "eval_expr enc ms (tag_off (CG_TyEnv cg) dtName) = Some (MV_U64 (int ?n))"
    unfolding tag_off_def ts by (rule eval_u64_lit_Some[OF lt])
  have so: "stable F ms (tag_off (CG_TyEnv cg) dtName)" unfolding tag_off_def by (rule stable_Int)
  have ev': "eval_expr enc ms ?e = Some (MV_Ptr (ptr_off q1 ?n))"
    by (rule eval_cg_ptr_add[OF assms(2) eo rd le])
  have pinG: "ptr_in G q1" unfolding q1 using bG by simp
  have pinF: "ptr_in F q1" by (rule ptr_in_mono[OF pinG assms(5)])
  have st': "stable F ms ?e" by (rule stable_ptr_add[OF assms(3) so assms(2) pinF])
  have ps: "path_step genv enc (MS_Mem ms) ?dty bs (LVPath_VariantProj c)
            = Some (?pty, slice ?n (gsz genv enc ?pty) bs, PL_Here ?n)"
    using lk by simp
  have "step_place G genv enc (MS_Mem ms) ?dty q1 (LVPath_VariantProj c) (loc_ptr q1 (PL_Here ?n))"
    by (rule path_step_step_place[OF rd ps pinG]) (simp add: pinG)
  hence sp: "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Datatype dtName targs)) q1
               (LVPath_VariantProj c) (ptr_off q1 ?n)"
    unfolding ity by simp
  have ty: "type_at_path genv (ity st (CoreTy_Datatype dtName targs)) [LVPath_VariantProj c] = Some ?pty"
    unfolding ity using lk by simp
  show thesis by (rule that[OF ev' st' sp ty])
qed


section \<open>An element of an array\<close>

(* The index expressions hold the index that Core computed (unsigned 64-bit
   values), which is in bounds: the element exists. For a fixed array the
   element is at its offset from q1; for a descriptor the data pointer and
   the sizes are loaded from the descriptor at q1, and the element is at its
   offset in the data block, which is among the blocks the value reaches.
   The size of the element type is computed whatever the form of the
   array, so the element type must fit (for a descriptor that does not
   follow from the array type fitting). *)
lemma step_index:
  assumes "frame_rel cg fm st ms"
    and "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims)" and "szok st (CoreTy_Array elemTy dims)"
    and "eval_expr enc ms p = Some (MV_Ptr q1)" and "stable F ms p"
    and "FM_Foot fm \<subseteq> F" and "G \<subseteq> F"
    and "val_at G ms q1 (ity st (CoreTy_Array elemTy dims)) v1"
    and "list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i) \<and> stable F ms e) es idx"
    and "step_get v1 (LVPath_ArrayProj idx) = Some v'"
    and "szok st elemTy"
  obtains q where
        "eval_expr enc ms (elem_addr (CG_TyEnv cg) elemTy dims p es) = Some (MV_Ptr q)"
    and "stable F ms (elem_addr (CG_TyEnv cg) elemTy dims p es)"
    and "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayProj idx) q"
    and "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayProj idx] = Some (ity st elemTy)"
proof -
  note fr = assms(1) and wk = assms(2) and sz = assms(3) and ep = assms(4) and sp = assms(5)
    and FF = assms(6) and GF = assms(7) and va = assms(8) and es = assms(9) and sg = assms(10)
    and szE = assms(11)
  let ?ety = "ity st elemTy"
  let ?aty = "CoreTy_Array ?ety dims"
  let ?esz = "gsz genv enc ?ety"
  let ?se = "size_of (CG_TyEnv cg) elemTy"
  let ?ps = "enc_ptr_size enc"
  let ?d = "length dims"
  let ?e = "elem_addr (CG_TyEnv cg) elemTy dims p es"
  have ity: "ity st (CoreTy_Array elemTy dims) = ?aty" by simp
  (* the array value and its element *)
  from sg obtain al sizes elems where v1: "v1 = CV_Array al sizes elems"
    and lk: "fmlookup elems idx = Some v'"
    by (cases v1) auto
  let ?eo = "elem_offset ?esz sizes idx"
  from va[unfolded ity] obtain b off bs where q1: "q1 = MP_Addr b off" and bG: "b \<in> G"
    and rd: "mem_read (MS_Mem ms) q1 (gsz genv enc ?aty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ?aty v1 bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) ?aty v1 bs \<subseteq> G"
    by (rule val_atE)
  note repA = rep[unfolded v1]
  have md: "sizes_match_dims sizes dims \<and> fmdom elems = fset_of_list (all_indices sizes)"
    by (rule rep_val_Array_E[OF repA]) simp
  have lenm: "length sizes = length dims" using md by (simp add: sizes_match_dims_length)
  have "idx |\<in>| fmdom elems" using lk by (rule fmdomI)
  hence "idx \<in> set (all_indices sizes)" using md by (simp add: fset_of_list_elem)
  hence inb: "index_in_bounds sizes idx" by (simp add: in_all_indices_iff)
  (* the element size and the index expressions *)
  have wkE: "is_well_kinded (CG_TyEnv cg) elemTy" using wk by simp
  note eo = eval_cg_size[OF fr wkE szE]
  have ese: "eval_expr enc ms ?se = Some (MV_U64 (int ?esz))" using eo(1) unfolding cg_size_def .
  have ses: "stable F ms ?se" by (rule stable_mono[OF eo(2)[unfolded cg_size_def] FF])
  have esl: "list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i)) es idx"
    by (rule list_all2_mono[OF es]) simp
  have ess: "list_all (stable F ms) es"
    using es unfolding list_all2_conv_all_nth list_all_length by simp
  have pinG: "ptr_in G q1" unfolding q1 using bG by simp
  have pinF: "ptr_in F q1" by (rule ptr_in_mono[OF pinG GF])
  have ty: "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayProj idx] = Some ?ety"
    by simp
  show thesis
  proof (cases "dims_all_fixed dims")
    case True
    (* a fixed array: the element is inside the bytes at q1 *)
    have szs: "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF repA True])
    have gs: "gsz genv enc ?aty = ?esz * sizes_count sizes" using True by (simp add: szs)
    have fit: "?esz * sizes_count sizes < u64_max" using gsz_fits[OF sz] True by (simp add: szs)
    have cnt: "sizes_count sizes < u64_max"
      using sz[unfolded szok_def size_fits_def] True by (simp add: szs)
    note pos = in_bounds_sizes_fit[OF inb cnt]
    have nsl: "list_all2 (\<lambda>e n. eval_expr enc ms e = Some (MV_U64 n)) (fixed_dim_exprs dims) sizes"
      unfolding fixed_dim_exprs_def szs dims_sizes_def list_all2_map1 list_all2_map2
    proof (rule list.rel_refl_strong)
      fix dm assume "dm \<in> set dims"
      hence "dim_fixed dm \<in> set sizes" unfolding szs dims_sizes_def by simp
      with pos have b: "0 < dim_fixed dm" "dim_fixed dm < int u64_max" by auto
      have lt: "dim_size dm < u64_max" unfolding dim_size_def using b by (simp add: nat_less_iff)
      have eq: "int (dim_size dm) = dim_fixed dm" unfolding dim_size_def using b by simp
      show "eval_expr enc ms (u64_lit (dim_size dm)) = Some (MV_U64 (dim_fixed dm))"
        unfolding eval_u64_lit using lt eq by simp
    qed
    have nss: "list_all (stable F ms) (fixed_dim_exprs dims)"
      unfolding fixed_dim_exprs_def by (simp add: list_all_iff)
    have off: "eval_expr enc ms (elem_offset_raw ?se (fixed_dim_exprs dims) es) = Some (MV_U64 (int ?eo))"
      by (rule elem_offset_raw_eval[OF ese nsl esl inb cnt fit])
    have sto: "stable F ms (elem_offset_raw ?se (fixed_dim_exprs dims) es)"
      unfolding elem_offset_raw_def by (rule stable_Binop[OF ses stable_flat_index_raw[OF nss ess]])
    have le: "?eo \<le> gsz genv enc ?aty" using elem_offset_bound[OF inb, of ?esz] unfolding gs by simp
    have pa: "MiniCMemory.ptr_add (MS_Mem ms) q1 (int ?eo) = Some (ptr_off q1 ?eo)"
      by (rule ptr_add_off[OF rd le])
    have ev': "eval_expr enc ms ?e = Some (MV_Ptr (ptr_off q1 ?eo))"
      unfolding elem_addr_def if_P[OF True] using ep off pa by simp
    have st': "stable F ms ?e"
      unfolding elem_addr_def if_P[OF True] by (rule stable_PtrAdd[OF sp sto ep pinF])
    have ps: "path_step genv enc (MS_Mem ms) ?aty bs (LVPath_ArrayProj idx)
              = Some (?ety, slice ?eo ?esz bs, PL_Here ?eo)"
      using True inb by (simp add: szs)
    have "step_place G genv enc (MS_Mem ms) ?aty q1 (LVPath_ArrayProj idx) (loc_ptr q1 (PL_Here ?eo))"
      by (rule path_step_step_place[OF rd ps pinG]) (simp add: pinG)
    hence spl: "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Array elemTy dims)) q1
                  (LVPath_ArrayProj idx) (ptr_off q1 ?eo)"
      by simp
    show thesis by (rule that[OF ev' st' spl ty])
  next
    case False
    (* a descriptor: the data pointer and the sizes are read at q1 *)
    have cpos: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb] by simp
    have "\<exists>p0 data. sizes_valid sizes \<and> sizes_count sizes < u64_max
            \<and> ?esz * sizes_count sizes < u64_max
            \<and> desc_dims_ok enc sizes bs \<and> take ?ps bs = encode_ptr enc p0
            \<and> data_region_ok (MS_Mem ms) (allocatable_dims dims) p0 (?esz * sizes_count sizes) data"
    proof (rule rep_val_Desc_E[OF repA False])
      fix p0
      assume a: "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
          "desc_dims_ok enc sizes bs" "take ?ps bs = encode_ptr enc p0"
        and dd: "sizes_count sizes \<noteq> 0 \<Longrightarrow>
               \<exists>data. data_region_ok (MS_Mem ms) (allocatable_dims dims) p0 (?esz * sizes_count sizes) data
                    \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                         rep_val genv enc hmap (MS_Mem ms) ?ety v
                           (slice (elem_offset ?esz sizes idx) ?esz data))"
      from dd[OF cpos] obtain data where
        "data_region_ok (MS_Mem ms) (allocatable_dims dims) p0 (?esz * sizes_count sizes) data"
        by blast
      with a show ?thesis by blast
    qed
    then obtain p0 data where sv: "sizes_valid sizes" and cnt: "sizes_count sizes < u64_max"
      and fit: "?esz * sizes_count sizes < u64_max"
      and ddo: "desc_dims_ok enc sizes bs" and tk: "take ?ps bs = encode_ptr enc p0"
      and dr: "data_region_ok (MS_Mem ms) (allocatable_dims dims) p0 (?esz * sizes_count sizes) data"
      by (elim exE conjE)
    from dr have drd: "mem_read (MS_Mem ms) p0 (?esz * sizes_count sizes) = Some data"
      unfolding data_region_ok_def by simp
    then obtain blk boff where p0: "p0 = MP_Addr blk boff" by (cases p0) (simp_all add: mem_read_def)
    (* the data block is among the blocks the value reaches *)
    have blk: "blk \<in> G"
      by (rule subsetD[OF reach[unfolded v1] reach_blocks_Desc[OF venc False tk[unfolded p0]]])
    have pinG0: "ptr_in G p0" unfolding p0 using blk by simp
    have pinF0: "ptr_in F p0" by (rule ptr_in_mono[OF pinG0 GF])
    have gs: "gsz genv enc ?aty = desc_size ?ps ?d" using False by simp
    note rdd = rd[unfolded gs]
    have dfit: "desc_size ?ps ?d < u64_max" using gsz_fits[OF sz] False by simp
    (* the data pointer *)
    have "mem_read (MS_Mem ms) (ptr_off q1 0) ?ps = Some (slice 0 ?ps bs)"
      by (rule mem_read_sub[OF rdd]) (simp add: desc_size_def)
    hence rdp: "mem_read (MS_Mem ms) q1 ?ps = Some (take ?ps bs)" by (simp add: slice_0)
    have "mem_load enc (MS_Mem ms) CTy_CharPtr q1 = decode_val enc CTy_CharPtr (encode_ptr enc p0)"
      unfolding mem_load_def using rdp tk by simp
    also have "\<dots> = Some (MV_Ptr p0)" using decode_ptr_encode_ptr[OF venc, of p0] by simp
    finally have ldp: "mem_load enc (MS_Mem ms) CTy_CharPtr q1 = Some (MV_Ptr p0)" .
    have edd: "eval_expr enc ms (desc_data p) = Some (MV_Ptr p0)"
      unfolding desc_data_def using ep ldp by simp
    have sdd: "stable F ms (desc_data p)" unfolding desc_data_def by (rule stable_Load[OF sp ep pinF])
    (* the sizes *)
    have dimk: "eval_expr enc ms (ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k))) = Some (MV_U64 (sizes ! k))
                \<and> stable F ms (ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k)))"
      if k: "k < ?d" for k
    proof -
      let ?o = "desc_dim_offset ?ps k"
      have k': "k < length sizes" using k lenm by simp
      have bnd: "?o + 8 \<le> desc_size ?ps ?d" by (rule desc_dim_offset_bound[OF k])
      have lt: "?ps + 8 * k < u64_max" using bnd dfit by (simp add: desc_dim_offset_def)
      have e1: "eval_expr enc ms ME_PtrSize = Some (MV_U64 (int ?ps))" by simp
      have e2: "eval_expr enc ms (u64_lit (8 * k)) = Some (MV_U64 (int (8 * k)))"
        by (rule eval_u64_lit_Some) (use lt in simp)
      have eof: "eval_expr enc ms (dim_off k) = Some (MV_U64 (int ?o))"
        unfolding dim_off_def desc_dim_offset_def by (rule eval_e_add[OF e1 e2 lt])
      have sof: "stable F ms (dim_off k)" unfolding dim_off_def e_fold2_def by (simp add: stable_Binop)
      have le: "?o \<le> desc_size ?ps ?d" using bnd by simp
      have ea: "eval_expr enc ms (CodeGenEnv.ptr_add p (dim_off k)) = Some (MV_Ptr (ptr_off q1 ?o))"
        by (rule eval_cg_ptr_add[OF ep eof rdd le])
      have sa: "stable F ms (CodeGenEnv.ptr_add p (dim_off k))"
        by (rule stable_ptr_add[OF sp sof ep pinF])
      have rdk: "mem_read (MS_Mem ms) (ptr_off q1 ?o) 8 = Some (slice ?o 8 bs)"
        by (rule mem_read_sub[OF rdd bnd])
      have fits: "val_has_ty (MV_U64 (sizes ! k)) CTy_U64"
        using sv k' unfolding sizes_valid_def list_all_length by simp
      have sl: "slice ?o 8 bs = encode_val enc (MV_U64 (sizes ! k))"
        using ddo k' unfolding desc_dims_ok_def by blast
      have "mem_load enc (MS_Mem ms) CTy_U64 (ptr_off q1 ?o) = decode_val enc CTy_U64 (slice ?o 8 bs)"
        unfolding mem_load_def using rdk by simp
      also have "\<dots> = Some (MV_U64 (sizes ! k))"
        unfolding sl by (rule decode_val_encode_val[OF venc fits])
      finally have ld: "mem_load enc (MS_Mem ms) CTy_U64 (ptr_off q1 ?o) = Some (MV_U64 (sizes ! k))" .
      have el: "eval_expr enc ms (ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k))) = Some (MV_U64 (sizes ! k))"
        using ea ld by simp
      have sl': "stable F ms (ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k)))"
        by (rule stable_Load[OF sa ea]) (simp add: pinF)
      show ?thesis using el sl' by (rule conjI)
    qed
    have nsl: "list_all2 (\<lambda>e n. eval_expr enc ms e = Some (MV_U64 n)) (desc_dim_exprs p ?d) sizes"
      unfolding desc_dim_exprs_def list_all2_conv_all_nth
    proof (intro conjI allI impI)
      show "length (map (\<lambda>k. ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k))) [0..<?d]) = length sizes"
        using lenm by simp
    next
      fix k assume "k < length (map (\<lambda>k. ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k))) [0..<?d])"
      hence k: "k < ?d" by simp
      have "map (\<lambda>k. ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k))) [0..<?d] ! k
            = ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k))"
        using k by simp
      thus "eval_expr enc ms (map (\<lambda>k. ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k))) [0..<?d] ! k)
            = Some (MV_U64 (sizes ! k))"
        using dimk[OF k, THEN conjunct1] by simp
    qed
    have nss: "list_all (stable F ms) (desc_dim_exprs p ?d)"
      unfolding desc_dim_exprs_def list_all_iff using dimk by auto
    have off: "eval_expr enc ms (elem_offset_raw ?se (desc_dim_exprs p ?d) es) = Some (MV_U64 (int ?eo))"
      by (rule elem_offset_raw_eval[OF ese nsl esl inb cnt fit])
    have sto: "stable F ms (elem_offset_raw ?se (desc_dim_exprs p ?d) es)"
      unfolding elem_offset_raw_def by (rule stable_Binop[OF ses stable_flat_index_raw[OF nss ess]])
    (* the element is inside the data block *)
    have le: "?eo \<le> ?esz * sizes_count sizes" using elem_offset_bound[OF inb, of ?esz] by simp
    have pa: "MiniCMemory.ptr_add (MS_Mem ms) p0 (int ?eo) = Some (ptr_off p0 ?eo)"
      by (rule ptr_add_off[OF drd le])
    have ev': "eval_expr enc ms ?e = Some (MV_Ptr (ptr_off p0 ?eo))"
      unfolding elem_addr_def if_not_P[OF False] using edd off pa by simp
    have st': "stable F ms ?e"
      unfolding elem_addr_def if_not_P[OF False] by (rule stable_PtrAdd[OF sdd sto edd pinF0])
    have rd1: "mem_read (MS_Mem ms) (ptr_off p0 ?eo) ?esz = Some (slice ?eo ?esz data)"
      by (rule mem_read_sub[OF drd elem_offset_bound[OF inb]])
    have dp: "desc_ptr enc bs = Some p0" by (rule desc_ptr_of_take[OF venc tk])
    have ds: "desc_sizes enc ?d bs = Some sizes"
      using desc_sizes_of_dims_ok[OF venc sv ddo] unfolding lenm .
    have ps: "path_step genv enc (MS_Mem ms) ?aty bs (LVPath_ArrayProj idx)
              = Some (?ety, slice ?eo ?esz data, PL_Mem (ptr_off p0 ?eo))"
      using False dp ds inb rd1 by simp
    have pinG': "ptr_in G (loc_ptr q1 (PL_Mem (ptr_off p0 ?eo)))" using pinG0 by simp
    have "step_place G genv enc (MS_Mem ms) ?aty q1 (LVPath_ArrayProj idx)
            (loc_ptr q1 (PL_Mem (ptr_off p0 ?eo)))"
      by (rule path_step_step_place[OF rd ps pinG pinG'])
    hence spl: "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Array elemTy dims)) q1
                  (LVPath_ArrayProj idx) (ptr_off p0 ?eo)"
      by simp
    show thesis by (rule that[OF ev' st' spl ty])
  qed
qed

end

end
