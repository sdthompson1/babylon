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
   values), which is in bounds: the element exists. *)
lemma step_index:
  assumes "frame_rel cg fm st ms"
    and "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims)" and "szok st (CoreTy_Array elemTy dims)"
    and "eval_expr enc ms p = Some (MV_Ptr q1)" and "stable F ms p"
    and "FM_Foot fm \<subseteq> F" and "G \<subseteq> F"
    and "val_at G ms q1 (ity st (CoreTy_Array elemTy dims)) v1"
    and "list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i) \<and> stable F ms e) es idx"
    and "step_get v1 (LVPath_ArrayProj idx) = Some v'"
  obtains q where
        "eval_expr enc ms (elem_addr (CG_TyEnv cg) elemTy dims p es) = Some (MV_Ptr q)"
    and "stable F ms (elem_addr (CG_TyEnv cg) elemTy dims p es)"
    and "step_place G genv enc (MS_Mem ms) (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayProj idx) q"
    and "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayProj idx] = Some (ity st elemTy)"
  sorry


section \<open>An array cast\<close>

(* cast_place: the identity between dimensions of the same category; a new
   descriptor temporary from fixed to descriptor (build_desc), which is a
   view of the array at q1; the data pointer from descriptor to fixed, or
   the descriptor's own address when the fixed type has no elements. The
   statements (those of build_desc, or none) allocate the temporary, so
   the value and the address are described with the new blocks added. *)
lemma step_cast:
  assumes "frame_rel cg fm st ms" and "names_ok ms s"
    and "cast_place cg (CoreTy_Array elemTy dims) (CoreTy_Array elemTy dims') p s = Inr ((S, p'), s')"
    and "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims)" and "szok st (CoreTy_Array elemTy dims)"
    and "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims')" and "szok st (CoreTy_Array elemTy dims')"
    and "eval_expr enc ms p = Some (MV_Ptr q1)" and "stable F ms p"
    and "FM_Foot fm \<subseteq> F" and "G \<subseteq> F" and "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and "val_at G ms q1 (ity st (CoreTy_Array elemTy dims)) v1"
    and "step_get v1 (LVPath_ArrayCast dims') = Some v'"
  obtains ms' q where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' p' = Some (MV_Ptr q)"
    and "stable (F \<union> new_blocks ms ms') ms' p'"
    and "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
           (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') q"
    and "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
         = Some (ity st (CoreTy_Array elemTy dims'))"
  sorry

end

end
