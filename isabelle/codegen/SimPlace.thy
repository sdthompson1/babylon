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

section \<open>From a step to a value and to a path\<close>

lemma step_place_val_at:
  assumes "val_at G ms q1 ty1 v1" and "step_place G genv enc (MS_Mem ms) ty1 q1 s q"
    and "type_at_path genv ty1 [s] = Some ty'" and "step_get v1 s = Some v'"
  shows "val_at G ms q ty' v'"
  sorry

lemma place_of_step:
  assumes "place_of F genv enc (MS_Mem ms) ty0 q0 path q1" and "type_at_path genv ty0 path = Some ty1"
    and "step_place F genv enc (MS_Mem ms) ty1 q1 s q" and "type_at_path genv ty1 [s] = Some ty2"
  shows "place_of F genv enc (MS_Mem ms) ty0 q0 (path @ [s]) q"
    and "type_at_path genv ty0 (path @ [s]) = Some ty2"
  sorry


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
  sorry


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
  sorry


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
