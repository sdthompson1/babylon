theory SimPlaceCast
  imports SimPlace
begin

(* ========================================================================== *)
(* The simulation of terms: the place of an array cast *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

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
