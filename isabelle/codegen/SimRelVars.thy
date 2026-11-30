theory SimRelVars
  imports SimRelFrame
begin

(* ========================================================================== *)
(* The simulation proof: the interface of the per-frame relation (variables, typing) *)
(* (minic/DESIGN.md, section 12.3)                                            *)
(* ========================================================================== *)

(* The third part of the interface of frame_rel: reading the variables
   through their representations, and what type soundness gives. *)

context codegen_sim
begin
section \<open>Interface: variables\<close>

(* A variable that the generator has a representation for: its location,
   the root of the location (a cell or a global) with the value there
   represented in its region, and the representation denoting the
   location. The value of the variable is the value at the path. *)
lemma frame_rel_var:
  assumes "frame_rel cg fm st ms" and "fmlookup (CG_Vars cg) x = Some rep"
    and "tyenv_lookup_var (CG_TyEnv cg) x = Some sty"
  obtains loc r ty0 path v0 where "var_loc st x = Some loc" and "loc_root fm loc = (r, ty0, path)"
    and "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and "loc_value st loc = get_value_at_path v0 path"
    and "type_at_path genv ty0 path = Some (ity st sty)"
    and "rep_kind_ok sty rep"
  sorry

(* The same for a cell and a path, as interp_lvalue gives them. *)
lemma frame_rel_cell:
  assumes "frame_rel cg fm st ms" and "a < length (IS_Store st)"
  shows "val_at (FM_Foot fm) ms (region_ptr (FM_Regions fm ! a)) (FM_Typing fm ! a) (IS_Store st ! a)"
  sorry

(* interp_lvalue on a variable gives the cell and the path of its location
   (never a global), and a valid cell. *)
lemma frame_rel_lvalue_Var:
  assumes "frame_rel cg fm st ms" and "interp_lvalue d fuel w st (CoreTm_Var x) = Inr (a, path)"
  shows "var_loc st x = Some (CL_Cell a path)" and "a < length (IS_Store st)"
  sorry

(* The address of a variable that is not lazy (rep_addr): it evaluates to a
   place of the path, and depends only on the footprint. *)
lemma rep_at_addr:
  assumes "rep_at fm tyargs ms rep (r, ty0, path)" and "rep_addr rep = Some a" and "fst r \<in> FM_Foot fm"
  obtains q where "eval_expr enc ms a = Some (MV_Ptr q)" and "stable (FM_Foot fm) ms a"
    and "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
  sorry

(* A scalar variable (VR_Scalar) is read directly. *)
lemma rep_at_scalar_read:
  assumes "rep_at fm tyargs ms (VR_Scalar n cty) (r, ty0, path)"
    and "val_at (FM_Foot fm) ms (region_ptr r) ty0 v"
  obtains mv where "scalar_val hmap v = Some mv" and "val_has_ty mv cty"
    and "eval_expr enc ms (ME_Var n) = Some mv" and "stable (FM_Foot fm) ms (ME_Var n)"
    and "path = []" and "scalar_ty ty0 = Some cty"
  sorry

(* A place of a path holds the value at the path (place_of_sound, in the
   vocabulary of this theory). *)
lemma place_of_val_at:
  assumes "val_at F ms q0 ty0 v0" and "place_of F genv enc (MS_Mem ms) ty0 q0 path q"
    and "get_value_at_path v0 path = Inr v"
  obtains ty' where "type_at_path genv ty0 path = Some ty'" and "val_at F ms q ty' v"
  sorry


section \<open>Interface: typing\<close>

(* The value of a well-typed term has its type, at the instantiation
   (type_soundness, in the vocabulary of this theory). *)
lemma fr_term_typed:
  assumes "frame_rel cg fm st ms" and "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty"
    and "interp_term d fuel st tm = Inr v"
  shows "value_has_type genv v (ity st ty)" and "value_has_type (CG_TyEnv cg) v (ity st ty)"
  sorry

lemma fr_terms_typed:
  assumes "frame_rel cg fm st ms"
    and "list_all2 (\<lambda>tm ty. core_term_type (CG_TyEnv cg) NotGhost tm = Some ty) tms tys"
    and "interp_term_list d fuel st tms = Inr vs"
  shows "list_all2 (\<lambda>v ty. value_has_type genv v (ity st ty)) vs tys"
  sorry

(* The type of a well-typed term is well kinded, and so are its parts. *)
lemma fr_type_wk:
  assumes "frame_rel cg fm st ms" and "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty"
  shows "is_well_kinded (CG_TyEnv cg) ty"
  using core_term_type_well_kinded[OF assms(2) fr_wf[OF assms(1)]] .

(* A complete static type has a complete instance. *)
lemma fr_ity_complete:
  assumes "frame_rel cg fm st ms" and "is_complete_type ty"
  shows "is_complete_type (ity st ty)"
  sorry

(* A value position (DESIGN.md section 10): a value that passed the check
   of value_position, at a complete type, reaches no block. This is the
   step from "not allocated" to the bytes. *)
lemma value_position_reach:
  assumes "frame_rel cg fm st ms" and "value_position st (Inr v) = Inr v'"
    and "value_has_type genv v (ity st ty)" and "is_complete_type ty"
    and "rep_val genv enc hmap mem (ity st ty) v bs"
  shows "v' = v" and "reach_blocks genv enc mem (ity st ty) v bs = {}"
  sorry

end

end
