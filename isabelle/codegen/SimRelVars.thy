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

section \<open>Helpers\<close>

(* A represented cell whose block and reachable blocks are in F is a value
   at the pointer of its region. *)
lemma cell_val_at:
  assumes "cell_rep genv enc hmap (MS_Mem ms) ty v r" and "fst r \<in> F"
    and "cell_reach genv enc (MS_Mem ms) ty v r \<subseteq> F"
  shows "val_at F ms (region_ptr r) ty v"
proof -
  from assms(1) obtain bs where rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs" by (rule cell_rep_bytes)
  have reach: "reach_blocks genv enc (MS_Mem ms) ty v bs \<subseteq> F"
    using assms(3) unfolding cell_reach_def region_bytes_def rd by simp
  have p: "ptr_in F (region_ptr r)" unfolding region_ptr_def using assms(2) by simp
  show ?thesis by (rule val_atI[OF p rd rep reach])
qed

(* The two environments have the same tables, so they type values and paths
   alike. *)
lemma fr_value_has_type_genv:
  assumes "frame_rel cg fm st ms"
  shows "value_has_type (CG_TyEnv cg) v ty = value_has_type genv v ty"
  by (rule value_has_type_ground_cong_env[OF same_tablesD(2,1)[OF fr_tables[OF assms]]])

lemma fr_type_at_path_genv:
  assumes "frame_rel cg fm st ms"
  shows "type_at_path genv ty path = type_at_path (CG_TyEnv cg) ty path"
  by (rule type_at_path_cong_env[OF same_tablesD(2)[OF fr_tables[OF assms]]])

(* The type of a global is closed: it is its own instance. *)
lemma genv_global_closed:
  assumes "fmlookup (TE_GlobalVars genv) g = Some ty"
  shows "apply_subst subst ty = ty"
proof -
  have wk: "is_well_kinded (genv \<lparr> TE_TypeVars := TE_AbstractTypes genv \<rparr>) ty"
    using genv_wf assms unfolding tyenv_well_formed_def tyenv_vars_well_kinded_def by blast
  have "type_tyvars ty \<subseteq> {}"
    using is_well_kinded_type_tyvars_subset[OF wk] by (simp add: genv_no_abstract)
  then have "type_tyvars ty \<inter> fset (fmdom subst) = {}" by blast
  then show ?thesis by (rule apply_subst_disjoint_id)
qed

(* What state_matches_env says about a local of the environment: it is a
   cell of the store typed at the instance of its static type, or a
   reference whose path leads to that type. *)
lemma fr_local_var:
  assumes "frame_rel cg fm st ms" and "fmlookup (TE_LocalVars (CG_TyEnv cg)) x = Some sty"
  shows "local_var_in_state_with_type st (CG_TyEnv cg) (FM_Typing fm) x sty"
  using fr_matches[OF assms(1)] assms(2)
  unfolding state_matches_env_def local_vars_exist_in_state_def by blast

(* A variable of the state that is a local or a reference is a local of the
   environment. *)
lemma fr_no_extra_local:
  assumes "frame_rel cg fm st ms" and "fmlookup (TE_LocalVars (CG_TyEnv cg)) x = None"
  shows "fmlookup (IS_Locals st) x = None" and "fmlookup (IS_Refs st) x = None"
  using fr_matches[OF assms(1)] assms(2)
  unfolding state_matches_env_def no_extra_local_vars_def by blast+


(* A cell that has bytes of its own, as a value at its region. *)
lemma frame_rel_cell:
  assumes "frame_rel cg fm st ms" and "a < length (IS_Store st)" and "FM_Alias fm a = None"
  shows "val_at (FM_Foot fm) ms (region_ptr (FM_Regions fm ! a)) (FM_Typing fm ! a) (IS_Store st ! a)"
proof (rule cell_val_at)
  show "cell_rep genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
    by (rule cells_rep_cell[OF fr_cells[OF assms(1)] assms(2,3)])
  show "fst (FM_Regions fm ! a) \<in> FM_Foot fm"
    using fr_foot[OF assms(1)] assms(2,3) unfolding foot_ok_def by blast
  show "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm"
    using fr_foot[OF assms(1)] assms(2,3) unfolding foot_ok_def by blast
qed

(* A global, as a value at its region. *)
lemma frame_rel_global:
  assumes "frame_rel cg fm st ms" and "fmlookup (IS_Globals st) g = Some v"
    and "fmlookup (TE_GlobalVars genv) g = Some ty"
  shows "val_at (FM_Foot fm) ms (region_ptr (FM_GRegion fm g)) ty v"
proof (rule cell_val_at)
  show "cell_rep genv enc hmap (MS_Mem ms) ty v (FM_GRegion fm g)"
    using fr_globals[OF assms(1)] assms(2,3) unfolding globals_rep_def by fastforce
  show "fst (FM_GRegion fm g) \<in> FM_Foot fm"
    using fr_foot[OF assms(1)] assms(2,3) unfolding foot_ok_def by blast
  show "cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
    using fr_foot[OF assms(1)] assms(2,3) unfolding foot_ok_def by blast
qed

(* The value of a cell has the cell's type, and the value of a global the
   global's. *)
lemma cell_typed:
  assumes fr: "frame_rel cg fm st ms" and a: "a < length (IS_Store st)"
  shows "value_has_type genv (IS_Store st ! a) (FM_Typing fm ! a)"
proof -
  have "value_has_type (CG_TyEnv cg) (IS_Store st ! a) (FM_Typing fm ! a)"
    using fr_matches[OF fr] a unfolding state_matches_env_def store_well_typed_def by blast
  then show ?thesis unfolding fr_value_has_type_genv[OF fr] .
qed

lemma global_typed:
  assumes fr: "frame_rel cg fm st ms" and gv: "fmlookup (IS_Globals st) g = Some v"
    and gty: "fmlookup (TE_GlobalVars genv) g = Some gty"
  shows "value_has_type genv v gty"
proof -
  have gty': "fmlookup (TE_GlobalVars (CG_TyEnv cg)) g = Some gty"
    unfolding same_tablesD(5)[OF fr_tables[OF fr]] by (rule gty)
  have "global_var_in_state_with_type st (CG_TyEnv cg) g gty"
    using fr_matches[OF fr] gty' unfolding state_matches_env_def global_vars_exist_in_state_def by blast
  then have "value_has_type (CG_TyEnv cg) v gty"
    unfolding global_var_in_state_with_type_def gv by simp
  then show ?thesis unfolding fr_value_has_type_genv[OF fr] .
qed

(* Any cell, through its location (cell_loc): the base of the location is a
   region that holds a value v0 of type ty0, the location of the cell with a
   path is the path pfx @ path in it, and the cell's value and type are
   those at pfx. For a cell with bytes of its own pfx is empty and the base
   is the cell; for an alias cell the base is the const cell or the global
   that it is a name for. *)
lemma frame_rel_cell_loc:
  assumes fr: "frame_rel cg fm st ms" and a: "a < length (IS_Store st)"
  obtains r ty0 pfx v0 where "\<And>path. cell_loc fm a path = (r, ty0, pfx @ path)"
    and "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and "get_value_at_path v0 pfx = Inr (IS_Store st ! a)"
    and "type_at_path genv ty0 pfx = Some (FM_Typing fm ! a)"
    and "value_has_type genv v0 ty0"
proof (cases "FM_Alias fm a")
  case None
  show thesis
  proof (rule that[of "FM_Regions fm ! a" "FM_Typing fm ! a" "[]" "IS_Store st ! a"])
    show "cell_loc fm a path = (FM_Regions fm ! a, FM_Typing fm ! a, [] @ path)" for path
      by (simp add: cell_loc_plain[OF None])
    show "val_at (FM_Foot fm) ms (region_ptr (FM_Regions fm ! a)) (FM_Typing fm ! a) (IS_Store st ! a)"
      by (rule frame_rel_cell[OF fr a None])
    show "value_has_type genv (IS_Store st ! a) (FM_Typing fm ! a)" by (rule cell_typed[OF fr a])
  qed simp_all
next
  case (Some x)
  obtain r ty p where x: "x = (r, ty, p)" by (rule prod_cases3)
  note al = Some[unfolded x]
  from fr_alias[OF fr] a al have tp: "type_at_path genv ty p = Some (FM_Typing fm ! a)"
    and ex: "\<exists>v0. get_value_at_path v0 p = Inr (IS_Store st ! a)
             \<and> ((\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> r = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fm g))"
    unfolding alias_ok_def by blast+
  from ex obtain v0 where gv: "get_value_at_path v0 p = Inr (IS_Store st ! a)"
    and base: "(\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> r = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fm g)"
    by blast
  have va: "val_at (FM_Foot fm) ms (region_ptr r) ty v0 \<and> value_has_type genv v0 ty"
    using base
  proof
    assume "\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> r = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st ! c"
    then obtain c where c: "c < a" and cn: "FM_Alias fm c = None" and r: "r = FM_Regions fm ! c"
      and ty: "ty = FM_Typing fm ! c" and v0: "v0 = IS_Store st ! c" by blast
    have c': "c < length (IS_Store st)" using c a by simp
    show ?thesis unfolding r ty v0 by (rule conjI[OF frame_rel_cell[OF fr c' cn] cell_typed[OF fr c']])
  next
    assume "\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fm g"
    then obtain g where g: "fmlookup (IS_Globals st) g = Some v0" and gt: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and r: "r = FM_GRegion fm g" by blast
    show ?thesis unfolding r by (rule conjI[OF frame_rel_global[OF fr g gt] global_typed[OF fr g gt]])
  qed
  show thesis
  proof (rule that[of r ty p v0])
    show "cell_loc fm a path = (r, ty, p @ path)" for path by (rule cell_loc_alias[OF al])
    show "val_at (FM_Foot fm) ms (region_ptr r) ty v0" by (rule conjunct1[OF va])
    show "get_value_at_path v0 p = Inr (IS_Store st ! a)" by (rule gv)
    show "type_at_path genv ty p = Some (FM_Typing fm ! a)" by (rule tp)
    show "value_has_type genv v0 ty" by (rule conjunct2[OF va])
  qed
qed

(* The value and the type at a path of a cell, in the base of its location. *)
lemma cell_loc_path:
  assumes "get_value_at_path v0 pfx = Inr va" and "type_at_path genv ty0 pfx = Some tya"
  shows "get_value_at_path v0 (pfx @ path) = get_value_at_path va path"
    and "type_at_path genv ty0 (pfx @ path) = type_at_path genv tya path"
  using assms by (simp_all add: get_value_at_path_append type_at_path_append)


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
proof -
  let ?env = "CG_TyEnv cg"
  from fr_vars[OF assms(1)] assms(2) obtain loc where vl: "var_loc st x = Some loc"
    and ra: "rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)"
    unfolding vars_rel_def by blast
  have rk: "rep_kind_ok sty rep"
    using fr_vars[OF assms(1)] assms(2,3) unfolding vars_rel_def by blast
  show thesis
  proof (cases "fmlookup (TE_LocalVars ?env) x")
    case (Some ty)
    then have lty: "fmlookup (TE_LocalVars ?env) x = Some sty"
      using assms(3) unfolding tyenv_lookup_var_def by simp
    note lv = fr_local_var[OF assms(1) lty]
    (* a local or a reference: a cell a and a path, with the type at the path *)
    have "\<exists>a path. loc = CL_Cell a path \<and> a < length (IS_Store st)
            \<and> type_at_path ?env (FM_Typing fm ! a) path = Some (ity st sty)"
    proof (cases "fmlookup (IS_Locals st) x")
      case (Some a)
      have loc: "loc = CL_Cell a []" using vl unfolding var_loc_def Some by simp
      from lv have "a < length (IS_Store st)" and "FM_Typing fm ! a = ity st sty"
        unfolding local_var_in_state_with_type_def Let_def Some by simp_all
      then show ?thesis using loc by simp
    next
      case None
      from lv obtain a path where rf: "fmlookup (IS_Refs st) x = Some (a, path)"
        unfolding local_var_in_state_with_type_def Let_def None
        by (auto split: option.splits)
      have loc: "loc = CL_Cell a path" using vl unfolding var_loc_def None rf by simp
      from lv have "a < length (IS_Store st)"
        and "type_at_path ?env (FM_Typing fm ! a) path = Some (ity st sty)"
        unfolding local_var_in_state_with_type_def Let_def None rf by simp_all
      then show ?thesis using loc by blast
    qed
    then obtain a path where loc: "loc = CL_Cell a path" and a: "a < length (IS_Store st)"
      and tp: "type_at_path ?env (FM_Typing fm ! a) path = Some (ity st sty)" by blast
    from frame_rel_cell_loc[OF assms(1) a] obtain r ty0 pfx v0 where
      cl: "\<And>path. cell_loc fm a path = (r, ty0, pfx @ path)"
      and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
      and gv: "get_value_at_path v0 pfx = Inr (IS_Store st ! a)"
      and tb: "type_at_path genv ty0 pfx = Some (FM_Typing fm ! a)"
      and vt0: "value_has_type genv v0 ty0" by blast
    have root: "loc_root fm loc = (r, ty0, pfx @ path)" unfolding loc by (simp add: cl)
    have lval: "loc_value st loc = get_value_at_path v0 (pfx @ path)"
      unfolding loc cell_loc_path(1)[OF gv tb] by simp
    have tp': "type_at_path genv ty0 (pfx @ path) = Some (ity st sty)"
    proof -
      have "type_at_path genv ty0 (pfx @ path) = type_at_path genv (FM_Typing fm ! a) path"
        by (rule cell_loc_path(2)[OF gv tb])
      also have "\<dots> = Some (ity st sty)" unfolding fr_type_at_path_genv[OF assms(1)] by (rule tp)
      finally show ?thesis .
    qed
    show thesis by (rule that[OF vl root ra[unfolded root] va lval tp' rk])
  next
    case None
    (* a global: the root is the global itself, and its type is closed *)
    have gty: "fmlookup (TE_GlobalVars genv) x = Some sty"
      using assms(3) unfolding tyenv_lookup_var_def None same_tablesD(5)[OF fr_tables[OF assms(1)]] by simp
    have gty': "fmlookup (TE_GlobalVars ?env) x = Some sty"
      unfolding same_tablesD(5)[OF fr_tables[OF assms(1)]] by (rule gty)
    note nl = fr_no_extra_local[OF assms(1) None]
    have "global_var_in_state_with_type st ?env x sty"
      using fr_matches[OF assms(1)] gty'
      unfolding state_matches_env_def global_vars_exist_in_state_def by blast
    then obtain v where gv: "fmlookup (IS_Globals st) x = Some v"
      unfolding global_var_in_state_with_type_def by (auto split: option.splits)
    have loc: "loc = CL_Global x" using vl unfolding var_loc_def nl gv by simp
    have root: "loc_root fm loc = (FM_GRegion fm x, sty, [])" unfolding loc by (simp add: gty)
    have lval: "loc_value st loc = get_value_at_path v []" unfolding loc by (simp add: gv)
    have tp: "type_at_path genv sty [] = Some (ity st sty)"
      unfolding genv_global_closed[OF gty] by simp
    have va: "val_at (FM_Foot fm) ms (region_ptr (FM_GRegion fm x)) sty v"
      by (rule frame_rel_global[OF assms(1) gv gty])
    show thesis by (rule that[OF vl root ra[unfolded root] va lval tp rk])
  qed
qed

(* interp_lvalue on a variable gives the cell and the path of its location
   (never a global), and a valid cell. *)
lemma frame_rel_lvalue_Var:
  assumes "frame_rel cg fm st ms" and "interp_lvalue d fuel w st (CoreTm_Var x) = Inr (a, path)"
  shows "var_loc st x = Some (CL_Cell a path)" and "a < length (IS_Store st)"
proof -
  let ?env = "CG_TyEnv cg"
  obtain k where fuel: "fuel = Suc k" using assms(2) by (cases fuel) simp_all
  (* the variable is a local or a reference of the state *)
  have lk: "(fmlookup (IS_Locals st) x = Some a \<and> path = [])
            \<or> (fmlookup (IS_Locals st) x = None \<and> fmlookup (IS_Refs st) x = Some (a, path))"
    using assms(2) unfolding fuel by (auto split: if_splits option.splits)
  from lk show loc: "var_loc st x = Some (CL_Cell a path)" unfolding var_loc_def by auto
  (* so it is a local of the environment, whose cell is in the store *)
  have "fmlookup (TE_LocalVars ?env) x \<noteq> None"
  proof
    assume none: "fmlookup (TE_LocalVars ?env) x = None"
    show False using fr_no_extra_local[OF assms(1) none] lk by auto
  qed
  then obtain sty where lty: "fmlookup (TE_LocalVars ?env) x = Some sty" by blast
  note lv = fr_local_var[OF assms(1) lty]
  from lk show "a < length (IS_Store st)"
  proof
    assume "fmlookup (IS_Locals st) x = Some a \<and> path = []"
    then show ?thesis using lv unfolding local_var_in_state_with_type_def Let_def by simp
  next
    assume "fmlookup (IS_Locals st) x = None \<and> fmlookup (IS_Refs st) x = Some (a, path)"
    then show ?thesis using lv unfolding local_var_in_state_with_type_def Let_def by simp
  qed
qed

(* The address of a variable that is not lazy (rep_addr): it evaluates to a
   place of the path, and depends only on the footprint. *)
lemma rep_at_addr:
  assumes "rep_at fm tyargs ms rep (r, ty0, path)" and "rep_addr rep = Some a" and "fst r \<in> FM_Foot fm"
  obtains q where "eval_expr enc ms a = Some (MV_Ptr q)" and "stable (FM_Foot fm) ms a"
    and "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
proof (cases rep)
  case (VR_Scalar n cty)
  from assms(1) obtain b where path: "path = []"
    and lk: "MiniCSemantics.lookup_var ms n = Some (MVar_Scalar cty b)" and r: "r = (b, 0)"
    unfolding VR_Scalar by auto
  have a: "a = ME_AddrOf n" using assms(2) unfolding VR_Scalar by simp
  have ev: "eval_expr enc ms a = Some (MV_Ptr (region_ptr r))"
    unfolding a r region_ptr_def using lk by simp
  have s: "stable (FM_Foot fm) ms a" unfolding a by (rule stable_AddrOf[OF lk])
  have pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path (region_ptr r)"
    unfolding path by simp
  show thesis by (rule that[OF ev s pl])
next
  case (VR_Buf n)
  from assms(1) obtain b where path: "path = []"
    and lk: "MiniCSemantics.lookup_var ms n = Some (MVar_Buf b)" and r: "r = (b, 0)"
    unfolding VR_Buf by auto
  have a: "a = ME_AddrOf n" using assms(2) unfolding VR_Buf by simp
  have ev: "eval_expr enc ms a = Some (MV_Ptr (region_ptr r))"
    unfolding a r region_ptr_def using lk by simp
  have s: "stable (FM_Foot fm) ms a" unfolding a by (rule stable_AddrOf[OF lk])
  have pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path (region_ptr r)"
    unfolding path by simp
  show thesis by (rule that[OF ev s pl])
next
  case (VR_Ptr n)
  from assms(1) obtain q where vh: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)"
    and pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
    unfolding VR_Ptr by auto
  have a: "a = ME_Var n" using assms(2) unfolding VR_Ptr by simp
  show thesis by (rule that[OF var_holds_eval[OF vh, folded a] pl])
next
  case (VR_Lazy ll)
  then show thesis using assms(2) by simp
qed

(* A scalar variable (VR_Scalar) is read directly. *)
lemma rep_at_scalar_read:
  assumes "rep_at fm tyargs ms (VR_Scalar n cty) (r, ty0, path)"
    and "val_at (FM_Foot fm) ms (region_ptr r) ty0 v"
  obtains mv where "scalar_val hmap v = Some mv" and "val_has_ty mv cty"
    and "eval_expr enc ms (ME_Var n) = Some mv" and "stable (FM_Foot fm) ms (ME_Var n)"
    and "path = []" and "scalar_ty ty0 = Some cty"
proof -
  from assms(1) obtain b where path: "path = []" and sc: "scalar_ty ty0 = Some cty"
    and lk: "MiniCSemantics.lookup_var ms n = Some (MVar_Scalar cty b)" and r: "r = (b, 0)"
    by auto
  have q: "region_ptr r = MP_Addr b 0" unfolding r region_ptr_def by simp
  have b: "b \<in> FM_Foot fm" using assms(2) unfolding val_at_def q by simp
  from val_at_scalar_load[OF assms(2) sc] obtain mv where sv: "scalar_val hmap v = Some mv"
    and ht: "val_has_ty mv cty" and ld: "mem_load enc (MS_Mem ms) cty (region_ptr r) = Some mv"
    by blast
  have vh: "var_holds (FM_Foot fm) ms n cty mv"
    unfolding var_holds_def using lk b ld[unfolded q] by blast
  show thesis by (rule that[OF sv ht var_holds_eval[OF vh] path sc])
qed

(* A place of a path holds the value at the path (place_of_sound, in the
   vocabulary of this theory). *)
lemma place_of_val_at:
  assumes "val_at F ms q0 ty0 v0" and "place_of F genv enc (MS_Mem ms) ty0 q0 path q"
    and "get_value_at_path v0 path = Inr v"
  obtains ty' where "type_at_path genv ty0 path = Some ty'" and "val_at F ms q ty' v"
proof -
  from assms(1) obtain b off bs where q0: "q0 = MP_Addr b off" and b: "b \<in> F"
    and rd: "mem_read (MS_Mem ms) q0 (gsz genv enc ty0) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ty0 v0 bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) ty0 v0 bs \<subseteq> F"
    by (rule val_atE)
  from place_of_sound[OF venc rep rd assms(2,3)] obtain ty' bs' where
    ty': "type_at_path genv ty0 path = Some ty'"
    and rd': "mem_read (MS_Mem ms) q (gsz genv enc ty') = Some bs'"
    and rep': "rep_val genv enc hmap (MS_Mem ms) ty' v bs'"
    and reach': "reach_blocks genv enc (MS_Mem ms) ty' v bs'
                 \<subseteq> reach_blocks genv enc (MS_Mem ms) ty0 v0 bs \<union> F"
    by blast
  have pin: "ptr_in F q"
  proof (cases "path = []")
    case True
    then have "q = q0" using assms(2) by simp
    then show ?thesis unfolding q0 using b by simp
  next
    case False
    from place_of_ptr_in[OF assms(2) False] show ?thesis by blast
  qed
  have reach'': "reach_blocks genv enc (MS_Mem ms) ty' v bs' \<subseteq> F" using reach' reach by blast
  show thesis by (rule that[OF ty' val_atI[OF pin rd' rep' reach'']])
qed


section \<open>Interface: typing\<close>

(* The value of a well-typed term has its type, at the instantiation
   (type_soundness, in the vocabulary of this theory). *)
lemma fr_term_typed:
  assumes "frame_rel cg fm st ms" and "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty"
    and "interp_term d fuel st tm = Inr v"
  shows "value_has_type genv v (ity st ty)" and "value_has_type (CG_TyEnv cg) v (ity st ty)"
proof -
  have "sound_term_result st (CG_TyEnv cg) ty (interp_term d fuel st tm)"
    by (rule interp_term_sound[OF fr_matches[OF assms(1)] fr_wf[OF assms(1)], rule_format,
              OF conjI[OF assms(2) fr_mode[OF assms(1)]]])
  then show env: "value_has_type (CG_TyEnv cg) v (ity st ty)" unfolding assms(3) by simp
  show "value_has_type genv v (ity st ty)"
    using env unfolding fr_value_has_type_genv[OF assms(1)] .
qed

lemma fr_terms_typed:
  assumes "frame_rel cg fm st ms"
    and "list_all2 (\<lambda>tm ty. core_term_type (CG_TyEnv cg) NotGhost tm = Some ty) tms tys"
    and "interp_term_list d fuel st tms = Inr vs"
  shows "list_all2 (\<lambda>v ty. value_has_type genv v (ity st ty)) vs tys"
proof -
  let ?env = "CG_TyEnv cg"
  let ?types = "map (core_term_type ?env NotGhost) tms"
  have types: "?types = map Some tys"
    using assms(2) by (induction rule: list_all2_induct) simp_all
  have la: "list_all (\<lambda>ty. ty \<noteq> None) ?types" unfolding types by (simp add: list_all_iff)
  have the: "map the ?types = tys" unfolding types by (simp add: comp_def)
  have "sound_term_results st ?env (map the ?types) (interp_term_list d fuel st tms)"
    by (rule interp_term_list_sound[OF fr_matches[OF assms(1)] fr_wf[OF assms(1)], rule_format,
              OF conjI[OF refl conjI[OF la fr_mode[OF assms(1)]]]])
  then have "list_all2 (value_has_type ?env) vs (map (ity st) tys)"
    unfolding the assms(3) by simp
  then show ?thesis
    unfolding list_all2_map2 fr_value_has_type_genv[OF assms(1)] .
qed

(* The type of a well-typed term is well kinded, and so are its parts. *)
lemma fr_type_wk:
  assumes "frame_rel cg fm st ms" and "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty"
  shows "is_well_kinded (CG_TyEnv cg) ty"
  using core_term_type_well_kinded[OF assms(2) fr_wf[OF assms(1)]] .

(* A complete static type has a complete instance. *)
lemma fr_ity_complete:
  assumes "frame_rel cg fm st ms" and "is_complete_type ty"
  shows "is_complete_type (ity st ty)"
proof (rule is_complete_type_subst[OF assms(2)])
  fix v t assume "fmlookup (IS_TyArgs st) v = Some t"
  then have "t \<in> fmran' (IS_TyArgs st)" by (rule fmran'I)
  then show "is_complete_type t"
    using fr_tyargs_complete[OF assms(1)] unfolding typesubst_complete_def by blast
qed

(* A value position (DESIGN.md section 10): a value that passed the check
   of value_position, at a complete type, reaches no block. This is the
   step from "not allocated" to the bytes. *)
lemma value_position_reach:
  assumes "frame_rel cg fm st ms" and "value_position st (Inr v) = Inr v'"
    and "value_has_type genv v (ity st ty)" and "is_complete_type ty"
    and "rep_val genv enc hmap mem (ity st ty) v bs"
  shows "v' = v" and "reach_blocks genv enc mem (ity st ty) v bs = {}"
proof -
  from assms(2) show eq: "v' = v" by (simp add: value_position_Inr_iff)
  have na: "\<not> is_allocated (IS_ExternAlloc st) v"
    using assms(2) fr_mode[OF assms(1)] by (simp add: value_position_Inr_iff)
  show "reach_blocks genv enc mem (ity st ty) v bs = {}"
    by (rule unallocated_reach_empty[OF venc genv_wf assms(5,3) fr_ity_complete[OF assms(1,4)] na])
qed

end

end
