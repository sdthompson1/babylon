theory SimTermVar
  imports SimPlaceCast
begin

(* ========================================================================== *)
(* The simulation of terms: variables *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

(* A variable is read through its representation (read_rep) and its address
   is taken through it (addr_rep). Both come down to one fact: the address
   of the representation is a place of the variable's path in the region of
   the root of its location (a cell, or the global itself). For the three
   representations that are not lazy the address is an expression with no
   statements (rep_at_addr, SimRelVars.thy); for a lazy reference the tree
   is followed node by node, each node being one address step of
   SimPlace.thy or SimPlaceCast.thy (lazy_addr_sim below). *)


section \<open>Helpers: types\<close>

(* A type whose instance is well kinded and has no type variable is well
   kinded where the instantiated variables are in scope. *)
lemma wk_of_instance:
  assumes dt: "TE_Datatypes env = TE_Datatypes env0" and dom: "fmdom \<sigma> = TE_TypeVars env"
  shows "is_well_kinded env0 (apply_subst \<sigma> ty) \<Longrightarrow> type_tyvars (apply_subst \<sigma> ty) = {}
         \<Longrightarrow> is_well_kinded env ty"
proof (induction ty)
  case (CoreTy_Datatype name args)
  from CoreTy_Datatype.prems(1) obtain n where lk: "fmlookup (TE_Datatypes env0) name = Some n"
    and len: "length args = n" and wk: "\<forall>x \<in> set args. is_well_kinded env0 (apply_subst \<sigma> x)"
    by (auto simp: list_all_iff split: option.splits)
  from CoreTy_Datatype.prems(2) have tv: "\<forall>x \<in> set args. type_tyvars (apply_subst \<sigma> x) = {}" by simp
  have "\<forall>x \<in> set args. is_well_kinded env x" using CoreTy_Datatype.IH wk tv by blast
  then show ?case using lk len by (simp add: dt list_all_iff)
next
  case (CoreTy_Record flds)
  have fst_eq: "fst \<circ> (\<lambda>(name, ty). (name, apply_subst \<sigma> ty)) = fst" by auto
  from CoreTy_Record.prems(1) have dist: "distinct (map fst flds)"
    and wk: "\<forall>x \<in> set flds. is_well_kinded env0 (apply_subst \<sigma> (snd x))"
    by (auto simp: fst_eq list_all_iff case_prod_beta)
  from CoreTy_Record.prems(2) have tv: "\<forall>x \<in> set flds. type_tyvars (apply_subst \<sigma> (snd x)) = {}"
    by (auto simp: case_prod_beta)
  have "\<forall>x \<in> set flds. is_well_kinded env (snd x)"
  proof
    fix x assume x: "x \<in> set flds"
    obtain a b where xe: "x = (a, b)" by (cases x)
    have "b \<in> Basic_BNFs.snds x" unfolding xe by simp
    from wk tv x have "is_well_kinded env0 (apply_subst \<sigma> b)" and "type_tyvars (apply_subst \<sigma> b) = {}"
      unfolding xe by force+
    from CoreTy_Record.IH[OF x \<open>b \<in> Basic_BNFs.snds x\<close> this] show "is_well_kinded env (snd x)"
      unfolding xe by simp
  qed
  then show ?case using dist by (simp add: list_all_iff)
next
  case (CoreTy_Var n)
  show ?case
  proof (cases "fmlookup \<sigma> n")
    case None
    with CoreTy_Var.prems(2) show ?thesis by simp
  next
    case (Some t)
    then have "n |\<in>| fmdom \<sigma>" by (rule fmdomI)
    then show ?thesis unfolding dom by simp
  qed
qed simp_all

(* The static type of every node of a lazy reference is the type of the
   path that the node denotes. *)
context codegen_sim
begin

lemma ll_at_node:
  "ll_at fm tyargs ms ll (r, ty, path) \<Longrightarrow> node_ok tyargs (ll_type ll) ty path"
  by (cases ll) auto

end


section \<open>The shape of a lazy reference\<close>

(* What lazy_addr needs of the static types of the nodes, beyond what
   node_ok says of each node by itself: the type of an index node is the
   element type of its base as the generator sees it (the element size is
   computed from the base's type, and that it fits is known of the node's
   type), and a cast node and its base have the same element type (the two
   types are the arguments of cast_place). freeze_lvalue builds only such
   trees (ll_ok, CodeGenTypingInv.thy, has both facts). *)
fun ll_wf :: "LazyLv \<Rightarrow> bool" where
  "ll_wf (LL_Base rep sty) = True"
| "ll_wf (LL_Field ll f sty) = ll_wf ll"
| "ll_wf (LL_Payload ll c sty) = ll_wf ll"
| "ll_wf (LL_Index ll vs sty) = (ll_wf ll \<and> (\<exists>dims. ll_type ll = CoreTy_Array sty dims))"
| "ll_wf (LL_Cast ll sty) =
     (ll_wf ll \<and> (\<exists>ety dimsF dims. ll_type ll = CoreTy_Array ety dimsF \<and> sty = CoreTy_Array ety dims))"


context codegen_sim
begin

section \<open>The shape of a lazy reference, from the relation\<close>

lemma ll_at_wf_aux:
  shows "(rep :: VarRep) = rep" and "ll_at fm tyargs ms ll loc \<Longrightarrow> ll_wf ll"
proof (induction rep and ll arbitrary: and loc)
  case (LL_Base rep sty)
  show ?case by simp
next
  case (LL_Field ll f sty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from LL_Field.prems obtain path1 where "ll_at fm tyargs ms ll (r, ty, path1)" unfolding loc by auto
  from LL_Field.IH[OF this] show ?case by simp
next
  case (LL_Payload ll c sty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from LL_Payload.prems obtain path1 where "ll_at fm tyargs ms ll (r, ty, path1)" unfolding loc by auto
  from LL_Payload.IH[OF this] show ?case by simp
next
  case (LL_Index ll vs sty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from LL_Index.prems obtain path1 where la: "ll_at fm tyargs ms ll (r, ty, path1)"
    and bt: "\<exists>dims. ll_type ll = CoreTy_Array sty dims" unfolding loc by auto
  from LL_Index.IH[OF la] bt show ?case by simp
next
  case (LL_Cast ll sty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from LL_Cast.prems obtain path1 ety dims where la: "ll_at fm tyargs ms ll (r, ty, path1)"
    and sty: "sty = CoreTy_Array ety dims" and bt: "\<exists>dimsF. ll_type ll = CoreTy_Array ety dimsF"
    unfolding loc by auto
  from LL_Cast.IH[OF la] sty bt show ?case by simp
qed simp_all

lemmas ll_at_wf = ll_at_wf_aux(2)


section \<open>Helpers: the relation\<close>

(* A type at which a value is typed, as an instance of a static type: the
   static type is well kinded in the generator's environment. *)
lemma fr_wk_inst:
  assumes fr: "frame_rel cg fm st ms" and vt: "value_has_type genv v (ity st ty)"
  shows "is_well_kinded (CG_TyEnv cg) ty"
proof -
  have dom: "fmdom (IS_TyArgs st) = TE_TypeVars (CG_TyEnv cg)"
    using fr_matches[OF fr] unfolding state_matches_env_def ty_args_well_formed_def by blast
  show ?thesis
    by (rule wk_of_instance[OF same_tablesD(1)[OF fr_tables[OF fr]] dom
               value_has_type_well_kinded[OF vt genv_wf] value_has_type_ground[OF vt]])
qed

(* The root of a variable's location: the value there is represented in the
   root's region and typed, and the value of the location is the value at
   its path. (frame_rel_var without the representation, with the type.) *)
lemma var_root_typed:
  assumes fr: "frame_rel cg fm st ms" and vl: "var_loc st x = Some loc"
    and root: "loc_root fm loc = (r, ty0, path)"
  obtains v0 where "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and "loc_value st loc = get_value_at_path v0 path"
    and "value_has_type genv v0 ty0"
proof (cases loc)
  case (CL_Cell a p)
  have a: "a < length (IS_Store st)"
    by (rule var_loc_cell_bound[OF fr_matches[OF fr] vl[unfolded CL_Cell]])
  from frame_rel_cell_loc[OF fr a] obtain r' ty0' pfx v0 where
    cl: "\<And>path. cell_loc fm a path = (r', ty0', pfx @ path)"
    and va0: "val_at (FM_Foot fm) ms (region_ptr r') ty0' v0"
    and gv0: "get_value_at_path v0 pfx = Inr (IS_Store st ! a)"
    and tb: "type_at_path genv ty0' pfx = Some (FM_Typing fm ! a)"
    and vt0: "value_has_type genv v0 ty0'" by blast
  from root have r: "r = r'" and ty0: "ty0 = ty0'" and p: "path = pfx @ p"
    unfolding CL_Cell by (simp_all add: cl)
  have va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" unfolding r ty0 by (rule va0)
  have vt: "value_has_type genv v0 ty0" unfolding ty0 by (rule vt0)
  have lv: "loc_value st loc = get_value_at_path v0 path"
    unfolding CL_Cell p cell_loc_path(1)[OF gv0 tb] by simp
  show thesis by (rule that[OF va lv vt])
next
  case (CL_Global g)
  from vl obtain v where gv: "fmlookup (IS_Globals st) g = Some v"
    unfolding CL_Global var_loc_def by (auto split: option.splits)
  have "fmlookup (TE_GlobalVars (CG_TyEnv cg)) g \<noteq> None"
    using fr_matches[OF fr] gv unfolding state_matches_env_def no_extra_global_vars_def by auto
  then obtain gty where gty': "fmlookup (TE_GlobalVars (CG_TyEnv cg)) g = Some gty" by blast
  have gty: "fmlookup (TE_GlobalVars genv) g = Some gty"
    using gty' unfolding same_tablesD(5)[OF fr_tables[OF fr]] .
  from root have r: "r = FM_GRegion fm g" and ty0: "ty0 = gty" and p: "path = []"
    unfolding CL_Global by (simp_all add: gty)
  have "global_var_in_state_with_type st (CG_TyEnv cg) g gty"
    using fr_matches[OF fr] gty' unfolding state_matches_env_def global_vars_exist_in_state_def by blast
  then have "value_has_type (CG_TyEnv cg) v gty"
    unfolding global_var_in_state_with_type_def gv by simp
  then have vt: "value_has_type genv v ty0" unfolding ty0 fr_value_has_type_genv[OF fr] .
  have va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v"
    unfolding r ty0
  proof (rule cell_val_at)
    show "cell_rep genv enc hmap (MS_Mem ms) gty v (FM_GRegion fm g)"
      using fr_globals[OF fr] gv gty unfolding globals_rep_def by fastforce
    show "fst (FM_GRegion fm g) \<in> FM_Foot fm"
      using fr_foot[OF fr] gv gty unfolding foot_ok_def by blast
    show "cell_reach genv enc (MS_Mem ms) gty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
      using fr_foot[OF fr] gv gty unfolding foot_ok_def by blast
  qed
  have lv: "loc_value st loc = get_value_at_path v path" unfolding CL_Global p by (simp add: gv)
  show thesis by (rule that[OF va lv vt])
qed


section \<open>Lazy references\<close>

(* The base of a node, after the statements of the base have run (from ms
   to ms1): the value at the base's path is at the base's place, at the
   instance of the base's static type, which is well kinded and fits. *)
lemma lazy_base:
  fixes st :: "'w InterpState" and ms ms1 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and ext: "mext ms ms1"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and la: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)"
    and gv: "get_value_at_path v0 path1 = Inr v1"
    and pl: "place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) ty0 (region_ptr r) path1 q1"
  shows "type_at_path genv ty0 path1 = Some (ity st (ll_type ll))"
    and "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st (ll_type ll)) v1"
    and "is_well_kinded (CG_TyEnv cg) (ll_type ll)" and "szok st (ll_type ll)"
proof -
  note nk = ll_at_node[OF la]
  show tp: "type_at_path genv ty0 path1 = Some (ity st (ll_type ll))"
    using nk unfolding node_ok_def by simp
  show "szok st (ll_type ll)" using nk unfolding node_ok_def szok_def asz_def by simp
  have va1: "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 (region_ptr r) ty0 v0"
    by (rule val_at_mono[OF val_at_keeps[OF va mext_keeps[OF ext fr_foot_below[OF fr]]]]) simp
  from place_of_val_at[OF va1 pl gv] obtain ty' where t': "type_at_path genv ty0 path1 = Some ty'"
    and v': "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 ty' v1" by blast
  from t' tp have "ty' = ity st (ll_type ll)" by simp
  with v' show "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st (ll_type ll)) v1" by simp
  have "value_has_type genv v1 (ity st (ll_type ll))" by (rule get_value_at_path_type[OF vt tp gv])
  then show "is_well_kinded (CG_TyEnv cg) (ll_type ll)" by (rule fr_wk_inst[OF fr])
qed

(* The index variables of a node hold the frozen indices, also after the
   statements of the base have run. *)
lemma lazy_index_vars:
  fixes st :: "'w InterpState" and ms ms1 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and ext: "mext ms ms1"
    and ix: "list_all2 (\<lambda>x i. var_holds (FM_Foot fm) ms x CTy_U64 (MV_U64 i)) vs idx"
  shows "list_all2 (\<lambda>e i. eval_expr enc ms1 e = Some (MV_U64 i)
                          \<and> stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 e) (map ME_Var vs) idx"
proof -
  have k: "keeps (FM_Foot fm) ms ms1" by (rule mext_keeps[OF ext fr_foot_below[OF fr]])
  have one: "eval_expr enc ms1 (ME_Var x) = Some (MV_U64 i)
             \<and> stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 (ME_Var x)"
    if h: "var_holds (FM_Foot fm) ms x CTy_U64 (MV_U64 i)" for x i
  proof -
    have h1: "var_holds (FM_Foot fm \<union> new_blocks ms ms1) ms1 x CTy_U64 (MV_U64 i)"
      by (rule var_holds_mono[OF var_holds_keeps[OF h k]]) simp
    show ?thesis using var_holds_eval[OF h1] by simp
  qed
  show ?thesis unfolding list_all2_map1 by (rule list_all2_mono[OF ix]) (rule one)
qed

(* The address of a lazy reference (lazy_addr), by induction on the tree.
   The statements (those of the casts to a descriptor type, if any) run;
   afterwards the address is a place of the reference's path, and depends
   only on the footprint and on the blocks the statements allocated. The
   path is valid: the value v at it exists. *)
lemma lazy_addr_sim:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
  shows "(rep :: VarRep) = rep"
    and "ll_wf ll \<Longrightarrow> lazy_addr cg ll s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
         \<Longrightarrow> ll_at fm (IS_TyArgs st) ms ll (r, ty0, path) \<Longrightarrow> get_value_at_path v0 path = Inr v
         \<Longrightarrow> \<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
               \<and> eval_expr enc ms' a = Some (MV_Ptr q)
               \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
               \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') ty0 (region_ptr r) path q"
proof (induction rep and ll arbitrary: and s S a s' path v)
  case (LL_Base rep sty)
  from LL_Base.prems(4) have ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)" by simp
  from LL_Base.prems(2) have ad: "rep_addr rep = Some a" and S: "S = []" and s': "s' = s"
    by (auto split: option.splits)
  from va have rF: "fst r \<in> FM_Foot fm" unfolding val_at_def region_ptr_def by simp
  from rep_at_addr[OF ra ad rF] obtain q where ev: "eval_expr enc ms a = Some (MV_Ptr q)"
    and stb: "stable (FM_Foot fm) ms a"
    and pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
    by blast
  show ?case
  proof (intro exI[of _ ms] exI[of _ q] conjI)
    show "runs ctx ms S ms MO_Normal" unfolding S by simp
    show "mext ms ms" by simp
    show "names_ok ms s'" unfolding s' by (rule LL_Base.prems(3))
    show "eval_expr enc ms a = Some (MV_Ptr q)" by (rule ev)
    show "stable (FM_Foot fm \<union> new_blocks ms ms) ms a" by (rule stable_mono[OF stb]) simp
    show "place_of (FM_Foot fm \<union> new_blocks ms ms) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
      by (rule place_of_mono[OF pl]) simp
  qed
next
  case (LL_Field ll f sty)
  note wf = LL_Field.prems(1) and low = LL_Field.prems(2) and nm = LL_Field.prems(3)
    and la = LL_Field.prems(4) and gv = LL_Field.prems(5)
  from la obtain path1 where path: "path = path1 @ [LVPath_RecordProj f]"
    and la1: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)"
    and nk: "node_ok (IS_TyArgs st) sty ty0 path" by auto
  from wf have wf1: "ll_wf ll" by simp
  from low obtain p flds where low1: "lazy_addr cg ll s = Inr ((S, p), s')"
    and lt: "ll_type ll = CoreTy_Record flds"
    and a: "a = CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)"
    by (auto elim!: cg_bind_InrE split: prod.splits CoreType.splits)
  from gv[unfolded path get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path v0 path1 = Inr v1"
    and sg: "step_get v1 (LVPath_RecordProj f) = Some v" by blast
  from LL_Field.IH[OF wf1 low1 nm la1 gv1] obtain ms1 q1 where
    run: "runs ctx ms S ms1 MO_Normal" and ext: "mext ms ms1" and nm1: "names_ok ms1 s'"
    and ev1: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
    and stb1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
    and pl1: "place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) ty0 (region_ptr r) path1 q1"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
  note b = lazy_base[OF fr ext va vt la1 gv1 pl1, unfolded lt]
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext])
  have "type_at_path genv ty0 (path1 @ [LVPath_RecordProj f]) = Some (ity st sty)"
    using nk unfolding node_ok_def path by simp
  then have "type_at_path genv (ity st (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (ity st sty)"
    unfolding PlaceOf.type_at_path_append b(1) by simp
  then obtain fty where mo: "map_of flds f = Some fty"
    by (auto simp: map_of_map split: option.splits)
  from step_field[OF fr1 b(3) b(4) ev1 stb1 Un_upper1 subset_refl b(2) mo] obtain q where
    ev': "eval_expr enc ms1 a = Some (MV_Ptr q)" and stb': "stable ?F ms1 a"
    and stp: "step_place ?F genv enc (MS_Mem ms1) (ity st (CoreTy_Record flds)) q1 (LVPath_RecordProj f) q"
    and tp': "type_at_path genv (ity st (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (ity st fty)"
    unfolding a by blast
  have pl': "place_of ?F genv enc (MS_Mem ms1) ty0 (region_ptr r) path q"
    unfolding path by (rule place_of_step(1)[OF pl1 b(1) stp tp'])
  show ?case using run ext nm1 ev' stb' pl' by blast
next
  case (LL_Payload ll c sty)
  note wf = LL_Payload.prems(1) and low = LL_Payload.prems(2) and nm = LL_Payload.prems(3)
    and la = LL_Payload.prems(4) and gv = LL_Payload.prems(5)
  from la obtain path1 where path: "path = path1 @ [LVPath_VariantProj c]"
    and la1: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)" by auto
  from wf have wf1: "ll_wf ll" by simp
  from low obtain p dtName targs where low1: "lazy_addr cg ll s = Inr ((S, p), s')"
    and lt: "ll_type ll = CoreTy_Datatype dtName targs"
    and a: "a = CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)"
    by (auto elim!: cg_bind_InrE split: prod.splits CoreType.splits)
  from gv[unfolded path get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path v0 path1 = Inr v1"
    and sg: "step_get v1 (LVPath_VariantProj c) = Some v" by blast
  from LL_Payload.IH[OF wf1 low1 nm la1 gv1] obtain ms1 q1 where
    run: "runs ctx ms S ms1 MO_Normal" and ext: "mext ms ms1" and nm1: "names_ok ms1 s'"
    and ev1: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
    and stb1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
    and pl1: "place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) ty0 (region_ptr r) path1 q1"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
  note b = lazy_base[OF fr ext va vt la1 gv1 pl1, unfolded lt]
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext])
  from step_payload[OF fr1 ev1 stb1 Un_upper1 subset_refl b(2) sg] obtain q ty' where
    ev': "eval_expr enc ms1 a = Some (MV_Ptr q)" and stb': "stable ?F ms1 a"
    and stp: "step_place ?F genv enc (MS_Mem ms1) (ity st (CoreTy_Datatype dtName targs)) q1 (LVPath_VariantProj c) q"
    and tp': "type_at_path genv (ity st (CoreTy_Datatype dtName targs)) [LVPath_VariantProj c] = Some ty'"
    unfolding a by blast
  have pl': "place_of ?F genv enc (MS_Mem ms1) ty0 (region_ptr r) path q"
    unfolding path by (rule place_of_step(1)[OF pl1 b(1) stp tp'])
  show ?case using run ext nm1 ev' stb' pl' by blast
next
  case (LL_Index ll vs sty)
  note wf = LL_Index.prems(1) and low = LL_Index.prems(2) and nm = LL_Index.prems(3)
    and la = LL_Index.prems(4) and gv = LL_Index.prems(5)
  from la obtain path1 idx where path: "path = path1 @ [LVPath_ArrayProj idx]"
    and la1: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)"
    and ix: "list_all2 (\<lambda>x i. var_holds (FM_Foot fm) ms x CTy_U64 (MV_U64 i)) vs idx"
    and nk: "node_ok (IS_TyArgs st) sty ty0 path" by auto
  from wf obtain dims where wf1: "ll_wf ll" and lt: "ll_type ll = CoreTy_Array sty dims" by auto
  from low lt obtain p where low1: "lazy_addr cg ll s = Inr ((S, p), s')"
    and a: "a = elem_addr (CG_TyEnv cg) sty dims p (map ME_Var vs)"
    by (auto elim!: cg_bind_InrE split: prod.splits)
  from gv[unfolded path get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path v0 path1 = Inr v1"
    and sg: "step_get v1 (LVPath_ArrayProj idx) = Some v" by blast
  from LL_Index.IH[OF wf1 low1 nm la1 gv1] obtain ms1 q1 where
    run: "runs ctx ms S ms1 MO_Normal" and ext: "mext ms ms1" and nm1: "names_ok ms1 s'"
    and ev1: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
    and stb1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
    and pl1: "place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) ty0 (region_ptr r) path1 q1"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
  note b = lazy_base[OF fr ext va vt la1 gv1 pl1, unfolded lt]
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext])
  have sze: "szok st sty" using nk unfolding node_ok_def szok_def asz_def by simp
  note es = lazy_index_vars[OF fr ext ix]
  from step_index[OF fr1 b(3) b(4) ev1 stb1 Un_upper1 subset_refl b(2) es sg sze] obtain q where
    ev': "eval_expr enc ms1 a = Some (MV_Ptr q)" and stb': "stable ?F ms1 a"
    and stp: "step_place ?F genv enc (MS_Mem ms1) (ity st (CoreTy_Array sty dims)) q1 (LVPath_ArrayProj idx) q"
    and tp': "type_at_path genv (ity st (CoreTy_Array sty dims)) [LVPath_ArrayProj idx] = Some (ity st sty)"
    unfolding a by blast
  have pl': "place_of ?F genv enc (MS_Mem ms1) ty0 (region_ptr r) path q"
    unfolding path by (rule place_of_step(1)[OF pl1 b(1) stp tp'])
  show ?case using run ext nm1 ev' stb' pl' by blast
next
  case (LL_Cast ll sty)
  note wf = LL_Cast.prems(1) and low = LL_Cast.prems(2) and nm = LL_Cast.prems(3)
    and la = LL_Cast.prems(4) and gv = LL_Cast.prems(5)
  from la obtain path1 ety dims where path: "path = path1 @ [LVPath_ArrayCast dims]"
    and sty: "sty = CoreTy_Array ety dims"
    and la1: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)"
    and nk: "node_ok (IS_TyArgs st) sty ty0 path" by auto
  from wf sty obtain dimsF where wf1: "ll_wf ll" and lt: "ll_type ll = CoreTy_Array ety dimsF" by auto
  from low obtain S1 p s1 S2 where low1: "lazy_addr cg ll s = Inr ((S1, p), s1)"
    and cp: "cast_place cg (ll_type ll) sty p s1 = Inr ((S2, a), s')" and S: "S = S1 @ S2"
    by (auto elim!: cg_bind_InrE split: prod.splits)
  from gv[unfolded path get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path v0 path1 = Inr v1"
    and sg: "step_get v1 (LVPath_ArrayCast dims) = Some v" by blast
  from LL_Cast.IH[OF wf1 low1 nm la1 gv1] obtain ms1 q1 where
    run: "runs ctx ms S1 ms1 MO_Normal" and ext: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and ev1: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
    and stb1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
    and pl1: "place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) ty0 (region_ptr r) path1 q1"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
  note b = lazy_base[OF fr ext va vt la1 gv1 pl1, unfolded lt]
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext])
  have tpn: "type_at_path genv ty0 path = Some (ity st sty)" using nk unfolding node_ok_def by simp
  have vtv: "value_has_type genv v (ity st sty)" by (rule get_value_at_path_type[OF vt tpn gv])
  have wk': "is_well_kinded (CG_TyEnv cg) (CoreTy_Array ety dims)"
    using fr_wk_inst[OF fr vtv] unfolding sty .
  have sz': "szok st (CoreTy_Array ety dims)"
    using nk unfolding node_ok_def szok_def asz_def sty by simp
  \<comment> \<open>the cast does not make the array allocatable: the value at the base is typed\<close>
  have vt1: "value_has_type genv v1 (CoreTy_Array (ity st ety) dimsF)"
    using get_value_at_path_type[OF vt b(1) gv1] by simp
  have al: "allocatable_dims dims \<longrightarrow> allocatable_dims dimsF"
  proof (cases v1)
    case (CV_Array al sizes elems)
    from vt1[unfolded CV_Array] have "al = allocatable_dims dimsF" by (rule value_has_type_array_flag)
    with sg[unfolded CV_Array] show ?thesis by (auto split: if_splits)
  qed (use sg in simp_all)
  from step_cast[OF fr1 nm1 cp[unfolded lt sty] b(3) b(4) wk' sz' ev1 stb1 Un_upper1 subset_refl
                    foot_new_below[OF fr ext] b(2) sg al]
  obtain ms2 q where run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and ev2: "eval_expr enc ms2 a = Some (MV_Ptr q)"
    and stb2: "stable (?F \<union> new_blocks ms1 ms2) ms2 a"
    and stp: "step_place (?F \<union> new_blocks ms1 ms2) genv enc (MS_Mem ms2)
                (ity st (CoreTy_Array ety dimsF)) q1 (LVPath_ArrayCast dims) q"
    and tp': "type_at_path genv (ity st (CoreTy_Array ety dimsF)) [LVPath_ArrayCast dims]
              = Some (ity st (CoreTy_Array ety dims))"
    by blast
  have Feq: "?F \<union> new_blocks ms1 ms2 = FM_Foot fm \<union> new_blocks ms ms2"
    using new_blocks_Un[OF mext_next[OF ext] mext_next[OF ext2]] by auto
  have pl1': "place_of (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) ty0 (region_ptr r) path1 q1"
    by (rule place_of_mono[OF place_of_agree[OF keeps_agree[OF later_keeps[OF fr ext ext2]] pl1]
                              later_sub1[OF ext ext2]])
  have pl': "place_of (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) ty0 (region_ptr r) path q"
    unfolding path by (rule place_of_step(1)[OF pl1' b(1) stp[unfolded Feq] tp'])
  have run': "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run run2])
  have ext': "mext ms ms2" by (rule mext_trans[OF ext ext2])
  show ?case using run' ext' nm2 ev2 stb2[unfolded Feq] pl' by blast
qed simp_all


section \<open>The address of a variable\<close>

(* The address of a variable through its representation (addr_rep): the
   statements (none, unless the representation is a lazy reference with a
   cast to a descriptor type) run, and afterwards the address is a place
   of the variable's path in the region of its root. The path is valid:
   the value v at it exists. *)
lemma var_addr:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ad: "addr_rep cg rep s = Inr ((S, a), s')"
    and ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and gv: "get_value_at_path v0 path = Inr v"
  shows "\<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
           \<and> eval_expr enc ms' a = Some (MV_Ptr q)
           \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
           \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') ty0 (region_ptr r) path q"
proof (cases "\<exists>ll. rep = VR_Lazy ll")
  case True
  then obtain ll where rep: "rep = VR_Lazy ll" by blast
  from ad have la: "lazy_addr cg ll s = Inr ((S, a), s')" unfolding rep addr_rep_def by simp
  from ra have at: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path)" unfolding rep by simp
  show ?thesis by (rule lazy_addr_sim(2)[OF fr va vt ll_at_wf[OF at] la nm at gv])
next
  case False
  then obtain a0 where ra0: "rep_addr rep = Some a0" by (cases rep) auto
  from ad False ra0 have S: "S = []" and a: "a = a0" and s': "s' = s"
    unfolding addr_rep_def by (cases rep; simp add: cg_return_def)+
  from va have rF: "fst r \<in> FM_Foot fm" unfolding val_at_def region_ptr_def by simp
  from rep_at_addr[OF ra ra0 rF] obtain q where ev: "eval_expr enc ms a0 = Some (MV_Ptr q)"
    and stb: "stable (FM_Foot fm) ms a0"
    and pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
    by blast
  show ?thesis
  proof (intro exI[of _ ms] exI[of _ q] conjI)
    show "runs ctx ms S ms MO_Normal" unfolding S by simp
    show "mext ms ms" by simp
    show "names_ok ms s'" unfolding s' by (rule nm)
    show "eval_expr enc ms a = Some (MV_Ptr q)" unfolding a by (rule ev)
    show "stable (FM_Foot fm \<union> new_blocks ms ms) ms a" unfolding a by (rule stable_mono[OF stb]) simp
    show "place_of (FM_Foot fm \<union> new_blocks ms ms) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
      by (rule place_of_mono[OF pl]) simp
  qed
qed

(* The same, with the value at the place: the address is the place of the
   variable's value. *)
lemma var_place:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ad: "addr_rep cg rep s = Inr ((S, a), s')"
    and ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and gv: "get_value_at_path v0 path = Inr v"
    and tp: "type_at_path genv ty0 path = Some (ity st ty)"
  shows "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
           \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v"
proof -
  from var_addr[OF fr nm ad ra va vt gv] obtain ms' q where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and ev: "eval_expr enc ms' a = Some (MV_Ptr q)"
    and stb: "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and pl: "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') ty0 (region_ptr r) path q"
    by blast
  have va1: "val_at (FM_Foot fm \<union> new_blocks ms ms') ms' (region_ptr r) ty0 v0"
    by (rule val_at_mono[OF val_at_keeps[OF va mext_keeps[OF ext fr_foot_below[OF fr]]]]) simp
  from place_of_val_at[OF va1 pl gv] obtain ty' where t': "type_at_path genv ty0 path = Some ty'"
    and v': "val_at (FM_Foot fm \<union> new_blocks ms ms') ms' q ty' v" by blast
  from t' tp have "ty' = ity st ty" by simp
  with v' have v'': "val_at (FM_Foot fm \<union> new_blocks ms ms') ms' q (ity st ty) v" by simp
  have "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v" by (rule place_okI[OF ev v'' stb])
  with run ext nm' show ?thesis by blast
qed

(* A variable that evaluates: its representation denotes a location in the
   region of a root whose value is represented there and typed; the value
   of the variable is the value at the path, at the instance of the
   variable's static type. *)
lemma var_eval:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and lk: "fmlookup (CG_Vars cg) x = Some rep"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty"
    and ev: "interp_term d fuel st (CoreTm_Var x) = Inr v"
  shows "\<exists>r ty0 path v0. rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)
           \<and> val_at (FM_Foot fm) ms (region_ptr r) ty0 v0 \<and> value_has_type genv v0 ty0
           \<and> get_value_at_path v0 path = Inr v
           \<and> type_at_path genv ty0 path = Some (ity st ty) \<and> rep_kind_ok ty rep"
proof -
  note tv = var_typed[OF ty]
  from ev obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
  from ev[unfolded fuel interp_term_Var_loc] obtain loc where vl: "var_loc st x = Some loc"
    and lv: "loc_value st loc = Inr v" by (auto split: option.splits)
  from frame_rel_var[OF fr lk tv] obtain loc' r ty0 path v0' where vl': "var_loc st x = Some loc'"
    and root': "loc_root fm loc' = (r, ty0, path)"
    and ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and va': "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0'"
    and lval': "loc_value st loc' = get_value_at_path v0' path"
    and tp: "type_at_path genv ty0 path = Some (ity st ty)"
    and rk: "rep_kind_ok ty rep"
    by blast
  from vl vl' have loc: "loc' = loc" by simp
  note root = root'[unfolded loc]
  from var_root_typed[OF fr vl root] obtain v0 where va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and lval: "loc_value st loc = get_value_at_path v0 path" and vt: "value_has_type genv v0 ty0"
    by blast
  have gv: "get_value_at_path v0 path = Inr v" using lv lval by simp
  show ?thesis using ra va vt gv tp rk by blast
qed


section \<open>Variables\<close>

(* Reading a variable through its representation (read_rep, over the four
   kinds of VarRep, with lazy_addr for a lazy reference). A scalar variable
   is read directly; a buffer is its own place; a pointer or a lazy
   reference gives the place, which is loaded from when the type is
   scalar (load_at). *)
lemma term_sim_Var: "term_sim fuel (CoreTm_Var x)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_Var x) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty"
    and sz: "term_szok cg st (CoreTm_Var x)"
    and ev: "interp_term d fuel st (CoreTm_Var x) = Inr v"
  from low ty obtain rep where lk: "fmlookup (CG_Vars cg) x = Some rep"
    and rr: "read_rep cg rep ty s = Inr ((S, e), s')"
    by (auto simp: lower_term.simps ty_of_Inr lookup_var_Inr elim!: cg_bind_InrE)
  from var_eval[OF fr lk ty ev] obtain r ty0 path v0 where
    ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and gv: "get_value_at_path v0 path = Inr v"
    and tp: "type_at_path genv ty0 path = Some (ity st ty)" and rk: "rep_kind_ok ty rep"
    by blast
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
  proof (cases rep)
    case (VR_Scalar n cty)
    from rr have S: "S = []" and e: "e = ME_Var n" and s': "s' = s"
      unfolding VR_Scalar read_rep_def by (simp_all add: cg_return_def)
    from rk have sc: "scalar_ty ty = Some cty" unfolding VR_Scalar by simp
    from rep_at_scalar_read[OF ra[unfolded VR_Scalar] va] obtain mv where
      sv: "scalar_val hmap v0 = Some mv" and ht: "val_has_ty mv cty"
      and evn: "eval_expr enc ms (ME_Var n) = Some mv" and stb: "stable (FM_Foot fm) ms (ME_Var n)"
      and path: "path = []" and sc0: "scalar_ty ty0 = Some cty"
      by blast
    from gv have v: "v0 = v" unfolding path by simp
    have stb': "stable (FM_Foot fm \<union> new_blocks ms ms) ms (ME_Var n)" by (rule stable_mono[OF stb]) simp
    have r: "res_ok (FM_Foot fm \<union> new_blocks ms ms) st ms e ty v"
      unfolding e by (rule res_ok_scalarI[OF sc sv[unfolded v] ht evn stb'])
    have run: "runs ctx ms S ms MO_Normal" unfolding S by simp
    have nm': "names_ok ms s'" unfolding s' by (rule nm)
    have ext: "mext ms ms" by simp
    show ?thesis using run ext nm' r by blast
  next
    case (VR_Buf n)
    from rr have S: "S = []" and e: "e = ME_AddrOf n" and s': "s' = s"
      unfolding VR_Buf read_rep_def by (simp_all add: cg_return_def)
    from rk have sc: "scalar_ty ty = None" unfolding VR_Buf by simp
    have ad: "addr_rep cg rep s = Inr ((S, e), s')"
      unfolding VR_Buf addr_rep_def S e s' by (simp add: cg_return_def)
    from var_place[OF fr nm ad ra va vt gv tp] obtain ms' where
      run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
      and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
      by blast
    show ?thesis using run ext nm' res_ok_placeI[OF po sc] by blast
  next
    case (VR_Ptr n)
    from rr have S: "S = []" and e: "e = load_at ty (ME_Var n)" and s': "s' = s"
      unfolding VR_Ptr read_rep_def by (simp_all add: cg_return_def)
    have ad: "addr_rep cg rep s = Inr ((S, ME_Var n), s')"
      unfolding VR_Ptr addr_rep_def S s' by (simp add: cg_return_def)
    from var_place[OF fr nm ad ra va vt gv tp] obtain ms' where
      run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
      and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (ME_Var n) ty v"
      by blast
    show ?thesis using run ext nm' place_ok_load_at[OF po, folded e] by blast
  next
    case (VR_Lazy ll)
    from rr obtain a where la: "lazy_addr cg ll s = Inr ((S, a), s')" and e: "e = load_at ty a"
      unfolding VR_Lazy read_rep_def by (auto simp: cg_return_def elim!: cg_bind_InrE split: prod.splits)
    have ad: "addr_rep cg rep s = Inr ((S, a), s')" unfolding VR_Lazy addr_rep_def using la by simp
    from var_place[OF fr nm ad ra va vt gv tp] obtain ms' where
      run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
      and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v"
      by blast
    show ?thesis using run ext nm' place_ok_load_at[OF po, folded e] by blast
  qed
qed

(* The address of a variable (addr_rep) as the place of its value. A
   variable is an lvalue, so the claim's clause about terms that are not
   lvalues is vacuous. *)
lemma place_sim_Var: "place_sim fuel (CoreTm_Var x)"
proof (rule place_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_addr cg (CoreTm_Var x) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty"
    and sz: "term_szok cg st (CoreTm_Var x)"
    and ev: "interp_term d fuel st (CoreTm_Var x) = Inr v"
  from low obtain rep where lk: "fmlookup (CG_Vars cg) x = Some rep"
    and ad: "addr_rep cg rep s = Inr ((S, a), s')"
    by (auto simp: lower_addr.simps lookup_var_Inr elim!: cg_bind_InrE)
  from var_eval[OF fr lk ty ev] obtain r ty0 path v0 where
    ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and gv: "get_value_at_path v0 path = Inr v"
    and tp: "type_at_path genv ty0 path = Some (ity st ty)" and rk: "rep_kind_ok ty rep"
    by blast
  from var_place[OF fr nm ad ra va vt gv tp] obtain ms' where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v"
    by blast
  have lv: "is_lvalue (CoreTm_Var x)" by simp
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue (CoreTm_Var x) \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    using run ext nm' po lv by blast
qed

(* The address of a variable as the location of the lvalue: interp_lvalue
   gives the cell and the path of the variable's location, which is what
   the representation denotes. *)
lemma lvalue_sim_Var: "lvalue_sim fuel (CoreTm_Var x)"
proof (rule lvalue_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty w adr path v
  assume low: "lower_addr cg (CoreTm_Var x) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty"
    and sz: "term_szok cg st (CoreTm_Var x)"
    and lvl: "interp_lvalue d fuel w st (CoreTm_Var x) = Inr (adr, path)"
    and gp: "get_value_at_path (IS_Store st ! adr) path = Inr v"
  from low obtain rep where lk: "fmlookup (CG_Vars cg) x = Some rep"
    and ad: "addr_rep cg rep s = Inr ((S, a), s')"
    by (auto simp: lower_addr.simps lookup_var_Inr elim!: cg_bind_InrE)
  note fl = frame_rel_lvalue_Var[OF fr lvl]
  from fr_vars[OF fr] lk obtain loc where vl: "var_loc st x = Some loc"
    and ra0: "rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)"
    unfolding vars_rel_def by blast
  from vl fl(1) have loc: "loc = CL_Cell adr path" by simp
  from frame_rel_cell_loc[OF fr fl(2)] obtain r ty0 pfx v0 where
    cl: "\<And>path. cell_loc fm adr path = (r, ty0, pfx @ path)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and gv0: "get_value_at_path v0 pfx = Inr (IS_Store st ! adr)"
    and tb: "type_at_path genv ty0 pfx = Some (FM_Typing fm ! adr)"
    and vt: "value_has_type genv v0 ty0" by blast
  have ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, pfx @ path)"
    using ra0 unfolding loc by (simp add: cl)
  have gp': "get_value_at_path v0 (pfx @ path) = Inr v"
    unfolding cell_loc_path(1)[OF gv0 tb] by (rule gp)
  from var_addr[OF fr nm ad ra va vt gp'] obtain ms' q where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and ev: "eval_expr enc ms' a = Some (MV_Ptr q)"
    and stb: "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and pl0: "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms')
               ty0 (region_ptr r) (pfx @ path) q"
    by blast
  have pl: "lv_place (FM_Foot fm \<union> new_blocks ms ms') fm ms' adr path q"
    unfolding lv_place_loc[OF cl] by (rule pl0)
  show "\<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> adr < length (IS_Store st)
              \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
              \<and> eval_expr enc ms' a = Some (MV_Ptr q)
              \<and> lv_place (FM_Foot fm \<union> new_blocks ms ms') fm ms' adr path q"
    using run ext nm' fl(2) stb ev pl by blast
qed

end

end
