theory SimCallEntry
  imports SimCallEnter
begin

(* ========================================================================== *)
(* Stage 6c: the statement invariant at the entry of a function               *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* stmt_inv is assumed by every statement case and established here for the
   first time: between the Core state and the MiniC state that a function
   body starts in. This theory has the part that does not depend on how the
   frame was entered:

    - what the frame's variables say holds now, relative to the state
      itself (ptrs_rel_now: a place that represents a value is frozen, so
      anchored, in its own memory);
    - the invariant of a frame that has no target and no mutable cell of
      its own (stmt_inv_entry0): its write set is empty, so the sharing and
      piece clauses say nothing, and every state that the frame clause
      allows keeps the footprint. This is the entry of a function without
      ref parameters. *)

context codegen_sim
begin

section \<open>A represented value is anchored in its own memory\<close>

lemma val_at_frozen:
  assumes "val_at F ms q ty v"
  shows "frozen F (MS_Mem ms) (MS_Mem ms) ty v q"
proof -
  from assms obtain b off bs where q: "q = MP_Addr b off" and b: "b \<in> F"
    and rd: "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs"
    and rb: "reach_blocks genv enc (MS_Mem ms) ty v bs \<subseteq> F"
    by (rule val_atE)
  have pin: "ptr_in F q" unfolding q using b by simp
  show ?thesis by (rule frozenI[OF pin rd rep rb]) simp
qed

lemma val_at_anchored: "val_at F ms q ty v \<Longrightarrow> anchored F (MS_Mem ms) (MS_Mem ms) ty q"
  by (rule frozen_anchored[OF val_at_frozen])

(* The root of a variable's location holds a value. *)
lemma loc_root_val_at:
  fixes st :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms" and vl: "var_loc st x = Some loc"
    and lr: "loc_root fm loc = (r, ty0, path)"
  obtains v0 where "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and "loc_value st loc = get_value_at_path v0 path"
proof (cases loc)
  case (CL_Cell a p)
  have a: "a < length (IS_Store st)"
    by (rule var_loc_cell_bound[OF fr_matches[OF fr] vl[unfolded CL_Cell]])
  from frame_rel_cell_loc[OF fr a] obtain r' ty' pfx v0 where
    cl: "\<And>path. cell_loc fm a path = (r', ty', pfx @ path)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r') ty' v0"
    and gp: "get_value_at_path v0 pfx = Inr (IS_Store st ! a)"
    and tb: "type_at_path genv ty' pfx = Some (FM_Typing fm ! a)"
    and vt0: "value_has_type genv v0 ty'"
    by blast
  from lr have e: "r = r'" "ty0 = ty'" "path = pfx @ p" unfolding CL_Cell by (simp_all add: cl)
  have "loc_value st loc = get_value_at_path v0 path"
    unfolding CL_Cell e by (simp add: get_value_at_path_append gp)
  with va show thesis unfolding e(1,2)[symmetric] by (rule that)
next
  case (CL_Global g)
  from vl obtain v where gv: "fmlookup (IS_Globals st) g = Some v"
    unfolding CL_Global var_loc_def by (auto split: option.splits prod.splits)
  from fr_globals[OF fr] gv obtain ty where gt: "fmlookup (TE_GlobalVars genv) g = Some ty"
    unfolding globals_rep_def by blast
  from lr have e: "r = FM_GRegion fm g" "ty0 = ty" "path = []" unfolding CL_Global by (simp_all add: gt)
  have va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v" unfolding e by (rule frame_rel_global[OF fr gv gt])
  have "loc_value st loc = get_value_at_path v path" unfolding CL_Global e by (simp add: gv)
  with va show thesis by (rule that)
qed

(* What the variables that have an address say, now: every pointer variable
   holds a place that is anchored in the state's own memory, provided the
   path of its location is valid in the store (a by-value parameter has the
   empty path; the path of a ref parameter is that of its target). *)
lemma ptrs_rel_now:
  fixes st :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms"
    and valid: "\<And>x n loc. fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc
                  \<Longrightarrow> \<exists>v. loc_value st loc = Inr v"
    and nolz: "\<And>x ll. fmlookup (CG_Vars cg) x \<noteq> Some (VR_Lazy ll)"
  shows "ptrs_rel cg fm st ms ms"
proof (rule ptrs_relI)
  fix x n loc r ty0 path ty
  assume lk: "fmlookup (CG_Vars cg) x = Some (VR_Ptr n)" and vl: "var_loc st x = Some loc"
    and lr: "loc_root fm loc = (r, ty0, path)" and tp: "type_at_path genv ty0 path = Some ty"
  from fr_vars[OF fr] lk vl have "rep_at fm (IS_TyArgs st) ms (VR_Ptr n) (loc_root fm loc)"
    unfolding vars_rel_def by fastforce
  then obtain q where vh: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)"
    and po: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
    unfolding lr by auto
  from loc_root_val_at[OF fr vl lr] obtain v0 where
    va0: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and lv: "loc_value st loc = get_value_at_path v0 path" by blast
  from valid[OF lk vl] lv obtain v where gv: "get_value_at_path v0 path = Inr v" by auto
  from place_of_val_at[OF va0 po gv] tp have "val_at (FM_Foot fm) ms q ty v" by auto
  then have "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms) ty q" by (rule val_at_anchored)
  with vh show "\<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms) ty q"
    by blast
next
  fix x rep a loc r ty0 path
  assume vl: "var_loc st x = Some loc" and lr: "loc_root fm loc = (r, ty0, path)"
  from loc_root_val_at[OF fr vl lr] obtain v0 where
    "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" by blast
  then show "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms) ty0 (region_ptr r)" by (rule val_at_anchored)
next
  fix x ll n assume "fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)"
  with nolz show "\<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms) (ity st (ll_base_ty ll)) q"
    by simp
qed

(* The pointers of the variables, for a frame whose write set is empty:
   every pointer variable holds a place of its location, at which the value
   of the location is represented; there is nothing to be apart from. *)
lemma ptrs_apart_now:
  fixes st :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms"
    and valid: "\<And>x n loc. fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc
                  \<Longrightarrow> \<exists>v. loc_value st loc = Inr v"
    and nolz: "\<And>x ll. fmlookup (CG_Vars cg) x \<noteq> Some (VR_Lazy ll)"
    and R: "frame_R fm st ms = {}" and X: "frame_X fm st ms = {}"
  shows "ptrs_apart cg fm st ms"
proof (rule ptrs_apartI)
  fix x n loc r ty0 path ty q
  assume lk: "fmlookup (CG_Vars cg) x = Some (VR_Ptr n)" and vl: "var_loc st x = Some loc"
    and lr: "loc_root fm loc = (r, ty0, path)" and tp: "type_at_path genv ty0 path = Some ty"
    and vhq: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)"
  from fr_vars[OF fr] lk vl have "rep_at fm (IS_TyArgs st) ms (VR_Ptr n) (loc_root fm loc)"
    unfolding vars_rel_def by fastforce
  then obtain q' where vh: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q')"
    and po: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q'"
    unfolding lr by auto
  from var_holds_fun[OF vh vhq] have qq: "q' = q" by simp
  from loc_root_val_at[OF fr vl lr] obtain v0 where
    va0: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and lv: "loc_value st loc = get_value_at_path v0 path" by blast
  from valid[OF lk vl] lv obtain v where gv: "get_value_at_path v0 path = Inr v" by auto
  from place_of_val_at[OF va0 po[unfolded qq] gv] tp have va: "val_at (FM_Foot fm) ms q ty v" by auto
  then have "ptr_in (FM_Foot fm) q" unfolding val_at_def by blast
  then obtain b off where q: "q = MP_Addr b off" and "b \<in> FM_Foot fm" by (rule ptr_in_AddrE)
  have pi: "prot_in {} {} (MS_Mem ms) ty v (b, off)" unfolding prot_in_def by simp
  have "\<exists>b off v. q = MP_Addr b off \<and> val_at (FM_Foot fm) ms q ty v \<and> prot_in {} {} (MS_Mem ms) ty v (b, off)"
    using q va pi by blast
  then show "ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc) ty q"
    unfolding ptr_apart_def R X using q by simp
next
  fix x ll n loc q assume "fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)"
  with nolz show "ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc)
                    (ity st (ll_base_ty ll)) q"
    by simp
qed


section \<open>A frame with an empty write set\<close>

(* The write set of a frame that has no target and no mutable cell of its
   own. *)
lemma wr_tags_empty:
  assumes "FM_Wr fm = {}" and "\<And>a. a \<in> FM_Mut fm \<Longrightarrow> a < FM_StoreBase fm"
  shows "wr_tags fm st = {}"
  using assms unfolding wr_tags_def fm_own_def by fastforce

lemma frame_wr_empty:
  assumes "wr_tags fm st = {}"
  shows "frame_R fm st ms = {}" and "frame_X fm st ms = {}"
  unfolding frame_R_def frame_X_def assms by simp_all

(* The statement invariant at the entry of a frame whose write set is
   empty: no target, no mutable cell of its own; every local is const and
   its cell is not mutable, and there is no reference. The return region,
   if there is one, is as ret_buf_ok asks, and ret$ points to it. The
   stack list holds blocks of the frame only. *)
lemma stmt_inv_entry0:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and wr: "FM_Wr fm = {}" and mut: "\<And>a. a \<in> FM_Mut fm \<Longrightarrow> a < FM_StoreBase fm"
    and refs: "IS_Refs st = fmempty"
    and locals: "\<And>x a. fmlookup (IS_Locals st) x = Some a \<Longrightarrow> x |\<in>| IS_ConstLocals st \<and> FM_StoreBase fm \<le> a"
    and base: "FM_Base fm \<le> MM_Next (MS_Mem ms)" and sbase: "FM_StoreBase fm \<le> length (IS_Store st)"
    and stack: "\<forall>b \<in> set (MS_Stack ms). b < MM_Next (MS_Mem ms) \<and> b \<notin> FM_Heap fm"
    and ret1: "\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r < FM_Base fm \<and> fst r \<notin> FM_Foot fm"
    and ret2: "CG_Ret cg = RK_Buf \<Longrightarrow>
           \<exists>r. FM_Ret fm = Some r \<and> fst r \<notin> FM_Heap fm
               \<and> ptr_range_ok (MS_Mem ms) (region_ptr r) (gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))
               \<and> var_holds (FM_Foot fm) ms ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    and keep: "FM_Keep fm = {}"
    and nolz: "\<And>x ll. fmlookup (CG_Vars cg) x \<noteq> Some (VR_Lazy ll)"
  shows "stmt_inv cg fm st ms"
proof -
  have tags: "wr_tags fm st = {}" by (rule wr_tags_empty[OF wr mut])
  note R = frame_wr_empty(1)[OF tags, of ms] and X = frame_wr_empty(2)[OF tags, of ms]
  have env: "env_wr fm st"
    unfolding env_wr_def refs
  proof (intro conjI allI impI)
    fix x a assume "fmlookup (IS_Locals st) x = Some a" and "x |\<notin>| IS_ConstLocals st"
    with locals show "a \<in> fm_own fm st" by blast
  next
    fix x a assume lk: "fmlookup (IS_Locals st) x = Some a"
    from locals[OF lk] mut[of a] show "a \<notin> FM_Mut fm" by auto
  qed simp_all
  have targets: "targets_ok fm st" unfolding targets_ok_def wr by simp
  have pieces: "pieces_ok fm st ms" unfolding pieces_ok_def tags by simp
  have share: "share_ok fm st ms" unfolding share_ok_def prot_ok_def R X by simp
  have retb: "ret_buf_ok cg fm st ms"
  proof (rule ret_buf_okI)
    show "\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r < FM_Base fm \<and> fst r \<notin> FM_Foot fm" using ret1 by blast
    show "\<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm \<and> fst r \<notin> FM_Heap fm \<and> fst r \<notin> FM_Foot fm
               \<and> ptr_range_ok (MS_Mem ms) (region_ptr r) (gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))"
      if "CG_Ret cg = RK_Buf"
      using ret2[OF that] ret1 by blast
  qed
  (* The stability clause: a state that the frame clause allows keeps the
     footprint, because the only range that may be written is the return
     buffer, which is outside it. *)
  have valid: "\<exists>v. loc_value st loc = Inr v"
    if lk: "fmlookup (CG_Vars cg) x = Some (VR_Ptr n)" and vl: "var_loc st x = Some loc" for x n loc
  proof (cases loc)
    case (CL_Cell a p)
    from vl have p: "p = []" unfolding CL_Cell var_loc_def refs by (auto split: option.splits)
    show ?thesis unfolding CL_Cell p by simp
  next
    case (CL_Global g)
    from vl show ?thesis unfolding CL_Global var_loc_def by (auto split: option.splits prod.splits)
  qed
  have apart: "ptrs_apart cg fm st ms" by (rule ptrs_apart_now[OF fr valid nolz R X])
  have now: "aux_rel cg fm st ms ms"
  proof (rule aux_relI)
    show "vars_rel cg fm st ms" by (rule fr_vars[OF fr])
    show "sizes_rel cg fm st ms" by (rule fr_sizes[OF fr])
    show "ptrs_rel cg fm st ms ms" by (rule ptrs_rel_now[OF fr valid nolz])
    show "\<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      if "CG_Ret cg = RK_Buf" using ret2[OF that] by blast
  qed (simp_all add: wr)
  have aux: "aux_stable cg fm st ms"
    unfolding aux_stable_def R X
  proof (intro allI impI)
    fix ms' :: "'w MState"
    assume ef: "ext_frame ({} \<union> ret_range cg fm st) {} ms ms'"
    have nR: "b \<notin> FM_Foot fm" if "(p, n) \<in> {} \<union> ret_range cg fm st" and "p = MP_Addr b off" for p n b off
      using that ret1 unfolding ret_range_def by (auto split: option.splits simp: region_ptr_def)
    have ag: "mem_agree (FM_Foot fm) (MS_Mem ms) (MS_Mem ms')"
      by (rule ext_frame_blocks_agree(2)[OF ef fr_foot_below[OF fr] _ nR]) simp
    have k: "keeps (FM_Foot fm) ms ms'" unfolding keeps_def using ef_vars[OF ef] ag by simp
    show "aux_rel cg fm st ms ms'" by (rule aux_rel_keeps[OF now k]) (simp add: wr)
  qed
  show ?thesis
    unfolding stmt_inv_def using env targets pieces share aux retb base sbase stack keep_ok_empty[OF keep] apart
    by (intro conjI)
qed

end

end
