theory SimStmtScope
  imports SimStmtRel
begin

(* ========================================================================== *)
(* The simulation of statements: leaving a scope                              *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Leaving a scope\<close>

(* The frame map when the cells from n on are dropped. *)
definition fm_cut :: "FrameMap \<Rightarrow> nat \<Rightarrow> FrameMap" where
  "fm_cut fm n = fm \<lparr> FM_Typing := take n (FM_Typing fm), FM_Regions := take n (FM_Regions fm),
                      FM_Bound := take n (FM_Bound fm), FM_Mut := FM_Mut fm \<inter> {..<n} \<rparr>"


section \<open>Helpers\<close>

lemma fm_cut_fields [simp]:
  "FM_Fun (fm_cut fm n) = FM_Fun fm" "FM_GRegion (fm_cut fm n) = FM_GRegion fm"
  "FM_Foot (fm_cut fm n) = FM_Foot fm" "FM_Base (fm_cut fm n) = FM_Base fm"
  "FM_StoreBase (fm_cut fm n) = FM_StoreBase fm" "FM_Ret (fm_cut fm n) = FM_Ret fm"
  "FM_Heap (fm_cut fm n) = FM_Heap fm" "FM_Alias (fm_cut fm n) = FM_Alias fm"
  "FM_Wr (fm_cut fm n) = FM_Wr fm" "FM_Mut (fm_cut fm n) = FM_Mut fm \<inter> {..<n}"
  "FM_Typing (fm_cut fm n) = take n (FM_Typing fm)" "FM_Regions (fm_cut fm n) = take n (FM_Regions fm)"
  "FM_Bound (fm_cut fm n) = take n (FM_Bound fm)"
  by (simp_all add: fm_cut_def)

(* fm_kept, clause by clause. *)
lemma se_fm_keptD:
  assumes "fm_kept fm fm' n"
  shows fmk_fun: "FM_Fun fm' = FM_Fun fm" and fmk_base: "FM_Base fm' = FM_Base fm"
    and fmk_store_base: "FM_StoreBase fm' = FM_StoreBase fm" and fmk_ret: "FM_Ret fm' = FM_Ret fm"
    and fmk_gregion: "FM_GRegion fm' = FM_GRegion fm" and fmk_wr: "FM_Wr fm' = FM_Wr fm"
    and fmk_foot: "FM_Foot fm \<subseteq> FM_Foot fm'"
    and fmk_typing: "\<And>a. a < n \<Longrightarrow> FM_Typing fm' ! a = FM_Typing fm ! a"
    and fmk_regions: "\<And>a. a < n \<Longrightarrow> FM_Regions fm' ! a = FM_Regions fm ! a"
    and fmk_bound: "\<And>a. a < n \<Longrightarrow> FM_Bound fm' ! a = FM_Bound fm ! a"
    and fmk_alias: "\<And>a. a < n \<Longrightarrow> FM_Alias fm' a = FM_Alias fm a"
    and fmk_mut: "\<And>a. a < n \<Longrightarrow> (a \<in> FM_Mut fm' \<longleftrightarrow> a \<in> FM_Mut fm)"
  using assms unfolding fm_kept_def by blast+

(* aux_rel, targets_ok and pieces_ok, clause by clause. *)
lemma se_aux_relD:
  assumes "aux_rel cg fm st ms ms'"
  shows se_ar_vars: "vars_rel cg fm st ms'" and se_ar_sizes: "sizes_rel cg fm st ms'"
    and se_ar_ret: "CG_Ret cg = RK_Buf \<Longrightarrow>
           \<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    and se_ar_place: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
           place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and se_ar_read: "\<And>a p q ty. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> type_at_path genv (FM_Typing fm ! a) p = Some ty \<Longrightarrow>
           \<not> is_complete_type ty \<Longrightarrow>
           mem_read (MS_Mem ms') q (gsz genv enc ty) = mem_read (MS_Mem ms) q (gsz genv enc ty)"
  using assms unfolding aux_rel_def by fast+

lemma se_aux_relI:
  assumes "vars_rel cg fm st ms'" and "sizes_rel cg fm st ms'"
    and "CG_Ret cg = RK_Buf \<Longrightarrow>
           \<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    and "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
           place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and "\<And>a p q ty. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> type_at_path genv (FM_Typing fm ! a) p = Some ty \<Longrightarrow>
           \<not> is_complete_type ty \<Longrightarrow>
           mem_read (MS_Mem ms') q (gsz genv enc ty) = mem_read (MS_Mem ms) q (gsz genv enc ty)"
  shows "aux_rel cg fm st ms ms'"
  unfolding aux_rel_def using assms by auto

lemma se_targets_okD:
  assumes "targets_ok fm st" and "(a, p, q) \<in> FM_Wr fm"
  shows se_tg_base: "a < FM_StoreBase fm" and se_tg_mut: "a \<in> FM_Mut fm" and se_tg_ptr: "ptr_in {..<FM_Base fm} q"
    and se_tg_path: "\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
              \<and> (is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy))
              \<and> get_value_at_path (IS_Store st ! a) p = Inr v"
    and se_tg_alias: "\<And>p' q'. (a, p', q') \<in> FM_Wr fm \<Longrightarrow> (p, q) \<noteq> (p', q') \<Longrightarrow> \<not> lvalues_alias (a, p) (a, p')"
  using assms unfolding targets_ok_def by fast+

lemma se_targets_okI:
  assumes "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
             a < FM_StoreBase fm \<and> a \<in> FM_Mut fm \<and> ptr_in {..<FM_Base fm} q
             \<and> (\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
                   \<and> (is_complete_type ty
                       \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                        \<and> is_complete_type elemTy))
                   \<and> get_value_at_path (IS_Store st ! a) p = Inr v)"
    and "\<And>a p q p' q'. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> (a, p', q') \<in> FM_Wr fm \<Longrightarrow> (p, q) \<noteq> (p', q') \<Longrightarrow>
             \<not> lvalues_alias (a, p) (a, p')"
  shows "targets_ok fm st"
  unfolding targets_ok_def using assms by fast

lemma se_pieces_okD:
  assumes "pieces_ok fm st ms"
  shows se_pc_heap: "\<And>t rg X. t \<in> wr_tags fm st \<Longrightarrow> piece fm st ms t = Some (rg, X) \<Longrightarrow> X \<subseteq> FM_Heap fm"
    and se_pc_out: "\<And>t rg X. t \<in> wr_tags fm st \<Longrightarrow> piece fm st ms t = Some (rg, X)
                      \<Longrightarrow> \<not> ptr_in (frame_X fm st ms) (fst rg)"
    and se_pc_apart: "\<And>t1 t2 rg1 X1 rg2 X2. t1 \<in> wr_tags fm st \<Longrightarrow> t2 \<in> wr_tags fm st \<Longrightarrow> t1 \<noteq> t2 \<Longrightarrow>
                      piece fm st ms t1 = Some (rg1, X1) \<Longrightarrow> piece fm st ms t2 = Some (rg2, X2) \<Longrightarrow>
                      ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}"
proof -
  note P1 = assms[unfolded pieces_ok_def, THEN conjunct1, rule_format]
  note P2 = assms[unfolded pieces_ok_def, THEN conjunct2, rule_format]
  show "\<And>t rg X. t \<in> wr_tags fm st \<Longrightarrow> piece fm st ms t = Some (rg, X) \<Longrightarrow> X \<subseteq> FM_Heap fm"
    by (rule P1[THEN conjunct1]; assumption)
  show "\<And>t rg X. t \<in> wr_tags fm st \<Longrightarrow> piece fm st ms t = Some (rg, X)
          \<Longrightarrow> \<not> ptr_in (frame_X fm st ms) (fst rg)"
    by (rule P1[THEN conjunct2]; assumption)
  show "\<And>t1 t2 rg1 X1 rg2 X2. t1 \<in> wr_tags fm st \<Longrightarrow> t2 \<in> wr_tags fm st \<Longrightarrow> t1 \<noteq> t2 \<Longrightarrow>
          piece fm st ms t1 = Some (rg1, X1) \<Longrightarrow> piece fm st ms t2 = Some (rg2, X2) \<Longrightarrow>
          ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}"
    by (rule P2; assumption)
qed

lemma se_pieces_okI:
  assumes "\<And>t rg X. t \<in> wr_tags fm st \<Longrightarrow> piece fm st ms t = Some (rg, X) \<Longrightarrow>
             X \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st ms) (fst rg)"
    and "\<And>t1 t2 rg1 X1 rg2 X2. t1 \<in> wr_tags fm st \<Longrightarrow> t2 \<in> wr_tags fm st \<Longrightarrow> t1 \<noteq> t2 \<Longrightarrow>
             piece fm st ms t1 = Some (rg1, X1) \<Longrightarrow> piece fm st ms t2 = Some (rg2, X2) \<Longrightarrow>
             ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}"
  shows "pieces_ok fm st ms"
  unfolding pieces_ok_def
proof (intro conjI)
  show "\<forall>t \<in> wr_tags fm st. \<forall>rg X. piece fm st ms t = Some (rg, X) \<longrightarrow>
          X \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st ms) (fst rg)"
    using assms(1) by blast
  show "\<forall>t1 \<in> wr_tags fm st. \<forall>t2 \<in> wr_tags fm st. t1 \<noteq> t2 \<longrightarrow>
          (\<forall>rg1 X1 rg2 X2. piece fm st ms t1 = Some (rg1, X1) \<longrightarrow> piece fm st ms t2 = Some (rg2, X2) \<longrightarrow>
             ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {})"
    using assms(2) by blast
qed

(* The data block of a descriptor is reached. *)
lemma se_desc_blk_reach:
  assumes "rep_val genv enc hmap mem (CoreTy_Array elemTy dims) v bs" and "\<not> dims_all_fixed dims"
    and "desc_ptr enc bs = Some (MP_Addr blk off)"
  shows "blk \<in> reach_blocks genv enc mem (CoreTy_Array elemTy dims) v bs"
  using assms by (cases v) (auto simp: desc_ptr_def)

(* The ranges that a cell reads through are the same in a memory that agrees
   on the cell's block and on what it reaches. *)
lemma se_cell_ranges_agree:
  assumes agree: "mem_agree F mem mem'" and r: "fst r \<in> F" and reach: "cell_reach genv enc mem ty v r \<subseteq> F"
    and rep: "cell_rep genv enc hmap mem ty v r"
  shows "cell_ranges mem' ty v r = cell_ranges mem ty v r"
proof -
  from rep obtain bs where b: "region_bytes genv enc mem ty r = Some bs"
    and rp: "rep_val genv enc hmap mem ty v bs"
    unfolding cell_rep_def by blast
  have rb: "region_bytes genv enc mem' ty r = Some bs"
    using b mem_read_agree[OF agree r] unfolding region_bytes_def region_ptr_def by simp
  from reach b have sub: "reach_blocks genv enc mem ty v bs \<subseteq> F" by (simp add: cell_reach_def)
  have ba: "blocks_agree mem mem' (reach_blocks genv enc mem ty v bs)"
    using agree sub unfolding blocks_agree_def mem_agree_def by blast
  have ra: "ranges_agree mem mem' (reach_ranges genv enc mem ty v bs)"
    by (rule blocks_agree_ranges[OF ba]) (auto simp: reach_ranges_blocks)
  show ?thesis unfolding cell_ranges_def b rb using rep_val_ranges_frame(2)[OF venc rp ra] by simp
qed

(* The representations of the variables and the size parameters under another
   frame map and Core state: the variables are at the same locations, the
   locations have the same roots, and the footprint is not smaller. *)
lemma se_vars_rel_transfer:
  assumes vr: "vars_rel cg fm st ms"
    and vl: "\<And>x. var_loc st' x = var_loc st x" and ta: "IS_TyArgs st' = IS_TyArgs st"
    and foot: "FM_Foot fm \<subseteq> FM_Foot fm'"
    and root: "\<And>x loc. var_loc st x = Some loc \<Longrightarrow> loc_root fm' loc = loc_root fm loc"
  shows "vars_rel cg fm' st' ms"
  unfolding vars_rel_def
proof (intro allI impI)
  fix x rep assume lk: "fmlookup (CG_Vars cg) x = Some rep"
  from vr lk
  have A: "\<exists>loc. var_loc st x = Some loc \<and> rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)"
    and B: "\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep"
    unfolding vars_rel_def by blast+
  from A obtain loc where l: "var_loc st x = Some loc"
    and ra: "rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)" by blast
  have "rep_at fm' (IS_TyArgs st) ms rep (loc_root fm loc)"
    by (rule rep_at_foot_mono[THEN conjunct1, rule_format, OF foot ra])
  then have "rep_at fm' (IS_TyArgs st') ms rep (loc_root fm' loc)"
    unfolding ta root[OF l] .
  with l B show "(\<exists>loc. var_loc st' x = Some loc \<and> rep_at fm' (IS_TyArgs st') ms rep (loc_root fm' loc))
        \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep)"
    unfolding vl by blast
qed

lemma se_sizes_rel_transfer:
  assumes sr: "sizes_rel cg fm st ms" and ta: "IS_TyArgs st' = IS_TyArgs st"
    and foot: "FM_Foot fm \<subseteq> FM_Foot fm'" and fn: "FM_Fun fm' = FM_Fun fm"
  shows "sizes_rel cg fm' st' ms"
  unfolding sizes_rel_def
proof (intro allI impI)
  fix T assume T: "T |\<in>| TE_TypeVars (CG_TyEnv cg)"
  have az: "asz st' = asz st" unfolding asz_def ta ..
  from sr T have h: "var_holds (FM_Foot fm) ms (size_param T) CTy_U64 (MV_U64 (int (asz st T)))"
    and b: "asz st T \<le> fun_bound P m (FM_Fun fm) T"
    unfolding sizes_rel_def by blast+
  show "var_holds (FM_Foot fm') ms (size_param T) CTy_U64 (MV_U64 (int (asz st' T)))
        \<and> asz st' T \<le> fun_bound P m (FM_Fun fm') T"
    unfolding az fn using var_holds_mono[OF h foot] b by blast
qed

(* The exit of a scope whose body kept the frame clause: it succeeds and
   frees exactly the blocks of the body's stack list, which are new; the
   frame clause holds from the entry state to the state after the exit,
   which has the variables and the stack list of the entry state. *)
lemma se_scope_exit_frame:
  fixes ms ms' :: "'w MState"
  assumes ef: "ext_frame R X (ms \<lparr> MS_Stack := [] \<rparr>) ms'" and wf: "mem_wf (MS_Mem ms)"
  shows "\<exists>ms2. scope_exit ms ms' = Some ms2
           \<and> ext_frame R X ms ms2
           \<and> MM_Next (MS_Mem ms2) = MM_Next (MS_Mem ms')
           \<and> (\<forall>b. fmlookup (MM_Blocks (MS_Mem ms2)) b
                    = (if b \<in> set (MS_Stack ms') then None else fmlookup (MM_Blocks (MS_Mem ms')) b))
           \<and> MS_Stack ms2 = MS_Stack ms \<and> MS_World ms2 = MS_World ms' \<and> mem_wf (MS_Mem ms2)
           \<and> MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
proof -
  from ef_stack[OF ef] obtain new where st: "MS_Stack ms' = new" and dn: "distinct new"
    and nw: "\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None"
    by auto
  from nw have live: "\<forall>b \<in> set new. fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None" by blast
  from mem_free_all_live[OF dn live] obtain mem2 where
    fr: "mem_free_all (MS_Mem ms') new = Some mem2" and nx: "MM_Next mem2 = MM_Next (MS_Mem ms')"
    and lk: "\<forall>b. fmlookup (MM_Blocks mem2) b = (if b \<in> set new then None else fmlookup (MM_Blocks (MS_Mem ms')) b)"
    by blast
  define ms2 where "ms2 = ms' \<lparr> MS_Mem := mem2, MS_Locals := MS_Locals ms, MS_Stack := MS_Stack ms \<rparr>"
  have ex: "scope_exit ms ms' = Some ms2" using fr st by (simp add: scope_exit_def ms2_def)
  have g: "MS_Globals ms' = MS_Globals ms" using ef_globals[OF ef] by simp
  have lv: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
    by (rule lookup_var_cong) (simp_all add: ms2_def g)
  have wf': "mem_wf (MS_Mem ms')" using ef_wf[OF ef] wf by simp
  have wf2: "mem_wf mem2" by (rule mem_wf_free_all[OF wf' fr])
  have kept: "frame_kept R X (MS_Mem ms) (MS_Mem ms')" using ef_kept[OF ef] by simp
  have fk: "frame_kept R X (MS_Mem ms) mem2"
    unfolding frame_kept_def
  proof (intro conjI allI impI)
    fix b data assume lkb: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data" and bX: "b \<notin> X"
    from wf lkb have "b < MM_Next (MS_Mem ms)" unfolding mem_wf_def by blast
    with nw have "b \<notin> set new" by auto
    then have eq: "fmlookup (MM_Blocks mem2) b = fmlookup (MM_Blocks (MS_Mem ms')) b" by (simp add: lk)
    from kept[unfolded frame_kept_def, THEN conjunct1, rule_format, OF lkb bX]
    show "\<exists>data'. fmlookup (MM_Blocks mem2) b = Some data' \<and> length data' = length data
            \<and> (\<forall>k<length data.
                  (\<forall>(p, n)\<in>R. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                  \<longrightarrow> data' ! k = data ! k)"
      unfolding eq .
  next
    fix b assume "b < MM_Next (MS_Mem ms)" and "fmlookup (MM_Blocks (MS_Mem ms)) b = None"
    with kept have "fmlookup (MM_Blocks (MS_Mem ms')) b = None" unfolding frame_kept_def by blast
    then show "fmlookup (MM_Blocks mem2) b = None" by (simp add: lk)
  qed
  have ef2: "ext_frame R X ms ms2"
    unfolding ext_frame_def
  proof (intro conjI)
    show "MS_Globals ms2 = MS_Globals ms" by (simp add: ms2_def g)
    show "vars_le ms ms2" unfolding vars_le_def lv by simp
    show "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms2)" using ef_next[OF ef] by (simp add: ms2_def nx)
    show "frame_kept R X (MS_Mem ms) (MS_Mem ms2)" using fk by (simp add: ms2_def)
    show "\<exists>new. MS_Stack ms2 = new @ MS_Stack ms \<and> distinct new
            \<and> (\<forall>b\<in>set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms2)
                  \<and> fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None)"
      by (rule exI[of _ "[]"]) (simp add: ms2_def)
    show "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ms2)" using wf2 by (simp add: ms2_def)
  qed
  have "scope_exit ms ms' = Some ms2 \<and> ext_frame R X ms ms2
        \<and> MM_Next (MS_Mem ms2) = MM_Next (MS_Mem ms')
        \<and> (\<forall>b. fmlookup (MM_Blocks (MS_Mem ms2)) b
                 = (if b \<in> set (MS_Stack ms') then None else fmlookup (MM_Blocks (MS_Mem ms')) b))
        \<and> MS_Stack ms2 = MS_Stack ms \<and> MS_World ms2 = MS_World ms' \<and> mem_wf (MS_Mem ms2)
        \<and> MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
    using ex ef2 lv wf2 lk by (simp add: ms2_def nx st)
  then show ?thesis ..
qed

end

context codegen_sim
begin

lemma frame_scope_exit:
  fixes st st' :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) (ms \<lparr> MS_Stack := [] \<rparr>) ms'"
    and fk: "fm_kept fm fm' (length (IS_Store st))"
    and hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
    and len: "length (IS_Store st) \<le> length (IS_Store st')"
    and fr': "frame_rel cg' fm' st' ms'" and si': "stmt_inv cg' fm' st' ms'"
    and wl: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and rk: "CG_Ret cg' = CG_Ret cg" and rt: "TE_ReturnType (CG_TyEnv cg') = TE_ReturnType (CG_TyEnv cg)"
    and sp: "static_parts_eq st st'"
  shows "\<exists>ms2. scope_exit ms ms' = Some ms2
           \<and> frame_rel cg (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2
           \<and> stmt_inv cg (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2
           \<and> fm_kept fm (fm_cut fm' (length (IS_Store st))) (length (IS_Store st))
           \<and> FM_Heap (fm_cut fm' (length (IS_Store st))) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2
           \<and> wr_le ms (frame_R (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)
           \<and> (\<forall>v mv. ret_ok cg' fm' st' ms' v mv
                 \<longrightarrow> ret_ok cg (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2 v mv)
           \<and> MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
  sorry

end

end
