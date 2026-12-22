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

lemma fm_cut_keep [simp]: "FM_Keep (fm_cut fm n) = FM_Keep fm"
  by (simp add: fm_cut_def)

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
    and fmk_keep: "FM_Keep fm' = FM_Keep fm"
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

section \<open>The state after the exit\<close>

(* The setting of frame_scope_exit, with the state ms2 after the exit as
   se_scope_exit_frame gives it: fmc is the frame map cut back to the n
   cells of the entry, str the Core state that restore_scope gives. *)
context
  fixes cg cg' :: CGEnv and fm fm' fmc :: FrameMap and st st' str :: "'w InterpState"
    and ms ms' ms2 :: "'w MState" and n :: nat
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) (ms \<lparr> MS_Stack := [] \<rparr>) ms'"
    and fk: "fm_kept fm fm' n"
    and hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
    and len: "n \<le> length (IS_Store st')"
    and fr': "frame_rel cg' fm' st' ms'" and si': "stmt_inv cg' fm' st' ms'"
    and wl: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and rk: "CG_Ret cg' = CG_Ret cg" and rt: "TE_ReturnType (CG_TyEnv cg') = TE_ReturnType (CG_TyEnv cg)"
    and sp: "static_parts_eq st st'"
    and ndef: "n = length (IS_Store st)" and fmc: "fmc = fm_cut fm' n" and str: "str = restore_scope st st'"
    and ef2: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
    and nx2: "MM_Next (MS_Mem ms2) = MM_Next (MS_Mem ms')"
    and lk2: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms2)) b
                 = (if b \<in> set (MS_Stack ms') then None else fmlookup (MM_Blocks (MS_Mem ms')) b)"
    and stk2: "MS_Stack ms2 = MS_Stack ms" and w2: "MS_World ms2 = MS_World ms'"
    and wf2: "mem_wf (MS_Mem ms2)"
begin

(* The fields of the cut frame map and of the restored state. *)
lemmas sx_fmc = fm_cut_fields(1-10)[of fm' n, folded fmc]
lemmas sx_fmcl = fm_cut_fields(11-13)[of fm' n, folded fmc]

lemma sx_cellf:
  assumes "a < n"
  shows "FM_Typing fmc ! a = FM_Typing fm' ! a" and "FM_Regions fmc ! a = FM_Regions fm' ! a"
    and "FM_Bound fmc ! a = FM_Bound fm' ! a"
  using assms by (simp_all add: sx_fmcl)

lemma sx_str:
  shows "IS_Locals str = IS_Locals st" and "IS_Refs str = IS_Refs st"
    and "IS_ConstLocals str = IS_ConstLocals st" and "IS_TyArgs str = IS_TyArgs st"
    and "IS_Ghost str = IS_Ghost st" and "IS_Globals str = IS_Globals st'" and "IS_World str = IS_World st'"
    and "length (IS_Store str) = n"
  unfolding str ndef using len[unfolded ndef] by simp_all

lemma sx_store: "a < n \<Longrightarrow> IS_Store str ! a = IS_Store st' ! a"
  unfolding str ndef by simp

lemma sx_len: "a < n \<Longrightarrow> a < length (IS_Store st)" "a < n \<Longrightarrow> a < length (IS_Store st')"
  using len ndef by simp_all

lemma sx_globals: "IS_Globals st' = IS_Globals st"
  by (rule static_parts_eqD(1)[OF sp])

lemma sx_tyargs: "IS_TyArgs st' = IS_TyArgs st"
  by (rule static_parts_eqD(3)[OF sp])

lemma sx_var_loc: "var_loc str x = var_loc st x"
  unfolding var_loc_def sx_str sx_globals ..

lemma sx_cell_loc: "a < n \<Longrightarrow> cell_loc fmc a path = cell_loc fm' a path"
  unfolding cell_loc_def by (simp add: sx_fmc sx_cellf split: option.splits)

lemma sx_cell_range: "a < n \<Longrightarrow> cell_range fmc a = cell_range fm' a"
  unfolding cell_range_def by (simp add: sx_cellf)

(* The blocks that the exit frees are new and are no heap blocks, so that
   the memory after the exit agrees with the memory before it on the heap
   blocks and on the blocks that existed when the scope was entered. *)
lemma sx_next: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')"
  using ef_next[OF ef] by simp

lemma sx_freed:
  assumes "b \<in> set (MS_Stack ms')"
  shows "MM_Next (MS_Mem ms) \<le> b" and "b \<notin> FM_Heap fm'"
  using ef_stack[OF ef] si_stack[OF si'] assms by auto

lemma sx_agree: "mem_agree (FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}) (MS_Mem ms') (MS_Mem ms2)"
  unfolding mem_agree_def
proof
  fix b assume b: "b \<in> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
  have "b \<notin> set (MS_Stack ms')" using sx_freed[of b] b by auto
  then show "fmlookup (MM_Blocks (MS_Mem ms2)) b = fmlookup (MM_Blocks (MS_Mem ms')) b"
    using lk2 by simp
qed

lemma sx_base: "FM_Base fm' \<le> MM_Next (MS_Mem ms)"
  using si_base[OF si] fmk_base[OF fk] by simp

(* A cell that survives, and a global, is in a block that is not freed and
   reaches none that is. *)
lemma sx_cell_in:
  assumes a: "a < n" and al: "FM_Alias fm' a = None"
  shows "fst (FM_Regions fm' ! a) \<in> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
    and "cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
         \<subseteq> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
proof -
  have al0: "FM_Alias fm a = None" using al fmk_alias[OF fk a] by simp
  from foot_ok_cell[OF fr_foot[OF fr] sx_len(1)[OF a] al0] foot_ok_below[OF fr_foot[OF fr]]
  show "fst (FM_Regions fm' ! a) \<in> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
    unfolding fmk_regions[OF fk a] by blast
  have "FM_Bound fm' ! a \<le> MM_Next (MS_Mem ms)"
    unfolding fmk_bound[OF fk a] by (rule heap_ok_bound[OF fr_heap[OF fr] sx_len(1)[OF a]])
  with heap_ok_cell[OF fr_heap[OF fr'] sx_len(2)[OF a] al]
  show "cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
         \<subseteq> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
    by fastforce
qed

lemma sx_global_in:
  assumes g: "fmlookup (IS_Globals st') g = Some v" "fmlookup (TE_GlobalVars genv) g = Some ty"
  shows "fst (FM_GRegion fm' g) \<in> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
    and "cell_reach genv enc (MS_Mem ms') ty v (FM_GRegion fm' g) \<subseteq> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
  using heap_ok_global[OF fr_heap[OF fr'] g] heap_ok_global_reach[OF fr_heap[OF fr'] g] sx_base
  by fastforce+

(* So a surviving cell is the same cell after the exit: stated for the cut
   frame map and the restored state. *)
lemma sx_cell:
  assumes a: "a < n" and al: "FM_Alias fm' a = None"
  shows sx_cell_reach:
      "cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)
       = cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)"
    and sx_cell_owned:
      "cell_owned genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)
       = cell_owned genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)"
    and sx_cell_rep:
      "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)"
    and sx_cell_ranges:
      "cell_ranges (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)
       = cell_ranges (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)"
proof -
  note cr = cells_rep_cell[OF fr_cells[OF fr'] sx_len(2)[OF a] al]
  show "cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)
       = cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)"
    unfolding sx_cellf[OF a] sx_store[OF a] by (rule cell_reach_frame[OF sx_agree sx_cell_in[OF a al]])
  show "cell_owned genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)
       = cell_owned genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)"
    unfolding sx_cellf[OF a] sx_store[OF a] by (rule cell_owned_frame[OF sx_agree sx_cell_in[OF a al]])
  show "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)"
    unfolding sx_cellf[OF a] sx_store[OF a] by (rule cell_rep_frame[OF sx_agree sx_cell_in[OF a al] venc cr])
  show "cell_ranges (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)
       = cell_ranges (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)"
    unfolding sx_cellf[OF a] sx_store[OF a] by (rule cell_ranges_frame[OF sx_agree sx_cell_in[OF a al] cr])
qed

lemma sx_global:
  assumes g: "fmlookup (IS_Globals st') g = Some v" "fmlookup (TE_GlobalVars genv) g = Some ty"
  shows sx_global_reach:
      "cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm' g) = cell_reach genv enc (MS_Mem ms') ty v (FM_GRegion fm' g)"
    and sx_global_rep: "cell_rep genv enc hmap (MS_Mem ms2) ty v (FM_GRegion fm' g)"
    and sx_global_ranges:
      "cell_ranges (MS_Mem ms2) ty v (FM_GRegion fm' g) = cell_ranges (MS_Mem ms') ty v (FM_GRegion fm' g)"
proof -
  from fr_globals[OF fr'] g have cr: "cell_rep genv enc hmap (MS_Mem ms') ty v (FM_GRegion fm' g)"
    unfolding globals_rep_def by fastforce
  show "cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm' g) = cell_reach genv enc (MS_Mem ms') ty v (FM_GRegion fm' g)"
    by (rule cell_reach_frame[OF sx_agree sx_global_in[OF g]])
  show "cell_rep genv enc hmap (MS_Mem ms2) ty v (FM_GRegion fm' g)"
    by (rule cell_rep_frame[OF sx_agree sx_global_in[OF g] venc cr])
  show "cell_ranges (MS_Mem ms2) ty v (FM_GRegion fm' g) = cell_ranges (MS_Mem ms') ty v (FM_GRegion fm' g)"
    by (rule cell_ranges_frame[OF sx_agree sx_global_in[OF g] cr])
qed


section \<open>The relation after the exit\<close>

lemma sx_cells_rep: "cells_rep fmc str ms2"
  unfolding cells_rep_def
proof (intro conjI allI impI)
  show "length (FM_Regions fmc) = length (IS_Store str)" and "length (FM_Typing fmc) = length (IS_Store str)"
    and "length (FM_Bound fmc) = length (IS_Store str)"
    using cells_rep_regions[OF fr_cells[OF fr']] cells_rep_typing[OF fr_cells[OF fr']]
      cells_rep_bound[OF fr_cells[OF fr']] len
    by (simp_all add: sx_fmcl sx_str)
next
  fix a assume a: "a < length (IS_Store str)" and al: "FM_Alias fmc a = None"
  from a have a': "a < n" by (simp add: sx_str)
  from al have al': "FM_Alias fm' a = None" by (simp add: sx_fmc)
  show "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)"
    by (rule sx_cell_rep[OF a' al'])
qed

lemma sx_globals_rep: "globals_rep genv enc hmap (MS_Mem ms2) (IS_Globals str) (FM_GRegion fmc)"
  unfolding globals_rep_def sx_str sx_fmc
proof (intro allI impI)
  fix g v assume lk: "fmlookup (IS_Globals st') g = Some v"
  from fr_globals[OF fr'] lk obtain ty where ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    unfolding globals_rep_def by blast
  from sx_global_rep[OF lk ty] ty
  show "\<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty \<and> cell_rep genv enc hmap (MS_Mem ms2) ty v (FM_GRegion fm' g)"
    by blast
qed

lemma sx_foot_ok: "foot_ok fmc str ms2"
  unfolding foot_ok_def
proof (intro conjI allI impI)
  show "FM_Foot fmc \<subseteq> {..<MM_Next (MS_Mem ms2)}"
    unfolding sx_fmc nx2 by (rule foot_ok_below[OF fr_foot[OF fr']])
next
  fix a assume a: "a < length (IS_Store str)" and al: "FM_Alias fmc a = None"
  from a have a': "a < n" by (simp add: sx_str)
  from al have al': "FM_Alias fm' a = None" by (simp add: sx_fmc)
  show "fst (FM_Regions fmc ! a) \<in> FM_Foot fmc"
    unfolding sx_cellf[OF a'] sx_fmc by (rule foot_ok_cell[OF fr_foot[OF fr'] sx_len(2)[OF a'] al'])
  show "cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a) \<subseteq> FM_Foot fmc"
    unfolding sx_cell_reach[OF a' al'] sx_fmc
    by (rule foot_ok_cell_reach[OF fr_foot[OF fr'] sx_len(2)[OF a'] al'])
next
  fix g v ty assume g0: "fmlookup (IS_Globals str) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
  from g0 have g: "fmlookup (IS_Globals st') g = Some v" by (simp add: sx_str)
  show "fst (FM_GRegion fmc g) \<in> FM_Foot fmc"
    unfolding sx_fmc by (rule foot_ok_global[OF fr_foot[OF fr'] g ty])
  show "cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fmc g) \<subseteq> FM_Foot fmc"
    unfolding sx_fmc sx_global_reach[OF g ty] by (rule foot_ok_global_reach[OF fr_foot[OF fr'] g ty])
qed

lemma sx_heap_ok: "heap_ok fmc str ms2"
  unfolding heap_ok_def
proof (intro conjI allI impI)
  show "FM_Heap fmc \<subseteq> {..<MM_Next (MS_Mem ms2)}"
    unfolding sx_fmc nx2 by (rule heap_ok_below[OF fr_heap[OF fr']])
next
  fix a assume a: "a < length (IS_Store str)"
  from a have a': "a < n" by (simp add: sx_str)
  show "FM_Bound fmc ! a \<le> MM_Next (MS_Mem ms2)"
    unfolding sx_cellf[OF a'] nx2 by (rule heap_ok_bound[OF fr_heap[OF fr'] sx_len(2)[OF a']])
next
  fix a assume a: "a < length (IS_Store str)" and al: "FM_Alias fmc a = None"
  from a have a': "a < n" by (simp add: sx_str)
  from al have al': "FM_Alias fm' a = None" by (simp add: sx_fmc)
  show "cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)
        \<subseteq> FM_Heap fmc \<union> {..<FM_Bound fmc ! a}"
    unfolding sx_cell_reach[OF a' al'] sx_fmc(7) sx_cellf(3)[OF a']
    by (rule heap_ok_cell[OF fr_heap[OF fr'] sx_len(2)[OF a'] al'])
next
  fix g v ty assume g0: "fmlookup (IS_Globals str) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
  from g0 have g: "fmlookup (IS_Globals st') g = Some v" by (simp add: sx_str)
  show "fst (FM_GRegion fmc g) < FM_Base fmc"
    unfolding sx_fmc by (rule heap_ok_global[OF fr_heap[OF fr'] g ty])
  show "cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fmc g) \<subseteq> {..<FM_Base fmc}"
    unfolding sx_fmc sx_global_reach[OF g ty] by (rule heap_ok_global_reach[OF fr_heap[OF fr'] g ty])
qed

lemma sx_mut_owned: "mut_owned fmc str ms2"
proof -
  note mo = fr_owned[OF fr']
  {
  fix a assume "a \<in> FM_Mut fmc"
  then have a: "a < n" and am: "a \<in> FM_Mut fm'" by (simp_all add: sx_fmc)
  note al = mut_plain[OF mo am]
  from mo am
  have X: "is_complete_type (FM_Typing fm' ! a)
           \<and> cell_owned genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
           \<and> cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a) \<subseteq> FM_Heap fm'
           \<and> (\<forall>g v. fmlookup (IS_Globals st') g = Some v \<longrightarrow>
                fst (FM_Regions fm' ! a) \<noteq> fst (FM_GRegion fm' g)
                \<and> fst (FM_GRegion fm' g)
                    \<notin> cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a))"
    unfolding mut_owned_def by blast
  have "a < length (IS_Store str)
        \<and> FM_Alias fmc a = None \<and> is_complete_type (FM_Typing fmc ! a)
        \<and> cell_owned genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)
        \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a) \<subseteq> FM_Heap fmc
        \<and> (\<forall>g v. fmlookup (IS_Globals str) g = Some v \<longrightarrow>
              fst (FM_Regions fmc ! a) \<noteq> fst (FM_GRegion fmc g)
              \<and> fst (FM_GRegion fmc g)
                  \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a))"
    unfolding sx_cell_reach[OF a al] sx_cell_owned[OF a al]
    unfolding sx_cellf[OF a] sx_fmc sx_str
    using X a al by blast
  } note A = this
  {
  fix a a' assume "a \<in> FM_Mut fmc" and "a' \<in> FM_Mut fmc" and ne: "a \<noteq> a'"
  then have a: "a < n" and am: "a \<in> FM_Mut fm'" and a': "a' < n" and am': "a' \<in> FM_Mut fm'"
    by (simp_all add: sx_fmc)
  note al = mut_plain[OF mo am] and al' = mut_plain[OF mo am']
  have "regions_disjoint (FM_Regions fmc ! a) (gsz genv enc (FM_Typing fmc ! a))
                         (FM_Regions fmc ! a') (gsz genv enc (FM_Typing fmc ! a'))
        \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)
          \<inter> cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a') (IS_Store str ! a') (FM_Regions fmc ! a') = {}
        \<and> fst (FM_Regions fmc ! a)
            \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a') (IS_Store str ! a') (FM_Regions fmc ! a')"
    unfolding sx_cell_reach[OF a al] sx_cell_reach[OF a' al']
    unfolding sx_cellf[OF a] sx_cellf[OF a']
    by (rule mo[unfolded mut_owned_def, THEN conjunct2, rule_format, OF am am' ne])
  } note B = this
  show ?thesis unfolding mut_owned_def using A B by blast
qed

lemma sx_alias_ok: "alias_ok fmc str"
  unfolding alias_ok_def
proof (intro allI impI)
  fix a r ty p assume a0: "a < length (IS_Store str)" and al0: "FM_Alias fmc a = Some (r, ty, p)"
  from a0 have a: "a < n" by (simp add: sx_str)
  from al0 have al: "FM_Alias fm' a = Some (r, ty, p)" by (simp add: sx_fmc)
  from fr_alias[OF fr', unfolded alias_ok_def, rule_format, OF sx_len(2)[OF a] al]
  obtain v0 where T: "type_at_path genv ty p = Some (FM_Typing fm' ! a)"
    and V: "get_value_at_path v0 p = Inr (IS_Store st' ! a)"
    and D: "(\<exists>c < a. FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                    \<and> r = FM_Regions fm' ! c \<and> ty = FM_Typing fm' ! c \<and> v0 = IS_Store st' ! c)
            \<or> (\<exists>g. fmlookup (IS_Globals st') g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                   \<and> r = FM_GRegion fm' g)"
    by (elim exE conjE)
  have D': "(\<exists>c < a. FM_Alias fmc c = None \<and> c \<notin> FM_Mut fmc
                    \<and> r = FM_Regions fmc ! c \<and> ty = FM_Typing fmc ! c \<and> v0 = IS_Store str ! c)
            \<or> (\<exists>g. fmlookup (IS_Globals str) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                   \<and> r = FM_GRegion fmc g)"
    using D
  proof
    assume "\<exists>c < a. FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                    \<and> r = FM_Regions fm' ! c \<and> ty = FM_Typing fm' ! c \<and> v0 = IS_Store st' ! c"
    then obtain c where c: "c < a" and C: "FM_Alias fm' c = None" "c \<notin> FM_Mut fm'"
      "r = FM_Regions fm' ! c" "ty = FM_Typing fm' ! c" "v0 = IS_Store st' ! c" by blast
    from c a have cn: "c < n" by simp
    have "FM_Alias fmc c = None \<and> c \<notin> FM_Mut fmc
          \<and> r = FM_Regions fmc ! c \<and> ty = FM_Typing fmc ! c \<and> v0 = IS_Store str ! c"
      unfolding sx_cellf[OF cn] sx_store[OF cn] sx_fmc using C by simp
    with c show ?thesis by blast
  next
    assume "\<exists>g. fmlookup (IS_Globals st') g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                \<and> r = FM_GRegion fm' g"
    then show ?thesis unfolding sx_str sx_fmc by blast
  qed
  show "type_at_path genv ty p = Some (FM_Typing fmc ! a)
        \<and> (\<exists>v0. get_value_at_path v0 p = Inr (IS_Store str ! a)
             \<and> ((\<exists>c < a. FM_Alias fmc c = None \<and> c \<notin> FM_Mut fmc
                         \<and> r = FM_Regions fmc ! c \<and> ty = FM_Typing fmc ! c \<and> v0 = IS_Store str ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals str) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fmc g)))"
    using T V D' unfolding sx_cellf[OF a] sx_store[OF a] by blast
qed

(* The store typing of the entry comes back. *)
lemma sx_typing: "FM_Typing fmc = FM_Typing fm"
proof (rule nth_equalityI)
  show "length (FM_Typing fmc) = length (FM_Typing fm)"
    using cells_rep_typing[OF fr_cells[OF fr]] cells_rep_typing[OF fr_cells[OF fr']] len
    by (simp add: sx_fmcl ndef)
next
  fix i assume "i < length (FM_Typing fmc)"
  then have i: "i < n" by (simp add: sx_fmcl)
  show "FM_Typing fmc ! i = FM_Typing fm ! i" unfolding sx_cellf[OF i] by (rule fmk_typing[OF fk i])
qed

lemma sx_matches: "state_matches_env str (CG_TyEnv cg) (FM_Typing fmc)"
proof -
  have "take n (FM_Typing fm') = FM_Typing fm" using sx_typing by (simp add: sx_fmcl)
  then have "FM_Typing fm' = FM_Typing fm @ drop n (FM_Typing fm')" by (metis append_take_drop_id)
  then have ext: "storeTyping_extends (FM_Typing fm) (FM_Typing fm')"
    unfolding storeTyping_extends_def by blast
  have dc: "TE_DataCtors (CG_TyEnv cg) = TE_DataCtors (CG_TyEnv cg')"
    using same_tablesD(2)[OF fr_tables[OF fr]] same_tablesD(2)[OF fr_tables[OF fr']] by simp
  have dt: "TE_Datatypes (CG_TyEnv cg) = TE_Datatypes (CG_TyEnv cg')"
    using same_tablesD(1)[OF fr_tables[OF fr]] same_tablesD(1)[OF fr_tables[OF fr']] by simp
  show ?thesis
    unfolding sx_typing str
    by (rule restore_scope_sound[OF fr_matches[OF fr] fr_matches[OF fr'] ext static_parts_eqD(1)[OF sp]
          static_parts_eqD(2)[OF sp] static_parts_eqD(4)[OF sp] dc dt])
qed

(* The variables of the entry: their representations hold in every state
   that the frame clause of the entry allows (the entry's aux_stable), and
   they do not read the frame map beyond the cells of the entry. *)
lemma sx_loc_root:
  assumes "var_loc st x = Some loc"
  shows "loc_root fmc loc = loc_root fm loc"
proof (cases loc)
  case (CL_Cell a path)
  have a: "a < n" unfolding ndef by (rule var_loc_cell_bound[OF fr_matches[OF fr] assms[unfolded CL_Cell]])
  have "cell_loc fm' a path = cell_loc fm a path"
    unfolding cell_loc_def
    by (simp add: fmk_alias[OF fk a] fmk_regions[OF fk a] fmk_typing[OF fk a] split: option.splits)
  then show ?thesis unfolding CL_Cell by (simp add: sx_cell_loc[OF a])
next
  case (CL_Global g)
  show ?thesis unfolding CL_Global by (simp add: sx_fmc fmk_gregion[OF fk])
qed

lemma sx_foot: "FM_Foot fm \<subseteq> FM_Foot fmc"
  unfolding sx_fmc by (rule fmk_foot[OF fk])

lemma sx_vars:
  fixes msx :: "'w MState"
  assumes "vars_rel cg fm st msx"
  shows "vars_rel cg fmc str msx"
  by (rule se_vars_rel_transfer[OF assms sx_var_loc sx_str(4) sx_foot sx_loc_root])

lemma sx_sizes:
  fixes msx :: "'w MState"
  assumes "sizes_rel cg fm st msx"
  shows "sizes_rel cg fmc str msx"
proof -
  have fn: "FM_Fun fmc = FM_Fun fm" unfolding sx_fmc by (rule fmk_fun[OF fk])
  show ?thesis by (rule se_sizes_rel_transfer[OF assms sx_str(4) sx_foot fn])
qed

lemma sx_aux2: "aux_rel cg fm st ms ms2"
  by (rule aux_stableD(1)[OF si ef2])

lemma sx_aux1: "aux_rel cg fm st ms ms'"
proof -
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  have "ext_frame (frame_R fm st ?ms0 \<union> ret_range cg fm st) (frame_X fm st ?ms0) ?ms0 ms'"
    using ef by simp
  from aux_stableD(1)[OF stmt_inv_stack[OF si] this] show ?thesis by simp
qed

lemma sx_frame_rel: "frame_rel cg fmc str ms2"
proof -
  have world: "IS_World str = MS_World ms2" using fr_world[OF fr'] by (simp add: sx_str w2)
  have mode: "IS_Ghost str = NotGhost" using fr_mode[OF fr] by (simp add: sx_str)
  have tc: "typesubst_complete (IS_TyArgs str)" using fr_tyargs_complete[OF fr] by (simp add: sx_str)
  have tm: "\<forall>ty \<in> fmran' (IS_TyArgs str). math_free ty" using fr_tyargs_math_free[OF fr] by (simp add: sx_str)
  have funs: "funs_rel str" by (rule funs_rel_cong[OF fr_funs[OF fr']]) (simp add: str)
  have gv: "gvars_ok fmc ms2"
    by (rule gvars_ok_cong[OF fr_gvars[OF fr]]) (simp_all add: ef_globals[OF ef2] sx_fmc fmk_gregion[OF fk])
  have hf: "FM_Heap fmc \<subseteq> FM_Foot fmc" using fr_heap_foot[OF fr'] by (simp add: sx_fmc)
  show ?thesis
    unfolding frame_rel_def
    using fr_wf[OF fr] fr_tables[OF fr] fr_notghost_fun[OF fr] sx_matches mode tc tm world wf2
      sx_cells_rep sx_globals_rep sx_foot_ok sx_mut_owned sx_vars[OF ar_vars[OF sx_aux2]]
      sx_sizes[OF ar_sizes[OF sx_aux2]] fr_ret[OF fr] sx_heap_ok sx_alias_ok funs gv hf
    by - (intro conjI; assumption)
qed


section \<open>The write set after the exit\<close>

(* A target: its cell survives, its place is older than the scope, and what
   its value reaches is not freed. The last is read off the place of the
   target in the footprint of the entry, which the entry's aux_stable
   keeps through the body. *)
lemma sx_target:
  assumes t: "(a, p, q) \<in> FM_Wr fm'"
  shows "a < n" and "ptr_in (FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}) q"
    and "\<exists>ty v bs. type_at_path genv (FM_Typing fm' ! a) p = Some ty
            \<and> get_value_at_path (IS_Store st' ! a) p = Inr v
            \<and> mem_read (MS_Mem ms') q (gsz genv enc ty) = Some bs
            \<and> reach_blocks genv enc (MS_Mem ms') ty v bs \<subseteq> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
proof -
  note tf = target_facts[OF fr' si' t]
  show a: "a < n" using tf(1) si_store_base[OF si] fmk_store_base[OF fk] ndef by simp
  have "{..<FM_Base fm'} \<subseteq> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}" using sx_base by auto
  from ptr_in_mono[OF tf(5) this] show "ptr_in (FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}) q" .
  from t have t0: "(a, p, q) \<in> FM_Wr fm" by (simp add: fmk_wr[OF fk])
  from ar_place[OF sx_aux1 t0]
  have pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm' ! a) (region_ptr (FM_Regions fm' ! a)) p q"
    by (simp add: fmk_typing[OF fk a] fmk_regions[OF fk a])
  from cells_rep_cell[OF fr_cells[OF fr'] tf(2) tf(4)] obtain bs0 where
    rd0: "mem_read (MS_Mem ms') (region_ptr (FM_Regions fm' ! a)) (gsz genv enc (FM_Typing fm' ! a)) = Some bs0"
    and rep0: "rep_val genv enc hmap (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) bs0"
    by (rule cell_rep_bytes)
  have cr: "cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
            = reach_blocks genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) bs0"
    using rd0 by (simp add: cell_reach_def region_bytes_def)
  from tf(8) obtain ty v bs where ty: "type_at_path genv (FM_Typing fm' ! a) p = Some ty"
    and gv: "get_value_at_path (IS_Store st' ! a) p = Inr v"
    and rd: "mem_read (MS_Mem ms') q (gsz genv enc ty) = Some bs"
    by (elim exE conjE)
  from place_of_sound[OF venc rep0 rd0 pl gv] obtain ty' bs' where
    ty': "type_at_path genv (FM_Typing fm' ! a) p = Some ty'"
    and rd': "mem_read (MS_Mem ms') q (gsz genv enc ty') = Some bs'"
    and reach: "reach_blocks genv enc (MS_Mem ms') ty' v bs'
                 \<subseteq> reach_blocks genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) bs0 \<union> FM_Foot fm"
    by (elim exE conjE)
  from ty ty' have tt: "ty' = ty" by simp
  from rd rd' tt have bb: "bs' = bs" by simp
  have "reach_blocks genv enc (MS_Mem ms') ty v bs \<subseteq> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
    using reach[unfolded tt bb, folded cr] mut_heap[OF fr_owned[OF fr'] tf(3)] foot_ok_below[OF fr_foot[OF fr]]
    by blast
  with ty gv rd
  show "\<exists>ty v bs. type_at_path genv (FM_Typing fm' ! a) p = Some ty
            \<and> get_value_at_path (IS_Store st' ! a) p = Inr v
            \<and> mem_read (MS_Mem ms') q (gsz genv enc ty) = Some bs
            \<and> reach_blocks genv enc (MS_Mem ms') ty v bs \<subseteq> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
    by blast
qed

(* Every piece after the exit is a piece of the body's end, unchanged. *)
lemma sx_piece:
  assumes t: "t \<in> wr_tags fmc str"
  shows "t \<in> wr_tags fm' st'" and "piece fmc str ms2 t = piece fm' st' ms' t"
proof -
  have both: "t \<in> wr_tags fm' st' \<and> piece fmc str ms2 t = piece fm' st' ms' t"
  proof (cases t)
    case (WT_Cell a)
    from t WT_Cell have own: "a \<in> fm_own fmc str" by simp
    from fm_ownD[OF own] have a: "a < n" and am: "a \<in> FM_Mut fm'" and sb: "FM_StoreBase fm' \<le> a"
      by (simp_all add: sx_fmc sx_str)
    note al = mut_plain[OF fr_owned[OF fr'] am]
    have "a \<in> fm_own fm' st'" unfolding fm_own_def using sb am sx_len(2)[OF a] by simp
    then show ?thesis unfolding WT_Cell by (simp add: sx_cell_range[OF a] sx_cell_reach[OF a al])
  next
    case (WT_Target a p q)
    from t WT_Target have tg: "(a, p, q) \<in> FM_Wr fm'" by (simp add: sx_fmc)
    note a = sx_target(1)[OF tg]
    from sx_target(3)[OF tg] obtain ty v bs where ty: "type_at_path genv (FM_Typing fm' ! a) p = Some ty"
      and gv: "get_value_at_path (IS_Store st' ! a) p = Inr v"
      and rd: "mem_read (MS_Mem ms') q (gsz genv enc ty) = Some bs"
      and reach: "reach_blocks genv enc (MS_Mem ms') ty v bs \<subseteq> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}"
      by (elim exE conjE)
    have rd2: "mem_read (MS_Mem ms2) q (gsz genv enc ty) = Some bs"
      using mem_read_agree_in[OF sx_agree sx_target(2)[OF tg]] rd by simp
    have rb: "reach_blocks genv enc (MS_Mem ms2) ty v bs = reach_blocks genv enc (MS_Mem ms') ty v bs"
      by (rule reach_blocks_agree[OF blocks_agree_subset[OF mem_agree_blocks[OF sx_agree] reach]])
    have wr: "wr_reach (MS_Mem ms2) ty v bs = wr_reach (MS_Mem ms') ty v bs"
      unfolding wr_reach_def rb ..
    have p1: "piece fm' st' ms' (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms') ty v bs)"
      using ty gv rd by (simp add: piece_def)
    have p2: "piece fmc str ms2 (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms2) ty v bs)"
      using ty gv rd2 by (simp add: piece_def sx_cellf[OF a] sx_store[OF a])
    show ?thesis unfolding WT_Target p1 p2 wr using tg by simp
  qed
  show "t \<in> wr_tags fm' st'" using both by blast
  show "piece fmc str ms2 t = piece fm' st' ms' t" using both by blast
qed

lemma sx_R_sub: "frame_R fmc str ms2 \<subseteq> frame_R fm' st' ms'"
proof
  fix rg assume "rg \<in> frame_R fmc str ms2"
  then obtain t X where t: "t \<in> wr_tags fmc str" and pc: "piece fmc str ms2 t = Some (rg, X)"
    by (rule frame_R_E)
  show "rg \<in> frame_R fm' st' ms'"
    by (rule frame_R_I[OF sx_piece(1)[OF t] pc[unfolded sx_piece(2)[OF t]]])
qed

lemma sx_X_sub: "frame_X fmc str ms2 \<subseteq> frame_X fm' st' ms'"
proof
  fix b assume "b \<in> frame_X fmc str ms2"
  then obtain t rg X where t: "t \<in> wr_tags fmc str" and pc: "piece fmc str ms2 t = Some (rg, X)" and b: "b \<in> X"
    by (rule frame_X_E)
  from frame_X_I[OF sx_piece(1)[OF t] pc[unfolded sx_piece(2)[OF t]]] b
  show "b \<in> frame_X fm' st' ms'" by blast
qed


section \<open>The statement invariant after the exit\<close>

lemma sx_own:
  assumes "a \<in> fm_own fm st"
  shows "a \<in> fm_own fmc str"
proof -
  note ow = fm_ownD[OF assms]
  have a: "a < n" using ow(2) ndef by simp
  show ?thesis
    unfolding fm_own_def using ow(1) a fmk_mut[OF fk a] ow(3)
    by (simp add: sx_fmc sx_str fmk_store_base[OF fk])
qed

lemma sx_env_wr: "env_wr fmc str"
proof -
  note E = si_env[OF si, unfolded env_wr_def]
  have c: "a \<notin> FM_Mut fmc"
    if l: "fmlookup (IS_Locals st) x = Some a" and cl: "x |\<in>| IS_ConstLocals st" for x a
  proof -
    have "a \<notin> FM_Mut fm" by (rule E[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF l cl])
    moreover have "a < n"
      using var_loc_cell_bound[OF fr_matches[OF fr], of x a "[]"] l by (simp add: var_loc_def ndef)
    ultimately show ?thesis using fmk_mut[OF fk] by (simp add: sx_fmc)
  qed
  show ?thesis
    using E[THEN conjunct1] E[THEN conjunct2, THEN conjunct1] sx_own c
      E[THEN conjunct2, THEN conjunct2, THEN conjunct2]
    unfolding env_wr_def sx_str sx_fmc fmk_wr[OF fk] by blast
qed

lemma sx_targets_ok: "targets_ok fmc str"
proof (rule se_targets_okI)
  fix a p q assume "(a, p, q) \<in> FM_Wr fmc"
  then have t: "(a, p, q) \<in> FM_Wr fm'" by (simp add: sx_fmc)
  note a = sx_target(1)[OF t]
  note tk = si_targets[OF si']
  show "a < FM_StoreBase fmc \<and> a \<in> FM_Mut fmc \<and> ptr_in {..<FM_Base fmc} q
        \<and> (\<exists>ty v. type_at_path genv (FM_Typing fmc ! a) p = Some ty
              \<and> (is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy))
              \<and> get_value_at_path (IS_Store str ! a) p = Inr v)"
    unfolding sx_cellf[OF a] sx_store[OF a] sx_fmc
    using se_tg_base[OF tk t] se_tg_mut[OF tk t] se_tg_ptr[OF tk t] se_tg_path[OF tk t] a by blast
next
  fix a p q p' q' assume "(a, p, q) \<in> FM_Wr fmc" and "(a, p', q') \<in> FM_Wr fmc" and ne: "(p, q) \<noteq> (p', q')"
  then have t: "(a, p, q) \<in> FM_Wr fm'" and t': "(a, p', q') \<in> FM_Wr fm'" by (simp_all add: sx_fmc)
  show "\<not> lvalues_alias (a, p) (a, p')" by (rule se_tg_alias[OF si_targets[OF si'] t t' ne])
qed

lemma sx_pieces_ok: "pieces_ok fmc str ms2"
proof (rule se_pieces_okI)
  fix t rg X assume t: "t \<in> wr_tags fmc str" and pc: "piece fmc str ms2 t = Some (rg, X)"
  note t' = sx_piece(1)[OF t] and pc' = pc[unfolded sx_piece(2)[OF t]]
  have "\<not> ptr_in (frame_X fmc str ms2) (fst rg)"
    using se_pc_out[OF si_pieces[OF si'] t' pc'] ptr_in_mono[OF _ sx_X_sub] by blast
  with se_pc_heap[OF si_pieces[OF si'] t' pc']
  show "X \<subseteq> FM_Heap fmc \<and> \<not> ptr_in (frame_X fmc str ms2) (fst rg)" by (simp add: sx_fmc)
next
  fix t1 t2 rg1 X1 rg2 X2
  assume t1: "t1 \<in> wr_tags fmc str" and t2: "t2 \<in> wr_tags fmc str" and ne: "t1 \<noteq> t2"
    and pc1: "piece fmc str ms2 t1 = Some (rg1, X1)" and pc2: "piece fmc str ms2 t2 = Some (rg2, X2)"
  show "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}"
    by (rule se_pc_apart[OF si_pieces[OF si'] sx_piece(1)[OF t1] sx_piece(1)[OF t2] ne
          pc1[unfolded sx_piece(2)[OF t1]] pc2[unfolded sx_piece(2)[OF t2]]])
qed

(* A protected cell stays protected: the write set has not grown. *)
lemma sx_prot:
  assumes pr: "prot_ok fm' st' ms' ty v r"
    and rg: "cell_ranges (MS_Mem ms2) ty v r = cell_ranges (MS_Mem ms') ty v r"
    and rc: "cell_reach genv enc (MS_Mem ms2) ty v r = cell_reach genv enc (MS_Mem ms') ty v r"
  shows "prot_ok fmc str ms2 ty v r"
  using pr[unfolded prot_ok_def] sx_R_sub sx_X_sub unfolding prot_ok_def rg rc by blast

lemma sx_share_ok: "share_ok fmc str ms2"
  unfolding share_ok_def
proof (intro conjI allI impI)
  fix c assume c0: "c < length (IS_Store str)" and nm0: "c \<notin> FM_Mut fmc" and al0: "FM_Alias fmc c = None"
  from c0 have c: "c < n" by (simp add: sx_str)
  from nm0 c have nm: "c \<notin> FM_Mut fm'" by (simp add: sx_fmc)
  from al0 have al: "FM_Alias fm' c = None" by (simp add: sx_fmc)
  have pr: "prot_ok fm' st' ms' (FM_Typing fm' ! c) (IS_Store st' ! c) (FM_Regions fm' ! c)"
    using si_share[OF si'] sx_len(2)[OF c] nm al unfolding share_ok_def by blast
  show "prot_ok fmc str ms2 (FM_Typing fmc ! c) (IS_Store str ! c) (FM_Regions fmc ! c)"
    unfolding sx_cellf[OF c] sx_store[OF c]
    by (rule sx_prot[OF pr sx_cell_ranges[OF c al, unfolded sx_cellf[OF c] sx_store[OF c]]
          sx_cell_reach[OF c al, unfolded sx_cellf[OF c] sx_store[OF c]]])
next
  fix g v ty assume g0: "fmlookup (IS_Globals str) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
  from g0 have g: "fmlookup (IS_Globals st') g = Some v" by (simp add: sx_str)
  have pr: "prot_ok fm' st' ms' ty v (FM_GRegion fm' g)"
    using si_share[OF si'] g ty unfolding share_ok_def by blast
  show "prot_ok fmc str ms2 ty v (FM_GRegion fmc g)"
    unfolding sx_fmc by (rule sx_prot[OF pr sx_global_ranges[OF g ty] sx_global_reach[OF g ty]])
qed

(* The stack list of the entry comes back: its blocks are older than the
   scope and are no heap blocks. *)
lemma sx_stack:
  assumes "b \<in> set (MS_Stack ms)"
  shows "b < MM_Next (MS_Mem ms)" and "b \<notin> FM_Heap fm'"
proof -
  from si_stack[OF si] assms show lt: "b < MM_Next (MS_Mem ms)" by blast
  from si_stack[OF si] assms have nh: "b \<notin> FM_Heap fm" by blast
  show "b \<notin> FM_Heap fm'"
  proof
    assume "b \<in> FM_Heap fm'"
    with hp have "b \<in> FM_Heap fm \<or> b \<in> new_blocks ms ms'" by blast
    with lt nh show False by (auto simp: new_blocks_def)
  qed
qed

lemma sx_ret_range: "ret_range cg fmc str = ret_range cg fm st"
  by (rule ret_range_cong) (simp_all add: sx_fmc fmk_ret[OF fk] sx_str)

(* What the variables say stays true: a state that the new write set allows
   after the exit is one that the write set of the entry allows from the
   entry state. *)
lemma sx_aux_stable: "aux_stable cg fmc str ms2"
  unfolding aux_stable_def sx_ret_range
proof (intro allI impI)
  fix ms3 assume e: "ext_frame (frame_R fmc str ms2 \<union> ret_range cg fm st) (frame_X fmc str ms2) ms2 ms3"
  have wl': "wr_le ms (frame_R fmc str ms2 \<union> ret_range cg fm st) (frame_X fmc str ms2)
                      (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms)"
    by (rule wr_le_Un[OF wr_le_mono[OF wl sx_R_sub sx_X_sub]])
  have stk: "\<forall>b \<in> set (MS_Stack ms2). b \<notin> frame_X fmc str ms2"
    unfolding stk2 using sx_stack(2) sx_X_sub frame_X_heap[OF si'] by blast
  have e3: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms3"
    by (rule ext_frame_trans[OF ef2 e wl' stk fr_mem_wf[OF fr]])
  note ar = aux_stableD(1)[OF si e3]
  show "aux_rel cg fmc str ms2 ms3"
  proof (rule aux_relI)
    show "vars_rel cg fmc str ms3" by (rule sx_vars[OF ar_vars[OF ar]])
    show "sizes_rel cg fmc str ms3" by (rule sx_sizes[OF ar_sizes[OF ar]])
    show "ptrs_rel cg fmc str ms2 ms3"
    proof (rule ptrs_rel_transfer[OF ptrs_rel_rebase[OF ar_ptrs[OF sx_aux2] ar_ptrs[OF ar]] sx_foot])
      fix x rep a loc assume lk: "fmlookup (CG_Vars cg) x = Some rep" and vl: "var_loc str x = Some loc"
      have vl0: "var_loc st x = Some loc" using vl unfolding sx_var_loc .
      show "fmlookup (CG_Vars cg) x = Some rep \<and> var_loc st x = Some loc
            \<and> loc_root fm loc = loc_root fmc loc"
        using lk vl0 sx_loc_root[OF vl0] by simp
    qed (simp_all add: sx_str)
    show "\<exists>r. FM_Ret fmc = Some r \<and> var_holds (FM_Foot fmc) ms3 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      if "CG_Ret cg = RK_Buf"
      unfolding sx_fmc fmk_ret[OF fk]
      using ar_ret[OF ar that] var_holds_mono[OF _ fmk_foot[OF fk]] by blast
  next
    fix a p q assume "(a, p, q) \<in> FM_Wr fmc"
    then have t': "(a, p, q) \<in> FM_Wr fm'" and t: "(a, p, q) \<in> FM_Wr fm" by (simp_all add: sx_fmc fmk_wr[OF fk])
    note a = sx_target(1)[OF t']
    have "place_of (FM_Foot fm') genv enc (MS_Mem ms3) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
      by (rule place_of_mono[OF ar_place[OF ar t] fmk_foot[OF fk]])
    then show "place_of (FM_Foot fmc) genv enc (MS_Mem ms3) (FM_Typing fmc ! a) (region_ptr (FM_Regions fmc ! a)) p q"
      by (simp add: sx_cellf[OF a] sx_fmc fmk_typing[OF fk a] fmk_regions[OF fk a])
  next
    fix a p q ty assume "(a, p, q) \<in> FM_Wr fmc" and ty0: "type_at_path genv (FM_Typing fmc ! a) p = Some ty"
      and ic: "\<not> is_complete_type ty"
    then have t': "(a, p, q) \<in> FM_Wr fm'" and t: "(a, p, q) \<in> FM_Wr fm" by (simp_all add: sx_fmc fmk_wr[OF fk])
    note a = sx_target(1)[OF t']
    from ty0 have ty: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
      by (simp add: sx_cellf[OF a] fmk_typing[OF fk a])
    show "mem_read (MS_Mem ms3) q (gsz genv enc ty) = mem_read (MS_Mem ms2) q (gsz genv enc ty)"
      using ar_read[OF ar t ty ic] ar_read[OF sx_aux2 t ty ic] by simp
  qed
qed

lemma sx_ret_ty: "ity st' (TE_ReturnType (CG_TyEnv cg')) = ity str (TE_ReturnType (CG_TyEnv cg))"
  by (simp add: rt sx_str sx_tyargs)

lemma sx_ret_buf: "ret_buf_ok cg fmc str ms2"
proof (rule ret_buf_okI)
  show "\<forall>r. FM_Ret fmc = Some r \<longrightarrow> fst r < FM_Base fmc \<and> fst r \<notin> FM_Foot fmc"
    using ret_buf_ok_out[OF si_ret[OF si']] by (simp add: sx_fmc)
next
  assume "CG_Ret cg = RK_Buf"
  then have rkb: "CG_Ret cg' = RK_Buf" using rk by simp
  let ?n = "gsz genv enc (ity str (TE_ReturnType (CG_TyEnv cg)))"
  from ret_buf_okD[OF si_ret[OF si'] rkb, unfolded sx_ret_ty] obtain r where
    r: "FM_Ret fm' = Some r" and rb: "fst r < FM_Base fm'" and rh: "fst r \<notin> FM_Heap fm'"
    and rf: "fst r \<notin> FM_Foot fm'"
    and ok: "ptr_range_ok (MS_Mem ms') (region_ptr r) ?n"
    by (elim exE conjE)
  have rin: "fst r \<in> FM_Heap fm' \<union> {..<MM_Next (MS_Mem ms)}" using rb sx_base by auto
  have r': "FM_Ret fmc = Some r" and rb': "fst r < FM_Base fmc" and rh': "fst r \<notin> FM_Heap fmc"
    and rf': "fst r \<notin> FM_Foot fmc"
    using r rb rh rf by (simp_all add: sx_fmc)
  have ok': "ptr_range_ok (MS_Mem ms2) (region_ptr r) ?n"
    using ok blocks_agree_range_ok[OF mem_agree_blocks[OF sx_agree] rin] by (simp add: region_ptr_def)
  show "\<exists>r. FM_Ret fmc = Some r \<and> fst r < FM_Base fmc \<and> fst r \<notin> FM_Heap fmc \<and> fst r \<notin> FM_Foot fmc
          \<and> ptr_range_ok (MS_Mem ms2) (region_ptr r) ?n"
    using r' rb' rh' rf' ok' by (intro exI[of _ r] conjI)
qed

(* The kept paths are in cells older than the frame, which the exit keeps. *)
lemma sx_keep: "keep_ok fmc str"
proof (rule keep_ok_cong[OF si_keep[OF si']])
  show "FM_Keep fmc = FM_Keep fm'" by (simp add: fmc)
  show "FM_Wr fmc = FM_Wr fm'" by (simp add: sx_fmc)
  show "FM_StoreBase fmc = FM_StoreBase fm'" by (simp add: sx_fmc)
  fix a assume "a < FM_StoreBase fm'"
  then have "a < n" using si_store_base[OF si] unfolding fmk_store_base[OF fk] ndef by simp
  then show "IS_Store str ! a = IS_Store st' ! a" by (rule sx_store)
qed

(* The pointers of the variables of the entry: they held the same pointers
   all along, and the write set after the exit is inside that of the entry
   up to new blocks. *)
lemma sx_ro:
  assumes "var_loc st x = Some loc"
  shows "ro_loc fmc loc = ro_loc fm loc"
proof (cases loc)
  case (CL_Cell a path)
  have a: "a < n" unfolding ndef by (rule var_loc_cell_bound[OF fr_matches[OF fr] assms[unfolded CL_Cell]])
  show ?thesis unfolding CL_Cell using a fk[unfolded fm_kept_def] by (simp add: sx_fmc)
next
  case (CL_Global g)
  show ?thesis unfolding CL_Global by simp
qed

lemma sx_apart: "ptrs_apart cg fmc str ms2"
proof (rule ptrs_apart_step[where N = "{}" and RR = "ret_range cg fm st", OF si_apart[OF si] ar_ptrs[OF sx_aux2] ef2 _
          fr_foot[OF fr, unfolded foot_ok_def, THEN conjunct1] wr_le_mono[OF wl sx_R_sub sx_X_sub] sx_foot sx_str(4)])
  fix p k b off assume "(p, k) \<in> ret_range cg fm st" and "p = MP_Addr b off"
  then show "b \<notin> FM_Foot fm" by (rule ret_range_out[OF si_ret[OF si]])
next
  fix x rep loc assume lk: "fmlookup (CG_Vars cg) x = Some rep" and vl: "var_loc str x = Some loc"
  have vl0: "var_loc st x = Some loc" using vl unfolding sx_var_loc .
  show "fmlookup (CG_Vars cg) x = Some rep \<and> var_loc st x = Some loc
        \<and> loc_root fm loc = loc_root fmc loc \<and> ro_loc fm loc = ro_loc fmc loc"
    using lk vl0 sx_loc_root[OF vl0] sx_ro[OF vl0] by simp
qed simp_all

lemma sx_stmt_inv: "stmt_inv cg fmc str ms2"
proof -
  have base: "FM_Base fmc \<le> MM_Next (MS_Mem ms2)" using sx_base sx_next by (simp add: sx_fmc nx2)
  have sb: "FM_StoreBase fmc \<le> length (IS_Store str)"
    using si_store_base[OF si] by (simp add: sx_fmc sx_str fmk_store_base[OF fk] ndef)
  have stack: "\<forall>b \<in> set (MS_Stack ms2). b < MM_Next (MS_Mem ms2) \<and> b \<notin> FM_Heap fmc"
    unfolding stk2 sx_fmc nx2 using sx_stack sx_next by fastforce
  show ?thesis
    unfolding stmt_inv_def
    using sx_env_wr sx_targets_ok sx_pieces_ok sx_share_ok sx_aux_stable sx_ret_buf base sb stack sx_keep
      sx_apart
    by (intro conjI)
qed

(* The value in the return buffer stays: the buffer is older than the frame. *)
lemma sx_ret_ok:
  assumes ro: "ret_ok cg' fm' st' ms' v mv"
  shows "ret_ok cg fmc str ms2 v mv"
proof (cases "CG_Ret cg")
  case (RK_Scalar cty)
  then show ?thesis using ro unfolding ret_ok_def rk by simp
next
  case RK_Unit
  then show ?thesis using ro unfolding ret_ok_def rk by simp
next
  case RK_Buf
  let ?rty = "ity str (TE_ReturnType (CG_TyEnv cg))"
  from ro[unfolded ret_ok_def rk RK_Buf]
  have "mv = None \<and> (\<exists>r bs mem0. FM_Ret fm' = Some r
          \<and> mem_read (MS_Mem ms') (region_ptr r)
                (gsz genv enc (ity st' (TE_ReturnType (CG_TyEnv cg')))) = Some bs
          \<and> rep_val genv enc hmap mem0 (ity st' (TE_ReturnType (CG_TyEnv cg'))) v bs)" by simp
  then obtain r bs mem0 where mv: "mv = None" and r: "FM_Ret fm' = Some r"
    and rd: "mem_read (MS_Mem ms') (region_ptr r) (gsz genv enc ?rty) = Some bs"
    and rv: "rep_val genv enc hmap mem0 ?rty v bs"
    unfolding sx_ret_ty by blast
  have rkb: "CG_Ret cg' = RK_Buf" using RK_Buf rk by simp
  from ret_buf_okD[OF si_ret[OF si'] rkb] obtain r' where
    r': "FM_Ret fm' = Some r'" and rb': "fst r' < FM_Base fm'"
    by (elim exE conjE)
  from r r' rb' have rb: "fst r < FM_Base fm'" by simp
  have ag: "mem_agree {fst r} (MS_Mem ms') (MS_Mem ms2)"
    by (rule mem_agree_mono[OF sx_agree]) (use rb sx_base in auto)
  have rd2: "mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc ?rty) = Some bs"
    using mem_read_agree[OF ag, of "fst r" "snd r" "gsz genv enc ?rty"] rd
    by (cases r) (simp add: region_ptr_def)
  have r2: "FM_Ret fmc = Some r" using r by (simp add: sx_fmc)
  show ?thesis
    unfolding ret_ok_def RK_Buf using mv r2 rd2 rv by auto
qed

(* Nothing is lost by the exit. A block that is live after it was live
   before it and was not on the body's stack list, so by the body's
   accounting a mutable cell reached it. That cell is not one that the exit
   drops: such a cell was made in the scope, so it is an owner, Core has
   checked that it holds no allocated value (rule L1: scope_leaks), and it
   reaches nothing. So the cell survives, and it reaches after the exit
   what it reached before. *)
lemma sx_leak:
  assumes ls: "leak_step fm st ms fm' st' ms'" and nl: "\<not> scope_leaks st st'"
  shows "leak_step fm st ms fmc str ms2"
proof (rule leak_stepI)
  fix a assume "a \<in> FM_Mut fmc" and "length (IS_Store st) \<le> a"
  then have False by (simp add: sx_fmc ndef)
  then show "a |\<in>| IS_Owned str" ..
next
  fix a assume "a |\<in>| IS_Owned st"
  then show "a |\<in>| IS_Owned str" unfolding str by simp
next
  assume t: tight
  show "acct (mut_reach fm st ms) ms (mut_reach fmc str ms2) ms2"
  proof (rule acctI)
    fix b assume l2: "fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
      and o: "fmlookup (MM_Blocks (MS_Mem ms)) b \<noteq> None \<Longrightarrow> b \<in> mut_reach fm st ms"
    from l2 lk2 have nstk: "b \<notin> set (MS_Stack ms')" and l': "fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None"
      by (auto split: if_splits)
    from acctD[OF ls_acct[OF ls t] l' o] nstk have "b \<in> mut_reach fm' st' ms'" by blast
    then obtain a where a: "a \<in> FM_Mut fm'"
      and ba: "b \<in> cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)"
      by (rule mut_reachE)
    have an: "a < n"
    proof (rule ccontr)
      assume "\<not> a < n"
      then have ge: "length (IS_Store st) \<le> a" using ndef by simp
      have ow: "a |\<in>| IS_Owned st'" by (rule ls_new[OF ls a ge])
      have lt': "a < length (IS_Store st')" by (rule mut_len[OF fr_owned[OF fr'] a])
      from nl ow ge lt' have na: "\<not> is_allocated (IS_ExternAlloc st') (IS_Store st' ! a)"
        unfolding scope_leaks_def by blast
      from mut_unalloc_reach[OF fr' a na] ba show False by simp
    qed
    have "a \<in> FM_Mut fmc" using a an by (simp add: sx_fmc)
    moreover have "b \<in> cell_reach genv enc (MS_Mem ms2) (FM_Typing fmc ! a) (IS_Store str ! a) (FM_Regions fmc ! a)"
      unfolding sx_cell_reach[OF an mut_plain[OF fr_owned[OF fr'] a]] by (rule ba)
    ultimately have "b \<in> mut_reach fmc str ms2" by (rule mut_reachI)
    then show "b \<in> set (MS_Stack ms2) \<or> b \<in> mut_reach fmc str ms2" ..
  qed
qed

end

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
proof -
  let ?n = "length (IS_Store st)"
  let ?fmc = "fm_cut fm' ?n" and ?str = "restore_scope st st'"
  from se_scope_exit_frame[OF ef fr_mem_wf[OF fr]] obtain ms2 where ex: "scope_exit ms ms' = Some ms2"
    and ef2: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
    and nx2: "MM_Next (MS_Mem ms2) = MM_Next (MS_Mem ms')"
    and lk2: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms2)) b
                 = (if b \<in> set (MS_Stack ms') then None else fmlookup (MM_Blocks (MS_Mem ms')) b)"
    and stk2: "MS_Stack ms2 = MS_Stack ms" and w2: "MS_World ms2 = MS_World ms'"
    and wf2: "mem_wf (MS_Mem ms2)"
    and lv2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
    by (elim exE conjE)
  note S = fr si ef fk hp len fr' si' wl rk rt sp refl refl refl ef2 nx2 lk2 stk2 w2 wf2
  have fr2: "frame_rel cg ?fmc ?str ms2" by (rule sx_frame_rel[OF S])
  have si2: "stmt_inv cg ?fmc ?str ms2" by (rule sx_stmt_inv[OF S])
  have fk2: "fm_kept fm ?fmc ?n" using fk unfolding fm_kept_def by simp
  have hp2: "FM_Heap ?fmc \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
    using hp by (simp add: new_blocks_def nx2)
  have wl2: "wr_le ms (frame_R ?fmc ?str ms2) (frame_X ?fmc ?str ms2) (frame_R fm st ms) (frame_X fm st ms)"
    by (rule wr_le_mono[OF wl sx_R_sub[OF S] sx_X_sub[OF S]])
  have ro2: "\<forall>v mv. ret_ok cg' fm' st' ms' v mv \<longrightarrow> ret_ok cg ?fmc ?str ms2 v mv"
    using sx_ret_ok[OF S] by blast
  from ex fr2 si2 ef2 fk2 hp2 wl2 ro2 lv2 show ?thesis by (intro exI[of _ ms2] conjI)
qed

(* And the exit loses nothing, when the body lost nothing and Core's check
   of the owners passed (sx_leak). *)
lemma leak_scope_exit:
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
    and ls: "leak_step fm st ms fm' st' ms'" and nl: "\<not> scope_leaks st st'"
    and se: "scope_exit ms ms' = Some ms2"
  shows "leak_step fm st ms (fm_cut fm' (length (IS_Store st))) (restore_scope st st') ms2"
proof -
  from se_scope_exit_frame[OF ef fr_mem_wf[OF fr]] se
  have ef2: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
    and nx2: "MM_Next (MS_Mem ms2) = MM_Next (MS_Mem ms')"
    and lk2: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms2)) b
                 = (if b \<in> set (MS_Stack ms') then None else fmlookup (MM_Blocks (MS_Mem ms')) b)"
    and stk2: "MS_Stack ms2 = MS_Stack ms" and w2: "MS_World ms2 = MS_World ms'"
    and wf2: "mem_wf (MS_Mem ms2)"
    by auto
  note S = fr si ef fk hp len fr' si' wl rk rt sp refl refl refl ef2 nx2 lk2 stk2 w2 wf2
  show ?thesis by (rule sx_leak[OF S ls nl])
qed

end

end
