theory SimStmtRel
  imports SimClaims CorePathFacts
begin

(* ========================================================================== *)
(* The simulation of statements: the frame clause, the write set and the      *)
(* statement invariant in a later state                                       *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

(* The statement cases (SimStmt*.thy) are proved against the lemmas of this
   theory and of SimStmtBind, SimStmtStore and SimStmtScope, and do not
   unfold frame_rel or stmt_inv. Here:

    - the frame clause (ext_frame) is reflexive, is what a term does (mext),
      composes when the later write set is inside the earlier one (wr_le),
      and admits a write that is covered;
    - the parts of the relation that do not read the values of the store;
    - the pieces of the write set, and what the invariant says of a target;
    - the invariant in a later state of a term (stmt_inv_mext), with the
      stack list of a nested scope (stmt_inv_stack) and in the nested
      environment (frame_rel_nested, stmt_inv_nested);
    - the composition of two stmt_posts (stmt_post_seq). *)

context codegen_sim
begin

section \<open>The frame clause\<close>

lemma ext_frameD:
  assumes "ext_frame R X ms ms'"
  shows ef_globals: "MS_Globals ms' = MS_Globals ms" and ef_vars: "vars_le ms ms'"
    and ef_next: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')"
    and ef_kept: "frame_kept R X (MS_Mem ms) (MS_Mem ms')"
    and ef_stack: "\<exists>new. MS_Stack ms' = new @ MS_Stack ms \<and> distinct new
                     \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                           \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None)"
    and ef_wf: "mem_wf (MS_Mem ms) \<Longrightarrow> mem_wf (MS_Mem ms')"
  using assms unfolding ext_frame_def by blast+

(* frame_kept with the ranges spelled out. *)
lemma frame_kept_alt:
  "frame_kept R X mem mem' \<longleftrightarrow>
     (\<forall>b data. fmlookup (MM_Blocks mem) b = Some data \<longrightarrow> b \<notin> X \<longrightarrow>
        (\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
           \<and> (\<forall>k < length data.
                 (\<forall>p n ofs. (p, n) \<in> R \<longrightarrow> p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                 \<longrightarrow> data' ! k = data ! k)))
     \<and> (\<forall>b < MM_Next mem. fmlookup (MM_Blocks mem) b = None \<longrightarrow> fmlookup (MM_Blocks mem') b = None)"
  sorry

lemma frame_kept_refl [simp]: "frame_kept R X mem mem"
  unfolding frame_kept_def by auto

lemma ext_frame_refl [simp]: "ext_frame R X ms ms"
  unfolding ext_frame_def by simp

lemma ext_frame_mono:
  assumes "ext_frame R X ms ms'" and "R \<subseteq> R'" and "X \<subseteq> X'"
  shows "ext_frame R' X' ms ms'"
  sorry

(* The statements of a term write nothing that existed. *)
lemma mext_ext_frame:
  assumes "mext ms ms'" and "mem_wf (MS_Mem ms)"
  shows "ext_frame {} {} ms ms'"
  sorry

lemma wr_le_refl [simp]: "wr_le ms R X R X"
  unfolding wr_le_def by auto

lemma wr_le_trans:
  assumes "wr_le ms R1 X1 R X" and "wr_le ms1 R2 X2 R1 X1" and "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1)"
  shows "wr_le ms R2 X2 R X"
  sorry

lemma wr_le_later:
  assumes "wr_le ms1 R' X' R X" and "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1)"
  shows "wr_le ms R' X' R X"
  sorry

lemma wr_le_mono:
  assumes "wr_le ms R' X' R X" and "R'' \<subseteq> R'" and "X'' \<subseteq> X'"
  shows "wr_le ms R'' X'' R X"
  sorry

(* The same ranges added on both sides (the return buffer). *)
lemma wr_le_Un:
  assumes "wr_le ms R' X' R X"
  shows "wr_le ms (R' \<union> E) X' (R \<union> E) X"
  sorry

(* Two frame clauses compose when the second write set is inside the first,
   up to blocks that are new since the first state; no block of the stack
   list in between is one that the second may free. *)
lemma ext_frame_trans:
  assumes "ext_frame R X ms ms1" and "ext_frame R1 X1 ms1 ms2" and "wr_le ms R1 X1 R X"
    and "\<forall>b \<in> set (MS_Stack ms1). b \<notin> X1" and "mem_wf (MS_Mem ms)"
  shows "ext_frame R X ms ms2"
  sorry

(* A write in a later state: inside the write set, or to a block that is
   new since the first state. *)
lemma ext_frame_write:
  assumes "ext_frame R X ms ms1" and "mem_wf (MS_Mem ms)"
    and "mem_write (MS_Mem ms1) (MP_Addr b off) new = Some m'"
    and "range_in (MP_Addr b off, length new) R X \<or> MM_Next (MS_Mem ms) \<le> b"
  shows "ext_frame R X ms (ms1 \<lparr> MS_Mem := m' \<rparr>)"
  sorry

(* Memory that the frame clause keeps: byte ranges in blocks outside X that
   are disjoint from the ranges of R; and whole blocks. *)
lemma ext_frame_ranges_agree:
  assumes "ext_frame R X ms ms'"
    and "\<And>p n b off. (p, n) \<in> Rs \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> X"
    and "\<And>rg rg'. rg \<in> Rs \<Longrightarrow> rg' \<in> R \<Longrightarrow> ptr_regions_disjoint rg rg'"
  shows "ranges_agree (MS_Mem ms) (MS_Mem ms') Rs"
  sorry

lemma ext_frame_blocks_agree:
  assumes "ext_frame R X ms ms'" and "S \<subseteq> {..<MM_Next (MS_Mem ms)}" and "S \<inter> X = {}"
    and "\<And>p n b off. (p, n) \<in> R \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> S"
  shows "blocks_agree (MS_Mem ms) (MS_Mem ms') S" and "mem_agree S (MS_Mem ms) (MS_Mem ms')"
  sorry

lemma fm_kept_refl [simp]: "fm_kept fm fm n"
  unfolding fm_kept_def by simp

lemma fm_kept_trans:
  assumes "fm_kept fm fm1 n" and "fm_kept fm1 fm2 n1" and "n \<le> n1"
  shows "fm_kept fm fm2 n"
  sorry


section \<open>What does not read the values of the store\<close>

(* The representations of the variables, the size parameters and the rest of
   aux_rel read the Core state only through the locations of the variables
   and the type arguments. *)
lemma vars_rel_cong:
  assumes "\<And>x. var_loc st' x = var_loc st x" and "IS_TyArgs st' = IS_TyArgs st"
  shows "vars_rel cg fm st' ms = vars_rel cg fm st ms"
  sorry

lemma sizes_rel_cong:
  assumes "IS_TyArgs st' = IS_TyArgs st"
  shows "sizes_rel cg fm st' ms = sizes_rel cg fm st ms"
  sorry

lemma aux_rel_cong:
  assumes "\<And>x. var_loc st' x = var_loc st x" and "IS_TyArgs st' = IS_TyArgs st"
  shows "aux_rel cg fm st' ms0 ms = aux_rel cg fm st ms0 ms"
  sorry

lemma var_loc_store [simp]: "var_loc (st \<lparr> IS_Store := S \<rparr>) x = var_loc st x"
  by (simp add: var_loc_def split: option.splits)

lemma ret_range_cong:
  assumes "FM_Ret fm' = FM_Ret fm" and "TE_ReturnType (CG_TyEnv cg') = TE_ReturnType (CG_TyEnv cg)"
    and "IS_TyArgs st' = IS_TyArgs st"
  shows "ret_range cg' fm' st' = ret_range cg fm st"
  unfolding ret_range_def assms ..

(* aux_rel in a state that keeps the footprint. *)
lemma aux_rel_keeps:
  assumes "aux_rel cg fm st ms0 ms1" and "keeps (FM_Foot fm) ms1 ms2"
    and "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> ptr_in (FM_Foot fm) q"
  shows "aux_rel cg fm st ms0 ms2"
  sorry

(* aux_rel does not read the stack list. *)
lemma aux_rel_stack [simp]:
  "aux_rel cg fm st (ms0 \<lparr> MS_Stack := stk \<rparr>) ms = aux_rel cg fm st ms0 ms"
  "aux_rel cg fm st ms0 (ms \<lparr> MS_Stack := stk \<rparr>) = aux_rel cg fm st ms0 ms"
  sorry


section \<open>The pieces of the write set\<close>

lemma piece_cell [simp]:
  "piece fm st ms (WT_Cell a)
   = Some (cell_range fm a, cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a))"
  by (simp add: piece_def)

lemma frame_R_I: "t \<in> wr_tags fm st \<Longrightarrow> piece fm st ms t = Some (rg, X) \<Longrightarrow> rg \<in> frame_R fm st ms"
  unfolding frame_R_def by blast

lemma frame_X_I: "t \<in> wr_tags fm st \<Longrightarrow> piece fm st ms t = Some (rg, X) \<Longrightarrow> X \<subseteq> frame_X fm st ms"
  unfolding frame_X_def by blast

lemma frame_R_E:
  assumes "rg \<in> frame_R fm st ms"
  obtains t X where "t \<in> wr_tags fm st" and "piece fm st ms t = Some (rg, X)"
  using assms unfolding frame_R_def by blast

lemma frame_X_E:
  assumes "b \<in> frame_X fm st ms"
  obtains t rg X where "t \<in> wr_tags fm st" and "piece fm st ms t = Some (rg, X)" and "b \<in> X"
  using assms unfolding frame_X_def by blast

lemma wr_tags_cell [simp]: "WT_Cell a \<in> wr_tags fm st \<longleftrightarrow> a \<in> fm_own fm st"
  unfolding wr_tags_def by auto

lemma wr_tags_target [simp]: "WT_Target a p q \<in> wr_tags fm st \<longleftrightarrow> (a, p, q) \<in> FM_Wr fm"
  unfolding wr_tags_def by auto

(* The frame's own cells are mutable cells with bytes of their own. *)
lemma fm_ownD:
  assumes "a \<in> fm_own fm st"
  shows "FM_StoreBase fm \<le> a" and "a < length (IS_Store st)" and "a \<in> FM_Mut fm"
  using assms unfolding fm_own_def by blast+

(* What the relation and the invariant say of a target: it is a location in
   a mutable cell of a caller; the recorded pointer is a place of its path,
   older than the frame and in the footprint; the bytes there represent the
   value at the path; and it is a piece. *)
lemma target_facts:
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and t: "(a, p, q) \<in> FM_Wr fm"
  shows "a < FM_StoreBase fm" and "a < length (IS_Store st)" and "a \<in> FM_Mut fm" and "FM_Alias fm a = None"
    and "ptr_in {..<FM_Base fm} q" and "ptr_in (FM_Foot fm) q"
    and "place_of (FM_Foot fm) genv enc (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and "\<exists>ty v bs. type_at_path genv (FM_Typing fm ! a) p = Some ty
            \<and> (is_complete_type ty
                \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy))
            \<and> get_value_at_path (IS_Store st ! a) p = Inr v
            \<and> mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs
            \<and> rep_val genv enc hmap (MS_Mem ms) ty v bs
            \<and> reach_blocks genv enc (MS_Mem ms) ty v bs
                \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<union> FM_Foot fm
            \<and> piece fm st ms (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms) ty v bs)"
  sorry

(* Every piece is in the footprint: the block of its range, and what it
   reaches. What the pieces reach is heap blocks. *)
lemma piece_foot:
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and t: "t \<in> wr_tags fm st" and pc: "piece fm st ms t = Some (rg, X)"
  shows "X \<subseteq> FM_Foot fm" and "\<And>b off. fst rg = MP_Addr b off \<Longrightarrow> b \<in> FM_Foot fm"
  sorry

lemma frame_X_heap: "stmt_inv cg fm st ms \<Longrightarrow> frame_X fm st ms \<subseteq> FM_Heap fm"
  sorry

lemma frame_X_foot:
  "frame_rel cg fm st ms \<Longrightarrow> stmt_inv cg fm st ms \<Longrightarrow> frame_X fm st ms \<subseteq> FM_Foot fm"
  sorry

lemma frame_R_foot:
  assumes "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "(MP_Addr b off, n) \<in> frame_R fm st ms"
  shows "b \<in> FM_Foot fm"
  sorry

(* No block of the stack list is in the write set. *)
lemma stack_not_frame_X:
  "stmt_inv cg fm st ms \<Longrightarrow> \<forall>b \<in> set (MS_Stack ms). b \<notin> frame_X fm st ms"
  sorry


section \<open>The invariant in a later state\<close>

(* The statements of a term leave the pieces, hence the write set, as they
   were. *)
lemma piece_mext:
  assumes "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "mext ms ms'" and "t \<in> wr_tags fm st"
  shows "piece fm st ms' t = piece fm st ms t"
  sorry

lemma frame_wr_mext:
  assumes "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "mext ms ms'"
  shows "frame_R fm st ms' = frame_R fm st ms" and "frame_X fm st ms' = frame_X fm st ms"
  sorry

(* And the invariant holds after them. *)
lemma stmt_inv_mext:
  assumes "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "mext ms ms'"
  shows "stmt_inv cg fm st ms'"
  sorry

(* The invariant does not read the stack list, except to say that it has no
   heap block: so it holds at the start of a nested scope, whose list is
   empty. *)
lemma piece_stack [simp]: "piece fm st (ms \<lparr> MS_Stack := stk \<rparr>) t = piece fm st ms t"
  sorry

lemma frame_wr_stack [simp]:
  "frame_R fm st (ms \<lparr> MS_Stack := stk \<rparr>) = frame_R fm st ms"
  "frame_X fm st (ms \<lparr> MS_Stack := stk \<rparr>) = frame_X fm st ms"
  sorry

lemma stmt_inv_stack:
  assumes "stmt_inv cg fm st ms"
  shows "stmt_inv cg fm st (ms \<lparr> MS_Stack := [] \<rparr>)"
  sorry

(* The nested environment (cg_nested) differs in the proof-top-level flag
   of the typing context only. *)
lemma frame_rel_nested [simp]: "frame_rel (cg_nested cg) fm st ms = frame_rel cg fm st ms"
  sorry

lemma ret_range_nested [simp]: "ret_range (cg_nested cg) fm st = ret_range cg fm st"
  sorry

lemma stmt_inv_nested [simp]: "stmt_inv (cg_nested cg) fm st ms = stmt_inv cg fm st ms"
  sorry

(* What the frame's variables say, in a state that the frame clause allows:
   the unfolding of aux_stable that the cases use. *)
lemma aux_stableD:
  assumes "stmt_inv cg fm st ms"
    and "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms'"
  shows "aux_rel cg fm st ms ms'" and "vars_rel cg fm st ms'" and "sizes_rel cg fm st ms'"
  sorry


section \<open>Two statements\<close>

(* The conclusion of a statement followed by the conclusion of what comes
   after it, from the state that the statement left. *)
lemma stmt_post_seq:
  fixes st st1 :: "'w InterpState" and ms ms1 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and run1: "runs ctx ms S1 ms1 MO_Normal"
    and ef1: "ext_frame (frame_R fm st ms \<union> ret_range cg1 fm st) (frame_X fm st ms) ms ms1"
    and fk1: "fm_kept fm fm1 (length (IS_Store st))"
    and hp1: "FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ms1"
    and len1: "length (IS_Store st) \<le> length (IS_Store st1)"
    and fr1: "frame_rel cg1 fm1 st1 ms1" and si1: "stmt_inv cg1 fm1 st1 ms1"
    and wl1: "wr_le ms (frame_R fm1 st1 ms1) (frame_X fm1 st1 ms1) (frame_R fm st ms) (frame_X fm st ms)"
    and rr: "TE_ReturnType (CG_TyEnv cg2) = TE_ReturnType (CG_TyEnv cg1)" and ta: "IS_TyArgs st1 = IS_TyArgs st"
    and post2: "stmt_post cg2 s' fm1 st1 ms1 S2 res"
  shows "stmt_post cg2 s' fm st ms (S1 @ S2) res"
  sorry

end

end
