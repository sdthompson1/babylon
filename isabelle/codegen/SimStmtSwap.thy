theory SimStmtSwap
  imports SimStmtAssign SimStmtSwapFrame SimPlaceSame SimTermLet
begin

(* ========================================================================== *)
(* The simulation of statements: swap                                         *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* `swap lv1, lv2`. Core resolves both lvalues in the state before the
   swap, reads the two values, and updates the first location with the
   second value and then, in the store that results, the second location
   with the first value (perform_swap). The generated code is

       S1; addr1 = a1;  S2; addr2 = a2;  decl tmp;
       tmp = *addr1;  *addr1 = *addr2;  *addr2 = tmp;

   with loads and stores for a scalar type and three copies otherwise.
   Everything up to and including the first of the three moves writes new
   blocks only (the two pointer variables and the temporary), so it is an
   extension of the start state in which the relation and the invariant
   still hold, and in which the two places found by the two address
   computations are still places of the two paths. The other two moves are
   the two writes of frame_swap (SimStmtSwapFrame.thy) when the two
   locations are apart. When they are not, they are in one cell at paths
   that differ in casts only (genv_same_type_paths), the two places are
   one place or have no bytes (same_place, SimPlaceSame.thy), and neither
   the store nor the memory changes. *)

context codegen_sim
begin

section \<open>Helpers\<close>

(* Writing what is there changes nothing. *)
lemma mem_write_same:
  assumes "mem_read mem p n = Some bs"
  shows "mem_write mem p bs = Some mem"
proof -
  from assms obtain b off blk where p: "p = MP_Addr b off"
    and lk: "fmlookup (MM_Blocks mem) b = Some blk" and le: "off + n \<le> length blk"
    and bs: "bs = take n (drop off blk)"
    by (auto simp: mem_read_def split: MPtr.splits option.splits if_splits)
  have len: "length bs = n" using bs le by simp
  have "take n (drop off blk) @ drop (off + n) blk = drop off blk"
    by (metis add.commute append_take_drop_id drop_drop)
  then have e: "take off blk @ take n (drop off blk) @ drop (off + n) blk = blk" by simp
  have fe: "fmupd b blk (MM_Blocks mem) = MM_Blocks mem" by (rule fmap_ext) (use lk in auto)
  have "mem_write mem (MP_Addr b off) bs = Some (mem \<lparr> MM_Blocks := fmupd b blk (MM_Blocks mem) \<rparr>)"
    unfolding mem_write_def using lk le len e bs by simp
  then show ?thesis unfolding p fe by simp
qed

lemma stmt_szok_Swap:
  assumes "stmt_szok cg st (CoreStmt_Swap g lhs rhs)"
  shows "term_szok cg st lhs" and "term_szok cg st rhs"
  using assms unfolding stmt_szok_def term_all_def term_tys_all_def by (auto split: option.splits)

(* A place found in one state is a place in every later state: the walk
   reads only blocks that existed. *)
lemma lv_place_later:
  fixes ms1 ms2 :: "'w MState"
  assumes lp: "lv_place G fm ms1 adr path q" and mx: "mext ms1 ms2"
    and G: "G \<subseteq> {..<MM_Next (MS_Mem ms1)}"
  shows "lv_place UNIV fm ms2 adr path q"
proof -
  have ag: "mem_agree G (MS_Mem ms1) (MS_Mem ms2)" by (rule keeps_agree[OF mext_keeps[OF mx G]])
  have "lv_place G fm ms2 adr path q"
    using place_of_agree[OF ag lp[unfolded lv_place_def]] unfolding lv_place_def .
  then show ?thesis by (rule lv_place_mono) simp
qed

(* The size expression of a type, in a state in which the size parameters
   hold the sizes (the relation need not hold there: the state between the
   two writes of a swap). *)
lemma eval_cg_size_sizes:
  fixes st :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and sr: "sizes_rel cg fm st ms'"
  shows "eval_expr enc ms' (cg_size cg ty) = Some (MV_U64 (int (gsz genv enc (ity st ty))))"
proof -
  have sf: "size_fits (CG_TyEnv cg) (enc_ptr_size enc) (asz st) ty"
    using szk unfolding szok_def same_tables_size_fits[OF fr_tables[OF fr]] .
  have tv: "tv_eval enc ms' size_tv (asz st) ty"
    unfolding tv_eval_def size_tv_def
  proof
    fix T assume T: "T \<in> type_tyvars ty"
    have "T |\<in>| TE_TypeVars (CG_TyEnv cg)" using is_well_kinded_type_tyvars_subset[OF wk] T by blast
    then have "var_holds (FM_Foot fm) ms' (size_param T) CTy_U64 (MV_U64 (int (asz st T)))"
      using sr unfolding sizes_rel_def by blast
    then show "eval_expr enc ms' (ME_Var (size_param T)) = Some (MV_U64 (int (asz st T)))"
      by (rule var_holds_eval(1))
  qed
  have "eval_expr enc ms' (size_expr (CG_TyEnv cg) size_tv ty)
        = Some (MV_U64 (int (type_size (CG_TyEnv cg) (enc_ptr_size enc) (asz st) ty)))"
    by (rule size_expr_eval[OF venc sf tv])
  then show ?thesis by (simp only: cg_size_def size_of_def gsz_ity fr_type_size[OF fr])
qed


section \<open>Two locations that are one\<close>

(* The two writes of a swap of two locations in one cell whose paths
   differ in casts only: the two values are one value, the two places are
   one place (or the type has no bytes), and nothing changes. *)
lemma frame_swap_same:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and ad1: "a1 < length (IS_Store st)"
    and wl1: "a1 \<in> fm_own fm st \<or> (\<exists>p q0 rest. (a1, p, q0) \<in> FM_Wr fm \<and> p1 = p @ rest)"
    and pl1: "lv_place G1 fm ms a1 p1 (MP_Addr ba offa)"
    and tp1: "type_at_path genv (FM_Typing fm ! a1) p1 = Some ty'"
    and go1: "get_value_at_path (IS_Store st ! a1) p1 = Inr va"
    and rda: "mem_read (MS_Mem ms) (MP_Addr ba offa) (gsz genv enc ty') = Some Ba"
    and pl2: "lv_place G2 fm ms a1 p2 (MP_Addr bb offb)"
    and tp2: "type_at_path genv (FM_Typing fm ! a1) p2 = Some ty'"
    and go2: "get_value_at_path (IS_Store st ! a1) p2 = Inr vb"
    and rdb: "mem_read (MS_Mem ms) (MP_Addr bb offb) (gsz genv enc ty') = Some Bb"
    and cty: "is_complete_type ty'"
    and se: "strip_casts p1 = strip_casts p2"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and u1: "update_value_at_path (IS_Store st ! a1) p1 vb = Inr u"
    and u2: "update_value_at_path ((IS_Store st)[a1 := u] ! a1) p2 va = Inr w"
  shows "(IS_Store st)[a1 := u, a1 := w] = IS_Store st" and "mem2 = MS_Mem ms"
proof -
  let ?T = "FM_Typing fm ! a1" and ?r = "FM_Regions fm ! a1" and ?v = "IS_Store st ! a1"
  have mut: "a1 \<in> FM_Mut fm" using wl1 fm_ownD(3) target_facts(3)[OF fr si] by blast
  note plain = mut_plain[OF fr_owned[OF fr] mut]
  from pl1 have po1: "place_of G1 genv enc (MS_Mem ms) ?T (region_ptr ?r) p1 (MP_Addr ba offa)"
    by (simp add: lv_place_plain[OF plain])
  from pl2 have po2: "place_of G2 genv enc (MS_Mem ms) ?T (region_ptr ?r) p2 (MP_Addr bb offb)"
    by (simp add: lv_place_plain[OF plain])
  from cell_rep_bytes[OF cells_rep_cell[OF fr_cells[OF fr] ad1 plain]] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr ?r) (gsz genv enc ?T) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) ?T ?v bsc" by blast
  have vt: "value_has_type genv ?v ?T" by (rule cell_typed[OF fr ad1])
  \<comment> \<open>the Core state\<close>
  have vv: "va = vb" by (rule same_path_value[OF vt tp1 tp2 go1 go2 se])
  have "update_value_at_path ?v p1 vb = Inr ?v" unfolding vv[symmetric] by (rule update_self[OF go1])
  with u1 have u: "u = ?v" by simp
  have "update_value_at_path ?v p2 va = Inr ?v" unfolding vv by (rule update_self[OF go2])
  moreover have "(IS_Store st)[a1 := u] ! a1 = ?v" unfolding u by simp
  ultimately have w: "w = ?v" using u2 by simp
  show "(IS_Store st)[a1 := u, a1 := w] = IS_Store st" unfolding u w by simp
  \<comment> \<open>the memory\<close>
  from same_place[OF rdc repc po1 po2 tp1 tp2 go1 go2 se cty]
  show "mem2 = MS_Mem ms"
  proof
    assume e: "MP_Addr ba offa = MP_Addr bb offb"
    from rda rdb e have bb: "Bb = Ba" by simp
    have "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some (MS_Mem ms)"
      unfolding bb by (rule mem_write_same[OF rda])
    with wr1 have m1: "mem1 = MS_Mem ms" by simp
    have "mem_write (MS_Mem ms) (MP_Addr bb offb) Ba = Some (MS_Mem ms)"
      unfolding bb[symmetric] by (rule mem_write_same[OF rdb])
    with wr2 m1 show ?thesis by simp
  next
    assume z: "gsz genv enc ty' = 0"
    have a: "Ba = []" using mem_read_length[OF rda] z by simp
    have b: "Bb = []" using mem_read_length[OF rdb] z by simp
    have "mem1 = MS_Mem ms" by (rule write_empty[OF wr1[unfolded b]])
    moreover have "mem2 = mem1" by (rule write_empty[OF wr2[unfolded a]])
    ultimately show ?thesis by simp
  qed
qed

(* The state after the two writes of a swap of two writable locations of
   one complete type, whatever the two locations are. *)
theorem frame_swap_any:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and ad1: "a1 < length (IS_Store st)"
    and wl1: "a1 \<in> fm_own fm st \<or> (\<exists>p q0 rest. (a1, p, q0) \<in> FM_Wr fm \<and> p1 = p @ rest)"
    and pl1: "lv_place G1 fm ms a1 p1 (MP_Addr ba offa)"
    and tp1: "type_at_path genv (FM_Typing fm ! a1) p1 = Some ty'"
    and go1: "get_value_at_path (IS_Store st ! a1) p1 = Inr va"
    and rda: "mem_read (MS_Mem ms) (MP_Addr ba offa) (gsz genv enc ty') = Some Ba"
    and ad2: "a2 < length (IS_Store st)"
    and wl2: "a2 \<in> fm_own fm st \<or> (\<exists>p q0 rest. (a2, p, q0) \<in> FM_Wr fm \<and> p2 = p @ rest)"
    and pl2: "lv_place G2 fm ms a2 p2 (MP_Addr bb offb)"
    and tp2: "type_at_path genv (FM_Typing fm ! a2) p2 = Some ty'"
    and go2: "get_value_at_path (IS_Store st ! a2) p2 = Inr vb"
    and rdb: "mem_read (MS_Mem ms) (MP_Addr bb offb) (gsz genv enc ty') = Some Bb"
    and cty: "is_complete_type ty'"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and u1: "update_value_at_path (IS_Store st ! a1) p1 vb = Inr u"
    and u2: "update_value_at_path ((IS_Store st)[a1 := u] ! a2) p2 va = Inr w"
    and sm: "state_matches_env (st \<lparr> IS_Store := (IS_Store st)[a1 := u, a2 := w] \<rparr>) (CG_TyEnv cg) (FM_Typing fm)"
  shows "frame_rel cg fm (st \<lparr> IS_Store := (IS_Store st)[a1 := u, a2 := w] \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>)"
    and "stmt_inv cg fm (st \<lparr> IS_Store := (IS_Store st)[a1 := u, a2 := w] \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>)"
    and "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms (ms \<lparr> MS_Mem := mem2 \<rparr>)"
    and "wr_le ms (frame_R fm (st \<lparr> IS_Store := (IS_Store st)[a1 := u, a2 := w] \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>))
                  (frame_X fm (st \<lparr> IS_Store := (IS_Store st)[a1 := u, a2 := w] \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>))
                  (frame_R fm st ms) (frame_X fm st ms)"
proof -
  let ?st' = "st \<lparr> IS_Store := (IS_Store st)[a1 := u, a2 := w] \<rparr>" and ?ms' = "ms \<lparr> MS_Mem := mem2 \<rparr>"
  have "(a1 \<noteq> a2 \<or> (\<not> path_prefix (strip_casts p1) (strip_casts p2)
                              \<and> \<not> path_prefix (strip_casts p2) (strip_casts p1)))
        \<or> (a1 = a2 \<and> strip_casts p1 = strip_casts p2)"
  proof (cases "a1 = a2")
    case True
    from genv_same_type_paths[OF tp1 tp2[folded True]] True show ?thesis by blast
  qed simp
  then have "frame_rel cg fm ?st' ?ms' \<and> stmt_inv cg fm ?st' ?ms'
             \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ?ms'
             \<and> wr_le ms (frame_R fm ?st' ?ms') (frame_X fm ?st' ?ms') (frame_R fm st ms) (frame_X fm st ms)"
  proof
    assume apart: "a1 \<noteq> a2 \<or> (\<not> path_prefix (strip_casts p1) (strip_casts p2)
                              \<and> \<not> path_prefix (strip_casts p2) (strip_casts p1))"
    note fs = frame_swap[OF fr si ad1 wl1 pl1 tp1 go1 rda ad2 wl2 pl2 tp2 go2 rdb cty apart wr1 wr2 u1 u2 sm]
    show ?thesis using fs by (intro conjI)
  next
    assume same: "a1 = a2 \<and> strip_casts p1 = strip_casts p2"
    then have e: "a2 = a1" and se: "strip_casts p1 = strip_casts p2" by simp_all
    note fs = frame_swap_same[OF fr si ad1 wl1 pl1 tp1 go1 rda pl2[unfolded e] tp2[unfolded e] go2[unfolded e]
                                 rdb cty se wr1 wr2 u1 u2[unfolded e]]
    have s: "?st' = st" unfolding e fs(1) by simp
    have m': "?ms' = ms" unfolding fs(2) by simp
    show ?thesis unfolding s m' using fr si by simp
  qed
  then show "frame_rel cg fm ?st' ?ms'" and "stmt_inv cg fm ?st' ?ms'"
    and "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ?ms'"
    and "wr_le ms (frame_R fm ?st' ?ms') (frame_X fm ?st' ?ms') (frame_R fm st ms) (frame_X fm st ms)"
    by blast+
qed

(* And it loses no block. The mutable cells reach no more than before
   (frame_swap), and as many blocks: Core's two updates exchange two parts
   of one type, so the values have as many arrays with a data block as
   before (nblk_update). *)
lemma leak_swap:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and ad1: "a1 < length (IS_Store st)"
    and wl1: "a1 \<in> fm_own fm st \<or> (\<exists>p q0 rest. (a1, p, q0) \<in> FM_Wr fm \<and> p1 = p @ rest)"
    and pl1: "lv_place G1 fm ms a1 p1 (MP_Addr ba offa)"
    and tp1: "type_at_path genv (FM_Typing fm ! a1) p1 = Some ty'"
    and go1: "get_value_at_path (IS_Store st ! a1) p1 = Inr va"
    and rda: "mem_read (MS_Mem ms) (MP_Addr ba offa) (gsz genv enc ty') = Some Ba"
    and ad2: "a2 < length (IS_Store st)"
    and wl2: "a2 \<in> fm_own fm st \<or> (\<exists>p q0 rest. (a2, p, q0) \<in> FM_Wr fm \<and> p2 = p @ rest)"
    and pl2: "lv_place G2 fm ms a2 p2 (MP_Addr bb offb)"
    and tp2: "type_at_path genv (FM_Typing fm ! a2) p2 = Some ty'"
    and go2: "get_value_at_path (IS_Store st ! a2) p2 = Inr vb"
    and rdb: "mem_read (MS_Mem ms) (MP_Addr bb offb) (gsz genv enc ty') = Some Bb"
    and cty: "is_complete_type ty'"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and u1: "update_value_at_path (IS_Store st ! a1) p1 vb = Inr u"
    and u2: "update_value_at_path ((IS_Store st)[a1 := u] ! a2) p2 va = Inr w"
    and sm: "state_matches_env (st \<lparr> IS_Store := (IS_Store st)[a1 := u, a2 := w] \<rparr>) (CG_TyEnv cg) (FM_Typing fm)"
  shows "leak_step fm st ms fm (st \<lparr> IS_Store := (IS_Store st)[a1 := u, a2 := w] \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>)"
proof -
  let ?s2 = "(IS_Store st)[a1 := u, a2 := w]"
  let ?st' = "st \<lparr> IS_Store := ?s2 \<rparr>" and ?ms' = "ms \<lparr> MS_Mem := mem2 \<rparr>"
  have "(a1 \<noteq> a2 \<or> (\<not> path_prefix (strip_casts p1) (strip_casts p2)
                              \<and> \<not> path_prefix (strip_casts p2) (strip_casts p1)))
        \<or> (a1 = a2 \<and> strip_casts p1 = strip_casts p2)"
  proof (cases "a1 = a2")
    case True
    from genv_same_type_paths[OF tp1 tp2[folded True]] True show ?thesis by blast
  qed simp
  then show ?thesis
  proof
    assume same: "a1 = a2 \<and> strip_casts p1 = strip_casts p2"
    then have e: "a2 = a1" and se: "strip_casts p1 = strip_casts p2" by simp_all
    note fs = frame_swap_same[OF fr si ad1 wl1 pl1 tp1 go1 rda pl2[unfolded e] tp2[unfolded e] go2[unfolded e]
                                 rdb cty se wr1 wr2 u1 u2[unfolded e]]
    have s: "?st' = st" unfolding e fs(1) by simp
    have m': "?ms' = ms" unfolding fs(2) by simp
    show ?thesis unfolding s m' by (rule leak_step_refl[OF fr])
  next
    assume apart: "a1 \<noteq> a2 \<or> (\<not> path_prefix (strip_casts p1) (strip_casts p2)
                              \<and> \<not> path_prefix (strip_casts p2) (strip_casts p1))"
    note fs = frame_swap[OF fr si ad1 wl1 pl1 tp1 go1 rda ad2 wl2 pl2 tp2 go2 rdb cty apart wr1 wr2 u1 u2 sm]
    let ?f = "\<lambda>c. nblk genv (FM_Typing fm ! c) (IS_Store st ! c)"
    let ?g = "\<lambda>c. nblk genv (FM_Typing fm ! c) (?s2 ! c)"
    note W1 = fr si ad1 wl1 pl1 tp1 cty go1 and W2 = fr si ad2 wl2 pl2 tp2 cty go2
    have m1: "a1 \<in> FM_Mut fm" by (rule wp_mut[OF W1])
    have m2: "a2 \<in> FM_Mut fm" by (rule wp_mut[OF W2])
    note vt1 = cell_typed[OF fr ad1] and vt2 = cell_typed[OF fr ad2]
    note fin = mut_finite[OF fr]
    have vbt: "value_has_type genv vb ty'" by (rule get_value_at_path_type[OF vt2 tp2 go2])
    from nblk_update[OF vt1 tp1 go1 u1]
    have e1: "nblk genv (FM_Typing fm ! a1) u + nblk genv ty' va = ?f a1 + nblk genv ty' vb" .
    have sm_eq: "sum ?g (FM_Mut fm) = sum ?f (FM_Mut fm)"
    proof (cases "a1 = a2")
      case True
      from apart True have ap1: "\<not> path_prefix (strip_casts p1) (strip_casts p2)"
        and ap2: "\<not> path_prefix (strip_casts p2) (strip_casts p1)" by blast+
      have u2': "update_value_at_path u p2 va = Inr w" using u2 True ad1 by simp
      have gu: "get_value_at_path u p2 = Inr vb" by (rule update_get_other[OF u1 ap1 ap2 go2[folded True]])
      have vtu: "value_has_type genv u (FM_Typing fm ! a1)"
        by (rule update_value_at_path_preserves_type[OF vt1 u1 tp1 vbt])
      from nblk_update[OF vtu tp2[folded True] gu u2']
      have e2: "nblk genv (FM_Typing fm ! a1) w + nblk genv ty' vb = nblk genv (FM_Typing fm ! a1) u + nblk genv ty' va" .
      have ga: "?g a1 = ?f a1" using e1 e2 True ad1 by simp
      have "?g c = ?f c" for c using ga True by (cases "c = a1") simp_all
      then show ?thesis by simp
    next
      case False
      have u2': "update_value_at_path (IS_Store st ! a2) p2 va = Inr w" using u2 False by simp
      from nblk_update[OF vt2 tp2 go2 u2']
      have e2: "nblk genv (FM_Typing fm ! a2) w + nblk genv ty' vb = ?f a2 + nblk genv ty' va" .
      have g1: "?g a1 = nblk genv (FM_Typing fm ! a1) u" using False ad1 by simp
      have g2: "?g a2 = nblk genv (FM_Typing fm ! a2) w" using ad2 by simp
      have go: "?g c = ?f c" if "c \<noteq> a1" "c \<noteq> a2" for c using that by simp
      let ?M = "FM_Mut fm - {a1} - {a2}"
      have m2': "a2 \<in> FM_Mut fm - {a1}" using m2 False by simp
      have fin': "finite (FM_Mut fm - {a1})" using fin by simp
      have sg: "sum ?g (FM_Mut fm) = ?g a1 + (?g a2 + sum ?g ?M)"
        unfolding sum.remove[OF fin m1, of ?g] sum.remove[OF fin' m2', of ?g] ..
      have sf: "sum ?f (FM_Mut fm) = ?f a1 + (?f a2 + sum ?f ?M)"
        unfolding sum.remove[OF fin m1, of ?f] sum.remove[OF fin' m2', of ?f] ..
      have so: "sum ?g ?M = sum ?f ?M" by (rule sum.cong[OF refl]) (simp add: go)
      show ?thesis unfolding sg sf so g1 g2 using e1 e2 by simp
    qed
    note c0 = mut_reach_card[OF fr] and c1 = mut_reach_card[OF fs(1)]
    have ce: "card (mut_reach fm ?st' ?ms') = card (mut_reach fm st ms)"
      unfolding c0(2) c1(2) using sm_eq by simp
    have mr: "mut_reach fm ?st' ?ms' = mut_reach fm st ms"
      by (rule card_subset_eq[OF c0(1) fs(5) ce])
    show ?thesis
    proof (rule leak_stepI)
      fix a assume "a \<in> FM_Mut fm" and "length (IS_Store st) \<le> a"
      with mut_len[OF fr_owned[OF fr]] show "a |\<in>| IS_Owned ?st'" by fastforce
    next
      fix a assume "a |\<in>| IS_Owned st"
      then show "a |\<in>| IS_Owned ?st'" by simp
    next
      have nos: "new_on_stack ms ?ms'"
        unfolding new_on_stack_def using mem_write_block_live[OF wr1] mem_write_block_live[OF wr2] by auto
      show "acct (mut_reach fm st ms) ms (mut_reach fm ?st' ?ms') ?ms'"
        unfolding mr by (rule new_on_stack_acct_same[OF nos])
    qed
  qed
qed


section \<open>The three moves\<close>

(* The declaration of the temporary and the three moves, from a state in
   which the two pointer variables hold the two places: the declaration and
   the first move extend the state, and the other two moves write the bytes
   of the second place at the first and then the bytes of the first at the
   second. (The first write must be inside the frame's write set: the third
   move of an aggregate evaluates the size of the type after it.) *)
lemma swap_code:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and tf: "temp_for cg ''swap'' ty s = Inr ((tmp, decl), s')"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and h1: "var_holds {b1} ms n1 CTy_CharPtr (MV_Ptr (MP_Addr ba offa))"
    and h2: "var_holds {b2} ms n2 CTy_CharPtr (MV_Ptr (MP_Addr bb offb))"
    and nb: "ba \<noteq> b2"
    and rda: "mem_read (MS_Mem ms) (MP_Addr ba offa) (gsz genv enc (ity st ty)) = Some Ba"
    and rdb: "mem_read (MS_Mem ms) (MP_Addr bb offb) (gsz genv enc (ity st ty)) = Some Bb"
    and repa: "rep_val genv enc hmap (MS_Mem ms) (ity st ty) va Ba"
    and repb: "rep_val genv enc hmap (MS_Mem ms) (ity st ty) vb Bb"
    and ri1: "Bb = [] \<or> range_in (MP_Addr ba offa, length Bb) (frame_R fm st ms) (frame_X fm st ms)"
  shows "\<exists>ms5 mem1 mem2.
           runs ctx ms ([decl] @ (case scalar_ty ty of
                    Some cty \<Rightarrow> [MS_Assign tmp (ME_Load cty (ME_Var n1)),
                                  MS_Store cty (ME_Var n1) (ME_Load cty (ME_Var n2)),
                                  MS_Store cty (ME_Var n2) (ME_Var tmp)]
                  | None \<Rightarrow> [MS_Copy (ME_AddrOf tmp) (ME_Var n1) (cg_size cg ty),
                              MS_Copy (ME_Var n1) (ME_Var n2) (cg_size cg ty),
                              MS_Copy (ME_Var n2) (ME_AddrOf tmp) (cg_size cg ty)]))
                (ms5 \<lparr> MS_Mem := mem2 \<rparr>) MO_Normal
           \<and> mext ms ms5 \<and> names_ok ms5 s'
           \<and> mem_write (MS_Mem ms5) (MP_Addr ba offa) Bb = Some mem1
           \<and> mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
proof -
  let ?q1 = "MP_Addr ba offa" and ?q2 = "MP_Addr bb offb"
  let ?n = "gsz genv enc (ity st ty)"
  let ?bt = "MM_Next (MS_Mem ms)"
  from tf obtain fn: "fresh_name (CG_Fun cg) ''swap'' s = Inr (tmp, s')"
    and decl: "decl = (case scalar_ty ty of Some cty \<Rightarrow> MS_DeclScalar tmp cty
                                           | None \<Rightarrow> MS_DeclBuf tmp (buf_size (cg_size cg ty)))"
    unfolding temp_for_def by (auto simp: cg_return_def elim!: cg_bind_InrE)
  note fnf = fresh_name_Inr[OF fn]
  have fresh: "MiniCSemantics.lookup_var ms tmp = None" by (rule names_ok_fresh[OF nm fnf(1)])
  note wf = fr_mem_wf[OF fr]
  note ev1 = var_holds_eval(1)[OF h1] and ev2 = var_holds_eval(1)[OF h2]
  have la: "ba < ?bt" by (rule mem_wf_live[OF wf mem_read_live[OF rda]])
  from h2 have lk2: "MiniCSemantics.lookup_var ms n2 = Some (MVar_Scalar CTy_CharPtr b2)"
    unfolding var_holds_def by auto
  have lenA: "length Ba = ?n" by (rule mem_read_length[OF rda])
  have lenB: "length Bb = ?n" by (rule mem_read_length[OF rdb])
  \<comment> \<open>what holds in a state ms5 that extends the start state, and after the first write\<close>
  have L1: "eval_expr enc ms5 (ME_Var n1) = Some (MV_Ptr ?q1)"
    if ext: "mext ms ms5" for ms5 :: "'w MState" by (rule eval_expr_mext[OF ext wf ev1])
  have L2: "eval_expr enc ms5 (ME_Var n2) = Some (MV_Ptr ?q2)"
    if ext: "mext ms ms5" for ms5 :: "'w MState" by (rule eval_expr_mext[OF ext wf ev2])
  have L3: "mem_read (MS_Mem ms5) ?q1 ?n = Some Ba"
    if ext: "mext ms ms5" for ms5 :: "'w MState" by (rule mem_read_mext[OF ext wf rda])
  have L4: "mem_read (MS_Mem ms5) ?q2 ?n = Some Bb"
    if ext: "mext ms ms5" for ms5 :: "'w MState" by (rule mem_read_mext[OF ext wf rdb])
  have L5: "MiniCSemantics.lookup_var ms5 n2 = Some (MVar_Scalar CTy_CharPtr b2)"
    if ext: "mext ms ms5" for ms5 :: "'w MState" by (rule mextw_var[OF ext lk2])
  have after: "eval_expr enc (ms5 \<lparr> MS_Mem := mem1 \<rparr>) (ME_Var n2) = Some (MV_Ptr ?q2)
               \<and> sizes_rel cg fm st (ms5 \<lparr> MS_Mem := mem1 \<rparr>)
               \<and> (\<exists>mem2. mem_write mem1 ?q2 Ba = Some mem2)
               \<and> keeps {b2, ?bt} ms5 (ms5 \<lparr> MS_Mem := mem1 \<rparr>)"
    if ext: "mext ms ms5" and wr1: "mem_write (MS_Mem ms5) ?q1 Bb = Some mem1" for ms5 :: "'w MState" and mem1
  proof -
    have k6: "keeps {b2, ?bt} ms5 (ms5 \<lparr> MS_Mem := mem1 \<rparr>)"
      by (rule keeps_write[OF wr1]) (use nb la in simp)
    have "eval_expr enc (ms5 \<lparr> MS_Mem := mem1 \<rparr>) (ME_Var n2) = eval_expr enc ms5 (ME_Var n2)"
      by (rule eval_Var_keeps[OF k6 L5[OF ext]]) simp
    also have "\<dots> = Some (MV_Ptr ?q2)" by (rule L2[OF ext])
    finally have e2: "eval_expr enc (ms5 \<lparr> MS_Mem := mem1 \<rparr>) (ME_Var n2) = Some (MV_Ptr ?q2)" .
    have efA: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms5"
      by (rule ext_frame_mono[OF mext_ext_frame[OF ext wf]]) simp_all
    have ef6: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms (ms5 \<lparr> MS_Mem := mem1 \<rparr>)"
    proof (cases "Bb = []")
      case True
      have "mem1 = MS_Mem ms5" by (rule write_empty[OF wr1[unfolded True]])
      then show ?thesis using efA by simp
    next
      case False
      with ri1 have ri: "range_in (?q1, length Bb) (frame_R fm st ms) (frame_X fm st ms)" by simp
      show ?thesis by (rule ext_frame_write[OF efA wf wr1 disjI1[OF ri]])
    qed
    have sr: "sizes_rel cg fm st (ms5 \<lparr> MS_Mem := mem1 \<rparr>)"
      by (rule aux_stableD(3)[OF si ext_frame_mono[OF ef6]]) simp_all
    from write_read_ex[OF wr1 L4[OF ext]]
    obtain bx where "mem_read mem1 ?q2 ?n = Some bx" by blast
    from mem_read_write_ex[OF this lenA] have w2: "\<exists>mem2. mem_write mem1 ?q2 Ba = Some mem2" .
    show ?thesis using e2 sr w2 k6 by blast
  qed
  show ?thesis
  proof (cases "scalar_ty ty")
    case (Some cty)
    have ity1: "ity st ty = ty" by (rule scalar_ty_ity[OF Some])
    have gw: "ty_width enc cty = ?n" unfolding ity1 by (rule scalar_ty_width[OF Some])
    from rep_val_scalar_decode[OF venc Some repa[unfolded ity1]] obtain mva where
      sva: "scalar_val hmap va = Some mva" and hta: "val_has_ty mva cty" and Ba: "Ba = encode_val enc mva"
      and "decode_val enc cty Ba = Some mva" by blast
    from rep_val_scalar_decode[OF venc Some repb[unfolded ity1]] obtain mvb where
      svb: "scalar_val hmap vb = Some mvb" and htb: "val_has_ty mvb cty" and Bb: "Bb = encode_val enc mvb"
      and "decode_val enc cty Bb = Some mvb" by blast
    have lda: "mem_load enc (MS_Mem ms) cty ?q1 = Some mva"
      using rep_val_scalar_load[OF venc Some repa[unfolded ity1] rda[unfolded ity1]] sva by simp
    have ldb: "mem_load enc (MS_Mem ms) cty ?q2 = Some mvb"
      using rep_val_scalar_load[OF venc Some repb[unfolded ity1] rdb[unfolded ity1]] svb by simp
    have eL1: "eval_expr enc ms (ME_Load cty (ME_Var n1)) = Some mva" using ev1 lda by simp
    have eL2: "eval_expr enc ms (ME_Load cty (ME_Var n2)) = Some mvb" using ev2 ldb by simp
    \<comment> \<open>the temporary, holding the first value\<close>
    from runs_decl_assign_enc[OF fresh wf eL1 hta]
    obtain ms5 where run5: "runs ctx ms [MS_DeclScalar tmp cty, MS_Assign tmp (ME_Load cty (ME_Var n1))] ms5 MO_Normal"
      and ext: "mext ms ms5" and nx: "MM_Next (MS_Mem ms5) = Suc ?bt"
      and lkt: "MiniCSemantics.lookup_var ms5 tmp = Some (MVar_Scalar cty ?bt)"
      and oth: "\<And>z. z \<noteq> tmp \<Longrightarrow> MiniCSemantics.lookup_var ms5 z = MiniCSemantics.lookup_var ms z"
      and ldt: "mem_load enc (MS_Mem ms5) cty (MP_Addr ?bt 0) = Some mva"
      by blast
    have nm5: "names_ok ms5 s'" by (rule names_ok_new_var[OF nm fnf(2) oth])
    note e1 = L1[OF ext]
    have rda5: "mem_read (MS_Mem ms5) ?q1 (ty_width enc cty) = Some Ba" unfolding gw by (rule L3[OF ext])
    have eL2': "eval_expr enc ms5 (ME_Load cty (ME_Var n2)) = Some mvb" by (rule eval_expr_mext[OF ext wf eL2])
    \<comment> \<open>the first write\<close>
    from mem_store_of_read[OF venc rda5 htb] obtain mem1 where
      st1: "mem_store enc (MS_Mem ms5) cty ?q1 mvb = Some mem1"
      and wr1: "mem_write (MS_Mem ms5) ?q1 Bb = Some mem1" unfolding Bb by blast
    have dp1: "eval_ptr (MC_Enc ctx) ms5 (ME_Var n1) = Some ?q1" unfolding ctx_enc eval_ptr_def e1 by simp
    have r2: "runs1 ctx ms5 (MS_Store cty (ME_Var n1) (ME_Load cty (ME_Var n2))) (ms5 \<lparr> MS_Mem := mem1 \<rparr>) MO_Normal"
      by (rule runs1_Store[OF dp1 eL2'[folded ctx_enc] st1[folded ctx_enc]])
    \<comment> \<open>the second write\<close>
    let ?ms6 = "ms5 \<lparr> MS_Mem := mem1 \<rparr>"
    note A = after[OF ext wr1]
    note e2 = A[THEN conjunct1]
    note k6 = A[THEN conjunct2, THEN conjunct2, THEN conjunct2]
    have et5: "eval_expr enc ms5 (ME_Var tmp) = Some mva" using lkt ldt by simp
    have "eval_expr enc ?ms6 (ME_Var tmp) = eval_expr enc ms5 (ME_Var tmp)"
      by (rule eval_Var_keeps[OF k6 lkt]) simp
    then have et: "eval_expr enc ?ms6 (ME_Var tmp) = Some mva" unfolding et5 .
    from A obtain mem2 where wr2: "mem_write mem1 ?q2 Ba = Some mem2" by blast
    have st2: "mem_store (MC_Enc ctx) (MS_Mem ?ms6) cty ?q2 mva = Some mem2"
      unfolding ctx_enc mem_store_def using hta wr2[unfolded Ba] by simp
    have dp2: "eval_ptr (MC_Enc ctx) ?ms6 (ME_Var n2) = Some ?q2" unfolding ctx_enc eval_ptr_def e2 by simp
    have r3: "runs1 ctx ?ms6 (MS_Store cty (ME_Var n2) (ME_Var tmp)) (?ms6 \<lparr> MS_Mem := mem2 \<rparr>) MO_Normal"
      by (rule runs1_Store[OF dp2 et[folded ctx_enc] st2])
    have run: "runs ctx ms ([MS_DeclScalar tmp cty] @ [MS_Assign tmp (ME_Load cty (ME_Var n1)),
                                  MS_Store cty (ME_Var n1) (ME_Load cty (ME_Var n2)),
                                  MS_Store cty (ME_Var n2) (ME_Var tmp)])
                 (ms5 \<lparr> MS_Mem := mem2 \<rparr>) MO_Normal"
      using runs_snoc[OF runs_snoc[OF run5 r2] r3] by simp
    show ?thesis unfolding decl Some option.case using run ext nm5 wr1 wr2 by blast
  next
    case None
    note evs = eval_cg_size(1)[OF fr wk szk]
    from eval_buf_size[OF evs gsz_fits[OF szk]] obtain kb where
      szb: "eval_size enc ms (buf_size (cg_size cg ty)) = Some kb" and nz: "kb \<noteq> 0" and le: "?n \<le> kb"
      by blast
    \<comment> \<open>the temporary\<close>
    let ?ms4 = "declare_var ms tmp MVar_Buf kb"
    have run4: "runs ctx ms [MS_DeclBuf tmp (buf_size (cg_size cg ty))] ?ms4 MO_Normal"
      by (rule runs_decl_buf(1)[OF fresh szb[folded ctx_enc] nz])
    have ext4: "mext ms ?ms4" by (rule mext_declare[OF fresh])
    have nm4: "names_ok ?ms4 s'" by (rule names_ok_declare[OF nm fnf(2)])
    have fr4: "frame_rel cg fm st ?ms4" by (rule frame_rel_mext[OF fr ext4])
    have lkt: "MiniCSemantics.lookup_var ?ms4 tmp = Some (MVar_Buf ?bt)" by (simp add: lookup_var_declare)
    have blk: "fmlookup (MM_Blocks (MS_Mem ?ms4)) ?bt = Some (replicate kb MB_Undef)" by (rule declare_var_block)
    have rdt4: "mem_read (MS_Mem ?ms4) (MP_Addr ?bt 0) ?n = Some (take ?n (replicate kb MB_Undef))"
      unfolding mem_read_def using blk le by simp
    from mem_read_write_ex[OF rdt4 lenA] obtain m5 where
      wr0: "mem_write (MS_Mem ?ms4) (MP_Addr ?bt 0) Ba = Some m5" by blast
    \<comment> \<open>the first move, into the temporary\<close>
    let ?ms5 = "?ms4 \<lparr> MS_Mem := m5 \<rparr>"
    have eA4: "eval_expr enc ?ms4 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr ?bt 0))" using lkt by simp
    have dpt4: "eval_ptr (MC_Enc ctx) ?ms4 (ME_AddrOf tmp) = Some (MP_Addr ?bt 0)"
      unfolding ctx_enc eval_ptr_def eA4 by simp
    have sp14: "eval_ptr (MC_Enc ctx) ?ms4 (ME_Var n1) = Some ?q1"
      unfolding ctx_enc eval_ptr_def L1[OF ext4] by simp
    have sz4: "eval_size (MC_Enc ctx) ?ms4 (cg_size cg ty) = Some ?n"
      unfolding ctx_enc eval_size_def eval_int_def eval_cg_size(1)[OF fr4 wk szk] by simp
    note rda4 = L3[OF ext4]
    have r1: "runs1 ctx ?ms4 (MS_Copy (ME_AddrOf tmp) (ME_Var n1) (cg_size cg ty)) ?ms5 MO_Normal"
      by (rule runs1_Copy[OF dpt4 sp14 sz4 rda4 wr0])
    have ext45: "mextw ?bt ?ms4 ?ms5" by (rule mextw_write[OF wr0]) simp
    have ext: "mext ms ?ms5" by (rule mextw_trans'[OF ext4 ext45])
    have nm5: "names_ok ?ms5 s'" by (rule names_ok_cong[OF nm4]) simp
    have fr5: "frame_rel cg fm st ?ms5" by (rule frame_rel_mext[OF fr ext])
    have rdt5: "mem_read (MS_Mem ?ms5) (MP_Addr ?bt 0) ?n = Some Ba"
      using mem_read_mem_write[OF wr0] lenA by simp
    \<comment> \<open>the first write\<close>
    note rda5 = L3[OF ext] and rdb5 = L4[OF ext]
    from mem_read_write_ex[OF rda5 lenB] obtain mem1 where
      wr1: "mem_write (MS_Mem ?ms5) ?q1 Bb = Some mem1" by blast
    have dp1: "eval_ptr (MC_Enc ctx) ?ms5 (ME_Var n1) = Some ?q1"
      unfolding ctx_enc eval_ptr_def L1[OF ext] by simp
    have sp2: "eval_ptr (MC_Enc ctx) ?ms5 (ME_Var n2) = Some ?q2"
      unfolding ctx_enc eval_ptr_def L2[OF ext] by simp
    have sz5: "eval_size (MC_Enc ctx) ?ms5 (cg_size cg ty) = Some ?n"
      unfolding ctx_enc eval_size_def eval_int_def eval_cg_size(1)[OF fr5 wk szk] by simp
    let ?ms6 = "?ms5 \<lparr> MS_Mem := mem1 \<rparr>"
    have r2: "runs1 ctx ?ms5 (MS_Copy (ME_Var n1) (ME_Var n2) (cg_size cg ty)) ?ms6 MO_Normal"
      by (rule runs1_Copy[OF dp1 sp2 sz5 rdb5 wr1])
    \<comment> \<open>the second write, from the temporary\<close>
    note A = after[OF ext wr1]
    note e2 = A[THEN conjunct1]
    note sr6 = A[THEN conjunct2, THEN conjunct1]
    from A obtain mem2 where wr2: "mem_write mem1 ?q2 Ba = Some mem2" by blast
    have dp2: "eval_ptr (MC_Enc ctx) ?ms6 (ME_Var n2) = Some ?q2" unfolding ctx_enc eval_ptr_def e2 by simp
    have eA6: "eval_expr enc ?ms6 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr ?bt 0))" using lkt by simp
    have spt: "eval_ptr (MC_Enc ctx) ?ms6 (ME_AddrOf tmp) = Some (MP_Addr ?bt 0)"
      unfolding ctx_enc eval_ptr_def eA6 by simp
    have sz6: "eval_size (MC_Enc ctx) ?ms6 (cg_size cg ty) = Some ?n"
      unfolding ctx_enc eval_size_def eval_int_def eval_cg_size_sizes[OF fr wk szk sr6] by simp
    have ne: "?bt \<noteq> ba" using la by simp
    have rdt6: "mem_read (MS_Mem ?ms6) (MP_Addr ?bt 0) ?n = Some Ba"
      using mem_read_write_other_block[OF wr1 ne, of 0 ?n] rdt5 by simp
    have wr2': "mem_write (MS_Mem ?ms6) ?q2 Ba = Some mem2" using wr2 by simp
    have r3: "runs1 ctx ?ms6 (MS_Copy (ME_Var n2) (ME_AddrOf tmp) (cg_size cg ty)) (?ms6 \<lparr> MS_Mem := mem2 \<rparr>) MO_Normal"
      by (rule runs1_Copy[OF dp2 spt sz6 rdt6 wr2'])
    have run: "runs ctx ms ([MS_DeclBuf tmp (buf_size (cg_size cg ty))]
                             @ [MS_Copy (ME_AddrOf tmp) (ME_Var n1) (cg_size cg ty),
                                MS_Copy (ME_Var n1) (ME_Var n2) (cg_size cg ty),
                                MS_Copy (ME_Var n2) (ME_AddrOf tmp) (cg_size cg ty)])
                 (?ms5 \<lparr> MS_Mem := mem2 \<rparr>) MO_Normal"
      using runs_snoc[OF runs_snoc[OF runs_snoc[OF run4 r1] r2] r3] by simp
    show ?thesis unfolding decl None option.case using run ext nm5 wr1 wr2 by blast
  qed
qed


section \<open>The case\<close>

lemma stmt_sim_Swap:
  assumes IH1: "lvalue_sim k lv1" and IH2: "lvalue_sim k lv2"
  shows "stmt_sim (Suc k) (CoreStmt_Swap g lv1 lv2)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l: "lower_stmt cg (CoreStmt_Swap g lv1 lv2) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and ct0: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_Swap g lv1 lv2) = Some env'"
    and gf: "core_statement_ghost_free (CoreStmt_Swap g lv1 lv2)"
    and sz: "stmt_szok cg st (CoreStmt_Swap g lv1 lv2)"
    and ex0: "interp_statement d (Suc k) st (CoreStmt_Swap g lv1 lv2) = Inr res"
  let ?env = "CG_TyEnv cg"
  from gf have g: "g = NotGhost" by simp
  note ct = ct0[unfolded g] and ex = ex0[unfolded g]
  from ct obtain ty where t1: "core_term_type ?env NotGhost lv1 = Some ty"
    and t2: "core_term_type ?env NotGhost lv2 = Some ty" and cty: "is_complete_type ty"
    by (auto split: if_splits option.splits)
  \<comment> \<open>the generated code\<close>
  let ?body = "\<lambda>tmp p1 p2. (case scalar_ty ty of
                    Some cty \<Rightarrow> [MS_Assign tmp (ME_Load cty p1), MS_Store cty p1 (ME_Load cty p2), MS_Store cty p2 (ME_Var tmp)]
                  | None \<Rightarrow> [MS_Copy (ME_AddrOf tmp) p1 (cg_size cg ty), MS_Copy p1 p2 (cg_size cg ty), MS_Copy p2 (ME_AddrOf tmp) (cg_size cg ty)])"
  have unf: "lower_stmt cg (CoreStmt_Swap NotGhost lv1 lv2) s =
      cg_bind (lower_addr cg lv1) (\<lambda>(S1, a1).
      cg_bind (bind_addr cg a1) (\<lambda>(P1, p1).
      cg_bind (lower_addr cg lv2) (\<lambda>(S2, a2).
      cg_bind (bind_addr cg a2) (\<lambda>(P2, p2).
      cg_bind (temp_for cg ''swap'' ty) (\<lambda>(tmp, decl).
      cg_return (S1 @ P1 @ S2 @ P2 @ [decl] @ ?body tmp p1 p2, cg)))))) s"
    unfolding lower_stmt.simps by (simp add: cg_bind_def ty_of_Some[OF t1] cg_return_def)
  from l[unfolded g unf] obtain r1 s1 where la1': "lower_addr cg lv1 s = Inr (r1, s1)"
    and k1: "(\<lambda>(S1, a1). cg_bind (bind_addr cg a1) (\<lambda>(P1, p1).
      cg_bind (lower_addr cg lv2) (\<lambda>(S2, a2).
      cg_bind (bind_addr cg a2) (\<lambda>(P2, p2).
      cg_bind (temp_for cg ''swap'' ty) (\<lambda>(tmp, decl).
      cg_return (S1 @ P1 @ S2 @ P2 @ [decl] @ ?body tmp p1 p2, cg)))))) r1 s1 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain S1 a1 where r1: "r1 = (S1, a1)" by (cases r1)
  have la1: "lower_addr cg lv1 s = Inr ((S1, a1), s1)" using la1' r1 by simp
  from k1[unfolded r1 case_prod_conv] obtain x1 s1b where ba1': "bind_addr cg a1 s1 = Inr (x1, s1b)"
    and k1b: "(\<lambda>(P1, p1). cg_bind (lower_addr cg lv2) (\<lambda>(S2, a2).
      cg_bind (bind_addr cg a2) (\<lambda>(P2, p2).
      cg_bind (temp_for cg ''swap'' ty) (\<lambda>(tmp, decl).
      cg_return (S1 @ P1 @ S2 @ P2 @ [decl] @ ?body tmp p1 p2, cg))))) x1 s1b = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain P1 pe1 where x1: "x1 = (P1, pe1)" by (cases x1)
  have ba1: "bind_addr cg a1 s1 = Inr ((P1, pe1), s1b)" using ba1' x1 by simp
  from k1b[unfolded x1 case_prod_conv] obtain r2 s2 where la2': "lower_addr cg lv2 s1b = Inr (r2, s2)"
    and k2: "(\<lambda>(S2, a2). cg_bind (bind_addr cg a2) (\<lambda>(P2, p2).
      cg_bind (temp_for cg ''swap'' ty) (\<lambda>(tmp, decl).
      cg_return (S1 @ P1 @ S2 @ P2 @ [decl] @ ?body tmp pe1 p2, cg)))) r2 s2 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain S2 a2 where r2: "r2 = (S2, a2)" by (cases r2)
  have la2: "lower_addr cg lv2 s1b = Inr ((S2, a2), s2)" using la2' r2 by simp
  from k2[unfolded r2 case_prod_conv] obtain x2 s2b where ba2': "bind_addr cg a2 s2 = Inr (x2, s2b)"
    and k2b: "(\<lambda>(P2, p2). cg_bind (temp_for cg ''swap'' ty) (\<lambda>(tmp, decl).
      cg_return (S1 @ P1 @ S2 @ P2 @ [decl] @ ?body tmp pe1 p2, cg))) x2 s2b = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain P2 pe2 where x2: "x2 = (P2, pe2)" by (cases x2)
  have ba2: "bind_addr cg a2 s2 = Inr ((P2, pe2), s2b)" using ba2' x2 by simp
  from k2b[unfolded x2 case_prod_conv] obtain r3 s3 where tf': "temp_for cg ''swap'' ty s2b = Inr (r3, s3)"
    and k3: "(\<lambda>(tmp, decl). cg_return (S1 @ P1 @ S2 @ P2 @ [decl] @ ?body tmp pe1 pe2, cg)) r3 s3 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain tmp decl where r3: "r3 = (tmp, decl)" by (cases r3)
  have tfr: "temp_for cg ''swap'' ty s2b = Inr ((tmp, decl), s3)" using tf' r3 by simp
  from k3 have S: "S = S1 @ P1 @ S2 @ P2 @ [decl] @ ?body tmp pe1 pe2" and cg': "cg' = cg" and s': "s' = s3"
    unfolding r3 by (auto simp: cg_return_def)
  from ba1 obtain n1 where fn1: "fresh_name (CG_Fun cg) ''addr'' s1 = Inr (n1, s1b)"
    and P1: "P1 = [MS_DeclScalar n1 CTy_CharPtr, MS_Assign n1 a1]" and pe1: "pe1 = ME_Var n1"
    unfolding bind_addr_def by (auto simp: cg_return_def elim!: cg_bind_InrE)
  from ba2 obtain n2 where fn2: "fresh_name (CG_Fun cg) ''addr'' s2 = Inr (n2, s2b)"
    and P2: "P2 = [MS_DeclScalar n2 CTy_CharPtr, MS_Assign n2 a2]" and pe2: "pe2 = ME_Var n2"
    unfolding bind_addr_def by (auto simp: cg_return_def elim!: cg_bind_InrE)
  \<comment> \<open>what Core does\<close>
  from ex obtain ad1 pa1 ad2 pa2 st' where lvi1: "interp_lvalue d k True st lv1 = Inr (ad1, pa1)"
    and lvi2: "interp_lvalue d k True st lv2 = Inr (ad2, pa2)"
    and ps: "perform_swap st (ad1, pa1) (ad2, pa2) = Inr st'" and res: "res = Continue st'"
    by (auto split: sum.splits prod.splits)
  from ps obtain va vb u w where go1: "get_value_at_path (IS_Store st ! ad1) pa1 = Inr va"
    and go2: "get_value_at_path (IS_Store st ! ad2) pa2 = Inr vb"
    and u1: "update_value_at_path (IS_Store st ! ad1) pa1 vb = Inr u"
    and u2: "update_value_at_path ((IS_Store st)[ad1 := u] ! ad2) pa2 va = Inr w"
    and st': "st' = st \<lparr> IS_Store := (IS_Store st)[ad1 := u, ad2 := w] \<rparr>"
    by (auto split: sum.splits simp: Let_def)
  note szs = stmt_szok_Swap[OF sz]
  note lt1 = fr_lvalue_typed[OF fr t1 lvi1] and lt2 = fr_lvalue_typed[OF fr t2 lvi2]
  note lw1 = lvalue_writable[OF fr si lvi1] and lw2 = lvalue_writable[OF fr si lvi2]
  have wk: "is_well_kinded ?env ty" by (rule core_term_type_well_kinded[OF t1 fr_wf[OF fr]])
  have szk: "szok st ty" by (rule term_szok_type[OF szs(1) t1])
  note cT = fr_ity_complete[OF fr cty]
  have ht: "val_has_ty (MV_Ptr q) CTy_CharPtr" for q by simp
  \<comment> \<open>the first address, and its pointer variable\<close>
  from lvalue_simD[OF IH1 la1 fr nm t1 szs(1) lvi1 go1] obtain ms1 q1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and eva1: "eval_expr enc ms1 a1 = Some (MV_Ptr q1)"
    and lp1: "lv_place (FM_Foot fm \<union> new_blocks ms ms1) fm ms1 ad1 pa1 q1"
    by blast
  let ?G1 = "FM_Foot fm \<union> new_blocks ms ms1" and ?b1 = "MM_Next (MS_Mem ms1)"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have G1: "?G1 \<subseteq> {..<?b1}" by (rule foot_new_below[OF fr ext1])
  note fnf1 = fresh_name_Inr[OF fn1]
  have fresh1: "MiniCSemantics.lookup_var ms1 n1 = None" by (rule names_ok_fresh[OF nm1 fnf1(1)])
  from runs_decl_assign_enc[OF fresh1 fr_mem_wf[OF fr1] eva1 ht]
  obtain ms1b where runP1: "runs ctx ms1 [MS_DeclScalar n1 CTy_CharPtr, MS_Assign n1 a1] ms1b MO_Normal"
    and ext1b: "mext ms1 ms1b" and nx1: "MM_Next (MS_Mem ms1b) = Suc ?b1"
    and lkn1: "MiniCSemantics.lookup_var ms1b n1 = Some (MVar_Scalar CTy_CharPtr ?b1)"
    and oth1: "\<And>z. z \<noteq> n1 \<Longrightarrow> MiniCSemantics.lookup_var ms1b z = MiniCSemantics.lookup_var ms1 z"
    and ld1: "mem_load enc (MS_Mem ms1b) CTy_CharPtr (MP_Addr ?b1 0) = Some (MV_Ptr q1)"
    by blast
  have nm1b: "names_ok ms1b s1b" by (rule names_ok_new_var[OF nm1 fnf1(2) oth1])
  have ext01b: "mext ms ms1b" by (rule mext_trans[OF ext1 ext1b])
  have fr1b: "frame_rel cg fm st ms1b" by (rule frame_rel_mext[OF fr ext01b])
  have vh1: "var_holds {?b1} ms1b n1 CTy_CharPtr (MV_Ptr q1)"
    unfolding var_holds_def using lkn1 ld1 by blast
  \<comment> \<open>the second address, and its pointer variable\<close>
  from lvalue_simD[OF IH2 la2 fr1b nm1b t2 szs(2) lvi2 go2] obtain ms2 q2 where
    run2: "runs ctx ms1b S2 ms2 MO_Normal" and ext2: "mext ms1b ms2" and nm2: "names_ok ms2 s2"
    and eva2: "eval_expr enc ms2 a2 = Some (MV_Ptr q2)"
    and lp2: "lv_place (FM_Foot fm \<union> new_blocks ms1b ms2) fm ms2 ad2 pa2 q2"
    by blast
  let ?G2 = "FM_Foot fm \<union> new_blocks ms1b ms2" and ?b2 = "MM_Next (MS_Mem ms2)"
  have ext02: "mext ms ms2" by (rule mext_trans[OF ext01b ext2])
  have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr ext02])
  have G2: "?G2 \<subseteq> {..<?b2}" by (rule foot_new_below[OF fr1b ext2])
  note fnf2 = fresh_name_Inr[OF fn2]
  have fresh2: "MiniCSemantics.lookup_var ms2 n2 = None" by (rule names_ok_fresh[OF nm2 fnf2(1)])
  from runs_decl_assign_enc[OF fresh2 fr_mem_wf[OF fr2] eva2 ht]
  obtain ms2b where runP2: "runs ctx ms2 [MS_DeclScalar n2 CTy_CharPtr, MS_Assign n2 a2] ms2b MO_Normal"
    and ext2b: "mext ms2 ms2b" and nx2: "MM_Next (MS_Mem ms2b) = Suc ?b2"
    and lkn2: "MiniCSemantics.lookup_var ms2b n2 = Some (MVar_Scalar CTy_CharPtr ?b2)"
    and oth2: "\<And>z. z \<noteq> n2 \<Longrightarrow> MiniCSemantics.lookup_var ms2b z = MiniCSemantics.lookup_var ms2 z"
    and ld2: "mem_load enc (MS_Mem ms2b) CTy_CharPtr (MP_Addr ?b2 0) = Some (MV_Ptr q2)"
    by blast
  have nm2b: "names_ok ms2b s2b" by (rule names_ok_new_var[OF nm2 fnf2(2) oth2])
  have ext1b4: "mext ms1b ms2b" by (rule mext_trans[OF ext2 ext2b])
  have ext14: "mext ms1 ms2b" by (rule mext_trans[OF ext1b ext1b4])
  have ext4: "mext ms ms2b" by (rule mext_trans[OF ext1 ext14])
  have fr4: "frame_rel cg fm st ms2b" by (rule frame_rel_mext[OF fr ext4])
  have si4: "stmt_inv cg fm st ms2b" by (rule stmt_inv_mext[OF fr si ext4])
  have vh2: "var_holds {?b2} ms2b n2 CTy_CharPtr (MV_Ptr q2)"
    unfolding var_holds_def using lkn2 ld2 by blast
  have vh1': "var_holds {?b1} ms2b n1 CTy_CharPtr (MV_Ptr q1)"
    by (rule var_holds_keeps[OF vh1 mext_keeps[OF ext1b4]]) (use nx1 in simp)
  \<comment> \<open>the two places, in the state before the temporary\<close>
  have lp14: "lv_place UNIV fm ms2b ad1 pa1 q1" by (rule lv_place_later[OF lp1 ext14 G1])
  have lp24: "lv_place UNIV fm ms2b ad2 pa2 q2" by (rule lv_place_later[OF lp2 ext2b G2])
  from lv_place_read[OF fr4 lt1(1) lw1(4) lp14 go1] lt1(2) obtain Ba where
    rda: "mem_read (MS_Mem ms2b) q1 (gsz genv enc (ity st ty)) = Some Ba"
    and repa: "rep_val genv enc hmap (MS_Mem ms2b) (ity st ty) va Ba" by auto
  from lv_place_read[OF fr4 lt2(1) lw2(4) lp24 go2] lt2(2) obtain Bb where
    rdb: "mem_read (MS_Mem ms2b) q2 (gsz genv enc (ity st ty)) = Some Bb"
    and repb: "rep_val genv enc hmap (MS_Mem ms2b) (ity st ty) vb Bb" by auto
  from rda obtain ba offa where q1: "q1 = MP_Addr ba offa" by (cases q1) (auto simp: mem_read_def)
  from rdb obtain bb offb where q2: "q2 = MP_Addr bb offb" by (cases q2) (auto simp: mem_read_def)
  have nb: "ba \<noteq> ?b2"
  proof -
    from lv_place_read[OF fr1 lt1(1) lw1(4) lp1 go1] obtain tyx bsx where
      "mem_read (MS_Mem ms1) q1 (gsz genv enc tyx) = Some bsx" by blast
    from mem_wf_live[OF fr_mem_wf[OF fr1] mem_read_live[OF this[unfolded q1]]] have "ba < ?b1" .
    moreover have "?b1 < ?b2" using mext_next[OF ext2] nx1 by simp
    ultimately show ?thesis by simp
  qed
  have ri1: "Bb = [] \<or> range_in (MP_Addr ba offa, length Bb) (frame_R fm st ms2b) (frame_X fm st ms2b)"
    using wp_ri[OF fr4 si4 lt1(1) lw1(1) lp14[unfolded q1] lt1(2) cT go1] mem_read_length[OF rdb] by auto
  \<comment> \<open>the temporary and the three moves\<close>
  have "\<exists>ms5 mem1 mem2.
           runs ctx ms2b ([decl] @ ?body tmp (ME_Var n1) (ME_Var n2)) (ms5 \<lparr> MS_Mem := mem2 \<rparr>) MO_Normal
           \<and> mext ms2b ms5 \<and> names_ok ms5 s3
           \<and> mem_write (MS_Mem ms5) (MP_Addr ba offa) Bb = Some mem1
           \<and> mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    by (rule swap_code[OF fr4 si4 nm2b tfr wk szk vh1'[unfolded q1] vh2[unfolded q2] nb
                          rda[unfolded q1] rdb[unfolded q2] repa repb ri1])
  then obtain ms5 mem1 mem2 where
    run5: "runs ctx ms2b ([decl] @ ?body tmp (ME_Var n1) (ME_Var n2)) (ms5 \<lparr> MS_Mem := mem2 \<rparr>) MO_Normal"
    and ext5: "mext ms2b ms5" and nm5: "names_ok ms5 s3"
    and wr1: "mem_write (MS_Mem ms5) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    by (elim exE conjE)
  let ?ms6 = "ms5 \<lparr> MS_Mem := mem2 \<rparr>"
  let ?st' = "st \<lparr> IS_Store := (IS_Store st)[ad1 := u, ad2 := w] \<rparr>"
  have ext: "mext ms ms5" by (rule mext_trans[OF ext4 ext5])
  have fr5: "frame_rel cg fm st ms5" by (rule frame_rel_mext[OF fr ext])
  have si5: "stmt_inv cg fm st ms5" by (rule stmt_inv_mext[OF fr si ext])
  have rda5: "mem_read (MS_Mem ms5) (MP_Addr ba offa) (gsz genv enc (ity st ty)) = Some Ba"
    by (rule mem_read_mext[OF ext5 fr_mem_wf[OF fr4] rda[unfolded q1]])
  have rdb5: "mem_read (MS_Mem ms5) (MP_Addr bb offb) (gsz genv enc (ity st ty)) = Some Bb"
    by (rule mem_read_mext[OF ext5 fr_mem_wf[OF fr4] rdb[unfolded q2]])
  have lp15: "lv_place UNIV fm ms5 ad1 pa1 (MP_Addr ba offa)"
    by (rule lv_place_later[OF lp1[unfolded q1] mext_trans[OF ext14 ext5] G1])
  have lp25: "lv_place UNIV fm ms5 ad2 pa2 (MP_Addr bb offb)"
    by (rule lv_place_later[OF lp2[unfolded q2] mext_trans[OF ext2b ext5] G2])
  \<comment> \<open>the Core state after the two updates matches the environment\<close>
  have old1: "value_has_type ?env (IS_Store st ! ad1) (FM_Typing fm ! ad1)"
    unfolding fr_value_has_type_genv[OF fr] by (rule cell_typed[OF fr lt1(1)])
  have old2: "value_has_type ?env (IS_Store st ! ad2) (FM_Typing fm ! ad2)"
    unfolding fr_value_has_type_genv[OF fr] by (rule cell_typed[OF fr lt2(1)])
  have tpe1: "type_at_path ?env (FM_Typing fm ! ad1) pa1 = Some (ity st ty)"
    using lt1(2) unfolding fr_type_at_path_genv[OF fr] .
  have tpe2: "type_at_path ?env (FM_Typing fm ! ad2) pa2 = Some (ity st ty)"
    using lt2(2) unfolding fr_type_at_path_genv[OF fr] .
  have vat: "value_has_type ?env va (ity st ty)" by (rule get_value_at_path_type[OF old1 tpe1 go1])
  have vbt: "value_has_type ?env vb (ity st ty)" by (rule get_value_at_path_type[OF old2 tpe2 go2])
  have newu: "value_has_type ?env u (FM_Typing fm ! ad1)"
    by (rule update_value_at_path_preserves_type[OF old1 u1 tpe1 vbt])
  let ?st1 = "st \<lparr> IS_Store := (IS_Store st)[ad1 := u] \<rparr>"
  have sm1: "state_matches_env ?st1 ?env (FM_Typing fm)"
    by (rule state_matches_env_update_store[OF fr_matches[OF fr] lt1(1) newu refl])
  have old2': "value_has_type ?env ((IS_Store st)[ad1 := u] ! ad2) (FM_Typing fm ! ad2)"
    using newu old2 lt1(1) by (cases "ad1 = ad2") simp_all
  have neww: "value_has_type ?env w (FM_Typing fm ! ad2)"
    by (rule update_value_at_path_preserves_type[OF old2' u2 tpe2 vat])
  have sm: "state_matches_env ?st' ?env (FM_Typing fm)"
    by (rule state_matches_env_update_store[OF sm1 _ neww]) (use lt2(1) in simp_all)
  \<comment> \<open>the relation and the invariant after the two writes\<close>
  note fs = frame_swap_any[OF fr5 si5 lt1(1) lw1(1) lp15 lt1(2) go1 rda5 lt2(1) lw2(1) lp25 lt2(2) go2 rdb5
                              cT wr1 wr2 u1 u2 sm]
  note wm = frame_wr_mext[OF fr si ext]
  have ef1: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms5"
    by (rule ext_frame_mono[OF mext_ext_frame[OF ext fr_mem_wf[OF fr]]]) simp_all
  have wl0: "wr_le ms (frame_R fm st ms5) (frame_X fm st ms5) (frame_R fm st ms) (frame_X fm st ms)"
    unfolding wm by simp
  have ef2: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ?ms6"
    by (rule ext_frame_trans[OF ef1 fs(3) wl0 stack_not_frame_X[OF si5] fr_mem_wf[OF fr]])
  have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ?ms6"
    by (rule ext_frame_mono[OF ef2]) simp_all
  have wl: "wr_le ms (frame_R fm ?st' ?ms6) (frame_X fm ?st' ?ms6) (frame_R fm st ms) (frame_X fm st ms)"
    by (rule wr_le_later[OF fs(4)[unfolded wm] mext_next[OF ext]])
  have run: "runs ctx ms S ?ms6 MO_Normal"
    unfolding S pe1 pe2
    by (rule runs_append[OF run1 runs_append[OF runP1[folded P1] runs_append[OF run2
               runs_append[OF runP2[folded P2] run5]]]])
  have nm6: "names_ok ?ms6 s'" unfolding s' by (rule names_ok_cong[OF nm5]) simp
  have hp: "FM_Heap fm \<subseteq> FM_Heap fm \<union> new_blocks ms ?ms6" by simp
  have len: "length (IS_Store st) \<le> length (IS_Store ?st')" by simp
  have ls5: "leak_step fm st ms5 fm ?st' ?ms6"
    by (rule leak_swap[OF fr5 si5 lt1(1) lw1(1) lp15 lt1(2) go1 rda5 lt2(1) lw2(1) lp25 lt2(2) go2 rdb5
                          cT wr1 wr2 u1 u2 sm])
  have ls: "leak_step fm st ms fm ?st' ?ms6"
    by (rule leak_step_trans[OF leak_step_mext[OF fr ext] ls5]) simp_all
  show "stmt_post cg' s' fm st ms S res"
    unfolding res st' cg' by (rule stmt_post_ContinueI[OF run nm6 ef fm_kept_refl hp len fs(1) fs(2) wl ls])
qed

end

end
