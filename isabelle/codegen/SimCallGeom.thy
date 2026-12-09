theory SimCallGeom
  imports SimCallEnterRef
begin

(* ========================================================================== *)
(* Stage 6c: locations in mutable cells, as pieces                            *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* The targets of a callee are locations (a cell and a path) in mutable
   cells of the callers. piece (SimClaims.thy) of a tag WT_Target a p q does
   not ask that (a, p, q) be a target of the frame map: it is what can be
   written through the place q of the path p of the cell a. This theory has
   what ownership of the cells says of such pieces:

     loc_piece_in_cell   the piece of a location is inside the piece of its
                         cell: its range in the cell's bytes or in a block
                         that the cell reaches, its blocks among those that
                         the cell reaches; and its range is in none of its
                         own blocks;
     loc_pieces_apart    two locations of one cell that do not alias have
                         disjoint ranges, reach disjoint blocks, and the
                         range of the one is in no block of the other;
     cells_pieces_apart  the same of locations in two cells (from the two
                         lemmas above and mut_owned);
     pieces_ok_targets   so a frame whose write set is its targets has
                         pieces_ok. *)

context codegen_sim
begin

lemma loc_piece_in_cell:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and mut: "a \<in> FM_Mut fm"
    and lp: "lv_place G fm ms a p q"
    and pc: "piece fm st ms (WT_Target a p q) = Some (rg, X)"
  shows "X \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
    and "\<forall>b off. fst rg = MP_Addr b off \<longrightarrow>
           b \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
           \<or> (b = fst (FM_Regions fm ! a) \<and> snd (FM_Regions fm ! a) \<le> off
               \<and> off + snd rg \<le> snd (FM_Regions fm ! a) + gsz genv enc (FM_Typing fm ! a))"
    and "\<not> ptr_in X (fst rg)"
  sorry

lemma loc_pieces_apart:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and mut: "a \<in> FM_Mut fm"
    and lp1: "lv_place G fm ms a p1 q1" and lp2: "lv_place G fm ms a p2 q2"
    and na: "\<not> lvalues_alias (a, p1) (a, p2)"
    and pc1: "piece fm st ms (WT_Target a p1 q1) = Some (rg1, X1)"
    and pc2: "piece fm st ms (WT_Target a p2 q2) = Some (rg2, X2)"
  shows "ptr_regions_disjoint rg1 rg2" and "X1 \<inter> X2 = {}" and "\<not> ptr_in X2 (fst rg1)"
  sorry

lemma cells_pieces_apart:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and m1: "a1 \<in> FM_Mut fm" and m2: "a2 \<in> FM_Mut fm" and ne: "a1 \<noteq> a2"
    and lp1: "lv_place G fm ms a1 p1 q1" and lp2: "lv_place G fm ms a2 p2 q2"
    and pc1: "piece fm st ms (WT_Target a1 p1 q1) = Some (rg1, X1)"
    and pc2: "piece fm st ms (WT_Target a2 p2 q2) = Some (rg2, X2)"
  shows "ptr_regions_disjoint rg1 rg2" and "X1 \<inter> X2 = {}" and "\<not> ptr_in X2 (fst rg1)"
proof -
  let ?c1 = "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) (FM_Regions fm ! a1)"
  let ?c2 = "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a2) (IS_Store st ! a2) (FM_Regions fm ! a2)"
  let ?r1 = "FM_Regions fm ! a1" and ?r2 = "FM_Regions fm ! a2"
  note A = loc_piece_in_cell[OF fr m1 lp1 pc1] and B = loc_piece_in_cell[OF fr m2 lp2 pc2]
  note mo = fr_owned[OF fr, unfolded mut_owned_def, THEN conjunct2, rule_format]
  from mo[OF m1 m2 ne] have rd: "regions_disjoint ?r1 (gsz genv enc (FM_Typing fm ! a1)) ?r2 (gsz genv enc (FM_Typing fm ! a2))"
    and cc: "?c1 \<inter> ?c2 = {}" and r1c2: "fst ?r1 \<notin> ?c2" by blast+
  from mo[OF m2 m1 ne[symmetric]] have r2c1: "fst ?r2 \<notin> ?c1" by blast
  show x: "X1 \<inter> X2 = {}" using A(1) B(1) cc by blast
  show "\<not> ptr_in X2 (fst rg1)"
  proof
    assume "ptr_in X2 (fst rg1)"
    then obtain b off where e: "fst rg1 = MP_Addr b off" and bX: "b \<in> X2" by (rule ptr_in_AddrE)
    from A(2)[rule_format, OF e] have "b \<in> ?c1 \<or> b = fst ?r1" by blast
    with bX B(1) cc r1c2 show False by blast
  qed
  show "ptr_regions_disjoint rg1 rg2"
  proof (cases "fst rg1")
    case MP_Null
    then show ?thesis by (simp add: ptr_regions_disjoint_def)
  next
    case (MP_Addr b1 o1)
    note e1 = this
    show ?thesis
    proof (cases "fst rg2")
      case MP_Null
      then show ?thesis by (simp add: ptr_regions_disjoint_def e1)
    next
      case (MP_Addr b2 o2)
      from A(2)[rule_format, OF e1] B(2)[rule_format, OF MP_Addr] rd cc r1c2 r2c1
      show ?thesis unfolding ptr_regions_disjoint_def e1 MP_Addr regions_disjoint_def by auto
    qed
  qed
qed

(* A frame with no mutable cell of its own (a callee at its entry): its
   pieces are its targets, which are apart from each other. *)
lemma pieces_ok_targets:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and own: "fm_own fm st = {}" and tg: "targets_ok fm st"
    and lp: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> lv_place G fm ms a p q"
  shows "pieces_ok fm st ms"
proof -
  have tags: "wr_tags fm st = {WT_Target a p q | a p q. (a, p, q) \<in> FM_Wr fm}" unfolding wr_tags_def own by simp
  have mut: "a \<in> FM_Mut fm" if "(a, p, q) \<in> FM_Wr fm" for a p q
    using tg[unfolded targets_ok_def, THEN conjunct1, rule_format, OF that] by simp
  have apart: "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {} \<and> \<not> ptr_in X2 (fst rg1)"
    if t1: "(a1, p1, q1) \<in> FM_Wr fm" and t2: "(a2, p2, q2) \<in> FM_Wr fm" and ne: "(a1, p1, q1) \<noteq> (a2, p2, q2)"
      and pc1: "piece fm st ms (WT_Target a1 p1 q1) = Some (rg1, X1)"
      and pc2: "piece fm st ms (WT_Target a2 p2 q2) = Some (rg2, X2)"
    for a1 p1 q1 a2 p2 q2 rg1 X1 rg2 X2
  proof (cases "a1 = a2")
    case True
    with ne have ne': "(p1, q1) \<noteq> (p2, q2)" by simp
    have na: "\<not> lvalues_alias (a1, p1) (a1, p2)"
      by (rule tg[unfolded targets_ok_def, THEN conjunct2, rule_format, OF t1 t2[folded True] ne'])
    note L = loc_pieces_apart[OF fr mut[OF t1] lp[OF t1] lp[OF t2[folded True]] na pc1 pc2[folded True]]
    show ?thesis using L by blast
  next
    case False
    note L = cells_pieces_apart[OF fr mut[OF t1] mut[OF t2] False lp[OF t1] lp[OF t2] pc1 pc2]
    show ?thesis using L by blast
  qed
  show ?thesis
    unfolding pieces_ok_def tags
  proof (intro conjI ballI allI impI)
    fix t rg X assume t: "t \<in> {WT_Target a p q | a p q. (a, p, q) \<in> FM_Wr fm}" and pc: "piece fm st ms t = Some (rg, X)"
    from t obtain a p q where te: "t = WT_Target a p q" and tw: "(a, p, q) \<in> FM_Wr fm" by blast
    note A = loc_piece_in_cell[OF fr mut[OF tw] lp[OF tw] pc[unfolded te]]
    show "X \<subseteq> FM_Heap fm" using A(1) mut_heap[OF fr_owned[OF fr] mut[OF tw]] by blast
    show "\<not> ptr_in (frame_X fm st ms) (fst rg)"
    proof
      assume "ptr_in (frame_X fm st ms) (fst rg)"
      then obtain b off where e: "fst rg = MP_Addr b off" and bX: "b \<in> frame_X fm st ms" by (rule ptr_in_AddrE)
      from bX obtain t' rg' X' where t': "t' \<in> wr_tags fm st" and pc': "piece fm st ms t' = Some (rg', X')"
        and bX': "b \<in> X'" by (rule frame_X_E)
      from t'[unfolded tags] obtain a' p' q' where te': "t' = WT_Target a' p' q'" and tw': "(a', p', q') \<in> FM_Wr fm"
        by blast
      have pin: "ptr_in X' (fst rg)" unfolding e using bX' by simp
      show False
      proof (cases "(a, p, q) = (a', p', q')")
        case True
        then have "X' = X" using pc pc' te te' by simp
        with pin A(3) show False by simp
      next
        case False
        from apart[OF tw tw' False pc[unfolded te] pc'[unfolded te']] pin show False by blast
      qed
    qed
  next
    fix t1 t2 rg1 X1 rg2 X2
    assume t1: "t1 \<in> {WT_Target a p q | a p q. (a, p, q) \<in> FM_Wr fm}"
      and t2: "t2 \<in> {WT_Target a p q | a p q. (a, p, q) \<in> FM_Wr fm}" and ne: "t1 \<noteq> t2"
      and pc1: "piece fm st ms t1 = Some (rg1, X1)" and pc2: "piece fm st ms t2 = Some (rg2, X2)"
    from t1 obtain a1 p1 q1 where te1: "t1 = WT_Target a1 p1 q1" and tw1: "(a1, p1, q1) \<in> FM_Wr fm" by blast
    from t2 obtain a2 p2 q2 where te2: "t2 = WT_Target a2 p2 q2" and tw2: "(a2, p2, q2) \<in> FM_Wr fm" by blast
    have ne': "(a1, p1, q1) \<noteq> (a2, p2, q2)" using ne te1 te2 by auto
    note L = apart[OF tw1 tw2 ne' pc1[unfolded te1] pc2[unfolded te2]]
    show "ptr_regions_disjoint rg1 rg2" using L by blast
    show "X1 \<inter> X2 = {}" using L by blast
  qed
qed

end

end
