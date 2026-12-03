theory SimStmtSwapFrame
  imports SimStmtChange SimPlaceSwap
begin

(* ========================================================================== *)
(* The simulation of statements: the two writes of a swap                     *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

(* A swap writes at two places of the frame's write set. The relation and
   the invariant after it are those of frame_change (SimStmtChange.thy).
   This theory shows the hypotheses of frame_change for two writes. *)

context codegen_sim
begin

section \<open>Two writes inside a write set: the memory, and the protected cells\<close>

(* prot_write (SimStmtPlace.thy) for a write set that is given, and for a
   write of no bytes: a cell whose bytes and the ranges it reads are apart
   from the ranges of R, which is in no block of X and reaches none, is as
   it was after a write inside R or in a block of X. *)
lemma prot_write_gen:
  assumes p1': "\<forall>rg \<in> R. ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg"
    and p2': "\<forall>rg \<in> R. \<forall>rg' \<in> cell_ranges mem ty v r. ptr_regions_disjoint rg' rg"
    and p3: "fst r \<notin> X" and p4: "cell_reach genv enc mem ty v r \<inter> X = {}"
    and cr: "cell_rep genv enc hmap mem ty v r"
    and wr: "mem_write mem (MP_Addr b off) new = Some mem'"
    and ri: "new = [] \<or> range_in (MP_Addr b off, length new) R X"
  shows "cell_rep genv enc hmap mem' ty v r"
    and "cell_reach genv enc mem' ty v r = cell_reach genv enc mem ty v r"
    and "cell_ranges mem' ty v r = cell_ranges mem ty v r"
proof -
  note p1 = p1'[rule_format] and p2 = p2'[rule_format]
  have "cell_rep genv enc hmap mem' ty v r \<and> cell_reach genv enc mem' ty v r = cell_reach genv enc mem ty v r
        \<and> cell_ranges mem' ty v r = cell_ranges mem ty v r"
  proof (cases "new = []")
    case True
    have "mem' = mem" by (rule write_empty[OF wr[unfolded True]])
    with cr show ?thesis by simp
  next
    case False
    from cell_rep_bytes[OF cr] obtain bs where
      rd: "mem_read mem (region_ptr r) (gsz genv enc ty) = Some bs"
      and rep: "rep_val genv enc hmap mem ty v bs" by blast
    have crg: "cell_ranges mem ty v r = reach_ranges genv enc mem ty v bs"
      using rd by (simp add: cell_ranges_def region_bytes_def)
    have crc: "cell_reach genv enc mem ty v r = reach_blocks genv enc mem ty v bs"
      using rd by (simp add: cell_reach_def region_bytes_def)
    from ri False have w: "b \<in> X \<or> (\<exists>off' n'. (MP_Addr b off', n') \<in> R \<and> off' \<le> off \<and> off + length new \<le> off' + n')"
      unfolding range_in_def by simp
    have dj: "ptr_regions_disjoint (region_ptr r, gsz genv enc ty) (MP_Addr b off, length new)"
      using w
    proof
      assume "b \<in> X"
      with p3 have "fst r \<noteq> b" by blast
      then show ?thesis by (simp add: ptr_regions_disjoint_def region_ptr_def)
    next
      assume "\<exists>off' n'. (MP_Addr b off', n') \<in> R \<and> off' \<le> off \<and> off + length new \<le> off' + n'"
      then obtain off' n' where rg: "(MP_Addr b off', n') \<in> R"
        and le: "off' \<le> off" "off + length new \<le> off' + n'" by blast
      show ?thesis by (rule ptr_regions_disjoint_sub[OF p1[OF rg] le])
    qed
    have dj': "ptr_regions_disjoint (pp, n) (MP_Addr b off, length new)"
      if pn: "(pp, n) \<in> reach_ranges genv enc mem ty v bs" for pp n
      using w
    proof
      assume bx: "b \<in> X"
      from reach_ranges_Addr[OF pn] obtain b' off' where pe: "pp = MP_Addr b' off'" by blast
      with pn have "b' \<in> reach_blocks genv enc mem ty v bs" unfolding reach_ranges_blocks by blast
      with p4[unfolded crc] bx have "b' \<noteq> b" by blast
      then show ?thesis unfolding pe ptr_regions_disjoint_def by simp
    next
      assume "\<exists>off' n'. (MP_Addr b off', n') \<in> R \<and> off' \<le> off \<and> off + length new \<le> off' + n'"
      then obtain off' n' where rg: "(MP_Addr b off', n') \<in> R"
        and le: "off' \<le> off" "off + length new \<le> off' + n'" by blast
      show ?thesis by (rule ptr_regions_disjoint_sub[OF p2[OF rg pn[folded crg]] le])
    qed
    note w' = rep_val_ranges_write[OF venc rd rep wr dj dj']
    have a: "cell_rep genv enc hmap mem' ty v r"
      unfolding cell_rep_def region_bytes_def using w'(1,2) by blast
    have b: "cell_reach genv enc mem' ty v r = cell_reach genv enc mem ty v r"
      unfolding crc using w'(1,4) by (simp add: cell_reach_def region_bytes_def)
    have c: "cell_ranges mem' ty v r = cell_ranges mem ty v r"
      unfolding crg using w'(1,3) by (simp add: cell_ranges_def region_bytes_def)
    from a b c show ?thesis by (intro conjI)
  qed
  then show "cell_rep genv enc hmap mem' ty v r"
    and "cell_reach genv enc mem' ty v r = cell_reach genv enc mem ty v r"
    and "cell_ranges mem' ty v r = cell_ranges mem ty v r" by blast+
qed

(* A cell that the sharing clause protects is as it was after two writes
   inside the write set. (The second write is made in the memory that the
   first one leaves; the write set is that of the start.) *)
lemma prot_two_writes:
  fixes ms :: "'w MState"
  assumes pr: "prot_ok fm st ms ty v r" and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) n1 = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) n2 = Some mem2"
    and ri1: "n1 = [] \<or> range_in (MP_Addr ba offa, length n1) (frame_R fm st ms) (frame_X fm st ms)"
    and ri2: "n2 = [] \<or> range_in (MP_Addr bb offb, length n2) (frame_R fm st ms) (frame_X fm st ms)"
  shows "cell_rep genv enc hmap mem2 ty v r
         \<and> cell_reach genv enc mem2 ty v r = cell_reach genv enc (MS_Mem ms) ty v r
         \<and> cell_ranges mem2 ty v r = cell_ranges (MS_Mem ms) ty v r"
proof -
  from pr have p1: "\<forall>rg \<in> frame_R fm st ms. ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg"
    and p2: "\<forall>rg \<in> frame_R fm st ms. \<forall>rg' \<in> cell_ranges (MS_Mem ms) ty v r. ptr_regions_disjoint rg' rg"
    and p3: "fst r \<notin> frame_X fm st ms"
    and p4: "cell_reach genv enc (MS_Mem ms) ty v r \<inter> frame_X fm st ms = {}"
    unfolding prot_ok_def by blast+
  note a = prot_write_gen[OF p1 p2 p3 p4 cr wr1 ri1]
  note b = prot_write_gen[OF p1 p2[folded a(3)] p3 p4[folded a(2)] a(1) wr2 ri2]
  show ?thesis using b(1) b(2)[unfolded a(2)] b(3)[unfolded a(3)] by (intro conjI)
qed

(* The memory after two writes inside a write set. *)
lemma two_writes_frame:
  fixes ms :: "'w MState"
  assumes wf: "mem_wf (MS_Mem ms)"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) n1 = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) n2 = Some mem2"
    and ri1: "n1 = [] \<or> range_in (MP_Addr ba offa, length n1) R X"
    and ri2: "n2 = [] \<or> range_in (MP_Addr bb offb, length n2) R X"
  shows "MM_Next mem2 = MM_Next (MS_Mem ms)" and "mem_wf mem2"
    and "\<And>pr n. ptr_range_ok (MS_Mem ms) pr n \<Longrightarrow> ptr_range_ok mem2 pr n"
    and "ext_frame R X ms (ms \<lparr> MS_Mem := mem2 \<rparr>)"
proof -
  show "MM_Next mem2 = MM_Next (MS_Mem ms)" using mem_write_next[OF wr1] mem_write_next[OF wr2] by simp
  show "mem_wf mem2" by (rule mem_wf_write[OF mem_wf_write[OF wf wr1] wr2])
  show "ptr_range_ok mem2 pr n" if "ptr_range_ok (MS_Mem ms) pr n" for pr n
    by (rule ptr_range_ok_write[OF wr2 ptr_range_ok_write[OF wr1 that]])
  have e1: "ext_frame R X ms (ms \<lparr> MS_Mem := mem1 \<rparr>)"
  proof (cases "n1 = []")
    case True
    have "mem1 = MS_Mem ms" by (rule write_empty[OF wr1[unfolded True]])
    then show ?thesis by simp
  next
    case False
    with ri1 have "range_in (MP_Addr ba offa, length n1) R X" by simp
    then show ?thesis by (rule ext_frame_write[OF ext_frame_refl wf wr1 disjI1])
  qed
  show "ext_frame R X ms (ms \<lparr> MS_Mem := mem2 \<rparr>)"
  proof (cases "n2 = []")
    case True
    have "mem2 = mem1" by (rule write_empty[OF wr2[unfolded True]])
    with e1 show ?thesis by simp
  next
    case False
    with ri2 have r: "range_in (MP_Addr bb offb, length n2) R X" by simp
    have w2: "mem_write (MS_Mem (ms \<lparr> MS_Mem := mem1 \<rparr>)) (MP_Addr bb offb) n2 = Some mem2" using wr2 by simp
    from ext_frame_write[OF e1 wf w2 disjI1[OF r]] show ?thesis by simp
  qed
qed

section \<open>A writable place\<close>

(* A piece other than the one that a range is in (inside its bytes, or in a
   block that it reaches) is apart from the range. *)
lemma piece_apart:
  fixes ms :: "'w MState"
  assumes si: "stmt_inv cg fm st ms"
    and t0: "t0 \<in> wr_tags fm st" and pc0: "piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)"
    and w: "(b = b0 \<and> off0 \<le> off \<and> off + n \<le> off0 + n0) \<or> b \<in> X0"
    and t: "t \<in> wr_tags fm st" and ne: "t \<noteq> t0" and pc: "piece fm st ms t = Some (rg, X)"
  shows "ptr_regions_disjoint rg (MP_Addr b off, n)" and "b \<notin> X"
proof -
  note po = si_pieces[OF si, unfolded pieces_ok_def]
  from po[THEN conjunct2, rule_format, OF t t0 ne pc pc0]
  have dj0: "ptr_regions_disjoint rg (MP_Addr b0 off0, n0)" and XX: "X \<inter> X0 = {}" by blast+
  from po[THEN conjunct1, rule_format, OF t pc] have nin: "\<not> ptr_in (frame_X fm st ms) (fst rg)" by blast
  from po[THEN conjunct1, rule_format, OF t0 pc0] have nin0: "b0 \<notin> frame_X fm st ms" by simp
  note Xs = frame_X_I[OF t pc] and X0s = frame_X_I[OF t0 pc0]
  show "ptr_regions_disjoint rg (MP_Addr b off, n)"
    using w
  proof
    assume a: "b = b0 \<and> off0 \<le> off \<and> off + n \<le> off0 + n0"
    show ?thesis using ptr_regions_disjoint_sub[OF dj0, of off n] a by blast
  next
    assume "b \<in> X0"
    with X0s have "b \<in> frame_X fm st ms" by blast
    with nin show ?thesis unfolding ptr_regions_disjoint_def by (cases "fst rg") auto
  qed
  show "b \<notin> X" using w nin0 Xs XX by blast
qed

(* The setting of a store through a writable location (SimStmtStore.thy)
   without the value that is stored: the cell adr, a path in it to a leaf
   vo of complete type, and a place of the path. What is said here is where
   the leaf is. *)
context
  fixes cg :: CGEnv and fm :: FrameMap and st :: "'w InterpState" and ms :: "'w MState"
    and adr :: nat and path :: "LValuePath list" and G :: "nat set"
    and ty' :: CoreType and vo :: CoreValue and b off :: nat
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and adr: "adr < length (IS_Store st)"
    and wl: "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
    and pl: "lv_place G fm ms adr path (MP_Addr b off)"
    and tp: "type_at_path genv (FM_Typing fm ! adr) path = Some ty'" and cty: "is_complete_type ty'"
    and go: "get_value_at_path (IS_Store st ! adr) path = Inr vo"
begin

lemma wp_mut: "adr \<in> FM_Mut fm"
  using wl fm_ownD(3) target_facts(3)[OF fr si] by blast

lemmas wp_plain = mut_plain[OF fr_owned[OF fr] wp_mut]
lemmas wp_cT = mut_complete[OF fr_owned[OF fr] wp_mut]

lemma wp_po:
  "place_of G genv enc (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path (MP_Addr b off)"
  using pl by (simp add: lv_place_plain[OF wp_plain])

(* The cell is a value at its place that owns what it reaches. *)
lemma wp_cell:
  "\<exists>bsc. own_at (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) (IS_Store st ! adr) bsc
     \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
         = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
proof -
  from mut_cell_bytes[OF fr wp_mut] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and nbc: "fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    by (elim exE conjE)
  have own: "own_at (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) (IS_Store st ! adr) bsc"
    by (rule own_atI[OF rdc repc ownc]) (use nbc in \<open>simp add: region_ptr_def\<close>)
  with crc show ?thesis by blast
qed

(* The leaf: it owns what it reaches, which the cell reaches; and it is in
   the region of the cell or in a block that the cell reaches. *)
lemma wp_leaf:
  "\<exists>bso. mem_read (MS_Mem ms) (MP_Addr b off) (gsz genv enc ty') = Some bso
     \<and> own_at (MS_Mem ms) ty' (MP_Addr b off) vo bso
     \<and> reach_blocks genv enc (MS_Mem ms) ty' vo bso
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
     \<and> (gsz genv enc ty' = 0
        \<or> b \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
        \<or> (b = fst (FM_Regions fm ! adr) \<and> snd (FM_Regions fm ! adr) \<le> off
            \<and> off + gsz genv enc ty' \<le> snd (FM_Regions fm ! adr) + gsz genv enc (FM_Typing fm ! adr)))"
proof -
  from wp_cell obtain bsc where
    own: "own_at (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) (IS_Store st ! adr) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc" by blast
  note nd = node_solid[OF solid_complete[OF wp_cT] own]
  from node_leaf[OF nd wp_po tp cty go] show ?thesis unfolding crc by (auto simp: region_ptr_def)
qed

(* The leaf is below a target: it is inside the range of the target's
   piece, or in a block that the piece reaches. (target_update_own for the
   write of the bytes that are there.) *)
lemma wp_target_in:
  assumes t: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest" and ne: "gsz genv enc ty' \<noteq> 0"
  shows "\<exists>b0 off0 n0 X0. piece fm st ms (WT_Target adr p0 q00) = Some ((MP_Addr b0 off0, n0), X0)
           \<and> ((b = b0 \<and> off0 \<le> off \<and> off + gsz genv enc ty' \<le> off0 + n0) \<or> b \<in> X0)"
proof -
  from wp_cell obtain bsc where
    ownc: "own_at (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) (IS_Store st ! adr) bsc" by blast
  note oc = own_atD[OF ownc]
  from wp_leaf obtain bso where rdo: "mem_read (MS_Mem ms) (MP_Addr b off) (gsz genv enc ty') = Some bso"
    and ownl: "own_at (MS_Mem ms) ty' (MP_Addr b off) vo bso" by blast
  note ol = own_atD[OF ownl]
  have leno: "length bso = gsz genv enc ty'" by (rule mem_read_len[OF rdo])
  from mem_read_write_ex[OF rdo leno] obtain m0 where wr0: "mem_write (MS_Mem ms) (MP_Addr b off) bso = Some m0" by blast
  note pop = target_facts(7)[OF fr si t]
  from target_facts(8)[OF fr si t] obtain ty1 v1 bs1 where
    tp1: "type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1"
    and gp: "get_value_at_path (IS_Store st ! adr) p0 = Inr v1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and pc: "piece fm st ms (WT_Target adr p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    by (elim exE conjE)
  have tag: "WT_Target adr p0 q00 \<in> wr_tags fm st" using t by simp
  have nb1: "is_complete_type ty1
             \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
  proof (intro allI impI)
    fix b0 off0 assume c1: "is_complete_type ty1" and q00: "q00 = MP_Addr b0 off0"
    have pc': "piece fm st ms (WT_Target adr p0 q00)
               = Some ((MP_Addr b0 off0, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
      using pc c1 by (simp add: wr_range_def wr_reach_def q00)
    from si_pieces[OF si, unfolded pieces_ok_def, THEN conjunct1, rule_format, OF tag pc']
    have "\<not> ptr_in (frame_X fm st ms) (MP_Addr b0 off0)" by simp
    with frame_X_I[OF tag pc'] show "b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1" by auto
  qed
  have nbc': "\<forall>bc offc. region_ptr (FM_Regions fm ! adr) = MP_Addr bc offc
                \<longrightarrow> bc \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    using oc(4) by blast
  have nbl: "bso = [] \<or> b \<notin> reach_blocks genv enc (MS_Mem ms) ty' vo bso" using ol(4)[OF refl] by blast
  note us = update_self[OF go[unfolded pa]]
  let ?Xo = "reach_blocks genv enc (MS_Mem ms) ty' vo bso"
  have "\<exists>wp. get_value_at_path (IS_Store st ! adr) p0 = Inr wp
     \<and> ((bso = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
        \<or> (is_complete_type ty1 \<and> upd_gen (MS_Mem ms) m0 b off (length bso) {} ?Xo ?Xo ty1 q00 v1 bs1 wp)
        \<or> (\<exists>elemTy dims dimsN blk od data.
              ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
              \<and> dims_all_fixed dimsN
              \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
              \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
              \<and> wr_reach (MS_Mem ms) ty1 v1 bs1 = reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data
              \<and> upd_gen (MS_Mem ms) m0 b off (length bso) {} ?Xo ?Xo (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp))"
    by (rule target_update_own[OF wr0 cty ol(2) ol(3) nbl go[unfolded pa] rdo wp_cT oc(1) oc(2) oc(3) nbc'
               wp_po[unfolded pa] tp[unfolded pa] us pop tp1 gp rd1 nb1])
  then obtain wp where
    D: "(bso = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
        \<or> (is_complete_type ty1 \<and> upd_gen (MS_Mem ms) m0 b off (length bso) {} ?Xo ?Xo ty1 q00 v1 bs1 wp)
        \<or> (\<exists>elemTy dims dimsN blk od data.
              ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
              \<and> dims_all_fixed dimsN
              \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
              \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
              \<and> wr_reach (MS_Mem ms) ty1 v1 bs1 = reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data
              \<and> upd_gen (MS_Mem ms) m0 b off (length bso) {} ?Xo ?Xo (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp)"
    by (elim exE conjE)
  have ne': "bso \<noteq> []" using ne leno by auto
  from D ne' consider
     (c) "is_complete_type ty1" "upd_gen (MS_Mem ms) m0 b off (length bso) {} ?Xo ?Xo ty1 q00 v1 bs1 wp"
   | (v) elemTy dimsN blk od data where
        "wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))"
        "wr_reach (MS_Mem ms) ty1 v1 bs1 = reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data"
        "upd_gen (MS_Mem ms) m0 b off (length bso) {} ?Xo ?Xo (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp"
    by blast
  then show ?thesis
  proof cases
    case c
    from upd_genD(2)[OF c(2)] ne
    have w: "b \<in> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1
          \<or> (\<exists>off0. q00 = MP_Addr b off0 \<and> off0 \<le> off \<and> off + gsz genv enc ty' \<le> off0 + gsz genv enc ty1)"
      unfolding leno by simp
    from mem_read_Some_block[OF rd1] obtain b00 off00 where q00: "q00 = MP_Addr b00 off00" by blast
    have pc': "piece fm st ms (WT_Target adr p0 q00)
               = Some ((MP_Addr b00 off00, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
      using pc c(1) by (simp add: wr_range_def wr_reach_def q00)
    show ?thesis using pc' w unfolding q00 by blast
  next
    case (v elemTy dimsN blk od data)
    from upd_genD(2)[OF v(3)] ne
    have w: "b \<in> reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data
          \<or> (\<exists>off0. MP_Addr blk od = MP_Addr b off0 \<and> off0 \<le> off
                 \<and> off + gsz genv enc ty' \<le> off0 + gsz genv enc (CoreTy_Array elemTy dimsN))"
      unfolding leno by simp
    have pc': "piece fm st ms (WT_Target adr p0 q00)
               = Some ((MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN)),
                       reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data)"
      using pc unfolding v(1) v(2) .
    show ?thesis using pc' w by blast
  qed
qed

(* The piece of the write set that the leaf is in. *)
lemma wp_written:
  assumes ne: "gsz genv enc ty' \<noteq> 0"
  shows "\<exists>t0 b0 off0 n0 X0. t0 \<in> wr_tags fm st \<and> piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)
           \<and> ((b = b0 \<and> off0 \<le> off \<and> off + gsz genv enc ty' \<le> off0 + n0) \<or> b \<in> X0)
           \<and> ((t0 = WT_Cell adr \<and> adr \<in> fm_own fm st)
              \<or> (\<exists>p0 q00 rest. t0 = WT_Target adr p0 q00 \<and> (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest))"
  using wl
proof
  assume own: "adr \<in> fm_own fm st"
  have tag: "WT_Cell adr \<in> wr_tags fm st" using own by simp
  have pc: "piece fm st ms (WT_Cell adr)
            = Some ((MP_Addr (fst (FM_Regions fm ! adr)) (snd (FM_Regions fm ! adr)), gsz genv enc (FM_Typing fm ! adr)),
                    cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr))"
    by (simp add: cell_range_def region_ptr_def)
  from wp_leaf ne
  have w: "(b = fst (FM_Regions fm ! adr) \<and> snd (FM_Regions fm ! adr) \<le> off
            \<and> off + gsz genv enc ty' \<le> snd (FM_Regions fm ! adr) + gsz genv enc (FM_Typing fm ! adr))
         \<or> b \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"
    by blast
  show ?thesis
    by (rule exI[of _ "WT_Cell adr"], rule exI[of _ "fst (FM_Regions fm ! adr)"],
        rule exI[of _ "snd (FM_Regions fm ! adr)"], rule exI[of _ "gsz genv enc (FM_Typing fm ! adr)"],
        rule exI[of _ "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"])
       (use tag pc w own in blast)
next
  assume "\<exists>p0 q00 rest. (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest"
  then obtain p0 q00 rest where t: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest" by blast
  from wp_target_in[OF t pa ne] obtain b0 off0 n0 X0 where
    pc: "piece fm st ms (WT_Target adr p0 q00) = Some ((MP_Addr b0 off0, n0), X0)"
    and w: "(b = b0 \<and> off0 \<le> off \<and> off + gsz genv enc ty' \<le> off0 + n0) \<or> b \<in> X0"
    by (elim exE conjE)
  have tag: "WT_Target adr p0 q00 \<in> wr_tags fm st" using t by simp
  show ?thesis
    by (rule exI[of _ "WT_Target adr p0 q00"], rule exI[of _ b0], rule exI[of _ off0],
        rule exI[of _ n0], rule exI[of _ X0])
       (use tag pc w t pa in blast)
qed

(* The leaf is inside the write set. *)
lemma wp_ri:
  "gsz genv enc ty' = 0 \<or> range_in (MP_Addr b off, gsz genv enc ty') (frame_R fm st ms) (frame_X fm st ms)"
proof (cases "gsz genv enc ty' = 0")
  case True
  then show ?thesis by blast
next
  case False
  from wp_written[OF False] obtain t0 b0 off0 n0 X0 where tag: "t0 \<in> wr_tags fm st"
    and pc: "piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)"
    and w: "(b = b0 \<and> off0 \<le> off \<and> off + gsz genv enc ty' \<le> off0 + n0) \<or> b \<in> X0"
    by (elim exE conjE)
  have "range_in (MP_Addr b off, gsz genv enc ty') (frame_R fm st ms) (frame_X fm st ms)"
    by (rule range_inI[OF refl w frame_R_I[OF tag pc] frame_X_I[OF tag pc]])
  then show ?thesis by blast
qed

end


end

end
