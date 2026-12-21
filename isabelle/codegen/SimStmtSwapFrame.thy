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

(* The piece of a write set that a location is below: its own cell, or a
   target of a ref whose path the path of the location extends. *)
definition wr_below :: "WrTag \<Rightarrow> nat \<Rightarrow> LValuePath list \<Rightarrow> bool" where
  "wr_below t adr path \<longleftrightarrow>
     (case t of WT_Cell c \<Rightarrow> c = adr | WT_Target a p0 q \<Rightarrow> a = adr \<and> (\<exists>rest. path = p0 @ rest))"

lemma wr_below_simps [simp]:
  "wr_below (WT_Cell c) adr path \<longleftrightarrow> c = adr"
  "wr_below (WT_Target a p0 q) adr path \<longleftrightarrow> a = adr \<and> (\<exists>rest. path = p0 @ rest)"
  by (simp_all add: wr_below_def)

(* What two parts of a write set reach after an exchange of two leaves: each
   keeps what it reached without the two leaves, the part that holds the
   second leaf gets what the first leaf reached, and the part that holds
   the first leaf what the second reached. Two parts that reached different
   blocks still do. (ha: the part holds the first leaf; hb: the second.) *)
lemma swap_bounds_disjoint:
  fixes X X' N N' La Lb :: "nat set"
  assumes XX: "X \<inter> X' = {}"
    and N: "N \<subseteq> (X - (La \<union> Lb)) \<union> (if hb then La else {}) \<union> (if ha then Lb else {})"
    and N': "N' \<subseteq> (X' - (La \<union> Lb)) \<union> (if hb' then La else {}) \<union> (if ha' then Lb else {})"
    and e1: "\<not> (ha \<and> ha')" and e2: "\<not> (hb \<and> hb')"
    and ab: "(ha \<and> hb') \<or> (ha' \<and> hb) \<longrightarrow> La \<inter> Lb = {}"
  shows "N \<inter> N' = {}"
proof (rule ccontr)
  assume "N \<inter> N' \<noteq> {}"
  then obtain x where x: "x \<in> N" and x': "x \<in> N'" by blast
  from N x have A: "(x \<in> X \<and> x \<notin> La \<and> x \<notin> Lb) \<or> (hb \<and> x \<in> La) \<or> (ha \<and> x \<in> Lb)"
    by (auto split: if_splits)
  from N' x' have B: "(x \<in> X' \<and> x \<notin> La \<and> x \<notin> Lb) \<or> (hb' \<and> x \<in> La) \<or> (ha' \<and> x \<in> Lb)"
    by (auto split: if_splits)
  from A B XX e1 e2 ab show False by blast
qed

(* A range that is apart from a piece (from its bytes, and in no block that
   it reaches) is apart from a range inside the piece. *)
lemma inside_apart:
  assumes dj: "ptr_regions_disjoint (MP_Addr b0 off0, n0) (MP_Addr ba offa, n)" and nx: "ba \<notin> X0"
    and w: "(bb = b0 \<and> off0 \<le> offb \<and> offb + n \<le> off0 + n0) \<or> bb \<in> X0"
  shows "ptr_regions_disjoint (MP_Addr ba offa, n) (MP_Addr bb offb, n)"
  using assms unfolding ptr_regions_disjoint_def by auto

context codegen_sim
begin

section \<open>Helpers\<close>

(* A value without bytes reaches no block. *)
lemma reach_no_bytes:
  assumes "rep_val genv enc hmap mem ty v []"
  shows "reach_blocks genv enc mem ty v [] = {}"
  using reach_blocks_zero[OF venc, where n = 0 and env = genv and hmap = hmap and mem = mem and ty = ty and v = v]
    assms by simp

(* Two writes that are apart, or that write nothing, can be made in either
   order. *)
lemma two_writes_commute:
  assumes w1: "mem_write mem (MP_Addr b1 o1) n1 = Some m1" and w2: "mem_write m1 (MP_Addr b2 o2) n2 = Some m12"
    and dj: "(n1 = [] \<and> n2 = []) \<or> ptr_regions_disjoint (MP_Addr b1 o1, length n1) (MP_Addr b2 o2, length n2)"
  shows "\<exists>m2. mem_write mem (MP_Addr b2 o2) n2 = Some m2 \<and> mem_write m2 (MP_Addr b1 o1) n1 = Some m12"
  using dj
proof
  assume e: "n1 = [] \<and> n2 = []"
  have a: "m1 = mem" by (rule write_empty[OF w1[unfolded conjunct1[OF e]]])
  have b: "m12 = m1" by (rule write_empty[OF w2[unfolded conjunct2[OF e]]])
  have w1': "mem_write mem (MP_Addr b1 o1) n1 = Some m12" using w1 a b by simp
  have w2': "mem_write mem (MP_Addr b2 o2) n2 = Some mem" using w2 a b by simp
  show ?thesis using w1' w2' by blast
next
  assume "ptr_regions_disjoint (MP_Addr b1 o1, length n1) (MP_Addr b2 o2, length n2)"
  then show ?thesis by (rule mem_write_commute[OF w1 w2])
qed

section \<open>Two writes inside a write set: the memory, and the protected cells\<close>

(* prot_write (SimStmtPlace.thy) for a write set that is given, and for a
   write of no bytes: a cell whose bytes and the ranges it reads are apart
   from the ranges of R, which is in no block of X and reaches none, is as
   it was after a write inside R or in a block of X. *)
lemma prot_write_gen:
  assumes p1': "\<forall>rg \<in> R. placeless ty \<or> ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg"
    and p2': "\<forall>rg \<in> R. \<forall>rg' \<in> cell_ranges mem ty v r. ptr_regions_disjoint rg' rg"
    and p3: "fst r \<notin> X" and p4: "cell_reach genv enc mem ty v r \<inter> X = {}"
    and cr: "cell_rep genv enc hmap mem ty v r"
    and wr: "mem_write mem (MP_Addr b off) new = Some mem'"
    and ri: "new = [] \<or> range_in (MP_Addr b off, length new) R X"
  shows "cell_rep genv enc hmap mem' ty v r"
    and "cell_reach genv enc mem' ty v r = cell_reach genv enc mem ty v r"
    and "cell_ranges mem' ty v r = cell_ranges mem ty v r"
proof -
  note p2 = p2'[rule_format]
  have "cell_rep genv enc hmap mem' ty v r \<and> cell_reach genv enc mem' ty v r = cell_reach genv enc mem ty v r
        \<and> cell_ranges mem' ty v r = cell_ranges mem ty v r"
  proof (cases "new = [] \<or> placeless ty")
    case True
    then show ?thesis
    proof
      assume ne: "new = []"
      have "mem' = mem" by (rule write_empty[OF wr[unfolded ne]])
      with cr show ?thesis by simp
    next
      assume pl: "placeless ty"
      show ?thesis using placeless_write[OF pl cr wr] by (intro conjI)
    qed
  next
    case F0: False
    then have False: "new \<noteq> []" and npl: "\<not> placeless ty" by simp_all
    have p1: "ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg" if "rg \<in> R" for rg
      using p1'[rule_format, OF that] npl by simp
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
  from pr have p1: "\<forall>rg \<in> frame_R fm st ms. placeless ty \<or> ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg"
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

section \<open>A target of a ref\<close>

(* What the theorems about a target (SimPlaceSwap.thy) assume of it: the
   cell that it is in, its recorded place, its value and its bytes. *)
lemma target_pack:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and t: "(a, p0, q00) \<in> FM_Wr fm"
  shows "\<exists>ty1 v1 bs1 bsc.
           is_complete_type (FM_Typing fm ! a)
         \<and> mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a)) (gsz genv enc (FM_Typing fm ! a)) = Some bsc
         \<and> rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc
         \<and> val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc
         \<and> (\<forall>bc offc. region_ptr (FM_Regions fm ! a) = MP_Addr bc offc
               \<longrightarrow> bc \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc)
         \<and> place_of (FM_Foot fm) genv enc (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p0 q00
         \<and> type_at_path genv (FM_Typing fm ! a) p0 = Some ty1
         \<and> get_value_at_path (IS_Store st ! a) p0 = Inr v1
         \<and> mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1
         \<and> (is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1))
         \<and> piece fm st ms (WT_Target a p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
proof -
  note tf = target_facts[OF fr si t]
  from mut_cell_bytes[OF fr tf(3)] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a)) (gsz genv enc (FM_Typing fm ! a)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and nbc: "fst (FM_Regions fm ! a) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    by (elim exE conjE)
  from tf(8) obtain ty1 v1 bs1 where
    tp1: "type_at_path genv (FM_Typing fm ! a) p0 = Some ty1"
    and gp: "get_value_at_path (IS_Store st ! a) p0 = Inr v1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and rep1: "rep_val genv enc hmap (MS_Mem ms) ty1 v1 bs1"
    and pc: "piece fm st ms (WT_Target a p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    by (elim exE conjE)
  have tag: "WT_Target a p0 q00 \<in> wr_tags fm st" using t by simp
  have nb1: "is_complete_type ty1
             \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
  proof (intro allI impI)
    fix b0 off0 assume c1: "is_complete_type ty1" and q00: "q00 = MP_Addr b0 off0"
    show "b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
    proof (cases "empty_array ty1")
      case True
      from empty_array_rep(2)[OF rep1 True, of "MS_Mem ms"] show ?thesis by simp
    next
      case nem: False
      have pc': "piece fm st ms (WT_Target a p0 q00)
                 = Some ((MP_Addr b0 off0, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
        using pc c1 nem by (simp add: wr_range_def wr_reach_def q00)
      from si_pieces[OF si, unfolded pieces_ok_def, THEN conjunct1, rule_format, OF tag pc']
      have "\<not> ptr_in (frame_X fm st ms) (MP_Addr b0 off0)" by simp
      with frame_X_I[OF tag pc'] show ?thesis by auto
    qed
  qed
  have nbc': "\<forall>bc offc. region_ptr (FM_Regions fm ! a) = MP_Addr bc offc
                \<longrightarrow> bc \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    using nbc by (simp add: region_ptr_def)
  show ?thesis
    using mut_complete[OF fr_owned[OF fr] tf(3)] rdc repc ownc nbc' tf(7) tp1 gp rd1 nb1 pc by (intro exI conjI)
qed

(* How a target is seen after writes below it (the conclusions of
   exchange_target and of target_part_gen, SimPlaceSwap.thy): it has no
   elements (and then nothing was written: Zc), or its node holds the new
   value wp at the path of the target, which reaches no more than F of what
   the node reached. *)
definition tgt_after :: "MMem \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> MByte list \<Rightarrow> CoreValue \<Rightarrow> CoreValue
                         \<Rightarrow> bool \<Rightarrow> (nat set \<Rightarrow> nat set) \<Rightarrow> bool" where
  "tgt_after mem0 mem2 ty1 q00 bs1 v1 wp Zc F \<longleftrightarrow>
     (Zc \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
     \<or> (\<exists>tyN qN bsN bs''. is_complete_type tyN
           \<and> wr_range ty1 q00 bs1 = (qN, gsz genv enc tyN)
           \<and> wr_reach mem0 ty1 v1 bs1 = reach_blocks genv enc mem0 tyN v1 bsN
           \<and> (is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1)
           \<and> (\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
              \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                     \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN))
           \<and> mem_read mem2 qN (gsz genv enc tyN) = Some bs'' \<and> rep_val genv enc hmap mem2 tyN wp bs''
           \<and> reach_blocks genv enc mem2 tyN wp bs'' \<subseteq> F (reach_blocks genv enc mem0 tyN v1 bsN)
           \<and> val_owned genv enc mem2 tyN wp bs'')"

(* The piece of such a target in the new state: it has the range it had,
   and reaches no more than F of what it reached. (The descriptor of a view
   is not written: dsc.) *)
lemma piece_after:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes tp1: "type_at_path genv (FM_Typing fm ! a) p0 = Some ty1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and gw: "get_value_at_path (s2 ! a) p0 = Inr wp"
    and dsc: "\<not> is_complete_type ty1 \<longrightarrow> mem_read m' q00 (gsz genv enc ty1) = Some bs1"
    and zm: "Zc \<longrightarrow> m' = MS_Mem ms"
    and zF: "Zc \<longrightarrow> wr_reach (MS_Mem ms) ty1 v1 bs1 \<subseteq> F (wr_reach (MS_Mem ms) ty1 v1 bs1)"
    and T: "tgt_after (MS_Mem ms) m' ty1 q00 bs1 v1 wp Zc F"
  shows "\<exists>X2. piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) (WT_Target a p0 q00)
                 = Some (wr_range ty1 q00 bs1, X2)
              \<and> X2 \<subseteq> F (wr_reach (MS_Mem ms) ty1 v1 bs1)"
  using T[unfolded tgt_after_def]
proof (elim disjE exE conjE)
  fix al sizes al'
  assume z: "Zc" and v1e: "v1 = CV_Array al sizes fmempty" and wpe: "wp = CV_Array al' sizes fmempty"
  have m: "m' = MS_Mem ms" using zm z by blast
  have e: "wr_reach (MS_Mem ms) ty1 wp bs1 = wr_reach (MS_Mem ms) ty1 v1 bs1"
    unfolding v1e wpe wr_reach_def by simp
  have "piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) (WT_Target a p0 q00)
        = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    using tp1 gw rd1 e by (simp add: piece_def m)
  with zF z show ?thesis by blast
next
  fix tyN qN bsN bs''
  assume rr: "wr_reach (MS_Mem ms) ty1 v1 bs1 = reach_blocks genv enc (MS_Mem ms) tyN v1 bsN"
    and k1: "is_complete_type ty1 \<longrightarrow> tyN = ty1 \<and> qN = q00 \<and> bsN = bs1"
    and k2: "\<not> is_complete_type ty1 \<longrightarrow> desc_ptr enc bs1 = Some qN
              \<and> (\<exists>elemTy dims dimsN. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                     \<and> tyN = CoreTy_Array elemTy dimsN \<and> dims_all_fixed dimsN)"
    and rd'': "mem_read m' qN (gsz genv enc tyN) = Some bs''"
    and rep'': "rep_val genv enc hmap m' tyN wp bs''"
    and re'': "reach_blocks genv enc m' tyN wp bs'' \<subseteq> F (reach_blocks genv enc (MS_Mem ms) tyN v1 bsN)"
  show ?thesis
  proof (cases "is_complete_type ty1")
    case True
    with k1 have e1: "tyN = ty1" and e2: "qN = q00" by blast+
    have r2: "mem_read m' q00 (gsz genv enc ty1) = Some bs''" using rd'' e1 e2 by simp
    have rg2: "wr_range ty1 q00 bs'' = wr_range ty1 q00 bs1" using True by (simp add: wr_range_def)
    have "wr_reach m' ty1 wp bs'' = reach_blocks genv enc m' tyN wp bs''"
      using True e1 by (simp add: wr_reach_def)
    with re'' have x2: "wr_reach m' ty1 wp bs'' \<subseteq> F (wr_reach (MS_Mem ms) ty1 v1 bs1)" unfolding rr by simp
    have "piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) (WT_Target a p0 q00)
          = Some (wr_range ty1 q00 bs1, wr_reach m' ty1 wp bs'')"
      using tp1 gw r2 rg2 by (simp add: piece_def)
    with x2 show ?thesis by blast
  next
    case False
    with k2 obtain elemTy dims dimsN where dp: "desc_ptr enc bs1 = Some qN"
      and ta: "ty1 = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims"
      and tN: "tyN = CoreTy_Array elemTy dimsN" and fxN: "dims_all_fixed dimsN" by blast
    from mem_read_Some_block[OF rd''] obtain blk od where qN: "qN = MP_Addr blk od" by blast
    have rd2: "mem_read m' q00 (gsz genv enc ty1) = Some bs1" using dsc False by blast
    have "wr_reach m' ty1 wp bs1 = reach_blocks genv enc m' ty1 wp bs1 - {blk}"
      using False dp qN by (simp add: wr_reach_def)
    also have "\<dots> \<subseteq> reach_blocks genv enc m' tyN wp bs''"
      unfolding ta tN by (rule view_reach_sub[OF nf fxN dp[unfolded qN] rd''[unfolded qN tN] rep''[unfolded tN]])
    finally have "wr_reach m' ty1 wp bs1 \<subseteq> reach_blocks genv enc m' tyN wp bs''" .
    with re'' have x2: "wr_reach m' ty1 wp bs1 \<subseteq> F (wr_reach (MS_Mem ms) ty1 v1 bs1)" unfolding rr by blast
    have "piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) (WT_Target a p0 q00)
          = Some (wr_range ty1 q00 bs1, wr_reach m' ty1 wp bs1)"
      using tp1 gw rd2 by (simp add: piece_def)
    with x2 show ?thesis by blast
  qed
qed

section \<open>The leaf of a writable place\<close>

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
    and rep1: "rep_val genv enc hmap (MS_Mem ms) ty1 v1 bs1"
    and pc: "piece fm st ms (WT_Target adr p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    by (elim exE conjE)
  have tag: "WT_Target adr p0 q00 \<in> wr_tags fm st" using t by simp
  have nb1: "is_complete_type ty1
             \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
  proof (intro allI impI)
    fix b0 off0 assume c1: "is_complete_type ty1" and q00: "q00 = MP_Addr b0 off0"
    show "b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
    proof (cases "empty_array ty1")
      case True
      from empty_array_rep(2)[OF rep1 True, of "MS_Mem ms"] show ?thesis by simp
    next
      case nem: False
      have pc': "piece fm st ms (WT_Target adr p0 q00)
                 = Some ((MP_Addr b0 off0, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
        using pc c1 nem by (simp add: wr_range_def wr_reach_def q00)
      from si_pieces[OF si, unfolded pieces_ok_def, THEN conjunct1, rule_format, OF tag pc']
      have "\<not> ptr_in (frame_X fm st ms) (MP_Addr b0 off0)" by simp
      with frame_X_I[OF tag pc'] show ?thesis by auto
    qed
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
    have nem: "\<not> empty_array ty1"
    proof
      assume em: "empty_array ty1"
      from w empty_array_rep(2)[OF rep1 em, of "MS_Mem ms"] empty_array_gsz[OF em, of genv enc] ne
      show False by auto
    qed
    have pc': "piece fm st ms (WT_Target adr p0 q00)
               = Some ((MP_Addr b00 off00, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
      using pc c(1) nem by (simp add: wr_range_def wr_reach_def q00)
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

(* The leaf, given its bytes. *)
lemma wp_leaf_at:
  assumes rd: "mem_read (MS_Mem ms) (MP_Addr b off) (gsz genv enc ty') = Some bso"
  shows "own_at (MS_Mem ms) ty' (MP_Addr b off) vo bso"
    and "reach_blocks genv enc (MS_Mem ms) ty' vo bso
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"
    and "length bso = gsz genv enc ty'"
    and "gsz genv enc ty' = 0 \<longrightarrow> reach_blocks genv enc (MS_Mem ms) ty' vo bso = {}"
    and "b \<notin> reach_blocks genv enc (MS_Mem ms) ty' vo bso"
proof -
  from wp_leaf rd show o: "own_at (MS_Mem ms) ty' (MP_Addr b off) vo bso"
    and "reach_blocks genv enc (MS_Mem ms) ty' vo bso
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"
    by auto
  show len: "length bso = gsz genv enc ty'" by (rule mem_read_len[OF rd])
  show "gsz genv enc ty' = 0 \<longrightarrow> reach_blocks genv enc (MS_Mem ms) ty' vo bso = {}"
  proof
    assume "gsz genv enc ty' = 0"
    with len have e: "bso = []" by simp
    from own_atD(2)[OF o] show "reach_blocks genv enc (MS_Mem ms) ty' vo bso = {}"
      unfolding e by (rule reach_no_bytes)
  qed
  show "b \<notin> reach_blocks genv enc (MS_Mem ms) ty' vo bso" by (rule own_atD(4)[OF o refl])
qed

(* The leaf is apart from every other mutable cell: from its bytes, and it
   is in no block that the cell reaches. *)
lemma wp_cell_apart:
  assumes c: "c \<in> FM_Mut fm" and ne: "c \<noteq> adr"
  shows "gsz genv enc ty' = 0
         \<or> (ptr_regions_disjoint (region_ptr (FM_Regions fm ! c), gsz genv enc (FM_Typing fm ! c))
                                 (MP_Addr b off, gsz genv enc ty')
            \<and> b \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c))"
proof (cases "gsz genv enc ty' = 0")
  case True
  then show ?thesis by blast
next
  case False
  note mo = fr_owned[OF fr, unfolded mut_owned_def, THEN conjunct2, rule_format]
  note pair1 = mo[OF c wp_mut ne] and pair2 = mo[OF wp_mut c ne[symmetric]]
  from wp_leaf False
  have w: "b \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
         \<or> (b = fst (FM_Regions fm ! adr) \<and> snd (FM_Regions fm ! adr) \<le> off
             \<and> off + gsz genv enc ty' \<le> snd (FM_Regions fm ! adr) + gsz genv enc (FM_Typing fm ! adr))"
    by blast
  have dj: "ptr_regions_disjoint (region_ptr (FM_Regions fm ! c), gsz genv enc (FM_Typing fm ! c))
              (MP_Addr b off, gsz genv enc ty')"
    using w pair1 unfolding ptr_regions_disjoint_def region_ptr_def regions_disjoint_def by auto
  have nbb: "b \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using w pair1 pair2 by auto
  from dj nbb show ?thesis by blast
qed

(* The location is below one piece of the write set, and only one. *)
lemma wp_tag: "\<exists>t \<in> wr_tags fm st. wr_below t adr path"
  using wl
proof
  assume "adr \<in> fm_own fm st"
  then have "WT_Cell adr \<in> wr_tags fm st" by simp
  moreover have "wr_below (WT_Cell adr) adr path" by simp
  ultimately show ?thesis by blast
next
  assume "\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest"
  then obtain p q0 rest where t: "(adr, p, q0) \<in> FM_Wr fm" and pa: "path = p @ rest" by blast
  from t have "WT_Target adr p q0 \<in> wr_tags fm st" by simp
  moreover have "wr_below (WT_Target adr p q0) adr path" using pa by simp
  ultimately show ?thesis by blast
qed

lemma wp_below_unique:
  assumes t1: "t1 \<in> wr_tags fm st" and b1: "wr_below t1 adr path"
    and t2: "t2 \<in> wr_tags fm st" and b2: "wr_below t2 adr path"
  shows "t1 = t2"
proof (cases t1)
  case c1: (WT_Cell c1)
  show ?thesis
  proof (cases t2)
    case (WT_Cell c2)
    with c1 b1 b2 show ?thesis by simp
  next
    case (WT_Target a p q)
    from t1 c1 b1 have "adr \<in> fm_own fm st" by simp
    moreover from t2 WT_Target b2 have "(adr, p, q) \<in> FM_Wr fm" by simp
    ultimately show ?thesis using fm_ownD(1)[of adr fm st] target_facts(1)[OF fr si, of adr p q] by simp
  qed
next
  case g1: (WT_Target a p q)
  from t1 g1 b1 obtain r where t1': "(adr, p, q) \<in> FM_Wr fm" and pa: "path = p @ r" by auto
  show ?thesis
  proof (cases t2)
    case (WT_Cell c2)
    from t2 WT_Cell b2 have "adr \<in> fm_own fm st" by simp
    then show ?thesis using fm_ownD(1)[of adr fm st] target_facts(1)[OF fr si t1'] by simp
  next
    case g2: (WT_Target a' p' q')
    from t2 g2 b2 obtain r' where t2': "(adr, p', q') \<in> FM_Wr fm" and pa': "path = p' @ r'" by auto
    show ?thesis
    proof (rule ccontr)
      assume "t1 \<noteq> t2"
      with g1 g2 b1 b2 have ne: "(p, q) \<noteq> (p', q')" by auto
      have na: "\<not> lvalues_alias (adr, p) (adr, p')"
        using si_targets[OF si, unfolded targets_ok_def, THEN conjunct2] t1' t2' ne by blast
      note ext = lvalues_alias_extend[OF na, of r]
      from pa pa' have e: "p @ r = p' @ r'" by simp
      have "path_prefix (strip_casts p') (strip_casts (p @ r))"
        unfolding e strip_casts_append path_prefix_append_iff by blast
      with ext(2) show False by blast
    qed
  qed
qed

(* What the leaf reaches is reached by the piece that the location is
   below. *)
lemma wp_piece_in:
  assumes rd: "mem_read (MS_Mem ms) (MP_Addr b off) (gsz genv enc ty') = Some bso"
    and tg: "t \<in> wr_tags fm st" and bl: "wr_below t adr path"
  shows "\<exists>rg X. piece fm st ms t = Some (rg, X) \<and> reach_blocks genv enc (MS_Mem ms) ty' vo bso \<subseteq> X"
proof (cases t)
  case (WT_Cell c)
  with bl have c: "c = adr" by simp
  show ?thesis unfolding WT_Cell c using wp_leaf_at(2)[OF rd] by simp
next
  case (WT_Target a p0 q00)
  with bl obtain rest where a: "a = adr" and pa: "path = p0 @ rest" by auto
  from tg WT_Target a have t: "(adr, p0, q00) \<in> FM_Wr fm" by simp
  from target_pack[OF fr si t] obtain ty1 v1 bs1 bsc where
    cT: "is_complete_type (FM_Typing fm ! adr)"
    and rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and nbc: "\<forall>bc offc. region_ptr (FM_Regions fm ! adr) = MP_Addr bc offc
               \<longrightarrow> bc \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and pop: "place_of (FM_Foot fm) genv enc (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) p0 q00"
    and tp1: "type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1"
    and g1: "get_value_at_path (IS_Store st ! adr) p0 = Inr v1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and nb1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
    and pc: "piece fm st ms (WT_Target adr p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    by (elim exE conjE)
  note ol = wp_leaf_at[OF rd]
  from type_at_path_appendD[OF tp[unfolded pa]] tp1 have tpr: "type_at_path genv ty1 rest = Some ty'" by auto
  from get_value_at_path_appendD[OF go[unfolded pa]] g1 have gor: "get_value_at_path v1 rest = Inr vo" by auto
  from target_node[OF cT rdc repc ownc nbc pop tp1 g1 rd1 nb1]
  have "reach_blocks genv enc (MS_Mem ms) ty' vo bso \<subseteq> wr_reach (MS_Mem ms) ty1 v1 bs1"
  proof (elim disjE exE conjE)
    fix elemTy dims al sizes
    assume arr: "ty1 = CoreTy_Array elemTy dims" and na: "\<not> allocatable_dims dims"
      and match: "sizes_match_dims sizes dims" and v1e: "v1 = CV_Array al sizes fmempty"
      and cnt: "sizes_count sizes = 0"
    from zero_get[OF fmempty_lookup cty tpr[unfolded arr] na match gor[unfolded v1e]]
    obtain al1 dimsF where ty'e: "ty' = CoreTy_Array elemTy dimsF" and fx: "dims_all_fixed dimsF"
      and mt: "sizes_match_dims sizes dimsF" by blast
    have sz: "sizes = dims_sizes dimsF" by (rule sizes_match_dims_fixed[OF mt fx])
    have g0: "gsz genv enc ty' = 0" unfolding ty'e using fx cnt[unfolded sz] by simp
    with ol(4) show ?thesis by simp
  next
    fix tyN qN bsN
    assume rr: "wr_reach (MS_Mem ms) ty1 v1 bs1 = reach_blocks genv enc (MS_Mem ms) tyN v1 bsN"
      and nodes: "\<forall>G q0. place_of G genv enc (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) p0 q0
                    \<longrightarrow> node (MS_Mem ms) ty1 q0 v1 tyN qN bsN"
    from place_of_appendD[OF wp_po[unfolded pa]] tp1 obtain q0 where
      po0: "place_of G genv enc (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) p0 q0"
      and por: "place_of G genv enc (MS_Mem ms) ty1 q0 rest (MP_Addr b off)" by auto
    note nd = nodes[rule_format, OF po0]
    from node_leaf[OF nd por tpr cty gor] rd show ?thesis unfolding rr by auto
  qed
  with pc show ?thesis unfolding WT_Target a by blast
qed

(* What the leaf reaches is in the write set. *)
lemma wp_reach_frame:
  assumes rd: "mem_read (MS_Mem ms) (MP_Addr b off) (gsz genv enc ty') = Some bso"
  shows "reach_blocks genv enc (MS_Mem ms) ty' vo bso \<subseteq> frame_X fm st ms"
proof -
  from wp_tag obtain t where tg: "t \<in> wr_tags fm st" and bl: "wr_below t adr path" by blast
  from wp_piece_in[OF rd tg bl] obtain rg X where pc: "piece fm st ms t = Some (rg, X)"
    and sub: "reach_blocks genv enc (MS_Mem ms) ty' vo bso \<subseteq> X" by blast
  with frame_X_I[OF tg pc] show ?thesis by blast
qed

(* A piece that the location is not below: the leaf is apart from it, and
   reaches none of the blocks that it reaches. *)
lemma wp_piece_out:
  assumes rd: "mem_read (MS_Mem ms) (MP_Addr b off) (gsz genv enc ty') = Some bso"
    and tg: "t \<in> wr_tags fm st" and pc: "piece fm st ms t = Some (rg, X)" and nb: "\<not> wr_below t adr path"
  shows "reach_blocks genv enc (MS_Mem ms) ty' vo bso \<inter> X = {}"
    and "gsz genv enc ty' = 0 \<or> (ptr_regions_disjoint rg (MP_Addr b off, gsz genv enc ty') \<and> b \<notin> X)"
proof -
  have "reach_blocks genv enc (MS_Mem ms) ty' vo bso \<inter> X = {}
        \<and> (gsz genv enc ty' = 0 \<or> (ptr_regions_disjoint rg (MP_Addr b off, gsz genv enc ty') \<and> b \<notin> X))"
  proof (cases "gsz genv enc ty' = 0")
    case True
    with wp_leaf_at(4)[OF rd] show ?thesis by simp
  next
    case False
    from wp_written[OF False] obtain t0 b0 off0 n0 X0 where t0: "t0 \<in> wr_tags fm st"
      and pc0: "piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)"
      and w: "(b = b0 \<and> off0 \<le> off \<and> off + gsz genv enc ty' \<le> off0 + n0) \<or> b \<in> X0"
      and kind: "(t0 = WT_Cell adr \<and> adr \<in> fm_own fm st)
                \<or> (\<exists>p0 q00 rest. t0 = WT_Target adr p0 q00 \<and> (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest)"
      by (elim exE conjE)
    have bl0: "wr_below t0 adr path" using kind by auto
    have ne: "t \<noteq> t0" using nb bl0 by blast
    from wp_piece_in[OF rd t0 bl0] pc0 have sub: "reach_blocks genv enc (MS_Mem ms) ty' vo bso \<subseteq> X0" by simp
    note ap = piece_apart[OF si t0 pc0 w tg ne pc]
    from si_pieces[OF si, unfolded pieces_ok_def, THEN conjunct2, rule_format, OF tg t0 ne pc pc0]
    have XX: "X \<inter> X0 = {}" by blast
    show ?thesis using sub XX ap by blast
  qed
  then show "reach_blocks genv enc (MS_Mem ms) ty' vo bso \<inter> X = {}"
    and "gsz genv enc ty' = 0 \<or> (ptr_regions_disjoint rg (MP_Addr b off, gsz genv enc ty') \<and> b \<notin> X)" by blast+
qed

(* A target in the cell that the path does not extend: the two paths are
   apart (two targets of one cell do not alias). *)
lemma wp_other_target:
  assumes t: "(adr, p, q1) \<in> FM_Wr fm" and nb: "\<not> wr_below (WT_Target adr p q1) adr path"
  shows "\<not> path_prefix (strip_casts path) (strip_casts p)"
    and "\<not> path_prefix (strip_casts p) (strip_casts path)"
proof -
  have "adr \<notin> fm_own fm st" using target_facts(1)[OF fr si t] fm_ownD(1)[of adr fm st] by auto
  with wl obtain p0 q00 rest where t0: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest" by blast
  from nb pa have ne: "(p0, q00) \<noteq> (p, q1)" by auto
  have na: "\<not> lvalues_alias (adr, p0) (adr, p)"
    using si_targets[OF si, unfolded targets_ok_def, THEN conjunct2] t0 t ne by blast
  note ext = lvalues_alias_extend[OF na, of rest]
  show "\<not> path_prefix (strip_casts path) (strip_casts p)" by (rule ext(1)[folded pa])
  show "\<not> path_prefix (strip_casts p) (strip_casts path)" by (rule ext(2)[folded pa])
qed

end

section \<open>Two writable places\<close>

(* Two writable places with leaves va and vb of one complete type, whose
   bytes are Ba and Bb. The swap writes Bb at the first place and then Ba
   at the second. The lemmas of this context say what one mutable cell or
   one target of a ref holds after the two writes; they are stated for the
   first leaf, and hold for the second with the two writes in the other
   order (the context is symmetric, and two writes that are apart commute:
   two_writes_commute). *)
context
  fixes cg :: CGEnv and fm :: FrameMap and st :: "'w InterpState" and ms :: "'w MState"
    and a1 a2 :: nat and p1 p2 :: "LValuePath list" and G1 G2 :: "nat set"
    and ty' :: CoreType and va vb :: CoreValue and ba offa bb offb :: nat and Ba Bb :: "MByte list"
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
begin

lemmas sw_W1 = fr si ad1 wl1 pl1 tp1 cty go1
lemmas sw_W2 = fr si ad2 wl2 pl2 tp2 cty go2
lemmas sw_l1 = wp_leaf_at[OF sw_W1 rda]
lemmas sw_l2 = wp_leaf_at[OF sw_W2 rdb]
lemmas sw_m1 = wp_mut[OF sw_W1]
lemmas sw_m2 = wp_mut[OF sw_W2]

(* Leaves without bytes: nothing is written. *)
lemma sw_empty:
  assumes z: "gsz genv enc ty' = 0"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
  shows "mem2 = MS_Mem ms"
proof -
  have a: "Ba = []" and b: "Bb = []" using sw_l1(3) sw_l2(3) z by simp_all
  have "mem1 = MS_Mem ms" by (rule write_empty[OF wr1[unfolded b]])
  moreover have "mem2 = mem1" by (rule write_empty[OF wr2[unfolded a]])
  ultimately show ?thesis by simp
qed

(* Leaves in two cells are apart. *)
lemma sw_apart_cells:
  assumes ne: "a1 \<noteq> a2"
  shows "gsz genv enc ty' = 0
         \<or> ptr_regions_disjoint (MP_Addr ba offa, gsz genv enc ty') (MP_Addr bb offb, gsz genv enc ty')"
proof (cases "gsz genv enc ty' = 0")
  case True
  then show ?thesis by blast
next
  case False
  from wp_cell_apart[OF sw_W1 sw_m2 ne[symmetric]] False
  have dj: "ptr_regions_disjoint (MP_Addr (fst (FM_Regions fm ! a2)) (snd (FM_Regions fm ! a2)),
                                  gsz genv enc (FM_Typing fm ! a2)) (MP_Addr ba offa, gsz genv enc ty')"
    and nx: "ba \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a2) (IS_Store st ! a2) (FM_Regions fm ! a2)"
    by (simp_all add: region_ptr_def)
  from wp_leaf[OF sw_W2] False
  have w: "(bb = fst (FM_Regions fm ! a2) \<and> snd (FM_Regions fm ! a2) \<le> offb
            \<and> offb + gsz genv enc ty' \<le> snd (FM_Regions fm ! a2) + gsz genv enc (FM_Typing fm ! a2))
         \<or> bb \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a2) (IS_Store st ! a2) (FM_Regions fm ! a2)"
    by blast
  show ?thesis using inside_apart[OF dj nx w] by blast
qed

(* A mutable cell that holds neither leaf is as it was. *)
lemma sw_cell_other:
  assumes c: "c \<in> FM_Mut fm" and n1: "c \<noteq> a1" and n2: "c \<noteq> a2"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
  shows "cell_rep genv enc hmap mem2 (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
       \<and> cell_owned genv enc mem2 (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
       \<and> cell_reach genv enc mem2 (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
           = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
proof -
  from mut_cell_bytes[OF fr c] obtain bs where
    rd: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! c)) (gsz genv enc (FM_Typing fm ! c)) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    and own: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    and nb: "fst (FM_Regions fm ! c) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    and cr: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    by (elim exE conjE)
  note A1 = wp_cell_apart[OF sw_W1 c n1, unfolded cr] and A2 = wp_cell_apart[OF sw_W2 c n2, unfolded cr]
  have dj1: "Bb = [] \<or> ptr_regions_disjoint (region_ptr (FM_Regions fm ! c), gsz genv enc (FM_Typing fm ! c))
                           (MP_Addr ba offa, length Bb)"
    using A1 sw_l2(3) by auto
  have nx1: "Bb = [] \<or> ba \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    using A1 sw_l2(3) by auto
  note K1 = own_at_write_apart[OF rd rep wr1 dj1 nx1]
  have dj2: "Ba = [] \<or> ptr_regions_disjoint (region_ptr (FM_Regions fm ! c), gsz genv enc (FM_Typing fm ! c))
                           (MP_Addr bb offb, length Ba)"
    using A2 sw_l1(3) by auto
  have nx2: "Ba = [] \<or> bb \<notin> reach_blocks genv enc mem1 (FM_Typing fm ! c) (IS_Store st ! c) bs"
    unfolding K1(3) using A2 sw_l1(3) by auto
  note K2 = own_at_write_apart[OF K1(1) K1(2) wr2 dj2 nx2]
  have r2: "reach_blocks genv enc mem2 (FM_Typing fm ! c) (IS_Store st ! c) bs
            = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    using K2(3) K1(3) by simp
  have o2: "val_owned genv enc mem2 (FM_Typing fm ! c) (IS_Store st ! c) bs" using K2(4) K1(4) own by simp
  have c1: "cell_rep genv enc hmap mem2 (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    unfolding cell_rep_def region_bytes_def using K2(1) K2(2) by blast
  have c2: "cell_owned genv enc mem2 (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using K2(1) o2 nb r2 by (simp add: cell_owned_def region_bytes_def)
  have c3: "cell_reach genv enc mem2 (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
            = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using K2(1) rd r2 by (simp add: cell_reach_def region_bytes_def)
  from c1 c2 c3 show ?thesis by (intro conjI)
qed

(* The cell of the first leaf, when the second leaf is in another cell: it
   holds Core's update; it reaches what it reached without the first leaf,
   and what the second leaf reached. *)
lemma sw_cell_one:
  assumes ne: "a1 \<noteq> a2"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and u1: "update_value_at_path (IS_Store st ! a1) p1 vb = Inr u"
  shows "cell_rep genv enc hmap mem2 (FM_Typing fm ! a1) u (FM_Regions fm ! a1)
       \<and> cell_owned genv enc mem2 (FM_Typing fm ! a1) u (FM_Regions fm ! a1)
       \<and> cell_reach genv enc mem2 (FM_Typing fm ! a1) u (FM_Regions fm ! a1)
           \<subseteq> (cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) (FM_Regions fm ! a1)
                - reach_blocks genv enc (MS_Mem ms) ty' va Ba)
              \<union> reach_blocks genv enc (MS_Mem ms) ty' vb Bb"
proof -
  let ?La = "reach_blocks genv enc (MS_Mem ms) ty' va Ba" and ?Lb = "reach_blocks genv enc (MS_Mem ms) ty' vb Bb"
  from mut_cell_bytes[OF fr sw_m1] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a1)) (gsz genv enc (FM_Typing fm ! a1)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and nbc: "fst (FM_Regions fm ! a1) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) (FM_Regions fm ! a1)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    by (elim exE conjE)
  have own: "own_at (MS_Mem ms) (FM_Typing fm ! a1) (region_ptr (FM_Regions fm ! a1)) (IS_Store st ! a1) bsc"
    by (rule own_atI[OF rdc repc ownc]) (use nbc in \<open>simp add: region_ptr_def\<close>)
  note mo = fr_owned[OF fr, unfolded mut_owned_def, THEN conjunct2, rule_format]
  note pr = mo[OF sw_m1 sw_m2 ne, unfolded crc]
  note o2 = own_atD[OF sw_l2(1)]
  note A1 = wp_cell_apart[OF sw_W1 sw_m2 ne[symmetric]]
  note A2 = wp_cell_apart[OF sw_W2 sw_m1 ne, unfolded crc]
  have nb: "Bb = [] \<or> ba \<notin> ?Lb" using A1 sw_l2(2) sw_l2(3) by auto
  have ap: "?Lb \<inter> (reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc - ?La) = {}"
    using sw_l2(2) pr by blast
  have dj: "Ba = [] \<or> ptr_regions_disjoint (region_ptr (FM_Regions fm ! a1), gsz genv enc (FM_Typing fm ! a1))
                          (MP_Addr bb offb, length Ba)"
    using A2 sw_l1(3) by auto
  have nb2: "Ba = [] \<or> (bb \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc
                         \<and> bb \<notin> ?Lb)"
    using A2 sw_l1(3) sw_l2(5) by auto
  from part_update[OF own wp_cT[OF sw_W1] wp_po[OF sw_W1] tp1 cty go1 rda u1 o2(2) o2(3) nb ap wr1 wr2 dj nb2]
  obtain bs'' where rd'': "mem_read mem2 (region_ptr (FM_Regions fm ! a1)) (gsz genv enc (FM_Typing fm ! a1)) = Some bs''"
    and rep'': "rep_val genv enc hmap mem2 (FM_Typing fm ! a1) u bs''"
    and re'': "reach_blocks genv enc mem2 (FM_Typing fm ! a1) u bs''
               \<subseteq> (reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc - ?La) \<union> ?Lb"
    and ow'': "val_owned genv enc mem2 (FM_Typing fm ! a1) u bs''" by (elim exE conjE)
  have nr: "fst (FM_Regions fm ! a1) \<notin> reach_blocks genv enc mem2 (FM_Typing fm ! a1) u bs''"
    using re'' nbc pr sw_l2(2) by blast
  have c1: "cell_rep genv enc hmap mem2 (FM_Typing fm ! a1) u (FM_Regions fm ! a1)"
    unfolding cell_rep_def region_bytes_def using rd'' rep'' by blast
  have c2: "cell_owned genv enc mem2 (FM_Typing fm ! a1) u (FM_Regions fm ! a1)"
    using rd'' ow'' nr by (simp add: cell_owned_def region_bytes_def)
  have c3: "cell_reach genv enc mem2 (FM_Typing fm ! a1) u (FM_Regions fm ! a1)
            = reach_blocks genv enc mem2 (FM_Typing fm ! a1) u bs''"
    using rd'' by (simp add: cell_reach_def region_bytes_def)
  show ?thesis using c1 c2 re'' unfolding c3 crc by (intro conjI)
qed

(* The cell that holds both leaves, at two paths that are apart: it holds
   the result of Core's two updates, and reaches no more than it did. *)
lemma sw_cell_both:
  assumes eq: "a1 = a2"
    and ap1: "\<not> path_prefix (strip_casts p1) (strip_casts p2)"
    and ap2: "\<not> path_prefix (strip_casts p2) (strip_casts p1)"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and u1: "update_value_at_path (IS_Store st ! a1) p1 vb = Inr u"
    and u2: "update_value_at_path u p2 va = Inr w"
  shows "cell_rep genv enc hmap mem2 (FM_Typing fm ! a1) w (FM_Regions fm ! a1)
       \<and> cell_owned genv enc mem2 (FM_Typing fm ! a1) w (FM_Regions fm ! a1)
       \<and> cell_reach genv enc mem2 (FM_Typing fm ! a1) w (FM_Regions fm ! a1)
           \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) (FM_Regions fm ! a1)"
proof -
  from mut_cell_bytes[OF fr sw_m1] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a1)) (gsz genv enc (FM_Typing fm ! a1)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and nbc: "fst (FM_Regions fm ! a1) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) (FM_Regions fm ! a1)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    by (elim exE conjE)
  have own: "own_at (MS_Mem ms) (FM_Typing fm ! a1) (region_ptr (FM_Regions fm ! a1)) (IS_Store st ! a1) bsc"
    by (rule own_atI[OF rdc repc ownc]) (use nbc in \<open>simp add: region_ptr_def\<close>)
  note nd = node_solid[OF solid_complete[OF wp_cT[OF sw_W1]] own]
  note e = eq[symmetric]
  from exchange_node[OF nd nd wp_po[OF sw_W1] wp_po[OF sw_W2, unfolded e] tp1 tp2[unfolded e] cty go1 go2[unfolded e]
                        rda rdb wr1 wr2 ap1 ap2 u1 u2]
  obtain bs'' where rd'': "mem_read mem2 (region_ptr (FM_Regions fm ! a1)) (gsz genv enc (FM_Typing fm ! a1)) = Some bs''"
    and rep'': "rep_val genv enc hmap mem2 (FM_Typing fm ! a1) w bs''"
    and re'': "reach_blocks genv enc mem2 (FM_Typing fm ! a1) w bs''
               \<subseteq> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and ow'': "val_owned genv enc mem2 (FM_Typing fm ! a1) w bs''" by (elim exE conjE)
  have nr: "fst (FM_Regions fm ! a1) \<notin> reach_blocks genv enc mem2 (FM_Typing fm ! a1) w bs''"
    using re'' nbc by blast
  have c1: "cell_rep genv enc hmap mem2 (FM_Typing fm ! a1) w (FM_Regions fm ! a1)"
    unfolding cell_rep_def region_bytes_def using rd'' rep'' by blast
  have c2: "cell_owned genv enc mem2 (FM_Typing fm ! a1) w (FM_Regions fm ! a1)"
    using rd'' ow'' nr by (simp add: cell_owned_def region_bytes_def)
  have c3: "cell_reach genv enc mem2 (FM_Typing fm ! a1) w (FM_Regions fm ! a1)
            = reach_blocks genv enc mem2 (FM_Typing fm ! a1) w bs''"
    using rd'' by (simp add: cell_reach_def region_bytes_def)
  show ?thesis using c1 c2 re'' unfolding c3 crc by (intro conjI)
qed

(* A target that neither leaf is below: its piece is as it was, and it
   reaches nothing that the leaves reach. *)
lemma sw_target_other:
  assumes t: "(a, p0, q00) \<in> FM_Wr fm"
    and nb1: "\<not> wr_below (WT_Target a p0 q00) a1 p1" and nb2: "\<not> wr_below (WT_Target a p0 q00) a2 p2"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and ar: "aux_rel cg fm st ms (ms \<lparr> MS_Mem := mem2 \<rparr>)"
    and gw: "get_value_at_path (s2 ! a) p0 = get_value_at_path (IS_Store st ! a) p0"
  shows "\<exists>rg X. piece fm st ms (WT_Target a p0 q00) = Some (rg, X)
           \<and> piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a p0 q00) = Some (rg, X)
           \<and> X \<inter> (reach_blocks genv enc (MS_Mem ms) ty' va Ba \<union> reach_blocks genv enc (MS_Mem ms) ty' vb Bb) = {}"
proof -
  from target_pack[OF fr si t] obtain ty1 v1 bs1 bsc where
    cT: "is_complete_type (FM_Typing fm ! a)"
    and rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a)) (gsz genv enc (FM_Typing fm ! a)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and nbc: "\<forall>bc offc. region_ptr (FM_Regions fm ! a) = MP_Addr bc offc
               \<longrightarrow> bc \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and pop: "place_of (FM_Foot fm) genv enc (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p0 q00"
    and tpp: "type_at_path genv (FM_Typing fm ! a) p0 = Some ty1"
    and g1: "get_value_at_path (IS_Store st ! a) p0 = Inr v1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and n1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
    and pc: "piece fm st ms (WT_Target a p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    by (elim exE conjE)
  have tag: "WT_Target a p0 q00 \<in> wr_tags fm st" using t by simp
  note O1 = wp_piece_out[OF sw_W1 rda tag pc nb1] and O2 = wp_piece_out[OF sw_W2 rdb tag pc nb2]
  have dj1: "Bb = [] \<or> ptr_regions_disjoint (wr_range ty1 q00 bs1) (MP_Addr ba offa, length Bb)"
    using O1(2) sw_l2(3) by auto
  have nx1: "Bb = [] \<or> ba \<notin> wr_reach (MS_Mem ms) ty1 v1 bs1" using O1(2) sw_l2(3) by auto
  have dj2: "Ba = [] \<or> ptr_regions_disjoint (wr_range ty1 q00 bs1) (MP_Addr bb offb, length Ba)"
    using O2(2) sw_l1(3) by auto
  have nx2: "Ba = [] \<or> bb \<notin> wr_reach (MS_Mem ms) ty1 v1 bs1" using O2(2) sw_l1(3) by auto
  have dsc: "\<not> is_complete_type ty1 \<longrightarrow> mem_read mem2 q00 (gsz genv enc ty1) = Some bs1"
    using ar_read[OF ar t tpp] rd1 by simp
  note U = target_untouched[OF cT rdc repc ownc nbc pop tpp g1 rd1 n1 wr1 wr2 dj1 nx1 dj2 nx2 dsc]
  have pc2: "piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a p0 q00)
             = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    using tpp gw g1 U by (simp add: piece_def)
  show ?thesis using pc pc2 O1(1) O2(1) by blast
qed

(* A target that the first leaf is below and the second is not. Its value
   v1 becomes wq by Core's update along the rest of the path, and the new
   state has wp there, which is wq up to the flag of an array. The piece
   has the range it had; it reaches what it reached without the first
   leaf, and what the second leaf reached. *)
lemma sw_target_one:
  assumes t: "(a1, p0, q00) \<in> FM_Wr fm" and pa: "p1 = p0 @ rest"
    and nb2: "\<not> wr_below (WT_Target a1 p0 q00) a2 p2"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and ar: "aux_rel cg fm st ms (ms \<lparr> MS_Mem := mem2 \<rparr>)"
    and g1: "get_value_at_path (IS_Store st ! a1) p0 = Inr v1"
    and ur: "update_value_at_path v1 rest vb = Inr wq" and fe: "flag_eq wp wq"
    and gw: "get_value_at_path (s2 ! a1) p0 = Inr wp"
  shows "\<exists>rg X X2. piece fm st ms (WT_Target a1 p0 q00) = Some (rg, X)
           \<and> piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a1 p0 q00) = Some (rg, X2)
           \<and> X2 \<subseteq> (X - reach_blocks genv enc (MS_Mem ms) ty' va Ba) \<union> reach_blocks genv enc (MS_Mem ms) ty' vb Bb"
proof -
  let ?La = "reach_blocks genv enc (MS_Mem ms) ty' va Ba" and ?Lb = "reach_blocks genv enc (MS_Mem ms) ty' vb Bb"
  from target_pack[OF fr si t] obtain ty1 v1' bs1 bsc where
    cT: "is_complete_type (FM_Typing fm ! a1)"
    and rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a1)) (gsz genv enc (FM_Typing fm ! a1)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and nbc: "\<forall>bc offc. region_ptr (FM_Regions fm ! a1) = MP_Addr bc offc
               \<longrightarrow> bc \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and pop: "place_of (FM_Foot fm) genv enc (MS_Mem ms) (FM_Typing fm ! a1) (region_ptr (FM_Regions fm ! a1)) p0 q00"
    and tpp: "type_at_path genv (FM_Typing fm ! a1) p0 = Some ty1"
    and g1': "get_value_at_path (IS_Store st ! a1) p0 = Inr v1'"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and n1': "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1' bs1)"
    and pc': "piece fm st ms (WT_Target a1 p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1' bs1)"
    by (elim exE conjE)
  from g1 g1' have ve: "v1' = v1" by simp
  note n1 = n1'[unfolded ve] and pc = pc'[unfolded ve]
  have tag: "WT_Target a1 p0 q00 \<in> wr_tags fm st" using t by simp
  note O2 = wp_piece_out[OF sw_W2 rdb tag pc nb2]
  note o2 = own_atD[OF sw_l2(1)]
  have Lbf: "?Lb \<subseteq> frame_X fm st ms" by (rule wp_reach_frame[OF sw_W2 rdb])
  have nb: "Bb = [] \<or> ba \<notin> ?Lb"
  proof (cases "gsz genv enc ty' = 0")
    case True
    then show ?thesis using sw_l2(3) by simp
  next
    case False
    from wp_target_in[OF sw_W1 t pa False] obtain b0 off0 n0 X0 where
      pc0: "piece fm st ms (WT_Target a1 p0 q00) = Some ((MP_Addr b0 off0, n0), X0)"
      and w: "(ba = b0 \<and> off0 \<le> offa \<and> offa + gsz genv enc ty' \<le> off0 + n0) \<or> ba \<in> X0"
      by (elim exE conjE)
    from pc pc0 have X0: "X0 = wr_reach (MS_Mem ms) ty1 v1 bs1" by simp
    from si_pieces[OF si, unfolded pieces_ok_def, THEN conjunct1, rule_format, OF tag pc0]
    have "b0 \<notin> frame_X fm st ms" by simp
    with w O2(1) Lbf X0 show ?thesis by blast
  qed
  have ap: "?Lb \<inter> (wr_reach (MS_Mem ms) ty1 v1 bs1 - ?La) = {}" using O2(1) by blast
  have dj: "Ba = [] \<or> ptr_regions_disjoint (wr_range ty1 q00 bs1) (MP_Addr bb offb, length Ba)"
    using O2(2) sw_l1(3) by auto
  have nb2': "Ba = [] \<or> (bb \<notin> wr_reach (MS_Mem ms) ty1 v1 bs1 \<and> bb \<notin> ?Lb)"
    using O2(2) sw_l1(3) sw_l2(5) by auto
  have T: "tgt_after (MS_Mem ms) mem2 ty1 q00 bs1 v1 wp (Bb = []) (\<lambda>R. (R - ?La) \<union> ?Lb)"
    unfolding tgt_after_def
    by (rule target_part_gen[OF cT rdc repc ownc nbc wp_po[OF sw_W1, unfolded pa] tp1[unfolded pa] cty
               go1[unfolded pa] rda ur fe o2(2) o2(3) nb pop tpp g1 rd1 n1 ap wr1 wr2 dj nb2'])
  have dsc: "\<not> is_complete_type ty1 \<longrightarrow> mem_read mem2 q00 (gsz genv enc ty1) = Some bs1"
    using ar_read[OF ar t tpp] rd1 by simp
  have z0: "gsz genv enc ty' = 0" if "Bb = []" using that sw_l2(3) by simp
  have zm: "Bb = [] \<longrightarrow> mem2 = MS_Mem ms" using sw_empty[OF _ wr1 wr2] z0 by blast
  have zF: "Bb = [] \<longrightarrow> wr_reach (MS_Mem ms) ty1 v1 bs1 \<subseteq> (wr_reach (MS_Mem ms) ty1 v1 bs1 - ?La) \<union> ?Lb"
    using z0 sw_l1(4) by auto
  from piece_after[where F = "\<lambda>R. (R - ?La) \<union> ?Lb", OF tpp rd1 gw dsc zm zF T]
  obtain X2 where pc2: "piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a1 p0 q00)
                        = Some (wr_range ty1 q00 bs1, X2)"
    and x2: "X2 \<subseteq> (wr_reach (MS_Mem ms) ty1 v1 bs1 - ?La) \<union> ?Lb" by blast
  show ?thesis using pc pc2 x2 by blast
qed

(* A target that both leaves are below, at two paths that are apart: its
   piece has the range it had and reaches no more. *)
lemma sw_target_both:
  assumes t: "(a1, p0, q00) \<in> FM_Wr fm" and eq: "a1 = a2" and pa1: "p1 = p0 @ r1" and pa2: "p2 = p0 @ r2"
    and ap1: "\<not> path_prefix (strip_casts p1) (strip_casts p2)"
    and ap2: "\<not> path_prefix (strip_casts p2) (strip_casts p1)"
    and wr1: "mem_write (MS_Mem ms) (MP_Addr ba offa) Bb = Some mem1"
    and wr2: "mem_write mem1 (MP_Addr bb offb) Ba = Some mem2"
    and ar: "aux_rel cg fm st ms (ms \<lparr> MS_Mem := mem2 \<rparr>)"
    and u1: "update_value_at_path (IS_Store st ! a1) p1 vb = Inr u"
    and u2: "update_value_at_path u p2 va = Inr w"
    and s2a: "s2 ! a1 = w"
  shows "\<exists>rg X X2. piece fm st ms (WT_Target a1 p0 q00) = Some (rg, X)
           \<and> piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a1 p0 q00) = Some (rg, X2)
           \<and> X2 \<subseteq> X"
proof -
  from target_pack[OF fr si t] obtain ty1 v1 bs1 bsc where
    cT: "is_complete_type (FM_Typing fm ! a1)"
    and rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a1)) (gsz genv enc (FM_Typing fm ! a1)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and nbc: "\<forall>bc offc. region_ptr (FM_Regions fm ! a1) = MP_Addr bc offc
               \<longrightarrow> bc \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a1) (IS_Store st ! a1) bsc"
    and pop: "place_of (FM_Foot fm) genv enc (MS_Mem ms) (FM_Typing fm ! a1) (region_ptr (FM_Regions fm ! a1)) p0 q00"
    and tpp: "type_at_path genv (FM_Typing fm ! a1) p0 = Some ty1"
    and g1: "get_value_at_path (IS_Store st ! a1) p0 = Inr v1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and n1: "is_complete_type ty1
              \<longrightarrow> (\<forall>b0 off0. q00 = MP_Addr b0 off0 \<longrightarrow> b0 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
    and pc: "piece fm st ms (WT_Target a1 p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    by (elim exE conjE)
  note e = eq[symmetric]
  have "\<exists>wp. get_value_at_path w p0 = Inr wp
          \<and> tgt_after (MS_Mem ms) mem2 ty1 q00 bs1 v1 wp (gsz genv enc ty' = 0) (\<lambda>R. R)"
    unfolding tgt_after_def
    by (rule exchange_target[OF cT rdc repc ownc nbc wp_po[OF sw_W1, unfolded pa1] wp_po[OF sw_W2, unfolded e pa2]
               tp1[unfolded pa1] tp2[unfolded e pa2] cty go1[unfolded pa1] go2[unfolded e pa2] rda rdb wr1 wr2
               ap1[unfolded pa1 pa2] ap2[unfolded pa1 pa2] u1[unfolded pa1] u2[unfolded pa2] pop tpp g1 rd1 n1])
  then obtain wp where gw: "get_value_at_path w p0 = Inr wp"
    and T: "tgt_after (MS_Mem ms) mem2 ty1 q00 bs1 v1 wp (gsz genv enc ty' = 0) (\<lambda>R. R)" by blast
  have dsc: "\<not> is_complete_type ty1 \<longrightarrow> mem_read mem2 q00 (gsz genv enc ty1) = Some bs1"
    using ar_read[OF ar t tpp] rd1 by simp
  have zm: "gsz genv enc ty' = 0 \<longrightarrow> mem2 = MS_Mem ms" using sw_empty[OF _ wr1 wr2] by blast
  have zF: "gsz genv enc ty' = 0 \<longrightarrow> wr_reach (MS_Mem ms) ty1 v1 bs1 \<subseteq> wr_reach (MS_Mem ms) ty1 v1 bs1" by simp
  from piece_after[where F = "\<lambda>R. R", OF tpp rd1 gw[folded s2a] dsc zm zF T]
  obtain X2 where pc2: "piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a1 p0 q00)
                        = Some (wr_range ty1 q00 bs1, X2)"
    and x2: "X2 \<subseteq> wr_reach (MS_Mem ms) ty1 v1 bs1" by blast
  show ?thesis using pc pc2 x2 by blast
qed

end


section \<open>The state after a swap\<close>

(* The state after the two writes of a swap of two writable locations that
   are in two cells, or in one cell at two paths that are apart: Core
   updates the first location with the value vb of the second, and then
   the second, in the store that results, with the value va of the first;
   MiniC writes the bytes Bb of the second leaf at a place of the first,
   and then the bytes Ba of the first at a place of the second. The
   relation and the invariant hold again, the writes are inside the
   frame's write set, and the write set has not grown.

   There is no state in between to speak of: after the first write both
   places hold the bytes of vb, and when vb owns heap blocks (an
   allocatable array) no cell owns what it reaches. So this is an instance
   of frame_change, with every mutable cell and every piece of the write
   set described after both writes: what it reached without the two
   leaves, with what the first leaf reached if it holds the second, and
   what the second leaf reached if it holds the first. *)
theorem frame_swap:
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
    and apart: "a1 \<noteq> a2 \<or> (\<not> path_prefix (strip_casts p1) (strip_casts p2)
                              \<and> \<not> path_prefix (strip_casts p2) (strip_casts p1))"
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
    and "mut_reach fm (st \<lparr> IS_Store := (IS_Store st)[a1 := u, a2 := w] \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>)
         \<subseteq> mut_reach fm st ms"
proof -
  let ?s2 = "(IS_Store st)[a1 := u, a2 := w]"
  let ?La = "reach_blocks genv enc (MS_Mem ms) ty' va Ba" and ?Lb = "reach_blocks genv enc (MS_Mem ms) ty' vb Bb"
  let ?R = "\<lambda>c. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
  let ?R2 = "\<lambda>c. cell_reach genv enc mem2 (FM_Typing fm ! c) (?s2 ! c) (FM_Regions fm ! c)"
  note W1 = fr si ad1 wl1 pl1 tp1 cty go1 and W2 = fr si ad2 wl2 pl2 tp2 cty go2
  note S12 = fr si ad1 wl1 pl1 tp1 go1 rda ad2 wl2 pl2 tp2 go2 rdb cty
    and S21 = fr si ad2 wl2 pl2 tp2 go2 rdb ad1 wl1 pl1 tp1 go1 rda cty
  note l1 = wp_leaf_at[OF W1 rda] and l2 = wp_leaf_at[OF W2 rdb]
  note m1 = wp_mut[OF W1] and m2 = wp_mut[OF W2]
  note mo = fr_owned[OF fr, unfolded mut_owned_def, THEN conjunct2, rule_format]
  have len: "length ?s2 = length (IS_Store st)" by simp
  \<comment> \<open>the Core state\<close>
  have s2o: "?s2 ! c = IS_Store st ! c" if "c \<noteq> a1" "c \<noteq> a2" for c using that by simp
  have s2a1: "?s2 ! a1 = u" if "a1 \<noteq> a2" using that ad1 by simp
  have s2a2: "?s2 ! a2 = w" using ad2 by simp
  have s2e: "?s2 ! a1 = w" if "a1 = a2" using that ad2 by simp
  have u2n: "update_value_at_path (IS_Store st ! a2) p2 va = Inr w" if "a1 \<noteq> a2" using u2 that by simp
  have u2e: "update_value_at_path u p2 va = Inr w" if "a1 = a2" using u2 that ad1 by simp
  have nm2: "?s2 ! c = IS_Store st ! c" if "c \<notin> FM_Mut fm" for c
  proof -
    from that m1 m2 have "c \<noteq> a1" and "c \<noteq> a2" by blast+
    then show ?thesis by (rule s2o)
  qed
  \<comment> \<open>the memory\<close>
  have ri1: "Bb = [] \<or> range_in (MP_Addr ba offa, length Bb) (frame_R fm st ms) (frame_X fm st ms)"
    using wp_ri[OF W1] l2(3) by auto
  have ri2: "Ba = [] \<or> range_in (MP_Addr bb offb, length Ba) (frame_R fm st ms) (frame_X fm st ms)"
    using wp_ri[OF W2] l1(3) by auto
  note tw = two_writes_frame[OF fr_mem_wf[OF fr] wr1 wr2 ri1 ri2]
  have efr: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms (ms \<lparr> MS_Mem := mem2 \<rparr>)"
    by (rule ext_frame_mono[OF tw(4)]) simp_all
  note ar = aux_stableD(1)[OF si efr]
  have prot2: "cell_rep genv enc hmap mem2 ty v r
               \<and> cell_reach genv enc mem2 ty v r = cell_reach genv enc (MS_Mem ms) ty v r
               \<and> cell_ranges mem2 ty v r = cell_ranges (MS_Mem ms) ty v r"
    if "prot_ok fm st ms ty v r" "cell_rep genv enc hmap (MS_Mem ms) ty v r" for ty v r
    by (rule prot_two_writes[OF that wr1 wr2 ri1 ri2])
  \<comment> \<open>the two writes in the other order, when the leaves are apart\<close>
  have com: "\<exists>m1'. mem_write (MS_Mem ms) (MP_Addr bb offb) Ba = Some m1' \<and> mem_write m1' (MP_Addr ba offa) Bb = Some mem2"
    if dj: "gsz genv enc ty' = 0
            \<or> ptr_regions_disjoint (MP_Addr ba offa, gsz genv enc ty') (MP_Addr bb offb, gsz genv enc ty')"
  proof (rule two_writes_commute[OF wr1 wr2])
    show "(Bb = [] \<and> Ba = []) \<or> ptr_regions_disjoint (MP_Addr ba offa, length Bb) (MP_Addr bb offb, length Ba)"
      using dj l1(3) l2(3) by auto
  qed
  \<comment> \<open>a target of a cell that a path does not extend is apart from the path\<close>
  have oth1: "\<not> path_prefix (strip_casts p1) (strip_casts p0)" "\<not> path_prefix (strip_casts p0) (strip_casts p1)"
    if "(a1, p0, q) \<in> FM_Wr fm" "\<not> wr_below (WT_Target a1 p0 q) a1 p1" for p0 q
    by (rule wp_other_target(1)[OF W1 that], rule wp_other_target(2)[OF W1 that])
  have oth2: "\<not> path_prefix (strip_casts p2) (strip_casts p0)" "\<not> path_prefix (strip_casts p0) (strip_casts p2)"
    if "(a2, p0, q) \<in> FM_Wr fm" "\<not> wr_below (WT_Target a2 p0 q) a2 p2" for p0 q
    by (rule wp_other_target(1)[OF W2 that], rule wp_other_target(2)[OF W2 that])
  \<comment> \<open>the mutable cells\<close>
  have La1: "?La \<subseteq> ?R a1" by (rule l1(2))
  have Lb2: "?Lb \<subseteq> ?R a2" by (rule l2(2))
  have CB: "cell_rep genv enc hmap mem2 (FM_Typing fm ! c) (?s2 ! c) (FM_Regions fm ! c)
          \<and> cell_owned genv enc mem2 (FM_Typing fm ! c) (?s2 ! c) (FM_Regions fm ! c)
          \<and> ?R2 c \<subseteq> (?R c - (?La \<union> ?Lb)) \<union> (if c = a2 then ?La else {}) \<union> (if c = a1 then ?Lb else {})"
    if c: "c \<in> FM_Mut fm" for c
  proof -
    consider (o) "c \<noteq> a1" "c \<noteq> a2" | (x) "a1 \<noteq> a2" "c = a1" | (y) "a1 \<noteq> a2" "c = a2" | (b) "a1 = a2" "c = a1"
      by blast
    then show ?thesis
    proof cases
      case o
      note K = sw_cell_other[OF S12 c o wr1 wr2]
      note k1 = K[THEN conjunct1] and k2 = K[THEN conjunct2, THEN conjunct1] and k3 = K[THEN conjunct2, THEN conjunct2]
      have d1: "?R c \<inter> ?La = {}" using mo[OF c m1 o(1)] La1 by blast
      have d2: "?R c \<inter> ?Lb = {}" using mo[OF c m2 o(2)] Lb2 by blast
      show ?thesis unfolding s2o[OF o] k3
        by (intro conjI, rule k1, rule k2) (use d1 d2 in blast)
    next
      case x
      note K = sw_cell_one[OF S12 x(1) wr1 wr2 u1]
      note k1 = K[THEN conjunct1] and k2 = K[THEN conjunct2, THEN conjunct1] and k3 = K[THEN conjunct2, THEN conjunct2]
      show ?thesis unfolding x(2) s2a1[OF x(1)]
        by (intro conjI, rule k1, rule k2) (use k3 x(1) in auto)
    next
      case y
      from com[OF sw_apart_cells[OF S12 y(1)]] obtain m1' where
        w1': "mem_write (MS_Mem ms) (MP_Addr bb offb) Ba = Some m1'"
        and w2': "mem_write m1' (MP_Addr ba offa) Bb = Some mem2" by blast
      note K = sw_cell_one[OF S21 y(1)[symmetric] w1' w2' u2n[OF y(1)]]
      note k1 = K[THEN conjunct1] and k2 = K[THEN conjunct2, THEN conjunct1] and k3 = K[THEN conjunct2, THEN conjunct2]
      show ?thesis unfolding y(2) s2a2
        by (intro conjI, rule k1, rule k2) (use k3 y(1) in auto)
    next
      case b
      from apart b(1) have ap1: "\<not> path_prefix (strip_casts p1) (strip_casts p2)"
        and ap2: "\<not> path_prefix (strip_casts p2) (strip_casts p1)" by blast+
      note K = sw_cell_both[OF S12 b(1) ap1 ap2 wr1 wr2 u1 u2e[OF b(1)]]
      note k1 = K[THEN conjunct1] and k2 = K[THEN conjunct2, THEN conjunct1] and k3 = K[THEN conjunct2, THEN conjunct2]
      have Lb1: "?Lb \<subseteq> ?R a1" using Lb2 b(1) by simp
      show ?thesis unfolding b(2) s2e[OF b(1)]
        by (intro conjI, rule k1, rule k2) (use k3 La1 Lb1 b(1) in auto)
    qed
  qed
  have mut2: "cell_rep genv enc hmap mem2 (FM_Typing fm ! c) (?s2 ! c) (FM_Regions fm ! c)
            \<and> cell_owned genv enc mem2 (FM_Typing fm ! c) (?s2 ! c) (FM_Regions fm ! c)
            \<and> ?R2 c \<subseteq> (\<Union>c' \<in> FM_Mut fm. ?R c')"
    if c: "c \<in> FM_Mut fm" for c
  proof -
    note K = CB[OF c]
    note k1 = K[THEN conjunct1] and k2 = K[THEN conjunct2, THEN conjunct1] and k3 = K[THEN conjunct2, THEN conjunct2]
    have "(?R c - (?La \<union> ?Lb)) \<union> (if c = a2 then ?La else {}) \<union> (if c = a1 then ?Lb else {})
          \<subseteq> (\<Union>c' \<in> FM_Mut fm. ?R c')"
      using c m1 m2 La1 Lb2 by (auto split: if_splits)
    with k3 have "?R2 c \<subseteq> (\<Union>c' \<in> FM_Mut fm. ?R c')" by (rule subset_trans)
    with k1 k2 show ?thesis by (intro conjI)
  qed
  have mdisj: "?R2 c \<inter> ?R2 c' = {}" if c: "c \<in> FM_Mut fm" and c': "c' \<in> FM_Mut fm" and ne: "c \<noteq> c'" for c c'
  proof (rule swap_bounds_disjoint[where ha = "c = a1" and hb = "c = a2" and ha' = "c' = a1" and hb' = "c' = a2"
            and La = ?La and Lb = ?Lb and X = "?R c" and X' = "?R c'"])
    show "?R c \<inter> ?R c' = {}" using mo[OF c c' ne] by blast
    show "?R2 c \<subseteq> (?R c - (?La \<union> ?Lb)) \<union> (if c = a2 then ?La else {}) \<union> (if c = a1 then ?Lb else {})"
      by (rule CB[OF c, THEN conjunct2, THEN conjunct2])
    show "?R2 c' \<subseteq> (?R c' - (?La \<union> ?Lb)) \<union> (if c' = a2 then ?La else {}) \<union> (if c' = a1 then ?Lb else {})"
      by (rule CB[OF c', THEN conjunct2, THEN conjunct2])
    show "\<not> (c = a1 \<and> c' = a1)" using ne by blast
    show "\<not> (c = a2 \<and> c' = a2)" using ne by blast
    show "(c = a1 \<and> c' = a2) \<or> (c' = a1 \<and> c = a2) \<longrightarrow> ?La \<inter> ?Lb = {}"
    proof
      assume "(c = a1 \<and> c' = a2) \<or> (c' = a1 \<and> c = a2)"
      with ne have "a1 \<noteq> a2" by blast
      from mo[OF m1 m2 this] La1 Lb2 show "?La \<inter> ?Lb = {}" by blast
    qed
  qed
  \<comment> \<open>the pieces of the write set\<close>
  have PB: "\<exists>rg X X2. piece fm st ms t = Some (rg, X)
              \<and> piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) t = Some (rg, X2)
              \<and> X2 \<subseteq> (X - (?La \<union> ?Lb)) \<union> (if wr_below t a2 p2 then ?La else {})
                                         \<union> (if wr_below t a1 p1 then ?Lb else {})"
    if t: "t \<in> wr_tags fm st" for t
  proof (cases t)
    case (WT_Cell c)
    from t WT_Cell have own: "c \<in> fm_own fm st" by simp
    note K = CB[OF fm_ownD(3)[OF own], THEN conjunct2, THEN conjunct2]
    show ?thesis unfolding WT_Cell using K by simp
  next
    case (WT_Target a p0 q00)
    from t WT_Target have tg: "(a, p0, q00) \<in> FM_Wr fm" by simp
    from targets_okD(4)[OF si_targets[OF si] tg] obtain v0 where
      gv0: "get_value_at_path (IS_Store st ! a) p0 = Inr v0" by blast
    consider (o) "\<not> wr_below (WT_Target a p0 q00) a1 p1" "\<not> wr_below (WT_Target a p0 q00) a2 p2"
      | (x) "wr_below (WT_Target a p0 q00) a1 p1" "\<not> wr_below (WT_Target a p0 q00) a2 p2"
      | (y) "\<not> wr_below (WT_Target a p0 q00) a1 p1" "wr_below (WT_Target a p0 q00) a2 p2"
      | (b) "wr_below (WT_Target a p0 q00) a1 p1" "wr_below (WT_Target a p0 q00) a2 p2" by blast
    then show ?thesis
    proof cases
      case o
      \<comment> \<open>Core: the value at the target is not changed\<close>
      have gw: "get_value_at_path (?s2 ! a) p0 = get_value_at_path (IS_Store st ! a) p0"
      proof -
        consider (n) "a \<noteq> a1" "a \<noteq> a2" | (e1) "a = a1" "a1 \<noteq> a2" | (e2) "a = a2" "a1 \<noteq> a2"
          | (e12) "a = a1" "a1 = a2" by blast
        then show ?thesis
        proof cases
          case n
          then show ?thesis by (simp add: s2o)
        next
          case e1
          note A = oth1[OF tg[unfolded e1(1)] o(1)[unfolded e1(1)]]
          have "get_value_at_path u p0 = Inr v0" by (rule update_get_other[OF u1 A gv0[unfolded e1(1)]])
          then show ?thesis unfolding e1(1) s2a1[OF e1(2)] using gv0[unfolded e1(1)] by simp
        next
          case e2
          note A = oth2[OF tg[unfolded e2(1)] o(2)[unfolded e2(1)]]
          have "get_value_at_path w p0 = Inr v0" by (rule update_get_other[OF u2n[OF e2(2)] A gv0[unfolded e2(1)]])
          then show ?thesis unfolding e2(1) s2a2 using gv0[unfolded e2(1)] by simp
        next
          case e12
          note A1 = oth1[OF tg[unfolded e12(1)] o(1)[unfolded e12(1)]]
          have a2: "a = a2" using e12 by simp
          note A2 = oth2[OF tg[unfolded a2] o(2)[unfolded a2]]
          have g1: "get_value_at_path u p0 = Inr v0" by (rule update_get_other[OF u1 A1 gv0[unfolded e12(1)]])
          have "get_value_at_path w p0 = Inr v0" by (rule update_get_other[OF u2e[OF e12(2)] A2 g1])
          then show ?thesis unfolding e12(1) s2e[OF e12(2)] using gv0[unfolded e12(1)] by simp
        qed
      qed
      from sw_target_other[OF S12 tg o wr1 wr2 ar gw] obtain rg X where
        pc: "piece fm st ms (WT_Target a p0 q00) = Some (rg, X)"
        and pc2: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a p0 q00) = Some (rg, X)"
        and dj: "X \<inter> (?La \<union> ?Lb) = {}" by blast
      have "X \<subseteq> (X - (?La \<union> ?Lb)) \<union> (if wr_below (WT_Target a p0 q00) a2 p2 then ?La else {})
                                     \<union> (if wr_below (WT_Target a p0 q00) a1 p1 then ?Lb else {})"
        using dj by blast
      with pc pc2 show ?thesis unfolding WT_Target by blast
    next
      case x
      from x(1) obtain rest where a: "a = a1" and pa: "p1 = p0 @ rest" by auto
      note tg1 = tg[unfolded a] and x2 = x(2)[unfolded a]
      from update_get_prefix[OF u1[unfolded pa]] gv0[unfolded a] obtain wq wp where
        ur: "update_value_at_path v0 rest vb = Inr wq" and gu: "get_value_at_path u p0 = Inr wp"
        and fe: "flag_eq wp wq" by auto
      have gw: "get_value_at_path (?s2 ! a1) p0 = Inr wp"
      proof (cases "a1 = a2")
        case False
        show ?thesis unfolding s2a1[OF False] by (rule gu)
      next
        case True
        note A2 = oth2[OF tg1[unfolded True] x2[unfolded True]]
        have "get_value_at_path w p0 = Inr wp" by (rule update_get_other[OF u2e[OF True] A2 gu])
        then show ?thesis unfolding s2e[OF True] .
      qed
      from sw_target_one[OF S12 tg1 pa x2 wr1 wr2 ar gv0[unfolded a] ur fe gw] obtain rg X X2 where
        pc: "piece fm st ms (WT_Target a1 p0 q00) = Some (rg, X)"
        and pc2: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a1 p0 q00) = Some (rg, X2)"
        and sub: "X2 \<subseteq> (X - ?La) \<union> ?Lb" by blast
      have "X2 \<subseteq> (X - (?La \<union> ?Lb)) \<union> (if wr_below (WT_Target a1 p0 q00) a2 p2 then ?La else {})
                                      \<union> (if wr_below (WT_Target a1 p0 q00) a1 p1 then ?Lb else {})"
        using sub x(1)[unfolded a] by auto
      with pc pc2 show ?thesis unfolding WT_Target a by blast
    next
      case y
      from y(2) obtain rest where a: "a = a2" and pa: "p2 = p0 @ rest" by auto
      note tg2 = tg[unfolded a] and y1 = y(1)[unfolded a]
      \<comment> \<open>the cell of the second leaf before Core's second update\<close>
      define c2 where "c2 = (IS_Store st)[a1 := u] ! a2"
      have u2': "update_value_at_path c2 (p0 @ rest) va = Inr w" using u2 unfolding c2_def pa .
      have gc: "get_value_at_path c2 p0 = Inr v0"
      proof (cases "a1 = a2")
        case False
        then show ?thesis using gv0[unfolded a] by (simp add: c2_def)
      next
        case True
        note e = True[symmetric]
        note A1 = oth1[OF tg2[unfolded e] y1[unfolded e]]
        have "get_value_at_path u p0 = Inr v0" by (rule update_get_other[OF u1 A1 gv0[unfolded a e]])
        then show ?thesis using True ad1 by (simp add: c2_def)
      qed
      from update_get_prefix[OF u2'] gc obtain wq wp where
        ur: "update_value_at_path v0 rest va = Inr wq" and gw0: "get_value_at_path w p0 = Inr wp"
        and fe: "flag_eq wp wq" by auto
      have gw: "get_value_at_path (?s2 ! a2) p0 = Inr wp" using gw0 unfolding s2a2 .
      \<comment> \<open>the first leaf is apart from the second: the writes in the other order\<close>
      have tag: "WT_Target a2 p0 q00 \<in> wr_tags fm st" using tg2 by simp
      have dj: "gsz genv enc ty' = 0
                \<or> ptr_regions_disjoint (MP_Addr ba offa, gsz genv enc ty') (MP_Addr bb offb, gsz genv enc ty')"
      proof (cases "gsz genv enc ty' = 0")
        case True
        then show ?thesis by blast
      next
        case False
        from wp_target_in[OF W2 tg2 pa False] obtain b0 off0 n0 X0 where
          pc0: "piece fm st ms (WT_Target a2 p0 q00) = Some ((MP_Addr b0 off0, n0), X0)"
          and w: "(bb = b0 \<and> off0 \<le> offb \<and> offb + gsz genv enc ty' \<le> off0 + n0) \<or> bb \<in> X0"
          by (elim exE conjE)
        from wp_piece_out(2)[OF W1 rda tag pc0 y1] False
        have d: "ptr_regions_disjoint (MP_Addr b0 off0, n0) (MP_Addr ba offa, gsz genv enc ty')"
          and nx: "ba \<notin> X0" by blast+
        from inside_apart[OF d nx w] show ?thesis by blast
      qed
      from com[OF dj] obtain m1' where
        w1': "mem_write (MS_Mem ms) (MP_Addr bb offb) Ba = Some m1'"
        and w2': "mem_write m1' (MP_Addr ba offa) Bb = Some mem2" by blast
      from sw_target_one[OF S21 tg2 pa y1 w1' w2' ar gv0[unfolded a] ur fe gw] obtain rg X X2 where
        pc: "piece fm st ms (WT_Target a2 p0 q00) = Some (rg, X)"
        and pc2: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a2 p0 q00) = Some (rg, X2)"
        and sub: "X2 \<subseteq> (X - ?Lb) \<union> ?La" by blast
      have "X2 \<subseteq> (X - (?La \<union> ?Lb)) \<union> (if wr_below (WT_Target a2 p0 q00) a2 p2 then ?La else {})
                                      \<union> (if wr_below (WT_Target a2 p0 q00) a1 p1 then ?Lb else {})"
        using sub y(2)[unfolded a] by auto
      with pc pc2 show ?thesis unfolding WT_Target a by blast
    next
      case b
      from b(1) obtain r1 where a: "a = a1" and pa1: "p1 = p0 @ r1" by auto
      from b(2) obtain r2 where a': "a = a2" and pa2: "p2 = p0 @ r2" by auto
      have eq: "a1 = a2" using a a' by simp
      from apart eq have ap1: "\<not> path_prefix (strip_casts p1) (strip_casts p2)"
        and ap2: "\<not> path_prefix (strip_casts p2) (strip_casts p1)" by blast+
      from sw_target_both[OF S12 tg[unfolded a] eq pa1 pa2 ap1 ap2 wr1 wr2 ar u1 u2e[OF eq] s2e[OF eq]]
      obtain rg X X2 where
        pc: "piece fm st ms (WT_Target a1 p0 q00) = Some (rg, X)"
        and pc2: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a1 p0 q00) = Some (rg, X2)"
        and sub: "X2 \<subseteq> X" by blast
      have tag1: "WT_Target a1 p0 q00 \<in> wr_tags fm st" using tg[unfolded a] by simp
      have tag2: "WT_Target a2 p0 q00 \<in> wr_tags fm st" using tg[unfolded a'] by simp
      from wp_piece_in[OF W1 rda tag1 b(1)[unfolded a]] pc have LaX: "?La \<subseteq> X" by auto
      from wp_piece_in[OF W2 rdb tag2 b(2)[unfolded a']] pc[unfolded eq] have LbX: "?Lb \<subseteq> X" by auto
      have "X2 \<subseteq> (X - (?La \<union> ?Lb)) \<union> (if wr_below (WT_Target a1 p0 q00) a2 p2 then ?La else {})
                                      \<union> (if wr_below (WT_Target a1 p0 q00) a1 p1 then ?Lb else {})"
        using sub LaX LbX b(1)[unfolded a] b(2)[unfolded a] by auto
      with pc pc2 show ?thesis unfolding WT_Target a by blast
    qed
  qed
  have Laf: "?La \<subseteq> frame_X fm st ms" by (rule wp_reach_frame[OF W1 rda])
  have Lbf: "?Lb \<subseteq> frame_X fm st ms" by (rule wp_reach_frame[OF W2 rdb])
  have piece2: "(\<exists>X. piece fm st ms t = Some (rg, X)) \<and> X2 \<subseteq> frame_X fm st ms"
    if t: "t \<in> wr_tags fm st"
      and pc2: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) t = Some (rg, X2)" for t rg X2
  proof -
    from PB[OF t] pc2 obtain X where pc: "piece fm st ms t = Some (rg, X)"
      and sub: "X2 \<subseteq> (X - (?La \<union> ?Lb)) \<union> (if wr_below t a2 p2 then ?La else {})
                                         \<union> (if wr_below t a1 p1 then ?Lb else {})" by auto
    have "(X - (?La \<union> ?Lb)) \<union> (if wr_below t a2 p2 then ?La else {}) \<union> (if wr_below t a1 p1 then ?Lb else {})
          \<subseteq> frame_X fm st ms"
      using frame_X_I[OF t pc] Laf Lbf by (auto split: if_splits)
    with sub have "X2 \<subseteq> frame_X fm st ms" by (rule subset_trans)
    with pc show ?thesis by blast
  qed
  have pdisj: "X1 \<inter> X2 = {}"
    if t1: "t1 \<in> wr_tags fm st" and t2: "t2 \<in> wr_tags fm st" and ne: "t1 \<noteq> t2"
      and pc1: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) t1 = Some (rg1, X1)"
      and pc2: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) t2 = Some (rg2, X2)"
    for t1 t2 rg1 X1 rg2 X2
  proof -
    from PB[OF t1] pc1 obtain Y1 where o1: "piece fm st ms t1 = Some (rg1, Y1)"
      and s1: "X1 \<subseteq> (Y1 - (?La \<union> ?Lb)) \<union> (if wr_below t1 a2 p2 then ?La else {})
                                         \<union> (if wr_below t1 a1 p1 then ?Lb else {})" by auto
    from PB[OF t2] pc2 obtain Y2 where o2: "piece fm st ms t2 = Some (rg2, Y2)"
      and s2: "X2 \<subseteq> (Y2 - (?La \<union> ?Lb)) \<union> (if wr_below t2 a2 p2 then ?La else {})
                                         \<union> (if wr_below t2 a1 p1 then ?Lb else {})" by auto
    from si_pieces[OF si, unfolded pieces_ok_def, THEN conjunct2, rule_format, OF t1 t2 ne o1 o2]
    have YY: "Y1 \<inter> Y2 = {}" by blast
    show ?thesis
    proof (rule swap_bounds_disjoint[OF YY s1 s2])
      show "\<not> (wr_below t1 a1 p1 \<and> wr_below t2 a1 p1)" using wp_below_unique[OF W1 t1 _ t2] ne by blast
      show "\<not> (wr_below t1 a2 p2 \<and> wr_below t2 a2 p2)" using wp_below_unique[OF W2 t1 _ t2] ne by blast
      show "(wr_below t1 a1 p1 \<and> wr_below t2 a2 p2) \<or> (wr_below t2 a1 p1 \<and> wr_below t1 a2 p2) \<longrightarrow> ?La \<inter> ?Lb = {}"
      proof (intro impI, elim disjE conjE)
        assume b1: "wr_below t1 a1 p1" and b2: "wr_below t2 a2 p2"
        from wp_piece_in[OF W1 rda t1 b1] o1 have "?La \<subseteq> Y1" by auto
        moreover from wp_piece_in[OF W2 rdb t2 b2] o2 have "?Lb \<subseteq> Y2" by auto
        ultimately show "?La \<inter> ?Lb = {}" using YY by blast
      next
        assume b1: "wr_below t2 a1 p1" and b2: "wr_below t1 a2 p2"
        from wp_piece_in[OF W1 rda t2 b1] o2 have "?La \<subseteq> Y2" by auto
        moreover from wp_piece_in[OF W2 rdb t1 b2] o1 have "?Lb \<subseteq> Y1" by auto
        ultimately show "?La \<inter> ?Lb = {}" using YY by blast
      qed
    qed
  qed
  have tgt2: "\<exists>v. get_value_at_path (?s2 ! a) pa = Inr v" if "(a, pa, q1) \<in> FM_Wr fm" for a pa q1
  proof -
    have tag: "WT_Target a pa q1 \<in> wr_tags fm st" using that by simp
    from PB[OF tag] obtain rg X2 where
      "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) (WT_Target a pa q1) = Some (rg, X2)" by blast
    then show ?thesis by (auto simp: piece_def split: option.splits sum.splits)
  qed
  have keep2: "\<exists>v. get_value_at_path (?s2 ! a) pa = Inr v" if k: "(a, pa) \<in> FM_Keep fm" for a pa
  proof -
    from keep_okD(2)[OF si_keep[OF si] k] obtain v0 where g0: "get_value_at_path (IS_Store st ! a) pa = Inr v0" ..
    have wl1': "FM_StoreBase fm \<le> a1 \<or> (\<exists>p0 q0 rest. (a1, p0, q0) \<in> FM_Wr fm \<and> p1 = p0 @ rest)"
      using wl1 fm_ownD(1)[of a1 fm st] by blast
    have wl2': "FM_StoreBase fm \<le> a2 \<or> (\<exists>p0 q0 rest. (a2, p0, q0) \<in> FM_Wr fm \<and> p2 = p0 @ rest)"
      using wl2 fm_ownD(1)[of a2 fm st] by blast
    from keep_write[OF si_keep[OF si] k wl1' ad1 u1 g0]
    obtain v1 where g1: "get_value_at_path ((IS_Store st)[a1 := u] ! a) pa = Inr v1" ..
    have ad2': "a2 < length ((IS_Store st)[a1 := u])" using ad2 by simp
    show ?thesis by (rule keep_write[OF si_keep[OF si] k wl2' ad2' u2 g1])
  qed
  show "frame_rel cg fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>)"
    by (rule frame_change(1)[OF fr si len nm2 tw(1) tw(2) tw(3) tw(4) sm mut2 mdisj prot2 piece2 pdisj tgt2 keep2])
  show "stmt_inv cg fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>)"
    by (rule frame_change(2)[OF fr si len nm2 tw(1) tw(2) tw(3) tw(4) sm mut2 mdisj prot2 piece2 pdisj tgt2 keep2])
  show "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms (ms \<lparr> MS_Mem := mem2 \<rparr>)" by (rule tw(4))
  show "wr_le ms (frame_R fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>))
                 (frame_X fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>))
                 (frame_R fm st ms) (frame_X fm st ms)"
    by (rule frame_change(3)[OF fr si len nm2 tw(1) tw(2) tw(3) tw(4) sm mut2 mdisj prot2 piece2 pdisj tgt2 keep2])
  have m3: "?R2 c \<subseteq> (\<Union>c' \<in> FM_Mut fm. ?R c')" if "c \<in> FM_Mut fm" for c
    by (rule mut2[OF that, THEN conjunct2, THEN conjunct2])
  have "mut_reach fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) = (\<Union>c \<in> FM_Mut fm. ?R2 c)"
    unfolding mut_reach_def by simp
  also have "\<dots> \<subseteq> (\<Union>c' \<in> FM_Mut fm. ?R c')" by (rule UN_least) (rule m3)
  finally show "mut_reach fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := mem2 \<rparr>) \<subseteq> mut_reach fm st ms"
    unfolding mut_reach_def .
qed


end

end
