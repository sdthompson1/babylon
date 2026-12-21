theory SimStmtRel
  imports SimAnchor CorePathFacts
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
proof -
  have *: "(\<forall>(p, n) \<in> R. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
           = (\<forall>p n ofs. (p, n) \<in> R \<longrightarrow> p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))" for b k
    by auto
  show ?thesis unfolding frame_kept_def * ..
qed

(* The same with the ranges of a block as pairs; the introduction rule and
   the two parts. *)
lemma frame_kept_alt2:
  "frame_kept R X mem mem' \<longleftrightarrow>
     (\<forall>b data. fmlookup (MM_Blocks mem) b = Some data \<longrightarrow> b \<notin> X \<longrightarrow>
        (\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
           \<and> (\<forall>k < length data.
                 (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                 \<longrightarrow> data' ! k = data ! k)))
     \<and> (\<forall>b < MM_Next mem. fmlookup (MM_Blocks mem) b = None \<longrightarrow> fmlookup (MM_Blocks mem') b = None)"
proof -
  have *: "(\<forall>p n ofs. (p, n) \<in> R \<longrightarrow> p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
           = (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))" for b k
    by auto
  show ?thesis unfolding frame_kept_alt * ..
qed

lemma frame_keptI:
  assumes "\<And>b data. fmlookup (MM_Blocks mem) b = Some data \<Longrightarrow> b \<notin> X \<Longrightarrow>
             \<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
               \<and> (\<forall>k < length data.
                     (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                     \<longrightarrow> data' ! k = data ! k)"
    and "\<And>b. b < MM_Next mem \<Longrightarrow> fmlookup (MM_Blocks mem) b = None \<Longrightarrow> fmlookup (MM_Blocks mem') b = None"
  shows "frame_kept R X mem mem'"
  unfolding frame_kept_alt2
proof (intro conjI allI impI)
  fix b data assume "fmlookup (MM_Blocks mem) b = Some data" and "b \<notin> X"
  then show "\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
               \<and> (\<forall>k < length data.
                     (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                     \<longrightarrow> data' ! k = data ! k)"
    by (rule assms(1))
next
  fix b assume "b < MM_Next mem" and "fmlookup (MM_Blocks mem) b = None"
  then show "fmlookup (MM_Blocks mem') b = None" by (rule assms(2))
qed

lemma frame_kept_live:
  assumes "frame_kept R X mem mem'" and "fmlookup (MM_Blocks mem) b = Some data" and "b \<notin> X"
  shows "\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
               \<and> (\<forall>k < length data.
                     (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                     \<longrightarrow> data' ! k = data ! k)"
  by (rule assms(1)[unfolded frame_kept_alt2, THEN conjunct1, rule_format, OF assms(2,3)])

lemma frame_kept_readable:
  assumes fk: "frame_kept R X mem mem'" and rd: "mem_read mem (MP_Addr b off) n = Some bs" and nX: "b \<notin> X"
  shows "mem_read mem' (MP_Addr b off) n \<noteq> None"
proof -
  from mem_read_Some_block[OF rd] obtain data where l: "fmlookup (MM_Blocks mem) b = Some data"
    and le: "off + n \<le> length data" by auto
  from frame_kept_live[OF fk l nX] obtain data' where l': "fmlookup (MM_Blocks mem') b = Some data'"
    and len: "length data' = length data" by blast
  show ?thesis using l' len le by (simp add: mem_read_def)
qed

lemma frame_kept_dead:
  assumes "frame_kept R X mem mem'" and "b < MM_Next mem" and "fmlookup (MM_Blocks mem) b = None"
  shows "fmlookup (MM_Blocks mem') b = None"
  by (rule assms(1)[unfolded frame_kept_alt2, THEN conjunct2, rule_format, OF assms(2,3)])

lemma frame_kept_mono:
  assumes fk: "frame_kept R X mem mem'" and R: "R \<subseteq> R'" and X: "X \<subseteq> X'"
  shows "frame_kept R' X' mem mem'"
proof (rule frame_keptI)
  fix b data assume lk: "fmlookup (MM_Blocks mem) b = Some data" and bX: "b \<notin> X'"
  from bX X have bX0: "b \<notin> X" by blast
  from frame_kept_live[OF fk lk bX0] obtain data' where lk': "fmlookup (MM_Blocks mem') b = Some data'"
    and len: "length data' = length data"
    and eq: "\<forall>k < length data. (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                \<longrightarrow> data' ! k = data ! k"
    by (elim exE conjE)
  have "\<forall>k < length data. (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R' \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                \<longrightarrow> data' ! k = data ! k"
    using eq R by blast
  with lk' len show "\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
               \<and> (\<forall>k < length data.
                     (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R' \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                     \<longrightarrow> data' ! k = data ! k)"
    by blast
next
  fix b assume "b < MM_Next mem" and "fmlookup (MM_Blocks mem) b = None"
  then show "fmlookup (MM_Blocks mem') b = None" by (rule frame_kept_dead[OF fk])
qed

lemma frame_kept_refl [simp]: "frame_kept R X mem mem"
  unfolding frame_kept_def by auto

lemma ext_frame_refl [simp]: "ext_frame R X ms ms"
  unfolding ext_frame_def by simp

lemma ext_frame_mono:
  assumes "ext_frame R X ms ms'" and "R \<subseteq> R'" and "X \<subseteq> X'"
  shows "ext_frame R' X' ms ms'"
  using assms(1) frame_kept_mono[OF _ assms(2,3)] unfolding ext_frame_def by blast

(* The statements of a term write nothing that existed. *)
lemma mext_ext_frame:
  assumes "mext ms ms'" and "mem_wf (MS_Mem ms)"
  shows "ext_frame {} {} ms ms'"
proof -
  note mx = assms(1)
  have kept: "frame_kept {} {} (MS_Mem ms) (MS_Mem ms')"
  proof (rule frame_keptI)
    fix b data assume lk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
    have "b < MM_Next (MS_Mem ms)" using assms(2) lk unfolding mem_wf_def by blast
    from mextw_below[OF mx this] lk
    show "\<exists>data'. fmlookup (MM_Blocks (MS_Mem ms')) b = Some data' \<and> length data' = length data
               \<and> (\<forall>k < length data.
                     (\<forall>ofs n. (MP_Addr b ofs, n) \<in> {} \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                     \<longrightarrow> data' ! k = data ! k)"
      by simp
  next
    fix b assume "b < MM_Next (MS_Mem ms)" and "fmlookup (MM_Blocks (MS_Mem ms)) b = None"
    with mextw_below[OF mx, of b] show "fmlookup (MM_Blocks (MS_Mem ms')) b = None" by simp
  qed
  from mx have stack: "\<exists>new. MS_Stack ms' = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None)"
    unfolding mextwt_def by blast
  show ?thesis
    unfolding ext_frame_def
    using mextw_globals[OF mx] mextw_vars[OF mx] mextw_next[OF mx] kept stack mextw_wf[OF mx]
    by (intro conjI) (simp, simp, simp, simp, blast, blast)
qed

lemma wr_le_refl [simp]: "wr_le ms R X R X"
  unfolding wr_le_def by auto

lemma wr_le_trans:
  assumes "wr_le ms R1 X1 R X" and "wr_le ms1 R2 X2 R1 X1" and "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1)"
  shows "wr_le ms R2 X2 R X"
proof -
  have X1: "X1 \<subseteq> X \<union> {MM_Next (MS_Mem ms)..}"
    and R1: "\<And>rg. rg \<in> R1 \<Longrightarrow> rg \<in> R \<or> ptr_in {MM_Next (MS_Mem ms)..} (fst rg)"
    using assms(1) unfolding wr_le_def by blast+
  have X2: "X2 \<subseteq> X1 \<union> {MM_Next (MS_Mem ms1)..}"
    and R2: "\<And>rg. rg \<in> R2 \<Longrightarrow> rg \<in> R1 \<or> ptr_in {MM_Next (MS_Mem ms1)..} (fst rg)"
    using assms(2) unfolding wr_le_def by blast+
  have up: "{MM_Next (MS_Mem ms1)..} \<subseteq> {MM_Next (MS_Mem ms)..}" using assms(3) by auto
  have "X2 \<subseteq> X \<union> {MM_Next (MS_Mem ms)..}" using X1 X2 assms(3) by fastforce
  moreover have "rg \<in> R \<or> ptr_in {MM_Next (MS_Mem ms)..} (fst rg)" if "rg \<in> R2" for rg
    using R2[OF that] R1[of rg] ptr_in_mono[OF _ up, of "fst rg"] by blast
  ultimately show ?thesis unfolding wr_le_def by blast
qed

lemma wr_le_later:
  assumes "wr_le ms1 R' X' R X" and "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1)"
  shows "wr_le ms R' X' R X"
  by (rule wr_le_trans[OF wr_le_refl assms])

lemma wr_le_mono:
  assumes "wr_le ms R' X' R X" and "R'' \<subseteq> R'" and "X'' \<subseteq> X'"
  shows "wr_le ms R'' X'' R X"
  using assms unfolding wr_le_def by blast

(* The same ranges added on both sides (the return buffer). *)
lemma wr_le_Un:
  assumes "wr_le ms R' X' R X"
  shows "wr_le ms (R' \<union> E) X' (R \<union> E) X"
  using assms unfolding wr_le_def by blast

(* Two frame clauses compose when the second write set is inside the first,
   up to blocks that are new since the first state; no block of the stack
   list in between is one that the second may free. *)
lemma ext_frame_trans:
  assumes ef1: "ext_frame R X ms ms1" and ef2: "ext_frame R1 X1 ms1 ms2" and wl: "wr_le ms R1 X1 R X"
    and stk: "\<forall>b \<in> set (MS_Stack ms1). b \<notin> X1" and wf: "mem_wf (MS_Mem ms)"
  shows "ext_frame R X ms ms2"
proof -
  note fk1 = ef_kept[OF ef1] and fk2 = ef_kept[OF ef2]
  have nx1: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1)" by (rule ef_next[OF ef1])
  have nx2: "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2)" by (rule ef_next[OF ef2])
  have wf1: "mem_wf (MS_Mem ms1)" by (rule ef_wf[OF ef1 wf])
  have wf2: "mem_wf (MS_Mem ms2)" by (rule ef_wf[OF ef2 wf1])
  have X1: "X1 \<subseteq> X \<union> {MM_Next (MS_Mem ms)..}"
    and R1: "\<And>rg. rg \<in> R1 \<Longrightarrow> rg \<in> R \<or> ptr_in {MM_Next (MS_Mem ms)..} (fst rg)"
    using wl unfolding wr_le_def by blast+
  have kept: "frame_kept R X (MS_Mem ms) (MS_Mem ms2)"
  proof (rule frame_keptI)
    fix b data assume lk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data" and bX: "b \<notin> X"
    have lt: "b < MM_Next (MS_Mem ms)" using wf lk unfolding mem_wf_def by blast
    from frame_kept_live[OF fk1 lk bX] obtain data1 where lk1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data1"
      and len1: "length data1 = length data"
      and eq1: "\<forall>k < length data. (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                  \<longrightarrow> data1 ! k = data ! k"
      by (elim exE conjE)
    have bX1: "b \<notin> X1" using X1 bX lt by auto
    from frame_kept_live[OF fk2 lk1 bX1] obtain data2 where lk2: "fmlookup (MM_Blocks (MS_Mem ms2)) b = Some data2"
      and len2: "length data2 = length data1"
      and eq2: "\<forall>k < length data1. (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R1 \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                  \<longrightarrow> data2 ! k = data1 ! k"
      by (elim exE conjE)
    have eq: "data2 ! k = data ! k"
      if k: "k < length data" and out: "\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n)" for k
    proof -
      (* A range of the second write set in an old block is a range of the
         first. *)
      have "\<forall>ofs n. (MP_Addr b ofs, n) \<in> R1 \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n)"
      proof (intro allI impI)
        fix ofs n assume "(MP_Addr b ofs, n) \<in> R1"
        from R1[OF this] lt have "(MP_Addr b ofs, n) \<in> R" by simp
        with out show "\<not> (ofs \<le> k \<and> k < ofs + n)" by blast
      qed
      with eq2 k len1 have "data2 ! k = data1 ! k" by simp
      with eq1 k out show ?thesis by simp
    qed
    show "\<exists>data'. fmlookup (MM_Blocks (MS_Mem ms2)) b = Some data' \<and> length data' = length data
               \<and> (\<forall>k < length data.
                     (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                     \<longrightarrow> data' ! k = data ! k)"
      using lk2 len2 len1 eq by simp
  next
    fix b assume lt: "b < MM_Next (MS_Mem ms)" and dead: "fmlookup (MM_Blocks (MS_Mem ms)) b = None"
    have "fmlookup (MM_Blocks (MS_Mem ms1)) b = None" by (rule frame_kept_dead[OF fk1 lt dead])
    moreover have "b < MM_Next (MS_Mem ms1)" using lt nx1 by simp
    ultimately show "fmlookup (MM_Blocks (MS_Mem ms2)) b = None" by (rule frame_kept_dead[OF fk2, rotated])
  qed
  from ef_stack[OF ef1] obtain new1 where s1: "MS_Stack ms1 = new1 @ MS_Stack ms" and d1: "distinct new1"
    and n1: "\<forall>b \<in> set new1. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms1)
                \<and> fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
    by (elim exE conjE)
  from ef_stack[OF ef2] obtain new2 where s2: "MS_Stack ms2 = new2 @ MS_Stack ms1" and d2: "distinct new2"
    and n2: "\<forall>b \<in> set new2. MM_Next (MS_Mem ms1) \<le> b \<and> b < MM_Next (MS_Mem ms2)
                \<and> fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
    by (elim exE conjE)
  have stack: "MS_Stack ms2 = (new2 @ new1) @ MS_Stack ms" using s1 s2 by simp
  have dist: "distinct (new2 @ new1)"
    using d1 d2 n1 n2 by (fastforce simp: disjoint_iff)
  have new: "\<forall>b \<in> set (new2 @ new1). MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms2)
                \<and> fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
  proof
    fix b assume "b \<in> set (new2 @ new1)"
    then consider "b \<in> set new2" | "b \<in> set new1" by auto
    then show "MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms2)
                \<and> fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
    proof cases
      case 1
      with n2 nx1 show ?thesis by fastforce
    next
      case 2
      with n1 have lo: "MM_Next (MS_Mem ms) \<le> b" and hi: "b < MM_Next (MS_Mem ms1)"
        and live: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None" by blast+
      from live obtain data1 where lk1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data1" by blast
      (* A block of the stack list in between is not one that the second
         may free. *)
      have "b \<notin> X1" using stk s1 2 by simp
      from frame_kept_live[OF fk2 lk1 this] have "fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None" by auto
      with lo hi nx2 show ?thesis by simp
    qed
  qed
  show ?thesis unfolding ext_frame_def
  proof (intro conjI)
    show "MS_Globals ms2 = MS_Globals ms" using ef_globals[OF ef1] ef_globals[OF ef2] by simp
    show "vars_le ms ms2" by (rule vars_le_trans[OF ef_vars[OF ef1] ef_vars[OF ef2]])
    show "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms2)" using nx1 nx2 by simp
    show "frame_kept R X (MS_Mem ms) (MS_Mem ms2)" by (rule kept)
    show "\<exists>new. MS_Stack ms2 = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms2)
                \<and> fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None)"
      using stack dist new by blast
    show "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ms2)" using wf2 by simp
  qed
qed

(* A write in a later state: inside the write set, or to a block that is
   new since the first state. *)
lemma ext_frame_write:
  assumes ef: "ext_frame R X ms ms1" and wf: "mem_wf (MS_Mem ms)"
    and w: "mem_write (MS_Mem ms1) (MP_Addr b off) new = Some m'"
    and cov: "range_in (MP_Addr b off, length new) R X \<or> MM_Next (MS_Mem ms) \<le> b"
  shows "ext_frame R X ms (ms1 \<lparr> MS_Mem := m' \<rparr>)"
proof -
  note fk = ef_kept[OF ef]
  have lk: "fmlookup (MM_Blocks m') b' = (if b' = b then map_option (splice off new) (fmlookup (MM_Blocks (MS_Mem ms1)) b)
                                       else fmlookup (MM_Blocks (MS_Mem ms1)) b')" for b'
    using mem_write_lookup[OF w] by simp
  obtain bs where lkb: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some bs" and le: "off + length new \<le> length bs"
    using w by (auto simp: mem_write_def split: option.splits if_splits)
  have nx: "MM_Next m' = MM_Next (MS_Mem ms1)" by (rule mem_write_next[OF w])
  have live: "fmlookup (MM_Blocks m') b' \<noteq> None" if "fmlookup (MM_Blocks (MS_Mem ms1)) b' \<noteq> None" for b'
    using that lk[of b'] lkb by auto
  have dead: "fmlookup (MM_Blocks m') b' = None" if "fmlookup (MM_Blocks (MS_Mem ms1)) b' = None" for b'
    using that lk[of b'] lkb by auto
  have kept: "frame_kept R X (MS_Mem ms) m'"
  proof (rule frame_keptI)
    fix b' data assume lk0: "fmlookup (MM_Blocks (MS_Mem ms)) b' = Some data" and bX: "b' \<notin> X"
    from frame_kept_live[OF fk lk0 bX] obtain data1 where lk1: "fmlookup (MM_Blocks (MS_Mem ms1)) b' = Some data1"
      and len1: "length data1 = length data"
      and eq1: "\<forall>k < length data. (\<forall>ofs n. (MP_Addr b' ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                  \<longrightarrow> data1 ! k = data ! k"
      by (elim exE conjE)
    show "\<exists>data'. fmlookup (MM_Blocks m') b' = Some data' \<and> length data' = length data
               \<and> (\<forall>k < length data.
                     (\<forall>ofs n. (MP_Addr b' ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                     \<longrightarrow> data' ! k = data ! k)"
    proof (cases "b' = b")
      case False
      then show ?thesis using lk[of b'] lk1 len1 eq1 by simp
    next
      case True
      (* The block is old, so the write is inside a range of R. *)
      have lt: "b < MM_Next (MS_Mem ms)" using wf lk0 True unfolding mem_wf_def by blast
      with cov have "range_in (MP_Addr b off, length new) R X" by simp
      then obtain off' n' where rg: "(MP_Addr b off', n') \<in> R" and lo: "off' \<le> off"
        and hi: "off + length new \<le> off' + n'"
        using bX True unfolding range_in_def by auto
      have bs: "data1 = bs" using lk1 lkb True by simp
      have lk': "fmlookup (MM_Blocks m') b' = Some (splice off new bs)" using lk[of b] lkb True by simp
      have len': "length (splice off new bs) = length data" using le len1 bs by (simp add: length_splice)
      have eq: "splice off new bs ! k = data ! k"
        if k: "k < length data"
          and out: "\<forall>ofs n. (MP_Addr b' ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n)" for k
      proof -
        from out rg True have "\<not> (off' \<le> k \<and> k < off' + n')" by blast
        with lo hi have "k < off \<or> off + length new \<le> k" by auto
        from splice_nth_outside[OF le this] have "splice off new bs ! k = data1 ! k" using bs by simp
        with eq1 k out show ?thesis by simp
      qed
      show ?thesis using lk' len' eq by simp
    qed
  next
    fix b' assume lt: "b' < MM_Next (MS_Mem ms)" and dd: "fmlookup (MM_Blocks (MS_Mem ms)) b' = None"
    show "fmlookup (MM_Blocks m') b' = None" by (rule dead[OF frame_kept_dead[OF fk lt dd]])
  qed
  from ef_stack[OF ef] obtain new1 where s1: "MS_Stack ms1 = new1 @ MS_Stack ms" and d1: "distinct new1"
    and n1: "\<forall>b \<in> set new1. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms1)
                \<and> fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
    by (elim exE conjE)
  have n1': "\<forall>b \<in> set new1. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next m' \<and> fmlookup (MM_Blocks m') b \<noteq> None"
    using n1 nx live by simp
  have wf': "mem_wf m'" by (rule mem_wf_write[OF ef_wf[OF ef wf] w])
  show ?thesis unfolding ext_frame_def
  proof (intro conjI)
    show "MS_Globals (ms1 \<lparr> MS_Mem := m' \<rparr>) = MS_Globals ms" using ef_globals[OF ef] by simp
    show "vars_le ms (ms1 \<lparr> MS_Mem := m' \<rparr>)" using ef_vars[OF ef] by (simp add: vars_le_def)
    show "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem (ms1 \<lparr> MS_Mem := m' \<rparr>))" using ef_next[OF ef] nx by simp
    show "frame_kept R X (MS_Mem ms) (MS_Mem (ms1 \<lparr> MS_Mem := m' \<rparr>))" using kept by simp
    show "\<exists>new. MS_Stack (ms1 \<lparr> MS_Mem := m' \<rparr>) = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem (ms1 \<lparr> MS_Mem := m' \<rparr>))
                \<and> fmlookup (MM_Blocks (MS_Mem (ms1 \<lparr> MS_Mem := m' \<rparr>))) b \<noteq> None)"
      using s1 d1 n1' by simp
    show "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem (ms1 \<lparr> MS_Mem := m' \<rparr>))" using wf' by simp
  qed
qed

(* Memory that the frame clause keeps: byte ranges in blocks outside X that
   are disjoint from the ranges of R; and whole blocks. *)
lemma ext_frame_ranges_agree:
  assumes ef: "ext_frame R X ms ms'"
    and nX: "\<And>p n b off. (p, n) \<in> Rs \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> X"
    and dj: "\<And>rg rg'. rg \<in> Rs \<Longrightarrow> rg' \<in> R \<Longrightarrow> ptr_regions_disjoint rg rg'"
  shows "ranges_agree (MS_Mem ms) (MS_Mem ms') Rs"
proof (rule ranges_agreeI)
  fix b off n data assume rin: "(MP_Addr b off, n) \<in> Rs" and lk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
  have bX: "b \<notin> X" by (rule nX[OF rin refl])
  from frame_kept_live[OF ef_kept[OF ef] lk bX] obtain data' where lk': "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data'"
    and len: "length data' = length data"
    and eq: "\<forall>k < length data. (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                \<longrightarrow> data' ! k = data ! k"
    by (elim exE conjE)
  have "data' ! k = data ! k" if k: "off \<le> k" "k < off + n" "k < length data" for k
  proof -
    have "\<forall>ofs n'. (MP_Addr b ofs, n') \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n')"
    proof (intro allI impI)
      fix ofs n' assume "(MP_Addr b ofs, n') \<in> R"
      from dj[OF rin this] have "off + n \<le> ofs \<or> ofs + n' \<le> off" by (simp add: ptr_regions_disjoint_def)
      with k show "\<not> (ofs \<le> k \<and> k < ofs + n')" by auto
    qed
    with eq k(3) show ?thesis by simp
  qed
  with lk' len show "\<exists>d'. fmlookup (MM_Blocks (MS_Mem ms')) b = Some d' \<and> length d' = length data
                  \<and> (\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length data \<longrightarrow> d' ! k = data ! k)"
    by simp
qed

(* The same when a range of no bytes need not be disjoint from anything: of
   such a range, only its block is kept. *)
lemma ext_frame_ranges_agree0:
  assumes ef: "ext_frame R X ms ms'"
    and nX: "\<And>p n b off. (p, n) \<in> Rs \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> X"
    and dj: "\<And>rg rg'. rg \<in> Rs \<Longrightarrow> rg' \<in> R \<Longrightarrow> snd rg = 0 \<or> ptr_regions_disjoint rg rg'"
  shows "ranges_agree (MS_Mem ms) (MS_Mem ms') Rs"
proof (rule ranges_agreeI)
  fix b off n data assume rin: "(MP_Addr b off, n) \<in> Rs" and lk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
  have bX: "b \<notin> X" by (rule nX[OF rin refl])
  from frame_kept_live[OF ef_kept[OF ef] lk bX] obtain data' where lk': "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data'"
    and len: "length data' = length data"
    and eq: "\<forall>k < length data. (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                \<longrightarrow> data' ! k = data ! k"
    by (elim exE conjE)
  have "data' ! k = data ! k" if k: "off \<le> k" "k < off + n" "k < length data" for k
  proof -
    have "\<forall>ofs n'. (MP_Addr b ofs, n') \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n')"
    proof (intro allI impI)
      fix ofs n' assume "(MP_Addr b ofs, n') \<in> R"
      from dj[OF rin this] have "n = 0 \<or> off + n \<le> ofs \<or> ofs + n' \<le> off"
        by (auto simp: ptr_regions_disjoint_def)
      with k show "\<not> (ofs \<le> k \<and> k < ofs + n')" by auto
    qed
    with eq k(3) show ?thesis by simp
  qed
  with lk' len show "\<exists>d'. fmlookup (MM_Blocks (MS_Mem ms')) b = Some d' \<and> length d' = length data
                  \<and> (\<forall>k. off \<le> k \<longrightarrow> k < off + n \<longrightarrow> k < length data \<longrightarrow> d' ! k = data ! k)"
    by simp
qed

lemma ext_frame_blocks_agree:
  assumes ef: "ext_frame R X ms ms'" and below: "S \<subseteq> {..<MM_Next (MS_Mem ms)}" and SX: "S \<inter> X = {}"
    and nR: "\<And>p n b off. (p, n) \<in> R \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> S"
  shows "blocks_agree (MS_Mem ms) (MS_Mem ms') S" and "mem_agree S (MS_Mem ms) (MS_Mem ms')"
proof -
  have same: "fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b" if bS: "b \<in> S" for b
  proof (cases "fmlookup (MM_Blocks (MS_Mem ms)) b")
    case None
    have "b < MM_Next (MS_Mem ms)" using below bS by auto
    from frame_kept_dead[OF ef_kept[OF ef] this None] None show ?thesis by simp
  next
    case (Some data)
    have bX: "b \<notin> X" using SX bS by auto
    from frame_kept_live[OF ef_kept[OF ef] Some bX] obtain data' where lk': "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data'"
      and len: "length data' = length data"
      and eq: "\<forall>k < length data. (\<forall>ofs n. (MP_Addr b ofs, n) \<in> R \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                  \<longrightarrow> data' ! k = data ! k"
      by (elim exE conjE)
    have none: "\<forall>ofs n. (MP_Addr b ofs, n) \<notin> R" using nR bS by blast
    have "data' = data" by (rule nth_equalityI[OF len]) (use eq len none in simp)
    with lk' Some show ?thesis by simp
  qed
  show "blocks_agree (MS_Mem ms) (MS_Mem ms') S" unfolding blocks_agree_def using same by blast
  show "mem_agree S (MS_Mem ms) (MS_Mem ms')" unfolding mem_agree_def using same by blast
qed

lemma fm_kept_refl [simp]: "fm_kept fm fm n"
  unfolding fm_kept_def by simp

lemma fm_kept_trans:
  assumes "fm_kept fm fm1 n" and "fm_kept fm1 fm2 n1" and "n \<le> n1"
  shows "fm_kept fm fm2 n"
  using assms unfolding fm_kept_def by auto


section \<open>What does not read the values of the store\<close>

(* The representations of the variables, the size parameters and the rest of
   aux_rel read the Core state only through the locations of the variables
   and the type arguments. *)
lemma vars_rel_cong:
  assumes "\<And>x. var_loc st' x = var_loc st x" and "IS_TyArgs st' = IS_TyArgs st"
  shows "vars_rel cg fm st' ms = vars_rel cg fm st ms"
  unfolding vars_rel_def assms ..

lemma sizes_rel_cong:
  assumes "IS_TyArgs st' = IS_TyArgs st"
  shows "sizes_rel cg fm st' ms = sizes_rel cg fm st ms"
  unfolding sizes_rel_def asz_def assms ..

lemma ptrs_rel_cong:
  assumes "\<And>x. var_loc st' x = var_loc st x" and "IS_TyArgs st' = IS_TyArgs st"
  shows "ptrs_rel cg fm st' ms0 ms = ptrs_rel cg fm st ms0 ms"
  unfolding ptrs_rel_def assms ..

lemma aux_rel_cong:
  assumes "\<And>x. var_loc st' x = var_loc st x" and "IS_TyArgs st' = IS_TyArgs st"
  shows "aux_rel cg fm st' ms0 ms = aux_rel cg fm st ms0 ms"
  unfolding aux_rel_def vars_rel_cong[OF assms] sizes_rel_cong[OF assms(2)] ptrs_rel_cong[OF assms] ..

(* The clauses of aux_rel. *)
lemma aux_relD:
  assumes "aux_rel cg fm st ms ms'"
  shows ar_vars: "vars_rel cg fm st ms'" and ar_sizes: "sizes_rel cg fm st ms'"
    and ar_ptrs: "ptrs_rel cg fm st ms ms'"
    and ar_ret: "CG_Ret cg = RK_Buf \<Longrightarrow>
           \<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    and ar_place: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
           place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and ar_read: "\<And>a p q ty. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> type_at_path genv (FM_Typing fm ! a) p = Some ty \<Longrightarrow>
           \<not> is_complete_type ty \<Longrightarrow>
           mem_read (MS_Mem ms') q (gsz genv enc ty) = mem_read (MS_Mem ms) q (gsz genv enc ty)"
proof -
  note A = assms[unfolded aux_rel_def]
  show "vars_rel cg fm st ms'" by (rule A[THEN conjunct1])
  show "sizes_rel cg fm st ms'" by (rule A[THEN conjunct2, THEN conjunct1])
  show "ptrs_rel cg fm st ms ms'" by (rule A[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  show "\<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    if "CG_Ret cg = RK_Buf"
    by (rule A[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF that])
  note T = A[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  show "place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    if "(a, p, q) \<in> FM_Wr fm" for a p q
    using T that by blast
  show "mem_read (MS_Mem ms') q (gsz genv enc ty) = mem_read (MS_Mem ms) q (gsz genv enc ty)"
    if "(a, p, q) \<in> FM_Wr fm" and "type_at_path genv (FM_Typing fm ! a) p = Some ty" and "\<not> is_complete_type ty"
    for a p q ty
    using T that by blast
qed

lemma aux_relI:
  assumes "vars_rel cg fm st ms'" and "sizes_rel cg fm st ms'" and "ptrs_rel cg fm st ms ms'"
    and "CG_Ret cg = RK_Buf \<Longrightarrow>
           \<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    and "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow>
           place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and "\<And>a p q ty. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> type_at_path genv (FM_Typing fm ! a) p = Some ty \<Longrightarrow>
           \<not> is_complete_type ty \<Longrightarrow>
           mem_read (MS_Mem ms') q (gsz genv enc ty) = mem_read (MS_Mem ms) q (gsz genv enc ty)"
  shows "aux_rel cg fm st ms ms'"
  unfolding aux_rel_def
proof (intro conjI impI)
  show "vars_rel cg fm st ms'" and "sizes_rel cg fm st ms'" by (rule assms(1), rule assms(2))
  show "ptrs_rel cg fm st ms ms'" by (rule assms(3))
  show "\<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    if "CG_Ret cg = RK_Buf" by (rule assms(4)[OF that])
  show "\<forall>(a, p, q) \<in> FM_Wr fm.
          place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q
          \<and> (\<forall>ty. type_at_path genv (FM_Typing fm ! a) p = Some ty \<longrightarrow> \<not> is_complete_type ty \<longrightarrow>
                mem_read (MS_Mem ms') q (gsz genv enc ty) = mem_read (MS_Mem ms) q (gsz genv enc ty))"
    using assms(5,6) by blast
qed

(* The value that a variable holds is determined. *)
lemma var_holds_fun: "var_holds F ms n cty mv \<Longrightarrow> var_holds F' ms n cty' mv' \<Longrightarrow> mv' = mv"
  unfolding var_holds_def by auto

(* The two clauses of ptrs_rel. *)
lemma ptrs_relD:
  assumes "ptrs_rel cg fm st ms ms'"
  shows pr_ptr: "\<And>x n loc r ty0 path ty. fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc
           \<Longrightarrow> loc_root fm loc = (r, ty0, path) \<Longrightarrow> type_at_path genv ty0 path = Some ty
           \<Longrightarrow> \<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty q"
    and pr_buf: "\<And>x rep a loc r ty0 path. fmlookup (CG_Vars cg) x = Some rep \<Longrightarrow> rep_addr rep = Some a
           \<Longrightarrow> (\<And>n. rep \<noteq> VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc \<Longrightarrow> loc_root fm loc = (r, ty0, path)
           \<Longrightarrow> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty0 (region_ptr r)"
    and pr_lazy: "\<And>x ll n. fmlookup (CG_Vars cg) x = Some (VR_Lazy ll) \<Longrightarrow> ll_base ll = VR_Ptr n
           \<Longrightarrow> \<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') (ity st (ll_base_ty ll)) q"
proof -
  note A = assms[unfolded ptrs_rel_def]
  show "\<And>x ll n. fmlookup (CG_Vars cg) x = Some (VR_Lazy ll) \<Longrightarrow> ll_base ll = VR_Ptr n
           \<Longrightarrow> \<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') (ity st (ll_base_ty ll)) q"
    by (rule A[THEN conjunct2, THEN conjunct2, rule_format])
  show "\<And>x n loc r ty0 path ty. fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc
           \<Longrightarrow> loc_root fm loc = (r, ty0, path) \<Longrightarrow> type_at_path genv ty0 path = Some ty
           \<Longrightarrow> \<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty q"
    by (rule A[THEN conjunct1, rule_format])
  fix x rep a loc r ty0 path
  assume lk: "fmlookup (CG_Vars cg) x = Some rep" and ra: "rep_addr rep = Some a"
    and np: "\<And>n. rep \<noteq> VR_Ptr n" and vl: "var_loc st x = Some loc" and lr: "loc_root fm loc = (r, ty0, path)"
  have e: "\<exists>a. rep_addr rep = Some a" using ra by blast
  show "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty0 (region_ptr r)"
    by (rule A[THEN conjunct2, THEN conjunct1, rule_format, OF lk e np vl lr])
qed

lemma ptrs_relI:
  assumes "\<And>x n loc r ty0 path ty. fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc
           \<Longrightarrow> loc_root fm loc = (r, ty0, path) \<Longrightarrow> type_at_path genv ty0 path = Some ty
           \<Longrightarrow> \<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty q"
    and "\<And>x rep a loc r ty0 path. fmlookup (CG_Vars cg) x = Some rep \<Longrightarrow> rep_addr rep = Some a
           \<Longrightarrow> (\<And>n. rep \<noteq> VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc \<Longrightarrow> loc_root fm loc = (r, ty0, path)
           \<Longrightarrow> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty0 (region_ptr r)"
    and "\<And>x ll n. fmlookup (CG_Vars cg) x = Some (VR_Lazy ll) \<Longrightarrow> ll_base ll = VR_Ptr n
           \<Longrightarrow> \<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') (ity st (ll_base_ty ll)) q"
  shows "ptrs_rel cg fm st ms ms'"
  unfolding ptrs_rel_def
proof (intro conjI allI impI)
  fix x ll n
  assume "fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)" "ll_base ll = VR_Ptr n"
  then show "\<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') (ity st (ll_base_ty ll)) q"
    by (rule assms(3))
next
  fix x n loc r ty0 path ty
  assume "fmlookup (CG_Vars cg) x = Some (VR_Ptr n)" "var_loc st x = Some loc"
    "loc_root fm loc = (r, ty0, path)" "type_at_path genv ty0 path = Some ty"
  then show "\<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty q"
    by (rule assms(1))
next
  fix x rep loc r ty0 path
  assume lk: "fmlookup (CG_Vars cg) x = Some rep" and e: "\<exists>a. rep_addr rep = Some a"
    and n: "\<forall>n. rep \<noteq> VR_Ptr n" and vl: "var_loc st x = Some loc" and lr: "loc_root fm loc = (r, ty0, path)"
  from e obtain a where ra: "rep_addr rep = Some a" by blast
  show "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty0 (region_ptr r)"
    by (rule assms(2)[OF lk ra _ vl lr]) (rule n[rule_format])
qed

(* The variables that have an address in a state that keeps the
   footprint; and relative to another state that they are related to. *)
lemma ptrs_rel_keeps:
  assumes pr: "ptrs_rel cg fm st ms0 ms1" and k: "keeps (FM_Foot fm) ms1 ms2"
  shows "ptrs_rel cg fm st ms0 ms2"
proof (rule ptrs_relI)
  fix x n loc r ty0 path ty
  assume h: "fmlookup (CG_Vars cg) x = Some (VR_Ptr n)" "var_loc st x = Some loc"
    "loc_root fm loc = (r, ty0, path)" "type_at_path genv ty0 path = Some ty"
  from pr_ptr[OF pr h] obtain q where
    v0: "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)"
    and v1: "var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)"
    and an: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms1) ty q" by blast
  show "\<exists>q. var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot fm) ms2 n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms2) ty q"
    using v0 var_holds_keeps[OF v1 k] anchored_agree[OF an keeps_agree[OF k]] by blast
next
  fix x rep a loc r ty0 path
  assume h: "fmlookup (CG_Vars cg) x = Some rep" "rep_addr rep = Some a" "\<And>n. rep \<noteq> VR_Ptr n"
    "var_loc st x = Some loc" "loc_root fm loc = (r, ty0, path)"
  show "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms2) ty0 (region_ptr r)"
    by (rule anchored_agree[OF pr_buf[OF pr h] keeps_agree[OF k]])
next
  fix x ll n
  assume h: "fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)" "ll_base ll = VR_Ptr n"
  from pr_lazy[OF pr h] obtain q where
    v0: "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)"
    and v1: "var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)"
    and an: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms1) (ity st (ll_base_ty ll)) q" by blast
  show "\<exists>q. var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot fm) ms2 n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms2) (ity st (ll_base_ty ll)) q"
    using v0 var_holds_keeps[OF v1 k] anchored_agree[OF an keeps_agree[OF k]] by blast
qed

lemma ptrs_rel_rebase:
  assumes p1: "ptrs_rel cg fm st ms0 ms1" and p2: "ptrs_rel cg fm st ms0 ms2"
  shows "ptrs_rel cg fm st ms1 ms2"
proof (rule ptrs_relI)
  fix x n loc r ty0 path ty
  assume h: "fmlookup (CG_Vars cg) x = Some (VR_Ptr n)" "var_loc st x = Some loc"
    "loc_root fm loc = (r, ty0, path)" "type_at_path genv ty0 path = Some ty"
  from pr_ptr[OF p1 h] obtain q where
    v0: "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)"
    and v1: "var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)"
    and a1: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms1) ty q" by blast
  from pr_ptr[OF p2 h] obtain q' where
    v0': "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q')"
    and v2: "var_holds (FM_Foot fm) ms2 n CTy_CharPtr (MV_Ptr q')"
    and a2: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms2) ty q'" by blast
  have qq: "q' = q" using var_holds_fun[OF v0 v0'] by simp
  show "\<exists>q. var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot fm) ms2 n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot fm) (MS_Mem ms1) (MS_Mem ms2) ty q"
    using v1 v2 anchored_rebase[OF a1 a2[unfolded qq]] unfolding qq by blast
next
  fix x rep a loc r ty0 path
  assume h: "fmlookup (CG_Vars cg) x = Some rep" "rep_addr rep = Some a" "\<And>n. rep \<noteq> VR_Ptr n"
    "var_loc st x = Some loc" "loc_root fm loc = (r, ty0, path)"
  show "anchored (FM_Foot fm) (MS_Mem ms1) (MS_Mem ms2) ty0 (region_ptr r)"
    by (rule anchored_rebase[OF pr_buf[OF p1 h] pr_buf[OF p2 h]])
next
  fix x ll n
  assume h: "fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)" "ll_base ll = VR_Ptr n"
  let ?ty = "ity st (ll_base_ty ll)"
  from pr_lazy[OF p1 h] obtain q where
    v0: "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)"
    and v1: "var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)"
    and a1: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms1) ?ty q" by blast
  from pr_lazy[OF p2 h] obtain q' where
    v0': "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q')"
    and v2: "var_holds (FM_Foot fm) ms2 n CTy_CharPtr (MV_Ptr q')"
    and a2: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms2) ?ty q'" by blast
  have qq: "q' = q" using var_holds_fun[OF v0 v0'] by simp
  show "\<exists>q. var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot fm) ms2 n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot fm) (MS_Mem ms1) (MS_Mem ms2) ?ty q"
    using v1 v2 anchored_rebase[OF a1 a2[unfolded qq]] unfolding qq by blast
qed

(* The same for another environment, frame map and Core state: every
   variable of the new environment that has an address is one of the old,
   at the same location with the same root, and the footprint has not
   shrunk. *)
lemma ptrs_rel_transfer:
  assumes pr: "ptrs_rel cg fm st ms0 ms1" and F: "FM_Foot fm \<subseteq> FM_Foot fm'"
    and tr: "\<And>x rep a loc. fmlookup (CG_Vars cg') x = Some rep \<Longrightarrow> rep_addr rep = Some a
               \<Longrightarrow> var_loc st' x = Some loc \<Longrightarrow>
               fmlookup (CG_Vars cg) x = Some rep \<and> var_loc st x = Some loc
               \<and> loc_root fm loc = loc_root fm' loc"
    and trl: "\<And>x ll. fmlookup (CG_Vars cg') x = Some (VR_Lazy ll) \<Longrightarrow> fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)"
    and ta: "IS_TyArgs st' = IS_TyArgs st"
  shows "ptrs_rel cg' fm' st' ms0 ms1"
proof (rule ptrs_relI)
  fix x n loc r ty0 path ty
  assume lk: "fmlookup (CG_Vars cg') x = Some (VR_Ptr n)" and vl: "var_loc st' x = Some loc"
    and lr: "loc_root fm' loc = (r, ty0, path)" and tp: "type_at_path genv ty0 path = Some ty"
  have ra: "rep_addr (VR_Ptr n) = Some (ME_Var n)" by simp
  note T = tr[OF lk ra vl]
  from pr_ptr[OF pr T[THEN conjunct1] T[THEN conjunct2, THEN conjunct1]
              lr[folded T[THEN conjunct2, THEN conjunct2]] tp]
  obtain q where v0: "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)"
    and v1: "var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)"
    and an: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms1) ty q" by blast
  show "\<exists>q. var_holds (FM_Foot fm') ms0 n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot fm') ms1 n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot fm') (MS_Mem ms0) (MS_Mem ms1) ty q"
    using var_holds_mono[OF v0 F] var_holds_mono[OF v1 F] anchored_mono[OF an F] by blast
next
  fix x rep a loc r ty0 path
  assume lk: "fmlookup (CG_Vars cg') x = Some rep" and ra: "rep_addr rep = Some a"
    and np: "\<And>n. rep \<noteq> VR_Ptr n" and vl: "var_loc st' x = Some loc"
    and lr: "loc_root fm' loc = (r, ty0, path)"
  note T = tr[OF lk ra vl]
  show "anchored (FM_Foot fm') (MS_Mem ms0) (MS_Mem ms1) ty0 (region_ptr r)"
    by (rule anchored_mono[OF pr_buf[OF pr T[THEN conjunct1] ra np T[THEN conjunct2, THEN conjunct1]
                                        lr[folded T[THEN conjunct2, THEN conjunct2]]] F])
next
  fix x ll n
  assume lk: "fmlookup (CG_Vars cg') x = Some (VR_Lazy ll)" and b: "ll_base ll = VR_Ptr n"
  from pr_lazy[OF pr trl[OF lk] b] obtain q where
    v0: "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)"
    and v1: "var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)"
    and an: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms1) (ity st (ll_base_ty ll)) q" by blast
  show "\<exists>q. var_holds (FM_Foot fm') ms0 n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot fm') ms1 n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot fm') (MS_Mem ms0) (MS_Mem ms1) (ity st' (ll_base_ty ll)) q"
    unfolding ta using var_holds_mono[OF v0 F] var_holds_mono[OF v1 F] anchored_mono[OF an F] by blast
qed

(* The variables and the size parameters in a state that keeps the
   footprint. *)
lemma vars_rel_keeps:
  assumes vr: "vars_rel cg fm st ms" and k: "keeps (FM_Foot fm) ms ms'"
  shows "vars_rel cg fm st ms'"
  unfolding vars_rel_def
proof (intro allI impI)
  fix x rep assume lk: "fmlookup (CG_Vars cg) x = Some rep"
  from vr lk
  have A: "\<exists>loc. var_loc st x = Some loc \<and> rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)"
    and B: "\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep"
    unfolding vars_rel_def by blast+
  from A obtain loc where vl: "var_loc st x = Some loc"
    and ra: "rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)" by blast
  show "(\<exists>loc. var_loc st x = Some loc \<and> rep_at fm (IS_TyArgs st) ms' rep (loc_root fm loc))
        \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep)"
    using vl rep_at_keeps[OF ra k] B by blast
qed

lemma sizes_rel_keeps:
  assumes sr: "sizes_rel cg fm st ms" and k: "keeps (FM_Foot fm) ms ms'"
  shows "sizes_rel cg fm st ms'"
  unfolding sizes_rel_def
proof (intro allI impI)
  fix T assume T: "T |\<in>| TE_TypeVars (CG_TyEnv cg)"
  from sr T
  have h: "var_holds (FM_Foot fm) ms (size_param T) CTy_U64 (MV_U64 (int (asz st T)))"
    and b: "asz st T \<le> fun_bound P m (FM_Fun fm) T"
    unfolding sizes_rel_def by blast+
  show "var_holds (FM_Foot fm) ms' (size_param T) CTy_U64 (MV_U64 (int (asz st T)))
        \<and> asz st T \<le> fun_bound P m (FM_Fun fm) T"
    using var_holds_keeps[OF h k] b by blast
qed

(* aux_rel in a state that keeps the footprint and what is read at the
   pointers of the targets. *)
lemma aux_rel_keeps_read:
  assumes ar: "aux_rel cg fm st ms0 ms1" and k: "keeps (FM_Foot fm) ms1 ms2"
    and rd: "\<And>a p q n. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> mem_read (MS_Mem ms2) q n = mem_read (MS_Mem ms1) q n"
  shows "aux_rel cg fm st ms0 ms2"
proof (rule aux_relI)
  show "vars_rel cg fm st ms2" by (rule vars_rel_keeps[OF ar_vars[OF ar] k])
  show "sizes_rel cg fm st ms2" by (rule sizes_rel_keeps[OF ar_sizes[OF ar] k])
  show "ptrs_rel cg fm st ms0 ms2" by (rule ptrs_rel_keeps[OF ar_ptrs[OF ar] k])
  show "\<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms2 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    if "CG_Ret cg = RK_Buf"
    using ar_ret[OF ar that] var_holds_keeps[OF _ k] by blast
  show "place_of (FM_Foot fm) genv enc (MS_Mem ms2) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    if "(a, p, q) \<in> FM_Wr fm" for a p q
    by (rule place_of_agree[OF keeps_agree[OF k] ar_place[OF ar that]])
  show "mem_read (MS_Mem ms2) q (gsz genv enc ty) = mem_read (MS_Mem ms0) q (gsz genv enc ty)"
    if "(a, p, q) \<in> FM_Wr fm" and "type_at_path genv (FM_Typing fm ! a) p = Some ty" and "\<not> is_complete_type ty"
    for a p q ty
    using rd[OF that(1)] ar_read[OF ar that] by simp
qed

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
  by (rule aux_rel_keeps_read[OF assms(1,2)])
     (rule mem_read_agree_in[OF keeps_agree[OF assms(2)] assms(3)])

(* aux_rel does not read the stack list. *)
lemma aux_rel_stack [simp]:
  "aux_rel cg fm st (ms0 \<lparr> MS_Stack := stk \<rparr>) ms = aux_rel cg fm st ms0 ms"
  "aux_rel cg fm st ms0 (ms \<lparr> MS_Stack := stk \<rparr>) = aux_rel cg fm st ms0 ms"
proof -
  have vh: "var_holds F (ms0 \<lparr> MS_Stack := stk \<rparr>) n cty mv = var_holds F ms0 n cty mv" for F n cty mv
    by (simp add: var_holds_def)
  show "aux_rel cg fm st (ms0 \<lparr> MS_Stack := stk \<rparr>) ms = aux_rel cg fm st ms0 ms"
    by (simp add: aux_rel_def ptrs_rel_def vh)
  show "aux_rel cg fm st ms0 (ms \<lparr> MS_Stack := stk \<rparr>) = aux_rel cg fm st ms0 ms"
  proof
    assume ar: "aux_rel cg fm st ms0 (ms \<lparr> MS_Stack := stk \<rparr>)"
    show "aux_rel cg fm st ms0 ms" by (rule aux_rel_keeps_read[OF ar]) simp_all
  next
    assume ar: "aux_rel cg fm st ms0 ms"
    show "aux_rel cg fm st ms0 (ms \<lparr> MS_Stack := stk \<rparr>)" by (rule aux_rel_keeps_read[OF ar]) simp_all
  qed
qed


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

(* A kept path after one write of the frame: at a path that extends a
   target, or in a cell of the frame's own. *)
lemma keep_write:
  fixes st :: "'w InterpState"
  assumes ko: "keep_ok fm st" and k: "(a, p) \<in> FM_Keep fm"
    and wl: "FM_StoreBase fm \<le> adr \<or> (\<exists>p0 q0 rest. (adr, p0, q0) \<in> FM_Wr fm \<and> path = p0 @ rest)"
    and adr: "adr < length s"
    and upd: "update_value_at_path (s ! adr) path x = Inr w"
    and gv: "get_value_at_path (s ! a) p = Inr v"
  shows "\<exists>v'. get_value_at_path (s[adr := w] ! a) p = Inr v'"
proof (cases "a = adr")
  case False
  then show ?thesis using gv by simp
next
  case True
  note K = keep_okD[OF ko k]
  from wl K(1) True obtain p0 q0 rest where t: "(a, p0, q0) \<in> FM_Wr fm" and pa: "path = p0 @ rest" by auto
  have "\<exists>v'. get_value_at_path w p = Inr v'"
    using K(3)[OF t]
  proof
    assume "\<exists>r. p0 = p @ r"
    then obtain r where p0: "p0 = p @ r" ..
    have upd': "update_value_at_path (s ! adr) (p @ (r @ rest)) x = Inr w" using upd unfolding pa p0 by simp
    from update_get_prefix[OF upd'] show ?thesis by blast
  next
    assume "\<not> lvalues_alias (a, p) (a, p0)"
    then have na: "\<not> lvalues_alias (a, p0) (a, p)" using lvalues_alias_sym by blast
    note ext = lvalues_alias_extend[OF na, of rest]
    have "get_value_at_path w p = Inr v"
      by (rule update_get_other[OF upd ext(1)[folded pa] ext(2)[folded pa] gv[unfolded True]])
    then show ?thesis by blast
  qed
  then show ?thesis unfolding True using adr by simp
qed

(* aux_rel holds now. *)
lemma si_aux_now: "stmt_inv cg fm st ms \<Longrightarrow> aux_rel cg fm st ms ms"
  by (rule si_aux[unfolded aux_stable_def, rule_format, OF _ ext_frame_refl])

(* The clauses of targets_ok for one target. *)
lemma targets_okD:
  assumes "targets_ok fm st" and "(a, p, q) \<in> FM_Wr fm"
  shows "a < FM_StoreBase fm" and "a \<in> FM_Mut fm" and "ptr_in {..<FM_Base fm} q"
    and "\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
              \<and> (is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy))
              \<and> get_value_at_path (IS_Store st ! a) p = Inr v"
proof -
  note T = bspec[OF assms(1)[unfolded targets_ok_def, THEN conjunct1] assms(2), unfolded prod.case]
  show "a < FM_StoreBase fm" by (rule T[THEN conjunct1])
  show "a \<in> FM_Mut fm" by (rule T[THEN conjunct2, THEN conjunct1])
  show "ptr_in {..<FM_Base fm} q" by (rule T[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  show "\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
              \<and> (is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy))
              \<and> get_value_at_path (IS_Store st ! a) p = Inr v"
    by (rule T[THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

(* The block of the data pointer of a descriptor is reached. *)
lemma desc_ptr_reach:
  assumes "rep_val genv enc hmap mem (CoreTy_Array elemTy dims) v bs" and "\<not> dims_all_fixed dims"
    and "desc_ptr enc bs = Some (MP_Addr blk off)"
  shows "blk \<in> reach_blocks genv enc mem (CoreTy_Array elemTy dims) v bs"
proof (cases v)
  case (CV_Array al sizes elems)
  show ?thesis unfolding CV_Array using assms(2,3) by (simp add: desc_ptr_def)
qed (use assms(1) in simp_all)

lemma wr_reach_sub: "wr_reach mem ty v bs \<subseteq> reach_blocks genv enc mem ty v bs"
  unfolding wr_reach_def by auto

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
proof -
  note tk = targets_okD[OF si_targets[OF si] t]
  show a1: "a < FM_StoreBase fm" and amut: "a \<in> FM_Mut fm" and "ptr_in {..<FM_Base fm} q"
    by (rule tk(1), rule tk(2), rule tk(3))
  show alen: "a < length (IS_Store st)" by (rule mut_len[OF fr_owned[OF fr] amut])
  show al: "FM_Alias fm a = None" by (rule mut_plain[OF fr_owned[OF fr] amut])
  show pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    by (rule ar_place[OF si_aux_now[OF si] t])
  from tk(4) obtain ty v where ty: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
    and cmp: "is_complete_type ty
                \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr v"
    by (elim exE conjE)
  (* The cell, and the place of the path in it. *)
  from frame_rel_cell[OF fr alen al] obtain b off bs0 where rp: "region_ptr (FM_Regions fm ! a) = MP_Addr b off"
    and bF: "b \<in> FM_Foot fm"
    and rd0: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a)) (gsz genv enc (FM_Typing fm ! a)) = Some bs0"
    and rep0: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bs0"
    by (rule val_atE)
  have cr: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
            = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bs0"
    using rd0 by (simp add: cell_reach_def region_bytes_def)
  from place_of_sound[OF venc rep0 rd0 pl gv] obtain ty' bs where ty': "type_at_path genv (FM_Typing fm ! a) p = Some ty'"
    and rd: "mem_read (MS_Mem ms) q (gsz genv enc ty') = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ty' v bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) ty' v bs
                 \<subseteq> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bs0 \<union> FM_Foot fm"
    by (elim exE conjE)
  have tt: "ty' = ty" using ty ty' by simp
  show "ptr_in (FM_Foot fm) q"
  proof (cases "p = []")
    case True
    then have "q = region_ptr (FM_Regions fm ! a)" using pl by simp
    then show ?thesis unfolding rp using bF by simp
  next
    case False
    from place_of_ptr_in[OF pl False] show ?thesis by blast
  qed
  have pc: "piece fm st ms (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms) ty v bs)"
    using ty gv rd tt by (simp add: piece_def)
  show "\<exists>ty v bs. type_at_path genv (FM_Typing fm ! a) p = Some ty
            \<and> (is_complete_type ty
                \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy))
            \<and> get_value_at_path (IS_Store st ! a) p = Inr v
            \<and> mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs
            \<and> rep_val genv enc hmap (MS_Mem ms) ty v bs
            \<and> reach_blocks genv enc (MS_Mem ms) ty v bs
                \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<union> FM_Foot fm
            \<and> piece fm st ms (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms) ty v bs)"
    using ty cmp gv rd[unfolded tt] rep[unfolded tt] reach[unfolded tt, folded cr] pc
    by (intro exI conjI)
qed

(* Every piece is in the footprint: the block of its range, and what it
   reaches. What the pieces reach is heap blocks. *)
lemma piece_foot:
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and t: "t \<in> wr_tags fm st" and pc: "piece fm st ms t = Some (rg, X)"
  shows "X \<subseteq> FM_Foot fm" and "\<And>b off. fst rg = MP_Addr b off \<Longrightarrow> b \<in> FM_Foot fm"
proof -
  have both: "X \<subseteq> FM_Foot fm \<and> (\<forall>b off. fst rg = MP_Addr b off \<longrightarrow> b \<in> FM_Foot fm)"
  proof (cases t)
    case (WT_Cell a)
    from t WT_Cell have own: "a \<in> fm_own fm st" by simp
    note alen = fm_ownD(2)[OF own] and amut = fm_ownD(3)[OF own]
    note al = mut_plain[OF fr_owned[OF fr] amut]
    from pc WT_Cell have rg: "rg = cell_range fm a"
      and X: "X = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
      by simp_all
    have "X \<subseteq> FM_Foot fm" unfolding X by (rule foot_ok_cell_reach[OF fr_foot[OF fr] alen al])
    moreover have "fst (FM_Regions fm ! a) \<in> FM_Foot fm" by (rule foot_ok_cell[OF fr_foot[OF fr] alen al])
    ultimately show ?thesis unfolding rg cell_range_def region_ptr_def by simp
  next
    case (WT_Target a p q)
    from t WT_Target have tg: "(a, p, q) \<in> FM_Wr fm" by simp
    note tf = target_facts[OF fr si tg]
    from tf(8) obtain ty v bs where ty: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
      and cmp: "is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
      and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs"
      and reach: "reach_blocks genv enc (MS_Mem ms) ty v bs
                  \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<union> FM_Foot fm"
      and pc': "piece fm st ms (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms) ty v bs)"
      by (elim exE conjE)
    from pc pc' WT_Target have rg: "rg = wr_range ty q bs" and X: "X = wr_reach (MS_Mem ms) ty v bs" by simp_all
    have rF: "reach_blocks genv enc (MS_Mem ms) ty v bs \<subseteq> FM_Foot fm"
      using reach foot_ok_cell_reach[OF fr_foot[OF fr] tf(2) tf(4)] by blast
    have XF: "X \<subseteq> FM_Foot fm" unfolding X using wr_reach_sub rF by blast
    have "b \<in> FM_Foot fm" if b: "fst rg = MP_Addr b off" for b off
    proof (cases "is_complete_type ty")
      case True
      then have "fst rg = q" using b unfolding rg wr_range_def by (simp split: if_splits)
      with b tf(6) show ?thesis by simp
    next
      case False
      with cmp obtain elemTy dims where ta: "ty = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims"
        by blast
      (* The range is at the data pointer of the descriptor, whose block is
         reached. *)
      from b False have "desc_ptr enc bs = Some (MP_Addr b off)"
        unfolding rg wr_range_def ta by (auto split: option.splits)
      from desc_ptr_reach[OF rep[unfolded ta] nf this] rF show ?thesis unfolding ta by blast
    qed
    with XF show ?thesis by blast
  qed
  show "X \<subseteq> FM_Foot fm" using both by blast
  show "\<And>b off. fst rg = MP_Addr b off \<Longrightarrow> b \<in> FM_Foot fm" using both by blast
qed

lemma frame_X_heap: "stmt_inv cg fm st ms \<Longrightarrow> frame_X fm st ms \<subseteq> FM_Heap fm"
proof
  fix b assume si: "stmt_inv cg fm st ms" and bin: "b \<in> frame_X fm st ms"
  from bin obtain t rg X where t: "t \<in> wr_tags fm st" and pc: "piece fm st ms t = Some (rg, X)" and bX: "b \<in> X"
    by (rule frame_X_E)
  from si_pieces[OF si, unfolded pieces_ok_def, THEN conjunct1, rule_format, OF t pc] bX
  show "b \<in> FM_Heap fm" by blast
qed

lemma frame_X_foot:
  "frame_rel cg fm st ms \<Longrightarrow> stmt_inv cg fm st ms \<Longrightarrow> frame_X fm st ms \<subseteq> FM_Foot fm"
proof
  fix b assume fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and bin: "b \<in> frame_X fm st ms"
  from bin obtain t rg X where t: "t \<in> wr_tags fm st" and pc: "piece fm st ms t = Some (rg, X)" and bX: "b \<in> X"
    by (rule frame_X_E)
  from piece_foot(1)[OF fr si t pc] bX show "b \<in> FM_Foot fm" by blast
qed

lemma frame_R_foot:
  assumes "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "(MP_Addr b off, n) \<in> frame_R fm st ms"
  shows "b \<in> FM_Foot fm"
proof -
  from assms(3) obtain t X where t: "t \<in> wr_tags fm st" and pc: "piece fm st ms t = Some ((MP_Addr b off, n), X)"
    by (rule frame_R_E)
  show ?thesis by (rule piece_foot(2)[OF assms(1,2) t pc]) simp
qed

(* No block of the stack list is in the write set. *)
lemma stack_not_frame_X:
  "stmt_inv cg fm st ms \<Longrightarrow> \<forall>b \<in> set (MS_Stack ms). b \<notin> frame_X fm st ms"
  using si_stack[of cg fm st ms] frame_X_heap[of cg fm st ms] by blast


section \<open>The invariant in a later state\<close>

lemma mem_agree_blocks: "mem_agree S mem mem' \<Longrightarrow> blocks_agree mem mem' S"
  unfolding mem_agree_def blocks_agree_def .

(* A memory that agrees on the footprint has the same pieces, hence the same
   write set. *)
lemma piece_agree:
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and ag: "mem_agree (FM_Foot fm) (MS_Mem ms) (MS_Mem ms')" and t: "t \<in> wr_tags fm st"
  shows "piece fm st ms' t = piece fm st ms t"
proof (cases t)
  case (WT_Cell a)
  from t WT_Cell have own: "a \<in> fm_own fm st" by simp
  note alen = fm_ownD(2)[OF own] and amut = fm_ownD(3)[OF own]
  note al = mut_plain[OF fr_owned[OF fr] amut]
  have "cell_reach genv enc (MS_Mem ms') (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
        = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
    by (rule cell_reach_frame[OF ag foot_ok_cell[OF fr_foot[OF fr] alen al]
          foot_ok_cell_reach[OF fr_foot[OF fr] alen al]])
  then show ?thesis unfolding WT_Cell by simp
next
  case (WT_Target a p q)
  from t WT_Target have tg: "(a, p, q) \<in> FM_Wr fm" by simp
  note tf = target_facts[OF fr si tg]
  from tf(8) obtain ty v bs where ty: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr v"
    and rd: "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) ty v bs
                \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<union> FM_Foot fm"
    and pc: "piece fm st ms (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms) ty v bs)"
    by (elim exE conjE)
  have rd': "mem_read (MS_Mem ms') q (gsz genv enc ty) = Some bs"
    using mem_read_agree_in[OF ag tf(6)] rd by simp
  have rF: "reach_blocks genv enc (MS_Mem ms) ty v bs \<subseteq> FM_Foot fm"
    using reach foot_ok_cell_reach[OF fr_foot[OF fr] tf(2) tf(4)] by blast
  have rb: "reach_blocks genv enc (MS_Mem ms') ty v bs = reach_blocks genv enc (MS_Mem ms) ty v bs"
    by (rule reach_blocks_agree[OF blocks_agree_subset[OF mem_agree_blocks[OF ag] rF]])
  have wr: "wr_reach (MS_Mem ms') ty v bs = wr_reach (MS_Mem ms) ty v bs"
    unfolding wr_reach_def rb ..
  have "piece fm st ms' (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms') ty v bs)"
    using ty gv rd' by (simp add: piece_def)
  then show ?thesis unfolding WT_Target pc wr .
qed

lemma frame_wr_agree:
  assumes "frame_rel cg fm st ms" and "stmt_inv cg fm st ms"
    and "mem_agree (FM_Foot fm) (MS_Mem ms) (MS_Mem ms')"
  shows "frame_R fm st ms' = frame_R fm st ms" and "frame_X fm st ms' = frame_X fm st ms"
  unfolding frame_R_def frame_X_def by (simp_all add: piece_agree[OF assms])

(* The statements of a term keep the footprint. *)
lemma mext_agree_foot:
  assumes "frame_rel cg fm st ms" and "mext ms ms'"
  shows "mem_agree (FM_Foot fm) (MS_Mem ms) (MS_Mem ms')"
  by (rule keeps_agree[OF mextw_keeps[OF assms(2) fr_foot_below[OF assms(1)]]])

(* The statements of a term leave the pieces, hence the write set, as they
   were. *)
lemma piece_mext:
  assumes "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "mext ms ms'" and "t \<in> wr_tags fm st"
  shows "piece fm st ms' t = piece fm st ms t"
  by (rule piece_agree[OF assms(1,2) mext_agree_foot[OF assms(1,3)] assms(4)])

lemma frame_wr_mext:
  assumes "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "mext ms ms'"
  shows "frame_R fm st ms' = frame_R fm st ms" and "frame_X fm st ms' = frame_X fm st ms"
  by (rule frame_wr_agree(1)[OF assms(1,2) mext_agree_foot[OF assms(1,3)]],
      rule frame_wr_agree(2)[OF assms(1,2) mext_agree_foot[OF assms(1,3)]])

(* The byte ranges that the representation of a cell reads, in a memory
   that agrees on the cell's block and on what the cell reaches. *)
lemma cell_ranges_frame:
  assumes ag: "mem_agree F mem mem'" and r: "fst r \<in> F" and reach: "cell_reach genv enc mem ty v r \<subseteq> F"
    and cr: "cell_rep genv enc hmap mem ty v r"
  shows "cell_ranges mem' ty v r = cell_ranges mem ty v r"
proof -
  from cr obtain bs where rd: "mem_read mem (region_ptr r) (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem ty v bs" by (rule cell_rep_bytes)
  have rd': "mem_read mem' (region_ptr r) (gsz genv enc ty) = Some bs"
    using mem_read_agree[OF ag r] rd by (simp add: region_ptr_def)
  have rb: "reach_blocks genv enc mem ty v bs \<subseteq> F" using reach rd by (simp add: cell_reach_def region_bytes_def)
  have "ranges_agree mem mem' (reach_ranges genv enc mem ty v bs)"
  proof (rule blocks_agree_ranges[OF mem_agree_blocks[OF ag]])
    fix p n b off assume "(p, n) \<in> reach_ranges genv enc mem ty v bs" and "p = MP_Addr b off"
    then have "b \<in> reach_blocks genv enc mem ty v bs" unfolding reach_ranges_blocks by blast
    with rb show "b \<in> F" by blast
  qed
  from rep_val_ranges_frame(2)[OF venc rep this] show ?thesis
    using rd rd' by (simp add: cell_ranges_def region_bytes_def)
qed

(* A protected cell is as protected in a memory that agrees on it, when the
   write set is the same. *)
lemma prot_ok_agree:
  assumes R: "frame_R fm st ms' = frame_R fm st ms" and X: "frame_X fm st ms' = frame_X fm st ms"
    and ag: "mem_agree F (MS_Mem ms) (MS_Mem ms')" and r: "fst r \<in> F"
    and reach: "cell_reach genv enc (MS_Mem ms) ty v r \<subseteq> F"
    and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
  shows "prot_ok fm st ms' ty v r = prot_ok fm st ms ty v r"
  unfolding prot_ok_def R X cell_ranges_frame[OF ag r reach cr] cell_reach_frame[OF ag r reach] ..

(* aux_rel relative to another state that it holds in. *)
lemma aux_rel_rebase:
  assumes a1: "aux_rel cg fm st ms0 ms1" and a2: "aux_rel cg fm st ms0 ms2"
  shows "aux_rel cg fm st ms1 ms2"
proof (rule aux_relI)
  show "vars_rel cg fm st ms2" by (rule ar_vars[OF a2])
  show "sizes_rel cg fm st ms2" by (rule ar_sizes[OF a2])
  show "ptrs_rel cg fm st ms1 ms2" by (rule ptrs_rel_rebase[OF ar_ptrs[OF a1] ar_ptrs[OF a2]])
  show "\<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms2 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    if "CG_Ret cg = RK_Buf" by (rule ar_ret[OF a2 that])
  show "place_of (FM_Foot fm) genv enc (MS_Mem ms2) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    if "(a, p, q) \<in> FM_Wr fm" for a p q by (rule ar_place[OF a2 that])
  show "mem_read (MS_Mem ms2) q (gsz genv enc ty) = mem_read (MS_Mem ms1) q (gsz genv enc ty)"
    if "(a, p, q) \<in> FM_Wr fm" and "type_at_path genv (FM_Typing fm ! a) p = Some ty" and "\<not> is_complete_type ty"
    for a p q ty
    using ar_read[OF a1 that] ar_read[OF a2 that] by simp
qed

section \<open>A protected cell is frozen\<close>

(* A const cell that has bytes of its own, and a global, are apart from the
   write set (prot_ok, the sharing clause): the bytes of the cell and the
   byte ranges that its representation reads are disjoint from the ranges of
   the write set and in none of its blocks. So in every state that the frame
   clause allows, they are what they were: the region of the cell is frozen
   at the cell's type, whatever the type, and so it is anchored. This is
   how ptrs_rel is established for a by-value aggregate parameter, whose
   pointer variable holds the region of its const cell.

   RR stands for the range of the return buffer (ret_range), which is in no
   block of the footprint. *)
lemma prot_in_frozen:
  fixes ms :: "'w MState"
  assumes po: "prot_in R X (MS_Mem ms) ty v r"
    and va: "val_at F ms (region_ptr r) ty v"
    and ef: "ext_frame (R \<union> RR) X ms ms'"
    and rr: "\<And>p n b off. (p, n) \<in> RR \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> F"
  shows "frozen F (MS_Mem ms) (MS_Mem ms') ty v (region_ptr r)"
proof -
  from va obtain bs where pin: "ptr_in F (region_ptr r)"
    and rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs"
    and rb: "reach_blocks genv enc (MS_Mem ms) ty v bs \<subseteq> F"
    unfolding val_at_def by blast
  let ?Rs = "insert (region_ptr r, gsz genv enc ty) (reach_ranges genv enc (MS_Mem ms) ty v bs)"
  have rbytes: "region_bytes genv enc (MS_Mem ms) ty r = Some bs" unfolding region_bytes_def by (rule rd)
  have cr: "cell_ranges (MS_Mem ms) ty v r = reach_ranges genv enc (MS_Mem ms) ty v bs"
    unfolding cell_ranges_def rbytes by simp
  have crb: "cell_reach genv enc (MS_Mem ms) ty v r = reach_blocks genv enc (MS_Mem ms) ty v bs"
    unfolding cell_reach_def rbytes by simp
  note P = po[unfolded prot_in_def cr crb]
  note P1 = P[THEN conjunct1, rule_format] and P2 = P[THEN conjunct2, THEN conjunct1]
    and P3 = P[THEN conjunct2, THEN conjunct2]
  have inF: "b \<in> F" if "(MP_Addr b off, n) \<in> ?Rs" for b off n by (rule frozen_blocks[OF rb pin that])
  have ag: "ranges_agree (MS_Mem ms) (MS_Mem ms') ?Rs"
  proof (rule ext_frame_ranges_agree0[OF ef])
    fix p n b off assume rin: "(p, n) \<in> ?Rs" and p: "p = MP_Addr b off"
    from rin have "p = region_ptr r \<or> (p, n) \<in> reach_ranges genv enc (MS_Mem ms) ty v bs" by auto
    then show "b \<notin> X"
    proof
      assume "p = region_ptr r"
      then have "b = fst r" using p by (simp add: region_ptr_def)
      with P2 show ?thesis by simp
    next
      assume "(p, n) \<in> reach_ranges genv enc (MS_Mem ms) ty v bs"
      then have "b \<in> reach_blocks genv enc (MS_Mem ms) ty v bs" unfolding reach_ranges_blocks p by blast
      with P3 show ?thesis by blast
    qed
  next
    fix rg rg' assume rin: "rg \<in> ?Rs" and r': "rg' \<in> R \<union> RR"
    from r' show "snd rg = 0 \<or> ptr_regions_disjoint rg rg'"
    proof
      assume fR: "rg' \<in> R"
      from P1[OF fR] rin placeless_gsz[of ty genv enc] show ?thesis by auto
    next
      assume rR: "rg' \<in> RR"
      obtain p n where rg: "rg = (p, n)" by (cases rg)
      obtain p' n' where rg': "rg' = (p', n')" by (cases rg')
      have "ptr_regions_disjoint rg rg'"
      proof (cases p)
        case MP_Null
        then show ?thesis unfolding rg rg' ptr_regions_disjoint_def by simp
      next
        case A: (MP_Addr b off)
        show ?thesis
        proof (cases p')
          case MP_Null
          then show ?thesis unfolding rg rg' ptr_regions_disjoint_def A by simp
        next
          case A': (MP_Addr b' off')
          have "b \<in> F" by (rule inF[OF rin[unfolded rg A]])
          moreover have "b' \<notin> F" by (rule rr[OF rR[unfolded rg'] A'])
          ultimately show ?thesis unfolding rg rg' ptr_regions_disjoint_def A A' by auto
        qed
      qed
      then show ?thesis ..
    qed
  qed
  show ?thesis by (rule frozenI[OF pin rd rep rb ag])
qed

lemma prot_frozen:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes po: "prot_ok fm st ms ty v r"
    and va: "val_at F ms (region_ptr r) ty v"
    and ef: "ext_frame (frame_R fm st ms \<union> RR) (frame_X fm st ms) ms ms'"
    and rr: "\<And>p n b off. (p, n) \<in> RR \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> F"
  shows "frozen F (MS_Mem ms) (MS_Mem ms') ty v (region_ptr r)"
  by (rule prot_in_frozen[OF po[unfolded prot_ok_in] va ef]) (rule rr; assumption)

lemma prot_anchored:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes po: "prot_ok fm st ms ty v r"
    and va: "val_at F ms (region_ptr r) ty v"
    and ef: "ext_frame (frame_R fm st ms \<union> RR) (frame_X fm st ms) ms ms'"
    and rr: "\<And>p n b off. (p, n) \<in> RR \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> F"
  shows "anchored F (MS_Mem ms) (MS_Mem ms') ty (region_ptr r)"
  by (rule frozen_anchored, rule prot_frozen[OF po va ef]) (rule rr; assumption)


section \<open>The pointers of the variables are apart from the write set\<close>

lemma prot_in_mono:
  "prot_in R X mem ty v r \<Longrightarrow> R' \<subseteq> R \<Longrightarrow> X' \<subseteq> X \<Longrightarrow> prot_in R' X' mem ty v r"
  unfolding prot_in_def by blast

lemma ptr_apart_mono:
  fixes ms :: "'w MState"
  assumes "ptr_apart F R X ms ro ty q" and "F \<subseteq> F'" and "R' \<subseteq> R" and "X' \<subseteq> X"
  shows "ptr_apart F' R' X' ms ro ty q"
proof -
  note A = assms(1)[unfolded ptr_apart_def]
  show ?thesis
    unfolding ptr_apart_def
  proof (intro conjI impI)
    assume ro
    with A obtain b off v where q: "q = MP_Addr b off" and va: "val_at F ms q ty v"
      and pi: "prot_in R X (MS_Mem ms) ty v (b, off)" by blast
    show "\<exists>b off v. q = MP_Addr b off \<and> val_at F' ms q ty v \<and> prot_in R' X' (MS_Mem ms) ty v (b, off)"
      using q val_at_mono[OF va assms(2)] prot_in_mono[OF pi assms(3,4)] by blast
  next
    assume nc: "\<not> is_complete_type ty"
    with A have d: "\<forall>rg \<in> R. ptr_regions_disjoint (q, gsz genv enc ty) rg" and nx: "\<not> ptr_in X q" by blast+
    show "\<forall>rg \<in> R'. ptr_regions_disjoint (q, gsz genv enc ty) rg" using d assms(3) by blast
    show "\<not> ptr_in X' q" using nx ptr_in_mono[OF _ assms(4)] by blast
  qed
qed

(* A range in a block below MM_Next is disjoint from a range in a block at
   or above it. *)
lemma old_new_disjoint:
  assumes "\<And>b off. fst rg = MP_Addr b off \<Longrightarrow> b < N" and "ptr_in {N..} (fst rg')"
  shows "ptr_regions_disjoint rg rg'"
proof (cases "fst rg")
  case MP_Null
  then show ?thesis unfolding ptr_regions_disjoint_def by simp
next
  case (MP_Addr b off)
  from assms(2) obtain b' off' where r': "fst rg' = MP_Addr b' off'" and b': "N \<le> b'"
    by (cases "fst rg'") auto
  from assms(1)[OF MP_Addr] b' show ?thesis unfolding ptr_regions_disjoint_def MP_Addr r' by simp
qed

(* The pointer is as apart after a step of the frame: a state that the
   frame clause allows, and a write set that has grown by new blocks only.
   A protected place is frozen (prot_in_frozen), so it holds the same value
   with the same ranges. *)
lemma ptr_apart_later:
  fixes ms ms' :: "'w MState"
  assumes pa: "ptr_apart F R X ms ro ty q" and pin: "ptr_in F q"
    and ef: "ext_frame (R \<union> RR) X ms ms'"
    and rr: "\<And>p n b off. (p, n) \<in> RR \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> F"
    and Fb: "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and le: "wr_le ms R' X' R X"
    and F': "F \<subseteq> F'"
  shows "ptr_apart F' R' X' ms' ro ty q"
proof -
  let ?N = "MM_Next (MS_Mem ms)"
  note A = pa[unfolded ptr_apart_def]
  have X': "X' \<subseteq> X \<union> {?N..}" and R': "\<And>rg. rg \<in> R' \<Longrightarrow> rg \<in> R \<or> ptr_in {?N..} (fst rg)"
    using le unfolding wr_le_def by blast+
  from pin obtain b off where q: "q = MP_Addr b off" and bF: "b \<in> F" by (rule ptr_in_AddrE)
  have bN: "b < ?N" using bF Fb by blast
  show ?thesis
    unfolding ptr_apart_def
  proof (intro conjI impI)
    assume ro
    with A obtain b1 off1 v where q1: "q = MP_Addr b1 off1" and va: "val_at F ms q ty v"
      and pi: "prot_in R X (MS_Mem ms) ty v (b1, off1)" by blast
    from q q1 have bb: "b1 = b" "off1 = off" by simp_all
    have rp: "region_ptr (b, off) = q" unfolding region_ptr_def q by simp
    have fz: "frozen F (MS_Mem ms) (MS_Mem ms') ty v q"
      by (rule prot_in_frozen[OF pi[unfolded bb] va[folded rp] ef, unfolded rp]) (rule rr; assumption)
    from fz obtain bs where rd0: "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs"
      and rd1: "mem_read (MS_Mem ms') q (gsz genv enc ty) = Some bs"
      and rep0: "rep_val genv enc hmap (MS_Mem ms) ty v bs" and rep1: "rep_val genv enc hmap (MS_Mem ms') ty v bs"
      and rb: "reach_blocks genv enc (MS_Mem ms) ty v bs \<subseteq> F"
      and ag: "ranges_agree (MS_Mem ms) (MS_Mem ms')
                 (insert (q, gsz genv enc ty) (reach_ranges genv enc (MS_Mem ms) ty v bs))"
      and rre: "reach_ranges genv enc (MS_Mem ms') ty v bs = reach_ranges genv enc (MS_Mem ms) ty v bs"
      and rbe: "reach_blocks genv enc (MS_Mem ms') ty v bs = reach_blocks genv enc (MS_Mem ms) ty v bs"
      by (rule frozenE)
    have va': "val_at F' ms' q ty v"
      by (rule val_atI[OF ptr_in_mono[OF pin F'] rd1 rep1]) (use rb F' rbe in blast)
    have cr0: "cell_ranges (MS_Mem ms) ty v (b, off) = reach_ranges genv enc (MS_Mem ms) ty v bs"
      unfolding cell_ranges_def region_bytes_def rp rd0 by simp
    have cr1: "cell_ranges (MS_Mem ms') ty v (b, off) = reach_ranges genv enc (MS_Mem ms) ty v bs"
      unfolding cell_ranges_def region_bytes_def rp rd1 using rre by simp
    have cb0: "cell_reach genv enc (MS_Mem ms) ty v (b, off) = reach_blocks genv enc (MS_Mem ms) ty v bs"
      unfolding cell_reach_def region_bytes_def rp rd0 by simp
    have cb1: "cell_reach genv enc (MS_Mem ms') ty v (b, off) = reach_blocks genv enc (MS_Mem ms) ty v bs"
      unfolding cell_reach_def region_bytes_def rp rd1 using rbe by simp
    note P = pi[unfolded bb prot_in_def cr0 cb0 rp]
    have old: "b0 < ?N" if "(MP_Addr b0 off0, n0) \<in> reach_ranges genv enc (MS_Mem ms) ty v bs" for b0 off0 n0
    proof -
      from that have "b0 \<in> reach_blocks genv enc (MS_Mem ms) ty v bs" unfolding reach_ranges_blocks by blast
      with rb Fb show ?thesis by blast
    qed
    have pi': "prot_in R' X' (MS_Mem ms') ty v (b, off)"
      unfolding prot_in_def cr1 cb1 rp
    proof (intro conjI ballI)
      fix rg assume rg: "rg \<in> R'"
      show "placeless ty \<or> ptr_regions_disjoint (q, gsz genv enc ty) rg"
        using R'[OF rg]
      proof
        assume "rg \<in> R" then show ?thesis using P by blast
      next
        assume "ptr_in {?N..} (fst rg)"
        then have "ptr_regions_disjoint (q, gsz genv enc ty) rg"
          by (rule old_new_disjoint[rotated]) (use bN q in simp)
        then show ?thesis ..
      qed
    next
      fix rg rg' assume rg: "rg \<in> R'" and rg': "rg' \<in> reach_ranges genv enc (MS_Mem ms) ty v bs"
      show "ptr_regions_disjoint rg' rg"
        using R'[OF rg]
      proof
        assume "rg \<in> R" then show ?thesis using P rg' by blast
      next
        assume n: "ptr_in {?N..} (fst rg)"
        show ?thesis
        proof (rule old_new_disjoint[OF _ n])
          fix b0 off0 assume "fst rg' = MP_Addr b0 off0"
          then have "(MP_Addr b0 off0, snd rg') \<in> reach_ranges genv enc (MS_Mem ms) ty v bs"
            using rg' by (metis prod.collapse)
          then show "b0 < ?N" by (rule old)
        qed
      qed
    next
      show "fst (b, off) \<notin> X'" using P X' bN by auto
      show "reach_blocks genv enc (MS_Mem ms) ty v bs \<inter> X' = {}" using P X' rb Fb by fastforce
    qed
    show "\<exists>b off v. q = MP_Addr b off \<and> val_at F' ms' q ty v \<and> prot_in R' X' (MS_Mem ms') ty v (b, off)"
      using q va' pi' by blast
  next
    assume nc: "\<not> is_complete_type ty"
    with A have d: "\<forall>rg \<in> R. ptr_regions_disjoint (q, gsz genv enc ty) rg" and nx: "\<not> ptr_in X q" by blast+
    show "\<forall>rg \<in> R'. ptr_regions_disjoint (q, gsz genv enc ty) rg"
    proof
      fix rg assume rg: "rg \<in> R'"
      show "ptr_regions_disjoint (q, gsz genv enc ty) rg"
        using R'[OF rg]
      proof
        assume "rg \<in> R" then show ?thesis using d by blast
      next
        assume "ptr_in {?N..} (fst rg)"
        then show ?thesis by (rule old_new_disjoint[rotated]) (use bN q in simp)
      qed
    qed
    show "\<not> ptr_in X' q" using nx X' bN unfolding q by auto
  qed
qed

(* The clauses of ptrs_apart. *)
lemma ptrs_apartD:
  assumes "ptrs_apart cg fm st ms"
  shows pa_ptr: "\<And>x n loc r ty0 path ty q. fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc
           \<Longrightarrow> loc_root fm loc = (r, ty0, path) \<Longrightarrow> type_at_path genv ty0 path = Some ty
           \<Longrightarrow> var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
           \<Longrightarrow> ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc) ty q"
    and pa_lazy: "\<And>x ll n loc q. fmlookup (CG_Vars cg) x = Some (VR_Lazy ll) \<Longrightarrow> ll_base ll = VR_Ptr n
           \<Longrightarrow> var_loc st x = Some loc \<Longrightarrow> var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
           \<Longrightarrow> ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc)
                         (ity st (ll_base_ty ll)) q"
proof -
  note A = assms[unfolded ptrs_apart_def]
  show "\<And>x n loc r ty0 path ty q. fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc
           \<Longrightarrow> loc_root fm loc = (r, ty0, path) \<Longrightarrow> type_at_path genv ty0 path = Some ty
           \<Longrightarrow> var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
           \<Longrightarrow> ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc) ty q"
    by (rule A[THEN conjunct1, rule_format])
  show "\<And>x ll n loc q. fmlookup (CG_Vars cg) x = Some (VR_Lazy ll) \<Longrightarrow> ll_base ll = VR_Ptr n
           \<Longrightarrow> var_loc st x = Some loc \<Longrightarrow> var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
           \<Longrightarrow> ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc)
                         (ity st (ll_base_ty ll)) q"
    by (rule A[THEN conjunct2, rule_format])
qed

lemma ptrs_apartI:
  assumes "\<And>x n loc r ty0 path ty q. fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<Longrightarrow> var_loc st x = Some loc
           \<Longrightarrow> loc_root fm loc = (r, ty0, path) \<Longrightarrow> type_at_path genv ty0 path = Some ty
           \<Longrightarrow> var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
           \<Longrightarrow> ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc) ty q"
    and "\<And>x ll n loc q. fmlookup (CG_Vars cg) x = Some (VR_Lazy ll) \<Longrightarrow> ll_base ll = VR_Ptr n
           \<Longrightarrow> var_loc st x = Some loc \<Longrightarrow> var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
           \<Longrightarrow> ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc)
                         (ity st (ll_base_ty ll)) q"
  shows "ptrs_apart cg fm st ms"
  unfolding ptrs_apart_def
proof (intro conjI allI impI)
  fix x n loc r ty0 path ty q
  assume "fmlookup (CG_Vars cg) x = Some (VR_Ptr n)" "var_loc st x = Some loc"
    "loc_root fm loc = (r, ty0, path)" "type_at_path genv ty0 path = Some ty"
    "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)"
  then show "ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc) ty q"
    by (rule assms(1))
next
  fix x ll n loc q
  assume "fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)" "ll_base ll = VR_Ptr n" "var_loc st x = Some loc"
    "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)"
  then show "ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc)
               (ity st (ll_base_ty ll)) q"
    by (rule assms(2))
qed

(* The clause after a step of the frame, for another environment, frame map
   and Core state. A pointer variable outside the set N is one of the old
   environment, at the same location with the same root; it holds the
   pointer it held (ptrs_rel), which is as apart as it was (ptr_apart_later).
   The variables of N (the ones that the step declared) are the caller's. *)
lemma ptrs_apart_step:
  fixes st st' :: "'w InterpState" and ms ms' :: "'w MState"
  assumes pa: "ptrs_apart cg fm st ms" and pr: "ptrs_rel cg fm st ms ms'"
    and ef: "ext_frame (frame_R fm st ms \<union> RR) (frame_X fm st ms) ms ms'"
    and rr: "\<And>p n b off. (p, n) \<in> RR \<Longrightarrow> p = MP_Addr b off \<Longrightarrow> b \<notin> FM_Foot fm"
    and Fb: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and le: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and F': "FM_Foot fm \<subseteq> FM_Foot fm'"
    and ta: "IS_TyArgs st' = IS_TyArgs st"
    and tr: "\<And>x rep loc. x \<notin> N \<Longrightarrow> fmlookup (CG_Vars cg') x = Some rep \<Longrightarrow> var_loc st' x = Some loc \<Longrightarrow>
               fmlookup (CG_Vars cg) x = Some rep \<and> var_loc st x = Some loc
               \<and> loc_root fm loc = loc_root fm' loc \<and> ro_loc fm loc = ro_loc fm' loc"
    and newp: "\<And>x n loc r ty0 path ty q. x \<in> N \<Longrightarrow> fmlookup (CG_Vars cg') x = Some (VR_Ptr n)
               \<Longrightarrow> var_loc st' x = Some loc \<Longrightarrow> loc_root fm' loc = (r, ty0, path)
               \<Longrightarrow> type_at_path genv ty0 path = Some ty
               \<Longrightarrow> var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
               \<Longrightarrow> ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' loc) ty q"
    and newl: "\<And>x ll n loc q. x \<in> N \<Longrightarrow> fmlookup (CG_Vars cg') x = Some (VR_Lazy ll) \<Longrightarrow> ll_base ll = VR_Ptr n
               \<Longrightarrow> var_loc st' x = Some loc \<Longrightarrow> var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
               \<Longrightarrow> ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' loc)
                             (ity st' (ll_base_ty ll)) q"
  shows "ptrs_apart cg' fm' st' ms'"
proof (rule ptrs_apartI)
  fix x n loc r ty0 path ty q
  assume lk: "fmlookup (CG_Vars cg') x = Some (VR_Ptr n)" and vl: "var_loc st' x = Some loc"
    and lr: "loc_root fm' loc = (r, ty0, path)" and tp: "type_at_path genv ty0 path = Some ty"
    and vh: "var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)"
  show "ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' loc) ty q"
  proof (cases "x \<in> N")
    case True
    show ?thesis by (rule newp[OF True lk vl lr tp vh])
  next
    case False
    note T = tr[OF False lk vl]
    note lk0 = T[THEN conjunct1] and vl0 = T[THEN conjunct2, THEN conjunct1]
      and lr0 = lr[folded T[THEN conjunct2, THEN conjunct2, THEN conjunct1]]
      and ro0 = T[THEN conjunct2, THEN conjunct2, THEN conjunct2]
    from pr_ptr[OF pr lk0 vl0 lr0 tp] obtain q0 where
      v0: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q0)"
      and v1: "var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q0)"
      and an: "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty q0" by blast
    from var_holds_fun[OF v1 vh] have qq: "q = q0" by simp
    note old = pa_ptr[OF pa lk0 vl0 lr0 tp v0]
    show ?thesis
      unfolding qq ro0[symmetric]
      by (rule ptr_apart_later[OF old anchored_ptr_in[OF an] ef _ Fb le F']) (rule rr; assumption)
  qed
next
  fix x ll n loc q
  assume lk: "fmlookup (CG_Vars cg') x = Some (VR_Lazy ll)" and b: "ll_base ll = VR_Ptr n"
    and vl: "var_loc st' x = Some loc"
    and vh: "var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)"
  show "ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' loc)
          (ity st' (ll_base_ty ll)) q"
  proof (cases "x \<in> N")
    case True
    show ?thesis by (rule newl[OF True lk b vl vh])
  next
    case False
    note T = tr[OF False lk vl]
    note lk0 = T[THEN conjunct1] and vl0 = T[THEN conjunct2, THEN conjunct1]
      and ro0 = T[THEN conjunct2, THEN conjunct2, THEN conjunct2]
    from pr_lazy[OF pr lk0 b] obtain q0 where
      v0: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q0)"
      and v1: "var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q0)"
      and an: "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') (ity st (ll_base_ty ll)) q0" by blast
    from var_holds_fun[OF v1 vh] have qq: "q = q0" by simp
    note old = pa_lazy[OF pa lk0 b vl0 v0]
    show ?thesis
      unfolding qq ro0[symmetric] ta
      by (rule ptr_apart_later[OF old anchored_ptr_in[OF an] ef _ Fb le F']) (rule rr; assumption)
  qed
qed

(* The same when the step is a declaration: the statements wrote only blocks
   that they allocated (mext). *)
lemma ptrs_apart_mext_step:
  fixes st st' :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and mx: "mext ms ms'"
    and le: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and F': "FM_Foot fm \<subseteq> FM_Foot fm'"
    and ta: "IS_TyArgs st' = IS_TyArgs st"
    and tr: "\<And>x rep loc. x \<notin> N \<Longrightarrow> fmlookup (CG_Vars cg') x = Some rep \<Longrightarrow> var_loc st' x = Some loc \<Longrightarrow>
               fmlookup (CG_Vars cg) x = Some rep \<and> var_loc st x = Some loc
               \<and> loc_root fm loc = loc_root fm' loc \<and> ro_loc fm loc = ro_loc fm' loc"
    and newp: "\<And>x n loc r ty0 path ty q. x \<in> N \<Longrightarrow> fmlookup (CG_Vars cg') x = Some (VR_Ptr n)
               \<Longrightarrow> var_loc st' x = Some loc \<Longrightarrow> loc_root fm' loc = (r, ty0, path)
               \<Longrightarrow> type_at_path genv ty0 path = Some ty
               \<Longrightarrow> var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
               \<Longrightarrow> ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' loc) ty q"
    and newl: "\<And>x ll n loc q. x \<in> N \<Longrightarrow> fmlookup (CG_Vars cg') x = Some (VR_Lazy ll) \<Longrightarrow> ll_base ll = VR_Ptr n
               \<Longrightarrow> var_loc st' x = Some loc \<Longrightarrow> var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
               \<Longrightarrow> ptr_apart (FM_Foot fm') (frame_R fm' st' ms') (frame_X fm' st' ms') ms' (ro_loc fm' loc)
                             (ity st' (ll_base_ty ll)) q"
  shows "ptrs_apart cg' fm' st' ms'"
proof -
  note wf = fr_mem_wf[OF fr]
  have ef0: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms'"
    by (rule ext_frame_mono[OF mext_ext_frame[OF mx wf]]) simp_all
  have ef00: "ext_frame (frame_R fm st ms \<union> {}) (frame_X fm st ms) ms ms'"
    by (rule ext_frame_mono[OF mext_ext_frame[OF mx wf]]) simp_all
  have ar0: "aux_rel cg fm st ms ms'"
    by (rule si_aux[OF si, unfolded aux_stable_def, rule_format, OF ef0])
  show ?thesis
    by (rule ptrs_apart_step[where N = N and RR = "{}", OF si_apart[OF si] ar_ptrs[OF ar0] ef00 _
               fr_foot[OF fr, unfolded foot_ok_def, THEN conjunct1] le F' ta tr newp newl])
       (simp; assumption)+
qed

(* The third clause of ptrs_rel for a variable of an older environment. *)
lemma pr_lazy_mono:
  fixes st st' :: "'w InterpState"
  assumes pr: "ptrs_rel cg fm st ms0 ms1" and lk: "fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)"
    and b: "ll_base ll = VR_Ptr n" and F: "FM_Foot fm \<subseteq> F'" and ta: "IS_TyArgs st' = IS_TyArgs st"
  shows "\<exists>q. var_holds F' ms0 n CTy_CharPtr (MV_Ptr q) \<and> var_holds F' ms1 n CTy_CharPtr (MV_Ptr q)
             \<and> anchored F' (MS_Mem ms0) (MS_Mem ms1) (ity st' (ll_base_ty ll)) q"
proof -
  from pr_lazy[OF pr lk b] obtain q where
    v0: "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)"
    and v1: "var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)"
    and an: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms1) (ity st (ll_base_ty ll)) q" by blast
  show ?thesis
    unfolding ta using var_holds_mono[OF v0 F] var_holds_mono[OF v1 F] anchored_mono[OF an F] by blast
qed

(* The pointer variable n at the root of the tree ll of a new lazy
   reference is that of the base variable y of its lvalue (freeze_lvalue):
   y is lazy with the same root, or y is the pointer variable n itself and
   the type of its location is the type of the root node. So what the
   invariant says of the base of the new tree is what it says of y. *)
definition lazy_base_of :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> string \<Rightarrow> LazyLv \<Rightarrow> string \<Rightarrow> bool" where
  "lazy_base_of cg fm st y ll n \<longleftrightarrow>
     (\<exists>lly. fmlookup (CG_Vars cg) y = Some (VR_Lazy lly) \<and> ll_base lly = VR_Ptr n
            \<and> ll_base_ty lly = ll_base_ty ll)
     \<or> (fmlookup (CG_Vars cg) y = Some (VR_Ptr n)
        \<and> (\<exists>loc r ty0 path. var_loc st y = Some loc \<and> loc_root fm loc = (r, ty0, path)
               \<and> type_at_path genv ty0 path = Some (ity st (ll_base_ty ll))))"

lemma lazy_base_ptrs:
  fixes st :: "'w InterpState"
  assumes pr: "ptrs_rel cg fm st ms0 ms1" and lb: "lazy_base_of cg fm st y ll n" and F: "FM_Foot fm \<subseteq> F'"
  shows "\<exists>q. var_holds F' ms0 n CTy_CharPtr (MV_Ptr q) \<and> var_holds F' ms1 n CTy_CharPtr (MV_Ptr q)
             \<and> anchored F' (MS_Mem ms0) (MS_Mem ms1) (ity st (ll_base_ty ll)) q"
  using lb unfolding lazy_base_of_def
proof (elim disjE exE conjE)
  fix lly assume lk: "fmlookup (CG_Vars cg) y = Some (VR_Lazy lly)" and b: "ll_base lly = VR_Ptr n"
    and te: "ll_base_ty lly = ll_base_ty ll"
  show ?thesis using pr_lazy_mono[OF pr lk b F refl] unfolding te .
next
  fix loc r ty0 path
  assume lk: "fmlookup (CG_Vars cg) y = Some (VR_Ptr n)" and vl: "var_loc st y = Some loc"
    and lr: "loc_root fm loc = (r, ty0, path)"
    and tp: "type_at_path genv ty0 path = Some (ity st (ll_base_ty ll))"
  from pr_ptr[OF pr lk vl lr tp] obtain q where
    v0: "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)"
    and v1: "var_holds (FM_Foot fm) ms1 n CTy_CharPtr (MV_Ptr q)"
    and an: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms1) (ity st (ll_base_ty ll)) q" by blast
  show ?thesis using var_holds_mono[OF v0 F] var_holds_mono[OF v1 F] anchored_mono[OF an F] by blast
qed

lemma lazy_base_apart:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes si: "stmt_inv cg fm st ms"
    and lb: "lazy_base_of cg fm st y ll n" and vl: "var_loc st y = Some loc"
    and F: "FM_Foot fm \<subseteq> F'" and vh: "var_holds F' ms n CTy_CharPtr (MV_Ptr q)"
  shows "ptr_apart F' (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc) (ity st (ll_base_ty ll)) q"
proof -
  note pr = ar_ptrs[OF si_aux_now[OF si]] and pa = si_apart[OF si]
  have "ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc) (ity st (ll_base_ty ll)) q"
    using lb unfolding lazy_base_of_def
  proof (elim disjE exE conjE)
    fix lly assume lk: "fmlookup (CG_Vars cg) y = Some (VR_Lazy lly)" and b: "ll_base lly = VR_Ptr n"
      and te: "ll_base_ty lly = ll_base_ty ll"
    from pr_lazy[OF pr lk b] obtain q0 where v0: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q0)" by blast
    from var_holds_fun[OF v0 vh] have qq: "q = q0" by simp
    show ?thesis using pa_lazy[OF pa lk b vl v0] unfolding te qq .
  next
    fix loc' r ty0 path
    assume lk: "fmlookup (CG_Vars cg) y = Some (VR_Ptr n)" and vl': "var_loc st y = Some loc'"
      and lr: "loc_root fm loc' = (r, ty0, path)"
      and tp: "type_at_path genv ty0 path = Some (ity st (ll_base_ty ll))"
    from vl vl' have ll: "loc' = loc" by simp
    from pr_ptr[OF pr lk vl lr[unfolded ll] tp] obtain q0 where
      v0: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q0)" by blast
    from var_holds_fun[OF v0 vh] have qq: "q = q0" by simp
    show ?thesis using pa_ptr[OF pa lk vl lr[unfolded ll] tp v0] unfolding qq .
  qed
  then show ?thesis by (rule ptr_apart_mono[OF _ F subset_refl subset_refl])
qed

(* And the invariant holds after them. *)
lemma stmt_inv_mext:
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and mx: "mext ms ms'"
  shows "stmt_inv cg fm st ms'"
proof -
  note ag = mext_agree_foot[OF fr mx]
  note foot = fr_foot[OF fr]
  note Req = frame_wr_mext(1)[OF fr si mx] and Xeq = frame_wr_mext(2)[OF fr si mx]
  note pe = piece_mext[OF fr si mx]
  note wf = fr_mem_wf[OF fr]
  have creach': "cell_reach genv enc (MS_Mem ms') (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
                 = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
    if "a < length (IS_Store st)" and "FM_Alias fm a = None" for a
    by (rule cell_reach_frame[OF ag foot_ok_cell[OF foot that] foot_ok_cell_reach[OF foot that]])
  have greach': "cell_reach genv enc (MS_Mem ms') ty v (FM_GRegion fm g)
                 = cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g)"
    if "fmlookup (IS_Globals st) g = Some v" and "fmlookup (TE_GlobalVars genv) g = Some ty" for g v ty
    by (rule cell_reach_frame[OF ag foot_ok_global[OF foot that] foot_ok_global_reach[OF foot that]])
  (* The pieces. *)
  have pieces: "pieces_ok fm st ms'"
    using si_pieces[OF si] unfolding pieces_ok_def Xeq by (simp add: pe)
  (* Sharing. *)
  have share: "share_ok fm st ms'"
    unfolding share_ok_def
  proof (intro conjI allI impI)
    fix c assume c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
    have "prot_ok fm st ms (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
      using si_share[OF si] c nm al unfolding share_ok_def by blast
    then show "prot_ok fm st ms' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
      unfolding prot_ok_agree[OF Req Xeq ag foot_ok_cell[OF foot c al] foot_ok_cell_reach[OF foot c al]
                  cells_rep_cell[OF fr_cells[OF fr] c al]] .
  next
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" "fmlookup (TE_GlobalVars genv) g = Some ty"
    have cr: "cell_rep genv enc hmap (MS_Mem ms) ty v (FM_GRegion fm g)"
      using fr_globals[OF fr] g unfolding globals_rep_def by fastforce
    have "prot_ok fm st ms ty v (FM_GRegion fm g)"
      using si_share[OF si] g unfolding share_ok_def by blast
    then show "prot_ok fm st ms' ty v (FM_GRegion fm g)"
      unfolding prot_ok_agree[OF Req Xeq ag foot_ok_global[OF foot g] foot_ok_global_reach[OF foot g] cr] .
  qed
  (* The stack list: the new blocks are no heap blocks. *)
  have hb: "FM_Heap fm \<subseteq> {..<MM_Next (MS_Mem ms)}" by (rule heap_ok_below[OF fr_heap[OF fr]])
  from mx obtain new where s1: "MS_Stack ms' = new @ MS_Stack ms"
    and n1: "\<And>b. b \<in> set new \<Longrightarrow> MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None"
    unfolding mextwt_def by blast
  note nx = mextw_next[OF mx]
  have stack: "\<forall>b \<in> set (MS_Stack ms'). b < MM_Next (MS_Mem ms') \<and> b \<notin> FM_Heap fm"
  proof
    fix b assume "b \<in> set (MS_Stack ms')"
    then consider "b \<in> set new" | "b \<in> set (MS_Stack ms)" unfolding s1 by auto
    then show "b < MM_Next (MS_Mem ms') \<and> b \<notin> FM_Heap fm"
    proof cases
      case 1
      with n1[of b] hb show ?thesis by auto
    next
      case 2
      with si_stack[OF si] nx show ?thesis by auto
    qed
  qed
  (* What the variables say. *)
  have aux: "aux_stable cg fm st ms'"
    unfolding aux_stable_def Req Xeq
  proof (intro allI impI)
    fix ms'' assume ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms' ms''"
    have ef0: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms'"
      by (rule ext_frame_mono[OF mext_ext_frame[OF mx wf]]) simp_all
    have stk: "\<forall>b \<in> set (MS_Stack ms'). b \<notin> frame_X fm st ms"
      using stack frame_X_heap[OF si] by blast
    have "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms''"
      by (rule ext_frame_trans[OF ef0 ef wr_le_refl stk wf])
    from si_aux[OF si, unfolded aux_stable_def, rule_format, OF this]
    have ar: "aux_rel cg fm st ms ms''" .
    have ar0: "aux_rel cg fm st ms ms'"
      by (rule si_aux[OF si, unfolded aux_stable_def, rule_format, OF ef0])
    show "aux_rel cg fm st ms' ms''" by (rule aux_rel_rebase[OF ar0 ar])
  qed
  (* The return buffer. *)
  have retb: "ret_buf_ok cg fm st ms'"
  proof (rule ret_buf_okI)
    show "\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r < FM_Base fm \<and> fst r \<notin> FM_Foot fm" by (rule ret_buf_ok_out[OF si_ret[OF si]])
  next
    assume rk: "CG_Ret cg = RK_Buf"
    let ?n = "gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg)))"
    from ret_buf_okD[OF si_ret[OF si] rk] obtain r where
      r: "FM_Ret fm = Some r" and rb: "fst r < FM_Base fm" and rh: "fst r \<notin> FM_Heap fm"
      and rf: "fst r \<notin> FM_Foot fm"
      and ok: "ptr_range_ok (MS_Mem ms) (region_ptr r) ?n"
      by (elim exE conjE)
    have "fst r < MM_Next (MS_Mem ms)" using rb si_base[OF si] by simp
    from mextw_below[OF mx this] ok
    have ok': "ptr_range_ok (MS_Mem ms') (region_ptr r) ?n" by (simp add: ptr_range_ok_def region_ptr_def)
    show "\<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm \<and> fst r \<notin> FM_Heap fm \<and> fst r \<notin> FM_Foot fm
            \<and> ptr_range_ok (MS_Mem ms') (region_ptr r) ?n"
      using r rb rh rf ok' by (intro exI[of _ r] conjI)
  qed
  have base: "FM_Base fm \<le> MM_Next (MS_Mem ms')" using si_base[OF si] nx by simp
  (* The pointers of the variables. *)
  have apart: "ptrs_apart cg fm st ms'"
    by (rule ptrs_apart_mext_step[where N = "{}", OF fr si mx]) (simp_all add: Req Xeq)
  show ?thesis
    unfolding stmt_inv_def
    using si_env[OF si] si_targets[OF si] pieces share aux retb base si_store_base[OF si] stack si_keep[OF si]
      apart
    by (intro conjI)
qed

(* The invariant does not read the stack list, except to say that it has no
   heap block: so it holds at the start of a nested scope, whose list is
   empty. *)
lemma piece_stack [simp]: "piece fm st (ms \<lparr> MS_Stack := stk \<rparr>) t = piece fm st ms t"
  by (simp add: piece_def cong: WrTag.case_cong option.case_cong sum.case_cong)

lemma frame_wr_stack [simp]:
  "frame_R fm st (ms \<lparr> MS_Stack := stk \<rparr>) = frame_R fm st ms"
  "frame_X fm st (ms \<lparr> MS_Stack := stk \<rparr>) = frame_X fm st ms"
  by (simp_all add: frame_R_def frame_X_def)

(* The clause does not read the stack list. *)
lemma ptrs_apart_stack [simp]: "ptrs_apart cg fm st (ms \<lparr> MS_Stack := stk \<rparr>) = ptrs_apart cg fm st ms"
proof -
  have vh: "var_holds F (ms \<lparr> MS_Stack := stk \<rparr>) n cty mv = var_holds F ms n cty mv" for F n cty mv
    by (simp add: var_holds_def)
  have va: "val_at F (ms \<lparr> MS_Stack := stk \<rparr>) q ty v = val_at F ms q ty v" for F q ty v
    by (simp add: val_at_def)
  show ?thesis by (simp add: ptrs_apart_def ptr_apart_def vh va)
qed


lemma stmt_inv_stack:
  assumes "stmt_inv cg fm st ms"
  shows "stmt_inv cg fm st (ms \<lparr> MS_Stack := [] \<rparr>)"
proof -
  note si = assms
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  have pieces: "pieces_ok fm st ?ms0" using si_pieces[OF si] unfolding pieces_ok_def by simp
  have share: "share_ok fm st ?ms0" using si_share[OF si] unfolding share_ok_def prot_ok_def by simp
  have retb: "ret_buf_ok cg fm st ?ms0" using si_ret[OF si] unfolding ret_buf_ok_def by simp
  have aux: "aux_stable cg fm st ?ms0"
    unfolding aux_stable_def frame_wr_stack
  proof (intro allI impI)
    fix ms' assume ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ?ms0 ms'"
    (* The same later state with the stack list of the scope appended. *)
    let ?ms1 = "ms' \<lparr> MS_Stack := MS_Stack ms' @ MS_Stack ms \<rparr>"
    from ef_stack[OF ef] obtain new where s1: "MS_Stack ms' = new" and d1: "distinct new"
      and n1: "\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                  \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None"
      by (elim exE conjE) simp
    have ef1: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ?ms1"
      unfolding ext_frame_def
    proof (intro conjI)
      show "MS_Globals ?ms1 = MS_Globals ms" using ef_globals[OF ef] by simp
      show "vars_le ms ?ms1" using ef_vars[OF ef] by (simp add: vars_le_def)
      show "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ?ms1)" using ef_next[OF ef] by simp
      show "frame_kept (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) (MS_Mem ms) (MS_Mem ?ms1)"
        using ef_kept[OF ef] by simp
      show "\<exists>new. MS_Stack ?ms1 = new @ MS_Stack ms \<and> distinct new
              \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ?ms1)
                    \<and> fmlookup (MM_Blocks (MS_Mem ?ms1)) b \<noteq> None)"
        using s1 d1 n1 by simp
      show "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ?ms1)" using ef_wf[OF ef] by simp
    qed
    from si_aux[OF si, unfolded aux_stable_def, rule_format, OF ef1]
    show "aux_rel cg fm st ?ms0 ms'" by simp
  qed
  show ?thesis
    unfolding stmt_inv_def
    using si_env[OF si] si_targets[OF si] pieces share aux retb si_base[OF si] si_store_base[OF si] si_keep[OF si]
      si_apart[OF si]
    by (intro conjI) simp_all
qed

(* The nested environment (cg_nested) differs in the proof-top-level flag
   of the typing context only. *)
lemma vars_rel_nested: "vars_rel (cg_nested cg) fm st ms = vars_rel cg fm st ms"
  by (simp add: vars_rel_def cg_nested_def tyenv_lookup_var_def cong: option.case_cong)

lemma sizes_rel_nested: "sizes_rel (cg_nested cg) fm st ms = sizes_rel cg fm st ms"
  by (simp add: sizes_rel_def cg_nested_def)

lemma frame_rel_nested [simp]: "frame_rel (cg_nested cg) fm st ms = frame_rel cg fm st ms"
proof -
  have wf: "tyenv_well_formed (CG_TyEnv cg \<lparr> TE_ProofTopLevel := False \<rparr>) = tyenv_well_formed (CG_TyEnv cg)"
    (is "?L = ?R")
  proof
    assume ?L
    from tyenv_well_formed_TE_ProofTopLevel_irrelevant[OF this, of "TE_ProofTopLevel (CG_TyEnv cg)"]
    show ?R by simp
  next
    assume ?R
    then show ?L by (rule tyenv_well_formed_TE_ProofTopLevel_irrelevant)
  qed
  show ?thesis
    unfolding frame_rel_def vars_rel_nested sizes_rel_nested
    by (simp add: cg_nested_def wf same_tables_def)
qed

lemma ret_range_nested [simp]: "ret_range (cg_nested cg) fm st = ret_range cg fm st"
  by (simp add: ret_range_def cg_nested_def cong: option.case_cong)

lemma stmt_inv_nested [simp]: "stmt_inv (cg_nested cg) fm st ms = stmt_inv cg fm st ms"
proof -
  have ar: "aux_rel (cg_nested cg) fm st ms0 ms1 = aux_rel cg fm st ms0 ms1" for ms0 ms1
    unfolding aux_rel_def vars_rel_nested sizes_rel_nested by (simp add: cg_nested_def ptrs_rel_def)
  have st: "aux_stable (cg_nested cg) fm st ms = aux_stable cg fm st ms"
    unfolding aux_stable_def ar ret_range_nested ..
  have rb: "ret_buf_ok (cg_nested cg) fm st ms = ret_buf_ok cg fm st ms"
    by (simp add: ret_buf_ok_def cg_nested_def)
  have pa: "ptrs_apart (cg_nested cg) fm st ms = ptrs_apart cg fm st ms"
    by (simp add: ptrs_apart_def cg_nested_def)
  show ?thesis unfolding stmt_inv_def st rb pa ..
qed

(* What the frame's variables say, in a state that the frame clause allows:
   the unfolding of aux_stable that the cases use. *)
lemma aux_stableD:
  assumes "stmt_inv cg fm st ms"
    and "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms'"
  shows "aux_rel cg fm st ms ms'" and "vars_rel cg fm st ms'" and "sizes_rel cg fm st ms'"
proof -
  show ar: "aux_rel cg fm st ms ms'"
    by (rule si_aux[OF assms(1), unfolded aux_stable_def, rule_format, OF assms(2)])
  show "vars_rel cg fm st ms'" by (rule ar_vars[OF ar])
  show "sizes_rel cg fm st ms'" by (rule ar_sizes[OF ar])
qed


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
    and ls1: "leak_step fm st ms fm1 st1 ms1"
  shows "stmt_post cg2 s' fm st ms (S1 @ S2) res"
proof -
  let ?R = "frame_R fm st ms" and ?X = "frame_X fm st ms"
  let ?R1 = "frame_R fm1 st1 ms1" and ?X1 = "frame_X fm1 st1 ms1"
  from post2[unfolded stmt_post_def] obtain ms2 out fm2 where
    run2: "runs ctx ms1 S2 ms2 out" and nm: "names_ok ms2 s'"
    and ef2: "ext_frame (?R1 \<union> ret_range cg2 fm1 st1) ?X1 ms1 ms2"
    and fk2: "fm_kept fm1 fm2 (length (IS_Store st1))"
    and hp2: "FM_Heap fm2 \<subseteq> FM_Heap fm1 \<union> new_blocks ms1 ms2"
    and ls2: "leak_step fm1 st1 ms1 fm2 (result_state res) ms2"
    and rest: "case res of
             Continue st' \<Rightarrow> out = MO_Normal \<and> length (IS_Store st1) \<le> length (IS_Store st')
                    \<and> frame_rel cg2 fm2 st' ms2 \<and> stmt_inv cg2 fm2 st' ms2
                    \<and> wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R1 ?X1
           | Return st' v \<Rightarrow>
               (\<exists>mv cg''. out = MO_Return mv \<and> length (IS_Store st1) \<le> length (IS_Store st')
                    \<and> CG_Ret cg'' = CG_Ret cg2
                    \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg2)
                    \<and> frame_rel cg'' fm2 st' ms2 \<and> stmt_inv cg'' fm2 st' ms2
                    \<and> wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R1 ?X1
                    \<and> ret_ok cg'' fm2 st' ms2 v mv)"
    by (elim exE conjE)
  have run: "runs ctx ms (S1 @ S2) ms2 out" by (rule runs_append[OF run1 run2])
  (* The return range is the same on both sides. *)
  have ret1: "ret_range cg2 fm1 st1 = ret_range cg2 fm st"
    by (rule ret_range_cong) (use fk1 ta in \<open>simp_all add: fm_kept_def\<close>)
  have ret0: "ret_range cg1 fm st = ret_range cg2 fm st"
    by (rule ret_range_cong) (simp_all add: rr)
  note nx1 = ef_next[OF ef1] and nx2 = ef_next[OF ef2]
  have ef: "ext_frame (?R \<union> ret_range cg2 fm st) ?X ms ms2"
    by (rule ext_frame_trans[OF ef1[unfolded ret0] ef2[unfolded ret1] wr_le_Un[OF wl1]
          stack_not_frame_X[OF si1] fr_mem_wf[OF fr]])
  have fk: "fm_kept fm fm2 (length (IS_Store st))" by (rule fm_kept_trans[OF fk1 fk2 len1])
  have hp: "FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
    using hp1 hp2 new_blocks_Un[OF nx1 nx2] by blast
  have wl: "wr_le ms R' X' ?R ?X" if "wr_le ms1 R' X' ?R1 ?X1" for R' X'
    by (rule wr_le_trans[OF wl1 that nx1])
  have stk: "set (MS_Stack ms1) \<subseteq> set (MS_Stack ms2)" using ef2 unfolding ext_frame_def by auto
  have ls: "leak_step fm st ms fm2 (result_state res) ms2"
    by (rule leak_step_trans[OF ls1 ls2 fk2 len1 stk])
  have rest': "case res of
             Continue st' \<Rightarrow> out = MO_Normal \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> frame_rel cg2 fm2 st' ms2 \<and> stmt_inv cg2 fm2 st' ms2
                    \<and> wr_le ms (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R ?X
           | Return st' v \<Rightarrow>
               (\<exists>mv cg''. out = MO_Return mv \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> CG_Ret cg'' = CG_Ret cg2
                    \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg2)
                    \<and> frame_rel cg'' fm2 st' ms2 \<and> stmt_inv cg'' fm2 st' ms2
                    \<and> wr_le ms (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R ?X
                    \<and> ret_ok cg'' fm2 st' ms2 v mv)"
  proof (cases res)
    case (Continue st')
    with rest have "out = MO_Normal" and "length (IS_Store st1) \<le> length (IS_Store st')"
      and "frame_rel cg2 fm2 st' ms2" and "stmt_inv cg2 fm2 st' ms2"
      and "wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R1 ?X1"
      by simp_all
    then show ?thesis unfolding Continue using len1 wl by simp
  next
    case (Return st' v)
    with rest obtain mv cg'' where "out = MO_Return mv" and "length (IS_Store st1) \<le> length (IS_Store st')"
      and "CG_Ret cg'' = CG_Ret cg2" and "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg2)"
      and "frame_rel cg'' fm2 st' ms2" and "stmt_inv cg'' fm2 st' ms2"
      and "wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2) ?R1 ?X1"
      and "ret_ok cg'' fm2 st' ms2 v mv"
      by auto
    then show ?thesis unfolding Return using len1 wl by auto
  qed
  show ?thesis
    unfolding stmt_post_def using run nm ef fk hp ls rest'
    by (intro exI[of _ ms2] exI[of _ out] exI[of _ fm2] conjI)
qed

end

end
