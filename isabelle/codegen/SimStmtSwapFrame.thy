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

end

end
