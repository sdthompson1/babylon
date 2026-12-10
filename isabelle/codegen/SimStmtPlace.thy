theory SimStmtPlace
  imports SimStmtRel
begin

(* ========================================================================== *)
(* The simulation of statements: writable locations and their places          *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

(* What the store through a writable location (SimStmtStore.thy) and a call
   with ref arguments (stage 6c) need of a location and its place: that a
   writable lvalue resolves into the frame's write set, that a write inside
   the write set leaves a protected cell alone (the sharing clause), and
   that the value at a place inside an owned value is owned. *)

context codegen_sim
begin

section \<open>Helpers\<close>

(* A sub-range of a range that is disjoint from another range is disjoint
   from it. *)
lemma ptr_regions_disjoint_sub:
  assumes "ptr_regions_disjoint rg (MP_Addr b off', n')" and "off' \<le> off" and "off + k \<le> off' + n'"
  shows "ptr_regions_disjoint rg (MP_Addr b off, k)"
  using assms unfolding ptr_regions_disjoint_def by (auto split: MPtr.splits)

lemma ptr_regions_disjoint_sym: "ptr_regions_disjoint r1 r2 = ptr_regions_disjoint r2 r1"
  unfolding ptr_regions_disjoint_def by (auto split: MPtr.splits)

(* A range inside a range of a write set, or in one of its blocks. *)
lemma range_inI:
  assumes "q = MP_Addr b off"
    and "(b = b1 \<and> off1 \<le> off \<and> off + n \<le> off1 + n1) \<or> b \<in> X0"
    and "(MP_Addr b1 off1, n1) \<in> R" and "X0 \<subseteq> X"
  shows "range_in (q, n) R X"
  unfolding range_in_def using assms by auto

(* In a complete type, the type at a valid path without array casts is
   complete (a cast to T[] is what makes an incomplete type). *)
lemma type_at_step_complete:
  assumes "is_complete_type ty" and "type_at_path genv ty [s] = Some ty1"
    and "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
  shows "is_complete_type ty1"
proof (cases s)
  case (LVPath_RecordProj f)
  with assms(2) obtain ftys where ty: "ty = CoreTy_Record ftys" and lk: "map_of ftys f = Some ty1"
    by (cases ty) (auto split: option.splits)
  from lk have "ty1 \<in> snd ` set ftys" by (force dest: map_of_SomeD)
  with assms(1) ty show ?thesis by (auto simp: list_all_iff)
next
  case (LVPath_VariantProj c)
  with assms(2) obtain dt args dt2 tyvars payloadTy where ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors genv) c = Some (dt2, tyvars, payloadTy)"
    and ty1: "ty1 = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
    by (cases ty) (auto split: option.splits if_splits)
  from assms(1) ty have "list_all is_complete_type args" by simp
  from tyenv_payload_instance_complete[OF genv_wf lk this] ty1 show ?thesis by simp
next
  case (LVPath_ArrayProj idx)
  with assms(2) obtain dims where "ty = CoreTy_Array ty1 dims" by (cases ty) auto
  with assms(1) show ?thesis by simp
next
  case (LVPath_ArrayCast dims)
  with assms(3) show ?thesis by simp
qed

lemma type_at_path_complete:
  assumes "is_complete_type ty" and "type_at_path genv ty path = Some ty'" and "no_cast path"
  shows "is_complete_type ty'"
  using assms
proof (induction path arbitrary: ty)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from Cons.prems(2) obtain ty1 where t1: "type_at_path genv ty [s] = Some ty1"
    and t2: "type_at_path genv ty1 rest = Some ty'"
    by (simp add: type_at_path_Cons1[of genv ty s rest] split: option.splits)
  from Cons.prems(3) have ns: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" and nr: "no_cast rest"
    by (simp_all add: no_cast_Cons)
  show ?case by (rule Cons.IH[OF type_at_step_complete[OF Cons.prems(1) t1 ns] t2 nr])
qed

(* Ownership goes down a path. *)
lemma val_owned_path_loc:
  "rep_val genv enc hmap mem ty v bs \<Longrightarrow> val_owned genv enc mem ty v bs
   \<Longrightarrow> path_loc genv enc mem ty bs path = Some (ty', bs', l) \<Longrightarrow> get_value_at_path v path = Inr v'
   \<Longrightarrow> val_owned genv enc mem ty' v' bs'"
proof (induction path arbitrary: ty v bs l)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from path_loc_ConsD[OF Cons.prems(3)] obtain ty1 bs1 l1 l' where
    ps: "path_step genv enc mem ty bs s = Some (ty1, bs1, l1)"
    and pl: "path_loc genv enc mem ty1 bs1 rest = Some (ty', bs', l')" by blast
  from Cons.prems(4)[unfolded get_value_at_path_Cons] obtain v1 where
    sg: "step_get v s = Some v1" and gv: "get_value_at_path v1 rest = Inr v'" by blast
  show ?case
    by (rule Cons.IH[OF path_step_rep[OF venc Cons.prems(1) ps sg]
                        val_owned_step[OF venc Cons.prems(1,2) ps sg] pl gv])
qed

(* Where the location of a path is, relative to the place q1 of the value:
   inside its bytes, or in a block that the value reaches. The bytes there
   are those of path_loc, and they represent the value at the path. *)
lemma path_loc_sub:
  assumes rd: "mem_read mem q1 (gsz genv enc ty1) = Some bs1"
    and rep: "rep_val genv enc hmap mem ty1 v1 bs1"
    and pl: "path_loc genv enc mem ty1 bs1 rest = Some (ty, bs0, l)"
    and gv: "get_value_at_path v1 rest = Inr v"
    and q1: "q1 = MP_Addr b1 off1"
  shows "mem_read mem (loc_ptr q1 l) (gsz genv enc ty) = Some bs0"
    and "rep_val genv enc hmap mem ty v bs0"
    and "reach_blocks genv enc mem ty v bs0 \<subseteq> reach_blocks genv enc mem ty1 v1 bs1"
    and "\<exists>b off. loc_ptr q1 l = MP_Addr b off
           \<and> ((b = b1 \<and> off1 \<le> off \<and> off + gsz genv enc ty \<le> off1 + gsz genv enc ty1)
              \<or> b \<in> reach_blocks genv enc mem ty1 v1 bs1)"
proof -
  have len: "length bs1 = gsz genv enc ty1" by (rule rep_val_length[OF venc rep])
  show "rep_val genv enc hmap mem ty v bs0" by (rule path_loc_rep[OF venc rep pl gv])
  show "reach_blocks genv enc mem ty v bs0 \<subseteq> reach_blocks genv enc mem ty1 v1 bs1"
    by (rule path_loc_reach[OF venc rep pl gv])
  show "mem_read mem (loc_ptr q1 l) (gsz genv enc ty) = Some bs0"
  proof (cases l)
    case (PL_Here o2)
    from path_loc_Here[OF venc rep pl[unfolded PL_Here] gv]
    have b0: "bs0 = slice o2 (gsz genv enc ty) bs1" and le: "o2 + gsz genv enc ty \<le> length bs1" by blast+
    from le len have le': "o2 + gsz genv enc ty \<le> gsz genv enc ty1" by simp
    from mem_read_sub[OF rd le'] show ?thesis using PL_Here b0 by simp
  next
    case (PL_Mem q')
    from path_loc_Mem_read[OF venc rep pl[unfolded PL_Mem] gv] show ?thesis using PL_Mem by simp
  qed
  show "\<exists>b off. loc_ptr q1 l = MP_Addr b off
           \<and> ((b = b1 \<and> off1 \<le> off \<and> off + gsz genv enc ty \<le> off1 + gsz genv enc ty1)
              \<or> b \<in> reach_blocks genv enc mem ty1 v1 bs1)"
  proof (cases l)
    case (PL_Here o2)
    from path_loc_Here[OF venc rep pl[unfolded PL_Here] gv]
    have le: "o2 + gsz genv enc ty \<le> length bs1" by blast
    show ?thesis using PL_Here q1 le len by simp
  next
    case (PL_Mem q')
    from path_loc_Mem_reach[OF venc rep pl[unfolded PL_Mem] gv] obtain blk ofs where
      "q' = MP_Addr blk ofs" and "blk \<in> reach_blocks genv enc mem ty1 v1 bs1" by blast
    then show ?thesis using PL_Mem by simp
  qed
qed

(* A place of a valid path without array casts is the pointer of the path's
   location. *)
lemma place_path_loc:
  assumes rd: "mem_read mem q1 (gsz genv enc ty1) = Some bs1"
    and rep: "rep_val genv enc hmap mem ty1 v1 bs1"
    and nc: "no_cast rest" and gv: "get_value_at_path v1 rest = Inr v"
    and po: "place_of G genv enc mem ty1 q1 rest q"
  shows "\<exists>ty bs0 l. path_loc genv enc mem ty1 bs1 rest = Some (ty, bs0, l) \<and> q = loc_ptr q1 l"
proof -
  from path_loc_defined[OF venc rep gv nc] obtain ty bs0 l where
    pl: "path_loc genv enc mem ty1 bs1 rest = Some (ty, bs0, l)" by blast
  from place_of_path_loc[OF venc rep rd po gv pl] pl show ?thesis by blast
qed

(* The same for a place: what is at a place of a path in a value. *)
lemma place_sub:
  assumes rd: "mem_read mem q1 (gsz genv enc ty1) = Some bs1"
    and rep: "rep_val genv enc hmap mem ty1 v1 bs1"
    and nc: "no_cast rest" and gv: "get_value_at_path v1 rest = Inr v"
    and po: "place_of G genv enc mem ty1 q1 rest q"
    and q1: "q1 = MP_Addr b1 off1"
    and tp: "type_at_path genv ty1 rest = Some ty"
    and rdq: "mem_read mem q (gsz genv enc ty) = Some bs"
  shows "rep_val genv enc hmap mem ty v bs"
    and "reach_blocks genv enc mem ty v bs \<subseteq> reach_blocks genv enc mem ty1 v1 bs1"
    and "\<exists>b off. q = MP_Addr b off
           \<and> ((b = b1 \<and> off1 \<le> off \<and> off + gsz genv enc ty \<le> off1 + gsz genv enc ty1)
              \<or> b \<in> reach_blocks genv enc mem ty1 v1 bs1)"
proof -
  from place_path_loc[OF rd rep nc gv po] obtain ty0 bs0 l where
    pl: "path_loc genv enc mem ty1 bs1 rest = Some (ty0, bs0, l)" and q: "q = loc_ptr q1 l" by blast
  from path_loc_type[OF pl] tp have ty0: "ty0 = ty" by simp
  note s = path_loc_sub[OF rd rep pl[unfolded ty0] gv q1]
  from s(1) rdq q have bs0: "bs0 = bs" by simp
  show "rep_val genv enc hmap mem ty v bs" using s(2) bs0 by simp
  show "reach_blocks genv enc mem ty v bs \<subseteq> reach_blocks genv enc mem ty1 v1 bs1" using s(3) bs0 by simp
  show "\<exists>b off. q = MP_Addr b off
           \<and> ((b = b1 \<and> off1 \<le> off \<and> off + gsz genv enc ty \<le> off1 + gsz genv enc ty1)
              \<or> b \<in> reach_blocks genv enc mem ty1 v1 bs1)" using s(4) q by simp
qed

(* A place of the path p @ rest in a value, when q0 is a place of p: the
   value at p is at q0, and the place is the pointer of the location of
   rest in it. *)
lemma place_split:
  assumes rd: "mem_read mem qc (gsz genv enc tyc) = Some bsc"
    and rep: "rep_val genv enc hmap mem tyc vc bsc"
    and nc: "no_cast (p @ rest)"
    and gv: "get_value_at_path vc (p @ rest) = Inr v"
    and po: "place_of G genv enc mem tyc qc (p @ rest) q"
    and pop: "place_of G' genv enc mem tyc qc p q0"
  shows "\<exists>ty1 v1 bs1 ty bs0 l2.
           type_at_path genv tyc p = Some ty1 \<and> get_value_at_path vc p = Inr v1
           \<and> mem_read mem q0 (gsz genv enc ty1) = Some bs1 \<and> rep_val genv enc hmap mem ty1 v1 bs1
           \<and> reach_blocks genv enc mem ty1 v1 bs1 \<subseteq> reach_blocks genv enc mem tyc vc bsc
           \<and> (val_owned genv enc mem tyc vc bsc \<longrightarrow> val_owned genv enc mem ty1 v1 bs1)
           \<and> get_value_at_path v1 rest = Inr v
           \<and> path_loc genv enc mem ty1 bs1 rest = Some (ty, bs0, l2) \<and> q = loc_ptr q0 l2"
proof -
  from nc have ncp: "no_cast p" by (simp add: no_cast_append)
  from gv obtain v1 where gp: "get_value_at_path vc p = Inr v1" and gr: "get_value_at_path v1 rest = Inr v"
    by (auto simp: get_value_at_path_append split: sum.splits)
  from place_path_loc[OF rd rep nc gv po] obtain ty bs0 l where
    pl: "path_loc genv enc mem tyc bsc (p @ rest) = Some (ty, bs0, l)" and q: "q = loc_ptr qc l" by blast
  from pl[unfolded path_loc_append] obtain ty1 bs1 l1 l2 where
    pl1: "path_loc genv enc mem tyc bsc p = Some (ty1, bs1, l1)"
    and pl2: "path_loc genv enc mem ty1 bs1 rest = Some (ty, bs0, l2)"
    and l: "l = loc_compose l1 l2" by blast
  have q0: "q0 = loc_ptr qc l1" by (rule place_of_path_loc[OF venc rep rd pop gp pl1])
  from mem_read_Some_block[OF rd] obtain bc offc where qc: "qc = MP_Addr bc offc" by blast
  note s = path_loc_sub[OF rd rep pl1 gp qc]
  have "q = loc_ptr q0 l2" unfolding q l q0 by (rule loc_ptr_compose)
  moreover have "val_owned genv enc mem tyc vc bsc \<longrightarrow> val_owned genv enc mem ty1 v1 bs1"
    using val_owned_path_loc[OF rep _ pl1 gp] by blast
  ultimately show ?thesis using path_loc_type[OF pl1] gp s(1,2,3) gr pl2 q0 by blast
qed

(* A write that is apart from a value at q (its bytes as a range, and the
   blocks it reaches) leaves the bytes, the representation and what it
   reaches as they were. *)
lemma apart_write:
  assumes rd: "mem_read mem q (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem ty v bs"
    and wr: "mem_write mem (MP_Addr b off) new = Some mem'"
    and dj: "ptr_regions_disjoint (q, gsz genv enc ty) (MP_Addr b off, length new)"
    and nb: "b \<notin> reach_blocks genv enc mem ty v bs"
  shows "mem_read mem' q (gsz genv enc ty) = Some bs"
    and "rep_val genv enc hmap mem' ty v bs"
    and "reach_ranges genv enc mem' ty v bs = reach_ranges genv enc mem ty v bs"
    and "reach_blocks genv enc mem' ty v bs = reach_blocks genv enc mem ty v bs"
    and "val_owned genv enc mem' ty v bs = val_owned genv enc mem ty v bs"
proof -
  have dj': "ptr_regions_disjoint (p, n) (MP_Addr b off, length new)"
    if "(p, n) \<in> reach_ranges genv enc mem ty v bs" for p n
  proof -
    from reach_ranges_Addr[OF that] obtain b' off' where p: "p = MP_Addr b' off'" by blast
    with that have "b' \<in> reach_blocks genv enc mem ty v bs" unfolding reach_ranges_blocks by blast
    with nb have "b' \<noteq> b" by blast
    then show ?thesis unfolding p ptr_regions_disjoint_def by simp
  qed
  note w = rep_val_ranges_write[OF venc rd rep wr dj dj']
  show "mem_read mem' q (gsz genv enc ty) = Some bs" by (rule w(1))
  show "rep_val genv enc hmap mem' ty v bs" by (rule w(2))
  show "reach_ranges genv enc mem' ty v bs = reach_ranges genv enc mem ty v bs" by (rule w(3))
  show "reach_blocks genv enc mem' ty v bs = reach_blocks genv enc mem ty v bs" by (rule w(4))
  show "val_owned genv enc mem' ty v bs = val_owned genv enc mem ty v bs"
    by (rule val_owned_agree[OF mem_write_agree_other[OF wr nb]])
qed


section \<open>Writable locations\<close>

(* What interp_lvalue gives in writable mode is a location that the frame
   can write: in one of its own cells, or at a path that extends the path
   of a target. *)
lemma lvalue_writable:
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and lv: "interp_lvalue d fuel True st tm = Inr (adr, path)"
  shows "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
    and "adr \<in> FM_Mut fm" and "adr < length (IS_Store st)" and "FM_Alias fm adr = None"
proof -
  note env = si_env[OF si, unfolded env_wr_def]
  show wl: "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
    using interp_lvalue_writable_base[OF lv]
  proof
    assume "\<exists>x. fmlookup (IS_Locals st) x = Some adr \<and> x |\<notin>| IS_ConstLocals st"
    with env show ?thesis by blast
  next
    assume "\<exists>x p rest. fmlookup (IS_Refs st) x = Some (adr, p) \<and> path = p @ rest"
    then obtain x p rest where r: "fmlookup (IS_Refs st) x = Some (adr, p)" and pa: "path = p @ rest"
      by blast
    from env r have "adr \<in> fm_own fm st \<or> (\<exists>p' q0 r'. (adr, p', q0) \<in> FM_Wr fm \<and> p = p' @ r')" by blast
    then show ?thesis
    proof
      assume "adr \<in> fm_own fm st"
      then show ?thesis ..
    next
      assume "\<exists>p' q0 r'. (adr, p', q0) \<in> FM_Wr fm \<and> p = p' @ r'"
      then obtain p' q0 r' where "(adr, p', q0) \<in> FM_Wr fm" and "p = p' @ r'" by blast
      with pa have "(adr, p', q0) \<in> FM_Wr fm \<and> path = p' @ (r' @ rest)" by simp
      then show ?thesis by blast
    qed
  qed
  show mut: "adr \<in> FM_Mut fm" using wl fm_ownD(3) target_facts(3)[OF fr si] by blast
  show "adr < length (IS_Store st)" by (rule mut_len[OF fr_owned[OF fr] mut])
  show "FM_Alias fm adr = None" by (rule mut_plain[OF fr_owned[OF fr] mut])
qed

(* The bytes at a place of a path in a cell represent the value at the
   path. *)
lemma lv_place_read:
  assumes fr: "frame_rel cg fm st ms" and adr: "adr < length (IS_Store st)" and pl: "FM_Alias fm adr = None"
    and lp: "lv_place G fm ms adr path q"
    and gv: "get_value_at_path (IS_Store st ! adr) path = Inr vold"
  shows "\<exists>ty' bs0. type_at_path genv (FM_Typing fm ! adr) path = Some ty'
            \<and> mem_read (MS_Mem ms) q (gsz genv enc ty') = Some bs0
            \<and> rep_val genv enc hmap (MS_Mem ms) ty' vold bs0"
proof -
  from lp have po: "place_of G genv enc (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q"
    by (simp add: lv_place_plain[OF pl])
  from cell_rep_bytes[OF cells_rep_cell[OF fr_cells[OF fr] adr pl]] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc" by blast
  from place_of_sound[OF venc repc rdc po gv] show ?thesis by blast
qed

(* Such a location is covered by the frame's write set. (Proved here for a
   path without array casts.) *)
lemma frame_covers:
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and adr: "adr < length (IS_Store st)"
    and wl: "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
    and nc: "no_cast path"
  shows "loc_covered fm st ms adr path (frame_R fm st ms) (frame_X fm st ms)"
  unfolding loc_covered_def
proof (intro allI impI)
  fix ms1 :: "'w MState" and q ty v bs
  assume mx: "mext ms ms1" and lp: "lv_place UNIV fm ms1 adr path q"
    and tp: "type_at_path genv (cell_ty fm adr) (cell_pfx fm adr @ path) = Some ty"
    and gv: "get_value_at_path (IS_Store st ! adr) path = Inr v"
    and rdq: "mem_read (MS_Mem ms1) q (gsz genv enc ty) = Some bs"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr mx])
  have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr si mx])
  note wrs = frame_wr_mext[OF fr si mx]
  have mut: "adr \<in> FM_Mut fm" using wl fm_ownD(3) target_facts(3)[OF fr si] by blast
  note plain = mut_plain[OF fr_owned[OF fr] mut]
  note cT = mut_complete[OF fr_owned[OF fr] mut]
  let ?T = "FM_Typing fm ! adr" and ?r = "FM_Regions fm ! adr"
  from tp have tp': "type_at_path genv ?T path = Some ty" by (simp add: cell_parts_plain[OF plain])
  have cty: "is_complete_type ty" by (rule type_at_path_complete[OF cT tp' nc])
  from lp have po: "place_of UNIV genv enc (MS_Mem ms1) ?T (region_ptr ?r) path q"
    by (simp add: lv_place_plain[OF plain])
  from cell_rep_bytes[OF cells_rep_cell[OF fr_cells[OF fr1] adr plain]] obtain bsc where
    rdc: "mem_read (MS_Mem ms1) (region_ptr ?r) (gsz genv enc ?T) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms1) ?T (IS_Store st ! adr) bsc" by blast
  have rp: "region_ptr ?r = MP_Addr (fst ?r) (snd ?r)" by (simp add: region_ptr_def)
  have wrange: "\<not> empty_array ty \<Longrightarrow> wr_range ty q bs = (q, gsz genv enc ty)"
    by (rule wr_range_complete[OF cty])
  have wreach: "wr_reach (MS_Mem ms1) ty v bs = reach_blocks genv enc (MS_Mem ms1) ty v bs"
    using cty by (simp add: wr_reach_def)
  have "(empty_array ty \<or> range_in (q, gsz genv enc ty) (frame_R fm st ms1) (frame_X fm st ms1))
        \<and> reach_blocks genv enc (MS_Mem ms1) ty v bs \<subseteq> frame_X fm st ms1"
    using wl
  proof
    (* The frame's own cell: the place is inside the cell's region or in a
       block that the cell reaches. *)
    assume own: "adr \<in> fm_own fm st"
    note s = place_sub[OF rdc repc nc gv po rp tp' rdq]
    have tag: "WT_Cell adr \<in> wr_tags fm st" using own by simp
    have R: "(MP_Addr (fst ?r) (snd ?r), gsz genv enc ?T) \<in> frame_R fm st ms1"
      using frame_R_I[OF tag piece_cell, of ms1] by (simp add: cell_range_def rp)
    have cr: "cell_reach genv enc (MS_Mem ms1) ?T (IS_Store st ! adr) ?r
              = reach_blocks genv enc (MS_Mem ms1) ?T (IS_Store st ! adr) bsc"
      using rdc by (simp add: cell_reach_def region_bytes_def)
    have X: "reach_blocks genv enc (MS_Mem ms1) ?T (IS_Store st ! adr) bsc \<subseteq> frame_X fm st ms1"
      using frame_X_I[OF tag piece_cell, of ms1] cr by simp
    from s(3) obtain b off where q: "q = MP_Addr b off"
      and w: "(b = fst ?r \<and> snd ?r \<le> off \<and> off + gsz genv enc ty \<le> snd ?r + gsz genv enc ?T)
              \<or> b \<in> reach_blocks genv enc (MS_Mem ms1) ?T (IS_Store st ! adr) bsc" by blast
    show ?thesis using range_inI[OF q w R X] s(2) X by blast
  next
    (* A path that extends a target's: the place is inside the target's
       range or in a block that the value at the target reaches. *)
    assume "\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest"
    then obtain p q0 rest where t: "(adr, p, q0) \<in> FM_Wr fm" and pa: "path = p @ rest" by blast
    note pop = target_facts(7)[OF fr1 si1 t]
    from target_facts(8)[OF fr1 si1 t] obtain ty1 v1 bs1 where
      tp1: "type_at_path genv ?T p = Some ty1"
      and gp: "get_value_at_path (IS_Store st ! adr) p = Inr v1"
      and rd1: "mem_read (MS_Mem ms1) q0 (gsz genv enc ty1) = Some bs1"
      and pc: "piece fm st ms1 (WT_Target adr p q0) = Some (wr_range ty1 q0 bs1, wr_reach (MS_Mem ms1) ty1 v1 bs1)"
      by (elim exE conjE)
    from nc pa have ncp: "no_cast p" by (simp add: no_cast_append)
    have c1: "is_complete_type ty1" by (rule type_at_path_complete[OF cT tp1 ncp])
    from place_split[OF rdc repc nc[unfolded pa] gv[unfolded pa] po[unfolded pa] pop]
    obtain ty1' v1' bs1' ty0 bs0 l2 where
      "type_at_path genv ?T p = Some ty1'" and "get_value_at_path (IS_Store st ! adr) p = Inr v1'"
      and "mem_read (MS_Mem ms1) q0 (gsz genv enc ty1') = Some bs1'"
      and rep1': "rep_val genv enc hmap (MS_Mem ms1) ty1' v1' bs1'"
      and gr': "get_value_at_path v1' rest = Inr v"
      and pl2': "path_loc genv enc (MS_Mem ms1) ty1' bs1' rest = Some (ty0, bs0, l2)"
      and q: "q = loc_ptr q0 l2" by (elim exE conjE)
    with tp1 gp rd1 have e: "ty1' = ty1" "v1' = v1" "bs1' = bs1" by simp_all
    note rep1 = rep1'[unfolded e] and gr = gr'[unfolded e] and pl2 = pl2'[unfolded e]
    from path_loc_type[OF pl2] tp' tp1 have ty0: "ty0 = ty"
      by (simp add: pa type_at_path_append)
    from mem_read_Some_block[OF rd1] obtain b0 off0 where q0: "q0 = MP_Addr b0 off0" by blast
    note s = path_loc_sub[OF rd1 rep1 pl2[unfolded ty0] gr q0]
    from s(1) rdq q have bs0: "bs0 = bs" by simp
    have tag: "WT_Target adr p q0 \<in> wr_tags fm st" using t by simp
    show ?thesis
    proof (cases "empty_array ty1")
      case em: True
      (* Nothing is below a fixed array with no elements. *)
      from empty_array_rep(5)[OF rep1 em] obtain al sizes where v1e: "v1 = CV_Array al sizes fmempty" by blast
      from em obtain elemTy dims where t1e: "ty1 = CoreTy_Array elemTy dims" unfolding empty_array_def by blast
      have r0: "rest = []"
      proof (cases rest)
        case (Cons s r')
        from nc[unfolded pa] have ncs: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
          unfolding Cons by (auto simp: no_cast_append no_cast_def)
        from gr[unfolded v1e Cons] ncs show ?thesis by (cases s) (auto split: option.splits if_splits)
      qed simp
      from tp' tp1 have "ty = ty1" by (simp add: pa r0)
      with em have ety: "empty_array ty" by simp
      from s(2)[unfolded bs0] have "rep_val genv enc hmap (MS_Mem ms1) ty v bs" .
      from empty_array_rep(2)[OF this ety, of "MS_Mem ms1"] ety show ?thesis by simp
    next
      case ne: False
      from pc c1 ne have pc': "piece fm st ms1 (WT_Target adr p q0)
                            = Some ((MP_Addr b0 off0, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms1) ty1 v1 bs1)"
        by (simp add: wr_range_def wr_reach_def q0)
      note R = frame_R_I[OF tag pc'] and X = frame_X_I[OF tag pc']
      from s(4) q obtain b off where qa: "q = MP_Addr b off"
        and w: "(b = b0 \<and> off0 \<le> off \<and> off + gsz genv enc ty \<le> off0 + gsz genv enc ty1)
                \<or> b \<in> reach_blocks genv enc (MS_Mem ms1) ty1 v1 bs1" by auto
      show ?thesis using range_inI[OF qa w R X] s(3) X bs0 by blast
    qed
  qed
  then have A: "empty_array ty \<or> range_in (q, gsz genv enc ty) (frame_R fm st ms1) (frame_X fm st ms1)"
    and B: "reach_blocks genv enc (MS_Mem ms1) ty v bs \<subseteq> frame_X fm st ms1" by blast+
  have "empty_array ty \<or> range_in (wr_range ty q bs) (frame_R fm st ms) (frame_X fm st ms \<union> new_blocks ms ms1)"
  proof (cases "empty_array ty")
    case False
    with A have "range_in (q, gsz genv enc ty) (frame_R fm st ms1) (frame_X fm st ms1)" by simp
    then show ?thesis unfolding wrange[OF False] wrs range_in_def by auto
  qed simp
  moreover have "wr_reach (MS_Mem ms1) ty v bs \<subseteq> frame_X fm st ms \<union> new_blocks ms ms1"
    using B unfolding wreach wrs by auto
  ultimately show "(empty_array ty \<or> range_in (wr_range ty q bs) (frame_R fm st ms) (frame_X fm st ms \<union> new_blocks ms ms1))
             \<and> wr_reach (MS_Mem ms1) ty v bs \<subseteq> frame_X fm st ms \<union> new_blocks ms ms1" by blast
qed


section \<open>Sharing: a write under a const cell\<close>

(* The sharing clause is what keeps a cell that the frame cannot write: a
   write inside the frame's write set leaves the bytes of the cell, its
   representation, and what it reaches and reads as they were. The cell may
   be a view (a descriptor whose data pointer points into a block that the
   write set has ranges in): the ranges are compared as bytes. *)
(* A cell with no bytes of an empty fixed array type is as it was after any
   write: it has no bytes and its representation reads nothing. *)
lemma placeless_write:
  assumes pl: "placeless ty" and cr: "cell_rep genv enc hmap mem ty v r"
    and wr: "mem_write mem p new = Some m'"
  shows "cell_rep genv enc hmap m' ty v r"
    and "cell_reach genv enc m' ty v r = cell_reach genv enc mem ty v r"
    and "cell_ranges m' ty v r = cell_ranges mem ty v r"
proof -
  note em = placelessD(2)[OF pl]
  from cell_rep_bytes[OF cr] obtain bs where
    rd: "mem_read mem (region_ptr r) (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem ty v bs" by blast
  have g: "gsz genv enc ty = 0" by (rule placeless_gsz[OF pl])
  have bs: "bs = []" by (rule empty_array_rep(1)[OF rep em])
  have rd': "mem_read m' (region_ptr r) (gsz genv enc ty) = Some bs"
    using rd wr unfolding g bs
    by (auto simp: mem_write_def mem_read_def split: MPtr.splits option.splits if_splits)
  have rb: "region_bytes genv enc mem ty r = Some bs" unfolding region_bytes_def by (rule rd)
  have rb': "region_bytes genv enc m' ty r = Some bs" unfolding region_bytes_def by (rule rd')
  show "cell_rep genv enc hmap m' ty v r"
    unfolding cell_rep_def rb' using empty_array_rep(4)[OF rep em, of m'] by simp
  show "cell_reach genv enc m' ty v r = cell_reach genv enc mem ty v r"
    unfolding cell_reach_def rb rb'
    using empty_array_rep(2)[OF rep em, of m'] empty_array_rep(2)[OF rep em, of mem] by simp
  show "cell_ranges m' ty v r = cell_ranges mem ty v r"
    unfolding cell_ranges_def rb rb'
    using empty_array_ranges[OF rep em, of m'] empty_array_ranges[OF rep em, of mem] by simp
qed

lemma prot_write:
  fixes ms :: "'w MState"
  assumes pr: "prot_ok fm st ms ty v r"
    and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
    and wr: "mem_write (MS_Mem ms) (MP_Addr b off) new = Some m'"
    and ri: "range_in (MP_Addr b off, length new) (frame_R fm st ms) (frame_X fm st ms)"
  shows "cell_rep genv enc hmap m' ty v r"
    and "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    and "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
proof -
  have "cell_rep genv enc hmap m' ty v r
        \<and> cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r
        \<and> cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
  proof (cases "placeless ty")
  case True
  show ?thesis using placeless_write[OF True cr wr] by (intro conjI)
next
  case npl: False
  from cell_rep_bytes[OF cr] obtain bs where
    rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs" by blast
  have crg: "cell_ranges (MS_Mem ms) ty v r = reach_ranges genv enc (MS_Mem ms) ty v bs"
    using rd by (simp add: cell_ranges_def region_bytes_def)
  have crc: "cell_reach genv enc (MS_Mem ms) ty v r = reach_blocks genv enc (MS_Mem ms) ty v bs"
    using rd by (simp add: cell_reach_def region_bytes_def)
  from pr npl have p1: "\<And>rg. rg \<in> frame_R fm st ms \<Longrightarrow> ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg"
    and p2: "\<And>rg rg'. rg \<in> frame_R fm st ms \<Longrightarrow> rg' \<in> reach_ranges genv enc (MS_Mem ms) ty v bs
                \<Longrightarrow> ptr_regions_disjoint rg' rg"
    and p3: "fst r \<notin> frame_X fm st ms"
    and p4: "reach_blocks genv enc (MS_Mem ms) ty v bs \<inter> frame_X fm st ms = {}"
    unfolding prot_ok_def crg crc by blast+
  from ri have w: "b \<in> frame_X fm st ms
                   \<or> (\<exists>off' n'. (MP_Addr b off', n') \<in> frame_R fm st ms \<and> off' \<le> off \<and> off + length new \<le> off' + n')"
    unfolding range_in_def by simp
  have dj: "ptr_regions_disjoint (region_ptr r, gsz genv enc ty) (MP_Addr b off, length new)"
    using w
  proof
    assume "b \<in> frame_X fm st ms"
    with p3 have "fst r \<noteq> b" by blast
    then show ?thesis by (simp add: ptr_regions_disjoint_def region_ptr_def)
  next
    assume "\<exists>off' n'. (MP_Addr b off', n') \<in> frame_R fm st ms \<and> off' \<le> off \<and> off + length new \<le> off' + n'"
    then obtain off' n' where rg: "(MP_Addr b off', n') \<in> frame_R fm st ms"
      and le: "off' \<le> off" "off + length new \<le> off' + n'" by blast
    show ?thesis by (rule ptr_regions_disjoint_sub[OF p1[OF rg] le])
  qed
  have dj': "ptr_regions_disjoint (p, n) (MP_Addr b off, length new)"
    if pn: "(p, n) \<in> reach_ranges genv enc (MS_Mem ms) ty v bs" for p n
    using w
  proof
    assume bx: "b \<in> frame_X fm st ms"
    from reach_ranges_Addr[OF pn] obtain b' off' where p: "p = MP_Addr b' off'" by blast
    with pn have "b' \<in> reach_blocks genv enc (MS_Mem ms) ty v bs" unfolding reach_ranges_blocks by blast
    with p4 bx have "b' \<noteq> b" by blast
    then show ?thesis unfolding p ptr_regions_disjoint_def by simp
  next
    assume "\<exists>off' n'. (MP_Addr b off', n') \<in> frame_R fm st ms \<and> off' \<le> off \<and> off + length new \<le> off' + n'"
    then obtain off' n' where rg: "(MP_Addr b off', n') \<in> frame_R fm st ms"
      and le: "off' \<le> off" "off + length new \<le> off' + n'" by blast
    show ?thesis by (rule ptr_regions_disjoint_sub[OF p2[OF rg pn] le])
  qed
  note w' = rep_val_ranges_write[OF venc rd rep wr dj dj']
  have c1: "cell_rep genv enc hmap m' ty v r"
    unfolding cell_rep_def region_bytes_def using w'(1,2) by blast
  have c2: "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    unfolding crc using w'(1,4) by (simp add: cell_reach_def region_bytes_def)
  have c3: "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
    unfolding crg using w'(1,3) by (simp add: cell_ranges_def region_bytes_def)
  show ?thesis using c1 c2 c3 by (intro conjI)
  qed
  then show "cell_rep genv enc hmap m' ty v r"
    and "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    and "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r" by blast+
qed


section \<open>More helpers\<close>

(* A write keeps the length of every block. *)
lemma ptr_range_ok_write:
  assumes wr: "mem_write mem p0 new = Some mem'" and ok: "ptr_range_ok mem p n"
  shows "ptr_range_ok mem' p n"
proof (cases p)
  case MP_Null
  with ok show ?thesis by (simp add: ptr_range_ok_def)
next
  case (MP_Addr b1 o1)
  from mem_write_Some_Addr[OF wr] obtain b off where p0: "p0 = MP_Addr b off" by blast
  from ok MP_Addr obtain data where lk: "fmlookup (MM_Blocks mem) b1 = Some data" and le: "o1 + n \<le> length data"
    by (auto simp: ptr_range_ok_def split: option.splits)
  from mem_write_block_length_any[OF wr[unfolded p0] lk] obtain data' where
    "fmlookup (MM_Blocks mem') b1 = Some data'" and "length data' = length data" by blast
  with le show ?thesis unfolding MP_Addr by (simp add: ptr_range_ok_def)
qed

(* What can be read can be read after a write. *)
lemma write_read_ex:
  assumes wr: "mem_write mem (MP_Addr b off) new = Some mem'" and rd: "mem_read mem q n = Some bs"
  shows "\<exists>bs'. mem_read mem' q n = Some bs'"
proof -
  from mem_read_Some_block[OF rd] obtain b1 off1 dd where q: "q = MP_Addr b1 off1"
    and lk: "fmlookup (MM_Blocks mem) b1 = Some dd" and le: "off1 + n \<le> length dd" by blast
  from mem_write_block_length_any[OF wr lk] obtain dd' where "fmlookup (MM_Blocks mem') b1 = Some dd'"
    and "length dd' = length dd" by blast
  with le show ?thesis unfolding q by (simp add: mem_read_def)
qed

(* The bytes of a mutable cell: they represent its value, which owns what
   it reaches, and the cell's block is not reached. *)
lemma mut_cell_bytes:
  assumes fr: "frame_rel cg fm st ms" and mut: "a \<in> FM_Mut fm"
  shows "\<exists>bsc. mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a)) (gsz genv enc (FM_Typing fm ! a)) = Some bsc
           \<and> rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc
           \<and> val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc
           \<and> fst (FM_Regions fm ! a) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc
           \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
               = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
proof -
  note mo = fr_owned[OF fr]
  from cell_rep_bytes[OF cells_rep_cell[OF fr_cells[OF fr] mut_len[OF mo mut] mut_plain[OF mo mut]]] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a)) (gsz genv enc (FM_Typing fm ! a)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc" by blast
  from mut_cell_owned[OF mo mut] rdc
  have "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and "fst (FM_Regions fm ! a) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    by (simp_all add: cell_owned_def region_bytes_def)
  moreover have "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
               = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    using rdc by (simp add: cell_reach_def region_bytes_def)
  ultimately show ?thesis using rdc repc by blast
qed


section \<open>Ownership at a place\<close>

(* The place q of a value is apart from what the value reaches: its block
   is not reached. This is not asked of a descriptor (the descriptor of a
   view, which an array cast makes, may be anywhere); for it, ownership
   says that the block of the data is reached by no element. *)
definition place_apart :: "MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> MPtr \<Rightarrow> bool" where
  "place_apart mem ty v bs q \<longleftrightarrow>
     (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims)
     \<or> (\<forall>b off. q = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty v bs)"

(* One step of a place keeps ownership, also through an array cast. *)
lemma step_place_owned:
  assumes rep: "rep_val genv enc hmap mem ty v bs" and rd: "mem_read mem q1 (gsz genv enc ty) = Some bs"
    and own: "val_owned genv enc mem ty v bs" and ap: "place_apart mem ty v bs q1"
    and sp: "step_place G genv enc mem ty q1 s q" and t1: "type_at_path genv ty [s] = Some ty'"
    and sg: "step_get v s = Some v'"
  shows "\<exists>bs'. mem_read mem q (gsz genv enc ty') = Some bs' \<and> rep_val genv enc hmap mem ty' v' bs'
               \<and> val_owned genv enc mem ty' v' bs' \<and> place_apart mem ty' v' bs' q"
proof (cases "\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'")
  case True
  then obtain elemTy dims dims' where ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayCast dims'"
    by blast
  from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
  from sg[unfolded s v] have match: "sizes_match_dims sizes dims'"
    and v': "v' = CV_Array (allocatable_dims dims') sizes elems"
    by (auto split: if_splits)
  from t1[unfolded ty s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
    and ty': "ty' = CoreTy_Array elemTy dims'"
    by (auto split: if_splits)
  note spc = sp[unfolded ty s step_place_cast]
  from spc have in1: "ptr_in G q1" by blast
  note rep1 = rep[unfolded ty v] and rd1 = rd[unfolded ty] and own1 = own[unfolded ty v]
  let ?esz = "gsz genv enc elemTy" and ?P = "enc_ptr_size enc"
  let ?v' = "CV_Array (allocatable_dims dims') sizes elems"
  show ?thesis
  proof (cases "dims_all_fixed dims' = dims_all_fixed dims")
    case same: True
    (* The same bytes at the same place. *)
    with spc have q: "q = q1" by simp
    note S = step_place_sound_cast_same[OF venc rep1 match same alloc, of "allocatable_dims dims'"]
    have r1: "mem_read mem q (gsz genv enc ty') = Some bs"
      unfolding q ty' conjunct1[OF conjunct2[OF S]] by (rule rd1)
    have r2: "rep_val genv enc hmap mem ty' v' bs" unfolding ty' v' by (rule conjunct1[OF S])
    have r3: "val_owned genv enc mem ty' v' bs" unfolding ty' v' using own1 same by simp
    have r4: "place_apart mem ty' v' bs q"
    proof (cases "dims_all_fixed dims")
      case True
      show ?thesis
        unfolding place_apart_def ty' v' q conjunct2[OF conjunct2[OF S]]
        using ap[unfolded place_apart_def ty v] True by simp
    next
      case False
      with same show ?thesis unfolding place_apart_def ty' by simp
    qed
    show ?thesis using r1 r2 r3 r4 by blast
  next
    case diff: False
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case fx: True
      (* A view of a fixed array: the data is the array's own bytes, in a
         block that its elements do not reach. *)
      have nfx: "\<not> dims_all_fixed dims'" using diff fx by simp
      from spc diff fx have view: "view_desc genv enc mem elemTy dims (length dims') q1 q" by simp
      from step_place_sound_cast_view[OF venc rep1 rd1 fx nfx match alloc view in1, of "allocatable_dims dims'"]
      obtain bsd where rdd: "mem_read mem q (gsz genv enc (CoreTy_Array elemTy dims')) = Some bsd"
        and repd: "rep_val genv enc hmap mem (CoreTy_Array elemTy dims') ?v' bsd" by blast
      note E = rep_val_FixedArray_E[OF rep1 fx]
      have cnt: "sizes_count sizes = dims_count dims" unfolding E(1) by simp
      have gs: "gsz genv enc (CoreTy_Array elemTy dims') = desc_size ?P (length dims')" using nfx by simp
      from view[unfolded view_desc_def] rdd[unfolded gs]
      have tk: "take ?P bsd = encode_ptr enc (if dims_count dims = 0 then MP_Null else q1)" by auto
      have rd': "mem_read mem q1 (?esz * sizes_count sizes) = Some bs" using rd1 fx cnt by simp
      have ownd: "val_owned genv enc mem (CoreTy_Array elemTy dims') ?v' bsd"
      proof (cases "dims_count dims = 0")
        case True
        have "decode_ptr enc (take ?P bsd) = Some MP_Null"
          unfolding tk if_P[OF True] by (rule decode_ptr_encode_ptr[OF venc])
        then show ?thesis using nfx by simp
      next
        case False
        from mem_read_Some_block[OF rd1] obtain b1 o1 where q1: "q1 = MP_Addr b1 o1" by blast
        have dp: "decode_ptr enc (take ?P bsd) = Some (MP_Addr b1 o1)"
          unfolding tk if_not_P[OF False] q1 by (rule decode_ptr_encode_ptr[OF venc])
        have nb: "b1 \<notin> reach_blocks genv enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
          using ap[unfolded place_apart_def ty v] fx q1 by simp
        have a1: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                    b1 \<notin> reach_blocks genv enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
          using nb reach_blocks_FixedArray_elem[OF fx, of elems _ _ genv enc mem elemTy sizes bs al] by blast
        from own1 fx have a2: "\<forall>idx1 v1 idx2 v2. fmlookup elems idx1 = Some v1 \<longrightarrow> fmlookup elems idx2 = Some v2
               \<longrightarrow> idx1 \<noteq> idx2 \<longrightarrow>
               reach_blocks genv enc mem elemTy v1 (slice (elem_offset ?esz sizes idx1) ?esz bs)
               \<inter> reach_blocks genv enc mem elemTy v2 (slice (elem_offset ?esz sizes idx2) ?esz bs) = {}"
          and a3: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                 val_owned genv enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
          by simp_all
        show ?thesis using nfx dp rd'[unfolded q1] a1 a2 a3 by simp
      qed
      have "place_apart mem (CoreTy_Array elemTy dims') ?v' bsd q" unfolding place_apart_def using nfx by blast
      then show ?thesis unfolding ty' v' using rdd repd ownd by blast
    next
      case nfx: False
      (* The data of a descriptor, as a fixed array: in the block of the
         data, which no element reaches. *)
      have fx: "dims_all_fixed dims'" using diff nfx by simp
      from spc diff nfx have place:
        "if dims_count dims' = 0 then q = q1
         else (\<exists>bsd. mem_read mem q1 (desc_size ?P (length dims)) = Some bsd
                  \<and> take ?P bsd = encode_ptr enc q)" by simp
      have sz: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF match fx])
      have cnt: "sizes_count sizes = dims_count dims'" unfolding sz by simp
      have gs': "gsz genv enc (CoreTy_Array elemTy dims') = ?esz * sizes_count sizes" using fx cnt by simp
      have gs: "gsz genv enc (CoreTy_Array elemTy dims) = desc_size ?P (length dims)" using nfx by simp
      from rep_val_Desc_E[OF rep1 nfx] obtain p where
        D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
           "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
           "length bs = desc_size ?P (length dims)" "desc_dims_ok enc sizes bs"
           "take ?P bs = encode_ptr enc p"
        and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
        and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                           (?esz * sizes_count sizes) data
                           \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                                rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
        by blast
      from step_place_sound_cast_data[OF venc rep1 rd1 nfx fx match place, of "allocatable_dims dims'"]
      obtain bsf where rdf: "mem_read mem q (gsz genv enc (CoreTy_Array elemTy dims')) = Some bsf"
        and repf: "rep_val genv enc hmap mem (CoreTy_Array elemTy dims') ?v' bsf" by blast
      have "val_owned genv enc mem (CoreTy_Array elemTy dims') ?v' bsf
            \<and> place_apart mem (CoreTy_Array elemTy dims') ?v' bsf q"
      proof (cases "sizes_count sizes = 0")
        case True
        have noel: "\<And>idx. fmlookup elems idx = None" by (rule no_elems_of_count_0[OF D(2) True])
        show ?thesis unfolding place_apart_def using fx noel by simp
      next
        case nz: False
        from place nz cnt obtain bsd where
          rdd: "mem_read mem q1 (desc_size ?P (length dims)) = Some bsd"
          and tk: "take ?P bsd = encode_ptr enc q" by auto
        have bsd: "bsd = bs" using rdd rd1 unfolding gs by simp
        from mem_read_Some_block[OF rdf] obtain b off where qa: "q = MP_Addr b off" by blast
        have dp: "decode_ptr enc (take ?P bs) = Some (MP_Addr b off)"
          unfolding tk[unfolded bsd qa] by (rule decode_ptr_encode_ptr[OF venc])
        note rdq = rdf[unfolded gs' qa]
        from own1 nfx dp nz rdq have
          a1: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                    b \<notin> reach_blocks genv enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bsf)"
          and a2: "\<forall>idx1 v1 idx2 v2. fmlookup elems idx1 = Some v1 \<longrightarrow> fmlookup elems idx2 = Some v2
               \<longrightarrow> idx1 \<noteq> idx2 \<longrightarrow>
               reach_blocks genv enc mem elemTy v1 (slice (elem_offset ?esz sizes idx1) ?esz bsf)
               \<inter> reach_blocks genv enc mem elemTy v2 (slice (elem_offset ?esz sizes idx2) ?esz bsf) = {}"
          and a3: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                 val_owned genv enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bsf)"
          by simp_all
        have o: "val_owned genv enc mem (CoreTy_Array elemTy dims') ?v' bsf" using fx a2 a3 by simp
        have "b \<notin> reach_blocks genv enc mem (CoreTy_Array elemTy dims') ?v' bsf" using fx a1 by auto
        then have "place_apart mem (CoreTy_Array elemTy dims') ?v' bsf q" unfolding place_apart_def qa by simp
        with o show ?thesis by blast
      qed
      then show ?thesis unfolding ty' v' using rdf repf by blast
    qed
  qed
next
  case False
  from sp[unfolded step_place_other[OF False]] obtain bs1 ty1 bs' l where
    rd1: "mem_read mem q1 (gsz genv enc ty) = Some bs1"
    and st0: "path_step genv enc mem ty bs1 s = Some (ty1, bs', l)" and q: "q = loc_ptr q1 l" by blast
  have bs1: "bs1 = bs" using rd1 rd by simp
  note st = st0[unfolded bs1]
  have ty1: "ty1 = ty'" using path_step_type[OF st, of "[]"] t1 by simp
  note st' = st[unfolded ty1]
  have r1: "mem_read mem q (gsz genv enc ty') = Some bs'"
    unfolding q by (rule path_step_read[OF venc rep rd st' sg])
  have r2: "rep_val genv enc hmap mem ty' v' bs'" by (rule path_step_rep[OF venc rep st' sg])
  have r3: "val_owned genv enc mem ty' v' bs'" by (rule val_owned_step[OF venc rep own st' sg])
  have sub: "reach_blocks genv enc mem ty' v' bs' \<subseteq> reach_blocks genv enc mem ty v bs"
    by (rule path_step_reach[OF venc rep st' sg])
  have r4: "place_apart mem ty' v' bs' q"
  proof (cases l)
    case (PL_Here o1)
    (* A component inside the bytes of a value that is not a descriptor. *)
    have nd: "\<not> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims)"
    proof
      assume "\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims"
      then obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims" by blast
      from st' PL_Here nf False show False unfolding ty by (cases s) (auto split: option.splits if_splits)
    qed
    with ap have nb: "\<forall>b off. q1 = MP_Addr b off \<longrightarrow> b \<notin> reach_blocks genv enc mem ty v bs"
      unfolding place_apart_def by blast
    from mem_read_Some_block[OF rd] obtain b1 o0 where q1: "q1 = MP_Addr b1 o0" by blast
    have "q = MP_Addr b1 (o0 + o1)" unfolding q PL_Here q1 by simp
    with nb q1 sub show ?thesis unfolding place_apart_def by auto
  next
    case (PL_Mem p')
    (* An element of a descriptor: in the block of the data, which no
       element reaches. *)
    from st' PL_Mem obtain elemTy dims idx where ty: "ty = CoreTy_Array elemTy dims"
      and s: "s = LVPath_ArrayProj idx" and nf: "\<not> dims_all_fixed dims"
      by (cases ty; cases s) (auto split: option.splits if_splits)
    from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
    from sg[unfolded s v] have lk: "fmlookup elems idx = Some v'" by simp
    let ?esz = "gsz genv enc elemTy"
    from rep_val_Desc_E[OF rep[unfolded ty v] nf] obtain p where
      D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
         "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
         "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
         "take (enc_ptr_size enc) bs = encode_ptr enc p"
      and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
      and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                         (?esz * sizes_count sizes) data
                         \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                              rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
      by blast
    have inb: "index_in_bounds sizes idx"
      using lk D(2) by (metis fmdomI fset_of_list_elem in_all_indices_iff)
    have cnt: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF inb] by simp
    have ptr: "desc_ptr enc bs = Some p" by (rule desc_ptr_of_take[OF venc D(8)])
    have szs: "desc_sizes enc (length dims) bs = Some sizes"
      using desc_sizes_of_dims_ok[OF venc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
    from st' have ty1e: "ty' = elemTy"
      and rde: "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz = Some bs'"
      and le: "l = PL_Mem (ptr_off p (elem_offset ?esz sizes idx))"
      unfolding s ty using nf ptr szs inb by (auto split: option.splits if_splits)
    from nonempty[OF cnt] obtain data where
      reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data" by blast
    have rdd: "mem_read mem p (?esz * sizes_count sizes) = Some data" using reg by (simp add: data_region_ok_def)
    from mem_read_sub[OF rdd elem_offset_bound[OF inb]] rde
    have bse: "bs' = slice (elem_offset ?esz sizes idx) ?esz data" by simp
    from rdd obtain blk off where p: "p = MP_Addr blk off" by (cases p) (auto simp: mem_read_def)
    have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk off)"
      unfolding D(8) p by (rule decode_ptr_encode_ptr[OF venc])
    from own[unfolded ty v] nf dec cnt rdd[unfolded p] lk
    have "blk \<notin> reach_blocks genv enc mem elemTy v' (slice (elem_offset ?esz sizes idx) ?esz data)" by simp
    moreover have "q = MP_Addr blk (off + elem_offset ?esz sizes idx)" unfolding q le p by simp
    ultimately show ?thesis unfolding place_apart_def ty1e bse by simp
  qed
  show ?thesis using r1 r2 r3 r4 by blast
qed

lemma place_of_owned_gen:
  assumes "rep_val genv enc hmap mem ty v bs" and "mem_read mem q0 (gsz genv enc ty) = Some bs"
    and "val_owned genv enc mem ty v bs" and "place_apart mem ty v bs q0"
    and "place_of G genv enc mem ty q0 path q1" and "get_value_at_path v path = Inr v1"
  shows "\<exists>ty1 bs1. type_at_path genv ty path = Some ty1 \<and> mem_read mem q1 (gsz genv enc ty1) = Some bs1
                   \<and> val_owned genv enc mem ty1 v1 bs1"
  using assms
proof (induction path arbitrary: ty q0 v bs)
  case Nil
  from Nil.prems(5,6) have e: "q1 = q0" "v1 = v" by simp_all
  show ?case unfolding e using Nil.prems(2,3) by simp
next
  case (Cons s rest)
  from Cons.prems(5) obtain qa tya where sp: "step_place G genv enc mem ty q0 s qa"
    and t1: "type_at_path genv ty [s] = Some tya"
    and po: "place_of G genv enc mem tya qa rest q1" by auto
  from Cons.prems(6) obtain va where sg: "step_get v s = Some va"
    and g: "get_value_at_path va rest = Inr v1"
    by (auto simp: get_value_at_path_Cons)
  from step_place_owned[OF Cons.prems(1,2,3,4) sp t1 sg] obtain bsa where
    rda: "mem_read mem qa (gsz genv enc tya) = Some bsa" and repa: "rep_val genv enc hmap mem tya va bsa"
    and owna: "val_owned genv enc mem tya va bsa" and apa: "place_apart mem tya va bsa qa" by blast
  from Cons.IH[OF repa rda owna apa po g] obtain ty1 bs1 where
    tp: "type_at_path genv tya rest = Some ty1"
    and rd: "mem_read mem q1 (gsz genv enc ty1) = Some bs1"
    and own: "val_owned genv enc mem ty1 v1 bs1" by blast
  have "type_at_path genv ty (s # rest) = Some ty1"
    unfolding type_at_path_Cons1_Some[OF t1] by (rule tp)
  then show ?case using rd own by blast
qed

(* The value at a place in an owned value, whose block the value does not
   reach, is owned (the place may be the descriptor of a view: an array
   cast). *)
lemma place_of_owned:
  assumes rep: "rep_val genv enc hmap mem ty v bs" and rd: "mem_read mem q0 (gsz genv enc ty) = Some bs"
    and own: "val_owned genv enc mem ty v bs"
    and nb: "\<And>b off. q0 = MP_Addr b off \<Longrightarrow> b \<notin> reach_blocks genv enc mem ty v bs"
    and po: "place_of G genv enc mem ty q0 path q1" and gv: "get_value_at_path v path = Inr v1"
    and tp: "type_at_path genv ty path = Some ty1" and rdq: "mem_read mem q1 (gsz genv enc ty1) = Some bs1"
  shows "val_owned genv enc mem ty1 v1 bs1"
proof -
  have ap: "place_apart mem ty v bs q0" unfolding place_apart_def using nb by blast
  from place_of_owned_gen[OF rep rd own ap po gv] tp rdq show ?thesis by auto
qed


section \<open>A view under a write\<close>

(* The value of a target of type T[] is a view of data that the cell owns.
   A write that is apart from the data range and in no block that the
   elements reach leaves what the view reaches as it was. The elements do
   not reach the block of the data (ownership), so the write may be in that
   block, outside the data range. *)
lemma desc_apart_write:
  assumes rep: "rep_val genv enc hmap mem (CoreTy_Array elemTy dims) v bs" and nf: "\<not> dims_all_fixed dims"
    and inc: "\<not> is_complete_type (CoreTy_Array elemTy dims)"
    and own: "val_owned genv enc mem (CoreTy_Array elemTy dims) v bs"
    and wr: "mem_write mem (MP_Addr b off) new = Some mem'"
    and dj: "ptr_regions_disjoint (wr_range (CoreTy_Array elemTy dims) q0 bs) (MP_Addr b off, length new)"
    and nb: "b \<notin> wr_reach mem (CoreTy_Array elemTy dims) v bs"
  shows "reach_blocks genv enc mem' (CoreTy_Array elemTy dims) v bs
         = reach_blocks genv enc mem (CoreTy_Array elemTy dims) v bs"
proof -
  let ?esz = "gsz genv enc elemTy" and ?P = "enc_ptr_size enc"
  from rep obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) simp_all
  note rep1 = rep[unfolded v]
  from rep_val_Desc_E[OF rep1 nf] obtain p where
    D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
       "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
       "length bs = desc_size ?P (length dims)" "desc_dims_ok enc sizes bs"
       "take ?P bs = encode_ptr enc p"
    and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
    and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                       (?esz * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
    by blast
  have dp: "decode_ptr enc (take ?P bs) = Some p" unfolding D(8) by (rule decode_ptr_encode_ptr[OF venc])
  have dptr: "desc_ptr enc bs = Some p" by (rule desc_ptr_of_take[OF venc D(8)])
  have dsz: "desc_sizes enc (length dims) bs = Some sizes"
    using desc_sizes_of_dims_ok[OF venc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
  have wrg: "wr_range (CoreTy_Array elemTy dims) q0 bs = (p, ?esz * sizes_count sizes)"
    unfolding wr_range_def if_not_P[OF inc] using dptr dsz by simp
  have "ranges_agree mem mem' (reach_ranges genv enc mem (CoreTy_Array elemTy dims) v bs)"
  proof (rule mem_write_ranges_agree[OF wr])
    fix p' n assume pn: "(p', n) \<in> reach_ranges genv enc mem (CoreTy_Array elemTy dims) v bs"
    show "ptr_regions_disjoint (p', n) (MP_Addr b off, length new)"
    proof (cases p)
      case MP_Null
      with pn dp nf show ?thesis unfolding v by simp
    next
      case (MP_Addr blk o1)
      have nz: "sizes_count sizes \<noteq> 0" using empty MP_Addr by auto
      from nonempty[OF nz] obtain data where
        rdd: "mem_read mem (MP_Addr blk o1) (?esz * sizes_count sizes) = Some data"
        unfolding MP_Addr data_region_ok_def by blast
      from pn have "(p', n) = (MP_Addr blk o1, ?esz * sizes_count sizes)
          \<or> (\<exists>idx vi. fmlookup elems idx = Some vi
                \<and> (p', n) \<in> reach_ranges genv enc mem elemTy vi (slice (elem_offset ?esz sizes idx) ?esz data))"
        unfolding v using nf dp[unfolded MP_Addr] rdd by auto
      then show ?thesis
      proof
        assume "(p', n) = (MP_Addr blk o1, ?esz * sizes_count sizes)"
        then show ?thesis using dj unfolding wrg MP_Addr by simp
      next
        assume "\<exists>idx vi. fmlookup elems idx = Some vi
                \<and> (p', n) \<in> reach_ranges genv enc mem elemTy vi (slice (elem_offset ?esz sizes idx) ?esz data)"
        then obtain idx vi where lk: "fmlookup elems idx = Some vi"
          and inr: "(p', n) \<in> reach_ranges genv enc mem elemTy vi (slice (elem_offset ?esz sizes idx) ?esz data)"
          by blast
        from reach_ranges_Addr[OF inr] obtain b2 o2 where p': "p' = MP_Addr b2 o2" by blast
        with inr have b2: "b2 \<in> reach_blocks genv enc mem elemTy vi (slice (elem_offset ?esz sizes idx) ?esz data)"
          unfolding reach_ranges_blocks by blast
        from own have "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                         blk \<notin> reach_blocks genv enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
          unfolding v using nf dp[unfolded MP_Addr] nz rdd by simp
        with lk b2 have ne: "b2 \<noteq> blk" by blast
        have "b2 \<in> reach_blocks genv enc mem (CoreTy_Array elemTy dims) v bs"
          unfolding v using reach_blocks_Desc_elem[OF venc nf D(8)[unfolded MP_Addr] rdd lk] b2 by blast
        with ne have "b2 \<in> wr_reach mem (CoreTy_Array elemTy dims) v bs"
          unfolding wr_reach_def if_not_P[OF inc] using dptr MP_Addr by simp
        with nb have "b2 \<noteq> b" by blast
        then show ?thesis unfolding p' ptr_regions_disjoint_def by simp
      qed
    qed
  qed
  from rep_val_ranges_frame(3)[OF venc rep this] show ?thesis .
qed

end

end
