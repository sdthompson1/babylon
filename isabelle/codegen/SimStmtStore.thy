theory SimStmtStore
  imports SimStmtRel
begin

(* ========================================================================== *)
(* The simulation of statements: a store through a writable location          *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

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

(* The update of a sub-value in memory: the bytes bs1 at q1 represent v1,
   which is owned, and the bytes bs' of a value that reaches no block are
   written at the location of a path without casts. Then the bytes at q1
   represent the updated value, which is owned and reaches no more than v1
   did. *)
lemma sub_update:
  assumes rd: "mem_read mem q1 (gsz genv enc ty1) = Some bs1"
    and rep: "rep_val genv enc hmap mem ty1 v1 bs1"
    and own: "val_owned genv enc mem ty1 v1 bs1"
    and q1: "q1 = MP_Addr b1 off1" and nb: "b1 \<notin> reach_blocks genv enc mem ty1 v1 bs1"
    and nc: "no_cast rest"
    and upd: "update_value_at_path v1 rest v' = Inr w1"
    and pl: "path_loc genv enc mem ty1 bs1 rest = Some (ty', bs0, l)"
    and rep': "rep_val genv enc hmap mem ty' v' bs'"
    and re': "reach_blocks genv enc mem ty' v' bs' = {}"
    and wr: "mem_write mem (loc_ptr q1 l) bs' = Some mem'"
  shows "\<exists>bs1''. mem_read mem' q1 (gsz genv enc ty1) = Some bs1''
           \<and> rep_val genv enc hmap mem' ty1 w1 bs1''
           \<and> reach_blocks genv enc mem' ty1 w1 bs1'' \<subseteq> reach_blocks genv enc mem ty1 v1 bs1
           \<and> val_owned genv enc mem' ty1 w1 bs1''"
proof -
  from update_value_at_path_get[OF upd] obtain vold where gv: "get_value_at_path v1 rest = Inr vold" by blast
  have len1: "length bs1 = gsz genv enc ty1" by (rule rep_val_length[OF venc rep])
  have len': "length bs' = gsz genv enc ty'" by (rule rep_val_length[OF venc rep'])
  have ag0: "blocks_agree mem mem' (reach_blocks genv enc mem ty' v' bs')"
    unfolding re' blocks_agree_def by simp
  have rep'': "rep_val genv enc hmap mem' ty' v' bs'" by (rule rep_val_frame[OF venc rep' ag0])
  have re'': "reach_blocks genv enc mem' ty' v' bs' = {}" using reach_blocks_agree[OF ag0] re' by simp
  have casts: "path_casts_ok genv enc mem ty1 bs1 rest" by (rule path_casts_ok_no_cast[OF nc])
  have "\<exists>bs1''. mem_read mem' q1 (gsz genv enc ty1) = Some bs1''
          \<and> update_at genv enc mem mem' ty1 v1 bs1 ty' vold bs0 l bs' bs1''"
  proof (cases l)
    case (PL_Here o2)
    from path_loc_Here[OF venc rep pl[unfolded PL_Here] gv]
    have le: "o2 + gsz genv enc ty' \<le> length bs1" by blast
    from wr PL_Here have wr1: "mem_write mem (ptr_off q1 o2) bs' = Some mem'" by simp
    from wr1 q1 have wr2: "mem_write mem (MP_Addr b1 (off1 + o2)) bs' = Some mem'" by simp
    have "blocks_agree mem mem' (reach_blocks genv enc mem ty1 v1 bs1 - reach_blocks genv enc mem ty' vold bs0)"
      by (rule mem_write_agree_other[OF wr2]) (use nb in blast)
    moreover have "mem_read mem' q1 (gsz genv enc ty1) = Some (splice o2 bs' bs1)"
      by (rule mem_read_after_write_sub[OF rd _ wr1]) (use le len1 len' in simp)
    ultimately show ?thesis unfolding update_at_def PL_Here by simp
  next
    case (PL_Mem q')
    from path_loc_Mem_reach[OF venc rep pl[unfolded PL_Mem] gv] obtain blk ofs where
      q': "q' = MP_Addr blk ofs" and blk: "blk \<in> reach_blocks genv enc mem ty1 v1 bs1" by blast
    from wr PL_Mem q' have wr2: "mem_write mem (MP_Addr blk ofs) bs' = Some mem'" by simp
    from blk nb have ne: "b1 \<noteq> blk" by blast
    have "mem_read mem' q1 (gsz genv enc ty1) = Some bs1"
      unfolding q1 using mem_read_write_other_block[OF wr2 ne] rd q1 by simp
    then show ?thesis unfolding update_at_def PL_Mem using q' wr2 by simp
  qed
  then obtain bs1'' where rd'': "mem_read mem' q1 (gsz genv enc ty1) = Some bs1''"
    and ua: "update_at genv enc mem mem' ty1 v1 bs1 ty' vold bs0 l bs' bs1''" by blast
  have r: "rep_val genv enc hmap mem' ty1 w1 bs1''"
    by (rule path_update_sound[OF venc rep own pl casts gv upd rep'' ua])
  note u = path_update_unalloc[OF venc rep own pl casts gv upd rep'' ua re'']
  show ?thesis using rd'' r u by blast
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
  have wrange: "wr_range ty q bs = (q, gsz genv enc ty)" using cty by (simp add: wr_range_def)
  have wreach: "wr_reach (MS_Mem ms1) ty v bs = reach_blocks genv enc (MS_Mem ms1) ty v bs"
    using cty by (simp add: wr_reach_def)
  have "range_in (q, gsz genv enc ty) (frame_R fm st ms1) (frame_X fm st ms1)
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
    from pc c1 have pc': "piece fm st ms1 (WT_Target adr p q0)
                          = Some ((MP_Addr b0 off0, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms1) ty1 v1 bs1)"
      by (simp add: wr_range_def wr_reach_def q0)
    note R = frame_R_I[OF tag pc'] and X = frame_X_I[OF tag pc']
    from s(4) q obtain b off where qa: "q = MP_Addr b off"
      and w: "(b = b0 \<and> off0 \<le> off \<and> off + gsz genv enc ty \<le> off0 + gsz genv enc ty1)
              \<or> b \<in> reach_blocks genv enc (MS_Mem ms1) ty1 v1 bs1" by auto
    show ?thesis using range_inI[OF qa w R X] s(3) X bs0 by blast
  qed
  then show "range_in (wr_range ty q bs) (frame_R fm st ms) (frame_X fm st ms \<union> new_blocks ms ms1)
             \<and> wr_reach (MS_Mem ms1) ty v bs \<subseteq> frame_X fm st ms \<union> new_blocks ms ms1"
    unfolding wrange wreach wrs range_in_def by auto
qed


section \<open>Sharing: a write under a const cell\<close>

(* The sharing clause is what keeps a cell that the frame cannot write: a
   write inside the frame's write set leaves the bytes of the cell, its
   representation, and what it reaches and reads as they were. The cell may
   be a view (a descriptor whose data pointer points into a block that the
   write set has ranges in): the ranges are compared as bytes. *)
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
  from cell_rep_bytes[OF cr] obtain bs where
    rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs" by blast
  have crg: "cell_ranges (MS_Mem ms) ty v r = reach_ranges genv enc (MS_Mem ms) ty v bs"
    using rd by (simp add: cell_ranges_def region_bytes_def)
  have crc: "cell_reach genv enc (MS_Mem ms) ty v r = reach_blocks genv enc (MS_Mem ms) ty v bs"
    using rd by (simp add: cell_reach_def region_bytes_def)
  from pr have p1: "\<And>rg. rg \<in> frame_R fm st ms \<Longrightarrow> ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg"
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
  show "cell_rep genv enc hmap m' ty v r"
    unfolding cell_rep_def region_bytes_def using w'(1,2) by blast
  show "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    unfolding crc using w'(1,4) by (simp add: cell_reach_def region_bytes_def)
  show "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
    unfolding crg using w'(1,3) by (simp add: cell_ranges_def region_bytes_def)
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


section \<open>A store\<close>

(* The setting of a store through a writable location: Core updates the
   cell adr at the path with v', which reaches no block, and MiniC writes
   the bytes bs' of v' at a place q of the path; st2 and ms2 are the states
   after. *)
context
  fixes cg :: CGEnv and fm :: FrameMap and st st2 :: "'w InterpState" and ms ms2 :: "'w MState"
    and adr :: nat and path :: "LValuePath list" and q :: MPtr and G :: "nat set"
    and ty' :: CoreType and v' w :: CoreValue and bs' :: "MByte list" and m' :: MMem
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and adr: "adr < length (IS_Store st)"
    and wl: "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
    and nc: "no_cast path"
    and pl: "lv_place G fm ms adr path q"
    and tp: "type_at_path genv (FM_Typing fm ! adr) path = Some ty'" and cty: "is_complete_type ty'"
    and upd: "update_value_at_path (IS_Store st ! adr) path v' = Inr w"
    and rep': "rep_val genv enc hmap (MS_Mem ms) ty' v' bs'"
    and re': "reach_blocks genv enc (MS_Mem ms) ty' v' bs' = {}"
    and wr: "mem_write (MS_Mem ms) q bs' = Some m'"
    and st2: "st2 = st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>"
    and ms2: "ms2 = ms \<lparr> MS_Mem := m' \<rparr>"
    and sm: "state_matches_env st2 (CG_TyEnv cg) (FM_Typing fm)"
begin

lemma fstore2:
  shows fstore2_store: "IS_Store st2 = (IS_Store st)[adr := w]" and fstore2_locals: "IS_Locals st2 = IS_Locals st"
    and fstore2_refs: "IS_Refs st2 = IS_Refs st" and fstore2_globals: "IS_Globals st2 = IS_Globals st"
    and fstore2_const: "IS_ConstLocals st2 = IS_ConstLocals st" and fstore2_tyargs: "IS_TyArgs st2 = IS_TyArgs st"
    and fstore2_ghost: "IS_Ghost st2 = IS_Ghost st" and fstore2_world: "IS_World st2 = IS_World st"
    and fstore2_mem: "MS_Mem ms2 = m'" and fstore2_stack: "MS_Stack ms2 = MS_Stack ms"
    and fstore2_mworld: "MS_World ms2 = MS_World ms"
    and fstore2_len: "length (IS_Store st2) = length (IS_Store st)"
    and fstore2_adr: "IS_Store st2 ! adr = w"
    and fstore2_nth: "\<And>c. c \<noteq> adr \<Longrightarrow> IS_Store st2 ! c = IS_Store st ! c"
  using adr by (simp_all add: st2 ms2)

(* The cell that is written is a mutable cell. *)
lemma fstore_mut: "adr \<in> FM_Mut fm"
  using wl fm_ownD(3) target_facts(3)[OF fr si] by blast

lemmas fstore_plain = mut_plain[OF fr_owned[OF fr] fstore_mut]
lemmas fstore_cT = mut_complete[OF fr_owned[OF fr] fstore_mut]

lemma fstore_len: "length bs' = gsz genv enc ty'"
  by (rule rep_val_length[OF venc rep'])

lemma fstore_next: "MM_Next m' = MM_Next (MS_Mem ms)"
  by (rule mem_write_next[OF wr])

(* The bytes of the cell, and the location of the path in them. *)
lemma fstore_loc:
  "\<exists>bsc bs0 l.
       mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc
     \<and> rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc
     \<and> val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc
     \<and> fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc
     \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
         = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc
     \<and> path_loc genv enc (MS_Mem ms) (FM_Typing fm ! adr) bsc path = Some (ty', bs0, l)
     \<and> q = loc_ptr (region_ptr (FM_Regions fm ! adr)) l"
proof -
  from mut_cell_bytes[OF fr fstore_mut] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and nbc: "fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    by (elim exE conjE)
  from pl have po: "place_of G genv enc (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q"
    by (simp add: lv_place_plain[OF fstore_plain])
  from update_value_at_path_get[OF upd] obtain vold where
    gv: "get_value_at_path (IS_Store st ! adr) path = Inr vold" by blast
  from place_path_loc[OF rdc repc nc gv po] obtain ty0 bs0 l where
    ploc0: "path_loc genv enc (MS_Mem ms) (FM_Typing fm ! adr) bsc path = Some (ty0, bs0, l)"
    and ql: "q = loc_ptr (region_ptr (FM_Regions fm ! adr)) l" by blast
  from path_loc_type[OF ploc0] tp have ty0: "ty0 = ty'" by simp
  show ?thesis using rdc repc ownc nbc crc ploc0[unfolded ty0] ql by (intro exI conjI)
qed

(* Where the write is: inside the region of the cell, or in a block that
   the cell reaches. *)
lemma fstore_q:
  assumes qa: "q = MP_Addr b off"
  shows "(b = fst (FM_Regions fm ! adr) \<and> snd (FM_Regions fm ! adr) \<le> off
            \<and> off + length bs' \<le> snd (FM_Regions fm ! adr) + gsz genv enc (FM_Typing fm ! adr))
         \<or> b \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"
proof -
  from fstore_loc obtain bsc bs0 l where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and nbc: "fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ploc: "path_loc genv enc (MS_Mem ms) (FM_Typing fm ! adr) bsc path = Some (ty', bs0, l)"
    and ql: "q = loc_ptr (region_ptr (FM_Regions fm ! adr)) l"
    by (elim exE conjE)
  from update_value_at_path_get[OF upd] obtain vold where
    gv: "get_value_at_path (IS_Store st ! adr) path = Inr vold" by blast
  have rp: "region_ptr (FM_Regions fm ! adr) = MP_Addr (fst (FM_Regions fm ! adr)) (snd (FM_Regions fm ! adr))"
    by (simp add: region_ptr_def)
  have e: "loc_ptr (region_ptr (FM_Regions fm ! adr)) l = MP_Addr b off" using ql qa by simp
  from path_loc_sub(4)[OF rdc repc ploc gv rp] e show ?thesis by (auto simp: crc fstore_len)
qed

(* The cell after the store. *)
lemma fstore_cell2:
  shows "cell_rep genv enc hmap m' (FM_Typing fm ! adr) w (FM_Regions fm ! adr)"
    and "cell_reach genv enc m' (FM_Typing fm ! adr) w (FM_Regions fm ! adr)
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"
    and "cell_owned genv enc m' (FM_Typing fm ! adr) w (FM_Regions fm ! adr)"
proof -
  from fstore_loc obtain bsc bs0 l where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and nbc: "fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ploc: "path_loc genv enc (MS_Mem ms) (FM_Typing fm ! adr) bsc path = Some (ty', bs0, l)"
    and ql: "q = loc_ptr (region_ptr (FM_Regions fm ! adr)) l"
    by (elim exE conjE)
  have rp: "region_ptr (FM_Regions fm ! adr) = MP_Addr (fst (FM_Regions fm ! adr)) (snd (FM_Regions fm ! adr))"
    by (simp add: region_ptr_def)
  from sub_update[OF rdc repc ownc rp nbc nc upd ploc rep' re' wr[unfolded ql]] obtain bsc2 where
    rdc2: "mem_read m' (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc2"
    and repc2: "rep_val genv enc hmap m' (FM_Typing fm ! adr) w bsc2"
    and rec2: "reach_blocks genv enc m' (FM_Typing fm ! adr) w bsc2
               \<subseteq> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ownc2: "val_owned genv enc m' (FM_Typing fm ! adr) w bsc2" by blast
  show "cell_rep genv enc hmap m' (FM_Typing fm ! adr) w (FM_Regions fm ! adr)"
    unfolding cell_rep_def region_bytes_def using rdc2 repc2 by blast
  show "cell_reach genv enc m' (FM_Typing fm ! adr) w (FM_Regions fm ! adr)
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"
    unfolding crc using rdc2 rec2 by (simp add: cell_reach_def region_bytes_def)
  show "cell_owned genv enc m' (FM_Typing fm ! adr) w (FM_Regions fm ! adr)"
    using rdc2 ownc2 rec2 nbc by (auto simp: cell_owned_def region_bytes_def)
qed

(* The target that is written, when the path extends the path of a target:
   it is a piece with a complete type, the write is inside its range or in
   a block that it reaches, and after the store the bytes at its place
   represent the updated value, which reaches no more. *)
lemma fstore_target:
  assumes t: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest"
  shows "\<exists>ty1 v1 bs1 b00 off00 wp bs1''.
           type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1 \<and> is_complete_type ty1
         \<and> get_value_at_path (IS_Store st ! adr) p0 = Inr v1
         \<and> mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1
         \<and> q00 = MP_Addr b00 off00
         \<and> piece fm st ms (WT_Target adr p0 q00)
             = Some ((MP_Addr b00 off00, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)
         \<and> (\<forall>b off. q = MP_Addr b off \<longrightarrow>
               (b = b00 \<and> off00 \<le> off \<and> off + length bs' \<le> off00 + gsz genv enc ty1)
               \<or> b \<in> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)
         \<and> get_value_at_path w p0 = Inr wp
         \<and> mem_read m' q00 (gsz genv enc ty1) = Some bs1''
         \<and> reach_blocks genv enc m' ty1 wp bs1'' \<subseteq> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
proof -
  from mut_cell_bytes[OF fr fstore_mut] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and nbc: "fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    by (elim exE conjE)
  from pl have po: "place_of G genv enc (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q"
    by (simp add: lv_place_plain[OF fstore_plain])
  from update_value_at_path_get[OF upd] obtain vold where
    gv: "get_value_at_path (IS_Store st ! adr) path = Inr vold" by blast
  note pop = target_facts(7)[OF fr si t]
  from target_facts(8)[OF fr si t] obtain ty1 v1 bs1 where
    tp1: "type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1"
    and cmp1: "is_complete_type ty1
                \<or> (\<exists>elemTy dims. ty1 = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
    and gp: "get_value_at_path (IS_Store st ! adr) p0 = Inr v1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and rep1: "rep_val genv enc hmap (MS_Mem ms) ty1 v1 bs1"
    and reach1: "reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1
                \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr) \<union> FM_Foot fm"
    and pc: "piece fm st ms (WT_Target adr p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    by (elim exE conjE)
  from nc pa have ncp: "no_cast p0" and ncr: "no_cast rest" by (simp_all add: no_cast_append)
  have c1: "is_complete_type ty1" by (rule type_at_path_complete[OF fstore_cT tp1 ncp])
  from place_split[OF rdc repc nc[unfolded pa] gv[unfolded pa] po[unfolded pa] pop]
  obtain ty1' v1' bs1' ty0 bs0 l2 where
    a1: "type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1'"
    and a2: "get_value_at_path (IS_Store st ! adr) p0 = Inr v1'"
    and a3: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1') = Some bs1'"
    and a4: "rep_val genv enc hmap (MS_Mem ms) ty1' v1' bs1'"
    and a5: "reach_blocks genv enc (MS_Mem ms) ty1' v1' bs1'
             \<subseteq> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and a6: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc
             \<longrightarrow> val_owned genv enc (MS_Mem ms) ty1' v1' bs1'"
    and gr': "get_value_at_path v1' rest = Inr vold"
    and pl2': "path_loc genv enc (MS_Mem ms) ty1' bs1' rest = Some (ty0, bs0, l2)"
    and ql: "q = loc_ptr q00 l2" by (elim exE conjE)
  from a1 tp1 have e1: "ty1' = ty1" by simp
  from a2 gp have e2: "v1' = v1" by simp
  from a3 rd1 e1 have e3: "bs1' = bs1" by simp
  have own1: "val_owned genv enc (MS_Mem ms) ty1 v1 bs1" using a6 ownc e1 e2 e3 by simp
  from path_loc_type[OF pl2'] tp tp1 have ty0: "ty0 = ty'"
    by (simp add: pa type_at_path_append e1)
  note pl2 = pl2'[unfolded e1 e3 ty0] and gr = gr'[unfolded e2]
  from mem_read_Some_block[OF rd1] obtain b00 off00 where q00: "q00 = MP_Addr b00 off00" by blast
  note s = path_loc_sub[OF rd1 rep1 pl2 gr q00]
  have pc': "piece fm st ms (WT_Target adr p0 q00)
             = Some ((MP_Addr b00 off00, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
    using pc c1 by (simp add: wr_range_def wr_reach_def q00)
  have tag: "WT_Target adr p0 q00 \<in> wr_tags fm st" using t by simp
  (* The block of the target's place is not reached by its value. *)
  have nb1: "b00 \<notin> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
  proof -
    from si_pieces[OF si, unfolded pieces_ok_def, THEN conjunct1, rule_format, OF tag pc']
    have "\<not> ptr_in (frame_X fm st ms) (MP_Addr b00 off00)" by simp
    with frame_X_I[OF tag pc'] show ?thesis by auto
  qed
  from update_get_prefix[OF ncp upd[unfolded pa]] obtain vp wp where
    g1: "get_value_at_path (IS_Store st ! adr) p0 = Inr vp"
    and u1: "update_value_at_path vp rest v' = Inr wp"
    and g2: "get_value_at_path w p0 = Inr wp" by blast
  from g1 gp have vp: "vp = v1" by simp
  from sub_update[OF rd1 rep1 own1 q00 nb1 ncr u1[unfolded vp] pl2 rep' re' wr[unfolded ql]]
  obtain bs1'' where r2: "mem_read m' q00 (gsz genv enc ty1) = Some bs1''"
    and re2: "reach_blocks genv enc m' ty1 wp bs1'' \<subseteq> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
    by blast
  have wq: "\<forall>b off. q = MP_Addr b off \<longrightarrow>
               (b = b00 \<and> off00 \<le> off \<and> off + length bs' \<le> off00 + gsz genv enc ty1)
               \<or> b \<in> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
    using s(4) ql by (auto simp: fstore_len)
  show ?thesis using tp1 c1 gp rd1 q00 pc' wq g2 r2 re2 by (intro exI conjI)
qed

(* The piece that is written: the write is inside its range or in a block
   that it reaches. *)
lemma fstore_written:
  assumes qa: "q = MP_Addr b off"
  shows "\<exists>t0 b0 off0 n0 X0. t0 \<in> wr_tags fm st \<and> piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)
           \<and> ((b = b0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + n0) \<or> b \<in> X0)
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
  show ?thesis
    by (rule exI[of _ "WT_Cell adr"], rule exI[of _ "fst (FM_Regions fm ! adr)"],
        rule exI[of _ "snd (FM_Regions fm ! adr)"], rule exI[of _ "gsz genv enc (FM_Typing fm ! adr)"],
        rule exI[of _ "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"])
       (use tag pc fstore_q[OF qa] own in blast)
next
  assume "\<exists>p0 q00 rest. (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest"
  then obtain p0 q00 rest where t: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest" by blast
  from fstore_target[OF t pa] obtain ty1 v1 bs1 b00 off00 wp bs1'' where
    tp1: "type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1" and c1: "is_complete_type ty1"
    and gp: "get_value_at_path (IS_Store st ! adr) p0 = Inr v1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and q00: "q00 = MP_Addr b00 off00"
    and pc: "piece fm st ms (WT_Target adr p0 q00)
             = Some ((MP_Addr b00 off00, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
    and wq: "\<forall>b off. q = MP_Addr b off \<longrightarrow>
               (b = b00 \<and> off00 \<le> off \<and> off + length bs' \<le> off00 + gsz genv enc ty1)
               \<or> b \<in> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
    and g2: "get_value_at_path w p0 = Inr wp"
    and r2: "mem_read m' q00 (gsz genv enc ty1) = Some bs1''"
    and re2: "reach_blocks genv enc m' ty1 wp bs1'' \<subseteq> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
    by (elim exE conjE)
  have tag: "WT_Target adr p0 q00 \<in> wr_tags fm st" using t by simp
  note w = wq[rule_format, OF qa]
  show ?thesis
    by (rule exI[of _ "WT_Target adr p0 q00"], rule exI[of _ b00], rule exI[of _ off00],
        rule exI[of _ "gsz genv enc ty1"], rule exI[of _ "reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"])
       (use tag pc w t pa in blast)
qed

(* The write is inside the write set, so the frame clause holds. *)
lemma fstore_ri:
  assumes qa: "q = MP_Addr b off"
  shows "range_in (MP_Addr b off, length bs') (frame_R fm st ms) (frame_X fm st ms)"
proof -
  from fstore_written[OF qa] obtain t0 b0 off0 n0 X0 where tag: "t0 \<in> wr_tags fm st"
    and pc: "piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)"
    and w: "(b = b0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + n0) \<or> b \<in> X0"
    and kind: "(t0 = WT_Cell adr \<and> adr \<in> fm_own fm st)
              \<or> (\<exists>p0 q00 rest. t0 = WT_Target adr p0 q00 \<and> (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest)"
    by (elim exE conjE)
  show ?thesis by (rule range_inI[OF refl w frame_R_I[OF tag pc] frame_X_I[OF tag pc]])
qed

lemma fstore_ef: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
proof -
  from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
  show ?thesis unfolding ms2
    by (rule ext_frame_write[OF ext_frame_refl fr_mem_wf[OF fr] wr[unfolded qa] disjI1[OF fstore_ri[OF qa]]])
qed

lemma fstore_ef_ret: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
  by (rule ext_frame_mono[OF fstore_ef]) simp_all

(* So what the frame's variables say holds after the store. *)
lemma fstore_aux0: "aux_rel cg fm st ms ms2"
  by (rule aux_stableD(1)[OF si fstore_ef_ret])

(* Another mutable cell is apart from the write. *)
lemma fstore_mut_other:
  assumes c: "c \<in> FM_Mut fm" and ne: "c \<noteq> adr"
  shows "cell_rep genv enc hmap m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    and "cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    and "cell_owned genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
proof -
  from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
  note wr' = wr[unfolded qa]
  from mut_cell_bytes[OF fr c] obtain bs where
    rd: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! c)) (gsz genv enc (FM_Typing fm ! c)) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    and own: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    and nb: "fst (FM_Regions fm ! c) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    and cr: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    by (elim exE conjE)
  note mo = fr_owned[OF fr, unfolded mut_owned_def, THEN conjunct2, rule_format]
  note pair1 = mo[OF c fstore_mut ne] and pair2 = mo[OF fstore_mut c ne[symmetric]]
  have dj: "ptr_regions_disjoint (region_ptr (FM_Regions fm ! c), gsz genv enc (FM_Typing fm ! c))
              (MP_Addr b off, length bs')"
    using fstore_q[OF qa] pair1 unfolding ptr_regions_disjoint_def region_ptr_def regions_disjoint_def by auto
  have nbb: "b \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    using fstore_q[OF qa] pair1 pair2 unfolding cr[symmetric] by auto
  note a = apart_write[OF rd rep wr' dj nbb]
  show "cell_rep genv enc hmap m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    unfolding cell_rep_def region_bytes_def using a(1,2) by blast
  show "cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using a(1,4) rd by (simp add: cell_reach_def region_bytes_def)
  show "cell_owned genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using a(1,4,5) own nb by (simp add: cell_owned_def region_bytes_def)
qed

(* A protected cell is apart from the write (the sharing clause). *)
lemma fstore_prot:
  assumes pr: "prot_ok fm st ms ty v r" and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
  shows "cell_rep genv enc hmap m' ty v r"
    and "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    and "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
proof -
  from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
  note p = prot_write[OF pr cr wr[unfolded qa] fstore_ri[OF qa]]
  show "cell_rep genv enc hmap m' ty v r" by (rule p(1))
  show "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r" by (rule p(2))
  show "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r" by (rule p(3))
qed

lemma fstore_const:
  assumes c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
  shows "prot_ok fm st ms (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    and "cell_rep genv enc hmap (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    and "cell_rep genv enc hmap m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    and "cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
proof -
  show pr: "prot_ok fm st ms (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using si_share[OF si] c nm al unfolding share_ok_def by blast
  show cr: "cell_rep genv enc hmap (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    by (rule cells_rep_cell[OF fr_cells[OF fr] c al])
  show "cell_rep genv enc hmap m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    by (rule fstore_prot(1)[OF pr cr])
  show "cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    by (rule fstore_prot(2)[OF pr cr])
qed

lemma fstore_global:
  assumes g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
  shows "prot_ok fm st ms ty v (FM_GRegion fm g)"
    and "cell_rep genv enc hmap (MS_Mem ms) ty v (FM_GRegion fm g)"
    and "cell_rep genv enc hmap m' ty v (FM_GRegion fm g)"
    and "cell_reach genv enc m' ty v (FM_GRegion fm g) = cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g)"
proof -
  show pr: "prot_ok fm st ms ty v (FM_GRegion fm g)"
    using si_share[OF si] g ty unfolding share_ok_def by blast
  show cr: "cell_rep genv enc hmap (MS_Mem ms) ty v (FM_GRegion fm g)"
    using fr_globals[OF fr] g ty unfolding globals_rep_def by fastforce
  show "cell_rep genv enc hmap m' ty v (FM_GRegion fm g)" by (rule fstore_prot(1)[OF pr cr])
  show "cell_reach genv enc m' ty v (FM_GRegion fm g) = cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g)"
    by (rule fstore_prot(2)[OF pr cr])
qed

(* Every cell with bytes of its own is represented after the store, and
   reaches no more than before. *)
lemma fstore_cell_any:
  assumes c: "c < length (IS_Store st)" and al: "FM_Alias fm c = None"
  shows "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
proof -
  consider "c = adr" | "c \<noteq> adr" "c \<in> FM_Mut fm" | "c \<noteq> adr" "c \<notin> FM_Mut fm" by blast
  then have "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
      \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
  proof cases
    case 1
    show ?thesis unfolding 1 fstore2_mem fstore2_adr using fstore_cell2(1,2) by blast
  next
    case 2
    show ?thesis unfolding fstore2_mem fstore2_nth[OF 2(1)] using fstore_mut_other(1,2)[OF 2(2,1)] by simp
  next
    case 3
    show ?thesis unfolding fstore2_mem fstore2_nth[OF 3(1)] using fstore_const(3,4)[OF c 3(2) al] by simp
  qed
  then show "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    by blast+
qed

(* A mutable cell owns what it reaches after the store. *)
lemma fstore_mut_any:
  assumes c: "c \<in> FM_Mut fm"
  shows "cell_owned genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
proof (cases "c = adr")
  case True
  show ?thesis unfolding True fstore2_mem fstore2_adr by (rule fstore_cell2(3))
next
  case False
  show ?thesis unfolding fstore2_mem fstore2_nth[OF False] by (rule fstore_mut_other(3)[OF c False])
qed
subsection \<open>The relation after the store\<close>

lemma fstore_cells_rep: "cells_rep fm st2 ms2"
proof -
  note cr = fr_cells[OF fr]
  have 1: "length (FM_Regions fm) = length (IS_Store st2)" using cells_rep_regions[OF cr] by (simp add: fstore2_len)
  have 2: "length (FM_Typing fm) = length (IS_Store st2)" using cells_rep_typing[OF cr] by (simp add: fstore2_len)
  have 3: "length (FM_Bound fm) = length (IS_Store st2)" using cells_rep_bound[OF cr] by (simp add: fstore2_len)
  have 4: "\<forall>a < length (IS_Store st2). FM_Alias fm a = None \<longrightarrow>
             cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)"
    unfolding fstore2_len using fstore_cell_any(1) by blast
  show ?thesis unfolding cells_rep_def using 1 2 3 4 by (intro conjI)
qed

lemma fstore_globals_rep: "globals_rep genv enc hmap (MS_Mem ms2) (IS_Globals st2) (FM_GRegion fm)"
  unfolding globals_rep_def fstore2_globals fstore2_mem
proof (intro allI impI)
  fix g v assume g: "fmlookup (IS_Globals st) g = Some v"
  from fr_globals[OF fr, unfolded globals_rep_def, rule_format, OF g] obtain ty where
    lk: "fmlookup (TE_GlobalVars genv) g = Some ty" by blast
  show "\<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty \<and> cell_rep genv enc hmap m' ty v (FM_GRegion fm g)"
    using lk fstore_global(3)[OF g lk] by blast
qed

lemma fstore_foot: "foot_ok fm st2 ms2"
proof -
  note fo = fr_foot[OF fr]
  have 1: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms2)}" using foot_ok_below[OF fo] by (simp add: fstore2_mem fstore_next)
  have 2: "\<forall>a < length (IS_Store st2). FM_Alias fm a = None \<longrightarrow>
             fst (FM_Regions fm ! a) \<in> FM_Foot fm
             \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm"
    unfolding fstore2_len
  proof (intro allI impI)
    fix a assume a: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    show "fst (FM_Regions fm ! a) \<in> FM_Foot fm
          \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm"
      using foot_ok_cell[OF fo a al] foot_ok_cell_reach[OF fo a al] fstore_cell_any(2)[OF a al] by blast
  qed
  have 3: "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
             fst (FM_GRegion fm g) \<in> FM_Foot fm
             \<and> cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
    unfolding fstore2_globals fstore2_mem
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    show "fst (FM_GRegion fm g) \<in> FM_Foot fm \<and> cell_reach genv enc m' ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
      unfolding fstore_global(4)[OF g ty] using foot_ok_global[OF fo g ty] foot_ok_global_reach[OF fo g ty] by blast
  qed
  show ?thesis unfolding foot_ok_def using 1 2 3 by (intro conjI)
qed

lemma fstore_mut_owned: "mut_owned fm st2 ms2"
proof -
  note mo = fr_owned[OF fr]
  have 1: "\<forall>a \<in> FM_Mut fm. a < length (IS_Store st2)
        \<and> FM_Alias fm a = None \<and> is_complete_type (FM_Typing fm ! a)
        \<and> cell_owned genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
        \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Heap fm
        \<and> (\<forall>g v. fmlookup (IS_Globals st2) g = Some v \<longrightarrow>
              fst (FM_Regions fm ! a) \<noteq> fst (FM_GRegion fm g)
              \<and> fst (FM_GRegion fm g)
                  \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a))"
  proof
    fix a assume a: "a \<in> FM_Mut fm"
    note len = mut_len[OF mo a] and al = mut_plain[OF mo a]
    note sub = fstore_cell_any(2)[OF len al]
    note old = mo[unfolded mut_owned_def, THEN conjunct1, rule_format, OF a]
    have h1: "a < length (IS_Store st2)" using len by (simp add: fstore2_len)
    have h5: "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Heap fm"
      using sub mut_heap[OF mo a] by blast
    have h6: "\<forall>g v. fmlookup (IS_Globals st2) g = Some v \<longrightarrow>
              fst (FM_Regions fm ! a) \<noteq> fst (FM_GRegion fm g)
              \<and> fst (FM_GRegion fm g)
                  \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)"
      unfolding fstore2_globals using old sub by blast
    show "a < length (IS_Store st2)
        \<and> FM_Alias fm a = None \<and> is_complete_type (FM_Typing fm ! a)
        \<and> cell_owned genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
        \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Heap fm
        \<and> (\<forall>g v. fmlookup (IS_Globals st2) g = Some v \<longrightarrow>
              fst (FM_Regions fm ! a) \<noteq> fst (FM_GRegion fm g)
              \<and> fst (FM_GRegion fm g)
                  \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a))"
      using h1 al mut_complete[OF mo a] fstore_mut_any[OF a] h5 h6 by (intro conjI)
  qed
  have 2: "\<forall>a \<in> FM_Mut fm. \<forall>a' \<in> FM_Mut fm. a \<noteq> a' \<longrightarrow>
          regions_disjoint (FM_Regions fm ! a) (gsz genv enc (FM_Typing fm ! a))
                           (FM_Regions fm ! a') (gsz genv enc (FM_Typing fm ! a'))
          \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
            \<inter> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a') (IS_Store st2 ! a') (FM_Regions fm ! a') = {}
          \<and> fst (FM_Regions fm ! a)
              \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a') (IS_Store st2 ! a') (FM_Regions fm ! a')"
  proof (intro ballI impI)
    fix a a' assume a: "a \<in> FM_Mut fm" and a': "a' \<in> FM_Mut fm" and ne: "a \<noteq> a'"
    note old = mo[unfolded mut_owned_def, THEN conjunct2, rule_format, OF a a' ne]
    note sub = fstore_cell_any(2)[OF mut_len[OF mo a] mut_plain[OF mo a]]
      and sub' = fstore_cell_any(2)[OF mut_len[OF mo a'] mut_plain[OF mo a']]
    show "regions_disjoint (FM_Regions fm ! a) (gsz genv enc (FM_Typing fm ! a))
                           (FM_Regions fm ! a') (gsz genv enc (FM_Typing fm ! a'))
          \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
            \<inter> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a') (IS_Store st2 ! a') (FM_Regions fm ! a') = {}
          \<and> fst (FM_Regions fm ! a)
              \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a') (IS_Store st2 ! a') (FM_Regions fm ! a')"
      using old sub sub' by blast
  qed
  show ?thesis unfolding mut_owned_def using 1 2 by (intro conjI)
qed

(* The representations of the variables do not read the store. *)
lemma fstore_vars_eq: "vars_rel cg fm st2 msx = vars_rel cg fm st msx"
  by (rule vars_rel_cong) (simp_all add: st2)

lemma fstore_sizes_eq: "sizes_rel cg fm st2 msx = sizes_rel cg fm st msx"
  by (rule sizes_rel_cong) (simp add: st2)

lemma fstore_vars: "vars_rel cg fm st2 ms2"
  unfolding fstore_vars_eq by (rule ar_vars[OF fstore_aux0])

lemma fstore_sizes: "sizes_rel cg fm st2 ms2"
  unfolding fstore_sizes_eq by (rule ar_sizes[OF fstore_aux0])

lemma fstore_heap: "heap_ok fm st2 ms2"
proof -
  note ho = fr_heap[OF fr]
  have 1: "FM_Heap fm \<subseteq> {..<MM_Next (MS_Mem ms2)}" using heap_ok_below[OF ho] by (simp add: fstore2_mem fstore_next)
  have 2: "\<forall>a < length (IS_Store st2). FM_Bound fm ! a \<le> MM_Next (MS_Mem ms2)
          \<and> (FM_Alias fm a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a})"
    unfolding fstore2_len
  proof (intro allI impI)
    fix a assume a: "a < length (IS_Store st)"
    have b: "FM_Bound fm ! a \<le> MM_Next (MS_Mem ms2)" using heap_ok_bound[OF ho a] by (simp add: fstore2_mem fstore_next)
    have c: "FM_Alias fm a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a}"
      using heap_ok_cell[OF ho a] fstore_cell_any(2)[OF a] by blast
    show "FM_Bound fm ! a \<le> MM_Next (MS_Mem ms2)
          \<and> (FM_Alias fm a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a})"
      using b c by (intro conjI)
  qed
  have 3: "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          fst (FM_GRegion fm g) < FM_Base fm
          \<and> cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm g) \<subseteq> {..<FM_Base fm}"
    unfolding fstore2_globals fstore2_mem
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    show "fst (FM_GRegion fm g) < FM_Base fm \<and> cell_reach genv enc m' ty v (FM_GRegion fm g) \<subseteq> {..<FM_Base fm}"
      unfolding fstore_global(4)[OF g ty] using heap_ok_global[OF ho g ty] heap_ok_global_reach[OF ho g ty] by blast
  qed
  show ?thesis unfolding heap_ok_def using 1 2 3 by (intro conjI)
qed

(* An alias cell and its base are not mutable cells: they are not written. *)
lemma fstore_alias: "alias_ok fm st2"
  unfolding alias_ok_def fstore2_len fstore2_globals
proof (intro allI impI)
  fix a r ty p assume a: "a < length (IS_Store st)" and al: "FM_Alias fm a = Some (r, ty, p)"
  have ne: "a \<noteq> adr" using al fstore_plain by auto
  from fr_alias[OF fr, unfolded alias_ok_def, rule_format, OF a al]
  obtain v0 where tpa: "type_at_path genv ty p = Some (FM_Typing fm ! a)"
    and g0: "get_value_at_path v0 p = Inr (IS_Store st ! a)"
    and dd: "(\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> r = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fm g)" by blast
  have dd': "(\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> r = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st2 ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fm g)"
    using dd
  proof
    assume "\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> r = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st ! c"
    then obtain c where c: "c < a" "FM_Alias fm c = None" "c \<notin> FM_Mut fm" "r = FM_Regions fm ! c"
      "ty = FM_Typing fm ! c" and v0: "v0 = IS_Store st ! c" by blast
    from c(3) fstore_mut have "c \<noteq> adr" by blast
    then have "v0 = IS_Store st2 ! c" using v0 by (simp add: fstore2_nth)
    with c show ?thesis by blast
  next
    assume "\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fm g"
    then show ?thesis by blast
  qed
  show "type_at_path genv ty p = Some (FM_Typing fm ! a)
        \<and> (\<exists>v0. get_value_at_path v0 p = Inr (IS_Store st2 ! a)
             \<and> ((\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> r = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st2 ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fm g)))"
    unfolding fstore2_nth[OF ne] using tpa g0 dd' by blast
qed

lemma fstore_frame_rel: "frame_rel cg fm st2 ms2"
proof -
  have mode: "IS_Ghost st2 = NotGhost" using fr_mode[OF fr] by (simp add: fstore2_ghost)
  have tyc: "typesubst_complete (IS_TyArgs st2)" using fr_tyargs_complete[OF fr] by (simp add: fstore2_tyargs)
  have tymf: "\<forall>ty \<in> fmran' (IS_TyArgs st2). math_free ty" using fr_tyargs_math_free[OF fr] by (simp add: fstore2_tyargs)
  have world: "IS_World st2 = MS_World ms2" using fr_world[OF fr] by (simp add: fstore2_world fstore2_mworld)
  have wf: "mem_wf (MS_Mem ms2)" unfolding fstore2_mem by (rule mem_wf_write[OF fr_mem_wf[OF fr] wr])
  show ?thesis
    unfolding frame_rel_def
    using fr_wf[OF fr] fr_tables[OF fr] fr_notghost_fun[OF fr] sm mode tyc tymf world wf fstore_cells_rep
      fstore_globals_rep fstore_foot fstore_mut_owned fstore_vars fstore_sizes fr_ret[OF fr] fstore_heap fstore_alias
    by (intro conjI)
qed

subsection \<open>The pieces after the store\<close>

lemma fstore_own: "fm_own fm st2 = fm_own fm st"
  by (simp add: fm_own_def fstore2_len)

lemma fstore_tags: "wr_tags fm st2 = wr_tags fm st"
  by (simp add: wr_tags_def fstore_own)

(* A piece other than the written one is apart from the write. *)
lemma fstore_apart:
  assumes qa: "q = MP_Addr b off"
    and t0: "t0 \<in> wr_tags fm st" and pc0: "piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)"
    and w: "(b = b0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + n0) \<or> b \<in> X0"
    and t: "t \<in> wr_tags fm st" and ne: "t \<noteq> t0" and pc: "piece fm st ms t = Some (rg, X)"
  shows "ptr_regions_disjoint rg (MP_Addr b off, length bs')" and "b \<notin> X"
proof -
  note po = si_pieces[OF si, unfolded pieces_ok_def]
  from po[THEN conjunct2, rule_format, OF t t0 ne pc pc0]
  have dj0: "ptr_regions_disjoint rg (MP_Addr b0 off0, n0)" and XX: "X \<inter> X0 = {}" by blast+
  from po[THEN conjunct1, rule_format, OF t pc] have nin: "\<not> ptr_in (frame_X fm st ms) (fst rg)" by blast
  from po[THEN conjunct1, rule_format, OF t0 pc0] have nin0: "b0 \<notin> frame_X fm st ms" by simp
  note Xs = frame_X_I[OF t pc] and X0s = frame_X_I[OF t0 pc0]
  show "ptr_regions_disjoint rg (MP_Addr b off, length bs')"
    using w
  proof
    assume a: "b = b0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + n0"
    show ?thesis using ptr_regions_disjoint_sub[OF dj0, of off "length bs'"] a by blast
  next
    assume "b \<in> X0"
    with X0s have "b \<in> frame_X fm st ms" by blast
    with nin show ?thesis unfolding ptr_regions_disjoint_def by (cases "fst rg") auto
  qed
  show "b \<notin> X" using w nin0 Xs XX by blast
qed

(* The value at a target other than the written one is not changed. *)
lemma fstore_other_val:
  assumes t: "(a, p, q1) \<in> FM_Wr fm"
    and other: "a = adr \<Longrightarrow> \<exists>p0 q00 rest. (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest \<and> (p0, q00) \<noteq> (p, q1)"
  shows "get_value_at_path (IS_Store st2 ! a) p = get_value_at_path (IS_Store st ! a) p"
proof (cases "a = adr")
  case False
  then show ?thesis by (simp add: fstore2_nth)
next
  case True
  from other[OF True] obtain p0 q00 rest where t0: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest"
    and ne: "(p0, q00) \<noteq> (p, q1)" by blast
  have na: "\<not> lvalues_alias (adr, p0) (adr, p)"
    using si_targets[OF si, unfolded targets_ok_def, THEN conjunct2] t0 t[unfolded True] ne by blast
  note ext = lvalues_alias_extend[OF na, of rest]
  have "get_value_at_path w p = get_value_at_path (IS_Store st ! adr) p"
    by (rule update_get_other[OF nc upd ext(1)[folded pa] ext(2)[folded pa]])
  then show ?thesis unfolding True by (simp add: fstore2_adr)
qed

(* The path of every target is valid after the store. *)
lemma fstore_tgt_valid:
  assumes t: "(a, p, q1) \<in> FM_Wr fm"
  shows "\<exists>v. get_value_at_path (IS_Store st2 ! a) p = Inr v"
proof (cases "a = adr \<and> (\<exists>rest. path = p @ rest)")
  case True
  then obtain rest where a: "a = adr" and pa: "path = p @ rest" by blast
  from fstore_target[OF t[unfolded a] pa] obtain wp where "get_value_at_path w p = Inr wp" by blast
  then show ?thesis unfolding a by (simp add: fstore2_adr)
next
  case False
  have "get_value_at_path (IS_Store st2 ! a) p = get_value_at_path (IS_Store st ! a) p"
  proof (rule fstore_other_val[OF t])
    assume a: "a = adr"
    have "adr \<notin> fm_own fm st" using target_facts(1)[OF fr si t] a fm_ownD(1)[of adr fm st] by auto
    with wl obtain p0 q00 rest where "(adr, p0, q00) \<in> FM_Wr fm" and "path = p0 @ rest" by blast
    with False a show "\<exists>p0 q00 rest. (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest \<and> (p0, q00) \<noteq> (p, q1)"
      by blast
  qed
  with targets_okD(4)[OF si_targets[OF si] t] show ?thesis by auto
qed

(* The pieces after the store: every piece has the range it had, and
   reaches no more than it did. *)
lemma fstore_piece:
  assumes t: "t \<in> wr_tags fm st" and pc2: "piece fm st2 ms2 t = Some (rg, X2)"
  shows "\<exists>X. piece fm st ms t = Some (rg, X) \<and> X2 \<subseteq> X"
proof -
  from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
  note wr' = wr[unfolded qa]
  from fstore_written[OF qa] obtain t0 b0 off0 n0 X0 where t0: "t0 \<in> wr_tags fm st"
    and pc0: "piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)"
    and w: "(b = b0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + n0) \<or> b \<in> X0"
    and kind: "(t0 = WT_Cell adr \<and> adr \<in> fm_own fm st)
              \<or> (\<exists>p0 q00 rest. t0 = WT_Target adr p0 q00 \<and> (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest)"
    by (elim exE conjE)
  show ?thesis
  proof (cases t)
    case (WT_Cell c)
    from t WT_Cell have own: "c \<in> fm_own fm st" by simp
    note cm = fm_ownD(3)[OF own]
    have "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
          \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
      by (rule fstore_cell_any(2)[OF fm_ownD(2)[OF own] mut_plain[OF fr_owned[OF fr] cm]])
    with pc2 show ?thesis unfolding WT_Cell by auto
  next
    case (WT_Target a p q1)
    from t WT_Target have tg: "(a, p, q1) \<in> FM_Wr fm" by simp
    note tf = target_facts[OF fr si tg]
    from tf(8) obtain ty v bs where tyA: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
      and cmp: "is_complete_type ty
                \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
      and gva: "get_value_at_path (IS_Store st ! a) p = Inr v"
      and rd: "mem_read (MS_Mem ms) q1 (gsz genv enc ty) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs"
      and reach: "reach_blocks genv enc (MS_Mem ms) ty v bs
                \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<union> FM_Foot fm"
      and pc: "piece fm st ms (WT_Target a p q1) = Some (wr_range ty q1 bs, wr_reach (MS_Mem ms) ty v bs)"
      by (elim exE conjE)
    show ?thesis
    proof (cases "t = t0")
      case True
      (* The written target. *)
      from True WT_Target have t0e: "t0 = WT_Target a p q1" by simp
      with kind obtain rest where a: "a = adr" and pa: "path = p @ rest" by auto
      from fstore_target[OF tg[unfolded a] pa] obtain ty1 v1 bs1 b00 off00 wp bs1'' where
        tp1: "type_at_path genv (FM_Typing fm ! adr) p = Some ty1" and c1: "is_complete_type ty1"
        and gp: "get_value_at_path (IS_Store st ! adr) p = Inr v1"
        and rd1: "mem_read (MS_Mem ms) q1 (gsz genv enc ty1) = Some bs1"
        and q00: "q1 = MP_Addr b00 off00"
        and pc': "piece fm st ms (WT_Target adr p q1)
                 = Some ((MP_Addr b00 off00, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
        and wq: "\<forall>b off. q = MP_Addr b off \<longrightarrow>
                   (b = b00 \<and> off00 \<le> off \<and> off + length bs' \<le> off00 + gsz genv enc ty1)
                   \<or> b \<in> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
        and g2: "get_value_at_path w p = Inr wp"
        and r2: "mem_read m' q1 (gsz genv enc ty1) = Some bs1''"
        and re2: "reach_blocks genv enc m' ty1 wp bs1'' \<subseteq> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1"
        by (elim exE conjE)
      have "piece fm st2 ms2 (WT_Target adr p q1)
            = Some ((MP_Addr b00 off00, gsz genv enc ty1), reach_blocks genv enc m' ty1 wp bs1'')"
        using tp1 c1 g2 r2 q00 by (simp add: piece_def fstore2_adr fstore2_mem wr_range_def wr_reach_def)
      with pc2 pc' re2 show ?thesis unfolding WT_Target a by auto
    next
      case False
      note ap = fstore_apart[OF qa t0 pc0 w t False pc[folded WT_Target]]
      have other: "\<exists>p0 q00 rest. (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest \<and> (p0, q00) \<noteq> (p, q1)"
        if a: "a = adr"
      proof -
        have "adr \<notin> fm_own fm st" using tf(1) a fm_ownD(1)[of adr fm st] by auto
        with kind obtain p0 q00 rest where "t0 = WT_Target adr p0 q00" and "(adr, p0, q00) \<in> FM_Wr fm"
          and "path = p0 @ rest" by blast
        with False WT_Target a show ?thesis by blast
      qed
      have gv2: "get_value_at_path (IS_Store st2 ! a) p = Inr v"
        using fstore_other_val[OF tg other] gva by simp
      have same: "mem_read m' q1 (gsz genv enc ty) = Some bs
                  \<and> wr_reach m' ty v bs = wr_reach (MS_Mem ms) ty v bs"
      proof (cases "is_complete_type ty")
        case True
        have rgq: "wr_range ty q1 bs = (q1, gsz genv enc ty)"
          and xr: "wr_reach (MS_Mem ms) ty v bs = reach_blocks genv enc (MS_Mem ms) ty v bs"
          using True by (simp_all add: wr_range_def wr_reach_def)
        note a = apart_write[OF rd rep wr' ap(1)[unfolded rgq] ap(2)[unfolded xr]]
        show ?thesis using a(1,4) True by (simp add: wr_reach_def)
      next
        case inc: False
        with cmp obtain elemTy dims where ta: "ty = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims"
          by blast
        (* The descriptor is not written: what the variables say is stable. *)
        have rd2: "mem_read m' q1 (gsz genv enc ty) = Some bs"
          using ar_read[OF fstore_aux0 tg tyA inc] rd by (simp add: fstore2_mem)
        (* The view is owned: its elements do not reach the block of its data. *)
        have own: "val_owned genv enc (MS_Mem ms) ty v bs"
        proof -
          from mut_cell_bytes[OF fr tf(3)] obtain bsa where
            rda: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! a)) (gsz genv enc (FM_Typing fm ! a)) = Some bsa"
            and repa: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsa"
            and owna: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsa"
            and nba: "fst (FM_Regions fm ! a) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsa"
            and cra: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
                      = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bsa"
            by (elim exE conjE)
          show ?thesis
            by (rule place_of_owned[OF repa rda owna _ tf(7) gva tyA rd]) (use nba in \<open>simp add: region_ptr_def\<close>)
        qed
        have rb: "reach_blocks genv enc m' ty v bs = reach_blocks genv enc (MS_Mem ms) ty v bs"
          unfolding ta
          by (rule desc_apart_write[OF rep[unfolded ta] nf inc[unfolded ta] own[unfolded ta] wr'
                ap(1)[unfolded ta] ap(2)[unfolded ta]])
        have "wr_reach m' ty v bs = wr_reach (MS_Mem ms) ty v bs" unfolding wr_reach_def rb ..
        with rd2 show ?thesis by blast
      qed
      have "piece fm st2 ms2 (WT_Target a p q1) = Some (wr_range ty q1 bs, wr_reach (MS_Mem ms) ty v bs)"
        using tyA gv2 same by (simp add: piece_def fstore2_mem)
      with pc2 pc show ?thesis unfolding WT_Target by auto
    qed
  qed
qed

lemma fstore_R_sub: "frame_R fm st2 ms2 \<subseteq> frame_R fm st ms"
proof
  fix rg assume "rg \<in> frame_R fm st2 ms2"
  then obtain t X2 where t: "t \<in> wr_tags fm st2" and pc2: "piece fm st2 ms2 t = Some (rg, X2)"
    by (rule frame_R_E)
  note t' = t[unfolded fstore_tags]
  from fstore_piece[OF t' pc2] obtain X where pc: "piece fm st ms t = Some (rg, X)" by blast
  show "rg \<in> frame_R fm st ms" by (rule frame_R_I[OF t' pc])
qed

lemma fstore_X_sub: "frame_X fm st2 ms2 \<subseteq> frame_X fm st ms"
proof
  fix b assume "b \<in> frame_X fm st2 ms2"
  then obtain t rg X2 where t: "t \<in> wr_tags fm st2" and pc2: "piece fm st2 ms2 t = Some (rg, X2)" and b: "b \<in> X2"
    by (rule frame_X_E)
  note t' = t[unfolded fstore_tags]
  from fstore_piece[OF t' pc2] obtain X where pc: "piece fm st ms t = Some (rg, X)" and sub: "X2 \<subseteq> X" by blast
  show "b \<in> frame_X fm st ms" using frame_X_I[OF t' pc] sub b by blast
qed

(* The write set has not grown. *)
lemma fstore_wr_le:
  "wr_le ms (frame_R fm st2 ms2) (frame_X fm st2 ms2) (frame_R fm st ms) (frame_X fm st ms)"
  unfolding wr_le_def using fstore_R_sub fstore_X_sub by blast


subsection \<open>The statement invariant after the store\<close>

lemma fstore_env: "env_wr fm st2"
  using si_env[OF si] by (simp add: env_wr_def fstore_own fstore2_locals fstore2_refs fstore2_const)

lemma fstore_targets: "targets_ok fm st2"
proof -
  note tk = si_targets[OF si]
  have 1: "\<forall>(a, p, q) \<in> FM_Wr fm.
        a < FM_StoreBase fm \<and> a \<in> FM_Mut fm \<and> ptr_in {..<FM_Base fm} q
        \<and> (\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
              \<and> (is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy))
              \<and> get_value_at_path (IS_Store st2 ! a) p = Inr v)"
  proof (rule ballI)
    fix x assume x: "x \<in> FM_Wr fm"
    obtain a p q1 where xe: "x = (a, p, q1)" by (rule prod_cases3)
    note t = x[unfolded xe]
    from targets_okD(4)[OF tk t] obtain ty and v0 :: CoreValue where ty: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
      and cmp: "is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy)" by blast
    from fstore_tgt_valid[OF t] obtain v where gv: "get_value_at_path (IS_Store st2 ! a) p = Inr v" by blast
    have "\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
              \<and> (is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy))
              \<and> get_value_at_path (IS_Store st2 ! a) p = Inr v"
      using ty cmp gv by (intro exI conjI)
    with targets_okD(1,2,3)[OF tk t]
    show "case x of (a, p, q) \<Rightarrow>
        a < FM_StoreBase fm \<and> a \<in> FM_Mut fm \<and> ptr_in {..<FM_Base fm} q
        \<and> (\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
              \<and> (is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy))
              \<and> get_value_at_path (IS_Store st2 ! a) p = Inr v)"
      unfolding xe prod.case by (intro conjI)
  qed
  show ?thesis unfolding targets_ok_def using 1 tk[unfolded targets_ok_def, THEN conjunct2] by (intro conjI)
qed

lemma fstore_pieces: "pieces_ok fm st2 ms2"
proof -
  note po = si_pieces[OF si, unfolded pieces_ok_def]
  have 1: "\<forall>t \<in> wr_tags fm st. \<forall>rg X. piece fm st2 ms2 t = Some (rg, X) \<longrightarrow>
        X \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st2 ms2) (fst rg)"
  proof (intro ballI allI impI)
    fix t rg X2 assume t: "t \<in> wr_tags fm st" and pc2: "piece fm st2 ms2 t = Some (rg, X2)"
    from fstore_piece[OF t pc2] obtain X where pc: "piece fm st ms t = Some (rg, X)" and sub: "X2 \<subseteq> X" by blast
    from po[THEN conjunct1, rule_format, OF t pc]
    have "X \<subseteq> FM_Heap fm" and "\<not> ptr_in (frame_X fm st ms) (fst rg)" by blast+
    then show "X2 \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st2 ms2) (fst rg)"
      using sub ptr_in_mono[OF _ fstore_X_sub] by blast
  qed
  have 2: "\<forall>t1 \<in> wr_tags fm st. \<forall>t2 \<in> wr_tags fm st. t1 \<noteq> t2 \<longrightarrow>
          (\<forall>rg1 X1 rg2 X2. piece fm st2 ms2 t1 = Some (rg1, X1) \<longrightarrow> piece fm st2 ms2 t2 = Some (rg2, X2) \<longrightarrow>
             ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {})"
  proof (intro ballI allI impI)
    fix t1 t2 rg1 X1 rg2 X2
    assume t1: "t1 \<in> wr_tags fm st" and t2: "t2 \<in> wr_tags fm st" and ne: "t1 \<noteq> t2"
      and p1: "piece fm st2 ms2 t1 = Some (rg1, X1)" and p2: "piece fm st2 ms2 t2 = Some (rg2, X2)"
    from fstore_piece[OF t1 p1] obtain Y1 where q1: "piece fm st ms t1 = Some (rg1, Y1)" and s1: "X1 \<subseteq> Y1" by blast
    from fstore_piece[OF t2 p2] obtain Y2 where q2: "piece fm st ms t2 = Some (rg2, Y2)" and s2': "X2 \<subseteq> Y2" by blast
    from po[THEN conjunct2, rule_format, OF t1 t2 ne q1 q2] s1 s2'
    show "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}" by blast
  qed
  show ?thesis unfolding pieces_ok_def fstore_tags using 1 2 by (intro conjI)
qed

(* A protected cell is as protected after the store: the write set is no
   bigger, and the cell reaches and reads what it did. *)
lemma fstore_prot_ok:
  assumes pr: "prot_ok fm st ms ty v r" and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
  shows "prot_ok fm st2 ms2 ty v r"
proof -
  note k = fstore_prot[OF pr cr]
  show ?thesis using pr[unfolded prot_ok_def] fstore_R_sub fstore_X_sub unfolding prot_ok_def fstore2_mem k(2) k(3) by blast
qed

lemma fstore_share: "share_ok fm st2 ms2"
proof -
  have 1: "\<forall>c < length (IS_Store st2). c \<notin> FM_Mut fm \<longrightarrow> FM_Alias fm c = None \<longrightarrow>
        prot_ok fm st2 ms2 (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    unfolding fstore2_len
  proof (intro allI impI)
    fix c assume c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
    have ne: "c \<noteq> adr" using nm fstore_mut by blast
    note k = fstore_const[OF c nm al]
    show "prot_ok fm st2 ms2 (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
      unfolding fstore2_nth[OF ne] by (rule fstore_prot_ok[OF k(1) k(2)])
  qed
  have 2: "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          prot_ok fm st2 ms2 ty v (FM_GRegion fm g)"
    unfolding fstore2_globals
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    note k = fstore_global[OF g ty]
    show "prot_ok fm st2 ms2 ty v (FM_GRegion fm g)" by (rule fstore_prot_ok[OF k(1) k(2)])
  qed
  show ?thesis unfolding share_ok_def using 1 2 by (intro conjI)
qed

lemma fstore_ret_range: "ret_range cg fm st2 = ret_range cg fm st"
  by (rule ret_range_cong) (simp_all add: fstore2_tyargs)

(* What the frame's variables say is stable after the store: a state that
   the frame clause allows from the state after the store is one that it
   allows from the state before. *)
lemma fstore_aux: "aux_stable cg fm st2 ms2"
  unfolding aux_stable_def fstore_ret_range
proof (intro allI impI)
  fix ms'' :: "'w MState"
  assume ef2: "ext_frame (frame_R fm st2 ms2 \<union> ret_range cg fm st) (frame_X fm st2 ms2) ms2 ms''"
  have wl': "wr_le ms (frame_R fm st2 ms2 \<union> ret_range cg fm st) (frame_X fm st2 ms2)
                      (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms)"
    by (rule wr_le_Un[OF fstore_wr_le])
  have stk: "\<forall>b \<in> set (MS_Stack ms2). b \<notin> frame_X fm st2 ms2"
    using stack_not_frame_X[OF si] fstore_X_sub by (auto simp: fstore2_stack)
  have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms''"
    by (rule ext_frame_trans[OF fstore_ef_ret ef2 wl' stk fr_mem_wf[OF fr]])
  note ar = aux_stableD(1)[OF si ef]
  show "aux_rel cg fm st2 ms2 ms''"
  proof (rule aux_relI)
    show "vars_rel cg fm st2 ms''" unfolding fstore_vars_eq by (rule ar_vars[OF ar])
    show "sizes_rel cg fm st2 ms''" unfolding fstore_sizes_eq by (rule ar_sizes[OF ar])
    show "\<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms'' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      if "CG_Ret cg = RK_Buf" by (rule ar_ret[OF ar that])
    show "place_of (FM_Foot fm) genv enc (MS_Mem ms'') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q1"
      if "(a, p, q1) \<in> FM_Wr fm" for a p q1 by (rule ar_place[OF ar that])
    show "mem_read (MS_Mem ms'') q1 (gsz genv enc ty) = mem_read (MS_Mem ms2) q1 (gsz genv enc ty)"
      if "(a, p, q1) \<in> FM_Wr fm" and "type_at_path genv (FM_Typing fm ! a) p = Some ty" and "\<not> is_complete_type ty"
      for a p q1 ty
      using ar_read[OF ar that] ar_read[OF fstore_aux0 that] by simp
  qed
qed

lemma fstore_ret: "ret_buf_ok cg fm st2 ms2"
  unfolding ret_buf_ok_def
proof (intro impI)
  assume rk: "CG_Ret cg = RK_Buf"
  let ?n = "gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg)))"
  from si_ret[OF si, unfolded ret_buf_ok_def, rule_format, OF rk] obtain r where
    r: "FM_Ret fm = Some r" and rb: "fst r < FM_Base fm" and rh: "fst r \<notin> FM_Heap fm"
    and ok: "ptr_range_ok (MS_Mem ms) (region_ptr r) ?n"
    and cells: "\<forall>a < length (IS_Store st). FM_Alias fm a = None \<longrightarrow>
                ptr_regions_disjoint (cell_range fm a) (region_ptr r, ?n)
                \<and> fst r \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a)
                               (FM_Regions fm ! a)"
    and rgs: "\<forall>rg \<in> frame_R fm st ms. ptr_regions_disjoint rg (region_ptr r, ?n)"
    and gl: "\<forall>g v ty. fmlookup (IS_Globals st) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
                fst (FM_GRegion fm g) \<noteq> fst r
                \<and> fst r \<notin> cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g)"
    by (elim exE conjE)
  have ok': "ptr_range_ok (MS_Mem ms2) (region_ptr r) ?n"
    unfolding fstore2_mem by (rule ptr_range_ok_write[OF wr ok])
  have cells': "\<forall>a < length (IS_Store st2). FM_Alias fm a = None \<longrightarrow>
                ptr_regions_disjoint (cell_range fm a) (region_ptr r, ?n)
                \<and> fst r \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a)
                               (FM_Regions fm ! a)"
    unfolding fstore2_len
  proof (intro allI impI)
    fix a assume a: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    show "ptr_regions_disjoint (cell_range fm a) (region_ptr r, ?n)
          \<and> fst r \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)"
      using cells[rule_format, OF a al] fstore_cell_any(2)[OF a al] by blast
  qed
  have rgs': "\<forall>rg \<in> frame_R fm st2 ms2. ptr_regions_disjoint rg (region_ptr r, ?n)"
    using rgs fstore_R_sub by blast
  have gl': "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
                fst (FM_GRegion fm g) \<noteq> fst r
                \<and> fst r \<notin> cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm g)"
    unfolding fstore2_globals fstore2_mem
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    show "fst (FM_GRegion fm g) \<noteq> fst r \<and> fst r \<notin> cell_reach genv enc m' ty v (FM_GRegion fm g)"
      unfolding fstore_global(4)[OF g ty] using gl g ty by blast
  qed
  show "\<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm \<and> fst r \<notin> FM_Heap fm
          \<and> ptr_range_ok (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity st2 (TE_ReturnType (CG_TyEnv cg))))
          \<and> (\<forall>a < length (IS_Store st2). FM_Alias fm a = None \<longrightarrow>
                ptr_regions_disjoint (cell_range fm a)
                  (region_ptr r, gsz genv enc (ity st2 (TE_ReturnType (CG_TyEnv cg))))
                \<and> fst r \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a)
                               (FM_Regions fm ! a))
          \<and> (\<forall>rg \<in> frame_R fm st2 ms2.
                ptr_regions_disjoint rg (region_ptr r, gsz genv enc (ity st2 (TE_ReturnType (CG_TyEnv cg)))))
          \<and> (\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
                fst (FM_GRegion fm g) \<noteq> fst r
                \<and> fst r \<notin> cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm g))"
    unfolding fstore2_tyargs using r rb rh ok' cells' rgs' gl' by (intro exI[of _ r] conjI)
qed

lemma fstore_stmt_inv: "stmt_inv cg fm st2 ms2"
proof -
  have base: "FM_Base fm \<le> MM_Next (MS_Mem ms2)" using si_base[OF si] by (simp add: fstore2_mem fstore_next)
  have sbase: "FM_StoreBase fm \<le> length (IS_Store st2)" using si_store_base[OF si] by (simp add: fstore2_len)
  have stack: "\<forall>b \<in> set (MS_Stack ms2). b < MM_Next (MS_Mem ms2) \<and> b \<notin> FM_Heap fm"
    using si_stack[OF si] by (simp add: fstore2_mem fstore2_stack fstore_next)
  show ?thesis
    unfolding stmt_inv_def
    using fstore_env fstore_targets fstore_pieces fstore_share fstore_aux fstore_ret base sbase stack by (intro conjI)
qed

end

(* The state after a store through a writable location: Core updates the
   cell adr at the path with v', which reaches no block (the right-hand side
   of an assignment is in a value position); MiniC writes the bytes bs' of
   v' at a place q of the path. The relation and the invariant hold again,
   the store is inside the frame's write set, and the write set has not
   grown. (For a path without array casts.) *)
lemma frame_store:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and adr: "adr < length (IS_Store st)"
    and wl: "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
    and nc: "no_cast path"
    and pl: "lv_place G fm ms adr path q"
    and tp: "type_at_path genv (FM_Typing fm ! adr) path = Some ty'" and cty: "is_complete_type ty'"
    and upd: "update_value_at_path (IS_Store st ! adr) path v' = Inr w"
    and rep': "rep_val genv enc hmap (MS_Mem ms) ty' v' bs'"
    and re': "reach_blocks genv enc (MS_Mem ms) ty' v' bs' = {}"
    and wr: "mem_write (MS_Mem ms) q bs' = Some m'"
    and sm: "state_matches_env (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (CG_TyEnv cg) (FM_Typing fm)"
  shows "frame_rel cg fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "stmt_inv cg fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "wr_le ms (frame_R fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_X fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_R fm st ms) (frame_X fm st ms)"
proof -
  note A = fr si adr wl nc pl tp cty upd rep' re' wr refl refl sm
  show "frame_rel cg fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    by (rule fstore_frame_rel[OF A])
  show "stmt_inv cg fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    by (rule fstore_stmt_inv[OF A])
  show "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms (ms \<lparr> MS_Mem := m' \<rparr>)"
    by (rule fstore_ef[OF A])
  show "wr_le ms (frame_R fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_X fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_R fm st ms) (frame_X fm st ms)"
    by (rule fstore_wr_le[OF A])
qed

end

end
