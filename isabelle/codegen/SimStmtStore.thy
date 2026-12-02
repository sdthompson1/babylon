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


section \<open>A store\<close>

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
  sorry

end

end
