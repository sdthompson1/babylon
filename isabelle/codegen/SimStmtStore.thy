theory SimStmtStore
  imports SimStmtChange
begin

(* ========================================================================== *)
(* The simulation of statements: a store through a writable location          *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

(* A store changes one mutable cell and writes inside the write set of the
   frame. This theory shows what such a write leaves alone and that the
   written cell and the written piece of the write set reach no more than
   they did; the relation and the statement invariant after the store are
   then those of frame_change (SimStmtChange.thy). *)

context codegen_sim
begin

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

(* A write of no bytes changes nothing. (The place of a path at a type of
   size 0 need not be inside the write set: below an array with no elements
   it can be the descriptor of a view.) *)
lemma fstore_empty:
  assumes "bs' = []"
  shows "m' = MS_Mem ms" and "ms2 = ms"
proof -
  show m: "m' = MS_Mem ms" by (rule write_empty[OF wr[unfolded assms]])
  show "ms2 = ms" unfolding ms2 m by simp
qed

lemma fstore_po:
  "place_of G genv enc (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q"
  using pl by (simp add: lv_place_plain[OF fstore_plain])

(* The cell is a node, and the store updates it (place_update_write). *)
lemma fstore_upd:
  assumes qa: "q = MP_Addr b off"
  shows "\<exists>bsc.
       mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc
     \<and> fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc
     \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
         = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc
     \<and> upd_at (MS_Mem ms) m' b off (length bs') (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr))
              (IS_Store st ! adr) bsc w"
proof -
  from mut_cell_bytes[OF fr fstore_mut] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and nbc: "fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    by (elim exE conjE)
  have own: "own_at (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) (IS_Store st ! adr) bsc"
    by (rule own_atI[OF rdc repc ownc]) (use nbc in \<open>simp add: region_ptr_def\<close>)
  have nd: "node (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) (IS_Store st ! adr)
              (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) bsc"
    by (rule node_solid[OF solid_complete[OF fstore_cT] own])
  have ua: "upd_at (MS_Mem ms) m' b off (length bs') (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr))
              (IS_Store st ! adr) bsc w"
    by (rule place_update_write[OF wr[unfolded qa] cty rep' re' nd fstore_po[unfolded qa] tp upd])
  show ?thesis using rdc nbc crc ua by (intro exI conjI)
qed

(* Where the write is: inside the region of the cell, or in a block that
   the cell reaches. *)
lemma fstore_q:
  assumes qa: "q = MP_Addr b off" and ne: "bs' \<noteq> []"
  shows "(b = fst (FM_Regions fm ! adr) \<and> snd (FM_Regions fm ! adr) \<le> off
            \<and> off + length bs' \<le> snd (FM_Regions fm ! adr) + gsz genv enc (FM_Typing fm ! adr))
         \<or> b \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"
proof -
  from fstore_upd[OF qa] obtain bsc where
    crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ua: "upd_at (MS_Mem ms) m' b off (length bs') (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr))
              (IS_Store st ! adr) bsc w"
    by (elim exE conjE)
  from ua[unfolded upd_at_def, THEN conjunct1] ne
  have "b \<in> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc
        \<or> (\<exists>off0. region_ptr (FM_Regions fm ! adr) = MP_Addr b off0 \<and> off0 \<le> off
               \<and> off + length bs' \<le> off0 + gsz genv enc (FM_Typing fm ! adr))" by simp
  then show ?thesis unfolding crc by (auto simp: region_ptr_def)
qed

(* The cell after the store. *)
lemma fstore_cell2:
  shows "cell_rep genv enc hmap m' (FM_Typing fm ! adr) w (FM_Regions fm ! adr)"
    and "cell_reach genv enc m' (FM_Typing fm ! adr) w (FM_Regions fm ! adr)
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)"
    and "cell_owned genv enc m' (FM_Typing fm ! adr) w (FM_Regions fm ! adr)"
proof -
  from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
  from fstore_upd[OF qa] obtain bsc where
    nbc: "fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and crc: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) (FM_Regions fm ! adr)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ua: "upd_at (MS_Mem ms) m' b off (length bs') (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr))
              (IS_Store st ! adr) bsc w"
    by (elim exE conjE)
  from ua[unfolded upd_at_def, THEN conjunct2] obtain bsc2 where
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

(* The target that is written, when the path extends the path of a target
   (target_update): the value at the target's path after the store, and how
   the store is seen from the target's recorded place. *)
lemma fstore_tgt:
  assumes t: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest" and qa: "q = MP_Addr b off"
  shows "\<exists>ty1 v1 bs1 wp.
           type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1
         \<and> get_value_at_path (IS_Store st ! adr) p0 = Inr v1
         \<and> mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1
         \<and> piece fm st ms (WT_Target adr p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)
         \<and> get_value_at_path w p0 = Inr wp
         \<and> ((bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
            \<or> (is_complete_type ty1 \<and> upd_at (MS_Mem ms) m' b off (length bs') ty1 q00 v1 bs1 wp)
            \<or> (\<exists>elemTy dims dimsN blk od data.
                  ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
                  \<and> dims_all_fixed dimsN
                  \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
                  \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
                  \<and> wr_reach (MS_Mem ms) ty1 v1 bs1
                      = reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data
                  \<and> upd_at (MS_Mem ms) m' b off (length bs') (CoreTy_Array elemTy dimsN) (MP_Addr blk od)
                           v1 data wp))"
proof -
  from mut_cell_bytes[OF fr fstore_mut] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! adr)) (gsz genv enc (FM_Typing fm ! adr)) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and ownc: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    and nbc: "fst (FM_Regions fm ! adr) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! adr) (IS_Store st ! adr) bsc"
    by (elim exE conjE)
  note pop = target_facts(7)[OF fr si t]
  from target_facts(8)[OF fr si t] obtain ty1 v1 bs1 where
    tp1: "type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1"
    and gp: "get_value_at_path (IS_Store st ! adr) p0 = Inr v1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and rep1: "rep_val genv enc hmap (MS_Mem ms) ty1 v1 bs1"
    and pc: "piece fm st ms (WT_Target adr p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    by (elim exE conjE)
  have tag: "WT_Target adr p0 q00 \<in> wr_tags fm st" using t by simp
  (* The block of the place of a target of complete type is not reached by its value. *)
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
    using nbc by (simp add: region_ptr_def)
  from target_update[OF wr[unfolded qa] cty rep' re' fstore_cT rdc repc ownc nbc' fstore_po[unfolded pa qa]
         tp[unfolded pa] upd[unfolded pa] pop tp1 gp rd1 nb1]
  obtain wp where gw: "get_value_at_path w p0 = Inr wp"
    and D: "(bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
            \<or> (is_complete_type ty1 \<and> upd_at (MS_Mem ms) m' b off (length bs') ty1 q00 v1 bs1 wp)
            \<or> (\<exists>elemTy dims dimsN blk od data.
                  ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
                  \<and> dims_all_fixed dimsN
                  \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
                  \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
                  \<and> wr_reach (MS_Mem ms) ty1 v1 bs1
                      = reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data
                  \<and> upd_at (MS_Mem ms) m' b off (length bs') (CoreTy_Array elemTy dimsN) (MP_Addr blk od)
                           v1 data wp)"
    by (elim exE conjE)
  show ?thesis using tp1 gp rd1 pc gw D by (intro exI conjI)
qed

(* The write is inside the range of the target that is written, or in a
   block that it reaches. *)
lemma fstore_target_in:
  assumes t: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest" and qa: "q = MP_Addr b off"
    and ne: "bs' \<noteq> []"
  shows "\<exists>b0 off0 n0 X0. piece fm st ms (WT_Target adr p0 q00) = Some ((MP_Addr b0 off0, n0), X0)
           \<and> ((b = b0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + n0) \<or> b \<in> X0)"
proof -
  from fstore_tgt[OF t pa qa] obtain ty1 v1 bs1 wp where
    tp1: "type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1"
    and gp: "get_value_at_path (IS_Store st ! adr) p0 = Inr v1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and pc: "piece fm st ms (WT_Target adr p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    and D: "(bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
            \<or> (is_complete_type ty1 \<and> upd_at (MS_Mem ms) m' b off (length bs') ty1 q00 v1 bs1 wp)
            \<or> (\<exists>elemTy dims dimsN blk od data.
                  ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
                  \<and> dims_all_fixed dimsN
                  \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
                  \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
                  \<and> wr_reach (MS_Mem ms) ty1 v1 bs1
                      = reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data
                  \<and> upd_at (MS_Mem ms) m' b off (length bs') (CoreTy_Array elemTy dimsN) (MP_Addr blk od)
                           v1 data wp)"
    by (elim exE conjE)
  from D ne consider
     (c) "is_complete_type ty1" "upd_at (MS_Mem ms) m' b off (length bs') ty1 q00 v1 bs1 wp"
   | (v) elemTy dimsN blk od data where
        "wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))"
        "wr_reach (MS_Mem ms) ty1 v1 bs1 = reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data"
        "upd_at (MS_Mem ms) m' b off (length bs') (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp"
    by blast
  then show ?thesis
  proof cases
    case c
    from c(2)[unfolded upd_at_def, THEN conjunct1] ne
    have w: "b \<in> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1
          \<or> (\<exists>off0. q00 = MP_Addr b off0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + gsz genv enc ty1)" by simp
    from mem_read_Some_block[OF rd1] obtain b00 off00 where q00: "q00 = MP_Addr b00 off00" by blast
    from target_facts(8)[OF fr si t] obtain tyx vx bsx where
      "type_at_path genv (FM_Typing fm ! adr) p0 = Some tyx"
      and "get_value_at_path (IS_Store st ! adr) p0 = Inr vx"
      and "mem_read (MS_Mem ms) q00 (gsz genv enc tyx) = Some bsx"
      and repx: "rep_val genv enc hmap (MS_Mem ms) tyx vx bsx" by (elim exE conjE)
    with tp1 gp rd1 have rep1: "rep_val genv enc hmap (MS_Mem ms) ty1 v1 bs1" by simp
    have nem: "\<not> empty_array ty1"
    proof
      assume em: "empty_array ty1"
      have lp: "Suc 0 \<le> length bs'" using ne by (cases bs') simp_all
      have r0: "reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1 = {}" by (rule empty_array_rep(2)[OF rep1 em])
      from w[unfolded r0 empty_array_gsz[OF em]] obtain off0 where "off0 \<le> off" and "off + length bs' \<le> off0 + 0"
        by blast
      with lp show False by arith
    qed
    have pc': "piece fm st ms (WT_Target adr p0 q00)
               = Some ((MP_Addr b00 off00, gsz genv enc ty1), reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1)"
      using pc c(1) nem by (simp add: wr_range_def wr_reach_def q00)
    show ?thesis using pc' w unfolding q00 by blast
  next
    case (v elemTy dimsN blk od data)
    from v(3)[unfolded upd_at_def, THEN conjunct1] ne
    have w: "b \<in> reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data
          \<or> (\<exists>off0. MP_Addr blk od = MP_Addr b off0 \<and> off0 \<le> off
                 \<and> off + length bs' \<le> off0 + gsz genv enc (CoreTy_Array elemTy dimsN))" by simp
    have pc': "piece fm st ms (WT_Target adr p0 q00)
               = Some ((MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN)),
                       reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data)"
      using pc unfolding v(1) v(2) .
    show ?thesis using pc' w by blast
  qed
qed

(* The piece that is written: the write is inside its range or in a block
   that it reaches. *)
lemma fstore_written:
  assumes qa: "q = MP_Addr b off" and ne: "bs' \<noteq> []"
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
       (use tag pc fstore_q[OF qa ne] own in blast)
next
  assume "\<exists>p0 q00 rest. (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest"
  then obtain p0 q00 rest where t: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest" by blast
  from fstore_target_in[OF t pa qa ne] obtain b0 off0 n0 X0 where
    pc: "piece fm st ms (WT_Target adr p0 q00) = Some ((MP_Addr b0 off0, n0), X0)"
    and w: "(b = b0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + n0) \<or> b \<in> X0"
    by (elim exE conjE)
  have tag: "WT_Target adr p0 q00 \<in> wr_tags fm st" using t by simp
  show ?thesis
    by (rule exI[of _ "WT_Target adr p0 q00"], rule exI[of _ b0], rule exI[of _ off0],
        rule exI[of _ n0], rule exI[of _ X0])
       (use tag pc w t pa in blast)
qed

(* The write is inside the write set, so the frame clause holds. *)
lemma fstore_ri:
  assumes qa: "q = MP_Addr b off" and ne: "bs' \<noteq> []"
  shows "range_in (MP_Addr b off, length bs') (frame_R fm st ms) (frame_X fm st ms)"
proof -
  from fstore_written[OF qa ne] obtain t0 b0 off0 n0 X0 where tag: "t0 \<in> wr_tags fm st"
    and pc: "piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)"
    and w: "(b = b0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + n0) \<or> b \<in> X0"
    and kind: "(t0 = WT_Cell adr \<and> adr \<in> fm_own fm st)
              \<or> (\<exists>p0 q00 rest. t0 = WT_Target adr p0 q00 \<and> (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest)"
    by (elim exE conjE)
  show ?thesis by (rule range_inI[OF refl w frame_R_I[OF tag pc] frame_X_I[OF tag pc]])
qed

lemma fstore_ef: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
proof (cases "bs' = []")
  case True
  show ?thesis unfolding fstore_empty(2)[OF True] by (rule ext_frame_refl)
next
  case False
  from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
  show ?thesis unfolding ms2
    by (rule ext_frame_write[OF ext_frame_refl fr_mem_wf[OF fr] wr[unfolded qa] disjI1[OF fstore_ri[OF qa False]]])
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
  from mut_cell_bytes[OF fr c] obtain bs where
    rd: "mem_read (MS_Mem ms) (region_ptr (FM_Regions fm ! c)) (gsz genv enc (FM_Typing fm ! c)) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    and own: "val_owned genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    and nb: "fst (FM_Regions fm ! c) \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    and cr: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
              = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
    by (elim exE conjE)
  have a: "mem_read m' (region_ptr (FM_Regions fm ! c)) (gsz genv enc (FM_Typing fm ! c)) = Some bs
         \<and> rep_val genv enc hmap m' (FM_Typing fm ! c) (IS_Store st ! c) bs
         \<and> reach_blocks genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) bs
             = reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs
         \<and> val_owned genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) bs
             = val_owned genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
  proof (cases "bs' = []")
    case True
    show ?thesis unfolding fstore_empty(1)[OF True] using rd rep by simp
  next
    case False
    from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
    note wr' = wr[unfolded qa]
    note mo = fr_owned[OF fr, unfolded mut_owned_def, THEN conjunct2, rule_format]
    note pair1 = mo[OF c fstore_mut ne] and pair2 = mo[OF fstore_mut c ne[symmetric]]
    have dj: "ptr_regions_disjoint (region_ptr (FM_Regions fm ! c), gsz genv enc (FM_Typing fm ! c))
                (MP_Addr b off, length bs')"
      using fstore_q[OF qa False] pair1 unfolding ptr_regions_disjoint_def region_ptr_def regions_disjoint_def by auto
    have nbb: "b \<notin> reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) bs"
      using fstore_q[OF qa False] pair1 pair2 unfolding cr[symmetric] by auto
    note k = apart_write[OF rd rep wr' dj nbb]
    show ?thesis using k(1,2,4,5) by (intro conjI)
  qed
  note a1 = a[THEN conjunct1] and a2 = a[THEN conjunct2, THEN conjunct1]
    and a4 = a[THEN conjunct2, THEN conjunct2, THEN conjunct1]
    and a5 = a[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  show "cell_rep genv enc hmap m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    unfolding cell_rep_def region_bytes_def using a1 a2 by blast
  show "cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using a1 a4 rd by (simp add: cell_reach_def region_bytes_def)
  show "cell_owned genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using a1 a4 a5 own nb by (simp add: cell_owned_def region_bytes_def)
qed

(* A protected cell is apart from the write (the sharing clause). *)
lemma fstore_prot:
  assumes pr: "prot_ok fm st ms ty v r" and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
  shows "cell_rep genv enc hmap m' ty v r"
    and "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    and "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
proof -
  have a: "cell_rep genv enc hmap m' ty v r
         \<and> cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r
         \<and> cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
  proof (cases "bs' = []")
    case True
    show ?thesis unfolding fstore_empty(1)[OF True] using cr by simp
  next
    case False
    from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
    note p = prot_write[OF pr cr wr[unfolded qa] fstore_ri[OF qa False]]
    show ?thesis using p by (intro conjI)
  qed
  show "cell_rep genv enc hmap m' ty v r" by (rule a[THEN conjunct1])
  show "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    by (rule a[THEN conjunct2, THEN conjunct1])
  show "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r" by (rule a[THEN conjunct2, THEN conjunct2])
qed

(* A mutable cell after the store: it is represented, owns what it reaches,
   and reaches no more than before. *)
lemma fstore_mut_any:
  assumes c: "c \<in> FM_Mut fm"
  shows "cell_rep genv enc hmap m' (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_owned genv enc m' (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
proof -
  have "cell_rep genv enc hmap m' (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
      \<and> cell_owned genv enc m' (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
      \<and> cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
  proof (cases "c = adr")
    case True
    show ?thesis unfolding True fstore2_adr using fstore_cell2 by blast
  next
    case False
    show ?thesis unfolding fstore2_nth[OF False] using fstore_mut_other[OF c False] by simp
  qed
  then show "cell_rep genv enc hmap m' (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_owned genv enc m' (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
         \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    by blast+
qed


subsection \<open>The pieces after the store\<close>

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
  from targets_okD(4)[OF si_targets[OF si] t] obtain u where gv: "get_value_at_path (IS_Store st ! adr) p = Inr u"
    unfolding True by blast
  have "get_value_at_path w p = Inr u"
    by (rule update_get_other[OF upd ext(1)[folded pa] ext(2)[folded pa] gv])
  then show ?thesis unfolding True using gv by (simp add: fstore2_adr)
qed

(* The path of every target is valid after the store. *)
lemma fstore_tgt_valid:
  assumes t: "(a, p, q1) \<in> FM_Wr fm"
  shows "\<exists>v. get_value_at_path (IS_Store st2 ! a) p = Inr v"
proof (cases "a = adr \<and> (\<exists>rest. path = p @ rest)")
  case True
  then obtain rest where a: "a = adr" and pa: "path = p @ rest" by blast
  from update_get_prefix[OF upd[unfolded pa]] obtain wp where "get_value_at_path w p = Inr wp" by blast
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

(* The target that is written, after the store: its piece has the range it
   had and reaches no more. (The descriptor of a view is not written: what
   the frame's variables say is stable, fstore_aux0.) *)
lemma fstore_target_after:
  assumes t: "(adr, p0, q00) \<in> FM_Wr fm" and pa: "path = p0 @ rest"
  shows "\<exists>rg X X2. piece fm st ms (WT_Target adr p0 q00) = Some (rg, X)
           \<and> piece fm st2 ms2 (WT_Target adr p0 q00) = Some (rg, X2) \<and> X2 \<subseteq> X"
proof -
  from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
  from fstore_tgt[OF t pa qa] obtain ty1 v1 bs1 wp where
    tp1: "type_at_path genv (FM_Typing fm ! adr) p0 = Some ty1"
    and rd1: "mem_read (MS_Mem ms) q00 (gsz genv enc ty1) = Some bs1"
    and pc: "piece fm st ms (WT_Target adr p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach (MS_Mem ms) ty1 v1 bs1)"
    and gw: "get_value_at_path w p0 = Inr wp"
    and D: "(bs' = [] \<and> (\<exists>al sizes al'. v1 = CV_Array al sizes fmempty \<and> wp = CV_Array al' sizes fmempty))
            \<or> (is_complete_type ty1 \<and> upd_at (MS_Mem ms) m' b off (length bs') ty1 q00 v1 bs1 wp)
            \<or> (\<exists>elemTy dims dimsN blk od data.
                  ty1 = CoreTy_Array elemTy dims \<and> \<not> is_complete_type ty1 \<and> \<not> dims_all_fixed dims
                  \<and> dims_all_fixed dimsN
                  \<and> desc_ptr enc bs1 = Some (MP_Addr blk od)
                  \<and> wr_range ty1 q00 bs1 = (MP_Addr blk od, gsz genv enc (CoreTy_Array elemTy dimsN))
                  \<and> wr_reach (MS_Mem ms) ty1 v1 bs1
                      = reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data
                  \<and> upd_at (MS_Mem ms) m' b off (length bs') (CoreTy_Array elemTy dimsN) (MP_Addr blk od)
                           v1 data wp)"
    by (elim exE conjE)
  \<comment> \<open>the bytes at the place after the store, and what the piece reaches\<close>
  have "\<exists>bs2. mem_read m' q00 (gsz genv enc ty1) = Some bs2 \<and> wr_range ty1 q00 bs2 = wr_range ty1 q00 bs1
              \<and> wr_reach m' ty1 wp bs2 \<subseteq> wr_reach (MS_Mem ms) ty1 v1 bs1"
  proof -
    from D consider
       (z) al sizes al' where "bs' = []" "v1 = CV_Array al sizes fmempty" "wp = CV_Array al' sizes fmempty"
     | (c) "is_complete_type ty1" "upd_at (MS_Mem ms) m' b off (length bs') ty1 q00 v1 bs1 wp"
     | (v) elemTy dims dimsN blk od data where
          "ty1 = CoreTy_Array elemTy dims" "\<not> is_complete_type ty1" "\<not> dims_all_fixed dims" "dims_all_fixed dimsN"
          "desc_ptr enc bs1 = Some (MP_Addr blk od)"
          "wr_reach (MS_Mem ms) ty1 v1 bs1 = reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data"
          "upd_at (MS_Mem ms) m' b off (length bs') (CoreTy_Array elemTy dimsN) (MP_Addr blk od) v1 data wp"
      by blast
    then show ?thesis
    proof cases
      case z
      have m: "m' = MS_Mem ms" by (rule fstore_empty(1)[OF z(1)])
      have "wr_reach (MS_Mem ms) ty1 wp bs1 = wr_reach (MS_Mem ms) ty1 v1 bs1"
        unfolding z(2) z(3) wr_reach_def by simp
      with rd1 show ?thesis unfolding m by blast
    next
      case c
      from c(2)[unfolded upd_at_def, THEN conjunct2] obtain bs2 where
        r2: "mem_read m' q00 (gsz genv enc ty1) = Some bs2"
        and re2: "reach_blocks genv enc m' ty1 wp bs2 \<subseteq> reach_blocks genv enc (MS_Mem ms) ty1 v1 bs1" by blast
      have "wr_range ty1 q00 bs2 = wr_range ty1 q00 bs1" using c(1) by (simp add: wr_range_def)
      moreover have "wr_reach m' ty1 wp bs2 \<subseteq> wr_reach (MS_Mem ms) ty1 v1 bs1"
        using c(1) re2 by (simp add: wr_reach_def)
      ultimately show ?thesis using r2 by blast
    next
      case (v elemTy dims dimsN blk od data)
      have rd2: "mem_read m' q00 (gsz genv enc ty1) = Some bs1"
        using ar_read[OF fstore_aux0 t tp1 v(2)] rd1 by (simp add: fstore2_mem)
      from v(7)[unfolded upd_at_def, THEN conjunct2] obtain data2 where
        rdd: "mem_read m' (MP_Addr blk od) (gsz genv enc (CoreTy_Array elemTy dimsN)) = Some data2"
        and repd: "rep_val genv enc hmap m' (CoreTy_Array elemTy dimsN) wp data2"
        and red: "reach_blocks genv enc m' (CoreTy_Array elemTy dimsN) wp data2
                  \<subseteq> reach_blocks genv enc (MS_Mem ms) (CoreTy_Array elemTy dimsN) v1 data" by blast
      have "wr_reach m' ty1 wp bs1 = reach_blocks genv enc m' ty1 wp bs1 - {blk}"
        using v(2) v(5) by (simp add: wr_reach_def)
      also have "\<dots> \<subseteq> reach_blocks genv enc m' (CoreTy_Array elemTy dimsN) wp data2"
        unfolding v(1) by (rule view_reach_sub[OF v(3) v(4) v(5) rdd repd])
      finally have "wr_reach m' ty1 wp bs1 \<subseteq> wr_reach (MS_Mem ms) ty1 v1 bs1" using red unfolding v(6) by blast
      with rd2 show ?thesis by blast
    qed
  qed
  then obtain bs2 where r2: "mem_read m' q00 (gsz genv enc ty1) = Some bs2"
    and rg2: "wr_range ty1 q00 bs2 = wr_range ty1 q00 bs1"
    and x2: "wr_reach m' ty1 wp bs2 \<subseteq> wr_reach (MS_Mem ms) ty1 v1 bs1" by blast
  have pc2: "piece fm st2 ms2 (WT_Target adr p0 q00) = Some (wr_range ty1 q00 bs1, wr_reach m' ty1 wp bs2)"
    using tp1 gw r2 rg2 by (simp add: piece_def fstore2_adr fstore2_mem)
  show ?thesis using pc pc2 x2 by blast
qed

(* The pieces after the store: every piece has the range it had, and
   reaches no more than it did. *)
lemma fstore_piece:
  assumes t: "t \<in> wr_tags fm st" and pc2: "piece fm st2 ms2 t = Some (rg, X2)"
  shows "\<exists>X. piece fm st ms t = Some (rg, X) \<and> X2 \<subseteq> X"
proof (cases t)
  case (WT_Cell c)
  from t WT_Cell have own: "c \<in> fm_own fm st" by simp
  note cm = fm_ownD(3)[OF own]
  have "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
        \<subseteq> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    unfolding fstore2_mem by (rule fstore_mut_any(3)[OF cm])
  with pc2 show ?thesis unfolding WT_Cell by auto
next
  case (WT_Target a p q1)
  from t WT_Target have tg: "(a, p, q1) \<in> FM_Wr fm" by simp
  note tf = target_facts[OF fr si tg]
  show ?thesis
  proof (cases "a = adr \<and> (\<exists>rest. path = p @ rest)")
    case True
    (* The written target. *)
    then obtain rest where a: "a = adr" and pa: "path = p @ rest" by blast
    from fstore_target_after[OF tg[unfolded a] pa] pc2 show ?thesis unfolding WT_Target a by auto
  next
    case other_tgt: False
    from tf(8) obtain ty v bs where tyA: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
      and cmp: "is_complete_type ty
                \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
      and gva: "get_value_at_path (IS_Store st ! a) p = Inr v"
      and rd: "mem_read (MS_Mem ms) q1 (gsz genv enc ty) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs"
      and pc: "piece fm st ms (WT_Target a p q1) = Some (wr_range ty q1 bs, wr_reach (MS_Mem ms) ty v bs)"
      by (elim exE conjE)
    have other: "\<exists>p0 q00 rest. (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest \<and> (p0, q00) \<noteq> (p, q1)"
      if a: "a = adr"
    proof -
      have "adr \<notin> fm_own fm st" using tf(1) a fm_ownD(1)[of adr fm st] by auto
      with wl obtain p0 q00 rest where "(adr, p0, q00) \<in> FM_Wr fm" and "path = p0 @ rest" by blast
      with other_tgt a show ?thesis by blast
    qed
    have gv2: "get_value_at_path (IS_Store st2 ! a) p = Inr v"
      using fstore_other_val[OF tg other] gva by simp
    have same: "mem_read m' q1 (gsz genv enc ty) = Some bs
                \<and> wr_reach m' ty v bs = wr_reach (MS_Mem ms) ty v bs"
    proof (cases "bs' = []")
      case True
      show ?thesis unfolding fstore_empty(1)[OF True] using rd by simp
    next
      case ne: False
      from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
      note wr' = wr[unfolded qa]
      from fstore_written[OF qa ne] obtain t0 b0 off0 n0 X0 where t0: "t0 \<in> wr_tags fm st"
        and pc0: "piece fm st ms t0 = Some ((MP_Addr b0 off0, n0), X0)"
        and w: "(b = b0 \<and> off0 \<le> off \<and> off + length bs' \<le> off0 + n0) \<or> b \<in> X0"
        and kind: "(t0 = WT_Cell adr \<and> adr \<in> fm_own fm st)
                  \<or> (\<exists>p0 q00 rest. t0 = WT_Target adr p0 q00 \<and> (adr, p0, q00) \<in> FM_Wr fm \<and> path = p0 @ rest)"
        by (elim exE conjE)
      have tne: "t \<noteq> t0" using kind other_tgt unfolding WT_Target by auto
      note ap = fstore_apart[OF qa t0 pc0 w t tne pc[folded WT_Target]]
      show ?thesis
      proof (cases "is_complete_type ty")
        case True
        show ?thesis
        proof (cases "empty_array ty")
          case em: True
          (* A fixed array with no elements: no bytes, and it reaches nothing. *)
          from write_read_ex[OF wr' rd] obtain bs2 where r2: "mem_read m' q1 (gsz genv enc ty) = Some bs2" by blast
          have "bs2 = bs" using mem_read_length[OF r2] mem_read_length[OF rd] by (simp add: empty_array_gsz[OF em])
          with r2 empty_array_rep(2)[OF rep em] True show ?thesis by (simp add: wr_reach_def)
        next
          case nem: False
          have rgq: "wr_range ty q1 bs = (q1, gsz genv enc ty)" by (rule wr_range_complete[OF True nem])
          have xr: "wr_reach (MS_Mem ms) ty v bs = reach_blocks genv enc (MS_Mem ms) ty v bs"
            using True by (simp add: wr_reach_def)
          note k = apart_write[OF rd rep wr' ap(1)[unfolded rgq] ap(2)[unfolded xr]]
          show ?thesis using k(1,4) True by (simp add: wr_reach_def)
        qed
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
    qed
    have "piece fm st2 ms2 (WT_Target a p q1) = Some (wr_range ty q1 bs, wr_reach (MS_Mem ms) ty v bs)"
      using tyA gv2 same by (simp add: piece_def fstore2_mem)
    with pc2 pc show ?thesis unfolding WT_Target by auto
  qed
qed

subsection \<open>The store is a change of mutable cells\<close>

(* The relation and the statement invariant after the store are those of
   frame_change (SimStmtChange.thy). Its hypotheses are the lemmas above:
   every mutable cell and every piece of the write set reaches no more
   than it did, so two of them reach different blocks as before. *)
lemma fstore_change:
  shows fstore_frame_rel: "frame_rel cg fm st2 ms2"
    and fstore_stmt_inv: "stmt_inv cg fm st2 ms2"
    and fstore_wr_le: "wr_le ms (frame_R fm st2 ms2) (frame_X fm st2 ms2) (frame_R fm st ms) (frame_X fm st ms)"
proof -
  let ?s2 = "(IS_Store st)[adr := w]"
  have len2: "length ?s2 = length (IS_Store st)" by simp
  have nm2: "?s2 ! c = IS_Store st ! c" if "c \<notin> FM_Mut fm" for c
  proof -
    from that fstore_mut have "adr \<noteq> c" by blast
    then show ?thesis by simp
  qed
  have wf2: "mem_wf m'" by (rule mem_wf_write[OF fr_mem_wf[OF fr] wr])
  have rok: "ptr_range_ok m' pr n" if "ptr_range_ok (MS_Mem ms) pr n" for pr n
    by (rule ptr_range_ok_write[OF wr that])
  note ef = fstore_ef[unfolded ms2]
  note sm' = sm[unfolded st2]
  note mut = fstore_mut_any[unfolded fstore2_store]
  note pc = fstore_piece[unfolded st2 ms2]
  have mut2: "cell_rep genv enc hmap m' (FM_Typing fm ! c) (?s2 ! c) (FM_Regions fm ! c)
            \<and> cell_owned genv enc m' (FM_Typing fm ! c) (?s2 ! c) (FM_Regions fm ! c)
            \<and> cell_reach genv enc m' (FM_Typing fm ! c) (?s2 ! c) (FM_Regions fm ! c)
                \<subseteq> (\<Union>c' \<in> FM_Mut fm. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c') (IS_Store st ! c')
                                          (FM_Regions fm ! c'))"
    if c: "c \<in> FM_Mut fm" for c
    using mut(1)[OF c] mut(2)[OF c] mut(3)[OF c] c by blast
  have mdisj: "cell_reach genv enc m' (FM_Typing fm ! c) (?s2 ! c) (FM_Regions fm ! c)
             \<inter> cell_reach genv enc m' (FM_Typing fm ! c') (?s2 ! c') (FM_Regions fm ! c') = {}"
    if c: "c \<in> FM_Mut fm" and c': "c' \<in> FM_Mut fm" and ne: "c \<noteq> c'" for c c'
    using mut(3)[OF c] mut(3)[OF c']
      fr_owned[OF fr, unfolded mut_owned_def, THEN conjunct2, rule_format, OF c c' ne] by blast
  have prot2: "cell_rep genv enc hmap m' ty v r
             \<and> cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r
             \<and> cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
    if "prot_ok fm st ms ty v r" and "cell_rep genv enc hmap (MS_Mem ms) ty v r" for ty v r
    using fstore_prot[OF that] by (intro conjI)
  have piece2: "(\<exists>X. piece fm st ms t = Some (rg, X)) \<and> X2 \<subseteq> frame_X fm st ms"
    if t: "t \<in> wr_tags fm st"
      and p2: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) t = Some (rg, X2)" for t rg X2
  proof -
    from pc[OF t p2] obtain X where p: "piece fm st ms t = Some (rg, X)" and sub: "X2 \<subseteq> X" by blast
    show ?thesis using p sub frame_X_I[OF t p] by blast
  qed
  have pdisj: "X1 \<inter> X2 = {}"
    if t1: "t1 \<in> wr_tags fm st" and t2: "t2 \<in> wr_tags fm st" and ne: "t1 \<noteq> t2"
      and p1: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) t1 = Some (rg1, X1)"
      and p2: "piece fm (st \<lparr> IS_Store := ?s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) t2 = Some (rg2, X2)"
    for t1 t2 rg1 X1 rg2 X2
  proof -
    from pc[OF t1 p1] obtain Y1 where q1: "piece fm st ms t1 = Some (rg1, Y1)" and s1: "X1 \<subseteq> Y1" by blast
    from pc[OF t2 p2] obtain Y2 where q2: "piece fm st ms t2 = Some (rg2, Y2)" and s2': "X2 \<subseteq> Y2" by blast
    from si_pieces[OF si, unfolded pieces_ok_def, THEN conjunct2, rule_format, OF t1 t2 ne q1 q2] s1 s2'
    show ?thesis by blast
  qed
  have tgt2: "\<exists>v. get_value_at_path (?s2 ! a) pa = Inr v" if "(a, pa, q1) \<in> FM_Wr fm" for a pa q1
    by (rule fstore_tgt_valid[OF that, unfolded fstore2_store])
  have keep2: "\<exists>v. get_value_at_path (?s2 ! a) pa = Inr v" if k: "(a, pa) \<in> FM_Keep fm" for a pa
  proof -
    from keep_okD(2)[OF si_keep[OF si] k] obtain v0 where g0: "get_value_at_path (IS_Store st ! a) pa = Inr v0" ..
    have wl': "FM_StoreBase fm \<le> adr \<or> (\<exists>p0 q0 rest. (adr, p0, q0) \<in> FM_Wr fm \<and> path = p0 @ rest)"
      using wl fm_ownD(1)[of adr fm st] by blast
    show ?thesis by (rule keep_write[OF si_keep[OF si] k wl' adr upd g0])
  qed
  show "frame_rel cg fm st2 ms2" unfolding st2 ms2
    by (rule frame_change(1)[OF fr si len2 nm2 fstore_next wf2 rok ef sm' mut2 mdisj prot2 piece2 pdisj tgt2 keep2])
  show "stmt_inv cg fm st2 ms2" unfolding st2 ms2
    by (rule frame_change(2)[OF fr si len2 nm2 fstore_next wf2 rok ef sm' mut2 mdisj prot2 piece2 pdisj tgt2 keep2])
  show "wr_le ms (frame_R fm st2 ms2) (frame_X fm st2 ms2) (frame_R fm st ms) (frame_X fm st ms)" unfolding st2 ms2
    by (rule frame_change(3)[OF fr si len2 nm2 fstore_next wf2 rok ef sm' mut2 mdisj prot2 piece2 pdisj tgt2 keep2])
qed

end

(* The state after a store through a writable location: Core updates the
   cell adr at the path with v', which reaches no block (the right-hand side
   of an assignment is in a value position); MiniC writes the bytes bs' of
   v' at a place q of the path. The relation and the invariant hold again,
   the store is inside the frame's write set, and the write set has not
   grown. The path can have array casts: the place is then found through
   the descriptor of a view, or is the data of a descriptor (the update of
   the cell is place_update_node, SimPlaceUpdate.thy). *)
lemma frame_store:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and adr: "adr < length (IS_Store st)"
    and wl: "adr \<in> fm_own fm st \<or> (\<exists>p q0 rest. (adr, p, q0) \<in> FM_Wr fm \<and> path = p @ rest)"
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
  note A = fr si adr wl pl tp cty upd rep' re' wr refl refl sm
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
