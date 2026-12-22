theory SimCallExtRun
  imports SimCallExtArgs RepValLive SimLeafLoc
begin

(* ========================================================================== *)
(* Stage 6d: the MS_Call of an extern function, any parameters                *)
(* (minic/DESIGN.md, sections 6.2 and 12)                                     *)
(* ========================================================================== *)

(* The MS_Call of an extern function at a call site (call_site,
   SimCallStmt.thy). Three parts:

   - the premise of the hypothesis extern_rep holds of the arguments
     (xs_args_rep, SimCallExtArgs.thy): each is represented, the pieces of
     the ref arguments are apart, what is only read is apart from them;
   - the model runs (xs_call): extern_rep gives the memory that it hands
     back, with the frame condition and the results;
   - the caller's relation and invariant hold in that memory, for the store
     that apply_ref_updates gives and a frame map with the heap blocks
     after the call (xs_after, by frame_change_heap).

   And the call loses no block when the model loses none (xx_leak, from
   extern_no_leak when the simulation is tight): a mutable cell reaches
   after the call exactly what it reached apart from the old values of the
   ref arguments in it, and what their updates reach (xx_cell_eq, by
   counting). *)

section \<open>The updates of the ref arguments, in Core\<close>

lemma apply_ref_updates_store:
  "apply_ref_updates s locs us = Inr s' \<Longrightarrow> s' = s \<lparr> IS_Store := IS_Store s' \<rparr>"
proof (induction locs arbitrary: s us)
  case Nil
  then show ?case by (cases us) simp_all
next
  case (Cons l locs)
  obtain addr path where l: "l = (addr, path)" by (cases l)
  from Cons.prems obtain u us' where us: "us = u # us'" unfolding l by (cases us) simp_all
  from Cons.prems[unfolded l us] obtain w where
    rec: "apply_ref_updates (s \<lparr> IS_Store := (IS_Store s)[addr := w] \<rparr>) locs us' = Inr s'"
    by (auto simp: Let_def split: sum.splits)
  from Cons.IH[OF rec] show ?case by simp
qed

(* A path that every updated location extends, or does not alias, or that is
   in another cell, is valid after the updates. *)
lemma apply_ref_updates_valid:
  "apply_ref_updates s locs us = Inr s' \<Longrightarrow> get_value_at_path (IS_Store s ! a) pa = Inr v0
   \<Longrightarrow> \<forall>l \<in> set locs. fst l \<noteq> a \<or> (\<exists>rest. snd l = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, snd l)
   \<Longrightarrow> \<exists>v. get_value_at_path (IS_Store s' ! a) pa = Inr v"
proof (induction locs arbitrary: s us v0)
  case Nil
  then show ?case by (cases us) auto
next
  case (Cons l locs)
  obtain addr path where l: "l = (addr, path)" by (cases l)
  from Cons.prems(1) obtain u us' where us: "us = u # us'" unfolding l by (cases us) simp_all
  from Cons.prems(1)[unfolded l us] obtain w where
    upd: "update_value_at_path (IS_Store s ! addr) path u = Inr w"
    and rec: "apply_ref_updates (s \<lparr> IS_Store := (IS_Store s)[addr := w] \<rparr>) locs us' = Inr s'"
    by (auto simp: Let_def split: sum.splits)
  have "\<exists>v1. get_value_at_path ((IS_Store s)[addr := w] ! a) pa = Inr v1"
  proof (cases "addr = a \<and> a < length (IS_Store s)")
    case False
    then show ?thesis using Cons.prems(2) by (cases "addr = a") (simp_all add: list_update_beyond)
  next
    case True
    from Cons.prems(3) True have "(\<exists>rest. path = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, path)"
      unfolding l by auto
    then have "\<exists>v1. get_value_at_path w pa = Inr v1"
    proof
      assume "\<exists>rest. path = pa @ rest"
      then obtain rest where pe: "path = pa @ rest" ..
      from update_get_prefix[OF upd[unfolded pe]] show ?thesis by blast
    next
      assume na: "\<not> lvalues_alias (a, pa) (a, path)"
      then have n1: "\<not> path_prefix (strip_casts path) (strip_casts pa)"
        and n2: "\<not> path_prefix (strip_casts pa) (strip_casts path)" by (simp_all add: lvalues_alias_def)
      have g: "get_value_at_path (IS_Store s ! addr) pa = Inr v0" using Cons.prems(2) True by simp
      have "get_value_at_path w pa = Inr v0" by (rule update_get_other[OF upd n1 n2 g])
      then show ?thesis by blast
    qed
    then show ?thesis using True by simp
  qed
  then obtain v1 where g1: "get_value_at_path (IS_Store (s \<lparr> IS_Store := (IS_Store s)[addr := w] \<rparr>) ! a) pa = Inr v1"
    by auto
  have rest: "\<forall>l \<in> set locs. fst l \<noteq> a \<or> (\<exists>rest. snd l = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, snd l)"
    using Cons.prems(3) by simp
  show ?case by (rule Cons.IH[OF rec g1 rest])
qed

(* A location that does not alias a path does not alias it when it is
   extended. *)
lemma not_alias_extend:
  assumes "\<not> lvalues_alias (a, pa) (a, p0)"
  shows "\<not> lvalues_alias (a, pa) (a, p0 @ rest)"
proof -
  from assms have "\<not> lvalues_alias (a, p0) (a, pa)" using lvalues_alias_sym by blast
  from lvalues_alias_extend[OF this, of rest] show ?thesis by (simp add: lvalues_alias_def)
qed


section \<open>Counting what the updates change\<close>

(* That a call loses no block is, on the caller's side, a bound from below
   on what its mutable cells reach after the call; the lemmas of this theory
   bound it from above. As for an assignment (SimLeak.thy) the other bound
   is by counting (RepValCount.thy): Core's updates of the ref arguments
   change the number of blocks of a cell's value by the difference between
   the new values and the old ones (nblk_rupds), and the old and the new
   value of a ref argument own what they reach, in the memory before and
   after the call.

   For a ref parameter of a view type T[] the piece is what the elements
   reach, without the block of the data, which the descriptor points to
   before and after (desc_count: the block that is not counted). *)
definition desc_count :: "MEncoding \<Rightarrow> CoreType \<Rightarrow> MByte list \<Rightarrow> nat" where
  "desc_count enc ty bs =
     (if is_complete_type ty then 0
      else (case desc_ptr enc bs of Some (MP_Addr blk off) \<Rightarrow> 1 | _ \<Rightarrow> 0))"

lemma piece_reach_card:
  assumes venc: "valid_encoding enc" and rep: "rep_val env enc hmap mem ty v bs"
    and ow: "val_owned env enc mem ty v bs"
    and view: "\<not> is_complete_type ty \<Longrightarrow> \<exists>e dims. ty = CoreTy_Array e dims \<and> \<not> dims_all_fixed dims"
  shows "finite (piece_reach env enc mem ty v bs)"
    and "card (piece_reach env enc mem ty v bs) + desc_count enc ty bs = nblk env ty v"
proof -
  note rc = reach_card[OF venc rep ow]
  show "finite (piece_reach env enc mem ty v bs)" using rc unfolding piece_reach_def by simp
  show "card (piece_reach env enc mem ty v bs) + desc_count enc ty bs = nblk env ty v"
  proof (cases "is_complete_type ty")
    case True
    then show ?thesis using rc unfolding piece_reach_def desc_count_def by simp
  next
    case False
    from view[OF False] obtain e dims where ty: "ty = CoreTy_Array e dims" and nf: "\<not> dims_all_fixed dims" by blast
    from rep[unfolded ty] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) simp_all
    show ?thesis
    proof (cases "desc_ptr enc bs")
      case None
      then show ?thesis using rc False unfolding piece_reach_def desc_count_def by simp
    next
      case (Some p)
      show ?thesis
      proof (cases p)
        case MP_Null
        then show ?thesis using rc False Some unfolding piece_reach_def desc_count_def by simp
      next
        case (MP_Addr blk off)
        have bin: "blk \<in> reach_blocks env enc mem ty v bs"
          using Some MP_Addr nf unfolding ty v desc_ptr_def by simp
        have S: "Suc (card (reach_blocks env enc mem ty v bs - {blk})) = card (reach_blocks env enc mem ty v bs)"
          by (rule card_Suc_Diff1[OF conjunct1[OF rc] bin])
        have pr: "piece_reach env enc mem ty v bs = reach_blocks env enc mem ty v bs - {blk}"
          unfolding piece_reach_def using False Some MP_Addr by simp
        have dc: "desc_count enc ty bs = 1" unfolding desc_count_def using False Some MP_Addr by simp
        show ?thesis unfolding pr dc using S conjunct2[OF rc] by linarith
      qed
    qed
  qed
qed

(* Core's updates at paths that are apart, counted: each changes the number
   of blocks by the difference between the new part and the old one
   (nblk_update), and leaves the old parts of the others in place. *)
lemma nblk_rupds:
  fixes pu :: "nat \<Rightarrow> LValuePath list \<times> CoreValue"
  assumes "rupds v (map pu ns) = Some w" and "paths_apart (map pu ns)" and "value_has_type env v ty"
    and "\<forall>n \<in> set ns. \<exists>ty' vo. type_at_path env ty (fst (pu n)) = Some ty'
            \<and> get_value_at_path v (fst (pu n)) = Inr vo \<and> value_has_type env (snd (pu n)) ty'
            \<and> old n = nblk env ty' vo \<and> new n = nblk env ty' (snd (pu n))"
  shows "nblk env ty w + sum_list (map old ns) = nblk env ty v + sum_list (map new ns)"
  using assms
proof (induction ns arbitrary: v)
  case Nil
  then show ?case by simp
next
  case (Cons n ns)
  from Cons.prems(1) obtain v1 where upd: "update_value_at_path v (fst (pu n)) (snd (pu n)) = Inr v1"
    and r: "rupds v1 (map pu ns) = Some w" by (auto split: sum.splits)
  from Cons.prems(2) have ap: "\<forall>qu \<in> set (map pu ns). \<not> path_prefix (strip_casts (fst (pu n))) (strip_casts (fst qu))
                                         \<and> \<not> path_prefix (strip_casts (fst qu)) (strip_casts (fst (pu n)))"
    and pa: "paths_apart (map pu ns)" by simp_all
  from Cons.prems(4) obtain ty' vo where tp: "type_at_path env ty (fst (pu n)) = Some ty'"
    and gv: "get_value_at_path v (fst (pu n)) = Inr vo" and nt: "value_has_type env (snd (pu n)) ty'"
    and o: "old n = nblk env ty' vo" and nw: "new n = nblk env ty' (snd (pu n))" by auto
  have vt1: "value_has_type env v1 ty" by (rule update_value_at_path_preserves_type[OF Cons.prems(3) upd tp nt])
  have rest: "\<forall>l \<in> set ns. \<exists>ty' vo. type_at_path env ty (fst (pu l)) = Some ty'
            \<and> get_value_at_path v1 (fst (pu l)) = Inr vo \<and> value_has_type env (snd (pu l)) ty'
            \<and> old l = nblk env ty' vo \<and> new l = nblk env ty' (snd (pu l))"
  proof
    fix l assume l: "l \<in> set ns"
    from Cons.prems(4) l obtain tyl vl where a: "type_at_path env ty (fst (pu l)) = Some tyl"
      and g: "get_value_at_path v (fst (pu l)) = Inr vl" and b: "value_has_type env (snd (pu l)) tyl"
      and c: "old l = nblk env tyl vl" and d: "new l = nblk env tyl (snd (pu l))" by auto
    from ap l have n1: "\<not> path_prefix (strip_casts (fst (pu n))) (strip_casts (fst (pu l)))"
      and n2: "\<not> path_prefix (strip_casts (fst (pu l))) (strip_casts (fst (pu n)))" by auto
    have "get_value_at_path v1 (fst (pu l)) = Inr vl" by (rule update_get_other[OF upd n1 n2 g])
    with a b c d show "\<exists>ty' vo. type_at_path env ty (fst (pu l)) = Some ty'
            \<and> get_value_at_path v1 (fst (pu l)) = Inr vo \<and> value_has_type env (snd (pu l)) ty'
            \<and> old l = nblk env ty' vo \<and> new l = nblk env ty' (snd (pu l))" by blast
  qed
  note IH = Cons.IH[OF r pa vt1 rest]
  note U = nblk_update[OF Cons.prems(3) tp gv upd]
  from IH U o nw show ?case by simp
qed

(* The elements of a list that satisfy a predicate, by their positions. *)
lemma filter_nth_upt: "filter P xs = map ((!) xs) (filter (\<lambda>i. P (xs ! i)) [0..<length xs])"
proof (induction xs rule: rev_induct)
  case Nil
  show ?case by simp
next
  case (snoc x xs)
  have a: "filter (\<lambda>i. P ((xs @ [x]) ! i)) [0..<length xs] = filter (\<lambda>i. P (xs ! i)) [0..<length xs]"
    by (rule filter_cong) (auto simp: nth_append)
  have b: "map ((!) (xs @ [x])) (filter (\<lambda>i. P (xs ! i)) [0..<length xs])
           = map ((!) xs) (filter (\<lambda>i. P (xs ! i)) [0..<length xs])"
    by (rule map_cong) (auto simp: nth_append)
  show ?case using snoc.IH a b by simp
qed

(* The updates that a well typed Core function hands back have the types of
   the ref parameters. *)
lemma ref_updates_typed:
  assumes wt: "extern_fun_well_typed env info E" and len: "length tys = length (FI_TyArgs info)"
    and tok: "\<forall>ty \<in> set tys. type_tyvars ty = {} \<and> is_well_kinded env ty"
    and vty: "list_all2 (value_has_type env) vs (map fst (inst_param_types info tys))"
    and Er: "E w tys vs = Some (w', us, v)"
  shows "\<forall>n < length (ref_params info). value_has_type env (us ! n) (ref_ty info tys n)"
proof (intro allI impI)
  fix n assume n: "n < length (ref_params info)"
  let ?S = "fmap_of_list (zip (FI_TyArgs info) tys)"
  have e1: "map fst (inst_param_types info tys) = map (\<lambda>(ty, _). apply_subst ?S ty) (FI_TmArgs info)"
    unfolding inst_param_types_def by (simp add: split_beta)
  have ut: "list_all2 (value_has_type env) us
              (map (\<lambda>(ty, _). apply_subst ?S ty) (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs info)))"
    by (rule wt[unfolded extern_fun_well_typed_def Let_def, rule_format,
                 OF conjI[OF len conjI[OF tok vty[unfolded e1]]] Er, THEN conjunct2])
  have fl: "filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs info) = map ((!) (FI_TmArgs info)) (ref_params info)"
    unfolding ref_params_def filter_nth_upt[of "\<lambda>(_, vor, _). vor = Ref" "FI_TmArgs info"]
    by (simp add: split_beta)
  have i: "ref_params info ! n < length (FI_TmArgs info)"
  proof -
    have "ref_params info ! n \<in> set (ref_params info)" using n by simp
    then show ?thesis unfolding ref_params_def by simp
  qed
  from list_all2_nthD2[OF ut[unfolded fl], of n] n
  have "value_has_type env (us ! n) (apply_subst ?S (fst (FI_TmArgs info ! (ref_params info ! n))))"
    by (simp add: split_beta)
  then show "value_has_type env (us ! n) (ref_ty info tys n)"
    unfolding ref_ty_def inst_param_types_def using i by (simp add: split_beta)
qed


section \<open>The caller's state after the model ran\<close>

(* The setting: the entry (ext_entry), the results of the Core function, the
   state st' that the updates of the ref arguments give, and the memory mem'
   that the model handed back, with what extern_rep says of it; the updates
   have the types of the ref parameters; and when the simulation is tight,
   what extern_no_leak says of the memory. *)
locale ext_exit = ext_entry +
  fixes E and w' and us and v and st' and mem' and r
  assumes Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    and fk: "frame_kept (pieces_R cs.xpcs) (pieces_X cs.xpcs) (MS_Mem ms1) mem'"
    and nx: "MM_Next (MS_Mem ms1) \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info (map (ity st) tys) vs (MS_Mem ms1) mem' rvals avals us v r"
    and ust: "\<forall>n < length (ref_params info). value_has_type genv (us ! n) (ref_ty info (map (ity st) tys) n)"
    and nl1: "tight \<longrightarrow> (\<forall>b. MM_Next (MS_Mem ms1) \<le> b \<longrightarrow> b \<in> live_blocks mem'
                 \<longrightarrow> b \<in> results_X genv enc info (map (ity st) tys) mem' avals us)"
    and nl2: "tight \<longrightarrow> (\<forall>b \<in> pieces_X cs.xpcs. b \<in> live_blocks mem'
                 \<longrightarrow> b \<in> results_X genv enc info (map (ity st) tys) mem' avals us)"
begin

subsection \<open>The states\<close>

(* The memory of the call with the return buffer as the model left it: the
   caller's relation and invariant hold in it as in ms1 (ce_caller_inv), and
   from it the model's memory is one that the caller's frame clause allows. *)
definition xmemE :: MMem where
  "xmemE = (case R of
              None \<Rightarrow> MS_Mem ms1
            | Some rr \<Rightarrow> (case fmlookup (MM_Blocks mem') (fst rr) of
                            None \<Rightarrow> MS_Mem ms1
                          | Some data \<Rightarrow> (MS_Mem ms1) \<lparr> MM_Blocks := fmupd (fst rr) data (MM_Blocks (MS_Mem ms1)) \<rparr>))"

abbreviation "xmsE \<equiv> ms1 \<lparr> MS_Mem := xmemE \<rparr>"
abbreviation "xms2 \<equiv> ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>"

(* The heap blocks after the call: those that no piece of the call reached,
   and what the updates reach. *)
definition xnew :: "nat \<Rightarrow> nat set" where
  "xnew n = snd (ptr_piece genv enc mem' (ref_ty info (map (ity st) tys) n) (us ! n) (ref_ptr info avals n))"

definition xH2 :: "nat set" where
  "xH2 = (FM_Heap fm - pieces_X cs.xpcs) \<union> (\<Union>n < length (ref_params info). xnew n)"

lemma xx_st': "st' = st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>"
  by (rule trans[OF apply_ref_updates_store[OF aru]]) simp

lemma xx_len: "length (IS_Store st') = length (IS_Store st)"
  using apply_ref_updates_frame[OF aru] by simp

(* The return buffer: an old block outside F1, live after the call. *)
lemma xx_buf:
  assumes Rr: "R = Some rr"
  shows "fst rr < MM_Next (MS_Mem ms1)" and "fst rr \<notin> F1" and "fst rr \<notin> frame_X fm st ms1"
    and "\<exists>data. fmlookup (MM_Blocks mem') (fst rr) = Some data"
proof -
  from Rr rnone have rk: "ret_kind (FI_ReturnType info) = RK_Buf" by auto
  from rbuf[rule_format, OF rk] Rr obtain b where rr: "rr = (b, 0)" and b1: "b < MM_Next (MS_Mem ms1)"
    and bF: "b \<notin> F1"
    and pr: "ptr_range_ok (MS_Mem ms1) (MP_Addr b 0) (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
    by auto
  show "fst rr < MM_Next (MS_Mem ms1)" and "fst rr \<notin> F1" using b1 bF rr by simp_all
  show "fst rr \<notin> frame_X fm st ms1" using frame_X_foot[OF fr si] F1 bF rr by auto
  from pr obtain data where l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data"
    by (auto simp: ptr_range_ok_def split: option.splits)
  have bX: "b \<notin> pieces_X cs.xpcs" using xe_X ce_X_old F1 bF by blast
  from frame_kept_live[OF fk l1 bX] show "\<exists>data. fmlookup (MM_Blocks mem') (fst rr) = Some data"
    unfolding rr by auto
qed

lemma xx_E:
  shows xx_nxE: "MM_Next xmemE = MM_Next (MS_Mem ms1)"
    and xx_sameE: "\<forall>b. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
                     fmlookup (MM_Blocks xmemE) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and xx_bufE: "\<forall>rr. R = Some rr \<longrightarrow> fmlookup (MM_Blocks xmemE) (fst rr) = fmlookup (MM_Blocks mem') (fst rr)"
    and xx_wfE: "mem_wf xmemE"
proof -
  show "MM_Next xmemE = MM_Next (MS_Mem ms1)"
    unfolding xmemE_def by (simp split: option.splits)
  show "\<forall>b. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
            fmlookup (MM_Blocks xmemE) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    unfolding xmemE_def by (auto split: option.splits)
  show "\<forall>rr. R = Some rr \<longrightarrow> fmlookup (MM_Blocks xmemE) (fst rr) = fmlookup (MM_Blocks mem') (fst rr)"
  proof (intro allI impI)
    fix rr assume Rr: "R = Some rr"
    from xx_buf(4)[OF Rr] obtain data where "fmlookup (MM_Blocks mem') (fst rr) = Some data" by blast
    then show "fmlookup (MM_Blocks xmemE) (fst rr) = fmlookup (MM_Blocks mem') (fst rr)"
      unfolding xmemE_def by (simp add: Rr)
  qed
  show "mem_wf xmemE"
  proof (cases R)
    case None
    then show ?thesis unfolding xmemE_def using fr_mem_wf[OF fr] by simp
  next
    case (Some rr)
    from xx_buf(1)[OF Some] fr_mem_wf[OF fr] show ?thesis
      unfolding xmemE_def mem_wf_def by (auto simp: Some split: option.splits)
  qed
qed

lemma xx_liveE: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks xmemE) b \<noteq> None"
proof (intro allI impI)
  fix b assume lv: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
  show "fmlookup (MM_Blocks xmemE) b \<noteq> None"
  proof (cases "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr")
    case True
    with xx_sameE lv show ?thesis by simp
  next
    case False
    then obtain rr where Rr: "R = Some rr" and b: "b = fst rr" by blast
    from xx_buf(4)[OF Rr] xx_bufE Rr show ?thesis unfolding b by auto
  qed
qed

(* The caller's relation and invariant with the buffer as the model left
   it. *)
lemma xx_caller:
  shows xx_frE: "frame_rel cg fm st xmsE" and xx_siE: "stmt_inv cg fm st xmsE"
    and xx_RE: "frame_R fm st xmsE = frame_R fm st ms1" and xx_XE: "frame_X fm st xmsE = frame_X fm st ms1"
proof -
  have sameE: "\<forall>b. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
                 fmlookup (MM_Blocks (MS_Mem xmsE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    using xx_sameE by simp
  note ci = ce_caller_inv[where msE = xmsE, OF _ _ _ _ _ _ sameE]
  show "frame_rel cg fm st xmsE" by (rule ci(1)) (simp_all add: xx_nxE xx_wfE)
  show "stmt_inv cg fm st xmsE" by (rule ci(2)) (simp_all add: xx_nxE xx_wfE)
  show "frame_R fm st xmsE = frame_R fm st ms1" by (rule ci(3)) (simp_all add: xx_nxE xx_wfE)
  show "frame_X fm st xmsE = frame_X fm st ms1" by (rule ci(4)) (simp_all add: xx_nxE xx_wfE)
qed


subsection \<open>The frame clause\<close>

(* What the model left alone, in terms of the caller's write set: the pieces
   of the call are inside it (ce_R_inside, ce_X_sub). *)
lemma xx_kept: "frame_kept (frame_R fm st ms1) (frame_X fm st ms1) xmemE mem'"
  unfolding frame_kept_def
proof (intro conjI allI impI)
  fix b data assume lk: "fmlookup (MM_Blocks xmemE) b = Some data" and bX: "b \<notin> frame_X fm st ms1"
  show "\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
          \<and> (\<forall>n < length data.
                (\<forall>(p, len) \<in> frame_R fm st ms1. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> n \<and> n < ofs + len))
                \<longrightarrow> data' ! n = data ! n)"
  proof (cases "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr")
    case False
    then obtain rr where Rr: "R = Some rr" and b: "b = fst rr" by blast
    from xx_bufE Rr lk have "fmlookup (MM_Blocks mem') b = Some data" unfolding b by simp
    then show ?thesis by simp
  next
    case nb: True
    with xx_sameE lk have l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data" by simp
    have bX': "b \<notin> pieces_X cs.xpcs" using xe_X ce_X_sub bX by blast
    from frame_kept_live[OF fk l1 bX'] obtain data' where l': "fmlookup (MM_Blocks mem') b = Some data'"
      and len: "length data' = length data"
      and eqs: "\<forall>n < length data.
                  (\<forall>ofs len. (MP_Addr b ofs, len) \<in> pieces_R cs.xpcs \<longrightarrow> \<not> (ofs \<le> n \<and> n < ofs + len))
                  \<longrightarrow> data' ! n = data ! n"
      by blast
    have "data' ! n = data ! n"
      if n: "n < length data"
        and out: "\<forall>(p, len) \<in> frame_R fm st ms1. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> n \<and> n < ofs + len)" for n
    proof (rule eqs[rule_format, OF n])
      fix ofs len assume rin: "(MP_Addr b ofs, len) \<in> pieces_R cs.xpcs"
      from xe_R[OF rin] nb have "(MP_Addr b ofs, len) \<in> frame_R fmn stn ms0" by auto
      from ce_R_inside[OF this] obtain rg0 where r0: "rg0 \<in> frame_R fm st ms1"
        and ins: "inside (MP_Addr b ofs, len) rg0 (frame_X fm st ms1)" by blast
      from ins[unfolded inside_def, rule_format, of b ofs] bX obtain off1 where
        f0: "fst rg0 = MP_Addr b off1" and le1: "off1 \<le> ofs" and le2: "ofs + len \<le> off1 + snd rg0" by auto
      have "(MP_Addr b off1, snd rg0) \<in> frame_R fm st ms1" using r0 f0 by (metis prod.collapse)
      with out have "\<not> (off1 \<le> n \<and> n < off1 + snd rg0)" by blast
      with le1 le2 show "\<not> (ofs \<le> n \<and> n < ofs + len)" by auto
    qed
    with l' len show ?thesis by blast
  qed
next
  fix b assume b: "b < MM_Next xmemE" and dead: "fmlookup (MM_Blocks xmemE) b = None"
  have nb: "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr"
  proof (intro allI impI notI)
    fix rr assume Rr: "R = Some rr" and "b = fst rr"
    with xx_bufE xx_buf(4)[OF Rr] dead show False by auto
  qed
  with xx_sameE dead have "fmlookup (MM_Blocks (MS_Mem ms1)) b = None" by simp
  with fk b[unfolded xx_nxE] show "fmlookup (MM_Blocks mem') b = None" unfolding frame_kept_def by blast
qed

lemma xx_ef: "ext_frame (frame_R fm st ms1) (frame_X fm st ms1) xmsE xms2"
  unfolding ext_frame_def
proof (intro conjI)
  show "MS_Globals xms2 = MS_Globals xmsE" by simp
  show "vars_le xmsE xms2" unfolding vars_le_def MiniCSemantics.lookup_var_def by (auto split: option.splits)
  show "MM_Next (MS_Mem xmsE) \<le> MM_Next (MS_Mem xms2)" using nx xx_nxE by simp
  show "frame_kept (frame_R fm st ms1) (frame_X fm st ms1) (MS_Mem xmsE) (MS_Mem xms2)" using xx_kept by simp
  show "\<exists>new. MS_Stack xms2 = new @ MS_Stack xmsE \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem xmsE) \<le> b \<and> b < MM_Next (MS_Mem xms2)
                \<and> fmlookup (MM_Blocks (MS_Mem xms2)) b \<noteq> None)"
    by (rule exI[of _ "[]"]) simp
  show "mem_wf (MS_Mem xmsE) \<longrightarrow> mem_wf (MS_Mem xms2)" using wf' by simp
qed


subsection \<open>The locations that are updated\<close>

lemma xx_loc:
  assumes "l \<in> set (map (\<lambda>i. projr (rrs ! i)) (ref_params info))"
  shows "fst l \<in> FM_Mut fm"
    and "fst l \<in> fm_own fm st \<or> (\<exists>p0 q0 rest. (fst l, p0, q0) \<in> FM_Wr fm \<and> snd l = p0 @ rest)"
proof -
  from assms obtain i where i: "i \<in> set (ref_params info)" and l: "l = projr (rrs ! i)" by auto
  from i have iN: "i < length (FI_TmArgs info)" and ir: "fst (snd (FI_TmArgs info ! i)) = Ref"
    by (simp_all add: ref_params_mem)
  from xe_ref[OF iN ir] obtain a p where rk: "rrs ! i = Inr (a, p)"
    and lv: "interp_lvalue d k True st (args ! i) = Inr (a, p)" and am: "a \<in> FM_Mut fm" by blast
  have le: "l = (a, p)" unfolding l rk by simp
  show "fst l \<in> FM_Mut fm" unfolding le using am by simp
  show "fst l \<in> fm_own fm st \<or> (\<exists>p0 q0 rest. (fst l, p0, q0) \<in> FM_Wr fm \<and> snd l = p0 @ rest)"
    unfolding le using lvalue_writable(1)[OF fr si lv] by simp
qed

lemma xx_nm:
  assumes "c \<notin> FM_Mut fm"
  shows "IS_Store st' ! c = IS_Store st ! c"
proof -
  have "c \<notin> fst ` set (map (\<lambda>i. projr (rrs ! i)) (ref_params info))" using xx_loc(1) assms by blast
  with apply_ref_updates_frame[OF aru] show ?thesis by simp
qed

(* The targets and the kept paths of the caller are valid after the
   updates. *)
lemma xx_tgt:
  assumes t: "(a, pa, q1) \<in> FM_Wr fm"
  shows "\<exists>v. get_value_at_path (IS_Store st' ! a) pa = Inr v"
proof -
  note TF = target_facts[OF fr si t]
  from TF(8) obtain v0 where g0: "get_value_at_path (IS_Store (st \<lparr> IS_World := w' \<rparr>) ! a) pa = Inr v0" by auto
  note TO = si_targets[OF si, unfolded targets_ok_def, THEN conjunct2, rule_format]
  show ?thesis
  proof (rule apply_ref_updates_valid[OF aru g0], intro ballI)
    fix l assume l: "l \<in> set (map (\<lambda>i. projr (rrs ! i)) (ref_params info))"
    from xx_loc(2)[OF l] show "fst l \<noteq> a \<or> (\<exists>rest. snd l = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, snd l)"
    proof
      assume "fst l \<in> fm_own fm st"
      with fm_ownD(1)[of "fst l" fm st] TF(1) show ?thesis by auto
    next
      assume "\<exists>p0 q0 rest. (fst l, p0, q0) \<in> FM_Wr fm \<and> snd l = p0 @ rest"
      then obtain p0 q0 rest where t0: "(fst l, p0, q0) \<in> FM_Wr fm" and le: "snd l = p0 @ rest" by blast
      show ?thesis
      proof (cases "fst l = a")
        case False
        then show ?thesis by blast
      next
        case True
        show ?thesis
        proof (cases "(pa, q1) = (p0, q0)")
          case e: True
          then show ?thesis using le by blast
        next
          case ne: False
          have "\<not> lvalues_alias (a, pa) (a, p0)" by (rule TO[OF t t0[unfolded True] ne])
          from not_alias_extend[OF this] show ?thesis unfolding le by blast
        qed
      qed
    qed
  qed
qed

lemma xx_keep:
  assumes kp: "(a, pa) \<in> FM_Keep fm"
  shows "\<exists>v. get_value_at_path (IS_Store st' ! a) pa = Inr v"
proof -
  note K = keep_okD[OF si_keep[OF si] kp]
  from K(2) obtain v0 where g0: "get_value_at_path (IS_Store (st \<lparr> IS_World := w' \<rparr>) ! a) pa = Inr v0" by auto
  show ?thesis
  proof (rule apply_ref_updates_valid[OF aru g0], intro ballI)
    fix l assume l: "l \<in> set (map (\<lambda>i. projr (rrs ! i)) (ref_params info))"
    from xx_loc(2)[OF l] show "fst l \<noteq> a \<or> (\<exists>rest. snd l = pa @ rest) \<or> \<not> lvalues_alias (a, pa) (a, snd l)"
    proof
      assume "fst l \<in> fm_own fm st"
      with fm_ownD(1)[of "fst l" fm st] K(1) show ?thesis by auto
    next
      assume "\<exists>p0 q0 rest. (fst l, p0, q0) \<in> FM_Wr fm \<and> snd l = p0 @ rest"
      then obtain p0 q0 rest where t0: "(fst l, p0, q0) \<in> FM_Wr fm" and le: "snd l = p0 @ rest" by blast
      show ?thesis
      proof (cases "fst l = a")
        case False
        then show ?thesis by blast
      next
        case True
        from K(3)[OF t0[unfolded True]] show ?thesis
        proof
          assume "\<exists>r. p0 = pa @ r"
          then obtain r0 where "p0 = pa @ r0" ..
          then have "snd l = pa @ (r0 @ rest)" using le by simp
          then show ?thesis by blast
        next
          assume "\<not> lvalues_alias (a, pa) (a, p0)"
          from not_alias_extend[OF this] show ?thesis unfolding le by blast
        qed
      qed
    qed
  qed
qed


subsection \<open>What is protected\<close>

(* A protected cell is as it was in every state that the frame clause
   allows (prot_in_frozen). *)
lemma xx_prot:
  assumes pr: "prot_ok fm st xmsE ty0 v0 r0" and cr: "cell_rep genv enc hmap (MS_Mem xmsE) ty0 v0 r0"
  shows "cell_rep genv enc hmap mem' ty0 v0 r0
       \<and> cell_reach genv enc mem' ty0 v0 r0 = cell_reach genv enc (MS_Mem xmsE) ty0 v0 r0
       \<and> cell_ranges mem' ty0 v0 r0 = cell_ranges (MS_Mem xmsE) ty0 v0 r0"
proof -
  from cr obtain bs where rd: "mem_read (MS_Mem xmsE) (region_ptr r0) (gsz genv enc ty0) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem xmsE) ty0 v0 bs" by (rule cell_rep_bytes)
  have pin: "ptr_in UNIV (region_ptr r0)" by (cases r0) (simp add: region_ptr_def)
  have va: "val_at UNIV xmsE (region_ptr r0) ty0 v0" unfolding val_at_def using pin rd rep by blast
  have ef: "ext_frame (frame_R fm st xmsE \<union> {}) (frame_X fm st xmsE) xmsE xms2"
    using xx_ef unfolding xx_RE xx_XE by simp
  have fz: "frozen UNIV (MS_Mem xmsE) (MS_Mem xms2) ty0 v0 (region_ptr r0)"
    by (rule prot_in_frozen[OF pr[unfolded prot_ok_in] va ef]) simp
  from fz obtain bs' where rd0: "mem_read (MS_Mem xmsE) (region_ptr r0) (gsz genv enc ty0) = Some bs'"
    and rd': "mem_read (MS_Mem xms2) (region_ptr r0) (gsz genv enc ty0) = Some bs'"
    and rep': "rep_val genv enc hmap (MS_Mem xms2) ty0 v0 bs'"
    and rr: "reach_ranges genv enc (MS_Mem xms2) ty0 v0 bs' = reach_ranges genv enc (MS_Mem xmsE) ty0 v0 bs'"
    and rb: "reach_blocks genv enc (MS_Mem xms2) ty0 v0 bs' = reach_blocks genv enc (MS_Mem xmsE) ty0 v0 bs'"
    by (rule frozenE)
  have be: "bs' = bs" using rd rd0 by simp
  have rdm: "mem_read mem' (region_ptr r0) (gsz genv enc ty0) = Some bs" using rd' be by simp
  have "cell_rep genv enc hmap mem' ty0 v0 r0"
    unfolding cell_rep_def region_bytes_def using rdm rep' be by simp
  moreover have "cell_reach genv enc mem' ty0 v0 r0 = cell_reach genv enc (MS_Mem xmsE) ty0 v0 r0"
    unfolding cell_reach_def region_bytes_def using rdm rd rb be by simp
  moreover have "cell_ranges mem' ty0 v0 r0 = cell_ranges (MS_Mem xmsE) ty0 v0 r0"
    unfolding cell_ranges_def region_bytes_def using rdm rd rr be by simp
  ultimately show ?thesis by blast
qed


subsection \<open>The heap blocks\<close>

lemma xx_new:
  assumes n: "n < length (ref_params info)"
  shows "xnew n \<subseteq> pieces_X cs.xpcs \<union> {MM_Next (MS_Mem ms1) ..}" and "xnew n \<subseteq> {..<MM_Next mem'}"
proof -
  let ?ty = "ref_ty info (map (ity st) tys) n"
  from res[unfolded results_rep_def, THEN conjunct2, THEN conjunct1, rule_format, OF n] obtain bs where
    rd: "mem_read mem' (ref_ptr info avals n) (gsz genv enc ?ty) = Some bs"
    and rep: "rep_val genv enc hmap mem' ?ty (us ! n) bs"
    and sub: "piece_reach genv enc mem' ?ty (us ! n) bs
              \<subseteq> pieces_X (call_pieces genv enc info (map (ity st) tys) vs (MS_Mem ms1) rvals avals)
                \<union> {MM_Next (MS_Mem ms1) ..}"
    by blast
  have xn: "xnew n = piece_reach genv enc mem' ?ty (us ! n) bs" unfolding xnew_def ptr_piece_def rd by simp
  show "xnew n \<subseteq> pieces_X cs.xpcs \<union> {MM_Next (MS_Mem ms1) ..}" unfolding xn cs.xpcs_def by (rule sub)
  have "piece_reach genv enc mem' ?ty (us ! n) bs \<subseteq> reach_blocks genv enc mem' ?ty (us ! n) bs"
    unfolding piece_reach_def by auto
  with rep_val_reach_below[OF venc rep wf'] show "xnew n \<subseteq> {..<MM_Next mem'}" unfolding xn by blast
qed

lemma xx_X_heap: "pieces_X cs.xpcs \<subseteq> frame_X fm st ms1"
  using xe_X ce_X_sub by blast

lemma xx_hsub: "xH2 \<subseteq> FM_Heap fm \<union> {MM_Next (MS_Mem xmsE) ..< MM_Next mem'}"
proof
  fix b assume "b \<in> xH2"
  then consider "b \<in> FM_Heap fm" | n where "n < length (ref_params info)" "b \<in> xnew n"
    unfolding xH2_def by auto
  then show "b \<in> FM_Heap fm \<union> {MM_Next (MS_Mem xmsE) ..< MM_Next mem'}"
  proof cases
    case 1
    then show ?thesis by simp
  next
    case (2 n)
    from xx_new[OF 2(1)] 2(2) have "b \<in> pieces_X cs.xpcs \<or> MM_Next (MS_Mem ms1) \<le> b" and "b < MM_Next mem'"
      by auto
    with xx_X_heap frame_X_heap[OF si] show ?thesis by (auto simp: xx_nxE)
  qed
qed

lemma xx_hkeep: "FM_Heap fm - frame_X fm st xmsE \<subseteq> xH2"
  unfolding xH2_def xx_XE using xx_X_heap by blast


subsection \<open>The locations of the ref arguments, as the caller sees them\<close>

(* The n-th ref argument: its location, the blocks that its old value
   reached (the blocks of its piece), and those that the update reaches
   (xnew). *)
definition xloc :: "nat \<Rightarrow> nat \<times> LValuePath list" where
  "xloc n = projr (rrs ! (ref_params info ! n))"

definition xold :: "nat \<Rightarrow> nat set" where
  "xold n = snd (xpiece n)"

abbreviation xcr :: "nat \<Rightarrow> nat set" where
  "xcr c \<equiv> cell_reach genv enc (MS_Mem xmsE) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"

abbreviation xcr' :: "nat \<Rightarrow> nat set" where
  "xcr' c \<equiv> cell_reach genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)"

(* The ref arguments whose location is in the cell c. *)
definition xin :: "nat \<Rightarrow> nat set" where
  "xin c = {n. n < length (ref_params info) \<and> fst (xloc n) = c}"

lemma xx_X_old: "pieces_X cs.xpcs = (\<Union>n < length (ref_params info). xold n)"
  unfolding xe_pcs pieces_X_def xold_def by auto

lemma xx_agreeE: "mem_agree F1 (MS_Mem ms1) xmemE"
  unfolding mem_agree_def
proof
  fix b assume b: "b \<in> F1"
  have nb: "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr" using xx_buf(2) b by blast
  from xx_sameE nb show "fmlookup (MM_Blocks xmemE) b = fmlookup (MM_Blocks (MS_Mem ms1)) b" by simp
qed

(* The piece of the n-th ref argument is the piece of its location in the
   caller's frame, with the buffer as the model left it. *)
lemma xx_old_piece:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>a p q. xloc n = (a, p) \<and> a \<in> FM_Mut fm \<and> lv_place F1 fm xmsE a p q
           \<and> piece fm st xmsE (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))"
proof -
  let ?i = "ref_params info ! n"
  note rn = ref_params_nth[OF n]
  let ?ty = "ity st (apply_subst subst (fst (FI_TmArgs info ! ?i)))"
  from xe_ref[OF rn] obtain a p b off bs where rk: "rrs ! ?i = Inr (a, p)"
    and av: "avals ! ?i = MV_Ptr (MP_Addr b off)" and tw: "(a, p, MP_Addr b off) \<in> W"
    and lv: "interp_lvalue d k True st (args ! ?i) = Inr (a, p)"
    and am: "a \<in> FM_Mut fm" and alt: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ?ty"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! ?i)"
    and lp: "lv_place F1 fm ms1 a p (MP_Addr b off)" and bF: "b \<in> F1"
    and rd: "mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty (vs ! ?i) bs"
    and pc: "piece fmn stn ms0 (WT_Target a p (MP_Addr b off))
             = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    and reach: "reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! ?i) bs \<subseteq> F1"
    by (elim exE conjE)
  have ty: "ref_ty info (map (ity st) tys) n = ?ty" unfolding ref_ty_def by (rule cs.xs_ipar[OF rn(1)])
  have xp: "xpiece n = (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    unfolding ptr_piece_def ty ref_val_def ref_ptr_def av by (simp add: rd)
  have rdE: "mem_read xmemE (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
    using mem_read_agree_in[OF xx_agreeE, of "MP_Addr b off" "gsz genv enc ?ty"] bF rd by simp
  have ag: "blocks_agree (MS_Mem ms1) xmemE (reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    by (rule blocks_agree_subset[OF mem_agree_blocks[OF xx_agreeE] reach])
  have wr: "wr_reach xmemE ?ty (vs ! ?i) bs = wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs"
    unfolding wr_reach_def reach_blocks_agree[OF ag] ..
  have "piece fm st xmsE (WT_Target a p (MP_Addr b off))
        = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach xmemE ?ty (vs ! ?i) bs)"
    unfolding piece_def by (simp add: tp gv rdE)
  then have pcE: "piece fm st xmsE (WT_Target a p (MP_Addr b off)) = Some (fst (xpiece n), snd (xpiece n))"
    unfolding wr xp by simp
  have lpE: "lv_place F1 fm xmsE a p (MP_Addr b off)"
    using lp unfolding lv_place_def by (simp add: place_of_agree[OF xx_agreeE])
  have xl: "xloc n = (a, p)" unfolding xloc_def rk by simp
  show ?thesis using xl am lpE pcE by blast
qed

(* The n-th ref argument in full: its location, its place, its type and its
   bytes. *)
abbreviation xty :: "nat \<Rightarrow> CoreType" where
  "xty n \<equiv> ref_ty info (map (ity st) tys) n"

lemma xx_arg:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>a p q bs. xloc n = (a, p) \<and> a \<in> FM_Mut fm \<and> a < length (IS_Store st) \<and> q = ref_ptr info avals n
           \<and> place_of F1 genv enc xmemE (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q
           \<and> type_at_path genv (FM_Typing fm ! a) p = Some (xty n)
           \<and> get_value_at_path (IS_Store st ! a) p = Inr (ref_val info vs n)
           \<and> mem_read xmemE q (gsz genv enc (xty n)) = Some bs
           \<and> mem_read (MS_Mem ms1) q (gsz genv enc (xty n)) = Some bs
           \<and> xpiece n = (wr_range (xty n) q bs, wr_reach xmemE (xty n) (ref_val info vs n) bs)
           \<and> lv_place F1 fm xmsE a p q
           \<and> piece fm st xmsE (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))"
proof -
  let ?i = "ref_params info ! n"
  note rn = ref_params_nth[OF n]
  let ?ty = "ity st (apply_subst subst (fst (FI_TmArgs info ! ?i)))"
  from xe_ref[OF rn] obtain a p b off bs where rk: "rrs ! ?i = Inr (a, p)"
    and av: "avals ! ?i = MV_Ptr (MP_Addr b off)" and tw: "(a, p, MP_Addr b off) \<in> W"
    and lv: "interp_lvalue d k True st (args ! ?i) = Inr (a, p)"
    and am: "a \<in> FM_Mut fm" and alt: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ?ty"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! ?i)"
    and lp: "lv_place F1 fm ms1 a p (MP_Addr b off)" and bF: "b \<in> F1"
    and rd: "mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms1) ?ty (vs ! ?i) bs"
    and pc: "piece fmn stn ms0 (WT_Target a p (MP_Addr b off))
             = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    and reach: "reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! ?i) bs \<subseteq> F1"
    by (elim exE conjE)
  have ty: "xty n = ?ty" unfolding ref_ty_def by (rule cs.xs_ipar[OF rn(1)])
  have rdE: "mem_read xmemE (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
    using mem_read_agree_in[OF xx_agreeE, of "MP_Addr b off" "gsz genv enc ?ty"] bF rd by simp
  have ag: "blocks_agree (MS_Mem ms1) xmemE (reach_blocks genv enc (MS_Mem ms1) ?ty (vs ! ?i) bs)"
    by (rule blocks_agree_subset[OF mem_agree_blocks[OF xx_agreeE] reach])
  have wr: "wr_reach xmemE ?ty (vs ! ?i) bs = wr_reach (MS_Mem ms1) ?ty (vs ! ?i) bs"
    unfolding wr_reach_def reach_blocks_agree[OF ag] ..
  have xp: "xpiece n = (wr_range ?ty (MP_Addr b off) bs, wr_reach xmemE ?ty (vs ! ?i) bs)"
    unfolding ptr_piece_def ty ref_val_def ref_ptr_def av wr by (simp add: rd)
  have "piece fm st xmsE (WT_Target a p (MP_Addr b off))
        = Some (wr_range ?ty (MP_Addr b off) bs, wr_reach xmemE ?ty (vs ! ?i) bs)"
    unfolding piece_def by (simp add: tp gv rdE)
  then have pcE: "piece fm st xmsE (WT_Target a p (MP_Addr b off)) = Some (fst (xpiece n), snd (xpiece n))"
    unfolding xp by simp
  have lpE: "lv_place F1 fm xmsE a p (MP_Addr b off)"
    using lp unfolding lv_place_def by (simp add: place_of_agree[OF xx_agreeE])
  have po: "place_of F1 genv enc xmemE (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p (MP_Addr b off)"
    using lpE by (simp add: lv_place_plain[OF al])
  have xl: "xloc n = (a, p)" unfolding xloc_def rk by simp
  have qe: "MP_Addr b off = ref_ptr info avals n" unfolding ref_ptr_def av by simp
  have rv: "ref_val info vs n = vs ! ?i" unfolding ref_val_def ..
  show ?thesis
    by (rule exI[of _ a], rule exI[of _ p], rule exI[of _ "MP_Addr b off"], rule exI[of _ bs])
       (intro conjI xl am alt qe po tp[folded ty] gv[folded rv] rdE[folded ty] rd[folded ty]
              xp[folded ty rv] lpE pcE)
qed

(* What the hypothesis says of the n-th ref argument after the call. *)
lemma xx_res:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>bs'. mem_read mem' (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs'
           \<and> rep_val genv enc hmap mem' (xty n) (us ! n) bs'
           \<and> val_owned genv enc mem' (xty n) (us ! n) bs'
           \<and> xnew n = piece_reach genv enc mem' (xty n) (us ! n) bs'
           \<and> (\<not> is_complete_type (xty n) \<longrightarrow>
                 mem_read (MS_Mem ms1) (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs')"
proof -
  from res[unfolded results_rep_def, THEN conjunct2, THEN conjunct1, rule_format, OF n] obtain bs where
    rd: "mem_read mem' (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs"
    and rep: "rep_val genv enc hmap mem' (xty n) (us ! n) bs"
    and ow: "val_owned genv enc mem' (xty n) (us ! n) bs"
    and sub: "piece_reach genv enc mem' (xty n) (us ! n) bs
              \<subseteq> pieces_X (call_pieces genv enc info (map (ity st) tys) vs (MS_Mem ms1) rvals avals)
                \<union> {MM_Next (MS_Mem ms1) ..}"
    and inc: "\<not> is_complete_type (xty n) \<longrightarrow>
                 mem_read (MS_Mem ms1) (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs"
    by (elim exE conjE)
  have xn: "xnew n = piece_reach genv enc mem' (xty n) (us ! n) bs" unfolding xnew_def ptr_piece_def rd by simp
  from rd rep ow xn inc show ?thesis by blast
qed

(* A location of the caller that a ref argument does not alias is apart
   from the piece of the argument. *)
lemma xx_apart:
  assumes a: "a \<in> FM_Mut fm" and lp: "lv_place F1 fm xmsE a pL qL"
    and pc: "piece fm st xmsE (WT_Target a pL qL) = Some (rgL, XL)"
    and n: "n < length (ref_params info)"
    and na: "fst (xloc n) \<noteq> a \<or> \<not> lvalues_alias (a, pL) (a, snd (xloc n))"
  shows "ptr_regions_disjoint rgL (fst (xpiece n))" and "XL \<inter> xold n = {}"
    and "\<not> ptr_in (xold n) (fst rgL)" and "\<not> ptr_in XL (fst (fst (xpiece n)))"
proof -
  from xx_old_piece[OF n] obtain a2 p2 q2 where xl: "xloc n = (a2, p2)" and am2: "a2 \<in> FM_Mut fm"
    and lp2: "lv_place F1 fm xmsE a2 p2 q2"
    and pc2: "piece fm st xmsE (WT_Target a2 p2 q2) = Some (fst (xpiece n), snd (xpiece n))" by blast
  have "ptr_regions_disjoint rgL (fst (xpiece n)) \<and> XL \<inter> snd (xpiece n) = {}
        \<and> \<not> ptr_in (snd (xpiece n)) (fst rgL) \<and> \<not> ptr_in XL (fst (fst (xpiece n)))"
  proof (cases "a2 = a")
    case True
    from na have nal: "\<not> lvalues_alias (a, pL) (a, p2)" unfolding xl True by simp
    then have nal2: "\<not> lvalues_alias (a, p2) (a, pL)" using lvalues_alias_sym by blast
    note A = loc_pieces_apart[OF xx_frE a lp lp2[unfolded True] nal pc pc2[unfolded True]]
    note B = loc_pieces_apart[OF xx_frE a lp2[unfolded True] lp nal2 pc2[unfolded True] pc]
    from A B(3) show ?thesis by simp
  next
    case False
    then have ne: "a \<noteq> a2" by simp
    note A = cells_pieces_apart[OF xx_frE a am2 ne lp lp2 pc pc2]
    note B = cells_pieces_apart[OF xx_frE am2 a False lp2 lp pc2 pc]
    from A B(3) show ?thesis by simp
  qed
  then show "ptr_regions_disjoint rgL (fst (xpiece n))" and "XL \<inter> xold n = {}"
    and "\<not> ptr_in (xold n) (fst rgL)" and "\<not> ptr_in XL (fst (fst (xpiece n)))" unfolding xold_def by blast+
qed

(* Two ref arguments have locations that do not alias. *)
lemma xx_loc_ne:
  assumes n: "n < length (ref_params info)" and l: "l < length (ref_params info)" and ne: "n \<noteq> l"
  shows "\<not> lvalues_alias (xloc n) (xloc l)"
proof -
  note rn = ref_params_nth[OF n] and rl = ref_params_nth[OF l]
  from xe_ref[OF rn] obtain a p where rk: "rrs ! (ref_params info ! n) = Inr (a, p)" by blast
  from xe_ref[OF rl] obtain a2 p2 where rk2: "rrs ! (ref_params info ! l) = Inr (a2, p2)" by blast
  have ij: "ref_params info ! n \<noteq> ref_params info ! l"
    using ne n l ref_params_distinct[of info] by (simp add: nth_eq_iff_index_eq)
  have "\<not> lvalues_alias (a, p) (a2, p2)" by (rule xe_ref_ne[OF rn rl(1) ij rk rk2])
  then show ?thesis unfolding xloc_def rk rk2 by simp
qed


subsection \<open>The updates of the ref arguments in one cell, in Core\<close>

definition xns :: "nat \<Rightarrow> nat list" where
  "xns c = filter (\<lambda>n. fst (xloc n) = c) [0..<length (ref_params info)]"

definition xpu :: "nat \<Rightarrow> LValuePath list \<times> CoreValue" where
  "xpu n = (snd (xloc n), us ! n)"

lemma xx_us_len: "length us = length (ref_params info)"
  by (rule res[unfolded results_rep_def, THEN conjunct1])

lemma xx_rupds:
  assumes c: "c < length (IS_Store st)"
  shows "rupds (IS_Store st ! c) (map xpu (xns c)) = Some (IS_Store st' ! c)"
proof -
  let ?locs = "map (\<lambda>i. projr (rrs ! i)) (ref_params info)"
  have z: "zip ?locs us = map (\<lambda>n. (xloc n, us ! n)) [0..<length (ref_params info)]"
    by (rule nth_equalityI) (simp_all add: xx_us_len xloc_def)
  have "map (\<lambda>lu. (snd (fst lu), snd lu)) (filter (\<lambda>lu. fst (fst lu) = c) (zip ?locs us)) = map xpu (xns c)"
    unfolding z xns_def filter_map map_map by (simp add: comp_def xpu_def)
  with apply_ref_updates_cell[OF aru, of c] c show ?thesis by simp
qed

lemma xx_paths_apart: "paths_apart (map xpu (xns c))"
proof (rule paths_apart_map)
  show "distinct (xns c)" unfolding xns_def by simp
  show "\<forall>n \<in> set (xns c). \<forall>l \<in> set (xns c). n \<noteq> l \<longrightarrow>
          \<not> path_prefix (strip_casts (fst (xpu n))) (strip_casts (fst (xpu l)))"
  proof (intro ballI impI)
    fix n l assume n: "n \<in> set (xns c)" and l: "l \<in> set (xns c)" and ne: "n \<noteq> l"
    from n l have nN: "n < length (ref_params info)" and lN: "l < length (ref_params info)"
      and cn: "fst (xloc n) = c" and cl: "fst (xloc l) = c" unfolding xns_def by simp_all
    from xx_loc_ne[OF nN lN ne] show "\<not> path_prefix (strip_casts (fst (xpu n))) (strip_casts (fst (xpu l)))"
      by (simp add: lvalues_alias_def xpu_def cn cl)
  qed
qed

lemma xx_get_strip:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>vS. get_value_at_path (IS_Store st ! fst (xloc n)) (strip_casts (snd (xloc n))) = Inr vS"
proof -
  from xx_arg[OF n] obtain a p where xl: "xloc n = (a, p)"
    and gv: "\<exists>x. get_value_at_path (IS_Store st ! a) p = Inr x" by blast
  from gv obtain x where g: "get_value_at_path (IS_Store st ! a) p = Inr x" ..
  from norm_path_split[of p] obtain cs0 where np: "norm_path p = strip_casts p @ cs0" by blast
  from get_value_at_path_appendD[OF get_at_norm_path[OF g, unfolded np]] show ?thesis unfolding xl by auto
qed

lemma xx_leaf_val:
  assumes n: "n < length (ref_params info)"
  shows "\<exists>u0. leaf_val (IS_Store st ! fst (xloc n)) (snd (xloc n)) (us ! n) u0"
proof -
  let ?c = "fst (xloc n)"
  from xx_arg[OF n] obtain a p where xl: "xloc n = (a, p)" and alt: "a < length (IS_Store st)" by blast
  have c: "?c < length (IS_Store st)" unfolding xl using alt by simp
  have ex: "\<forall>pu \<in> set (map xpu (xns ?c)). \<exists>vS. get_value_at_path (IS_Store st ! ?c) (strip_casts (fst pu)) = Inr vS"
  proof
    fix pu assume "pu \<in> set (map xpu (xns ?c))"
    then obtain l where l: "l < length (ref_params info)" and cl: "fst (xloc l) = ?c" and pu: "pu = xpu l"
      unfolding xns_def by auto
    from xx_get_strip[OF l] show "\<exists>vS. get_value_at_path (IS_Store st ! ?c) (strip_casts (fst pu)) = Inr vS"
      unfolding pu xpu_def cl by simp
  qed
  have "xpu n \<in> set (map xpu (xns ?c))" unfolding xns_def using n by simp
  from rupds_leaf_val[OF xx_rupds[OF c] xx_paths_apart ex, rule_format, OF this] show ?thesis
    unfolding xpu_def by simp
qed

(* What the old value of a ref argument reached is reached by its cell. *)
lemma xx_old_in:
  assumes n: "n < length (ref_params info)"
  shows "fst (xloc n) \<in> FM_Mut fm" and "xold n \<subseteq> xcr (fst (xloc n))"
proof -
  from xx_old_piece[OF n] obtain a p q where xl: "xloc n = (a, p)" and am: "a \<in> FM_Mut fm"
    and lp: "lv_place F1 fm xmsE a p q"
    and pc: "piece fm st xmsE (WT_Target a p q) = Some (fst (xpiece n), snd (xpiece n))" by blast
  show "fst (xloc n) \<in> FM_Mut fm" unfolding xl using am by simp
  show "xold n \<subseteq> xcr (fst (xloc n))" unfolding xl xold_def using loc_piece_in_cell(1)[OF xx_frE am lp pc] by simp
qed

lemma xx_cr_disj:
  assumes "c \<in> FM_Mut fm" and "c' \<in> FM_Mut fm" and "c \<noteq> c'"
  shows "xcr c \<inter> xcr c' = {}"
  using fr_owned[OF xx_frE, unfolded mut_owned_def, THEN conjunct2, rule_format, OF assms] by blast

lemma xx_cr_old:
  assumes c: "c \<in> FM_Mut fm"
  shows "xcr c \<subseteq> FM_Heap fm" and "xcr c \<subseteq> {..<MM_Next (MS_Mem ms1)}"
proof -
  show h: "xcr c \<subseteq> FM_Heap fm" by (rule mut_heap[OF fr_owned[OF xx_frE] c])
  from h fr_heap_foot[OF fr] fr_foot_below[OF fr] show "xcr c \<subseteq> {..<MM_Next (MS_Mem ms1)}" by blast
qed

(* What a cell reaches apart from the old values of the ref arguments in it
   is in no piece of the call. *)
lemma xx_cr_rest:
  assumes c: "c \<in> FM_Mut fm"
  shows "(xcr c - (\<Union>n \<in> xin c. xold n)) \<inter> pieces_X cs.xpcs = {}"
proof (rule ccontr)
  assume "(xcr c - (\<Union>n \<in> xin c. xold n)) \<inter> pieces_X cs.xpcs \<noteq> {}"
  then obtain x n where xc: "x \<in> xcr c" and nin: "x \<notin> (\<Union>n \<in> xin c. xold n)"
    and n: "n < length (ref_params info)" and xo: "x \<in> xold n" unfolding xx_X_old by auto
  from nin n xo have ne: "fst (xloc n) \<noteq> c" unfolding xin_def by auto
  note O = xx_old_in[OF n]
  from xx_cr_disj[OF O(1) c ne] O(2) xo xc show False by blast
qed

(* The updates of two ref arguments reach no block in common. *)
lemma xx_new_disj:
  assumes "n < length (ref_params info)" and "l < length (ref_params info)" and "n \<noteq> l"
  shows "xnew n \<inter> xnew l = {}"
  unfolding xnew_def
  by (rule res[unfolded results_rep_def, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF assms])


subsection \<open>The mutable cells and the pieces\<close>

(* The memory of the call, with the buffer as the model left it, against the
   memory that the model handed back. *)
lemma xx_fkE: "frame_kept (pieces_R cs.xpcs) (pieces_X cs.xpcs) xmemE mem'"
proof (rule frame_keptI)
  fix b data assume lk: "fmlookup (MM_Blocks xmemE) b = Some data" and bX: "b \<notin> pieces_X cs.xpcs"
  show "\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
          \<and> (\<forall>k < length data.
                (\<forall>ofs n. (MP_Addr b ofs, n) \<in> pieces_R cs.xpcs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                \<longrightarrow> data' ! k = data ! k)"
  proof (cases "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr")
    case False
    then obtain rr where Rr: "R = Some rr" and b: "b = fst rr" by blast
    from xx_bufE Rr lk have "fmlookup (MM_Blocks mem') b = Some data" unfolding b by simp
    then show ?thesis by simp
  next
    case True
    with xx_sameE lk have l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data" by simp
    from frame_kept_live[OF fk l1 bX] show ?thesis .
  qed
next
  fix b assume b: "b < MM_Next xmemE" and dead: "fmlookup (MM_Blocks xmemE) b = None"
  have nb: "\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr"
  proof (intro allI impI notI)
    fix rr assume Rr: "R = Some rr" and "b = fst rr"
    with xx_bufE xx_buf(4)[OF Rr] dead show False by auto
  qed
  with xx_sameE dead have "fmlookup (MM_Blocks (MS_Mem ms1)) b = None" by simp
  with fk b[unfolded xx_nxE] show "fmlookup (MM_Blocks mem') b = None" unfolding frame_kept_def by blast
qed

(* A mutable cell is a node (own_at, SimPlaceUpdate.thy). *)
lemma xx_cell_node:
  assumes c: "c \<in> FM_Mut fm"
  shows "\<exists>bsc. own_at xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) (IS_Store st ! c) bsc
           \<and> xcr c = reach_blocks genv enc xmemE (FM_Typing fm ! c) (IS_Store st ! c) bsc
           \<and> is_complete_type (FM_Typing fm ! c)"
proof -
  from gnode_cell[OF xx_frE c] obtain bsc where
    nd: "gnode xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) (IS_Store st ! c) bsc"
    and cr: "xcr c = reach_blocks genv enc xmemE (FM_Typing fm ! c) (IS_Store st ! c) bsc" by auto
  have ct: "is_complete_type (FM_Typing fm ! c)" by (rule mut_complete[OF fr_owned[OF xx_frE] c])
  have "own_at xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) (IS_Store st ! c) bsc"
    by (rule own_atI[OF gnodeD(1)[OF nd] gnodeD(2)[OF nd] gnodeD(3)[OF nd]]) (rule gnodeD(5)[OF nd ct])
  with cr ct show ?thesis by blast
qed

(* A range of the call is the return buffer, outside F1, or the range of the
   piece of a ref argument. *)
lemma xx_R_cases:
  assumes "(MP_Addr b ofs, ln) \<in> pieces_R cs.xpcs"
  obtains (buf) "b \<notin> F1" | (arg) l where "l < length (ref_params info)" and "fst (xpiece l) = (MP_Addr b ofs, ln)"
proof -
  from assms[unfolded xe_pcs pieces_R_def] consider
     (b1) av where "av \<in> set rvals"
        "(MP_Addr b ofs, ln) = (arg_ptr av, gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
   | (r1) l where "l < length (ref_params info)" "(MP_Addr b ofs, ln) = fst (xpiece l)"
    by auto
  then show thesis
  proof cases
    case (b1 av)
    have rk: "ret_kind (FI_ReturnType info) = RK_Buf"
    proof (rule ccontr)
      assume "ret_kind (FI_ReturnType info) \<noteq> RK_Buf"
      from ret_params_other[OF this] lr b1(1) show False by simp
    qed
    from rbuf rk obtain b0 where "rvals = [MV_Ptr (MP_Addr b0 0)]" "b0 \<notin> F1" by blast
    with b1 have "b \<notin> F1" by simp
    then show thesis by (rule buf)
  next
    case (r1 l)
    show thesis by (rule arg[OF r1(1) r1(2)[symmetric]])
  qed
qed

(* The range of the piece of a ref argument is in no block of the call. *)
lemma xx_pin:
  assumes n: "n < length (ref_params info)"
  shows "\<not> ptr_in (pieces_X cs.xpcs) (fst (fst (xpiece n)))"
proof -
  have i: "length rvals + n < length cs.xpcs" unfolding xe_pcs using n by simp
  have e: "cs.xpcs ! (length rvals + n) = xpiece n" unfolding xe_pcs using n by (simp add: nth_append)
  from xe_pieces_apart[unfolded pieces_apart_def, THEN conjunct1, rule_format, OF i] show ?thesis unfolding e .
qed

(* A location in a mutable cell: the node at its path without casts
   (loc_subnode, SimLeafLoc.thy), as a location of the caller. *)
lemma xx_subnode:
  assumes c: "c \<in> FM_Mut fm"
    and po: "place_of F1 genv enc xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) p q"
    and tp: "type_at_path genv (FM_Typing fm ! c) p = Some ty"
    and gv: "get_value_at_path (IS_Store st ! c) p = Inr va"
  shows "\<exists>cs0 qS tyS vS bsS. norm_path p = strip_casts p @ cs0 \<and> (\<forall>s \<in> set cs0. is_cast s)
           \<and> place_of F1 genv enc xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) (strip_casts p) qS
           \<and> type_at_path genv (FM_Typing fm ! c) (strip_casts p) = Some tyS
           \<and> get_value_at_path (IS_Store st ! c) (strip_casts p) = Inr vS
           \<and> own_at xmemE tyS qS vS bsS \<and> is_complete_type tyS
           \<and> place_of F1 genv enc xmemE tyS qS cs0 q \<and> type_at_path genv tyS cs0 = Some ty
           \<and> get_value_at_path vS cs0 = Inr va
           \<and> reach_blocks genv enc xmemE tyS vS bsS \<subseteq> xcr c
           \<and> (\<forall>b off. qS = MP_Addr b off \<longrightarrow> gsz genv enc tyS \<noteq> 0 \<longrightarrow> b \<in> F1)
           \<and> lv_place F1 fm xmsE c (strip_casts p) qS
           \<and> piece fm st xmsE (WT_Target c (strip_casts p) qS)
               = Some (wr_range tyS qS bsS, reach_blocks genv enc xmemE tyS vS bsS)"
proof -
  let ?T = "FM_Typing fm ! c" and ?rg = "FM_Regions fm ! c"
  from xx_cell_node[OF c] obtain bsc where own: "own_at xmemE ?T (region_ptr ?rg) (IS_Store st ! c) bsc"
    and cr: "xcr c = reach_blocks genv enc xmemE ?T (IS_Store st ! c) bsc"
    and ct: "is_complete_type ?T" by blast
  from loc_subnode[OF own ct po tp gv] obtain cs0 qS tyS vS bsS where
    np: "norm_path p = strip_casts p @ cs0" and cs0: "\<forall>s \<in> set cs0. is_cast s"
    and p1: "place_of F1 genv enc xmemE ?T (region_ptr ?rg) (strip_casts p) qS"
    and t1: "type_at_path genv ?T (strip_casts p) = Some tyS"
    and g1: "get_value_at_path (IS_Store st ! c) (strip_casts p) = Inr vS"
    and ownS: "own_at xmemE tyS qS vS bsS" and ctS: "is_complete_type tyS"
    and p2: "place_of F1 genv enc xmemE tyS qS cs0 q" and t2: "type_at_path genv tyS cs0 = Some ty"
    and g2: "get_value_at_path vS cs0 = Inr va"
    and sub: "reach_blocks genv enc xmemE tyS vS bsS \<subseteq> reach_blocks genv enc xmemE ?T (IS_Store st ! c) bsc"
    and ins: "\<forall>b off. qS = MP_Addr b off \<longrightarrow> gsz genv enc tyS = 0
                 \<or> b \<in> reach_blocks genv enc xmemE ?T (IS_Store st ! c) bsc
                 \<or> (\<exists>off0. region_ptr ?rg = MP_Addr b off0 \<and> off0 \<le> off
                       \<and> off + gsz genv enc tyS \<le> off0 + gsz genv enc ?T)"
    by (elim exE conjE)
  note oS = own_atD[OF ownS]
  have sub': "reach_blocks genv enc xmemE tyS vS bsS \<subseteq> xcr c" using sub unfolding cr .
  have al: "FM_Alias fm c = None" by (rule mut_plain[OF fr_owned[OF fr] c])
  have rf: "fst ?rg \<in> FM_Foot fm"
    using fr_foot[OF fr, unfolded foot_ok_def, THEN conjunct2, THEN conjunct1, rule_format, OF ce_mut_lt[OF c] al]
    by simp
  have crF: "xcr c \<subseteq> F1" using xx_cr_old(1)[OF c] fr_heap_foot[OF fr] F1 by blast
  have inF: "\<forall>b off. qS = MP_Addr b off \<longrightarrow> gsz genv enc tyS \<noteq> 0 \<longrightarrow> b \<in> F1"
  proof (intro allI impI)
    fix b off assume q: "qS = MP_Addr b off" and nz: "gsz genv enc tyS \<noteq> 0"
    from ins[rule_format, OF q] nz have "b \<in> xcr c \<or> b = fst ?rg" unfolding cr region_ptr_def by auto
    with crF rf F1 show "b \<in> F1" by blast
  qed
  have lpS: "lv_place F1 fm xmsE c (strip_casts p) qS" using p1 by (simp add: lv_place_plain[OF al])
  have "piece fm st xmsE (WT_Target c (strip_casts p) qS) = Some (wr_range tyS qS bsS, wr_reach xmemE tyS vS bsS)"
    unfolding piece_def by (simp add: t1 g1 oS(1))
  moreover have "wr_reach xmemE tyS vS bsS = reach_blocks genv enc xmemE tyS vS bsS"
    unfolding wr_reach_def using ctS by simp
  ultimately have pcS: "piece fm st xmsE (WT_Target c (strip_casts p) qS)
               = Some (wr_range tyS qS bsS, reach_blocks genv enc xmemE tyS vS bsS)" by simp
  show ?thesis
    by (rule exI[of _ cs0], rule exI[of _ qS], rule exI[of _ tyS], rule exI[of _ vS], rule exI[of _ bsS])
       (intro conjI np cs0 p1 t1 g1 ownS ctS p2 t2 g2 sub' inF lpS pcS)
qed

end


section \<open>A node of the caller and the ref arguments below it\<close>

(* A node K of a mutable cell a, at a path kp without casts: the cell itself,
   or the node below a target of the caller. Every ref argument of the call
   whose location is in the cell is below the node or apart from it. The
   arguments below it are leaves of the node (casts_leaf, SimLeafLoc.thy),
   and leaves_update gives the node after the call. *)
locale ext_root = ext_exit +
  fixes a kp qK tyK vK bsK
  assumes am: "a \<in> FM_Mut fm"
    and nck: "no_cast kp"
    and pk: "place_of F1 genv enc xmemE (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) kp qK"
    and tk: "type_at_path genv (FM_Typing fm ! a) kp = Some tyK"
    and gk: "get_value_at_path (IS_Store st ! a) kp = Inr vK"
    and ownK: "own_at xmemE tyK qK vK bsK"
    and ctK: "is_complete_type tyK"
    and subK: "reach_blocks genv enc xmemE tyK vK bsK \<subseteq> xcr a"
    and KF1: "\<forall>b off. qK = MP_Addr b off \<longrightarrow> gsz genv enc tyK \<noteq> 0 \<longrightarrow> b \<in> F1"
    and rootD: "\<forall>b off. qK = MP_Addr b off \<longrightarrow> b \<notin> pieces_X cs.xpcs"
    and spl: "\<forall>n < length (ref_params info). fst (xloc n) = a
                \<longrightarrow> \<not> path_prefix kp (strip_casts (snd (xloc n)))
                \<longrightarrow> \<not> path_prefix (strip_casts (snd (xloc n))) kp"
begin

abbreviation "xv0 \<equiv> IS_Store st ! a"
abbreviation "xRK \<equiv> reach_blocks genv enc xmemE tyK vK bsK"

(* The ref arguments below the node. *)
definition xbel :: "nat set" where
  "xbel = {n. n < length (ref_params info) \<and> fst (xloc n) = a \<and> path_prefix kp (strip_casts (snd (xloc n)))}"

lemma xr_K_old: "xRK \<subseteq> {..<MM_Next (MS_Mem ms1)}" and xr_K_F1: "xRK \<subseteq> F1"
  using subK xx_cr_old[OF am] fr_heap_foot[OF fr] F1 by blast+

lemma xr_lpK: "lv_place F1 fm xmsE a kp qK"
  using pk by (simp add: lv_place_plain[OF mut_plain[OF fr_owned[OF fr] am]])

lemma xr_pcK: "piece fm st xmsE (WT_Target a kp qK) = Some (wr_range tyK qK bsK, xRK)"
proof -
  have "piece fm st xmsE (WT_Target a kp qK) = Some (wr_range tyK qK bsK, wr_reach xmemE tyK vK bsK)"
    unfolding piece_def by (simp add: tk gk own_atD(1)[OF ownK])
  moreover have "wr_reach xmemE tyK vK bsK = xRK" unfolding wr_reach_def using ctK by simp
  ultimately show ?thesis by simp
qed

(* A ref argument that is not below the node does not alias it. *)
lemma xr_not_below:
  assumes l: "l < length (ref_params info)" and nb: "l \<notin> xbel"
  shows "fst (xloc l) \<noteq> a \<or> \<not> lvalues_alias (a, kp) (a, snd (xloc l))"
proof (cases "fst (xloc l) = a")
  case True
  with l nb have n1: "\<not> path_prefix kp (strip_casts (snd (xloc l)))" unfolding xbel_def by simp
  from spl[rule_format, OF l True n1] n1 show ?thesis
    by (simp add: lvalues_alias_def no_cast_strip[OF nck])
qed simp

(* The node at the path without casts of an argument below the node. *)
lemma xr_sub:
  assumes n: "n \<in> xbel"
  shows "\<exists>p q bs cs0 qS tyS vS bsS. xloc n = (a, p) \<and> q = ref_ptr info avals n
      \<and> mem_read xmemE q (gsz genv enc (xty n)) = Some bs
      \<and> mem_read (MS_Mem ms1) q (gsz genv enc (xty n)) = Some bs
      \<and> xpiece n = (wr_range (xty n) q bs, wr_reach xmemE (xty n) (ref_val info vs n) bs)
      \<and> norm_path p = strip_casts p @ cs0 \<and> (\<forall>s \<in> set cs0. is_cast s)
      \<and> strip_casts p = kp @ drop (length kp) (strip_casts p)
      \<and> get_value_at_path xv0 (strip_casts p) = Inr vS
      \<and> own_at xmemE tyS qS vS bsS \<and> is_complete_type tyS
      \<and> place_of F1 genv enc xmemE tyS qS cs0 q \<and> type_at_path genv tyS cs0 = Some (xty n)
      \<and> get_value_at_path vS cs0 = Inr (ref_val info vs n)
      \<and> place_of F1 genv enc xmemE tyK qK (drop (length kp) (strip_casts p)) qS
      \<and> type_at_path genv tyK (drop (length kp) (strip_casts p)) = Some tyS
      \<and> get_value_at_path vK (drop (length kp) (strip_casts p)) = Inr vS
      \<and> reach_blocks genv enc xmemE tyS vS bsS \<subseteq> xRK
      \<and> (\<forall>b off. qS = MP_Addr b off \<longrightarrow> gsz genv enc tyS \<noteq> 0 \<longrightarrow> b \<in> F1)
      \<and> lv_place F1 fm xmsE a (strip_casts p) qS
      \<and> piece fm st xmsE (WT_Target a (strip_casts p) qS)
          = Some (wr_range tyS qS bsS, reach_blocks genv enc xmemE tyS vS bsS)"
proof -
  let ?T = "FM_Typing fm ! a" and ?rg = "FM_Regions fm ! a"
  from n have nN: "n < length (ref_params info)" and ca: "fst (xloc n) = a"
    and pre: "path_prefix kp (strip_casts (snd (xloc n)))" unfolding xbel_def by simp_all
  from xx_arg[OF nN] obtain a2 p q bs where xl: "xloc n = (a2, p)" and am2: "a2 \<in> FM_Mut fm"
    and alt2: "a2 < length (IS_Store st)" and qe: "q = ref_ptr info avals n"
    and po2: "place_of F1 genv enc xmemE (FM_Typing fm ! a2) (region_ptr (FM_Regions fm ! a2)) p q"
    and tp2: "type_at_path genv (FM_Typing fm ! a2) p = Some (xty n)"
    and gv2: "get_value_at_path (IS_Store st ! a2) p = Inr (ref_val info vs n)"
    and rdE: "mem_read xmemE q (gsz genv enc (xty n)) = Some bs"
    and rd1: "mem_read (MS_Mem ms1) q (gsz genv enc (xty n)) = Some bs"
    and xp: "xpiece n = (wr_range (xty n) q bs, wr_reach xmemE (xty n) (ref_val info vs n) bs)"
    by (elim exE conjE)
  have ae: "a2 = a" using ca xl by simp
  note xl' = xl[unfolded ae] and po = po2[unfolded ae] and tp = tp2[unfolded ae] and gv = gv2[unfolded ae]
  have "\<exists>cs0 qS tyS vS bsS. norm_path p = strip_casts p @ cs0 \<and> (\<forall>s \<in> set cs0. is_cast s)
           \<and> place_of F1 genv enc xmemE ?T (region_ptr ?rg) (strip_casts p) qS
           \<and> type_at_path genv ?T (strip_casts p) = Some tyS
           \<and> get_value_at_path xv0 (strip_casts p) = Inr vS
           \<and> own_at xmemE tyS qS vS bsS \<and> is_complete_type tyS
           \<and> place_of F1 genv enc xmemE tyS qS cs0 q \<and> type_at_path genv tyS cs0 = Some (xty n)
           \<and> get_value_at_path vS cs0 = Inr (ref_val info vs n)
           \<and> reach_blocks genv enc xmemE tyS vS bsS \<subseteq> xcr a
           \<and> (\<forall>b off. qS = MP_Addr b off \<longrightarrow> gsz genv enc tyS \<noteq> 0 \<longrightarrow> b \<in> F1)
           \<and> lv_place F1 fm xmsE a (strip_casts p) qS
           \<and> piece fm st xmsE (WT_Target a (strip_casts p) qS)
               = Some (wr_range tyS qS bsS, reach_blocks genv enc xmemE tyS vS bsS)"
    by (rule xx_subnode[OF am po tp gv])
  then obtain cs0 qS tyS vS bsS where
    np: "norm_path p = strip_casts p @ cs0" and cs0: "\<forall>s \<in> set cs0. is_cast s"
    and p1: "place_of F1 genv enc xmemE ?T (region_ptr ?rg) (strip_casts p) qS"
    and t1: "type_at_path genv ?T (strip_casts p) = Some tyS"
    and g1: "get_value_at_path xv0 (strip_casts p) = Inr vS"
    and ownS: "own_at xmemE tyS qS vS bsS" and ctS: "is_complete_type tyS"
    and p2: "place_of F1 genv enc xmemE tyS qS cs0 q" and t2: "type_at_path genv tyS cs0 = Some (xty n)"
    and g2: "get_value_at_path vS cs0 = Inr (ref_val info vs n)"
    and subc: "reach_blocks genv enc xmemE tyS vS bsS \<subseteq> xcr a"
    and inF: "\<forall>b off. qS = MP_Addr b off \<longrightarrow> gsz genv enc tyS \<noteq> 0 \<longrightarrow> b \<in> F1"
    and lpS: "lv_place F1 fm xmsE a (strip_casts p) qS"
    and pcS: "piece fm st xmsE (WT_Target a (strip_casts p) qS)
               = Some (wr_range tyS qS bsS, reach_blocks genv enc xmemE tyS vS bsS)"
    by (elim exE conjE)
  define rr where "rr = drop (length kp) (strip_casts p)"
  have e: "strip_casts p = kp @ rr"
    using pre unfolding xl' path_prefix_def rr_def by (metis append_take_drop_id snd_conv)
  from xx_cell_node[OF am] obtain bsc where ownC: "own_at xmemE ?T (region_ptr ?rg) xv0 bsc" by blast
  note oC = own_atD[OF ownC] and oS = own_atD[OF ownS]
  note pb = place_of_below[OF oC(2) oC(1) nck pk tk gk p1[unfolded e] t1[unfolded e] g1[unfolded e]]
  from mem_read_Some_block[OF oS(1)] obtain b off where qS: "qS = MP_Addr b off" by blast
  note nd = node_solid[OF solid_complete[OF ctK] ownK]
  from node_leaf[OF nd pb(1)[unfolded qS] pb(2) ctS pb(3)] obtain bso where
    rdo: "mem_read xmemE (MP_Addr b off) (gsz genv enc tyS) = Some bso"
    and subo: "reach_blocks genv enc xmemE tyS vS bso \<subseteq> xRK" by blast
  have "bso = bsS" using rdo oS(1) unfolding qS by simp
  with subo have subS: "reach_blocks genv enc xmemE tyS vS bsS \<subseteq> xRK" by simp
  show ?thesis
    by (rule exI[of _ p], rule exI[of _ q], rule exI[of _ bs], rule exI[of _ cs0], rule exI[of _ qS],
        rule exI[of _ tyS], rule exI[of _ vS], rule exI[of _ bsS])
       (intro conjI xl' qe rdE rd1 xp np cs0 e[unfolded rr_def] g1 ownS ctS p2 t2 g2 pb(1)[unfolded rr_def]
              pb(2)[unfolded rr_def] pb(3)[unfolded rr_def] subS inF lpS pcS)
qed

(* What is said of the leaf of an argument below the node: none, when the
   update puts back the value that was there (an array without elements,
   seen through casts); or a leaf of the node at the path of the location
   without its casts. *)
definition xlf :: "nat \<Rightarrow> MLeaf option \<Rightarrow> bool" where
  "xlf n lo \<longleftrightarrow>
     (lo = None \<longrightarrow> (\<exists>vS. get_value_at_path xv0 (strip_casts (snd (xloc n))) = Inr vS
                        \<and> leaf_val xv0 (snd (xloc n)) (us ! n) vS)
                   \<and> snd (fst (xpiece n)) = 0 \<and> xold n = {} \<and> xnew n = {})
     \<and> (\<forall>lf. lo = Some lf \<longrightarrow>
          ML_Path lf = drop (length kp) (strip_casts (snd (xloc n)))
          \<and> leaf_val xv0 (snd (xloc n)) (us ! n) (ML_New lf)
          \<and> leaf_ok xmemE mem' F1 tyK qK vK lf
          \<and> (\<exists>B. ML_Old lf = B \<union> xold n \<and> ML_Reach lf = B \<union> xnew n \<and> B \<subseteq> xRK \<and> B \<inter> pieces_X cs.xpcs = {})
          \<and> ML_Old lf \<subseteq> xRK
          \<and> (\<forall>b j. in_range (fst (fst (xpiece n))) (snd (fst (xpiece n))) b j
                \<longrightarrow> in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b j \<or> b \<in> ML_Old lf)
          \<and> (ML_Path lf = [] \<longrightarrow> inplace tyK \<or> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims)
                                 \<or> mem_read mem' qK (gsz genv enc tyK) = Some bsK)
          \<and> (\<exists>qS rgS XS. lv_place F1 fm xmsE a (strip_casts (snd (xloc n))) qS
                \<and> piece fm st xmsE (WT_Target a (strip_casts (snd (xloc n))) qS) = Some (rgS, XS)
                \<and> ML_Old lf \<subseteq> XS))"

lemma xlfN:
  assumes "xlf n None"
  shows "\<exists>vS. get_value_at_path xv0 (strip_casts (snd (xloc n))) = Inr vS \<and> leaf_val xv0 (snd (xloc n)) (us ! n) vS"
    and "snd (fst (xpiece n)) = 0" and "xold n = {}" and "xnew n = {}"
proof -
  note P = assms[unfolded xlf_def, THEN conjunct1, rule_format, OF refl]
  show "\<exists>vS. get_value_at_path xv0 (strip_casts (snd (xloc n))) = Inr vS \<and> leaf_val xv0 (snd (xloc n)) (us ! n) vS"
    by (rule P[THEN conjunct1])
  show "snd (fst (xpiece n)) = 0" by (rule P[THEN conjunct2, THEN conjunct1])
  show "xold n = {}" by (rule P[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  show "xnew n = {}" by (rule P[THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

lemma xlfS:
  assumes "xlf n (Some lf)"
  shows "ML_Path lf = drop (length kp) (strip_casts (snd (xloc n)))"
    and "leaf_val xv0 (snd (xloc n)) (us ! n) (ML_New lf)"
    and "leaf_ok xmemE mem' F1 tyK qK vK lf"
    and "\<exists>B. ML_Old lf = B \<union> xold n \<and> ML_Reach lf = B \<union> xnew n \<and> B \<subseteq> xRK \<and> B \<inter> pieces_X cs.xpcs = {}"
    and "ML_Old lf \<subseteq> xRK"
    and "\<forall>b j. in_range (fst (fst (xpiece n))) (snd (fst (xpiece n))) b j
                \<longrightarrow> in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b j \<or> b \<in> ML_Old lf"
    and "ML_Path lf = [] \<longrightarrow> inplace tyK \<or> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims)
                                 \<or> mem_read mem' qK (gsz genv enc tyK) = Some bsK"
    and "\<exists>qS rgS XS. lv_place F1 fm xmsE a (strip_casts (snd (xloc n))) qS
                \<and> piece fm st xmsE (WT_Target a (strip_casts (snd (xloc n))) qS) = Some (rgS, XS)
                \<and> ML_Old lf \<subseteq> XS"
proof -
  note P = assms[unfolded xlf_def, THEN conjunct2, rule_format, OF refl]
  note P2 = P[THEN conjunct2] note P3 = P2[THEN conjunct2] note P4 = P3[THEN conjunct2]
  note P5 = P4[THEN conjunct2] note P6 = P5[THEN conjunct2] note P7 = P6[THEN conjunct2]
  show "ML_Path lf = drop (length kp) (strip_casts (snd (xloc n)))" by (rule P[THEN conjunct1])
  show "leaf_val xv0 (snd (xloc n)) (us ! n) (ML_New lf)" by (rule P2[THEN conjunct1])
  show "leaf_ok xmemE mem' F1 tyK qK vK lf" by (rule P3[THEN conjunct1])
  show "\<exists>B. ML_Old lf = B \<union> xold n \<and> ML_Reach lf = B \<union> xnew n \<and> B \<subseteq> xRK \<and> B \<inter> pieces_X cs.xpcs = {}"
    by (rule P4[THEN conjunct1])
  show "ML_Old lf \<subseteq> xRK" by (rule P5[THEN conjunct1])
  show "\<forall>b j. in_range (fst (fst (xpiece n))) (snd (fst (xpiece n))) b j
                \<longrightarrow> in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b j \<or> b \<in> ML_Old lf" by (rule P6[THEN conjunct1])
  show "ML_Path lf = [] \<longrightarrow> inplace tyK \<or> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims)
                                 \<or> mem_read mem' qK (gsz genv enc tyK) = Some bsK" by (rule P7[THEN conjunct1])
  show "\<exists>qS rgS XS. lv_place F1 fm xmsE a (strip_casts (snd (xloc n))) qS
                \<and> piece fm st xmsE (WT_Target a (strip_casts (snd (xloc n))) qS) = Some (rgS, XS)
                \<and> ML_Old lf \<subseteq> XS" by (rule P7[THEN conjunct2])
qed

(* Every argument below the node has its leaf, or none. *)
lemma xr_leaf:
  assumes n: "n \<in> xbel"
  shows "\<exists>lo. xlf n lo"
proof -
  from n have nN: "n < length (ref_params info)" unfolding xbel_def by simp
  from xr_sub[OF n] obtain p q bs cs0 qS tyS vS bsS where xl: "xloc n = (a, p)" and qe: "q = ref_ptr info avals n"
    and rdE: "mem_read xmemE q (gsz genv enc (xty n)) = Some bs"
    and rd1: "mem_read (MS_Mem ms1) q (gsz genv enc (xty n)) = Some bs"
    and xp: "xpiece n = (wr_range (xty n) q bs, wr_reach xmemE (xty n) (ref_val info vs n) bs)"
    and np: "norm_path p = strip_casts p @ cs0" and cs0: "\<forall>s \<in> set cs0. is_cast s"
    and e: "strip_casts p = kp @ drop (length kp) (strip_casts p)"
    and g1: "get_value_at_path xv0 (strip_casts p) = Inr vS"
    and ownS: "own_at xmemE tyS qS vS bsS" and ctS: "is_complete_type tyS"
    and p2: "place_of F1 genv enc xmemE tyS qS cs0 q" and t2: "type_at_path genv tyS cs0 = Some (xty n)"
    and g2: "get_value_at_path vS cs0 = Inr (ref_val info vs n)"
    and pK: "place_of F1 genv enc xmemE tyK qK (drop (length kp) (strip_casts p)) qS"
    and tK: "type_at_path genv tyK (drop (length kp) (strip_casts p)) = Some tyS"
    and gK: "get_value_at_path vK (drop (length kp) (strip_casts p)) = Inr vS"
    and subS: "reach_blocks genv enc xmemE tyS vS bsS \<subseteq> xRK"
    and inF: "\<forall>b off. qS = MP_Addr b off \<longrightarrow> gsz genv enc tyS \<noteq> 0 \<longrightarrow> b \<in> F1"
    and lpS: "lv_place F1 fm xmsE a (strip_casts p) qS"
    and pcS: "piece fm st xmsE (WT_Target a (strip_casts p) qS)
          = Some (wr_range tyS qS bsS, reach_blocks genv enc xmemE tyS vS bsS)"
    by (elim exE conjE)
  let ?rr = "drop (length kp) (strip_casts p)"
  let ?RS = "reach_blocks genv enc xmemE tyS vS bsS"
  let ?va = "ref_val info vs n"
  note oS = own_atD[OF ownS]
  from mem_read_Some_block[OF oS(1)] obtain bq oq where qSe: "qS = MP_Addr bq oq" by blast
  have pe: "snd (xloc n) = p" unfolding xl by simp
  have rgn: "fst (xpiece n) = piece_range genv enc (xty n) q bs" unfolding xp by simp
  have xo: "xold n = piece_reach genv enc xmemE (xty n) ?va bs" unfolding xold_def xp by simp
  \<comment> \<open>what the hypothesis says of the argument after the call\<close>
  from xx_res[OF nN] obtain bs' where rd': "mem_read mem' q (gsz genv enc (xty n)) = Some bs'"
    and rep': "rep_val genv enc hmap mem' (xty n) (us ! n) bs'"
    and ow': "val_owned genv enc mem' (xty n) (us ! n) bs'"
    and xn: "xnew n = piece_reach genv enc mem' (xty n) (us ! n) bs'"
    and inc0: "\<not> is_complete_type (xty n) \<longrightarrow> mem_read (MS_Mem ms1) q (gsz genv enc (xty n)) = Some bs'"
    unfolding qe by (elim exE conjE)
  have inc: "\<not> is_complete_type (xty n) \<longrightarrow> bs' = bs" using inc0 rd1 by auto
  have nx: "piece_reach genv enc mem' (xty n) (us ! n) bs' \<subseteq> pieces_X cs.xpcs \<union> {MM_Next xmemE ..}"
    using xx_new(1)[OF nN] unfolding xn xx_nxE .
  \<comment> \<open>the update, as an update of the node at the path without casts\<close>
  from xx_leaf_val[OF nN] obtain u0 where lv: "leaf_val xv0 p (us ! n) u0" unfolding xl by auto
  from lv[unfolded leaf_val_def] obtain cs1 vS1 where np1: "norm_path p = strip_casts p @ cs1"
    and g11: "get_value_at_path xv0 (strip_casts p) = Inr vS1"
    and up1: "update_value_at_path vS1 cs1 (us ! n) = Inr u0" by blast
  have "cs1 = cs0" "vS1 = vS" using np np1 g1 g11 by simp_all
  note up = up1[unfolded this]
  \<comment> \<open>the piece of the node, and the pieces of the other arguments\<close>
  have nd: "gnode xmemE tyS qS vS bsS" unfolding gnode_def using oS ctS by blast
  from gnode_walk[OF nd p2 g2] obtain ty2 bs2 where t22: "type_at_path genv tyS cs0 = Some ty2"
    and nd2: "gnode xmemE ty2 q ?va bs2"
    and w2: "wr_reach xmemE ty2 ?va bs2 \<subseteq> wr_reach xmemE tyS vS bsS" by blast
  have te2: "ty2 = xty n" using t2 t22 by simp
  have be2: "bs2 = bs" using gnodeD(1)[OF nd2] rdE unfolding te2 by simp
  have wS: "wr_reach xmemE tyS vS bsS = ?RS" unfolding wr_reach_def using ctS by simp
  have oldS: "xold n \<subseteq> ?RS" using w2 unfolding te2 be2 wS xo .
  have other: "fst (xloc l) \<noteq> a \<or> \<not> lvalues_alias (a, strip_casts p) (a, snd (xloc l))"
    if l: "l < length (ref_params info)" and ne: "l \<noteq> n" for l
    using xx_loc_ne[OF nN l ne[symmetric]] unfolding xl by (auto simp: lvalues_alias_def)
  have cl: "\<forall>b j. dirty (pieces_R cs.xpcs) b j \<longrightarrow> in_range qS (gsz genv enc tyS) b j
              \<longrightarrow> in_range (fst (piece_range genv enc (xty n) q bs)) (snd (piece_range genv enc (xty n) q bs)) b j"
  proof (intro allI impI)
    fix b j assume dk: "dirty (pieces_R cs.xpcs) b j" and ir: "in_range qS (gsz genv enc tyS) b j"
    from dk obtain ofs ln where rin: "(MP_Addr b ofs, ln) \<in> pieces_R cs.xpcs" and j1: "ofs \<le> j" and j2: "j < ofs + ln"
      unfolding dirty_def by blast
    from ir have bb: "bq = b" and k1: "oq \<le> j" and k2: "j < oq + gsz genv enc tyS" unfolding qSe by simp_all
    have gz: "gsz genv enc tyS \<noteq> 0" using k1 k2 by simp
    from rin show "in_range (fst (piece_range genv enc (xty n) q bs)) (snd (piece_range genv enc (xty n) q bs)) b j"
    proof (cases rule: xx_R_cases)
      case buf
      with inF[rule_format, OF qSe gz] bb show ?thesis by simp
    next
      case (arg l)
      show ?thesis
      proof (cases "l = n")
        case True
        with arg(2) rgn j1 j2 show ?thesis by simp
      next
        case False
        have nem: "\<not> empty_array tyS" using gz empty_array_gsz[of tyS genv enc] by auto
        from xx_apart(1)[OF am lpS pcS arg(1) other[OF arg(1) False]]
        have "ptr_regions_disjoint (qS, gsz genv enc tyS) (MP_Addr b ofs, ln)"
          unfolding wr_range_complete[OF ctS nem] arg(2) .
        with bb k1 k2 j1 j2 show ?thesis unfolding qSe ptr_regions_disjoint_def by simp
      qed
    qed
  qed
  have bSX: "\<forall>b off. qS = MP_Addr b off \<longrightarrow> \<not> inplace tyS \<longrightarrow> b \<notin> pieces_X cs.xpcs"
  proof (intro allI impI notI)
    fix b off assume q: "qS = MP_Addr b off" and ni: "\<not> inplace tyS" and bx: "b \<in> pieces_X cs.xpcs"
    from bx obtain l where l: "l < length (ref_params info)" and xol: "b \<in> xold l" unfolding xx_X_old by auto
    have nem: "\<not> empty_array tyS" using ni unfolding inplace_def empty_array_def by blast
    show False
    proof (cases "l = n")
      case True
      with xol oldS oS(4)[OF q] show False by blast
    next
      case False
      from xx_apart(3)[OF am lpS pcS l other[OF l False]] xol show False
        unfolding wr_range_complete[OF ctS nem] q by simp
    qed
  qed
  have pin: "\<not> ptr_in (pieces_X cs.xpcs) (fst (piece_range genv enc (xty n) q bs))"
    using xx_pin[OF nN] unfolding rgn .
  have "(u0 = vS \<and> snd (piece_range genv enc (xty n) q bs) = 0 \<and> piece_reach genv enc xmemE (xty n) ?va bs = {}
            \<and> piece_reach genv enc mem' (xty n) (us ! n) bs' = {})
       \<or> (\<exists>B. leaf_new mem' tyS qS u0 (B \<union> piece_reach genv enc mem' (xty n) (us ! n) bs')
            \<and> B \<union> piece_reach genv enc xmemE (xty n) ?va bs \<subseteq> ?RS
            \<and> B \<inter> pieces_X cs.xpcs = {}
            \<and> (B = {} \<longrightarrow> (inplace tyS \<or> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims))
                 \<and> (snd (piece_range genv enc (xty n) q bs) = 0
                     \<or> piece_range genv enc (xty n) q bs = (qS, gsz genv enc tyS)))
            \<and> (B \<noteq> {} \<longrightarrow> \<not> inplace tyS \<and> mem_read mem' qS (gsz genv enc tyS) = Some bsS
                 \<and> (\<exists>blk od. B = {blk} \<and> fst (piece_range genv enc (xty n) q bs) = MP_Addr blk od)))"
    by (rule casts_leaf[OF xx_fkE xx_wfE ownS ctS cs0 p2 t2 g2 rdE rd' rep' ow' inc nx up cl bSX pin])
  then show ?thesis
  proof (elim disjE conjE exE)
    assume a1: "u0 = vS" and a2: "snd (piece_range genv enc (xty n) q bs) = 0"
      and a3: "piece_reach genv enc xmemE (xty n) ?va bs = {}"
      and a4: "piece_reach genv enc mem' (xty n) (us ! n) bs' = {}"
    have "xlf n None" unfolding xlf_def pe using g1 lv[unfolded a1] a2 a3 a4 unfolding rgn xo xn by simp
    then show ?thesis ..
  next
    fix B
    assume ln: "leaf_new mem' tyS qS u0 (B \<union> piece_reach genv enc mem' (xty n) (us ! n) bs')"
      and sub: "B \<union> piece_reach genv enc xmemE (xty n) ?va bs \<subseteq> ?RS"
      and BX: "B \<inter> pieces_X cs.xpcs = {}"
      and B0: "B = {} \<longrightarrow> (inplace tyS \<or> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims))
                 \<and> (snd (piece_range genv enc (xty n) q bs) = 0
                     \<or> piece_range genv enc (xty n) q bs = (qS, gsz genv enc tyS))"
      and B1: "B \<noteq> {} \<longrightarrow> \<not> inplace tyS \<and> mem_read mem' qS (gsz genv enc tyS) = Some bsS
                 \<and> (\<exists>blk od. B = {blk} \<and> fst (piece_range genv enc (xty n) q bs) = MP_Addr blk od)"
    note sub' = sub[folded xo] and ln' = ln[folded xn]
    define lf where "lf = \<lparr> ML_Path = ?rr, ML_Ty = tyS, ML_Ptr = qS, ML_New = u0, ML_Old = B \<union> xold n,
                            ML_Reach = B \<union> xnew n \<rparr>"
    have f[simp]: "ML_Path lf = ?rr" "ML_Ty lf = tyS" "ML_Ptr lf = qS" "ML_New lf = u0"
      "ML_Old lf = B \<union> xold n" "ML_Reach lf = B \<union> xnew n" unfolding lf_def by simp_all
    have ncr: "no_cast ?rr" using no_cast_strip_casts[of p] e no_cast_append by metis
    have L3: "leaf_ok xmemE mem' F1 tyK qK vK lf"
      unfolding leaf_ok_def[OF xx_fkE] f using ncr pK tK gK oS(1) sub' ln' by blast
    have L4: "\<exists>B'. ML_Old lf = B' \<union> xold n \<and> ML_Reach lf = B' \<union> xnew n \<and> B' \<subseteq> xRK \<and> B' \<inter> pieces_X cs.xpcs = {}"
      using sub' subS BX by (intro exI[of _ B]) auto
    have L5: "ML_Old lf \<subseteq> xRK" using sub' subS by auto
    have L6: "\<forall>b j. in_range (fst (fst (xpiece n))) (snd (fst (xpiece n))) b j
                \<longrightarrow> in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b j \<or> b \<in> ML_Old lf"
    proof (intro allI impI)
      fix b j assume ir: "in_range (fst (fst (xpiece n))) (snd (fst (xpiece n))) b j"
      show "in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b j \<or> b \<in> ML_Old lf"
      proof (cases "B = {}")
        case True
        with B0 have "snd (fst (xpiece n)) = 0 \<or> fst (xpiece n) = (qS, gsz genv enc tyS)" unfolding rgn by simp
        with ir show ?thesis unfolding in_range_def by auto
      next
        case False
        with B1 obtain blk od where Bb: "B = {blk}" and fp: "fst (fst (xpiece n)) = MP_Addr blk od" unfolding rgn by blast
        from ir have "b = blk" unfolding fp by simp
        then show ?thesis using Bb by simp
      qed
    qed
    have L7: "ML_Path lf = [] \<longrightarrow> inplace tyK \<or> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims)
                                 \<or> mem_read mem' qK (gsz genv enc tyK) = Some bsK"
    proof
      assume "ML_Path lf = []"
      then have r0: "?rr = []" by simp
      from pK tK gK have qq: "qS = qK" and tt: "tyS = tyK" unfolding r0 by simp_all
      have bb: "bsS = bsK" using oS(1) own_atD(1)[OF ownK] unfolding qq tt by simp
      show "inplace tyK \<or> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims)
              \<or> mem_read mem' qK (gsz genv enc tyK) = Some bsK"
      proof (cases "B = {}")
        case True
        with B0 show ?thesis unfolding tt by blast
      next
        case False
        with B1 show ?thesis unfolding tt qq bb by blast
      qed
    qed
    have L8: "\<exists>qS' rgS XS. lv_place F1 fm xmsE a (strip_casts p) qS'
                \<and> piece fm st xmsE (WT_Target a (strip_casts p) qS') = Some (rgS, XS) \<and> ML_Old lf \<subseteq> XS"
      using lpS pcS sub' unfolding f by blast
    have "xlf n (Some lf)" unfolding xlf_def pe
      using f(1) lv[folded f(4)] L3 L4 L5 L6 L7 L8 by simp
    then show ?thesis ..
  qed
qed

(* The node after the call: it is represented by the value that Core has
   at its path; it reaches what it reached apart from the old values of the
   arguments below it, and what their updates reach. And the descriptor of
   an array T[*] has the bytes that it had, unless an argument is the array
   itself at an allocatable type. *)
theorem xr_new:
  "\<exists>wK. get_value_at_path (IS_Store st' ! a) kp = Inr wK
      \<and> leaf_new mem' tyK qK wK ((xRK - (\<Union>n \<in> xbel. xold n)) \<union> (\<Union>n \<in> xbel. xnew n))
      \<and> (\<not> inplace tyK \<longrightarrow> (\<forall>n \<in> xbel. strip_casts (snd (xloc n)) = kp \<longrightarrow>
                \<not> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims))
           \<longrightarrow> mem_read mem' qK (gsz genv enc tyK) = Some bsK)"
proof -
  have "\<forall>n \<in> xbel. \<exists>lo. xlf n lo" using xr_leaf by blast
  from bchoice[OF this] obtain lfo where LF: "\<forall>n \<in> xbel. xlf n (lfo n)" ..
  define ns where "ns = filter (\<lambda>n. path_prefix kp (strip_casts (fst (xpu n))) \<and> lfo n \<noteq> None) (xns a)"
  define ls where "ls = map (the \<circ> lfo) ns"
  have alt: "a < length (IS_Store st)" by (rule ce_mut_lt[OF am])
  have ns_bel: "n \<in> xbel" and ns_some: "lfo n \<noteq> None" if "n \<in> set ns" for n
    using that unfolding ns_def xns_def xbel_def xpu_def by simp_all
  have bel_ns: "n \<in> set ns" if "n \<in> xbel" and "lfo n \<noteq> None" for n
    using that unfolding ns_def xns_def xbel_def xpu_def by simp
  have belN: "n < length (ref_params info)" if "n \<in> xbel" for n using that unfolding xbel_def by simp
  have LS: "\<exists>n. n \<in> xbel \<and> lfo n = Some lf" if "lf \<in> set ls" for lf
  proof -
    from that obtain n where n: "n \<in> set ns" and e: "lf = the (lfo n)" unfolding ls_def by auto
    from ns_some[OF n] e have "lfo n = Some lf" by auto
    with ns_bel[OF n] show ?thesis by blast
  qed
  have SL: "lf \<in> set ls" if "n \<in> xbel" and "lfo n = Some lf" for n lf
  proof -
    have "n \<in> set ns" by (rule bel_ns[OF that(1)]) (simp add: that(2))
    then have "(the \<circ> lfo) n \<in> set ls" unfolding ls_def by simp
    then show ?thesis using that(2) by simp
  qed
  have XLS: "xlf n (Some lf)" if "n \<in> xbel" and "lfo n = Some lf" for n lf
    using LF[rule_format, OF that(1)] that(2) by simp
  have XLN: "xlf n None" if "n \<in> xbel" and "lfo n = None" for n
    using LF[rule_format, OF that(1)] that(2) by simp
  \<comment> \<open>Core: the updates below the node are updates at the leaves\<close>
  have "\<exists>wR. get_value_at_path (IS_Store st' ! a) kp = Inr wR
           \<and> upds vK (map (the \<circ> lfo) (filter (\<lambda>n. path_prefix kp (strip_casts (fst (xpu n))) \<and> lfo n \<noteq> None) (xns a)))
               = Some wR"
  proof (rule rupds_root[OF nck xx_rupds[OF alt] xx_paths_apart gk])
    show "\<forall>n \<in> set (xns a). \<not> path_prefix kp (strip_casts (fst (xpu n)))
            \<longrightarrow> \<not> path_prefix (strip_casts (fst (xpu n))) kp"
      using spl unfolding xns_def xpu_def by simp
    show "\<forall>n \<in> set (xns a). path_prefix kp (strip_casts (fst (xpu n))) \<longrightarrow>
          (\<forall>lf. lfo n = Some lf \<longrightarrow> ML_Path lf = drop (length kp) (strip_casts (fst (xpu n)))
                                   \<and> leaf_val xv0 (fst (xpu n)) (snd (xpu n)) (ML_New lf))
        \<and> (lfo n = None \<longrightarrow> (\<exists>vS. get_value_at_path xv0 (strip_casts (fst (xpu n))) = Inr vS
                                  \<and> leaf_val xv0 (fst (xpu n)) (snd (xpu n)) vS))"
    proof (intro ballI impI conjI allI)
      fix n lf assume "n \<in> set (xns a)" and "path_prefix kp (strip_casts (fst (xpu n)))" and s: "lfo n = Some lf"
      then have nb: "n \<in> xbel" unfolding xns_def xbel_def xpu_def by simp
      show "ML_Path lf = drop (length kp) (strip_casts (fst (xpu n)))" unfolding xpu_def fst_conv
        by (rule xlfS(1)[OF XLS[OF nb s]])
      show "leaf_val xv0 (fst (xpu n)) (snd (xpu n)) (ML_New lf)" unfolding xpu_def fst_conv snd_conv
        by (rule xlfS(2)[OF XLS[OF nb s]])
    next
      fix n assume "n \<in> set (xns a)" and "path_prefix kp (strip_casts (fst (xpu n)))" and s: "lfo n = None"
      then have nb: "n \<in> xbel" unfolding xns_def xbel_def xpu_def by simp
      show "\<exists>vS. get_value_at_path xv0 (strip_casts (fst (xpu n))) = Inr vS
                 \<and> leaf_val xv0 (fst (xpu n)) (snd (xpu n)) vS" unfolding xpu_def fst_conv snd_conv
        by (rule xlfN(1)[OF XLN[OF nb s]])
    qed
  qed
  then obtain wR where gw: "get_value_at_path (IS_Store st' ! a) kp = Inr wR" and up: "upds vK ls = Some wR"
    unfolding ls_def ns_def by blast
  have lo: "\<forall>lf \<in> set ls. leaf_ok xmemE mem' F1 tyK qK vK lf"
  proof
    fix lf assume "lf \<in> set ls"
    from LS[OF this] obtain n where nb: "n \<in> xbel" and s: "lfo n = Some lf" by blast
    show "leaf_ok xmemE mem' F1 tyK qK vK lf" by (rule xlfS(3)[OF XLS[OF nb s]])
  qed
  \<comment> \<open>two leaves\<close>
  have two: "\<not> path_prefix (ML_Path l1) (ML_Path l2) \<and> ML_Reach l1 \<inter> ML_Reach l2 = {}"
    if n1: "n1 \<in> xbel" and n2: "n2 \<in> xbel" and s1: "lfo n1 = Some l1" and s2: "lfo n2 = Some l2" and ne: "n1 \<noteq> n2"
    for n1 n2 l1 l2
  proof -
    note N1 = belN[OF n1] and N2 = belN[OF n2]
    from n1 n2 have c1: "fst (xloc n1) = a" and c2: "fst (xloc n2) = a"
      and pr1: "path_prefix kp (strip_casts (snd (xloc n1)))" and pr2: "path_prefix kp (strip_casts (snd (xloc n2)))"
      unfolding xbel_def by simp_all
    let ?s1 = "strip_casts (snd (xloc n1))" and ?s2 = "strip_casts (snd (xloc n2))"
    have e1: "?s1 = kp @ ML_Path l1" unfolding xlfS(1)[OF XLS[OF n1 s1]]
      using pr1 unfolding path_prefix_def by (metis append_take_drop_id)
    have e2: "?s2 = kp @ ML_Path l2" unfolding xlfS(1)[OF XLS[OF n2 s2]]
      using pr2 unfolding path_prefix_def by (metis append_take_drop_id)
    from xx_loc_ne[OF N1 N2 ne] have na: "\<not> path_prefix ?s1 ?s2" and na2: "\<not> path_prefix ?s2 ?s1"
      unfolding lvalues_alias_def c1 c2 by simp_all
    have p: "\<not> path_prefix (ML_Path l1) (ML_Path l2)" using na unfolding e1 e2 path_prefix_def by simp
    from xlfS(4)[OF XLS[OF n1 s1]] obtain B1 where o1: "ML_Old l1 = B1 \<union> xold n1" and r1: "ML_Reach l1 = B1 \<union> xnew n1"
      and b1K: "B1 \<subseteq> xRK" and b1X: "B1 \<inter> pieces_X cs.xpcs = {}" by blast
    from xlfS(4)[OF XLS[OF n2 s2]] obtain B2 where o2: "ML_Old l2 = B2 \<union> xold n2" and r2: "ML_Reach l2 = B2 \<union> xnew n2"
      and b2K: "B2 \<subseteq> xRK" and b2X: "B2 \<inter> pieces_X cs.xpcs = {}" by blast
    from xlfS(8)[OF XLS[OF n1 s1]] obtain q1 rg1 X1 where lp1: "lv_place F1 fm xmsE a ?s1 q1"
      and pc1: "piece fm st xmsE (WT_Target a ?s1 q1) = Some (rg1, X1)" and ox1: "ML_Old l1 \<subseteq> X1" by blast
    from xlfS(8)[OF XLS[OF n2 s2]] obtain q2 rg2 X2 where lp2: "lv_place F1 fm xmsE a ?s2 q2"
      and pc2: "piece fm st xmsE (WT_Target a ?s2 q2) = Some (rg2, X2)" and ox2: "ML_Old l2 \<subseteq> X2" by blast
    have nal: "\<not> lvalues_alias (a, ?s1) (a, ?s2)" using na na2 by (simp add: lvalues_alias_def)
    from loc_pieces_apart(2)[OF xx_frE am lp1 lp2 nal pc1 pc2] have xx: "X1 \<inter> X2 = {}" .
    have bb: "B1 \<inter> B2 = {}" using xx ox1 ox2 o1 o2 by blast
    have nn: "xnew n1 \<inter> xnew n2 = {}" by (rule xx_new_disj[OF N1 N2 ne])
    have bn: "B \<inter> xnew l = {}" if "B \<subseteq> xRK" and "B \<inter> pieces_X cs.xpcs = {}" and "l < length (ref_params info)" for B l
      using that(1,2) xr_K_old xx_new(1)[OF that(3)] by fastforce
    from bb nn bn[OF b1K b1X N2] bn[OF b2K b2X N1] have "ML_Reach l1 \<inter> ML_Reach l2 = {}" unfolding r1 r2 by blast
    with p show ?thesis by blast
  qed
  have ap: "leaves_apart ls"
  proof -
    have d: "distinct ls" unfolding ls_def
    proof (rule distinct_map[THEN iffD2], rule conjI)
      show "distinct ns" unfolding ns_def xns_def by simp
      show "inj_on (the \<circ> lfo) (set ns)"
      proof (rule inj_onI)
        fix n1 n2 assume a1: "n1 \<in> set ns" and a2: "n2 \<in> set ns" and e: "(the \<circ> lfo) n1 = (the \<circ> lfo) n2"
        from ns_some[OF a1] obtain l1 where s1: "lfo n1 = Some l1" by auto
        from ns_some[OF a2] obtain l2 where s2: "lfo n2 = Some l2" by auto
        from e s1 s2 have le: "l2 = l1" by simp
        show "n1 = n2"
        proof (rule ccontr)
          assume "n1 \<noteq> n2"
          from two[OF ns_bel[OF a1] ns_bel[OF a2] s1 s2 this] show False unfolding le path_prefix_def by simp
        qed
      qed
    qed
    have t: "\<forall>l1 \<in> set ls. \<forall>l2 \<in> set ls. l1 \<noteq> l2 \<longrightarrow>
               \<not> path_prefix (ML_Path l1) (ML_Path l2) \<and> ML_Reach l1 \<inter> ML_Reach l2 = {}"
    proof (intro ballI impI)
      fix l1 l2 assume a1: "l1 \<in> set ls" and a2: "l2 \<in> set ls" and ne: "l1 \<noteq> l2"
      from LS[OF a1] obtain n1 where n1: "n1 \<in> xbel" and s1: "lfo n1 = Some l1" by blast
      from LS[OF a2] obtain n2 where n2: "n2 \<in> xbel" and s2: "lfo n2 = Some l2" by blast
      have "n1 \<noteq> n2" using ne s1 s2 by auto
      from two[OF n1 n2 s1 s2 this]
      show "\<not> path_prefix (ML_Path l1) (ML_Path l2) \<and> ML_Reach l1 \<inter> ML_Reach l2 = {}" .
    qed
    from d t show ?thesis unfolding leaves_apart_def by (rule conjI)
  qed
  \<comment> \<open>the node against the change of the memory\<close>
  let ?OR = "old_rest xmemE tyK vK bsK ls"
  have ore: "?OR = xRK - \<Union> (ML_Old ` set ls)" by (rule old_rest_def[OF xx_fkE])
  have oldin: "xold n \<inter> ?OR = {}" if n: "n \<in> xbel" for n
  proof (cases "lfo n")
    case None
    from xlfN(3)[OF XLN[OF n None]] show ?thesis by simp
  next
    case (Some lf)
    from xlfS(4)[OF XLS[OF n Some]] have "xold n \<subseteq> ML_Old lf" by blast
    with SL[OF n Some] show ?thesis unfolding ore by blast
  qed
  have n2': "pieces_X cs.xpcs \<inter> ?OR = {}"
  proof (rule ccontr)
    assume "pieces_X cs.xpcs \<inter> ?OR \<noteq> {}"
    then obtain x l where l: "l < length (ref_params info)" and xo: "x \<in> xold l" and xr: "x \<in> ?OR"
      unfolding xx_X_old by auto
    show False
    proof (cases "l \<in> xbel")
      case True
      from oldin[OF True] xo xr show False by blast
    next
      case False
      from xx_apart(2)[OF am xr_lpK xr_pcK l xr_not_below[OF l False]] xo xr show False unfolding ore by blast
    qed
  qed
  have bKn: "bK \<notin> xRK" if "qK = MP_Addr bK oK" for bK oK by (rule own_atD(4)[OF ownK that])
  have n1': "\<forall>b j. dirty (pieces_R cs.xpcs) b j \<longrightarrow> in_range qK (gsz genv enc tyK) b j \<or> b \<in> ?OR
              \<longrightarrow> (\<exists>lf \<in> set ls. in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b j)"
  proof (intro allI impI)
    fix b j assume dk: "dirty (pieces_R cs.xpcs) b j" and hyp: "in_range qK (gsz genv enc tyK) b j \<or> b \<in> ?OR"
    from dk obtain ofs ln where rin: "(MP_Addr b ofs, ln) \<in> pieces_R cs.xpcs" and j1: "ofs \<le> j" and j2: "j < ofs + ln"
      unfolding dirty_def by blast
    have inF: "b \<in> F1"
    proof (rule disjE[OF hyp])
      assume ir: "in_range qK (gsz genv enc tyK) b j"
      then obtain oK where qe: "qK = MP_Addr b oK" and "oK \<le> j" "j < oK + gsz genv enc tyK" unfolding in_range_def by blast
      then have "gsz genv enc tyK \<noteq> 0" by simp
      from KF1[rule_format, OF qe this] show ?thesis .
    next
      assume "b \<in> ?OR"
      then show ?thesis using xr_K_F1 unfolding ore by blast
    qed
    from rin show "\<exists>lf \<in> set ls. in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b j"
    proof (cases rule: xx_R_cases)
      case buf
      with inF show ?thesis by simp
    next
      case (arg l)
      have irl: "in_range (fst (fst (xpiece l))) (snd (fst (xpiece l))) b j" unfolding arg(2) using j1 j2 by simp
      show ?thesis
      proof (cases "l \<in> xbel")
        case False
        note A = xx_apart[OF am xr_lpK xr_pcK arg(1) xr_not_below[OF arg(1) False]]
        from A(4) have nbK: "b \<notin> xRK" unfolding arg(2) by simp
        from hyp nbK have ir: "in_range qK (gsz genv enc tyK) b j" unfolding ore by blast
        then obtain oK where qe: "qK = MP_Addr b oK" and k1: "oK \<le> j" and k2: "j < oK + gsz genv enc tyK"
          unfolding in_range_def by blast
        have nem: "\<not> empty_array tyK" using k1 k2 empty_array_gsz[of tyK genv enc] by auto
        from A(1) have "ptr_regions_disjoint (qK, gsz genv enc tyK) (MP_Addr b ofs, ln)"
          unfolding wr_range_complete[OF ctK nem] arg(2) .
        with k1 k2 j1 j2 show ?thesis unfolding qe ptr_regions_disjoint_def by simp
      next
        case True
        show ?thesis
        proof (cases "lfo l")
          case None
          from xlfN(2)[OF XLN[OF True None]] arg(2) j1 j2 show ?thesis by simp
        next
          case (Some lf)
          from xlfS(6)[OF XLS[OF True Some], rule_format, OF irl]
          show ?thesis
          proof
            assume "in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b j"
            with SL[OF True Some] show ?thesis by blast
          next
            assume bo: "b \<in> ML_Old lf"
            with SL[OF True Some] have "b \<notin> ?OR" unfolding ore by blast
            with hyp have ir: "in_range qK (gsz genv enc tyK) b j" by blast
            then obtain oK where qe: "qK = MP_Addr b oK" unfolding in_range_def by blast
            from bKn[OF qe] xlfS(5)[OF XLS[OF True Some]] bo show ?thesis by blast
          qed
        qed
      qed
    qed
  qed
  have n3': "\<forall>b ofs. qK = MP_Addr b ofs \<longrightarrow> b \<notin> pieces_X cs.xpcs" by (rule rootD)
  have n4': "\<forall>lf \<in> set ls. ML_Reach lf \<inter> ?OR = {}"
  proof
    fix lf assume "lf \<in> set ls"
    from LS[OF this] obtain n where nb: "n \<in> xbel" and s: "lfo n = Some lf" by blast
    from xlfS(4)[OF XLS[OF nb s]] obtain B where o1: "ML_Old lf = B \<union> xold n" and r1: "ML_Reach lf = B \<union> xnew n" by blast
    have "B \<inter> ?OR = {}" using o1 \<open>lf \<in> set ls\<close> unfolding ore by blast
    moreover have "xnew n \<inter> ?OR = {}"
      using xx_new(1)[OF belN[OF nb]] n2' xr_K_old unfolding ore by fastforce
    ultimately show "ML_Reach lf \<inter> ?OR = {}" unfolding r1 by blast
  qed
  have nf: "node_frame xmemE (pieces_R cs.xpcs) (pieces_X cs.xpcs) tyK qK vK bsK ls"
    unfolding node_frame_def[OF xx_fkE] by (intro conjI n1' n2' n3' n4')
  note LN = leaves_update[OF xx_fkE ownK ctK lo ap up nf]
  \<comment> \<open>what the node reaches\<close>
  have sub: "?OR \<union> \<Union> (ML_Reach ` set ls) \<subseteq> (xRK - (\<Union>n \<in> xbel. xold n)) \<union> (\<Union>n \<in> xbel. xnew n)"
  proof
    fix x assume "x \<in> ?OR \<union> \<Union> (ML_Reach ` set ls)"
    then show "x \<in> (xRK - (\<Union>n \<in> xbel. xold n)) \<union> (\<Union>n \<in> xbel. xnew n)"
    proof
      assume xr: "x \<in> ?OR"
      then have "x \<in> xRK" unfolding ore by simp
      moreover have "x \<notin> xold n" if "n \<in> xbel" for n using oldin[OF that] xr by blast
      ultimately show ?thesis by blast
    next
      assume "x \<in> \<Union> (ML_Reach ` set ls)"
      then obtain lf where lf: "lf \<in> set ls" and xl: "x \<in> ML_Reach lf" by blast
      from LS[OF lf] obtain n where nb: "n \<in> xbel" and s: "lfo n = Some lf" by blast
      from xlfS(4)[OF XLS[OF nb s]] obtain B where r1: "ML_Reach lf = B \<union> xnew n" and bK: "B \<subseteq> xRK"
        and bX: "B \<inter> pieces_X cs.xpcs = {}" by blast
      from xl[unfolded r1] show ?thesis
      proof
        assume xb: "x \<in> B"
        have "x \<notin> xold l" if "l \<in> xbel" for l using bX xb belN[OF that] unfolding xx_X_old by blast
        with xb bK show ?thesis by blast
      next
        assume "x \<in> xnew n"
        with nb show ?thesis by blast
      qed
    qed
  qed
  \<comment> \<open>the descriptor of an array T[*]\<close>
  have desc: "mem_read mem' qK (gsz genv enc tyK) = Some bsK"
    if ni: "\<not> inplace tyK"
      and hyp: "\<forall>n \<in> xbel. strip_casts (snd (xloc n)) = kp \<longrightarrow>
                  \<not> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims)"
  proof (cases "\<exists>lf \<in> set ls. ML_Path lf = []")
    case True
    then obtain lf where lf: "lf \<in> set ls" and p0: "ML_Path lf = []" by blast
    from LS[OF lf] obtain n where nb: "n \<in> xbel" and s: "lfo n = Some lf" by blast
    from nb have pr: "path_prefix kp (strip_casts (snd (xloc n)))" unfolding xbel_def by simp
    have "strip_casts (snd (xloc n)) = kp"
      using xlfS(1)[OF XLS[OF nb s]] p0 pr unfolding path_prefix_def by (metis append_take_drop_id append_Nil2)
    from hyp[rule_format, OF nb this] xlfS(7)[OF XLS[OF nb s]] p0 ni show ?thesis by blast
  next
    case False
    from ni obtain e dims where tyK: "tyK = CoreTy_Array e dims" and nfx: "\<not> dims_all_fixed dims"
      unfolding inplace_def by blast
    from own_atD(2)[OF ownK, unfolded tyK] obtain al sizes elems where vK: "vK = CV_Array al sizes elems"
      by (cases vK) simp_all
    have ho: "heads_ok ls" unfolding heads_ok_def
    proof
      fix lf assume lf: "lf \<in> set ls"
      from False lf have ne: "ML_Path lf \<noteq> []" by blast
      from lo[rule_format, OF lf, unfolded leaf_ok_def[OF xx_fkE]] have "no_cast (ML_Path lf)" by blast
      with ne have "\<not> is_cast (hd (ML_Path lf))" unfolding no_cast_def by (auto simp: is_cast_iff)
      with ne show "ML_Path lf \<noteq> [] \<and> \<not> is_cast (hd (ML_Path lf))" by simp
    qed
    show ?thesis unfolding tyK
      by (rule desc_kept[OF xx_fkE ownK[unfolded tyK vK] nfx ctK[unfolded tyK] lo[unfolded tyK vK] ho
            nf[unfolded tyK vK] ap up[unfolded vK]])
  qed
  from gw leaf_new_mono[OF LN sub] desc show ?thesis by blast
qed

end

context ext_exit
begin

(* A mutable cell after the call. It represents the value that the updates
   of the ref arguments in it give, owns what it reaches, and reaches what
   it reached apart from the old values of those arguments, and what their
   updates reach: xr_new at the cell. *)
lemma xx_cell:
  assumes c: "c \<in> FM_Mut fm"
  shows "cell_rep genv enc hmap mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)"
    and "cell_owned genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)"
    and "xcr' c \<subseteq> (xcr c - (\<Union>n \<in> xin c. xold n)) \<union> (\<Union>n \<in> xin c. xnew n)"
proof -
  let ?T = "FM_Typing fm ! c" and ?rg = "FM_Regions fm ! c"
  from xx_cell_node[OF c] obtain bsc where own: "own_at xmemE ?T (region_ptr ?rg) (IS_Store st ! c) bsc"
    and cr: "xcr c = reach_blocks genv enc xmemE ?T (IS_Store st ! c) bsc"
    and ct: "is_complete_type ?T" by blast
  \<comment> \<open>the block of the cell is old, and in no piece of the call\<close>
  have rp: "region_ptr ?rg = MP_Addr (fst ?rg) (snd ?rg)" by (simp add: region_ptr_def)
  have nold: "fst ?rg \<notin> xcr c" using own_atD(4)[OF own rp] cr by simp
  have npx: "fst ?rg \<notin> pieces_X cs.xpcs"
  proof
    assume "fst ?rg \<in> pieces_X cs.xpcs"
    then obtain l where l: "l < length (ref_params info)" and xo: "fst ?rg \<in> xold l" unfolding xx_X_old by auto
    note O = xx_old_in[OF l]
    from subsetD[OF O(2) xo] have in1: "fst ?rg \<in> xcr (fst (xloc l))" .
    show False
    proof (cases "fst (xloc l) = c")
      case True
      with in1 nold show False by simp
    next
      case False
      then have ne: "c \<noteq> fst (xloc l)" by simp
      from fr_owned[OF xx_frE, unfolded mut_owned_def, THEN conjunct2, rule_format, OF c O(1) ne] in1
      show False by blast
    qed
  qed
  have live: "fst ?rg < MM_Next (MS_Mem ms1)"
  proof -
    from mem_read_Some_block[OF own_atD(1)[OF own]] rp obtain data where
      "fmlookup (MM_Blocks xmemE) (fst ?rg) = Some data" by auto
    with xx_wfE have "fst ?rg < MM_Next xmemE" unfolding mem_wf_def by (metis fmdom'I)
    then show ?thesis by (simp add: xx_nxE)
  qed
  have nnew: "fst ?rg \<notin> xnew n" if n: "n < length (ref_params info)" for n
    using subsetD[OF xx_new(1)[OF n], of "fst ?rg"] npx live by auto
  have al: "FM_Alias fm c = None" by (rule mut_plain[OF fr_owned[OF fr] c])
  have rf: "fst ?rg \<in> F1"
    using fr_foot[OF fr, unfolded foot_ok_def, THEN conjunct2, THEN conjunct1, rule_format, OF ce_mut_lt[OF c] al] F1
    by blast
  \<comment> \<open>the cell as a node\<close>
  have root: "ext_root m cnames mainName prog enc P hmap d ctx tight cg fm fm0 fmn st stn ms1 ms0 f cf info tys args vs
                rvals svals avals rrs ifargs subst R W K F1 T k E w' us v st' mem' r c [] (region_ptr ?rg) ?T
                (IS_Store st ! c) bsc"
  proof (rule ext_root.intro[OF ext_exit_axioms], unfold_locales)
    show "c \<in> FM_Mut fm" by (rule c)
    show "no_cast []" by simp
    show "place_of F1 genv enc xmemE ?T (region_ptr ?rg) [] (region_ptr ?rg)" by simp
    show "type_at_path genv ?T [] = Some ?T" by simp
    show "get_value_at_path (IS_Store st ! c) [] = Inr (IS_Store st ! c)" by simp
    show "own_at xmemE ?T (region_ptr ?rg) (IS_Store st ! c) bsc" by (rule own)
    show "is_complete_type ?T" by (rule ct)
    show "reach_blocks genv enc xmemE ?T (IS_Store st ! c) bsc \<subseteq> xcr c" unfolding cr by simp
    show "\<forall>b off. region_ptr ?rg = MP_Addr b off \<longrightarrow> gsz genv enc ?T \<noteq> 0 \<longrightarrow> b \<in> F1" using rf unfolding rp by simp
    show "\<forall>b off. region_ptr ?rg = MP_Addr b off \<longrightarrow> b \<notin> pieces_X cs.xpcs" using npx unfolding rp by simp
    show "\<forall>n < length (ref_params info). fst (xloc n) = c \<longrightarrow> \<not> path_prefix [] (strip_casts (snd (xloc n)))
            \<longrightarrow> \<not> path_prefix (strip_casts (snd (xloc n))) []" by (simp add: path_prefix_def)
  qed
  have be: "ext_root.xbel info rrs c [] = xin c"
    unfolding ext_root.xbel_def[OF root] xin_def xloc_def by (simp add: path_prefix_def)
  from ext_root.xr_new[OF root, unfolded be] obtain wK where
    gw: "get_value_at_path (IS_Store st' ! c) [] = Inr wK"
    and ln: "leaf_new mem' ?T (region_ptr ?rg) wK
               ((reach_blocks genv enc xmemE ?T (IS_Store st ! c) bsc - (\<Union>n \<in> xin c. xold n)) \<union> (\<Union>n \<in> xin c. xnew n))"
    by blast
  have we: "wK = IS_Store st' ! c" using gw by simp
  from ln[unfolded leaf_new_def we, folded cr] obtain bs' where
    rd: "mem_read mem' (region_ptr ?rg) (gsz genv enc ?T) = Some bs'"
    and rep: "rep_val genv enc hmap mem' ?T (IS_Store st' ! c) bs'"
    and ow: "val_owned genv enc mem' ?T (IS_Store st' ! c) bs'"
    and re: "reach_blocks genv enc mem' ?T (IS_Store st' ! c) bs'
             \<subseteq> (xcr c - (\<Union>n \<in> xin c. xold n)) \<union> (\<Union>n \<in> xin c. xnew n)" by blast
  show "cell_rep genv enc hmap mem' ?T (IS_Store st' ! c) ?rg"
    unfolding cell_rep_def region_bytes_def using rd rep by simp
  have nb': "fst ?rg \<notin> reach_blocks genv enc mem' ?T (IS_Store st' ! c) bs'"
  proof
    assume "fst ?rg \<in> reach_blocks genv enc mem' ?T (IS_Store st' ! c) bs'"
    with re have "fst ?rg \<in> xcr c \<or> (\<exists>n \<in> xin c. fst ?rg \<in> xnew n)" by blast
    then show False
    proof
      assume "fst ?rg \<in> xcr c"
      with nold show False by simp
    next
      assume "\<exists>n \<in> xin c. fst ?rg \<in> xnew n"
      then obtain n where "n \<in> xin c" and x: "fst ?rg \<in> xnew n" by blast
      then have "n < length (ref_params info)" unfolding xin_def by simp
      from nnew[OF this] x show False by simp
    qed
  qed
  show "cell_owned genv enc mem' ?T (IS_Store st' ! c) ?rg"
    unfolding cell_owned_def region_bytes_def using rd ow nb' by simp
  have x': "xcr' c = reach_blocks genv enc mem' ?T (IS_Store st' ! c) bs'"
    unfolding cell_reach_def region_bytes_def using rd by simp
  show "xcr' c \<subseteq> (xcr c - (\<Union>n \<in> xin c. xold n)) \<union> (\<Union>n \<in> xin c. xnew n)"
    unfolding x' by (rule re)
qed

lemma xx_cell_cases:
  assumes c: "c \<in> FM_Mut fm" and x: "x \<in> xcr' c"
  obtains (old) "x \<in> xcr c" and "x \<notin> (\<Union>n \<in> xin c. xold n)"
  | (new) n where "n < length (ref_params info)" and "fst (xloc n) = c" and "x \<in> xnew n"
proof -
  from subsetD[OF xx_cell(3)[OF c] x] show thesis
  proof (rule UnE)
    assume "x \<in> xcr c - (\<Union>n \<in> xin c. xold n)"
    then have "x \<in> xcr c" and "x \<notin> (\<Union>n \<in> xin c. xold n)" by simp_all
    then show thesis by (rule old)
  next
    assume "x \<in> (\<Union>n \<in> xin c. xnew n)"
    then obtain n where n: "n \<in> xin c" and xn: "x \<in> xnew n" by blast
    from n have "n < length (ref_params info)" and "fst (xloc n) = c" unfolding xin_def by simp_all
    then show thesis using xn by (rule new)
  qed
qed

(* A block that a cell still reaches of what it reached is in no piece of
   the call and is not new, so no update reaches it. *)
lemma xx_cross:
  assumes a: "a \<in> FM_Mut fm" and xa: "x \<in> xcr a" and xo: "x \<notin> (\<Union>n \<in> xin a. xold n)"
    and l: "l < length (ref_params info)" and xl: "x \<in> xnew l"
  shows False
proof -
  from subsetD[OF xx_new(1)[OF l] xl] have "x \<in> pieces_X cs.xpcs \<or> MM_Next (MS_Mem ms1) \<le> x" by simp
  moreover have "x \<notin> pieces_X cs.xpcs"
  proof
    assume "x \<in> pieces_X cs.xpcs"
    with xa xo have "x \<in> (xcr a - (\<Union>n \<in> xin a. xold n)) \<inter> pieces_X cs.xpcs" by simp
    with xx_cr_rest[OF a] show False by simp
  qed
  moreover have "x < MM_Next (MS_Mem ms1)" using subsetD[OF xx_cr_old(2)[OF a] xa] by simp
  ultimately show False by simp
qed

lemma xx_mut:
  assumes c: "c \<in> FM_Mut fm"
  shows "cell_rep genv enc hmap mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)
       \<and> cell_owned genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)
       \<and> cell_reach genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c) \<subseteq> xH2
       \<and> cell_reach genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)
           \<subseteq> (\<Union>c' \<in> FM_Mut fm. cell_reach genv enc (MS_Mem xmsE) (FM_Typing fm ! c') (IS_Store st ! c')
                                     (FM_Regions fm ! c'))
             \<union> {MM_Next (MS_Mem xmsE)..}"
proof (intro conjI)
  note C = xx_cell[OF c]
  show "cell_rep genv enc hmap mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)" by (rule C(1))
  show "cell_owned genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)" by (rule C(2))
  show "xcr' c \<subseteq> xH2"
  proof
    fix x assume "x \<in> xcr' c"
    from c this show "x \<in> xH2"
    proof (cases rule: xx_cell_cases)
      case old
      have "x \<in> FM_Heap fm" by (rule subsetD[OF xx_cr_old(1)[OF c] old(1)])
      moreover have "x \<notin> pieces_X cs.xpcs"
      proof
        assume "x \<in> pieces_X cs.xpcs"
        with old have "x \<in> (xcr c - (\<Union>n \<in> xin c. xold n)) \<inter> pieces_X cs.xpcs" by simp
        with xx_cr_rest[OF c] show False by simp
      qed
      ultimately show ?thesis unfolding xH2_def by simp
    next
      case (new n)
      then show ?thesis unfolding xH2_def by auto
    qed
  qed
  show "xcr' c \<subseteq> (\<Union>c' \<in> FM_Mut fm. xcr c') \<union> {MM_Next (MS_Mem xmsE)..}"
  proof
    fix x assume "x \<in> xcr' c"
    from c this show "x \<in> (\<Union>c' \<in> FM_Mut fm. xcr c') \<union> {MM_Next (MS_Mem xmsE)..}"
    proof (cases rule: xx_cell_cases)
      case old
      with c show ?thesis by blast
    next
      case (new n)
      from subsetD[OF xx_new(1)[OF new(1)] new(3)]
      have "x \<in> pieces_X cs.xpcs \<or> MM_Next (MS_Mem ms1) \<le> x" by simp
      then show ?thesis
      proof
        assume "x \<in> pieces_X cs.xpcs"
        then obtain l where l: "l < length (ref_params info)" and xo: "x \<in> xold l" unfolding xx_X_old by auto
        note O = xx_old_in[OF l]
        from subsetD[OF O(2) xo] O(1) show ?thesis by blast
      next
        assume "MM_Next (MS_Mem ms1) \<le> x"
        then show ?thesis by (simp add: xx_nxE)
      qed
    qed
  qed
qed

lemma xx_mdisj:
  assumes c: "c \<in> FM_Mut fm" and c': "c' \<in> FM_Mut fm" and ne: "c \<noteq> c'"
  shows "cell_reach genv enc mem' (FM_Typing fm ! c) (IS_Store st' ! c) (FM_Regions fm ! c)
       \<inter> cell_reach genv enc mem' (FM_Typing fm ! c') (IS_Store st' ! c') (FM_Regions fm ! c') = {}"
proof (rule ccontr)
  assume "xcr' c \<inter> xcr' c' \<noteq> {}"
  then obtain x where x1: "x \<in> xcr' c" and x2: "x \<in> xcr' c'" by blast
  from c x1 show False
  proof (cases rule: xx_cell_cases)
    case o1: old
    from c' x2 show False
    proof (cases rule: xx_cell_cases)
      case old
      have "x \<in> xcr c \<inter> xcr c'" using o1(1) old(1) by simp
      with xx_cr_disj[OF c c' ne] show False by simp
    next
      case (new l)
      show False by (rule xx_cross[OF c o1 new(1) new(3)])
    qed
  next
    case n1: (new n)
    from c' x2 show False
    proof (cases rule: xx_cell_cases)
      case old
      show False by (rule xx_cross[OF c' old n1(1) n1(3)])
    next
      case (new l)
      have "n \<noteq> l" using n1(2) new(2) ne by auto
      from xx_new_disj[OF n1(1) new(1) this] n1(3) new(3) show False by blast
    qed
  qed
qed

subsection \<open>No block is lost\<close>

lemma xx_resX: "results_X genv enc info (map (ity st) tys) mem' avals us = (\<Union>n < length (ref_params info). xnew n)"
  unfolding results_X_def xnew_def ..

(* The old and the new value of a ref argument own what they reach, so the
   pieces are finite and counted by the values, up to the block of the data
   of a view, which is the same before and after. *)
lemma xx_arg_card:
  assumes n: "n < length (ref_params info)"
  shows "finite (xold n)" and "finite (xnew n)"
    and "nblk genv (xty n) (ref_val info vs n) + card (xnew n) = nblk genv (xty n) (us ! n) + card (xold n)"
proof -
  from xx_arg[OF n] obtain a p q bs where xl: "xloc n = (a, p)" and am: "a \<in> FM_Mut fm"
    and qe: "q = ref_ptr info avals n"
    and po: "place_of F1 genv enc xmemE (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some (xty n)"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr (ref_val info vs n)"
    and rdE: "mem_read xmemE q (gsz genv enc (xty n)) = Some bs"
    and rd1: "mem_read (MS_Mem ms1) q (gsz genv enc (xty n)) = Some bs"
    and xp: "xpiece n = (wr_range (xty n) q bs, wr_reach xmemE (xty n) (ref_val info vs n) bs)"
    by (elim exE conjE)
  from gnode_cell[OF xx_frE am] obtain bsc where
    nd: "gnode xmemE (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store st ! a) bsc" by auto
  from gnode_walk[OF nd po gv] obtain ty2 bs2 where t2: "type_at_path genv (FM_Typing fm ! a) p = Some ty2"
    and nd2: "gnode xmemE ty2 q (ref_val info vs n) bs2" by blast
  have te: "ty2 = xty n" using tp t2 by simp
  have be: "bs2 = bs" using gnodeD(1)[OF nd2] rdE unfolding te by simp
  note nd3 = nd2[unfolded te be]
  have view: "\<exists>e dims. xty n = CoreTy_Array e dims \<and> \<not> dims_all_fixed dims" if "\<not> is_complete_type (xty n)"
    using gnode_view[OF nd3 that] by blast
  have xo: "xold n = piece_reach genv enc xmemE (xty n) (ref_val info vs n) bs" unfolding xold_def xp by simp
  note C = piece_reach_card[OF venc gnodeD(2)[OF nd3] gnodeD(3)[OF nd3] view]
  from xx_res[OF n] obtain bs' where rd': "mem_read mem' (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs'"
    and rep': "rep_val genv enc hmap mem' (xty n) (us ! n) bs'"
    and ow': "val_owned genv enc mem' (xty n) (us ! n) bs'"
    and xn: "xnew n = piece_reach genv enc mem' (xty n) (us ! n) bs'"
    and inc: "\<not> is_complete_type (xty n) \<longrightarrow>
                mem_read (MS_Mem ms1) (ref_ptr info avals n) (gsz genv enc (xty n)) = Some bs'"
    by (elim exE conjE)
  note C' = piece_reach_card[OF venc rep' ow' view]
  have de: "desc_count enc (xty n) bs' = desc_count enc (xty n) bs"
  proof (cases "is_complete_type (xty n)")
    case True
    then show ?thesis by (simp add: desc_count_def)
  next
    case False
    with inc rd1 qe have "bs' = bs" by simp
    then show ?thesis by simp
  qed
  show "finite (xold n)" unfolding xo by (rule C(1))
  show "finite (xnew n)" unfolding xn by (rule C'(1))
  show "nblk genv (xty n) (ref_val info vs n) + card (xnew n) = nblk genv (xty n) (us ! n) + card (xold n)"
    unfolding xo xn using C(2) C'(2) de by simp
qed

lemma xx_in_set: "set (xns c) = xin c"
  unfolding xns_def xin_def by auto

(* The updates of the ref arguments in a cell, counted. *)
lemma xx_cell_count:
  assumes c: "c \<in> FM_Mut fm"
  shows "nblk genv (FM_Typing fm ! c) (IS_Store st' ! c) + (\<Sum>n \<in> xin c. nblk genv (xty n) (ref_val info vs n))
       = nblk genv (FM_Typing fm ! c) (IS_Store st ! c) + (\<Sum>n \<in> xin c. nblk genv (xty n) (us ! n))"
proof -
  have cl: "c < length (IS_Store st)" by (rule ce_mut_lt[OF c])
  have vt: "value_has_type genv (IS_Store st ! c) (FM_Typing fm ! c)" by (rule cell_typed[OF fr cl])
  let ?old = "\<lambda>n. nblk genv (xty n) (ref_val info vs n)" and ?new = "\<lambda>n. nblk genv (xty n) (us ! n)"
  have each: "\<forall>n \<in> set (xns c). \<exists>ty' vo. type_at_path genv (FM_Typing fm ! c) (fst (xpu n)) = Some ty'
                 \<and> get_value_at_path (IS_Store st ! c) (fst (xpu n)) = Inr vo
                 \<and> value_has_type genv (snd (xpu n)) ty'
                 \<and> ?old n = nblk genv ty' vo \<and> ?new n = nblk genv ty' (snd (xpu n))"
  proof
    fix n assume "n \<in> set (xns c)"
    then have nN: "n < length (ref_params info)" and cn: "fst (xloc n) = c" unfolding xns_def by simp_all
    from xx_arg[OF nN] obtain a p where xl: "xloc n = (a, p)"
      and tp: "type_at_path genv (FM_Typing fm ! a) p = Some (xty n)"
      and gv: "get_value_at_path (IS_Store st ! a) p = Inr (ref_val info vs n)" by blast
    have ac: "a = c" using cn xl by simp
    show "\<exists>ty' vo. type_at_path genv (FM_Typing fm ! c) (fst (xpu n)) = Some ty'
                 \<and> get_value_at_path (IS_Store st ! c) (fst (xpu n)) = Inr vo
                 \<and> value_has_type genv (snd (xpu n)) ty'
                 \<and> ?old n = nblk genv ty' vo \<and> ?new n = nblk genv ty' (snd (xpu n))"
      using tp gv ust[rule_format, OF nN] unfolding xpu_def xl ac
      by (intro exI[of _ "xty n"] exI[of _ "ref_val info vs n"]) simp
  qed
  have d: "distinct (xns c)" unfolding xns_def by simp
  from nblk_rupds[OF xx_rupds[OF cl] xx_paths_apart vt each]
  show ?thesis unfolding sum_list_distinct_conv_sum_set[OF d] xx_in_set .
qed

(* So a mutable cell reaches after the call exactly what it reached apart
   from the old values of the ref arguments in it, and what their updates
   reach: it reaches no more (xx_cell), and as many blocks. *)
lemma xx_cell_eq:
  assumes c: "c \<in> FM_Mut fm"
  shows "xcr' c = (xcr c - (\<Union>n \<in> xin c. xold n)) \<union> (\<Union>n \<in> xin c. xnew n)"
proof -
  let ?O = "\<Union>n \<in> xin c. xold n" and ?Nw = "\<Union>n \<in> xin c. xnew n"
  have fin: "finite (xin c)" unfolding xin_def by simp
  have inN: "n < length (ref_params info)" if "n \<in> xin c" for n using that unfolding xin_def by simp
  have inc: "fst (xloc n) = c" if "n \<in> xin c" for n using that unfolding xin_def by simp
  note cc = mut_cell_card[OF xx_frE c]
  note cc' = cell_card[OF xx_cell(1)[OF c] xx_cell(2)[OF c]]
  have fo: "\<forall>n \<in> xin c. finite (xold n)" using xx_arg_card(1)[OF inN] by blast
  have fn: "\<forall>n \<in> xin c. finite (xnew n)" using xx_arg_card(2)[OF inN] by blast
  have od: "\<forall>n \<in> xin c. \<forall>l \<in> xin c. n \<noteq> l \<longrightarrow> xold n \<inter> xold l = {}"
  proof (intro ballI impI)
    fix n l assume n: "n \<in> xin c" and l: "l \<in> xin c" and ne: "n \<noteq> l"
    from xe_ref_pieces_apart[unfolded pieces_apart_def, THEN conjunct2, rule_format, of n l] inN[OF n] inN[OF l] ne
    show "xold n \<inter> xold l = {}" unfolding xold_def by simp
  qed
  have nd: "\<forall>n \<in> xin c. \<forall>l \<in> xin c. n \<noteq> l \<longrightarrow> xnew n \<inter> xnew l = {}"
    using xx_new_disj[OF inN inN] by blast
  have fO: "finite ?O" using fin fo by blast
  have fN: "finite ?Nw" using fin fn by blast
  have cO: "card ?O = (\<Sum>n \<in> xin c. card (xold n))" by (rule card_UN_disjoint[OF fin fo od])
  have cN: "card ?Nw = (\<Sum>n \<in> xin c. card (xnew n))" by (rule card_UN_disjoint[OF fin fn nd])
  have osub: "?O \<subseteq> xcr c"
  proof
    fix x assume "x \<in> ?O"
    then obtain n where n: "n \<in> xin c" and x: "x \<in> xold n" by blast
    from xx_old_in(2)[OF inN[OF n]] x show "x \<in> xcr c" unfolding inc[OF n] by blast
  qed
  have cross: "(xcr c - ?O) \<inter> ?Nw = {}"
  proof (rule ccontr)
    assume "(xcr c - ?O) \<inter> ?Nw \<noteq> {}"
    then obtain x l where xc: "x \<in> xcr c" and xo: "x \<notin> ?O" and l: "l \<in> xin c" and xl: "x \<in> xnew l" by blast
    show False by (rule xx_cross[OF c xc xo inN[OF l] xl])
  qed
  have c1: "card (xcr c - ?O) + card ?O = card (xcr c)"
    using card_Diff_subset[OF fO osub] card_mono[OF conjunct1[OF cc] osub] by simp
  have cR: "card ((xcr c - ?O) \<union> ?Nw) = card (xcr c - ?O) + card ?Nw"
    by (rule card_Un_disjoint[OF _ fN cross]) (use cc in simp)
  have sums: "(\<Sum>n \<in> xin c. nblk genv (xty n) (ref_val info vs n)) + (\<Sum>n \<in> xin c. card (xnew n))
              = (\<Sum>n \<in> xin c. nblk genv (xty n) (us ! n)) + (\<Sum>n \<in> xin c. card (xold n))"
    unfolding sum.distrib[symmetric] by (rule sum.cong[OF refl]) (rule xx_arg_card(3)[OF inN])
  define So where "So = (\<Sum>n \<in> xin c. nblk genv (xty n) (ref_val info vs n))"
  define Sn where "Sn = (\<Sum>n \<in> xin c. nblk genv (xty n) (us ! n))"
  have e1: "card (xcr' c) + So = card (xcr c) + Sn"
    using xx_cell_count[OF c] cc cc' unfolding So_def Sn_def by simp
  have e2: "So + card ?Nw = Sn + card ?O" using sums unfolding So_def Sn_def cO cN .
  have ce: "card (xcr' c) = card ((xcr c - ?O) \<union> ?Nw)" unfolding cR using e1 e2 c1 by linarith
  show ?thesis
    by (rule card_subset_eq[OF _ xx_cell(3)[OF c] ce]) (use cc fN in simp)
qed

(* The accounting of the call: a block that is live after it and is new, or
   was reached by a mutable cell, is reached by a mutable cell. A new block
   is reached by the update of a ref argument (extern_no_leak), and so is a
   block of a piece of the call; any other block that a cell reached it
   reaches still. *)
theorem xx_leak:
  "leak_step fm st ms1 (fm \<lparr> FM_Foot := FM_Foot fm \<union> xH2, FM_Heap := xH2 \<rparr>) st' xms2"
proof (rule leak_stepI)
  fix a assume "a \<in> FM_Mut (fm \<lparr> FM_Foot := FM_Foot fm \<union> xH2, FM_Heap := xH2 \<rparr>)" and "length (IS_Store st) \<le> a"
  with ce_mut_lt[of a] show "a |\<in>| IS_Owned st'" by simp
next
  fix a assume "a |\<in>| IS_Owned st"
  then show "a |\<in>| IS_Owned st'" by (subst xx_st') simp
next
  assume t: tight
  let ?fm2 = "fm \<lparr> FM_Foot := FM_Foot fm \<union> xH2, FM_Heap := xH2 \<rparr>"
  have sameE: "\<forall>b. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
                 fmlookup (MM_Blocks (MS_Mem xmsE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    using xx_sameE by simp
  have kE: "keeps F1 ms1 xmsE"
    by (rule ce_caller_inv(5)[where msE = xmsE, OF _ _ _ _ _ _ sameE]) (simp_all add: xx_nxE xx_wfE)
  have "mut_reach fm st xmsE = mut_reach fm st ms1" by (rule mut_reach_keeps[OF fr keeps_mono[OF kE F1]])
  then have mr1: "mut_reach fm st ms1 = (\<Union>c \<in> FM_Mut fm. xcr c)" unfolding mut_reach_def by simp
  have mr2: "mut_reach ?fm2 st' xms2 = (\<Union>c \<in> FM_Mut fm. xcr' c)" unfolding mut_reach_def by simp
  show "acct (mut_reach fm st ms1) ms1 (mut_reach ?fm2 st' xms2) xms2"
  proof (rule acctI)
    fix b assume l: "fmlookup (MM_Blocks (MS_Mem xms2)) b \<noteq> None"
      and o: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<Longrightarrow> b \<in> mut_reach fm st ms1"
    have lv: "b \<in> live_blocks mem'" using l by (simp add: live_blocks_def)
    \<comment> \<open>what the update of a ref argument reaches, its cell reaches\<close>
    have new_in: "b \<in> mut_reach ?fm2 st' xms2" if n: "n < length (ref_params info)" and bn: "b \<in> xnew n" for n
    proof -
      note O = xx_old_in[OF n]
      have "n \<in> xin (fst (xloc n))" unfolding xin_def using n by simp
      with bn have "b \<in> xcr' (fst (xloc n))" unfolding xx_cell_eq[OF O(1)] by blast
      with O(1) show ?thesis unfolding mr2 by blast
    qed
    have "b \<in> mut_reach ?fm2 st' xms2"
    proof (cases "fmlookup (MM_Blocks (MS_Mem ms1)) b = None")
      case True
      have nb: "MM_Next (MS_Mem ms1) \<le> b"
      proof (rule ccontr)
        assume "\<not> MM_Next (MS_Mem ms1) \<le> b"
        then have "b < MM_Next (MS_Mem ms1)" by simp
        from fk[unfolded frame_kept_def, THEN conjunct2, rule_format, OF this True] l show False by simp
      qed
      from nl1[rule_format, OF t nb lv] obtain n where "n < length (ref_params info)" and "b \<in> xnew n"
        unfolding xx_resX by blast
      then show ?thesis by (rule new_in)
    next
      case False
      from o[OF False] obtain c where c: "c \<in> FM_Mut fm" and bc: "b \<in> xcr c" unfolding mr1 by blast
      show ?thesis
      proof (cases "b \<in> pieces_X cs.xpcs")
        case True
        from nl2[rule_format, OF t True lv] obtain n where "n < length (ref_params info)" and "b \<in> xnew n"
          unfolding xx_resX by blast
        then show ?thesis by (rule new_in)
      next
        case False
        then have "b \<notin> (\<Union>n \<in> xin c. xold n)" unfolding xx_X_old xin_def by blast
        with bc have "b \<in> xcr' c" unfolding xx_cell_eq[OF c] by blast
        with c show ?thesis unfolding mr2 by blast
      qed
    qed
    then show "b \<in> set (MS_Stack xms2) \<or> b \<in> mut_reach ?fm2 st' xms2" ..
  qed
qed


subsection \<open>The pieces of the caller\<close>

(* The old value of a ref argument below a node of the caller reached
   blocks that the node reached. *)
lemma xx_below_old:
  assumes c: "c \<in> FM_Mut fm" and nck: "no_cast kp"
    and pk: "place_of F1 genv enc xmemE (FM_Typing fm ! c) (region_ptr (FM_Regions fm ! c)) kp qK"
    and tk: "type_at_path genv (FM_Typing fm ! c) kp = Some tyK"
    and gk: "get_value_at_path (IS_Store st ! c) kp = Inr vK"
    and ownK: "own_at xmemE tyK qK vK bsK" and ctK: "is_complete_type tyK"
    and l: "l < length (ref_params info)" and lc: "fst (xloc l) = c"
    and pre: "path_prefix kp (strip_casts (snd (xloc l)))"
  shows "xold l \<subseteq> reach_blocks genv enc xmemE tyK vK bsK"
proof -
  let ?T = "FM_Typing fm ! c" and ?rg = "FM_Regions fm ! c"
  from xx_arg[OF l] obtain a2 p q bs where xl: "xloc l = (a2, p)" and am2: "a2 \<in> FM_Mut fm"
    and alt2: "a2 < length (IS_Store st)" and qe: "q = ref_ptr info avals l"
    and po2: "place_of F1 genv enc xmemE (FM_Typing fm ! a2) (region_ptr (FM_Regions fm ! a2)) p q"
    and tp2: "type_at_path genv (FM_Typing fm ! a2) p = Some (xty l)"
    and gv2: "get_value_at_path (IS_Store st ! a2) p = Inr (ref_val info vs l)"
    and rdE: "mem_read xmemE q (gsz genv enc (xty l)) = Some bs"
    and rd1: "mem_read (MS_Mem ms1) q (gsz genv enc (xty l)) = Some bs"
    and xp: "xpiece l = (wr_range (xty l) q bs, wr_reach xmemE (xty l) (ref_val info vs l) bs)"
    by (elim exE conjE)
  have ae: "a2 = c" using lc xl by simp
  note po = po2[unfolded ae] and tp = tp2[unfolded ae] and gv = gv2[unfolded ae]
  from xx_cell_node[OF c] obtain bsc where ownC: "own_at xmemE ?T (region_ptr ?rg) (IS_Store st ! c) bsc" by blast
  note oC = own_atD[OF ownC]
  from norm_path_split[of p] obtain cs0 where np: "norm_path p = strip_casts p @ cs0" by blast
  define rr where "rr = drop (length kp) (strip_casts p)"
  have e: "strip_casts p = kp @ rr"
    using pre unfolding xl path_prefix_def rr_def by (metis append_take_drop_id snd_conv)
  have pn: "place_of F1 genv enc xmemE ?T (region_ptr ?rg) (kp @ (rr @ cs0)) q"
    using place_of_norm[OF oC(2) oC(1) po gv] unfolding np e by simp
  have tn: "type_at_path genv ?T (kp @ (rr @ cs0)) = Some (xty l)" using type_at_norm_path[OF tp] unfolding np e by simp
  have gn: "get_value_at_path (IS_Store st ! c) (kp @ (rr @ cs0)) = Inr (ref_val info vs l)"
    using get_at_norm_path[OF gv] unfolding np e by simp
  note pb = place_of_below[OF oC(2) oC(1) nck pk tk gk pn tn gn]
  have nd: "gnode xmemE tyK qK vK bsK" unfolding gnode_def using own_atD[OF ownK] ctK by blast
  from gnode_walk[OF nd pb(1) pb(3)] obtain ty2 bs2 where t22: "type_at_path genv tyK (rr @ cs0) = Some ty2"
    and nd2: "gnode xmemE ty2 q (ref_val info vs l) bs2"
    and w2: "wr_reach xmemE ty2 (ref_val info vs l) bs2 \<subseteq> wr_reach xmemE tyK vK bsK" by blast
  have te2: "ty2 = xty l" using pb(2) t22 by simp
  have be2: "bs2 = bs" using gnodeD(1)[OF nd2] rdE unfolding te2 by simp
  have wK: "wr_reach xmemE tyK vK bsK = reach_blocks genv enc xmemE tyK vK bsK" unfolding wr_reach_def using ctK by simp
  show ?thesis using w2 unfolding te2 be2 wK xold_def xp by simp
qed

(* A ref argument in the cell of a target of the caller extends the target or
   does not alias it. *)
lemma xx_tgt_split:
  assumes t: "(a, p0, q0) \<in> FM_Wr fm" and l: "l < length (ref_params info)" and la: "fst (xloc l) = a"
  shows "(\<exists>rest. snd (xloc l) = p0 @ rest) \<or> \<not> lvalues_alias (a, p0) (a, snd (xloc l))"
proof -
  note TF = target_facts[OF fr si t]
  note TO = si_targets[OF si, unfolded targets_ok_def, THEN conjunct2, rule_format]
  have mem: "xloc l \<in> set (map (\<lambda>i. projr (rrs ! i)) (ref_params info))" unfolding xloc_def using l by simp
  from xx_loc(2)[OF mem] show ?thesis
  proof
    assume "fst (xloc l) \<in> fm_own fm st"
    with fm_ownD(1)[of "fst (xloc l)" fm st] TF(1) la show ?thesis by auto
  next
    assume "\<exists>p1 q1 rest. (fst (xloc l), p1, q1) \<in> FM_Wr fm \<and> snd (xloc l) = p1 @ rest"
    then obtain p1 q1 rest where t1: "(a, p1, q1) \<in> FM_Wr fm" and le: "snd (xloc l) = p1 @ rest"
      unfolding la by blast
    show ?thesis
    proof (cases "(p0, q0) = (p1, q1)")
      case True
      then show ?thesis using le by blast
    next
      case False
      have "\<not> lvalues_alias (a, p0) (a, p1)" by (rule TO[OF t t1 False])
      from not_alias_extend[OF this] show ?thesis unfolding le by blast
    qed
  qed
qed

(* The ref arguments below a target of the caller. *)
definition xtb :: "nat \<Rightarrow> LValuePath list \<Rightarrow> nat set" where
  "xtb a p0 = {n. n < length (ref_params info) \<and> fst (xloc n) = a
                  \<and> path_prefix (strip_casts p0) (strip_casts (snd (xloc n)))}"

lemma xx_tgt_below:
  assumes t: "(a, p0, q0) \<in> FM_Wr fm" and l: "l < length (ref_params info)" and la: "fst (xloc l) = a"
  shows "(l \<in> xtb a p0 \<and> (\<exists>rest. snd (xloc l) = p0 @ rest))
         \<or> (l \<notin> xtb a p0 \<and> \<not> lvalues_alias (a, p0) (a, snd (xloc l)))"
proof (rule disjE[OF xx_tgt_split[OF t l la]])
  assume ex: "\<exists>rest. snd (xloc l) = p0 @ rest"
  then obtain rest where "snd (xloc l) = p0 @ rest" ..
  then have "path_prefix (strip_casts p0) (strip_casts (snd (xloc l)))"
    by (simp add: strip_casts_append path_prefix_def)
  with l la ex show ?thesis unfolding xtb_def by simp
next
  assume na: "\<not> lvalues_alias (a, p0) (a, snd (xloc l))"
  then have "l \<notin> xtb a p0" unfolding xtb_def lvalues_alias_def by simp
  with na show ?thesis by simp
qed

(* The piece of a target of the caller after the call: it has the range
   that it had, and reaches what it reached apart from the old values of the
   ref arguments below it, and what their updates reach. *)
lemma xx_target:
  assumes t: "(a, p0, q0) \<in> FM_Wr fm"
    and pc2: "piece fm (st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>) (xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>)
                (WT_Target a p0 q0) = Some (rg, X2)"
  shows "\<exists>X. piece fm st xmsE (WT_Target a p0 q0) = Some (rg, X)
           \<and> X2 \<subseteq> (X - (\<Union>n \<in> xtb a p0. xold n)) \<union> (\<Union>n \<in> xtb a p0. xnew n)"
proof -
  let ?T = "FM_Typing fm ! a" and ?rg = "FM_Regions fm ! a" and ?kp = "strip_casts p0"
  note TF = target_facts[OF xx_frE xx_siE t]
  note am = TF(3)
  have po: "place_of F1 genv enc xmemE ?T (region_ptr ?rg) p0 q0" using place_of_mono[OF TF(7) F1] by simp
  from TF(8) obtain ty0 v0 bs0 where tp: "type_at_path genv ?T p0 = Some ty0"
    and gv: "get_value_at_path (IS_Store st ! a) p0 = Inr v0"
    and rd0: "mem_read xmemE q0 (gsz genv enc ty0) = Some bs0"
    and pcO: "piece fm st xmsE (WT_Target a p0 q0) = Some (wr_range ty0 q0 bs0, wr_reach xmemE ty0 v0 bs0)"
    by auto
  from pc2 tp obtain v2 bs2 where gv2: "get_value_at_path (IS_Store st' ! a) p0 = Inr v2"
    and rd2: "mem_read mem' q0 (gsz genv enc ty0) = Some bs2"
    and rge: "rg = wr_range ty0 q0 bs2" and X2e: "X2 = wr_reach mem' ty0 v2 bs2"
    by (auto simp: piece_def split: option.splits sum.splits)
  \<comment> \<open>the descriptor of a view is as it was\<close>
  have ef': "ext_frame (frame_R fm st xmsE \<union> ret_range cg fm st) (frame_X fm st xmsE) xmsE xms2"
    unfolding xx_RE xx_XE by (rule ext_frame_mono[OF xx_ef]) auto
  note ar = aux_stableD(1)[OF xx_siE ef']
  have inc: "\<not> is_complete_type ty0 \<longrightarrow> bs2 = bs0" using ar_read[OF ar t tp] rd0 rd2 by simp
  \<comment> \<open>the node at the path of the target without its casts\<close>
  have "\<exists>cs0 qS tyS vS bsS. norm_path p0 = strip_casts p0 @ cs0 \<and> (\<forall>s \<in> set cs0. is_cast s)
           \<and> place_of F1 genv enc xmemE ?T (region_ptr ?rg) (strip_casts p0) qS
           \<and> type_at_path genv ?T (strip_casts p0) = Some tyS
           \<and> get_value_at_path (IS_Store st ! a) (strip_casts p0) = Inr vS
           \<and> own_at xmemE tyS qS vS bsS \<and> is_complete_type tyS
           \<and> place_of F1 genv enc xmemE tyS qS cs0 q0 \<and> type_at_path genv tyS cs0 = Some ty0
           \<and> get_value_at_path vS cs0 = Inr v0
           \<and> reach_blocks genv enc xmemE tyS vS bsS \<subseteq> xcr a
           \<and> (\<forall>b off. qS = MP_Addr b off \<longrightarrow> gsz genv enc tyS \<noteq> 0 \<longrightarrow> b \<in> F1)
           \<and> lv_place F1 fm xmsE a (strip_casts p0) qS
           \<and> piece fm st xmsE (WT_Target a (strip_casts p0) qS)
               = Some (wr_range tyS qS bsS, reach_blocks genv enc xmemE tyS vS bsS)"
    by (rule xx_subnode[OF am po tp gv])
  then obtain cs0 qK tyK vK bsK where
    np: "norm_path p0 = ?kp @ cs0" and cs0: "\<forall>s \<in> set cs0. is_cast s"
    and p1: "place_of F1 genv enc xmemE ?T (region_ptr ?rg) ?kp qK"
    and t1: "type_at_path genv ?T ?kp = Some tyK"
    and g1: "get_value_at_path (IS_Store st ! a) ?kp = Inr vK"
    and ownK: "own_at xmemE tyK qK vK bsK" and ctK: "is_complete_type tyK"
    and p2: "place_of F1 genv enc xmemE tyK qK cs0 q0" and t2: "type_at_path genv tyK cs0 = Some ty0"
    and g2: "get_value_at_path vK cs0 = Inr v0"
    and subc: "reach_blocks genv enc xmemE tyK vK bsK \<subseteq> xcr a"
    and inF: "\<forall>b off. qK = MP_Addr b off \<longrightarrow> gsz genv enc tyK \<noteq> 0 \<longrightarrow> b \<in> F1"
    and lpK: "lv_place F1 fm xmsE a ?kp qK"
    and pcK: "piece fm st xmsE (WT_Target a ?kp qK)
               = Some (wr_range tyK qK bsK, reach_blocks genv enc xmemE tyK vK bsK)"
    by (elim exE conjE)
  let ?RK = "reach_blocks genv enc xmemE tyK vK bsK"
  from get_value_at_path_appendD[OF get_at_norm_path[OF gv2, unfolded np]] obtain wK where
    gwk: "get_value_at_path (IS_Store st' ! a) ?kp = Inr wK" and gwa: "get_value_at_path wK cs0 = Inr v2" by blast
  show ?thesis
  proof (cases "empty_array tyK")
    case True
    then obtain e dimsK where tyK: "tyK = CoreTy_Array e dimsK" and fxK: "dims_all_fixed dimsK"
      and cz: "dims_count dimsK = 0" unfolding empty_array_def by blast
    from casts_alloc[OF cs0 t2[unfolded tyK]] dims_all_fixed_not_allocatable[OF fxK] obtain dims0 where
      ty0: "ty0 = CoreTy_Array e dims0" and na: "\<not> allocatable_dims dims0" by blast
    have "value_has_type (CG_TyEnv cg) (IS_Store st' ! a) ?T"
      using sm' TF(2) xx_len unfolding state_matches_env_def store_well_typed_def by auto
    then have vt: "value_has_type genv (IS_Store st' ! a) ?T" unfolding fr_value_has_type_genv[OF fr] .
    have wt: "value_has_type genv wK tyK" by (rule get_value_at_path_type[OF vt t1 gwk])
    from wt[unfolded tyK] obtain alw sizesW elemsW where wK: "wK = CV_Array alw sizesW elemsW" by (cases wK) simp_all
    from wt[unfolded tyK wK] have mW: "sizes_match_dims sizesW dimsK"
      and dW: "fmdom elemsW = fset_of_list (all_indices sizesW)" by (simp_all add: fmap_matches_sizes_def)
    have cW: "sizes_count sizesW = 0" using sizes_match_dims_fixed[OF mW fxK] cz by simp
    have eW: "elemsW = fmempty" by (rule fmap_ext) (simp add: no_elems_of_count_0[OF dW cW])
    have "\<exists>al2. v2 = CV_Array al2 sizesW fmempty"
    proof (cases "cs0 = []")
      case True
      with gwa wK eW show ?thesis by auto
    next
      case False
      from casts_array[OF cs0 False gwa] wK eW show ?thesis by auto
    qed
    then obtain al2 where v2: "v2 = CV_Array al2 sizesW fmempty" ..
    have x2: "X2 = {}" unfolding X2e ty0 v2 by (rule piece_reach_no_elems[OF na])
    have rg0: "rg = wr_range ty0 q0 bs0"
    proof (cases "is_complete_type ty0")
      case True
      then show ?thesis unfolding rge wr_range_def by simp
    next
      case False
      with inc show ?thesis unfolding rge by simp
    qed
    from pcO rg0 x2 show ?thesis by simp
  next
    case nem: False
    have nck: "no_cast ?kp" by (rule no_cast_strip_casts)
    have rgK: "wr_range tyK qK bsK = (qK, gsz genv enc tyK)" by (rule wr_range_complete[OF ctK nem])
    have root: "ext_root m cnames mainName prog enc P hmap d ctx tight cg fm fm0 fmn st stn ms1 ms0 f cf info tys args vs
                  rvals svals avals rrs ifargs subst R W K F1 T k E w' us v st' mem' r a ?kp qK tyK vK bsK"
    proof (rule ext_root.intro[OF ext_exit_axioms], unfold_locales)
      show "a \<in> FM_Mut fm" by (rule am)
      show "no_cast ?kp" by (rule nck)
      show "place_of F1 genv enc xmemE ?T (region_ptr ?rg) ?kp qK" by (rule p1)
      show "type_at_path genv ?T ?kp = Some tyK" by (rule t1)
      show "get_value_at_path (IS_Store st ! a) ?kp = Inr vK" by (rule g1)
      show "own_at xmemE tyK qK vK bsK" by (rule ownK)
      show "is_complete_type tyK" by (rule ctK)
      show "?RK \<subseteq> xcr a" by (rule subc)
      show "\<forall>b off. qK = MP_Addr b off \<longrightarrow> gsz genv enc tyK \<noteq> 0 \<longrightarrow> b \<in> F1" by (rule inF)
      show "\<forall>b off. qK = MP_Addr b off \<longrightarrow> b \<notin> pieces_X cs.xpcs"
      proof (intro allI impI notI)
        fix b off assume qe: "qK = MP_Addr b off" and bx: "b \<in> pieces_X cs.xpcs"
        from bx obtain l where l: "l < length (ref_params info)" and xo: "b \<in> xold l" unfolding xx_X_old by auto
        show False
        proof (cases "fst (xloc l) = a \<and> l \<in> xtb a p0")
          case True
          then have "path_prefix ?kp (strip_casts (snd (xloc l)))" unfolding xtb_def by simp
          from xx_below_old[OF am nck p1 t1 g1 ownK ctK l conjunct1[OF True] this] xo own_atD(4)[OF ownK qe]
          show False by blast
        next
          case False
          have na: "fst (xloc l) \<noteq> a \<or> \<not> lvalues_alias (a, ?kp) (a, snd (xloc l))"
          proof (cases "fst (xloc l) = a")
            case True
            with xx_tgt_below[OF t l True] False show ?thesis by (simp add: lvalues_alias_def)
          qed simp
          from xx_apart(3)[OF am lpK pcK l na, unfolded rgK] xo qe show False by simp
        qed
      qed
      show "\<forall>n < length (ref_params info). fst (xloc n) = a \<longrightarrow> \<not> path_prefix ?kp (strip_casts (snd (xloc n)))
              \<longrightarrow> \<not> path_prefix (strip_casts (snd (xloc n))) ?kp"
      proof (intro allI impI)
        fix n assume n: "n < length (ref_params info)" and na: "fst (xloc n) = a"
          and np: "\<not> path_prefix ?kp (strip_casts (snd (xloc n)))"
        from n na np have "n \<notin> xtb a p0" unfolding xtb_def by simp
        with xx_tgt_below[OF t n na] show "\<not> path_prefix (strip_casts (snd (xloc n))) ?kp"
          by (simp add: lvalues_alias_def)
      qed
    qed
    have be: "ext_root.xbel info rrs a ?kp = xtb a p0"
      unfolding ext_root.xbel_def[OF root] xtb_def xloc_def by simp
    let ?Y = "(?RK - (\<Union>n \<in> xtb a p0. xold n)) \<union> (\<Union>n \<in> xtb a p0. xnew n)"
    from ext_root.xr_new[OF root, unfolded be] obtain wK2 where
      gw2: "get_value_at_path (IS_Store st' ! a) ?kp = Inr wK2"
      and ln2: "leaf_new mem' tyK qK wK2 ?Y"
      and desc: "\<not> inplace tyK \<longrightarrow> (\<forall>n \<in> xtb a p0. strip_casts (snd (xloc n)) = ?kp \<longrightarrow>
                    \<not> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims))
                 \<longrightarrow> mem_read mem' qK (gsz genv enc tyK) = Some bsK"
      by blast
    have "wK2 = wK" using gw2 gwk by simp
    note ln = ln2[unfolded this]
    have dk: "\<not> inplace tyK \<longrightarrow> (\<forall>e dims. ty0 = CoreTy_Array e dims \<longrightarrow> \<not> allocatable_dims dims)
               \<longrightarrow> mem_read mem' qK (gsz genv enc tyK) = Some bsK"
    proof (intro impI)
      assume ni: "\<not> inplace tyK" and nal: "\<forall>e dims. ty0 = CoreTy_Array e dims \<longrightarrow> \<not> allocatable_dims dims"
      from ni obtain e dimsK where tyK: "tyK = CoreTy_Array e dimsK" unfolding inplace_def by blast
      from casts_alloc[OF cs0 t2[unfolded tyK]] obtain dims0 where ty0: "ty0 = CoreTy_Array e dims0" by blast
      with nal have na0: "\<not> allocatable_dims dims0" by simp
      show "mem_read mem' qK (gsz genv enc tyK) = Some bsK"
      proof (rule desc[rule_format, OF ni])
        fix n assume nb: "n \<in> xtb a p0" and sk: "strip_casts (snd (xloc n)) = ?kp"
        from nb have nN: "n < length (ref_params info)" and la: "fst (xloc n) = a" unfolding xtb_def by simp_all
        from xx_tgt_below[OF t nN la] nb obtain rest where pe: "snd (xloc n) = p0 @ rest" by blast
        have "strip_casts rest = []" using sk unfolding pe strip_casts_append by simp
        then have rc: "\<forall>s \<in> set rest. is_cast s" unfolding strip_casts_filter by (simp add: filter_empty_conv)
        from xx_arg[OF nN] la pe have "type_at_path genv ?T (p0 @ rest) = Some (xty n)" by auto
        then have "type_at_path genv ty0 rest = Some (xty n)" by (simp add: PlaceOf.type_at_path_append tp)
        from casts_alloc[OF rc this[unfolded ty0]] na0
        show "\<not> (\<exists>e dims. xty n = CoreTy_Array e dims \<and> allocatable_dims dims)" by auto
      qed
    qed
    have "piece_range genv enc ty0 q0 bs2 = piece_range genv enc ty0 q0 bs0
       \<and> (\<exists>B. piece_reach genv enc mem' ty0 v2 bs2 \<subseteq> ?Y - B
            \<and> piece_reach genv enc xmemE ty0 v0 bs0 = ?RK - B)"
      by (rule casts_piece[OF ownK ctK cs0 p2 t2 g2 rd0 ln gwa rd2 inc dk])
    then obtain B where r: "wr_range ty0 q0 bs2 = wr_range ty0 q0 bs0"
      and s1: "wr_reach mem' ty0 v2 bs2 \<subseteq> ?Y - B" and s2: "wr_reach xmemE ty0 v0 bs0 = ?RK - B" by blast
    have "piece fm st xmsE (WT_Target a p0 q0) = Some (rg, wr_reach xmemE ty0 v0 bs0)" unfolding rge r by (rule pcO)
    moreover have "X2 \<subseteq> (wr_reach xmemE ty0 v0 bs0 - (\<Union>n \<in> xtb a p0. xold n)) \<union> (\<Union>n \<in> xtb a p0. xnew n)"
      unfolding X2e s2 using s1 by blast
    ultimately show ?thesis by blast
  qed
qed

(* The ref arguments below a piece of the caller. *)
definition xbl :: "WrTag \<Rightarrow> nat set" where
  "xbl t = (case t of WT_Cell c \<Rightarrow> xin c | WT_Target a p q \<Rightarrow> xtb a p)"

lemma xx_bl_lt: "n \<in> xbl t \<Longrightarrow> n < length (ref_params info)"
  unfolding xbl_def xin_def xtb_def by (cases t) simp_all

(* A piece of the caller after the call. *)
lemma xx_tag:
  assumes t: "t \<in> wr_tags fm st"
    and pc2: "piece fm (st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>) (xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>) t
              = Some (rg, X2)"
  shows "\<exists>X. piece fm st xmsE t = Some (rg, X)
           \<and> X2 \<subseteq> (X - (\<Union>n \<in> xbl t. xold n)) \<union> (\<Union>n \<in> xbl t. xnew n)
           \<and> (\<forall>l < length (ref_params info). l \<notin> xbl t \<longrightarrow> X \<inter> xold l = {})"
proof (cases t)
  case (WT_Cell c)
  with t have co: "c \<in> fm_own fm st" unfolding wr_tags_def by auto
  note cm = fm_ownD(3)[OF co]
  from pc2[unfolded WT_Cell] have rge: "rg = cell_range fm c" and X2e: "X2 = xcr' c" by (simp_all add: piece_def)
  have pcO: "piece fm st xmsE (WT_Cell c) = Some (rg, xcr c)" unfolding rge by (simp add: piece_def)
  have dis: "\<forall>l < length (ref_params info). l \<notin> xin c \<longrightarrow> xcr c \<inter> xold l = {}"
  proof (intro allI impI)
    fix l assume l: "l < length (ref_params info)" and "l \<notin> xin c"
    then have ne: "fst (xloc l) \<noteq> c" unfolding xin_def by simp
    note O = xx_old_in[OF l]
    from xx_cr_disj[OF O(1) cm ne] O(2) show "xcr c \<inter> xold l = {}" by blast
  qed
  have xb: "xbl (WT_Cell c) = xin c" by (simp add: xbl_def)
  show ?thesis unfolding WT_Cell xb X2e using pcO xx_cell(3)[OF cm] dis by blast
next
  case (WT_Target a p0 q0)
  with t have tw: "(a, p0, q0) \<in> FM_Wr fm" unfolding wr_tags_def by auto
  from xx_target[OF tw pc2[unfolded WT_Target]] obtain X where
    pcO: "piece fm st xmsE (WT_Target a p0 q0) = Some (rg, X)"
    and sub: "X2 \<subseteq> (X - (\<Union>n \<in> xtb a p0. xold n)) \<union> (\<Union>n \<in> xtb a p0. xnew n)" by blast
  note TF = target_facts[OF xx_frE xx_siE tw]
  have lp: "lv_place F1 fm xmsE a p0 q0" using place_of_mono[OF TF(7) F1] by (simp add: lv_place_plain[OF TF(4)])
  have dis: "\<forall>l < length (ref_params info). l \<notin> xtb a p0 \<longrightarrow> X \<inter> xold l = {}"
  proof (intro allI impI)
    fix l assume l: "l < length (ref_params info)" and nb: "l \<notin> xtb a p0"
    have na: "fst (xloc l) \<noteq> a \<or> \<not> lvalues_alias (a, p0) (a, snd (xloc l))"
    proof (cases "fst (xloc l) = a")
      case True
      with xx_tgt_below[OF tw l True] nb show ?thesis by simp
    qed simp
    from xx_apart(2)[OF TF(3) lp pcO l na] show "X \<inter> xold l = {}" .
  qed
  have xb: "xbl (WT_Target a p0 q0) = xtb a p0" by (simp add: xbl_def)
  show ?thesis unfolding WT_Target xb using pcO sub dis by blast
qed

(* No ref argument is below two pieces of the caller. *)
lemma xx_bl_disj:
  assumes t1: "t1 \<in> wr_tags fm st" and t2: "t2 \<in> wr_tags fm st" and ne: "t1 \<noteq> t2"
  shows "xbl t1 \<inter> xbl t2 = {}"
proof (rule ccontr)
  assume "xbl t1 \<inter> xbl t2 \<noteq> {}"
  then obtain n where n1: "n \<in> xbl t1" and n2: "n \<in> xbl t2" by blast
  note TO = si_targets[OF si, unfolded targets_ok_def, THEN conjunct2, rule_format]
  have cell_tgt: False if "c \<in> fm_own fm st" and "(a, p0, q0) \<in> FM_Wr fm" and "n \<in> xin c" and "n \<in> xtb a p0"
    for c a p0 q0
    using fm_ownD(1)[OF that(1)] target_facts(1)[OF fr si that(2)] that(3,4) unfolding xin_def xtb_def by simp
  show False
  proof (cases t1)
    case c1: (WT_Cell c)
    with t1 have co: "c \<in> fm_own fm st" unfolding wr_tags_def by auto
    show False
    proof (cases t2)
      case (WT_Cell c2)
      with n1 n2 c1 ne show False unfolding xbl_def xin_def by auto
    next
      case (WT_Target a p0 q0)
      with t2 have tw: "(a, p0, q0) \<in> FM_Wr fm" unfolding wr_tags_def by auto
      from cell_tgt[OF co tw] n1 n2 show False unfolding c1 WT_Target xbl_def by simp
    qed
  next
    case g1: (WT_Target a p0 q0)
    with t1 have tw: "(a, p0, q0) \<in> FM_Wr fm" unfolding wr_tags_def by auto
    show False
    proof (cases t2)
      case (WT_Cell c2)
      with t2 have co: "c2 \<in> fm_own fm st" unfolding wr_tags_def by auto
      from cell_tgt[OF co tw] n1 n2 show False unfolding g1 WT_Cell xbl_def by simp
    next
      case g2: (WT_Target a2 p2 q2)
      with t2 have tw2: "(a2, p2, q2) \<in> FM_Wr fm" unfolding wr_tags_def by auto
      from n1 n2 have ae: "a2 = a" and pr1: "path_prefix (strip_casts p0) (strip_casts (snd (xloc n)))"
        and pr2: "path_prefix (strip_casts p2) (strip_casts (snd (xloc n)))"
        unfolding g1 g2 xbl_def xtb_def by auto
      have "(p0, q0) \<noteq> (p2, q2)" using ne unfolding g1 g2 ae by simp
      from TO[OF tw tw2[unfolded ae] this] path_prefix_comparable[OF pr1 pr2] show False
        by (simp add: lvalues_alias_def)
    qed
  qed
qed

lemma xx_piece:
  assumes t: "t \<in> wr_tags fm st"
    and pc2: "piece fm (st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>) (xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>) t
         = Some (rg, X2)"
  shows "(\<exists>X. piece fm st xmsE t = Some (rg, X)) \<and> X2 \<subseteq> xH2
         \<and> X2 \<subseteq> frame_X fm st xmsE \<union> {MM_Next (MS_Mem xmsE)..}"
proof -
  from xx_tag[OF t pc2] obtain X where pcO: "piece fm st xmsE t = Some (rg, X)"
    and sub: "X2 \<subseteq> (X - (\<Union>n \<in> xbl t. xold n)) \<union> (\<Union>n \<in> xbl t. xnew n)"
    and dis: "\<forall>l < length (ref_params info). l \<notin> xbl t \<longrightarrow> X \<inter> xold l = {}" by blast
  have XH: "X \<subseteq> FM_Heap fm"
    using si_pieces[OF xx_siE, unfolded pieces_ok_def, THEN conjunct1, rule_format, OF t pcO] by blast
  have XF: "X \<subseteq> frame_X fm st xmsE" by (rule frame_X_I[OF t pcO])
  have cases2: "(x \<in> X \<and> x \<notin> pieces_X cs.xpcs) \<or> (\<exists>n < length (ref_params info). x \<in> xnew n)" if x: "x \<in> X2" for x
  proof -
    from subsetD[OF sub x] show ?thesis
    proof
      assume a: "x \<in> X - (\<Union>n \<in> xbl t. xold n)"
      have "x \<notin> pieces_X cs.xpcs"
      proof
        assume "x \<in> pieces_X cs.xpcs"
        then obtain l where l: "l < length (ref_params info)" and xo: "x \<in> xold l" unfolding xx_X_old by auto
        show False
        proof (cases "l \<in> xbl t")
          case True
          with a xo show False by blast
        next
          case False
          from dis[rule_format, OF l False] a xo show False by blast
        qed
      qed
      with a show ?thesis by blast
    next
      assume "x \<in> (\<Union>n \<in> xbl t. xnew n)"
      then obtain n where "n \<in> xbl t" and "x \<in> xnew n" by blast
      with xx_bl_lt show ?thesis by blast
    qed
  qed
  have h: "X2 \<subseteq> xH2"
  proof
    fix x assume "x \<in> X2"
    from cases2[OF this] XH show "x \<in> xH2" unfolding xH2_def by blast
  qed
  have f2: "X2 \<subseteq> frame_X fm st xmsE \<union> {MM_Next (MS_Mem xmsE)..}"
  proof
    fix x assume "x \<in> X2"
    from cases2[OF this] show "x \<in> frame_X fm st xmsE \<union> {MM_Next (MS_Mem xmsE)..}"
    proof
      assume "x \<in> X \<and> x \<notin> pieces_X cs.xpcs"
      with XF show ?thesis by blast
    next
      assume "\<exists>n < length (ref_params info). x \<in> xnew n"
      then obtain n where n: "n < length (ref_params info)" and xn: "x \<in> xnew n" by blast
      from subsetD[OF xx_new(1)[OF n] xn] xx_X_heap show ?thesis unfolding xx_XE by (auto simp: xx_nxE)
    qed
  qed
  from pcO h f2 show ?thesis by blast
qed

lemma xx_pdisj:
  assumes t1: "t1 \<in> wr_tags fm st" and t2: "t2 \<in> wr_tags fm st" and ne: "t1 \<noteq> t2"
    and pc1: "piece fm (st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>) (xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>) t1
         = Some (rg1, X1)"
    and pc2: "piece fm (st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>) (xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>) t2
         = Some (rg2, X2)"
  shows "X1 \<inter> X2 = {}"
proof (rule ccontr)
  assume "X1 \<inter> X2 \<noteq> {}"
  then obtain x where x1: "x \<in> X1" and x2: "x \<in> X2" by blast
  from xx_tag[OF t1 pc1] obtain Y1 where o1: "piece fm st xmsE t1 = Some (rg1, Y1)"
    and s1: "X1 \<subseteq> (Y1 - (\<Union>n \<in> xbl t1. xold n)) \<union> (\<Union>n \<in> xbl t1. xnew n)"
    and d1: "\<forall>l < length (ref_params info). l \<notin> xbl t1 \<longrightarrow> Y1 \<inter> xold l = {}" by blast
  from xx_tag[OF t2 pc2] obtain Y2 where o2: "piece fm st xmsE t2 = Some (rg2, Y2)"
    and s2: "X2 \<subseteq> (Y2 - (\<Union>n \<in> xbl t2. xold n)) \<union> (\<Union>n \<in> xbl t2. xnew n)"
    and d2: "\<forall>l < length (ref_params info). l \<notin> xbl t2 \<longrightarrow> Y2 \<inter> xold l = {}" by blast
  have yy: "Y1 \<inter> Y2 = {}"
    using si_pieces[OF xx_siE, unfolded pieces_ok_def, THEN conjunct2, rule_format, OF t1 t2 ne o1 o2] by blast
  have old1: "Y1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    using si_pieces[OF xx_siE, unfolded pieces_ok_def, THEN conjunct1, rule_format, OF t1 o1]
          fr_heap_foot[OF fr] fr_foot_below[OF fr] by blast
  have old2: "Y2 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    using si_pieces[OF xx_siE, unfolded pieces_ok_def, THEN conjunct1, rule_format, OF t2 o2]
          fr_heap_foot[OF fr] fr_foot_below[OF fr] by blast
  \<comment> \<open>a block that a piece still reaches of what it reached is not reached by an update\<close>
  have cross: False
    if y: "x \<in> Y" and nold: "x \<notin> (\<Union>n \<in> B. xold n)" and yo: "Y \<subseteq> {..<MM_Next (MS_Mem ms1)}"
      and dd: "\<forall>l < length (ref_params info). l \<notin> B \<longrightarrow> Y \<inter> xold l = {}"
      and l: "l < length (ref_params info)" and xl: "x \<in> xnew l" for Y B l
  proof -
    from subsetD[OF xx_new(1)[OF l] xl] y yo have "x \<in> pieces_X cs.xpcs" by auto
    then obtain l2 where l2: "l2 < length (ref_params info)" and xo: "x \<in> xold l2" unfolding xx_X_old by auto
    show False
    proof (cases "l2 \<in> B")
      case True
      with nold xo show False by blast
    next
      case False
      from dd[rule_format, OF l2 False] y xo show False by blast
    qed
  qed
  from subsetD[OF s1 x1] show False
  proof
    assume a1: "x \<in> Y1 - (\<Union>n \<in> xbl t1. xold n)"
    from subsetD[OF s2 x2] show False
    proof
      assume "x \<in> Y2 - (\<Union>n \<in> xbl t2. xold n)"
      with a1 yy show False by blast
    next
      assume "x \<in> (\<Union>n \<in> xbl t2. xnew n)"
      then obtain l where lb: "l \<in> xbl t2" and xl: "x \<in> xnew l" by blast
      from a1 have "x \<in> Y1" and "x \<notin> (\<Union>n \<in> xbl t1. xold n)" by simp_all
      then show False by (rule cross[OF _ _ old1 d1 xx_bl_lt[OF lb] xl])
    qed
  next
    assume "x \<in> (\<Union>n \<in> xbl t1. xnew n)"
    then obtain n where nb: "n \<in> xbl t1" and xn: "x \<in> xnew n" by blast
    from subsetD[OF s2 x2] show False
    proof
      assume a2: "x \<in> Y2 - (\<Union>n \<in> xbl t2. xold n)"
      then have "x \<in> Y2" and "x \<notin> (\<Union>n \<in> xbl t2. xold n)" by simp_all
      then show False by (rule cross[OF _ _ old2 d2 xx_bl_lt[OF nb] xn])
    next
      assume "x \<in> (\<Union>n \<in> xbl t2. xnew n)"
      then obtain l where lb: "l \<in> xbl t2" and xl: "x \<in> xnew l" by blast
      have "n \<noteq> l" using xx_bl_disj[OF t1 t2 ne] nb lb by blast
      from xx_new_disj[OF xx_bl_lt[OF nb] xx_bl_lt[OF lb] this] xn xl show False by blast
    qed
  qed
qed


subsection \<open>The claim\<close>

lemma xx_ret:
  "case ret_kind (FI_ReturnType info) of
     RK_Scalar cty \<Rightarrow> (\<exists>mv. r = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
   | RK_Unit \<Rightarrow> r = None
   | RK_Buf \<Rightarrow> r = None
       \<and> (\<exists>rr bs mem0. R = Some rr
             \<and> mem_read mem' (region_ptr rr) (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))) = Some bs
             \<and> rep_val genv enc hmap mem0 (ity st (apply_subst subst (FI_ReturnType info))) v bs)"
proof (cases "ret_kind (FI_ReturnType info)")
  case (RK_Scalar cty)
  from res RK_Scalar obtain mv where r: "r = Some mv" and svm: "scalar_val hmap v = Some mv"
    unfolding results_rep_def by auto
  have sc: "scalar_ty (FI_ReturnType info) = Some cty"
    using RK_Scalar by (auto simp: ret_kind_def split: option.splits if_splits)
  from scalar_val_typed_subst[OF scalar_ty_apply_subst[OF sc] vt[unfolded subst], where hmap = hmap] svm
  have "val_has_ty mv cty" by auto
  with r svm show ?thesis unfolding RK_Scalar by simp
next
  case RK_Unit
  with res show ?thesis unfolding results_rep_def by simp
next
  case RK_Buf
  from res RK_Buf obtain p bs where r: "r = None" and rvp: "rvals = [MV_Ptr p]"
    and rd: "mem_read mem' p (gsz genv enc (inst_ret_type info (map (ity st) tys))) = Some bs"
    and rep: "rep_val genv enc hmap mem' (inst_ret_type info (map (ity st) tys)) v bs"
    unfolding results_rep_def by auto
  from rbuf RK_Buf obtain b where rvb: "rvals = [MV_Ptr (MP_Addr b 0)]" and Rb: "R = Some (b, 0)" by blast
  have p: "p = MP_Addr b 0" using rvp rvb by simp
  show ?thesis unfolding RK_Buf using r Rb rd rep unfolding cs.xs_iret p by (auto simp: region_ptr_def)
qed

theorem xx_after:
  "\<exists>fm2 msE. call_out cg fm st st' R (ret_kind (FI_ReturnType info))
      (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE xms2 fm2 r"
proof -
  let ?fm2 = "fm \<lparr> FM_Foot := FM_Foot fm \<union> xH2, FM_Heap := xH2 \<rparr>"
  let ?st2 = "st \<lparr> IS_Store := IS_Store st', IS_World := w' \<rparr>"
  let ?ms2 = "xmsE \<lparr> MS_Mem := mem', MS_World := w' \<rparr>"
  have ms2: "?ms2 = xms2" by simp
  have next2: "MM_Next (MS_Mem xmsE) \<le> MM_Next mem'" using nx xx_nxE by simp
  have ef: "ext_frame (frame_R fm st xmsE) (frame_X fm st xmsE) xmsE ?ms2"
    unfolding xx_RE xx_XE ms2 by (rule xx_ef)
  have sm: "state_matches_env ?st2 (CG_TyEnv cg) (FM_Typing fm)" using sm' xx_st' by simp
  have fr2': "frame_rel cg ?fm2 ?st2 ?ms2"
    by (rule frame_change_heap(1)[OF xx_frE xx_siE xx_len xx_nm next2 wf' ef sm xx_hsub xx_hkeep xx_mut xx_mdisj
          xx_prot xx_piece xx_pdisj xx_tgt xx_keep])
  have si2': "stmt_inv cg ?fm2 ?st2 ?ms2"
    by (rule frame_change_heap(2)[OF xx_frE xx_siE xx_len xx_nm next2 wf' ef sm xx_hsub xx_hkeep xx_mut xx_mdisj
          xx_prot xx_piece xx_pdisj xx_tgt xx_keep])
  have wl2': "wr_le xmsE (frame_R ?fm2 ?st2 ?ms2) (frame_X ?fm2 ?st2 ?ms2) (frame_R fm st xmsE) (frame_X fm st xmsE)"
    by (rule frame_change_heap(3)[OF xx_frE xx_siE xx_len xx_nm next2 wf' ef sm xx_hsub xx_hkeep xx_mut xx_mdisj
          xx_prot xx_piece xx_pdisj xx_tgt xx_keep])
  have fk2: "fm_kept fm ?fm2 (length (IS_Store st))"
    by (rule frame_change_heap(4)[OF xx_frE xx_siE xx_len xx_nm next2 wf' ef sm xx_hsub xx_hkeep xx_mut xx_mdisj
          xx_prot xx_piece xx_pdisj xx_tgt xx_keep])
  note st2 = xx_st'[symmetric]
  have fr2: "frame_rel cg ?fm2 st' xms2" using fr2'[unfolded ms2] unfolding st2 .
  have si2: "stmt_inv cg ?fm2 st' xms2" using si2'[unfolded ms2] unfolding st2 .
  have wl2: "wr_le ms1 (frame_R ?fm2 st' xms2) (frame_X ?fm2 st' xms2) (frame_R fm st ms1) (frame_X fm st ms1)"
    using wl2'[unfolded ms2 xx_RE xx_XE] unfolding st2 wr_le_def by (simp add: xx_nxE)
  have hp2: "FM_Heap ?fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms1 xms2"
    using xx_hsub by (simp add: new_blocks_def xx_nxE)
  have foot2: "FM_Foot ?fm2 \<subseteq> FM_Foot fm \<union> {MM_Next (MS_Mem ms1)..}"
    using xx_hsub fr_heap_foot[OF fr] by (auto simp: xx_nxE)
  have wd: "IS_World st' = MS_World xms2" by (subst xx_st') simp
  have sameE: "\<forall>b. (\<forall>rr. R = Some rr \<longrightarrow> b \<noteq> fst rr) \<longrightarrow>
                 fmlookup (MM_Blocks (MS_Mem xmsE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    using xx_sameE by simp
  have liveE: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks (MS_Mem xmsE)) b \<noteq> None"
    using xx_liveE by simp
  have ret2: "case ret_kind (FI_ReturnType info) of
            RK_Scalar cty \<Rightarrow> (\<exists>mv. r = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
          | RK_Unit \<Rightarrow> r = None
          | RK_Buf \<Rightarrow> r = None
              \<and> (\<exists>rr bs mem0. R = Some rr
                    \<and> mem_read (MS_Mem xms2) (region_ptr rr)
                          (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))) = Some bs
                    \<and> rep_val genv enc hmap mem0 (ity st (apply_subst subst (FI_ReturnType info))) v bs)"
    using xx_ret by (cases "ret_kind (FI_ReturnType info)") simp_all
  note ls2 = xx_leak
  have "call_out cg fm st st' R (ret_kind (FI_ReturnType info))
          (ity st (apply_subst subst (FI_ReturnType info))) v ms1 xmsE xms2 ?fm2 r"
    unfolding call_out_def
    apply (intro conjI)
    using nx wf' wd xx_nxE xx_wfE sameE liveE fr2 si2 xx_ef fk2 hp2 wl2 foot2 ret2 ls2
    by simp_all
  then show ?thesis by blast
qed

end


context ext_entry
begin

lemma xs_after:
  assumes Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    and fk: "frame_kept (pieces_R cs.xpcs) (pieces_X cs.xpcs) (MS_Mem ms1) mem'"
    and nx: "MM_Next (MS_Mem ms1) \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info (map (ity st) tys) vs (MS_Mem ms1) mem' rvals avals us v r"
    and ust: "\<forall>n < length (ref_params info). value_has_type genv (us ! n) (ref_ty info (map (ity st) tys) n)"
    and nl1: "tight \<longrightarrow> (\<forall>b. MM_Next (MS_Mem ms1) \<le> b \<longrightarrow> b \<in> live_blocks mem'
                 \<longrightarrow> b \<in> results_X genv enc info (map (ity st) tys) mem' avals us)"
    and nl2: "tight \<longrightarrow> (\<forall>b \<in> pieces_X cs.xpcs. b \<in> live_blocks mem'
                 \<longrightarrow> b \<in> results_X genv enc info (map (ity st) tys) mem' avals us)"
  shows "\<exists>fm2 msE. call_out cg fm st st' R (ret_kind (FI_ReturnType info))
             (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE
             (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) fm2 r"
  by (rule ext_exit.xx_after[OF ext_exit.intro[OF ext_entry_axioms ext_exit_axioms.intro[where E = E, OF Er aru vt sm' fk nx
        wf' res ust nl1 nl2]]])

end


section \<open>The MS_Call\<close>

context call_site
begin

theorem xs_call:
  fixes st' stn :: "'w InterpState"
  assumes cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and ok: "extern_ok f E" and wt: "extern_fun_well_typed genv info E"
    and Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    and cok: "callok st (f, tys)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
  shows "\<exists>ms2 retv fm2 msE. calls ctx ms1 f (rvals @ svals @ avals) ms2 retv
       \<and> call_out cg fm st st' R (ret_kind (FI_ReturnType info))
             (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE ms2 fm2 retv"
proof -
  let ?tys' = "map (ity st) tys"
  let ?mem = "MS_Mem ms1"
  let ?msc = "ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>"
  let ?vals = "rvals @ svals @ avals"
  let ?N1 = "MM_Next (MS_Mem ms1)"
  \<comment> \<open>the two sides of the function\<close>
  from ok obtain info' M where i': "fmlookup (TE_Functions genv) f = Some info'"
    and M: "fmlookup (MC_Externs ctx) f = Some M" and er0: "extern_rep genv enc hmap info' E M"
    and nl0: "tight \<longrightarrow> extern_no_leak genv enc hmap info' E M"
    unfolding extern_ok_def by blast
  have ii: "info' = info" using i' info by simp
  note er = er0[unfolded ii]
  from generated_fun[OF cf] obtain mf where lf: "lookup_fun prog f = Some mf"
    and low: "lower_function m cnames (fset_of_list (module_fun_names m)) fun_used f cf = Inr mf"
    by blast
  from lower_function_Inr[OF low] obtain info0 u st1 where
    i0: "fmlookup (TE_Functions genv) f = Some info0"
    and chk0: "check_fun_names (fset_of_list (module_fun_names m)) f cf info0 \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
               = Inr (u, st1)"
    and ex: "CF_Body cf = None \<longrightarrow> MF_Extern mf \<noteq> None"
    by (elim exE conjE)
  have i00: "info0 = info" using i0 info by simp
  note chk = chk0[unfolded i00]
  from ex body obtain cname where mfe: "MF_Extern mf = Some cname" by auto
  \<comment> \<open>the call site as the entry of a frame: the parameters bound, the locations of the ref arguments as
      targets\<close>
  note cn = check_fun_names_Inr[OF chk]
  note len = cn(1) and dist = cn(2)
  have lr: "length rvals = length (ret_params info)" using list_all2_lengthD[OF rt] by simp
  have at: "list_all2 val_has_ty avals
              (map snd (map (\<lambda>(x, (ty, vor, _)). (x, param_cty ty vor)) (zip (CF_Args cf) (FI_TmArgs info))))"
    by (rule list_all2_all_nthI) (use la len avt in \<open>simp_all add: split_beta\<close>)
  have stt: "list_all2 val_has_ty svals (map snd (map (\<lambda>v. (size_param v, CTy_U64)) (FI_TyArgs info)))"
    by (rule list_all2_all_nthI) (use ls tylen svt in simp_all)
  have vty: "list_all2 val_has_ty ?vals (map snd (fun_params cf info))"
    unfolding fun_params_alt map_append by (intro list_all2_appendI rt stt at)
  have "\<exists>ms0. bind_params enc ?msc (fun_params cf info) ?vals = Some ms0"
  proof (rule bind_params_exists)
    show "length ?vals = length (fun_params cf info)" using list_all2_lengthD[OF vty] by simp
    fix i assume "i < length (fun_params cf info)"
    then show "val_has_ty (?vals ! i) (snd (fun_params cf info ! i))"
      using list_all2_nthD2[OF vty, of i] by simp
  qed
  then obtain ms0 where bp: "bind_params enc ?msc (fun_params cf info) ?vals = Some ms0" by blast
  define W where "W = {(a, p, q). \<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref
                           \<and> rrs ! i = Inr (a, p) \<and> avals ! i = MV_Ptr q}"
  define K where "K = FM_Keep fm \<union> {(a, p). \<exists>q. (a, p, q) \<in> FM_Wr fm}"
  define fm0 where "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F1 \<union> {?N1 ..< MM_Next (MS_Mem ms0)},
                               FM_Base := ?N1, FM_StoreBase := length (IS_Store st), FM_Ret := R, FM_Wr := W,
                               FM_Keep := K \<rparr>"
  have rbuf0: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < ?N1 \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    using rbuf by blast
  have rbne0: "\<forall>r' r. FM_Ret fm = Some r' \<longrightarrow> R = Some r \<longrightarrow> fst r' \<noteq> fst r"
    using rbuf rnone by auto
  from call_enter[OF fr si info len dist chk tylen tywk tycp tyrt cok F1 F1b bp lr ls la sv subst
          rbuf0 rnone rbne0 lvs alen args refs rrsdef evs nal apart Tnew TF1 walks ifn ifl ifv lrr fold fm0_def
          W_def K_def]
  obtain fmn where frn: "frame_rel (fun_cg m f cf info) fmn stn ms0"
    and sin: "stmt_inv (fun_cg m f cf info) fmn stn ms0"
    and nmn: "names_ok ms0 st1"
    and pinv: "parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    and pcs: "pcells (param_cell st ms0 (FM_Foot fm0) ?N1 info subst vs avals)
                 (cleared st info tys) ifargs (length (FI_TmArgs info)) fmn stn"
    and pvars: "\<forall>i < length (FI_TmArgs info). var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i)
                   (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))) (avals ! i)"
    and pnew: "\<forall>x \<in> fst ` set (fun_params cf info). \<exists>cty b. fmlookup (MS_Locals ms0) x = Some (MVar_Scalar cty b)
                   \<and> ?N1 \<le> b \<and> b < MM_Next (MS_Mem ms0)"
    and pret: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>r. R = Some r \<and> var_holds (FM_Foot fm0) ms0 ret_param CTy_CharPtr (MV_Ptr (region_ptr r)))"
    by (elim exE conjE)
  note ce = call_entry.intro[OF codegen_sim_axioms call_entry_axioms.intro[OF fr si info len dist tylen tywk tycp
          tyrt cok F1 F1b bp lr ls la sv subst rbuf0 rnone rbne0 lvs alen args refs rrsdef evs nal apart Tnew TF1
          walks ifn ifl ifv lrr fold fm0_def W_def K_def frn pinv pcs pvars pnew pret]]
  note ee = ext_entry.intro[OF ce ext_entry_axioms.intro[OF szt rt svt avt]]
  \<comment> \<open>the model runs\<close>
  have p1: "length ?tys' = length (FI_TyArgs info)" using tylen by simp
  have Er': "E (MS_World ms1) ?tys' vs = Some (w', us, v)" using Er fr_world[OF fr] by simp
  have ar: "args_rep genv enc hmap info ?tys' vs ?mem rvals avals" by (rule ext_entry.xs_args_rep[OF ee])
  from extern_repD[OF er p1 xs_tys_ok xs_vals_typed fr_mem_wf[OF fr] ar Er'] obtain mem' r where
    Mr: "M (MS_World ms1) ?mem (rvals @ map (\<lambda>ty. MV_U64 (int (gsz genv enc ty))) ?tys' @ avals) = Some (w', mem', r)"
    and fk: "frame_kept (pieces_R xpcs) (pieces_X xpcs) ?mem mem'"
    and nx: "MM_Next ?mem \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info ?tys' vs ?mem mem' rvals avals us v r"
    unfolding xpcs_def by blast
  have sve: "map (\<lambda>ty. MV_U64 (int (gsz genv enc ty))) ?tys' = svals"
    by (rule nth_equalityI) (use ls sv in simp_all)
  have call: "calls ctx ms1 f (rvals @ svals @ avals) (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) r"
    by (rule calls_extern[OF _ mfe M]) (use lf Mr sve in \<open>simp_all add: ctx_prog\<close>)
  \<comment> \<open>the updates are typed, and the model loses no block\<close>
  have tok: "\<forall>ty \<in> set ?tys'. type_tyvars ty = {} \<and> is_well_kinded genv ty" using xs_tys_ok by blast
  have ust: "\<forall>n < length (ref_params info). value_has_type genv (us ! n) (ref_ty info ?tys' n)"
    by (rule ref_updates_typed[OF wt p1 tok xs_vals_typed Er'])
  have nl1: "tight \<longrightarrow> (\<forall>b. MM_Next ?mem \<le> b \<longrightarrow> b \<in> live_blocks mem'
                 \<longrightarrow> b \<in> results_X genv enc info ?tys' mem' avals us)"
  proof (intro impI allI)
    fix b assume t: tight and b: "MM_Next ?mem \<le> b" and lv: "b \<in> live_blocks mem'"
    note nlk = nl0[unfolded ii, rule_format, OF t]
    show "b \<in> results_X genv enc info ?tys' mem' avals us"
      by (rule extern_no_leakD(1)[OF nlk p1 xs_tys_ok xs_vals_typed fr_mem_wf[OF fr] ar Er' Mr b lv])
  qed
  have nl2: "tight \<longrightarrow> (\<forall>b \<in> pieces_X xpcs. b \<in> live_blocks mem'
                 \<longrightarrow> b \<in> results_X genv enc info ?tys' mem' avals us)"
  proof (intro impI ballI)
    fix b assume t: tight and b: "b \<in> pieces_X xpcs" and lv: "b \<in> live_blocks mem'"
    note nlk = nl0[unfolded ii, rule_format, OF t]
    show "b \<in> results_X genv enc info ?tys' mem' avals us"
      by (rule extern_no_leakD(2)[OF nlk p1 xs_tys_ok xs_vals_typed fr_mem_wf[OF fr] ar Er' Mr b[unfolded xpcs_def] lv])
  qed
  \<comment> \<open>the caller's state after it\<close>
  from ext_entry.xs_after[OF ee, where E = E, OF Er aru vt sm' fk nx wf' res ust nl1 nl2] obtain fm2 msE where
    co: "call_out cg fm st st' R (ret_kind (FI_ReturnType info))
           (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) fm2 r"
    by blast
  from call co show ?thesis by blast
qed

end

end
