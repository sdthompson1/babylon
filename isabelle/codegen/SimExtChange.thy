theory SimExtChange
  imports SimCallExtCore
begin

(* ========================================================================== *)
(* Stage 6d: a change of mutable cells with heap blocks                       *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

(* frame_change (SimStmtChange.thy) gives the relation and the statement
   invariant after a statement that changes the values of mutable cells and
   writes inside the write set of the frame. It is stated for a change that
   allocates nothing and frees nothing. The call of an extern function does
   both: the model may allocate blocks, the new values of the ref arguments
   may own new blocks, and blocks that the arguments owned may be freed.

   This is the same lemma for such a change (frame_change_heap). The memory
   may have new blocks; the world may have changed; and the frame map
   changes in its heap blocks and its footprint: the heap blocks after the
   change, H2, are heap blocks of before or new blocks; a heap block that
   was outside the write set is still one; the footprint grows by H2. Every
   mutable cell reaches only blocks of H2 afterwards, which are blocks that
   mutable cells reached before or new blocks; a piece of the write set has
   the range it had and reaches blocks of H2 that are blocks of the old
   write set or new. A block that was freed, or that nothing reaches any
   more, is in H2 or not, as the user of the lemma chooses: nothing here
   asks about it. *)

context codegen_sim
begin

section \<open>The frame map with other heap blocks and a larger footprint\<close>

lemma cell_loc_heap [simp]: "cell_loc (fm \<lparr> FM_Heap := H \<rparr>) a path = cell_loc fm a path"
  by (simp add: cell_loc_def split: option.splits)

lemma loc_root_heap [simp]: "loc_root (fm \<lparr> FM_Heap := H \<rparr>) loc = loc_root fm loc"
  by (cases loc) simp_all

lemma ro_loc_foot_heap [simp]:
  "ro_loc (fm \<lparr> FM_Foot := F \<rparr>) loc = ro_loc fm loc" "ro_loc (fm \<lparr> FM_Heap := H \<rparr>) loc = ro_loc fm loc"
  by (cases loc; simp)+

(* What the frame's variables say does not read the heap blocks of the frame
   map, and holds with a larger footprint. *)
lemma aux_rel_foot:
  fixes st :: "'w InterpState" and ms0 ms3 :: "'w MState"
  assumes ar: "aux_rel cg fm st ms0 ms3" and sub: "FM_Foot fm \<subseteq> F"
  shows "aux_rel cg (fm \<lparr> FM_Foot := F, FM_Heap := H \<rparr>) st ms0 ms3"
proof (rule aux_relI)
  let ?fm = "fm \<lparr> FM_Foot := F, FM_Heap := H \<rparr>"
  have Fsub: "FM_Foot fm \<subseteq> FM_Foot ?fm" using sub by simp
  show "vars_rel cg ?fm st ms3"
    unfolding vars_rel_def
  proof (intro allI impI)
    fix y rep0 assume lk: "fmlookup (CG_Vars cg) y = Some rep0"
    note V0 = ar_vars[OF ar, unfolded vars_rel_def, rule_format, OF lk]
    from V0[THEN conjunct1] obtain loc where vl: "var_loc st y = Some loc"
      and ra0: "rep_at fm (IS_TyArgs st) ms3 rep0 (loc_root fm loc)"
      by (elim exE conjE)
    from rep_at_foot_mono[OF Fsub, THEN conjunct1, rule_format, OF ra0]
    have "rep_at ?fm (IS_TyArgs st) ms3 rep0 (loc_root ?fm loc)" by simp
    with vl V0[THEN conjunct2]
    show "(\<exists>loc. var_loc st y = Some loc \<and> rep_at ?fm (IS_TyArgs st) ms3 rep0 (loc_root ?fm loc))
          \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) y = Some sty \<longrightarrow> rep_kind_ok sty rep0)"
      by blast
  qed
  show "sizes_rel cg ?fm st ms3"
    unfolding sizes_rel_def
  proof (intro allI impI)
    fix tv assume tv: "tv |\<in>| TE_TypeVars (CG_TyEnv cg)"
    note S0 = ar_sizes[OF ar, unfolded sizes_rel_def, rule_format, OF tv]
    show "var_holds (FM_Foot ?fm) ms3 (size_param tv) CTy_U64 (MV_U64 (int (asz st tv)))
          \<and> asz st tv \<le> fun_bound P m (FM_Fun ?fm) tv"
      using var_holds_mono[OF S0[THEN conjunct1] Fsub] S0[THEN conjunct2] by simp
  qed
  show "ptrs_rel cg ?fm st ms0 ms3"
  proof (rule ptrs_relI)
    fix y n loc r ty0 p ty
    assume lk: "fmlookup (CG_Vars cg) y = Some (VR_Ptr n)" and vl: "var_loc st y = Some loc"
      and lr: "loc_root ?fm loc = (r, ty0, p)" and tp: "type_at_path genv ty0 p = Some ty"
    have lr0: "loc_root fm loc = (r, ty0, p)" using lr by simp
    from pr_ptr[OF ar_ptrs[OF ar] lk vl lr0 tp]
    obtain q where v1: "var_holds (FM_Foot fm) ms0 n CTy_CharPtr (MV_Ptr q)"
      and v3: "var_holds (FM_Foot fm) ms3 n CTy_CharPtr (MV_Ptr q)"
      and an: "anchored (FM_Foot fm) (MS_Mem ms0) (MS_Mem ms3) ty q" by blast
    show "\<exists>q. var_holds (FM_Foot ?fm) ms0 n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot ?fm) ms3 n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot ?fm) (MS_Mem ms0) (MS_Mem ms3) ty q"
      using var_holds_mono[OF v1 Fsub] var_holds_mono[OF v3 Fsub] anchored_mono[OF an Fsub] by blast
  next
    fix y rep0 a loc r ty0 p
    assume lk: "fmlookup (CG_Vars cg) y = Some rep0" and ra: "rep_addr rep0 = Some a"
      and np: "\<And>n. rep0 \<noteq> VR_Ptr n" and vl: "var_loc st y = Some loc"
      and lr: "loc_root ?fm loc = (r, ty0, p)"
    have lr0: "loc_root fm loc = (r, ty0, p)" using lr by simp
    show "anchored (FM_Foot ?fm) (MS_Mem ms0) (MS_Mem ms3) ty0 (region_ptr r)"
      by (rule anchored_mono[OF pr_buf[OF ar_ptrs[OF ar] lk ra np vl lr0] Fsub])
  next
    fix y ll n
    assume lk: "fmlookup (CG_Vars cg) y = Some (VR_Lazy ll)" and bs: "ll_base ll = VR_Ptr n"
    show "\<exists>q. var_holds (FM_Foot ?fm) ms0 n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot ?fm) ms3 n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot ?fm) (MS_Mem ms0) (MS_Mem ms3) (ity st (ll_base_ty ll)) q"
      by (rule pr_lazy_mono[OF ar_ptrs[OF ar] lk bs Fsub refl])
  qed
next
  let ?fm = "fm \<lparr> FM_Foot := F, FM_Heap := H \<rparr>"
  assume "CG_Ret cg = RK_Buf"
  from ar_ret[OF ar this] obtain r where r1: "FM_Ret fm = Some r"
    and r2: "var_holds (FM_Foot fm) ms3 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    by (elim exE conjE)
  from r1 var_holds_mono[OF r2, of F] sub
  show "\<exists>r. FM_Ret ?fm = Some r \<and> var_holds (FM_Foot ?fm) ms3 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
    by simp
next
  let ?fm = "fm \<lparr> FM_Foot := F, FM_Heap := H \<rparr>"
  fix a p q assume w: "(a, p, q) \<in> FM_Wr ?fm"
  then have w0: "(a, p, q) \<in> FM_Wr fm" by simp
  show "place_of (FM_Foot ?fm) genv enc (MS_Mem ms3) (FM_Typing ?fm ! a) (region_ptr (FM_Regions ?fm ! a)) p q"
    using place_of_mono[OF ar_place[OF ar w0], of F] sub by simp
next
  let ?fm = "fm \<lparr> FM_Foot := F, FM_Heap := H \<rparr>"
  fix a p q ty assume w: "(a, p, q) \<in> FM_Wr ?fm"
    and tp: "type_at_path genv (FM_Typing ?fm ! a) p = Some ty" and nc: "\<not> is_complete_type ty"
  from w have w0: "(a, p, q) \<in> FM_Wr fm" by simp
  from tp have tp0: "type_at_path genv (FM_Typing fm ! a) p = Some ty" by simp
  show "mem_read (MS_Mem ms3) q (gsz genv enc ty) = mem_read (MS_Mem ms0) q (gsz genv enc ty)"
    by (rule ar_read[OF ar w0 tp0 nc])
qed


section \<open>A change of mutable cells with heap blocks\<close>

context
  fixes cg :: CGEnv and fm fm2 :: FrameMap and st st2 :: "'w InterpState" and ms ms2 :: "'w MState"
    and s2 :: "CoreValue list" and m' :: MMem and w2 :: 'w and H2 :: "nat set"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and st2: "st2 = st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>" and len2: "length s2 = length (IS_Store st)"
    and nm2: "\<And>c. c \<notin> FM_Mut fm \<Longrightarrow> s2 ! c = IS_Store st ! c"
    and ms2: "ms2 = ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>"
    and next2: "MM_Next (MS_Mem ms) \<le> MM_Next m'" and wf2: "mem_wf m'"
    and ef: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
    and sm: "state_matches_env st2 (CG_TyEnv cg) (FM_Typing fm)"
    and fm2: "fm2 = fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>"
    and hsub: "H2 \<subseteq> FM_Heap fm \<union> {MM_Next (MS_Mem ms) ..< MM_Next m'}"
    and hkeep: "FM_Heap fm - frame_X fm st ms \<subseteq> H2"
    and mut2: "\<And>c. c \<in> FM_Mut fm \<Longrightarrow>
                 cell_rep genv enc hmap m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<and> cell_owned genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<and> cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c) \<subseteq> H2
               \<and> cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
                   \<subseteq> (\<Union>c' \<in> FM_Mut fm. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c') (IS_Store st ! c')
                                             (FM_Regions fm ! c'))
                     \<union> {MM_Next (MS_Mem ms)..}"
    and mdisj: "\<And>c c'. c \<in> FM_Mut fm \<Longrightarrow> c' \<in> FM_Mut fm \<Longrightarrow> c \<noteq> c' \<Longrightarrow>
                 cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<inter> cell_reach genv enc m' (FM_Typing fm ! c') (s2 ! c') (FM_Regions fm ! c') = {}"
    and prot2: "\<And>ty v r. prot_ok fm st ms ty v r \<Longrightarrow> cell_rep genv enc hmap (MS_Mem ms) ty v r \<Longrightarrow>
                 cell_rep genv enc hmap m' ty v r
               \<and> cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r
               \<and> cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
    and piece2: "\<And>t rg X2. t \<in> wr_tags fm st \<Longrightarrow> piece fm st2 ms2 t = Some (rg, X2) \<Longrightarrow>
                 (\<exists>X. piece fm st ms t = Some (rg, X)) \<and> X2 \<subseteq> H2
                 \<and> X2 \<subseteq> frame_X fm st ms \<union> {MM_Next (MS_Mem ms)..}"
    and pdisj: "\<And>t1 t2 rg1 X1 rg2 X2. t1 \<in> wr_tags fm st \<Longrightarrow> t2 \<in> wr_tags fm st \<Longrightarrow> t1 \<noteq> t2 \<Longrightarrow>
                 piece fm st2 ms2 t1 = Some (rg1, X1) \<Longrightarrow> piece fm st2 ms2 t2 = Some (rg2, X2) \<Longrightarrow> X1 \<inter> X2 = {}"
    and tgt2: "\<And>a pa q1. (a, pa, q1) \<in> FM_Wr fm \<Longrightarrow> \<exists>v. get_value_at_path (s2 ! a) pa = Inr v"
    and keep2: "\<And>a pa. (a, pa) \<in> FM_Keep fm \<Longrightarrow> \<exists>v. get_value_at_path (s2 ! a) pa = Inr v"
begin

lemma xh2:
  shows xh2_store: "IS_Store st2 = s2" and xh2_locals: "IS_Locals st2 = IS_Locals st"
    and xh2_refs: "IS_Refs st2 = IS_Refs st" and xh2_globals: "IS_Globals st2 = IS_Globals st"
    and xh2_const: "IS_ConstLocals st2 = IS_ConstLocals st" and xh2_tyargs: "IS_TyArgs st2 = IS_TyArgs st"
    and xh2_ghost: "IS_Ghost st2 = IS_Ghost st" and xh2_world: "IS_World st2 = w2"
    and xh2_mem: "MS_Mem ms2 = m'" and xh2_stack: "MS_Stack ms2 = MS_Stack ms"
    and xh2_mworld: "MS_World ms2 = w2"
    and xh2_len: "length (IS_Store st2) = length (IS_Store st)"
  using len2 by (simp_all add: st2 ms2)

lemma xhf:
  shows xhf_fun: "FM_Fun fm2 = FM_Fun fm" and xhf_typing: "FM_Typing fm2 = FM_Typing fm"
    and xhf_regions: "FM_Regions fm2 = FM_Regions fm" and xhf_gregion: "FM_GRegion fm2 = FM_GRegion fm"
    and xhf_mut: "FM_Mut fm2 = FM_Mut fm" and xhf_base: "FM_Base fm2 = FM_Base fm"
    and xhf_sbase: "FM_StoreBase fm2 = FM_StoreBase fm" and xhf_ret: "FM_Ret fm2 = FM_Ret fm"
    and xhf_bound: "FM_Bound fm2 = FM_Bound fm" and xhf_alias: "FM_Alias fm2 = FM_Alias fm"
    and xhf_wr: "FM_Wr fm2 = FM_Wr fm" and xhf_keep: "FM_Keep fm2 = FM_Keep fm"
    and xhf_foot: "FM_Foot fm2 = FM_Foot fm \<union> H2" and xhf_heap: "FM_Heap fm2 = H2"
  by (simp_all add: fm2)

lemma xh2_var_loc: "var_loc st2 x = var_loc st x"
  by (auto simp: st2 var_loc_def split: option.splits)

lemma xh2_nth: "c \<notin> FM_Mut fm \<Longrightarrow> IS_Store st2 ! c = IS_Store st ! c"
  using nm2 by (simp add: st2)

lemma xh_next: "MM_Next (MS_Mem ms) \<le> MM_Next m'"
  by (rule next2)

lemma xh_foot_below: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}"
  by (rule fr_foot_below[OF fr])

lemma xh_H2_below: "H2 \<subseteq> {..<MM_Next m'}"
  using hsub heap_ok_below[OF fr_heap[OF fr]] next2 by fastforce

lemma xh_foot_sub: "FM_Foot fm \<subseteq> FM_Foot fm2"
  by (simp add: xhf_foot)

lemma xh_ef: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
  by (rule ef)

lemma xh_ef_ret: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
  by (rule ext_frame_mono[OF ef]) simp_all

(* What the frame's variables say holds after the change. *)
lemma xh_aux0: "aux_rel cg fm st ms ms2"
  by (rule aux_stableD(1)[OF si xh_ef_ret])

(* What they say of the state before the change holds of the state after it,
   and for the new frame map. *)
lemma xh_aux_fm:
  fixes msa msb :: "'w MState"
  assumes "aux_rel cg fm st msa msb"
  shows "aux_rel cg fm2 st2 msa msb"
proof -
  have a: "aux_rel cg fm2 st msa msb" unfolding fm2 by (rule aux_rel_foot[OF assms]) simp
  have e: "aux_rel cg fm2 st2 msa msb = aux_rel cg fm2 st msa msb"
    by (rule aux_rel_cong) (simp_all add: xh2_var_loc xh2_tyargs)
  show ?thesis unfolding e by (rule a)
qed

(* A protected cell is as it was. *)
lemma xh_prot:
  assumes pr: "prot_ok fm st ms ty v r" and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
  shows "cell_rep genv enc hmap m' ty v r"
    and "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    and "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
  using prot2[OF pr cr] by blast+

lemma xh_const:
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
    by (rule xh_prot(1)[OF pr cr])
  show "cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    by (rule xh_prot(2)[OF pr cr])
qed

lemma xh_global:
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
  show "cell_rep genv enc hmap m' ty v (FM_GRegion fm g)" by (rule xh_prot(1)[OF pr cr])
  show "cell_reach genv enc m' ty v (FM_GRegion fm g) = cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g)"
    by (rule xh_prot(2)[OF pr cr])
qed

(* What the mutable cells reached before the change. *)
definition old_reach2 :: "nat set" where
  "old_reach2 = (\<Union>c' \<in> FM_Mut fm. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c') (IS_Store st ! c')
                                     (FM_Regions fm ! c'))"

lemma xh_mut:
  assumes c: "c \<in> FM_Mut fm"
  shows "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_owned genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c) \<subseteq> H2"
    and "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
           \<subseteq> old_reach2 \<union> {MM_Next (MS_Mem ms)..}"
  unfolding xh2_mem xh2_store old_reach2_def using mut2[OF c] by blast+
lemma xh_old_reach2:
  shows "old_reach2 \<subseteq> FM_Foot fm" and "old_reach2 \<subseteq> FM_Heap fm"
    and "\<And>g v. fmlookup (IS_Globals st) g = Some v \<Longrightarrow> fst (FM_GRegion fm g) \<notin> old_reach2"
    and "\<And>a. a \<in> FM_Mut fm \<Longrightarrow> fst (FM_Regions fm ! a) \<notin> old_reach2"
proof -
  note mo = fr_owned[OF fr] and fo = fr_foot[OF fr]
  show "old_reach2 \<subseteq> FM_Foot fm" unfolding old_reach2_def
    using foot_ok_cell_reach[OF fo mut_len[OF mo] mut_plain[OF mo]] by blast
  show "old_reach2 \<subseteq> FM_Heap fm" unfolding old_reach2_def using mut_heap[OF mo] by blast
  show "fst (FM_GRegion fm g) \<notin> old_reach2" if g: "fmlookup (IS_Globals st) g = Some v" for g v
    unfolding old_reach2_def using mo[unfolded mut_owned_def, THEN conjunct1, rule_format] g by blast
  show "fst (FM_Regions fm ! a) \<notin> old_reach2" if a: "a \<in> FM_Mut fm" for a
  proof
    assume "fst (FM_Regions fm ! a) \<in> old_reach2"
    then obtain c' where c': "c' \<in> FM_Mut fm"
      and i: "fst (FM_Regions fm ! a) \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c') (IS_Store st ! c')
                                             (FM_Regions fm ! c')"
      unfolding old_reach2_def by blast
    show False
    proof (cases "c' = a")
      case True
      from mut_cell_bytes[OF fr a] i show False unfolding True by auto
    next
      case False
      then have ne: "a \<noteq> c'" by simp
      from mo[unfolded mut_owned_def, THEN conjunct2, rule_format, OF a c' ne] i show False by blast
    qed
  qed
qed
(* The regions of the cells and of the globals are in old blocks, which a
   mutable cell reaches after the change only if a mutable cell reached
   them before. *)
lemma xh_mut_old:
  assumes c: "c \<in> FM_Mut fm" and b: "b \<in> FM_Foot fm" and nb: "b \<notin> old_reach2"
  shows "b \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
  using xh_mut(4)[OF c] b nb xh_foot_below by fastforce

(* Every cell with bytes of its own is represented after the change. *)
lemma xh_cell_rep:
  assumes c: "c < length (IS_Store st)" and al: "FM_Alias fm c = None"
  shows "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
proof (cases "c \<in> FM_Mut fm")
  case True
  show ?thesis by (rule xh_mut(1)[OF True])
next
  case False
  show ?thesis unfolding xh2_mem xh2_nth[OF False] by (rule xh_const(3)[OF c False al])
qed

(* A cell that is not mutable reaches what it did. *)
lemma xh_const_reach:
  assumes c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
  shows "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
  unfolding xh2_mem xh2_nth[OF nm] by (rule xh_const(4)[OF c nm al])

(* What a protected cell reaches is in no block of the old write set, so it
   is a heap block of the new frame map if it was one of the old. *)
lemma xh_prot_heap:
  assumes pr: "prot_ok fm st ms ty v r"
  shows "cell_reach genv enc (MS_Mem ms) ty v r \<inter> FM_Heap fm \<subseteq> H2"
  using pr[unfolded prot_ok_def] hkeep by blast


subsection \<open>The relation after the change\<close>

lemma xh_cells_rep: "cells_rep fm2 st2 ms2"
proof -
  note cr = fr_cells[OF fr]
  have 1: "length (FM_Regions fm2) = length (IS_Store st2)" using cells_rep_regions[OF cr] by (simp add: xh2_len xhf)
  have 2: "length (FM_Typing fm2) = length (IS_Store st2)" using cells_rep_typing[OF cr] by (simp add: xh2_len xhf)
  have 3: "length (FM_Bound fm2) = length (IS_Store st2)" using cells_rep_bound[OF cr] by (simp add: xh2_len xhf)
  have 4: "\<forall>a < length (IS_Store st2). FM_Alias fm2 a = None \<longrightarrow>
             cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm2 ! a) (IS_Store st2 ! a) (FM_Regions fm2 ! a)"
    unfolding xh2_len xhf using xh_cell_rep by blast
  show ?thesis unfolding cells_rep_def using 1 2 3 4 by (intro conjI)
qed

lemma xh_globals_rep: "globals_rep genv enc hmap (MS_Mem ms2) (IS_Globals st2) (FM_GRegion fm2)"
  unfolding globals_rep_def xh2_globals xh2_mem xhf
proof (intro allI impI)
  fix g v assume g: "fmlookup (IS_Globals st) g = Some v"
  from fr_globals[OF fr, unfolded globals_rep_def, rule_format, OF g] obtain ty where
    lk: "fmlookup (TE_GlobalVars genv) g = Some ty" by blast
  show "\<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty \<and> cell_rep genv enc hmap m' ty v (FM_GRegion fm g)"
    using lk xh_global(3)[OF g lk] by blast
qed

lemma xh_foot: "foot_ok fm2 st2 ms2"
proof -
  note fo = fr_foot[OF fr]
  have 1: "FM_Foot fm2 \<subseteq> {..<MM_Next (MS_Mem ms2)}"
    unfolding xhf_foot xh2_mem using xh_foot_below xh_H2_below next2 by fastforce
  have 2: "\<forall>a < length (IS_Store st2). FM_Alias fm2 a = None \<longrightarrow>
             fst (FM_Regions fm2 ! a) \<in> FM_Foot fm2
             \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm2 ! a) (IS_Store st2 ! a) (FM_Regions fm2 ! a) \<subseteq> FM_Foot fm2"
    unfolding xh2_len xhf_typing xhf_regions xhf_alias
  proof (intro allI impI)
    fix a assume a: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    have "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm2"
    proof (cases "a \<in> FM_Mut fm")
      case True
      show ?thesis using xh_mut(3)[OF True] by (auto simp: xhf_foot)
    next
      case False
      show ?thesis unfolding xh_const_reach[OF a False al] using foot_ok_cell_reach[OF fo a al] xh_foot_sub by blast
    qed
    with foot_ok_cell[OF fo a al] xh_foot_sub
    show "fst (FM_Regions fm ! a) \<in> FM_Foot fm2
          \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm2"
      by blast
  qed
  have 3: "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
             fst (FM_GRegion fm2 g) \<in> FM_Foot fm2
             \<and> cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm2 g) \<subseteq> FM_Foot fm2"
    unfolding xh2_globals xh2_mem xhf_gregion
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    show "fst (FM_GRegion fm g) \<in> FM_Foot fm2 \<and> cell_reach genv enc m' ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm2"
      unfolding xh_global(4)[OF g ty]
      using foot_ok_global[OF fo g ty] foot_ok_global_reach[OF fo g ty] xh_foot_sub by blast
  qed
  show ?thesis unfolding foot_ok_def using 1 2 3 by (intro conjI)
qed

lemma xh_mut_owned: "mut_owned fm2 st2 ms2"
proof -
  note mo = fr_owned[OF fr] and fo = fr_foot[OF fr]
  have 1: "\<forall>a \<in> FM_Mut fm2. a < length (IS_Store st2)
        \<and> FM_Alias fm2 a = None \<and> is_complete_type (FM_Typing fm2 ! a)
        \<and> cell_owned genv enc (MS_Mem ms2) (FM_Typing fm2 ! a) (IS_Store st2 ! a) (FM_Regions fm2 ! a)
        \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm2 ! a) (IS_Store st2 ! a) (FM_Regions fm2 ! a) \<subseteq> FM_Heap fm2
        \<and> (\<forall>g v. fmlookup (IS_Globals st2) g = Some v \<longrightarrow>
              fst (FM_Regions fm2 ! a) \<noteq> fst (FM_GRegion fm2 g)
              \<and> fst (FM_GRegion fm2 g)
                  \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm2 ! a) (IS_Store st2 ! a) (FM_Regions fm2 ! a))"
    unfolding xhf
  proof
    fix a assume a: "a \<in> FM_Mut fm"
    note len = mut_len[OF mo a] and al = mut_plain[OF mo a]
    note old = mo[unfolded mut_owned_def, THEN conjunct1, rule_format, OF a]
    have h1: "a < length (IS_Store st2)" using len by (simp add: xh2_len)
    have h6: "\<forall>g v. fmlookup (IS_Globals st2) g = Some v \<longrightarrow>
              fst (FM_Regions fm ! a) \<noteq> fst (FM_GRegion fm g)
              \<and> fst (FM_GRegion fm g)
                  \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)"
      unfolding xh2_globals
    proof (intro allI impI)
      fix g v assume g: "fmlookup (IS_Globals st) g = Some v"
      from fr_globals[OF fr, unfolded globals_rep_def, rule_format, OF g] obtain ty where
        lk: "fmlookup (TE_GlobalVars genv) g = Some ty" by blast
      have gf: "fst (FM_GRegion fm g) \<in> FM_Foot fm" by (rule foot_ok_global[OF fo g lk])
      show "fst (FM_Regions fm ! a) \<noteq> fst (FM_GRegion fm g)
            \<and> fst (FM_GRegion fm g)
                \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)"
        using old g xh_mut_old[OF a gf xh_old_reach2(3)[OF g]] by blast
    qed
    show "a < length (IS_Store st2)
        \<and> FM_Alias fm a = None \<and> is_complete_type (FM_Typing fm ! a)
        \<and> cell_owned genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
        \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> H2
        \<and> (\<forall>g v. fmlookup (IS_Globals st2) g = Some v \<longrightarrow>
              fst (FM_Regions fm ! a) \<noteq> fst (FM_GRegion fm g)
              \<and> fst (FM_GRegion fm g)
                  \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a))"
      using h1 al mut_complete[OF mo a] xh_mut(2)[OF a] xh_mut(3)[OF a] h6 by (intro conjI)
  qed
  have 2: "\<forall>a \<in> FM_Mut fm2. \<forall>a' \<in> FM_Mut fm2. a \<noteq> a' \<longrightarrow>
          regions_disjoint (FM_Regions fm2 ! a) (gsz genv enc (FM_Typing fm2 ! a))
                           (FM_Regions fm2 ! a') (gsz genv enc (FM_Typing fm2 ! a'))
          \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm2 ! a) (IS_Store st2 ! a) (FM_Regions fm2 ! a)
            \<inter> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm2 ! a') (IS_Store st2 ! a') (FM_Regions fm2 ! a') = {}
          \<and> fst (FM_Regions fm2 ! a)
              \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm2 ! a') (IS_Store st2 ! a') (FM_Regions fm2 ! a')"
    unfolding xhf
  proof (intro ballI impI)
    fix a a' assume a: "a \<in> FM_Mut fm" and a': "a' \<in> FM_Mut fm" and ne: "a \<noteq> a'"
    note old = mo[unfolded mut_owned_def, THEN conjunct2, rule_format, OF a a' ne]
    note dj = mdisj[OF a a' ne, folded xh2_mem xh2_store]
    have af: "fst (FM_Regions fm ! a) \<in> FM_Foot fm"
      by (rule foot_ok_cell[OF fo mut_len[OF mo a] mut_plain[OF mo a]])
    show "regions_disjoint (FM_Regions fm ! a) (gsz genv enc (FM_Typing fm ! a))
                           (FM_Regions fm ! a') (gsz genv enc (FM_Typing fm ! a'))
          \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
            \<inter> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a') (IS_Store st2 ! a') (FM_Regions fm ! a') = {}
          \<and> fst (FM_Regions fm ! a)
              \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a') (IS_Store st2 ! a') (FM_Regions fm ! a')"
      using old dj xh_mut_old[OF a' af xh_old_reach2(4)[OF a]] by blast
  qed
  show ?thesis unfolding mut_owned_def using 1 2 by (intro conjI)
qed

lemma xh_aux2: "aux_rel cg fm2 st2 ms ms2"
  by (rule xh_aux_fm[OF xh_aux0])

lemma xh_vars: "vars_rel cg fm2 st2 ms2"
  by (rule ar_vars[OF xh_aux2])

lemma xh_sizes: "sizes_rel cg fm2 st2 ms2"
  by (rule ar_sizes[OF xh_aux2])

lemma xh_heap: "heap_ok fm2 st2 ms2"
proof -
  note ho = fr_heap[OF fr]
  have 1: "FM_Heap fm2 \<subseteq> {..<MM_Next (MS_Mem ms2)}" unfolding xhf_heap xh2_mem by (rule xh_H2_below)
  have 2: "\<forall>a < length (IS_Store st2). FM_Bound fm2 ! a \<le> MM_Next (MS_Mem ms2)
          \<and> (FM_Alias fm2 a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms2) (FM_Typing fm2 ! a) (IS_Store st2 ! a) (FM_Regions fm2 ! a)
               \<subseteq> FM_Heap fm2 \<union> {..<FM_Bound fm2 ! a})"
    unfolding xh2_len xhf
  proof (intro allI impI)
    fix a assume a: "a < length (IS_Store st)"
    have b: "FM_Bound fm ! a \<le> MM_Next (MS_Mem ms2)" using heap_ok_bound[OF ho a] next2 by (simp add: xh2_mem)
    have c: "FM_Alias fm a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> H2 \<union> {..<FM_Bound fm ! a}"
    proof
      assume al: "FM_Alias fm a = None"
      show "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> H2 \<union> {..<FM_Bound fm ! a}"
      proof (cases "a \<in> FM_Mut fm")
        case True
        show ?thesis using xh_mut(3)[OF True] by blast
      next
        case False
        show ?thesis unfolding xh_const_reach[OF a False al]
          using heap_ok_cell[OF ho a] al xh_prot_heap[OF xh_const(1)[OF a False al]] by blast
      qed
    qed
    show "FM_Bound fm ! a \<le> MM_Next (MS_Mem ms2)
          \<and> (FM_Alias fm a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> H2 \<union> {..<FM_Bound fm ! a})"
      using b c by (intro conjI)
  qed
  have 3: "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          fst (FM_GRegion fm2 g) < FM_Base fm2
          \<and> cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm2 g) \<subseteq> {..<FM_Base fm2}"
    unfolding xh2_globals xh2_mem xhf
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    show "fst (FM_GRegion fm g) < FM_Base fm \<and> cell_reach genv enc m' ty v (FM_GRegion fm g) \<subseteq> {..<FM_Base fm}"
      unfolding xh_global(4)[OF g ty] using heap_ok_global[OF ho g ty] heap_ok_global_reach[OF ho g ty] by blast
  qed
  show ?thesis unfolding heap_ok_def using 1 2 3 by (intro conjI)
qed

lemma xh_alias0: "alias_ok fm st2"
  unfolding alias_ok_def xh2_len xh2_globals
proof (intro allI impI)
  fix a r ty p assume a: "a < length (IS_Store st)" and al: "FM_Alias fm a = Some (r, ty, p)"
  have ne: "a \<notin> FM_Mut fm" using al mut_plain[OF fr_owned[OF fr], of a] by auto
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
    have "v0 = IS_Store st2 ! c" using v0 by (simp add: xh2_nth[OF c(3)])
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
    unfolding xh2_nth[OF ne] using tpa g0 dd' by blast
qed
lemma xh_alias: "alias_ok fm2 st2"
  using xh_alias0 unfolding alias_ok_def xhf .

lemma xh_frame_rel: "frame_rel cg fm2 st2 ms2"
proof -
  have mode: "IS_Ghost st2 = NotGhost" using fr_mode[OF fr] by (simp add: xh2_ghost)
  have tyc: "typesubst_complete (IS_TyArgs st2)" using fr_tyargs_complete[OF fr] by (simp add: xh2_tyargs)
  have tymf: "\<forall>ty \<in> fmran' (IS_TyArgs st2). math_free ty" using fr_tyargs_math_free[OF fr] by (simp add: xh2_tyargs)
  have world: "IS_World st2 = MS_World ms2" by (simp add: xh2_world xh2_mworld)
  have wf: "mem_wf (MS_Mem ms2)" unfolding xh2_mem by (rule wf2)
  have sm2: "state_matches_env st2 (CG_TyEnv cg) (FM_Typing fm2)" unfolding xhf_typing by (rule sm)
  have fn: "funs_rel st2" by (rule funs_rel_cong[OF fr_funs[OF fr]]) (simp add: st2)
  have gv: "gvars_ok fm2 ms2" by (rule gvars_ok_cong[OF fr_gvars[OF fr]]) (simp_all add: ms2 xhf)
  have hf: "FM_Heap fm2 \<subseteq> FM_Foot fm2" by (simp add: xhf_foot xhf_heap)
  show ?thesis
    unfolding frame_rel_def
    using fr_wf[OF fr] fr_tables[OF fr] fr_notghost_fun[OF fr] sm2 mode tyc tymf world wf xh_cells_rep
      xh_globals_rep xh_foot xh_mut_owned xh_vars xh_sizes fr_ret[OF fr] xh_heap xh_alias fn gv hf
    by (intro conjI)
qed

subsection \<open>The pieces after the change\<close>

lemma xh_own: "fm_own fm2 st2 = fm_own fm st"
  by (simp add: fm_own_def xh2_len xhf)

lemma xh_tags: "wr_tags fm2 st2 = wr_tags fm st"
  by (simp add: wr_tags_def xh_own xhf)

lemma xh_piece_fm: "piece fm2 st2 ms2 t = piece fm st2 ms2 t"
  by (cases t) (simp_all add: piece_def cell_range_def xhf)

lemma xh_R_sub: "frame_R fm2 st2 ms2 \<subseteq> frame_R fm st ms"
proof
  fix rg assume "rg \<in> frame_R fm2 st2 ms2"
  then obtain t X2 where t: "t \<in> wr_tags fm2 st2" and pc2: "piece fm2 st2 ms2 t = Some (rg, X2)"
    by (rule frame_R_E)
  note t' = t[unfolded xh_tags]
  from piece2[OF t' pc2[unfolded xh_piece_fm]] obtain X where pc: "piece fm st ms t = Some (rg, X)" by blast
  show "rg \<in> frame_R fm st ms" by (rule frame_R_I[OF t' pc])
qed

lemma xh_X_sub:
  shows "frame_X fm2 st2 ms2 \<subseteq> frame_X fm st ms \<union> {MM_Next (MS_Mem ms)..}" and "frame_X fm2 st2 ms2 \<subseteq> H2"
proof -
  have "b \<in> frame_X fm st ms \<union> {MM_Next (MS_Mem ms)..} \<and> b \<in> H2" if "b \<in> frame_X fm2 st2 ms2" for b
  proof -
    from that obtain t rg X2 where t: "t \<in> wr_tags fm2 st2" and pc2: "piece fm2 st2 ms2 t = Some (rg, X2)"
      and b: "b \<in> X2"
      by (rule frame_X_E)
    note t' = t[unfolded xh_tags]
    from piece2[OF t' pc2[unfolded xh_piece_fm]] b show ?thesis by blast
  qed
  then show "frame_X fm2 st2 ms2 \<subseteq> frame_X fm st ms \<union> {MM_Next (MS_Mem ms)..}" and "frame_X fm2 st2 ms2 \<subseteq> H2"
    by blast+
qed

(* The write set has not grown, but for new blocks. *)
lemma xh_wr_le:
  "wr_le ms (frame_R fm2 st2 ms2) (frame_X fm2 st2 ms2) (frame_R fm st ms) (frame_X fm st ms)"
  unfolding wr_le_def using xh_R_sub xh_X_sub(1) by blast

(* A range of the old write set is in no new block. *)
lemma xh_R_old:
  assumes "rg \<in> frame_R fm st ms"
  shows "\<not> ptr_in {MM_Next (MS_Mem ms)..} (fst rg)"
proof (cases "fst rg")
  case MP_Null
  then show ?thesis by simp
next
  case (MP_Addr b off)
  obtain n where rg: "rg = (MP_Addr b off, n)" using MP_Addr by (cases rg) simp
  from frame_R_foot[OF fr si assms[unfolded rg]] xh_foot_below show ?thesis unfolding MP_Addr by auto
qed


subsection \<open>The statement invariant after the change\<close>

lemma xh_env: "env_wr fm2 st2"
  using si_env[OF si] by (simp add: env_wr_def xh_own xh2_locals xh2_refs xh2_const xhf)

lemma xh_targets0: "targets_ok fm st2"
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
    from tgt2[OF t] obtain v where gv: "get_value_at_path (IS_Store st2 ! a) p = Inr v"
      unfolding xh2_store by blast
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
lemma xh_targets: "targets_ok fm2 st2"
  using xh_targets0 unfolding targets_ok_def xhf .

lemma xh_pieces: "pieces_ok fm2 st2 ms2"
proof -
  note po = si_pieces[OF si, unfolded pieces_ok_def]
  have 1: "\<forall>t \<in> wr_tags fm st. \<forall>rg X. piece fm st2 ms2 t = Some (rg, X) \<longrightarrow>
        X \<subseteq> H2 \<and> \<not> ptr_in (frame_X fm2 st2 ms2) (fst rg)"
  proof (intro ballI allI impI)
    fix t rg X2 assume t: "t \<in> wr_tags fm st" and pc2: "piece fm st2 ms2 t = Some (rg, X2)"
    from piece2[OF t pc2] obtain X where pc: "piece fm st ms t = Some (rg, X)"
      and sub: "X2 \<subseteq> H2" by blast
    from po[THEN conjunct1, rule_format, OF t pc]
    have n1: "\<not> ptr_in (frame_X fm st ms) (fst rg)" by blast
    have n2: "\<not> ptr_in {MM_Next (MS_Mem ms)..} (fst rg)" by (rule xh_R_old[OF frame_R_I[OF t pc]])
    have "\<not> ptr_in (frame_X fm2 st2 ms2) (fst rg)"
    proof
      assume "ptr_in (frame_X fm2 st2 ms2) (fst rg)"
      from ptr_in_mono[OF this xh_X_sub(1)] n1 n2 show False by (cases "fst rg") auto
    qed
    with sub show "X2 \<subseteq> H2 \<and> \<not> ptr_in (frame_X fm2 st2 ms2) (fst rg)" by blast
  qed
  have 2: "\<forall>t1 \<in> wr_tags fm st. \<forall>t2 \<in> wr_tags fm st. t1 \<noteq> t2 \<longrightarrow>
          (\<forall>rg1 X1 rg2 X2. piece fm st2 ms2 t1 = Some (rg1, X1) \<longrightarrow> piece fm st2 ms2 t2 = Some (rg2, X2) \<longrightarrow>
             ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {})"
  proof (intro ballI allI impI)
    fix t1 t2 rg1 X1 rg2 X2
    assume t1: "t1 \<in> wr_tags fm st" and t2: "t2 \<in> wr_tags fm st" and ne: "t1 \<noteq> t2"
      and p1: "piece fm st2 ms2 t1 = Some (rg1, X1)" and p2: "piece fm st2 ms2 t2 = Some (rg2, X2)"
    from piece2[OF t1 p1] obtain Y1 where q1: "piece fm st ms t1 = Some (rg1, Y1)" by blast
    from piece2[OF t2 p2] obtain Y2 where q2: "piece fm st ms t2 = Some (rg2, Y2)" by blast
    from po[THEN conjunct2, rule_format, OF t1 t2 ne q1 q2] pdisj[OF t1 t2 ne p1 p2]
    show "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}" by blast
  qed
  show ?thesis unfolding pieces_ok_def xh_tags xh_piece_fm xhf_heap using 1 2 by (intro conjI)
qed

(* A protected cell in the footprint is as protected after the change: the
   write set is no bigger but for new blocks, and the cell reaches and reads
   what it did. *)
lemma xh_prot_ok:
  assumes pr: "prot_ok fm st ms ty v r" and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
    and rf: "fst r \<in> FM_Foot fm" and reach: "cell_reach genv enc (MS_Mem ms) ty v r \<subseteq> FM_Foot fm"
  shows "prot_ok fm2 st2 ms2 ty v r"
proof -
  note k = xh_prot[OF pr cr]
  have nw: "fst r \<notin> {MM_Next (MS_Mem ms)..}" "cell_reach genv enc (MS_Mem ms) ty v r \<inter> {MM_Next (MS_Mem ms)..} = {}"
    using rf reach xh_foot_below by fastforce+
  show ?thesis
    using pr[unfolded prot_ok_def] xh_R_sub xh_X_sub(1) nw unfolding prot_ok_def xh2_mem k(2) k(3) by blast
qed

lemma xh_share: "share_ok fm2 st2 ms2"
proof -
  note fo = fr_foot[OF fr]
  have 1: "\<forall>c < length (IS_Store st2). c \<notin> FM_Mut fm2 \<longrightarrow> FM_Alias fm2 c = None \<longrightarrow>
        prot_ok fm2 st2 ms2 (FM_Typing fm2 ! c) (IS_Store st2 ! c) (FM_Regions fm2 ! c)"
    unfolding xh2_len xhf_mut xhf_alias xhf_typing xhf_regions
  proof (intro allI impI)
    fix c assume c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
    note k = xh_const[OF c nm al]
    show "prot_ok fm2 st2 ms2 (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
      unfolding xh2_nth[OF nm]
      by (rule xh_prot_ok[OF k(1) k(2) foot_ok_cell[OF fo c al] foot_ok_cell_reach[OF fo c al]])
  qed
  have 2: "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          prot_ok fm2 st2 ms2 ty v (FM_GRegion fm2 g)"
    unfolding xh2_globals xhf_gregion
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    note k = xh_global[OF g ty]
    show "prot_ok fm2 st2 ms2 ty v (FM_GRegion fm g)"
      by (rule xh_prot_ok[OF k(1) k(2) foot_ok_global[OF fo g ty] foot_ok_global_reach[OF fo g ty]])
  qed
  show ?thesis unfolding share_ok_def using 1 2 by (intro conjI)
qed

lemma xh_ret_range: "ret_range cg fm2 st2 = ret_range cg fm st"
  by (rule ret_range_cong) (simp_all add: xh2_tyargs xhf)

(* No block of the stack list is a heap block after the change. *)
lemma xh_stack: "\<forall>b \<in> set (MS_Stack ms2). b < MM_Next (MS_Mem ms2) \<and> b \<notin> H2"
proof
  fix b assume "b \<in> set (MS_Stack ms2)"
  then have "b \<in> set (MS_Stack ms)" by (simp add: xh2_stack)
  with si_stack[OF si] have b: "b < MM_Next (MS_Mem ms)" "b \<notin> FM_Heap fm" by blast+
  show "b < MM_Next (MS_Mem ms2) \<and> b \<notin> H2" using b hsub next2 by (auto simp: xh2_mem)
qed

(* What the frame's variables say is stable after the change: a state that
   the frame clause allows from the state after the change is one that it
   allows from the state before. *)
lemma xh_aux: "aux_stable cg fm2 st2 ms2"
  unfolding aux_stable_def xh_ret_range
proof (intro allI impI)
  fix ms'' :: "'w MState"
  assume ef2: "ext_frame (frame_R fm2 st2 ms2 \<union> ret_range cg fm st) (frame_X fm2 st2 ms2) ms2 ms''"
  have wl': "wr_le ms (frame_R fm2 st2 ms2 \<union> ret_range cg fm st) (frame_X fm2 st2 ms2)
                      (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms)"
    by (rule wr_le_Un[OF xh_wr_le])
  have stk: "\<forall>b \<in> set (MS_Stack ms2). b \<notin> frame_X fm2 st2 ms2"
    using xh_stack xh_X_sub(2) by blast
  have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms''"
    by (rule ext_frame_trans[OF xh_ef_ret ef2 wl' stk fr_mem_wf[OF fr]])
  note ar = aux_stableD(1)[OF si ef]
  have A: "aux_rel cg fm st ms2 ms''"
  proof (rule aux_relI)
    show "vars_rel cg fm st ms''" by (rule ar_vars[OF ar])
    show "sizes_rel cg fm st ms''" by (rule ar_sizes[OF ar])
    show "ptrs_rel cg fm st ms2 ms''" by (rule ptrs_rel_rebase[OF ar_ptrs[OF xh_aux0] ar_ptrs[OF ar]])
    show "\<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms'' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      if "CG_Ret cg = RK_Buf" by (rule ar_ret[OF ar that])
    show "place_of (FM_Foot fm) genv enc (MS_Mem ms'') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q1"
      if "(a, p, q1) \<in> FM_Wr fm" for a p q1 by (rule ar_place[OF ar that])
    show "mem_read (MS_Mem ms'') q1 (gsz genv enc ty) = mem_read (MS_Mem ms2) q1 (gsz genv enc ty)"
      if "(a, p, q1) \<in> FM_Wr fm" and "type_at_path genv (FM_Typing fm ! a) p = Some ty" and "\<not> is_complete_type ty"
      for a p q1 ty
      using ar_read[OF ar that] ar_read[OF xh_aux0 that] by simp
  qed
  show "aux_rel cg fm2 st2 ms2 ms''" by (rule xh_aux_fm[OF A])
qed

lemma xh_ret: "ret_buf_ok cg fm2 st2 ms2"
proof (rule ret_buf_okI)
  show "\<forall>r. FM_Ret fm2 = Some r \<longrightarrow> fst r < FM_Base fm2 \<and> fst r \<notin> FM_Foot fm2"
  proof (intro allI impI)
    fix r assume "FM_Ret fm2 = Some r"
    then have r: "FM_Ret fm = Some r" by (simp add: xhf)
    from ret_buf_ok_out[OF si_ret[OF si], rule_format, OF r] have a: "fst r < FM_Base fm" "fst r \<notin> FM_Foot fm"
      by blast+
    have "fst r \<notin> H2" using a hsub fr_heap_foot[OF fr] si_base[OF si] by fastforce
    with a show "fst r < FM_Base fm2 \<and> fst r \<notin> FM_Foot fm2" by (simp add: xhf)
  qed
next
  assume rk: "CG_Ret cg = RK_Buf"
  let ?n = "gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg)))"
  from ret_buf_okD[OF si_ret[OF si] rk] obtain r where
    r: "FM_Ret fm = Some r" and rb: "fst r < FM_Base fm" and rh: "fst r \<notin> FM_Heap fm"
    and rf: "fst r \<notin> FM_Foot fm"
    and ok: "ptr_range_ok (MS_Mem ms) (region_ptr r) ?n"
    by (elim exE conjE)
  obtain b off where re: "r = (b, off)" by (cases r)
  from ok obtain data where lk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data" and bnd: "off + ?n \<le> length data"
    unfolding re region_ptr_def ptr_range_ok_def by (auto split: option.splits)
  have bX: "b \<notin> frame_X fm st ms" using rh frame_X_heap[OF si] by (auto simp: re)
  from frame_kept_live[OF ef_kept[OF ef] lk bX] obtain data' where
    lk': "fmlookup (MM_Blocks (MS_Mem ms2)) b = Some data'" and len: "length data' = length data"
    by (elim exE conjE)
  have ok': "ptr_range_ok (MS_Mem ms2) (region_ptr r) ?n"
    unfolding re region_ptr_def ptr_range_ok_def using lk' len bnd by simp
  have rh2: "fst r \<notin> H2" using rb rh hsub si_base[OF si] by fastforce
  show "\<exists>r. FM_Ret fm2 = Some r \<and> fst r < FM_Base fm2 \<and> fst r \<notin> FM_Heap fm2 \<and> fst r \<notin> FM_Foot fm2
          \<and> ptr_range_ok (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity st2 (TE_ReturnType (CG_TyEnv cg))))"
    unfolding xh2_tyargs xhf using r rb rh2 rf ok' by (intro exI[of _ r] conjI) simp_all
qed

lemma xh_keep: "keep_ok fm2 st2"
  unfolding keep_ok_def xhf
proof (intro ballI, clarify)
  fix a p assume k: "(a, p) \<in> FM_Keep fm"
  note K = keep_okD[OF si_keep[OF si] k]
  show "a < FM_StoreBase fm \<and> (\<exists>v. get_value_at_path (IS_Store st2 ! a) p = Inr v)
        \<and> (\<forall>pt q. (a, pt, q) \<in> FM_Wr fm \<longrightarrow> (\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt))"
    using K(1) K(3) keep2[OF k] by (simp add: xh2_store)
qed

lemma xh_apart: "ptrs_apart cg fm2 st2 ms2"
proof (rule ptrs_apart_step[where N = "{}" and RR = "{}", OF si_apart[OF si] ar_ptrs[OF xh_aux0] _ _
          xh_foot_below xh_wr_le xh_foot_sub xh2_tyargs])
  show "ext_frame (frame_R fm st ms \<union> {}) (frame_X fm st ms) ms ms2" using ef by simp
next
  fix x rep loc
  assume "fmlookup (CG_Vars cg) x = Some rep" and "var_loc st2 x = Some loc"
  then show "fmlookup (CG_Vars cg) x = Some rep \<and> var_loc st x = Some loc
             \<and> loc_root fm loc = loc_root fm2 loc \<and> ro_loc fm loc = ro_loc fm2 loc"
    by (simp add: xh2_var_loc fm2)
qed simp_all

lemma xh_stmt_inv: "stmt_inv cg fm2 st2 ms2"
proof -
  have base: "FM_Base fm2 \<le> MM_Next (MS_Mem ms2)" using si_base[OF si] next2 by (simp add: xh2_mem xhf)
  have sbase: "FM_StoreBase fm2 \<le> length (IS_Store st2)" using si_store_base[OF si] by (simp add: xh2_len xhf)
  have stack: "\<forall>b \<in> set (MS_Stack ms2). b < MM_Next (MS_Mem ms2) \<and> b \<notin> FM_Heap fm2"
    unfolding xhf_heap by (rule xh_stack)
  show ?thesis
    unfolding stmt_inv_def
    using xh_env xh_targets xh_pieces xh_share xh_aux xh_ret base sbase stack xh_keep xh_apart
    by (intro conjI)
qed

lemma xh_kept: "fm_kept fm fm2 n"
  unfolding fm_kept_def by (simp add: xhf)

end

(* The state after a change of mutable cells that may allocate and free heap
   blocks and writes inside the write set: the relation and the invariant
   hold again, for the frame map with the new heap blocks, and the write
   set has not grown but for new blocks. *)
lemma frame_change_heap:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and len2: "length s2 = length (IS_Store st)"
    and nm2: "\<And>c. c \<notin> FM_Mut fm \<Longrightarrow> s2 ! c = IS_Store st ! c"
    and next2: "MM_Next (MS_Mem ms) \<le> MM_Next m'" and wf2: "mem_wf m'"
    and ef: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>)"
    and sm: "state_matches_env (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (CG_TyEnv cg) (FM_Typing fm)"
    and hsub: "H2 \<subseteq> FM_Heap fm \<union> {MM_Next (MS_Mem ms) ..< MM_Next m'}"
    and hkeep: "FM_Heap fm - frame_X fm st ms \<subseteq> H2"
    and mut2: "\<And>c. c \<in> FM_Mut fm \<Longrightarrow>
                 cell_rep genv enc hmap m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<and> cell_owned genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<and> cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c) \<subseteq> H2
               \<and> cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
                   \<subseteq> (\<Union>c' \<in> FM_Mut fm. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c') (IS_Store st ! c')
                                             (FM_Regions fm ! c'))
                     \<union> {MM_Next (MS_Mem ms)..}"
    and mdisj: "\<And>c c'. c \<in> FM_Mut fm \<Longrightarrow> c' \<in> FM_Mut fm \<Longrightarrow> c \<noteq> c' \<Longrightarrow>
                 cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<inter> cell_reach genv enc m' (FM_Typing fm ! c') (s2 ! c') (FM_Regions fm ! c') = {}"
    and prot2: "\<And>ty v r. prot_ok fm st ms ty v r \<Longrightarrow> cell_rep genv enc hmap (MS_Mem ms) ty v r \<Longrightarrow>
                 cell_rep genv enc hmap m' ty v r
               \<and> cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r
               \<and> cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
    and piece2: "\<And>t rg X2. t \<in> wr_tags fm st \<Longrightarrow>
                 piece fm (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>) t
                   = Some (rg, X2) \<Longrightarrow>
                 (\<exists>X. piece fm st ms t = Some (rg, X)) \<and> X2 \<subseteq> H2
                 \<and> X2 \<subseteq> frame_X fm st ms \<union> {MM_Next (MS_Mem ms)..}"
    and pdisj: "\<And>t1 t2 rg1 X1 rg2 X2. t1 \<in> wr_tags fm st \<Longrightarrow> t2 \<in> wr_tags fm st \<Longrightarrow> t1 \<noteq> t2 \<Longrightarrow>
                 piece fm (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>) t1
                   = Some (rg1, X1) \<Longrightarrow>
                 piece fm (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>) t2
                   = Some (rg2, X2) \<Longrightarrow> X1 \<inter> X2 = {}"
    and tgt2: "\<And>a pa q1. (a, pa, q1) \<in> FM_Wr fm \<Longrightarrow> \<exists>v. get_value_at_path (s2 ! a) pa = Inr v"
    and keep2: "\<And>a pa. (a, pa) \<in> FM_Keep fm \<Longrightarrow> \<exists>v. get_value_at_path (s2 ! a) pa = Inr v"
  shows "frame_rel cg (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>)
           (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>)"
    and "stmt_inv cg (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>)
           (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>)"
    and "wr_le ms (frame_R (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>)
                           (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>))
                  (frame_X (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>)
                           (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>))
                  (frame_R fm st ms) (frame_X fm st ms)"
    and "fm_kept fm (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>) n"
proof -
  note H = fr si refl len2 nm2 refl next2 wf2 ef sm refl hsub hkeep mut2 mdisj prot2 piece2 pdisj tgt2 keep2
  show "frame_rel cg (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>)
           (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>)"
    by (rule xh_frame_rel[OF H])
  show "stmt_inv cg (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>)
           (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>)"
    by (rule xh_stmt_inv[OF H])
  show "wr_le ms (frame_R (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>)
                           (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>))
                  (frame_X (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>)
                           (st \<lparr> IS_Store := s2, IS_World := w2 \<rparr>) (ms \<lparr> MS_Mem := m', MS_World := w2 \<rparr>))
                  (frame_R fm st ms) (frame_X fm st ms)"
    by (rule xh_wr_le[OF H])
  show "fm_kept fm (fm \<lparr> FM_Foot := FM_Foot fm \<union> H2, FM_Heap := H2 \<rparr>) n"
    unfolding fm_kept_def by simp
qed

end

end
