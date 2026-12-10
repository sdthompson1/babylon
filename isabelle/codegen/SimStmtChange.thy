theory SimStmtChange
  imports SimPlaceUpdate
begin

(* ========================================================================== *)
(* The simulation of statements: a change of mutable cells                    *)
(* (minic/DESIGN.md, sections 12.4 and 12.8)                                  *)
(* ========================================================================== *)

(* The relation and the statement invariant after a statement that changes
   the values of mutable cells and writes inside the write set of the
   frame, from what such a statement has to show: every mutable cell is
   represented and owns what it reaches after it, and reaches only blocks
   that mutable cells reached before; two mutable cells reach different
   blocks; every piece of the write set has the range it had and reaches
   only blocks of the old write set, and two pieces reach different blocks;
   a cell that the sharing clause protects is as it was.

   A store (SimStmtStore.thy) shows these with "every cell reaches no more
   than it did". A swap of two cells cannot: each cell reaches afterwards
   what the other reached. So the clauses are stated over all the mutable
   cells and over the whole write set. *)

context codegen_sim
begin

section \<open>A change of mutable cells\<close>

context
  fixes cg :: CGEnv and fm :: FrameMap and st st2 :: "'w InterpState" and ms ms2 :: "'w MState"
    and s2 :: "CoreValue list" and m' :: MMem
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and st2: "st2 = st \<lparr> IS_Store := s2 \<rparr>" and len2: "length s2 = length (IS_Store st)"
    and nm2: "\<And>c. c \<notin> FM_Mut fm \<Longrightarrow> s2 ! c = IS_Store st ! c"
    and ms2: "ms2 = ms \<lparr> MS_Mem := m' \<rparr>" and next2: "MM_Next m' = MM_Next (MS_Mem ms)" and wf2: "mem_wf m'"
    and rok: "\<And>pr n. ptr_range_ok (MS_Mem ms) pr n \<Longrightarrow> ptr_range_ok m' pr n"
    and ef: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
    and sm: "state_matches_env st2 (CG_TyEnv cg) (FM_Typing fm)"
    and mut2: "\<And>c. c \<in> FM_Mut fm \<Longrightarrow>
                 cell_rep genv enc hmap m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<and> cell_owned genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<and> cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
                   \<subseteq> (\<Union>c' \<in> FM_Mut fm. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c') (IS_Store st ! c')
                                             (FM_Regions fm ! c'))"
    and mdisj: "\<And>c c'. c \<in> FM_Mut fm \<Longrightarrow> c' \<in> FM_Mut fm \<Longrightarrow> c \<noteq> c' \<Longrightarrow>
                 cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<inter> cell_reach genv enc m' (FM_Typing fm ! c') (s2 ! c') (FM_Regions fm ! c') = {}"
    and prot2: "\<And>ty v r. prot_ok fm st ms ty v r \<Longrightarrow> cell_rep genv enc hmap (MS_Mem ms) ty v r \<Longrightarrow>
                 cell_rep genv enc hmap m' ty v r
               \<and> cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r
               \<and> cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
    and piece2: "\<And>t rg X2. t \<in> wr_tags fm st \<Longrightarrow> piece fm st2 ms2 t = Some (rg, X2) \<Longrightarrow>
                 (\<exists>X. piece fm st ms t = Some (rg, X)) \<and> X2 \<subseteq> frame_X fm st ms"
    and pdisj: "\<And>t1 t2 rg1 X1 rg2 X2. t1 \<in> wr_tags fm st \<Longrightarrow> t2 \<in> wr_tags fm st \<Longrightarrow> t1 \<noteq> t2 \<Longrightarrow>
                 piece fm st2 ms2 t1 = Some (rg1, X1) \<Longrightarrow> piece fm st2 ms2 t2 = Some (rg2, X2) \<Longrightarrow> X1 \<inter> X2 = {}"
    and tgt2: "\<And>a pa q1. (a, pa, q1) \<in> FM_Wr fm \<Longrightarrow> \<exists>v. get_value_at_path (s2 ! a) pa = Inr v"
    and keep2: "\<And>a pa. (a, pa) \<in> FM_Keep fm \<Longrightarrow> \<exists>v. get_value_at_path (s2 ! a) pa = Inr v"
begin

lemma fch2:
  shows fch2_store: "IS_Store st2 = s2" and fch2_locals: "IS_Locals st2 = IS_Locals st"
    and fch2_refs: "IS_Refs st2 = IS_Refs st" and fch2_globals: "IS_Globals st2 = IS_Globals st"
    and fch2_const: "IS_ConstLocals st2 = IS_ConstLocals st" and fch2_tyargs: "IS_TyArgs st2 = IS_TyArgs st"
    and fch2_ghost: "IS_Ghost st2 = IS_Ghost st" and fch2_world: "IS_World st2 = IS_World st"
    and fch2_mem: "MS_Mem ms2 = m'" and fch2_stack: "MS_Stack ms2 = MS_Stack ms"
    and fch2_mworld: "MS_World ms2 = MS_World ms"
    and fch2_len: "length (IS_Store st2) = length (IS_Store st)"
  using len2 by (simp_all add: st2 ms2)

lemma fch2_nth: "c \<notin> FM_Mut fm \<Longrightarrow> IS_Store st2 ! c = IS_Store st ! c"
  using nm2 by (simp add: st2)

lemma fch_next: "MM_Next m' = MM_Next (MS_Mem ms)"
  by (rule next2)

lemma fch_ef: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
  by (rule ef)

lemma fch_ef_ret: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
  by (rule ext_frame_mono[OF ef]) simp_all

(* What the frame's variables say holds after the change. *)
lemma fch_aux0: "aux_rel cg fm st ms ms2"
  by (rule aux_stableD(1)[OF si fch_ef_ret])

(* A protected cell is as it was. *)
lemma fch_prot:
  assumes pr: "prot_ok fm st ms ty v r" and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
  shows "cell_rep genv enc hmap m' ty v r"
    and "cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r"
    and "cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
  using prot2[OF pr cr] by blast+

lemma fch_const:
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
    by (rule fch_prot(1)[OF pr cr])
  show "cell_reach genv enc m' (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    by (rule fch_prot(2)[OF pr cr])
qed

lemma fch_global:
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
  show "cell_rep genv enc hmap m' ty v (FM_GRegion fm g)" by (rule fch_prot(1)[OF pr cr])
  show "cell_reach genv enc m' ty v (FM_GRegion fm g) = cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g)"
    by (rule fch_prot(2)[OF pr cr])
qed

(* What the mutable cells reached before the change. *)
definition old_reach :: "nat set" where
  "old_reach = (\<Union>c' \<in> FM_Mut fm. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c') (IS_Store st ! c')
                                     (FM_Regions fm ! c'))"

lemma fch_mut:
  assumes c: "c \<in> FM_Mut fm"
  shows "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_owned genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    and "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c) \<subseteq> old_reach"
  unfolding fch2_mem fch2_store old_reach_def using mut2[OF c] by blast+

lemma fch_old_reach:
  shows "old_reach \<subseteq> FM_Foot fm" and "old_reach \<subseteq> FM_Heap fm"
    and "\<And>g v. fmlookup (IS_Globals st) g = Some v \<Longrightarrow> fst (FM_GRegion fm g) \<notin> old_reach"
    and "\<And>a. a \<in> FM_Mut fm \<Longrightarrow> fst (FM_Regions fm ! a) \<notin> old_reach"
proof -
  note mo = fr_owned[OF fr] and fo = fr_foot[OF fr]
  show "old_reach \<subseteq> FM_Foot fm" unfolding old_reach_def
    using foot_ok_cell_reach[OF fo mut_len[OF mo] mut_plain[OF mo]] by blast
  show "old_reach \<subseteq> FM_Heap fm" unfolding old_reach_def using mut_heap[OF mo] by blast
  show "fst (FM_GRegion fm g) \<notin> old_reach" if g: "fmlookup (IS_Globals st) g = Some v" for g v
    unfolding old_reach_def using mo[unfolded mut_owned_def, THEN conjunct1, rule_format] g by blast
  show "fst (FM_Regions fm ! a) \<notin> old_reach" if a: "a \<in> FM_Mut fm" for a
  proof
    assume "fst (FM_Regions fm ! a) \<in> old_reach"
    then obtain c' where c': "c' \<in> FM_Mut fm"
      and i: "fst (FM_Regions fm ! a) \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c') (IS_Store st ! c')
                                             (FM_Regions fm ! c')"
      unfolding old_reach_def by blast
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

(* Every cell with bytes of its own is represented after the change. *)
lemma fch_cell_rep:
  assumes c: "c < length (IS_Store st)" and al: "FM_Alias fm c = None"
  shows "cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
proof (cases "c \<in> FM_Mut fm")
  case True
  show ?thesis by (rule fch_mut(1)[OF True])
next
  case False
  show ?thesis unfolding fch2_mem fch2_nth[OF False] by (rule fch_const(3)[OF c False al])
qed

(* A cell that is not mutable reaches what it did. *)
lemma fch_const_reach:
  assumes c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
  shows "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
  unfolding fch2_mem fch2_nth[OF nm] by (rule fch_const(4)[OF c nm al])


subsection \<open>The relation after the change\<close>

lemma fch_cells_rep: "cells_rep fm st2 ms2"
proof -
  note cr = fr_cells[OF fr]
  have 1: "length (FM_Regions fm) = length (IS_Store st2)" using cells_rep_regions[OF cr] by (simp add: fch2_len)
  have 2: "length (FM_Typing fm) = length (IS_Store st2)" using cells_rep_typing[OF cr] by (simp add: fch2_len)
  have 3: "length (FM_Bound fm) = length (IS_Store st2)" using cells_rep_bound[OF cr] by (simp add: fch2_len)
  have 4: "\<forall>a < length (IS_Store st2). FM_Alias fm a = None \<longrightarrow>
             cell_rep genv enc hmap (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)"
    unfolding fch2_len using fch_cell_rep by blast
  show ?thesis unfolding cells_rep_def using 1 2 3 4 by (intro conjI)
qed

lemma fch_globals_rep: "globals_rep genv enc hmap (MS_Mem ms2) (IS_Globals st2) (FM_GRegion fm)"
  unfolding globals_rep_def fch2_globals fch2_mem
proof (intro allI impI)
  fix g v assume g: "fmlookup (IS_Globals st) g = Some v"
  from fr_globals[OF fr, unfolded globals_rep_def, rule_format, OF g] obtain ty where
    lk: "fmlookup (TE_GlobalVars genv) g = Some ty" by blast
  show "\<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty \<and> cell_rep genv enc hmap m' ty v (FM_GRegion fm g)"
    using lk fch_global(3)[OF g lk] by blast
qed

lemma fch_foot: "foot_ok fm st2 ms2"
proof -
  note fo = fr_foot[OF fr]
  have 1: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms2)}" using foot_ok_below[OF fo] by (simp add: fch2_mem fch_next)
  have 2: "\<forall>a < length (IS_Store st2). FM_Alias fm a = None \<longrightarrow>
             fst (FM_Regions fm ! a) \<in> FM_Foot fm
             \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm"
    unfolding fch2_len
  proof (intro allI impI)
    fix a assume a: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    have "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm"
    proof (cases "a \<in> FM_Mut fm")
      case True
      show ?thesis using fch_mut(3)[OF True] fch_old_reach(1) by blast
    next
      case False
      show ?thesis unfolding fch_const_reach[OF a False al] by (rule foot_ok_cell_reach[OF fo a al])
    qed
    with foot_ok_cell[OF fo a al]
    show "fst (FM_Regions fm ! a) \<in> FM_Foot fm
          \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm"
      by blast
  qed
  have 3: "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
             fst (FM_GRegion fm g) \<in> FM_Foot fm
             \<and> cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
    unfolding fch2_globals fch2_mem
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    show "fst (FM_GRegion fm g) \<in> FM_Foot fm \<and> cell_reach genv enc m' ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
      unfolding fch_global(4)[OF g ty] using foot_ok_global[OF fo g ty] foot_ok_global_reach[OF fo g ty] by blast
  qed
  show ?thesis unfolding foot_ok_def using 1 2 3 by (intro conjI)
qed

lemma fch_mut_owned: "mut_owned fm st2 ms2"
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
    note sub = fch_mut(3)[OF a]
    note old = mo[unfolded mut_owned_def, THEN conjunct1, rule_format, OF a]
    have h1: "a < length (IS_Store st2)" using len by (simp add: fch2_len)
    have h5: "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Heap fm"
      using sub fch_old_reach(2) by blast
    have h6: "\<forall>g v. fmlookup (IS_Globals st2) g = Some v \<longrightarrow>
              fst (FM_Regions fm ! a) \<noteq> fst (FM_GRegion fm g)
              \<and> fst (FM_GRegion fm g)
                  \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)"
      unfolding fch2_globals using old sub fch_old_reach(3) by blast
    show "a < length (IS_Store st2)
        \<and> FM_Alias fm a = None \<and> is_complete_type (FM_Typing fm ! a)
        \<and> cell_owned genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
        \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a) \<subseteq> FM_Heap fm
        \<and> (\<forall>g v. fmlookup (IS_Globals st2) g = Some v \<longrightarrow>
              fst (FM_Regions fm ! a) \<noteq> fst (FM_GRegion fm g)
              \<and> fst (FM_GRegion fm g)
                  \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a))"
      using h1 al mut_complete[OF mo a] fch_mut(2)[OF a] h5 h6 by (intro conjI)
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
    note sub' = fch_mut(3)[OF a']
    note dj = mdisj[OF a a' ne, folded fch2_mem fch2_store]
    show "regions_disjoint (FM_Regions fm ! a) (gsz genv enc (FM_Typing fm ! a))
                           (FM_Regions fm ! a') (gsz genv enc (FM_Typing fm ! a'))
          \<and> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
            \<inter> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a') (IS_Store st2 ! a') (FM_Regions fm ! a') = {}
          \<and> fst (FM_Regions fm ! a)
              \<notin> cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a') (IS_Store st2 ! a') (FM_Regions fm ! a')"
      using old dj sub' fch_old_reach(4)[OF a] by blast
  qed
  show ?thesis unfolding mut_owned_def using 1 2 by (intro conjI)
qed

lemma fch_vars_eq: "vars_rel cg fm st2 msx = vars_rel cg fm st msx"
  by (rule vars_rel_cong) (simp_all add: st2)

lemma fch_sizes_eq: "sizes_rel cg fm st2 msx = sizes_rel cg fm st msx"
  by (rule sizes_rel_cong) (simp add: st2)

lemma fch_vars: "vars_rel cg fm st2 ms2"
  unfolding fch_vars_eq by (rule ar_vars[OF fch_aux0])

lemma fch_sizes: "sizes_rel cg fm st2 ms2"
  unfolding fch_sizes_eq by (rule ar_sizes[OF fch_aux0])

lemma fch_heap: "heap_ok fm st2 ms2"
proof -
  note ho = fr_heap[OF fr]
  have 1: "FM_Heap fm \<subseteq> {..<MM_Next (MS_Mem ms2)}" using heap_ok_below[OF ho] by (simp add: fch2_mem fch_next)
  have 2: "\<forall>a < length (IS_Store st2). FM_Bound fm ! a \<le> MM_Next (MS_Mem ms2)
          \<and> (FM_Alias fm a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a})"
    unfolding fch2_len
  proof (intro allI impI)
    fix a assume a: "a < length (IS_Store st)"
    have b: "FM_Bound fm ! a \<le> MM_Next (MS_Mem ms2)" using heap_ok_bound[OF ho a] by (simp add: fch2_mem fch_next)
    have c: "FM_Alias fm a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a}"
    proof
      assume al: "FM_Alias fm a = None"
      show "cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a}"
      proof (cases "a \<in> FM_Mut fm")
        case True
        show ?thesis using fch_mut(3)[OF True] fch_old_reach(2) by blast
      next
        case False
        show ?thesis unfolding fch_const_reach[OF a False al] using heap_ok_cell[OF ho a] al by blast
      qed
    qed
    show "FM_Bound fm ! a \<le> MM_Next (MS_Mem ms2)
          \<and> (FM_Alias fm a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms2) (FM_Typing fm ! a) (IS_Store st2 ! a) (FM_Regions fm ! a)
               \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a})"
      using b c by (intro conjI)
  qed
  have 3: "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          fst (FM_GRegion fm g) < FM_Base fm
          \<and> cell_reach genv enc (MS_Mem ms2) ty v (FM_GRegion fm g) \<subseteq> {..<FM_Base fm}"
    unfolding fch2_globals fch2_mem
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    show "fst (FM_GRegion fm g) < FM_Base fm \<and> cell_reach genv enc m' ty v (FM_GRegion fm g) \<subseteq> {..<FM_Base fm}"
      unfolding fch_global(4)[OF g ty] using heap_ok_global[OF ho g ty] heap_ok_global_reach[OF ho g ty] by blast
  qed
  show ?thesis unfolding heap_ok_def using 1 2 3 by (intro conjI)
qed

lemma fch_alias: "alias_ok fm st2"
  unfolding alias_ok_def fch2_len fch2_globals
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
    have "v0 = IS_Store st2 ! c" using v0 by (simp add: fch2_nth[OF c(3)])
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
    unfolding fch2_nth[OF ne] using tpa g0 dd' by blast
qed

lemma fch_frame_rel: "frame_rel cg fm st2 ms2"
proof -
  have mode: "IS_Ghost st2 = NotGhost" using fr_mode[OF fr] by (simp add: fch2_ghost)
  have tyc: "typesubst_complete (IS_TyArgs st2)" using fr_tyargs_complete[OF fr] by (simp add: fch2_tyargs)
  have tymf: "\<forall>ty \<in> fmran' (IS_TyArgs st2). math_free ty" using fr_tyargs_math_free[OF fr] by (simp add: fch2_tyargs)
  have world: "IS_World st2 = MS_World ms2" using fr_world[OF fr] by (simp add: fch2_world fch2_mworld)
  have wf: "mem_wf (MS_Mem ms2)" unfolding fch2_mem by (rule wf2)
  show ?thesis
    unfolding frame_rel_def
    using fr_wf[OF fr] fr_tables[OF fr] fr_notghost_fun[OF fr] sm mode tyc tymf world wf fch_cells_rep
      fch_globals_rep fch_foot fch_mut_owned fch_vars fch_sizes fr_ret[OF fr] fch_heap fch_alias
      funs_rel_cong[OF fr_funs[OF fr], of st2] gvars_ok_cong[OF fr_gvars[OF fr], of ms2 fm] fr_heap_foot[OF fr]
    by (intro conjI) (simp_all add: st2 ms2)
qed

subsection \<open>The pieces after the change\<close>

lemma fch_own: "fm_own fm st2 = fm_own fm st"
  by (simp add: fm_own_def fch2_len)

lemma fch_tags: "wr_tags fm st2 = wr_tags fm st"
  by (simp add: wr_tags_def fch_own)

lemma fch_R_sub: "frame_R fm st2 ms2 \<subseteq> frame_R fm st ms"
proof
  fix rg assume "rg \<in> frame_R fm st2 ms2"
  then obtain t X2 where t: "t \<in> wr_tags fm st2" and pc2: "piece fm st2 ms2 t = Some (rg, X2)"
    by (rule frame_R_E)
  note t' = t[unfolded fch_tags]
  from piece2[OF t' pc2] obtain X where pc: "piece fm st ms t = Some (rg, X)" by blast
  show "rg \<in> frame_R fm st ms" by (rule frame_R_I[OF t' pc])
qed

lemma fch_X_sub: "frame_X fm st2 ms2 \<subseteq> frame_X fm st ms"
proof
  fix b assume "b \<in> frame_X fm st2 ms2"
  then obtain t rg X2 where t: "t \<in> wr_tags fm st2" and pc2: "piece fm st2 ms2 t = Some (rg, X2)" and b: "b \<in> X2"
    by (rule frame_X_E)
  note t' = t[unfolded fch_tags]
  from piece2[OF t' pc2] b show "b \<in> frame_X fm st ms" by blast
qed

(* The write set has not grown. *)
lemma fch_wr_le:
  "wr_le ms (frame_R fm st2 ms2) (frame_X fm st2 ms2) (frame_R fm st ms) (frame_X fm st ms)"
  unfolding wr_le_def using fch_R_sub fch_X_sub by blast


subsection \<open>The statement invariant after the change\<close>

lemma fch_env: "env_wr fm st2"
  using si_env[OF si] by (simp add: env_wr_def fch_own fch2_locals fch2_refs fch2_const)

lemma fch_targets: "targets_ok fm st2"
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
      unfolding fch2_store by blast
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

lemma fch_pieces: "pieces_ok fm st2 ms2"
proof -
  note po = si_pieces[OF si, unfolded pieces_ok_def]
  have xh: "frame_X fm st ms \<subseteq> FM_Heap fm"
  proof
    fix b assume "b \<in> frame_X fm st ms"
    then obtain t rg X where t: "t \<in> wr_tags fm st" and pc: "piece fm st ms t = Some (rg, X)" and b: "b \<in> X"
      by (rule frame_X_E)
    from po[THEN conjunct1, rule_format, OF t pc] b show "b \<in> FM_Heap fm" by blast
  qed
  have 1: "\<forall>t \<in> wr_tags fm st. \<forall>rg X. piece fm st2 ms2 t = Some (rg, X) \<longrightarrow>
        X \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st2 ms2) (fst rg)"
  proof (intro ballI allI impI)
    fix t rg X2 assume t: "t \<in> wr_tags fm st" and pc2: "piece fm st2 ms2 t = Some (rg, X2)"
    from piece2[OF t pc2] obtain X where pc: "piece fm st ms t = Some (rg, X)"
      and sub: "X2 \<subseteq> frame_X fm st ms" by blast
    from po[THEN conjunct1, rule_format, OF t pc]
    have "\<not> ptr_in (frame_X fm st ms) (fst rg)" by blast
    then show "X2 \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st2 ms2) (fst rg)"
      using sub xh ptr_in_mono[OF _ fch_X_sub] by blast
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
  show ?thesis unfolding pieces_ok_def fch_tags using 1 2 by (intro conjI)
qed

(* A protected cell is as protected after the store: the write set is no
   bigger, and the cell reaches and reads what it did. *)
lemma fch_prot_ok:
  assumes pr: "prot_ok fm st ms ty v r" and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v r"
  shows "prot_ok fm st2 ms2 ty v r"
proof -
  note k = fch_prot[OF pr cr]
  show ?thesis using pr[unfolded prot_ok_def] fch_R_sub fch_X_sub unfolding prot_ok_def fch2_mem k(2) k(3) by blast
qed

lemma fch_share: "share_ok fm st2 ms2"
proof -
  have 1: "\<forall>c < length (IS_Store st2). c \<notin> FM_Mut fm \<longrightarrow> FM_Alias fm c = None \<longrightarrow>
        prot_ok fm st2 ms2 (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
    unfolding fch2_len
  proof (intro allI impI)
    fix c assume c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
    note k = fch_const[OF c nm al]
    show "prot_ok fm st2 ms2 (FM_Typing fm ! c) (IS_Store st2 ! c) (FM_Regions fm ! c)"
      unfolding fch2_nth[OF nm] by (rule fch_prot_ok[OF k(1) k(2)])
  qed
  have 2: "\<forall>g v ty. fmlookup (IS_Globals st2) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          prot_ok fm st2 ms2 ty v (FM_GRegion fm g)"
    unfolding fch2_globals
  proof (intro allI impI)
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
    note k = fch_global[OF g ty]
    show "prot_ok fm st2 ms2 ty v (FM_GRegion fm g)" by (rule fch_prot_ok[OF k(1) k(2)])
  qed
  show ?thesis unfolding share_ok_def using 1 2 by (intro conjI)
qed

lemma fch_ret_range: "ret_range cg fm st2 = ret_range cg fm st"
  by (rule ret_range_cong) (simp_all add: fch2_tyargs)

(* What the frame's variables say is stable after the store: a state that
   the frame clause allows from the state after the store is one that it
   allows from the state before. *)
lemma fch_aux: "aux_stable cg fm st2 ms2"
  unfolding aux_stable_def fch_ret_range
proof (intro allI impI)
  fix ms'' :: "'w MState"
  assume ef2: "ext_frame (frame_R fm st2 ms2 \<union> ret_range cg fm st) (frame_X fm st2 ms2) ms2 ms''"
  have wl': "wr_le ms (frame_R fm st2 ms2 \<union> ret_range cg fm st) (frame_X fm st2 ms2)
                      (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms)"
    by (rule wr_le_Un[OF fch_wr_le])
  have stk: "\<forall>b \<in> set (MS_Stack ms2). b \<notin> frame_X fm st2 ms2"
    using stack_not_frame_X[OF si] fch_X_sub by (auto simp: fch2_stack)
  have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms''"
    by (rule ext_frame_trans[OF fch_ef_ret ef2 wl' stk fr_mem_wf[OF fr]])
  note ar = aux_stableD(1)[OF si ef]
  show "aux_rel cg fm st2 ms2 ms''"
  proof (rule aux_relI)
    show "vars_rel cg fm st2 ms''" unfolding fch_vars_eq by (rule ar_vars[OF ar])
    show "sizes_rel cg fm st2 ms''" unfolding fch_sizes_eq by (rule ar_sizes[OF ar])
    have "ptrs_rel cg fm st ms2 ms''" by (rule ptrs_rel_rebase[OF ar_ptrs[OF fch_aux0] ar_ptrs[OF ar]])
    then show "ptrs_rel cg fm st2 ms2 ms''" by (subst ptrs_rel_cong[of st2 st]) (simp_all add: st2)
    show "\<exists>r. FM_Ret fm = Some r \<and> var_holds (FM_Foot fm) ms'' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      if "CG_Ret cg = RK_Buf" by (rule ar_ret[OF ar that])
    show "place_of (FM_Foot fm) genv enc (MS_Mem ms'') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q1"
      if "(a, p, q1) \<in> FM_Wr fm" for a p q1 by (rule ar_place[OF ar that])
    show "mem_read (MS_Mem ms'') q1 (gsz genv enc ty) = mem_read (MS_Mem ms2) q1 (gsz genv enc ty)"
      if "(a, p, q1) \<in> FM_Wr fm" and "type_at_path genv (FM_Typing fm ! a) p = Some ty" and "\<not> is_complete_type ty"
      for a p q1 ty
      using ar_read[OF ar that] ar_read[OF fch_aux0 that] by simp
  qed
qed

lemma fch_ret: "ret_buf_ok cg fm st2 ms2"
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
  have ok': "ptr_range_ok (MS_Mem ms2) (region_ptr r) ?n"
    unfolding fch2_mem by (rule rok[OF ok])
  show "\<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm \<and> fst r \<notin> FM_Heap fm \<and> fst r \<notin> FM_Foot fm
          \<and> ptr_range_ok (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity st2 (TE_ReturnType (CG_TyEnv cg))))"
    unfolding fch2_tyargs using r rb rh rf ok' by (intro exI[of _ r] conjI)
qed

lemma fch_keep: "keep_ok fm st2"
  unfolding keep_ok_def
proof (intro ballI, clarify)
  fix a p assume k: "(a, p) \<in> FM_Keep fm"
  note K = keep_okD[OF si_keep[OF si] k]
  show "a < FM_StoreBase fm \<and> (\<exists>v. get_value_at_path (IS_Store st2 ! a) p = Inr v)
        \<and> (\<forall>pt q. (a, pt, q) \<in> FM_Wr fm \<longrightarrow> (\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt))"
    using K(1) K(3) keep2[OF k] by (simp add: fch2_store)
qed

lemma fch_apart: "ptrs_apart cg fm st2 ms2"
proof (rule ptrs_apart_step[where N = "{}" and RR = "{}", OF si_apart[OF si] ar_ptrs[OF fch_aux0] _ _
          fr_foot[OF fr, unfolded foot_ok_def, THEN conjunct1] fch_wr_le subset_refl fch2_tyargs])
  show "ext_frame (frame_R fm st ms \<union> {}) (frame_X fm st ms) ms ms2" using ef by simp
next
  fix x rep loc
  assume "fmlookup (CG_Vars cg) x = Some rep" and "var_loc st2 x = Some loc"
  then show "fmlookup (CG_Vars cg) x = Some rep \<and> var_loc st x = Some loc
             \<and> loc_root fm loc = loc_root fm loc \<and> ro_loc fm loc = ro_loc fm loc"
    by (simp add: st2)
qed simp_all

lemma fch_stmt_inv: "stmt_inv cg fm st2 ms2"
proof -
  have base: "FM_Base fm \<le> MM_Next (MS_Mem ms2)" using si_base[OF si] by (simp add: fch2_mem fch_next)
  have sbase: "FM_StoreBase fm \<le> length (IS_Store st2)" using si_store_base[OF si] by (simp add: fch2_len)
  have stack: "\<forall>b \<in> set (MS_Stack ms2). b < MM_Next (MS_Mem ms2) \<and> b \<notin> FM_Heap fm"
    using si_stack[OF si] by (simp add: fch2_mem fch2_stack fch_next)
  show ?thesis
    unfolding stmt_inv_def
    using fch_env fch_targets fch_pieces fch_share fch_aux fch_ret base sbase stack fch_keep fch_apart
    by (intro conjI)
qed

end

(* The state after a statement that changes mutable cells only and writes
   inside the write set: the relation and the invariant hold again, and the
   write set has not grown. *)
lemma frame_change:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and len2: "length s2 = length (IS_Store st)"
    and nm2: "\<And>c. c \<notin> FM_Mut fm \<Longrightarrow> s2 ! c = IS_Store st ! c"
    and next2: "MM_Next m' = MM_Next (MS_Mem ms)" and wf2: "mem_wf m'"
    and rok: "\<And>pr n. ptr_range_ok (MS_Mem ms) pr n \<Longrightarrow> ptr_range_ok m' pr n"
    and ef: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms (ms \<lparr> MS_Mem := m' \<rparr>)"
    and sm: "state_matches_env (st \<lparr> IS_Store := s2 \<rparr>) (CG_TyEnv cg) (FM_Typing fm)"
    and mut2: "\<And>c. c \<in> FM_Mut fm \<Longrightarrow>
                 cell_rep genv enc hmap m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<and> cell_owned genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<and> cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
                   \<subseteq> (\<Union>c' \<in> FM_Mut fm. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c') (IS_Store st ! c')
                                             (FM_Regions fm ! c'))"
    and mdisj: "\<And>c c'. c \<in> FM_Mut fm \<Longrightarrow> c' \<in> FM_Mut fm \<Longrightarrow> c \<noteq> c' \<Longrightarrow>
                 cell_reach genv enc m' (FM_Typing fm ! c) (s2 ! c) (FM_Regions fm ! c)
               \<inter> cell_reach genv enc m' (FM_Typing fm ! c') (s2 ! c') (FM_Regions fm ! c') = {}"
    and prot2: "\<And>ty v r. prot_ok fm st ms ty v r \<Longrightarrow> cell_rep genv enc hmap (MS_Mem ms) ty v r \<Longrightarrow>
                 cell_rep genv enc hmap m' ty v r
               \<and> cell_reach genv enc m' ty v r = cell_reach genv enc (MS_Mem ms) ty v r
               \<and> cell_ranges m' ty v r = cell_ranges (MS_Mem ms) ty v r"
    and piece2: "\<And>t rg X2. t \<in> wr_tags fm st \<Longrightarrow>
                 piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) t = Some (rg, X2) \<Longrightarrow>
                 (\<exists>X. piece fm st ms t = Some (rg, X)) \<and> X2 \<subseteq> frame_X fm st ms"
    and pdisj: "\<And>t1 t2 rg1 X1 rg2 X2. t1 \<in> wr_tags fm st \<Longrightarrow> t2 \<in> wr_tags fm st \<Longrightarrow> t1 \<noteq> t2 \<Longrightarrow>
                 piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) t1 = Some (rg1, X1) \<Longrightarrow>
                 piece fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>) t2 = Some (rg2, X2) \<Longrightarrow> X1 \<inter> X2 = {}"
    and tgt2: "\<And>a pa q1. (a, pa, q1) \<in> FM_Wr fm \<Longrightarrow> \<exists>v. get_value_at_path (s2 ! a) pa = Inr v"
    and keep2: "\<And>a pa. (a, pa) \<in> FM_Keep fm \<Longrightarrow> \<exists>v. get_value_at_path (s2 ! a) pa = Inr v"
  shows "frame_rel cg fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "stmt_inv cg fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "wr_le ms (frame_R fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_X fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_R fm st ms) (frame_X fm st ms)"
proof -
  show "frame_rel cg fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    by (rule fch_frame_rel[OF fr si refl len2 nm2 refl next2 wf2 rok ef sm mut2 mdisj prot2 piece2 pdisj tgt2 keep2])
  show "stmt_inv cg fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
    by (rule fch_stmt_inv[OF fr si refl len2 nm2 refl next2 wf2 rok ef sm mut2 mdisj prot2 piece2 pdisj tgt2 keep2])
  show "wr_le ms (frame_R fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_X fm (st \<lparr> IS_Store := s2 \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>))
                  (frame_R fm st ms) (frame_X fm st ms)"
    by (rule fch_wr_le[OF fr si refl len2 nm2 refl next2 wf2 rok ef sm mut2 mdisj prot2 piece2 pdisj tgt2 keep2])
qed

end

end
