theory SimLeak
  imports SimStmtStore RepValCount
begin

(* ========================================================================== *)
(* The simulation of statements: no block is lost                             *)
(* (minic/DESIGN.md, section 12.4)                                            *)
(* ========================================================================== *)

(* The steps of leak_step (SimClaims.thy) that change a mutable cell. The
   update lemmas of the simulation say that a cell reaches no more after a
   change than before. That it reaches no less is by counting
   (RepValCount.thy): the cell owns what it reaches, before and after, so it
   reaches as many blocks as its value has arrays with a data block; and
   Core's update changes that number by the difference between the new part
   and the old, which is nothing when neither is allocated. *)

context codegen_sim
begin

section \<open>Counting what a cell reaches\<close>

lemma cell_card:
  assumes "cell_rep genv enc hmap mem ty v r" and "cell_owned genv enc mem ty v r"
  shows "finite (cell_reach genv enc mem ty v r) \<and> card (cell_reach genv enc mem ty v r) = nblk genv ty v"
proof -
  from assms(1) obtain bs where rb: "region_bytes genv enc mem ty r = Some bs"
    and rp: "rep_val genv enc hmap mem ty v bs" unfolding cell_rep_def by blast
  from assms(2) have ow: "val_owned genv enc mem ty v bs" unfolding cell_owned_def rb by simp
  show ?thesis unfolding cell_reach_def rb option.case by (rule reach_card[OF venc rp ow])
qed

lemma mut_cell_card:
  assumes fr: "frame_rel cg fm st ms" and a: "a \<in> FM_Mut fm"
  shows "finite (cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a))
         \<and> card (cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a))
             = nblk genv (FM_Typing fm ! a) (IS_Store st ! a)"
proof -
  note M = mut_ownedD[OF fr_owned[OF fr] a]
  show ?thesis by (rule cell_card[OF cells_rep_cell[OF fr_cells[OF fr] M(1) M(2)] M(4)])
qed

(* The mutable cells together: they own what they reach and are apart, so
   they reach as many blocks as their values have arrays with a data
   block. *)
lemma mut_finite:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
  shows "finite (FM_Mut fm)"
proof (rule finite_subset)
  show "FM_Mut fm \<subseteq> {..<length (IS_Store st)}" using mut_len[OF fr_owned[OF fr]] by blast
qed simp

lemma mut_reach_card:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
  shows "finite (mut_reach fm st ms)"
    and "card (mut_reach fm st ms) = (\<Sum>a \<in> FM_Mut fm. nblk genv (FM_Typing fm ! a) (IS_Store st ! a))"
proof -
  let ?R = "\<lambda>a. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
  note fin = mut_finite[OF fr]
  have fa: "\<forall>a \<in> FM_Mut fm. finite (?R a)" using mut_cell_card[OF fr] by blast
  have dj: "\<forall>a \<in> FM_Mut fm. \<forall>a' \<in> FM_Mut fm. a \<noteq> a' \<longrightarrow> ?R a \<inter> ?R a' = {}"
    using fr_owned[OF fr, unfolded mut_owned_def, THEN conjunct2] by blast
  show "finite (mut_reach fm st ms)" unfolding mut_reach_def using fin fa by blast
  have "card (\<Union>a \<in> FM_Mut fm. ?R a) = (\<Sum>a \<in> FM_Mut fm. card (?R a))"
    by (rule card_UN_disjoint[OF fin fa dj])
  also have "\<dots> = (\<Sum>a \<in> FM_Mut fm. nblk genv (FM_Typing fm ! a) (IS_Store st ! a))"
    by (rule sum.cong[OF refl]) (use mut_cell_card[OF fr] in blast)
  finally show "card (mut_reach fm st ms) = (\<Sum>a \<in> FM_Mut fm. nblk genv (FM_Typing fm ! a) (IS_Store st ! a))"
    unfolding mut_reach_def .
qed

(* A value that is not allocated has no array with a data block. *)
lemma unalloc_nblk:
  assumes rp: "rep_val genv enc hmap mem ty v bs" and vt: "value_has_type genv v ty"
    and ct: "is_complete_type ty" and na: "\<not> is_allocated ea v"
  shows "nblk genv ty v = 0"
proof -
  have re: "reach_blocks genv enc mem ty v bs = {}"
    by (rule unallocated_reach_empty[OF venc genv_wf rp vt ct na])
  from reach_card[OF venc rp reach_empty_owned[OF re]] show ?thesis unfolding re by simp
qed

(* And so has a value that reaches no block. *)
lemma reach_empty_nblk:
  assumes rp: "rep_val genv enc hmap mem ty v bs" and re: "reach_blocks genv enc mem ty v bs = {}"
  shows "nblk genv ty v = 0"
  using reach_card[OF venc rp reach_empty_owned[OF re]] unfolding re by simp


section \<open>A step that changes no cell\<close>

(* The statements allocate what the scope will free (every new block is on
   the stack list) and keep the footprint, the old cells keep their type,
   their region and their value, and the frame map keeps them: then the
   old mutable cells reach what they reached. New cells may have been made;
   a new mutable cell has to be an owner. *)
lemma leak_step_grow:
  fixes st st' :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and k: "keeps (FM_Foot fm) ms ms'"
    and nos: "tight \<Longrightarrow> new_on_stack ms ms'"
    and fk: "fm_kept fm fm' (length (IS_Store st))"
    and store: "\<And>a. a < length (IS_Store st) \<Longrightarrow> IS_Store st' ! a = IS_Store st ! a"
    and own_new: "\<And>a. a \<in> FM_Mut fm' \<Longrightarrow> length (IS_Store st) \<le> a \<Longrightarrow> a |\<in>| IS_Owned st'"
    and own_old: "\<And>a. a |\<in>| IS_Owned st \<Longrightarrow> a |\<in>| IS_Owned st'"
  shows "leak_step fm st ms fm' st' ms'"
proof (rule leak_stepI)
  fix a assume "a \<in> FM_Mut fm'" and "length (IS_Store st) \<le> a"
  then show "a |\<in>| IS_Owned st'" by (rule own_new)
next
  fix a assume "a |\<in>| IS_Owned st"
  then show "a |\<in>| IS_Owned st'" by (rule own_old)
next
  assume t: tight
  show "acct (mut_reach fm st ms) ms (mut_reach fm' st' ms') ms'"
  proof (rule acctI)
    fix b assume l: "fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None"
      and o: "fmlookup (MM_Blocks (MS_Mem ms)) b \<noteq> None \<Longrightarrow> b \<in> mut_reach fm st ms"
    show "b \<in> set (MS_Stack ms') \<or> b \<in> mut_reach fm' st' ms'"
    proof (cases "fmlookup (MM_Blocks (MS_Mem ms)) b = None")
      case True
      from nos[OF t, unfolded new_on_stack_def, rule_format, OF l True] show ?thesis ..
    next
      case False
      from o[OF False] have "b \<in> mut_reach fm st ms'" unfolding mut_reach_keeps[OF fr k] .
      then obtain a where a: "a \<in> FM_Mut fm"
        and ba: "b \<in> cell_reach genv enc (MS_Mem ms') (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
        by (rule mut_reachE)
      have lt: "a < length (IS_Store st)" by (rule mut_len[OF fr_owned[OF fr] a])
      from fk lt have e: "FM_Typing fm' ! a = FM_Typing fm ! a" "FM_Regions fm' ! a = FM_Regions fm ! a"
        and m: "a \<in> FM_Mut fm' \<longleftrightarrow> a \<in> FM_Mut fm"
        unfolding fm_kept_def by blast+
      have "b \<in> cell_reach genv enc (MS_Mem ms') (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)"
        unfolding e store[OF lt] by (rule ba)
      with a m have "b \<in> mut_reach fm' st' ms'" by (blast intro: mut_reachI)
      then show ?thesis ..
    qed
  qed
qed

(* The same when no mutable cell was made. *)
lemma leak_step_grow_same:
  fixes st st' :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and mx: "mext ms ms'"
    and fk: "fm_kept fm fm' (length (IS_Store st))"
    and store: "\<And>a. a < length (IS_Store st) \<Longrightarrow> IS_Store st' ! a = IS_Store st ! a"
    and mut: "FM_Mut fm' \<subseteq> FM_Mut fm" and own: "IS_Owned st' = IS_Owned st"
  shows "leak_step fm st ms fm' st' ms'"
proof (rule leak_step_grow[OF fr mextw_keeps[OF mx fr_foot_below[OF fr]] mextw_new[OF mx] fk store])
  fix a assume "a \<in> FM_Mut fm'" and "length (IS_Store st) \<le> a"
  with mut mut_len[OF fr_owned[OF fr]] show "a |\<in>| IS_Owned st'" by fastforce
next
  fix a assume "a |\<in>| IS_Owned st"
  then show "a |\<in>| IS_Owned st'" unfolding own .
qed


section \<open>A store\<close>

(* The store of frame_store (SimStmtStore.thy), when the value that it
   replaces is not allocated (Core's rule L2, for an assignment): every
   mutable cell reaches after the store what it reached before, and a write
   allocates nothing. *)
lemma leak_store:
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
    and gv: "get_value_at_path (IS_Store st ! adr) path = Inr vold"
    and na: "\<not> is_allocated ea vold"
  shows "leak_step fm st ms fm (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>) (ms \<lparr> MS_Mem := m' \<rparr>)"
proof -
  let ?st2 = "st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>" and ?ms2 = "ms \<lparr> MS_Mem := m' \<rparr>"
  let ?T = "FM_Typing fm ! adr" and ?R = "FM_Regions fm ! adr"
  note A = fr si adr wl pl tp cty upd rep' re' wr refl refl sm
  have am: "adr \<in> FM_Mut fm" by (rule fstore_mut[OF A])
  \<comment> \<open>the cell that is written reaches as many blocks as before, and no other\<close>
  have sub: "cell_reach genv enc m' ?T w ?R \<subseteq> cell_reach genv enc (MS_Mem ms) ?T (IS_Store st ! adr) ?R"
    by (rule fstore_cell2(2)[OF A])
  note c0 = mut_cell_card[OF fr am]
  note c1 = cell_card[OF fstore_cell2(1)[OF A] fstore_cell2(3)[OF A]]
  from mut_cell_bytes[OF fr am] obtain bsc where
    rdc: "mem_read (MS_Mem ms) (region_ptr ?R) (gsz genv enc ?T) = Some bsc"
    and repc: "rep_val genv enc hmap (MS_Mem ms) ?T (IS_Store st ! adr) bsc" by blast
  have po: "place_of G genv enc (MS_Mem ms) ?T (region_ptr ?R) path q" by (rule fstore_po[OF A])
  from place_of_sound[OF venc repc rdc po gv] tp obtain bso where
    repo: "rep_val genv enc hmap (MS_Mem ms) ty' vold bso" by auto
  note ctv = cell_typed[OF fr adr]
  have vto: "value_has_type genv vold ty'" by (rule get_value_at_path_type[OF ctv tp gv])
  have n_old: "nblk genv ty' vold = 0" by (rule unalloc_nblk[OF repo vto cty na])
  have n_new: "nblk genv ty' v' = 0" by (rule reach_empty_nblk[OF rep' re'])
  from nblk_update[OF ctv tp gv upd] n_old n_new
  have neq: "nblk genv ?T w = nblk genv ?T (IS_Store st ! adr)" by simp
  have eq: "cell_reach genv enc m' ?T w ?R = cell_reach genv enc (MS_Mem ms) ?T (IS_Store st ! adr) ?R"
    by (rule card_subset_eq[OF conjunct1[OF c0] sub]) (use c0 c1 neq in simp)
  have cell: "cell_reach genv enc (MS_Mem ?ms2) (FM_Typing fm ! c) (IS_Store ?st2 ! c) (FM_Regions fm ! c)
              = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    if c: "c \<in> FM_Mut fm" for c
  proof (cases "c = adr")
    case True
    show ?thesis unfolding True using eq adr by simp
  next
    case False
    from fstore_mut_other(2)[OF A c False] show ?thesis using False by simp
  qed
  show ?thesis
  proof (rule leak_stepI)
    fix a assume "a \<in> FM_Mut fm" and "length (IS_Store st) \<le> a"
    with mut_len[OF fr_owned[OF fr]] show "a |\<in>| IS_Owned ?st2" by fastforce
  next
    fix a assume "a |\<in>| IS_Owned st"
    then show "a |\<in>| IS_Owned ?st2" by simp
  next
    assume t: tight
    have mr: "mut_reach fm ?st2 ?ms2 = mut_reach fm st ms"
      unfolding mut_reach_def using cell by auto
    from mem_write_Some_Addr[OF wr] obtain b off where qa: "q = MP_Addr b off" by blast
    have nos: "new_on_stack ms ?ms2" by (rule mextw_new[OF mextw_write[OF wr[unfolded qa] order_refl] t])
    show "acct (mut_reach fm st ms) ms (mut_reach fm ?st2 ?ms2) ?ms2"
      unfolding mr by (rule new_on_stack_acct_same[OF nos])
  qed
qed

end

end
