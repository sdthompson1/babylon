theory SimRelBind
  imports SimRelVars
begin

(* ========================================================================== *)
(* The simulation proof: the interface of the per-frame relation (binding a const local) *)
(* (minic/DESIGN.md, section 12.3)                                            *)
(* ========================================================================== *)

(* The fourth part of the interface of frame_rel: the state of the body of
   a Let. *)

section \<open>Helpers\<close>

(* The location of a variable after a const local is bound: the new name is
   at the new cell (it shadows a local, a reference or a global of the same
   name); every other name is where it was. *)
lemma var_loc_bind_const:
  "var_loc (bind_const_local x v st) y
   = (if y = x then Some (CL_Cell (length (IS_Store st)) []) else var_loc st y)"
  by (auto simp: var_loc_def Let_def split: option.splits)

(* The cell of a local or of a reference is a cell of the store. *)
lemma var_loc_cell_bound:
  assumes "state_matches_env st env storeTyping" and "var_loc st y = Some (CL_Cell a path)"
  shows "a < length (IS_Store st)"
proof -
  from assms(1) have ex: "local_vars_exist_in_state st env storeTyping"
    and ne: "no_extra_local_vars st env"
    unfolding state_matches_env_def by blast+
  have "fmlookup (TE_LocalVars env) y \<noteq> None"
  proof
    assume "fmlookup (TE_LocalVars env) y = None"
    with ne have "fmlookup (IS_Locals st) y = None" and "fmlookup (IS_Refs st) y = None"
      unfolding no_extra_local_vars_def by simp_all
    with assms(2) show False
      unfolding var_loc_def by (simp split: option.splits)
  qed
  then obtain ty where ty: "fmlookup (TE_LocalVars env) y = Some ty" by blast
  from ex ty have L: "local_var_in_state_with_type st env storeTyping y ty"
    unfolding local_vars_exist_in_state_def by simp
  show ?thesis
  proof (cases "fmlookup (IS_Locals st) y")
    case (Some a')
    with assms(2) have "a' = a" unfolding var_loc_def by simp
    with L Some show ?thesis
      unfolding local_var_in_state_with_type_def by (simp add: Let_def)
  next
    case None
    show ?thesis
    proof (cases "fmlookup (IS_Refs st) y")
      case N2: None
      with L None show ?thesis
        unfolding local_var_in_state_with_type_def by (simp add: Let_def)
    next
      case (Some ap)
      obtain a' p' where ap: "ap = (a', p')" by (cases ap)
      with assms(2) None Some have "a' = a" unfolding var_loc_def by simp
      with L None Some ap show ?thesis
        unfolding local_var_in_state_with_type_def by (simp add: Let_def)
    qed
  qed
qed


(* The frame map with one more cell, which has bytes of its own. *)
definition fm_push :: "FrameMap \<Rightarrow> CoreType \<Rightarrow> Region \<Rightarrow> nat \<Rightarrow> FrameMap" where
  "fm_push fm ty r bnd =
     fm \<lparr> FM_Typing := FM_Typing fm @ [ty], FM_Regions := FM_Regions fm @ [r],
          FM_Bound := FM_Bound fm @ [bnd],
          FM_Alias := (FM_Alias fm)(length (FM_Typing fm) := None) \<rparr>"

lemma fm_push_simps [simp]:
  "FM_Typing (fm_push fm ty r bnd) = FM_Typing fm @ [ty]"
  "FM_Regions (fm_push fm ty r bnd) = FM_Regions fm @ [r]"
  "FM_Bound (fm_push fm ty r bnd) = FM_Bound fm @ [bnd]"
  "FM_Alias (fm_push fm ty r bnd) = (FM_Alias fm)(length (FM_Typing fm) := None)"
  "FM_Foot (fm_push fm ty r bnd) = FM_Foot fm" "FM_Mut (fm_push fm ty r bnd) = FM_Mut fm"
  "FM_GRegion (fm_push fm ty r bnd) = FM_GRegion fm" "FM_Fun (fm_push fm ty r bnd) = FM_Fun fm"
  "FM_Heap (fm_push fm ty r bnd) = FM_Heap fm" "FM_Base (fm_push fm ty r bnd) = FM_Base fm"
  "FM_StoreBase (fm_push fm ty r bnd) = FM_StoreBase fm" "FM_Ret (fm_push fm ty r bnd) = FM_Ret fm"
  "FM_Wr (fm_push fm ty r bnd) = FM_Wr fm" "FM_Keep (fm_push fm ty r bnd) = FM_Keep fm"
  by (simp_all add: fm_push_def)


context codegen_sim
begin
section \<open>Interface: binding a local\<close>

(* The relation after a new cell is bound to a name (a const local: the
   variable of a Let, a by-value parameter; or a mutable local: a var
   declaration). It is stated over what the new environment cg' and the new
   state st' have to satisfy, so that it serves both.

   The new cell holds v1 at the type ty' and gets the region r, which may
   lie anywhere for a const cell: in the block of a new scalar variable, or
   at the place of the right-hand side, for an aggregate. The footprint
   grows to F, which has the region and what the value reaches. The bound
   of the cell is bnd; what the value reaches is a heap block or below it.

   The new cell is mutable (M has it) only if its type is complete, its
   block is outside the old footprint (so that it shares nothing with an
   older cell or a global) and its value reaches no block. *)
lemma frame_rel_push:
  assumes fr: "frame_rel cg fm st ms"
    and cgV: "CG_Vars cg' = fmupd x rep (CG_Vars cg)"
    and wf': "tyenv_well_formed (CG_TyEnv cg')" and tables': "same_tables (CG_TyEnv cg')"
    and notghost': "TE_FunctionGhost (CG_TyEnv cg') = NotGhost"
    and ret': "CG_Ret cg' = ret_kind (TE_ReturnType (CG_TyEnv cg'))"
    and tvs: "TE_TypeVars (CG_TyEnv cg') = TE_TypeVars (CG_TyEnv cg)"
    and lkx: "tyenv_lookup_var (CG_TyEnv cg') x = Some ty1"
    and lko: "\<And>y. y \<noteq> x \<Longrightarrow> tyenv_lookup_var (CG_TyEnv cg') y = tyenv_lookup_var (CG_TyEnv cg) y"
    and matches': "state_matches_env st' (CG_TyEnv cg') (FM_Typing fm @ [ty'])"
    and stS: "IS_Store st' = IS_Store st @ [v1]" and stG: "IS_Globals st' = IS_Globals st"
    and stA: "IS_TyArgs st' = IS_TyArgs st" and stW: "IS_World st' = IS_World st"
    and stGh: "IS_Ghost st' = IS_Ghost st"
    and vloc: "\<And>y. var_loc st' y = (if y = x then Some (CL_Cell (length (IS_Store st)) []) else var_loc st y)"
    and sub: "FM_Foot fm \<subseteq> F" and below: "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and va: "val_at F ms (region_ptr r) ty' v1"
    and ra: "rep_at (fm \<lparr> FM_Foot := F \<rparr>) (IS_TyArgs st) ms rep (r, ty', [])"
    and rk: "rep_kind_ok ty1 rep"
    and bnd: "bnd \<le> MM_Next (MS_Mem ms)"
    and rbnd: "cell_reach genv enc (MS_Mem ms) ty' v1 r \<subseteq> FM_Heap fm \<union> {..<bnd}"
    and M: "M = FM_Mut fm \<or> (M = insert (length (IS_Store st)) (FM_Mut fm) \<and> is_complete_type ty'
                 \<and> fst r \<notin> FM_Foot fm \<and> cell_reach genv enc (MS_Mem ms) ty' v1 r = {}
                 \<and> val_owned genv enc (MS_Mem ms) ty' v1 (the (region_bytes genv enc (MS_Mem ms) ty' r)))"
    and stF: "IS_Functions st' = IS_Functions st"
  shows "frame_rel cg' ((fm_push fm ty' r bnd) \<lparr> FM_Foot := F, FM_Mut := M \<rparr>) st' ms"
proof -
  define fm' where "fm' = (fm_push fm ty' r bnd) \<lparr> FM_Foot := F, FM_Mut := M \<rparr>"
  let ?n = "length (IS_Store st)"

  (* The fields of the new frame map. *)
  have fmT: "FM_Typing fm' = FM_Typing fm @ [ty']"
    and fmR: "FM_Regions fm' = FM_Regions fm @ [r]"
    and fmB: "FM_Bound fm' = FM_Bound fm @ [bnd]"
    and fmA: "FM_Alias fm' = (FM_Alias fm)(length (FM_Typing fm) := None)"
    and fmF: "FM_Foot fm' = F" and fmM: "FM_Mut fm' = M"
    and fmG: "FM_GRegion fm' = FM_GRegion fm" and fmFun: "FM_Fun fm' = FM_Fun fm"
    and fmH: "FM_Heap fm' = FM_Heap fm" and fmBase: "FM_Base fm' = FM_Base fm"
    unfolding fm'_def by simp_all
  have asz': "asz st' = asz st" unfolding asz_def stA ..

  (* The old cells are where they were; the new cell is the last one. *)
  note cr = fr_cells[OF fr]
  note lenR = cells_rep_regions[OF cr] and lenT = cells_rep_typing[OF cr] and lenB = cells_rep_bound[OF cr]
  have old: "FM_Regions fm' ! a = FM_Regions fm ! a" "FM_Typing fm' ! a = FM_Typing fm ! a"
      "FM_Bound fm' ! a = FM_Bound fm ! a" "FM_Alias fm' a = FM_Alias fm a"
      "IS_Store st' ! a = IS_Store st ! a" "a < length (IS_Store st')"
    if "a < ?n" for a
    using that by (simp_all add: fmR fmT fmB fmA stS nth_append lenR lenT lenB)
  have new: "FM_Regions fm' ! ?n = r" "FM_Typing fm' ! ?n = ty'" "FM_Bound fm' ! ?n = bnd"
      "FM_Alias fm' ?n = None" "IS_Store st' ! ?n = v1"
    by (simp_all add: fmR fmT fmB fmA stS nth_append lenR lenT lenB)
  have split: "a < ?n \<or> a = ?n" if "a < length (IS_Store st')" for a
    using that unfolding stS by auto
  have cloc: "cell_loc fm' a path = cell_loc fm a path" if "a < ?n" for a path
    unfolding cell_loc_def old[OF that] ..

  (* The new cell: represented in its region, inside the footprint. *)
  from va obtain b off bs where rp: "region_ptr r = MP_Addr b off" and bF: "b \<in> F"
    and rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc ty') = Some bs"
    and rep1: "rep_val genv enc hmap (MS_Mem ms) ty' v1 bs"
    and reach1: "reach_blocks genv enc (MS_Mem ms) ty' v1 bs \<subseteq> F"
    by (rule val_atE)
  have fstr: "fst r \<in> F" using rp bF unfolding region_ptr_def by simp
  have rb: "region_bytes genv enc (MS_Mem ms) ty' r = Some bs"
    unfolding region_bytes_def by (rule rd)
  have cell_new: "cell_rep genv enc hmap (MS_Mem ms) ty' v1 r"
    unfolding cell_rep_def using rb rep1 by blast
  have reach_new: "cell_reach genv enc (MS_Mem ms) ty' v1 r \<subseteq> F"
    unfolding cell_reach_def rb using reach1 by simp

  (* The Core state. *)
  have matches'': "state_matches_env st' (CG_TyEnv cg') (FM_Typing fm')" unfolding fmT by (rule matches')
  have mode': "IS_Ghost st' = NotGhost" unfolding stGh by (rule fr_mode[OF fr])
  have complete': "typesubst_complete (IS_TyArgs st')"
    unfolding stA by (rule fr_tyargs_complete[OF fr])
  have math_free': "\<forall>ty \<in> fmran' (IS_TyArgs st'). math_free ty"
    unfolding stA by (rule fr_tyargs_math_free[OF fr])
  have world': "IS_World st' = MS_World ms" unfolding stW by (rule fr_world[OF fr])

  (* The store and the globals. *)
  have store': "cells_rep fm' st' ms"
    unfolding cells_rep_def
  proof (intro conjI allI impI)
    show "length (FM_Regions fm') = length (IS_Store st')" by (simp add: fmR stS lenR)
    show "length (FM_Typing fm') = length (IS_Store st')" by (simp add: fmT stS lenT)
    show "length (FM_Bound fm') = length (IS_Store st')" by (simp add: fmB stS lenB)
  next
    fix i assume "i < length (IS_Store st')" and al: "FM_Alias fm' i = None"
    from split[OF this(1)]
    show "cell_rep genv enc hmap (MS_Mem ms) (FM_Typing fm' ! i) (IS_Store st' ! i) (FM_Regions fm' ! i)"
    proof
      assume i: "i < ?n"
      show ?thesis unfolding old(1,2,5)[OF i]
        by (rule cells_rep_cell[OF cr i al[unfolded old(4)[OF i]]])
    next
      assume i: "i = ?n"
      show ?thesis unfolding i new by (rule cell_new)
    qed
  qed
  have globals': "globals_rep genv enc hmap (MS_Mem ms) (IS_Globals st') (FM_GRegion fm')"
    unfolding stG fmG by (rule fr_globals[OF fr])

  (* The footprint. *)
  note foot = fr_foot[OF fr]
  have old_gfoot: "fst (FM_GRegion fm g) \<in> FM_Foot fm"
      "cell_reach genv enc (MS_Mem ms) gty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
    if "fmlookup (IS_Globals st) g = Some v" and "fmlookup (TE_GlobalVars genv) g = Some gty" for g v gty
    using foot that unfolding foot_ok_def by blast+
  have foot': "foot_ok fm' st' ms"
    unfolding foot_ok_def
  proof (intro conjI allI impI)
    show "FM_Foot fm' \<subseteq> {..<MM_Next (MS_Mem ms)}" unfolding fmF by (rule below)
  next
    fix a assume "a < length (IS_Store st')" and al: "FM_Alias fm' a = None"
    note a = split[OF this(1)]
    from a show "fst (FM_Regions fm' ! a) \<in> FM_Foot fm'"
    proof
      assume lt: "a < ?n"
      show ?thesis unfolding old(1)[OF lt] fmF
        using foot_ok_cell[OF foot lt al[unfolded old(4)[OF lt]]] sub by blast
    next
      assume eq: "a = ?n"
      show ?thesis unfolding eq new fmF by (rule fstr)
    qed
    from a show "cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
                 \<subseteq> FM_Foot fm'"
    proof
      assume lt: "a < ?n"
      show ?thesis unfolding old(1,2,5)[OF lt] fmF
        using foot_ok_cell_reach[OF foot lt al[unfolded old(4)[OF lt]]] sub by blast
    next
      assume eq: "a = ?n"
      show ?thesis unfolding eq new fmF by (rule reach_new)
    qed
  next
    fix g v gty
    assume "fmlookup (IS_Globals st') g = Some v" and gt: "fmlookup (TE_GlobalVars genv) g = Some gty"
    then have gv: "fmlookup (IS_Globals st) g = Some v" unfolding stG by simp
    show "fst (FM_GRegion fm' g) \<in> FM_Foot fm'"
      unfolding fmG fmF using old_gfoot(1)[OF gv gt] sub by blast
    show "cell_reach genv enc (MS_Mem ms) gty v (FM_GRegion fm' g) \<subseteq> FM_Foot fm'"
      unfolding fmG fmF using old_gfoot(2)[OF gv gt] sub by blast
  qed

  (* Ownership. The old mutable cells are as they were. If the new cell is
     mutable, its block is outside the old footprint, which has every older
     cell and every global with what they reach, and it reaches nothing. *)
  note mo = fr_owned[OF fr]
  have mut_lt: "a < ?n" if "a \<in> FM_Mut fm" for a by (rule mut_len[OF mo that])
  note mut_old = old[OF mut_lt]
  have "mut_owned (fm' \<lparr> FM_Mut := FM_Mut fm \<rparr>) st' ms = mut_owned fm st ms"
    unfolding mut_owned_def by (simp add: fmG fmH stG mut_old mut_lt)
  with mo have owned0: "mut_owned (fm' \<lparr> FM_Mut := FM_Mut fm \<rparr>) st' ms" by simp
  have owned': "mut_owned fm' st' ms"
    using M
  proof
    assume "M = FM_Mut fm"
    then have "fm' \<lparr> FM_Mut := FM_Mut fm \<rparr> = fm'" unfolding fm'_def by simp
    with owned0 show ?thesis by simp
  next
    assume A: "M = insert ?n (FM_Mut fm) \<and> is_complete_type ty'
                 \<and> fst r \<notin> FM_Foot fm \<and> cell_reach genv enc (MS_Mem ms) ty' v1 r = {}
                 \<and> val_owned genv enc (MS_Mem ms) ty' v1 (the (region_bytes genv enc (MS_Mem ms) ty' r))"
    then have Meq: "M = insert ?n (FM_Mut fm)" and cty: "is_complete_type ty'"
      and fresh: "fst r \<notin> FM_Foot fm" and re: "cell_reach genv enc (MS_Mem ms) ty' v1 r = {}"
      and vo: "val_owned genv enc (MS_Mem ms) ty' v1 bs"
      unfolding rb by simp_all
    have re': "reach_blocks genv enc (MS_Mem ms) ty' v1 bs = {}"
      using re unfolding cell_reach_def rb by simp
    have co: "cell_owned genv enc (MS_Mem ms) ty' v1 r"
      unfolding cell_owned_def rb using vo re' by simp
    (* an older mutable cell and the new one *)
    have sep: "fst (FM_Regions fm ! a) \<noteq> fst r"
        "fst r \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
      if a: "a \<in> FM_Mut fm" for a
      using foot_ok_cell[OF foot mut_lt[OF a] mut_plain[OF mo a]]
            foot_ok_cell_reach[OF foot mut_lt[OF a] mut_plain[OF mo a]] fresh by auto
    have gsep: "fst r \<noteq> fst (FM_GRegion fm g)" if "fmlookup (IS_Globals st) g = Some v" for g v
    proof -
      from fr_globals[OF fr] that obtain gty where "fmlookup (TE_GlobalVars genv) g = Some gty"
        unfolding globals_rep_def by blast
      from old_gfoot(1)[OF that this] fresh show ?thesis by auto
    qed
    have o0: "\<forall>a \<in> FM_Mut fm. a < length (IS_Store st')
        \<and> FM_Alias fm' a = None \<and> is_complete_type (FM_Typing fm' ! a)
        \<and> cell_owned genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
        \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a) \<subseteq> FM_Heap fm'
        \<and> (\<forall>g v. fmlookup (IS_Globals st') g = Some v \<longrightarrow>
              fst (FM_Regions fm' ! a) \<noteq> fst (FM_GRegion fm' g)
              \<and> fst (FM_GRegion fm' g)
                  \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a))"
      and p0: "\<forall>a \<in> FM_Mut fm. \<forall>a' \<in> FM_Mut fm. a \<noteq> a' \<longrightarrow>
          regions_disjoint (FM_Regions fm' ! a) (gsz genv enc (FM_Typing fm' ! a))
                           (FM_Regions fm' ! a') (gsz genv enc (FM_Typing fm' ! a'))
          \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
            \<inter> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a') (IS_Store st' ! a') (FM_Regions fm' ! a') = {}
          \<and> fst (FM_Regions fm' ! a)
              \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a') (IS_Store st' ! a') (FM_Regions fm' ! a')"
      using owned0 unfolding mut_owned_def by simp_all
    have part1: "a < length (IS_Store st')
        \<and> FM_Alias fm' a = None \<and> is_complete_type (FM_Typing fm' ! a)
        \<and> cell_owned genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
        \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a) \<subseteq> FM_Heap fm'
        \<and> (\<forall>g v. fmlookup (IS_Globals st') g = Some v \<longrightarrow>
              fst (FM_Regions fm' ! a) \<noteq> fst (FM_GRegion fm' g)
              \<and> fst (FM_GRegion fm' g)
                  \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a))"
      if a: "a \<in> insert ?n (FM_Mut fm)" for a
    proof -
      show "a < length (IS_Store st')
        \<and> FM_Alias fm' a = None \<and> is_complete_type (FM_Typing fm' ! a)
        \<and> cell_owned genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
        \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a) \<subseteq> FM_Heap fm'
        \<and> (\<forall>g v. fmlookup (IS_Globals st') g = Some v \<longrightarrow>
              fst (FM_Regions fm' ! a) \<noteq> fst (FM_GRegion fm' g)
              \<and> fst (FM_GRegion fm' g)
                  \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a))"
      proof (cases "a = ?n")
        case True
        show ?thesis unfolding True new using cty co re gsep by (auto simp: stS stG fmG)
      next
        case False
        with a have "a \<in> FM_Mut fm" by simp
        with o0 show ?thesis by blast
      qed
    qed
    have part2: "regions_disjoint (FM_Regions fm' ! a) (gsz genv enc (FM_Typing fm' ! a))
                           (FM_Regions fm' ! a') (gsz genv enc (FM_Typing fm' ! a'))
          \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
            \<inter> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a') (IS_Store st' ! a') (FM_Regions fm' ! a') = {}
          \<and> fst (FM_Regions fm' ! a)
              \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a') (IS_Store st' ! a') (FM_Regions fm' ! a')"
      if a: "a \<in> insert ?n (FM_Mut fm)" and a': "a' \<in> insert ?n (FM_Mut fm)" and ne: "a \<noteq> a'" for a a'
    proof -
      show "regions_disjoint (FM_Regions fm' ! a) (gsz genv enc (FM_Typing fm' ! a))
                           (FM_Regions fm' ! a') (gsz genv enc (FM_Typing fm' ! a'))
          \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
            \<inter> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a') (IS_Store st' ! a') (FM_Regions fm' ! a') = {}
          \<and> fst (FM_Regions fm' ! a)
              \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a') (IS_Store st' ! a') (FM_Regions fm' ! a')"
      proof (cases "a = ?n")
        case True
        then have a'm: "a' \<in> FM_Mut fm" using a' ne by auto
        show ?thesis unfolding True new mut_old(1,2,5)[OF a'm]
          using sep[OF a'm] re by (auto simp: regions_disjoint_def)
      next
        case False
        then have am: "a \<in> FM_Mut fm" using a by simp
        show ?thesis
        proof (cases "a' = ?n")
          case True
          show ?thesis unfolding True new mut_old(1,2,5)[OF am]
            using sep[OF am] re by (auto simp: regions_disjoint_def)
        next
          case F2: False
          then have "a' \<in> FM_Mut fm" using a' by simp
          with p0 am ne show ?thesis by blast
        qed
      qed
    qed
    show ?thesis
      unfolding mut_owned_def fmM Meq
      apply (rule conjI)
       apply (rule ballI)
       apply (erule part1)
      apply (intro ballI impI)
      apply (rule part2; assumption)
      done
  qed

  (* The heap blocks and the bounds. *)
  note hp = fr_heap[OF fr]
  have heap': "heap_ok fm' st' ms"
    unfolding heap_ok_def
  proof (intro conjI allI impI)
    show "FM_Heap fm' \<subseteq> {..<MM_Next (MS_Mem ms)}" unfolding fmH by (rule heap_ok_below[OF hp])
  next
    fix a assume "a < length (IS_Store st')"
    from split[OF this] show "FM_Bound fm' ! a \<le> MM_Next (MS_Mem ms)"
    proof
      assume lt: "a < ?n"
      show ?thesis unfolding old(3)[OF lt] by (rule heap_ok_bound[OF hp lt])
    next
      assume eq: "a = ?n"
      show ?thesis unfolding eq new by (rule bnd)
    qed
  next
    fix a assume "a < length (IS_Store st')" and al: "FM_Alias fm' a = None"
    from split[OF this(1)]
    show "cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
          \<subseteq> FM_Heap fm' \<union> {..<FM_Bound fm' ! a}"
    proof
      assume lt: "a < ?n"
      show ?thesis unfolding old(1,2,3,5)[OF lt] fmH
        by (rule heap_ok_cell[OF hp lt al[unfolded old(4)[OF lt]]])
    next
      assume eq: "a = ?n"
      show ?thesis unfolding eq new fmH by (rule rbnd)
    qed
  next
    fix g v gty
    assume "fmlookup (IS_Globals st') g = Some v" and gt: "fmlookup (TE_GlobalVars genv) g = Some gty"
    then have gv: "fmlookup (IS_Globals st) g = Some v" unfolding stG by simp
    show "fst (FM_GRegion fm' g) < FM_Base fm'" unfolding fmG fmBase by (rule heap_ok_global[OF hp gv gt])
    show "cell_reach genv enc (MS_Mem ms) gty v (FM_GRegion fm' g) \<subseteq> {..<FM_Base fm'}"
      unfolding fmG fmBase by (rule heap_ok_global_reach[OF hp gv gt])
  qed

  (* The alias cells are old cells, and so are their bases. *)
  have alias': "alias_ok fm' st'"
    unfolding alias_ok_def
  proof (intro allI impI)
    fix a rr ty p assume "a < length (IS_Store st')" and al: "FM_Alias fm' a = Some (rr, ty, p)"
    from split[OF this(1)] al new(4) have lt: "a < ?n" by auto
    note al0 = al[unfolded old(4)[OF lt]]
    from fr_alias[OF fr] lt al0 have tp: "type_at_path genv ty p = Some (FM_Typing fm ! a)"
      and ex: "\<exists>v0. get_value_at_path v0 p = Inr (IS_Store st ! a)
             \<and> ((\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> rr = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> rr = FM_GRegion fm g))"
      unfolding alias_ok_def by blast+
    have Msub: "c \<notin> M" if "c \<notin> FM_Mut fm" and "c < a" for c
      using M that lt by auto
    have ex': "\<exists>v0. get_value_at_path v0 p = Inr (IS_Store st' ! a)
             \<and> ((\<exists>c < a. FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                         \<and> rr = FM_Regions fm' ! c \<and> ty = FM_Typing fm' ! c \<and> v0 = IS_Store st' ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st') g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> rr = FM_GRegion fm' g))"
    proof -
      from ex obtain v0 where gv: "get_value_at_path v0 p = Inr (IS_Store st ! a)"
        and base: "(\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> rr = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> rr = FM_GRegion fm g)" by blast
      from base show ?thesis
      proof
        assume "\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> rr = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st ! c"
        then obtain c where c: "c < a" and cn: "FM_Alias fm c = None" and cm: "c \<notin> FM_Mut fm"
          and e: "rr = FM_Regions fm ! c" "ty = FM_Typing fm ! c" "v0 = IS_Store st ! c" by blast
        have cl: "c < ?n" using c lt by simp
        have "c < a \<and> FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                \<and> rr = FM_Regions fm' ! c \<and> ty = FM_Typing fm' ! c \<and> v0 = IS_Store st' ! c"
          unfolding old[OF cl] fmM using c cn Msub[OF cm c] e by simp
        then show ?thesis using gv unfolding old(5)[OF lt] by blast
      next
        assume "\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> rr = FM_GRegion fm g"
        then show ?thesis using gv unfolding old(5)[OF lt] stG fmG by blast
      qed
    qed
    show "type_at_path genv ty p = Some (FM_Typing fm' ! a)
        \<and> (\<exists>v0. get_value_at_path v0 p = Inr (IS_Store st' ! a)
             \<and> ((\<exists>c < a. FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                         \<and> rr = FM_Regions fm' ! c \<and> ty = FM_Typing fm' ! c \<and> v0 = IS_Store st' ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st') g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> rr = FM_GRegion fm' g)))"
      unfolding old(2)[OF lt] using tp ex' by blast
  qed

  (* The variables. *)
  have foot_le: "FM_Foot fm \<subseteq> FM_Foot fm'" unfolding fmF by (rule sub)
  have vars': "vars_rel cg' fm' st' ms"
    unfolding vars_rel_def
  proof (intro allI impI conjI)
    fix y rp assume lk: "fmlookup (CG_Vars cg') y = Some rp"
    show "\<exists>loc. var_loc st' y = Some loc \<and> rep_at fm' (IS_TyArgs st') ms rp (loc_root fm' loc)"
    proof (cases "y = x")
      case True
      have rp: "rp = rep" using lk unfolding cgV True by simp
      have vl: "var_loc st' y = Some (CL_Cell ?n [])" unfolding vloc True by simp
      have root: "loc_root fm' (CL_Cell ?n []) = (r, ty', [])" by (simp add: cell_loc_def new)
      have "rep_at fm' (IS_TyArgs st) ms rep (r, ty', [])"
        by (rule rep_at_foot_mono[THEN conjunct1, rule_format, OF _ ra]) (simp add: fmF)
      then have "rep_at fm' (IS_TyArgs st') ms rp (loc_root fm' (CL_Cell ?n []))"
        unfolding stA rp root .
      with vl show ?thesis by blast
    next
      case False
      have lk0: "fmlookup (CG_Vars cg) y = Some rp" using lk False unfolding cgV by simp
      from fr_vars[OF fr] lk0 obtain loc where vl: "var_loc st y = Some loc"
        and ra0: "rep_at fm (IS_TyArgs st) ms rp (loc_root fm loc)"
        unfolding vars_rel_def by blast
      have vl': "var_loc st' y = Some loc" unfolding vloc using vl False by simp
      have root: "loc_root fm' loc = loc_root fm loc"
      proof (cases loc)
        case (CL_Cell a path)
        have "a < ?n" by (rule var_loc_cell_bound[OF fr_matches[OF fr] vl[unfolded CL_Cell]])
        then show ?thesis unfolding CL_Cell by (simp add: cloc)
      next
        case (CL_Global g)
        show ?thesis unfolding CL_Global by (simp add: fmG)
      qed
      have "rep_at fm' (IS_TyArgs st) ms rp (loc_root fm loc)"
        by (rule rep_at_foot_mono[THEN conjunct1, rule_format, OF foot_le ra0])
      then have "rep_at fm' (IS_TyArgs st') ms rp (loc_root fm' loc)"
        unfolding stA root .
      with vl' show ?thesis by blast
    qed
  next
    fix y rp sty
    assume lk: "fmlookup (CG_Vars cg') y = Some rp"
      and tl: "tyenv_lookup_var (CG_TyEnv cg') y = Some sty"
    show "rep_kind_ok sty rp"
    proof (cases "y = x")
      case True
      have rp: "rp = rep" using lk unfolding cgV True by simp
      have sty: "sty = ty1" using tl lkx unfolding True by simp
      show ?thesis unfolding rp sty by (rule rk)
    next
      case False
      have lk0: "fmlookup (CG_Vars cg) y = Some rp" using lk False unfolding cgV by simp
      have tl0: "tyenv_lookup_var (CG_TyEnv cg) y = Some sty" using tl lko[OF False] by simp
      from fr_vars[OF fr] lk0 tl0 show ?thesis unfolding vars_rel_def by blast
    qed
  qed

  (* The size parameters. *)
  have sizes': "sizes_rel cg' fm' st' ms"
    unfolding sizes_rel_def
  proof (intro allI impI conjI)
    fix T assume "T |\<in>| TE_TypeVars (CG_TyEnv cg')"
    then have T: "T |\<in>| TE_TypeVars (CG_TyEnv cg)" unfolding tvs .
    from fr_sizes[OF fr] T
    have vh: "var_holds (FM_Foot fm) ms (size_param T) CTy_U64 (MV_U64 (int (asz st T)))"
      and bd: "asz st T \<le> fun_bound P m (FM_Fun fm) T"
      unfolding sizes_rel_def by blast+
    show "var_holds (FM_Foot fm') ms (size_param T) CTy_U64 (MV_U64 (int (asz st' T)))"
      unfolding fmF asz' by (rule var_holds_mono[OF vh sub])
    show "asz st' T \<le> fun_bound P m (FM_Fun fm') T" unfolding fmFun asz' by (rule bd)
  qed

  have funs': "funs_rel st'" by (rule funs_rel_cong[OF fr_funs[OF fr] stF])
  have gvars': "gvars_ok fm' ms" by (rule gvars_ok_cong[OF fr_gvars[OF fr] refl fmG])
  have hf': "FM_Heap fm' \<subseteq> FM_Foot fm'" unfolding fmH fmF using fr_heap_foot[OF fr] sub by blast
  have "frame_rel cg' fm' st' ms"
    unfolding frame_rel_def
    using wf' tables' notghost' matches'' mode' complete' math_free' world' fr_mem_wf[OF fr]
      store' globals' foot' owned' vars' sizes' ret' heap' alias' funs' gvars' hf'
    by (intro conjI)
  then show ?thesis unfolding fm'_def .
qed

(* The state of a Let body (and, in 6c, of a by-value parameter): Core
   binds x to a new const cell holding the value v1 of a term of type ty1;
   the generator binds x to a representation rep. The bound of the new cell
   is MM_Next: it reaches blocks that exist. *)
lemma frame_rel_bind_const:
  assumes fr: "frame_rel cg fm st ms"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost t1 = Some ty1"
    and vt: "value_has_type (CG_TyEnv cg) v1 (ity st ty1)"
    and sub: "FM_Foot fm \<subseteq> F" and below: "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and va: "val_at F ms (region_ptr r) (ity st ty1) v1"
    and ra: "rep_at (fm \<lparr> FM_Foot := F \<rparr>) (IS_TyArgs st) ms rep (r, ity st ty1, [])"
    and rk: "rep_kind_ok ty1 rep"
  shows "frame_rel (cg_bind_var cg (let_env (CG_TyEnv cg) x ty1) x rep)
           ((fm_push fm (ity st ty1) r (MM_Next (MS_Mem ms))) \<lparr> FM_Foot := F \<rparr>)
           (bind_const_local x v1 st) ms"
proof -
  let ?cg' = "cg_bind_var cg (let_env (CG_TyEnv cg) x ty1) x rep"
  let ?st' = "bind_const_local x v1 st"
  have cgE: "CG_TyEnv ?cg' = let_env (CG_TyEnv cg) x ty1" unfolding cg_bind_var_def by simp
  from va obtain bs where rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc (ity st ty1)) = Some bs"
    and reach1: "reach_blocks genv enc (MS_Mem ms) (ity st ty1) v1 bs \<subseteq> F"
    by (rule val_atE)
  have rbnd: "cell_reach genv enc (MS_Mem ms) (ity st ty1) v1 r \<subseteq> FM_Heap fm \<union> {..<MM_Next (MS_Mem ms)}"
    unfolding cell_reach_def region_bytes_def rd using reach1 below by auto
  have "frame_rel ?cg' ((fm_push fm (ity st ty1) r (MM_Next (MS_Mem ms))) \<lparr> FM_Foot := F, FM_Mut := FM_Mut fm \<rparr>) ?st' ms"
  proof (rule frame_rel_push[OF fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sub below va ra rk _ rbnd])
    show "CG_Vars ?cg' = fmupd x rep (CG_Vars cg)" unfolding cg_bind_var_def by simp
    show "tyenv_well_formed (CG_TyEnv ?cg')" unfolding cgE by (rule let_env_wf[OF fr_wf[OF fr] ty])
    show "same_tables (CG_TyEnv ?cg')" unfolding cgE same_tables_let by (rule fr_tables[OF fr])
    show "TE_FunctionGhost (CG_TyEnv ?cg') = NotGhost"
      unfolding cgE using fr_notghost_fun[OF fr] by (simp add: let_env_def)
    show "CG_Ret ?cg' = ret_kind (TE_ReturnType (CG_TyEnv ?cg'))"
      unfolding cgE using fr_ret[OF fr] by (simp add: let_env_def cg_bind_var_def)
    show "TE_TypeVars (CG_TyEnv ?cg') = TE_TypeVars (CG_TyEnv cg)" unfolding cgE by (simp add: let_env_def)
    show "tyenv_lookup_var (CG_TyEnv ?cg') x = Some ty1"
      unfolding cgE by (simp add: tyenv_lookup_var_def let_env_def)
    show "tyenv_lookup_var (CG_TyEnv ?cg') y = tyenv_lookup_var (CG_TyEnv cg) y" if "y \<noteq> x" for y
      unfolding cgE using that by (simp add: tyenv_lookup_var_def let_env_def split: option.splits)
    show "state_matches_env ?st' (CG_TyEnv ?cg') (FM_Typing fm @ [ity st ty1])"
      unfolding cgE by (rule let_env_state[OF fr_matches[OF fr] fr_wf[OF fr] ty vt])
    show "IS_Store ?st' = IS_Store st @ [v1]" "IS_Globals ?st' = IS_Globals st"
      "IS_TyArgs ?st' = IS_TyArgs st" "IS_World ?st' = IS_World st" "IS_Ghost ?st' = IS_Ghost st"
      by (simp_all add: Let_def)
    show "var_loc ?st' y = (if y = x then Some (CL_Cell (length (IS_Store st)) []) else var_loc st y)" for y
      by (rule var_loc_bind_const)
    show "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms)" by simp
    show "FM_Mut fm = FM_Mut fm \<or> (FM_Mut fm = insert (length (IS_Store st)) (FM_Mut fm)
                 \<and> is_complete_type (ity st ty1)
                 \<and> fst r \<notin> FM_Foot fm \<and> cell_reach genv enc (MS_Mem ms) (ity st ty1) v1 r = {}
                 \<and> val_owned genv enc (MS_Mem ms) (ity st ty1) v1
                      (the (region_bytes genv enc (MS_Mem ms) (ity st ty1) r)))" by simp
    show "IS_Functions ?st' = IS_Functions st" by (simp add: Let_def)
  qed
  moreover have "(fm_push fm (ity st ty1) r (MM_Next (MS_Mem ms))) \<lparr> FM_Foot := F, FM_Mut := FM_Mut fm \<rparr>
                 = (fm_push fm (ity st ty1) r (MM_Next (MS_Mem ms))) \<lparr> FM_Foot := F \<rparr>"
    by (simp add: fm_push_def)
  ultimately show ?thesis by simp
qed

lemma asz_bind_const [simp]: "asz (bind_const_local x v st) = asz st"
  by (simp add: asz_def Let_def)

lemma szok_bind_const [simp]: "szok (bind_const_local x v st) = szok st"
  unfolding szok_def asz_bind_const ..

lemma callok_bind_const [simp]: "callok (bind_const_local x v st) = callok st"
  unfolding callok_def asz_bind_const ..


end

end
