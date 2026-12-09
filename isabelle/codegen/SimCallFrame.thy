theory SimCallFrame
  imports SimCallCore
begin

(* ========================================================================== *)
(* Stage 6c: the relation at the entry of a function with any parameters      *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* SimCallEnter.thy builds the relation at the entry of a function all of
   whose parameters are by value. This theory does it for any parameters.
   A ref parameter is no cell: Core binds its name to the location that the
   argument resolved to (bind_ref), a cell of a caller with a path, and the
   parameter's variable holds a place of that location (the VR_Ptr clause of
   rep_at). The frame map does not change at such a step.

   The frame map of the callee has the targets of the ref parameters as
   FM_Wr and the paths that the caller needs back as FM_Keep. The relation
   reads neither (frame_rel_fields), so they are set once, before the first
   parameter. *)

context codegen_sim
begin

section \<open>The fields that the relation does not read\<close>

lemma frame_rel_fields:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
  shows "frame_rel cg (fm \<lparr> FM_StoreBase := sb, FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>) st ms"
proof -
  let ?fm = "fm \<lparr> FM_StoreBase := sb, FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>"
  have cl: "cell_loc ?fm a p = cell_loc fm a p" for a p by (simp add: cell_loc_def split: option.splits)
  have lr: "loc_root ?fm loc = loc_root fm loc" for loc by (cases loc) (simp_all add: cl)
  have ra: "rep_at ?fm tya ms rep loc" if "rep_at fm tya ms rep loc" for tya rep loc
    by (rule rep_at_foot_mono[THEN conjunct1, rule_format, OF _ that]) simp
  have vars: "vars_rel cg ?fm st ms"
    unfolding vars_rel_def
  proof (intro allI impI)
    fix x rep assume lk: "fmlookup (CG_Vars cg) x = Some rep"
    note V = fr_vars[OF fr, unfolded vars_rel_def, rule_format, OF lk]
    from V[THEN conjunct1] obtain loc where vl: "var_loc st x = Some loc"
      and r0: "rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)" by blast
    have "rep_at ?fm (IS_TyArgs st) ms rep (loc_root ?fm loc)" unfolding lr by (rule ra[OF r0])
    with vl V[THEN conjunct2]
    show "(\<exists>loc. var_loc st x = Some loc \<and> rep_at ?fm (IS_TyArgs st) ms rep (loc_root ?fm loc))
          \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep)"
      by blast
  qed
  show ?thesis
    unfolding frame_rel_def
  proof (intro conjI)
    show "tyenv_well_formed (CG_TyEnv cg)" by (rule fr_wf[OF fr])
    show "same_tables (CG_TyEnv cg)" by (rule fr_tables[OF fr])
    show "TE_FunctionGhost (CG_TyEnv cg) = NotGhost" by (rule fr_notghost_fun[OF fr])
    show "state_matches_env st (CG_TyEnv cg) (FM_Typing ?fm)" using fr_matches[OF fr] by simp
    show "IS_Ghost st = NotGhost" by (rule fr_mode[OF fr])
    show "typesubst_complete (IS_TyArgs st)" by (rule fr_tyargs_complete[OF fr])
    show "\<forall>ty \<in> fmran' (IS_TyArgs st). math_free ty" by (rule fr_tyargs_math_free[OF fr])
    show "IS_World st = MS_World ms" by (rule fr_world[OF fr])
    show "mem_wf (MS_Mem ms)" by (rule fr_mem_wf[OF fr])
    show "cells_rep ?fm st ms" using fr_cells[OF fr] by (simp add: cells_rep_def)
    show "globals_rep genv enc hmap (MS_Mem ms) (IS_Globals st) (FM_GRegion ?fm)" using fr_globals[OF fr] by simp
    show "foot_ok ?fm st ms" using fr_foot[OF fr] by (simp add: foot_ok_def)
    show "mut_owned ?fm st ms" using fr_owned[OF fr] by (simp add: mut_owned_def)
    show "vars_rel cg ?fm st ms" by (rule vars)
    show "sizes_rel cg ?fm st ms" using fr_sizes[OF fr] by (simp add: sizes_rel_def)
    show "CG_Ret cg = ret_kind (TE_ReturnType (CG_TyEnv cg))" by (rule fr_ret[OF fr])
    show "heap_ok ?fm st ms" using fr_heap[OF fr] by (simp add: heap_ok_def)
    show "alias_ok ?fm st" using fr_alias[OF fr] by (simp add: alias_ok_def)
    show "funs_rel st" by (rule fr_funs[OF fr])
    show "gvars_ok ?fm ms" by (rule gvars_ok_cong[OF fr_gvars[OF fr] refl]) simp
    show "FM_Heap ?fm \<subseteq> FM_Foot ?fm" using fr_heap_foot[OF fr] by simp
  qed
qed


section \<open>One ref parameter\<close>

(* The place of a location, read off the location of its cell. *)
lemma lv_place_cell_loc:
  fixes ms :: "'w MState"
  assumes "cell_loc fm adr path = (r, ty0, p)"
  shows "lv_place G fm ms adr path q = place_of G genv enc (MS_Mem ms) ty0 (region_ptr r) p q"
  using assms unfolding lv_place_def cell_ty_def cell_ptr_def cell_pfx_def cell_loc_def
  by (auto split: option.splits)

(* Core binds the k-th parameter, a ref parameter, to the location (adr,
   path) that the argument resolved to. The path leads to the parameter's
   type at the callee's type arguments, and the parameter's variable holds a
   place of the location. *)
lemma frame_rel_param_ref:
  fixes stk :: "'w InterpState" and ms0 :: "'w MState"
  assumes fr: "frame_rel (par_cg f cf info k) fmk stk ms0"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and k: "k < length (FI_TmArgs info)" and kth: "FI_TmArgs info ! k = (pty, Ref, gh)"
    and adr: "adr < length (IS_Store stk)"
    and tp: "type_at_path genv (FM_Typing fmk ! adr) path = Some (ity stk pty)"
    and vh: "var_holds (FM_Foot fmk) ms0 (CF_Args cf ! k) CTy_CharPtr (MV_Ptr q)"
    and lp: "lv_place (FM_Foot fmk) fmk ms0 adr path q"
  shows "frame_rel (par_cg f cf info (Suc k)) fmk (bind_ref (CF_Args cf ! k) (adr, path) stk) ms0"
proof -
  let ?x = "CF_Args cf ! k"
  let ?ck = "par_cg f cf info k" and ?cS = "par_cg f cf info (Suc k)"
  let ?ek = "partial_body_env_for genv (CF_Args cf) info k"
  let ?eS = "partial_body_env_for genv (CF_Args cf) info (Suc k)"
  define st' where "st' = bind_ref ?x (adr, path) stk"
  have kn: "k < length (CF_Args cf)" using k len by simp
  have ng: "FI_Ghost info = NotGhost" by (rule fun_info_exec(1)[OF info])
  have step: "?eS = ?ek \<lparr> TE_LocalVars := fmupd ?x pty (TE_LocalVars ?ek),
                          TE_ConstLocals := fminus (TE_ConstLocals ?ek) {|?x|} \<rparr>"
    using partial_body_env_for_step[OF k kn kth refl dist, of genv] by simp
  have sS: "IS_Store st' = IS_Store stk" and sG: "IS_Globals st' = IS_Globals stk"
    and sA: "IS_TyArgs st' = IS_TyArgs stk" and sW: "IS_World st' = IS_World stk"
    and sGh: "IS_Ghost st' = IS_Ghost stk" and sF: "IS_Functions st' = IS_Functions stk"
    by (simp_all add: st'_def)
  have vloc: "\<And>y. var_loc st' y = (if y = ?x then Some (CL_Cell adr path) else var_loc stk y)"
    unfolding st'_def by (rule var_loc_bind_ref)
  have tp': "type_at_path ?ek (FM_Typing fmk ! adr) path = Some (apply_subst (IS_TyArgs stk) pty)"
    using tp type_at_path_cong_env[of ?ek genv] by (simp add: partial_body_env_for_fields)
  have matches': "state_matches_env st' ?eS (FM_Typing fmk)"
  proof (rule state_matches_env_add_ref[OF _ adr tp' _ step])
    show "state_matches_env stk ?ek (FM_Typing fmk)" using fr_matches[OF fr] by simp
    show "st' = stk \<lparr> IS_Locals := fmdrop ?x (IS_Locals stk), IS_Refs := fmupd ?x (adr, path) (IS_Refs stk),
                      IS_ConstLocals := fminus (IS_ConstLocals stk) {|?x|} \<rparr>"
      by (simp add: st'_def)
  qed
  have cgV: "CG_Vars ?cS = fmupd ?x (param_rep ?x pty Ref) (CG_Vars ?ck)"
    by (rule par_cg_vars_Suc[OF k len kth])
  have rep: "param_rep ?x pty Ref = VR_Ptr ?x" by (simp add: param_rep_def param_by_ptr_def)
  have lkx: "tyenv_lookup_var ?eS ?x = Some pty" by (simp add: step tyenv_lookup_var_def)
  have lko: "tyenv_lookup_var ?eS y = tyenv_lookup_var ?ek y" if "y \<noteq> ?x" for y
    using that by (simp add: step tyenv_lookup_var_def cong: option.case_cong)
  have vars: "vars_rel ?cS fmk st' ms0"
    unfolding vars_rel_def
  proof (intro allI impI)
    fix y rep0 assume lk: "fmlookup (CG_Vars ?cS) y = Some rep0"
    show "(\<exists>loc. var_loc st' y = Some loc \<and> rep_at fmk (IS_TyArgs st') ms0 rep0 (loc_root fmk loc))
          \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv ?cS) y = Some sty \<longrightarrow> rep_kind_ok sty rep0)"
    proof (cases "y = ?x")
      case True
      with lk cgV rep have r0: "rep0 = VR_Ptr ?x" by simp
      obtain r ty0 p where cl: "cell_loc fmk adr path = (r, ty0, p)" by (rule prod_cases3)
      have po: "place_of (FM_Foot fmk) genv enc (MS_Mem ms0) ty0 (region_ptr r) p q"
        using lp unfolding lv_place_cell_loc[OF cl] .
      have "rep_at fmk (IS_TyArgs st') ms0 (VR_Ptr ?x) (loc_root fmk (CL_Cell adr path))"
        using vh po by (auto simp: cl)
      then show ?thesis unfolding True r0 using vloc by simp
    next
      case False
      with lk cgV have lk0: "fmlookup (CG_Vars ?ck) y = Some rep0" by simp
      note V0 = fr_vars[OF fr, unfolded vars_rel_def, rule_format, OF lk0]
      from V0[THEN conjunct1] obtain loc where vl: "var_loc stk y = Some loc"
        and ra0: "rep_at fmk (IS_TyArgs stk) ms0 rep0 (loc_root fmk loc)" by blast
      have "var_loc st' y = Some loc" using vloc False vl by simp
      moreover have "\<forall>sty. tyenv_lookup_var (CG_TyEnv ?cS) y = Some sty \<longrightarrow> rep_kind_ok sty rep0"
        using V0[THEN conjunct2] lko[OF False] by simp
      ultimately show ?thesis using ra0 unfolding sA by blast
    qed
  qed
  have asz_eq: "asz st' = asz stk" by (simp add: asz_def sA)
  have sizes: "sizes_rel ?cS fmk st' ms0"
    using fr_sizes[OF fr] unfolding sizes_rel_def asz_eq by (simp add: par_env_tvs)
  have "frame_rel ?cS fmk st' ms0"
    unfolding frame_rel_def
  proof (intro conjI)
    show "tyenv_well_formed (CG_TyEnv ?cS)" by (simp add: par_env_wf[OF info len dist])
    show "same_tables (CG_TyEnv ?cS)" by (simp add: par_env_tables)
    show "TE_FunctionGhost (CG_TyEnv ?cS) = NotGhost" by (simp add: par_env_ghost ng)
    show "state_matches_env st' (CG_TyEnv ?cS) (FM_Typing fmk)" using matches' by simp
    show "IS_Ghost st' = NotGhost" unfolding sGh by (rule fr_mode[OF fr])
    show "typesubst_complete (IS_TyArgs st')" unfolding sA by (rule fr_tyargs_complete[OF fr])
    show "\<forall>ty \<in> fmran' (IS_TyArgs st'). math_free ty" unfolding sA by (rule fr_tyargs_math_free[OF fr])
    show "IS_World st' = MS_World ms0" unfolding sW by (rule fr_world[OF fr])
    show "mem_wf (MS_Mem ms0)" by (rule fr_mem_wf[OF fr])
    show "cells_rep fmk st' ms0" using fr_cells[OF fr] by (simp add: cells_rep_def sS)
    show "globals_rep genv enc hmap (MS_Mem ms0) (IS_Globals st') (FM_GRegion fmk)"
      unfolding sG by (rule fr_globals[OF fr])
    show "foot_ok fmk st' ms0" using fr_foot[OF fr] by (simp add: foot_ok_def sS sG)
    show "mut_owned fmk st' ms0" using fr_owned[OF fr] by (simp add: mut_owned_def sS sG)
    show "vars_rel ?cS fmk st' ms0" by (rule vars)
    show "sizes_rel ?cS fmk st' ms0" by (rule sizes)
    show "CG_Ret ?cS = ret_kind (TE_ReturnType (CG_TyEnv ?cS))" by (simp add: par_env_ret)
    show "heap_ok fmk st' ms0" using fr_heap[OF fr] by (simp add: heap_ok_def sS sG)
    show "alias_ok fmk st'" using fr_alias[OF fr] by (simp add: alias_ok_def sS sG)
    show "funs_rel st'" by (rule funs_rel_cong[OF fr_funs[OF fr] sF])
    show "gvars_ok fmk ms0" by (rule fr_gvars[OF fr])
    show "FM_Heap fmk \<subseteq> FM_Foot fmk" by (rule fr_heap_foot[OF fr])
  qed
  then show ?thesis unfolding st'_def .
qed


section \<open>All the parameters\<close>

(* What is the same in the frame map and the Core state after k parameters
   as in the frame map fm0 and the cleared state st0 that the entry starts
   from: the fields of the frame map other than the cells; the cells that
   existed, in the store and in the frame map; every local is const and in a
   new cell; every reference is one of the first k parameters, a ref
   parameter, at the location that its argument resolved to. *)
definition parg_inv :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> (string \<times> VarOrRef \<times> GhostOrNot) list
                        \<Rightarrow> (InterpError + nat \<times> LValuePath list) list
                        \<Rightarrow> nat \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "parg_inv fm0 st0 ifargs rrs k fmk stk \<longleftrightarrow>
     FM_Fun fmk = FM_Fun fm0 \<and> FM_Foot fmk = FM_Foot fm0 \<and> FM_Mut fmk = FM_Mut fm0
     \<and> FM_Heap fmk = FM_Heap fm0 \<and> FM_Base fmk = FM_Base fm0 \<and> FM_StoreBase fmk = FM_StoreBase fm0
     \<and> FM_Ret fmk = FM_Ret fm0 \<and> FM_Wr fmk = FM_Wr fm0 \<and> FM_GRegion fmk = FM_GRegion fm0
     \<and> FM_Keep fmk = FM_Keep fm0
     \<and> IS_TyArgs stk = IS_TyArgs st0
     \<and> length (IS_Store stk) = length (IS_Store st0) + card {i. i < k \<and> fst (snd (ifargs ! i)) = Var}
     \<and> (\<forall>a < length (IS_Store st0).
           IS_Store stk ! a = IS_Store st0 ! a \<and> FM_Typing fmk ! a = FM_Typing fm0 ! a
           \<and> FM_Regions fmk ! a = FM_Regions fm0 ! a \<and> FM_Bound fmk ! a = FM_Bound fm0 ! a
           \<and> FM_Alias fmk a = FM_Alias fm0 a)
     \<and> (\<forall>x a. fmlookup (IS_Locals stk) x = Some a \<longrightarrow> x |\<in>| IS_ConstLocals stk \<and> length (IS_Store st0) \<le> a)
     \<and> (\<forall>x ap. fmlookup (IS_Refs stk) x = Some ap \<longrightarrow>
           x |\<notin>| IS_ConstLocals stk
           \<and> (\<exists>i < k. fst (ifargs ! i) = x \<and> fst (snd (ifargs ! i)) = Ref \<and> rrs ! i = Inr ap))"

lemma parg_inv_0: "IS_Refs st0 = fmempty \<Longrightarrow> IS_Locals st0 = fmempty \<Longrightarrow> parg_inv fm0 st0 ifargs rrs 0 fm0 st0"
  unfolding parg_inv_def by simp

lemma parg_invD:
  assumes "parg_inv fm0 st0 ifargs rrs k fmk stk"
  shows pg_fun: "FM_Fun fmk = FM_Fun fm0" and pg_foot: "FM_Foot fmk = FM_Foot fm0"
    and pg_mut: "FM_Mut fmk = FM_Mut fm0" and pg_heap: "FM_Heap fmk = FM_Heap fm0"
    and pg_base: "FM_Base fmk = FM_Base fm0" and pg_store_base: "FM_StoreBase fmk = FM_StoreBase fm0"
    and pg_ret: "FM_Ret fmk = FM_Ret fm0" and pg_wr: "FM_Wr fmk = FM_Wr fm0"
    and pg_gregion: "FM_GRegion fmk = FM_GRegion fm0" and pg_keep: "FM_Keep fmk = FM_Keep fm0"
    and pg_tyargs: "IS_TyArgs stk = IS_TyArgs st0"
    and pg_len: "length (IS_Store stk) = length (IS_Store st0) + card {i. i < k \<and> fst (snd (ifargs ! i)) = Var}"
    and pg_old: "\<And>a. a < length (IS_Store st0) \<Longrightarrow>
           IS_Store stk ! a = IS_Store st0 ! a \<and> FM_Typing fmk ! a = FM_Typing fm0 ! a
           \<and> FM_Regions fmk ! a = FM_Regions fm0 ! a \<and> FM_Bound fmk ! a = FM_Bound fm0 ! a
           \<and> FM_Alias fmk a = FM_Alias fm0 a"
    and pg_locals: "\<And>x a. fmlookup (IS_Locals stk) x = Some a \<Longrightarrow> x |\<in>| IS_ConstLocals stk \<and> length (IS_Store st0) \<le> a"
    and pg_refs: "\<And>x ap. fmlookup (IS_Refs stk) x = Some ap \<Longrightarrow>
           x |\<notin>| IS_ConstLocals stk
           \<and> (\<exists>i < k. fst (ifargs ! i) = x \<and> fst (snd (ifargs ! i)) = Ref \<and> rrs ! i = Inr ap)"
  using assms unfolding parg_inv_def by blast+

(* The location of a cell that existed is the same after k parameters. *)
lemma parg_cell_loc:
  assumes "parg_inv fm0 st0 ifargs rrs k fmk stk" and "a < length (IS_Store st0)"
  shows "cell_loc fmk a p = cell_loc fm0 a p"
  using pg_old[OF assms] unfolding cell_loc_def by (simp split: option.splits)

lemma parg_lv_place:
  fixes ms :: "'w MState"
  assumes "parg_inv fm0 st0 ifargs rrs k fmk stk" and "a < length (IS_Store st0)"
  shows "lv_place G fmk ms a p q = lv_place G fm0 ms a p q"
  unfolding lv_place_def cell_ty_def cell_ptr_def cell_pfx_def parg_cell_loc[OF assms] ..

(* The cells that the parameters made: each is the cell of a by-value
   parameter, no alias cell, with the value, type and region that the
   argument's hypothesis (NC, a parameter of frame_rel_pargs) describes. *)
definition pcells :: "(nat \<Rightarrow> CoreValue \<Rightarrow> CoreType \<Rightarrow> Region \<Rightarrow> bool) \<Rightarrow> 'w InterpState
                      \<Rightarrow> (string \<times> VarOrRef \<times> GhostOrNot) list \<Rightarrow> nat \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "pcells NC st0 ifargs k fmk stk \<longleftrightarrow>
     (\<forall>c. length (IS_Store st0) \<le> c \<longrightarrow> c < length (IS_Store stk) \<longrightarrow>
        FM_Alias fmk c = None
        \<and> (\<exists>i < k. fst (snd (ifargs ! i)) = Var
               \<and> NC i (IS_Store stk ! c) (FM_Typing fmk ! c) (FM_Regions fmk ! c)))"

lemma pcells_0: "pcells NC st0 ifargs 0 fm0 st0"
  unfolding pcells_def by simp

lemma pcellsD:
  assumes "pcells NC st0 ifargs k fmk stk" and "length (IS_Store st0) \<le> c" and "c < length (IS_Store stk)"
  shows "FM_Alias fmk c = None"
    and "\<exists>i < k. fst (snd (ifargs ! i)) = Var \<and> NC i (IS_Store stk ! c) (FM_Typing fmk ! c) (FM_Regions fmk ! c)"
  using assms unfolding pcells_def by blast+

lemma card_Var_Suc:
  "card {i. i < Suc k \<and> fst (snd (ifargs ! i)) = Var}
   = card {i. i < k \<and> fst (snd (ifargs ! i)) = Var} + (if fst (snd (ifargs ! k)) = Var then 1 else 0)"
proof -
  have fin: "finite {i. i < k \<and> fst (snd (ifargs ! i)) = Var}" by simp
  have "{i. i < Suc k \<and> fst (snd (ifargs ! i)) = Var}
        = (if fst (snd (ifargs ! k)) = Var then insert k {i. i < k \<and> fst (snd (ifargs ! i)) = Var}
           else {i. i < k \<and> fst (snd (ifargs ! i)) = Var})"
    by (auto simp: less_Suc_eq)
  then show ?thesis using fin by simp
qed

(* The fold of process_one_arg over the arguments. A by-value argument i has
   a value, typed at the parameter's type under the callee's type arguments
   tya, represented at a region r that the parameter's variable denotes, and
   reaching only heap blocks and blocks below bnd (as in frame_rel_params).
   A ref argument resolved to a location in a cell that existed, whose path
   leads to the parameter's type, and the parameter's variable holds a place
   of it. *)
lemma frame_rel_pargs:
  fixes stn :: "'w InterpState" and ms0 :: "'w MState"
  assumes info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and n: "n = length (FI_TmArgs info)"
    and la: "length ifargs = n" and names: "map fst ifargs = CF_Args cf"
    and lr: "length rrs = n" and lv: "length vrs = n"
    and vor: "\<forall>i < n. fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and argv: "\<forall>i < n. fst (snd (FI_TmArgs info ! i)) = Var \<longrightarrow> (\<exists>v r. vrs ! i = Inr v
                 \<and> value_has_type genv v (apply_subst tya (fst (FI_TmArgs info ! i)))
                 \<and> val_at (FM_Foot fm0) ms0 (region_ptr r) (apply_subst tya (fst (FI_TmArgs info ! i))) v
                 \<and> rep_at fm0 tya ms0 (param_rep (CF_Args cf ! i) (fst (FI_TmArgs info ! i)) Var)
                      (r, apply_subst tya (fst (FI_TmArgs info ! i)), [])
                 \<and> cell_reach genv enc (MS_Mem ms0) (apply_subst tya (fst (FI_TmArgs info ! i))) v r
                    \<subseteq> FM_Heap fm0 \<union> {..<bnd}
                 \<and> NC i v (apply_subst tya (fst (FI_TmArgs info ! i))) r)"
    and argr: "\<forall>i < n. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>adr path q w. rrs ! i = Inr (adr, path)
                 \<and> vrs ! i = Inr w \<and> adr < length (IS_Store st0)
                 \<and> type_at_path genv (FM_Typing fm0 ! adr) path = Some (apply_subst tya (fst (FI_TmArgs info ! i)))
                 \<and> var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i) CTy_CharPtr (MV_Ptr q)
                 \<and> lv_place (FM_Foot fm0) fm0 ms0 adr path q)"
    and bnd: "bnd \<le> MM_Next (MS_Mem ms0)"
    and tya: "IS_TyArgs st0 = tya"
    and k: "k \<le> n" and fr: "frame_rel (par_cg f cf info k) fmk stk ms0"
    and inv: "parg_inv fm0 st0 ifargs rrs k fmk stk"
    and fold: "fold process_one_arg (drop k (zip ifargs (zip rrs vrs))) (Inr stk) = Inr stn"
    and pc: "pcells NC st0 ifargs k fmk stk"
  shows "\<exists>fmn. frame_rel (par_cg f cf info n) fmn stn ms0 \<and> parg_inv fm0 st0 ifargs rrs n fmn stn
           \<and> pcells NC st0 ifargs n fmn stn"
  using k fr inv fold pc
proof (induction "n - k" arbitrary: k fmk stk)
  case 0
  then have kn: "k = n" by simp
  have "drop k (zip ifargs (zip rrs vrs)) = []" unfolding kn using la lr lv by simp
  with "0.prems"(4) have "stk = stn" by simp
  with "0.prems"(2,3,5) show ?case unfolding kn by blast
next
  case (Suc j)
  let ?tuples = "zip ifargs (zip rrs vrs)"
  let ?x = "CF_Args cf ! k"
  from Suc.hyps(2) have kn: "k < n" by simp
  note frk = Suc.prems(2) and invk = Suc.prems(3) and pck = Suc.prems(5)
  note pg = parg_invD[OF invk]
  have lt: "length ?tuples = n" using la lr lv by simp
  have dr: "drop k ?tuples = (ifargs ! k, rrs ! k, vrs ! k) # drop (Suc k) ?tuples"
    using Cons_nth_drop_Suc[of k ?tuples, symmetric] kn lt la lr lv by simp
  obtain x pv g where ik: "ifargs ! k = (x, pv, g)" by (rule prod_cases3)
  have x: "x = ?x"
  proof -
    have "map fst ifargs ! k = fst (ifargs ! k)" using kn la by simp
    then show ?thesis unfolding names ik by simp
  qed
  obtain pty pv' gh where kth0: "FI_TmArgs info ! k = (pty, pv', gh)" by (rule prod_cases3)
  have pv: "pv' = pv" using vor[rule_format, OF kn] ik kth0 by simp
  note kth = kth0[unfolded pv]
  have ta: "IS_TyArgs stk = tya" using pg(11) tya by simp
  have kl: "k < length (FI_TmArgs info)" using kn n by simp
  have lenT: "length (FM_Typing fmk) = length (IS_Store stk)" by (rule cells_rep_typing[OF fr_cells[OF frk]])
  have le0: "length (IS_Store st0) \<le> length (IS_Store stk)" using pg(12) by simp
  have "j = n - Suc k" using Suc.hyps(2) by simp
  note IH = Suc.hyps(1)[OF this]
  show ?case
  proof (cases pv)
    case Var
    from argv[rule_format, OF kn] kth Var obtain v r where vk: "vrs ! k = Inr v"
      and vt: "value_has_type genv v (apply_subst tya pty)"
      and va: "val_at (FM_Foot fm0) ms0 (region_ptr r) (apply_subst tya pty) v"
      and ra: "rep_at fm0 tya ms0 (param_rep ?x pty Var) (r, apply_subst tya pty, [])"
      and rb: "cell_reach genv enc (MS_Mem ms0) (apply_subst tya pty) v r \<subseteq> FM_Heap fm0 \<union> {..<bnd}"
      and nc: "NC k v (apply_subst tya pty) r"
      by auto
    let ?st' = "bind_const_local ?x v stk"
    let ?fm' = "fm_push fmk (ity stk pty) r bnd"
    have step: "process_one_arg (ifargs ! k, rrs ! k, vrs ! k) (Inr stk) = Inr ?st'"
      unfolding ik Var vk x by simp
    have fold': "fold process_one_arg (drop (Suc k) ?tuples) (Inr ?st') = Inr stn"
      using Suc.prems(4) unfolding dr by (simp add: step)
    have ra': "rep_at fmk (IS_TyArgs stk) ms0 (param_rep ?x pty Var) (r, ity stk pty, [])"
      unfolding ta
      by (rule rep_at_foot_mono[THEN conjunct1, rule_format, OF _ ra]) (simp add: pg(2))
    have fr': "frame_rel (par_cg f cf info (Suc k)) ?fm' ?st' ms0"
      by (rule frame_rel_param[OF frk info len dist kl kth[unfolded Var]])
         (use vt va ra' bnd rb in \<open>simp_all add: ta pg(2) pg(4)\<close>)
    have cd: "card {i. i < Suc k \<and> fst (snd (ifargs ! i)) = Var}
              = card {i. i < k \<and> fst (snd (ifargs ! i)) = Var} + 1"
      unfolding card_Var_Suc by (simp add: ik Var)
    have inv': "parg_inv fm0 st0 ifargs rrs (Suc k) ?fm' ?st'"
      unfolding parg_inv_def
    proof (intro conjI allI impI)
      fix a assume a: "a < length (IS_Store st0)"
      then have ak: "a < length (IS_Store stk)" using le0 by simp
      from pg(13)[OF a] ak lenT cells_rep_regions[OF fr_cells[OF frk]] cells_rep_bound[OF fr_cells[OF frk]]
      show "IS_Store ?st' ! a = IS_Store st0 ! a" and "FM_Typing ?fm' ! a = FM_Typing fm0 ! a"
        and "FM_Regions ?fm' ! a = FM_Regions fm0 ! a" and "FM_Bound ?fm' ! a = FM_Bound fm0 ! a"
        and "FM_Alias ?fm' a = FM_Alias fm0 a"
        by (simp_all add: Let_def nth_append)
    next
      fix y a assume lk: "fmlookup (IS_Locals ?st') y = Some a"
      show "y |\<in>| IS_ConstLocals ?st'" and "length (IS_Store st0) \<le> a"
        using lk pg(14)[of y a] le0 by (auto simp: Let_def split: if_splits)
    next
      fix y ap assume lk: "fmlookup (IS_Refs ?st') y = Some ap"
      then have ne: "y \<noteq> ?x" and lk0: "fmlookup (IS_Refs stk) y = Some ap"
        by (auto simp: Let_def split: if_splits)
      from pg(15)[OF lk0] ne show "y |\<notin>| IS_ConstLocals ?st'" by (simp add: Let_def)
      from pg(15)[OF lk0] show "\<exists>i < Suc k. fst (ifargs ! i) = y \<and> fst (snd (ifargs ! i)) = Ref \<and> rrs ! i = Inr ap"
        using less_SucI by blast
    qed (use pg in \<open>simp_all add: Let_def cd\<close>)
    have lenR: "length (FM_Regions fmk) = length (IS_Store stk)" by (rule cells_rep_regions[OF fr_cells[OF frk]])
    have pc': "pcells NC st0 ifargs (Suc k) ?fm' ?st'"
      unfolding pcells_def
    proof (intro allI impI)
      fix c assume c0: "length (IS_Store st0) \<le> c" and c1: "c < length (IS_Store ?st')"
      show "FM_Alias ?fm' c = None
            \<and> (\<exists>i < Suc k. fst (snd (ifargs ! i)) = Var
                   \<and> NC i (IS_Store ?st' ! c) (FM_Typing ?fm' ! c) (FM_Regions ?fm' ! c))"
      proof (cases "c < length (IS_Store stk)")
        case True
        note P = pcellsD[OF pck c0 True]
        from P(2) obtain i where i: "i < k" and iv: "fst (snd (ifargs ! i)) = Var"
          and nci: "NC i (IS_Store stk ! c) (FM_Typing fmk ! c) (FM_Regions fmk ! c)" by blast
        have "NC i (IS_Store ?st' ! c) (FM_Typing ?fm' ! c) (FM_Regions ?fm' ! c)"
          using nci True lenT lenR by (simp add: Let_def nth_append)
        moreover have "FM_Alias ?fm' c = None" using P(1) by simp
        ultimately show ?thesis using i iv less_SucI by blast
      next
        case False
        with c1 have ceq: "c = length (IS_Store stk)" by (simp add: Let_def)
        have e1: "(FM_Typing fmk @ [t]) ! length (IS_Store stk) = t" for t
          unfolding lenT[symmetric] by simp
        have e2: "(FM_Regions fmk @ [t]) ! length (IS_Store stk) = t" for t
          unfolding lenR[symmetric] by simp
        have "NC k (IS_Store ?st' ! c) (FM_Typing ?fm' ! c) (FM_Regions ?fm' ! c)"
          using nc unfolding ceq by (simp add: Let_def ta e1 e2)
        moreover have "FM_Alias ?fm' c = None" unfolding ceq using lenT by simp
        moreover have "fst (snd (ifargs ! k)) = Var" by (simp add: ik Var)
        ultimately show ?thesis by blast
      qed
    qed
    from IH[OF _ fr' inv' fold' pc'] kn show ?thesis by simp
  next
    case Ref
    from argr[rule_format, OF kn] kth Ref obtain adr path q w where rk: "rrs ! k = Inr (adr, path)"
      and vk: "vrs ! k = Inr w" and a0: "adr < length (IS_Store st0)"
      and tp: "type_at_path genv (FM_Typing fm0 ! adr) path = Some (apply_subst tya pty)"
      and vh: "var_holds (FM_Foot fm0) ms0 ?x CTy_CharPtr (MV_Ptr q)"
      and lp: "lv_place (FM_Foot fm0) fm0 ms0 adr path q"
      by auto
    let ?st' = "bind_ref ?x (adr, path) stk"
    have step: "process_one_arg (ifargs ! k, rrs ! k, vrs ! k) (Inr stk) = Inr ?st'"
      unfolding ik Ref vk rk x by simp
    have fold': "fold process_one_arg (drop (Suc k) ?tuples) (Inr ?st') = Inr stn"
      using Suc.prems(4) unfolding dr by (simp add: step)
    have ak: "adr < length (IS_Store stk)" using a0 le0 by simp
    have tp': "type_at_path genv (FM_Typing fmk ! adr) path = Some (ity stk pty)"
      using tp pg(13)[OF a0] by (simp add: ta)
    have vh': "var_holds (FM_Foot fmk) ms0 ?x CTy_CharPtr (MV_Ptr q)" using vh by (simp add: pg(2))
    have lp': "lv_place (FM_Foot fmk) fmk ms0 adr path q"
      unfolding parg_lv_place[OF invk a0] pg(2) by (rule lp)
    have fr': "frame_rel (par_cg f cf info (Suc k)) fmk ?st' ms0"
      by (rule frame_rel_param_ref[OF frk info len dist kl kth[unfolded Ref] ak tp' vh' lp'])
    have cd: "card {i. i < Suc k \<and> fst (snd (ifargs ! i)) = Var}
              = card {i. i < k \<and> fst (snd (ifargs ! i)) = Var}"
      unfolding card_Var_Suc by (simp add: ik Ref)
    have inv': "parg_inv fm0 st0 ifargs rrs (Suc k) fmk ?st'"
      unfolding parg_inv_def
    proof (intro conjI allI impI)
      fix a assume a: "a < length (IS_Store st0)"
      from pg(13)[OF a]
      show "IS_Store ?st' ! a = IS_Store st0 ! a" and "FM_Typing fmk ! a = FM_Typing fm0 ! a"
        and "FM_Regions fmk ! a = FM_Regions fm0 ! a" and "FM_Bound fmk ! a = FM_Bound fm0 ! a"
        and "FM_Alias fmk a = FM_Alias fm0 a"
        by simp_all
    next
      fix y a assume lk: "fmlookup (IS_Locals ?st') y = Some a"
      then have ne: "y \<noteq> ?x" and lk0: "fmlookup (IS_Locals stk) y = Some a" by (auto split: if_splits)
      from pg(14)[OF lk0] ne show "y |\<in>| IS_ConstLocals ?st'" and "length (IS_Store st0) \<le> a" by simp_all
    next
      fix y ap assume lk: "fmlookup (IS_Refs ?st') y = Some ap"
      show "y |\<notin>| IS_ConstLocals ?st'"
      proof (cases "y = ?x")
        case True
        then show ?thesis by simp
      next
        case False
        with lk have "fmlookup (IS_Refs stk) y = Some ap" by simp
        from pg(15)[OF this] False show ?thesis by simp
      qed
      show "\<exists>i < Suc k. fst (ifargs ! i) = y \<and> fst (snd (ifargs ! i)) = Ref \<and> rrs ! i = Inr ap"
      proof (cases "y = ?x")
        case True
        with lk have "ap = (adr, path)" by simp
        then show ?thesis using True ik x Ref rk by (intro exI[of _ k]) simp
      next
        case False
        with lk have "fmlookup (IS_Refs stk) y = Some ap" by simp
        from pg(15)[OF this] show ?thesis using less_SucI by blast
      qed
    qed (use pg in \<open>simp_all add: cd\<close>)
    have pc': "pcells NC st0 ifargs (Suc k) fmk ?st'"
      unfolding pcells_def
    proof (intro allI impI)
      fix c assume c0: "length (IS_Store st0) \<le> c" and c1: "c < length (IS_Store ?st')"
      from c1 have c1': "c < length (IS_Store stk)" by simp
      note P = pcellsD[OF pck c0 c1']
      from P(2) obtain i where i: "i < k" and iv: "fst (snd (ifargs ! i)) = Var"
        and nci: "NC i (IS_Store stk ! c) (FM_Typing fmk ! c) (FM_Regions fmk ! c)" by blast
      have "NC i (IS_Store ?st' ! c) (FM_Typing fmk ! c) (FM_Regions fmk ! c)" using nci by simp
      then show "FM_Alias fmk c = None
            \<and> (\<exists>i < Suc k. fst (snd (ifargs ! i)) = Var
                   \<and> NC i (IS_Store ?st' ! c) (FM_Typing fmk ! c) (FM_Regions fmk ! c))"
        using P(1) i iv less_SucI by blast
    qed
    from IH[OF _ fr' inv' fold' pc'] kn show ?thesis by simp
  qed
qed

end

end
