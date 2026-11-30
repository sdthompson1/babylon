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


context codegen_sim
begin
section \<open>Interface: binding a const local\<close>

(* The state of a Let body (and, in 6c, of a by-value parameter): Core
   binds x to a new const cell holding the value v1 of a term of type ty1;
   the generator binds x to a representation rep. The new cell gets the
   region r, which may lie anywhere: in the block of a new scalar variable,
   or at the place of the right-hand side, for an aggregate. The footprint
   grows to F, which has the region and what the value reaches. *)
lemma frame_rel_bind_const:
  assumes fr: "frame_rel cg fm st ms"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost t1 = Some ty1"
    and vt: "value_has_type (CG_TyEnv cg) v1 (ity st ty1)"
    and sub: "FM_Foot fm \<subseteq> F" and below: "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and va: "val_at F ms (region_ptr r) (ity st ty1) v1"
    and ra: "rep_at (fm \<lparr> FM_Foot := F \<rparr>) (IS_TyArgs st) ms rep (r, ity st ty1, [])"
    and rk: "rep_kind_ok ty1 rep"
  shows "frame_rel (cg_bind_var cg (let_env (CG_TyEnv cg) x ty1) x rep)
           (fm \<lparr> FM_Typing := FM_Typing fm @ [ity st ty1], FM_Regions := FM_Regions fm @ [r], FM_Foot := F \<rparr>)
           (bind_const_local x v1 st) ms"
proof -
  define cg' where "cg' = cg_bind_var cg (let_env (CG_TyEnv cg) x ty1) x rep"
  define fm' where "fm' = fm \<lparr> FM_Typing := FM_Typing fm @ [ity st ty1],
                              FM_Regions := FM_Regions fm @ [r], FM_Foot := F \<rparr>"
  define st' where "st' = bind_const_local x v1 st"
  let ?n = "length (IS_Store st)"

  (* The fields of the new environment, frame map and state. *)
  have cgE: "CG_TyEnv cg' = let_env (CG_TyEnv cg) x ty1"
    and cgV: "CG_Vars cg' = fmupd x rep (CG_Vars cg)"
    and cgR: "CG_Ret cg' = CG_Ret cg"
    unfolding cg'_def cg_bind_var_def by simp_all
  have fmT: "FM_Typing fm' = FM_Typing fm @ [ity st ty1]"
    and fmR: "FM_Regions fm' = FM_Regions fm @ [r]"
    and fmF: "FM_Foot fm' = F" and fmM: "FM_Mut fm' = FM_Mut fm"
    and fmG: "FM_GRegion fm' = FM_GRegion fm" and fmFun: "FM_Fun fm' = FM_Fun fm"
    unfolding fm'_def by simp_all
  have stS: "IS_Store st' = IS_Store st @ [v1]" and stG: "IS_Globals st' = IS_Globals st"
    and stA: "IS_TyArgs st' = IS_TyArgs st" and stW: "IS_World st' = IS_World st"
    and stGh: "IS_Ghost st' = IS_Ghost st"
    unfolding st'_def by (simp_all add: Let_def)
  have asz': "asz st' = asz st" unfolding asz_def stA ..

  (* The old cells are where they were; the new cell is the last one. *)
  from fr_store[OF fr] have lenR: "length (FM_Regions fm) = ?n" and lenT: "length (FM_Typing fm) = ?n"
    and cells: "\<forall>i < ?n. cell_rep genv enc hmap (MS_Mem ms) (FM_Typing fm ! i) (IS_Store st ! i) (FM_Regions fm ! i)"
    unfolding store_rep_def by blast+
  have old: "FM_Regions fm' ! a = FM_Regions fm ! a" "FM_Typing fm' ! a = FM_Typing fm ! a"
      "IS_Store st' ! a = IS_Store st ! a" "a < length (IS_Store st')"
    if "a < ?n" for a
    using that by (simp_all add: fmR fmT stS nth_append lenR lenT)
  have new: "FM_Regions fm' ! ?n = r" "FM_Typing fm' ! ?n = ity st ty1" "IS_Store st' ! ?n = v1"
    by (simp_all add: fmR fmT stS nth_append lenR lenT)
  have split: "a < ?n \<or> a = ?n" if "a < length (IS_Store st')" for a
    using that unfolding stS by auto

  (* The new cell: represented in its region, inside the footprint. *)
  from va obtain b off bs where rp: "region_ptr r = MP_Addr b off" and bF: "b \<in> F"
    and rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc (ity st ty1)) = Some bs"
    and rep1: "rep_val genv enc hmap (MS_Mem ms) (ity st ty1) v1 bs"
    and reach1: "reach_blocks genv enc (MS_Mem ms) (ity st ty1) v1 bs \<subseteq> F"
    by (rule val_atE)
  have fstr: "fst r \<in> F" using rp bF unfolding region_ptr_def by simp
  have rb: "region_bytes genv enc (MS_Mem ms) (ity st ty1) r = Some bs"
    unfolding region_bytes_def by (rule rd)
  have cell_new: "cell_rep genv enc hmap (MS_Mem ms) (ity st ty1) v1 r"
    unfolding cell_rep_def using rb rep1 by blast
  have reach_new: "cell_reach genv enc (MS_Mem ms) (ity st ty1) v1 r \<subseteq> F"
    unfolding cell_reach_def rb using reach1 by simp

  (* The environment. *)
  have wf': "tyenv_well_formed (CG_TyEnv cg')"
    unfolding cgE by (rule let_env_wf[OF fr_wf[OF fr] ty])
  have tables': "same_tables (CG_TyEnv cg')"
    unfolding cgE same_tables_let by (rule fr_tables[OF fr])
  have notghost': "TE_FunctionGhost (CG_TyEnv cg') = NotGhost"
    unfolding cgE using fr_notghost_fun[OF fr] by (simp add: let_env_def)
  have ret': "CG_Ret cg' = ret_kind (TE_ReturnType (CG_TyEnv cg'))"
    unfolding cgE cgR using fr_ret[OF fr] by (simp add: let_env_def)

  (* The Core state. *)
  have matches': "state_matches_env st' (CG_TyEnv cg') (FM_Typing fm')"
    unfolding cgE fmT st'_def by (rule let_env_state[OF fr_matches[OF fr] fr_wf[OF fr] ty vt])
  have mode': "IS_Ghost st' = NotGhost" unfolding stGh by (rule fr_mode[OF fr])
  have complete': "typesubst_complete (IS_TyArgs st')"
    unfolding stA by (rule fr_tyargs_complete[OF fr])
  have math_free': "\<forall>ty \<in> fmran' (IS_TyArgs st'). math_free ty"
    unfolding stA by (rule fr_tyargs_math_free[OF fr])
  have world': "IS_World st' = MS_World ms" unfolding stW by (rule fr_world[OF fr])

  (* The store and the globals. *)
  have store': "store_rep genv enc hmap (MS_Mem ms) (IS_Store st') (FM_Typing fm') (FM_Regions fm')"
    unfolding store_rep_def
  proof (intro conjI allI impI)
    show "length (FM_Regions fm') = length (IS_Store st')" by (simp add: fmR stS lenR)
    show "length (FM_Typing fm') = length (IS_Store st')" by (simp add: fmT stS lenT)
  next
    fix i assume "i < length (IS_Store st')"
    from split[OF this]
    show "cell_rep genv enc hmap (MS_Mem ms) (FM_Typing fm' ! i) (IS_Store st' ! i) (FM_Regions fm' ! i)"
    proof
      assume i: "i < ?n"
      show ?thesis unfolding old(1-3)[OF i] by (rule cells[rule_format, OF i])
    next
      assume i: "i = ?n"
      show ?thesis unfolding i new by (rule cell_new)
    qed
  qed
  have globals': "globals_rep genv enc hmap (MS_Mem ms) (IS_Globals st') (FM_GRegion fm')"
    unfolding stG fmG by (rule fr_globals[OF fr])

  (* The footprint. *)
  have old_foot: "fst (FM_Regions fm ! a) \<in> FM_Foot fm"
      "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm"
    if "a < ?n" for a
    using fr_foot[OF fr] that unfolding foot_ok_def by blast+
  have old_gfoot: "fst (FM_GRegion fm g) \<in> FM_Foot fm"
      "cell_reach genv enc (MS_Mem ms) gty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
    if "fmlookup (IS_Globals st) g = Some v" and "fmlookup (TE_GlobalVars genv) g = Some gty" for g v gty
    using fr_foot[OF fr] that unfolding foot_ok_def by blast+
  have foot': "foot_ok fm' st' ms"
    unfolding foot_ok_def
  proof (intro conjI allI impI)
    show "FM_Foot fm' \<subseteq> {..<MM_Next (MS_Mem ms)}" unfolding fmF by (rule below)
  next
    fix a assume "a < length (IS_Store st')"
    note a = split[OF this]
    from a show "fst (FM_Regions fm' ! a) \<in> FM_Foot fm'"
    proof
      assume lt: "a < ?n"
      show ?thesis unfolding old(1)[OF lt] fmF using old_foot(1)[OF lt] sub by blast
    next
      assume eq: "a = ?n"
      show ?thesis unfolding eq new fmF by (rule fstr)
    qed
    from a show "cell_reach genv enc (MS_Mem ms) (FM_Typing fm' ! a) (IS_Store st' ! a) (FM_Regions fm' ! a)
                 \<subseteq> FM_Foot fm'"
    proof
      assume lt: "a < ?n"
      show ?thesis unfolding old(1-3)[OF lt] fmF using old_foot(2)[OF lt] sub by blast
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

  (* Ownership: the cells that can be written are old cells. *)
  have mut_lt: "a < ?n" if "a \<in> FM_Mut fm" for a
    using fr_owned[OF fr] that unfolding mut_owned_def by blast
  note mut_old = old[OF mut_lt]
  have "mut_owned fm' st' ms = mut_owned fm st ms"
    unfolding mut_owned_def fmM fmG stG by (simp add: mut_old mut_lt)
  with fr_owned[OF fr] have owned': "mut_owned fm' st' ms" by simp

  (* The variables. *)
  have vars': "vars_rel cg' fm' st' ms"
    unfolding vars_rel_def
  proof (intro allI impI conjI)
    fix y rp assume lk: "fmlookup (CG_Vars cg') y = Some rp"
    show "\<exists>loc. var_loc st' y = Some loc \<and> rep_at fm' (IS_TyArgs st') ms rp (loc_root fm' loc)"
    proof (cases "y = x")
      case True
      have rp: "rp = rep" using lk unfolding cgV True by simp
      have vl: "var_loc st' y = Some (CL_Cell ?n [])"
        unfolding st'_def True var_loc_bind_const by simp
      have root: "loc_root fm' (CL_Cell ?n []) = (r, ity st ty1, [])" by (simp add: new)
      have "rep_at fm' (IS_TyArgs st) ms rep (r, ity st ty1, [])"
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
      have vl': "var_loc st' y = Some loc"
        unfolding st'_def var_loc_bind_const using vl False by simp
      have root: "loc_root fm' loc = loc_root fm loc"
      proof (cases loc)
        case (CL_Cell a path)
        have "a < ?n" by (rule var_loc_cell_bound[OF fr_matches[OF fr] vl[unfolded CL_Cell]])
        then show ?thesis unfolding CL_Cell by (simp add: old)
      next
        case (CL_Global g)
        show ?thesis unfolding CL_Global by (simp add: fmG)
      qed
      have "rep_at fm' (IS_TyArgs st) ms rp (loc_root fm loc)"
        by (rule rep_at_foot_mono[THEN conjunct1, rule_format, OF _ ra0]) (simp add: fmF sub)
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
      have sty: "sty = ty1"
        using tl unfolding cgE True by (simp add: tyenv_lookup_var_def let_env_def)
      show ?thesis unfolding rp sty by (rule rk)
    next
      case False
      have lk0: "fmlookup (CG_Vars cg) y = Some rp" using lk False unfolding cgV by simp
      have tl0: "tyenv_lookup_var (CG_TyEnv cg) y = Some sty"
        using tl False unfolding cgE by (simp add: tyenv_lookup_var_def let_env_def split: option.splits)
      from fr_vars[OF fr] lk0 tl0 show ?thesis unfolding vars_rel_def by blast
    qed
  qed

  (* The size parameters. *)
  have sizes': "sizes_rel cg' fm' st' ms"
    unfolding sizes_rel_def
  proof (intro allI impI conjI)
    fix T assume "T |\<in>| TE_TypeVars (CG_TyEnv cg')"
    then have T: "T |\<in>| TE_TypeVars (CG_TyEnv cg)" unfolding cgE by (simp add: let_env_def)
    from fr_sizes[OF fr] T
    have vh: "var_holds (FM_Foot fm) ms (size_param T) CTy_U64 (MV_U64 (int (asz st T)))"
      and bd: "asz st T \<le> fun_bound P m (FM_Fun fm) T"
      unfolding sizes_rel_def by blast+
    show "var_holds (FM_Foot fm') ms (size_param T) CTy_U64 (MV_U64 (int (asz st' T)))"
      unfolding fmF asz' by (rule var_holds_mono[OF vh sub])
    show "asz st' T \<le> fun_bound P m (FM_Fun fm') T" unfolding fmFun asz' by (rule bd)
  qed

  have "frame_rel cg' fm' st' ms"
    unfolding frame_rel_def
    using wf' tables' notghost' matches' mode' complete' math_free' world' fr_mem_wf[OF fr]
      store' globals' foot' owned' vars' sizes' ret'
    by (intro conjI)
  then show ?thesis unfolding cg'_def fm'_def st'_def .
qed

lemma asz_bind_const [simp]: "asz (bind_const_local x v st) = asz st"
  by (simp add: asz_def Let_def)

lemma szok_bind_const [simp]: "szok (bind_const_local x v st) = szok st"
  unfolding szok_def asz_bind_const ..


end

end
