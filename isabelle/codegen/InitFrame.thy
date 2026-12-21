theory InitFrame
  imports GlobalInit "../interpreter/MakeInterpStateCorrect"
begin

(* ========================================================================== *)
(* Stage 6e: the relation of the first frame                                  *)
(* (minic/DESIGN.md, section 12.6)                                            *)
(* ========================================================================== *)

(* The per-frame relation (frame_rel, SimRel.thy) between the Core state
   that make_interp_state builds and the MiniC state after global
   initialisation, for the frame of the generated main: no cell, no local,
   no type argument; the globals in their blocks. The environment is that
   of a function with main's signature before any parameter is bound
   (par_cg, SimCallEnter.thy), which is the environment the call of the
   Core main is lowered in.

   The setting extends that of the simulation by the Core state and by the
   hypothesis of the simulation theorem about extern functions, for the
   models of the MiniC context; when the simulation is tight, the models
   also lose no block. *)

locale codegen_start = codegen_sim m cnames mainName prog enc P hmap d ctx tight
  for m and cnames and mainName and prog and enc and P and hmap and d and ctx :: "'w MContext" and tight +
  fixes coreExterns :: "(string, 'w ExternFunc) fmap"
    and externAlloc :: "string \<Rightarrow> CoreAllocLevel \<Rightarrow> nat \<Rightarrow> bool"
    and w :: 'w and st :: "'w InterpState"
  assumes mk: "make_interp_state w coreExterns externAlloc m = Inr st"
    and ext: "\<forall>f info E. fmlookup (TE_Functions (CM_TyEnv m)) f = Some info \<and> fmlookup coreExterns f = Some E
                \<longrightarrow> extern_fun_contract (CM_TyEnv m) info E
                    \<and> (\<exists>M. fmlookup (MC_Externs ctx) f = Some M
                           \<and> extern_rep (CM_TyEnv m) enc hmap info E M
                           \<and> (tight \<longrightarrow> extern_no_leak (CM_TyEnv m) enc hmap info E M))"
begin

section \<open>The Core state\<close>

lemma norm_id: "normalize_module m = m"
  by (rule normalize_module_id_when_empty[OF norm])

lemma st_funs:
  obtains funs where "build_interp_funs coreExterns genv (sorted_list_of_fmap (CM_Functions m)) = Inr funs"
    and "st = base_interp_state genv w externAlloc \<lparr> IS_Globals := CM_GlobalVars m, IS_Functions := funs \<rparr>"
  using mk unfolding make_interp_state_def norm_id by (auto simp: Let_def split: sum.splits)

lemma st_fields:
  shows st_store: "IS_Store st = []" and st_locals: "IS_Locals st = fmempty" and st_refs: "IS_Refs st = fmempty"
    and st_const: "IS_ConstLocals st = {||}" and st_tyargs: "IS_TyArgs st = fmempty"
    and st_ghost: "IS_Ghost st = NotGhost" and st_world: "IS_World st = w"
    and st_globals: "IS_Globals st = CM_GlobalVars m"
  by (rule st_funs, simp add: base_interp_state_def)+

lemma st_matches: "state_matches_env st genv []"
proof -
  have "state_matches_env st (CM_TyEnv (normalize_module m)) []"
  proof (rule make_interp_state_matches_env[OF wt closed _ mk])
    fix name info externFun
    assume "fmlookup (TE_Functions (CM_TyEnv (normalize_module m))) name = Some info"
      and "fmlookup coreExterns name = Some externFun"
    then show "extern_fun_contract (CM_TyEnv (normalize_module m)) info externFun"
      using ext unfolding norm_id by blast
  qed
  then show ?thesis unfolding norm_id .
qed

(* The functions of the state are the module's; a function without a body
   has the ExternFunc of coreExterns, which the hypothesis relates to the
   model of the context. *)
lemma st_funs_rel: "funs_rel st"
  unfolding funs_rel_def
proof (intro allI impI)
  fix f cf assume cf: "fmlookup (CM_Functions m) f = Some cf"
  obtain funs where bf: "build_interp_funs coreExterns genv (sorted_list_of_fmap (CM_Functions m)) = Inr funs"
    and st: "st = base_interp_state genv w externAlloc \<lparr> IS_Globals := CM_GlobalVars m, IS_Functions := funs \<rparr>"
    by (rule st_funs)
  have isf: "IS_Functions st = funs" unfolding st by simp
  have "f |\<in>| fmdom (TE_Functions genv)"
    using closed cf unfolding core_module_closed_def by (auto intro: fmdomI)
  then obtain info where info: "fmlookup (TE_Functions genv) f = Some info" by (auto simp: fmlookup_dom_iff)
  have mem: "(f, cf) \<in> set (sorted_list_of_fmap (CM_Functions m))"
    using cf by (simp add: sorted_list_of_fmap_mem_iff)
  from build_interp_funs_lookup_some[OF bf mem distinct_map_fst_sorted_list_of_fmap info]
  obtain body where lk: "fmlookup funs f = Some (make_interp_fun info cf body)"
    and bd: "case CF_Body cf of Some stmts \<Rightarrow> body = Inl stmts
             | None \<Rightarrow> (\<exists>externFun. fmlookup coreExterns f = Some externFun \<and> body = Inr externFun)"
    by blast
  have nwt: "normalized_module_well_typed m" using wt norm core_module_well_typed_on_normalized by blast
  then have mf: "module_functions_well_typed genv (CM_Functions m)"
    unfolding normalized_module_well_typed_def by blast
  from mf[unfolded module_functions_well_typed_def, rule_format, OF cf] info
  have len: "length (CF_Args cf) = length (FI_TmArgs info)" by auto
  have args: "map fst (IF_Args (make_interp_fun info cf body)) = CF_Args cf"
    unfolding make_interp_fun_def using len by simp
  have bdy: "case CF_Body cf of Some b \<Rightarrow> IF_Body (make_interp_fun info cf body) = Inl b
             | None \<Rightarrow> (\<exists>E. IF_Body (make_interp_fun info cf body) = Inr E \<and> extern_ok f E)"
  proof (cases "CF_Body cf")
    case (Some b)
    then show ?thesis using bd by (simp add: make_interp_fun_def)
  next
    case None
    with bd obtain E where E: "fmlookup coreExterns f = Some E" and body: "body = Inr E" by auto
    from ext[rule_format, OF conjI[OF info E]] obtain M where
      M: "fmlookup (MC_Externs ctx) f = Some M" and er: "extern_rep genv enc hmap info E M"
      and nl: "tight \<longrightarrow> extern_no_leak genv enc hmap info E M" by blast
    have "extern_ok f E" unfolding extern_ok_def using info M er nl by blast
    then show ?thesis using None body by (simp add: make_interp_fun_def)
  qed
  have dcr: "IF_Decreases (make_interp_fun info cf body) = CF_Decreases cf"
    by (simp add: make_interp_fun_def)
  show "\<exists>ifn. fmlookup (IS_Functions st) f = Some ifn \<and> map fst (IF_Args ifn) = CF_Args cf
           \<and> (case CF_Body cf of Some body \<Rightarrow> IF_Body ifn = Inl body
               | None \<Rightarrow> (\<exists>E. IF_Body ifn = Inr E \<and> extern_ok f E))
           \<and> IF_Decreases ifn = CF_Decreases cf"
    unfolding isf using lk args bdy dcr by blast
qed


section \<open>The frame map\<close>

(* No cell, no target, no heap block. The region of a global is the block
   of its MiniC variable; the footprint is every block that exists, and the
   frame starts after them. *)
definition init_fm :: "'w MState \<Rightarrow> FrameMap" where
  "init_fm ms0 =
     \<lparr> FM_Fun = mainName, FM_Typing = [], FM_Regions = [],
       FM_GRegion = (\<lambda>g. (case fmlookup (MS_Globals ms0) g of Some mv \<Rightarrow> var_block mv | None \<Rightarrow> 0, 0)),
       FM_Foot = {..<MM_Next (MS_Mem ms0)}, FM_Mut = {},
       FM_Base = MM_Next (MS_Mem ms0), FM_StoreBase = 0, FM_Ret = None, FM_Heap = {},
       FM_Bound = [], FM_Alias = (\<lambda>_. None), FM_Wr = {}, FM_Keep = {} \<rparr>"


section \<open>The relation\<close>

theorem init_frame:
  fixes ms0 :: "'w MState"
  assumes cf: "fmlookup (CM_Functions m) mainName = Some cf"
    and info: "fmlookup (TE_Functions genv) mainName = Some info"
    and noty: "FI_TyArgs info = []" and noargs: "FI_TmArgs info = []"
    and wd: "MS_World ms0 = w" and loc: "MS_Locals ms0 = fmempty"
    and wf0: "mem_wf (MS_Mem ms0)"
    and used: "fmdom (MS_Globals ms0) |\<subseteq>| fun_used"
    and globs: "\<forall>g ty. fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          (\<exists>b. fmlookup (MS_Globals ms0) g
                  = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
               \<and> (\<forall>v. fmlookup (CM_GlobalVars m) g = Some v \<longrightarrow>
                     cell_rep genv enc hmap (MS_Mem ms0) ty v (b, 0)))"
  shows "frame_rel (par_cg mainName cf info 0) (init_fm ms0) st ms0"
    and "names_ok ms0 \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>"
proof -
  let ?cg = "par_cg mainName cf info 0"
  let ?fm = "init_fm ms0"
  let ?env0 = "partial_body_env_for genv (CF_Args cf) info 0"
  have nwt: "normalized_module_well_typed m" using wt norm core_module_well_typed_on_normalized by blast
  then have mf: "module_functions_well_typed genv (CM_Functions m)"
    unfolding normalized_module_well_typed_def by blast
  from mf[unfolded module_functions_well_typed_def, rule_format, OF cf] info
  have len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)" by auto
  have ng: "FI_Ghost info = NotGhost" by (rule fun_info_exec(1)[OF info])
  have domG: "fmdom (TE_GlobalVars genv) = fmdom (CM_GlobalVars m)"
    using closed unfolding core_module_closed_def by blast

  (* A global of the module: its type, its block, its representation. *)
  have glob: "\<exists>ty b. fmlookup (TE_GlobalVars genv) g = Some ty
                \<and> fmlookup (MS_Globals ms0) g
                    = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
                \<and> FM_GRegion ?fm g = (b, 0)
                \<and> cell_rep genv enc hmap (MS_Mem ms0) ty v (b, 0)"
    if gv: "fmlookup (CM_GlobalVars m) g = Some v" for g v
  proof -
    have "g |\<in>| fmdom (TE_GlobalVars genv)" unfolding domG using gv by (rule fmdomI)
    then obtain ty where ty: "fmlookup (TE_GlobalVars genv) g = Some ty" by (auto simp: fmlookup_dom_iff)
    from globs[rule_format, OF ty] gv obtain b where
      lk: "fmlookup (MS_Globals ms0) g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
      and cr: "cell_rep genv enc hmap (MS_Mem ms0) ty v (b, 0)" by blast
    have rg: "FM_GRegion ?fm g = (b, 0)" unfolding init_fm_def using lk by (cases "scalar_ty ty") simp_all
    show ?thesis using ty lk rg cr by blast
  qed
  have greg: "\<exists>b. FM_GRegion ?fm g = (b, 0)
                \<and> fmlookup (MS_Globals ms0) g
                    = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
    if ty: "fmlookup (TE_GlobalVars genv) g = Some ty" for g ty
  proof -
    from globs[rule_format, OF ty] obtain b where
      lk: "fmlookup (MS_Globals ms0) g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
      by blast
    have rg: "FM_GRegion ?fm g = (b, 0)" unfolding init_fm_def using lk by (cases "scalar_ty ty") simp_all
    show ?thesis using lk rg by blast
  qed
  (* The block of a global and what it reaches are below MM_Next. *)
  have gbelow: "fst (FM_GRegion ?fm g) < MM_Next (MS_Mem ms0)
                \<and> cell_reach genv enc (MS_Mem ms0) ty v (FM_GRegion ?fm g) \<subseteq> {..<MM_Next (MS_Mem ms0)}"
    if gv: "fmlookup (CM_GlobalVars m) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty" for g v ty
  proof -
    from glob[OF gv] ty obtain b where rg: "FM_GRegion ?fm g = (b, 0)"
      and cr: "cell_rep genv enc hmap (MS_Mem ms0) ty v (b, 0)" by auto
    from cr obtain bs where rd: "mem_read (MS_Mem ms0) (MP_Addr b 0) (gsz genv enc ty) = Some bs"
      and rv: "rep_val genv enc hmap (MS_Mem ms0) ty v bs"
      unfolding cell_rep_def region_bytes_def region_ptr_def by auto
    from rd have "fmlookup (MM_Blocks (MS_Mem ms0)) b \<noteq> None"
      by (auto simp: mem_read_def split: option.splits)
    then have b: "b < MM_Next (MS_Mem ms0)" using wf0 unfolding mem_wf_def by auto
    have "cell_reach genv enc (MS_Mem ms0) ty v (b, 0) = reach_blocks genv enc (MS_Mem ms0) ty v bs"
      unfolding cell_reach_def region_bytes_def region_ptr_def using rd by simp
    then show ?thesis unfolding rg using b rep_val_reach_below[OF venc rv wf0] by simp
  qed

  (* 1. The environment. *)
  have wf': "tyenv_well_formed (CG_TyEnv ?cg)" by (simp add: par_env_wf[OF info len dist])
  have tables': "same_tables (CG_TyEnv ?cg)" by (simp add: par_env_tables)
  have notghost': "TE_FunctionGhost (CG_TyEnv ?cg) = NotGhost" by (simp add: par_env_ghost ng)
  (* 2. The Core state matches it: it is its own cleared state. *)
  have cl: "st \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||}, IS_TyArgs := fmempty \<rparr> = st"
    using st_locals st_refs st_const st_tyargs by simp
  have matches': "state_matches_env st (CG_TyEnv ?cg) (FM_Typing ?fm)"
    using cleared_state_matches_partial_env_zero[OF st_matches, of "[]" info _ "CF_Args cf"]
    by (simp add: noty init_fm_def cl)
  (* 3, 4. *)
  have complete': "typesubst_complete (IS_TyArgs st)"
    unfolding typesubst_complete_def st_tyargs by (simp add: fmran'_def)
  have math_free': "\<forall>ty \<in> fmran' (IS_TyArgs st). math_free ty" unfolding st_tyargs by (simp add: fmran'_def)
  have world': "IS_World st = MS_World ms0" by (simp add: st_world wd)
  (* 6. No cells; the globals. *)
  have cells': "cells_rep ?fm st ms0" unfolding cells_rep_def by (simp add: st_store init_fm_def)
  have globals': "globals_rep genv enc hmap (MS_Mem ms0) (IS_Globals st) (FM_GRegion ?fm)"
    unfolding globals_rep_def st_globals
  proof (intro allI impI)
    fix g v assume "fmlookup (CM_GlobalVars m) g = Some v"
    from glob[OF this]
    show "\<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty \<and> cell_rep genv enc hmap (MS_Mem ms0) ty v (FM_GRegion ?fm g)"
      by auto
  qed
  (* 7, 8, 12, 13, 16. *)
  have foot': "foot_ok ?fm st ms0"
    unfolding foot_ok_def st_globals st_store using gbelow by (auto simp: init_fm_def)
  have owned': "mut_owned ?fm st ms0" unfolding mut_owned_def by (simp add: init_fm_def)
  have heap': "heap_ok ?fm st ms0"
    unfolding heap_ok_def st_globals st_store using gbelow by (auto simp: init_fm_def)
  have alias': "alias_ok ?fm st" unfolding alias_ok_def by (simp add: st_store)
  have hf': "FM_Heap ?fm \<subseteq> FM_Foot ?fm" by (simp add: init_fm_def)
  (* 9. The variables: the globals. *)
  have vars': "vars_rel ?cg ?fm st ms0"
    unfolding vars_rel_def
  proof (intro allI impI)
    fix x rep assume lk: "fmlookup (CG_Vars ?cg) x = Some rep"
    then obtain ty where gty: "fmlookup (TE_GlobalVars genv) x = Some ty" and rep: "rep = global_rep x ty"
      by (auto simp: global_reps_def)
    have "x |\<in>| fmdom (CM_GlobalVars m)" unfolding domG[symmetric] using gty by (rule fmdomI)
    then obtain v where gv: "fmlookup (CM_GlobalVars m) x = Some v" by (auto simp: fmlookup_dom_iff)
    have vl: "var_loc st x = Some (CL_Global x)"
      unfolding var_loc_def by (simp add: st_locals st_refs st_globals gv)
    from greg[OF gty] obtain b where rg: "FM_GRegion ?fm x = (b, 0)"
      and mg: "fmlookup (MS_Globals ms0) x
               = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)" by blast
    have lv: "MiniCSemantics.lookup_var ms0 x
              = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
      unfolding MiniCSemantics.lookup_var_def loc mg by simp
    have ra: "rep_at ?fm (IS_TyArgs st) ms0 rep (loc_root ?fm (CL_Global x))"
      unfolding rep global_rep_def using lv by (cases "scalar_ty ty") (simp_all add: rg gty)
    have rk: "rep_kind_ok sty rep" if "tyenv_lookup_var (CG_TyEnv ?cg) x = Some sty" for sty
    proof -
      from that have "sty = ty"
        by (simp add: tyenv_lookup_var_def partial_body_env_for_zero par_env_globals gty)
      then show ?thesis unfolding rep global_rep_def by (cases "scalar_ty ty") simp_all
    qed
    show "(\<exists>loc. var_loc st x = Some loc \<and> rep_at ?fm (IS_TyArgs st) ms0 rep (loc_root ?fm loc))
          \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv ?cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep)"
      using vl ra rk by blast
  qed
  (* 10, 11. *)
  have sizes': "sizes_rel ?cg ?fm st ms0" unfolding sizes_rel_def by (simp add: par_env_tvs noty)
  have ret': "CG_Ret ?cg = ret_kind (TE_ReturnType (CG_TyEnv ?cg))" by (simp add: par_env_ret)
  (* 15. *)
  have gvars': "gvars_ok ?fm ms0" unfolding gvars_ok_def using used greg by blast
  show "frame_rel ?cg ?fm st ms0"
    unfolding frame_rel_def
    using wf' tables' notghost' matches' st_ghost complete' math_free' world' wf0
      cells' globals' foot' owned' vars' sizes' ret' heap' alias' st_funs_rel gvars' hf'
    by (intro conjI)
  show "names_ok ms0 \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>"
    unfolding names_ok_def MiniCSemantics.lookup_var_def loc
  proof (intro allI impI)
    fix x assume "(case fmlookup fmempty x of Some v \<Rightarrow> Some v | None \<Rightarrow> fmlookup (MS_Globals ms0) x) \<noteq> None"
    then have "x |\<in>| fmdom (MS_Globals ms0)" by (auto simp: fmlookup_dom_iff)
    then show "x |\<in>| CS_Used \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>" using used by auto
  qed
qed

end

end
