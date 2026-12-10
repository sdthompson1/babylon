theory SimCallExtRun
  imports SimExtChange
begin

(* ========================================================================== *)
(* Stage 6d: the MS_Call of an extern function, any parameters                *)
(* (minic/DESIGN.md, sections 6.2 and 12)                                     *)
(* ========================================================================== *)

(* The MS_Call of an extern function at a call site (call_site,
   SimCallStmt.thy). Three parts:

   - the premise of the hypothesis extern_rep holds of the arguments
     (xs_args_rep): each is represented, the pieces of the ref arguments are
     apart, what is only read is apart from them;
   - the model runs (xs_call): extern_rep gives the memory that it hands
     back, with the frame condition and the results;
   - the caller's relation and invariant hold in that memory, for the store
     that apply_ref_updates gives and a frame map with the heap blocks
     after the call (xs_after, by frame_change_heap). *)

context codegen_sim
begin

(* The state that a call returns is typed with the store typing of the
   state before it (type soundness of the interpreter; the call keeps the
   length of the store). *)
lemma call_state_typed:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms" and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and refs: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)"
    and call: "interp_function_call d fuel st f tys args = Inr (st', v)"
    and len: "length (IS_Store st') = length (IS_Store st)"
  shows "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
proof -
  let ?env = "CG_TyEnv cg"
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  have ginfo: "fmlookup (TE_Functions genv) f = Some info" using info same_tablesD(4)[OF fr_tables[OF fr]] by simp
  have ng: "FI_Ghost info = NotGhost" using gf ginfo unfolding core_module_ghost_free_def by blast
  have ngp: "no_ghost_params info" by (rule fr_no_ghost_params[OF fr info])
  from cat have tylen: "length tys = length (FI_TyArgs info)" and alen: "length args = length (FI_TmArgs info)"
    and tywk: "list_all (is_well_kinded ?env) tys"
    and aty: "\<forall>i < length args. core_term_type ?env NotGhost (args ! i)
                = Some (apply_subst ?subst (fst (FI_TmArgs info ! i)))"
    unfolding call_args_typed_def by blast+
  have la: "list_all2 (\<lambda>tm (ty, _, g). core_term_type ?env (param_mode NotGhost g) tm = Some (apply_subst ?subst ty))
              args (FI_TmArgs info)"
  proof (rule list_all2_all_nthI[OF alen])
    fix i assume i: "i < length args"
    obtain pty vor g where p: "FI_TmArgs info ! i = (pty, vor, g)" by (rule prod_cases3)
    have "FI_TmArgs info ! i \<in> set (FI_TmArgs info)" using i alen by simp
    with ngp have g: "g = NotGhost" unfolding no_ghost_params_def p by (auto simp: list_all_iff)
    show "(\<lambda>tm (ty, _, g). core_term_type ?env (param_mode NotGhost g) tm = Some (apply_subst ?subst ty))
            (args ! i) (FI_TmArgs info ! i)"
      using aty[rule_format, OF i] unfolding p g by (simp add: param_mode_def)
  qed
  have "sound_function_call_result st ?env (FM_Typing fm)
          (apply_subst ?subst (FI_ReturnType info)) (interp_function_call d fuel st f tys args)"
    by (rule interp_function_call_sound[OF fr_matches[OF fr] fr_wf[OF fr] info la fr_mode[OF fr] _ refl tylen tywk refs])
       (simp add: ng)
  then obtain T' where sm: "state_matches_env st' ?env T'" and ext: "storeTyping_extends (FM_Typing fm) T'"
    unfolding call by auto
  have l1: "length T' = length (IS_Store st')" using sm unfolding state_matches_env_def store_well_typed_def by blast
  have l0: "length (FM_Typing fm) = length (IS_Store st)"
    using fr_matches[OF fr] unfolding state_matches_env_def store_well_typed_def by blast
  from ext l1 l0 len have "T' = FM_Typing fm" unfolding storeTyping_extends_def by auto
  with sm show ?thesis by simp
qed

end


context call_site
begin

section \<open>The instantiation\<close>

(* The pieces of the call (ExternRep.thy), for the list of instantiated type
   arguments that call_body passes. *)
definition xpcs :: "Piece list" where
  "xpcs = call_pieces genv enc info (map (ity st) tys) vs (MS_Mem ms1) rvals avals"

lemma xs_csub: "fmap_of_list (zip (FI_TyArgs info) (map (ity st) tys)) = callee_tyargs st info tys"
  by (simp add: callee_tyargs_def)

lemma xs_iret: "inst_ret_type info (map (ity st) tys) = ity st (apply_subst subst (FI_ReturnType info))"
  unfolding inst_ret_type_def xs_csub subst by (rule callee_ity[OF info tylen fun_sig_tyvars(2)[OF info]])

lemma xs_ipar:
  assumes i: "i < length (FI_TmArgs info)"
  shows "fst (inst_param_types info (map (ity st) tys) ! i) = ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
proof -
  have "fst (inst_param_types info (map (ity st) tys) ! i)
        = apply_subst (callee_tyargs st info tys) (fst (FI_TmArgs info ! i))"
    unfolding inst_param_types_def xs_csub using i by (simp add: split_beta)
  then show ?thesis unfolding subst using callee_ity[OF info tylen fun_sig_tyvars(1)[OF info i]] by simp
qed

lemma xs_tys_ok:
  "\<forall>ty \<in> set (map (ity st) tys). type_tyvars ty = {} \<and> is_well_kinded genv ty \<and> is_complete_type ty \<and> math_free ty
                                  \<and> gsz genv enc ty < u64_max"
proof
  fix ty assume "ty \<in> set (map (ity st) tys)"
  then obtain t where t: "t \<in> set tys" and ty: "ty = ity st t" by auto
  have wk: "is_well_kinded (CG_TyEnv cg) t" using tywk t by (simp add: list_all_iff)
  have g: "type_tyvars (ity st t) = {}" by (rule is_well_kinded_apply_IS_TyArgs_ground[OF fr_matches[OF fr] wk])
  have w0: "is_well_kinded (CG_TyEnv cg) (ity st t)" by (rule is_well_kinded_apply_IS_TyArgs[OF fr_matches[OF fr] wk])
  have w: "is_well_kinded genv (ity st t)"
    using w0 is_well_kinded_ground_cong_env[OF g same_tablesD(1)[OF fr_tables[OF fr]]] by simp
  have c: "is_complete_type (ity st t)" by (rule fr_ity_complete[OF fr]) (use tycp t in \<open>simp add: list_all_iff\<close>)
  from tyrt t have "is_runtime_type (CG_TyEnv cg) t" by (simp add: list_all_iff)
  then have "math_free t" by (rule is_runtime_type_math_free)
  then have mf: "math_free (ity st t)"
    by (rule math_free_subst) (use fr_tyargs_math_free[OF fr] in \<open>auto intro: fmran'I\<close>)
  have sz: "gsz genv enc (ity st t) < u64_max" by (rule gsz_fits) (use szt t in blast)
  show "type_tyvars ty = {} \<and> is_well_kinded genv ty \<and> is_complete_type ty \<and> math_free ty
        \<and> gsz genv enc ty < u64_max"
    unfolding ty using g w c mf sz by simp
qed

lemma xs_vals_typed:
  "list_all2 (value_has_type genv) vs (map fst (inst_param_types info (map (ity st) tys)))"
proof (rule list_all2_all_nthI)
  have lip: "length (inst_param_types info (map (ity st) tys)) = length (FI_TmArgs info)"
    by (simp add: inst_param_types_def)
  show "length vs = length (map fst (inst_param_types info (map (ity st) tys)))" using lvs lip by simp
  fix i assume "i < length vs"
  then have i: "i < length (FI_TmArgs info)" using lvs by simp
  from args[rule_format, OF i]
  have "value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))" by blast
  then show "value_has_type genv (vs ! i) (map fst (inst_param_types info (map (ity st) tys)) ! i)"
    using i lip xs_ipar[OF i] by simp
qed


section \<open>The premise of the hypothesis\<close>

(* TO BE PROVED (deliverable 8, first part). From what the call site has:
   arg_ok for every argument, lv_place for a ref argument (refs), the
   aliasing check (nal), arg_apart and arg_walk, and the caller's
   invariant (pieces_ok, share_ok, ptrs_apart, mut_owned). *)
lemma xs_args_rep:
  "args_rep genv enc hmap info (map (ity st) tys) vs (MS_Mem ms1) rvals avals"
  sorry


section \<open>The caller's state after the model ran\<close>

(* TO BE PROVED (deliverable 8, the main part). The memory mem' that the
   model hands back, with what extern_rep says of it, and the state st' that
   apply_ref_updates gives: the caller's relation and invariant hold for a
   frame map fm2 (frame_change_heap, SimExtChange.thy), with the frame
   clause from the state msE (ms1 with the bytes that the model left in the
   return buffer). *)
lemma xs_after:
  fixes st' :: "'w InterpState"
  assumes Er: "E (IS_World st) (map (ity st) tys) vs = (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    and fk: "frame_kept (pieces_R xpcs) (pieces_X xpcs) (MS_Mem ms1) mem'"
    and nx: "MM_Next (MS_Mem ms1) \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info (map (ity st) tys) vs (MS_Mem ms1) mem' rvals avals us v r"
  shows "\<exists>fm2 msE. call_out cg fm st st' R (ret_kind (FI_ReturnType info))
             (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE
             (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) fm2 r"
  sorry


section \<open>The MS_Call\<close>

theorem xs_call:
  fixes st' :: "'w InterpState"
  assumes cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and ok: "extern_ok f E"
    and Er: "E (IS_World st) (map (ity st) tys) vs = (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
  shows "\<exists>ms2 retv fm2 msE. calls ctx ms1 f (rvals @ svals @ avals) ms2 retv
       \<and> call_out cg fm st st' R (ret_kind (FI_ReturnType info))
             (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE ms2 fm2 retv"
proof -
  let ?tys' = "map (ity st) tys"
  let ?mem = "MS_Mem ms1"
  \<comment> \<open>the two sides of the function\<close>
  from ok obtain info' M where i': "fmlookup (TE_Functions genv) f = Some info'"
    and M: "fmlookup (MC_Externs ctx) f = Some M" and er0: "extern_rep genv enc hmap info' E M"
    unfolding extern_ok_def by blast
  have ii: "info' = info" using i' info by simp
  note er = er0[unfolded ii]
  from generated_extern[OF cf body] obtain mf info'' cname where lf: "lookup_fun prog f = Some mf"
    and mfe: "MF_Extern mf = Some cname"
    by blast
  \<comment> \<open>the model runs\<close>
  have p1: "length ?tys' = length (FI_TyArgs info)" using tylen by simp
  have Er': "E (MS_World ms1) ?tys' vs = (w', us, v)" using Er fr_world[OF fr] by simp
  from extern_repD[OF er p1 xs_tys_ok xs_vals_typed fr_mem_wf[OF fr] xs_args_rep Er'] obtain mem' r where
    Mr: "M (MS_World ms1) ?mem (rvals @ map (\<lambda>ty. MV_U64 (int (gsz genv enc ty))) ?tys' @ avals) = Some (w', mem', r)"
    and fk: "frame_kept (pieces_R xpcs) (pieces_X xpcs) ?mem mem'"
    and nx: "MM_Next ?mem \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info ?tys' vs ?mem mem' rvals avals us v r"
    unfolding xpcs_def by blast
  have sve: "map (\<lambda>ty. MV_U64 (int (gsz genv enc ty))) ?tys' = svals"
    by (rule nth_equalityI) (use ls sv in simp_all)
  have call: "calls ctx ms1 f (rvals @ svals @ avals) (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) r"
    by (rule calls_extern[OF _ mfe M]) (use lf Mr sve in \<open>simp_all add: ctx_prog\<close>)
  \<comment> \<open>the caller's state after it\<close>
  from xs_after[where E = E, OF Er aru vt sm' fk nx wf' res] obtain fm2 msE where
    co: "call_out cg fm st st' R (ret_kind (FI_ReturnType info))
           (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) fm2 r"
    by blast
  from call co show ?thesis by blast
qed

end

end
