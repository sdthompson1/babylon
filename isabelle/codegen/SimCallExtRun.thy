theory SimCallExtRun
  imports SimCallExtArgs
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
     after the call (xs_after, by frame_change_heap). *)

context ext_entry
begin

section \<open>The caller's state after the model ran\<close>

(* TO BE PROVED (deliverable 8, the main part). The memory mem' that the
   model hands back, with what extern_rep says of it, and the state st' that
   apply_ref_updates gives: the caller's relation and invariant hold for a
   frame map fm2 (frame_change_heap, SimExtChange.thy), with the frame
   clause from the state msE (ms1 with the bytes that the model left in the
   return buffer). *)
lemma xs_after:
  assumes Er: "E (IS_World st) (map (ity st) tys) vs = (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v (ity st (apply_subst subst (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    and fk: "frame_kept (pieces_R cs.xpcs) (pieces_X cs.xpcs) (MS_Mem ms1) mem'"
    and nx: "MM_Next (MS_Mem ms1) \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and res: "results_rep genv enc hmap info (map (ity st) tys) vs (MS_Mem ms1) mem' rvals avals us v r"
  shows "\<exists>fm2 msE. call_out cg fm st st' R (ret_kind (FI_ReturnType info))
             (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE
             (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) fm2 r"
  sorry


end


section \<open>The MS_Call\<close>

context call_site
begin

theorem xs_call:
  fixes st' stn :: "'w InterpState"
  assumes cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and ok: "extern_ok f E"
    and Er: "E (IS_World st) (map (ity st) tys) vs = (w', us, v)"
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
  have Er': "E (MS_World ms1) ?tys' vs = (w', us, v)" using Er fr_world[OF fr] by simp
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
  \<comment> \<open>the caller's state after it\<close>
  from ext_entry.xs_after[OF ee, where E = E, OF Er aru vt sm' fk nx wf' res] obtain fm2 msE where
    co: "call_out cg fm st st' R (ret_kind (FI_ReturnType info))
           (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE (ms1 \<lparr> MS_World := w', MS_Mem := mem' \<rparr>) fm2 r"
    by blast
  from call co show ?thesis by blast
qed

end

end
