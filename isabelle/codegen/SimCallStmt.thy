theory SimCallStmt
  imports SimCallView
begin

(* ========================================================================== *)
(* Stage 6c: call_stmt_sim for a function with a body, and the step           *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* The statement form of the call claim (call_stmt_sim, SimClaims.thy) for a
   function of the module that has a body, with any parameters. The shape is
   that of call_sim_body (SimCallClaim.thy): Core's side (call_core), the
   lowering, the declaration of the return buffer or of the result variable,
   the arguments (call_args_apart), and the MS_Call (call_run): entering
   (call_enter), the body by the statement-list claim at the fuel below,
   the callee's final state seen in the caller's shape (call_view), and the
   exit of the callee's frame as the exit of a scope (call_leave). *)

context codegen_sim
begin

section \<open>The MS_Call\<close>

(* From the state ms1 in which the arguments have been evaluated. The state
   msE is ms1 with the bytes that the callee left in the return buffer: the
   buffer is outside the caller's footprint and its write set, so the
   caller's relation and invariant hold in msE as in ms1 (inv_outside), and
   the frame clause of the call is stated from msE. *)
lemma call_run:
  fixes st stn post :: "'w InterpState" and ms1 :: "'w MState"
  assumes SS: "\<And>stmts. stmts_sim k stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
    and fr: "frame_rel cg fm st ms1" and si: "stmt_inv cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and cok: "callok st (f, tys)"
    and F1: "FM_Foot fm \<subseteq> F1" and F1b: "F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and rt: "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and ls: "length svals = length tys" and la: "length avals = length (FI_TmArgs info)"
    and svt: "\<forall>i < length svals. val_has_ty (svals ! i) CTy_U64"
    and avt: "\<forall>i < length avals. val_has_ty (avals ! i)
                 (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))))"
    and sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
                      \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and lvs: "length vs = length (FI_TmArgs info)" and alen: "length args = length (FI_TmArgs info)"
    and args: "\<forall>i < length (FI_TmArgs info). \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                 \<and> arg_ok F1 st ms1 (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) e
                      (apply_subst subst (fst (FI_TmArgs info ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
    and refs: "\<forall>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow>
                 (\<exists>adr path q. rrs ! i = Inr (adr, path) \<and> avals ! i = MV_Ptr q
                    \<and> adr < length (IS_Store st)
                    \<and> type_at_path genv (FM_Typing fm ! adr) path
                        = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                    \<and> lv_place F1 fm ms1 adr path q)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and apart: "\<forall>i < length (FI_TmArgs info). arg_apart k F1 fm st ms1 (fst (FI_TmArgs info ! i))
                  (fst (snd (FI_TmArgs info ! i))) (args ! i) (avals ! i)
                  (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and xb: "interp_statement_list d k stn body = Inr (Return post v)"
  shows "\<exists>ms2 retv fm2 msE. calls ctx ms1 f (rvals @ svals @ avals) ms2 retv
       \<and> MS_Globals ms2 = MS_Globals ms1 \<and> MS_Locals ms2 = MS_Locals ms1 \<and> MS_Stack ms2 = MS_Stack ms1
       \<and> MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2) \<and> mem_wf (MS_Mem ms2) \<and> IS_World post = MS_World ms2
       \<and> MS_Globals msE = MS_Globals ms1 \<and> MS_Locals msE = MS_Locals ms1 \<and> MS_Stack msE = MS_Stack ms1
       \<and> MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1) \<and> mem_wf (MS_Mem msE)
       \<and> (\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b)
       \<and> (\<forall>b. fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks (MS_Mem msE)) b \<noteq> None)
       \<and> frame_rel cg fm2 (restore_scope st post) ms2 \<and> stmt_inv cg fm2 (restore_scope st post) ms2
       \<and> ext_frame (frame_R fm st ms1) (frame_X fm st ms1) msE ms2
       \<and> fm_kept fm fm2 (length (IS_Store st))
       \<and> FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms1 ms2
       \<and> wr_le ms1 (frame_R fm2 (restore_scope st post) ms2) (frame_X fm2 (restore_scope st post) ms2)
                   (frame_R fm st ms1) (frame_X fm st ms1)
       \<and> FM_Foot fm2 \<subseteq> FM_Foot fm \<union> {MM_Next (MS_Mem ms1)..}
       \<and> (case ret_kind (FI_ReturnType info) of
            RK_Scalar cty \<Rightarrow> (\<exists>mv. retv = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
          | RK_Unit \<Rightarrow> retv = None
          | RK_Buf \<Rightarrow> retv = None
              \<and> (\<exists>r bs mem0. R = Some r
                    \<and> mem_read (MS_Mem ms2) (region_ptr r)
                         (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))) = Some bs
                    \<and> rep_val genv enc hmap mem0 (ity st (apply_subst subst (FI_ReturnType info))) v bs))"
proof -
  let ?cgf = "fun_cg m f cf info"
  let ?rty = "FI_ReturnType info"
  let ?msc = "ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>"
  let ?vals = "rvals @ svals @ avals"
  let ?N1 = "MM_Next (MS_Mem ms1)"
  let ?n = "length (IS_Store st)"
  \<comment> \<open>the generated function\<close>
  from generated_body[OF cf body] obtain mf info' u st1 cg' st2 where
    lf: "lookup_fun prog f = Some mf" and info': "fmlookup (TE_Functions genv) f = Some info'"
    and chk': "check_fun_names (fset_of_list (module_fun_names m)) f cf info' \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
               = Inr (u, st1)"
    and mfn: "MF_Name mf = f" and mfp': "MF_Params mf = fun_params cf info'"
    and mfr': "MF_Ret mf = rk_cty (ret_kind (FI_ReturnType info'))" and mfe: "MF_Extern mf = None"
    and lb': "lower_stmts (fun_cg m f cf info') body st1 = Inr ((MF_Body mf, cg'), st2)"
    by blast
  have ii: "info' = info" using info info' by simp
  note chk = chk'[unfolded ii] and mfp = mfp'[unfolded ii] and mfr = mfr'[unfolded ii] and lb = lb'[unfolded ii]
  note bt = generated_body_typed[OF cf body info]
  note len = bt(1) and dist = bt(2)
  from bt(3) obtain env' where typed: "core_statement_list_type (CG_TyEnv ?cgf) NotGhost body = Some env'"
    by blast
  \<comment> \<open>the parameters are bound\<close>
  have lr: "length rvals = length (ret_params info)" using list_all2_lengthD[OF rt] by simp
  have at: "list_all2 val_has_ty avals
              (map snd (map (\<lambda>(x, (ty, vor, _)). (x, param_cty ty vor)) (zip (CF_Args cf) (FI_TmArgs info))))"
    by (rule list_all2_all_nthI) (use la len avt in \<open>simp_all add: split_beta\<close>)
  have st': "list_all2 val_has_ty svals (map snd (map (\<lambda>v. (size_param v, CTy_U64)) (FI_TyArgs info)))"
    by (rule list_all2_all_nthI) (use ls tylen svt in simp_all)
  have vty: "list_all2 val_has_ty ?vals (map snd (fun_params cf info))"
    unfolding fun_params_alt map_append by (intro list_all2_appendI rt st' at)
  have "\<exists>ms0. bind_params enc ?msc (fun_params cf info) ?vals = Some ms0"
  proof (rule bind_params_exists)
    show "length ?vals = length (fun_params cf info)" using list_all2_lengthD[OF vty] by simp
    fix i assume "i < length (fun_params cf info)"
    then show "val_has_ty (?vals ! i) (snd (fun_params cf info ! i))"
      using list_all2_nthD2[OF vty, of i] by simp
  qed
  then obtain ms0 where bp: "bind_params enc ?msc (fun_params cf info) ?vals = Some ms0" by blast
  \<comment> \<open>entering\<close>
  define W where "W = {(a, p, q). \<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref
                           \<and> rrs ! i = Inr (a, p) \<and> avals ! i = MV_Ptr q}"
  define K where "K = FM_Keep fm \<union> {(a, p). \<exists>q. (a, p, q) \<in> FM_Wr fm}"
  define fm0 where "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F1 \<union> {?N1 ..< MM_Next (MS_Mem ms0)},
                               FM_Base := ?N1, FM_StoreBase := ?n, FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>"
  have rbuf0: "ret_kind ?rty = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < ?N1 \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0) (gsz genv enc (ity st (apply_subst subst ?rty))))"
    using rbuf by blast
  have "\<exists>fmn. frame_rel ?cgf fmn stn ms0 \<and> stmt_inv ?cgf fmn stn ms0 \<and> names_ok ms0 st1
           \<and> parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    by (rule call_enter[OF fr si info len dist chk tylen tywk tycp tyrt cok F1 F1b bp lr ls la sv subst
          rbuf0 rnone lvs alen args refs rrsdef evs nal apart ifn ifl ifv lrr fold fm0_def W_def K_def])
  then obtain fmn where frn: "frame_rel ?cgf fmn stn ms0" and sin: "stmt_inv ?cgf fmn stn ms0"
    and nmn: "names_ok ms0 st1"
    and pinv: "parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    by (elim exE conjE)
  note pg = parg_invD[OF pinv]
  have funn: "FM_Fun fmn = f" using pg(1) by (simp add: fm0_def)
  have retn: "FM_Ret fmn = R" using pg(7) by (simp add: fm0_def)
  have tyn: "IS_TyArgs stn = callee_tyargs st info tys" using pg(11) by simp
  \<comment> \<open>the body\<close>
  have pgl: "TE_ProofGoal (CG_TyEnv ?cgf) = None" by (simp add: fun_cg_def module_body_env_for_def)
  have ta: "fmlookup (IS_TyArgs stn) x = None" if "x \<notin> set (FI_TyArgs info)" for x
  proof -
    have "x \<notin> fst ` set (zip (FI_TyArgs info) (map (apply_subst (IS_TyArgs st)) tys))"
      using that by (auto dest: set_zip_leftD)
    then show ?thesis unfolding tyn callee_tyargs_def by (simp add: fmlookup_of_list map_of_eq_None_iff)
  qed
  have szb: "stmts_szok ?cgf stn body" by (rule callee_szok[OF cf body info len frn funn ta])
  have sp: "stmt_post cg' st2 fmn stn ms0 (MF_Body mf) (Return post v)"
    by (rule stmts_simD[OF SS lb frn sin nmn pgl typed bt(4) szb xb])
  from stmt_post_ReturnD[OF sp] obtain msb fm' mv cg'' where
    run: "runs ctx ms0 (MF_Body mf) msb (MO_Return mv)" and nmb: "names_ok msb st2"
    and efb: "ext_frame (frame_R fmn stn ms0 \<union> ret_range cg' fmn stn) (frame_X fmn stn ms0) ms0 msb"
    and fkb: "fm_kept fmn fm' (length (IS_Store stn))"
    and hpb: "FM_Heap fm' \<subseteq> FM_Heap fmn \<union> new_blocks ms0 msb"
    and lnb: "length (IS_Store stn) \<le> length (IS_Store post)"
    and crb: "CG_Ret cg'' = CG_Ret cg'" and ctb: "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')"
    and frb: "frame_rel cg'' fm' post msb" and sib: "stmt_inv cg'' fm' post msb"
    and wlb: "wr_le ms0 (frame_R fm' post msb) (frame_X fm' post msb) (frame_R fmn stn ms0) (frame_X fmn stn ms0)"
    and ro: "ret_ok cg'' fm' post msb v mv"
    by (elim exE conjE)
  from lower_stmts_env[OF lb typed] have e': "CG_TyEnv cg' = env'" and r': "CG_Ret cg' = CG_Ret ?cgf" by blast+
  have rr: "TE_ReturnType (CG_TyEnv ?cgf) = ?rty" unfolding par_cg_full[OF len, symmetric] by (simp add: par_env_ret)
  have cgr: "CG_Ret cg' = ret_kind ?rty" unfolding r' par_cg_full[OF len, symmetric] by simp
  have cgt: "TE_ReturnType (CG_TyEnv cg') = ?rty"
    using core_statement_list_type_fixed_eq[OF typed] rr unfolding e' tyenv_fixed_eq_def by simp
  have cr'': "CG_Ret cg'' = ret_kind ?rty" using crb cgr by simp
  have ct'': "TE_ReturnType (CG_TyEnv cg'') = ?rty" using ctb cgt by simp
  have Rold: "\<forall>r. R = Some r \<longrightarrow> fst r < ?N1" using rbuf rnone by auto
  have retb: "FM_Ret fm' = R" using fkb retn unfolding fm_kept_def by simp
  have spb: "static_parts_eq stn post" using interp_statement_list_static[OF xb] by simp
  have "IS_TyArgs post = IS_TyArgs stn" using spb unfolding static_parts_eq_def by simp
  then have ip: "ity post ?rty = ity st (apply_subst subst ?rty)"
    unfolding tyn subst using callee_ity[OF info tylen fun_sig_tyvars(2)[OF info]] by simp
  \<comment> \<open>the state that the body started in, and the callee's stack list when it returns\<close>
  have nx0: "MM_Next (MS_Mem ms0) = ?N1 + length (fun_params cf info)" using bp_next[OF bp] by simp
  have stk0: "MS_Stack ms0 = rev [?N1 ..< ?N1 + length (fun_params cf info)]" using bp_stack[OF bp] by simp
  have gl0: "MS_Globals ms0 = MS_Globals ms1" using bp_globals[OF bp] by simp
  have glb: "MS_Globals msb = MS_Globals ms1" using ef_globals[OF efb] gl0 by simp
  from ef_stack[OF efb] obtain new where stkb: "MS_Stack msb = new @ MS_Stack ms0"
    and nw: "\<forall>b \<in> set new. MM_Next (MS_Mem ms0) \<le> b \<and> b < MM_Next (MS_Mem msb)
                \<and> fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None"
    by blast
  have ge: "?N1 \<le> b" if "b \<in> set (MS_Stack msb)" for b
    using that nw unfolding stkb stk0 nx0 by auto
  \<comment> \<open>the buffer, which the callee wrote, is live when the body returns\<close>
  have buflive: "\<exists>data. fmlookup (MM_Blocks (MS_Mem msb)) (fst r) = Some data" if Rr: "R = Some r" for r
  proof -
    from Rr rnone have rk: "ret_kind ?rty = RK_Buf" by auto
    from ro obtain bs where "mem_read (MS_Mem msb) (region_ptr r) (gsz genv enc (ity post ?rty)) = Some bs"
      unfolding ret_ok_def cr'' rk ct'' retb Rr by auto
    then show ?thesis by (cases r) (auto simp: mem_read_def region_ptr_def split: option.splits)
  qed
  \<comment> \<open>the state of the call with the buffer as the callee left it\<close>
  have "\<exists>msE :: 'w MState. MS_Globals msE = MS_Globals ms1 \<and> MS_Locals msE = MS_Locals ms1
          \<and> MS_Stack msE = MS_Stack ms1 \<and> MS_World msE = MS_World ms1
          \<and> MM_Next (MS_Mem msE) = ?N1 \<and> mem_wf (MS_Mem msE)
          \<and> (\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b)
          \<and> (\<forall>r. R = Some r \<longrightarrow>
                fmlookup (MM_Blocks (MS_Mem msE)) (fst r) = fmlookup (MM_Blocks (MS_Mem msb)) (fst r))"
  proof (cases R)
    case None
    show ?thesis using fr_mem_wf[OF fr] by (intro exI[of _ ms1]) (simp add: None)
  next
    case (Some r)
    from buflive[OF Some] obtain data where dl: "fmlookup (MM_Blocks (MS_Mem msb)) (fst r) = Some data" by blast
    let ?msE = "ms1 \<lparr> MS_Mem := (MS_Mem ms1) \<lparr> MM_Blocks := fmupd (fst r) data (MM_Blocks (MS_Mem ms1)) \<rparr> \<rparr>"
    have wfE: "mem_wf (MS_Mem ?msE)"
      using fr_mem_wf[OF fr] Rold Some unfolding mem_wf_def by auto
    show ?thesis using wfE dl by (intro exI[of _ ?msE]) (simp add: Some)
  qed
  then obtain msE :: "'w MState" where gE: "MS_Globals msE = MS_Globals ms1" and lE: "MS_Locals msE = MS_Locals ms1"
    and sE: "MS_Stack msE = MS_Stack ms1" and wE: "MS_World msE = MS_World ms1"
    and nxE: "MM_Next (MS_Mem msE) = ?N1" and wfE: "mem_wf (MS_Mem msE)"
    and sameE: "\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and bufE: "\<forall>r. R = Some r \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) (fst r) = fmlookup (MM_Blocks (MS_Mem msb)) (fst r)"
    by (elim exE conjE)
  have liveE: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks (MS_Mem msE)) b \<noteq> None"
  proof (intro allI impI)
    fix b assume lv: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
    show "fmlookup (MM_Blocks (MS_Mem msE)) b \<noteq> None"
    proof (cases "\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r")
      case True
      with sameE lv show ?thesis by simp
    next
      case False
      then obtain r where Rr: "R = Some r" and b: "b = fst r" by blast
      from buflive[OF Rr] bufE Rr show ?thesis unfolding b by auto
    qed
  qed
  define B where "B = {b. \<exists>r. R = Some r \<and> b = fst r}"
  have Bf: "B \<inter> FM_Foot fm = {}" unfolding B_def using rbuf rnone F1 by auto
  have Bb: "B \<subseteq> {..<?N1}" unfolding B_def using Rold by auto
  have Br: "\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r \<notin> B" unfolding B_def using rbuf rnone by auto
  have sameB: "\<forall>b. b \<notin> B \<longrightarrow> fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    unfolding B_def using sameE by blast
  note io = inv_outside[OF fr si Bf Bb Br sameB nxE wfE lE gE sE wE]
  note frE = io(1) and siE = io(2) and RE = io(3) and XE = io(4)
  \<comment> \<open>the callee's final state in the caller's shape\<close>
  define msv where "msv = msb \<lparr> MS_Locals := MS_Locals ms1 \<rparr>"
  define str where "str = restore_scope st post"
  define fmv where "fmv = (fm_cut fm' ?n) \<lparr> FM_Fun := FM_Fun fm, FM_Base := FM_Base fm,
                              FM_StoreBase := FM_StoreBase fm, FM_Ret := FM_Ret fm, FM_Wr := FM_Wr fm,
                              FM_Keep := FM_Keep fm, FM_Foot := FM_Foot fm \<union> (FM_Foot fm' \<inter> {?N1..}) \<rparr>"
  have lenst: "?n \<le> length (IS_Store post)" using lnb pg(12) by simp
  have sps: "static_parts_eq st str"
    unfolding static_parts_eq_def str_def
    using spb[unfolded static_parts_eq_def] fold_process_one_arg_preserves_globals_funs[OF fold]
    by (simp add: cleared_def)
  note cv = call_view[OF fr si frE siE RE XE info len dist tylen F1 F1b bp lr ls la subst rbuf0 rnone lvs alen
                refs rrsdef evs nal ifn ifl ifv lrr fold fm0_def W_def K_def frn sin pinv efb fkb hpb lnb frb sib
                wlb spb cgt gE lE sE wE nxE wfE sameE bufE msv_def str_def fmv_def]
  from call_leave[OF frE siE msv_def lE sE str_def lenst sps cv(3) cv(1) cv(2) cv(4) cv(5) cv(6) refl]
  obtain ms2 where se: "scope_exit ms1 msb = Some ms2"
    and fr2: "frame_rel cg (fm_cut fmv ?n) str ms2" and si2: "stmt_inv cg (fm_cut fmv ?n) str ms2"
    and ef2: "ext_frame (frame_R fm st msE) (frame_X fm st msE) msE ms2"
    and fk2: "fm_kept fm (fm_cut fmv ?n) ?n"
    and hp2: "FM_Heap (fm_cut fmv ?n) \<subseteq> FM_Heap fm \<union> new_blocks msE ms2"
    and wl2: "wr_le msE (frame_R (fm_cut fmv ?n) str ms2) (frame_X (fm_cut fmv ?n) str ms2)
                (frame_R fm st msE) (frame_X fm st msE)"
    and stk2: "MS_Stack ms2 = MS_Stack ms1" and wd2: "MS_World ms2 = MS_World msb"
    and nx2: "MM_Next (MS_Mem ms2) = MM_Next (MS_Mem msb)" and wf2: "mem_wf (MS_Mem ms2)"
    and lk2: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms2)) b
                 = (if b \<in> set (MS_Stack msb) then None else fmlookup (MM_Blocks (MS_Mem msb)) b)"
    by (elim exE conjE)
  let ?fm2 = "fm_cut fmv ?n"
  from se obtain mem2 where ms2: "ms2 = msb \<lparr> MS_Mem := mem2, MS_Locals := MS_Locals ms1, MS_Stack := MS_Stack ms1 \<rparr>"
    unfolding scope_exit_def by (auto split: option.splits)
  have gl2: "MS_Globals ms2 = MS_Globals ms1" unfolding ms2 using glb by simp
  have lc2: "MS_Locals ms2 = MS_Locals ms1" unfolding ms2 by simp
  have nxle: "?N1 \<le> MM_Next (MS_Mem ms2)" unfolding nx2 using ef_next[OF efb] nx0 by simp
  have wd: "IS_World post = MS_World ms2" unfolding wd2 by (rule fr_world[OF frb])
  \<comment> \<open>the call\<close>
  have chkr: "check_return (MF_Ret mf) (MO_Return mv) = Some mv"
    using ro unfolding ret_ok_def cr'' mfr
    by (cases "ret_kind ?rty") (auto simp: check_return_def)
  have bp2: "bind_params enc ?msc (MF_Params mf) ?vals = Some ms0" unfolding mfp by (rule bp)
  have call: "calls ctx ms1 f ?vals ms2 mv"
    by (rule calls_fun[OF _ mfe _ run chkr se]) (simp_all add: ctx_prog ctx_enc lf bp2)
  \<comment> \<open>the return value\<close>
  have retv: "case ret_kind ?rty of
            RK_Scalar cty \<Rightarrow> (\<exists>x. mv = Some x \<and> scalar_val hmap v = Some x \<and> val_has_ty x cty)
          | RK_Unit \<Rightarrow> mv = None
          | RK_Buf \<Rightarrow> mv = None
              \<and> (\<exists>r bs mem0. R = Some r
                    \<and> mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity st (apply_subst subst ?rty))) = Some bs
                    \<and> rep_val genv enc hmap mem0 (ity st (apply_subst subst ?rty)) v bs)"
  proof (cases "ret_kind ?rty")
    case (RK_Scalar cty)
    with ro show ?thesis unfolding ret_ok_def cr'' by simp
  next
    case RK_Unit
    with ro show ?thesis unfolding ret_ok_def cr'' by simp
  next
    case RK_Buf
    from ro RK_Buf obtain r bs mem0 where mvn: "mv = None" and fr': "FM_Ret fm' = Some r"
      and rd: "mem_read (MS_Mem msb) (region_ptr r) (gsz genv enc (ity post ?rty)) = Some bs"
      and rep: "rep_val genv enc hmap mem0 (ity post ?rty) v bs"
      unfolding ret_ok_def cr'' ct'' by auto
    have Rr: "R = Some r" using fr' retb by simp
    have rold: "fst r < ?N1" using Rold Rr by blast
    have "fst r \<notin> set (MS_Stack msb)" using ge[of "fst r"] rold by auto
    then have "fmlookup (MM_Blocks (MS_Mem ms2)) (fst r) = fmlookup (MM_Blocks (MS_Mem msb)) (fst r)"
      using lk2 by simp
    then have rd2: "mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc (ity post ?rty)) = Some bs"
      using rd by (simp add: mem_read_def region_ptr_def)
    show ?thesis unfolding RK_Buf using mvn Rr rd2 rep unfolding ip by auto
  qed
  \<comment> \<open>the conclusions, relative to the state of the call\<close>
  have ef2': "ext_frame (frame_R fm st ms1) (frame_X fm st ms1) msE ms2" using ef2 unfolding RE XE .
  have hp2': "FM_Heap ?fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms1 ms2" using hp2 by (simp add: new_blocks_def nxE)
  have wl2': "wr_le ms1 (frame_R ?fm2 str ms2) (frame_X ?fm2 str ms2) (frame_R fm st ms1) (frame_X fm st ms1)"
    using wl2 unfolding RE XE wr_le_def nxE .
  have foot2: "FM_Foot ?fm2 \<subseteq> FM_Foot fm \<union> {?N1..}" by (auto simp: fmv_def)
  show ?thesis
    apply (rule exI[of _ ms2], rule exI[of _ mv], rule exI[of _ ?fm2], rule exI[of _ msE])
    apply (intro conjI)
    using call gl2 lc2 stk2 nxle wf2 wd gE lE sE nxE wfE sameE liveE
          fr2[unfolded str_def] si2[unfolded str_def] ef2' fk2 hp2' wl2'[unfolded str_def] foot2 retv
    by blast+
qed

end

end
