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
   exit of the callee's frame as the exit of a scope (call_leave).

   And the call loses no block (leak_step): the body lost none, the cells
   that the callee made are owners that Core checked at the end of the body
   (cv_leak), and the exit of the frame is the exit of a scope
   (leak_scope_exit). *)

section \<open>The callee's final state, in the caller's shape, has lost nothing\<close>

(* From the state msE of the call to the callee's final state seen as the
   caller's (fmv, str, msv; SimCallView.thy), when the body lost nothing and
   Core's check of the owners at the end of the body passed. A block that is
   live when the body has returned and is not on the callee's stack list is
   reached by a mutable cell then (the body's leak_step: a block of the
   entry state is a parameter's, on the stack list, or older than the call,
   and then a cell of the caller reached it). That cell is not one that the
   callee made: such a cell is an owner, Core found no allocated value in
   it, and it reaches nothing. And a parameter's cell is not mutable. So it
   is a cell of the caller, which the view has as the callee left it. *)
context call_exit
begin

lemma cv_leak:
  assumes ls: "leak_step fmn stn ms0 fm' post msb" and nl: "\<not> scope_leaks st post"
  shows "leak_step fm st msE fmv str msv"
proof (rule leak_stepI)
  fix a assume "a \<in> FM_Mut fmv" and "length (IS_Store st) \<le> a"
  with ce_mut_lt[of a] show "a |\<in>| IS_Owned str" unfolding cv_mut by simp
next
  fix a assume "a |\<in>| IS_Owned st"
  then show "a |\<in>| IS_Owned str" unfolding str by simp
next
  assume t: tight
  let ?N1 = "MM_Next (MS_Mem ms1)"
  show "acct (mut_reach fm st msE) msE (mut_reach fmv str msv) msv"
  proof (rule acctI)
    fix b assume l: "fmlookup (MM_Blocks (MS_Mem msv)) b \<noteq> None"
      and o: "fmlookup (MM_Blocks (MS_Mem msE)) b \<noteq> None \<Longrightarrow> b \<in> mut_reach fm st msE"
    have lb: "fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None" using l by (simp add: cv_mem)
    show "b \<in> set (MS_Stack msv) \<or> b \<in> mut_reach fmv str msv"
    proof (cases "b \<in> set (MS_Stack msb)")
      case True
      then show ?thesis by (simp add: msv)
    next
      case ns: False
      \<comment> \<open>a block of the entry state is a parameter's, or older than the call\<close>
      have o0: "b \<in> mut_reach fmn stn ms0" if l0: "fmlookup (MM_Blocks (MS_Mem ms0)) b \<noteq> None"
      proof -
        have b1: "b < ?N1"
        proof (rule ccontr)
          assume nb: "\<not> b < ?N1"
          have "b \<in> live_blocks (MS_Mem ms0)" using l0 by (simp add: live_blocks_def)
          from mem_wf_live[OF fr_mem_wf[OF frn] this] have "b < ?N1 + length (fun_params cf info)"
            unfolding ce_next .
          with nb have "b \<in> set (MS_Stack ms0)" using bp_stack[OF bp] by simp
          moreover from ef_stack[OF efb] obtain new where "MS_Stack msb = new @ MS_Stack ms0" by blast
          ultimately show False using ns by simp
        qed
        have l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None" using bp_old[OF bp, of b] b1 l0 by simp
        have lE': "fmlookup (MM_Blocks (MS_Mem msE)) b \<noteq> None"
        proof (cases "\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r")
          case True
          with sameE l1 show ?thesis by simp
        next
          case False
          then obtain r where "R = Some r" and "b = fst r" by blast
          with bufE lb show ?thesis by simp
        qed
        have mr: "mut_reach fm st msE = mut_reach fm st ms1"
          by (rule mut_reach_keeps[OF fr keeps_mono[OF cv_ci(5) F1]])
        from o[OF lE'] have "b \<in> mut_reach fm st ms1" unfolding mr .
        then obtain a where a: "a \<in> FM_Mut fm"
          and ba: "b \<in> cell_reach genv enc (MS_Mem ms1) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
          by (rule mut_reachE)
        note M = mut_ownedD[OF fr_owned[OF fr] a]
        have "cell_reach genv enc (MS_Mem ms0) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
              = cell_reach genv enc (MS_Mem ms1) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
          by (rule cell_reach_frame[OF ce_agree foot_ok_cell[OF fr_foot[OF fr] M(1) M(2)]
                foot_ok_cell_reach[OF fr_foot[OF fr] M(1) M(2)]])
        with ba have "b \<in> cell_reach genv enc (MS_Mem ms0) (FM_Typing fmn ! a) (IS_Store stn ! a) (FM_Regions fmn ! a)"
          unfolding cv_mut0(3,4,5)[OF a] by simp
        then show ?thesis by (rule mut_reachI[OF cv_mut0(1)[OF a]])
      qed
      from acctD[OF ls_acct[OF ls t] lb o0] ns have "b \<in> mut_reach fm' post msb" by blast
      then obtain a where a: "a \<in> FM_Mut fm'"
        and ba: "b \<in> cell_reach genv enc (MS_Mem msb) (FM_Typing fm' ! a) (IS_Store post ! a) (FM_Regions fm' ! a)"
        by (rule mut_reachE)
      have an: "a < length (IS_Store st)"
      proof (rule ccontr)
        assume na: "\<not> a < length (IS_Store st)"
        show False
        proof (cases "length (IS_Store stn) \<le> a")
          case True
          have ow: "a |\<in>| IS_Owned post" by (rule ls_new[OF ls a True])
          have alt: "a < length (IS_Store post)" by (rule mut_len[OF fr_owned[OF frb] a])
          have "\<not> is_allocated (IS_ExternAlloc post) (IS_Store post ! a)"
            using nl ow alt na unfolding scope_leaks_def by auto
          from mut_unalloc_reach[OF frb a this] ba show False by simp
        next
          case False
          then have "a < length (IS_Store stn)" by simp
          from fmk_mut[OF fkb this] a have "a \<in> FM_Mut fm" by (simp add: ce_fields(1))
          from ce_mut_lt[OF this] na show False by simp
        qed
      qed
      have "a \<in> FM_Mut fmv" using a an by (simp add: cv_fmv(11))
      moreover have "b \<in> cell_reach genv enc (MS_Mem msv) (FM_Typing fmv ! a) (IS_Store str ! a) (FM_Regions fmv ! a)"
        using ba an by (simp add: cv_mem cv_fmv(12,13) cv_store)
      ultimately have "b \<in> mut_reach fmv str msv" by (rule mut_reachI)
      then show ?thesis ..
    qed
  qed
qed

end


context codegen_sim
begin

section \<open>The MS_Call\<close>

(* What the MS_Call gives, from the state ms1 in which the arguments have been
   evaluated to the state ms2 after it, for the state st' that Core's call
   returns. The state msE is ms1 with the bytes
   that the callee left in the return buffer: the buffer is outside the
   caller's footprint and its write set, so the caller's relation and
   invariant hold in msE as in ms1 (inv_outside), and the frame clause of
   the call is stated from msE. The call lost no block (leak_step, from
   ms1). *)
definition call_out :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState \<Rightarrow> Region option \<Rightarrow> RetKind
                        \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> FrameMap
                        \<Rightarrow> MVal option \<Rightarrow> bool" where
  "call_out cg fm st st' R rk gty v ms1 msE ms2 fm2 retv \<longleftrightarrow>
       MS_Globals ms2 = MS_Globals ms1 \<and> MS_Locals ms2 = MS_Locals ms1 \<and> MS_Stack ms2 = MS_Stack ms1
       \<and> MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2) \<and> mem_wf (MS_Mem ms2) \<and> IS_World st' = MS_World ms2
       \<and> MS_Globals msE = MS_Globals ms1 \<and> MS_Locals msE = MS_Locals ms1 \<and> MS_Stack msE = MS_Stack ms1
       \<and> MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1) \<and> mem_wf (MS_Mem msE)
       \<and> (\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
             fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b)
       \<and> (\<forall>b. fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks (MS_Mem msE)) b \<noteq> None)
       \<and> frame_rel cg fm2 st' ms2 \<and> stmt_inv cg fm2 st' ms2
       \<and> ext_frame (frame_R fm st ms1) (frame_X fm st ms1) msE ms2
       \<and> fm_kept fm fm2 (length (IS_Store st))
       \<and> FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms1 ms2
       \<and> wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2)
                   (frame_R fm st ms1) (frame_X fm st ms1)
       \<and> FM_Foot fm2 \<subseteq> FM_Foot fm \<union> {MM_Next (MS_Mem ms1)..}
       \<and> (case rk of
            RK_Scalar cty \<Rightarrow> (\<exists>mv. retv = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
          | RK_Unit \<Rightarrow> retv = None
          | RK_Buf \<Rightarrow> retv = None
              \<and> (\<exists>r bs mem0. R = Some r
                    \<and> mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc gty) = Some bs
                    \<and> rep_val genv enc hmap mem0 gty v bs))
       \<and> leak_step fm st ms1 fm2 st' ms2"

lemma call_outD:
  assumes "call_out cg fm st st' R rk gty v ms1 msE ms2 fm2 retv"
  shows co_globals: "MS_Globals ms2 = MS_Globals ms1" and co_locals: "MS_Locals ms2 = MS_Locals ms1"
    and co_stack: "MS_Stack ms2 = MS_Stack ms1"
    and co_next: "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2)" and co_wf: "mem_wf (MS_Mem ms2)"
    and co_world: "IS_World st' = MS_World ms2"
    and co_globalsE: "MS_Globals msE = MS_Globals ms1" and co_localsE: "MS_Locals msE = MS_Locals ms1"
    and co_stackE: "MS_Stack msE = MS_Stack ms1"
    and co_nextE: "MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1)" and co_wfE: "mem_wf (MS_Mem msE)"
    and co_sameE: "\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                     fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and co_liveE: "\<forall>b. fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks (MS_Mem msE)) b \<noteq> None"
    and co_rel: "frame_rel cg fm2 st' ms2" and co_inv: "stmt_inv cg fm2 st' ms2"
    and co_frame: "ext_frame (frame_R fm st ms1) (frame_X fm st ms1) msE ms2"
    and co_kept: "fm_kept fm fm2 (length (IS_Store st))"
    and co_heap: "FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms1 ms2"
    and co_wr: "wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2)
                   (frame_R fm st ms1) (frame_X fm st ms1)"
    and co_foot: "FM_Foot fm2 \<subseteq> FM_Foot fm \<union> {MM_Next (MS_Mem ms1)..}"
    and co_ret: "case rk of
            RK_Scalar cty \<Rightarrow> (\<exists>mv. retv = Some mv \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty)
          | RK_Unit \<Rightarrow> retv = None
          | RK_Buf \<Rightarrow> retv = None
              \<and> (\<exists>r bs mem0. R = Some r
                    \<and> mem_read (MS_Mem ms2) (region_ptr r) (gsz genv enc gty) = Some bs
                    \<and> rep_val genv enc hmap mem0 gty v bs)"
    and co_leak: "leak_step fm st ms1 fm2 st' ms2"
  using assms unfolding call_out_def by blast+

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
    and Tnew: "T \<inter> FM_Foot fm = {}" and TF1: "T \<subseteq> F1"
    and walks: "\<forall>i < length (FI_TmArgs info).
                  param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) \<longrightarrow>
                  (\<exists>e. eval_expr enc ms1 e = Some (avals ! i)
                     \<and> arg_walk cg k T fm st ms1 (args ! i) e
                           (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i))"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and xb: "interp_statement_list d k stn body = Inr (Return post v)"
    and nl: "\<not> scope_leaks st post"
  shows "\<exists>ms2 retv fm2 msE. calls ctx ms1 f (rvals @ svals @ avals) ms2 retv
       \<and> call_out cg fm st (restore_scope st post) R (ret_kind (FI_ReturnType info))
             (ity st (apply_subst subst (FI_ReturnType info))) v ms1 msE ms2 fm2 retv"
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
  have rbne0: "\<forall>r' r. FM_Ret fm = Some r' \<longrightarrow> R = Some r \<longrightarrow> fst r' \<noteq> fst r"
    using rbuf rnone by auto
  from call_enter[OF fr si info len dist chk tylen tywk tycp tyrt cok F1 F1b bp lr ls la sv subst
          rbuf0 rnone rbne0 lvs alen args refs rrsdef evs nal apart Tnew TF1 walks ifn ifl ifv lrr fold fm0_def W_def K_def]
  obtain fmn where frn: "frame_rel ?cgf fmn stn ms0" and sin: "stmt_inv ?cgf fmn stn ms0"
    and nmn: "names_ok ms0 st1"
    and pinv: "parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    and pcs: "pcells (param_cell st ms0 (FM_Foot fm0) ?N1 info subst vs avals)
                 (cleared st info tys) ifargs (length (FI_TmArgs info)) fmn stn"
    and pvars: "\<forall>i < length (FI_TmArgs info). var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i)
                   (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))) (avals ! i)"
    and pnew: "\<forall>x \<in> fst ` set (fun_params cf info). \<exists>cty b. fmlookup (MS_Locals ms0) x = Some (MVar_Scalar cty b)
                   \<and> ?N1 \<le> b \<and> b < MM_Next (MS_Mem ms0)"
    and pret: "ret_kind ?rty = RK_Buf \<longrightarrow>
                 (\<exists>r. R = Some r \<and> var_holds (FM_Foot fm0) ms0 ret_param CTy_CharPtr (MV_Ptr (region_ptr r)))"
    by (elim exE conjE)
  \<comment> \<open>the setting of the entry (SimCallEnterInv.thy)\<close>
  note ce = call_entry.intro[OF codegen_sim_axioms call_entry_axioms.intro[OF fr si info len dist tylen tywk tycp
          tyrt cok F1 F1b bp lr ls la sv subst rbuf0 rnone rbne0 lvs alen args refs rrsdef evs nal apart Tnew TF1
          walks ifn ifl ifv lrr fold fm0_def W_def K_def frn pinv pcs pvars pnew pret]]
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
    and lsb: "leak_step fmn stn ms0 fm' post msb"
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
  note cx = call_exit.intro[OF ce call_exit_axioms.intro[OF efb fkb hpb lnb frb sib wlb spb gE lE sE wE nxE wfE
                sameE bufE msv_def str_def fmv_def]]
  note cv = call_exit.call_view[OF cx]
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
  have wd: "IS_World (restore_scope st post) = MS_World ms2" unfolding wd2 using fr_world[OF frb] by simp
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
  \<comment> \<open>nothing is lost: the body lost nothing, and the frame is left as a scope is\<close>
  have lsv: "leak_step fm st msE fmv str msv" by (rule call_exit.cv_leak[OF cx lsb nl])
  have nlv: "\<not> scope_leaks st str" unfolding scope_leaks_def str_def using lenst by simp
  have seE: "scope_exit msE msv = Some ms2"
    using se unfolding scope_exit_def msv_def by (auto simp: lE sE split: option.splits)
  have efv: "ext_frame (frame_R fm st msE \<union> ret_range cg fm st) (frame_X fm st msE) (msE \<lparr> MS_Stack := [] \<rparr>) msv"
    by (rule ext_frame_mono[OF cv(3)]) simp_all
  have lenv: "?n \<le> length (IS_Store str)" unfolding str_def using lenst by simp
  have rsv: "restore_scope st str = str" unfolding str_def using lenst by simp
  have ls2E: "leak_step fm st msE ?fm2 str ms2"
    using leak_scope_exit[OF frE siE efv cv(4) cv(5) lenv cv(1) cv(2) cv(6) refl refl sps lsv nlv seE]
    unfolding rsv .
  \<comment> \<open>and from the state of the call: the buffer was live there, and no cell reaches it\<close>
  have bufl: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None" if bB: "b \<in> B" for b
  proof -
    from bB obtain r where Rr: "R = Some r" and b: "b = fst r" unfolding B_def by blast
    from Rr rnone have rk: "ret_kind ?rty = RK_Buf" by auto
    from rbuf[rule_format, OF rk] Rr obtain b' where r: "r = (b', 0)"
      and pr: "ptr_range_ok (MS_Mem ms1) (MP_Addr b' 0) (gsz genv enc (ity st (apply_subst subst ?rty)))"
      by auto
    from pr show ?thesis unfolding b r by (auto simp: ptr_range_ok_def split: option.splits)
  qed
  have kE: "keeps (FM_Foot fm) ms1 msE" by (rule keeps_mono[OF call_exit.cv_ci(5)[OF cx] F1])
  have ls2: "leak_step fm st ms1 ?fm2 str ms2"
  proof (rule leak_stepI)
    fix a assume "a \<in> FM_Mut ?fm2" and "length (IS_Store st) \<le> a"
    then show "a |\<in>| IS_Owned str" by (rule ls_new[OF ls2E])
  next
    fix a assume "a < length (IS_Store st)" and "a |\<in>| IS_Owned st"
    then show "a |\<in>| IS_Owned str" by (rule ls_old[OF ls2E])
  next
    assume t: tight
    have mr: "mut_reach fm st msE = mut_reach fm st ms1" by (rule mut_reach_keeps[OF fr kE])
    show "acct (mut_reach fm st ms1) ms1 (mut_reach ?fm2 str ms2) ms2"
    proof (rule acctI)
      fix b assume l: "fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
        and o: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None \<Longrightarrow> b \<in> mut_reach fm st ms1"
      have oE: "b \<in> mut_reach fm st msE" if lE': "fmlookup (MM_Blocks (MS_Mem msE)) b \<noteq> None"
      proof -
        have "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
        proof (cases "b \<in> B")
          case True
          then show ?thesis by (rule bufl)
        next
          case False
          with sameB lE' show ?thesis by simp
        qed
        from o[OF this] show ?thesis unfolding mr .
      qed
      from acctD[OF ls_acct[OF ls2E t] l oE]
      show "b \<in> set (MS_Stack ms2) \<or> b \<in> mut_reach ?fm2 str ms2" .
    qed
  qed
  have "call_out cg fm st (restore_scope st post) R (ret_kind ?rty) (ity st (apply_subst subst ?rty)) v ms1 msE ms2 ?fm2 mv"
    unfolding call_out_def
    apply (intro conjI)
    using gl2 lc2 stk2 nxle wf2 wd gE lE sE nxE wfE sameE liveE
          fr2[unfolded str_def] si2[unfolded str_def] ef2' fk2 hp2' wl2'[unfolded str_def] foot2 retv
          ls2[unfolded str_def]
    by blast+
  with call show ?thesis by blast
qed


section \<open>From the state before the call's statements\<close>

(* The frame clause, the heap blocks and the bound on the write set, relative
   to the state ms before the statements of the call: the return buffer is a
   block that those statements declared. *)
lemma call_finish:
  fixes st st' :: "'w InterpState" and ms ms1 ms2 msE :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and x: "mext ms ms1"
    and co: "call_out cg fm st st' R rk gty v ms1 msE ms2 fm2 retv"
    and Rnew: "\<forall>r. R = Some r \<longrightarrow> MM_Next (MS_Mem ms) \<le> fst r"
  shows "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
    and "FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
    and "wr_le ms (frame_R fm2 st' ms2) (frame_X fm2 st' ms2)
               (frame_R fm st ms) (frame_X fm st ms)"
proof -
  note c = call_outD[OF co]
  note wrs = frame_wr_mext[OF fr si x]
  note wf = fr_mem_wf[OF fr]
  have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr si x])
  have nx: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1)" by (rule mext_next[OF x])
  have same: "\<forall>b < MM_Next (MS_Mem ms). fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
  proof (intro allI impI)
    fix b assume b: "b < MM_Next (MS_Mem ms)"
    have "\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r"
    proof (intro allI impI)
      fix r assume "R = Some r"
      with Rnew have "MM_Next (MS_Mem ms) \<le> fst r" by blast
      with b show "b \<noteq> fst r" by simp
    qed
    with c(12) show "fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b" by blast
  qed
  have stays: "\<forall>b < MM_Next (MS_Mem ms1). fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None
                 \<longrightarrow> fmlookup (MM_Blocks (MS_Mem msE)) b \<noteq> None"
    using c(13) by blast
  have nxE: "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem msE)" using c(10) by simp
  have ef0: "ext_frame {} {} ms msE" by (rule ext_frame_call[OF x wf c(7) c(8) c(9) nxE c(11) same stays])
  have ef1: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms msE" by (rule ext_frame_mono[OF ef0]) simp_all
  have ef2: "ext_frame (frame_R fm st ms) (frame_X fm st ms) msE ms2" using c(16) unfolding wrs .
  have stk: "\<forall>b \<in> set (MS_Stack msE). b \<notin> frame_X fm st ms"
    using si_stack[OF si1] frame_X_heap[OF si] unfolding c(9) by blast
  show "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
    by (rule ext_frame_trans[OF ef1 ef2 wr_le_refl stk wf])
  show "FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms ms2" using c(18) nx by (auto simp: new_blocks_def)
  have wl: "wr_le ms1 (frame_R fm2 st' ms2) (frame_X fm2 st' ms2)
               (frame_R fm st ms) (frame_X fm st ms)"
    using c(19) unfolding wrs .
  show "wr_le ms (frame_R fm2 st' ms2) (frame_X fm2 st' ms2)
               (frame_R fm st ms) (frame_X fm st ms)"
    by (rule wr_le_trans[OF wr_le_refl wl nx])
qed


section \<open>The arguments\<close>

(* The expression of an argument has a value of the parameter's C type. *)
lemma arg_ok_eval_any:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes ok: "arg_ok F st ms pty vor e ty v" and sc: "is_scalar pty \<Longrightarrow> ty = pty"
  shows "\<exists>av. eval_expr enc ms e = Some av \<and> val_has_ty av (param_cty pty vor)"
proof (cases "param_by_ptr pty vor")
  case True
  from ok True have "place_ok F st ms e ty v" by (simp add: arg_ok_def)
  then obtain q where "eval_expr enc ms e = Some (MV_Ptr q)" by (rule place_okE)
  then show ?thesis using True by (simp add: param_cty_def)
next
  case False
  then have v: "vor = Var" and s: "is_scalar pty" by (cases vor; simp add: param_by_ptr_def)+
  from arg_ok_eval[OF ok[unfolded v] sc] show ?thesis unfolding v by simp
qed

(* An lvalue whose base variable is in a cell and that evaluates as a term
   resolves, in the mode that is not writable, to a location of that cell.
   (An lvalue whose base is a global does not resolve.) *)
lemma lvalue_resolves:
  fixes st :: "'w InterpState"
  shows "interp_term d k st lv = Inr v \<Longrightarrow> lvalue_base_name lv = Some y \<Longrightarrow> var_loc st y = Some (CL_Cell a p)
         \<Longrightarrow> \<exists>path. interp_lvalue d k False st lv = Inr (a, path)"
proof (induction k arbitrary: lv v)
  case 0
  then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases lv)
    case (CoreTm_Var x)
    with Suc.prems(2) have "x = y" by simp
    with Suc.prems(3) show ?thesis unfolding CoreTm_Var by (auto simp: var_loc_def split: option.splits)
  next
    case (CoreTm_RecordProj t f)
    from Suc.prems(1) obtain v1 where e: "interp_term d k st t = Inr v1"
      unfolding CoreTm_RecordProj by (auto split: sum.splits)
    from Suc.prems(2) have b: "lvalue_base_name t = Some y" unfolding CoreTm_RecordProj by simp
    from Suc.IH[OF e b Suc.prems(3)] show ?thesis unfolding CoreTm_RecordProj by auto
  next
    case (CoreTm_VariantProj t c)
    from Suc.prems(1) obtain v1 where e: "interp_term d k st t = Inr v1"
      unfolding CoreTm_VariantProj by (auto split: sum.splits)
    from Suc.prems(2) have b: "lvalue_base_name t = Some y" unfolding CoreTm_VariantProj by simp
    from Suc.IH[OF e b Suc.prems(3)] show ?thesis unfolding CoreTm_VariantProj by auto
  next
    case (CoreTm_ArrayProj t idxs)
    from Suc.prems(1) obtain v1 ivs idx where e: "interp_term d k st t = Inr v1"
      and iv: "value_position_list st (interp_term_list d k st idxs) = Inr ivs"
      and ix: "interpret_index_vals ivs = Inr idx"
      unfolding CoreTm_ArrayProj by (auto split: sum.splits CoreValue.splits option.splits)
    from Suc.prems(2) have b: "lvalue_base_name t = Some y" unfolding CoreTm_ArrayProj by simp
    from Suc.IH[OF e b Suc.prems(3)] iv ix show ?thesis unfolding CoreTm_ArrayProj by auto
  next
    case (CoreTm_Cast ty t)
    from Suc.prems(2) obtain ety dims where ty: "ty = CoreTy_Array ety dims"
      and b: "lvalue_base_name t = Some y"
      unfolding CoreTm_Cast by (cases ty) (auto split: if_splits)
    from Suc.prems(1) obtain v1 where e: "interp_term d k st t = Inr v1"
      unfolding CoreTm_Cast ty by (auto simp: Let_def split: sum.splits)
    from Suc.IH[OF e b Suc.prems(3)] show ?thesis unfolding CoreTm_Cast ty by auto
  qed (use Suc.prems in simp_all)
qed

(* The pointer at the base of a walk (the variable's own, or that of the root
   of the tree of a lazy reference) at a read-only location is protected. *)
lemma walk_base_apart_ro:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and lk: "fmlookup (CG_Vars cg) y = Some rep"
    and vl: "var_loc st y = Some loc" and ro: "ro_loc fm loc" and root: "loc_root fm loc = (r, ty0, pb @ pv)"
    and wb: "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
    and nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
  shows "ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms True tyb q0"
proof (cases "\<exists>ll. rep = VR_Lazy ll")
  case False
  then have nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll" by simp
  with nl have pv: "pv = []" by simp
  have root': "loc_root fm loc = (r, ty0, pb)" using root pv by simp
  have wb': "walk_base fm st ms rep r ty0 pb q0 tyb vb" using wb rep_base_not_lazy[OF nlz] by simp
  show ?thesis by (rule base_ptr_apart_ro[OF fr si lk nlz vl ro root' wb'])
next
  case True
  then obtain ll where rep: "rep = VR_Lazy ll" by blast
  from lzt rep have tb: "tyb = ity st (ll_base_ty ll)" by simp
  have wb': "walk_base fm st ms (ll_base ll) r ty0 pb q0 tyb vb" using wb rep by simp
  from walk_baseD(1)[OF wb'] obtain a0 where ra: "rep_addr (ll_base ll) = Some a0"
    and ev0: "eval_expr enc ms a0 = Some (MV_Ptr q0)" by blast
  note rat = walk_baseD(2)[OF wb'] and tpb = walk_baseD(4)[OF wb']
  have rt: "ro_loc fm loc = True" using ro by simp
  have buf: ?thesis if p0: "pb = []" and q0: "q0 = region_ptr r"
  proof -
    from tpb p0 have tb0: "tyb = ty0" by simp
    from ro_root_prot[OF fr si vl ro root] obtain v0 where va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
      and po: "prot_ok fm st ms ty0 v0 r" by blast
    obtain b off where r: "r = (b, off)" by (cases r)
    have rp: "region_ptr r = MP_Addr b off" unfolding r region_ptr_def by simp
    note pi = po[unfolded prot_ok_in r]
    from va obtain bs where rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc ty0) = Some bs"
      and rpv: "rep_val genv enc hmap (MS_Mem ms) ty0 v0 bs" unfolding val_at_def by blast
    have pa: "prot_at (frame_R fm st ms) (frame_X fm st ms) (MS_Mem ms) ty0 v0 (MP_Addr b off)"
      by (rule prot_in_at[OF pi rd[unfolded rp] rpv rpv])
    show ?thesis unfolding tb0 q0 rp by (rule prot_at_apart[OF va[unfolded rp] pa])
  qed
  show ?thesis
  proof (cases "ll_base ll")
    case (VR_Ptr n)
    from ra have a0: "a0 = ME_Var n" unfolding VR_Ptr by simp
    from rat[unfolded VR_Ptr] obtain q where vh: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)" by auto
    from var_holds_eval(1)[OF vh] ev0 have q: "q = q0" unfolding a0 by simp
    from pa_lazy[OF si_apart[OF si] lk[unfolded rep] VR_Ptr vl vh[unfolded q]] show ?thesis unfolding rt tb .
  next
    case (VR_Buf n)
    from rat[unfolded VR_Buf] obtain b where p0: "pb = []"
      and lkb: "MiniCSemantics.lookup_var ms n = Some (MVar_Buf b)" and r: "r = (b, 0)" by auto
    from ra have a0: "a0 = ME_AddrOf n" unfolding VR_Buf by simp
    from ev0 lkb have q0: "q0 = region_ptr r" unfolding a0 r region_ptr_def by simp
    show ?thesis by (rule buf[OF p0 q0])
  next
    case (VR_Scalar n c)
    from rat[unfolded VR_Scalar] obtain b where p0: "pb = []"
      and lkb: "MiniCSemantics.lookup_var ms n = Some (MVar_Scalar c b)" and r: "r = (b, 0)" by auto
    from ra have a0: "a0 = ME_AddrOf n" unfolding VR_Scalar by simp
    from ev0 lkb have q0: "q0 = region_ptr r" unfolding a0 r region_ptr_def by simp
    show ?thesis by (rule buf[OF p0 q0])
  next
    case (VR_Lazy l2)
    with ra show ?thesis by simp
  qed
qed

(* The expression e evaluates to a place of v in the blocks of N, which are
   new: the storage of an argument that is not an lvalue. *)
definition arg_new :: "nat set \<Rightarrow> nat set \<Rightarrow> 'w MState \<Rightarrow> MExpr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "arg_new F N ms e ty v \<longleftrightarrow>
     stable (F \<union> N) ms e \<and> (\<exists>q. eval_expr enc ms e = Some (MV_Ptr q) \<and> val_at N ms q ty v)"

lemma arg_new_later:
  fixes ms ms' :: "'w MState"
  assumes an: "arg_new F N ms e ty v" and kp: "keeps (F \<union> N) ms ms'" and sub: "N \<subseteq> N'"
  shows "arg_new F N' ms' e ty v"
proof -
  from an obtain q where stb: "stable (F \<union> N) ms e" and ev: "eval_expr enc ms e = Some (MV_Ptr q)"
    and va: "val_at N ms q ty v" unfolding arg_new_def by blast
  note sk = stable_keeps[OF stb kp]
  have FN: "F \<union> N \<subseteq> F \<union> N'" using sub by blast
  have kn: "keeps N ms ms'" by (rule keeps_mono[OF kp]) simp
  have va': "val_at N' ms' q ty v" by (rule val_at_mono[OF val_at_keeps[OF va kn] sub])
  show ?thesis unfolding arg_new_def using stable_mono[OF sk(1) FN] sk(2) ev va' by auto
qed

(* The list of arguments once more (call_args_sim, call_args_loc,
   call_args_walk): an argument that is passed by pointer and is not an
   lvalue is in storage of its own, the second conclusion of the place
   claim, in the state after all the arguments. *)
lemma call_args_new:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm"
  shows "cg_mapM (lower_arg cg) (zip args ps) s = Inr (argsL, s')
    \<Longrightarrow> frame_rel cg fm st ms \<Longrightarrow> names_ok ms s
    \<Longrightarrow> length ps = length args \<Longrightarrow> length tys = length args \<Longrightarrow> length vs = length args
    \<Longrightarrow> \<forall>i < length args. core_term_type (CG_TyEnv cg) NotGhost (args ! i) = Some (tys ! i)
                           \<and> term_szok cg st (args ! i) \<and> interp_term d k st (args ! i) = Inr (vs ! i)
    \<Longrightarrow> \<exists>ms'. runs ctx ms (concat (map fst argsL)) ms' MO_Normal \<and> mext ms ms'
            \<and> (\<forall>i < length args. param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow> \<not> is_lvalue (args ! i) \<longrightarrow>
                    arg_new (FM_Foot fm) (new_blocks ms ms') ms' (snd (argsL ! i)) (ity st (tys ! i)) (vs ! i))"
proof (induction args arbitrary: ps tys vs s argsL ms)
  case Nil
  from Nil.prems(1) have "argsL = []" by simp
  then show ?case by (intro exI[of _ ms]) simp
next
  case (Cons a args)
  note low = Cons.prems(1) and fr = Cons.prems(2) and nm = Cons.prems(3)
  from Cons.prems(4) obtain p ps' where ps: "ps = p # ps'" and lps: "length ps' = length args"
    by (cases ps) auto
  from Cons.prems(5) obtain ty1 tys' where tys: "tys = ty1 # tys'" and ltys: "length tys' = length args"
    by (cases tys) auto
  from Cons.prems(6) obtain v1 vs' where vs: "vs = v1 # vs'" and lvs: "length vs' = length args"
    by (cases vs) auto
  obtain pty vor g where p: "p = (pty, vor, g)" by (rule prod_cases3)
  from Cons.prems(7)[rule_format, of 0] have ty1: "core_term_type (CG_TyEnv cg) NotGhost a = Some ty1"
    and sz1: "term_szok cg st a" and ev1: "interp_term d k st a = Inr v1"
    unfolding tys vs by simp_all
  have rest: "\<forall>i < length args. core_term_type (CG_TyEnv cg) NotGhost (args ! i) = Some (tys' ! i)
                           \<and> term_szok cg st (args ! i) \<and> interp_term d k st (args ! i) = Inr (vs' ! i)"
  proof (intro allI impI)
    fix i assume "i < length args"
    then have "Suc i < length (a # args)" by simp
    from Cons.prems(7)[rule_format, OF this]
    show "core_term_type (CG_TyEnv cg) NotGhost (args ! i) = Some (tys' ! i)
          \<and> term_szok cg st (args ! i) \<and> interp_term d k st (args ! i) = Inr (vs' ! i)"
      unfolding tys vs by simp
  qed
  from low obtain r1 s1 rs' where
    low1: "(if param_by_ptr pty vor then lower_addr cg a else lower_term cg a) s = Inr (r1, s1)"
    and low2: "cg_mapM (lower_arg cg) (zip args ps') s1 = Inr (rs', s')" and aL: "argsL = r1 # rs'"
    unfolding ps p by (auto elim!: cg_bind_InrE)
  obtain S1 e1 where r1: "r1 = (S1, e1)" by (cases r1)
  \<comment> \<open>the first argument\<close>
  have "\<exists>ms1. runs ctx ms S1 ms1 MO_Normal \<and> mext ms ms1 \<and> names_ok ms1 s1
            \<and> (param_by_ptr pty vor \<longrightarrow> \<not> is_lvalue a \<longrightarrow>
                 arg_new (FM_Foot fm) (new_blocks ms ms1) ms1 e1 (ity st ty1) v1)"
  proof (cases "param_by_ptr pty vor")
    case True
    with low1 have la: "lower_addr cg a s = Inr ((S1, e1), s1)" unfolding r1 by simp
    from PL[unfolded place_sim_def, rule_format, OF la fr nm ty1 sz1 ev1] obtain ms1 where
      run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
      and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 ty1 v1"
      and nw: "\<not> is_lvalue a \<longrightarrow>
                 (\<exists>q. eval_expr enc ms1 e1 = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms1) ms1 q (ity st ty1) v1)"
      by (elim exE conjE)
    have "\<not> is_lvalue a \<longrightarrow> arg_new (FM_Foot fm) (new_blocks ms ms1) ms1 e1 (ity st ty1) v1"
      using nw po unfolding arg_new_def place_ok_def by blast
    with run1 ext1 nm1 show ?thesis by blast
  next
    case False
    with low1 have lt: "lower_term cg a s = Inr ((S1, e1), s1)" unfolding r1 by simp
    from term_simD[OF T lt fr nm ty1 sz1 ev1] obtain ms1 where
      "runs ctx ms S1 ms1 MO_Normal" "mext ms ms1" "names_ok ms1 s1"
      by blast
    then show ?thesis using False by auto
  qed
  then obtain ms1 where run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1"
    and nm1: "names_ok ms1 s1"
    and an1: "param_by_ptr pty vor \<longrightarrow> \<not> is_lvalue a \<longrightarrow>
                arg_new (FM_Foot fm) (new_blocks ms ms1) ms1 e1 (ity st ty1) v1"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  \<comment> \<open>the others\<close>
  from Cons.IH[OF low2 fr1 nm1 lps ltys lvs rest] obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs')) ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and an2: "\<forall>i < length args. param_by_ptr (fst (ps' ! i)) (fst (snd (ps' ! i))) \<longrightarrow> \<not> is_lvalue (args ! i) \<longrightarrow>
                arg_new (FM_Foot fm) (new_blocks ms1 ms2) ms2 (snd (rs' ! i)) (ity st (tys' ! i)) (vs' ! i)"
    by blast
  have run: "runs ctx ms (concat (map fst argsL)) ms2 MO_Normal"
    unfolding aL r1 using runs_append[OF run1 run2] by simp
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have n1: "new_blocks ms ms1 \<subseteq> new_blocks ms ms2" and n2: "new_blocks ms1 ms2 \<subseteq> new_blocks ms ms2"
    using new_blocks_foot_Un(2)[OF ext1 ext2] by blast+
  have an: "\<forall>i < length (a # args). param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow>
               \<not> is_lvalue ((a # args) ! i) \<longrightarrow>
               arg_new (FM_Foot fm) (new_blocks ms ms2) ms2 (snd (argsL ! i)) (ity st (tys ! i)) (vs ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length (a # args)" and bp: "param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i)))"
      and nlv: "\<not> is_lvalue ((a # args) ! i)"
    show "arg_new (FM_Foot fm) (new_blocks ms ms2) ms2 (snd (argsL ! i)) (ity st (tys ! i)) (vs ! i)"
    proof (cases i)
      case 0
      from bp have "param_by_ptr pty vor" unfolding 0 ps p by simp
      moreover from nlv have "\<not> is_lvalue a" unfolding 0 by simp
      ultimately have a1: "arg_new (FM_Foot fm) (new_blocks ms ms1) ms1 e1 (ity st ty1) v1" using an1 by simp
      show ?thesis unfolding 0 aL r1 tys vs
        using arg_new_later[OF a1 later_keeps[OF fr ext1 ext2] n1] by simp
    next
      case (Suc j)
      with i have j: "j < length args" by simp
      from bp have "param_by_ptr (fst (ps' ! j)) (fst (snd (ps' ! j)))" unfolding Suc ps by simp
      moreover from nlv have "\<not> is_lvalue (args ! j)" unfolding Suc by simp
      ultimately have a2: "arg_new (FM_Foot fm) (new_blocks ms1 ms2) ms2 (snd (rs' ! j))
                             (ity st (tys' ! j)) (vs' ! j)" using an2 j by simp
      show ?thesis unfolding Suc aL tys vs
        using arg_new_later[OF a2 keeps_refl n2] by simp
    qed
  qed
  show ?case using run ext an by (intro exI[of _ ms2]) simp
qed

(* The list of arguments: call_args_loc, and for every argument what keeps a
   by-value argument that is passed by pointer apart from the targets
   (arg_apart, SimCallEnterInv.thy). By what the argument is:
    - not an lvalue: in new blocks with what it reaches (call_args_new), and
      the write set is in the footprint;
    - an lvalue whose base variable is at a read-only location (a const
      cell, an alias cell, a global): the pointer of the base is protected
      (the sharing clause for a cell with bytes of its own or a global,
      clause 8 of the invariant for a pointer variable), and a part of a
      protected value is protected (prot_at_walk along the walk of
      call_args_walk; the descriptor of a view that a cast made on the way
      is in a new block);
    - an lvalue whose base variable is in a mutable cell: it resolves in
      the mode that is not writable (lvalue_resolves), to a location of that
      cell, and the address is a place of it (call_args_loc). *)
lemma call_args_apart:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and LV: "\<And>tm. lvalue_sim k tm"
    and TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
    and lm: "cg_mapM (lower_arg cg) (zip args ps) s = Inr (argsL, s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and l1: "length ps = length args" and l2: "length tys = length args" and l3: "length vs = length args"
    and pre: "\<forall>i < length args. core_term_type (CG_TyEnv cg) NotGhost (args ! i) = Some (tys ! i)
                           \<and> term_szok cg st (args ! i) \<and> interp_term d k st (args ! i) = Inr (vs ! i)"
  shows "\<exists>ms'. runs ctx ms (concat (map fst argsL)) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
            \<and> length argsL = length args
            \<and> (\<forall>i < length args. arg_ok (FM_Foot fm \<union> new_blocks ms ms') st ms'
                                    (fst (ps ! i)) (fst (snd (ps ! i))) (snd (argsL ! i)) (tys ! i) (vs ! i))
            \<and> (\<forall>i < length args. param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow>
                    arg_loc k (FM_Foot fm \<union> new_blocks ms ms') fm st ms' (args ! i) (snd (argsL ! i)))
            \<and> (\<forall>i < length args. \<forall>av. eval_expr enc ms' (snd (argsL ! i)) = Some av \<longrightarrow>
                    arg_apart k (FM_Foot fm \<union> new_blocks ms ms') fm st ms' (fst (ps ! i)) (fst (snd (ps ! i)))
                      (args ! i) av (ity st (tys ! i)) (vs ! i))"
proof -
  from call_args_loc[OF T PL LV lm fr nm l1 l2 l3 pre] obtain ms1 where
    run1: "runs ctx ms (concat (map fst argsL)) ms1 MO_Normal" and x1: "mext ms ms1"
    and nm1: "names_ok ms1 s'" and lenL: "length argsL = length args"
    and ok: "\<forall>i < length args. arg_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1
                (fst (ps ! i)) (fst (snd (ps ! i))) (snd (argsL ! i)) (tys ! i) (vs ! i)"
    and loc: "\<forall>i < length args. param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow>
                arg_loc k (FM_Foot fm \<union> new_blocks ms ms1) fm st ms1 (args ! i) (snd (argsL ! i))"
    by (elim exE conjE)
  from call_args_walk[OF T PL TS lm fr nm l1 l2 l3 pre] obtain msw where
    runw: "runs ctx ms (concat (map fst argsL)) msw MO_Normal"
    and aww: "\<forall>i < length args. param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow>
                arg_walk cg k (new_blocks ms msw) fm st msw (args ! i) (snd (argsL ! i))
                  (ity st (tys ! i)) (vs ! i)"
    by blast
  have mw: "msw = ms1" by (rule runs_det(1)[OF runw run1])
  from call_args_new[OF T PL lm fr nm l1 l2 l3 pre] obtain msn where
    runn: "runs ctx ms (concat (map fst argsL)) msn MO_Normal"
    and ann: "\<forall>i < length args. param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow> \<not> is_lvalue (args ! i) \<longrightarrow>
                arg_new (FM_Foot fm) (new_blocks ms msn) msn (snd (argsL ! i)) (ity st (tys ! i)) (vs ! i)"
    by blast
  have mn: "msn = ms1" by (rule runs_det(1)[OF runn run1])
  let ?T = "new_blocks ms ms1"
  let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1"
  let ?R = "frame_R fm st ms1" and ?X = "frame_X fm st ms1"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr x1])
  have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr si x1])
  have fb: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}" by (rule fr_foot_below[OF fr])
  have TF: "?T \<inter> FM_Foot fm = {}" using fb by (auto simp: new_blocks_def)
  have RF: "b \<in> FM_Foot fm" if "(MP_Addr b off, n) \<in> ?R" for b off n by (rule frame_R_foot[OF fr1 si1 that])
  have XF: "?X \<subseteq> FM_Foot fm" by (rule frame_X_foot[OF fr1 si1])
  have TR: "b \<notin> ?T" if "(MP_Addr b off, n) \<in> ?R" for b off n using RF[OF that] TF by blast
  have TX: "?T \<inter> ?X = {}" using XF TF by blast
  have ap: "arg_apart k ?F1 fm st ms1 (fst (ps ! i)) (fst (snd (ps ! i))) (args ! i) av (ity st (tys ! i)) (vs ! i)"
    if i: "i < length args" and eav: "eval_expr enc ms1 (snd (argsL ! i)) = Some av" for i av
    unfolding arg_apart_def
  proof (intro impI)
    let ?pty = "fst (ps ! i)" and ?e = "snd (argsL ! i)" and ?ty = "ity st (tys ! i)"
    let ?v = "vs ! i" and ?a = "args ! i"
    assume vr: "fst (snd (ps ! i)) = Var" and ns: "\<not> is_scalar ?pty"
    have bp: "param_by_ptr ?pty (fst (snd (ps ! i)))" using ns by (simp add: param_by_ptr_def)
    from ok[rule_format, OF i] bp have po: "place_ok ?F1 st ms1 ?e (tys ! i) ?v" by (simp add: arg_ok_def)
    then obtain q where eq: "eval_expr enc ms1 ?e = Some (MV_Ptr q)" and vq: "val_at ?F1 ms1 q ?ty ?v"
      unfolding place_ok_def by blast
    from vq have "ptr_in ?F1 q" unfolding val_at_def by blast
    then obtain b off where q: "q = MP_Addr b off" and bF: "b \<in> ?F1" by (rule ptr_in_AddrE)
    have avq: "av = MV_Ptr (MP_Addr b off)" using eav eq q by simp
    have alt: "(\<exists>adr path. interp_lvalue d k False st ?a = Inr (adr, path) \<and> adr \<in> FM_Mut fm
                   \<and> lv_place ?F1 fm ms1 adr path (MP_Addr b off))
               \<or> prot_ok fm st ms1 ?ty ?v (b, off)"
    proof (cases "lvalue_base_name ?a")
      case None
      then have nlv: "\<not> is_lvalue ?a" by (simp add: is_lvalue_def)
      from ann[unfolded mn, rule_format, OF i bp nlv] obtain q' where
        eq': "eval_expr enc ms1 ?e = Some (MV_Ptr q')" and vn: "val_at ?T ms1 q' ?ty ?v"
        unfolding arg_new_def by blast
      from eq eq' q have q': "q' = MP_Addr b off" by simp
      from vn[unfolded q' val_at_def] obtain bs where pin: "ptr_in ?T (MP_Addr b off)"
        and rd: "mem_read (MS_Mem ms1) (MP_Addr b off) (gsz genv enc ?ty) = Some bs"
        and rb: "reach_blocks genv enc (MS_Mem ms1) ?ty ?v bs \<subseteq> ?T" by blast
      from pin have bT: "b \<in> ?T" by (rule ptr_in_AddrE) simp
      have rp: "region_ptr (b, off) = MP_Addr b off" by (simp add: region_ptr_def)
      have rbytes: "region_bytes genv enc (MS_Mem ms1) ?ty (b, off) = Some bs"
        unfolding region_bytes_def rp by (rule rd)
      have crb: "cell_reach genv enc (MS_Mem ms1) ?ty ?v (b, off) = reach_blocks genv enc (MS_Mem ms1) ?ty ?v bs"
        unfolding cell_reach_def rbytes by simp
      have "prot_in ?R ?X (MS_Mem ms1) ?ty ?v (b, off)"
      proof (rule prot_in_blocks[where B = "FM_Foot fm"])
        show "fst (b, off) \<notin> FM_Foot fm" using bT TF by auto
        show "cell_reach genv enc (MS_Mem ms1) ?ty ?v (b, off) \<inter> FM_Foot fm = {}"
          unfolding crb using rb TF by blast
        show "b' \<in> FM_Foot fm" if "(MP_Addr b' off', n) \<in> ?R" for b' off' n by (rule RF[OF that])
        show "?X \<subseteq> FM_Foot fm" by (rule XF)
      qed
      then show ?thesis unfolding prot_ok_in by blast
    next
      case (Some y)
      from aww[unfolded mw, rule_format, OF i bp] have aw: "arg_walk cg k ?T fm st ms1 ?a ?e ?ty ?v" .
      from aw Some obtain qw rep loc r ty0 v0 pb pv rest q0 tyb vb where
        ev: "eval_expr enc ms1 ?e = Some (MV_Ptr qw)" and stb: "stable (FM_Foot fm \<union> ?T) ms1 ?e"
        and lk: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
        and root: "loc_root fm loc = (r, ty0, pb @ pv)"
        and va: "val_at (FM_Foot fm) ms1 (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
        and lval: "loc_value st loc = get_value_at_path v0 (pb @ pv)"
        and gvb: "get_value_at_path v0 pb = Inr vb"
        and wb: "walk_base fm st ms1 (rep_base rep) r ty0 pb q0 tyb vb"
        and gv: "get_value_at_path vb rest = Inr ?v" and tp: "type_at_path genv tyb rest = Some ?ty"
        and pl: "place_ofT ?T (FM_Foot fm \<union> ?T) genv enc (MS_Mem ms1) tyb q0 rest qw"
        and cl: "\<forall>w adr path. interp_lvalue d k w st ?a = Inr (adr, path) \<longrightarrow>
                    cell_loc fm adr path = (r, ty0, pb @ rest)"
        and nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
        and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
        by (rule arg_walkE)
      have qw: "qw = MP_Addr b off" using eq q ev by simp
      show ?thesis
      proof (cases "ro_loc fm loc")
        case True
        have bap: "ptr_apart (FM_Foot fm) ?R ?X ms1 True tyb q0"
          by (rule walk_base_apart_ro[OF fr1 si1 lk vl True root wb nl lzt])
        have pa0: "prot_at ?R ?X (MS_Mem ms1) tyb vb q0" by (rule apart_prot_at[OF bap walk_baseD(5)[OF wb]])
        have pa1: "prot_at ?R ?X (MS_Mem ms1) ?ty ?v qw" by (rule prot_at_walk[OF TR TX pl pa0 gv tp])
        from prot_at_in[OF pa1[unfolded qw]] show ?thesis unfolding prot_ok_in by blast
      next
        case False
        then obtain c p where lc: "loc = CL_Cell c p" and cm: "c \<in> FM_Mut fm" by (cases loc) simp_all
        have evi: "interp_term d k st ?a = Inr ?v" using pre[rule_format, OF i] by blast
        from lvalue_resolves[OF evi Some vl[unfolded lc]] obtain path where
          lv: "interp_lvalue d k False st ?a = Inr (c, path)" by blast
        from loc[rule_format, OF i bp, unfolded arg_loc_def, rule_format, OF lv] obtain q2 where
          eq2: "eval_expr enc ms1 ?e = Some (MV_Ptr q2)" and lp: "lv_place ?F1 fm ms1 c path q2" by blast
        from eq eq2 q have "q2 = MP_Addr b off" by simp
        with lv cm lp show ?thesis by blast
      qed
    qed
    show "\<exists>b off. av = MV_Ptr (MP_Addr b off)
           \<and> ((\<exists>adr path. interp_lvalue d k False st ?a = Inr (adr, path) \<and> adr \<in> FM_Mut fm
                  \<and> lv_place ?F1 fm ms1 adr path (MP_Addr b off))
              \<or> prot_ok fm st ms1 ?ty ?v (b, off))"
      using avq alt by blast
  qed
  show ?thesis
    apply (rule exI[of _ ms1])
    using run1 x1 nm1 lenL ok loc ap by blast
qed


section \<open>The call site\<close>

end

(* What holds at the MS_Call of a function of the module, in the state ms1 in
   which the arguments have been evaluated, whatever the callee is: the
   caller's relation and invariant; the type arguments and their sizes
   (svals); the return buffer (rvals, R); the values vs of the arguments and
   their expressions' values avals; for a ref argument the location that it
   resolved to and the place that is passed; the outcome of the aliasing
   check; and what is apart from what (arg_apart, arg_walk). F1 is the
   caller's footprint with the blocks T that the statements of the call
   allocated. These are the hypotheses of call_run about the arguments;
   call_mid_site establishes them, for a function with a body and for an
   extern function. *)
locale call_site = codegen_sim m cnames mainName prog enc P hmap d ctx tight
  for m and cnames and mainName and prog and enc and P and hmap and d and ctx :: "'w MContext" and tight +
  fixes cg :: CGEnv and fm :: FrameMap and st :: "'w InterpState" and ms1 :: "'w MState"
    and f :: string and info :: FunInfo and tys :: "CoreType list"
    and args :: "CoreTerm list" and vs :: "CoreValue list" and rvals svals avals :: "MVal list"
    and rrs :: "(InterpError + nat \<times> LValuePath list) list" and subst :: TypeSubst
    and R :: "Region option" and F1 T :: "nat set" and k :: nat
  assumes fr: "frame_rel cg fm st ms1" and si: "stmt_inv cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and szt: "\<forall>ty \<in> set tys. szok st ty"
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
    and Tnew: "T \<inter> FM_Foot fm = {}" and TF1: "T \<subseteq> F1"
    and walks: "\<forall>i < length (FI_TmArgs info).
                  param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) \<longrightarrow>
                  (\<exists>e. eval_expr enc ms1 e = Some (avals ! i)
                     \<and> arg_walk cg k T fm st ms1 (args ! i) e
                           (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"

context codegen_sim
begin

(* The statements of the arguments, from the state msd after the declaration
   of the return buffer or of the result variable (as call_mid_args,
   SimCallClaim.thy, for the form without ref parameters): they run to a
   state in which the call site is as call_site says. *)
lemma call_mid_site:
  fixes st :: "'w InterpState" and msd :: "'w MState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and LV: "\<And>tm. lvalue_sim k tm"
    and TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
    and fr: "frame_rel cg fm st msd" and si: "stmt_inv cg fm st msd" and nm: "names_ok msd s1"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and sza: "\<forall>t \<in> set args. term_szok cg st t" and szt: "\<forall>ty \<in> set tys. szok st ty"
    and lm: "cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s')"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rv: "\<forall>ms'. mext msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some rvals"
    and rt: "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem msd)
                      \<and> b \<notin> FM_Foot fm \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                      \<and> ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and lvs: "length vs = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and refok: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p))"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
  shows "\<exists>ms1 svals avals. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
       \<and> names_ok ms1 s'
       \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some (rvals @ svals @ avals)
       \<and> call_site m cnames mainName prog enc P hmap d ctx tight cg fm st ms1 f info tys args vs rvals svals avals
            rrs subst R (FM_Foot fm \<union> new_blocks msd ms1) (new_blocks msd ms1) k"
proof -
  let ?env = "CG_TyEnv cg"
  let ?ps = "FI_TmArgs info"
  let ?n = "length ?ps"
  have ginfo: "fmlookup (TE_Functions genv) f = Some info" using info same_tablesD(4)[OF fr_tables[OF fr]] by simp
  from cat have tylen: "length tys = length (FI_TyArgs info)" and alen: "length args = ?n"
    and tywk: "list_all (is_well_kinded ?env) tys"
    and aty: "\<forall>i < length args. core_term_type ?env NotGhost (args ! i) = Some (apply_subst subst (fst (?ps ! i)))"
    unfolding call_args_typed_def subst by blast+
  \<comment> \<open>the arguments\<close>
  define tyl where "tyl = map (\<lambda>p. apply_subst subst (fst p)) ?ps"
  have pre: "\<forall>i < length args. core_term_type ?env NotGhost (args ! i) = Some (tyl ! i)
               \<and> term_szok cg st (args ! i) \<and> interp_term d k st (args ! i) = Inr (vs ! i)"
    using aty sza evs alen by (simp add: tyl_def)
  have l2: "length tyl = length args" using alen by (simp add: tyl_def)
  have l3: "length vs = length args" using lvs alen by simp
  from call_args_apart[OF T PL LV TS lm fr si nm alen[symmetric] l2 l3 pre] obtain ms1 where
    run1: "runs ctx msd (concat (map fst argsL)) ms1 MO_Normal" and x1: "mext msd ms1"
    and nm1: "names_ok ms1 s'" and lenL: "length argsL = length args"
    and ok: "\<forall>i < length args. arg_ok (FM_Foot fm \<union> new_blocks msd ms1) st ms1
                (fst (?ps ! i)) (fst (snd (?ps ! i))) (snd (argsL ! i)) (tyl ! i) (vs ! i)"
    and loc: "\<forall>i < length args. param_by_ptr (fst (?ps ! i)) (fst (snd (?ps ! i))) \<longrightarrow>
                arg_loc k (FM_Foot fm \<union> new_blocks msd ms1) fm st ms1 (args ! i) (snd (argsL ! i))"
    and apt: "\<forall>i < length args. \<forall>av. eval_expr enc ms1 (snd (argsL ! i)) = Some av \<longrightarrow>
                arg_apart k (FM_Foot fm \<union> new_blocks msd ms1) fm st ms1 (fst (?ps ! i)) (fst (snd (?ps ! i)))
                  (args ! i) av (ity st (tyl ! i)) (vs ! i)"
    by (elim exE conjE)
  let ?F1 = "FM_Foot fm \<union> new_blocks msd ms1"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr x1])
  have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr si x1])
  have F1: "FM_Foot fm \<subseteq> ?F1" by blast
  have F1b: "?F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}" by (rule foot_new_below[OF fr x1])
  have tyli: "tyl ! i = apply_subst subst (fst (?ps ! i))" if "i < ?n" for i using that by (simp add: tyl_def)
  have oki: "arg_ok ?F1 st ms1 (fst (?ps ! i)) (fst (snd (?ps ! i))) (snd (argsL ! i))
               (apply_subst subst (fst (?ps ! i))) (vs ! i)"
    if i: "i < ?n" for i
    using ok[rule_format, of i] i alen by (simp add: tyl_def)
  have sc: "apply_subst subst pty = pty" if "is_scalar pty" for pty
  proof -
    from that obtain c where "scalar_ty pty = Some c" by auto
    then show ?thesis by (rule scalar_ty_ity)
  qed
  define avals where "avals = map (\<lambda>e. the (eval_expr enc ms1 e)) (map snd argsL)"
  have la: "length avals = ?n" using lenL alen by (simp add: avals_def)
  have av: "eval_expr enc ms1 (snd (argsL ! i)) = Some (avals ! i)
            \<and> val_has_ty (avals ! i) (param_cty (fst (?ps ! i)) (fst (snd (?ps ! i))))" if i: "i < ?n" for i
  proof -
    from arg_ok_eval_any[OF oki[OF i] sc] obtain a where a: "eval_expr enc ms1 (snd (argsL ! i)) = Some a"
      and at: "val_has_ty a (param_cty (fst (?ps ! i)) (fst (snd (?ps ! i))))" by blast
    have "avals ! i = a" using i lenL alen a by (simp add: avals_def)
    with a at show ?thesis by simp
  qed
  have avt: "\<forall>i < length avals. val_has_ty (avals ! i) (param_cty (fst (?ps ! i)) (fst (snd (?ps ! i))))"
    using av la by simp
  \<comment> \<open>the sizes of the type arguments\<close>
  define svals where "svals = map (\<lambda>t. MV_U64 (int (gsz genv enc (ity st t)))) tys"
  have ls: "length svals = length tys" by (simp add: svals_def)
  have se: "eval_expr enc ms1 (cg_size cg (tys ! i)) = Some (svals ! i)" if i: "i < length tys" for i
  proof -
    have mem: "tys ! i \<in> set tys" using i by simp
    have wk: "is_well_kinded ?env (tys ! i)" using tywk mem by (simp add: list_all_iff)
    have sz: "szok st (tys ! i)" using szt mem by blast
    show ?thesis using eval_cg_size(1)[OF fr1 wk sz] i by (simp add: svals_def)
  qed
  have svt: "\<forall>i < length svals. val_has_ty (svals ! i) CTy_U64"
  proof (intro allI impI)
    fix i assume "i < length svals"
    then have i: "i < length tys" using ls by simp
    let ?x = "int (gsz genv enc (ity st (tys ! i)))"
    have e: "eval_expr enc ms1 (cg_size cg (tys ! i)) = Some (MV_U64 ?x)" using se[OF i] i by (simp add: svals_def)
    from eval_expr_has_ty[OF venc e] obtain cty where "val_has_ty (MV_U64 ?x) cty" by blast
    then have "val_has_ty (MV_U64 ?x) CTy_U64" by (cases cty) simp_all
    then show "val_has_ty (svals ! i) CTy_U64" using i by (simp add: svals_def)
  qed
  have sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))" by (simp add: svals_def)
  \<comment> \<open>the arguments of the MS_Call\<close>
  have e2: "eval_exprs enc ms1 (map (cg_size cg) tys) = Some svals"
    by (rule eval_exprs_nth) (use ls se in simp_all)
  have e3: "eval_exprs enc ms1 (map snd argsL) = Some avals"
    by (rule eval_exprs_nth) (use la lenL alen av in simp_all)
  have ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some (rvals @ svals @ avals)"
    by (intro eval_exprs_append rv[rule_format, OF x1] e2 e3)
  \<comment> \<open>the return buffer, seen from the call\<close>
  have rbuf1: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> ?F1
                      \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
  proof
    assume "ret_kind (FI_ReturnType info) = RK_Buf"
    with rbuf obtain b where rvb: "rvals = [MV_Ptr (MP_Addr b 0)]" and Rb: "R = Some (b, 0)"
      and bd: "b < MM_Next (MS_Mem msd)" and bf: "b \<notin> FM_Foot fm"
      and br: "\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b"
      and pr: "ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                 (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
      by blast
    have b1: "b < MM_Next (MS_Mem ms1)" using bd mext_next[OF x1] by simp
    have bn: "b \<notin> ?F1" using bf bd by (simp add: new_blocks_def)
    have "fmlookup (MM_Blocks (MS_Mem ms1)) b = fmlookup (MM_Blocks (MS_Mem msd)) b" by (rule mextw_below[OF x1 bd])
    then have pr1: "ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                 (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
      using pr by (simp add: ptr_range_ok_def)
    show "\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> ?F1
                      \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
      using rvb Rb b1 bn br pr1 by blast
  qed
  have args': "\<forall>i < ?n. \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (?ps ! i))))
                 \<and> arg_ok ?F1 st ms1 (fst (?ps ! i)) (fst (snd (?ps ! i))) e (apply_subst subst (fst (?ps ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
  proof (intro allI impI)
    fix i assume i: "i < ?n"
    then have ia: "i < length args" using alen by simp
    have vt: "value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (?ps ! i))))"
      by (rule fr_term_typed(1)[OF fr aty[rule_format, OF ia] evs[rule_format, OF ia]])
    show "\<exists>e. value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (?ps ! i))))
                 \<and> arg_ok ?F1 st ms1 (fst (?ps ! i)) (fst (snd (?ps ! i))) e (apply_subst subst (fst (?ps ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
      using vt oki[OF i] av[OF i] by blast
  qed
  \<comment> \<open>the ref arguments: the location and the pointer passed\<close>
  have refs: "\<forall>i < ?n. fst (snd (?ps ! i)) = Ref \<longrightarrow>
                 (\<exists>adr path q. rrs ! i = Inr (adr, path) \<and> avals ! i = MV_Ptr q
                    \<and> adr < length (IS_Store st)
                    \<and> type_at_path genv (FM_Typing fm ! adr) path = Some (ity st (apply_subst subst (fst (?ps ! i))))
                    \<and> lv_place ?F1 fm ms1 adr path q)"
  proof (intro allI impI)
    fix i assume i: "i < ?n" and r: "fst (snd (?ps ! i)) = Ref"
    have ia: "i < length args" using i alen by simp
    from refok[rule_format, OF ia r] obtain adr path where rk: "rrs ! i = Inr (adr, path)" by blast
    have lv: "interp_lvalue d k True st (args ! i) = Inr (adr, path)" using rrsdef[rule_format, OF ia] rk by simp
    have bp: "param_by_ptr (fst (?ps ! i)) (fst (snd (?ps ! i)))" unfolding r by (simp add: param_by_ptr_def)
    from loc[rule_format, OF ia bp, unfolded arg_loc_def, rule_format, OF lv] obtain q where
      a: "adr < length (IS_Store st)" and eq: "eval_expr enc ms1 (snd (argsL ! i)) = Some (MV_Ptr q)"
      and lp: "lv_place ?F1 fm ms1 adr path q"
      by blast
    have avq: "avals ! i = MV_Ptr q" using av[OF i] eq by simp
    have tp: "type_at_path genv (FM_Typing fm ! adr) path = Some (ity st (apply_subst subst (fst (?ps ! i))))"
      by (rule fr_lvalue_typed(2)[OF fr aty[rule_format, OF ia] lv])
    show "\<exists>adr path q. rrs ! i = Inr (adr, path) \<and> avals ! i = MV_Ptr q
                    \<and> adr < length (IS_Store st)
                    \<and> type_at_path genv (FM_Typing fm ! adr) path = Some (ity st (apply_subst subst (fst (?ps ! i))))
                    \<and> lv_place ?F1 fm ms1 adr path q"
      using rk avq a tp lp by blast
  qed
  have apart: "\<forall>i < ?n. arg_apart k ?F1 fm st ms1 (fst (?ps ! i)) (fst (snd (?ps ! i))) (args ! i) (avals ! i)
                  (ity st (apply_subst subst (fst (?ps ! i)))) (vs ! i)"
  proof (intro allI impI)
    fix i assume i: "i < ?n"
    have ia: "i < length args" using i alen by simp
    from apt[rule_format, OF ia conjunct1[OF av[OF i]]] show "arg_apart k ?F1 fm st ms1 (fst (?ps ! i))
                  (fst (snd (?ps ! i))) (args ! i) (avals ! i) (ity st (apply_subst subst (fst (?ps ! i)))) (vs ! i)"
      unfolding tyli[OF i] .
  qed
  \<comment> \<open>the walks to the arguments that are lvalues\<close>
  have Tnew: "new_blocks msd ms1 \<inter> FM_Foot fm = {}"
    using fr_foot_below[OF fr] by (auto simp: new_blocks_def)
  have TF1: "new_blocks msd ms1 \<subseteq> ?F1" by blast
  from call_args_walk[OF T PL TS lm fr nm alen[symmetric] l2 l3 pre] obtain ms1w where
    runw: "runs ctx msd (concat (map fst argsL)) ms1w MO_Normal"
    and aww: "\<forall>i < length args. param_by_ptr (fst (?ps ! i)) (fst (snd (?ps ! i))) \<longrightarrow>
                arg_walk cg k (new_blocks msd ms1w) fm st ms1w (args ! i) (snd (argsL ! i))
                  (ity st (tyl ! i)) (vs ! i)"
    by blast
  have mw: "ms1w = ms1" by (rule runs_det(1)[OF runw run1])
  have walks: "\<forall>i < ?n. param_by_ptr (fst (?ps ! i)) (fst (snd (?ps ! i))) \<longrightarrow>
                 (\<exists>e. eval_expr enc ms1 e = Some (avals ! i)
                    \<and> arg_walk cg k (new_blocks msd ms1) fm st ms1 (args ! i) e
                          (ity st (apply_subst subst (fst (?ps ! i)))) (vs ! i))"
  proof (intro allI impI)
    fix i assume i: "i < ?n" and bp: "param_by_ptr (fst (?ps ! i)) (fst (snd (?ps ! i)))"
    have ia: "i < length args" using i alen by simp
    from aww[unfolded mw, rule_format, OF ia bp]
    have "arg_walk cg k (new_blocks msd ms1) fm st ms1 (args ! i) (snd (argsL ! i))
            (ity st (apply_subst subst (fst (?ps ! i)))) (vs ! i)" unfolding tyli[OF i] .
    with conjunct1[OF av[OF i]]
    show "\<exists>e. eval_expr enc ms1 e = Some (avals ! i)
             \<and> arg_walk cg k (new_blocks msd ms1) fm st ms1 (args ! i) e
                   (ity st (apply_subst subst (fst (?ps ! i)))) (vs ! i)" by blast
  qed
  note ax = call_site_axioms.intro[OF fr1 si1 ginfo tylen tywk tcp trt szt F1 F1b rt ls la svt avt sv subst
             rbuf1 rnone lvs alen args' refs rrsdef evs nal apart Tnew TF1 walks lrr]
  note cs = call_site.intro[OF codegen_sim_axioms ax]
  show ?thesis
    apply (rule exI[of _ ms1], rule exI[of _ svals], rule exI[of _ avals])
    by (rule conjI[OF run1] conjI[OF x1] conjI[OF nm1] conjI[OF ev] cs)+
qed


section \<open>The arguments and the MS_Call\<close>

(* The arguments and the MS_Call, for the state st' that Core's call returns
   and the value v: from every state msd after the declaration of the
   return buffer or of the result variable in which the caller's relation
   and invariant hold (the values rvals of the expressions retArgs, and the
   return region R, are what the declaration gave), the statements of the
   arguments run to a state ms1, the arguments of the MS_Call evaluate
   there, and the call runs to a state ms2 with call_out. It is what the
   end of the claim needs of the callee (call_stmt_sim_tail), for a function
   with a body (call_mid) and for an extern function. *)
definition call_stmt_mid_ok :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState \<Rightarrow> string
                                \<Rightarrow> CoreType list \<Rightarrow> CoreTerm list \<Rightarrow> FunInfo \<Rightarrow> CGState \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "call_stmt_mid_ok cg fm st st' f tys args info s' v \<longleftrightarrow>
     (\<forall>(msd :: 'w MState) s1 argsL retArgs rvals R.
        cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s') \<longrightarrow>
        frame_rel cg fm st msd \<longrightarrow> stmt_inv cg fm st msd \<longrightarrow> names_ok msd s1 \<longrightarrow>
        (\<forall>ms'. mext msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some rvals) \<longrightarrow>
        list_all2 val_has_ty rvals (map snd (ret_params info)) \<longrightarrow>
        (ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
           (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem msd)
                \<and> b \<notin> FM_Foot fm \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                \<and> ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                     (gsz genv enc (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys))
                                                         (FI_ReturnType info)))))) \<longrightarrow>
        (ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None) \<longrightarrow>
        (\<exists>ms1 vals ms2 retv fm2 msE. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
            \<and> names_ok ms1 s'
            \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals
            \<and> calls ctx ms1 f vals ms2 retv
            \<and> call_out cg fm st st' R (ret_kind (FI_ReturnType info))
                  (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))
                  v ms1 msE ms2 fm2 retv))"

lemma call_stmt_mid_okD:
  fixes st st' :: "'w InterpState" and msd :: "'w MState"
  assumes "call_stmt_mid_ok cg fm st st' f tys args info s' v"
    and "cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s')"
    and "frame_rel cg fm st msd" and "stmt_inv cg fm st msd" and "names_ok msd s1"
    and "\<forall>ms'. mext msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some rvals"
    and "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
           (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem msd)
                \<and> b \<notin> FM_Foot fm \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                \<and> ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                     (gsz genv enc (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys))
                                                         (FI_ReturnType info)))))"
    and "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
  shows "\<exists>ms1 vals ms2 retv fm2 msE. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
            \<and> names_ok ms1 s'
            \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals
            \<and> calls ctx ms1 f vals ms2 retv
            \<and> call_out cg fm st st' R (ret_kind (FI_ReturnType info))
                  (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))
                  v ms1 msE ms2 fm2 retv"
proof -
  note H = assms(1)[unfolded call_stmt_mid_ok_def, THEN spec[where x = msd], THEN spec[where x = s1],
                    THEN spec[where x = argsL], THEN spec[where x = retArgs], THEN spec[where x = rvals],
                    THEN spec[where x = R]]
  show ?thesis
    by (rule H[THEN mp, OF assms(2), THEN mp, OF assms(3), THEN mp, OF assms(4), THEN mp, OF assms(5),
               THEN mp, OF assms(6), THEN mp, OF assms(7), THEN mp, OF assms(8), THEN mp, OF assms(9)])
qed

(* For a function with a body (call_run). *)
lemma call_mid:
  fixes st stn post :: "'w InterpState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and LV: "\<And>tm. lvalue_sim k tm"
    and TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" and SS: "\<And>stmts. stmts_sim k stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and sza: "\<forall>t \<in> set args. term_szok cg st t" and szt: "\<forall>ty \<in> set tys. szok st ty"
    and cok: "callok st (f, tys)"
    and lvs: "length vs = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length ifargs. fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and refok: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p))"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and xb: "interp_statement_list d k stn body = Inr (Return post v)"
    and nl: "\<not> scope_leaks st post"
  shows "call_stmt_mid_ok cg fm st (restore_scope st post) f tys args info s' v"
  unfolding call_stmt_mid_ok_def
proof (intro allI impI)
  fix msd :: "'w MState" and s1 argsL retArgs rvals and R :: "Region option"
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  assume lm: "cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s')"
    and fr: "frame_rel cg fm st msd" and si: "stmt_inv cg fm st msd" and nm: "names_ok msd s1"
    and rv: "\<forall>ms'. mext msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some rvals"
    and rt: "list_all2 val_has_ty rvals (map snd (ret_params info))"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem msd)
                      \<and> b \<notin> FM_Foot fm \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                      \<and> ptr_range_ok (MS_Mem msd) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst ?subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
  from call_mid_site[OF T PL LV TS fr si nm info cat tcp trt sza szt lm refl rv rt rbuf rnone lvs evs lrr
         rrsdef refok nal]
  obtain ms1 svals avals where run1: "runs ctx msd (concat (map fst argsL)) ms1 MO_Normal"
    and x1: "mext msd ms1" and nm1: "names_ok ms1 s'"
    and ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some (rvals @ svals @ avals)"
    and cs: "call_site m cnames mainName prog enc P hmap d ctx tight cg fm st ms1 f info tys args vs rvals svals avals
               rrs ?subst R (FM_Foot fm \<union> new_blocks msd ms1) (new_blocks msd ms1) k"
    by (elim exE conjE)
  note c = call_site.fr[OF cs] call_site.si[OF cs] call_site.info[OF cs] call_site.tylen[OF cs]
    call_site.tywk[OF cs] call_site.tycp[OF cs] call_site.tyrt[OF cs]
  note c2 = call_site.F1[OF cs] call_site.F1b[OF cs] call_site.rt[OF cs] call_site.ls[OF cs] call_site.la[OF cs]
    call_site.svt[OF cs] call_site.avt[OF cs] call_site.sv[OF cs] call_site.subst[OF cs] call_site.rbuf[OF cs]
    call_site.rnone[OF cs] call_site.lvs[OF cs] call_site.alen[OF cs] call_site.args[OF cs] call_site.refs[OF cs]
    call_site.rrsdef[OF cs] call_site.evs[OF cs] call_site.nal[OF cs] call_site.apart[OF cs] call_site.Tnew[OF cs]
    call_site.TF1[OF cs] call_site.walks[OF cs]
  have ifv': "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    using ifv ifl by simp
  from call_run[OF SS cf body c cok c2 ifn ifl ifv' lrr fold xb nl]
  obtain ms2 retv fm2 msE where call: "calls ctx ms1 f (rvals @ svals @ avals) ms2 retv"
    and co: "call_out cg fm st (restore_scope st post) R (ret_kind (FI_ReturnType info))
               (ity st (apply_subst ?subst (FI_ReturnType info))) v ms1 msE ms2 fm2 retv"
    by blast
  show "\<exists>ms1 vals ms2 retv fm2 msE. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
            \<and> names_ok ms1 s'
            \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals
            \<and> calls ctx ms1 f vals ms2 retv
            \<and> call_out cg fm st (restore_scope st post) R (ret_kind (FI_ReturnType info))
                  (ity st (apply_subst ?subst (FI_ReturnType info))) v ms1 msE ms2 fm2 retv"
    apply (rule exI[of _ ms1], rule exI[of _ "rvals @ svals @ avals"], rule exI[of _ ms2], rule exI[of _ retv],
           rule exI[of _ fm2], rule exI[of _ msE])
    by (rule conjI[OF run1] conjI[OF x1] conjI[OF nm1] conjI[OF ev] conjI[OF call] co)+
qed


section \<open>The claim\<close>

(* A write into a block outside the footprint, after a step that lost
   nothing: the cells reach what they reached, and a write allocates and
   frees nothing. *)
lemma leak_step_write_out:
  fixes st st' :: "'w InterpState" and ms ms' :: "'w MState"
  assumes ls: "leak_step fm st ms fm' st' ms'" and fr': "frame_rel cg fm' st' ms'"
    and wr: "mem_write (MS_Mem ms') (MP_Addr b off) new = Some m'" and nb: "b \<notin> FM_Foot fm'"
  shows "leak_step fm st ms fm' st' (ms' \<lparr> MS_Mem := m' \<rparr>)"
proof (rule leak_stepI)
  fix a assume "a \<in> FM_Mut fm'" and "length (IS_Store st) \<le> a"
  then show "a |\<in>| IS_Owned st'" by (rule ls_new[OF ls])
next
  fix a assume "a < length (IS_Store st)" and "a |\<in>| IS_Owned st"
  then show "a |\<in>| IS_Owned st'" by (rule ls_old[OF ls])
next
  assume t: tight
  have mr: "mut_reach fm' st' (ms' \<lparr> MS_Mem := m' \<rparr>) = mut_reach fm' st' ms'"
    by (rule mut_reach_keeps[OF fr' keeps_write[OF wr nb]])
  show "acct (mut_reach fm st ms) ms (mut_reach fm' st' (ms' \<lparr> MS_Mem := m' \<rparr>)) (ms' \<lparr> MS_Mem := m' \<rparr>)"
    unfolding mr using ls_acct[OF ls t] mem_write_block_live[OF wr] unfolding acct_def by simp
qed

(* The end of the claim, for both kinds of function: the declaration of the
   return buffer or of the result variable, the arguments and the MS_Call
   (call_stmt_mid_ok), the frame clause from the state before the call's
   statements (call_finish) and the result. Core's side gave the state st'
   after the call and the value v, which has the instantiated return type
   and is not allocated (R4). Nothing was lost: the statements of the
   arguments are those of terms, and the MS_Call lost nothing (call_out). *)
lemma call_stmt_sim_tail:
  fixes st st' :: "'w InterpState" and ms :: "'w MState"
  assumes low: "lower_call cg f tys args s = Inr ((S, res), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys"
    and szr: "szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
    and vt: "value_has_type genv v
               (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))"
    and na: "\<not> is_allocated (IS_ExternAlloc st) v"
    and midok: "call_stmt_mid_ok cg fm st st' f tys args info s' v"
  shows "\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> leak_step fm st ms fm' st' ms'"
proof -
  let ?env = "CG_TyEnv cg"
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  let ?rty = "FI_ReturnType info"
  let ?irty = "apply_subst ?subst ?rty"
  let ?b = "MM_Next (MS_Mem ms)"
  let ?R = "frame_R fm st ms" and ?X = "frame_X fm st ms"
  have lens: "length args = length (FI_TmArgs info)" "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded ?env) tys"
    using cat unfolding call_args_typed_def by simp_all
  note wf = fr_mem_wf[OF fr]
  have wkr: "is_well_kinded ?env ?irty" by (rule call_ret_well_kinded[OF fr info tywk lens(2)])
  have cpr: "is_complete_type (ity st ?irty)" by (rule call_ret_complete[OF fr info tcp])
  \<comment> \<open>the lowering\<close>
  have cl: "cg_lift (CG_Fun cg) (''unknown function '' @ f) (fmlookup (TE_Functions ?env) f) s = Inr (info, s)"
    using info by (simp add: cg_lift_Inr)
  let ?retK = "(case ret_kind ?rty of
           RK_Scalar cty \<Rightarrow> cg_bind (fresh_name (CG_Fun cg) ''call'') (\<lambda>x. cg_return ([MS_DeclScalar x cty], [], Some x, CR_Scalar (ME_Var x)))
         | RK_Unit \<Rightarrow> cg_return ([], [], None, CR_Unit)
         | RK_Buf \<Rightarrow> cg_bind (fresh_name (CG_Fun cg) ''ret'')
               (\<lambda>r. cg_return ([MS_DeclBuf r (buf_size (cg_size cg ?irty))], [ME_AddrOf r], None, CR_Place (ME_AddrOf r))))"
  have unf: "lower_call cg f tys args s =
      cg_bind ?retK (\<lambda>(Sret, retArgs, xopt, res).
      cg_bind (cg_mapM (lower_arg cg) (zip args (FI_TmArgs info))) (\<lambda>argsL.
      cg_return (Sret @ concat (map fst argsL) @ [MS_Call xopt f (retArgs @ map (cg_size cg) tys @ map snd argsL)], res))) s"
    unfolding lower_call.simps cg_bind_def cl by (simp add: lens cg_return_def Let_def)
  from low[unfolded unf] obtain r1 s1 where rk': "?retK s = Inr (r1, s1)"
    and k1: "(\<lambda>(Sret, retArgs, xopt, res). cg_bind (cg_mapM (lower_arg cg) (zip args (FI_TmArgs info))) (\<lambda>argsL.
      cg_return (Sret @ concat (map fst argsL) @ [MS_Call xopt f (retArgs @ map (cg_size cg) tys @ map snd argsL)], res))) r1 s1 = Inr ((S, res), s')"
    by (rule cg_bind_InrE)
  obtain Sret retArgs xopt res1 where r1: "r1 = (Sret, retArgs, xopt, res1)" by (rule prod_cases4)
  have rk: "?retK s = Inr ((Sret, retArgs, xopt, res1), s1)" using rk' r1 by simp
  from k1[unfolded r1 case_prod_conv] obtain argsL s2 where
    lm0: "cg_mapM (lower_arg cg) (zip args (FI_TmArgs info)) s1 = Inr (argsL, s2)"
    and k2: "cg_return (Sret @ concat (map fst argsL) @ [MS_Call xopt f (retArgs @ map (cg_size cg) tys @ map snd argsL)], res1) s2 = Inr ((S, res), s')"
    by (rule cg_bind_InrE)
  from k2 have S: "S = Sret @ concat (map fst argsL) @ [MS_Call xopt f (retArgs @ map (cg_size cg) tys @ map snd argsL)]"
    and res: "res = res1" and s2: "s' = s2" by (auto simp: cg_return_def)
  note lm = lm0[folded s2]
  \<comment> \<open>what the arguments and the call give, from the state after the declaration\<close>
  note mid = call_stmt_mid_okD[OF midok lm]
  \<comment> \<open>the return region of the caller is older than the call's statements\<close>
  have retold: "\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> ?b"
    using ret_buf_ok_base[OF si_ret[OF si]] si_base[OF si] by fastforce
  show "\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame ?R ?X ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') ?R ?X
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' ?rty ?irty res v
              \<and> leak_step fm st ms fm' st' ms'"
  proof (cases "ret_kind ?rty")
    case RK_Unit
    \<comment> \<open>nothing is declared and nothing comes back\<close>
    have eq: "Sret = []" "retArgs = []" "xopt = None" "res1 = CR_Unit" "s1 = s"
      using rk unfolding RK_Unit RetKind.case by (auto simp: cg_return_def)
    have rt: "list_all2 val_has_ty [] (map snd (ret_params info))" using RK_Unit by (simp add: ret_params_other)
    have rv0: "\<forall>ms' :: 'w MState. mext ms ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some []" unfolding eq(2) by simp
    have rb0: "ret_kind ?rty = RK_Buf \<longrightarrow>
                 (\<exists>b. [] = [MV_Ptr (MP_Addr b 0)] \<and> (None :: Region option) = Some (b, 0) \<and> b < MM_Next (MS_Mem ms)
                      \<and> b \<notin> FM_Foot fm \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                      \<and> ptr_range_ok (MS_Mem ms) (MP_Addr b 0) (gsz genv enc (ity st ?irty)))"
      using RK_Unit by simp
    from mid[OF fr si nm[folded eq(5)] rv0 rt rb0]
    obtain ms1 vals ms2 retv fm2 msE where run1: "runs ctx ms (concat (map fst argsL)) ms1 MO_Normal"
      and x1: "mext ms ms1" and nm1: "names_ok ms1 s'"
      and ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals"
      and cl2: "calls ctx ms1 f vals ms2 retv"
      and co: "call_out cg fm st st' None (ret_kind ?rty) (ity st ?irty) v ms1 msE ms2 fm2 retv"
      by blast
    note c = call_outD[OF co]
    have rn: "retv = None" using c(21) unfolding RK_Unit by simp
    have Rnew: "\<forall>r. (None :: Region option) = Some r \<longrightarrow> MM_Next (MS_Mem ms) \<le> fst r" by simp
    note fin = call_finish[OF fr si x1 co Rnew]
    have lv2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms1" by (rule lookup_var_cong[OF c(2) c(1)])
    have r1c: "runs1 ctx ms1 (MS_Call None f (retArgs @ map (cg_size cg) tys @ map snd argsL)) ms2 MO_Normal"
      by (rule runs1_Call_None[OF _ cl2[unfolded rn]]) (simp add: ctx_enc ev)
    have run: "runs ctx ms S ms2 MO_Normal"
      unfolding S eq(1,3) using runs_append[OF run1 runs_single[OF r1c[unfolded eq(3)]]] by simp
    have nm2: "names_ok ms2 s'" by (rule names_ok_cong[OF nm1 lv2])
    have irty: "?irty = CoreTy_Record []" unfolding ret_kind_UnitD[OF RK_Unit] by simp
    have vu: "v = CV_Record []" using vt unfolding irty by (cases v) (auto split: CoreType.splits)
    have cr: "call_res_ok (FM_Foot fm2 \<union> new_blocks ms ms2) st ms ms2 ?rty ?irty res v"
      unfolding call_res_ok_def RK_Unit res eq(4) using vu by simp
    have ls: "leak_step fm st ms fm2 st' ms2"
      by (rule leak_step_trans[OF leak_step_mext[OF fr x1] c(22) c(17) order_refl]) (simp add: c(3))
    show ?thesis
      apply (rule exI[of _ ms2], rule exI[of _ fm2])
      using run nm2 fin(1) c(17) fin(2) c(14) c(15) fin(3) cr ls
      by simp
  next
    case RK_Buf
    \<comment> \<open>the return buffer is declared; the callee writes the value into it\<close>
    from rk[unfolded RK_Buf RetKind.case] obtain r where fn: "fresh_name (CG_Fun cg) ''ret'' s = Inr (r, s1)"
      and eq: "Sret = [MS_DeclBuf r (buf_size (cg_size cg ?irty))]" "retArgs = [ME_AddrOf r]" "xopt = None"
              "res1 = CR_Place (ME_AddrOf r)"
      by (auto simp: cg_return_def elim!: cg_bind_InrE)
    note fnf = fresh_name_Inr[OF fn]
    have fresh: "MiniCSemantics.lookup_var ms r = None" by (rule names_ok_fresh[OF nm fnf(1)])
    have esz: "eval_expr enc ms (cg_size cg ?irty) = Some (MV_U64 (int (gsz genv enc (ity st ?irty))))"
      by (rule eval_cg_size(1)[OF fr wkr szr])
    from eval_buf_size[OF esz gsz_fits[OF szr]] obtain n where
      bs: "eval_size enc ms (buf_size (cg_size cg ?irty)) = Some n" and nz: "n \<noteq> 0"
      and le: "gsz genv enc (ity st ?irty) \<le> n" by blast
    let ?msd = "declare_var ms r MVar_Buf n"
    have rund: "runs ctx ms Sret ?msd MO_Normal"
      unfolding eq(1) by (rule runs_decl_buf(1)[OF fresh _ nz]) (simp add: ctx_enc bs)
    have xd: "mext ms ?msd" by (rule mext_declare[OF fresh])
    have nmd: "names_ok ?msd s1" by (rule names_ok_declare[OF nm fnf(2)])
    have frd: "frame_rel cg fm st ?msd" by (rule frame_rel_mext[OF fr xd])
    have sid: "stmt_inv cg fm st ?msd" by (rule stmt_inv_mext[OF fr si xd])
    have lkd: "MiniCSemantics.lookup_var ?msd r = Some (MVar_Buf ?b)" by (simp add: lookup_var_declare)
    have blkd: "fmlookup (MM_Blocks (MS_Mem ?msd)) ?b = Some (replicate n MB_Undef)" by (rule declare_var_block)
    have nxd: "MM_Next (MS_Mem ?msd) = Suc ?b" by simp
    have bfoot: "?b \<notin> FM_Foot fm" using fr_foot_below[OF fr] by auto
    have rv: "\<forall>ms' :: 'w MState. mext ?msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some [MV_Ptr (MP_Addr ?b 0)]"
    proof (intro allI impI)
      fix ms' :: "'w MState" assume "mext ?msd ms'"
      from mextw_var[OF this lkd] show "eval_exprs enc ms' retArgs = Some [MV_Ptr (MP_Addr ?b 0)]"
        unfolding eq(2) by simp
    qed
    have rt: "list_all2 val_has_ty [MV_Ptr (MP_Addr ?b 0)] (map snd (ret_params info))" using RK_Buf by simp
    have rbuf: "ret_kind ?rty = RK_Buf \<longrightarrow>
                 (\<exists>b. [MV_Ptr (MP_Addr ?b 0)] = [MV_Ptr (MP_Addr b 0)] \<and> Some (?b, 0 :: nat) = Some (b, 0)
                      \<and> b < MM_Next (MS_Mem ?msd) \<and> b \<notin> FM_Foot fm
                      \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                      \<and> ptr_range_ok (MS_Mem ?msd) (MP_Addr b 0) (gsz genv enc (ity st ?irty)))"
      using bfoot le blkd retold by (intro impI exI[of _ ?b]) (simp add: ptr_range_ok_def)
    have rnone: "ret_kind ?rty \<noteq> RK_Buf \<longrightarrow> Some (?b, 0 :: nat) = None" using RK_Buf by simp
    from mid[OF frd sid nmd rv rt rbuf rnone]
    obtain ms1 vals ms2 retv fm2 msE where run1: "runs ctx ?msd (concat (map fst argsL)) ms1 MO_Normal"
      and x1: "mext ?msd ms1" and nm1: "names_ok ms1 s'"
      and ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals"
      and cl2: "calls ctx ms1 f vals ms2 retv"
      and co: "call_out cg fm st st' (Some (?b, 0)) (ret_kind ?rty) (ity st ?irty) v ms1 msE ms2 fm2 retv"
      by blast
    note c = call_outD[OF co]
    have x: "mext ms ms1" by (rule mext_trans[OF xd x1])
    have rn: "retv = None" using c(21) unfolding RK_Buf by simp
    have Rnew: "\<forall>r. Some (?b, 0 :: nat) = Some r \<longrightarrow> MM_Next (MS_Mem ms) \<le> fst r" by auto
    note fin = call_finish[OF fr si x co Rnew]
    have lv2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms1" by (rule lookup_var_cong[OF c(2) c(1)])
    have r1c: "runs1 ctx ms1 (MS_Call None f (retArgs @ map (cg_size cg) tys @ map snd argsL)) ms2 MO_Normal"
      by (rule runs1_Call_None[OF _ cl2[unfolded rn]]) (simp add: ctx_enc ev)
    have run: "runs ctx ms S ms2 MO_Normal"
      unfolding S eq(3) by (rule runs_append[OF rund runs_append[OF run1 runs_single[OF r1c]]])
    have nm2: "names_ok ms2 s'" by (rule names_ok_cong[OF nm1 lv2])
    \<comment> \<open>the value in the buffer\<close>
    from c(21) RK_Buf obtain bs mem0 where
      rd: "mem_read (MS_Mem ms2) (MP_Addr ?b 0) (gsz genv enc (ity st ?irty)) = Some bs"
      and rep0: "rep_val genv enc hmap mem0 (ity st ?irty) v bs"
      by (auto simp: region_ptr_def)
    have reach0: "reach_blocks genv enc mem0 (ity st ?irty) v bs = {}"
      by (rule unallocated_reach_empty[OF venc genv_wf rep0 vt cpr na])
    have rep2: "rep_val genv enc hmap (MS_Mem ms2) (ity st ?irty) v bs"
      by (rule rep_val_frame[OF venc rep0]) (simp add: blocks_agree_def reach0)
    have reach2: "reach_blocks genv enc (MS_Mem ms2) (ity st ?irty) v bs = {}"
      by (rule unallocated_reach_empty[OF venc genv_wf rep2 vt cpr na])
    have bnew: "?b \<in> new_blocks ms ms2" using mext_next[OF x1] c(4) by (simp add: new_blocks_def)
    have va: "val_at (new_blocks ms ms2) ms2 (MP_Addr ?b 0) (ity st ?irty) v"
      by (rule val_atI[OF _ rd rep2]) (simp_all add: bnew reach2)
    have lk2: "MiniCSemantics.lookup_var ms2 r = Some (MVar_Buf ?b)" unfolding lv2 by (rule mextw_var[OF x1 lkd])
    have e2: "eval_expr enc ms2 (ME_AddrOf r) = Some (MV_Ptr (MP_Addr ?b 0))" using lk2 by simp
    have cr: "call_res_ok (FM_Foot fm2 \<union> new_blocks ms ms2) st ms ms2 ?rty ?irty res v"
      unfolding call_res_ok_def RK_Buf res eq(4) using stable_AddrOf[OF lk2] e2 va by auto
    have ls: "leak_step fm st ms fm2 st' ms2"
      by (rule leak_step_trans[OF leak_step_mext[OF fr x] c(22) c(17) order_refl]) (simp add: c(3))
    show ?thesis
      apply (rule exI[of _ ms2], rule exI[of _ fm2])
      using run nm2 fin(1) c(17) fin(2) c(14) c(15) fin(3) cr ls
      by simp
  next
    case (RK_Scalar cty)
    \<comment> \<open>the result variable is declared; the MS_Call stores the returned value in it\<close>
    from rk[unfolded RK_Scalar RetKind.case] obtain x where fn: "fresh_name (CG_Fun cg) ''call'' s = Inr (x, s1)"
      and eq: "Sret = [MS_DeclScalar x cty]" "retArgs = []" "xopt = Some x" "res1 = CR_Scalar (ME_Var x)"
      by (auto simp: cg_return_def elim!: cg_bind_InrE)
    note fnf = fresh_name_Inr[OF fn]
    have fresh: "MiniCSemantics.lookup_var ms x = None" by (rule names_ok_fresh[OF nm fnf(1)])
    let ?msd = "declare_var ms x (MVar_Scalar cty) (ty_width enc cty)"
    have rund: "runs ctx ms Sret ?msd MO_Normal"
      unfolding eq(1) using runs_single[OF runs1_DeclScalar[of ctx ms x cty]] by (simp add: ctx_enc)
    have xd: "mext ms ?msd" by (rule mext_declare[OF fresh])
    have nmd: "names_ok ?msd s1" by (rule names_ok_declare[OF nm fnf(2)])
    have frd: "frame_rel cg fm st ?msd" by (rule frame_rel_mext[OF fr xd])
    have sid: "stmt_inv cg fm st ?msd" by (rule stmt_inv_mext[OF fr si xd])
    have lkd: "MiniCSemantics.lookup_var ?msd x = Some (MVar_Scalar cty ?b)" by (simp add: lookup_var_declare)
    have blkd: "fmlookup (MM_Blocks (MS_Mem ?msd)) ?b = Some (replicate (ty_width enc cty) MB_Undef)"
      by (rule declare_var_block)
    have bfoot: "?b \<notin> FM_Foot fm" using fr_foot_below[OF fr] by auto
    have rt: "list_all2 val_has_ty [] (map snd (ret_params info))" using RK_Scalar by (simp add: ret_params_other)
    have rv0: "\<forall>ms' :: 'w MState. mext ?msd ms' \<longrightarrow> eval_exprs enc ms' retArgs = Some []" unfolding eq(2) by simp
    have rb0: "ret_kind ?rty = RK_Buf \<longrightarrow>
                 (\<exists>b. [] = [MV_Ptr (MP_Addr b 0)] \<and> (None :: Region option) = Some (b, 0)
                      \<and> b < MM_Next (MS_Mem ?msd)
                      \<and> b \<notin> FM_Foot fm \<and> (\<forall>r'. FM_Ret fm = Some r' \<longrightarrow> fst r' \<noteq> b)
                      \<and> ptr_range_ok (MS_Mem ?msd) (MP_Addr b 0) (gsz genv enc (ity st ?irty)))"
      using RK_Scalar by simp
    from mid[OF frd sid nmd rv0 rt rb0]
    obtain ms1 vals ms2 retv fm2 msE where run1: "runs ctx ?msd (concat (map fst argsL)) ms1 MO_Normal"
      and x1: "mext ?msd ms1" and nm1: "names_ok ms1 s'"
      and ev: "eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals"
      and cl2: "calls ctx ms1 f vals ms2 retv"
      and co: "call_out cg fm st st' None (ret_kind ?rty) (ity st ?irty) v ms1 msE ms2 fm2 retv"
      by blast
    note c = call_outD[OF co]
    from c(21) obtain mv where rn: "retv = Some mv" and sv: "scalar_val hmap v = Some mv" and ht: "val_has_ty mv cty"
      unfolding RK_Scalar by auto
    have x: "mext ms ms1" by (rule mext_trans[OF xd x1])
    have Rnew: "\<forall>r. (None :: Region option) = Some r \<longrightarrow> MM_Next (MS_Mem ms) \<le> fst r" by simp
    note fin = call_finish[OF fr si x co Rnew]
    have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr si x])
    have b1: "?b < MM_Next (MS_Mem ms1)" using mext_next[OF x1] by simp
    have lv2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms1" by (rule lookup_var_cong[OF c(2) c(1)])
    have lk2: "MiniCSemantics.lookup_var ms2 x = Some (MVar_Scalar cty ?b)" unfolding lv2 by (rule mextw_var[OF x1 lkd])
    \<comment> \<open>the block of the result variable is not in the write set: it is live, with its length\<close>
    have blk1: "fmlookup (MM_Blocks (MS_Mem ms1)) ?b = Some (replicate (ty_width enc cty) MB_Undef)"
      using mextw_below[OF x1, of ?b] blkd by simp
    have blkE: "fmlookup (MM_Blocks (MS_Mem msE)) ?b = Some (replicate (ty_width enc cty) MB_Undef)"
      using c(12) blk1 by simp
    have bX: "?b \<notin> frame_X fm st ms1" using frame_X_heap[OF si1] fr_heap_foot[OF fr] bfoot by blast
    from frame_kept_live[OF ef_kept[OF c(16)] blkE bX] obtain data' where
      blk2: "fmlookup (MM_Blocks (MS_Mem ms2)) ?b = Some data'" and len2: "length data' = ty_width enc cty"
      by auto
    have rd: "mem_read (MS_Mem ms2) (MP_Addr ?b 0) (ty_width enc cty) = Some data'"
      using blk2 len2 by (simp add: mem_read_def)
    from mem_store_of_read[OF venc rd ht] obtain m' where
      sto: "mem_store enc (MS_Mem ms2) cty (MP_Addr ?b 0) mv = Some m'"
      and wr: "mem_write (MS_Mem ms2) (MP_Addr ?b 0) (encode_val enc mv) = Some m'" by blast
    let ?ms3 = "ms2 \<lparr> MS_Mem := m' \<rparr>"
    have av: "assign_var enc ms2 x mv = Some ?ms3" by (rule assign_var_I[OF lk2 sto])
    have r1c: "runs1 ctx ms1 (MS_Call (Some x) f (retArgs @ map (cg_size cg) tys @ map snd argsL)) ?ms3 MO_Normal"
      by (rule runs1_Call_Some[OF _ cl2[unfolded rn]]) (simp_all add: ctx_enc ev av)
    have run: "runs ctx ms S ?ms3 MO_Normal"
      unfolding S eq(3) by (rule runs_append[OF rund runs_append[OF run1 runs_single[OF r1c]]])
    have lv3: "MiniCSemantics.lookup_var ?ms3 = MiniCSemantics.lookup_var ms1"
      by (rule lookup_var_cong) (simp_all add: c(1) c(2))
    have nm3: "names_ok ?ms3 s'" by (rule names_ok_cong[OF nm1 lv3])
    have nx3: "MM_Next (MS_Mem ?ms3) = MM_Next (MS_Mem ms2)" using mem_write_next[OF wr] by simp
    have wf3: "mem_wf (MS_Mem ?ms3)" using mem_wf_write[OF c(5) wr] by simp
    \<comment> \<open>the store is outside the footprint: the relation and the invariant do not read it\<close>
    have Bf: "{?b} \<inter> FM_Foot fm2 = {}" using c(20) bfoot b1 by auto
    have Bb: "{?b} \<subseteq> {..<MM_Next (MS_Mem ms2)}" using b1 c(4) by simp
    have Br: "\<forall>r'. FM_Ret fm2 = Some r' \<longrightarrow> fst r' \<notin> {?b}"
      using retold c(17) unfolding fm_kept_def by simp
    have same3: "\<forall>b. b \<notin> {?b} \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ?ms3)) b = fmlookup (MM_Blocks (MS_Mem ms2)) b"
      using mem_write_lookup_other[OF wr] by simp
    note io = inv_outside[OF c(14) c(15) Bf Bb Br same3 nx3 wf3]
    have fr3: "frame_rel cg fm2 st' ?ms3" by (rule io(1)) simp_all
    have si3: "stmt_inv cg fm2 st' ?ms3" by (rule io(2)) simp_all
    have R3: "frame_R fm2 st' ?ms3 = frame_R fm2 st' ms2"
      by (rule io(3)) simp_all
    have X3: "frame_X fm2 st' ?ms3 = frame_X fm2 st' ms2"
      by (rule io(4)) simp_all
    have ef3: "ext_frame ?R ?X ms ?ms3" by (rule ext_frame_write[OF fin(1) wf wr]) (rule disjI2, simp)
    have hp3: "FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms ?ms3" using fin(2) by (simp add: new_blocks_def mem_write_next[OF wr])
    have wl3: "wr_le ms (frame_R fm2 st' ?ms3) (frame_X fm2 st' ?ms3) ?R ?X"
      unfolding R3 X3 by (rule fin(3))
    have bnew: "?b \<in> FM_Foot fm2 \<union> new_blocks ms ?ms3" using b1 c(4) by (simp add: new_blocks_def mem_write_next[OF wr])
    have ld: "mem_load enc (MS_Mem ?ms3) cty (MP_Addr ?b 0) = Some mv" using mem_load_mem_store[OF venc sto] by simp
    have vh: "var_holds (FM_Foot fm2 \<union> new_blocks ms ?ms3) ?ms3 x cty mv"
      unfolding var_holds_def using lk2 bnew ld lv3 lv2 by auto
    have cr: "call_res_ok (FM_Foot fm2 \<union> new_blocks ms ?ms3) st ms ?ms3 ?rty ?irty res v"
      unfolding call_res_ok_def RK_Scalar res eq(4) using var_holds_eval[OF vh] sv ht by auto
    have ls2: "leak_step fm st ms fm2 st' ms2"
      by (rule leak_step_trans[OF leak_step_mext[OF fr x] c(22) c(17) order_refl]) (simp add: c(3))
    have ls: "leak_step fm st ms fm2 st' ?ms3"
      by (rule leak_step_write_out[OF ls2 c(14) wr]) (use Bf in simp)
    show ?thesis
      apply (rule exI[of _ ?ms3], rule exI[of _ fm2])
      using run nm3 ef3 c(17) hp3 fr3 si3 wl3 cr ls
      by simp
  qed
qed


(* call_stmt_sim for a function of the module that has a body, from the
   term, term-list, place, lvalue and statement-list claims at the fuel
   below. *)
lemma call_stmt_sim_body:
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and LV: "\<And>tm. lvalue_sim k tm"
    and TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" and SS: "\<And>stmts. stmts_sim k stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
  shows "call_stmt_sim (Suc k) f tys args"
proof (rule call_stmt_simI)
  fix cg s S res s' fm and st :: "'w InterpState" and ms :: "'w MState" and info st' v
  assume low: "lower_call cg f tys args s = Inr ((S, res), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and wrl: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)"
    and sza: "\<forall>t \<in> set args. term_szok cg st t" and szt: "\<forall>ty \<in> set tys. szok st ty"
    and szr: "szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
    and cok: "callok st (f, tys)"
    and call: "interp_function_call d (Suc k) st f tys args = Inr (st', v)"
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  let ?rty = "FI_ReturnType info"
  let ?irty = "apply_subst ?subst ?rty"
  \<comment> \<open>Core\<close>
  from call_core[OF fr info cf body call] obtain ifargs rrs vs stn post where
    ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length ifargs. fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)" and lvs: "length vs = length (FI_TmArgs info)"
    and alen: "length args = length (FI_TmArgs info)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and refok: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p))"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and xb: "interp_statement_list d k stn body = Inr (Return post v)"
    and vp: "value_position st (Inr v) = Inr v" and st'eq: "st' = restore_scope st post"
    and nl: "\<not> scope_leaks st post"
    by (elim exE conjE)
  have vt: "value_has_type genv v (ity st ?irty)"
    using call_value_typed[OF fr info cat wrl call] unfolding fr_value_has_type_genv[OF fr] .
  have na: "\<not> is_allocated (IS_ExternAlloc st) v"
    using vp fr_mode[OF fr] by (simp add: value_position_Inr_iff)
  \<comment> \<open>the arguments and the call\<close>
  have mid: "call_stmt_mid_ok cg fm st st' f tys args info s' v"
    unfolding st'eq
    by (rule call_mid[OF T PL LV TS SS cf body info cat tcp trt sza szt cok lvs evs ifn ifl ifv lrr rrsdef
          refok nal fold xb nl])
  show "\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' ?rty ?irty res v
              \<and> leak_step fm st ms fm' st' ms'"
    by (rule call_stmt_sim_tail[OF low fr si nm info cat tcp szr vt na mid])
qed


section \<open>The step\<close>

(* The statement form of the call claim at fuel n, for a function of the
   module that has a body, from the claims at every fuel below n.

   A function without a body is an extern function; its case is stage 6d,
   and stage 6e combines the two by cases on CF_Body. *)
theorem call_stmt_step:
  assumes T: "\<And>j tm. j < n \<Longrightarrow> term_sim j tm"
    and TS: "\<And>j tms. j < n \<Longrightarrow> terms_sim j tms"
    and PL: "\<And>j tm. j < n \<Longrightarrow> place_sim j tm"
    and LV: "\<And>j tm. j < n \<Longrightarrow> lvalue_sim j tm"
    and SS: "\<And>j stmts. j < n \<Longrightarrow> stmts_sim j stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
  shows "call_stmt_sim n f tys args"
proof (cases n)
  case 0
  show ?thesis unfolding 0 call_stmt_sim_def by simp
next
  case (Suc k)
  have k: "k < n" unfolding Suc by simp
  have TS': "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" using TS unfolding Suc by simp
  show ?thesis unfolding Suc by (rule call_stmt_sim_body[OF T[OF k] PL[OF k] LV[OF k] TS' SS[OF k] cf body])
qed

end

end
