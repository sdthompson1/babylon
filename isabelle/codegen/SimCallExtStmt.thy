theory SimCallExtStmt
  imports SimCallExtRun
begin

(* ========================================================================== *)
(* Stage 6d: call_stmt_sim for a function without a body, and the two call    *)
(* claims for every function of the module                                    *)
(* (minic/DESIGN.md, sections 6.2 and 12)                                     *)
(* ========================================================================== *)

(* The statement form of the call claim (call_stmt_sim, SimStmtCall.thy) for
   an extern function, with any parameters. The shape is that of
   call_stmt_sim_body (SimCallStmt.thy): Core's side (call_core_extern), the
   arguments (call_mid_site), the MS_Call, and the end of the claim
   (call_stmt_sim_tail). What is particular to an extern function is the
   MS_Call (call_run_extern_any): the model runs, the hypothesis extern_rep
   says what it does, and the caller's relation and invariant are shown in
   the memory that it hands back, for the store that apply_ref_updates
   gives. *)

context codegen_sim
begin

section \<open>The MS_Call\<close>

(* The call itself, at a call site (call_site, SimCallStmt.thy): the model
   runs, and the caller's state after it is as call_out says, for the state
   st' that Core has after the updates of the ref arguments (xs_call,
   SimCallExtRun.thy). *)
lemma call_run_extern_any:
  fixes st st' stn :: "'w InterpState" and ms1 :: "'w MState"
  assumes cs: "call_site m cnames mainName prog enc P hmap d ctx tight cg fm st ms1 f info tys args vs rvals svals avals
                 rrs subst R F1 T k"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and ok: "extern_ok f E"
    and Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, v)"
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
  by (rule call_site.xs_call[OF cs cf body ok Er aru vt sm' cok ifn ifl ifv fold])


section \<open>The arguments and the MS_Call\<close>

lemma call_mid_extern_any:
  fixes st st' stn :: "'w InterpState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and LV: "\<And>tm. lvalue_sim k tm"
    and TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and sza: "\<forall>t \<in> set args. term_szok cg st t" and szt: "\<forall>ty \<in> set tys. szok st ty"
    and lvs: "length vs = length (FI_TmArgs info)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and refok: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p))"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and ok: "extern_ok f E"
    and Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vt: "value_has_type genv v
               (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))"
    and sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    and cok: "callok st (f, tys)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs)))
                 (Inr (cleared st info tys)) = Inr stn"
  shows "call_stmt_mid_ok cg fm st st' f tys args info s' v"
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
  from call_run_extern_any[OF cs cf body ok Er aru vt sm' cok ifn ifl ifv fold]
  obtain ms2 retv fm2 msE where call: "calls ctx ms1 f (rvals @ svals @ avals) ms2 retv"
    and co: "call_out cg fm st st' R (ret_kind (FI_ReturnType info))
               (ity st (apply_subst ?subst (FI_ReturnType info))) v ms1 msE ms2 fm2 retv"
    by blast
  show "\<exists>ms1 vals ms2 retv fm2 msE. runs ctx msd (concat (map fst argsL)) ms1 MO_Normal \<and> mext msd ms1
            \<and> names_ok ms1 s'
            \<and> eval_exprs enc ms1 (retArgs @ map (cg_size cg) tys @ map snd argsL) = Some vals
            \<and> calls ctx ms1 f vals ms2 retv
            \<and> call_out cg fm st st' R (ret_kind (FI_ReturnType info))
                  (ity st (apply_subst ?subst (FI_ReturnType info))) v ms1 msE ms2 fm2 retv"
    apply (rule exI[of _ ms1], rule exI[of _ "rvals @ svals @ avals"], rule exI[of _ ms2], rule exI[of _ retv],
           rule exI[of _ fm2], rule exI[of _ msE])
    by (rule conjI[OF run1] conjI[OF x1] conjI[OF nm1] conjI[OF ev] conjI[OF call] co)+
qed


section \<open>The claim\<close>

(* call_stmt_sim for a function of the module without a body, from the term,
   term-list, place and lvalue claims at the fuel below. *)
lemma call_stmt_sim_extern:
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and LV: "\<And>tm. lvalue_sim k tm"
    and TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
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
  from call_core_extern[OF fr info cf body call] obtain E rrs vs w' us ifargs stn where
    ok: "extern_ok f E"
    and lrr: "length rrs = length (FI_TmArgs info)" and lvs: "length vs = length (FI_TmArgs info)"
    and alen: "length args = length (FI_TmArgs info)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and refok: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p))"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, v)"
    and aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and vp: "value_position st (Inr v) = Inr v"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    by (elim exE conjE)
  have vt: "value_has_type genv v (ity st ?irty)"
    using call_value_typed[OF fr info cat wrl call] unfolding fr_value_has_type_genv[OF fr] .
  have na: "\<not> is_allocated (IS_ExternAlloc st) v"
    using vp fr_mode[OF fr] by (simp add: value_position_Inr_iff)
  have len': "length (IS_Store st') = length (IS_Store st)" using apply_ref_updates_frame[OF aru] by simp
  have sm': "state_matches_env st' (CG_TyEnv cg) (FM_Typing fm)"
    by (rule call_state_typed[OF fr info cat wrl call len'])
  \<comment> \<open>the arguments and the call\<close>
  have mid: "call_stmt_mid_ok cg fm st st' f tys args info s' v"
    by (rule call_mid_extern_any[OF T PL LV TS cf body info cat tcp trt sza szt lvs evs lrr rrsdef refok nal
          ok Er aru vt sm' cok ifn ifl ifv fold])
  have "\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' ?rty ?irty res v"
    by (rule call_stmt_sim_tail[OF low fr si nm info cat tcp szr vt na mid])
  then obtain ms' fm' where A: "runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' ?rty ?irty res v"
    by (elim exE)
  have ls: "leak_step fm st ms fm' st' ms'" sorry \<comment> \<open>TODO (no-leak): not proved yet\<close>
  show "\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' ?rty ?irty res v
              \<and> leak_step fm st ms fm' st' ms'"
    using A ls by (intro exI[of _ ms'] exI[of _ fm']) simp
qed


section \<open>The steps\<close>

(* The statement form of the call claim at fuel n, for a function of the
   module without a body, from the claims at every fuel below n. *)
theorem call_stmt_step_extern:
  assumes T: "\<And>j tm. j < n \<Longrightarrow> term_sim j tm"
    and TS: "\<And>j tms. j < n \<Longrightarrow> terms_sim j tms"
    and PL: "\<And>j tm. j < n \<Longrightarrow> place_sim j tm"
    and LV: "\<And>j tm. j < n \<Longrightarrow> lvalue_sim j tm"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
  shows "call_stmt_sim n f tys args"
proof (cases n)
  case 0
  show ?thesis unfolding 0 call_stmt_sim_def by simp
next
  case (Suc k)
  have k: "k < n" unfolding Suc by simp
  have TS': "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" using TS unfolding Suc by simp
  show ?thesis unfolding Suc by (rule call_stmt_sim_extern[OF T[OF k] PL[OF k] LV[OF k] TS' cf body])
qed

(* The two call claims at fuel n for every function of the module, with a
   body or without, from the claims at every fuel below n. *)
theorem call_step_all:
  assumes T: "\<And>j tm. j < n \<Longrightarrow> term_sim j tm"
    and PL: "\<And>j tm. j < n \<Longrightarrow> place_sim j tm"
    and SS: "\<And>j stmts. j < n \<Longrightarrow> stmts_sim j stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf"
  shows "call_sim n f tys args"
proof (cases "CF_Body cf")
  case None
  show ?thesis by (rule call_step_extern[OF T PL cf None])
next
  case (Some body)
  show ?thesis by (rule call_step[OF T PL SS cf Some])
qed

theorem call_stmt_step_all:
  assumes T: "\<And>j tm. j < n \<Longrightarrow> term_sim j tm"
    and TS: "\<And>j tms. j < n \<Longrightarrow> terms_sim j tms"
    and PL: "\<And>j tm. j < n \<Longrightarrow> place_sim j tm"
    and LV: "\<And>j tm. j < n \<Longrightarrow> lvalue_sim j tm"
    and SS: "\<And>j stmts. j < n \<Longrightarrow> stmts_sim j stmts"
    and cf: "fmlookup (CM_Functions m) f = Some cf"
  shows "call_stmt_sim n f tys args"
proof (cases "CF_Body cf")
  case None
  show ?thesis by (rule call_stmt_step_extern[OF T TS PL LV cf None])
next
  case (Some body)
  show ?thesis by (rule call_stmt_step[OF T TS PL LV SS cf Some])
qed

end

end
