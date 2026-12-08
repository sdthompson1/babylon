theory SimStmtCall
  imports SimStmtDecl SimStmtAssign SimTermCast SimTermCall
begin

(* ========================================================================== *)
(* The simulation of statements: the two statements with a call               *)
(* (minic/DESIGN.md, section 12.9)                                            *)
(* ========================================================================== *)

(* `var x: ty = f<tys>(args)` and `lv = f<tys>(args)`, each with an optional
   cast of the result. Both are proved from the statement form of the call
   claim (call_stmt_sim, below) at lower fuel: the call's statements
   run to a state in which the caller's relation and invariant hold again,
   for the state that Core's call returns, and the result is where
   call_res_ok says. What follows the call is what follows the term of a
   `var` declaration or of an assignment: the cast (cast_call_res), which
   like a term writes only new blocks, and then the declaration with the
   store of the result (frame_bind_mut) or the store through the left-hand
   side (frame_store), which Core resolves in the state after the call.

   A call that returns the unit type has no result to store (call_store
   gives no statements): the variable is declared and holds the unit value,
   which has no bytes; and an assignment of the unit value changes nothing
   in Core either. *)


section \<open>A path updated with the value it holds\<close>

lemma fmupd_same: "fmlookup mp k = Some v \<Longrightarrow> fmupd k v mp = mp"
  by (rule fmap_ext) auto

lemma step_put_same: "step_get v s = Some v1 \<Longrightarrow> step_put v s v1 = Some v"
  by (cases v; cases s) (auto simp: AList.update_triv fmupd_same split: if_splits)

lemma update_value_at_path_same:
  "get_value_at_path v path = Inr u \<Longrightarrow> update_value_at_path v path u = Inr v"
proof (induction path arbitrary: v)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from Cons.prems obtain v1 where sg: "step_get v s = Some v1" and g: "get_value_at_path v1 rest = Inr u"
    by (auto simp: get_value_at_path_Cons)
  show ?case
    unfolding update_value_at_path_Cons using sg Cons.IH[OF g] step_put_same[OF sg] by blast
qed

(* The only value of the unit type. *)
lemma value_has_type_unit: "value_has_type env v (CoreTy_Record []) \<Longrightarrow> v = CV_Record []"
  by (cases v) auto


context codegen_sim
begin

section \<open>The statement form of the call claim\<close>

(* The call claim for the two call statements. Against call_sim: the callee
   may have ref parameters, the statement invariant of the caller is a
   premise (a ref argument is a location that the caller can write, inside
   its write set and apart from what it protects), and the conclusion is
   that of a statement that continues: the frame clause with the caller's
   write set, and the caller's relation and invariant for the state that
   Core's call returns, under a frame map that differs from the caller's in
   the footprint and the heap blocks, with a write set that has not grown
   but by new blocks. The environment is the caller's: a call declares
   temporaries only. The result is as in call_sim. *)
definition call_stmt_sim :: "nat \<Rightarrow> string \<Rightarrow> CoreType list \<Rightarrow> CoreTerm list \<Rightarrow> bool" where
  "call_stmt_sim fuel f tys args \<longleftrightarrow>
    (\<forall>cg s S res s' fm (st :: 'w InterpState) ms info st' v.
       lower_call cg f tys args s = Inr ((S, res), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> stmt_inv cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info \<longrightarrow>
       call_args_typed (CG_TyEnv cg) info tys args \<longrightarrow>
       list_all is_complete_type tys \<longrightarrow> list_all (is_runtime_type (CG_TyEnv cg)) tys \<longrightarrow>
       (\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)) \<longrightarrow>
       (\<forall>t \<in> set args. term_szok cg st t) \<longrightarrow> (\<forall>ty \<in> set tys. szok st ty) \<longrightarrow>
       szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) \<longrightarrow>
       callok st (f, tys) \<longrightarrow>
       interp_function_call d fuel st f tys args = Inr (st', v) \<longrightarrow>
       (\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v))"

lemma call_stmt_simI:
  assumes "\<And>cg s S res s' fm (st :: 'w InterpState) ms info st' v.
       lower_call cg f tys args s = Inr ((S, res), s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> stmt_inv cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info \<Longrightarrow>
       call_args_typed (CG_TyEnv cg) info tys args \<Longrightarrow>
       list_all is_complete_type tys \<Longrightarrow> list_all (is_runtime_type (CG_TyEnv cg)) tys \<Longrightarrow>
       \<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i) \<Longrightarrow>
       \<forall>t \<in> set args. term_szok cg st t \<Longrightarrow> \<forall>ty \<in> set tys. szok st ty \<Longrightarrow>
       szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) \<Longrightarrow>
       callok st (f, tys) \<Longrightarrow>
       interp_function_call d fuel st f tys args = Inr (st', v) \<Longrightarrow>
       \<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v"
  shows "call_stmt_sim fuel f tys args"
  unfolding call_stmt_sim_def by (intro allI impI) (rule assms; assumption)

lemma call_stmt_simD:
  assumes "call_stmt_sim fuel f tys args" and "lower_call cg f tys args s = Inr ((S, res), s')"
    and "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "names_ok ms s"
    and "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and "call_args_typed (CG_TyEnv cg) info tys args"
    and "list_all is_complete_type tys" and "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)"
    and "\<forall>t \<in> set args. term_szok cg st t" and "\<forall>ty \<in> set tys. szok st ty"
    and "szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
    and "callok st (f, tys)"
    and "interp_function_call d fuel st f tys args = Inr (st', v)"
  shows "\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v"
  by (rule assms(1)[unfolded call_stmt_sim_def, rule_format,
        OF assms(2-9) assms(10)[rule_format] assms(11)[rule_format] assms(12)[rule_format] assms(13-15)])


section \<open>The typing and the sizes of a call statement\<close>

(* The value that a call returns has the instantiated return type (type
   soundness of the interpreter), also when the function has ref
   parameters. *)
lemma call_value_typed:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms" and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cat: "call_args_typed (CG_TyEnv cg) info tys args"
    and refs: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)"
    and call: "interp_function_call d fuel st f tys args = Inr (st', v)"
  shows "value_has_type (CG_TyEnv cg) v (ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)))"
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
  then show ?thesis unfolding call by simp
qed

(* What the typing of the call of a call statement gives the call claim. *)
lemma impure_call_typed:
  fixes st :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms"
    and ict: "core_impure_call_type (CG_TyEnv cg) NotGhost f tys args = Some retTy"
  obtains info where "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and "call_args_typed (CG_TyEnv cg) info tys args"
    and "retTy = apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)"
    and "list_all is_complete_type tys" and "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)"
    and "is_well_kinded (CG_TyEnv cg) retTy" and "is_runtime_type (CG_TyEnv cg) retTy"
proof -
  from core_impure_call_type_fn_facts[OF ict] obtain info where
    info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and refs0: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref
                  \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)
                      \<and> ghost_lvalue_ok (CG_TyEnv cg) (param_mode NotGhost (snd (snd (FI_TmArgs info ! i)))) (args ! i)"
    by blast
  note cti = call_typed_impure[OF ict info fr_no_ghost_params[OF fr info]]
  have refs: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)"
    using refs0 by blast
  have wr: "is_well_kinded (CG_TyEnv cg) retTy" and rr: "is_runtime_type (CG_TyEnv cg) retTy"
    using core_impure_call_type_well_kinded_and_runtime[OF ict fr_wf[OF fr]] by simp_all
  show thesis by (rule that[OF info cti(1) cti(2) tcp trt refs wr rr])
qed

lemma stmt_szok_VarDeclCall:
  assumes "stmt_szok cg st (CoreStmt_VarDeclCall g x ty castOpt f tys args)"
    and "core_impure_call_type (CG_TyEnv cg) NotGhost f tys args = Some retTy"
  shows "szok st ty" and "szok st retTy" and "\<forall>ty \<in> set tys. szok st ty"
    and "\<forall>a \<in> set args. term_szok cg st a" and "callok st (f, tys)"
proof -
  from assms obtain ls where th: "those (map (term_types (CG_TyEnv cg)) args) = Some ls"
    and f: "\<forall>ty' \<in> set (ty # retTy # (case castOpt of None \<Rightarrow> [] | Some t \<Rightarrow> [t]) @ tys @ concat ls). szok st ty'"
    and c: "\<forall>c \<in> set ((f, tys) # concat (map term_calls args)). callok st c"
    unfolding stmt_szok_def by (auto split: option.splits)
  show "szok st ty" and "szok st retTy" and "\<forall>ty \<in> set tys. szok st ty" using f by simp_all
  show "callok st (f, tys)" using c by simp
  show "\<forall>a \<in> set args. term_szok cg st a"
  proof
    fix a assume a: "a \<in> set args"
    have "\<forall>ty \<in> set (concat ls). szok st ty" using f by simp
    from term_tys_all_of_those[OF th this a] show "term_szok cg st a"
      by (rule term_allI) (use c a in auto)
  qed
qed

lemma stmt_szok_AssignCall:
  assumes "stmt_szok cg st (CoreStmt_AssignCall g lhs castOpt f tys args)"
    and "core_impure_call_type (CG_TyEnv cg) NotGhost f tys args = Some retTy"
  shows "term_szok cg st lhs" and "szok st retTy" and "\<forall>ty \<in> set tys. szok st ty"
    and "\<forall>a \<in> set args. term_szok cg st a" and "callok st (f, tys)"
proof -
  from assms obtain l ls where tl: "term_types (CG_TyEnv cg) lhs = Some l"
    and th: "those (map (term_types (CG_TyEnv cg)) args) = Some ls"
    and f: "\<forall>ty' \<in> set (retTy # (case castOpt of None \<Rightarrow> [] | Some t \<Rightarrow> [t]) @ tys @ l @ concat ls). szok st ty'"
    and c: "\<forall>c \<in> set ((f, tys) # term_calls lhs @ concat (map term_calls args)). callok st c"
    unfolding stmt_szok_def by (auto split: option.splits)
  show "szok st retTy" and "\<forall>ty \<in> set tys. szok st ty" using f by simp_all
  show "callok st (f, tys)" using c by simp
  show "term_szok cg st lhs"
    by (rule term_allI) (use tl f c in \<open>auto simp: term_tys_all_def\<close>)
  show "\<forall>a \<in> set args. term_szok cg st a"
  proof
    fix a assume a: "a \<in> set args"
    have "\<forall>ty \<in> set (concat ls). szok st ty" using f by simp
    from term_tys_all_of_those[OF th this a] show "term_szok cg st a"
      by (rule term_allI) (use c a in auto)
  qed
qed

(* The size hypotheses and the result of a call read the Core state through
   the type arguments only, which a call puts back. *)
lemma term_szok_cong:
  fixes st st' :: "'w InterpState"
  assumes "IS_TyArgs st' = IS_TyArgs st"
  shows "term_szok cg st' tm = term_szok cg st tm"
  unfolding szok_cong[OF assms] callok_cong[OF assms] ..

lemma call_res_ok_cong:
  fixes st st1 :: "'w InterpState"
  assumes "IS_TyArgs st1 = IS_TyArgs st"
  shows "call_res_ok F st1 ms ms' rty irty res v = call_res_ok F st ms ms' rty irty res v"
  unfolding call_res_ok_def assms ..


section \<open>The lowering of the two statements\<close>

lemma lower_VarDeclCall_E:
  assumes l: "lower_stmt cg (CoreStmt_VarDeclCall NotGhost x ty castOpt f tys args) s = Inr ((S, cg'), s')"
    and ct: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_VarDeclCall NotGhost x ty castOpt f tys args) = Some env'"
    and ict: "core_impure_call_type (CG_TyEnv cg) NotGhost f tys args = Some retTy"
  obtains Sc res s1 Scast res' s2 decl rep s3 init where
    "lower_call cg f tys args s = Inr ((Sc, res), s1)"
    and "cast_call_res cg retTy castOpt res s1 = Inr ((Scast, res'), s2)"
    and "decl_local cg x ty s2 = Inr ((decl, rep), s3)"
    and "call_store cg (init_local cg rep ty) ty res' s3 = Inr (init, s')"
    and "S = Sc @ Scast @ [decl] @ init" and "cg' = cg_bind_var cg env' x rep"
proof -
  have unf: "cg_bind (lower_call cg f tys args) (\<lambda>(Sc, res).
      cg_bind (cast_call_res cg retTy castOpt res) (\<lambda>(Scast, res').
      cg_bind (decl_local cg x ty) (\<lambda>(decl, rep).
      cg_bind (call_store cg (init_local cg rep ty) ty res') (\<lambda>init.
      cg_return (Sc @ Scast @ [decl] @ init, cg_bind_var cg env' x rep))))) s = Inr ((S, cg'), s')"
    by (rule impure_ret_type_bind_InrE[OF env_after_InrE[OF l[unfolded lower_stmt.simps] ct] ict])
  from unf obtain r1 s1 where lc': "lower_call cg f tys args s = Inr (r1, s1)"
    and k1: "(\<lambda>(Sc, res). cg_bind (cast_call_res cg retTy castOpt res) (\<lambda>(Scast, res').
      cg_bind (decl_local cg x ty) (\<lambda>(decl, rep).
      cg_bind (call_store cg (init_local cg rep ty) ty res') (\<lambda>init.
      cg_return (Sc @ Scast @ [decl] @ init, cg_bind_var cg env' x rep))))) r1 s1 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain Sc res where r1: "r1 = (Sc, res)" by (cases r1)
  have lc: "lower_call cg f tys args s = Inr ((Sc, res), s1)" using lc' r1 by simp
  from k1[unfolded r1 case_prod_conv] obtain r2 s2 where ccr': "cast_call_res cg retTy castOpt res s1 = Inr (r2, s2)"
    and k2: "(\<lambda>(Scast, res'). cg_bind (decl_local cg x ty) (\<lambda>(decl, rep).
      cg_bind (call_store cg (init_local cg rep ty) ty res') (\<lambda>init.
      cg_return (Sc @ Scast @ [decl] @ init, cg_bind_var cg env' x rep)))) r2 s2 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain Scast res' where r2: "r2 = (Scast, res')" by (cases r2)
  have ccr: "cast_call_res cg retTy castOpt res s1 = Inr ((Scast, res'), s2)" using ccr' r2 by simp
  from k2[unfolded r2 case_prod_conv] obtain r3 s3 where dl': "decl_local cg x ty s2 = Inr (r3, s3)"
    and k3: "(\<lambda>(decl, rep). cg_bind (call_store cg (init_local cg rep ty) ty res') (\<lambda>init.
      cg_return (Sc @ Scast @ [decl] @ init, cg_bind_var cg env' x rep))) r3 s3 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain decl rep where r3: "r3 = (decl, rep)" by (cases r3)
  have dl: "decl_local cg x ty s2 = Inr ((decl, rep), s3)" using dl' r3 by simp
  from k3[unfolded r3 case_prod_conv] obtain init s4 where cs: "call_store cg (init_local cg rep ty) ty res' s3 = Inr (init, s4)"
    and k4: "cg_return (Sc @ Scast @ [decl] @ init, cg_bind_var cg env' x rep) s4 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  from k4 have S: "S = Sc @ Scast @ [decl] @ init" and cg': "cg' = cg_bind_var cg env' x rep" and s4: "s4 = s'"
    by (auto simp: cg_return_def)
  show thesis by (rule that[OF lc ccr dl cs[unfolded s4] S cg'])
qed

lemma lower_AssignCall_E:
  assumes l: "lower_stmt cg (CoreStmt_AssignCall NotGhost lv castOpt f tys args) s = Inr ((S, cg'), s')"
    and tl: "core_term_type (CG_TyEnv cg) NotGhost lv = Some lhsTy"
    and ict: "core_impure_call_type (CG_TyEnv cg) NotGhost f tys args = Some retTy"
  obtains Sc res s1 Scast res' s2 Ss where
    "lower_call cg f tys args s = Inr ((Sc, res), s1)"
    and "cast_call_res cg retTy castOpt res s1 = Inr ((Scast, res'), s2)"
    and "call_store cg (lower_store cg lv lhsTy) lhsTy res' s2 = Inr (Ss, s')"
    and "S = Sc @ Scast @ Ss" and "cg' = cg"
proof -
  have unf: "cg_bind (lower_call cg f tys args) (\<lambda>(Sc, res).
      cg_bind (cast_call_res cg retTy castOpt res) (\<lambda>(Scast, res').
      cg_bind (call_store cg (lower_store cg lv lhsTy) lhsTy res') (\<lambda>Ss.
      cg_return (Sc @ Scast @ Ss, cg)))) s = Inr ((S, cg'), s')"
    by (rule impure_ret_type_bind_InrE[OF ty_of_bind_InrE[OF l[unfolded lower_stmt.simps] tl] ict])
  from unf obtain r2 s1 where lc': "lower_call cg f tys args s = Inr (r2, s1)"
    and k2: "(\<lambda>(Sc, res). cg_bind (cast_call_res cg retTy castOpt res) (\<lambda>(Scast, res').
      cg_bind (call_store cg (lower_store cg lv lhsTy) lhsTy res') (\<lambda>Ss.
      cg_return (Sc @ Scast @ Ss, cg)))) r2 s1 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain Sc res where r2: "r2 = (Sc, res)" by (cases r2)
  have lc: "lower_call cg f tys args s = Inr ((Sc, res), s1)" using lc' r2 by simp
  from k2[unfolded r2 case_prod_conv] obtain r3 s2 where ccr': "cast_call_res cg retTy castOpt res s1 = Inr (r3, s2)"
    and k3: "(\<lambda>(Scast, res'). cg_bind (call_store cg (lower_store cg lv lhsTy) lhsTy res') (\<lambda>Ss.
      cg_return (Sc @ Scast @ Ss, cg))) r3 s2 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  obtain Scast res' where r3: "r3 = (Scast, res')" by (cases r3)
  have ccr: "cast_call_res cg retTy castOpt res s1 = Inr ((Scast, res'), s2)" using ccr' r3 by simp
  from k3[unfolded r3 case_prod_conv] obtain Ss s4 where cs: "call_store cg (lower_store cg lv lhsTy) lhsTy res' s2 = Inr (Ss, s4)"
    and k4: "cg_return (Sc @ Scast @ Ss, cg) s4 = Inr ((S, cg'), s')"
    by (rule cg_bind_InrE)
  from k4 have S: "S = Sc @ Scast @ Ss" and cg': "cg' = cg" and s4: "s4 = s'" by (auto simp: cg_return_def)
  show thesis by (rule that[OF lc ccr cs[unfolded s4] S cg'])
qed


section \<open>The result of a call, and its cast\<close>

(* The result of a call as the result of a term of the instantiated return
   type (call_result_expr): the value, or the return buffer, loaded if the
   instantiated type is scalar; nothing for the unit type. *)
lemma call_res_expr_ok:
  fixes st :: "'w InterpState" and ms0 ms1 :: "'w MState"
  assumes cr: "call_res_ok F st ms0 ms1 rty (apply_subst sb rty) res v" and new: "new_blocks ms0 ms1 \<subseteq> F"
  shows "(\<exists>e. call_result_expr (apply_subst sb rty) res = Some e \<and> res_ok F st ms1 e (apply_subst sb rty) v)
         \<or> (res = CR_Unit \<and> rty = CoreTy_Record [] \<and> v = CV_Record [])"
proof (cases "ret_kind rty")
  case (RK_Scalar cty)
  from cr RK_Scalar obtain e1 mv where res: "res = CR_Scalar e1" and st1: "stable F ms1 e1"
    and sv: "scalar_val hmap v = Some mv" and ht: "val_has_ty mv cty"
    and e1v: "eval_expr enc ms1 e1 = Some mv"
    unfolding call_res_ok_def by auto
  have sc0: "scalar_ty rty = Some cty" by (rule ret_kind_ScalarD[OF RK_Scalar])
  have sc: "scalar_ty (apply_subst sb rty) = Some cty" unfolding scalar_ty_ity[OF sc0] by (rule sc0)
  have "res_ok F st ms1 e1 (apply_subst sb rty) v" by (rule res_ok_scalarI[OF sc sv ht e1v st1])
  then show ?thesis unfolding res by (simp add: call_result_expr_def)
next
  case RK_Buf
  from cr RK_Buf obtain p q where res: "res = CR_Place p" and stp: "stable F ms1 p"
    and pv: "eval_expr enc ms1 p = Some (MV_Ptr q)"
    and va: "val_at (new_blocks ms0 ms1) ms1 q (ity st (apply_subst sb rty)) v"
    unfolding call_res_ok_def by auto
  have po: "place_ok F st ms1 p (apply_subst sb rty) v" by (rule place_okI[OF pv val_at_mono[OF va new] stp])
  have "res_ok F st ms1 (load_at (apply_subst sb rty) p) (apply_subst sb rty) v" by (rule place_ok_load_at[OF po])
  then show ?thesis unfolding res by (simp add: call_result_expr_def)
next
  case RK_Unit
  from cr RK_Unit have "res = CR_Unit" and "v = CV_Record []" unfolding call_res_ok_def by simp_all
  then show ?thesis using ret_kind_UnitD[OF RK_Unit] by simp
qed

(* A cast of a result (cast_result): a numeric cast of the value, or an
   array cast of the place. The statements, if any, build a descriptor. *)
lemma cast_result_run:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and cr: "cast_result cg fromTy toTy e s = Inr ((S, e'), s')"
    and co: "cast_ok (CG_TyEnv cg) fromTy toTy"
    and rtf: "is_runtime_type (CG_TyEnv cg) fromTy" and rtt: "is_runtime_type (CG_TyEnv cg) toTy"
    and wkf: "is_well_kinded (CG_TyEnv cg) fromTy"
    and szf: "szok st fromTy" and szt: "szok st toTy"
    and r: "res_ok F st ms e fromTy v"
    and foot: "FM_Foot fm \<subseteq> F" and below: "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and cv: "cast_value toTy v = Inr v1"
  shows "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
           \<and> res_ok (F \<union> new_blocks ms ms') st ms' e' toTy v1"
proof (cases "scalar_ty toTy")
  case (Some cty)
  \<comment> \<open>a numeric cast: no statements\<close>
  from cr Some have S: "S = []" and e': "e' = ME_Cast cty e" and s': "s' = s"
    by (simp_all add: cast_result_def)
  have "is_numeric_type toTy" using co Some by (cases toTy) (auto simp: cast_ok_def)
  then obtain sg b where t: "toTy = CoreTy_FiniteInt sg b" using Some by (cases toTy) auto
  have "is_numeric_type fromTy" using co unfolding t by (cases fromTy) (auto simp: cast_ok_def)
  then obtain sg' b' where f: "fromTy = CoreTy_FiniteInt sg' b'" using rtf by (rule runtime_numeric_finite)
  have sc1: "scalar_ty fromTy = Some (CTy_Int sg' b')" unfolding f by simp
  from res_ok_scalarD[OF r sc1] obtain mv1 where sv1: "scalar_val hmap v = Some mv1"
    and e1v: "eval_expr enc ms e = Some mv1" and st1: "stable F ms e"
    by blast
  from cast_value_sim[OF cv Some sv1] obtain mr where
    op: "MiniCSemantics.eval_cast cty mv1 = Some mr" and svr: "scalar_val hmap v1 = Some mr"
    by blast
  have hty: "val_has_ty mr cty" by (rule eval_cast_has_ty[OF op])
  have r': "res_ok F st ms e' toTy v1"
    unfolding e' by (rule res_ok_scalarI[OF Some svr hty _ stable_Cast[OF st1]]) (simp add: e1v op)
  have nb: "F \<union> new_blocks ms ms = F" by (simp add: new_blocks_def)
  show ?thesis
    by (rule exI[of _ ms]) (use r' nm in \<open>simp add: S s' nb\<close>)
next
  case None
  \<comment> \<open>an array cast of the place\<close>
  from co show ?thesis
  proof (cases rule: cast_ok_cases)
    case Num
    from Num(2) rtt obtain sg b where "toTy = CoreTy_FiniteInt sg b" by (rule runtime_numeric_finite)
    with None show ?thesis by simp
  next
    case (Array ety dims dims')
    note f = Array(1) and c = Array(2)
    from cr None have cp: "cast_place cg fromTy toTy e s = Inr ((S, e'), s')" by (simp add: cast_result_def)
    have sc1: "scalar_ty fromTy = None" unfolding f by simp
    from res_ok_placeD[OF r sc1] obtain q1 where evp: "eval_expr enc ms e = Some (MV_Ptr q1)"
      and va: "val_at F ms q1 (ity st fromTy) v" and stb: "stable F ms e"
      by (rule place_okE)
    have sg: "step_get v (LVPath_ArrayCast dims') = Some v1"
      by (rule cast_value_step_get[OF cv[unfolded c]])
    have "\<exists>ms2. runs ctx ms S ms2 MO_Normal \<and> mext ms ms2 \<and> names_ok ms2 s'
                \<and> place_ok (F \<union> new_blocks ms ms2) st ms2 e' (CoreTy_Array ety dims') v1"
      by (rule cast_place_ok[OF fr nm cp[unfolded f c] wkf[unfolded f] szf[unfolded f] Array(4)[unfolded c]
                                szt[unfolded c] evp stb foot subset_refl below va[unfolded f] sg
                                cast_ok_alloc_dims[OF co[unfolded f c]]])
         (intro exI conjI)
    then obtain ms2 where run2: "runs ctx ms S ms2 MO_Normal" and ext2: "mext ms ms2"
      and nm2: "names_ok ms2 s'"
      and po: "place_ok (F \<union> new_blocks ms ms2) st ms2 e' (CoreTy_Array ety dims') v1"
      by (elim exE conjE)
    have "res_ok (F \<union> new_blocks ms ms2) st ms2 e' toTy v1"
      unfolding c by (rule res_ok_placeI[OF po]) simp
    with run2 ext2 nm2 show ?thesis by blast
  qed
qed

(* The result of a call after its optional cast (cast_call_res), as the
   result of a term of the type of the statement; or nothing, for a call
   that returns the unit type. *)
lemma call_res_cast:
  fixes st :: "'w InterpState" and ms0 ms1 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms1" and nm: "names_ok ms1 s1"
    and cc: "cast_call_res cg retTy castOpt res s1 = Inr ((Scast, res'), s2)"
    and crt: "cast_result_type (CG_TyEnv cg) NotGhost retTy castOpt = Some ty"
    and retTy: "retTy = apply_subst sb rty"
    and wkr: "is_well_kinded (CG_TyEnv cg) retTy" and rtr: "is_runtime_type (CG_TyEnv cg) retTy"
    and szr: "szok st retTy" and szt: "szok st ty"
    and cr: "call_res_ok F st ms0 ms1 rty retTy res v" and new: "new_blocks ms0 ms1 \<subseteq> F"
    and foot: "FM_Foot fm \<subseteq> F" and below: "F \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and cv: "apply_cast_opt castOpt v = Inr v1"
  shows "\<exists>ms2. runs ctx ms1 Scast ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s2
           \<and> ((\<exists>e. call_result_expr ty res' = Some e \<and> res_ok (F \<union> new_blocks ms1 ms2) st ms2 e ty v1)
              \<or> (res' = CR_Unit \<and> ty = CoreTy_Record [] \<and> v1 = CV_Record []))"
proof (cases castOpt)
  case None
  from cc None have S: "Scast = []" and res': "res' = res" and s2: "s2 = s1"
    by (simp_all add: cast_call_res_def cg_return_def)
  from crt None have ty: "ty = retTy" by (simp add: cast_result_type_def)
  from cv None have v1: "v1 = v" by simp
  have nb: "F \<union> new_blocks ms1 ms1 = F" by (simp add: new_blocks_def)
  from call_res_expr_ok[OF cr[unfolded retTy] new]
  have "(\<exists>e. call_result_expr ty res' = Some e \<and> res_ok F st ms1 e ty v1)
        \<or> (res' = CR_Unit \<and> ty = CoreTy_Record [] \<and> v1 = CV_Record [])"
    unfolding ty res' v1 retTy by auto
  then show ?thesis
    by (intro exI[of _ ms1]) (use nm in \<open>simp add: S s2 nb\<close>)
next
  case (Some toTy)
  from crt Some have ty: "ty = toTy" and co: "cast_ok (CG_TyEnv cg) retTy toTy"
    and rtt: "is_runtime_type (CG_TyEnv cg) toTy"
    by (auto simp: cast_result_type_def split: if_splits)
  from cv Some have cv': "cast_value toTy v = Inr v1" by simp
  from cc obtain e S1 e1 where cr0: "call_result_expr retTy res = Some e"
    and cres: "cast_result cg retTy toTy e s1 = Inr ((S1, e1), s2)"
    and S: "Scast = S1" and res': "res' = (if is_scalar toTy then CR_Scalar e1 else CR_Place e1)"
    unfolding cast_call_res_def Some
    by (auto simp: cg_return_def internal_def cg_fail_def split: option.splits elim!: cg_bind_InrE)
  from call_res_expr_ok[OF cr[unfolded retTy] new] cr0
  have r: "res_ok F st ms1 e retTy v" unfolding retTy by (auto simp: call_result_expr_def)
  from cast_result_run[OF fr nm cres co rtr rtt wkr szr szt[unfolded ty] r foot below cv']
  obtain ms2 where run2: "runs ctx ms1 S1 ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s2"
    and r2: "res_ok (F \<union> new_blocks ms1 ms2) st ms2 e1 toTy v1"
    by blast
  have "call_result_expr toTy res' = Some e1"
    unfolding res' by (cases "scalar_ty toTy") (simp_all add: call_result_expr_def load_at_def)
  with run2 ext2 nm2 r2 show ?thesis unfolding S ty by blast
qed


section \<open>The declaration of a local and the store of its first value\<close>

(* decl_local and init_local, run in a state in which the result e of a term
   is valid: the new variable is in a new block and holds the value. *)
lemma decl_init_run:
  fixes st :: "'w InterpState" and ms1 :: "'w MState"
  assumes fr1: "frame_rel cg fm st ms1" and nm1: "names_ok ms1 s1"
    and dl: "decl_local cg x ty s1 = Inr ((decl, rep), s2)"
    and il: "init_local cg rep ty e s2 = Inr (init, s')"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and r1: "res_ok F st ms1 e ty v1" and F: "F \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and vt: "value_has_type genv v1 (ity st ty)"
    and re: "\<And>mem bs. rep_val genv enc hmap mem (ity st ty) v1 bs
               \<Longrightarrow> reach_blocks genv enc mem (ity st ty) v1 bs = {}"
  shows "\<exists>ms2 n cty. runs ctx ms1 ([decl] @ init) ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
          \<and> MM_Next (MS_Mem ms1) < MM_Next (MS_Mem ms2)
          \<and> ((rep = VR_Scalar n cty \<and> scalar_ty ty = Some cty
                \<and> MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar cty (MM_Next (MS_Mem ms1))))
             \<or> (rep = VR_Buf n \<and> scalar_ty ty = None
                \<and> MiniCSemantics.lookup_var ms2 n = Some (MVar_Buf (MM_Next (MS_Mem ms1)))))
          \<and> val_at {MM_Next (MS_Mem ms1)} ms2 (MP_Addr (MM_Next (MS_Mem ms1)) 0) (ity st ty) v1"
proof -
  let ?b = "MM_Next (MS_Mem ms1)"
  from dl obtain n where ln: "local_name (CG_Fun cg) x s1 = Inr (n, s2)"
    and dr: "(decl, rep) = (case scalar_ty ty of
                              Some cty \<Rightarrow> (MS_DeclScalar n cty, VR_Scalar n cty)
                            | None \<Rightarrow> (MS_DeclBuf n (buf_size (cg_size cg ty)), VR_Buf n))"
    by (auto simp: decl_local_def elim!: cg_bind_InrE)
  note lnf = local_name_Inr[OF ln]
  have fresh: "MiniCSemantics.lookup_var ms1 n = None" by (rule names_ok_fresh[OF nm1 lnf(1)])
  have bF: "?b \<notin> F" using F by auto
  show ?thesis
  proof (cases "scalar_ty ty")
    case (Some cty)
    from dr Some have decl: "decl = MS_DeclScalar n cty" and rep: "rep = VR_Scalar n cty" by simp_all
    from il have init: "init = [MS_Assign n e]" and s': "s' = s2" unfolding rep init_local_def by simp_all
    from res_ok_scalarD[OF r1 Some] obtain mv1 where sv1: "scalar_val hmap v1 = Some mv1"
      and ht1: "val_has_ty mv1 cty" and e1v: "eval_expr enc ms1 e = Some mv1"
      by blast
    from runs_decl_assign_enc[OF fresh fr_mem_wf[OF fr1] e1v ht1]
    obtain ms2 where run: "runs ctx ms1 [MS_DeclScalar n cty, MS_Assign n e] ms2 MO_Normal"
      and ext: "mext ms1 ms2" and nx: "MM_Next (MS_Mem ms2) = Suc ?b"
      and lk: "MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar cty ?b)"
      and oth: "\<And>y. y \<noteq> n \<Longrightarrow> MiniCSemantics.lookup_var ms2 y = MiniCSemantics.lookup_var ms1 y"
      and ld: "mem_load enc (MS_Mem ms2) cty (MP_Addr ?b 0) = Some mv1"
      by blast
    have nm2: "names_ok ms2 s'" unfolding s' by (rule names_ok_new_var[OF nm1 lnf(2) oth])
    have ity1: "ity st ty = ty" by (rule scalar_ty_ity[OF Some])
    have va: "val_at {?b} ms2 (MP_Addr ?b 0) (ity st ty) v1"
      unfolding ity1 by (rule var_holds_val_at[OF lk ld Some sv1 vt[unfolded ity1]]) simp
    show ?thesis
      by (rule exI[of _ ms2], rule exI[of _ n], rule exI[of _ cty])
         (use run ext nm2 nx lk va rep Some in \<open>simp add: decl init\<close>)
  next
    case None
    from dr None have decl: "decl = MS_DeclBuf n (buf_size (cg_size cg ty))" and rep: "rep = VR_Buf n"
      by simp_all
    from il have init: "init = [MS_Copy (ME_AddrOf n) e (cg_size cg ty)]" and s': "s' = s2"
      unfolding rep init_local_def by simp_all
    note evs = eval_cg_size(1)[OF fr1 wk szk]
    from eval_buf_size[OF evs gsz_fits[OF szk]] obtain kb where
      szb: "eval_size enc ms1 (buf_size (cg_size cg ty)) = Some kb" and nz: "kb \<noteq> 0"
      and le: "gsz genv enc (ity st ty) \<le> kb"
      by blast
    let ?ms2 = "declare_var ms1 n MVar_Buf kb"
    have run2: "runs ctx ms1 [decl] ?ms2 MO_Normal"
      unfolding decl by (rule runs_decl_buf(1)[OF fresh szb[folded ctx_enc] nz])
    have ext2: "mext ms1 ?ms2" by (rule mext_declare[OF fresh])
    have nm2: "names_ok ?ms2 s2" by (rule names_ok_declare[OF nm1 lnf(2)])
    have nx2: "MM_Next (MS_Mem ?ms2) = Suc ?b" by simp
    have tv: "temp_var st ?ms2 ty n ?b"
      unfolding temp_var_def None option.case using le by (simp add: lookup_var_declare)
    have fr2: "frame_rel cg fm st ?ms2" by (rule frame_rel_mext[OF fr1 ext2])
    have r2: "res_ok F st ?ms2 e ty v1" by (rule res_ok_keeps[OF r1 mext_keeps[OF ext2 F]])
    show ?thesis
    proof (rule runs_temp_store[OF fr2 wk szk tv r2 vt bF])
      fix m'
      let ?ms3 = "?ms2 \<lparr> MS_Mem := m' \<rparr>"
      assume run3: "runs1 ctx ?ms2 (temp_store cg ty n e) ?ms3 MO_Normal"
        and mx: "\<And>n'. n' \<le> ?b \<Longrightarrow> mextw n' ?ms2 ?ms3"
        and va0: "(\<And>mem bs. rep_val genv enc hmap mem (ity st ty) v1 bs
                     \<Longrightarrow> reach_blocks genv enc mem (ity st ty) v1 bs = {})
                  \<Longrightarrow> val_at {?b} ?ms3 (MP_Addr ?b 0) (ity st ty) v1"
      have ts: "temp_store cg ty n e = MS_Copy (ME_AddrOf n) e (cg_size cg ty)"
        unfolding temp_store_def None by simp
      have run: "runs ctx ms1 ([decl] @ init) ?ms3 MO_Normal"
        unfolding init by (rule runs_append[OF run2 runs_single[OF run3[unfolded ts]]])
      have ext: "mext ms1 ?ms3" by (rule mextw_trans'[OF ext2 mx[OF order_refl]])
      have nm3: "names_ok ?ms3 s'" unfolding s' by (rule names_ok_cong[OF nm2]) simp
      have nx3: "?b < MM_Next (MS_Mem ?ms3)" using mextw_next[OF mx[OF order_refl]] nx2 by simp
      have lk: "MiniCSemantics.lookup_var ?ms3 n = Some (MVar_Buf ?b)" by (simp add: lookup_var_declare)
      have va: "val_at {?b} ?ms3 (MP_Addr ?b 0) (ity st ty) v1" by (rule va0) (rule re)
      show ?thesis
        by (rule exI[of _ ?ms3], rule exI[of _ n])
           (use run ext nm3 nx3 lk va rep None in blast)
    qed
  qed
qed

(* The same for the unit type when there is nothing to store (the result of
   a call that returns it): the declared buffer holds the unit value, which
   has no bytes. *)
lemma decl_unit_run:
  fixes st :: "'w InterpState" and ms1 :: "'w MState"
  assumes fr1: "frame_rel cg fm st ms1" and nm1: "names_ok ms1 s1"
    and dl: "decl_local cg x (CoreTy_Record []) s1 = Inr ((decl, rep), s2)"
    and wk: "is_well_kinded (CG_TyEnv cg) (CoreTy_Record [])" and szk: "szok st (CoreTy_Record [])"
  shows "\<exists>ms2 n. runs ctx ms1 [decl] ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s2
          \<and> MM_Next (MS_Mem ms1) < MM_Next (MS_Mem ms2)
          \<and> rep = VR_Buf n \<and> MiniCSemantics.lookup_var ms2 n = Some (MVar_Buf (MM_Next (MS_Mem ms1)))
          \<and> val_at {MM_Next (MS_Mem ms1)} ms2 (MP_Addr (MM_Next (MS_Mem ms1)) 0) (CoreTy_Record []) (CV_Record [])"
proof -
  let ?b = "MM_Next (MS_Mem ms1)" and ?ty = "CoreTy_Record []"
  from dl obtain n where ln: "local_name (CG_Fun cg) x s1 = Inr (n, s2)"
    and decl: "decl = MS_DeclBuf n (buf_size (cg_size cg ?ty))" and rep: "rep = VR_Buf n"
    by (auto simp: decl_local_def elim!: cg_bind_InrE)
  note lnf = local_name_Inr[OF ln]
  have fresh: "MiniCSemantics.lookup_var ms1 n = None" by (rule names_ok_fresh[OF nm1 lnf(1)])
  note evs = eval_cg_size(1)[OF fr1 wk szk]
  from eval_buf_size[OF evs gsz_fits[OF szk]] obtain kb where
    szb: "eval_size enc ms1 (buf_size (cg_size cg ?ty)) = Some kb" and nz: "kb \<noteq> 0"
    by blast
  let ?ms2 = "declare_var ms1 n MVar_Buf kb"
  have run2: "runs ctx ms1 [decl] ?ms2 MO_Normal"
    unfolding decl by (rule runs_decl_buf(1)[OF fresh szb[folded ctx_enc] nz])
  have ext2: "mext ms1 ?ms2" by (rule mext_declare[OF fresh])
  have nm2: "names_ok ?ms2 s2" by (rule names_ok_declare[OF nm1 lnf(2)])
  have nx2: "?b < MM_Next (MS_Mem ?ms2)" by simp
  have lk: "MiniCSemantics.lookup_var ?ms2 n = Some (MVar_Buf ?b)" by (simp add: lookup_var_declare)
  have va: "val_at {?b} ?ms2 (MP_Addr ?b 0) ?ty (CV_Record [])"
    by (rule val_at_unit[OF declare_var_block]) simp
  show ?thesis
    by (rule exI[of _ ?ms2], rule exI[of _ n]) (use run2 ext2 nm2 nx2 lk va rep in blast)
qed


section \<open>After the call\<close>

(* The frame clause of the call, followed by statements that write only new
   blocks. *)
lemma ext_frame_then_mext:
  fixes ms ms1 ms2 :: "'w MState"
  assumes ef: "ext_frame R X ms ms1" and mx: "mext ms1 ms2" and wf: "mem_wf (MS_Mem ms)"
  shows "ext_frame R X ms ms2"
proof -
  have ef2: "ext_frame {} {} ms1 ms2" by (rule mext_ext_frame[OF mx ef_wf[OF ef wf]])
  have wl: "wr_le ms {} {} R X" unfolding wr_le_def by simp
  show ?thesis by (rule ext_frame_trans[OF ef ef2 wl _ wf]) simp
qed


section \<open>The declaration of a var from a call\<close>

lemma stmt_sim_VarDeclCall:
  assumes IH: "call_stmt_sim k f tys args"
  shows "stmt_sim (Suc k) (CoreStmt_VarDeclCall g x ty castOpt f tys args)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l0: "lower_stmt cg (CoreStmt_VarDeclCall g x ty castOpt f tys args) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and ct0: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_VarDeclCall g x ty castOpt f tys args) = Some env'"
    and gf': "core_statement_ghost_free (CoreStmt_VarDeclCall g x ty castOpt f tys args)"
    and sz: "stmt_szok cg st (CoreStmt_VarDeclCall g x ty castOpt f tys args)"
    and ex0: "interp_statement d (Suc k) st (CoreStmt_VarDeclCall g x ty castOpt f tys args) = Inr res"
  let ?env = "CG_TyEnv cg"
  from gf' have g: "g = NotGhost" by simp
  note l = l0[unfolded g] and ct = ct0[unfolded g] and ex = ex0[unfolded g]
  \<comment> \<open>the typing\<close>
  from ct obtain retTy where wk: "is_well_kinded ?env ty" and cty: "is_complete_type ty"
    and ict: "core_impure_call_type ?env NotGhost f tys args = Some retTy"
    and crt: "cast_result_type ?env NotGhost retTy castOpt = Some ty"
    and env': "env' = ?env \<lparr> TE_LocalVars := fmupd x ty (TE_LocalVars ?env),
                              TE_GhostLocals := fminus (TE_GhostLocals ?env) {|x|},
                              TE_ConstLocals := fminus (TE_ConstLocals ?env) {|x|} \<rparr>"
    by (auto split: if_splits option.splits)
  from impure_call_typed[OF fr ict] obtain info where info: "fmlookup (TE_Functions ?env) f = Some info"
    and cat: "call_args_typed ?env info tys args"
    and retTy: "retTy = apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type ?env) tys"
    and refs: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue ?env (args ! i)"
    and wkr: "is_well_kinded ?env retTy" and rtr: "is_runtime_type ?env retTy"
    by blast
  note szs = stmt_szok_VarDeclCall[OF sz ict]
  \<comment> \<open>the lowering\<close>
  from lower_VarDeclCall_E[OF l ct ict] obtain Sc cres s1 Scast cres' s2 decl rep s3 init where
    lc: "lower_call cg f tys args s = Inr ((Sc, cres), s1)"
    and ccr: "cast_call_res cg retTy castOpt cres s1 = Inr ((Scast, cres'), s2)"
    and dl: "decl_local cg x ty s2 = Inr ((decl, rep), s3)"
    and cs: "call_store cg (init_local cg rep ty) ty cres' s3 = Inr (init, s')"
    and S: "S = Sc @ Scast @ [decl] @ init" and cg': "cg' = cg_bind_var cg env' x rep"
    by blast
  \<comment> \<open>Core: the call, the cast, the new cell\<close>
  from ex obtain st1 v v1 where call: "interp_function_call d k st f tys args = Inr (st1, v)"
    and vp: "value_position st (apply_cast_opt castOpt v) = Inr v1"
    and res0: "res = Continue (bind_mutable_local x v1 (st1 \<lparr> IS_Ghost := IS_Ghost st \<rparr>))"
    by (auto split: sum.splits prod.splits simp del: bind_mutable_local.simps)
  note cv = value_position_InrD[OF vp]
  note cf = interp_function_call_frame[OF call]
  \<comment> \<open>the call\<close>
  from call_stmt_simD[OF IH lc fr si nm info cat tcp trt refs szs(4) szs(3) szs(2)[unfolded retTy] szs(5) call]
  obtain ms1 fm1 where run1: "runs ctx ms Sc ms1 MO_Normal" and nm1: "names_ok ms1 s1"
    and ef1: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms1"
    and kept1: "fm_kept fm fm1 (length (IS_Store st))"
    and hp1: "FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ms1"
    and fr1: "frame_rel cg fm1 st1 ms1" and si1: "stmt_inv cg fm1 st1 ms1"
    and wl1: "wr_le ms (frame_R fm1 st1 ms1) (frame_X fm1 st1 ms1) (frame_R fm st ms) (frame_X fm st ms)"
    and cro: "call_res_ok (FM_Foot fm1 \<union> new_blocks ms ms1) st ms ms1 (FI_ReturnType info) retTy cres v"
    unfolding retTy by (elim exE conjE)
  have gh: "IS_Ghost st = IS_Ghost st1" using fr_mode[OF fr] fr_mode[OF fr1] by simp
  have st1eq: "st1 \<lparr> IS_Ghost := IS_Ghost st \<rparr> = st1" unfolding gh by simp
  note res = res0[unfolded st1eq]
  note ta = cf(4)
  have ity1: "ity st1 = ity st" unfolding ta ..
  have szk1: "szok st1 = szok st" by (rule szok_cong[OF ta])
  let ?st' = "bind_mutable_local x v1 st1"
  let ?F = "FM_Foot fm1 \<union> new_blocks ms ms1"
  have nx1: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1)" by (rule ef_next[OF ef1])
  have wf: "mem_wf (MS_Mem ms)" by (rule fr_mem_wf[OF fr])
  have Fb: "?F \<subseteq> {..<MM_Next (MS_Mem ms1)}" using fr_foot_below[OF fr1] by (auto simp: new_blocks_def)
  \<comment> \<open>the values are typed\<close>
  have vte: "value_has_type ?env v (ity st retTy)" unfolding retTy by (rule call_value_typed[OF fr info cat refs call])
  have vt1e: "value_has_type ?env v1 (ity st ty)" by (rule apply_cast_opt_sound[OF cv crt vte])
  have vt1g: "value_has_type genv v1 (ity st ty)" using vt1e unfolding fr_value_has_type_genv[OF fr] .
  have re: "reach_blocks genv enc mem (ity st ty) v1 bs = {}"
    if "rep_val genv enc hmap mem (ity st ty) v1 bs" for mem bs
    by (rule value_position_reach(2)[OF fr vp[unfolded cv] vt1g cty that])
  \<comment> \<open>the cast\<close>
  have "\<exists>ms2. runs ctx ms1 Scast ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s2
           \<and> ((\<exists>e. call_result_expr ty cres' = Some e \<and> res_ok (?F \<union> new_blocks ms1 ms2) st1 ms2 e ty v1)
              \<or> (cres' = CR_Unit \<and> ty = CoreTy_Record [] \<and> v1 = CV_Record []))"
    by (rule call_res_cast[OF fr1 nm1 ccr crt retTy wkr rtr szs(2)[folded szk1] szs(1)[folded szk1]
                              cro[folded call_res_ok_cong[OF ta]] _ _ Fb cv])
       simp_all
  then obtain ms2 where run2: "runs ctx ms1 Scast ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and nm2: "names_ok ms2 s2"
    and r2: "(\<exists>e. call_result_expr ty cres' = Some e \<and> res_ok (?F \<union> new_blocks ms1 ms2) st1 ms2 e ty v1)
             \<or> (cres' = CR_Unit \<and> ty = CoreTy_Record [] \<and> v1 = CV_Record [])"
    by (elim exE conjE)
  have fr2: "frame_rel cg fm1 st1 ms2" by (rule frame_rel_mext[OF fr1 ext2])
  let ?b = "MM_Next (MS_Mem ms2)"
  have F2b: "?F \<union> new_blocks ms1 ms2 \<subseteq> {..<?b}" using Fb mext_next[OF ext2] by (auto simp: new_blocks_def)
  \<comment> \<open>the declaration and the store into the new variable\<close>
  have "\<exists>ms3 n cty. runs ctx ms2 ([decl] @ init) ms3 MO_Normal \<and> mext ms2 ms3 \<and> names_ok ms3 s'
          \<and> ?b < MM_Next (MS_Mem ms3)
          \<and> ((rep = VR_Scalar n cty \<and> scalar_ty ty = Some cty
                \<and> MiniCSemantics.lookup_var ms3 n = Some (MVar_Scalar cty ?b))
             \<or> (rep = VR_Buf n \<and> scalar_ty ty = None
                \<and> MiniCSemantics.lookup_var ms3 n = Some (MVar_Buf ?b)))
          \<and> val_at {?b} ms3 (MP_Addr ?b 0) (ity st1 ty) v1"
    using r2
  proof (elim disjE exE conjE)
    fix e assume ce: "call_result_expr ty cres' = Some e"
      and r: "res_ok (?F \<union> new_blocks ms1 ms2) st1 ms2 e ty v1"
    from cs ce have il: "init_local cg rep ty e s3 = Inr (init, s')" by (simp add: call_store_def)
    show ?thesis
      by (rule decl_init_run[OF fr2 nm2 dl il wk szs(1)[folded szk1] r F2b vt1g[folded ity1]])
         (rule re[folded ity1])
  next
    assume cu: "cres' = CR_Unit" and tyU: "ty = CoreTy_Record []" and v1U: "v1 = CV_Record []"
    from cs cu have init: "init = []" and s': "s' = s3"
      by (simp_all add: call_store_def call_result_expr_def cg_return_def)
    from decl_unit_run[OF fr2 nm2 dl[unfolded tyU] wk[unfolded tyU] szs(1)[folded szk1, unfolded tyU]]
    obtain ms3 n where run: "runs ctx ms2 [decl] ms3 MO_Normal" and ext: "mext ms2 ms3"
      and nm3: "names_ok ms3 s3" and nx: "?b < MM_Next (MS_Mem ms3)"
      and rep: "rep = VR_Buf n" and lk: "MiniCSemantics.lookup_var ms3 n = Some (MVar_Buf ?b)"
      and va: "val_at {?b} ms3 (MP_Addr ?b 0) (CoreTy_Record []) (CV_Record [])"
      by blast
    show ?thesis
      by (rule exI[of _ ms3], rule exI[of _ n])
         (use run ext nm3 nx rep lk va in \<open>simp add: init s' tyU v1U\<close>)
  qed
  then obtain ms3 n cty' where run3: "runs ctx ms2 ([decl] @ init) ms3 MO_Normal" and ext3: "mext ms2 ms3"
    and nm3: "names_ok ms3 s'" and nx3: "?b < MM_Next (MS_Mem ms3)"
    and rep: "(rep = VR_Scalar n cty' \<and> scalar_ty ty = Some cty'
                 \<and> MiniCSemantics.lookup_var ms3 n = Some (MVar_Scalar cty' ?b))
              \<or> (rep = VR_Buf n \<and> scalar_ty ty = None
                 \<and> MiniCSemantics.lookup_var ms3 n = Some (MVar_Buf ?b))"
    and va: "val_at {?b} ms3 (MP_Addr ?b 0) (ity st1 ty) v1"
    by (elim exE conjE)
  have ext13: "mext ms1 ms3" by (rule mext_trans[OF ext2 ext3])
  have run: "runs ctx ms S ms3 MO_Normal"
    unfolding S by (rule runs_append[OF run1 runs_append[OF run2 run3]])
  have bnew: "?b \<in> new_blocks ms1 ms3" using mext_next[OF ext2] nx3 by (simp add: new_blocks_def)
  \<comment> \<open>the environment after the declaration\<close>
  have cgE: "CG_TyEnv cg' = env'" unfolding cg' cg_bind_var_def by simp
  have cgV: "CG_Vars cg' = fmupd x rep (CG_Vars cg)" unfolding cg' cg_bind_var_def by simp
  have wf': "tyenv_well_formed (CG_TyEnv cg')"
    unfolding cgE by (rule core_statement_type_preserves_well_formed[OF ct fr_wf[OF fr]])
  have tables': "same_tables (CG_TyEnv cg')"
    unfolding cgE env' using fr_tables[OF fr] by (simp add: same_tables_def)
  have notghost': "TE_FunctionGhost (CG_TyEnv cg') = NotGhost"
    unfolding cgE env' using fr_notghost_fun[OF fr] by simp
  have ret': "CG_Ret cg' = CG_Ret cg" unfolding cg' cg_bind_var_def by simp
  have rty': "TE_ReturnType (CG_TyEnv cg') = TE_ReturnType ?env" unfolding cgE env' by simp
  have tvs: "TE_TypeVars (CG_TyEnv cg') = TE_TypeVars ?env" unfolding cgE env' by simp
  have lkx: "tyenv_lookup_var (CG_TyEnv cg') x = Some ty"
    unfolding cgE env' by (simp add: tyenv_lookup_var_def)
  have lko: "tyenv_lookup_var (CG_TyEnv cg') y = tyenv_lookup_var ?env y" if "y \<noteq> x" for y
    unfolding cgE env' using that by (simp add: tyenv_lookup_var_def split: option.splits)
  let ?envX = "?env \<lparr> TE_LocalVars := fmupd x ty (TE_LocalVars ?env),
                       TE_ConstLocals := fminus (TE_ConstLocals ?env) {|x|} \<rparr>"
  have alloc: "(st1 \<lparr> IS_Store := IS_Store st1 @ [v1] \<rparr>, length (IS_Store st1)) = alloc_store st1 v1"
    by (simp add: Let_def)
  have smeX: "state_matches_env ?st' ?envX (FM_Typing fm1 @ [ity st1 ty])"
    by (rule state_matches_env_add_nonconst_local[OF fr_matches[OF fr1] vt1e[folded ity1] alloc _ refl])
       (simp add: Let_def)
  have matches': "state_matches_env ?st' (CG_TyEnv cg') (FM_Typing fm1 @ [ity st1 ty])"
    unfolding cgE by (rule state_matches_env_transfer[OF smeX]) (simp_all add: env')
  \<comment> \<open>the relation and the invariant with the new cell\<close>
  define fm' where "fm' = (fm_push fm1 (ity st1 ty) (?b, 0) (MM_Next (MS_Mem ms3)))
                             \<lparr> FM_Foot := insert ?b (FM_Foot fm1),
                               FM_Mut := insert (length (IS_Store st1)) (FM_Mut fm1) \<rparr>"
  note bm = frame_bind_mut[OF fr1 si1 ext13 cgV wf' tables' notghost' ret' rty' tvs lkx lko matches' cty rep
                              bnew va re[folded ity1] fm'_def]
  have ef13: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms3"
    by (rule ext_frame_then_mext[OF ef1 ext13 wf])
  have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms3"
    by (rule ext_frame_mono[OF ef13]) simp_all
  have bm4: "fm_kept fm1 fm' (length (IS_Store st1))" by (rule bm(4))
  have bm5: "FM_Heap fm' = FM_Heap fm1" by (rule bm(5))
  have kept: "fm_kept fm fm' (length (IS_Store st))"
    by (rule fm_kept_trans[OF kept1 bm4]) (simp add: cf(5))
  have hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms3"
    using bm5 hp1 mext_next[OF ext13] by (auto simp: new_blocks_def)
  have len: "length (IS_Store st) \<le> length (IS_Store ?st')" using cf(5) by (simp add: Let_def)
  have wl: "wr_le ms (frame_R fm' ?st' ms3) (frame_X fm' ?st' ms3) (frame_R fm st ms) (frame_X fm st ms)"
    by (rule wr_le_trans[OF wl1 bm(3) nx1])
  show "stmt_post cg' s' fm st ms S res"
    unfolding res by (rule stmt_post_ContinueI[OF run nm3 ef kept hp len bm(1) bm(2) wl])
qed


section \<open>The assignment of a call\<close>

lemma stmt_sim_AssignCall:
  assumes IH: "call_stmt_sim k f tys args" and IHl: "lvalue_sim k lv"
  shows "stmt_sim (Suc k) (CoreStmt_AssignCall g lv castOpt f tys args)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l0: "lower_stmt cg (CoreStmt_AssignCall g lv castOpt f tys args) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and ct0: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_AssignCall g lv castOpt f tys args) = Some env'"
    and gf': "core_statement_ghost_free (CoreStmt_AssignCall g lv castOpt f tys args)"
    and sz: "stmt_szok cg st (CoreStmt_AssignCall g lv castOpt f tys args)"
    and ex0: "interp_statement d (Suc k) st (CoreStmt_AssignCall g lv castOpt f tys args) = Inr res"
  let ?env = "CG_TyEnv cg"
  from gf' have g: "g = NotGhost" by simp
  note l = l0[unfolded g] and ct = ct0[unfolded g] and ex = ex0[unfolded g]
  \<comment> \<open>the typing\<close>
  from ct obtain lhsTy retTy where tl: "core_term_type ?env NotGhost lv = Some lhsTy"
    and cty: "is_complete_type lhsTy"
    and ict: "core_impure_call_type ?env NotGhost f tys args = Some retTy"
    and crt: "cast_result_type ?env NotGhost retTy castOpt = Some lhsTy"
    by (auto split: if_splits option.splits)
  from impure_call_typed[OF fr ict] obtain info where info: "fmlookup (TE_Functions ?env) f = Some info"
    and cat: "call_args_typed ?env info tys args"
    and retTy: "retTy = apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)"
    and tcp: "list_all is_complete_type tys" and trt: "list_all (is_runtime_type ?env) tys"
    and refs: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue ?env (args ! i)"
    and wkr: "is_well_kinded ?env retTy" and rtr: "is_runtime_type ?env retTy"
    by blast
  note szs = stmt_szok_AssignCall[OF sz ict]
  have szl: "szok st lhsTy" by (rule term_szok_type[OF szs(1) tl])
  \<comment> \<open>the lowering\<close>
  from lower_AssignCall_E[OF l tl ict] obtain Sc cres s1 Scast cres' s2 Ss where
    lc: "lower_call cg f tys args s = Inr ((Sc, cres), s1)"
    and ccr: "cast_call_res cg retTy castOpt cres s1 = Inr ((Scast, cres'), s2)"
    and cs: "call_store cg (lower_store cg lv lhsTy) lhsTy cres' s2 = Inr (Ss, s')"
    and S: "S = Sc @ Scast @ Ss" and cg': "cg' = cg"
    by blast
  \<comment> \<open>Core: the call, the cast, the left-hand side in the state after the call, the update\<close>
  from ex obtain st1 v v1 adr path w where call: "interp_function_call d k st f tys args = Inr (st1, v)"
    and vp: "value_position st (apply_cast_opt castOpt v) = Inr v1"
    and lv: "interp_lvalue d k True st1 lv = Inr (adr, path)"
    and upd: "update_value_at_path (IS_Store st1 ! adr) path v1 = Inr w"
    and res0: "res = Continue (st1 \<lparr> IS_Store := (IS_Store st1)[adr := w], IS_Ghost := IS_Ghost st \<rparr>)"
    by (auto split: sum.splits prod.splits simp: Let_def)
  note cv = value_position_InrD[OF vp]
  note cf = interp_function_call_frame[OF call]
  \<comment> \<open>the call\<close>
  from call_stmt_simD[OF IH lc fr si nm info cat tcp trt refs szs(4) szs(3) szs(2)[unfolded retTy] szs(5) call]
  obtain ms1 fm1 where run1: "runs ctx ms Sc ms1 MO_Normal" and nm1: "names_ok ms1 s1"
    and ef1: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms1"
    and kept1: "fm_kept fm fm1 (length (IS_Store st))"
    and hp1: "FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ms1"
    and fr1: "frame_rel cg fm1 st1 ms1" and si1: "stmt_inv cg fm1 st1 ms1"
    and wl1: "wr_le ms (frame_R fm1 st1 ms1) (frame_X fm1 st1 ms1) (frame_R fm st ms) (frame_X fm st ms)"
    and cro: "call_res_ok (FM_Foot fm1 \<union> new_blocks ms ms1) st ms ms1 (FI_ReturnType info) retTy cres v"
    unfolding retTy by (elim exE conjE)
  have gh: "IS_Ghost st = IS_Ghost st1" using fr_mode[OF fr] fr_mode[OF fr1] by simp
  let ?st' = "st1 \<lparr> IS_Store := (IS_Store st1)[adr := w] \<rparr>"
  have res: "res = Continue ?st'" unfolding res0 gh by simp
  note ta = cf(4)
  have ity1: "ity st1 = ity st" unfolding ta ..
  have szk1: "szok st1 = szok st" by (rule szok_cong[OF ta])
  let ?F = "FM_Foot fm1 \<union> new_blocks ms ms1"
  have nx1: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1)" by (rule ef_next[OF ef1])
  have wf: "mem_wf (MS_Mem ms)" by (rule fr_mem_wf[OF fr])
  have Fb: "?F \<subseteq> {..<MM_Next (MS_Mem ms1)}" using fr_foot_below[OF fr1] by (auto simp: new_blocks_def)
  \<comment> \<open>the values are typed\<close>
  have vte0: "value_has_type ?env v (ity st retTy)" unfolding retTy by (rule call_value_typed[OF fr info cat refs call])
  have vte: "value_has_type ?env v1 (ity st lhsTy)" by (rule apply_cast_opt_sound[OF cv crt vte0])
  have vtg: "value_has_type genv v1 (ity st lhsTy)" using vte unfolding fr_value_has_type_genv[OF fr] .
  \<comment> \<open>the left-hand side, in the state after the call\<close>
  note lt = fr_lvalue_typed[OF fr1 tl lv]
  note lw = lvalue_writable[OF fr1 si1 lv]
  from update_value_at_path_get[OF upd] obtain vold where
    gv: "get_value_at_path (IS_Store st1 ! adr) path = Inr vold" by blast
  \<comment> \<open>the cast\<close>
  have "\<exists>ms2. runs ctx ms1 Scast ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s2
           \<and> ((\<exists>e. call_result_expr lhsTy cres' = Some e \<and> res_ok (?F \<union> new_blocks ms1 ms2) st1 ms2 e lhsTy v1)
              \<or> (cres' = CR_Unit \<and> lhsTy = CoreTy_Record [] \<and> v1 = CV_Record []))"
    by (rule call_res_cast[OF fr1 nm1 ccr crt retTy wkr rtr szs(2)[folded szk1] szl[folded szk1]
                              cro[folded call_res_ok_cong[OF ta]] _ _ Fb cv])
       simp_all
  then obtain ms2 where run2: "runs ctx ms1 Scast ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and nm2: "names_ok ms2 s2"
    and r2: "(\<exists>e. call_result_expr lhsTy cres' = Some e \<and> res_ok (?F \<union> new_blocks ms1 ms2) st1 ms2 e lhsTy v1)
             \<or> (cres' = CR_Unit \<and> lhsTy = CoreTy_Record [] \<and> v1 = CV_Record [])"
    by (elim exE conjE)
  have fr2: "frame_rel cg fm1 st1 ms2" by (rule frame_rel_mext[OF fr1 ext2])
  have F2b: "?F \<union> new_blocks ms1 ms2 \<subseteq> {..<MM_Next (MS_Mem ms2)}"
    using Fb mext_next[OF ext2] by (auto simp: new_blocks_def)
  from r2 show "stmt_post cg' s' fm st ms S res"
  proof (elim disjE exE conjE)
    \<comment> \<open>a result: the store through the left-hand side\<close>
    fix e assume ce: "call_result_expr lhsTy cres' = Some e"
      and r: "res_ok (?F \<union> new_blocks ms1 ms2) st1 ms2 e lhsTy v1"
    from cs ce have ls: "lower_store cg lv lhsTy e s2 = Inr (Ss, s')" by (simp add: call_store_def)
    have "\<exists>ms3 q bs' m'. runs ctx ms2 Ss (ms3 \<lparr> MS_Mem := m' \<rparr>) MO_Normal \<and> mext ms2 ms3 \<and> names_ok ms3 s'
             \<and> lv_place UNIV fm1 ms3 adr path q
             \<and> mem_write (MS_Mem ms3) q bs' = Some m'
             \<and> rep_val genv enc hmap (MS_Mem ms3) (ity st1 lhsTy) v1 bs'"
      by (rule assign_store[OF IHl ls fr2 nm2 tl szs(1)[folded term_szok_cong[OF ta]] lv gv lw(4) F2b r
                               vtg[folded ity1]])
    then obtain ms3 q bs' m' where run3: "runs ctx ms2 Ss (ms3 \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
      and ext3: "mext ms2 ms3" and nm3: "names_ok ms3 s'"
      and lp: "lv_place UNIV fm1 ms3 adr path q"
      and wr: "mem_write (MS_Mem ms3) q bs' = Some m'"
      and rep': "rep_val genv enc hmap (MS_Mem ms3) (ity st1 lhsTy) v1 bs'"
      by (elim exE conjE)
    let ?ms4 = "ms3 \<lparr> MS_Mem := m' \<rparr>"
    have ext13: "mext ms1 ms3" by (rule mext_trans[OF ext2 ext3])
    have fr3: "frame_rel cg fm1 st1 ms3" by (rule frame_rel_mext[OF fr1 ext13])
    have si3: "stmt_inv cg fm1 st1 ms3" by (rule stmt_inv_mext[OF fr1 si1 ext13])
    \<comment> \<open>the Core state after the update matches the environment\<close>
    have old: "value_has_type ?env (IS_Store st1 ! adr) (FM_Typing fm1 ! adr)"
      unfolding fr_value_has_type_genv[OF fr1] by (rule cell_typed[OF fr1 lt(1)])
    have tpe: "type_at_path ?env (FM_Typing fm1 ! adr) path = Some (ity st1 lhsTy)"
      using lt(2) unfolding fr_type_at_path_genv[OF fr1] .
    have neww: "value_has_type ?env w (FM_Typing fm1 ! adr)"
      by (rule update_value_at_path_preserves_type[OF old upd tpe vte[folded ity1]])
    have sm: "state_matches_env ?st' ?env (FM_Typing fm1)"
      by (rule state_matches_env_update_store[OF fr_matches[OF fr1] lt(1) neww refl])
    \<comment> \<open>the relation and the invariant after the store\<close>
    have re': "reach_blocks genv enc (MS_Mem ms3) (ity st1 lhsTy) v1 bs' = {}"
      unfolding ity1 by (rule value_position_reach(2)[OF fr vp[unfolded cv] vtg cty rep'[unfolded ity1]])
    note fs = frame_store[OF fr3 si3 lt(1) lw(1) lp lt(2) fr_ity_complete[OF fr1 cty] upd rep' re' wr sm]
    note wm = frame_wr_mext[OF fr1 si1 ext13]
    have ef13: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms3"
      by (rule ext_frame_then_mext[OF ef1 ext13 wf])
    have wl3: "wr_le ms (frame_R fm1 st1 ms3) (frame_X fm1 st1 ms3) (frame_R fm st ms) (frame_X fm st ms)"
      unfolding wm by (rule wl1)
    have ef4: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ?ms4"
      by (rule ext_frame_trans[OF ef13 fs(3) wl3 stack_not_frame_X[OF si3] wf])
    have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ?ms4"
      by (rule ext_frame_mono[OF ef4]) simp_all
    have nx3: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms3)" using nx1 mext_next[OF ext13] by simp
    have wl: "wr_le ms (frame_R fm1 ?st' ?ms4) (frame_X fm1 ?st' ?ms4) (frame_R fm st ms) (frame_X fm st ms)"
      by (rule wr_le_trans[OF wl3 fs(4) nx3])
    have run: "runs ctx ms S ?ms4 MO_Normal"
      unfolding S by (rule runs_append[OF run1 runs_append[OF run2 run3]])
    have nm4: "names_ok ?ms4 s'" by (rule names_ok_cong[OF nm3]) simp
    have hp: "FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ?ms4"
      using hp1 mext_next[OF ext13] ef_next[OF fs(3)] by (auto simp: new_blocks_def)
    have len: "length (IS_Store st) \<le> length (IS_Store ?st')" using cf(5) by simp
    show ?thesis
      unfolding res cg' by (rule stmt_post_ContinueI[OF run nm4 ef kept1 hp len fs(1) fs(2) wl])
  next
    \<comment> \<open>the unit type: nothing is stored, and Core's update changes nothing\<close>
    assume cu: "cres' = CR_Unit" and tyU: "lhsTy = CoreTy_Record []" and v1U: "v1 = CV_Record []"
    from cs cu have Ss: "Ss = []" and s': "s' = s2"
      by (simp_all add: call_store_def call_result_expr_def cg_return_def)
    have "value_has_type genv vold (ity st1 lhsTy)"
      by (rule get_value_at_path_type[OF cell_typed[OF fr1 lt(1)] lt(2) gv])
    then have vold: "vold = v1" unfolding tyU v1U by (simp add: value_has_type_unit)
    have w: "w = IS_Store st1 ! adr" using update_value_at_path_same[OF gv[unfolded vold]] upd by simp
    have st': "?st' = st1" unfolding w by simp
    have si2: "stmt_inv cg fm1 st1 ms2" by (rule stmt_inv_mext[OF fr1 si1 ext2])
    note wm = frame_wr_mext[OF fr1 si1 ext2]
    have ef2: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
      by (rule ext_frame_then_mext[OF ef1 ext2 wf])
    have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
      by (rule ext_frame_mono[OF ef2]) simp_all
    have wl: "wr_le ms (frame_R fm1 st1 ms2) (frame_X fm1 st1 ms2) (frame_R fm st ms) (frame_X fm st ms)"
      unfolding wm by (rule wl1)
    have run: "runs ctx ms S ms2 MO_Normal"
      unfolding S Ss using runs_append[OF run1 run2] by simp
    have hp: "FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
      using hp1 mext_next[OF ext2] by (auto simp: new_blocks_def)
    have len: "length (IS_Store st) \<le> length (IS_Store st1)" using cf(5) by simp
    show ?thesis
      unfolding res cg' st' s' by (rule stmt_post_ContinueI[OF run nm2 ef kept1 hp len fr2 si2 wl])
  qed
qed

end

end
