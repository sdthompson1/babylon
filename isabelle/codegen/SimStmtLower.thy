theory SimStmtLower
  imports SimStmtRel SimLower CodeGenTypingStmt
begin

(* ========================================================================== *)
(* The simulation of statements: what the lowering of a statement does to     *)
(* the generator's state and environment                                      *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* Stage 5 has these facts as parts of lowered_ok and ls_ok, under the typing
   invariant cg_ok. The simulation needs them with no hypothesis about the
   generated program: the names in use only grow; the environment after a
   statement is the one the typechecker computes; the return kind does not
   change. *)

section \<open>The helpers of statements only add names\<close>

lemma cg_grows_env_after: "cg_grows (env_after cg s)"
  unfolding env_after_def by (intro cg_grows_intros)

lemma cg_grows_impure_ret_type: "cg_grows (impure_ret_type cg f tys args)"
  unfolding impure_ret_type_def by (intro cg_grows_intros)

lemma cg_grows_lower_store: "cg_grows (lower_store cg lv ty e)"
  unfolding lower_store_def
  by (intro cg_grows_intros CoreTerm.split[where P = cg_grows, THEN iffD2] lower_grows)

lemma cg_grows_bind_addr: "cg_grows (bind_addr cg a)"
  unfolding bind_addr_def by (intro cg_grows_intros)

lemma cg_grows_call_store:
  assumes "\<And>e. cg_grows (store e)"
  shows "cg_grows (call_store cg store ty res)"
  unfolding call_store_def by (intro cg_grows_intros assms)

lemma cg_grows_cast_call_res: "cg_grows (cast_call_res cg retTy castOpt res)"
  unfolding cast_call_res_def by (intro cg_grows_intros)

lemma cg_grows_decl_local: "cg_grows (decl_local cg x ty)"
  unfolding decl_local_def by (intro cg_grows_intros)

lemma cg_grows_init_local: "cg_grows (init_local cg rep ty e)"
  unfolding init_local_def by (intro cg_grows_intros)

lemma cg_grows_freeze_lvalue: "cg_grows (freeze_lvalue cg t)"
proof (induction cg t rule: freeze_lvalue.induct)
qed (simp_all, (intro cg_grows_intros lower_grows; assumption)+)

lemmas cg_grows_stmt_intros =
  cg_grows_intros lower_grows cg_grows_env_after cg_grows_impure_ret_type cg_grows_lower_store
  cg_grows_bind_addr cg_grows_call_store cg_grows_cast_call_res cg_grows_decl_local cg_grows_init_local
  cg_grows_freeze_lvalue


section \<open>Statements\<close>

theorem lower_stmt_grows:
  shows "cg_grows (lower_stmt cg stmt)"
    and "cg_grows (lower_stmts cg stmts)"
proof (induction cg stmt and cg stmts rule: lower_stmt_lower_stmts.induct)
  case (14 cg c uu uv body)
  show ?case by (subst lower_stmt.simps) (intro cg_grows_stmt_intros; (rule "14.IH"; assumption))
next
  case (16 cg s arms)
  show ?case by (subst lower_stmt.simps) (intro cg_grows_stmt_intros; (rule "16.IH"; assumption))
next
  case (17 cg body)
  show ?case by (subst lower_stmt.simps) (intro cg_grows_stmt_intros; (rule "17.IH"; assumption))
next
  case (25 cg s ss)
  show ?case by (subst lower_stmts.simps) (intro cg_grows_stmt_intros; (rule "25.IH"; assumption))
qed ((subst lower_stmt.simps lower_stmts.simps), (intro cg_grows_stmt_intros))+

theorem lower_stmt_used_le:
  shows "lower_stmt cg stmt s = Inr (r, s') \<Longrightarrow> used_le s s'"
    and "lower_stmts cg stmts s = Inr (rs, s') \<Longrightarrow> used_le s s'"
  by (rule cg_growsD[OF lower_stmt_grows(1)], assumption,
      rule cg_growsD[OF lower_stmt_grows(2)], assumption)


section \<open>The environment after a statement\<close>

(* The environment that the generator hands on is the one the typechecker
   computes, and the return kind is that of the function. *)
lemma lower_stmt_env:
  assumes l: "lower_stmt cg stmt s = Inr ((S, cg'), s')"
    and ct: "core_statement_type (CG_TyEnv cg) NotGhost stmt = Some env'"
  shows "CG_TyEnv cg' = env'" and "CG_Ret cg' = CG_Ret cg"
proof -
  have decl: "CG_TyEnv cg' = env' \<and> CG_Ret cg' = CG_Ret cg"
    if "\<exists>x rep. cg' = cg_bind_var cg env' x rep"
    using that by (auto simp: cg_bind_var_def)
  have same: "CG_TyEnv cg' = env' \<and> CG_Ret cg' = CG_Ret cg"
    if "cg' = cg" and "env' = CG_TyEnv cg"
    using that by simp
  have "CG_TyEnv cg' = env' \<and> CG_Ret cg' = CG_Ret cg"
  proof (cases stmt)
    case (CoreStmt_VarDecl g x vr ty t)
    show ?thesis
    proof (cases g)
      case Ghost
      with l CoreStmt_VarDecl show ?thesis by (simp add: lower_stmt.simps)
    next
      case NotGhost
      note ct' = ct[unfolded CoreStmt_VarDecl NotGhost]
      show ?thesis
      proof (cases vr)
        case Var
        note k = env_after_InrE[OF l[unfolded CoreStmt_VarDecl NotGhost Var lower_stmt.simps] ct'[unfolded Var]]
        from k show ?thesis
          by (auto simp: cg_bind_var_def split: prod.splits elim!: cg_bind_InrE)
      next
        case Ref
        note k = env_after_InrE[OF l[unfolded CoreStmt_VarDecl NotGhost Ref lower_stmt.simps] ct'[unfolded Ref]]
        from k show ?thesis
          by (auto simp: cg_bind_var_def split: prod.splits if_splits elim!: cg_bind_InrE)
      qed
    qed
  next
    case (CoreStmt_VarDeclCall g x ty c f tys args)
    show ?thesis
    proof (cases g)
      case Ghost
      with l CoreStmt_VarDeclCall show ?thesis by (simp add: lower_stmt.simps)
    next
      case NotGhost
      note k = env_after_InrE[OF l[unfolded CoreStmt_VarDeclCall NotGhost lower_stmt.simps]
                                 ct[unfolded CoreStmt_VarDeclCall NotGhost]]
      from k show ?thesis
          by (auto simp: cg_bind_var_def split: prod.splits elim!: cg_bind_InrE)
    qed
  next
    case (CoreStmt_Assign g lv t)
    have e: "env' = CG_TyEnv cg" using ct unfolding CoreStmt_Assign
      by (auto split: option.splits if_splits CoreType.splits simp: Let_def)
    have "cg' = cg" using l unfolding CoreStmt_Assign
      by (cases g) (auto simp: lower_stmt.simps split: prod.splits elim!: cg_bind_InrE)
    then show ?thesis using e by (rule same)
  next
    case (CoreStmt_AssignCall g lv c f tys args)
    have e: "env' = CG_TyEnv cg" using ct unfolding CoreStmt_AssignCall
      by (auto split: option.splits if_splits CoreType.splits simp: Let_def)
    have "cg' = cg" using l unfolding CoreStmt_AssignCall
      by (cases g) (auto simp: lower_stmt.simps split: prod.splits elim!: cg_bind_InrE)
    then show ?thesis using e by (rule same)
  next
    case (CoreStmt_Swap g lv1 lv2)
    have e: "env' = CG_TyEnv cg" using ct unfolding CoreStmt_Swap
      by (auto split: option.splits if_splits CoreType.splits simp: Let_def)
    have "cg' = cg" using l unfolding CoreStmt_Swap
      by (cases g) (auto simp: lower_stmt.simps split: prod.splits elim!: cg_bind_InrE)
    then show ?thesis using e by (rule same)
  next
    case (CoreStmt_Return t)
    have e: "env' = CG_TyEnv cg" using ct unfolding CoreStmt_Return
      by (auto split: option.splits if_splits CoreType.splits simp: Let_def)
    have "cg' = cg" using l unfolding CoreStmt_Return
      by (auto simp: lower_stmt.simps split: prod.splits RetKind.splits if_splits elim!: cg_bind_InrE)
    then show ?thesis using e by (rule same)
  next
    case (CoreStmt_While g c invs dec body)
    have e: "env' = CG_TyEnv cg" using ct unfolding CoreStmt_While
      by (auto split: option.splits if_splits CoreType.splits simp: Let_def)
    have "cg' = cg" using l unfolding CoreStmt_While
      by (cases g) (auto simp: lower_stmt.simps split: prod.splits elim!: cg_bind_InrE)
    then show ?thesis using e by (rule same)
  next
    case (CoreStmt_Match g sc arms)
    have e: "env' = CG_TyEnv cg" using ct unfolding CoreStmt_Match
      by (auto split: option.splits if_splits CoreType.splits simp: Let_def)
    have "cg' = cg" using l unfolding CoreStmt_Match
      by (cases g) (auto simp: lower_stmt.simps split: prod.splits elim!: cg_bind_InrE)
    then show ?thesis using e by (rule same)
  next
    case (CoreStmt_Block body)
    have e: "env' = CG_TyEnv cg" using ct unfolding CoreStmt_Block
      by (auto split: option.splits if_splits CoreType.splits simp: Let_def)
    have "cg' = cg" using l unfolding CoreStmt_Block
      by (auto simp: lower_stmt.simps split: prod.splits elim!: cg_bind_InrE)
    then show ?thesis using e by (rule same)
  qed (use l in \<open>simp_all add: lower_stmt.simps\<close>)
  then show "CG_TyEnv cg' = env'" and "CG_Ret cg' = CG_Ret cg" by blast+
qed

lemma lower_stmts_env:
  assumes "lower_stmts cg stmts s = Inr ((S, cg'), s')"
    and "core_statement_list_type (CG_TyEnv cg) NotGhost stmts = Some env'"
  shows "CG_TyEnv cg' = env' \<and> CG_Ret cg' = CG_Ret cg"
  using assms
proof (induction stmts arbitrary: cg s S)
  case Nil
  then show ?case by (simp add: lower_stmts.simps)
next
  case (Cons a stmts)
  from Cons.prems(1) obtain S1 cg1 s1 S2 where l1: "lower_stmt cg a s = Inr ((S1, cg1), s1)"
    and l2: "lower_stmts cg1 stmts s1 = Inr ((S2, cg'), s')"
    by (auto simp: lower_stmts.simps split: prod.splits elim!: cg_bind_InrE)
  from Cons.prems(2) obtain env1 where t1: "core_statement_type (CG_TyEnv cg) NotGhost a = Some env1"
    and t2: "core_statement_list_type env1 NotGhost stmts = Some env'"
    by (auto split: option.splits)
  note e1 = lower_stmt_env[OF l1 t1]
  from Cons.IH[OF l2 t2[folded e1(1)]] e1(2) show ?case by simp
qed

(* The lowering of a list, taken apart. *)
lemma lower_stmts_ConsE:
  assumes "lower_stmts cg (a # stmts) s = Inr ((S, cg'), s')"
  obtains S1 cg1 s1 S2 where "lower_stmt cg a s = Inr ((S1, cg1), s1)"
    and "lower_stmts cg1 stmts s1 = Inr ((S2, cg'), s')" and "S = S1 @ S2"
  using assms by (auto simp: lower_stmts.simps split: prod.splits elim!: cg_bind_InrE)


context codegen_sim
begin

section \<open>The statement claims: introduction and elimination\<close>

lemma stmt_simI:
  assumes "\<And>cg s S cg' s' fm (st :: 'w InterpState) ms env' res.
       lower_stmt cg stmt s = Inr ((S, cg'), s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> stmt_inv cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       TE_ProofGoal (CG_TyEnv cg) = None \<Longrightarrow>
       core_statement_type (CG_TyEnv cg) NotGhost stmt = Some env' \<Longrightarrow>
       core_statement_ghost_free stmt \<Longrightarrow> stmt_szok cg st stmt \<Longrightarrow>
       interp_statement d fuel st stmt = Inr res \<Longrightarrow>
       stmt_post cg' s' fm st ms S res"
  shows "stmt_sim fuel stmt"
  unfolding stmt_sim_def using assms by blast

lemma stmt_simD:
  assumes "stmt_sim fuel stmt" and "lower_stmt cg stmt s = Inr ((S, cg'), s')"
    and "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "names_ok ms s"
    and "TE_ProofGoal (CG_TyEnv cg) = None"
    and "core_statement_type (CG_TyEnv cg) NotGhost stmt = Some env'"
    and "core_statement_ghost_free stmt" and "stmt_szok cg st stmt"
    and "interp_statement d fuel st stmt = Inr res"
  shows "stmt_post cg' s' fm st ms S res"
  using assms unfolding stmt_sim_def by blast

lemma stmts_simI:
  assumes "\<And>cg s S cg' s' fm (st :: 'w InterpState) ms env' res.
       lower_stmts cg stmts s = Inr ((S, cg'), s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> stmt_inv cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       TE_ProofGoal (CG_TyEnv cg) = None \<Longrightarrow>
       core_statement_list_type (CG_TyEnv cg) NotGhost stmts = Some env' \<Longrightarrow>
       core_statement_list_ghost_free stmts \<Longrightarrow> stmts_szok cg st stmts \<Longrightarrow>
       interp_statement_list d fuel st stmts = Inr res \<Longrightarrow>
       stmt_post cg' s' fm st ms S res"
  shows "stmts_sim fuel stmts"
  unfolding stmts_sim_def using assms by blast

lemma stmts_simD:
  assumes "stmts_sim fuel stmts" and "lower_stmts cg stmts s = Inr ((S, cg'), s')"
    and "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "names_ok ms s"
    and "TE_ProofGoal (CG_TyEnv cg) = None"
    and "core_statement_list_type (CG_TyEnv cg) NotGhost stmts = Some env'"
    and "core_statement_list_ghost_free stmts" and "stmts_szok cg st stmts"
    and "interp_statement_list d fuel st stmts = Inr res"
  shows "stmt_post cg' s' fm st ms S res"
  using assms unfolding stmts_sim_def by blast

(* With no fuel Core does not run. *)
lemma stmt_sim_0: "stmt_sim 0 stmt"
  by (rule stmt_simI) simp

lemma stmts_sim_0: "stmts_sim 0 stmts"
  by (rule stmts_simI) simp


section \<open>The conclusion of a statement: introduction and elimination\<close>

lemma stmt_post_ContinueI:
  assumes "runs ctx ms S ms' MO_Normal" and "names_ok ms' s'"
    and "ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'"
    and "fm_kept fm fm' (length (IS_Store st))"
    and "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
    and "length (IS_Store st) \<le> length (IS_Store st')"
    and "frame_rel cg' fm' st' ms'" and "stmt_inv cg' fm' st' ms'"
    and "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and "leak_step fm st ms fm' st' ms'"
  shows "stmt_post cg' s' fm st ms S (Continue st')"
  unfolding stmt_post_def
  by (rule exI[of _ ms'], rule exI[of _ MO_Normal], rule exI[of _ fm']) (use assms in simp)

lemma stmt_post_ReturnI:
  assumes "runs ctx ms S ms' (MO_Return mv)" and "names_ok ms' s'"
    and "ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'"
    and "fm_kept fm fm' (length (IS_Store st))"
    and "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
    and "length (IS_Store st) \<le> length (IS_Store st')"
    and "CG_Ret cg'' = CG_Ret cg'" and "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')"
    and "frame_rel cg'' fm' st' ms'" and "stmt_inv cg'' fm' st' ms'"
    and "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and "ret_ok cg'' fm' st' ms' v mv"
    and "leak_step fm st ms fm' st' ms'"
  shows "stmt_post cg' s' fm st ms S (Return st' v)"
  unfolding stmt_post_def
  by (rule exI[of _ ms'], rule exI[of _ "MO_Return mv"], rule exI[of _ fm'])
     (use assms in \<open>simp; blast\<close>)

lemma stmt_post_ContinueD:
  assumes "stmt_post cg' s' fm st ms S (Continue st')"
  shows "\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'
           \<and> fm_kept fm fm' (length (IS_Store st))
           \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
           \<and> length (IS_Store st) \<le> length (IS_Store st')
           \<and> frame_rel cg' fm' st' ms' \<and> stmt_inv cg' fm' st' ms'
           \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
           \<and> leak_step fm st ms fm' st' ms'"
  using assms unfolding stmt_post_def by auto

lemma stmt_post_ReturnD:
  assumes "stmt_post cg' s' fm st ms S (Return st' v)"
  shows "\<exists>ms' fm' mv cg''. runs ctx ms S ms' (MO_Return mv) \<and> names_ok ms' s'
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'
           \<and> fm_kept fm fm' (length (IS_Store st))
           \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
           \<and> length (IS_Store st) \<le> length (IS_Store st')
           \<and> CG_Ret cg'' = CG_Ret cg' \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')
           \<and> frame_rel cg'' fm' st' ms' \<and> stmt_inv cg'' fm' st' ms'
           \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
           \<and> ret_ok cg'' fm' st' ms' v mv
           \<and> leak_step fm st ms fm' st' ms'"
  using assms unfolding stmt_post_def by auto


section \<open>Sizes\<close>

(* The size hypotheses read the Core state through the type arguments only,
   and the environment through its tables. *)
lemma szok_cong: "IS_TyArgs st' = IS_TyArgs st \<Longrightarrow> szok st' = szok st"
  unfolding szok_def asz_def by simp

lemma callok_cong: "IS_TyArgs st' = IS_TyArgs st \<Longrightarrow> callok st' = callok st"
  unfolding callok_def asz_def by simp

lemma stmts_szok_Nil [simp]: "stmts_szok cg st []"
  unfolding stmts_szok_def by simp

lemma stmts_szok_Cons:
  assumes "stmts_szok cg st (a # stmts)" and "core_statement_type (CG_TyEnv cg) NotGhost a = Some env1"
    and "CG_TyEnv cg1 = env1" and "IS_TyArgs st1 = IS_TyArgs st"
  shows "stmt_szok cg st a" and "stmts_szok cg1 st1 stmts"
proof -
  from assms(1,2) obtain l l2 where st: "stmt_types (CG_TyEnv cg) a = Some l"
    and ss: "stmts_types env1 stmts = Some l2" and f: "\<forall>ty \<in> set (l @ l2). szok st ty"
    unfolding stmts_szok_def by (auto split: option.splits)
  from assms(1) have c: "\<forall>c \<in> set (stmt_calls a @ stmts_calls stmts). callok st c"
    unfolding stmts_szok_def by simp
  show "stmt_szok cg st a" using st f c unfolding stmt_szok_def by auto
  show "stmts_szok cg1 st1 stmts"
    using ss f c unfolding stmts_szok_def assms(3) szok_cong[OF assms(4)] callok_cong[OF assms(4)] by auto
qed

lemma stmt_szok_Block:
  assumes "stmt_szok cg st (CoreStmt_Block body)"
  shows "stmts_szok (cg_nested cg) st body"
  using assms unfolding stmt_szok_def stmts_szok_def cg_nested_def by (simp add: stmt_types_ptl)

lemma stmt_szok_VarDecl:
  assumes "stmt_szok cg st (CoreStmt_VarDecl g x vor ty tm)"
  shows "szok st ty" and "term_szok cg st tm"
  using assms unfolding stmt_szok_def term_all_def term_tys_all_def by auto

lemma stmt_szok_Assign:
  assumes "stmt_szok cg st (CoreStmt_Assign g lhs rhs)"
  shows "term_szok cg st lhs" and "term_szok cg st rhs"
  using assms unfolding stmt_szok_def term_all_def term_tys_all_def by (auto split: option.splits)

end

end
