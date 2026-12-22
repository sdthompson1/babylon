theory SimStmtList
  imports SimStmtLower
begin

(* ========================================================================== *)
(* The simulation of statements: statement lists                              *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* The list case is where the conclusion of one statement has to be the
   premise of the next: the relation and the invariant that the first
   statement leaves are those the rest starts from, for the environment
   that the generator hands on; the frame clauses compose because the write
   set of the later state is inside that of the earlier one, up to new
   blocks (stmt_post_seq); and a Return leaves the rest of the list
   undone. *)

context codegen_sim
begin

lemma stmts_sim_Nil: "stmts_sim (Suc k) []"
proof (rule stmts_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l: "lower_stmts cg [] s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and ex: "interp_statement_list d (Suc k) st [] = Inr res"
  from l have S: "S = []" and cg': "cg' = cg" and s': "s' = s" by (simp_all add: lower_stmts.simps)
  from ex have res: "res = Continue st" by simp
  show "stmt_post cg' s' fm st ms S res"
    unfolding S cg' s' res
    by (rule stmt_post_ContinueI[where ms' = ms and fm' = fm])
       (simp_all add: nm fr si new_blocks_def leak_step_refl[OF fr])
qed

lemma stmts_sim_Cons:
  assumes s1: "stmt_sim k a" and s2: "stmts_sim k stmts"
  shows "stmts_sim (Suc k) (a # stmts)"
proof (rule stmts_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l: "lower_stmts cg (a # stmts) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and pg: "TE_ProofGoal (CG_TyEnv cg) = None"
    and ct: "core_statement_list_type (CG_TyEnv cg) NotGhost (a # stmts) = Some env'"
    and gf: "core_statement_list_ghost_free (a # stmts)" and sz: "stmts_szok cg st (a # stmts)"
    and ex: "interp_statement_list d (Suc k) st (a # stmts) = Inr res"
  from l obtain S1 cg1 s1 S2 where l1: "lower_stmt cg a s = Inr ((S1, cg1), s1)"
    and l2: "lower_stmts cg1 stmts s1 = Inr ((S2, cg'), s')" and S: "S = S1 @ S2"
    by (rule lower_stmts_ConsE)
  from ct obtain env1 where t1: "core_statement_type (CG_TyEnv cg) NotGhost a = Some env1"
    and t2: "core_statement_list_type env1 NotGhost stmts = Some env'"
    by (auto split: option.splits)
  note e1 = lower_stmt_env[OF l1 t1]
  note t2' = t2[folded e1(1)]
  from lower_stmts_env[OF l2 t2'] have e2: "CG_TyEnv cg' = env'" and r2: "CG_Ret cg' = CG_Ret cg1" by blast+
  have pg1: "TE_ProofGoal (CG_TyEnv cg1) = None"
    unfolding e1(1) by (rule core_statement_type_preserves_proof_goal_none[OF t1 pg])
  from gf have g1: "core_statement_ghost_free a" and g2: "core_statement_list_ghost_free stmts" by simp_all
  have rr: "TE_ReturnType (CG_TyEnv cg') = TE_ReturnType (CG_TyEnv cg1)"
    using core_statement_list_type_fixed_eq[OF t2'] unfolding e2 tyenv_fixed_eq_def by simp
  from ex obtain r1 where x1: "interp_statement d k st a = Inr r1" by (auto split: sum.splits)
  have ta: "IS_TyArgs (result_state r1) = IS_TyArgs st"
    using interp_statement_static[OF x1] unfolding static_parts_eq_def by simp
  have sz1: "stmt_szok cg st a" by (rule stmts_szok_Cons(1)[OF sz t1 e1(1) refl])
  have p1: "stmt_post cg1 s1 fm st ms S1 r1"
    by (rule stmt_simD[OF s1 l1 fr si nm pg t1 g1 sz1 x1])
  show "stmt_post cg' s' fm st ms S res"
  proof (cases r1)
    case (Continue st1)
    from ex x1 Continue have x2: "interp_statement_list d k st1 stmts = Inr res" by simp
    from ta Continue have ta1: "IS_TyArgs st1 = IS_TyArgs st" by simp
    have "\<exists>ms1 fm1. runs ctx ms S1 ms1 MO_Normal \<and> names_ok ms1 s1
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg1 fm st) (frame_X fm st ms) ms ms1
           \<and> fm_kept fm fm1 (length (IS_Store st))
           \<and> FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ms1
           \<and> length (IS_Store st) \<le> length (IS_Store st1)
           \<and> frame_rel cg1 fm1 st1 ms1 \<and> stmt_inv cg1 fm1 st1 ms1
           \<and> wr_le ms (frame_R fm1 st1 ms1) (frame_X fm1 st1 ms1) (frame_R fm st ms) (frame_X fm st ms)
           \<and> leak_step fm st ms fm1 st1 ms1"
      by (rule stmt_post_ContinueD[OF p1[unfolded Continue]])
    then obtain ms1 fm1 where run1: "runs ctx ms S1 ms1 MO_Normal" and nm1: "names_ok ms1 s1"
      and ef1: "ext_frame (frame_R fm st ms \<union> ret_range cg1 fm st) (frame_X fm st ms) ms ms1"
      and fk1: "fm_kept fm fm1 (length (IS_Store st))"
      and hp1: "FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ms1"
      and len1: "length (IS_Store st) \<le> length (IS_Store st1)"
      and fr1: "frame_rel cg1 fm1 st1 ms1" and si1: "stmt_inv cg1 fm1 st1 ms1"
      and wl1: "wr_le ms (frame_R fm1 st1 ms1) (frame_X fm1 st1 ms1) (frame_R fm st ms) (frame_X fm st ms)"
      and ls1: "leak_step fm st ms fm1 st1 ms1"
      by (elim exE conjE)
    have p2: "stmt_post cg' s' fm1 st1 ms1 S2 res"
      by (rule stmts_simD[OF s2 l2 fr1 si1 nm1 pg1 t2' g2 stmts_szok_Cons(2)[OF sz t1 e1(1) ta1] x2])
    show ?thesis
      unfolding S by (rule stmt_post_seq[OF fr si run1 ef1 fk1 hp1 len1 fr1 si1 wl1 rr ta1 p2 ls1])
  next
    case (Return st1 v)
    from ex x1 Return have res: "res = Return st1 v" by simp
    have "\<exists>ms1 fm1 mv cg''. runs ctx ms S1 ms1 (MO_Return mv) \<and> names_ok ms1 s1
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg1 fm st) (frame_X fm st ms) ms ms1
           \<and> fm_kept fm fm1 (length (IS_Store st))
           \<and> FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ms1
           \<and> length (IS_Store st) \<le> length (IS_Store st1)
           \<and> CG_Ret cg'' = CG_Ret cg1 \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg1)
           \<and> frame_rel cg'' fm1 st1 ms1 \<and> stmt_inv cg'' fm1 st1 ms1
           \<and> wr_le ms (frame_R fm1 st1 ms1) (frame_X fm1 st1 ms1) (frame_R fm st ms) (frame_X fm st ms)
           \<and> ret_ok cg'' fm1 st1 ms1 v mv
           \<and> leak_step fm st ms fm1 st1 ms1"
      by (rule stmt_post_ReturnD[OF p1[unfolded Return]])
    then obtain ms1 fm1 mv cg'' where run1: "runs ctx ms S1 ms1 (MO_Return mv)" and nm1: "names_ok ms1 s1"
      and ef1: "ext_frame (frame_R fm st ms \<union> ret_range cg1 fm st) (frame_X fm st ms) ms ms1"
      and fk1: "fm_kept fm fm1 (length (IS_Store st))"
      and hp1: "FM_Heap fm1 \<subseteq> FM_Heap fm \<union> new_blocks ms ms1"
      and len1: "length (IS_Store st) \<le> length (IS_Store st1)"
      and rk: "CG_Ret cg'' = CG_Ret cg1" and rt: "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg1)"
      and fr1: "frame_rel cg'' fm1 st1 ms1" and si1: "stmt_inv cg'' fm1 st1 ms1"
      and wl1: "wr_le ms (frame_R fm1 st1 ms1) (frame_X fm1 st1 ms1) (frame_R fm st ms) (frame_X fm st ms)"
      and ro: "ret_ok cg'' fm1 st1 ms1 v mv"
      and ls1: "leak_step fm st ms fm1 st1 ms1"
      by (elim exE conjE)
    have run: "runs ctx ms (S1 @ S2) ms1 (MO_Return mv)" by (rule runs_append_abrupt[OF run1]) simp
    have nm': "names_ok ms1 s'" by (rule names_ok_used_le[OF nm1 lower_stmt_used_le(2)[OF l2]])
    have rrng: "ret_range cg' fm st = ret_range cg1 fm st" by (rule ret_range_cong[OF refl rr refl])
    show ?thesis
      unfolding S res
      by (rule stmt_post_ReturnI[OF run nm' ef1[folded rrng] fk1 hp1 len1 _ _ fr1 si1 wl1 ro ls1])
         (simp_all add: rk r2 rt rr)
  qed
qed

end

end
