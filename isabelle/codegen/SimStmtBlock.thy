theory SimStmtBlock
  imports SimStmtScope SimStmtLower
begin

(* ========================================================================== *)
(* The simulation of statements: a block                                      *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* A block is a nested scope on both sides: MiniC runs the statements with
   an empty stack list and frees, at the exit, the blocks that they
   declared; Core runs them and then cuts the store back and puts the
   variables back (restore_scope). The body's claim gives the relation and
   the invariant inside the scope, for the environment at its end; leaving
   the scope gives them back for the environment of the block
   (frame_scope_exit). A Return passes through the scope exit. *)

context codegen_sim
begin

lemma lookup_var_stack [simp]:
  "MiniCSemantics.lookup_var (ms \<lparr> MS_Stack := stk \<rparr>) = MiniCSemantics.lookup_var ms"
  by (rule ext) (simp add: MiniCSemantics.lookup_var_def)

lemma new_blocks_stack [simp]: "new_blocks (ms \<lparr> MS_Stack := stk \<rparr>) ms' = new_blocks ms ms'"
  by (simp add: new_blocks_def)

lemma wr_le_stack [simp]: "wr_le (ms \<lparr> MS_Stack := stk \<rparr>) R' X' R X = wr_le ms R' X' R X"
  by (simp add: wr_le_def)

lemma stmt_sim_Block:
  assumes ss: "stmts_sim k body"
  shows "stmt_sim (Suc k) (CoreStmt_Block body)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l: "lower_stmt cg (CoreStmt_Block body) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and pg: "TE_ProofGoal (CG_TyEnv cg) = None"
    and ct: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_Block body) = Some env'"
    and gf: "core_statement_ghost_free (CoreStmt_Block body)" and sz: "stmt_szok cg st (CoreStmt_Block body)"
    and ex: "interp_statement d (Suc k) st (CoreStmt_Block body) = Inr res"
  let ?n = "length (IS_Store st)"
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  from l obtain S1 cgb where lb: "lower_stmts (cg_nested cg) body s = Inr ((S1, cgb), s')"
    and S: "S = [MS_Block S1]" and cg': "cg' = cg"
    by (auto simp: lower_stmt.simps split: prod.splits elim!: cg_bind_InrE)
  from ct obtain envb where
    tb: "core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb"
    by (auto simp: cg_nested_def split: option.splits)
  from gf have gb: "core_statement_list_ghost_free body" by simp
  from ex obtain rb where xb: "interp_statement_list d k st body = Inr rb" by (auto split: sum.splits)
  have fr0: "frame_rel (cg_nested cg) fm st ?ms0" using fr by simp
  have si0: "stmt_inv (cg_nested cg) fm st ?ms0" using stmt_inv_stack[OF si] by simp
  have nm0: "names_ok ?ms0 s" by (rule names_ok_cong[OF nm]) simp
  have pg0: "TE_ProofGoal (CG_TyEnv (cg_nested cg)) = None" using pg by (simp add: cg_nested_def)
  have pb: "stmt_post cgb s' fm st ?ms0 S1 rb"
    by (rule stmts_simD[OF ss lb fr0 si0 nm0 pg0 tb gb stmt_szok_Block[OF sz] xb])
  from lower_stmts_env[OF lb tb] have envb: "CG_TyEnv cgb = envb" and rkb: "CG_Ret cgb = CG_Ret cg"
    by (simp_all add: cg_nested_def)
  have rtb: "TE_ReturnType (CG_TyEnv cgb) = TE_ReturnType (CG_TyEnv cg)"
    using core_statement_list_type_fixed_eq[OF tb] unfolding envb tyenv_fixed_eq_def
    by (simp add: cg_nested_def)
  have rrb: "ret_range cgb fm st = ret_range cg fm st" by (rule ret_range_cong[OF refl rtb refl])
  have sp: "static_parts_eq st (result_state rb)" by (rule interp_statement_list_static[OF xb])
  have us: "used_le s s'" by (rule lower_stmt_used_le(2)[OF lb])
  show "stmt_post cg' s' fm st ms S res"
  proof (cases rb)
    case (Continue st')
    from ex xb Continue have res: "res = Continue (restore_scope st st')" by simp
    from ex xb Continue have nl: "\<not> scope_leaks st st'" by simp
    have "\<exists>ms' fm'. runs ctx ?ms0 S1 ms' MO_Normal \<and> names_ok ms' s'
           \<and> ext_frame (frame_R fm st ?ms0 \<union> ret_range cgb fm st) (frame_X fm st ?ms0) ?ms0 ms'
           \<and> fm_kept fm fm' ?n
           \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ?ms0 ms'
           \<and> ?n \<le> length (IS_Store st')
           \<and> frame_rel cgb fm' st' ms' \<and> stmt_inv cgb fm' st' ms'
           \<and> wr_le ?ms0 (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ?ms0) (frame_X fm st ?ms0)
           \<and> leak_step fm st ?ms0 fm' st' ms'"
      by (rule stmt_post_ContinueD[OF pb[unfolded Continue]])
    then obtain ms' fm' where run: "runs ctx ?ms0 S1 ms' MO_Normal"
      and ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ?ms0 ms'"
      and fk: "fm_kept fm fm' ?n"
      and hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
      and len: "?n \<le> length (IS_Store st')"
      and fr': "frame_rel cgb fm' st' ms'" and si': "stmt_inv cgb fm' st' ms'"
      and wl: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
      and ls: "leak_step fm st ms fm' st' ms'"
      unfolding rrb by (simp, elim exE conjE)
    from sp Continue have sp': "static_parts_eq st st'" by simp
    have "\<exists>ms2. scope_exit ms ms' = Some ms2
           \<and> frame_rel cg (fm_cut fm' ?n) (restore_scope st st') ms2
           \<and> stmt_inv cg (fm_cut fm' ?n) (restore_scope st st') ms2
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2
           \<and> fm_kept fm (fm_cut fm' ?n) ?n
           \<and> FM_Heap (fm_cut fm' ?n) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2
           \<and> wr_le ms (frame_R (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)
           \<and> (\<forall>v mv. ret_ok cgb fm' st' ms' v mv
                 \<longrightarrow> ret_ok cg (fm_cut fm' ?n) (restore_scope st st') ms2 v mv)
           \<and> MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
      by (rule frame_scope_exit[OF fr si ef fk hp len fr' si' wl rkb rtb sp'])
    then obtain ms2 where se: "scope_exit ms ms' = Some ms2"
      and fr2: "frame_rel cg (fm_cut fm' ?n) (restore_scope st st') ms2"
      and si2: "stmt_inv cg (fm_cut fm' ?n) (restore_scope st st') ms2"
      and ef2: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
      and fk2: "fm_kept fm (fm_cut fm' ?n) ?n"
      and hp2: "FM_Heap (fm_cut fm' ?n) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
      and wl2: "wr_le ms (frame_R (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)"
      and lk2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
      by (elim exE conjE)
    have run2: "runs ctx ms [MS_Block S1] ms2 MO_Normal"
      by (rule runs_single[OF runs1_Block[OF runs_scope_I[OF run se]]])
    have nm2: "names_ok ms2 s'" by (rule names_ok_cong[OF names_ok_used_le[OF nm us] lk2])
    have len2: "?n \<le> length (IS_Store (restore_scope st st'))" using len by simp
    have ls2: "leak_step fm st ms (fm_cut fm' ?n) (restore_scope st st') ms2"
      by (rule leak_scope_exit[OF fr si ef fk hp len fr' si' wl rkb rtb sp' ls nl se])
    show ?thesis
      unfolding S cg' res by (rule stmt_post_ContinueI[OF run2 nm2 ef2 fk2 hp2 len2 fr2 si2 wl2 ls2])
  next
    case (Return st' v)
    from ex xb Return have res: "res = Return (restore_scope st st') v" by simp
    from ex xb Return have nl: "\<not> scope_leaks st st'" by simp
    have "\<exists>ms' fm' mv cg''. runs ctx ?ms0 S1 ms' (MO_Return mv) \<and> names_ok ms' s'
           \<and> ext_frame (frame_R fm st ?ms0 \<union> ret_range cgb fm st) (frame_X fm st ?ms0) ?ms0 ms'
           \<and> fm_kept fm fm' ?n
           \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ?ms0 ms'
           \<and> ?n \<le> length (IS_Store st')
           \<and> CG_Ret cg'' = CG_Ret cgb \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cgb)
           \<and> frame_rel cg'' fm' st' ms' \<and> stmt_inv cg'' fm' st' ms'
           \<and> wr_le ?ms0 (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ?ms0) (frame_X fm st ?ms0)
           \<and> ret_ok cg'' fm' st' ms' v mv
           \<and> leak_step fm st ?ms0 fm' st' ms'"
      by (rule stmt_post_ReturnD[OF pb[unfolded Return]])
    then obtain ms' fm' mv cg'' where run: "runs ctx ?ms0 S1 ms' (MO_Return mv)"
      and ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ?ms0 ms'"
      and fk: "fm_kept fm fm' ?n"
      and hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
      and len: "?n \<le> length (IS_Store st')"
      and rk'': "CG_Ret cg'' = CG_Ret cgb" and rt'': "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cgb)"
      and fr': "frame_rel cg'' fm' st' ms'" and si': "stmt_inv cg'' fm' st' ms'"
      and wl: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
      and ro: "ret_ok cg'' fm' st' ms' v mv"
      and ls: "leak_step fm st ms fm' st' ms'"
      unfolding rrb by (simp, elim exE conjE)
    from sp Return have sp': "static_parts_eq st st'" by simp
    have "\<exists>ms2. scope_exit ms ms' = Some ms2
           \<and> frame_rel cg (fm_cut fm' ?n) (restore_scope st st') ms2
           \<and> stmt_inv cg (fm_cut fm' ?n) (restore_scope st st') ms2
           \<and> ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2
           \<and> fm_kept fm (fm_cut fm' ?n) ?n
           \<and> FM_Heap (fm_cut fm' ?n) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2
           \<and> wr_le ms (frame_R (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)
           \<and> (\<forall>v mv. ret_ok cg'' fm' st' ms' v mv
                 \<longrightarrow> ret_ok cg (fm_cut fm' ?n) (restore_scope st st') ms2 v mv)
           \<and> MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
      by (rule frame_scope_exit[OF fr si ef fk hp len fr' si' wl rk''[unfolded rkb] rt''[unfolded rtb] sp'])
    then obtain ms2 where se: "scope_exit ms ms' = Some ms2"
      and fr2: "frame_rel cg (fm_cut fm' ?n) (restore_scope st st') ms2"
      and si2: "stmt_inv cg (fm_cut fm' ?n) (restore_scope st st') ms2"
      and ef2: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
      and fk2: "fm_kept fm (fm_cut fm' ?n) ?n"
      and hp2: "FM_Heap (fm_cut fm' ?n) \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
      and wl2: "wr_le ms (frame_R (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_X (fm_cut fm' ?n) (restore_scope st st') ms2)
                       (frame_R fm st ms) (frame_X fm st ms)"
      and ro2: "\<forall>v mv. ret_ok cg'' fm' st' ms' v mv
                 \<longrightarrow> ret_ok cg (fm_cut fm' ?n) (restore_scope st st') ms2 v mv"
      and lk2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
      by (elim exE conjE)
    have run2: "runs ctx ms [MS_Block S1] ms2 (MO_Return mv)"
      by (rule runs_single[OF runs1_Block[OF runs_scope_I[OF run se]]])
    have nm2: "names_ok ms2 s'" by (rule names_ok_cong[OF names_ok_used_le[OF nm us] lk2])
    have len2: "?n \<le> length (IS_Store (restore_scope st st'))" using len by simp
    have ls2: "leak_step fm st ms (fm_cut fm' ?n) (restore_scope st st') ms2"
      by (rule leak_scope_exit[OF fr si ef fk hp len fr' si' wl rk''[unfolded rkb] rt''[unfolded rtb] sp' ls nl se])
    show ?thesis
      unfolding S cg' res
      by (rule stmt_post_ReturnI[OF run2 nm2 ef2 fk2 hp2 len2 refl refl fr2 si2 wl2 ro2[rule_format, OF ro] ls2])
  qed
qed

end

end
