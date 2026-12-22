theory SimStmtWhile
  imports SimStmtCtl SimTermCtl
begin

(* ========================================================================== *)
(* The simulation of statements: while                                        *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* A while loop is lowered to MS_Loop L, where L is the statements of the
   condition, the test that breaks when the condition is false, and the
   body. One iteration is a scope on both sides: MiniC runs L from the
   state with the empty stack list and frees, at the scope exit, what the
   condition and the body declared; Core runs the body and leaves its scope
   (restore_scope).

     - Condition false: L is left by the break. Nothing was written, and the
       scope exit frees the temporaries of the condition (frame_scope_break).
     - Condition true, the body returns: the Return passes through the scope
       exit and through the loop.
     - Condition true, the body continues: the scope gives the relation and
       the invariant again, in the generator's environment of the loop, and
       the claim for the loop at the smaller fuel applies to the same
       lowering from the state after the iteration. *)

context codegen_sim
begin

section \<open>Helpers\<close>

(* stmt_res_mono for a Return: the run has to be carried over for the
   outcomes of a Return only (an iteration of a loop that returns is a run
   of the loop; one that ends normally is not). *)
lemma stmt_res_mono_Return:
  assumes sr: "stmt_res cg' s' fm st ms RUN (Return st' v)"
    and mono: "\<And>ms' mv. RUN ms' (MO_Return mv) \<Longrightarrow> RUN' ms' (MO_Return mv)"
  shows "stmt_res cg' s' fm st ms RUN' (Return st' v)"
proof -
  from stmt_res_ReturnD[OF sr] obtain ms' fm' mv cg'' where
    run: "RUN ms' (MO_Return mv)" and nm: "names_ok ms' s'"
    and ef: "ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'"
    and fk: "fm_kept fm fm' (length (IS_Store st))"
    and hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'"
    and len: "length (IS_Store st) \<le> length (IS_Store st')"
    and rk: "CG_Ret cg'' = CG_Ret cg'" and rt: "TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')"
    and fr': "frame_rel cg'' fm' st' ms'" and si': "stmt_inv cg'' fm' st' ms'"
    and wl: "wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)"
    and ro: "ret_ok cg'' fm' st' ms' v mv"
    and ls: "leak_step fm st ms fm' st' ms'"
    by (elim exE conjE)
  show ?thesis
    by (rule stmt_res_ReturnI[of RUN', OF mono[OF run] nm ef fk hp len rk rt fr' si' wl ro ls])
qed

(* The scope of a break (the then-branch of the loop's test): it declares
   nothing, and a later statement sees the state that it started from. *)
lemma runs_scope_Break:
  obtains ms' where "runs_scope ctx ms [MS_Break] ms' MO_Break" and "mext ms ms'"
    and "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
proof -
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  have run: "runs ctx ?ms0 [MS_Break] ?ms0 MO_Break" by (rule runs_single[OF runs1_Break])
  have ext: "mextw (MM_Next (MS_Mem ms)) ?ms0 ?ms0" by (rule mextw_refl)
  from runs_scope_mextw[OF run ext order_refl] obtain ms' where
    rs: "runs_scope ctx ms [MS_Break] ms' MO_Break" and e: "mext ms ms'"
    and lv: "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
    by blast
  show thesis by (rule that[OF rs e lv])
qed

(* The sizes of a loop: those of its condition, and those of its body in
   the environment of a nested scope. *)
lemma stmt_szok_While:
  assumes "stmt_szok cg st (CoreStmt_While g c invs decr body)"
  shows "term_szok cg st c" and "stmts_szok (cg_nested cg) st body"
  using assms unfolding stmt_szok_def stmts_szok_def term_all_def term_tys_all_def cg_nested_def
  by (auto split: option.splits)

(* The size hypothesis of a statement reads the Core state through the type
   arguments only. *)
lemma stmt_szok_cong:
  assumes "stmt_szok cg st stmt" and "IS_TyArgs st' = IS_TyArgs st"
  shows "stmt_szok cg st' stmt"
  using assms(1) unfolding stmt_szok_def szok_cong[OF assms(2)] callok_cong[OF assms(2)] .

(* The state after a scope exit has the variables of the state before the
   scope, when the globals are the same. *)
lemma scope_exit_lookup_var:
  assumes "scope_exit ms msj = Some ms2" and "MS_Globals ms2 = MS_Globals ms"
  shows "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
proof -
  from assms(1) have "MS_Locals ms2 = MS_Locals ms"
    by (auto simp: scope_exit_def split: option.splits)
  then show ?thesis by (rule lookup_var_cong[OF _ assms(2)])
qed


section \<open>The loop\<close>

lemma stmt_sim_While:
  assumes IHc: "term_sim k c" and IHb: "stmts_sim k body"
    and IHw: "stmt_sim k (CoreStmt_While g c invs decr body)"
  shows "stmt_sim (Suc k) (CoreStmt_While g c invs decr body)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l0: "lower_stmt cg (CoreStmt_While g c invs decr body) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and pg: "TE_ProofGoal (CG_TyEnv cg) = None"
    and ct0: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_While g c invs decr body) = Some env'"
    and gf0: "core_statement_ghost_free (CoreStmt_While g c invs decr body)"
    and sz0: "stmt_szok cg st (CoreStmt_While g c invs decr body)"
    and ex0: "interp_statement d (Suc k) st (CoreStmt_While g c invs decr body) = Inr res"
  let ?W = "CoreStmt_While NotGhost c [] None body"
  let ?n = "length (IS_Store st)"
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  \<comment> \<open>the loop is ghost-free: no ghost flag, no invariants, no decreases-term\<close>
  from gf0 have g: "g = NotGhost" and invs: "invs = []" and decr: "decr = None"
    and gb: "core_statement_list_ghost_free body"
    by simp_all
  note l = l0[unfolded g invs decr] and ct = ct0[unfolded g invs decr] and gf = gf0[unfolded g invs decr]
    and sz = sz0[unfolded g invs decr] and ex = ex0[unfolded g invs decr] and IHw' = IHw[unfolded g invs decr]
  \<comment> \<open>the lowering\<close>
  from l obtain Sc ec s1 Sb cgb where lc: "lower_term cg c s = Inr ((Sc, ec), s1)"
    and lb: "lower_stmts (cg_nested cg) body s1 = Inr ((Sb, cgb), s')"
    and S: "S = [MS_Loop (Sc @ [MS_If (ME_Unop CU_Not ec) [MS_Break] []] @ Sb)]" and cg': "cg' = cg"
    by (auto simp: lower_stmt.simps split: prod.splits elim!: cg_bind_InrE)
  let ?If = "MS_If (ME_Unop CU_Not ec) [MS_Break] []"
  let ?L = "Sc @ [?If] @ Sb"
  \<comment> \<open>the types\<close>
  from ct have tc: "core_term_type (CG_TyEnv cg) NotGhost c = Some CoreTy_Bool"
    by (auto split: option.splits CoreType.splits if_splits)
  from ct obtain envb where
    tb: "core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb"
    by (auto simp: cg_nested_def split: option.splits CoreType.splits if_splits)
  note szc = stmt_szok_While(1)[OF sz] and szb = stmt_szok_While(2)[OF sz]
  have scB: "scalar_ty CoreTy_Bool = Some CTy_U8" by simp
  have pg0: "TE_ProofGoal (CG_TyEnv (cg_nested cg)) = None" using pg by (simp add: cg_nested_def)
  from lower_stmts_env[OF lb tb] have envb: "CG_TyEnv cgb = envb" and rkb: "CG_Ret cgb = CG_Ret cg"
    by (simp_all add: cg_nested_def)
  have rtb: "TE_ReturnType (CG_TyEnv cgb) = TE_ReturnType (CG_TyEnv cg)"
    using core_statement_list_type_fixed_eq[OF tb] unfolding envb tyenv_fixed_eq_def
    by (simp add: cg_nested_def)
  have us: "used_le s s'" by (rule lower_stmt_used_le(1)[OF l])
  have nm': "names_ok ms s'" by (rule names_ok_used_le[OF nm us])
  \<comment> \<open>the Core run: the condition is a boolean\<close>
  have iv: "interp_term_list d k (st \<lparr> IS_Ghost := Ghost \<rparr>) [] = Inr []"
  proof (cases k)
    case 0
    with ex show ?thesis by simp
  next
    case (Suc k')
    then show ?thesis by simp
  qed
  from ex obtain b where vp: "value_position st (interp_term d k st c) = Inr (CV_Bool b)"
    by (auto simp: iv conditions_error_def simp del: restore_scope.simps
             split: sum.splits CoreValue.splits bool.splits)
  note evc = value_position_InrD[OF vp]
  \<comment> \<open>the statements of the condition, from the state with the empty stack list\<close>
  have fr0: "frame_rel cg fm st ?ms0" using fr by simp
  have si0: "stmt_inv cg fm st ?ms0" by (rule stmt_inv_stack[OF si])
  have nm0: "names_ok ?ms0 s" by (rule names_ok_cong[OF nm]) simp
  from term_simD[OF IHc lc fr0 nm0 tc szc evc] obtain ms1 where
    run1: "runs ctx ?ms0 Sc ms1 MO_Normal" and mx1: "mext ?ms0 ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ?ms0 ms1) st ms1 ec CoreTy_Bool (CV_Bool b)"
    by blast
  from res_ok_scalarD[OF r1 scB] obtain mv1 where sv1: "scalar_val hmap (CV_Bool b) = Some mv1"
    and e1v: "eval_expr enc ms1 ec = Some mv1"
    by blast
  from sv1 have mv1: "mv1 = MV_U8 (if b then 1 else 0)" by simp
  have test: "eval_int (MC_Enc ctx) ms1 (ME_Unop CU_Not ec) = Some (if \<not> b then 1 else 0)"
    unfolding ctx_enc eval_int_def using e1v[unfolded mv1] by (simp add: eval_unop_Not_bool)
  show "stmt_post cg' s' fm st ms S res"
  proof (cases b)
    case False
    \<comment> \<open>the loop ends: the test breaks out of the iteration\<close>
    from ex vp False have res: "res = Continue st"
      by (simp add: iv conditions_error_def del: restore_scope.simps)
    from runs_scope_Break[of ms1] obtain ms1b where
      rsb: "runs_scope ctx ms1 [MS_Break] ms1b MO_Break" and e1b: "mext ms1 ms1b"
      and lvb: "MiniCSemantics.lookup_var ms1b = MiniCSemantics.lookup_var ms1"
      by blast
    have test1: "eval_int (MC_Enc ctx) ms1 (ME_Unop CU_Not ec) = Some 1" using test False by simp
    have runif: "runs1 ctx ms1 ?If ms1b MO_Break" by (rule runs1_If_true[OF test1 _ rsb]) simp
    have runL: "runs ctx ?ms0 ?L ms1b MO_Break"
      by (rule runs_append[OF run1 runs_append_abrupt[OF runs_single[OF runif]]]) simp
    have mxb: "mext ?ms0 ms1b" by (rule mext_trans[OF mx1 e1b])
    have nm1b: "names_ok ms1b s1" by (rule names_ok_cong[OF nm1 lvb])
    have sb: "stmt_res cg s' fm st ms
                (\<lambda>ms2 out. out = MO_Normal
                    \<and> (\<exists>ms'. runs ctx ?ms0 ?L ms' MO_Break \<and> scope_exit ms ms' = Some ms2))
                (Continue st)"
      by (rule frame_scope_break[where RUN = "\<lambda>ms'. runs ctx ?ms0 ?L ms' MO_Break", OF fr si nm' mxb nm1b runL])
    have "stmt_res cg s' fm st ms (runs ctx ms [MS_Loop ?L]) (Continue st)"
    proof (rule stmt_res_mono[OF sb])
      fix ms2 out
      assume "out = MO_Normal \<and> (\<exists>ms'. runs ctx ?ms0 ?L ms' MO_Break \<and> scope_exit ms ms' = Some ms2)"
      then obtain ms' where o: "out = MO_Normal" and r: "runs ctx ?ms0 ?L ms' MO_Break"
        and se: "scope_exit ms ms' = Some ms2"
        by blast
      show "runs ctx ms [MS_Loop ?L] ms2 out"
        unfolding o by (rule runs_single[OF runs1_Loop_break[OF runs_scope_I[OF r se]]])
    qed
    then show ?thesis unfolding S cg' res stmt_post_res .
  next
    case True
    \<comment> \<open>an iteration: the test falls through its empty else-branch, and the body runs\<close>
    from ex vp True obtain rb where xb: "interp_statement_list d k st body = Inr rb"
      by (auto simp: iv conditions_error_def simp del: restore_scope.simps split: sum.splits)
    from runs_scope_Nil[of ms1] obtain ms1n where
      rsn: "runs_scope ctx ms1 [] ms1n MO_Normal" and e1n: "mext ms1 ms1n"
      and lvn: "MiniCSemantics.lookup_var ms1n = MiniCSemantics.lookup_var ms1"
      by blast
    have test0: "eval_int (MC_Enc ctx) ms1 (ME_Unop CU_Not ec) = Some 0" using test True by simp
    have runif: "runs1 ctx ms1 ?If ms1n MO_Normal" by (rule runs1_If_false[OF test0 rsn])
    have runpre: "runs ctx ?ms0 (Sc @ [?If]) ms1n MO_Normal" by (rule runs_snoc[OF run1 runif])
    have mxn: "mext ?ms0 ms1n" by (rule mext_trans[OF mx1 e1n])
    have nm1n: "names_ok ms1n s1" by (rule names_ok_cong[OF nm1 lvn])
    have fr1n: "frame_rel (cg_nested cg) fm st ms1n" using frame_rel_mext[OF fr0 mxn] by simp
    have si1n: "stmt_inv (cg_nested cg) fm st ms1n" using stmt_inv_mext[OF fr0 si0 mxn] by simp
    have pb: "stmt_post cgb s' fm st ms1n Sb rb"
      by (rule stmts_simD[OF IHb lb fr1n si1n nm1n pg0 tb gb szb xb])
    have eqL: "(Sc @ [?If]) @ Sb = ?L" by simp
    have pL: "stmt_post cgb s' fm st ?ms0 ?L rb"
      using stmt_post_mext[OF fr0 si0 mxn runpre pb] unfolding eqL .
    have sp: "static_parts_eq st (result_state rb)" by (rule interp_statement_list_static[OF xb])
    \<comment> \<open>Core's check of the owners at the end of the iteration (rule L1) passed\<close>
    have nl: "\<not> scope_leaks st (result_state rb)"
      using ex vp True xb by (cases rb) (simp_all add: iv conditions_error_def del: restore_scope.simps)
    have sr: "stmt_res cg s' fm st ms
                (\<lambda>ms2 out. \<exists>ms'. runs ctx ?ms0 ?L ms' out \<and> scope_exit ms ms' = Some ms2)
                (scope_result st rb)"
      by (rule stmt_res_scope[OF fr si nm' rkb rtb sp pL[unfolded stmt_post_res] nl])
    show ?thesis
    proof (cases rb)
      case (Return st' v)
      \<comment> \<open>the body returns: the Return leaves the iteration and the loop\<close>
      from ex vp True xb Return have res: "res = Return (restore_scope st st') v"
        by (simp add: iv conditions_error_def del: restore_scope.simps)
      have "stmt_res cg s' fm st ms (runs ctx ms [MS_Loop ?L]) (Return (restore_scope st st') v)"
      proof (rule stmt_res_mono_Return[OF sr[unfolded Return scope_result.simps]])
        fix ms2 mv
        assume "\<exists>ms'. runs ctx ?ms0 ?L ms' (MO_Return mv) \<and> scope_exit ms ms' = Some ms2"
        then obtain ms' where r: "runs ctx ?ms0 ?L ms' (MO_Return mv)"
          and se: "scope_exit ms ms' = Some ms2"
          by blast
        show "runs ctx ms [MS_Loop ?L] ms2 (MO_Return mv)"
          by (rule runs_single[OF runs1_Loop_return[OF runs_scope_I[OF r se]]])
      qed
      then show ?thesis unfolding S cg' res stmt_post_res .
    next
      case (Continue st')
      \<comment> \<open>the body continues: the loop goes on from the state after the iteration\<close>
      define st2 where "st2 = restore_scope st st'"
      from ex vp True xb Continue have x2: "interp_statement d k st2 ?W = Inr res"
        unfolding st2_def by (simp add: iv conditions_error_def del: restore_scope.simps)
      have ta2: "IS_TyArgs st2 = IS_TyArgs st" unfolding st2_def by simp
      have "\<exists>ms2 fm2. (\<exists>ms'. runs ctx ?ms0 ?L ms' MO_Normal \<and> scope_exit ms ms' = Some ms2)
             \<and> names_ok ms2 s'
             \<and> ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2
             \<and> fm_kept fm fm2 ?n
             \<and> FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms ms2
             \<and> ?n \<le> length (IS_Store st2)
             \<and> frame_rel cg fm2 st2 ms2 \<and> stmt_inv cg fm2 st2 ms2
             \<and> wr_le ms (frame_R fm2 st2 ms2) (frame_X fm2 st2 ms2) (frame_R fm st ms) (frame_X fm st ms)
             \<and> leak_step fm st ms fm2 st2 ms2"
        unfolding st2_def by (rule stmt_res_ContinueD[OF sr[unfolded Continue scope_result.simps]])
      then obtain ms2 fm2 msj where rj: "runs ctx ?ms0 ?L msj MO_Normal"
        and se: "scope_exit ms msj = Some ms2"
        and ef1: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms2"
        and fk1: "fm_kept fm fm2 ?n"
        and hp1: "FM_Heap fm2 \<subseteq> FM_Heap fm \<union> new_blocks ms ms2"
        and len1: "?n \<le> length (IS_Store st2)"
        and fr2: "frame_rel cg fm2 st2 ms2" and si2: "stmt_inv cg fm2 st2 ms2"
        and wl1: "wr_le ms (frame_R fm2 st2 ms2) (frame_X fm2 st2 ms2) (frame_R fm st ms) (frame_X fm st ms)"
        and ls1: "leak_step fm st ms fm2 st2 ms2"
        by (elim exE conjE)
      \<comment> \<open>the scope exit puts the variables back: the names are those of the loop's entry\<close>
      have lk2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms"
        by (rule scope_exit_lookup_var[OF se ef_globals[OF ef1]])
      have nm2: "names_ok ms2 s" by (rule names_ok_cong[OF nm lk2])
      have sz2: "stmt_szok cg st2 ?W" by (rule stmt_szok_cong[OF sz ta2])
      \<comment> \<open>the rest of the loop, by the claim at the smaller fuel for the same lowering\<close>
      have p2: "stmt_post cg' s' fm2 st2 ms2 S res"
        by (rule stmt_simD[OF IHw' l fr2 si2 nm2 pg ct gf sz2 x2])
      have p2': "stmt_res cg s' fm2 st2 ms2 (runs ctx ms2 [MS_Loop ?L]) res"
        using p2 unfolding S cg' stmt_post_res .
      have sq: "stmt_res cg s' fm st ms (runs ctx ms2 [MS_Loop ?L]) res"
        by (rule stmt_res_seq[OF fr ef1 fk1 hp1 len1 si2 wl1 refl ta2 p2' ls1])
      have "stmt_res cg s' fm st ms (runs ctx ms [MS_Loop ?L]) res"
      proof (rule stmt_res_mono[OF sq])
        fix ms3 out
        assume "runs ctx ms2 [MS_Loop ?L] ms3 out"
        then have "runs1 ctx ms2 (MS_Loop ?L) ms3 out" unfolding runs_single_iff .
        then have "runs1 ctx ms (MS_Loop ?L) ms3 out"
          by (rule runs1_Loop_continue[OF runs_scope_I[OF rj se]])
        then show "runs ctx ms [MS_Loop ?L] ms3 out" by (rule runs_single)
      qed
      then show ?thesis unfolding S cg' stmt_post_res .
    qed
  qed
qed

end

end
