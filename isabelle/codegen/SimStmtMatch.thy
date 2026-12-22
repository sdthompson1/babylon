theory SimStmtMatch
  imports SimStmtCtl SimTermMatch
begin

(* ========================================================================== *)
(* The simulation of statements: match                                        *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* A match statement is the statements of its scrutinee, the tag
   (match_tag), and a chain of conditionals (if_chain), one for each arm.
   The statements of the scrutinee and of the tag only allocate
   (stmt_post_mext). In the chain, the arm that Core chooses
   (find_matching_arm) is the one whose statements run, in a nested scope
   (stmt_post_scope); every arm before it has a condition that does not
   hold, and its else branch is a scope around the rest of the chain
   (stmt_res_scope): leaving that scope a second time changes nothing on the
   Core side. *)

context codegen_sim
begin

section \<open>Helpers\<close>

(* Leaving the same scope twice is leaving it once. *)
lemma scope_result_idem [simp]: "scope_result st (scope_result st rb) = scope_result st rb"
  by (cases rb) simp_all

lemma scope_result_static:
  assumes "static_parts_eq st (result_state rb)"
  shows "static_parts_eq st (result_state (scope_result st rb))"
  using assms by (cases rb) (simp_all add: static_parts_eq_def)

(* The sizes of a match: those of the scrutinee, and those of every arm in
   the environment of a nested scope. *)
lemma stmt_szok_Match:
  assumes sz: "stmt_szok cg st (CoreStmt_Match g scrut arms)"
  shows "term_szok cg st scrut"
    and "\<And>pat body. (pat, body) \<in> set arms \<Longrightarrow> stmts_szok (cg_nested cg) st body"
proof -
  let ?f = "stmts_types ((CG_TyEnv cg) \<lparr> TE_ProofTopLevel := False \<rparr>) \<circ> snd"
  from sz obtain l ls where ts: "term_types (CG_TyEnv cg) scrut = Some l"
    and th: "those (map ?f arms) = Some ls"
    and f: "\<forall>ty \<in> set (l @ concat ls). szok st ty"
    unfolding stmt_szok_def by (auto split: option.splits)
  from sz have cs: "\<forall>c \<in> set (term_calls scrut). callok st c"
    and ca: "\<forall>c \<in> set (concat (map (stmts_calls \<circ> snd) arms)). callok st c"
    unfolding stmt_szok_def by simp_all
  show "term_szok cg st scrut" unfolding term_all_def term_tys_all_def using ts f cs by auto
  show "stmts_szok (cg_nested cg) st body" if mem: "(pat, body) \<in> set arms" for pat body
  proof -
    from mem have "?f (pat, body) \<in> set (map ?f arms)" by (simp only: set_map) (rule imageI)
    from those_Some_elem[OF th this] obtain y where
      y: "stmts_types ((CG_TyEnv cg) \<lparr> TE_ProofTopLevel := False \<rparr>) body = Some y" and yl: "y \<in> set ls"
      by auto
    from f yl have "\<forall>ty \<in> set y. szok st ty" by auto
    moreover from ca mem have "\<forall>c \<in> set (stmts_calls body). callok st c" by force
    ultimately show ?thesis unfolding stmts_szok_def cg_nested_def using y by simp
  qed
qed

(* The typing of a match: the scrutinee, the patterns, and every arm in
   the environment of a nested scope. *)
lemma stmt_match_typed:
  assumes ct: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_Match NotGhost scrut arms) = Some env'"
  shows "\<exists>scrutTy. core_term_type (CG_TyEnv cg) NotGhost scrut = Some scrutTy
           \<and> (\<forall>(pat, body) \<in> set arms. pattern_compatible (CG_TyEnv cg) pat scrutTy
                \<and> (\<exists>envb. core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb))"
proof -
  from ct obtain scrutTy where tys: "core_term_type (CG_TyEnv cg) NotGhost scrut = Some scrutTy"
    and pats: "list_all (\<lambda>p. pattern_compatible (CG_TyEnv cg) p scrutTy) (map fst arms)"
    and bods: "list_all (\<lambda>body. core_statement_list_type ((CG_TyEnv cg) \<lparr> TE_ProofTopLevel := False \<rparr>)
                                    NotGhost body \<noteq> None) (map snd arms)"
    by (auto simp: Let_def split: option.splits if_splits)
  have "pattern_compatible (CG_TyEnv cg) pat scrutTy
        \<and> (\<exists>envb. core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb)"
    if "(pat, body) \<in> set arms" for pat body
    using pats bods that by (auto simp: list_all_iff cg_nested_def)
  with tys show ?thesis by blast
qed

(* The lowering of the arms only adds names. *)
lemma arms_stmt_used_le:
  assumes "cg_mapM (\<lambda>(pat, body). cg_bind (arm_cond cg scrutTy tag pat)
                    (\<lambda>c. cg_bind (lower_stmts cgn body)
                      (\<lambda>(Sb, cgb). cg_return (c, Sb)))) arms s = Inr (armsL, s')"
  shows "used_le s s'"
proof -
  have "cg_grows (cg_mapM (\<lambda>(pat, body). cg_bind (arm_cond cg scrutTy tag pat)
                    (\<lambda>c. cg_bind (lower_stmts cgn body)
                      (\<lambda>(Sb, cgb). cg_return (c, Sb)))) arms)"
    by (intro cg_grows_intros lower_stmt_grows)
  from cg_growsD[OF this assms] show ?thesis .
qed


section \<open>The chain of arms\<close>

(* The chain of arms, from any state in which the tag expression holds the
   tag of the scrutinee: the conclusion of a statement, for the result of
   the arm that Core chooses with its scope left. The arms before the chosen
   one have a condition that does not hold; each else branch is a scope
   around the rest of the chain, in which the tag expression has the same
   value (it does not depend on the stack list). *)
lemma arms_stmt_run:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes tg: "tag_val scrutTy sv tv" and pg: "TE_ProofGoal (CG_TyEnv cg) = None"
    and xb: "interp_statement_list d k st armStmts = Inr rb"
    and nl: "\<not> scope_leaks st (result_state rb)"
  shows "cg_mapM (\<lambda>(pat, body). cg_bind (arm_cond cg scrutTy tag pat)
                    (\<lambda>c. cg_bind (lower_stmts (cg_nested cg) body)
                      (\<lambda>(Sb, cgb). cg_return (c, Sb)))) arms s = Inr (armsL, s')
    \<Longrightarrow> (\<And>pat body. (pat, body) \<in> set arms \<Longrightarrow> stmts_sim k body)
    \<Longrightarrow> (\<And>pat body. (pat, body) \<in> set arms \<Longrightarrow>
            pattern_compatible (CG_TyEnv cg) pat scrutTy
            \<and> (\<exists>envb. core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb)
            \<and> core_statement_list_ghost_free body \<and> stmts_szok (cg_nested cg) st body)
    \<Longrightarrow> find_matching_arm sv arms = Inr armStmts
    \<Longrightarrow> frame_rel cg fm st ms \<Longrightarrow> stmt_inv cg fm st ms \<Longrightarrow> names_ok ms s
    \<Longrightarrow> eval_expr enc ms tag = Some tv
    \<Longrightarrow> stmt_res cg s' fm st ms (runs ctx ms (if_chain armsL)) (scope_result st rb)"
proof (induction arms arbitrary: s armsL ms)
  case Nil
  then show ?case by simp
next
  case (Cons pb rest)
  let ?arm = "\<lambda>(pat, body). cg_bind (arm_cond cg scrutTy tag pat)
                    (\<lambda>c. cg_bind (lower_stmts (cg_nested cg) body)
                      (\<lambda>(Sb, cgb). cg_return (c, Sb)))"
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  note fr = Cons.prems(5) and si = Cons.prems(6) and nm = Cons.prems(7) and ev = Cons.prems(8)
  obtain pat body where pb: "pb = (pat, body)" by (cases pb)
  from Cons.prems(1) obtain y s1 restL where
    y: "?arm pb s = Inr (y, s1)" and rest: "cg_mapM ?arm rest s1 = Inr (restL, s')"
    and armsL: "armsL = y # restL"
    by (auto elim!: cg_bind_InrE)
  from y[unfolded pb] obtain c sa Sb cgb where ac: "arm_cond cg scrutTy tag pat s = Inr (c, sa)"
    and lb0: "lower_stmts (cg_nested cg) body sa = Inr ((Sb, cgb), s1)"
    and yeq: "y = (c, Sb)"
    by (auto elim!: cg_bind_InrE split: prod.splits)
  have sa: "sa = s" by (rule arm_cond_state[OF ac])
  note lb = lb0[unfolded sa]
  have mem: "(pat, body) \<in> set (pb # rest)" unfolding pb by simp
  from Cons.prems(3)[OF mem] obtain envb where pc: "pattern_compatible (CG_TyEnv cg) pat scrutTy"
    and tb: "core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb"
    and gb: "core_statement_list_ghost_free body" and szb: "stmts_szok (cg_nested cg) st body"
    by blast
  note dec = arm_cond_decides[OF fr ac pc tg ev]
  have us1: "used_le s s1" by (rule lower_stmt_used_le(2)[OF lb])
  have us: "used_le s s'" by (rule arms_stmt_used_le[OF Cons.prems(1)])
  have nm': "names_ok ms s'" by (rule names_ok_used_le[OF nm us])
  have sp: "static_parts_eq st (result_state rb)" by (rule interp_statement_list_static[OF xb])
  show ?case
  proof (cases "pattern_matches sv pat")
    case True
    with Cons.prems(4) have arm: "armStmts = body" unfolding pb by simp
    have fr0: "frame_rel (cg_nested cg) fm st ?ms0" using fr by simp
    have si0: "stmt_inv (cg_nested cg) fm st ?ms0" using stmt_inv_stack[OF si] by simp
    have nm0: "names_ok ?ms0 s" by (rule names_ok_cong[OF nm]) simp
    have pg0: "TE_ProofGoal (CG_TyEnv (cg_nested cg)) = None" using pg by (simp add: cg_nested_def)
    have pb': "stmt_post cgb s1 fm st ?ms0 Sb rb"
      by (rule stmts_simD[OF Cons.prems(2)[OF mem] lb fr0 si0 nm0 pg0 tb gb szb xb[unfolded arm]])
    from lower_stmts_env[OF lb tb] have envb: "CG_TyEnv cgb = envb" and rkb: "CG_Ret cgb = CG_Ret cg"
      by (simp_all add: cg_nested_def)
    have rtb: "TE_ReturnType (CG_TyEnv cgb) = TE_ReturnType (CG_TyEnv cg)"
      using core_statement_list_type_fixed_eq[OF tb] unfolding envb tyenv_fixed_eq_def
      by (simp add: cg_nested_def)
    have r: "stmt_res cg s' fm st ms (runs_scope ctx ms Sb) (scope_result st rb)"
      by (rule stmt_post_scope[OF fr si nm' rkb rtb sp pb' nl])
    have c: "case c of None \<Rightarrow> True | Some ce \<Rightarrow> eval_int enc ms ce = Some 1"
      using dec True by (simp split: option.splits)
    show ?thesis
    proof (rule stmt_res_mono[OF r])
      fix ms2 out
      assume rs: "runs_scope ctx ms Sb ms2 out"
      show "runs ctx ms (if_chain armsL) ms2 out" unfolding armsL yeq by (rule if_chain_run_hd[OF rs c])
    qed
  next
    case False
    with Cons.prems(4) have fa': "find_matching_arm sv rest = Inr armStmts" unfolding pb by simp
    then have ne: "rest \<noteq> []" by auto
    have neL: "restL \<noteq> []" by (rule cg_mapM_not_Nil[OF rest ne])
    from dec False obtain ce where c: "c = Some ce" and ev0: "eval_int enc ms ce = Some 0"
      by (cases c) simp_all
    have fr0: "frame_rel cg fm st ?ms0" using fr by simp
    have si0: "stmt_inv cg fm st ?ms0" by (rule stmt_inv_stack[OF si])
    have nm0: "names_ok ?ms0 s1" by (rule names_ok_cong[OF names_ok_used_le[OF nm us1]]) simp
    have ev': "eval_expr enc ?ms0 tag = Some tv" by (rule eval_expr_stack[OF ev])
    have IHs: "\<And>pat body. (pat, body) \<in> set rest \<Longrightarrow> stmts_sim k body"
      using Cons.prems(2) by auto
    have IHc: "\<And>pat body. (pat, body) \<in> set rest \<Longrightarrow>
            pattern_compatible (CG_TyEnv cg) pat scrutTy
            \<and> (\<exists>envb. core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb)
            \<and> core_statement_list_ghost_free body \<and> stmts_szok (cg_nested cg) st body"
      using Cons.prems(3) by auto
    have r0: "stmt_res cg s' fm st ?ms0 (runs ctx ?ms0 (if_chain restL)) (scope_result st rb)"
      by (rule Cons.IH[OF rest _ _ fa' fr0 si0 nm0 ev']) (rule IHs, assumption, rule IHc, assumption)
    have sp': "static_parts_eq st (result_state (scope_result st rb))" by (rule scope_result_static[OF sp])
    have nl': "\<not> scope_leaks st (result_state (scope_result st rb))"
      by (cases rb) (simp_all add: scope_leaks_def)
    have r1: "stmt_res cg s' fm st ms
                (\<lambda>ms2 out. \<exists>ms'. runs ctx ?ms0 (if_chain restL) ms' out \<and> scope_exit ms ms' = Some ms2)
                (scope_result st (scope_result st rb))"
      by (rule stmt_res_scope[OF fr si nm' refl refl sp' r0 nl'])
    show ?thesis
    proof (rule stmt_res_mono[OF r1[unfolded scope_result_idem]])
      fix ms2 out
      assume "\<exists>ms'. runs ctx ?ms0 (if_chain restL) ms' out \<and> scope_exit ms ms' = Some ms2"
      then obtain ms' where a: "runs ctx ?ms0 (if_chain restL) ms' out"
        and b: "scope_exit ms ms' = Some ms2" by blast
      show "runs ctx ms (if_chain armsL) ms2 out"
        unfolding armsL yeq c by (rule if_chain_run_tl[OF ev0 neL runs_scope_I[OF a b]])
    qed
  qed
qed


section \<open>Match\<close>

lemma stmt_sim_Match:
  assumes IHs: "term_sim k scrut"
    and IHa: "\<And>pat body. (pat, body) \<in> set arms \<Longrightarrow> stmts_sim k body"
  shows "stmt_sim (Suc k) (CoreStmt_Match g scrut arms)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l: "lower_stmt cg (CoreStmt_Match g scrut arms) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and pg: "TE_ProofGoal (CG_TyEnv cg) = None"
    and ct: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_Match g scrut arms) = Some env'"
    and gf: "core_statement_ghost_free (CoreStmt_Match g scrut arms)"
    and sz: "stmt_szok cg st (CoreStmt_Match g scrut arms)"
    and ex: "interp_statement d (Suc k) st (CoreStmt_Match g scrut arms) = Inr res"
  from gf have g: "g = NotGhost"
    and gfa: "list_all (\<lambda>(_, body). core_statement_list_ghost_free body) arms" by simp_all
  \<comment> \<open>typing and sizes\<close>
  from stmt_match_typed[OF ct[unfolded g]] obtain scrutTy where
    tys: "core_term_type (CG_TyEnv cg) NotGhost scrut = Some scrutTy"
    and armsT: "\<forall>(pat, body) \<in> set arms. pattern_compatible (CG_TyEnv cg) pat scrutTy
                \<and> (\<exists>envb. core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb)"
    by blast
  note sza = stmt_szok_Match[OF sz]
  have armsOK: "pattern_compatible (CG_TyEnv cg) pat scrutTy
            \<and> (\<exists>envb. core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb)
            \<and> core_statement_list_ghost_free body \<and> stmts_szok (cg_nested cg) st body"
    if mem: "(pat, body) \<in> set arms" for pat body
  proof -
    from armsT mem have "pattern_compatible (CG_TyEnv cg) pat scrutTy
            \<and> (\<exists>envb. core_statement_list_type (CG_TyEnv (cg_nested cg)) NotGhost body = Some envb)"
      by blast
    moreover from gfa mem have "core_statement_list_ghost_free body" by (auto simp: list_all_iff)
    ultimately show ?thesis using sza(2)[OF mem] by blast
  qed
  \<comment> \<open>the lowering\<close>
  from l[unfolded g] tys obtain Ss es s1 St tag s2 armsL where
    low1: "lower_term cg scrut s = Inr ((Ss, es), s1)"
    and mt: "match_tag cg scrutTy es s1 = Inr ((St, tag), s2)"
    and lowA: "cg_mapM (\<lambda>(pat, body). cg_bind (arm_cond cg scrutTy tag pat)
                    (\<lambda>c. cg_bind (lower_stmts (cg_nested cg) body)
                      (\<lambda>(Sb, cgb). cg_return (c, Sb)))) arms s2 = Inr (armsL, s')"
    and S: "S = Ss @ St @ if_chain armsL" and cg': "cg' = cg"
    by (auto simp: lower_stmt.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  \<comment> \<open>the evaluation: the scrutinee, the arm that is chosen, its result\<close>
  note ex' = ex[unfolded g]
  from ex' obtain sv where evs: "interp_term d k st scrut = Inr sv" by (auto split: sum.splits)
  from ex' evs obtain armStmts where fa: "find_matching_arm sv arms = Inr armStmts"
    by (auto split: sum.splits)
  from ex' evs fa obtain rb where xb: "interp_statement_list d k st armStmts = Inr rb"
    by (auto split: sum.splits)
  have res: "res = scope_result st rb"
    using ex' evs fa xb by (cases rb) (simp_all del: restore_scope.simps)
  have nl: "\<not> scope_leaks st (result_state rb)"
    using ex' evs fa xb by (cases rb) (simp_all del: restore_scope.simps)
  \<comment> \<open>the scrutinee\<close>
  from term_simD[OF IHs low1 fr nm tys sza(1) evs] obtain ms1 where
    run1: "runs ctx ms Ss ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 es scrutTy sv"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have si1: "stmt_inv cg fm st ms1" by (rule stmt_inv_mext[OF fr si ext1])
  have vts: "value_has_type genv sv (ity st scrutTy)" by (rule fr_term_typed(1)[OF fr tys evs])
  \<comment> \<open>the tag\<close>
  from match_tag_run[OF fr1 nm1 mt r1 vts] obtain ms2 tv where
    run2: "runs ctx ms1 St ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s2"
    and evt: "eval_expr enc ms2 tag = Some tv" and tg: "tag_val scrutTy sv tv"
    by blast
  have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr1 ext2])
  have si2: "stmt_inv cg fm st ms2" by (rule stmt_inv_mext[OF fr1 si1 ext2])
  \<comment> \<open>the chain of arms\<close>
  have chain: "stmt_res cg s' fm st ms2 (runs ctx ms2 (if_chain armsL)) (scope_result st rb)"
    by (rule arms_stmt_run[OF tg pg xb nl lowA _ _ fa fr2 si2 nm2 evt])
       (rule IHa, assumption, rule armsOK, assumption)
  \<comment> \<open>together\<close>
  have p2: "stmt_post cg s' fm st ms2 (if_chain armsL) res" unfolding stmt_post_res res by (rule chain)
  have p1: "stmt_post cg s' fm st ms1 (St @ if_chain armsL) res"
    by (rule stmt_post_mext[OF fr1 si1 ext2 run2 p2])
  show "stmt_post cg' s' fm st ms S res"
    unfolding S cg' by (rule stmt_post_mext[OF fr si ext1 run1 p1])
qed

end

end
