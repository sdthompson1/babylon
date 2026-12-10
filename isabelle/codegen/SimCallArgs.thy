theory SimCallArgs
  imports SimCallEntry
begin

(* ========================================================================== *)
(* Stage 6c: the arguments of a call without ref parameters                   *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* lower_call lowers the arguments one after another: lower_addr for a
   parameter that is passed by pointer (param_by_ptr), lower_term for a
   scalar parameter. The statements of all of them run before the MS_Call,
   so every result is used in the state after the last one. This is the
   list claim of terms (terms_sim_Cons) with the place claim for the
   arguments passed by pointer. Core evaluates every argument in the
   caller's state. *)

context codegen_sim
begin

section \<open>The result of one argument\<close>

(* What the expression of an argument is, for the parameter (pty, vor): a
   place of the value for a parameter passed by pointer, the result of a
   term (here: the value, the parameter's type being scalar) otherwise. *)
definition arg_ok :: "nat set \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreType \<Rightarrow> VarOrRef
                      \<Rightarrow> MExpr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "arg_ok F st ms pty vor e ty v \<longleftrightarrow>
     (if param_by_ptr pty vor then place_ok F st ms e ty v else res_ok F st ms e ty v)"

lemma arg_ok_later:
  assumes "frame_rel cg fm st ms" and "mext ms ms1" and "mext ms1 ms2"
    and "arg_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 pty vor e ty v"
  shows "arg_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 pty vor e ty v"
  using assms(4) place_ok_later[OF assms(1-3)] res_ok_later[OF assms(1-3)]
  unfolding arg_ok_def by (auto split: if_splits)

lemma arg_ok_shift:
  assumes "mext ms ms1" and "mext ms1 ms2"
    and "arg_ok (FM_Foot fm \<union> new_blocks ms1 ms2) st ms2 pty vor e ty v"
  shows "arg_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 pty vor e ty v"
  using assms(3) place_ok_shift[OF assms(1,2)] res_ok_shift[OF assms(1,2)]
  unfolding arg_ok_def by (auto split: if_splits)


section \<open>The list of arguments\<close>

abbreviation lower_arg :: "CGEnv \<Rightarrow> CoreTerm \<times> CoreType \<times> VarOrRef \<times> GhostOrNot \<Rightarrow> (MStmt list \<times> MExpr) CG" where
  "lower_arg cg \<equiv> (\<lambda>(a, (pty, vor, _)). if param_by_ptr pty vor then lower_addr cg a else lower_term cg a)"

lemma call_args_sim:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm"
  shows "cg_mapM (lower_arg cg) (zip args ps) s = Inr (argsL, s')
    \<Longrightarrow> frame_rel cg fm st ms \<Longrightarrow> names_ok ms s
    \<Longrightarrow> length ps = length args \<Longrightarrow> length tys = length args \<Longrightarrow> length vs = length args
    \<Longrightarrow> \<forall>i < length args. core_term_type (CG_TyEnv cg) NotGhost (args ! i) = Some (tys ! i)
                           \<and> term_szok cg st (args ! i) \<and> interp_term d k st (args ! i) = Inr (vs ! i)
    \<Longrightarrow> \<exists>ms'. runs ctx ms (concat (map fst argsL)) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
            \<and> length argsL = length args
            \<and> (\<forall>i < length args. arg_ok (FM_Foot fm \<union> new_blocks ms ms') st ms'
                                    (fst (ps ! i)) (fst (snd (ps ! i))) (snd (argsL ! i)) (tys ! i) (vs ! i))"
proof (induction args arbitrary: ps tys vs s argsL ms)
  case Nil
  from Nil.prems(1) have "argsL = []" and "s' = s" by simp_all
  with Nil.prems(3) show ?case by (intro exI[of _ ms]) simp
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
            \<and> arg_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 pty vor e1 ty1 v1"
  proof (cases "param_by_ptr pty vor")
    case True
    with low1 have la: "lower_addr cg a s = Inr ((S1, e1), s1)" unfolding r1 by simp
    from place_simD[OF PL la fr nm ty1 sz1 ev1] obtain ms1 where
      "runs ctx ms S1 ms1 MO_Normal" "mext ms ms1" "names_ok ms1 s1"
      "place_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 ty1 v1"
      by blast
    then show ?thesis unfolding arg_ok_def using True by auto
  next
    case False
    with low1 have lt: "lower_term cg a s = Inr ((S1, e1), s1)" unfolding r1 by simp
    from term_simD[OF T lt fr nm ty1 sz1 ev1] obtain ms1 where
      "runs ctx ms S1 ms1 MO_Normal" "mext ms ms1" "names_ok ms1 s1"
      "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 ty1 v1"
      by blast
    then show ?thesis unfolding arg_ok_def using False by auto
  qed
  then obtain ms1 where run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1"
    and nm1: "names_ok ms1 s1"
    and ok1: "arg_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 pty vor e1 ty1 v1"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  \<comment> \<open>the others\<close>
  from Cons.IH[OF low2 fr1 nm1 lps ltys lvs rest] obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs')) ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and nm2: "names_ok ms2 s'" and len2: "length rs' = length args"
    and ok2: "\<forall>i < length args. arg_ok (FM_Foot fm \<union> new_blocks ms1 ms2) st ms2
                                    (fst (ps' ! i)) (fst (snd (ps' ! i))) (snd (rs' ! i)) (tys' ! i) (vs' ! i)"
    by blast
  have run: "runs ctx ms (concat (map fst argsL)) ms2 MO_Normal"
    unfolding aL r1 using runs_append[OF run1 run2] by simp
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have ok: "\<forall>i < length (a # args). arg_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2
               (fst (ps ! i)) (fst (snd (ps ! i))) (snd (argsL ! i)) (tys ! i) (vs ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length (a # args)"
    show "arg_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2
               (fst (ps ! i)) (fst (snd (ps ! i))) (snd (argsL ! i)) (tys ! i) (vs ! i)"
    proof (cases i)
      case 0
      then show ?thesis unfolding ps p aL r1 tys vs using arg_ok_later[OF fr ext1 ext2 ok1] by simp
    next
      case (Suc j)
      with i have j: "j < length args" by simp
      show ?thesis unfolding ps aL tys vs Suc using arg_ok_shift[OF ext1 ext2 ok2[rule_format, OF j]] by simp
    qed
  qed
  show ?case using run ext nm2 ok len2 unfolding aL by (intro exI[of _ ms2]) simp
qed

end

end
