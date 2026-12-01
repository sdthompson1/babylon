theory SimTerm1
  imports SimTermBase
begin

(* ========================================================================== *)
(* The simulation of terms: literals, operators, lists                        *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

(* One lemma per equation of lower_term (CodeGenTerm.thy), each taking the
   claims it needs at lower fuel as assumptions. This theory has the terms
   whose results are scalar expressions with no statements of their own:
   the literals, the unary operators and the ordinary binary operators;
   and the list claim. *)

context codegen_sim
begin

section \<open>Literals\<close>

lemma term_sim_LitBool: "term_sim fuel (CoreTm_LitBool b)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_LitBool b) s = Inr ((S, e), s')"
    and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_LitBool b) = Some ty"
    and ev: "interp_term d fuel st (CoreTm_LitBool b) = Inr v"
  from low have S: "S = []" and e: "e = ME_Int Unsigned IntBits_8 (if b then 1 else 0)" and s': "s' = s"
    by simp_all
  from ty have tyB: "ty = CoreTy_Bool" by simp
  from ev have v: "v = CV_Bool b" by (cases fuel) simp_all
  have r: "res_ok (FM_Foot fm) st ms e ty v"
    unfolding tyB v e
    by (rule res_ok_scalarI[where cty = CTy_U8 and mv = "MV_U8 (if b then 1 else 0)"])
       (simp_all add: bool_scalar_has_ty)
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    unfolding S s' by (rule term_res_nil[OF r nm])
qed

lemma term_sim_LitInt: "term_sim fuel (CoreTm_LitInt i)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_LitInt i) s = Inr ((S, e), s')"
    and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_LitInt i) = Some ty"
    and ev: "interp_term d fuel st (CoreTm_LitInt i) = Inr v"
  from ty obtain sg bt where g: "get_type_for_int i = Some (sg, bt)" and tyI: "ty = CoreTy_FiniteInt sg bt"
    by (auto split: option.splits)
  from low g have S: "S = []" and e: "e = ME_Int sg bt i" and s': "s' = s" by simp_all
  from ev g have v: "v = CV_FiniteInt sg bt i" by (cases fuel) simp_all
  have fits: "int_fits sg bt i" by (rule get_type_for_int_fits[OF g])
  have r: "res_ok (FM_Foot fm) st ms e ty v"
    unfolding tyI v e
    by (rule res_ok_scalarI[where cty = "CTy_Int sg bt" and mv = "MV_Int sg bt i"])
       (use fits in simp_all)
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    unfolding S s' by (rule term_res_nil[OF r nm])
qed


section \<open>Unary operators\<close>

lemma term_sim_Unop:
  assumes IH: "term_sim k t"
  shows "term_sim (Suc k) (CoreTm_Unop op t)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_Unop op t) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Unop op t) = Some ty"
    and sz: "term_szok cg st (CoreTm_Unop op t)"
    and ev: "interp_term d (Suc k) st (CoreTm_Unop op t) = Inr v"
  from low obtain e1 where low1: "lower_term cg t s = Inr ((S, e1), s')" and e: "e = ME_Unop (unop_of op) e1"
    by (auto elim!: cg_bind_InrE split: prod.splits)
  note wf = fr_wf[OF fr]
  from unop_typed[OF ty wf] obtain tyt where ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some tyt"
    and tyeq: "ty = tyt"
    and "(\<exists>s b. tyt = CoreTy_FiniteInt s b \<and> op \<noteq> CoreUnop_Not) \<or> (tyt = CoreTy_Bool \<and> op = CoreUnop_Not)"
    by blast
  from ev obtain v1 where vp: "value_position st (interp_term d k st t) = Inr v1"
    and ev2: "CoreInterp.eval_unop op v1 = Inr v"
    by (auto split: sum.splits)
  note ev1 = value_position_InrD[OF vp]
  from term_simD[OF IH low1 fr nm ty1 term_all_Unop[OF sz] ev1] obtain ms' where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e1 tyt v1"
    by blast
  from unop_typed_scalar[OF ty wf ty1] obtain cty1 where sc1: "scalar_ty tyt = Some cty1"
    using tyeq by blast
  from res_ok_scalarD[OF r1 sc1] obtain mv1 where sv1: "scalar_val hmap v1 = Some mv1"
    and e1v: "eval_expr enc ms' e1 = Some mv1"
    and st1: "stable (FM_Foot fm \<union> new_blocks ms ms') ms' e1"
    by blast
  have vt1: "value_has_type genv v1 (ity st tyt)" by (rule fr_term_typed(1)[OF fr ty1 ev1])
  from unop_sim_typed[OF ty wf ty1 vt1 sv1 ev2] obtain mr cty where
    op: "MiniCSemantics.eval_unop (unop_of op) mv1 = Some mr" and svr: "scalar_val hmap v = Some mr"
    and sc: "scalar_ty ty = Some cty" and hty: "val_has_ty mr cty"
    by blast
  have r: "res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    unfolding e
    by (rule res_ok_scalarI[OF sc svr hty _ stable_Unop[OF st1]]) (simp add: e1v op)
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    using run ext nm' r by blast
qed


section \<open>Ordinary binary operators\<close>

(* The first operand's result has to survive the second operand's
   statements: it depends only on the footprint and on blocks that existed
   when those statements started. *)
lemma term_sim_Binop:
  assumes cop: "binop_of op = Some cop"
    and IH1: "term_sim k t1" and IH2: "term_sim k t2"
  shows "term_sim (Suc k) (CoreTm_Binop op t1 t2)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_Binop op t1 t2) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Binop op t1 t2) = Some ty"
    and sz: "term_szok cg st (CoreTm_Binop op t1 t2)"
    and ev: "interp_term d (Suc k) st (CoreTm_Binop op t1 t2) = Inr v"
  from low cop obtain S1 e1 s1 S2 e2 where low1: "lower_term cg t1 s = Inr ((S1, e1), s1)"
    and low2: "lower_term cg t2 s1 = Inr ((S2, e2), s')"
    and S: "S = S1 @ S2" and e: "e = ME_Binop cop e1 e2"
    by (auto elim!: cg_bind_InrE split: prod.splits)
  note wf = fr_wf[OF fr]
  from binop_typed[OF ty wf] obtain tyL where ty1: "core_term_type (CG_TyEnv cg) NotGhost t1 = Some tyL"
    and ty2: "core_term_type (CG_TyEnv cg) NotGhost t2 = Some tyL"
    and "(\<exists>s b. tyL = CoreTy_FiniteInt s b) \<or> tyL = CoreTy_Bool"
    and "binop_of op = None \<longrightarrow> tyL = CoreTy_Bool \<and> ty = CoreTy_Bool"
    and "\<And>cop. binop_of op = Some cop \<Longrightarrow> (is_cmp cop \<longrightarrow> ty = CoreTy_Bool) \<and> (\<not> is_cmp cop \<longrightarrow> ty = tyL \<and> (\<exists>s b. tyL = CoreTy_FiniteInt s b))"
    by blast
  from binop_typed_scalar(2)[OF ty wf ty1 ty2] obtain ctyL where scL: "scalar_ty tyL = Some ctyL" by blast
  have nosc: "\<And>x. short_circuit op x = None" by (rule short_circuit_binop_of_Some[OF cop])
  from ev obtain v1 where vp1: "value_position st (interp_term d k st t1) = Inr v1"
    by (auto split: sum.splits)
  with ev nosc obtain v2 where vp2: "value_position st (interp_term d k st t2) = Inr v2"
    and evop: "CoreInterp.eval_binop op v1 v2 = Inr v"
    by (auto split: sum.splits)
  note ev1 = value_position_InrD[OF vp1] and ev2 = value_position_InrD[OF vp2]
  note szs = term_all_Binop[OF sz]
  \<comment> \<open>the first operand\<close>
  from term_simD[OF IH1 low1 fr nm ty1 conjunct1[OF szs] ev1] obtain ms1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 tyL v1"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  \<comment> \<open>the second operand\<close>
  from term_simD[OF IH2 low2 fr1 nm1 ty2 conjunct2[OF szs] ev2] obtain ms2 where
    run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and r2: "res_ok (FM_Foot fm \<union> new_blocks ms1 ms2) st ms2 e2 tyL v2"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
  have r1': "res_ok ?F st ms2 e1 tyL v1" by (rule res_ok_later[OF fr ext1 ext2 r1])
  have r2': "res_ok ?F st ms2 e2 tyL v2" by (rule res_ok_shift[OF ext1 ext2 r2])
  from res_ok_scalarD[OF r1' scL] obtain mv1 where sv1: "scalar_val hmap v1 = Some mv1"
    and e1v: "eval_expr enc ms2 e1 = Some mv1" and st1: "stable ?F ms2 e1"
    by blast
  from res_ok_scalarD[OF r2' scL] obtain mv2 where sv2: "scalar_val hmap v2 = Some mv2"
    and e2v: "eval_expr enc ms2 e2 = Some mv2" and st2: "stable ?F ms2 e2"
    by blast
  have vt1: "value_has_type genv v1 (ity st tyL)" by (rule fr_term_typed(1)[OF fr ty1 ev1])
  have vt2: "value_has_type genv v2 (ity st tyL)" by (rule fr_term_typed(1)[OF fr ty2 ev2])
  from binop_sim_typed[OF ty wf ty1 ty2 vt1 vt2 cop sv1 sv2 evop] obtain mr cty where
    opv: "MiniCSemantics.eval_binop cop mv1 mv2 = Some mr" and svr: "scalar_val hmap v = Some mr"
    and sc: "scalar_ty ty = Some cty" and hty: "val_has_ty mr cty"
    by blast
  have r: "res_ok ?F st ms2 e ty v"
    unfolding e
    by (rule res_ok_scalarI[OF sc svr hty _ stable_Binop[OF st1 st2]]) (simp add: e1v e2v opv)
  have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    using run ext nm2 r by blast
qed


section \<open>Lists of terms\<close>

lemma terms_sim_Nil: "terms_sim fuel []"
proof (rule terms_simI)
  fix cg s rs s' fm and st :: "'w InterpState" and ms :: "'w MState" and tys vs
  assume low: "cg_mapM (lower_term cg) [] s = Inr (rs, s')" and nm: "names_ok ms s"
    and ev: "interp_term_list d fuel st [] = Inr vs"
  from low have rs: "rs = []" and s': "s' = s" by simp_all
  show "\<exists>ms'. runs ctx ms (concat (map fst rs)) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> length rs = length [] \<and> length vs = length []
              \<and> (\<forall>i < length []. res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (snd (rs ! i)) (tys ! i) (vs ! i))"
    using ev nm unfolding rs s' by (intro exI[of _ ms]) (cases fuel; auto)
qed

lemma terms_sim_Cons:
  assumes IH1: "term_sim k tm" and IH2: "terms_sim k tms"
  shows "terms_sim (Suc k) (tm # tms)"
proof (rule terms_simI)
  fix cg s rs s' fm and st :: "'w InterpState" and ms :: "'w MState" and tys vs
  assume low: "cg_mapM (lower_term cg) (tm # tms) s = Inr (rs, s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and tys: "list_all2 (\<lambda>tm ty. core_term_type (CG_TyEnv cg) NotGhost tm = Some ty) (tm # tms) tys"
    and sz: "\<forall>tm \<in> set (tm # tms). term_szok cg st tm"
    and ev: "interp_term_list d (Suc k) st (tm # tms) = Inr vs"
  from low obtain r1 s1 rs' where low1: "lower_term cg tm s = Inr (r1, s1)"
    and low2: "cg_mapM (lower_term cg) tms s1 = Inr (rs', s')" and rs: "rs = r1 # rs'"
    by (auto elim!: cg_bind_InrE)
  obtain S1 e1 where r1: "r1 = (S1, e1)" by (cases r1)
  from tys obtain ty1 tys' where tyseq: "tys = ty1 # tys'"
    and ty1: "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty1"
    and tys': "list_all2 (\<lambda>tm ty. core_term_type (CG_TyEnv cg) NotGhost tm = Some ty) tms tys'"
    by (auto simp: list_all2_Cons1)
  from ev obtain v1 vs' where ev1: "interp_term d k st tm = Inr v1"
    and ev2: "interp_term_list d k st tms = Inr vs'" and vs: "vs = v1 # vs'"
    by (auto split: sum.splits)
  from term_simD[OF IH1 low1[unfolded r1] fr nm ty1 _ ev1] sz obtain ms1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and res1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 ty1 v1"
    by auto
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  from terms_simD[OF IH2 low2 fr1 nm1 tys' _ ev2] sz obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs')) ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and nm2: "names_ok ms2 s'"
    and len1: "length rs' = length tms" and len2: "length vs' = length tms"
    and res2: "\<And>i. i < length tms \<Longrightarrow>
                 res_ok (FM_Foot fm \<union> new_blocks ms1 ms2) st ms2 (snd (rs' ! i)) (tys' ! i) (vs' ! i)"
    by auto
  let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
  have run: "runs ctx ms (concat (map fst rs)) ms2 MO_Normal"
    unfolding rs r1 using runs_append[OF run1 run2] by simp
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have res: "\<forall>i < length (tm # tms). res_ok ?F st ms2 (snd (rs ! i)) (tys ! i) (vs ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length (tm # tms)"
    show "res_ok ?F st ms2 (snd (rs ! i)) (tys ! i) (vs ! i)"
    proof (cases i)
      case 0
      then show ?thesis unfolding rs r1 tyseq vs using res_ok_later[OF fr ext1 ext2 res1] by simp
    next
      case (Suc j)
      with i have j: "j < length tms" by simp
      show ?thesis unfolding rs tyseq vs Suc using res_ok_shift[OF ext1 ext2 res2[OF j]] by simp
    qed
  qed
  show "\<exists>ms'. runs ctx ms (concat (map fst rs)) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> length rs = length (tm # tms) \<and> length vs = length (tm # tms)
              \<and> (\<forall>i < length (tm # tms). res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (snd (rs ! i)) (tys ! i) (vs ! i))"
    using run ext nm2 res len1 len2 unfolding rs vs by (intro exI[of _ ms2]) simp
qed

end

end
