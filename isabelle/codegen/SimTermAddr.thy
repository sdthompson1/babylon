theory SimTermAddr
  imports SimTerm1 SimTermVar SimTermProj SimTermCast SimTermCtl SimTermMatch SimTermLet SimTermCall SimTermAgg SimTermArr
begin

(* ========================================================================== *)
(* The simulation of terms: the places of terms that are not lvalue-shaped    *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

(* lower_addr of a term that is not a variable, a projection or an array
   cast gives either the result of lower_term, when that is a place in
   storage of the term's own (an array literal, a constructor, a record, and
   the aggregate results of a call, a Match, a Sizeof and a Default), or
   the address of a temporary into which the result is stored. This theory
   proves the place claim for these forms from the term claim at the same
   fuel, and the claims that are vacuous: the ghost forms, the lvalue claim
   of a term that is not lvalue-shaped, and every claim at fuel 0. *)

context codegen_sim
begin

section \<open>Fuel 0 and the ghost forms\<close>

lemma term_sim_0: "term_sim 0 tm"
  by (rule term_simI) simp

lemma terms_sim_0: "terms_sim 0 tms"
  by (rule terms_simI) simp

lemma place_sim_0: "place_sim 0 tm"
  by (rule place_simI) simp

lemma lvalue_sim_0: "lvalue_sim 0 tm"
  by (rule lvalue_simI) simp

lemma term_sim_Quantifier: "term_sim fuel (CoreTm_Quantifier q x ty t)"
  by (rule term_simI) (simp add: cg_fail_def)

lemma term_sim_Allocated: "term_sim fuel (CoreTm_Allocated t)"
  by (rule term_simI) (simp add: cg_fail_def)

lemma place_sim_Quantifier: "place_sim fuel (CoreTm_Quantifier q x ty t)"
  by (rule place_simI) (simp add: cg_fail_def)

lemma place_sim_Allocated: "place_sim fuel (CoreTm_Allocated t)"
  by (rule place_simI) (simp add: cg_fail_def)

(* interp_lvalue is a TypeError on a term that is not lvalue-shaped. *)
lemma lvalue_sim_other:
  assumes "\<not> lvalue_shape tm"
  shows "lvalue_sim fuel tm"
proof (rule lvalue_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty w adr path v
  assume "interp_lvalue d fuel w st tm = Inr (adr, path)"
  with assms have False by (cases fuel; cases tm) simp_all
  then show "\<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> adr < length (IS_Store st)
              \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
              \<and> eval_expr enc ms' a = Some (MV_Ptr q)
              \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms')
                    (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q" ..
qed


section \<open>A value in a temporary\<close>

(* The common step. After the statements of a term have run, its result is
   stored in a fresh temporary, whose address is the place. The temporary
   is a new block; when the value reaches no block, the place is storage of
   the term's own. *)
lemma place_temp:
  fixes st :: "'w InterpState" and ms ms1 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e ty v"
    and tf: "temp_for cg hint ty s1 = Inr ((tmp, decl), s')"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and vt: "value_has_type genv v (ity st ty)"
    and nr: "\<And>mem bs. rep_val genv enc hmap mem (ity st ty) v bs
               \<Longrightarrow> reach_blocks genv enc mem (ity st ty) v bs = {}"
  shows "\<exists>ms'. runs ctx ms (S1 @ [decl, temp_store cg ty tmp e]) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (ME_AddrOf tmp) ty v
              \<and> (\<exists>q. eval_expr enc ms' (ME_AddrOf tmp) = Some (MV_Ptr q)
                     \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v)"
proof -
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  let ?b = "MM_Next (MS_Mem ms1)"
  let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1"
  from temp_for_decl[OF fr1 nm1 tf wk szk] obtain ms2 where
    run2: "runs ctx ms1 [decl] ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and nx2: "MM_Next (MS_Mem ms2) = Suc ?b" and tv: "temp_var st ms2 ty tmp ?b"
    by blast
  have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr1 ext2])
  have r2: "res_ok ?F1 st ms2 e ty v" by (rule res_ok_keeps[OF r1 later_keeps[OF fr ext1 ext2]])
  have bF: "?b \<notin> ?F1" using fr_foot_below[OF fr] mext_next[OF ext1] by (auto simp: new_blocks_def)
  show ?thesis
  proof (rule runs_temp_store[OF fr2 wk szk tv r2 vt bF])
    fix m'
    let ?ms3 = "ms2 \<lparr> MS_Mem := m' \<rparr>"
    assume run3: "runs1 ctx ms2 (temp_store cg ty tmp e) ?ms3 MO_Normal"
      and mx: "\<And>n. n \<le> ?b \<Longrightarrow> mextw n ms2 ?ms3"
      and ev: "eval_expr enc ?ms3 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr ?b 0))"
      and stb: "\<And>G. stable G ?ms3 (ME_AddrOf tmp)"
      and va: "val_at (insert ?b ?F1) ?ms3 (MP_Addr ?b 0) (ity st ty) v"
      and own: "(\<And>mem bs. rep_val genv enc hmap mem (ity st ty) v bs
                   \<Longrightarrow> reach_blocks genv enc mem (ity st ty) v bs = {})
                \<Longrightarrow> val_at {?b} ?ms3 (MP_Addr ?b 0) (ity st ty) v"
    have ext3: "mext ms ?ms3"
    proof -
      have a: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
      have b: "mextw (MM_Next (MS_Mem ms)) ms2 ?ms3" by (rule mx[OF mext_next[OF ext1]])
      show ?thesis by (rule mextw_trans'[OF a b])
    qed
    have nm3: "names_ok ?ms3 s'" by (rule names_ok_cong[OF nm2]) simp
    have run: "runs ctx ms (S1 @ [decl, temp_store cg ty tmp e]) ?ms3 MO_Normal"
      using runs_append[OF run1 runs_append[OF run2 runs_single[OF run3]]] by simp
    have nx3: "Suc ?b \<le> MM_Next (MS_Mem ?ms3)" using mextw_next[OF mx[OF le_refl]] nx2 by simp
    have sub: "insert ?b ?F1 \<subseteq> FM_Foot fm \<union> new_blocks ms ?ms3"
      using mext_next[OF ext1] nx3 by (auto simp: new_blocks_def)
    have sub': "{?b} \<subseteq> new_blocks ms ?ms3"
      using mext_next[OF ext1] nx3 by (auto simp: new_blocks_def)
    have po: "place_ok (FM_Foot fm \<union> new_blocks ms ?ms3) st ?ms3 (ME_AddrOf tmp) ty v"
      by (rule place_okI[OF ev val_at_mono[OF va sub] stb])
    have ownv: "val_at (new_blocks ms ?ms3) ?ms3 (MP_Addr ?b 0) (ity st ty) v"
      by (rule val_at_mono[OF own[OF nr] sub'])
    show ?thesis using run ext3 nm3 po ev ownv by blast
  qed
qed

(* The same from the term claim. *)
lemma place_sim_temp:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes T: "term_sim fuel tm"
    and low1: "lower_term cg tm s = Inr ((S1, e), s1)"
    and tf: "temp_for cg hint ty s1 = Inr ((tmp, decl), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty" and sz: "term_szok cg st tm"
    and ev: "interp_term d fuel st tm = Inr v"
    and nr: "\<And>mem bs. rep_val genv enc hmap mem (ity st ty) v bs
               \<Longrightarrow> reach_blocks genv enc mem (ity st ty) v bs = {}"
  shows "\<exists>ms'. runs ctx ms (S1 @ [decl, temp_store cg ty tmp e]) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (ME_AddrOf tmp) ty v
              \<and> (\<exists>q. eval_expr enc ms' (ME_AddrOf tmp) = Some (MV_Ptr q)
                     \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v)"
proof -
  from term_simD[OF T low1 fr nm ty sz ev] obtain ms1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e ty v"
    by blast
  have wk: "is_well_kinded (CG_TyEnv cg) ty" by (rule fr_type_wk[OF fr ty])
  from term_all_type[OF sz] ty have szk: "szok st ty" by auto
  have vt: "value_has_type genv v (ity st ty)" by (rule fr_term_typed(1)[OF fr ty ev])
  show ?thesis by (rule place_temp[OF fr run1 ext1 nm1 r1 tf wk szk vt nr])
qed

(* A scalar value reaches no block, and a scalar temporary is assigned. *)
lemma scalar_no_reach:
  fixes st :: "'w InterpState"
  assumes "scalar_ty ty = Some cty" and "rep_val genv enc hmap mem (ity st ty) v bs"
  shows "reach_blocks genv enc mem (ity st ty) v bs = {}"
  using assms(2) unfolding scalar_ty_ity[OF assms(1)] by (rule reach_blocks_scalar[OF assms(1)])

lemma temp_store_scalar: "scalar_ty ty = Some cty \<Longrightarrow> temp_store cg ty tmp e = MS_Assign tmp e"
  by (simp add: temp_store_def)

(* The place claim of a term whose value is scalar and is assigned to a
   temporary. *)
lemma place_sim_scalar:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes T: "term_sim fuel tm"
    and low1: "lower_term cg tm s = Inr ((S1, e), s1)"
    and tf: "temp_for cg hint ty s1 = Inr ((tmp, decl), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty" and sz: "term_szok cg st tm"
    and ev: "interp_term d fuel st tm = Inr v"
    and sc: "scalar_ty ty = Some cty"
  shows "\<exists>ms'. runs ctx ms (S1 @ [decl, MS_Assign tmp e]) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (ME_AddrOf tmp) ty v
              \<and> (\<not> is_lvalue tm \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' (ME_AddrOf tmp) = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
  using place_sim_temp[OF T low1 tf fr nm ty sz ev scalar_no_reach[OF sc]]
  unfolding temp_store_scalar[OF sc] by blast

lemma place_sim_LitBool: "place_sim fuel (CoreTm_LitBool b)"
proof (rule place_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_addr cg (CoreTm_LitBool b) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_LitBool b) = Some ty"
    and sz: "term_szok cg st (CoreTm_LitBool b)"
    and ev: "interp_term d fuel st (CoreTm_LitBool b) = Inr v"
  from ty have tyB: "ty = CoreTy_Bool" by simp
  from low have "\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_LitBool b) s = Inr ((S1, e), s1)
        \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
        \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp"
    unfolding tyB
    by (auto simp: lower_addr.simps simp del: lower_term.simps elim!: cg_bind_InrE split: prod.splits)
  then obtain S1 e s1 tmp decl where low1: "lower_term cg (CoreTm_LitBool b) s = Inr ((S1, e), s1)"
    and tf: "temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')"
    and S: "S = S1 @ [decl, MS_Assign tmp e]" and a: "a = ME_AddrOf tmp"
    by blast
  have sc: "scalar_ty ty = Some CTy_U8" unfolding tyB by simp
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue (CoreTm_LitBool b) \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    unfolding S a by (rule place_sim_scalar[OF term_sim_LitBool low1 tf fr nm ty sz ev sc])
qed

(* The place claim of a term of scalar type whose value lower_addr assigns
   to a temporary: from the shape of the equation and the term claim. *)
lemma place_sim_assign:
  assumes T: "term_sim fuel tm"
    and form: "\<And>cg s S a s' ty. lower_addr cg tm s = Inr ((S, a), s')
          \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost tm = Some ty
          \<Longrightarrow> \<exists>S1 e s1 tmp decl. lower_term cg tm s = Inr ((S1, e), s1)
                 \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                 \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp"
    and scal: "\<And>(cg :: CGEnv) ty. tyenv_well_formed (CG_TyEnv cg)
          \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost tm = Some ty \<Longrightarrow> is_scalar ty"
  shows "place_sim fuel tm"
proof (rule place_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_addr cg tm s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty"
    and sz: "term_szok cg st tm"
    and ev: "interp_term d fuel st tm = Inr v"
  from form[OF low ty] obtain S1 e s1 tmp decl where low1: "lower_term cg tm s = Inr ((S1, e), s1)"
    and tf: "temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')"
    and S: "S = S1 @ [decl, MS_Assign tmp e]" and a: "a = ME_AddrOf tmp"
    by blast
  from scal[OF fr_wf[OF fr] ty] obtain cty where sc: "scalar_ty ty = Some cty" by auto
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue tm \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    unfolding S a by (rule place_sim_scalar[OF T low1 tf fr nm ty sz ev sc])
qed

lemma place_sim_LitInt: "place_sim fuel (CoreTm_LitInt i)"
proof (rule place_sim_assign[OF term_sim_LitInt])
  fix cg s S a s' ty
  assume "lower_addr cg (CoreTm_LitInt i) s = Inr ((S, a), s')"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_LitInt i) = Some ty"
  then show "\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_LitInt i) s = Inr ((S1, e), s1)
                 \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                 \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp"
    by (auto simp: lower_addr.simps ty_of_Inr simp del: lower_term.simps core_term_type.simps
             elim!: cg_bind_InrE split: prod.splits)
next
  fix cg ty
  assume "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_LitInt i) = Some ty"
  then show "is_scalar ty" by (auto split: option.splits)
qed

lemma place_sim_Unop:
  assumes "term_sim fuel (CoreTm_Unop op t)"
  shows "place_sim fuel (CoreTm_Unop op t)"
proof (rule place_sim_assign[OF assms])
  fix cg s S a s' ty
  assume "lower_addr cg (CoreTm_Unop op t) s = Inr ((S, a), s')"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Unop op t) = Some ty"
  then show "\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_Unop op t) s = Inr ((S1, e), s1)
                 \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                 \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp"
    by (auto simp: lower_addr.simps ty_of_Inr simp del: lower_term.simps core_term_type.simps
             elim!: cg_bind_InrE split: prod.splits)
next
  fix cg ty
  assume wf: "tyenv_well_formed (CG_TyEnv cg)"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Unop op t) = Some ty"
  from unop_typed[OF ty wf] obtain tyt where ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some tyt"
    by blast
  from unop_typed_scalar(2)[OF ty wf ty1] show "is_scalar ty" by auto
qed

lemma place_sim_Binop:
  assumes "term_sim fuel (CoreTm_Binop op t1 t2)"
  shows "place_sim fuel (CoreTm_Binop op t1 t2)"
proof (rule place_sim_assign[OF assms])
  fix cg s S a s' ty
  assume "lower_addr cg (CoreTm_Binop op t1 t2) s = Inr ((S, a), s')"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Binop op t1 t2) = Some ty"
  then show "\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_Binop op t1 t2) s = Inr ((S1, e), s1)
                 \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                 \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp"
    by (auto simp: lower_addr.simps ty_of_Inr simp del: lower_term.simps core_term_type.simps
             elim!: cg_bind_InrE split: prod.splits)
next
  fix cg ty
  assume wf: "tyenv_well_formed (CG_TyEnv cg)"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Binop op t1 t2) = Some ty"
  from binop_typed[OF ty wf] obtain tyL where ty1: "core_term_type (CG_TyEnv cg) NotGhost t1 = Some tyL"
    and ty2: "core_term_type (CG_TyEnv cg) NotGhost t2 = Some tyL"
    by blast
  from binop_typed_scalar(3)[OF ty wf ty1 ty2] show "is_scalar ty" by auto
qed

(* A cast that is not an array cast is a cast between finite integer types. *)
lemma cast_other_scalar:
  assumes "core_term_type env NotGhost (CoreTm_Cast ty t) = Some ty'" and "\<not> is_array_type ty"
  shows "is_scalar ty'"
proof -
  from cast_typed[OF assms(1)] obtain fromTy where eq: "ty' = ty"
    and co: "cast_ok env fromTy ty" and rt: "is_runtime_type env ty"
    by blast
  from co have "is_numeric_type ty"
  proof (cases rule: cast_ok_cases)
    case Num
    show ?thesis by (rule Num(2))
  next
    case (Array elemTy dims dims')
    with assms(2) show ?thesis by simp
  qed
  from this rt obtain sg b where "ty = CoreTy_FiniteInt sg b" by (rule runtime_numeric_finite)
  then show ?thesis unfolding eq by simp
qed

lemma place_sim_Cast_other:
  assumes na: "\<not> is_array_type ty" and T: "term_sim fuel (CoreTm_Cast ty t)"
  shows "place_sim fuel (CoreTm_Cast ty t)"
proof (rule place_sim_assign[OF T])
  fix cg s S a s' ty'
  assume low: "lower_addr cg (CoreTm_Cast ty t) s = Inr ((S, a), s')"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Cast ty t) = Some ty'"
  from cast_other_scalar[OF ty na] obtain cty where sc: "scalar_ty ty' = Some cty" by auto
  from low ty na have "\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_Cast ty t) s = Inr ((S1, e), s1)
                 \<and> temp_for cg ''tmp'' ty' s1 = Inr ((tmp, decl), s')
                 \<and> S = S1 @ [decl, temp_store cg ty' tmp e] \<and> a = ME_AddrOf tmp"
    by (auto simp: lower_addr.simps ty_of_Inr simp del: lower_term.simps core_term_type.simps
             elim!: cg_bind_InrE split: prod.splits)
  then show "\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_Cast ty t) s = Inr ((S1, e), s1)
                 \<and> temp_for cg ''tmp'' ty' s1 = Inr ((tmp, decl), s')
                 \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp"
    unfolding temp_store_scalar[OF sc] .
next
  fix cg ty'
  assume "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Cast ty t) = Some ty'"
  then show "is_scalar ty'" by (rule cast_other_scalar[OF _ na])
qed

(* The result of a Let is copied, whatever its type: it is a value of its
   own, where lower_term gives the place of the body, which may be a
   variable. The body is in a value position, so the value is not allocated
   and the copy reaches no block. *)
lemma place_sim_Let:
  assumes T: "term_sim fuel (CoreTm_Let x t1 t2)"
  shows "place_sim fuel (CoreTm_Let x t1 t2)"
proof (rule place_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_addr cg (CoreTm_Let x t1 t2) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Let x t1 t2) = Some ty"
    and sz: "term_szok cg st (CoreTm_Let x t1 t2)"
    and ev: "interp_term d fuel st (CoreTm_Let x t1 t2) = Inr v"
  from low ty have "\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_Let x t1 t2) s = Inr ((S1, e), s1)
        \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
        \<and> S = S1 @ [decl, temp_store cg ty tmp e] \<and> a = ME_AddrOf tmp"
    by (auto simp: lower_addr.simps ty_of_Inr simp del: lower_term.simps core_term_type.simps
             elim!: cg_bind_InrE split: prod.splits)
  then obtain S1 e s1 tmp decl where low1: "lower_term cg (CoreTm_Let x t1 t2) s = Inr ((S1, e), s1)"
    and tf: "temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')"
    and S: "S = S1 @ [decl, temp_store cg ty tmp e]" and a: "a = ME_AddrOf tmp"
    by blast
  \<comment> \<open>the result passed the check of a value position, at a complete type\<close>
  from ty have cm: "is_complete_type ty"
    by (auto simp: Let_def split: option.splits if_splits)
  from ev obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
  from ev[unfolded fuel] obtain v1 where
    vp: "value_position (bind_const_local x v1 st) (interp_term d k (bind_const_local x v1 st) t2) = Inr v"
    by (auto split: sum.splits simp del: bind_const_local.simps)
  have vp': "value_position st (Inr v) = Inr v"
    using vp by (simp add: value_position_Inr_iff del: bind_const_local.simps)
  have vt: "value_has_type genv v (ity st ty)" by (rule fr_term_typed(1)[OF fr ty ev])
  have nr: "reach_blocks genv enc mem (ity st ty) v bs = {}"
    if "rep_val genv enc hmap mem (ity st ty) v bs" for mem bs
    by (rule value_position_reach(2)[OF fr vp' vt cm that])
  from place_sim_temp[OF T low1 tf fr nm ty sz ev nr]
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue (CoreTm_Let x t1 t2) \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    unfolding S a by blast
qed


section \<open>Terms that are their own place\<close>

(* lower_addr gives the result of lower_term, for a type that is not
   scalar, or assigns a scalar result to a temporary. *)
lemma place_sim_own:
  assumes T: "term_sim_own fuel tm"
    and form: "\<And>cg s S a s' ty. lower_addr cg tm s = Inr ((S, a), s')
          \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost tm = Some ty
          \<Longrightarrow> (is_scalar ty \<and> (\<exists>S1 e s1 tmp decl. lower_term cg tm s = Inr ((S1, e), s1)
                   \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                   \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp))
              \<or> (scalar_ty ty = None \<and> lower_term cg tm s = Inr ((S, a), s'))"
  shows "place_sim fuel tm"
proof (rule place_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_addr cg tm s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty"
    and sz: "term_szok cg st tm"
    and ev: "interp_term d fuel st tm = Inr v"
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue tm \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
  proof (cases "scalar_ty ty")
    case (Some cty)
    with form[OF low ty] obtain S1 e s1 tmp decl where low1: "lower_term cg tm s = Inr ((S1, e), s1)"
      and tf: "temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')"
      and S: "S = S1 @ [decl, MS_Assign tmp e]" and a: "a = ME_AddrOf tmp"
      by auto
    show ?thesis unfolding S a
      by (rule place_sim_scalar[OF term_sim_own_term[OF T] low1 tf fr nm ty sz ev Some])
  next
    case None
    with form[OF low ty] have low1: "lower_term cg tm s = Inr ((S, a), s')" by auto
    from term_sim_ownD[OF T low1 fr nm ty sz ev] obtain ms' where
      run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
      and r: "res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v"
      and own: "scalar_ty ty = None \<Longrightarrow>
           \<exists>q. eval_expr enc ms' a = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v"
      by blast
    have po: "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v" by (rule res_ok_placeD[OF r None])
    show ?thesis using run ext nm' po own[OF None] by blast
  qed
qed

lemma place_sim_LitArray:
  assumes "term_sim_own fuel (CoreTm_LitArray ety tms)"
  shows "place_sim fuel (CoreTm_LitArray ety tms)"
proof (rule place_sim_own[OF assms])
  fix cg s S a s' ty
  assume low: "lower_addr cg (CoreTm_LitArray ety tms) s = Inr ((S, a), s')"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_LitArray ety tms) = Some ty"
  have "scalar_ty ty = None" unfolding lit_array_typed(1)[OF ty] by simp
  with low show "(is_scalar ty \<and> (\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_LitArray ety tms) s = Inr ((S1, e), s1)
                   \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                   \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp))
              \<or> (scalar_ty ty = None \<and> lower_term cg (CoreTm_LitArray ety tms) s = Inr ((S, a), s'))"
    by (simp add: lower_addr.simps del: lower_term.simps)
qed

lemma place_sim_VariantCtor:
  assumes "term_sim_own fuel (CoreTm_VariantCtor c tys t)"
  shows "place_sim fuel (CoreTm_VariantCtor c tys t)"
proof (rule place_sim_own[OF assms])
  fix cg s S a s' ty
  assume low: "lower_addr cg (CoreTm_VariantCtor c tys t) s = Inr ((S, a), s')"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_VariantCtor c tys t) = Some ty"
  have "scalar_ty ty = None" by (rule variant_ctor_typed[OF ty]) simp
  with low show "(is_scalar ty \<and> (\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_VariantCtor c tys t) s = Inr ((S1, e), s1)
                   \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                   \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp))
              \<or> (scalar_ty ty = None \<and> lower_term cg (CoreTm_VariantCtor c tys t) s = Inr ((S, a), s'))"
    by (simp add: lower_addr.simps del: lower_term.simps)
qed

lemma place_sim_Record:
  assumes "term_sim_own fuel (CoreTm_Record flds)"
  shows "place_sim fuel (CoreTm_Record flds)"
proof (rule place_sim_own[OF assms])
  fix cg s S a s' ty
  assume low: "lower_addr cg (CoreTm_Record flds) s = Inr ((S, a), s')"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Record flds) = Some ty"
  from ty have "scalar_ty ty = None" by (auto split: if_splits option.splits)
  with low show "(is_scalar ty \<and> (\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_Record flds) s = Inr ((S1, e), s1)
                   \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                   \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp))
              \<or> (scalar_ty ty = None \<and> lower_term cg (CoreTm_Record flds) s = Inr ((S, a), s'))"
    by (simp add: lower_addr.simps del: lower_term.simps)
qed

(* A scalar result goes into a temporary; an aggregate result is the place. *)
lemma place_sim_FunctionCall:
  assumes "term_sim_own fuel (CoreTm_FunctionCall f tys args)"
  shows "place_sim fuel (CoreTm_FunctionCall f tys args)"
proof (rule place_sim_own[OF assms])
  fix cg s S a s' ty
  assume "lower_addr cg (CoreTm_FunctionCall f tys args) s = Inr ((S, a), s')"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_FunctionCall f tys args) = Some ty"
  then show "(is_scalar ty \<and> (\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_FunctionCall f tys args) s = Inr ((S1, e), s1)
                   \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                   \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp))
              \<or> (scalar_ty ty = None \<and> lower_term cg (CoreTm_FunctionCall f tys args) s = Inr ((S, a), s'))"
    by (auto simp: lower_addr.simps ty_of_Inr cg_return_def simp del: lower_term.simps core_term_type.simps
             elim!: cg_bind_InrE split: prod.splits if_splits)
qed

lemma place_sim_Match:
  assumes "term_sim_own fuel (CoreTm_Match s arms)"
  shows "place_sim fuel (CoreTm_Match s arms)"
proof (rule place_sim_own[OF assms])
  fix cg s0 S a s' ty
  assume "lower_addr cg (CoreTm_Match s arms) s0 = Inr ((S, a), s')"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Match s arms) = Some ty"
  then show "(is_scalar ty \<and> (\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_Match s arms) s0 = Inr ((S1, e), s1)
                   \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                   \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp))
              \<or> (scalar_ty ty = None \<and> lower_term cg (CoreTm_Match s arms) s0 = Inr ((S, a), s'))"
    by (auto simp: lower_addr.simps ty_of_Inr cg_return_def simp del: lower_term.simps core_term_type.simps
             elim!: cg_bind_InrE split: prod.splits if_splits)
qed

lemma place_sim_Sizeof:
  assumes "term_sim_own fuel (CoreTm_Sizeof t)"
  shows "place_sim fuel (CoreTm_Sizeof t)"
proof (rule place_sim_own[OF assms])
  fix cg s S a s' ty
  assume "lower_addr cg (CoreTm_Sizeof t) s = Inr ((S, a), s')"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Sizeof t) = Some ty"
  then show "(is_scalar ty \<and> (\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_Sizeof t) s = Inr ((S1, e), s1)
                   \<and> temp_for cg ''tmp'' ty s1 = Inr ((tmp, decl), s')
                   \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp))
              \<or> (scalar_ty ty = None \<and> lower_term cg (CoreTm_Sizeof t) s = Inr ((S, a), s'))"
    by (auto simp: lower_addr.simps ty_of_Inr cg_return_def simp del: lower_term.simps core_term_type.simps
             elim!: cg_bind_InrE split: prod.splits if_splits)
qed

lemma place_sim_Default:
  assumes "term_sim_own fuel (CoreTm_Default ty)"
  shows "place_sim fuel (CoreTm_Default ty)"
proof (rule place_sim_own[OF assms])
  fix cg s S a s' ty'
  assume low: "lower_addr cg (CoreTm_Default ty) s = Inr ((S, a), s')"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Default ty) = Some ty'"
  from default_typed[OF ty] have eq: "ty' = ty" by simp
  from low show "(is_scalar ty' \<and> (\<exists>S1 e s1 tmp decl. lower_term cg (CoreTm_Default ty) s = Inr ((S1, e), s1)
                   \<and> temp_for cg ''tmp'' ty' s1 = Inr ((tmp, decl), s')
                   \<and> S = S1 @ [decl, MS_Assign tmp e] \<and> a = ME_AddrOf tmp))
              \<or> (scalar_ty ty' = None \<and> lower_term cg (CoreTm_Default ty) s = Inr ((S, a), s'))"
    unfolding eq
    by (auto simp: lower_addr.simps cg_return_def simp del: lower_term.simps
             elim!: cg_bind_InrE split: prod.splits if_splits)
qed

end

end
