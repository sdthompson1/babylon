theory SimTermCast
  imports SimTermProj SimPlaceCast
begin

(* ========================================================================== *)
(* The simulation of terms: casts *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

section \<open>Helpers: the Core side of a cast\<close>

(* An array cast of a value is one step of a path: cast_value and the
   LVPath_ArrayCast step of get_value_at_path agree. *)
lemma cast_value_step_get:
  assumes "cast_value (CoreTy_Array elemTy dims') v1 = Inr v"
  shows "step_get v1 (LVPath_ArrayCast dims') = Some v"
  using assms by (cases v1) (auto split: if_splits)

(* A cast to a type that is not scalar is an array cast: the only other
   casts are between numeric types, and a numeric runtime type is a finite
   integer type. *)
lemma cast_typed_not_scalar:
  assumes "core_term_type env NotGhost (CoreTm_Cast ty t) = Some ty'" and "scalar_ty ty = None"
  shows "is_array_type ty"
proof -
  from cast_typed[OF assms(1)] obtain fromTy where co: "cast_ok env fromTy ty"
    and rt: "is_runtime_type env ty" by blast
  from co show ?thesis
  proof (cases rule: cast_ok_cases)
    case Num
    from Num(2) rt obtain s b where "ty = CoreTy_FiniteInt s b" by (rule runtime_numeric_finite)
    with assms(2) show ?thesis by simp
  next
    case (Array elemTy dims dims')
    show ?thesis unfolding Array(2) by simp
  qed
qed

(* The operand of an array cast is evaluated in a place position. *)
lemma interp_cast_array:
  assumes "interp_term d (Suc k) st (CoreTm_Cast ty t) = Inr v" and "is_array_type ty"
  obtains v1 where "interp_term d k st t = Inr v1" and "cast_value ty v1 = Inr v"
  using assms by (auto simp: Let_def split: sum.splits)

(* The operand of any other cast is evaluated in a value position. *)
lemma interp_cast_scalar:
  assumes "interp_term d (Suc k) st (CoreTm_Cast ty t) = Inr v" and "\<not> is_array_type ty"
  obtains v1 where "value_position st (interp_term d k st t) = Inr v1" and "cast_value ty v1 = Inr v"
  using assms by (auto simp: Let_def split: sum.splits)


context codegen_sim
begin

section \<open>Helpers: the place of an array cast\<close>

(* The two unions of new blocks that occur when the statements of the cast
   run after the statements of the operand. *)
lemma new_blocks_foot_Un:
  fixes ms :: "'w MState"
  assumes "mext ms ms1" and "mext ms1 ms2"
  shows "(FM_Foot fm \<union> new_blocks ms ms1) \<union> new_blocks ms1 ms2 = FM_Foot fm \<union> new_blocks ms ms2"
    and "new_blocks ms ms1 \<union> new_blocks ms1 ms2 = new_blocks ms ms2"
proof -
  show e: "new_blocks ms ms1 \<union> new_blocks ms1 ms2 = new_blocks ms ms2"
    by (rule new_blocks_Un[OF mext_next[OF assms(1)] mext_next[OF assms(2)]])
  show "(FM_Foot fm \<union> new_blocks ms ms1) \<union> new_blocks ms1 ms2 = FM_Foot fm \<union> new_blocks ms ms2"
    unfolding Un_assoc e by (rule refl)
qed

(* The address step of an array cast (step_cast), with the value at the new
   place and the new place as a result. The value of the operand is at q1
   with respect to G; the statements of the cast keep the blocks of G, and
   the value of the cast is at the new place with respect to G and the new
   blocks. *)
lemma cast_place_ok:
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and cp: "cast_place cg (CoreTy_Array elemTy dims) (CoreTy_Array elemTy dims') p s = Inr ((S, p'), s')"
    and wk: "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims)" and sz: "szok st (CoreTy_Array elemTy dims)"
    and wk': "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims')" and sz': "szok st (CoreTy_Array elemTy dims')"
    and ev: "eval_expr enc ms p = Some (MV_Ptr q1)" and stb: "stable F ms p"
    and foot: "FM_Foot fm \<subseteq> F" and sub: "G \<subseteq> F" and below: "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and va: "val_at G ms q1 (ity st (CoreTy_Array elemTy dims)) v1"
    and sg: "step_get v1 (LVPath_ArrayCast dims') = Some v"
    and al: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
  obtains ms' q where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' p' = Some (MV_Ptr q)"
    and "stable (F \<union> new_blocks ms ms') ms' p'"
    and "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
           (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') q"
    and "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
         = Some (ity st (CoreTy_Array elemTy dims'))"
    and "val_at (G \<union> new_blocks ms ms') ms' q (ity st (CoreTy_Array elemTy dims')) v"
    and "place_ok (F \<union> new_blocks ms ms') st ms' p' (CoreTy_Array elemTy dims') v"
proof (rule step_cast[OF fr nm cp wk sz wk' sz' ev stb foot sub below va sg al])
  fix ms' q
  assume run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and ev': "eval_expr enc ms' p' = Some (MV_Ptr q)"
    and stb': "stable (F \<union> new_blocks ms ms') ms' p'"
    and stp: "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
           (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') q"
    and tp: "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
         = Some (ity st (CoreTy_Array elemTy dims'))"
  have kp: "keeps G ms ms'" by (rule mext_keeps[OF ext subset_trans[OF sub below]])
  have va1: "val_at (G \<union> new_blocks ms ms') ms' q1 (ity st (CoreTy_Array elemTy dims)) v1"
    by (rule val_at_mono[OF val_at_keeps[OF va kp]]) simp
  have sub': "G \<union> new_blocks ms ms' \<subseteq> F \<union> new_blocks ms ms'" using sub by blast
  note r = step_place_ok[OF ev' stb' stp tp va1 sg sub']
  show thesis by (rule that[OF run ext nm' ev' stb' stp tp r])
qed


section \<open>Casts\<close>

(* lower_term: a numeric cast of the value (cast_result gives ME_Cast), or an
   array cast of the place that lower_term gives for the operand
   (cast_place). *)
lemma term_sim_Cast:
  assumes IH: "term_sim k t"
  shows "term_sim (Suc k) (CoreTm_Cast ty t)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty' v
  assume low: "lower_term cg (CoreTm_Cast ty t) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Cast ty t) = Some ty'"
    and sz: "term_szok cg st (CoreTm_Cast ty t)"
    and ev: "interp_term d (Suc k) st (CoreTm_Cast ty t) = Inr v"
  note wf = fr_wf[OF fr]
  from cast_typed[OF ty] obtain fromTy where tyeq: "ty' = ty"
    and ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some fromTy"
    by blast
  from low ty1 obtain S1 e1 s1 S2 where low1: "lower_term cg t s = Inr ((S1, e1), s1)"
    and cr: "cast_result cg fromTy ty e1 s1 = Inr ((S2, e), s')" and S: "S = S1 @ S2"
    by (auto simp: lower_term.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  note sz1 = term_all_Cast[OF sz]
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty' v"
  proof (cases "scalar_ty ty")
    case (Some cty)
    \<comment> \<open>a numeric cast: the cast of the operand's value, no statements\<close>
    from cr Some have S2: "S2 = []" and e: "e = ME_Cast cty e1" and s': "s' = s1"
      by (simp_all add: cast_result_def)
    note cs = cast_typed_scalar[OF ty wf ty1 Some]
    from cs(3) obtain sg' b' where f: "fromTy = CoreTy_FiniteInt sg' b'" by blast
    have sc1: "scalar_ty fromTy = Some (CTy_Int sg' b')" unfolding f by simp
    have na: "\<not> is_array_type ty" using cs(2) by auto
    from interp_cast_scalar[OF ev na] obtain v1 where
      vp: "value_position st (interp_term d k st t) = Inr v1" and cv: "cast_value ty v1 = Inr v"
      by blast
    note ev1 = value_position_InrD[OF vp]
    from term_simD[OF IH low1 fr nm ty1 sz1 ev1] obtain ms' where
      run: "runs ctx ms S1 ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s1"
      and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e1 fromTy v1"
      by blast
    from res_ok_scalarD[OF r1 sc1] obtain mv1 where sv1: "scalar_val hmap v1 = Some mv1"
      and hty1: "val_has_ty mv1 (CTy_Int sg' b')"
      and e1v: "eval_expr enc ms' e1 = Some mv1"
      and st1: "stable (FM_Foot fm \<union> new_blocks ms ms') ms' e1"
      by blast
    from cast_sim_typed[OF ty Some sv1 cv] obtain mr where
      op: "MiniCSemantics.eval_cast cty mv1 = Some mr" and svr: "scalar_val hmap v = Some mr"
      and sc: "scalar_ty ty' = Some cty" and hty: "val_has_ty mr cty"
      by blast
    have r: "res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty' v"
      unfolding e
      by (rule res_ok_scalarI[OF sc svr hty _ stable_Cast[OF st1]]) (simp add: e1v op)
    have run': "runs ctx ms S ms' MO_Normal" using run unfolding S S2 by simp
    have nm'': "names_ok ms' s'" unfolding s' by (rule nm')
    show ?thesis using run' ext nm'' r by blast
  next
    case None
    \<comment> \<open>an array cast: the cast of the place of the operand\<close>
    have arr: "is_array_type ty" by (rule cast_typed_not_scalar[OF ty None])
    from array_cast_typed[OF ty ty1 arr] obtain ety dims dims' where
      f: "fromTy = CoreTy_Array ety dims" and c: "ty = CoreTy_Array ety dims'" and tyeq2: "ty' = ty"
      and co: "cast_ok (CG_TyEnv cg) (CoreTy_Array ety dims) (CoreTy_Array ety dims')"
      by blast
    from cr None have cp: "cast_place cg fromTy ty e1 s1 = Inr ((S2, e), s')"
      by (simp add: cast_result_def)
    from interp_cast_array[OF ev arr] obtain v1 where ev1: "interp_term d k st t = Inr v1"
      and cv: "cast_value ty v1 = Inr v"
      by blast
    have sg: "step_get v1 (LVPath_ArrayCast dims') = Some v"
      by (rule cast_value_step_get[OF cv[unfolded c]])
    from term_simD[OF IH low1 fr nm ty1 sz1 ev1] obtain ms1 where
      run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
      and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 fromTy v1"
      by blast
    let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
    have sc1: "scalar_ty fromTy = None" unfolding f by simp
    from res_ok_placeD[OF r1 sc1] obtain q1 where evp: "eval_expr enc ms1 e1 = Some (MV_Ptr q1)"
      and va: "val_at ?F ms1 q1 (ity st fromTy) v1" and stb: "stable ?F ms1 e1"
      by (rule place_okE)
    have wk1: "is_well_kinded (CG_TyEnv cg) (CoreTy_Array ety dims)"
      by (rule fr_type_wk[OF fr ty1, unfolded f])
    have wk2: "is_well_kinded (CG_TyEnv cg) (CoreTy_Array ety dims')"
      by (rule fr_type_wk[OF fr ty, unfolded tyeq c])
    have so1: "szok st (CoreTy_Array ety dims)" by (rule term_szok_type[OF sz1 ty1, unfolded f])
    have so2: "szok st (CoreTy_Array ety dims')" by (rule term_szok_type[OF sz ty, unfolded tyeq c])
    have foot: "FM_Foot fm \<subseteq> ?F" by simp
    have below: "?F \<subseteq> {..<MM_Next (MS_Mem ms1)}" by (rule foot_new_below[OF fr ext1])
    have "\<exists>ms2. runs ctx ms1 S2 ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
                \<and> place_ok (?F \<union> new_blocks ms1 ms2) st ms2 e (CoreTy_Array ety dims') v"
      by (rule cast_place_ok[OF fr1 nm1 cp[unfolded f c] wk1 so1 wk2 so2 evp stb foot subset_refl below
                                va[unfolded f] sg cast_ok_alloc_dims[OF co]])
         (intro exI conjI)
    then obtain ms2 where run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2"
      and nm2: "names_ok ms2 s'"
      and po: "place_ok (?F \<union> new_blocks ms1 ms2) st ms2 e (CoreTy_Array ety dims') v"
      by (elim exE conjE)
    note Feq = new_blocks_foot_Un(1)[OF ext1 ext2, of fm]
    have r: "res_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 e ty' v"
      unfolding tyeq c by (rule res_ok_placeI[OF po[unfolded Feq]]) simp
    have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
    have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
    show ?thesis using run ext nm2 r by blast
  qed
qed

(* lower_addr of an array cast: the cast of the place of the operand. (The
   place of a cast that is not an array cast is a temporary:
   SimTermAddr.thy.) *)
lemma place_sim_Cast_array:
  assumes arr: "is_array_type ty" and IH: "place_sim k t"
  shows "place_sim (Suc k) (CoreTm_Cast ty t)"
proof (rule place_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty' v
  assume low: "lower_addr cg (CoreTm_Cast ty t) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Cast ty t) = Some ty'"
    and sz: "term_szok cg st (CoreTm_Cast ty t)"
    and ev: "interp_term d (Suc k) st (CoreTm_Cast ty t) = Inr v"
  from cast_typed[OF ty] obtain fromTy where tyeq: "ty' = ty"
    and ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some fromTy"
    by blast
  from array_cast_typed[OF ty ty1 arr] obtain ety dims dims' where
    f: "fromTy = CoreTy_Array ety dims" and c: "ty = CoreTy_Array ety dims'" and tyeq2: "ty' = ty"
    and co: "cast_ok (CG_TyEnv cg) (CoreTy_Array ety dims) (CoreTy_Array ety dims')"
    by blast
  from low arr ty1 obtain S1 p s1 S2 where low1: "lower_addr cg t s = Inr ((S1, p), s1)"
    and cp: "cast_place cg fromTy ty p s1 = Inr ((S2, a), s')" and S: "S = S1 @ S2"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from interp_cast_array[OF ev arr] obtain v1 where ev1: "interp_term d k st t = Inr v1"
    and cv: "cast_value ty v1 = Inr v"
    by blast
  have sg: "step_get v1 (LVPath_ArrayCast dims') = Some v"
    by (rule cast_value_step_get[OF cv[unfolded c]])
  note sz1 = term_all_Cast[OF sz]
  from place_simD[OF IH low1 fr nm ty1 sz1 ev1] obtain ms1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 p fromTy v1"
    and own: "\<not> is_lvalue t \<Longrightarrow>
           \<exists>q. eval_expr enc ms1 p = Some (MV_Ptr q)
               \<and> val_at (new_blocks ms ms1) ms1 q (ity st fromTy) v1"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  from place_ok_own[OF po own] obtain G q1 where G: "G \<subseteq> ?F" and evp: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
    and stb: "stable ?F ms1 p" and va: "val_at G ms1 q1 (ity st fromTy) v1"
    and Gown: "\<not> is_lvalue t \<Longrightarrow> G = new_blocks ms ms1"
    by blast
  have wk1: "is_well_kinded (CG_TyEnv cg) (CoreTy_Array ety dims)"
    by (rule fr_type_wk[OF fr ty1, unfolded f])
  have wk2: "is_well_kinded (CG_TyEnv cg) (CoreTy_Array ety dims')"
    by (rule fr_type_wk[OF fr ty, unfolded tyeq c])
  have so1: "szok st (CoreTy_Array ety dims)" by (rule term_szok_type[OF sz1 ty1, unfolded f])
  have so2: "szok st (CoreTy_Array ety dims')" by (rule term_szok_type[OF sz ty, unfolded tyeq c])
  have foot: "FM_Foot fm \<subseteq> ?F" by simp
  have below: "?F \<subseteq> {..<MM_Next (MS_Mem ms1)}" by (rule foot_new_below[OF fr ext1])
  have "\<exists>ms2 q. runs ctx ms1 S2 ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
              \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
              \<and> val_at (G \<union> new_blocks ms1 ms2) ms2 q (ity st (CoreTy_Array ety dims')) v
              \<and> place_ok (?F \<union> new_blocks ms1 ms2) st ms2 a (CoreTy_Array ety dims') v"
    by (rule cast_place_ok[OF fr1 nm1 cp[unfolded f c] wk1 so1 wk2 so2 evp stb foot G below
                              va[unfolded f] sg cast_ok_alloc_dims[OF co]])
       (intro exI conjI)
  then obtain ms2 q where run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and nm2: "names_ok ms2 s'"
    and eva: "eval_expr enc ms2 a = Some (MV_Ptr q)"
    and va': "val_at (G \<union> new_blocks ms1 ms2) ms2 q (ity st (CoreTy_Array ety dims')) v"
    and po': "place_ok (?F \<union> new_blocks ms1 ms2) st ms2 a (CoreTy_Array ety dims') v"
    by (elim exE conjE)
  note Feq1 = new_blocks_foot_Un(1)[OF ext1 ext2, of fm] and Feq2 = new_blocks_foot_Un(2)[OF ext1 ext2]
  have po'': "place_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 a ty' v"
    unfolding tyeq c by (rule po'[unfolded Feq1])
  have own': "\<not> is_lvalue (CoreTm_Cast ty t) \<longrightarrow>
        (\<exists>q. eval_expr enc ms2 a = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms2) ms2 q (ity st ty') v)"
  proof
    assume "\<not> is_lvalue (CoreTm_Cast ty t)"
    with arr have nl: "\<not> is_lvalue t" by simp
    have va'': "val_at (new_blocks ms ms2) ms2 q (ity st (CoreTy_Array ety dims')) v"
      by (rule va'[unfolded Gown[OF nl] Feq2])
    show "\<exists>q. eval_expr enc ms2 a = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms2) ms2 q (ity st ty') v"
      unfolding tyeq c using eva va'' by blast
  qed
  have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty' v
              \<and> (\<not> is_lvalue (CoreTm_Cast ty t) \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty') v))"
    using run ext nm2 po'' own' by blast
qed

(* The location of an array cast of an lvalue: one more step of the path. *)
lemma lvalue_sim_Cast:
  assumes IH: "lvalue_sim k t"
  shows "lvalue_sim (Suc k) (CoreTm_Cast ty t)"
proof (rule lvalue_simI)
  fix cg s S a s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty' w adr path v
  assume low: "lower_addr cg (CoreTm_Cast ty t) s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Cast ty t) = Some ty'"
    and sz: "term_szok cg st (CoreTm_Cast ty t)"
    and lv: "interp_lvalue d (Suc k) w st (CoreTm_Cast ty t) = Inr (adr, path)"
    and gp: "get_value_at_path (IS_Store st ! adr) path = Inr v"
  from lv obtain ety0 dims0 path1 where c0: "ty = CoreTy_Array ety0 dims0"
    and lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
    and path0: "path = path1 @ [LVPath_ArrayCast dims0]"
    by (auto split: sum.splits CoreType.splits)
  have arr: "is_array_type ty" unfolding c0 by simp
  from cast_typed[OF ty] obtain fromTy where tyeq: "ty' = ty"
    and ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some fromTy"
    by blast
  from array_cast_typed[OF ty ty1 arr] obtain ety dims dims' where
    f: "fromTy = CoreTy_Array ety dims" and c: "ty = CoreTy_Array ety dims'" and tyeq2: "ty' = ty"
    and co: "cast_ok (CG_TyEnv cg) (CoreTy_Array ety dims) (CoreTy_Array ety dims')"
    by blast
  have path: "path = path1 @ [LVPath_ArrayCast dims']" using path0 c c0 by simp
  from low arr ty1 obtain S1 p s1 S2 where low1: "lower_addr cg t s = Inr ((S1, p), s1)"
    and cp: "cast_place cg fromTy ty p s1 = Inr ((S2, a), s')" and S: "S = S1 @ S2"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from gp[unfolded path get_value_at_path_snoc] obtain v1 where
    gp1: "get_value_at_path (IS_Store st ! adr) path1 = Inr v1"
    and sg: "step_get v1 (LVPath_ArrayCast dims') = Some v"
    by blast
  note sz1 = term_all_Cast[OF sz]
  let ?T = "FM_Typing fm ! adr" and ?R = "region_ptr (FM_Regions fm ! adr)"
  from lvalue_simD[OF IH low1 fr nm ty1 sz1 lv1 gp1] obtain ms1 q1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and adr: "adr < length (IS_Store st)"
    and stb: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
    and evp: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
    and pl: "place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) ?T ?R path1 q1"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have va: "val_at ?F ms1 q1 (ity st fromTy) v1"
    by (rule lvalue_base_val[OF fr1 ty1 lv1 gp1 _ pl]) simp
  have wk1: "is_well_kinded (CG_TyEnv cg) (CoreTy_Array ety dims)"
    by (rule fr_type_wk[OF fr ty1, unfolded f])
  have wk2: "is_well_kinded (CG_TyEnv cg) (CoreTy_Array ety dims')"
    by (rule fr_type_wk[OF fr ty, unfolded tyeq c])
  have so1: "szok st (CoreTy_Array ety dims)" by (rule term_szok_type[OF sz1 ty1, unfolded f])
  have so2: "szok st (CoreTy_Array ety dims')" by (rule term_szok_type[OF sz ty, unfolded tyeq c])
  have foot: "FM_Foot fm \<subseteq> ?F" by simp
  have below: "?F \<subseteq> {..<MM_Next (MS_Mem ms1)}" by (rule foot_new_below[OF fr ext1])
  have "\<exists>ms2 q. runs ctx ms1 S2 ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
              \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
              \<and> stable (?F \<union> new_blocks ms1 ms2) ms2 a
              \<and> step_place (?F \<union> new_blocks ms1 ms2) genv enc (MS_Mem ms2)
                   (ity st (CoreTy_Array ety dims)) q1 (LVPath_ArrayCast dims') q
              \<and> type_at_path genv (ity st (CoreTy_Array ety dims)) [LVPath_ArrayCast dims']
                 = Some (ity st (CoreTy_Array ety dims'))"
    by (rule cast_place_ok[OF fr1 nm1 cp[unfolded f c] wk1 so1 wk2 so2 evp stb foot subset_refl below
                              va[unfolded f] sg cast_ok_alloc_dims[OF co]])
       (intro exI conjI)
  then obtain ms2 q where run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and nm2: "names_ok ms2 s'"
    and eva: "eval_expr enc ms2 a = Some (MV_Ptr q)"
    and stb': "stable (?F \<union> new_blocks ms1 ms2) ms2 a"
    and stp: "step_place (?F \<union> new_blocks ms1 ms2) genv enc (MS_Mem ms2)
                (ity st (CoreTy_Array ety dims)) q1 (LVPath_ArrayCast dims') q"
    and tp: "type_at_path genv (ity st (CoreTy_Array ety dims)) [LVPath_ArrayCast dims']
             = Some (ity st (CoreTy_Array ety dims'))"
    by (elim exE conjE)
  note Feq = new_blocks_foot_Un(1)[OF ext1 ext2, of fm]
  let ?F2 = "FM_Foot fm \<union> new_blocks ms ms2"
  have stb'': "stable ?F2 ms2 a" by (rule stb'[unfolded Feq])
  have pl1: "place_of ?F2 genv enc (MS_Mem ms2) ?T ?R path1 q1"
    by (rule place_of_later[OF fr ext1 ext2 pl])
  have tp1: "type_at_path genv ?T path1 = Some (ity st (CoreTy_Array ety dims))"
    by (rule fr_lvalue_typed(2)[OF fr ty1[unfolded f] lv1])
  have pl': "place_of ?F2 genv enc (MS_Mem ms2) ?T ?R path q"
    unfolding path by (rule place_of_step(1)[OF pl1 tp1 stp[unfolded Feq] tp])
  have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  show "\<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> adr < length (IS_Store st)
              \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
              \<and> eval_expr enc ms' a = Some (MV_Ptr q)
              \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms')
                    (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q"
    using run ext nm2 adr stb'' eva pl' by blast
qed

end

end
