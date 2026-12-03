theory SimStmtRefFreeze
  imports SimTermStep
begin

(* ========================================================================== *)
(* Stage 6b: freezing the lvalue of a lazy reference                          *)
(* (minic/DESIGN.md, sections 3.5 and 12)                                     *)
(* ========================================================================== *)

(* `ref x = lv`, when the reference is lazy, evaluates the indices of lv
   once into fresh variables and keeps the tree of the lvalue
   (freeze_lvalue); the address is computed again at every use
   (lazy_addr). After the statements the tree denotes the location of the
   lvalue (ll_at): the root of the base variable's location, with the path
   of the base followed by the path `rest` that the lvalue spells. And it
   does so in every later state in which the base variable's
   representation still denotes its location and the blocks that the
   statements allocated (the index variables) are unchanged: this is what
   the statement invariant needs of the new variable. *)


section \<open>Helpers: the generator\<close>

(* The lowering of a frozen array projection, taken apart: the base, the
   index terms, and one fresh variable per index. *)
lemma freeze_ArrayProj_InrE:
  assumes low: "freeze_lvalue cg (CoreTm_ArrayProj t idxs) s = Inr ((S, ll), s')"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_ArrayProj t idxs) = Some ty"
  obtains S1 ll1 s1 rs s2 vs where "freeze_lvalue cg t s = Inr ((S1, ll1), s1)"
    and "cg_mapM (lower_term cg) idxs s1 = Inr (rs, s2)"
    and "cg_mapM (\<lambda>e. cg_bind (fresh_name (CG_Fun cg) ''idx'')
                        (\<lambda>x. cg_return (x, [MS_DeclScalar x CTy_U64, MS_Assign x e])))
           (map snd rs) s2 = Inr (vs, s')"
    and "S = S1 @ concat (map fst rs) @ concat (map snd vs)" and "ll = LL_Index ll1 (map fst vs) ty"
proof -
  let ?vf = "\<lambda>e. cg_bind (fresh_name (CG_Fun cg) ''idx'') (\<lambda>x. cg_return (x, [MS_DeclScalar x CTy_U64, MS_Assign x e]))"
  have unf: "freeze_lvalue cg (CoreTm_ArrayProj t idxs) s =
      cg_bind (freeze_lvalue cg t) (\<lambda>(S, ll).
      cg_bind (cg_mapM (lower_term cg) idxs) (\<lambda>rs.
      cg_bind (cg_mapM ?vf (map snd rs)) (\<lambda>vs.
      cg_return (S @ concat (map fst rs) @ concat (map snd vs), LL_Index ll (map fst vs) ty)))) s"
    unfolding freeze_lvalue.simps by (simp add: cg_bind_def ty_of_Some[OF ty])
  from low[unfolded unf] obtain r1 s1 where fr': "freeze_lvalue cg t s = Inr (r1, s1)"
    and k1: "(\<lambda>(S, ll). cg_bind (cg_mapM (lower_term cg) idxs) (\<lambda>rs.
      cg_bind (cg_mapM ?vf (map snd rs)) (\<lambda>vs.
      cg_return (S @ concat (map fst rs) @ concat (map snd vs), LL_Index ll (map fst vs) ty)))) r1 s1 = Inr ((S, ll), s')"
    by (rule cg_bind_InrE)
  obtain S1 ll1 where r1: "r1 = (S1, ll1)" by (cases r1)
  have low1: "freeze_lvalue cg t s = Inr ((S1, ll1), s1)" using fr' r1 by simp
  from k1[unfolded r1 case_prod_conv] obtain rs s2 where low2: "cg_mapM (lower_term cg) idxs s1 = Inr (rs, s2)"
    and k2: "cg_bind (cg_mapM ?vf (map snd rs)) (\<lambda>vs.
      cg_return (S1 @ concat (map fst rs) @ concat (map snd vs), LL_Index ll1 (map fst vs) ty)) s2 = Inr ((S, ll), s')"
    by (rule cg_bind_InrE)
  from k2 obtain vs s3 where low3: "cg_mapM ?vf (map snd rs) s2 = Inr (vs, s3)"
    and k3: "cg_return (S1 @ concat (map fst rs) @ concat (map snd vs), LL_Index ll1 (map fst vs) ty) s3 = Inr ((S, ll), s')"
    by (rule cg_bind_InrE)
  from k3 have S: "S = S1 @ concat (map fst rs) @ concat (map snd vs)" and ll: "ll = LL_Index ll1 (map fst vs) ty"
    and s': "s' = s3"
    by (auto simp: cg_return_def)
  show thesis by (rule that[OF low1 low2 low3[folded s'] S ll])
qed

(* A frozen lvalue has a base variable that the generator knows and that is
   typed. *)
lemma freeze_base_var:
  "freeze_lvalue cg lv s = Inr (res, s') \<Longrightarrow> lvalue_base_name lv = Some y
   \<Longrightarrow> \<exists>rep sty. fmlookup (CG_Vars cg) y = Some rep
                 \<and> core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty"
proof (induction lv arbitrary: s res s' rule: lvalue_base_name.induct)
  case (1 x)
  then show ?case by (auto simp: freeze_lvalue.simps ty_of_Inr lookup_var_Inr elim!: cg_bind_InrE)
next
  case (2 t f)
  from "2.prems"(1) have "\<exists>s1 r1 s1'. freeze_lvalue cg t s1 = Inr (r1, s1')"
    by (auto simp: freeze_lvalue.simps elim!: cg_bind_InrE)
  then obtain s1 r1 s1' where "freeze_lvalue cg t s1 = Inr (r1, s1')" by blast
  from "2.IH"[OF this] "2.prems"(2) show ?case by simp
next
  case (3 t c)
  from "3.prems"(1) have "\<exists>s1 r1 s1'. freeze_lvalue cg t s1 = Inr (r1, s1')"
    by (auto simp: freeze_lvalue.simps elim!: cg_bind_InrE)
  then obtain s1 r1 s1' where "freeze_lvalue cg t s1 = Inr (r1, s1')" by blast
  from "3.IH"[OF this] "3.prems"(2) show ?case by simp
next
  case (4 t idxs)
  from "4.prems"(1) obtain a s0 where "cg_bind (freeze_lvalue cg t) a s0 = Inr (res, s')"
    unfolding freeze_lvalue.simps by (rule cg_bind_InrE)
  then obtain r1 s1' where "freeze_lvalue cg t s0 = Inr (r1, s1')" by (rule cg_bind_InrE)
  from "4.IH"[OF this] "4.prems"(2) show ?case by simp
next
  case (5 ty t)
  from "5.prems"(2) have arr: "is_array_type ty" and base1: "lvalue_base_name t = Some y"
    by (auto split: if_splits)
  from "5.prems"(1) arr have "\<exists>s1 r1 s1'. freeze_lvalue cg t s1 = Inr (r1, s1')"
    by (auto simp: freeze_lvalue.simps elim!: cg_bind_InrE)
  then obtain s1 r1 s1' where "freeze_lvalue cg t s1 = Inr (r1, s1')" by blast
  from "5.IH"[OF arr this base1] show ?case .
qed simp_all


context codegen_sim
begin

section \<open>Helpers: nodes and paths\<close>

lemma node_okI:
  fixes st :: "'w InterpState"
  assumes "type_at_path genv ty0 path = Some (ity st sty)" and "szok st sty"
  shows "node_ok (IS_TyArgs st) sty ty0 path"
  using assms unfolding node_ok_def szok_def asz_def by simp

(* One more step of the path that an lvalue spells: the value and the type
   at the longer path. *)
lemma path_step:
  assumes gv1: "get_value_at_path v0 rest1 = Inr v1" and sg: "step_get v1 stp = Some v"
    and tp1: "type_at_path env ty0 (p0 @ rest1) = Some ty1" and tps: "type_at_path env ty1 [stp] = Some ty'"
  shows "get_value_at_path v0 (rest1 @ [stp]) = Inr v"
    and "type_at_path env ty0 (p0 @ rest1 @ [stp]) = Some ty'"
    and "type_at_path env ty0 ((p0 @ rest1) @ [stp]) = Some ty'"
proof -
  show "get_value_at_path v0 (rest1 @ [stp]) = Inr v"
    unfolding get_value_at_path_snoc using gv1 sg by blast
  show a: "type_at_path env ty0 ((p0 @ rest1) @ [stp]) = Some ty'"
    unfolding TypeSoundnessHelpers1.type_at_path_append[OF tp1] by (rule tps)
  then show "type_at_path env ty0 (p0 @ rest1 @ [stp]) = Some ty'" by simp
qed

(* The nodes of a tree, one step after the node below. *)
lemma ll_at_FieldI:
  "ll_at fm' tyargs ms3 ll1 (r, ty0, p1) \<Longrightarrow> node_ok tyargs sty ty0 (p1 @ [LVPath_RecordProj f])
   \<Longrightarrow> ll_at fm' tyargs ms3 (LL_Field ll1 f sty) (r, ty0, p1 @ [LVPath_RecordProj f])"
  by simp

lemma ll_at_PayloadI:
  "ll_at fm' tyargs ms3 ll1 (r, ty0, p1) \<Longrightarrow> node_ok tyargs sty ty0 (p1 @ [LVPath_VariantProj c])
   \<Longrightarrow> ll_at fm' tyargs ms3 (LL_Payload ll1 c sty) (r, ty0, p1 @ [LVPath_VariantProj c])"
  by simp

lemma ll_at_IndexI:
  "ll_at fm' tyargs ms3 ll1 (r, ty0, p1)
   \<Longrightarrow> list_all2 (\<lambda>x i. var_holds (FM_Foot fm') ms3 x CTy_U64 (MV_U64 i)) xs idx
   \<Longrightarrow> node_ok tyargs sty ty0 (p1 @ [LVPath_ArrayProj idx])
   \<Longrightarrow> ll_type ll1 = CoreTy_Array sty dims
   \<Longrightarrow> ll_at fm' tyargs ms3 (LL_Index ll1 xs sty) (r, ty0, p1 @ [LVPath_ArrayProj idx])"
  by simp

lemma ll_at_CastI:
  "ll_at fm' tyargs ms3 ll1 (r, ty0, p1)
   \<Longrightarrow> node_ok tyargs (CoreTy_Array ety dims) ty0 (p1 @ [LVPath_ArrayCast dims])
   \<Longrightarrow> ll_type ll1 = CoreTy_Array ety dimsF
   \<Longrightarrow> ll_at fm' tyargs ms3 (LL_Cast ll1 (CoreTy_Array ety dims)) (r, ty0, p1 @ [LVPath_ArrayCast dims])"
  by simp


section \<open>The index variables\<close>

(* The declarations and assignments of the index variables run, after the
   statements of the index terms: every expression is stable on a set F of
   older blocks, so it keeps its value while the earlier variables are
   declared. Afterwards every variable holds its index, in a new block. *)
lemma idx_vars_run:
  fixes ms :: "'w MState"
  shows "cg_mapM (\<lambda>e. cg_bind (fresh_name fn ''idx'')
                        (\<lambda>x. cg_return (x, [MS_DeclScalar x CTy_U64, MS_Assign x e]))) es s = Inr (vs, s')
    \<Longrightarrow> names_ok ms s \<Longrightarrow> mem_wf (MS_Mem ms) \<Longrightarrow> F \<subseteq> {..<MM_Next (MS_Mem ms)}
    \<Longrightarrow> list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i) \<and> stable F ms e) es idx
    \<Longrightarrow> \<exists>ms'. runs ctx ms (concat (map snd vs)) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
           \<and> list_all2 (\<lambda>x i. var_holds (new_blocks ms ms') ms' x CTy_U64 (MV_U64 i)) (map fst vs) idx"
proof (induction es arbitrary: ms s vs idx)
  case Nil
  from Nil.prems(1) have vs: "vs = []" and s': "s' = s" by (simp_all add: cg_mapM.simps)
  from Nil.prems(5) have idx: "idx = []" by simp
  have run: "runs ctx ms (concat (map snd vs)) ms MO_Normal" unfolding vs by simp
  have ext: "mext ms ms" by simp
  have nm: "names_ok ms s'" unfolding s' by (rule Nil.prems(2))
  have vh: "list_all2 (\<lambda>x i. var_holds (new_blocks ms ms) ms x CTy_U64 (MV_U64 i)) (map fst vs) idx"
    unfolding vs idx by simp
  show ?case using run ext nm vh by blast
next
  case (Cons e es)
  let ?g = "\<lambda>e. cg_bind (fresh_name fn ''idx'') (\<lambda>x. cg_return (x, [MS_DeclScalar x CTy_U64, MS_Assign x e]))"
  note nm = Cons.prems(2) and wf = Cons.prems(3) and F = Cons.prems(4)
  from Cons.prems(1) obtain x s1 vs1 where fn: "fresh_name fn ''idx'' s = Inr (x, s1)"
    and rest: "cg_mapM ?g es s1 = Inr (vs1, s')"
    and vs: "vs = (x, [MS_DeclScalar x CTy_U64, MS_Assign x e]) # vs1"
    by (auto simp: cg_mapM.simps elim!: cg_bind_InrE)
  from Cons.prems(5) obtain i idx1 where idx: "idx = i # idx1"
    and ev: "eval_expr enc ms e = Some (MV_U64 i)" and stb: "stable F ms e"
    and es1: "list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i) \<and> stable F ms e) es idx1"
    by (auto simp: list_all2_Cons1)
  note fnr = fresh_name_Inr[OF fn]
  have fresh: "MiniCSemantics.lookup_var ms x = None" by (rule names_ok_fresh[OF nm fnr(1)])
  have ht: "val_has_ty (MV_U64 i) CTy_U64"
  proof -
    from eval_expr_has_ty[OF venc ev] obtain cty where "val_has_ty (MV_U64 i) cty" by blast
    then show ?thesis by (cases cty) simp_all
  qed
  let ?b = "MM_Next (MS_Mem ms)"
  from runs_decl_assign_enc[OF fresh wf ev ht] obtain ms1 where
    run1: "runs ctx ms [MS_DeclScalar x CTy_U64, MS_Assign x e] ms1 MO_Normal"
    and ext1: "mext ms ms1" and nx1: "MM_Next (MS_Mem ms1) = Suc ?b"
    and lk1: "MiniCSemantics.lookup_var ms1 x = Some (MVar_Scalar CTy_U64 ?b)"
    and oth1: "\<And>z. z \<noteq> x \<Longrightarrow> MiniCSemantics.lookup_var ms1 z = MiniCSemantics.lookup_var ms z"
    and ld1: "mem_load enc (MS_Mem ms1) CTy_U64 (MP_Addr ?b 0) = Some (MV_U64 i)"
    by blast
  have nm1: "names_ok ms1 s1" by (rule names_ok_new_var[OF nm fnr(2) oth1])
  have wf1: "mem_wf (MS_Mem ms1)" using ext1 wf unfolding mextw_def by blast
  have k1: "keeps F ms ms1" by (rule mext_keeps[OF ext1 F])
  have F1: "F \<subseteq> {..<MM_Next (MS_Mem ms1)}" using F nx1 by auto
  have es1': "list_all2 (\<lambda>e i. eval_expr enc ms1 e = Some (MV_U64 i) \<and> stable F ms1 e) es idx1"
  proof (rule list_all2_mono[OF es1])
    fix e' i' assume h: "eval_expr enc ms e' = Some (MV_U64 i') \<and> stable F ms e'"
    show "eval_expr enc ms1 e' = Some (MV_U64 i') \<and> stable F ms1 e'"
      using stable_keeps[OF conjunct2[OF h] k1] conjunct1[OF h] by simp
  qed
  have "\<exists>ms'. runs ctx ms1 (concat (map snd vs1)) ms' MO_Normal \<and> mext ms1 ms' \<and> names_ok ms' s'
           \<and> list_all2 (\<lambda>x i. var_holds (new_blocks ms1 ms') ms' x CTy_U64 (MV_U64 i)) (map fst vs1) idx1"
    by (rule Cons.IH[OF rest nm1 wf1 F1 es1'])
  then obtain ms' where run2: "runs ctx ms1 (concat (map snd vs1)) ms' MO_Normal"
    and ext2: "mext ms1 ms'" and nm2: "names_ok ms' s'"
    and vh2: "list_all2 (\<lambda>x i. var_holds (new_blocks ms1 ms') ms' x CTy_U64 (MV_U64 i)) (map fst vs1) idx1"
    by blast
  have vh1: "var_holds {?b} ms1 x CTy_U64 (MV_U64 i)" unfolding var_holds_def using lk1 ld1 by simp
  have k2: "keeps {?b} ms1 ms'" by (rule mext_keeps[OF ext2]) (simp add: nx1)
  have sub1: "{?b} \<subseteq> new_blocks ms ms'" using nx1 mext_next[OF ext2] by (auto simp: new_blocks_def)
  have vh: "var_holds (new_blocks ms ms') ms' x CTy_U64 (MV_U64 i)"
    by (rule var_holds_mono[OF var_holds_keeps[OF vh1 k2] sub1])
  have sub2: "new_blocks ms1 ms' \<subseteq> new_blocks ms ms'" using nx1 by (auto simp: new_blocks_def)
  have vhs: "list_all2 (\<lambda>x i. var_holds (new_blocks ms ms') ms' x CTy_U64 (MV_U64 i)) (map fst vs1) idx1"
    by (rule list_all2_mono[OF vh2]) (rule var_holds_mono[OF _ sub2])
  have run: "runs ctx ms (concat (map snd vs)) ms' MO_Normal"
    unfolding vs using runs_append[OF run1 run2] by simp
  have ext: "mext ms ms'" by (rule mext_trans[OF ext1 ext2])
  have vha: "list_all2 (\<lambda>x i. var_holds (new_blocks ms ms') ms' x CTy_U64 (MV_U64 i)) (map fst vs) idx"
    unfolding vs idx using vh vhs by simp
  show ?case using run ext nm2 vha by blast
qed

(* The index variables hold their indices in every state that keeps the
   blocks they are in. *)
lemma idx_vars_later:
  fixes ms' ms3 :: "'w MState"
  assumes vh: "list_all2 (\<lambda>x i. var_holds N ms' x CTy_U64 (MV_U64 i)) xs idx"
    and kp: "keeps N' ms' ms3" and N: "N \<subseteq> N'" and sub: "N' \<subseteq> F'"
  shows "list_all2 (\<lambda>x i. var_holds F' ms3 x CTy_U64 (MV_U64 i)) xs idx"
  by (rule list_all2_mono[OF vh])
     (rule var_holds_mono[OF var_holds_keeps[OF _ keeps_mono[OF kp N]] subset_trans[OF N sub]])


section \<open>What the frozen tree says\<close>

(* The path that the lvalue spells after its base variable y: whenever the
   lvalue resolves, it resolves to the cell of y, at the path of y followed
   by rest. *)
definition lv_spells :: "'w InterpState \<Rightarrow> string \<Rightarrow> nat \<Rightarrow> CoreTerm \<Rightarrow> LValuePath list \<Rightarrow> bool" where
  "lv_spells st y k lv rest \<longleftrightarrow>
     (\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
        (\<exists>p1. var_loc st y = Some (CL_Cell adr p1) \<and> path = p1 @ rest))"

(* The tree denotes the location (r, ty0, p0 @ rest) in every later state:
   one that has the variables of ms', agrees with it on the blocks
   allocated since ms, and in which the representation of the base variable
   denotes (r, ty0, p0). *)
definition ll_later :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> VarRep \<Rightarrow> LazyLv
    \<Rightarrow> Region \<Rightarrow> CoreType \<Rightarrow> LValuePath list \<Rightarrow> LValuePath list \<Rightarrow> bool" where
  "ll_later fm st ms ms' rep ll r ty0 p0 rest \<longleftrightarrow>
     (\<forall>fm' (ms3 :: 'w MState). FM_Foot fm \<union> new_blocks ms ms' \<subseteq> FM_Foot fm' \<longrightarrow> vars_le ms' ms3 \<longrightarrow>
        mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3) \<longrightarrow>
        rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0) \<longrightarrow>
        ll_at fm' (IS_TyArgs st) ms3 ll (r, ty0, p0 @ rest))"

lemma lv_spells_Var:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes "frame_rel cg fm st ms"
  shows "lv_spells st y k (CoreTm_Var y) []"
  unfolding lv_spells_def using frame_rel_lvalue_Var(1)[OF assms] by auto

lemma lv_spells_step:
  fixes st :: "'w InterpState"
  assumes sp: "lv_spells st y k t rest"
    and step: "\<And>w adr path. interp_lvalue d (Suc k) w st lv = Inr (adr, path)
               \<Longrightarrow> \<exists>path1. interp_lvalue d k w st t = Inr (adr, path1) \<and> path = path1 @ [stp]"
  shows "lv_spells st y (Suc k) lv (rest @ [stp])"
  unfolding lv_spells_def
proof (intro allI impI)
  fix w adr path assume lv: "interp_lvalue d (Suc k) w st lv = Inr (adr, path)"
  from step[OF lv] obtain path1 where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
    and path: "path = path1 @ [stp]" by blast
  from sp[unfolded lv_spells_def, rule_format, OF lv1] obtain p1 where
    vl: "var_loc st y = Some (CL_Cell adr p1)" and p: "path1 = p1 @ rest" by blast
  show "\<exists>p1. var_loc st y = Some (CL_Cell adr p1) \<and> path = p1 @ rest @ [stp]"
    using vl unfolding path p by simp
qed

(* The tree of a variable: the tree of a lazy reference itself, a base node
   otherwise. *)
lemma ll_later_base:
  fixes st :: "'w InterpState" and ms ms' :: "'w MState"
  assumes rk: "rep_kind_ok sty rep" and tp: "type_at_path genv ty0 p0 = Some (ity st sty)"
    and sz: "szok st sty"
    and ll: "ll = (case rep of VR_Lazy ll0 \<Rightarrow> ll0 | _ \<Rightarrow> LL_Base rep sty)"
  shows "ll_type ll = sty" and "ll_later fm st ms ms' rep ll r ty0 p0 []"
proof -
  show "ll_type ll = sty" unfolding ll using rk by (cases rep) simp_all
  show "ll_later fm st ms ms' rep ll r ty0 p0 []"
    unfolding ll_later_def
  proof (intro allI impI)
    fix fm' and ms3 :: "'w MState"
    assume ra: "rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0)"
    have nk: "node_ok (IS_TyArgs st) sty ty0 p0" by (rule node_okI[OF tp sz])
    show "ll_at fm' (IS_TyArgs st) ms3 ll (r, ty0, p0 @ [])"
      unfolding ll using ra nk by (cases rep) simp_all
  qed
qed

(* One more node, after more statements (from ms1 to ms'): the tree below
   denotes its location in the later state too. *)
lemma ll_later_step:
  fixes st :: "'w InterpState" and ms ms1 ms' :: "'w MState"
  assumes l1: "ll_later fm st ms ms1 rep ll1 r ty0 p0 rest1"
    and ext2: "mext ms1 ms'"
    and node: "\<And>fm' (ms3 :: 'w MState). FM_Foot fm \<union> new_blocks ms ms' \<subseteq> FM_Foot fm'
          \<Longrightarrow> keeps (new_blocks ms ms') ms' ms3
          \<Longrightarrow> ll_at fm' (IS_TyArgs st) ms3 ll1 (r, ty0, p0 @ rest1)
          \<Longrightarrow> ll_at fm' (IS_TyArgs st) ms3 ll (r, ty0, (p0 @ rest1) @ [stp])"
  shows "ll_later fm st ms ms' rep ll r ty0 p0 (rest1 @ [stp])"
  unfolding ll_later_def
proof (intro allI impI)
  fix fm' and ms3 :: "'w MState"
  assume sub: "FM_Foot fm \<union> new_blocks ms ms' \<subseteq> FM_Foot fm'" and vle: "vars_le ms' ms3"
    and agr: "mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)"
    and ra: "rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0)"
  have nb: "new_blocks ms ms1 \<subseteq> new_blocks ms ms'" using mext_next[OF ext2] by (auto simp: new_blocks_def)
  have sub1: "FM_Foot fm \<union> new_blocks ms ms1 \<subseteq> FM_Foot fm'" using sub nb by blast
  have vle1: "vars_le ms1 ms3" by (rule vars_le_trans[OF mextw_vars[OF ext2] vle])
  have below: "new_blocks ms ms1 \<subseteq> {..<MM_Next (MS_Mem ms1)}" by (auto simp: new_blocks_def)
  have agr1: "mem_agree (new_blocks ms ms1) (MS_Mem ms1) (MS_Mem ms3)"
    by (rule mem_agree_trans[OF keeps_agree[OF mext_keeps[OF ext2 below]] mem_agree_mono[OF agr nb]])
  have la1: "ll_at fm' (IS_TyArgs st) ms3 ll1 (r, ty0, p0 @ rest1)"
    using l1[unfolded ll_later_def, rule_format, OF sub1 vle1 agr1 ra] .
  have kp: "keeps (new_blocks ms ms') ms' ms3" unfolding keeps_def using vle agr by simp
  have "ll_at fm' (IS_TyArgs st) ms3 ll (r, ty0, (p0 @ rest1) @ [stp])" by (rule node[OF sub kp la1])
  then show "ll_at fm' (IS_TyArgs st) ms3 ll (r, ty0, p0 @ rest1 @ [stp])" by simp
qed


section \<open>Freezing an lvalue\<close>

(* By induction on the fuel, for a base variable y whose representation,
   location and type are known. *)
lemma freeze_at:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and tyy: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and tp0: "type_at_path genv ty0 p0 = Some (ity st sty0)"
    and rk: "rep_kind_ok sty0 rep"
  shows "\<forall>j \<le> k. \<forall>tms. terms_sim j tms \<Longrightarrow> freeze_lvalue cg lv s = Inr ((S, ll), s')
    \<Longrightarrow> names_ok ms s
    \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost lv = Some ty \<Longrightarrow> term_szok cg st lv
    \<Longrightarrow> interp_term d k st lv = Inr v \<Longrightarrow> lvalue_base_name lv = Some y
    \<Longrightarrow> \<exists>ms' v0 rest. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
          \<and> loc_value st loc = Inr v0
          \<and> get_value_at_path v0 rest = Inr v
          \<and> type_at_path genv ty0 (p0 @ rest) = Some (ity st ty)
          \<and> ll_type ll = ty
          \<and> lv_spells st y k lv rest
          \<and> ll_later fm st ms ms' rep ll r ty0 p0 rest"
proof (induction k arbitrary: lv s S ll s' ty v)
  case 0
  then show ?case by simp
next
  case (Suc k)
  note low = Suc.prems(2) and nm = Suc.prems(3) and ty = Suc.prems(4) and sz = Suc.prems(5)
    and ev = Suc.prems(6) and base = Suc.prems(7)
  have TS: "\<And>j tms. j \<le> k \<Longrightarrow> terms_sim j tms" using Suc.prems(1) by simp
  have TS': "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" using Suc.prems(1) by simp
  note IH = Suc.IH[OF TS']
  have tabs: "\<And>T path. type_at_path genv T path = type_at_path (CG_TyEnv cg) T path"
    by (rule type_at_path_cong_env[OF same_tablesD(2)[OF fr_tables[OF fr]]])
  show ?case
  proof (cases lv)
    case (CoreTm_Var x)
    from base have x: "x = y" unfolding CoreTm_Var by simp
    note lvx = CoreTm_Var[unfolded x]
    from ty tyy have tyeq: "ty = sty0" unfolding lvx by simp
    from low lk tyy have r0: "(case rep of VR_Lazy ll0 \<Rightarrow> cg_return ([], ll0)
                               | _ \<Rightarrow> cg_return ([], LL_Base rep sty0)) s = Inr ((S, ll), s')"
      unfolding lvx by (auto simp: freeze_lvalue.simps ty_of_Inr lookup_var_Inr elim!: cg_bind_InrE)
    have r1: "S = [] \<and> s' = s \<and> ll = (case rep of VR_Lazy ll0 \<Rightarrow> ll0 | _ \<Rightarrow> LL_Base rep sty0)"
      using r0 by (cases rep) simp_all
    then have S: "S = []" and s': "s' = s"
      and ll: "ll = (case rep of VR_Lazy ll0 \<Rightarrow> ll0 | _ \<Rightarrow> LL_Base rep sty0)" by simp_all
    from ev vl have lv0: "loc_value st loc = Inr v" unfolding lvx interp_term_Var_loc by simp
    have run: "runs ctx ms S ms MO_Normal" unfolding S by simp
    have ext: "mext ms ms" by simp
    have nm': "names_ok ms s'" unfolding s' by (rule nm)
    have gv: "get_value_at_path v [] = Inr v" by simp
    have tp: "type_at_path genv ty0 (p0 @ []) = Some (ity st ty)" unfolding tyeq using tp0 by simp
    have szy: "szok st sty0" by (rule term_szok_type[OF sz[unfolded lvx] tyy])
    have lt: "ll_type ll = ty" unfolding tyeq by (rule ll_later_base(1)[OF rk tp0 szy ll])
    have sp: "lv_spells st y (Suc k) lv []" unfolding lvx by (rule lv_spells_Var[OF fr])
    have lla: "ll_later fm st ms ms rep ll r ty0 p0 []" by (rule ll_later_base(2)[OF rk tp0 szy ll])
    show ?thesis using run ext nm' lv0 gv tp lt sp lla by blast
  next
    case (CoreTm_RecordProj t f)
    note ty' = ty[unfolded CoreTm_RecordProj] and ev' = ev[unfolded CoreTm_RecordProj]
      and sz' = sz[unfolded CoreTm_RecordProj] and low' = low[unfolded CoreTm_RecordProj]
    let ?stp = "LVPath_RecordProj f"
    from record_proj_typed[OF ty'] obtain flds where
      ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Record flds)"
      and mo: "map_of flds f = Some ty" by blast
    from low' ty' obtain ll1 where low1: "freeze_lvalue cg t s = Inr ((S, ll1), s')"
      and ll: "ll = LL_Field ll1 f ty"
      by (auto simp: freeze_lvalue.simps ty_of_Inr cg_return_def elim!: cg_bind_InrE)
    from ev' obtain vflds where ev1: "interp_term d k st t = Inr (CV_Record vflds)"
      and mv: "map_of vflds f = Some v"
      by (auto split: sum.splits CoreValue.splits option.splits)
    have sg: "step_get (CV_Record vflds) ?stp = Some v" using mv by simp
    have base1: "lvalue_base_name t = Some y" using base unfolding CoreTm_RecordProj by simp
    note sz1 = term_all_RecordProj[OF sz']
    from IH[OF low1 nm ty1 sz1 ev1 base1] obtain ms' v0 rest1 where
      run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
      and lv0: "loc_value st loc = Inr v0" and gv1: "get_value_at_path v0 rest1 = Inr (CV_Record vflds)"
      and tp1: "type_at_path genv ty0 (p0 @ rest1) = Some (ity st (CoreTy_Record flds))"
      and lt1: "ll_type ll1 = CoreTy_Record flds"
      and sp1: "lv_spells st y k t rest1" and lla1: "ll_later fm st ms ms' rep ll1 r ty0 p0 rest1"
      by blast
    note ps = path_step[OF gv1 sg tp1 step_type_field[OF mo]]
    have nk: "node_ok (IS_TyArgs st) ty ty0 ((p0 @ rest1) @ [?stp])"
      by (rule node_okI[OF ps(3) term_szok_type[OF sz' ty']])
    have sp: "lv_spells st y (Suc k) lv (rest1 @ [?stp])"
      unfolding CoreTm_RecordProj by (rule lv_spells_step[OF sp1]) (auto split: sum.splits)
    have lla: "ll_later fm st ms ms' rep ll r ty0 p0 (rest1 @ [?stp])"
      unfolding ll by (rule ll_later_step[OF lla1 mextw_refl]) (rule ll_at_FieldI[OF _ nk])
    have lt: "ll_type ll = ty" unfolding ll by simp
    show ?thesis using run ext nm' lv0 ps(1) ps(2) lt sp lla by blast
  next
    case (CoreTm_VariantProj t c)
    note ty' = ty[unfolded CoreTm_VariantProj] and ev' = ev[unfolded CoreTm_VariantProj]
      and sz' = sz[unfolded CoreTm_VariantProj] and low' = low[unfolded CoreTm_VariantProj]
    let ?stp = "LVPath_VariantProj c"
    from variant_proj_typed_len[OF ty'] obtain dtName args tyvars payloadTy where
      ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Datatype dtName args)"
      and ct: "fmlookup (TE_DataCtors (CG_TyEnv cg)) c = Some (dtName, tyvars, payloadTy)"
      and len: "length args = length tyvars"
      and tyeq: "ty = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
      by blast
    let ?D = "CoreTy_Datatype dtName args"
    from low' ty' obtain ll1 where low1: "freeze_lvalue cg t s = Inr ((S, ll1), s')"
      and ll: "ll = LL_Payload ll1 c ty"
      by (auto simp: freeze_lvalue.simps ty_of_Inr cg_return_def elim!: cg_bind_InrE)
    from ev' have ev1: "interp_term d k st t = Inr (CV_Variant c v)"
      by (auto split: sum.splits CoreValue.splits if_splits)
    have sg: "step_get (CV_Variant c v) ?stp = Some v" by simp
    have base1: "lvalue_base_name t = Some y" using base unfolding CoreTm_VariantProj by simp
    note sz1 = term_all_VariantProj[OF sz']
    from IH[OF low1 nm ty1 sz1 ev1 base1] obtain ms' v0 rest1 where
      run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
      and lv0: "loc_value st loc = Inr v0" and gv1: "get_value_at_path v0 rest1 = Inr (CV_Variant c v)"
      and tp1: "type_at_path genv ty0 (p0 @ rest1) = Some (ity st ?D)"
      and lt1: "ll_type ll1 = ?D"
      and sp1: "lv_spells st y k t rest1" and lla1: "ll_later fm st ms ms' rep ll1 r ty0 p0 rest1"
      by blast
    have na: "TE_AbstractTypes (CG_TyEnv cg) = {||}"
      using fr_matches[OF fr] unfolding state_matches_env_def by blast
    have tps: "type_at_path genv (ity st ?D) [?stp] = Some (ity st ty)"
      unfolding tabs tyeq by (rule step_type_payload[OF fr_wf[OF fr] na ct len])
    note ps = path_step[OF gv1 sg tp1 tps]
    have nk: "node_ok (IS_TyArgs st) ty ty0 ((p0 @ rest1) @ [?stp])"
      by (rule node_okI[OF ps(3) term_szok_type[OF sz' ty']])
    have sp: "lv_spells st y (Suc k) lv (rest1 @ [?stp])"
      unfolding CoreTm_VariantProj by (rule lv_spells_step[OF sp1]) (auto split: sum.splits)
    have lla: "ll_later fm st ms ms' rep ll r ty0 p0 (rest1 @ [?stp])"
      unfolding ll by (rule ll_later_step[OF lla1 mextw_refl]) (rule ll_at_PayloadI[OF _ nk])
    have lt: "ll_type ll = ty" unfolding ll by simp
    show ?thesis using run ext nm' lv0 ps(1) ps(2) lt sp lla by blast
  next
    case (CoreTm_ArrayProj t idxs)
    note ty' = ty[unfolded CoreTm_ArrayProj] and ev' = ev[unfolded CoreTm_ArrayProj]
      and sz' = sz[unfolded CoreTm_ArrayProj] and low' = low[unfolded CoreTm_ArrayProj]
    from array_proj_typed[OF ty'] obtain dims where
      ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Array ty dims)"
      and ityp: "\<forall>i \<in> set idxs. core_term_type (CG_TyEnv cg) NotGhost i
                                  = Some (CoreTy_FiniteInt Unsigned IntBits_64)"
      by blast
    let ?A = "CoreTy_Array ty dims"
    from low' ty' obtain S1 ll1 s1 rs s2 vs where
      low1: "freeze_lvalue cg t s = Inr ((S1, ll1), s1)"
      and low2: "cg_mapM (lower_term cg) idxs s1 = Inr (rs, s2)"
      and low3: "cg_mapM (\<lambda>e. cg_bind (fresh_name (CG_Fun cg) ''idx'')
                                (\<lambda>x. cg_return (x, [MS_DeclScalar x CTy_U64, MS_Assign x e])))
                   (map snd rs) s2 = Inr (vs, s')"
      and S: "S = S1 @ concat (map fst rs) @ concat (map snd vs)"
      and ll: "ll = LL_Index ll1 (map fst vs) ty"
      by (rule freeze_ArrayProj_InrE)
    from ev' obtain al sizes elems ivs idx where ev1: "interp_term d k st t = Inr (CV_Array al sizes elems)"
      and ev2: "interp_term_list d k st idxs = Inr ivs" and iv: "interpret_index_vals ivs = Inr idx"
      and lkp: "fmlookup elems idx = Some v"
      by (rule interp_ArrayProj_InrE)
    let ?V = "CV_Array al sizes elems"
    let ?stp = "LVPath_ArrayProj idx"
    have sg: "step_get ?V ?stp = Some v" using lkp by simp
    have base1: "lvalue_base_name t = Some y" using base unfolding CoreTm_ArrayProj by simp
    note szs = term_all_ArrayProj[OF sz']
    note sz1 = conjunct1[OF szs]
    \<comment> \<open>the base\<close>
    from IH[OF low1 nm ty1 sz1 ev1 base1] obtain ms1 v0 rest1 where
      run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
      and lv0: "loc_value st loc = Inr v0" and gv1: "get_value_at_path v0 rest1 = Inr ?V"
      and tp1: "type_at_path genv ty0 (p0 @ rest1) = Some (ity st ?A)"
      and lt1: "ll_type ll1 = ?A"
      and sp1: "lv_spells st y k t rest1" and lla1: "ll_later fm st ms ms1 rep ll1 r ty0 p0 rest1"
      by blast
    \<comment> \<open>the index terms\<close>
    from index_run[OF TS[OF le_refl] low2 fr ext1 nm1 ityp conjunct2[OF szs] ev2 iv] obtain ms2 where
      run2: "runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal" and ext2: "mext ms1 ms2"
      and nm2: "names_ok ms2 s2"
      and es: "list_all2 (\<lambda>e i. eval_expr enc ms2 e = Some (MV_U64 i)
                                 \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 e) (map snd rs) idx"
      by blast
    have ext02: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
    have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr ext02])
    \<comment> \<open>the index variables\<close>
    have "\<exists>ms3. runs ctx ms2 (concat (map snd vs)) ms3 MO_Normal \<and> mext ms2 ms3 \<and> names_ok ms3 s'
            \<and> list_all2 (\<lambda>x i. var_holds (new_blocks ms2 ms3) ms3 x CTy_U64 (MV_U64 i)) (map fst vs) idx"
      by (rule idx_vars_run[OF low3 nm2 fr_mem_wf[OF fr2] foot_new_below[OF fr ext02] es])
    then obtain ms3 where run3: "runs ctx ms2 (concat (map snd vs)) ms3 MO_Normal"
      and ext3: "mext ms2 ms3" and nm3: "names_ok ms3 s'"
      and vh: "list_all2 (\<lambda>x i. var_holds (new_blocks ms2 ms3) ms3 x CTy_U64 (MV_U64 i)) (map fst vs) idx"
      by blast
    have ext12: "mext ms1 ms3" by (rule mext_trans[OF ext2 ext3])
    have ext: "mext ms ms3" by (rule mext_trans[OF ext1 ext12])
    have run: "runs ctx ms S ms3 MO_Normal"
      unfolding S by (rule runs_append[OF run1 runs_append[OF run2 run3]])
    note ps = path_step[OF gv1 sg tp1 step_type_index]
    have nk: "node_ok (IS_TyArgs st) ty ty0 ((p0 @ rest1) @ [?stp])"
      by (rule node_okI[OF ps(3) term_szok_type[OF sz' ty']])
    have sp: "lv_spells st y (Suc k) lv (rest1 @ [?stp])"
      unfolding CoreTm_ArrayProj
    proof (rule lv_spells_step[OF sp1])
      fix w adr path
      assume lv: "interp_lvalue d (Suc k) w st (CoreTm_ArrayProj t idxs) = Inr (adr, path)"
      from lv obtain path1 ivs' idx' where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
        and ev2': "interp_term_list d k st idxs = Inr ivs'" and iv': "interpret_index_vals ivs' = Inr idx'"
        and path: "path = path1 @ [LVPath_ArrayProj idx']"
        by (rule interp_lvalue_ArrayProj_InrE)
      from ev2 ev2' iv iv' have "idx' = idx" by simp
      then show "\<exists>path1. interp_lvalue d k w st t = Inr (adr, path1) \<and> path = path1 @ [?stp]"
        using lv1 path by simp
    qed
    have nb: "new_blocks ms2 ms3 \<subseteq> new_blocks ms ms3" using mext_next[OF ext02] by (auto simp: new_blocks_def)
    have lla: "ll_later fm st ms ms3 rep ll r ty0 p0 (rest1 @ [?stp])"
      unfolding ll
    proof (rule ll_later_step[OF lla1 ext12])
      fix fm' and ms4 :: "'w MState"
      assume sub: "FM_Foot fm \<union> new_blocks ms ms3 \<subseteq> FM_Foot fm'"
        and kp: "keeps (new_blocks ms ms3) ms3 ms4"
        and la1: "ll_at fm' (IS_TyArgs st) ms4 ll1 (r, ty0, p0 @ rest1)"
      have sub': "new_blocks ms ms3 \<subseteq> FM_Foot fm'" using sub by blast
      have vh': "list_all2 (\<lambda>x i. var_holds (FM_Foot fm') ms4 x CTy_U64 (MV_U64 i)) (map fst vs) idx"
        by (rule idx_vars_later[OF vh kp nb sub'])
      show "ll_at fm' (IS_TyArgs st) ms4 (LL_Index ll1 (map fst vs) ty) (r, ty0, (p0 @ rest1) @ [?stp])"
        by (rule ll_at_IndexI[OF la1 vh' nk lt1])
    qed
    have lt: "ll_type ll = ty" unfolding ll by simp
    show ?thesis using run ext nm3 lv0 ps(1) ps(2) lt sp lla by blast
  next
    case (CoreTm_Cast cty t)
    note ty' = ty[unfolded CoreTm_Cast] and ev' = ev[unfolded CoreTm_Cast]
      and sz' = sz[unfolded CoreTm_Cast] and low' = low[unfolded CoreTm_Cast]
    from base have arr: "is_array_type cty" and base1: "lvalue_base_name t = Some y"
      unfolding CoreTm_Cast by (auto split: if_splits)
    from cast_typed[OF ty'] obtain fromTy where
      ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some fromTy" by blast
    from array_cast_typed[OF ty' ty1 arr] obtain ety dims dims' where
      f: "fromTy = CoreTy_Array ety dims" and c: "cty = CoreTy_Array ety dims'" and tyeq: "ty = cty"
      and co: "cast_ok (CG_TyEnv cg) (CoreTy_Array ety dims) (CoreTy_Array ety dims')"
      by blast
    let ?stp = "LVPath_ArrayCast dims'"
    from low' arr obtain ll1 where low1: "freeze_lvalue cg t s = Inr ((S, ll1), s')"
      and ll: "ll = LL_Cast ll1 cty"
      by (auto simp: freeze_lvalue.simps cg_return_def elim!: cg_bind_InrE)
    from interp_cast_array[OF ev' arr] obtain v1 where ev1: "interp_term d k st t = Inr v1"
      and cv: "cast_value cty v1 = Inr v" by blast
    have sg: "step_get v1 ?stp = Some v" by (rule cast_value_step_get[OF cv[unfolded c]])
    note sz1 = term_all_Cast[OF sz']
    from IH[OF low1 nm ty1[unfolded f] sz1 ev1 base1] obtain ms' v0 rest1 where
      run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
      and lv0: "loc_value st loc = Inr v0" and gv1: "get_value_at_path v0 rest1 = Inr v1"
      and tp1: "type_at_path genv ty0 (p0 @ rest1) = Some (ity st (CoreTy_Array ety dims))"
      and lt1: "ll_type ll1 = CoreTy_Array ety dims"
      and sp1: "lv_spells st y k t rest1" and lla1: "ll_later fm st ms ms' rep ll1 r ty0 p0 rest1"
      by blast
    have tps: "type_at_path genv (ity st (CoreTy_Array ety dims)) [?stp]
               = Some (ity st (CoreTy_Array ety dims'))"
      unfolding tabs by (rule step_type_cast(2)[OF co])
    note ps = path_step[OF gv1 sg tp1 tps]
    have szc: "szok st (CoreTy_Array ety dims')" using term_szok_type[OF sz' ty'] unfolding tyeq c .
    have nk: "node_ok (IS_TyArgs st) (CoreTy_Array ety dims') ty0 ((p0 @ rest1) @ [?stp])"
      by (rule node_okI[OF ps(3) szc])
    have sp: "lv_spells st y (Suc k) lv (rest1 @ [?stp])"
      unfolding CoreTm_Cast c by (rule lv_spells_step[OF sp1]) (auto split: sum.splits)
    have lla: "ll_later fm st ms ms' rep ll r ty0 p0 (rest1 @ [?stp])"
      unfolding ll c by (rule ll_later_step[OF lla1 mextw_refl]) (rule ll_at_CastI[OF _ nk lt1])
    have lt: "ll_type ll = ty" unfolding ll tyeq by simp
    have tp: "type_at_path genv ty0 (p0 @ rest1 @ [?stp]) = Some (ity st ty)"
      unfolding tyeq c by (rule ps(2))
    show ?thesis using run ext nm' lv0 ps(1) tp lt sp lla by blast
  qed (use base in simp_all)
qed


section \<open>The lemma\<close>

lemma ref_freeze:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes TS: "\<And>j tms. j \<le> k \<Longrightarrow> terms_sim j tms"
    and low: "freeze_lvalue cg lv s = Inr ((S, ll), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost lv = Some ty" and sz: "term_szok cg st lv"
    and ev: "interp_term d k st lv = Inr v"
    and base: "lvalue_base_name lv = Some y"
  shows "\<exists>ms' rep loc r ty0 p0 sty0 v0 rest.
      runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
      \<and> fmlookup (CG_Vars cg) y = Some rep \<and> var_loc st y = Some loc \<and> loc_root fm loc = (r, ty0, p0)
      \<and> core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0
      \<and> (\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0)
      \<and> get_value_at_path v0 rest = Inr v
      \<and> type_at_path genv ty0 (p0 @ rest) = Some (ity st ty)
      \<and> ll_type ll = ty
      \<and> (\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p1. var_loc st y = Some (CL_Cell adr p1) \<and> path = p1 @ rest))
      \<and> (\<forall>fm' (ms3 :: 'w MState). FM_Foot fm \<union> new_blocks ms ms' \<subseteq> FM_Foot fm' \<longrightarrow> vars_le ms' ms3 \<longrightarrow>
            mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3) \<longrightarrow>
            rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0) \<longrightarrow>
            ll_at fm' (IS_TyArgs st) ms3 ll (r, ty0, p0 @ rest))"
proof -
  from freeze_base_var[OF low base] obtain rep sty0 where lk: "fmlookup (CG_Vars cg) y = Some rep"
    and tyy: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0" by blast
  from frame_rel_var[OF fr lk var_typed[OF tyy]] obtain loc r ty0 p0 vr where vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (r, ty0, p0)"
    and ra0: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, p0)"
    and var0: "val_at (FM_Foot fm) ms (region_ptr r) ty0 vr"
    and lvr: "loc_value st loc = get_value_at_path vr p0"
    and tp0: "type_at_path genv ty0 p0 = Some (ity st sty0)" and rk: "rep_kind_ok sty0 rep"
    by blast
  have TS0: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" using TS by blast
  from freeze_at[OF fr lk vl tyy tp0 rk TS0 low nm ty sz ev base] obtain ms' v0 rest where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and lv0: "loc_value st loc = Inr v0" and gv: "get_value_at_path v0 rest = Inr v"
    and tp: "type_at_path genv ty0 (p0 @ rest) = Some (ity st ty)"
    and lt: "ll_type ll = ty"
    and sp: "lv_spells st y k lv rest" and lla: "ll_later fm st ms ms' rep ll r ty0 p0 rest"
    by blast
  have ev0: "interp_term d (Suc 0) st (CoreTm_Var y) = Inr v0"
    unfolding interp_term_Var_loc using vl lv0 by simp
  note sp' = sp[unfolded lv_spells_def]
  note lla' = lla[unfolded ll_later_def]
  show ?thesis
    by (intro exI conjI) (rule run ext nm' lk vl root tyy ev0 gv tp lt sp' lla')+
qed

end

end
