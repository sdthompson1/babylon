theory SimCallArgWalk
  imports SimCallWalk
begin

(* ========================================================================== *)
(* Stage 6c: the walks to the arguments of a call                             *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* An argument that is passed by pointer and is an lvalue is at an address
   that the generated code computes from the pointer of the lvalue's base
   variable (lvalue_walk, SimRefWalk.thy). The entry of the callee needs to
   know where that walk goes, for every such argument, in the state after
   all the arguments have been evaluated: which descriptors it reads (they
   have to be outside what the callee can write), and where the descriptor
   of a view is (new, in the caller's cell, or the base variable's own).

   arg_walk is that description, in the state after the arguments; T is the
   set of blocks that the arguments' statements allocated. call_args_walk is
   the list of arguments once more (call_args_sim, call_args_loc), with the
   walks; the runs are the same (runs_det). *)

(* An lvalue that resolves has a base variable. *)
lemma interp_lvalue_base:
  "interp_lvalue d k w st lv = Inr (adr, path) \<Longrightarrow> \<exists>y. lvalue_base_name lv = Some y"
proof (induction k arbitrary: lv adr path)
  case 0
  then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases lv)
    case (CoreTm_Var x)
    then show ?thesis by simp
  next
    case (CoreTm_RecordProj t f)
    from Suc.prems obtain p where l: "interp_lvalue d k w st t = Inr (adr, p)"
      unfolding CoreTm_RecordProj by (auto split: sum.splits)
    from Suc.IH[OF l] show ?thesis unfolding CoreTm_RecordProj by simp
  next
    case (CoreTm_VariantProj t c)
    from Suc.prems obtain p where l: "interp_lvalue d k w st t = Inr (adr, p)"
      unfolding CoreTm_VariantProj by (auto split: sum.splits)
    from Suc.IH[OF l] show ?thesis unfolding CoreTm_VariantProj by simp
  next
    case (CoreTm_ArrayProj t idx)
    from Suc.prems obtain p where l: "interp_lvalue d k w st t = Inr (adr, p)"
      unfolding CoreTm_ArrayProj by (auto split: sum.splits)
    from Suc.IH[OF l] show ?thesis unfolding CoreTm_ArrayProj by simp
  next
    case (CoreTm_Cast ty t)
    from Suc.prems obtain ety dims p where ty: "ty = CoreTy_Array ety dims"
      and l: "interp_lvalue d k w st t = Inr (adr, p)"
      unfolding CoreTm_Cast by (auto split: sum.splits CoreType.splits)
    from Suc.IH[OF l] show ?thesis unfolding CoreTm_Cast ty by simp
  qed (use Suc.prems in simp_all)
qed


context codegen_sim
begin

section \<open>The base of a walk, later\<close>

lemma walk_base_keeps:
  fixes st :: "'w InterpState" and ms ms' :: "'w MState"
  assumes wb: "walk_base fm st ms rep0 r ty0 pb q0 tyb vb" and k: "keeps (FM_Foot fm) ms ms'"
  shows "walk_base fm st ms' rep0 r ty0 pb q0 tyb vb"
proof -
  from walk_baseD(1)[OF wb] obtain a0 where ra: "rep_addr rep0 = Some a0"
    and ev: "eval_expr enc ms a0 = Some (MV_Ptr q0)" and stb: "stable (FM_Foot fm) ms a0" by blast
  note sk = stable_keeps[OF stb k]
  have a: "\<exists>a0. rep_addr rep0 = Some a0 \<and> eval_expr enc ms' a0 = Some (MV_Ptr q0) \<and> stable (FM_Foot fm) ms' a0"
    using ra sk(1) sk(2) ev by auto
  show ?thesis
    unfolding walk_base_def
    using a rep_at_keeps[OF walk_baseD(2)[OF wb] k] place_of_agree[OF keeps_agree[OF k] walk_baseD(3)[OF wb]]
          walk_baseD(4)[OF wb] val_at_keeps[OF walk_baseD(5)[OF wb] k]
    by blast
qed


section \<open>The walk to an argument\<close>

(* The argument a, an lvalue with the base variable y, whose expression is e:
   in the state ms, e evaluates to the pointer q, which is reached from the
   pointer q0 of the base (walk_base) by the path rest, the descriptors of
   the views on the way being in blocks of T. The facts are those of
   lvalue_walk, in a later state. *)
definition arg_walk :: "CGEnv \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreTerm
                        \<Rightarrow> MExpr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "arg_walk cg k T fm st ms a e ty v \<longleftrightarrow>
     (\<forall>y. lvalue_base_name a = Some y \<longrightarrow>
        (\<exists>q rep loc r ty0 v0 pb pv rest q0 tyb vb.
            eval_expr enc ms e = Some (MV_Ptr q) \<and> stable (FM_Foot fm \<union> T) ms e
          \<and> fmlookup (CG_Vars cg) y = Some rep \<and> var_loc st y = Some loc
          \<and> loc_root fm loc = (r, ty0, pb @ pv)
          \<and> val_at (FM_Foot fm) ms (region_ptr r) ty0 v0 \<and> value_has_type genv v0 ty0
          \<and> loc_value st loc = get_value_at_path v0 (pb @ pv)
          \<and> get_value_at_path v0 pb = Inr vb
          \<and> walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb
          \<and> get_value_at_path vb rest = Inr v \<and> type_at_path genv tyb rest = Some ty
          \<and> place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms) tyb q0 rest q
          \<and> (\<forall>w adr path. interp_lvalue d k w st a = Inr (adr, path) \<longrightarrow>
                cell_loc fm adr path = (r, ty0, pb @ rest))
          \<and> ((\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [])
          \<and> (\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll))))"

lemma arg_walkE:
  assumes "arg_walk cg k T fm st ms a e ty v" and "lvalue_base_name a = Some y"
  obtains q rep loc r ty0 v0 pb pv rest q0 tyb vb where
        "eval_expr enc ms e = Some (MV_Ptr q)" and "stable (FM_Foot fm \<union> T) ms e"
    and "fmlookup (CG_Vars cg) y = Some rep" and "var_loc st y = Some loc"
    and "loc_root fm loc = (r, ty0, pb @ pv)"
    and "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and "value_has_type genv v0 ty0"
    and "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and "get_value_at_path v0 pb = Inr vb"
    and "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
    and "get_value_at_path vb rest = Inr v" and "type_at_path genv tyb rest = Some ty"
    and "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms) tyb q0 rest q"
    and "\<forall>w adr path. interp_lvalue d k w st a = Inr (adr, path) \<longrightarrow>
            cell_loc fm adr path = (r, ty0, pb @ rest)"
    and "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
    and "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll)"
proof -
  from assms(1)[unfolded arg_walk_def, rule_format, OF assms(2)] obtain q rep loc r ty0 v0 pb pv rest q0 tyb vb where
    f: "eval_expr enc ms e = Some (MV_Ptr q)" "stable (FM_Foot fm \<union> T) ms e"
       "fmlookup (CG_Vars cg) y = Some rep" "var_loc st y = Some loc"
       "loc_root fm loc = (r, ty0, pb @ pv)"
       "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" "value_has_type genv v0 ty0"
       "loc_value st loc = get_value_at_path v0 (pb @ pv)"
       "get_value_at_path v0 pb = Inr vb"
       "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
       "get_value_at_path vb rest = Inr v" "type_at_path genv tyb rest = Some ty"
       "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms) tyb q0 rest q"
       "\<forall>w adr path. interp_lvalue d k w st a = Inr (adr, path) \<longrightarrow>
            cell_loc fm adr path = (r, ty0, pb @ rest)"
       "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
       "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll)"
    by (elim exE conjE)
  show thesis by (rule that[OF f])
qed

(* In a later state, with more new blocks. *)
lemma arg_walk_later:
  fixes st :: "'w InterpState" and ms ms' :: "'w MState"
  assumes aw: "arg_walk cg k T fm st ms a e ty v" and kp: "keeps (FM_Foot fm \<union> T) ms ms'" and sub: "T \<subseteq> T'"
  shows "arg_walk cg k T' fm st ms' a e ty v"
  unfolding arg_walk_def
proof (intro allI impI)
  fix y assume base: "lvalue_base_name a = Some y"
  from aw base obtain q rep loc r ty0 v0 pb pv rest q0 tyb vb where
    ev: "eval_expr enc ms e = Some (MV_Ptr q)" and stb: "stable (FM_Foot fm \<union> T) ms e"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (r, ty0, pb @ pv)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and lval: "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and wb: "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
    and gv: "get_value_at_path vb rest = Inr v" and tp: "type_at_path genv tyb rest = Some ty"
    and pl: "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms) tyb q0 rest q"
    and cl: "\<forall>w adr path. interp_lvalue d k w st a = Inr (adr, path) \<longrightarrow>
                cell_loc fm adr path = (r, ty0, pb @ rest)"
    and nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll)"
    by (rule arg_walkE)
  have kf: "keeps (FM_Foot fm) ms ms'" by (rule keeps_mono[OF kp]) simp
  have FT: "FM_Foot fm \<union> T \<subseteq> FM_Foot fm \<union> T'" using sub by blast
  note sk = stable_keeps[OF stb kp]
  have ev': "eval_expr enc ms' e = Some (MV_Ptr q)" using sk(2) ev by simp
  have stb': "stable (FM_Foot fm \<union> T') ms' e" by (rule stable_mono[OF sk(1) FT])
  have va': "val_at (FM_Foot fm) ms' (region_ptr r) ty0 v0" by (rule val_at_keeps[OF va kf])
  have wb': "walk_base fm st ms' (rep_base rep) r ty0 pb q0 tyb vb" by (rule walk_base_keeps[OF wb kf])
  have pl': "place_ofT T' (FM_Foot fm \<union> T') genv enc (MS_Mem ms') tyb q0 rest q"
    by (rule place_ofT_mono[OF place_ofT_agree[OF keeps_agree[OF kp] pl] sub FT])
  show "\<exists>q rep loc r ty0 v0 pb pv rest q0 tyb vb.
            eval_expr enc ms' e = Some (MV_Ptr q) \<and> stable (FM_Foot fm \<union> T') ms' e
          \<and> fmlookup (CG_Vars cg) y = Some rep \<and> var_loc st y = Some loc
          \<and> loc_root fm loc = (r, ty0, pb @ pv)
          \<and> val_at (FM_Foot fm) ms' (region_ptr r) ty0 v0 \<and> value_has_type genv v0 ty0
          \<and> loc_value st loc = get_value_at_path v0 (pb @ pv)
          \<and> get_value_at_path v0 pb = Inr vb
          \<and> walk_base fm st ms' (rep_base rep) r ty0 pb q0 tyb vb
          \<and> get_value_at_path vb rest = Inr v \<and> type_at_path genv tyb rest = Some ty
          \<and> place_ofT T' (FM_Foot fm \<union> T') genv enc (MS_Mem ms') tyb q0 rest q
          \<and> (\<forall>w adr path. interp_lvalue d k w st a = Inr (adr, path) \<longrightarrow>
                cell_loc fm adr path = (r, ty0, pb @ rest))
          \<and> ((\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [])
          \<and> (\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll))"
    apply (rule exI[of _ q], rule exI[of _ rep], rule exI[of _ loc], rule exI[of _ r], rule exI[of _ ty0])
    apply (rule exI[of _ v0], rule exI[of _ pb], rule exI[of _ pv], rule exI[of _ rest], rule exI[of _ q0])
    apply (rule exI[of _ tyb], rule exI[of _ vb])
    by (intro conjI) (rule ev' stb' lk vl root va' vt lval gvb wb' gv tp pl' cl nl lzt)+
qed

(* One argument: lvalue_walk, in the state after its statements. *)
lemma arg_walk_one:
  fixes st :: "'w InterpState" and ms ms1 :: "'w MState"
  assumes TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
    and low: "lower_addr cg a s = Inr ((S, e), s1)"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost a = Some ty" and sz: "term_szok cg st a"
    and ev: "interp_term d k st a = Inr v"
    and run: "runs ctx ms S ms1 MO_Normal"
  shows "arg_walk cg k (new_blocks ms ms1) fm st ms1 a e (ity st ty) v"
  unfolding arg_walk_def
proof (intro allI impI)
  fix y assume base: "lvalue_base_name a = Some y"
  from lvalue_walk[OF TS low fr nm ty sz ev base]
  obtain ms1' q rep loc r ty0 v0 pb pv rest q0 tyb vb lr where
    run': "runs ctx ms S ms1' MO_Normal" and ext': "mext ms ms1'" and nm': "names_ok ms1' s1"
    and eva: "eval_expr enc ms1' e = Some (MV_Ptr q)"
    and stb: "stable (FM_Foot fm \<union> new_blocks ms ms1') ms1' e"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (r, ty0, pb @ pv)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and lval: "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and wb: "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
    and gv: "get_value_at_path vb rest = Inr v" and tp: "type_at_path genv tyb rest = Some (ity st ty)"
    and pl: "place_ofT (new_blocks ms ms1') (FM_Foot fm \<union> new_blocks ms ms1') genv enc (MS_Mem ms1') tyb q0 rest q"
    and lre: "rest = pv @ lr"
    and cl: "\<forall>w adr path. interp_lvalue d k w st a = Inr (adr, path) \<longrightarrow>
                cell_loc fm adr path = (r, ty0, pb @ rest)"
    and nl0: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg a \<longrightarrow> no_alloc_cast genv tyb rest)"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll)"
    by (elim exE conjE)
  have m1: "ms1' = ms1" by (rule runs_det(1)[OF run' run])
  note ext = ext'[unfolded m1]
  have kf: "keeps (FM_Foot fm) ms ms1" by (rule mext_keeps[OF ext fr_foot_below[OF fr]])
  have va': "val_at (FM_Foot fm) ms1 (region_ptr r) ty0 v0" by (rule val_at_keeps[OF va kf])
  have wb': "walk_base fm st ms1 (rep_base rep) r ty0 pb q0 tyb vb" by (rule walk_base_keeps[OF wb kf])
  have nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []" using nl0 by blast
  show "\<exists>q rep loc r ty0 v0 pb pv rest q0 tyb vb.
            eval_expr enc ms1 e = Some (MV_Ptr q) \<and> stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 e
          \<and> fmlookup (CG_Vars cg) y = Some rep \<and> var_loc st y = Some loc
          \<and> loc_root fm loc = (r, ty0, pb @ pv)
          \<and> val_at (FM_Foot fm) ms1 (region_ptr r) ty0 v0 \<and> value_has_type genv v0 ty0
          \<and> loc_value st loc = get_value_at_path v0 (pb @ pv)
          \<and> get_value_at_path v0 pb = Inr vb
          \<and> walk_base fm st ms1 (rep_base rep) r ty0 pb q0 tyb vb
          \<and> get_value_at_path vb rest = Inr v \<and> type_at_path genv tyb rest = Some (ity st ty)
          \<and> place_ofT (new_blocks ms ms1) (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) tyb q0 rest q
          \<and> (\<forall>w adr path. interp_lvalue d k w st a = Inr (adr, path) \<longrightarrow>
                cell_loc fm adr path = (r, ty0, pb @ rest))
          \<and> ((\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [])
          \<and> (\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll))"
    apply (rule exI[of _ q], rule exI[of _ rep], rule exI[of _ loc], rule exI[of _ r], rule exI[of _ ty0])
    apply (rule exI[of _ v0], rule exI[of _ pb], rule exI[of _ pv], rule exI[of _ rest], rule exI[of _ q0])
    apply (rule exI[of _ tyb], rule exI[of _ vb])
    by (intro conjI) (rule eva[unfolded m1] stb[unfolded m1] lk vl root va' vt lval gvb wb' gv tp pl[unfolded m1] cl nl lzt)+
qed


section \<open>The list of arguments\<close>

lemma call_args_walk:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm"
    and TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
  shows "cg_mapM (lower_arg cg) (zip args ps) s = Inr (argsL, s')
    \<Longrightarrow> frame_rel cg fm st ms \<Longrightarrow> names_ok ms s
    \<Longrightarrow> length ps = length args \<Longrightarrow> length tys = length args \<Longrightarrow> length vs = length args
    \<Longrightarrow> \<forall>i < length args. core_term_type (CG_TyEnv cg) NotGhost (args ! i) = Some (tys ! i)
                           \<and> term_szok cg st (args ! i) \<and> interp_term d k st (args ! i) = Inr (vs ! i)
    \<Longrightarrow> \<exists>ms'. runs ctx ms (concat (map fst argsL)) ms' MO_Normal \<and> mext ms ms'
            \<and> (\<forall>i < length args. param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow>
                    arg_walk cg k (new_blocks ms ms') fm st ms' (args ! i) (snd (argsL ! i))
                      (ity st (tys ! i)) (vs ! i))"
proof (induction args arbitrary: ps tys vs s argsL ms)
  case Nil
  from Nil.prems(1) have "argsL = []" by simp
  then show ?case by (intro exI[of _ ms]) simp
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
            \<and> (param_by_ptr pty vor \<longrightarrow> arg_walk cg k (new_blocks ms ms1) fm st ms1 a e1 (ity st ty1) v1)"
  proof (cases "param_by_ptr pty vor")
    case True
    with low1 have la: "lower_addr cg a s = Inr ((S1, e1), s1)" unfolding r1 by simp
    from place_simD[OF PL la fr nm ty1 sz1 ev1] obtain ms1 where
      run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
      by blast
    have "arg_walk cg k (new_blocks ms ms1) fm st ms1 a e1 (ity st ty1) v1"
      by (rule arg_walk_one[OF TS la fr nm ty1 sz1 ev1 run1])
    with run1 ext1 nm1 show ?thesis by blast
  next
    case False
    with low1 have lt: "lower_term cg a s = Inr ((S1, e1), s1)" unfolding r1 by simp
    from term_simD[OF T lt fr nm ty1 sz1 ev1] obtain ms1 where
      "runs ctx ms S1 ms1 MO_Normal" "mext ms ms1" "names_ok ms1 s1"
      by blast
    then show ?thesis using False by auto
  qed
  then obtain ms1 where run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1"
    and nm1: "names_ok ms1 s1"
    and aw1: "param_by_ptr pty vor \<longrightarrow> arg_walk cg k (new_blocks ms ms1) fm st ms1 a e1 (ity st ty1) v1"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  \<comment> \<open>the others\<close>
  from Cons.IH[OF low2 fr1 nm1 lps ltys lvs rest] obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs')) ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and aw2: "\<forall>i < length args. param_by_ptr (fst (ps' ! i)) (fst (snd (ps' ! i))) \<longrightarrow>
                arg_walk cg k (new_blocks ms1 ms2) fm st ms2 (args ! i) (snd (rs' ! i)) (ity st (tys' ! i)) (vs' ! i)"
    by blast
  have run: "runs ctx ms (concat (map fst argsL)) ms2 MO_Normal"
    unfolding aL r1 using runs_append[OF run1 run2] by simp
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have n1: "new_blocks ms ms1 \<subseteq> new_blocks ms ms2" and n2: "new_blocks ms1 ms2 \<subseteq> new_blocks ms ms2"
    using new_blocks_foot_Un(2)[OF ext1 ext2] by blast+
  have aw: "\<forall>i < length (a # args). param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow>
               arg_walk cg k (new_blocks ms ms2) fm st ms2 ((a # args) ! i) (snd (argsL ! i))
                 (ity st (tys ! i)) (vs ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length (a # args)" and bp: "param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i)))"
    show "arg_walk cg k (new_blocks ms ms2) fm st ms2 ((a # args) ! i) (snd (argsL ! i)) (ity st (tys ! i)) (vs ! i)"
    proof (cases i)
      case 0
      from bp have "param_by_ptr pty vor" unfolding 0 ps p by simp
      with aw1 have a1: "arg_walk cg k (new_blocks ms ms1) fm st ms1 a e1 (ity st ty1) v1" by simp
      show ?thesis unfolding 0 aL r1 tys vs
        using arg_walk_later[OF a1 later_keeps[OF fr ext1 ext2] n1] by simp
    next
      case (Suc j)
      with i have j: "j < length args" by simp
      from bp have "param_by_ptr (fst (ps' ! j)) (fst (snd (ps' ! j)))" unfolding Suc ps by simp
      with aw2 j have a2: "arg_walk cg k (new_blocks ms1 ms2) fm st ms2 (args ! j) (snd (rs' ! j))
                             (ity st (tys' ! j)) (vs' ! j)" by simp
      show ?thesis unfolding Suc aL tys vs
        using arg_walk_later[OF a2 keeps_refl n2] by simp
    qed
  qed
  show ?case using run ext aw by (intro exI[of _ ms2]) simp
qed

end

end
