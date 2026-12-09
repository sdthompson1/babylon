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


(* Casts at the end of a path do not change what it aliases. *)
lemma strip_casts_append_casts:
  "\<forall>s \<in> set cs. is_cast s \<Longrightarrow> strip_casts (p @ cs) = strip_casts p"
  by (simp add: strip_casts_filter filter_empty_conv)

lemma lvalues_alias_casts:
  "\<forall>s \<in> set cs. is_cast s \<Longrightarrow> lvalues_alias (a, p @ cs) l2 = lvalues_alias (a, p) l2"
  unfolding lvalues_alias_def by (simp add: strip_casts_append_casts)

(* The data block of a descriptor is among the blocks that its value
   reaches. *)
lemma desc_data_reached:
  assumes "\<not> dims_all_fixed dims" and "desc_ptr enc bs = Some (MP_Addr blk off)"
  shows "blk \<in> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
  using assms by (simp add: desc_ptr_def)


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
          \<and> (\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll)))"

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
    and "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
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
       "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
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
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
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
          \<and> (\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll)"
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
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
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
          \<and> (\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll)"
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


section \<open>The variable of a parameter\<close>

lemma par_cg_lookup:
  assumes len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
  shows "i < k \<Longrightarrow> k \<le> length (FI_TmArgs info)
         \<Longrightarrow> fmlookup (CG_Vars (par_cg f cf info k)) (CF_Args cf ! i)
             = Some (param_rep (CF_Args cf ! i) (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))))"
proof (induction k)
  case 0
  then show ?case by simp
next
  case (Suc k)
  have k: "k < length (FI_TmArgs info)" using Suc.prems(2) by simp
  obtain pty vor gh where kth: "FI_TmArgs info ! k = (pty, vor, gh)" by (rule prod_cases3)
  note V = par_cg_vars_Suc[OF k len kth, of f]
  show ?case
  proof (cases "i = k")
    case True
    show ?thesis unfolding V True by (simp add: kth)
  next
    case False
    with Suc.prems(1) have ik: "i < k" by simp
    have "CF_Args cf ! i \<noteq> CF_Args cf ! k"
      using dist ik k len by (simp add: nth_eq_iff_index_eq)
    then show ?thesis unfolding V using Suc.IH[OF ik] k by simp
  qed
qed


(* A pointer variable of the callee's environment is a parameter's own. *)
lemma par_cg_ptr:
  assumes len: "length (CF_Args cf) = length (FI_TmArgs info)"
  shows "k \<le> length (FI_TmArgs info) \<Longrightarrow> fmlookup (CG_Vars (par_cg f cf info k)) x = Some (VR_Ptr n)
         \<Longrightarrow> n = x \<and> (\<exists>i < k. x = CF_Args cf ! i)"
proof (induction k)
  case 0
  then show ?case by (auto simp: global_reps_def global_rep_def split: option.splits)
next
  case (Suc k)
  have k: "k < length (FI_TmArgs info)" using Suc.prems(1) by simp
  obtain pty vor gh where kth: "FI_TmArgs info ! k = (pty, vor, gh)" by (rule prod_cases3)
  note V = par_cg_vars_Suc[OF k len kth, of f]
  show ?case
  proof (cases "x = CF_Args cf ! k")
    case True
    with Suc.prems(2)[unfolded V] have "param_rep x pty vor = VR_Ptr n" by simp
    then have "n = x" by (auto simp: param_rep_def split: if_splits)
    with True show ?thesis by auto
  next
    case False
    with Suc.prems(2)[unfolded V] have "fmlookup (CG_Vars (par_cg f cf info k)) x = Some (VR_Ptr n)" by simp
    from Suc.IH[OF _ this] k show ?thesis by (auto intro: less_SucI)
  qed
qed


section \<open>Where a walk ends, at an incomplete type\<close>

(* view_end (SimRefApart.thy) without its hypothesis that no cast is that of
   an allocatable array. A walk that ends at an incomplete type ends with
   casts. Either one of them is a cast of a fixed array, and the last place
   is the descriptor of a view that the walk made (in a block of T); or the
   last place is the place of the path c before the casts cs, which are
   casts between descriptor types: the place of a descriptor of the same
   size, at a complete type (an allocatable array), or at the start of the
   walk. *)
lemma view_end2:
  assumes ok: "okty tyb"
    and rd0: "mem_read mem q0 (gsz genv enc tyb) = Some bs0" and rep0: "rep_val genv enc hmap mem tyb vb bs0"
  shows "place_ofT T G genv enc mem tyb q0 rest q \<Longrightarrow> type_at_path genv tyb rest = Some ty
         \<Longrightarrow> get_value_at_path vb rest = Inr v \<Longrightarrow> \<not> is_complete_type ty
         \<Longrightarrow> ptr_in T q
            \<or> (\<exists>c cs tyc. rest = c @ cs \<and> (\<forall>s \<in> set cs. is_cast s)
                 \<and> place_ofT T G genv enc mem tyb q0 c q \<and> type_at_path genv tyb c = Some tyc
                 \<and> place_ofT T G genv enc mem tyc q cs q
                 \<and> gsz genv enc ty = gsz genv enc tyc
                 \<and> (\<exists>ety dims. tyc = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)
                 \<and> (is_complete_type tyc \<or> c = []))"
proof (induction rest arbitrary: q ty v rule: rev_induct)
  case Nil
  from Nil.prems(1) have q: "q = q0" by simp
  from Nil.prems(2) have ty: "ty = tyb" by simp
  from ok Nil.prems(4)[unfolded ty] obtain ety dims where tb: "tyb = CoreTy_Array ety dims" and ce: "is_complete_type ety"
    unfolding okty_def array_of_complete_def by blast
  from Nil.prems(4)[unfolded ty tb] ce have "\<not> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by simp
  then have nf: "\<not> dims_all_fixed dims" using dims_fixed_no_unknown by blast
  have "[] = ([] :: LValuePath list) @ [] \<and> (\<forall>s \<in> set ([] :: LValuePath list). is_cast s)
        \<and> place_ofT T G genv enc mem tyb q0 [] q \<and> type_at_path genv tyb [] = Some tyb
        \<and> place_ofT T G genv enc mem tyb q [] q
        \<and> gsz genv enc ty = gsz genv enc tyb
        \<and> (\<exists>ety dims. tyb = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)
        \<and> (is_complete_type tyb \<or> ([] :: LValuePath list) = [])"
    using q ty tb nf by simp
  then show ?case by blast
next
  case (snoc s xs)
  note pl = snoc.prems(1) and tp = snoc.prems(2) and gv = snoc.prems(3) and nc = snoc.prems(4)
  from pl[unfolded place_ofT_snoc] obtain q1 ty1 ty2 where pl1: "place_ofT T G genv enc mem tyb q0 xs q1"
    and tp1: "type_at_path genv tyb xs = Some ty1"
    and stp: "step_place G genv enc mem ty1 q1 s q" and vw: "view_step ty1 s \<longrightarrow> ptr_in T q"
    and tps: "type_at_path genv ty1 [s] = Some ty2" by blast
  have t2: "ty2 = ty" using tp tp1 tps by (simp add: PlaceOf.type_at_path_append)
  from gv[unfolded get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path vb xs = Inr v1"
    and sg: "step_get v1 s = Some v" by blast
  have ok1: "okty ty1" by (rule okty_path[OF ok tp1])
  show ?case
  proof (cases "\<exists>dims'. s = LVPath_ArrayCast dims'")
    case False
    then have ns: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" by blast
    have "is_complete_type ty"
    proof (cases "is_complete_type ty1")
      case True
      show ?thesis using type_at_step_complete[OF True tps ns] t2 by simp
    next
      case False
      with ok1 obtain ety dims where ty1: "ty1 = CoreTy_Array ety dims" and ce: "is_complete_type ety"
        unfolding okty_def array_of_complete_def by blast
      from tps[unfolded ty1] ns have "ty2 = ety" by (cases s) (auto split: if_splits)
      with ce t2 show ?thesis by simp
    qed
    with nc show ?thesis by simp
  next
    case True
    then obtain dims' where s: "s = LVPath_ArrayCast dims'" by blast
    from tps[unfolded s] obtain ety dims where ty1: "ty1 = CoreTy_Array ety dims"
      and ty2: "ty2 = CoreTy_Array ety dims'"
      by (cases ty1) (auto split: if_splits)
    from ok1 have ce: "is_complete_type ety" unfolding okty_def ty1 by auto
    from nc[folded t2] ce have un': "\<not> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims'" unfolding ty2 by simp
    then have nf': "\<not> dims_all_fixed dims'" using dims_fixed_no_unknown by blast
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case True
      then have "view_step ty1 s" unfolding ty1 s using nf' by simp
      with vw show ?thesis by simp
    next
      case nf: False
      from stp[unfolded ty1 s step_place_cast] nf nf' have qq: "q = q1" by simp
      from place_of_sound[OF venc rep0 rd0 place_ofT_place_of[OF pl1] gv1] tp1 obtain bs1 where
        rep1: "rep_val genv enc hmap mem ty1 v1 bs1" by auto
      from sg[unfolded s] obtain al sizes elems where v1: "v1 = CV_Array al sizes elems" by (cases v1) auto
      from sg[unfolded s v1] have m': "sizes_match_dims sizes dims'" by (auto split: if_splits)
      have m: "sizes_match_dims sizes dims" by (rule rep_val_Desc_E[OF rep1[unfolded ty1 v1] nf])
      have len: "length dims' = length dims"
        using RepVal.sizes_match_dims_length[OF m] RepVal.sizes_match_dims_length[OF m'] by simp
      have g: "gsz genv enc ty = gsz genv enc ty1" unfolding t2[symmetric] ty2 ty1 using nf nf' len by simp
      have last: "place_ofT T G genv enc mem ty1 q [s] q"
        unfolding place_ofT_single using stp vw tps qq by blast
      show ?thesis
      proof (cases "is_complete_type ty1")
        case True
        have "xs @ [s] = xs @ [s] \<and> (\<forall>x \<in> set [s]. is_cast x)
              \<and> place_ofT T G genv enc mem tyb q0 xs q \<and> type_at_path genv tyb xs = Some ty1
              \<and> place_ofT T G genv enc mem ty1 q [s] q
              \<and> gsz genv enc ty = gsz genv enc ty1
              \<and> (\<exists>ety dims. ty1 = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)
              \<and> (is_complete_type ty1 \<or> xs = [])"
          using pl1 qq tp1 last g ty1 nf True s by simp
        then show ?thesis by blast
      next
        case nc1: False
        from snoc.IH[OF pl1 tp1 gv1 nc1] show ?thesis
        proof
          assume "ptr_in T q1"
          then show ?thesis unfolding qq by simp
        next
          assume "\<exists>c cs tyc. xs = c @ cs \<and> (\<forall>s \<in> set cs. is_cast s)
                 \<and> place_ofT T G genv enc mem tyb q0 c q1 \<and> type_at_path genv tyb c = Some tyc
                 \<and> place_ofT T G genv enc mem tyc q1 cs q1
                 \<and> gsz genv enc ty1 = gsz genv enc tyc
                 \<and> (\<exists>ety dims. tyc = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)
                 \<and> (is_complete_type tyc \<or> c = [])"
          then obtain c cs tyc where xs: "xs = c @ cs" and cs: "\<forall>s \<in> set cs. is_cast s"
            and plc: "place_ofT T G genv enc mem tyb q0 c q1" and tpc: "type_at_path genv tyb c = Some tyc"
            and plcs: "place_ofT T G genv enc mem tyc q1 cs q1"
            and gc: "gsz genv enc ty1 = gsz genv enc tyc"
            and kd: "\<exists>ety dims. tyc = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims"
            and cc: "is_complete_type tyc \<or> c = []" by blast
          have tcs: "type_at_path genv tyc cs = Some ty1"
            using tp1 tpc unfolding xs by (simp add: PlaceOf.type_at_path_append)
          have plcs': "place_ofT T G genv enc mem tyc q (cs @ [s]) q"
            unfolding place_ofT_snoc using plcs tcs stp vw tps qq by blast
          have "xs @ [s] = c @ (cs @ [s]) \<and> (\<forall>x \<in> set (cs @ [s]). is_cast x)
                \<and> place_ofT T G genv enc mem tyb q0 c q \<and> type_at_path genv tyb c = Some tyc
                \<and> place_ofT T G genv enc mem tyc q (cs @ [s]) q
                \<and> gsz genv enc ty = gsz genv enc tyc
                \<and> (\<exists>ety dims. tyc = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)
                \<and> (is_complete_type tyc \<or> c = [])"
            using xs cs s plc qq tpc plcs' g gc kd cc by simp
          then show ?thesis by blast
        qed
      qed
    qed
  qed
qed


section \<open>The piece of a location in a mutable cell\<close>

(* A location of a mutable cell, with a place, a type and a value, is a node
   and has a piece. *)
lemma loc_piece:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and mut: "a \<in> FM_Mut fm"
    and lp: "lv_place G fm ms a p q"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr v"
  shows "\<exists>bs. gnode (MS_Mem ms) ty q v bs
            \<and> piece fm st ms (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms) ty v bs)"
proof -
  have al: "FM_Alias fm a = None" by (rule mut_plain[OF fr_owned[OF fr] mut])
  from gnode_cell[OF fr mut] obtain bsc where
    n0: "gnode (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store st ! a) bsc" by blast
  from lp have po: "place_of G genv enc (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    by (simp add: lv_place_plain[OF al])
  from gnode_walk[OF n0 po gv] tp obtain bs where nd: "gnode (MS_Mem ms) ty q v bs" by auto
  have "piece fm st ms (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms) ty v bs)"
    unfolding piece_def by (simp add: tp gv gnodeD(1)[OF nd])
  with nd show ?thesis by blast
qed


section \<open>A descriptor and its own data\<close>

(* The descriptor of an allocatable array (a node of a complete type), seen
   as a view through casts that keep its place: its bytes are apart from
   the data that the view writes, and its block is not reached. *)
lemma desc_self_apart:
  assumes nd: "gnode mem tyc q vc bsc" and cT: "is_complete_type tyc"
    and kd: "tyc = CoreTy_Array ety dims" and nf: "\<not> dims_all_fixed dims"
    and pl: "place_of G genv enc mem tyc q cs q" and gv: "get_value_at_path vc cs = Inr v"
    and tp: "type_at_path genv tyc cs = Some ty" and nc: "\<not> is_complete_type ty"
    and g: "gsz genv enc ty = gsz genv enc tyc"
    and rd: "mem_read mem q (gsz genv enc ty) = Some bs"
  shows "ptr_regions_disjoint (q, n) (wr_range ty q bs)" and "\<not> ptr_in (wr_reach mem ty v bs) q"
proof -
  have be: "bs = bsc" using rd gnodeD(1)[OF nd] unfolding g by simp
  note nr = gnodeD(5)[OF nd cT]
  from gnodeD(2)[OF nd, unfolded kd] obtain al sizes elems where vc: "vc = CV_Array al sizes elems"
    by (cases vc) simp_all
  show "ptr_regions_disjoint (q, n) (wr_range ty q bs)"
  proof (cases "fst (wr_range ty q bs)")
    case MP_Null
    then show ?thesis unfolding ptr_regions_disjoint_def by (simp split: MPtr.splits)
  next
    case A: (MP_Addr blk off')
    then have dp: "desc_ptr enc bs = Some (MP_Addr blk off')"
      using nc by (auto simp: wr_range_def split: CoreType.splits option.splits)
    have blk: "blk \<in> reach_blocks genv enc mem tyc vc bsc"
      unfolding kd vc by (rule desc_data_reached[OF nf dp[unfolded be]])
    show ?thesis
    proof (cases q)
      case MP_Null
      then show ?thesis unfolding ptr_regions_disjoint_def by simp
    next
      case Q: (MP_Addr b off)
      from nr[OF Q] blk have "b \<noteq> blk" by blast
      then show ?thesis unfolding ptr_regions_disjoint_def Q A[unfolded Q] by simp
    qed
  qed
  from gnode_walk[OF nd pl gv] tp obtain bs' where n': "gnode mem ty q v bs'"
    and w': "wr_reach mem ty v bs' \<subseteq> wr_reach mem tyc vc bsc" by auto
  have be': "bs' = bs" using gnodeD(1)[OF n'] rd by simp
  have wc: "wr_reach mem tyc vc bsc = reach_blocks genv enc mem tyc vc bsc" using cT by (simp add: wr_reach_def)
  show "\<not> ptr_in (wr_reach mem ty v bs) q"
  proof (cases q)
    case MP_Null
    then show ?thesis by simp
  next
    case (MP_Addr b off)
    from nr[OF MP_Addr] w'[unfolded be' wc] show ?thesis unfolding MP_Addr by auto
  qed
qed


section \<open>The ranges that a node reads\<close>

(* A byte range that the representation of a node reads is the range that
   can be written through the node (the data of a view), or lies in a block
   that the node reaches. *)
lemma node_ranges:
  assumes nd: "gnode mem ty q v bs" and rho: "rho \<in> reach_ranges genv enc mem ty v bs"
    and A: "fst rho = MP_Addr b' o'"
  shows "rho = wr_range ty q bs \<or> b' \<in> wr_reach mem ty v bs"
proof (cases "is_complete_type ty")
  case True
  have "(MP_Addr b' o', snd rho) \<in> reach_ranges genv enc mem ty v bs" using rho A by (metis prod.collapse)
  then have "b' \<in> reach_blocks genv enc mem ty v bs" unfolding reach_ranges_blocks by blast
  then show ?thesis using True by (simp add: wr_reach_def)
next
  case False
  from gnode_view[OF nd False] obtain ety dims where ty: "ty = CoreTy_Array ety dims"
    and ce: "is_complete_type ety" and nf: "\<not> dims_all_fixed dims" by blast
  note rep = gnodeD(2)[OF nd] and own = gnodeD(3)[OF nd]
  from rep[unfolded ty] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) simp_all
  note rep' = rep[unfolded ty v]
  have m: "sizes_match_dims sizes dims" by (rule rep_val_Desc_E[OF rep' nf])
  have dom: "fmdom elems = fset_of_list (all_indices sizes)" by (rule rep_val_Desc_E[OF rep' nf])
  have sv: "sizes_valid sizes" by (rule rep_val_Desc_E[OF rep' nf])
  have dok: "desc_dims_ok enc sizes bs" by (rule rep_val_Desc_E[OF rep' nf])
  have ds: "desc_sizes enc (length dims) bs = Some sizes"
    using desc_sizes_of_dims_ok[OF venc sv dok] RepVal.sizes_match_dims_length[OF m] by simp
  let ?esz = "gsz genv enc ety"
  from rho[unfolded ty v] nf obtain blk off where
    dp: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk off)"
    and alt: "rho = (MP_Addr blk off, ?esz * sizes_count sizes)
              \<or> (\<exists>data idx ve. mem_read mem (MP_Addr blk off) (?esz * sizes_count sizes) = Some data
                    \<and> fmlookup elems idx = Some ve
                    \<and> rho \<in> reach_ranges genv enc mem ety ve (slice (elem_offset ?esz sizes idx) ?esz data))"
    by (auto split: option.splits MPtr.splits)
  have dpp: "desc_ptr enc bs = Some (MP_Addr blk off)" unfolding desc_ptr_def by (rule dp)
  have wr: "wr_range ty q bs = (MP_Addr blk off, ?esz * sizes_count sizes)"
    unfolding ty by (rule wr_range_desc[OF False[unfolded ty] dpp ds])
  from alt show ?thesis
  proof (elim disjE exE conjE)
    assume "rho = (MP_Addr blk off, ?esz * sizes_count sizes)"
    then show ?thesis using wr by simp
  next
    fix data idx ve
    assume rdd: "mem_read mem (MP_Addr blk off) (?esz * sizes_count sizes) = Some data"
      and lk: "fmlookup elems idx = Some ve"
      and rin: "rho \<in> reach_ranges genv enc mem ety ve (slice (elem_offset ?esz sizes idx) ?esz data)"
    have cnt: "sizes_count sizes \<noteq> 0" using no_elems_of_count_0[OF dom, of idx] lk by auto
    have "(MP_Addr b' o', snd rho) \<in> reach_ranges genv enc mem ety ve (slice (elem_offset ?esz sizes idx) ?esz data)"
      using rin A by (metis prod.collapse)
    then have be: "b' \<in> reach_blocks genv enc mem ety ve (slice (elem_offset ?esz sizes idx) ?esz data)"
      unfolding reach_ranges_blocks by blast
    from own[unfolded ty v] nf dp cnt rdd lk
    have "blk \<notin> reach_blocks genv enc mem ety ve (slice (elem_offset ?esz sizes idx) ?esz data)" by simp
    with be have ne: "b' \<noteq> blk" by blast
    have "b' \<in> reach_blocks genv enc mem ty v bs" unfolding ty v using nf dp rdd lk be by auto
    then show ?thesis unfolding wr_reach_def using False dpp ne by simp
  qed
qed

section \<open>The root of the tree of a lazy reference\<close>

(* The path of the root of a lazy reference's tree is the path of the
   reference without its last ll_steps steps, in whatever state the tree is
   read. *)
lemma ll_at_base:
  fixes ms :: "'w MState"
  shows "(rep :: VarRep) = rep"
    and "ll_at fm tyargs ms ll (r, ty, path)
         \<Longrightarrow> \<exists>pb pv. path = pb @ pv \<and> length pv = ll_steps ll \<and> rep_at fm tyargs ms (ll_base ll) (r, ty, pb)"
proof (induction rep and ll arbitrary: and path)
  case (LL_Base rep sty)
  then show ?case by simp
next
  case (LL_Field ll f sty)
  from LL_Field.prems obtain path1 where p: "path = path1 @ [LVPath_RecordProj f]"
    and la: "ll_at fm tyargs ms ll (r, ty, path1)" by auto
  from LL_Field.IH[OF la] obtain pb pv where p1: "path1 = pb @ pv" and ln: "length pv = ll_steps ll"
    and rb: "rep_at fm tyargs ms (ll_base ll) (r, ty, pb)" by blast
  have "path = pb @ (pv @ [LVPath_RecordProj f])" unfolding p p1 by simp
  moreover have "length (pv @ [LVPath_RecordProj f]) = ll_steps (LL_Field ll f sty)" using ln by simp
  ultimately show ?case using rb by (metis ll_base.simps(2))
next
  case (LL_Payload ll c sty)
  from LL_Payload.prems obtain path1 where p: "path = path1 @ [LVPath_VariantProj c]"
    and la: "ll_at fm tyargs ms ll (r, ty, path1)" by auto
  from LL_Payload.IH[OF la] obtain pb pv where p1: "path1 = pb @ pv" and ln: "length pv = ll_steps ll"
    and rb: "rep_at fm tyargs ms (ll_base ll) (r, ty, pb)" by blast
  have "path = pb @ (pv @ [LVPath_VariantProj c])" unfolding p p1 by simp
  moreover have "length (pv @ [LVPath_VariantProj c]) = ll_steps (LL_Payload ll c sty)" using ln by simp
  ultimately show ?case using rb by (metis ll_base.simps(3))
next
  case (LL_Index ll vs sty)
  from LL_Index.prems obtain path1 idx where p: "path = path1 @ [LVPath_ArrayProj idx]"
    and la: "ll_at fm tyargs ms ll (r, ty, path1)" by auto
  from LL_Index.IH[OF la] obtain pb pv where p1: "path1 = pb @ pv" and ln: "length pv = ll_steps ll"
    and rb: "rep_at fm tyargs ms (ll_base ll) (r, ty, pb)" by blast
  have "path = pb @ (pv @ [LVPath_ArrayProj idx])" unfolding p p1 by simp
  moreover have "length (pv @ [LVPath_ArrayProj idx]) = ll_steps (LL_Index ll vs sty)" using ln by simp
  ultimately show ?case using rb by (metis ll_base.simps(4))
next
  case (LL_Cast ll sty)
  from LL_Cast.prems obtain path1 dims where p: "path = path1 @ [LVPath_ArrayCast dims]"
    and la: "ll_at fm tyargs ms ll (r, ty, path1)" by auto
  from LL_Cast.IH[OF la] obtain pb pv where p1: "path1 = pb @ pv" and ln: "length pv = ll_steps ll"
    and rb: "rep_at fm tyargs ms (ll_base ll) (r, ty, pb)" by blast
  have "path = pb @ (pv @ [LVPath_ArrayCast dims])" unfolding p p1 by simp
  moreover have "length (pv @ [LVPath_ArrayCast dims]) = ll_steps (LL_Cast ll sty)" using ln by simp
  ultimately show ?case using rb by (metis ll_base.simps(5))
qed simp_all

section \<open>The data of a descriptor node\<close>

lemma gnode_desc_sizes:
  assumes nd: "gnode mem (CoreTy_Array ety dims) q v bs" and nf: "\<not> dims_all_fixed dims"
  shows "\<exists>sizes. desc_sizes enc (length dims) bs = Some sizes"
proof -
  note rep = gnodeD(2)[OF nd]
  from rep obtain al sizes0 elems where v: "v = CV_Array al sizes0 elems" by (cases v) simp_all
  note rep' = rep[unfolded v]
  have m: "sizes_match_dims sizes0 dims" by (rule rep_val_Desc_E[OF rep' nf])
  have sv: "sizes_valid sizes0" by (rule rep_val_Desc_E[OF rep' nf])
  have dok: "desc_dims_ok enc sizes0 bs" by (rule rep_val_Desc_E[OF rep' nf])
  have "desc_sizes enc (length dims) bs = Some sizes0"
    using desc_sizes_of_dims_ok[OF venc sv dok] RepVal.sizes_match_dims_length[OF m] by simp
  then show ?thesis by blast
qed

(* The data of a descriptor whose pointer is not null can be read. *)
lemma gnode_desc_data:
  assumes nd: "gnode mem (CoreTy_Array ety dims) q v bs" and nf: "\<not> dims_all_fixed dims"
    and dp: "desc_ptr enc bs = Some p" and pn: "p \<noteq> MP_Null"
    and ds: "desc_sizes enc (length dims) bs = Some sizes"
  shows "\<exists>data. mem_read mem p (gsz genv enc ety * sizes_count sizes) = Some data"
proof -
  note rep = gnodeD(2)[OF nd]
  from rep obtain al sizes0 elems where v: "v = CV_Array al sizes0 elems" by (cases v) simp_all
  let ?esz = "gsz genv enc ety"
  from rep_val_Desc_E[OF rep[unfolded v] nf] obtain p0 where
    D: "sizes_match_dims sizes0 dims" "fmdom elems = fset_of_list (all_indices sizes0)"
       "sizes_valid sizes0" "sizes_count sizes0 < u64_max" "?esz * sizes_count sizes0 < u64_max"
       "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes0 bs"
       "take (enc_ptr_size enc) bs = encode_ptr enc p0"
    and empty: "sizes_count sizes0 = 0 \<Longrightarrow> p0 = MP_Null"
    and nonempty: "sizes_count sizes0 \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p0
                       (?esz * sizes_count sizes0) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val genv enc hmap mem ety v (slice (elem_offset ?esz sizes0 idx) ?esz data))"
    by blast
  have ptr: "desc_ptr enc bs = Some p0" by (rule desc_ptr_of_take[OF venc D(8)])
  have szs: "desc_sizes enc (length dims) bs = Some sizes0"
    using desc_sizes_of_dims_ok[OF venc D(3) D(7)] RepVal.sizes_match_dims_length[OF D(1)] by simp
  from ptr dp have pe: "p0 = p" by simp
  from szs ds have se: "sizes0 = sizes" by simp
  have cnt: "sizes_count sizes0 \<noteq> 0" using empty pe pn by blast
  from nonempty[OF cnt] show ?thesis unfolding pe se by (auto simp: data_region_ok_def)
qed


section \<open>The type after a step that is no cast\<close>

lemma okty_step_complete:
  assumes ok: "okty ty1" and tps: "type_at_path genv ty1 [s] = Some ty2" and nc: "\<not> is_cast s"
  shows "is_complete_type ty2"
proof -
  from nc have ns: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" by (auto simp: is_cast_iff)
  show ?thesis
  proof (cases "is_complete_type ty1")
    case True
    show ?thesis by (rule type_at_step_complete[OF True tps ns])
  next
    case False
    with ok obtain ety dims where ty1: "ty1 = CoreTy_Array ety dims" and ce: "is_complete_type ety"
      unfolding okty_def array_of_complete_def by blast
    from tps[unfolded ty1] ns have "ty2 = ety" by (cases s) (auto split: if_splits)
    with ce show ?thesis by simp
  qed
qed

lemma okty_path_last:
  assumes ok: "okty ty" and tp: "type_at_path genv ty c = Some tyc" and cne: "c \<noteq> []"
    and ncl: "\<not> is_cast (last c)"
  shows "is_complete_type tyc"
proof -
  from tp cne have "type_at_path genv ty (butlast c @ [last c]) = Some tyc" by simp
  then obtain ty1 where t1: "type_at_path genv ty (butlast c) = Some ty1"
    and ts: "type_at_path genv ty1 [last c] = Some tyc"
    unfolding PlaceOf.type_at_path_append by (auto split: option.splits)
  show ?thesis by (rule okty_step_complete[OF okty_path[OF ok t1] ts ncl])
qed

end

end
