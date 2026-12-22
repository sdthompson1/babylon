theory SimCallCore
  imports SimCallClaim
begin

(* ========================================================================== *)
(* Stage 6c: Core's side of a call of a function with a body, any parameters  *)
(* (minic/DESIGN.md, section 12.6)                                            *)
(* ========================================================================== *)

(* call_core_pure (SimCallStep.thy) is Core's side of a call all of whose
   parameters are by value. This is the same for any parameters, as the
   statement form of the call claim (call_stmt_sim) needs it: every argument
   is evaluated as a writable lvalue and as a term, in the caller's state;
   the argument of a ref parameter resolved to a location; and the call
   passed the aliasing check, which compares the locations that the
   arguments resolve to in the mode that is not writable (call_core).

   And the arguments on the MiniC side with their locations
   (call_args_loc): an argument that Core resolves as an lvalue, whether it
   is passed to a ref parameter or by value, is at a place of the location
   that it resolved to. The callee's frame needs this of both kinds: a ref
   argument is a target, and a by-value argument that is an lvalue is a
   const cell whose region lies inside a cell of the caller. *)

section \<open>An lvalue that resolves and evaluates\<close>

(* Core evaluates an argument as an lvalue and as a term, at the same fuel.
   When both succeed, the path that the lvalue resolved to is valid in the
   cell, and the value there is the value of the term. This is the premise
   of the lvalue claim (lvalue_sim) for a ref argument, and for a by-value
   argument that is an lvalue. *)
lemma lvalue_value_path:
  "interp_lvalue d k w st lv = Inr (adr, path) \<Longrightarrow> interp_term d k st lv = Inr v
   \<Longrightarrow> get_value_at_path (IS_Store st ! adr) path = Inr v"
proof (induction k arbitrary: lv adr path v)
  case 0
  then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases lv)
    case (CoreTm_Var x)
    from Suc.prems show ?thesis unfolding CoreTm_Var
      by (auto split: if_splits option.splits prod.splits)
  next
    case (CoreTm_RecordProj t f)
    from Suc.prems(1) obtain p where l: "interp_lvalue d k w st t = Inr (adr, p)"
      and path: "path = p @ [LVPath_RecordProj f]"
      unfolding CoreTm_RecordProj by (auto split: sum.splits)
    from Suc.prems(2) obtain flds where e: "interp_term d k st t = Inr (CV_Record flds)"
      and mo: "map_of flds f = Some v"
      unfolding CoreTm_RecordProj by (auto split: sum.splits CoreValue.splits option.splits)
    from Suc.IH[OF l e] show ?thesis unfolding path get_value_at_path_snoc using mo by simp
  next
    case (CoreTm_VariantProj t c)
    from Suc.prems(1) obtain p where l: "interp_lvalue d k w st t = Inr (adr, p)"
      and path: "path = p @ [LVPath_VariantProj c]"
      unfolding CoreTm_VariantProj by (auto split: sum.splits)
    from Suc.prems(2) have e: "interp_term d k st t = Inr (CV_Variant c v)"
      unfolding CoreTm_VariantProj by (auto split: sum.splits CoreValue.splits if_splits)
    from Suc.IH[OF l e] show ?thesis unfolding path get_value_at_path_snoc by simp
  next
    case (CoreTm_ArrayProj t idx)
    from Suc.prems(1) obtain p ivals indices where l: "interp_lvalue d k w st t = Inr (adr, p)"
      and iv: "value_position_list st (interp_term_list d k st idx) = Inr ivals"
      and ii: "interpret_index_vals ivals = Inr indices"
      and path: "path = p @ [LVPath_ArrayProj indices]"
      unfolding CoreTm_ArrayProj by (auto split: sum.splits)
    from Suc.prems(2) iv ii obtain al sizes elems where e: "interp_term d k st t = Inr (CV_Array al sizes elems)"
      and lk: "fmlookup elems indices = Some v"
      unfolding CoreTm_ArrayProj by (auto split: sum.splits CoreValue.splits option.splits)
    from Suc.IH[OF l e] show ?thesis unfolding path get_value_at_path_snoc using lk by simp
  next
    case (CoreTm_Cast ty t)
    from Suc.prems(1) obtain ety dims p where ty: "ty = CoreTy_Array ety dims"
      and l: "interp_lvalue d k w st t = Inr (adr, p)" and path: "path = p @ [LVPath_ArrayCast dims]"
      unfolding CoreTm_Cast by (auto split: sum.splits CoreType.splits)
    from Suc.prems(2) obtain v1 where e: "interp_term d k st t = Inr v1"
      and cv: "cast_value (CoreTy_Array ety dims) v1 = Inr v"
      unfolding CoreTm_Cast ty by (auto simp: Let_def split: sum.splits)
    from Suc.IH[OF l e] show ?thesis
      unfolding path get_value_at_path_snoc using cast_value_step_get[OF cv] by simp
  qed (use Suc.prems in simp_all)
qed


context codegen_sim
begin

(* The aliasing check, argument by argument. *)
lemma call_args_alias_NoneD:
  assumes na: "call_args_alias ifargs lvs = None"
    and i: "i < length ifargs" and j: "j < length ifargs" and ne: "i \<noteq> j"
    and rf: "fst (snd (ifargs ! i)) = Ref \<or> fst (snd (ifargs ! j)) = Ref"
    and l1: "lvs ! i = Inr l1" and l2: "lvs ! j = Inr l2"
  shows "\<not> lvalues_alias l1 l2"
proof
  assume al: "lvalues_alias l1 l2"
  have "pair_alias ifargs lvs i j" unfolding pair_alias_iff using ne rf l1 l2 al by blast
  then have "args_alias ifargs lvs" unfolding args_alias_iff using i j by blast
  with na show False unfolding call_args_alias_def by (simp split: if_splits)
qed

(* The call up to the point where the callee matters, for a function with a
   body and for an extern function alike: the function that the
   interpreter's state has for the name, the arguments, the state stn that a
   body would start in, and what call_body made of it. *)
lemma call_core_any:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cf: "fmlookup (CM_Functions m) f = Some cf"
    and call: "interp_function_call d (Suc k) st f tys args = Inr (st', v)"
  shows "\<exists>ifn rrs vs stn.
           fmlookup (IS_Functions st) f = Some ifn
           \<and> map fst (IF_Args ifn) = CF_Args cf \<and> length (IF_Args ifn) = length (FI_TmArgs info)
           \<and> (\<forall>i < length (IF_Args ifn). fst (snd (IF_Args ifn ! i)) = fst (snd (FI_TmArgs info ! i)))
           \<and> length rrs = length (FI_TmArgs info) \<and> length vs = length (FI_TmArgs info)
           \<and> length args = length (FI_TmArgs info)
           \<and> (\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i))
           \<and> (\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i))
           \<and> (\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p)))
           \<and> (\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                 (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                 interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                 interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2)
           \<and> fold process_one_arg (zip (IF_Args ifn) (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn
           \<and> call_body (interp_statement_list d k) st ifn (map (apply_subst (IS_TyArgs st)) tys)
               rrs (map Inr vs) stn = Inr (st', v)"
proof -
  from funs_relD[OF fr_funs[OF fr] cf] obtain ifn where ifl: "fmlookup (IS_Functions st) f = Some ifn"
    and ifnm: "map fst (IF_Args ifn) = CF_Args cf" and ifd: "IF_Decreases ifn = None"
    by blast
  \<comment> \<open>the function has no decreases-term, so the call is not checked\<close>
  have nd: "\<forall>g. fmlookup (IS_Functions st) f = Some g \<longrightarrow> IF_Decreases g = None"
    using ifl ifd by simp
  have "funs_exist_in_state st (CG_TyEnv cg)" using fr_matches[OF fr] unfolding state_matches_env_def by blast
  from this[unfolded funs_exist_in_state_def, rule_format, OF info] ifl
  have ifm: "fun_info_matches_interp_fun (CG_TyEnv cg) info ifn" by simp
  from ifm have ita: "IF_TyArgs ifn = FI_TyArgs info"
    and la2: "list_all2 (\<lambda>(_, vor1, gh1) (_, vor2, gh2). vor1 = vor2 \<and> gh1 = gh2) (FI_TmArgs info) (IF_Args ifn)"
    unfolding fun_info_matches_interp_fun_def by simp_all
  have ial: "length (IF_Args ifn) = length (FI_TmArgs info)" using list_all2_lengthD[OF la2] by simp
  have ngp: "no_ghost_params info" by (rule fr_no_ghost_params[OF fr info])
  have flags: "fst (snd (IF_Args ifn ! i)) = fst (snd (FI_TmArgs info ! i)) \<and> snd (snd (IF_Args ifn ! i)) = NotGhost"
    if i: "i < length (IF_Args ifn)" for i
  proof -
    have i': "i < length (FI_TmArgs info)" using i ial by simp
    from la2 i' have mm: "(\<lambda>(_, vor1, gh1) (_, vor2, gh2). vor1 = vor2 \<and> gh1 = gh2) (FI_TmArgs info ! i) (IF_Args ifn ! i)"
      by (simp add: list_all2_conv_all_nth)
    have mem: "FI_TmArgs info ! i \<in> set (FI_TmArgs info)" using i' by simp
    from ngp mem have b: "snd (snd (FI_TmArgs info ! i)) = NotGhost"
      unfolding no_ghost_params_def by (auto simp: list_all_iff split_beta)
    from mm b show ?thesis by (auto simp: split_beta)
  qed
  show ?thesis
  proof (rule interp_function_call_no_decreases_InrE[OF call nd])
    fix ifn' pre
    assume l': "fmlookup (IS_Functions st) f = Some ifn'"
      and alen': "length args = length (IF_Args ifn')" and tlen': "length tys = length (IF_TyArgs ifn')"
      and fold': "fold process_one_arg
           (zip (IF_Args ifn')
                (zip (map_args (interp_writable_lvalue d k) st (IF_Args ifn') args)
                     (map_args (interp_term d k) st (IF_Args ifn') args)))
           (Inr (st \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                         IS_TyArgs := fmap_of_list (zip (IF_TyArgs ifn')
                                        (map (apply_subst (IS_TyArgs st)) tys)) \<rparr>))
         = Inr pre"
      and cb': "call_body (interp_statement_list d k) st ifn'
           (map (apply_subst (IS_TyArgs st)) tys)
           (map_args (interp_writable_lvalue d k) st (IF_Args ifn') args)
           (map_args (interp_term d k) st (IF_Args ifn') args) pre = Inr (st', v)"
    have e: "ifn' = ifn" using l' ifl by simp
    let ?refR = "map_args (interp_writable_lvalue d k) st (IF_Args ifn) args"
    let ?valR = "map_args (interp_term d k) st (IF_Args ifn) args"
    let ?lvR = "map_args (interp_lvalue d k False) st (IF_Args ifn) args"
    have alen: "length args = length (IF_Args ifn)" using alen' unfolding e .
    have cl: "st \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                    IS_TyArgs := fmap_of_list (zip (IF_TyArgs ifn) (map (apply_subst (IS_TyArgs st)) tys)) \<rparr>
              = cleared st info tys"
      unfolding cleared_def callee_tyargs_def ita ..
    have fold: "fold process_one_arg (zip (IF_Args ifn) (zip ?refR ?valR)) (Inr (cleared st info tys)) = Inr pre"
      using fold' unfolding e cl .
    have cb: "call_body (interp_statement_list d k) st ifn (map (apply_subst (IS_TyArgs st)) tys)
                ?refR ?valR pre = Inr (st', v)"
      using cb' unfolding e .
    \<comment> \<open>no parameter is ghost: every argument is evaluated in the caller's state\<close>
    have nth: "?valR ! i = interp_term d k st (args ! i)"
              "?refR ! i = interp_lvalue d k True st (args ! i)"
              "?lvR ! i = interp_lvalue d k False st (args ! i)"
      if i: "i < length args" for i
    proof -
      have i': "i < length (IF_Args ifn)" using i alen by simp
      obtain n vr g where a: "IF_Args ifn ! i = (n, vr, g)" by (rule prod_cases3)
      from flags[OF i'] a have g: "g = NotGhost" by simp
      show "?valR ! i = interp_term d k st (args ! i)" using i i' by (simp add: a g)
      show "?refR ! i = interp_lvalue d k True st (args ! i)" using i i' by (simp add: a g)
      show "?lvR ! i = interp_lvalue d k False st (args ! i)" using i i' by (simp add: a g)
    qed
    have lR: "length ?refR = length (IF_Args ifn)" "length ?valR = length (IF_Args ifn)" using alen by simp_all
    note inv = fold_process_one_arg_inr_inversion[OF fold lR(1)[symmetric] lR(2)[symmetric]]
    from inv have inr: "\<forall>i < length (IF_Args ifn). \<exists>w. ?valR ! i = Inr w" by blast
    define vs where "vs = map projr ?valR"
    have mv: "map Inr vs = ?valR"
    proof (rule nth_equalityI)
      show "length (map Inr vs) = length ?valR" by (simp add: vs_def)
      fix i assume "i < length (map Inr vs)"
      then have i: "i < length (IF_Args ifn)" using lR(2) by (simp add: vs_def)
      from inr[rule_format, OF i] obtain w where w: "?valR ! i = Inr w" by blast
      show "map Inr vs ! i = ?valR ! i" using i lR(2) by (simp add: vs_def w)
    qed
    have lvs: "length vs = length (FI_TmArgs info)" using lR(2) ial by (simp add: vs_def)
    have evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    proof (intro allI impI)
      fix i assume i: "i < length args"
      have "?valR ! i = Inr (vs ! i)" by (subst mv[symmetric]) (use i alen ial lvs in simp)
      then show "interp_term d k st (args ! i) = Inr (vs ! i)" using nth(1)[OF i] by simp
    qed
    have rnth: "\<forall>i < length args. ?refR ! i = interp_lvalue d k True st (args ! i)"
      using nth(2) by blast
    have refs: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. ?refR ! i = Inr (a, p))"
    proof (intro allI impI)
      fix i assume i: "i < length args" and r: "fst (snd (FI_TmArgs info ! i)) = Ref"
      have i': "i < length (IF_Args ifn)" using i alen by simp
      from flags[OF i'] r have "fst (snd (IF_Args ifn ! i)) = Ref" by simp
      with inv[rule_format, OF i'] show "\<exists>a p. ?refR ! i = Inr (a, p)" by blast
    qed
    \<comment> \<open>the aliasing check\<close>
    have na: "call_args_alias (IF_Args ifn) ?lvR = None"
      by (rule interp_function_call_Inr_no_alias[OF call ifl])
    have noal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                 (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                 interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                 interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    proof (intro allI impI)
      fix i j l1 l2
      assume i: "i < length args" and j: "j < length args" and ne: "i \<noteq> j"
        and rf: "fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref"
        and l1: "interp_lvalue d k False st (args ! i) = Inr l1"
        and l2: "interp_lvalue d k False st (args ! j) = Inr l2"
      have i': "i < length (IF_Args ifn)" and j': "j < length (IF_Args ifn)" using i j alen by simp_all
      have rf': "fst (snd (IF_Args ifn ! i)) = Ref \<or> fst (snd (IF_Args ifn ! j)) = Ref"
        using rf flags[OF i'] flags[OF j'] by simp
      show "\<not> lvalues_alias l1 l2"
        by (rule call_args_alias_NoneD[OF na i' j' ne rf' l1[folded nth(3)[OF i]] l2[folded nth(3)[OF j]]])
    qed
    have ifv: "\<forall>i < length (IF_Args ifn). fst (snd (IF_Args ifn ! i)) = fst (snd (FI_TmArgs info ! i))"
      using flags by blast
    have lrr: "length ?refR = length (FI_TmArgs info)" using lR(1) ial by simp
    have fold2: "fold process_one_arg (zip (IF_Args ifn) (zip ?refR (map Inr vs))) (Inr (cleared st info tys)) = Inr pre"
      unfolding mv by (rule fold)
    have cb2: "call_body (interp_statement_list d k) st ifn (map (apply_subst (IS_TyArgs st)) tys)
                 ?refR (map Inr vs) pre = Inr (st', v)"
      unfolding mv by (rule cb)
    show ?thesis
      by (rule exI[of _ ifn], rule exI[of _ ?refR], rule exI[of _ vs], rule exI[of _ pre])
         (intro conjI ifl ifnm ial ifv lrr lvs alen[unfolded ial] rnth evs refs noal fold2 cb2)
  qed
qed

(* A successful call of a function with a body: the arguments, the state
   that the body starts in, the body's run to a `return`, the check of the
   returned value, the check of the owners at the end of the body
   (leave_scope: none holds an allocated value), and the state handed
   back. *)
lemma call_core:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
    and call: "interp_function_call d (Suc k) st f tys args = Inr (st', v)"
  shows "\<exists>ifargs rrs vs stn post.
           map fst ifargs = CF_Args cf \<and> length ifargs = length (FI_TmArgs info)
           \<and> (\<forall>i < length ifargs. fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i)))
           \<and> length rrs = length (FI_TmArgs info) \<and> length vs = length (FI_TmArgs info)
           \<and> length args = length (FI_TmArgs info)
           \<and> (\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i))
           \<and> (\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i))
           \<and> (\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p)))
           \<and> (\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                 (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                 interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                 interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2)
           \<and> fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn
           \<and> interp_statement_list d k stn body = Inr (Return post v)
           \<and> value_position st (Inr v) = Inr v \<and> st' = restore_scope st post
           \<and> \<not> scope_leaks st post"
proof -
  from call_core_any[OF fr info cf call] obtain ifn rrs vs pre where
    ifl: "fmlookup (IS_Functions st) f = Some ifn"
    and ifnm: "map fst (IF_Args ifn) = CF_Args cf" and ial: "length (IF_Args ifn) = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (IF_Args ifn). fst (snd (IF_Args ifn ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)" and lvs: "length vs = length (FI_TmArgs info)"
    and alen: "length args = length (FI_TmArgs info)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and refs: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p))"
    and noal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                 (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                 interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                 interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and fold: "fold process_one_arg (zip (IF_Args ifn) (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr pre"
    and cb: "call_body (interp_statement_list d k) st ifn (map (apply_subst (IS_TyArgs st)) tys)
               rrs (map Inr vs) pre = Inr (st', v)"
    by (elim exE conjE)
  from funs_relD[OF fr_funs[OF fr] cf] obtain ifn2 where ifl2: "fmlookup (IS_Functions st) f = Some ifn2"
    and ifb0: "\<And>body. CF_Body cf = Some body \<Longrightarrow> IF_Body ifn2 = Inl body"
    by blast
  have ifb: "IF_Body ifn = Inl body" using ifb0[OF body] ifl ifl2 by simp
  from cb have "(case interp_statement_list d k pre body of
                   Inr (Return postCallState retVal) \<Rightarrow>
                     (case value_position st (Inr retVal) of
                        Inl err \<Rightarrow> Inl err
                      | Inr _ \<Rightarrow>
                          (case leave_scope st postCallState of
                             Inl err \<Rightarrow> Inl err
                           | Inr newState \<Rightarrow> Inr (newState, retVal)))
                 | Inr (Continue _) \<Rightarrow> Inl RuntimeError
                 | Inl err \<Rightarrow> Inl err) = Inr (st', v)"
    unfolding call_body_def ifb by simp
  then obtain post where xb: "interp_statement_list d k pre body = Inr (Return post v)"
    and vp: "value_position st (Inr v) = Inr v" and st': "st' = restore_scope st post"
    and nl: "\<not> scope_leaks st post"
    by (auto split: sum.splits ExecResult.splits dest: value_position_InrD)
  show ?thesis
    by (rule exI[of _ "IF_Args ifn"], rule exI[of _ rrs], rule exI[of _ vs], rule exI[of _ pre],
        rule exI[of _ post])
       (intro conjI ifnm ial ifv lrr lvs alen rrsdef evs refs noal fold xb vp st' nl)
qed



section \<open>The arguments, with the locations of those that are lvalues\<close>

lemma lv_place_keeps:
  fixes ms1 ms2 :: "'w MState"
  assumes "lv_place G fm ms1 adr path q" and "keeps G ms1 ms2"
  shows "lv_place G fm ms2 adr path q"
  using assms(1) unfolding lv_place_def by (rule place_of_agree[OF keeps_agree[OF assms(2)]])

(* Where the expression of an argument that is passed by pointer is, when
   Core resolves the argument as an lvalue (in either mode): at a place of
   the location, and it keeps evaluating to it. *)
definition arg_loc :: "nat \<Rightarrow> nat set \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreTerm \<Rightarrow> MExpr \<Rightarrow> bool" where
  "arg_loc k F fm st ms a e \<longleftrightarrow>
     (\<forall>w adr path. interp_lvalue d k w st a = Inr (adr, path) \<longrightarrow>
        adr < length (IS_Store st) \<and> stable F ms e
        \<and> (\<exists>q. eval_expr enc ms e = Some (MV_Ptr q) \<and> lv_place F fm ms adr path q))"

lemma arg_loc_keeps:
  fixes st :: "'w InterpState" and ms ms' :: "'w MState"
  assumes "arg_loc k F fm st ms a e" and "keeps F ms ms'" and "F \<subseteq> F'"
  shows "arg_loc k F' fm st ms' a e"
  unfolding arg_loc_def
proof (intro allI impI)
  fix w adr path assume lv: "interp_lvalue d k w st a = Inr (adr, path)"
  from assms(1)[unfolded arg_loc_def, rule_format, OF lv] obtain q where a: "adr < length (IS_Store st)"
    and stb: "stable F ms e" and ev: "eval_expr enc ms e = Some (MV_Ptr q)"
    and lp: "lv_place F fm ms adr path q" by blast
  note sk = stable_keeps[OF stb assms(2)]
  have lp': "lv_place F' fm ms' adr path q"
    by (rule lv_place_mono[OF lv_place_keeps[OF lp assms(2)] assms(3)])
  show "adr < length (IS_Store st) \<and> stable F' ms' e
        \<and> (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q) \<and> lv_place F' fm ms' adr path q)"
    using a stable_mono[OF sk(1) assms(3)] sk(2) ev lp' by auto
qed

(* call_args_sim (SimCallArgs.thy) with the locations: the statements of the
   arguments run one after another, and in the state after the last one
   every result is valid (arg_ok) and every argument that is passed by
   pointer and resolves as an lvalue is at a place of its location. The two
   facts about one argument come from the place claim and from the lvalue
   claim, about the same statements; a run has one result. *)
lemma call_args_loc:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes T: "\<And>tm. term_sim k tm" and PL: "\<And>tm. place_sim k tm" and LV: "\<And>tm. lvalue_sim k tm"
  shows "cg_mapM (lower_arg cg) (zip args ps) s = Inr (argsL, s')
    \<Longrightarrow> frame_rel cg fm st ms \<Longrightarrow> names_ok ms s
    \<Longrightarrow> length ps = length args \<Longrightarrow> length tys = length args \<Longrightarrow> length vs = length args
    \<Longrightarrow> \<forall>i < length args. core_term_type (CG_TyEnv cg) NotGhost (args ! i) = Some (tys ! i)
                           \<and> term_szok cg st (args ! i) \<and> interp_term d k st (args ! i) = Inr (vs ! i)
    \<Longrightarrow> \<exists>ms'. runs ctx ms (concat (map fst argsL)) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
            \<and> length argsL = length args
            \<and> (\<forall>i < length args. arg_ok (FM_Foot fm \<union> new_blocks ms ms') st ms'
                                    (fst (ps ! i)) (fst (snd (ps ! i))) (snd (argsL ! i)) (tys ! i) (vs ! i))
            \<and> (\<forall>i < length args. param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow>
                    arg_loc k (FM_Foot fm \<union> new_blocks ms ms') fm st ms' (args ! i) (snd (argsL ! i)))"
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
            \<and> arg_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 pty vor e1 ty1 v1
            \<and> (param_by_ptr pty vor \<longrightarrow> arg_loc k (FM_Foot fm \<union> new_blocks ms ms1) fm st ms1 a e1)"
  proof (cases "param_by_ptr pty vor")
    case True
    with low1 have la: "lower_addr cg a s = Inr ((S1, e1), s1)" unfolding r1 by simp
    from place_simD[OF PL la fr nm ty1 sz1 ev1] obtain ms1 where
      run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
      and po: "place_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 ty1 v1"
      by blast
    have al: "arg_loc k (FM_Foot fm \<union> new_blocks ms ms1) fm st ms1 a e1"
      unfolding arg_loc_def
    proof (intro allI impI)
      fix w adr path assume lv: "interp_lvalue d k w st a = Inr (adr, path)"
      note gv = lvalue_value_path[OF lv ev1]
      from lvalue_simD[OF LV la fr nm ty1 sz1 lv gv] obtain ms1' q where
        run1': "runs ctx ms S1 ms1' MO_Normal" and a: "adr < length (IS_Store st)"
        and stb: "stable (FM_Foot fm \<union> new_blocks ms ms1') ms1' e1"
        and ev: "eval_expr enc ms1' e1 = Some (MV_Ptr q)"
        and lp: "lv_place (FM_Foot fm \<union> new_blocks ms ms1') fm ms1' adr path q"
        by blast
      have eq: "ms1' = ms1" by (rule runs_det(1)[OF run1' run1])
      show "adr < length (IS_Store st) \<and> stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 e1
            \<and> (\<exists>q. eval_expr enc ms1 e1 = Some (MV_Ptr q)
                    \<and> lv_place (FM_Foot fm \<union> new_blocks ms ms1) fm ms1 adr path q)"
        using a stb ev lp unfolding eq by blast
    qed
    show ?thesis unfolding arg_ok_def using True run1 ext1 nm1 po al by auto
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
    and al1: "param_by_ptr pty vor \<longrightarrow> arg_loc k (FM_Foot fm \<union> new_blocks ms ms1) fm st ms1 a e1"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  \<comment> \<open>the others\<close>
  from Cons.IH[OF low2 fr1 nm1 lps ltys lvs rest] obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs')) ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and nm2: "names_ok ms2 s'" and len2: "length rs' = length args"
    and ok2: "\<forall>i < length args. arg_ok (FM_Foot fm \<union> new_blocks ms1 ms2) st ms2
                                    (fst (ps' ! i)) (fst (snd (ps' ! i))) (snd (rs' ! i)) (tys' ! i) (vs' ! i)"
    and al2: "\<forall>i < length args. param_by_ptr (fst (ps' ! i)) (fst (snd (ps' ! i))) \<longrightarrow>
                arg_loc k (FM_Foot fm \<union> new_blocks ms1 ms2) fm st ms2 (args ! i) (snd (rs' ! i))"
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
  have al: "\<forall>i < length (a # args). param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i))) \<longrightarrow>
               arg_loc k (FM_Foot fm \<union> new_blocks ms ms2) fm st ms2 ((a # args) ! i) (snd (argsL ! i))"
  proof (intro allI impI)
    fix i assume i: "i < length (a # args)" and bp: "param_by_ptr (fst (ps ! i)) (fst (snd (ps ! i)))"
    show "arg_loc k (FM_Foot fm \<union> new_blocks ms ms2) fm st ms2 ((a # args) ! i) (snd (argsL ! i))"
    proof (cases i)
      case 0
      from bp have "param_by_ptr pty vor" unfolding 0 ps p by simp
      with al1 have a1: "arg_loc k (FM_Foot fm \<union> new_blocks ms ms1) fm st ms1 a e1" by simp
      show ?thesis unfolding 0 aL r1
        using arg_loc_keeps[OF a1 later_keeps[OF fr ext1 ext2] later_sub1[OF ext1 ext2]] by simp
    next
      case (Suc j)
      with i have j: "j < length args" by simp
      from bp have "param_by_ptr (fst (ps' ! j)) (fst (snd (ps' ! j)))" unfolding Suc ps by simp
      with al2 j have a2: "arg_loc k (FM_Foot fm \<union> new_blocks ms1 ms2) fm st ms2 (args ! j) (snd (rs' ! j))" by simp
      show ?thesis unfolding Suc aL
        using arg_loc_keeps[OF a2 keeps_refl later_sub2[OF ext1 ext2]] by simp
    qed
  qed
  show ?case using run ext nm2 ok al len2 unfolding aL by (intro exI[of _ ms2]) simp
qed

end

end
