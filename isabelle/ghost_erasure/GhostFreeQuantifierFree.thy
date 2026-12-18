theory GhostFreeQuantifierFree
  imports ErasedSteps GhostFree "../interpreter/CoreInterpTables"
    "../interpreter/MakeInterpStateCorrect"
begin

(* Ghost-free code is quantifier-free.

   CoreInterpTables.thy compares runs of the interpreter in states with
   different constructor tables, for code that has no Quantifier term and no
   Obtain statement (funs_quantifier_free). This theory shows that the state
   built from a well-typed, ghost-free module has such a function table
   (make_interp_state_funs_quantifier_free).

   Obtain is not a ghost-free statement. A Quantifier is excluded by typing:
   it has no type in NotGhost mode, and in a ghost-free module every term of a
   function body is typed in NotGhost mode, the arguments of calls included,
   since no function has a ghost parameter. *)


(* ========================================================================== *)
(* Terms *)
(* ========================================================================== *)

(* No function of the table has a ghost parameter. *)
definition sigs_no_ghost_params :: "(string, FunInfo) fmap \<Rightarrow> bool" where
  "sigs_no_ghost_params sigs \<longleftrightarrow>
     (\<forall>name info. fmlookup sigs name = Some info \<longrightarrow> no_ghost_params info)"

(* A term that is typed in NotGhost mode, where no function has a ghost
   parameter, has no quantifier in it. *)
lemma notghost_typed_quantifier_free:
  assumes "notghost_typed env tm" and "sigs_no_ghost_params (TE_Functions env)"
  shows "core_term_quantifier_free tm"
  using assms
proof (induction tm arbitrary: env)
  case (CoreTm_LitArray ty tms)
  from notghost_typed_LitArray[OF CoreTm_LitArray.prems(1)] CoreTm_LitArray.IH
       CoreTm_LitArray.prems(2)
  show ?case by (auto simp: list_all_iff)
next
  case (CoreTm_Cast ty tm)
  from CoreTm_Cast.IH[OF notghost_typed_Cast[OF CoreTm_Cast.prems(1)] CoreTm_Cast.prems(2)]
  show ?case by simp
next
  case (CoreTm_Unop op tm)
  from CoreTm_Unop.IH[OF notghost_typed_Unop[OF CoreTm_Unop.prems(1)] CoreTm_Unop.prems(2)]
  show ?case by simp
next
  case (CoreTm_Binop op lhs rhs)
  from CoreTm_Binop.IH(1)[OF notghost_typed_Binop(1)[OF CoreTm_Binop.prems(1)]
                             CoreTm_Binop.prems(2)]
       CoreTm_Binop.IH(2)[OF notghost_typed_Binop(2)[OF CoreTm_Binop.prems(1)]
                             CoreTm_Binop.prems(2)]
  show ?case by simp
next
  case (CoreTm_Let x rhs body)
  from notghost_typed_Let[OF CoreTm_Let.prems(1)] obtain rhsTy where
    r: "core_term_type env NotGhost rhs = Some rhsTy" and
    b: "notghost_typed
          (env \<lparr> TE_LocalVars := fmupd x rhsTy (TE_LocalVars env),
                 TE_GhostLocals := fminus (TE_GhostLocals env) {|x|},
                 TE_ConstLocals := finsert x (TE_ConstLocals env) \<rparr>)
          body"
    by blast
  have "core_term_quantifier_free rhs"
    by (rule CoreTm_Let.IH(1)[OF notghost_typedI[OF r] CoreTm_Let.prems(2)])
  moreover have "core_term_quantifier_free body"
    by (rule CoreTm_Let.IH(2)[OF b]) (simp add: CoreTm_Let.prems(2))
  ultimately show ?case by simp
next
  case (CoreTm_Quantifier q x ty body)
  then show ?case by simp
next
  case (CoreTm_FunctionCall fn tys args)
  from notghost_typed_FunctionCall[OF CoreTm_FunctionCall.prems(1)] obtain info where
    lk: "fmlookup (TE_Functions env) fn = Some info" and
    ca: "call_args_notghost env info args"
    by blast
  from CoreTm_FunctionCall.prems(2) lk have ngp: "no_ghost_params info"
    by (simp add: sigs_no_ghost_params_def)
  have "core_term_quantifier_free a" if mem: "a \<in> set args" for a
  proof -
    from mem obtain i where i: "i < length args" and a: "args ! i = a"
      by (auto simp: in_set_conv_nth)
    obtain pty vr gh where p: "FI_TmArgs info ! i = (pty, vr, gh)"
      by (cases "FI_TmArgs info ! i")
    from call_args_notghost_length[OF ca] i have i': "i < length (FI_TmArgs info)" by simp
    from ngp i' p have "gh = NotGhost" by (auto simp: no_ghost_params_def list_all_length)
    with list_all2_nthD[OF ca[unfolded call_args_notghost_def] i] p a
    have "notghost_typed env a" by simp
    from CoreTm_FunctionCall.IH[OF mem this CoreTm_FunctionCall.prems(2)] show ?thesis .
  qed
  then show ?case by (simp add: list_all_iff)
next
  case (CoreTm_VariantCtor c tys payload)
  from CoreTm_VariantCtor.IH[OF notghost_typed_VariantCtor[OF CoreTm_VariantCtor.prems(1)]
                               CoreTm_VariantCtor.prems(2)]
  show ?case by simp
next
  case (CoreTm_Record flds)
  from notghost_typed_Record[OF CoreTm_Record.prems(1)]
  have nt: "list_all (notghost_typed env) (map snd flds)" .
  have "core_term_quantifier_free tm" if mem: "(n, tm) \<in> set flds" for n tm
  proof -
    from nt mem have "notghost_typed env tm" by (force simp: list_all_iff)
    from CoreTm_Record.IH[OF mem _ this CoreTm_Record.prems(2)] show ?thesis by simp
  qed
  then show ?case by (auto simp: list_all_iff)
next
  case (CoreTm_RecordProj tm fld)
  from CoreTm_RecordProj.IH[OF notghost_typed_RecordProj[OF CoreTm_RecordProj.prems(1)]
                              CoreTm_RecordProj.prems(2)]
  show ?case by simp
next
  case (CoreTm_VariantProj tm c)
  from CoreTm_VariantProj.IH[OF notghost_typed_VariantProj[OF CoreTm_VariantProj.prems(1)]
                               CoreTm_VariantProj.prems(2)]
  show ?case by simp
next
  case (CoreTm_ArrayProj arr idxs)
  note a = notghost_typed_ArrayProj(1)[OF CoreTm_ArrayProj.prems(1)]
  note i = notghost_typed_ArrayProj(2)[OF CoreTm_ArrayProj.prems(1)]
  have "core_term_quantifier_free arr"
    by (rule CoreTm_ArrayProj.IH(1)[OF a CoreTm_ArrayProj.prems(2)])
  moreover have "core_term_quantifier_free tm" if mem: "tm \<in> set idxs" for tm
  proof -
    from i mem have "notghost_typed env tm" by (simp add: list_all_iff)
    from CoreTm_ArrayProj.IH(2)[OF mem this CoreTm_ArrayProj.prems(2)] show ?thesis .
  qed
  ultimately show ?case by (simp add: list_all_iff)
next
  case (CoreTm_Match scrut arms)
  note s = notghost_typed_Match(1)[OF CoreTm_Match.prems(1)]
  note a = notghost_typed_Match(2)[OF CoreTm_Match.prems(1)]
  have "core_term_quantifier_free scrut"
    by (rule CoreTm_Match.IH(1)[OF s CoreTm_Match.prems(2)])
  moreover have "core_term_quantifier_free body" if mem: "(p, body) \<in> set arms" for p body
  proof -
    from mem have "body \<in> snd ` set arms" by force
    from a[OF this] have "notghost_typed env body" .
    from CoreTm_Match.IH(2)[OF mem _ this CoreTm_Match.prems(2)] show ?thesis by simp
  qed
  ultimately show ?case by (auto simp: list_all_iff)
next
  case (CoreTm_Sizeof tm)
  from CoreTm_Sizeof.IH[OF notghost_typed_Sizeof[OF CoreTm_Sizeof.prems(1)]
                          CoreTm_Sizeof.prems(2)]
  show ?case by simp
next
  case (CoreTm_Allocated tm)
  then show ?case by simp
qed simp_all

(* The arguments of a call made by a statement in NotGhost mode. *)
lemma impure_call_args_quantifier_free:
  assumes ty: "core_impure_call_type env NotGhost fnName tyArgs tmArgs = Some retTy"
    and sigs: "sigs_no_ghost_params (TE_Functions env)"
  shows "list_all core_term_quantifier_free tmArgs"
proof -
  from core_impure_call_type_fn_facts[OF ty] obtain info where
    facts: "fmlookup (TE_Functions env) fnName = Some info
            \<and> length tyArgs = length (FI_TyArgs info)
            \<and> list_all (is_well_kinded env) tyArgs
            \<and> list_all is_complete_type tyArgs
            \<and> (NotGhost = NotGhost \<longrightarrow> list_all (is_runtime_type env) tyArgs)
            \<and> (NotGhost = NotGhost \<longrightarrow> FI_Ghost info \<noteq> Ghost)
            \<and> length tmArgs = length (FI_TmArgs info)
            \<and> retTy = apply_subst (fmap_of_list (zip (FI_TyArgs info) tyArgs))
                                  (FI_ReturnType info)
            \<and> list_all2 (\<lambda>tm (expectedTy, mode). core_term_type env mode tm = Some expectedTy)
                 tmArgs
                 (zip (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs info) tyArgs)) ty)
                           (FI_TmArgs info))
                      (map (\<lambda>(_, _, gh). param_mode NotGhost gh) (FI_TmArgs info)))"
    by blast
  from facts have lk: "fmlookup (TE_Functions env) fnName = Some info"
    and len: "length tmArgs = length (FI_TmArgs info)"
    and la2: "list_all2 (\<lambda>tm (expectedTy, mode). core_term_type env mode tm = Some expectedTy)
                 tmArgs
                 (zip (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs info) tyArgs)) ty)
                           (FI_TmArgs info))
                      (map (\<lambda>(_, _, gh). param_mode NotGhost gh) (FI_TmArgs info)))"
    by blast+
  from sigs lk have ngp: "no_ghost_params info" by (simp add: sigs_no_ghost_params_def)
  show ?thesis
    unfolding list_all_length
  proof (intro allI impI)
    fix i assume i: "i < length tmArgs"
    obtain pty vr gh where p: "FI_TmArgs info ! i = (pty, vr, gh)"
      by (cases "FI_TmArgs info ! i")
    from ngp i len p have gh: "gh = NotGhost"
      by (auto simp: no_ghost_params_def list_all_length)
    from list_all2_nthD[OF la2 i] i len p gh
    have "notghost_typed env (tmArgs ! i)"
      by (simp add: notghost_typed_def param_mode_def)
    thus "core_term_quantifier_free (tmArgs ! i)"
      by (rule notghost_typed_quantifier_free[OF _ sigs])
  qed
qed


(* ========================================================================== *)
(* Statements *)
(* ========================================================================== *)

(* A ghost-free statement that is typed in NotGhost mode, where no function
   has a ghost parameter, is quantifier-free: each of its terms is typed in
   NotGhost mode. *)
lemma ghost_free_typed_quantifier_free:
  shows "core_statement_type env NotGhost stmt \<noteq> None
         \<Longrightarrow> sigs_no_ghost_params (TE_Functions env)
         \<Longrightarrow> core_statement_ghost_free stmt
         \<Longrightarrow> core_statement_quantifier_free stmt"
    and "core_statement_list_type env NotGhost stmts \<noteq> None
         \<Longrightarrow> sigs_no_ghost_params (TE_Functions env)
         \<Longrightarrow> core_statement_list_ghost_free stmts
         \<Longrightarrow> core_statement_list_quantifier_free stmts"
proof (induction stmt and stmts arbitrary: env and env
       rule: core_statement_ghost_free_core_statement_list_ghost_free.induct)
  case (1 g x vr ty initTm)
  from "1.prems"(3) have g: "g = NotGhost" by simp
  from "1.prems"(1) have "notghost_typed env initTm"
    unfolding g by (cases vr) (auto simp: notghost_typed_def split: if_splits)
  from notghost_typed_quantifier_free[OF this "1.prems"(2)] show ?case by simp
next
  case (2 g x ty castOpt fn tys args)
  from "2.prems"(3) have g: "g = NotGhost" by simp
  from "2.prems"(1) obtain retTy where
    "core_impure_call_type env NotGhost fn tys args = Some retTy"
    unfolding g by (auto split: if_splits option.splits)
  from impure_call_args_quantifier_free[OF this "2.prems"(2)] show ?case by simp
next
  case (3 g lhs rhs)
  from "3.prems"(3) have g: "g = NotGhost" by simp
  from "3.prems"(1) have "notghost_typed env lhs" and "notghost_typed env rhs"
    unfolding g by (auto simp: notghost_typed_def split: if_splits option.splits)
  from this[THEN notghost_typed_quantifier_free[OF _ "3.prems"(2)]] show ?case by simp
next
  case (4 g lhs castOpt fn tys args)
  from "4.prems"(3) have g: "g = NotGhost" by simp
  from "4.prems"(1) have l: "notghost_typed env lhs"
    unfolding g by (auto simp: notghost_typed_def split: if_splits option.splits)
  from "4.prems"(1) obtain retTy where
    c: "core_impure_call_type env NotGhost fn tys args = Some retTy"
    unfolding g by (auto split: if_splits option.splits)
  from notghost_typed_quantifier_free[OF l "4.prems"(2)]
       impure_call_args_quantifier_free[OF c "4.prems"(2)]
  show ?case by simp
next
  case (5 g lhs rhs)
  from "5.prems"(3) have g: "g = NotGhost" by simp
  from "5.prems"(1) have "notghost_typed env lhs" and "notghost_typed env rhs"
    unfolding g by (auto simp: notghost_typed_def split: if_splits option.splits)
  from this[THEN notghost_typed_quantifier_free[OF _ "5.prems"(2)]] show ?case by simp
next
  case (6 tm)
  from "6.prems"(1) have "notghost_typed env tm"
    by (auto simp: notghost_typed_def split: if_splits)
  from notghost_typed_quantifier_free[OF this "6.prems"(2)] show ?case by simp
next
  case (7 g condTm invars decrTm body)
  from "7.prems"(3) have g: "g = NotGhost" and inv: "invars = []" and dec: "decrTm = None"
    and gfb: "core_statement_list_ghost_free body"
    by simp_all
  from "7.prems"(1) have c: "notghost_typed env condTm"
    and tyb: "core_statement_list_type (env \<lparr> TE_ProofTopLevel := False \<rparr>) NotGhost body \<noteq> None"
    unfolding g
    by (auto simp: notghost_typed_def split: if_splits option.splits CoreType.splits)
  have "core_statement_list_quantifier_free body"
    by (rule "7.IH"[OF tyb _ gfb]) (simp add: "7.prems"(2))
  with notghost_typed_quantifier_free[OF c "7.prems"(2)] inv dec show ?case by simp
next
  case (8 g scrut arms)
  from "8.prems"(3) have g: "g = NotGhost"
    and gfa: "list_all (\<lambda>(_, body). core_statement_list_ghost_free body) arms"
    by simp_all
  from "8.prems"(1) have s: "notghost_typed env scrut"
    and tya: "list_all (\<lambda>body. core_statement_list_type
                                  (env \<lparr> TE_ProofTopLevel := False \<rparr>) NotGhost body \<noteq> None)
                       (map snd arms)"
    unfolding g
    by (auto simp: notghost_typed_def Let_def split: if_splits option.splits)
  have "core_statement_list_quantifier_free body" if mem: "(p, body) \<in> set arms" for p body
  proof -
    from tya mem
    have tyb: "core_statement_list_type (env \<lparr> TE_ProofTopLevel := False \<rparr>) NotGhost body \<noteq> None"
      by (force simp: list_all_iff)
    from gfa mem have gfb: "core_statement_list_ghost_free body" by (auto simp: list_all_iff)
    show ?thesis
      by (rule "8.IH"[OF mem refl tyb _ gfb]) (simp add: "8.prems"(2))
  qed
  with notghost_typed_quantifier_free[OF s "8.prems"(2)] show ?case
    by (auto simp: list_all_iff)
next
  case (9 body)
  from "9.prems"(1)
  have tyb: "core_statement_list_type (env \<lparr> TE_ProofTopLevel := False \<rparr>) NotGhost body \<noteq> None"
    by (auto split: option.splits)
  from "9.prems"(3) have gfb: "core_statement_list_ghost_free body" by simp
  have "core_statement_list_quantifier_free body"
    by (rule "9.IH"[OF tyb _ gfb]) (simp add: "9.prems"(2))
  then show ?case by simp
next
  case (17 stmt stmts)
  from "17.prems"(1) obtain env' where
    t1: "core_statement_type env NotGhost stmt = Some env'" and
    t2: "core_statement_list_type env' NotGhost stmts \<noteq> None"
    by (auto split: option.splits)
  from "17.prems"(3) have g1: "core_statement_ghost_free stmt"
    and g2: "core_statement_list_ghost_free stmts" by simp_all
  from core_statement_type_fixed_eq[OF t1] have "TE_Functions env' = TE_Functions env"
    by (simp add: tyenv_fixed_eq_def)
  with "17.prems"(2) have sigs': "sigs_no_ghost_params (TE_Functions env')" by simp
  from t1 have t1': "core_statement_type env NotGhost stmt \<noteq> None" by simp
  from "17.IH"(1)[OF t1' "17.prems"(2) g1] "17.IH"(2)[OF t2 sigs' g2]
  show ?case by simp
qed simp_all


(* ========================================================================== *)
(* The state built from a ghost-free module *)
(* ========================================================================== *)

(* The function table of the state built from a well-typed, ghost-free
   (normalized) module is quantifier-free. *)
theorem make_interp_state_funs_quantifier_free:
  assumes wt: "core_module_well_typed m"
      and gf: "core_module_ghost_free m"
      and norm: "CM_TypeSubst m = fmempty"
      and mk: "make_interp_state world externs externAlloc m = Inr st"
  shows "funs_quantifier_free (IS_Functions st)"
proof -
  have n1: "normalize_module m = m" by (rule normalize_module_id_when_empty[OF norm])
  from wt have fwt: "module_functions_well_typed (CM_TyEnv m) (CM_Functions m)"
    unfolding core_module_well_typed_def normalized_module_well_typed_def n1 by blast
  from gf have sigs: "sigs_no_ghost_params (TE_Functions (CM_TyEnv m))"
    unfolding core_module_ghost_free_def sigs_no_ghost_params_def by blast
  from mk obtain funs where
    bif: "build_interp_funs externs (CM_TyEnv m) (sorted_list_of_fmap (CM_Functions m)) = Inr funs" and
    fs: "IS_Functions st = funs"
    unfolding make_interp_state_def n1 Let_def by (auto split: sum.splits)
  show ?thesis
    unfolding funs_quantifier_free_def
  proof (intro allI impI)
    fix name f assume lk: "fmlookup (IS_Functions st) name = Some f"
    from build_interp_funs_lookup_inv[OF bif lk[unfolded fs]] obtain info cf body where
      info: "fmlookup (TE_Functions (CM_TyEnv m)) name = Some info" and
      mem: "(name, cf) \<in> set (sorted_list_of_fmap (CM_Functions m))" and
      f_eq: "f = make_interp_fun info cf body" and
      body: "case CF_Body cf of
               Some stmts \<Rightarrow> body = Inl stmts
             | None \<Rightarrow> (\<exists>externFun. fmlookup externs name = Some externFun
                                   \<and> body = Inr externFun)"
      by blast
    from mem have cf_lk: "fmlookup (CM_Functions m) name = Some cf"
      by (simp add: sorted_list_of_fmap_mem_iff)
    from gf info have req: "FI_Requires info = []" and ens: "FI_Ensures info = []"
      and ng: "FI_Ghost info = NotGhost"
      unfolding core_module_ghost_free_def by blast+
    from gf cf_lk have decr: "CF_Decreases cf = None"
      unfolding core_module_ghost_free_def by blast
    have bodies: "core_statement_list_quantifier_free stmts" if "body = Inl stmts" for stmts
    proof -
      from body that have cb: "CF_Body cf = Some stmts" by (cases "CF_Body cf") auto
      from gf cf_lk cb have g: "core_statement_list_ghost_free stmts"
        unfolding core_module_ghost_free_def by blast
      from fwt cf_lk obtain info' where
        info': "fmlookup (TE_Functions (CM_TyEnv m)) name = Some info'" and
        bt: "case CF_Body cf of
               None \<Rightarrow> True
             | Some body \<Rightarrow>
                 core_statement_list_type
                   (module_body_env_for (CM_TyEnv m) (CF_Args cf) info')
                   (FI_Ghost info') body \<noteq> None"
        unfolding module_functions_well_typed_def by blast
      from info info' have "info' = info" by simp
      with bt cb ng
      have ty: "core_statement_list_type
                  (module_body_env_for (CM_TyEnv m) (CF_Args cf) info) NotGhost stmts \<noteq> None"
        by simp
      have "sigs_no_ghost_params
              (TE_Functions (module_body_env_for (CM_TyEnv m) (CF_Args cf) info))"
        using sigs by (simp add: module_body_env_for_def)
      from ghost_free_typed_quantifier_free(2)[OF ty this g] show ?thesis .
    qed
    show "IF_Requires f = [] \<and> IF_Ensures f = [] \<and> IF_Decreases f = None
          \<and> (\<forall>body. IF_Body f = Inl body \<longrightarrow> core_statement_list_quantifier_free body)"
      using req ens bodies decr by (simp add: f_eq make_interp_fun_def)
  qed
qed

end
