theory ModuleTermination
  imports CoreTermination MakeInterpStateCorrect
begin

(* The hypothesis of the termination theorem, for a module: if the normalized
   module meets module_termination_conditions, the state that
   make_interp_state builds from the module meets termination_conditions
   (make_interp_state_termination_conditions), so every term, statement and
   call has an outcome in it (core_termination, CoreTermination.thy). *)


(* ========================================================================== *)
(* The conditions on a module *)
(* ========================================================================== *)

(* Every function has a decreases-term, every loop that can run in a function
   body has one, and the datatypes of the type environment are acyclic through
   their first constructor. *)
definition module_termination_conditions :: "CoreModule \<Rightarrow> bool" where
  "module_termination_conditions m \<longleftrightarrow>
      (\<forall>name f. fmlookup (CM_Functions m) name = Some f \<longrightarrow>
           CF_Decreases f \<noteq> None
         \<and> (\<forall>body. CF_Body f = Some body \<longrightarrow> stmts_loops_decrease body))
    \<and> tyenv_first_ctor_acyclic (CM_TyEnv m)"

(* A type substitution does not change the shape of a statement. *)
lemma stmt_loops_decrease_subst:
  "stmt_loops_decrease (apply_subst_to_statement subst stmt) = stmt_loops_decrease stmt"
  and stmts_loops_decrease_subst:
  "stmts_loops_decrease (apply_subst_to_statement_list subst stmts) = stmts_loops_decrease stmts"
  by (induction subst stmt and subst stmts
      rule: apply_subst_to_statement_apply_subst_to_statement_list.induct)
     (auto split: prod.splits)

(* So the condition on the functions is the same for a module and for its
   normalization. (The condition on the datatypes is not: the substitution can
   bring datatypes into a payload type.) *)
lemma module_functions_conditions_normalize:
  "(\<forall>name f. fmlookup (CM_Functions (normalize_module m)) name = Some f \<longrightarrow>
        CF_Decreases f \<noteq> None
      \<and> (\<forall>body. CF_Body f = Some body \<longrightarrow> stmts_loops_decrease body))
   \<longleftrightarrow> (\<forall>name f. fmlookup (CM_Functions m) name = Some f \<longrightarrow>
        CF_Decreases f \<noteq> None
      \<and> (\<forall>body. CF_Body f = Some body \<longrightarrow> stmts_loops_decrease body))"
proof -
  let ?g = "\<lambda>f. f \<lparr> CF_Body := map_option (apply_subst_to_statement_list (CM_TypeSubst m))
                                         (CF_Body f),
                     CF_Decreases := map_option (apply_subst_to_term (CM_TypeSubst m))
                                         (CF_Decreases f) \<rparr>"
  let ?P = "\<lambda>f. CF_Decreases f \<noteq> None
              \<and> (\<forall>body. CF_Body f = Some body \<longrightarrow> stmts_loops_decrease body)"
  have g: "?P (?g f) = ?P f" for f
    by (cases "CF_Body f"; cases "CF_Decreases f") (simp_all add: stmts_loops_decrease_subst)
  have fs: "CM_Functions (normalize_module m) = fmmap ?g (CM_Functions m)"
    by (simp add: normalize_module_def)
  show ?thesis
    unfolding fs
  proof
    assume L: "\<forall>name f. fmlookup (fmmap ?g (CM_Functions m)) name = Some f \<longrightarrow> ?P f"
    show "\<forall>name f. fmlookup (CM_Functions m) name = Some f \<longrightarrow> ?P f"
    proof (intro allI impI)
      fix name f assume "fmlookup (CM_Functions m) name = Some f"
      then have "fmlookup (fmmap ?g (CM_Functions m)) name = Some (?g f)" by simp
      with L have "?P (?g f)" by blast
      with g[of f] show "?P f" by blast
    qed
  next
    assume R: "\<forall>name f. fmlookup (CM_Functions m) name = Some f \<longrightarrow> ?P f"
    show "\<forall>name f. fmlookup (fmmap ?g (CM_Functions m)) name = Some f \<longrightarrow> ?P f"
    proof (intro allI impI)
      fix name f' assume "fmlookup (fmmap ?g (CM_Functions m)) name = Some f'"
      then obtain f where lk: "fmlookup (CM_Functions m) name = Some f" and f': "f' = ?g f"
        by auto
      from R lk have "?P f" by blast
      with g[of f] show "?P f'" unfolding f' by blast
    qed
  qed
qed


(* ========================================================================== *)
(* The state of a module *)
(* ========================================================================== *)

corollary make_interp_state_termination_conditions:
  assumes "make_interp_state world externs externAlloc m = Inr state"
    and "module_termination_conditions (normalize_module m)"
  shows "termination_conditions state"
proof -
  let ?m = "normalize_module m"
  let ?env = "CM_TyEnv ?m"
  from assms(1) obtain funs where
    bf: "build_interp_funs externs ?env (sorted_list_of_fmap (CM_Functions ?m)) = Inr funs"
    and st: "state = base_interp_state ?env world externAlloc
                       \<lparr> IS_Globals := CM_GlobalVars ?m, IS_Functions := funs \<rparr>"
    by (auto simp: make_interp_state_def Let_def split: sum.splits)
  have key: "IF_Decreases f \<noteq> None
           \<and> (\<forall>body. IF_Body f = Inl body \<longrightarrow> stmts_loops_decrease body)"
    if "fmlookup (IS_Functions state) name = Some f" for name f
  proof -
    from that have lk: "fmlookup funs name = Some f" by (simp add: st)
    from build_interp_funs_lookup_inv[OF bf lk] obtain info cf body where
      cf: "(name, cf) \<in> set (sorted_list_of_fmap (CM_Functions ?m))"
      and f: "f = make_interp_fun info cf body"
      and b: "case CF_Body cf of
                Some stmts \<Rightarrow> body = Inl stmts
              | None \<Rightarrow> (\<exists>ext. fmlookup externs name = Some ext \<and> body = Inr ext)"
      by blast
    from cf have "fmlookup (CM_Functions ?m) name = Some cf"
      by (simp add: sorted_list_of_fmap_mem_iff)
    with assms(2) have d: "CF_Decreases cf \<noteq> None"
      and l: "\<And>stmts. CF_Body cf = Some stmts \<Longrightarrow> stmts_loops_decrease stmts"
      unfolding module_termination_conditions_def by blast+
    from d b l show ?thesis
      by (auto simp: f make_interp_fun_def split: option.splits)
  qed
  have "first_ctor_acyclic (IS_DataCtors state) (IS_DataCtorsByType state)"
    using assms(2)
    by (simp add: st base_interp_state_def module_termination_conditions_def
                  tyenv_first_ctor_acyclic_def)
  with key show ?thesis unfolding termination_conditions_def by blast
qed

end
