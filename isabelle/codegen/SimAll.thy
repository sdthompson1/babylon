theory SimAll
  imports SimCallExtStmt
begin

(* ========================================================================== *)
(* Stage 6e: the induction on the fuel                                        *)
(* (minic/DESIGN.md, section 12.6)                                            *)
(* ========================================================================== *)

(* The eight claims hold at every fuel. Each of the four step theorems
   (term_step, stmt_step, call_step_all, call_stmt_step_all) gives claims at
   a fuel from claims at lower fuel, so the induction is a strong induction
   with no base case of its own. The two call claims are stepped for a
   function of the module only; for any other name they hold vacuously,
   because the claim starts from a signature of the name and a closed module
   has signatures for its functions only. *)

context codegen_sim
begin

section \<open>A name that is not a function of the module\<close>

lemma sig_is_fun:
  assumes "fmlookup (TE_Functions genv) f = Some info"
  shows "\<exists>cf. fmlookup (CM_Functions m) f = Some cf"
proof -
  have "fmdom (TE_Functions genv) = fmdom (CM_Functions m)"
    using closed unfolding core_module_closed_def by blast
  moreover have "f |\<in>| fmdom (TE_Functions genv)" using assms by (rule fmdomI)
  ultimately have "f |\<in>| fmdom (CM_Functions m)" by simp
  then show ?thesis by (auto simp: fmlookup_dom_iff)
qed

lemma call_sim_not_fun:
  assumes "fmlookup (CM_Functions m) f = None"
  shows "call_sim n f tys args"
  unfolding call_sim_def
proof (intro allI impI)
  fix cg :: CGEnv and fm :: FrameMap and st :: "'w InterpState" and ms :: "'w MState" and info
  assume fr: "frame_rel cg fm st ms" and lk: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
  from lk have "fmlookup (TE_Functions genv) f = Some info"
    unfolding same_tablesD(4)[OF fr_tables[OF fr]] .
  from sig_is_fun[OF this] assms have False by simp
  then show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame {} {} ms ms' \<and> IS_World st' = MS_World ms'
              \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> (tight \<longrightarrow> new_on_stack ms ms')"
    for S s' and st' :: "'w InterpState" and res v ..
qed

lemma call_stmt_sim_not_fun:
  assumes "fmlookup (CM_Functions m) f = None"
  shows "call_stmt_sim n f tys args"
  unfolding call_stmt_sim_def
proof (intro allI impI)
  fix cg :: CGEnv and fm :: FrameMap and st :: "'w InterpState" and ms :: "'w MState" and info
  assume fr: "frame_rel cg fm st ms" and lk: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
  from lk have "fmlookup (TE_Functions genv) f = Some info"
    unfolding same_tablesD(4)[OF fr_tables[OF fr]] .
  from sig_is_fun[OF this] assms have False by simp
  then show "\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> leak_step fm st ms fm' st' ms'"
    for S s' and st' :: "'w InterpState" and res v ..
qed


section \<open>The induction\<close>

lemma sim_all_conj:
  "(\<forall>tm. term_sim n tm) \<and> (\<forall>tms. terms_sim n tms) \<and> (\<forall>tm. place_sim n tm) \<and> (\<forall>tm. lvalue_sim n tm)
   \<and> (\<forall>stmt. stmt_sim n stmt) \<and> (\<forall>stmts. stmts_sim n stmts)
   \<and> (\<forall>f tys args. call_sim n f tys args) \<and> (\<forall>f tys args. call_stmt_sim n f tys args)"
proof (induction n rule: less_induct)
  case (less n)
  have T: "\<And>j tm. j < n \<Longrightarrow> term_sim j tm" using less by blast
  have TS: "\<And>j tms. j < n \<Longrightarrow> terms_sim j tms" using less by blast
  have PL: "\<And>j tm. j < n \<Longrightarrow> place_sim j tm" using less by blast
  have LV: "\<And>j tm. j < n \<Longrightarrow> lvalue_sim j tm" using less by blast
  have ST: "\<And>j stmt. j < n \<Longrightarrow> stmt_sim j stmt" using less by blast
  have SS: "\<And>j stmts. j < n \<Longrightarrow> stmts_sim j stmts" using less by blast
  have CL: "\<And>j f tys args. j < n \<Longrightarrow> call_sim j f tys args" using less by blast
  have CS: "\<And>j f tys args. j < n \<Longrightarrow> call_stmt_sim j f tys args" using less by blast
  have c: "call_sim n f tys args" for f tys args
  proof (cases "fmlookup (CM_Functions m) f")
    case None
    then show ?thesis by (rule call_sim_not_fun)
  next
    case (Some cf)
    show ?thesis by (rule call_step_all[OF T PL SS Some])
  qed
  have cs: "call_stmt_sim n f tys args" for f tys args
  proof (cases "fmlookup (CM_Functions m) f")
    case None
    then show ?thesis by (rule call_stmt_sim_not_fun)
  next
    case (Some cf)
    show ?thesis by (rule call_stmt_step_all[OF T TS PL LV SS Some])
  qed
  show ?case
    using term_step[OF T TS PL LV CL] stmt_step[OF T TS PL LV ST SS CS] c cs by blast
qed

theorem sim_all:
  shows "term_sim n tm" and "terms_sim n tms" and "place_sim n tm" and "lvalue_sim n tm"
    and "stmt_sim n stmt" and "stmts_sim n stmts"
    and "call_sim n f tys args" and "call_stmt_sim n f tys args"
  using sim_all_conj[of n] by blast+

end

end
