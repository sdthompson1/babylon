theory SimStmtStep
  imports SimStmtReturn SimStmtWhile SimStmtMatch SimStmtSwap SimStmtRef SimStmtList
begin

(* ========================================================================== *)
(* The simulation of statements: the induction step                           *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* The statement part of the induction step of the simulation: if the
   claims hold at every fuel below n, the claim about statement lists holds
   at n, and the claim about statements holds at n for every statement
   that is not a call statement (CoreStmt_VarDeclCall, CoreStmt_AssignCall:
   stage 6c). Stage 6e ties the knot by one induction on the fuel, with the
   term part (term_step, SimTermStep.thy) and the call part.

   interp_statement (Suc k) evaluates its terms at fuel k, so the term
   claims are needed below n only; the call claim is not needed at all (a
   call inside a term is the business of term_step). *)

context codegen_sim
begin

section \<open>The statements that are not lowered\<close>

(* lower_stmt fails on a statement with a Ghost flag and on the six ghost
   statement forms, so the claim holds for them at every fuel. *)

lemma stmt_sim_Fix: "stmt_sim n (CoreStmt_Fix x ty)"
  by (rule stmt_simI) (simp add: lower_stmt.simps cg_fail_def)

lemma stmt_sim_Obtain: "stmt_sim n (CoreStmt_Obtain x ty c)"
  by (rule stmt_simI) (simp add: lower_stmt.simps cg_fail_def)

lemma stmt_sim_Use: "stmt_sim n (CoreStmt_Use t)"
  by (rule stmt_simI) (simp add: lower_stmt.simps cg_fail_def)

lemma stmt_sim_Assert: "stmt_sim n (CoreStmt_Assert c body)"
  by (rule stmt_simI) (simp add: lower_stmt.simps cg_fail_def)

lemma stmt_sim_Assume: "stmt_sim n (CoreStmt_Assume c)"
  by (rule stmt_simI) (simp add: lower_stmt.simps cg_fail_def)

lemma stmt_sim_ShowHide: "stmt_sim n (CoreStmt_ShowHide sh x)"
  by (rule stmt_simI) (simp add: lower_stmt.simps cg_fail_def)


section \<open>The step\<close>

(* TEMPORARY (G3): the assignment through any path. *)
lemma stmt_sim_Assign_all:
  assumes IHt: "term_sim k t" and IHl: "lvalue_sim k lv"
  shows "stmt_sim (Suc k) (CoreStmt_Assign g lv t)"
  sorry

theorem stmt_step:
  assumes T: "\<And>j tm. j < n \<Longrightarrow> term_sim j tm"
    and TS: "\<And>j tms. j < n \<Longrightarrow> terms_sim j tms"
    and PL: "\<And>j tm. j < n \<Longrightarrow> place_sim j tm"
    and LV: "\<And>j tm. j < n \<Longrightarrow> lvalue_sim j tm"
    and ST: "\<And>j stmt. j < n \<Longrightarrow> stmt_sim j stmt"
    and SS: "\<And>j stmts. j < n \<Longrightarrow> stmts_sim j stmts"
  shows "stmts_sim n stmts"
    and "(\<And>g x ty castOpt f tys args. stmt \<noteq> CoreStmt_VarDeclCall g x ty castOpt f tys args)
         \<Longrightarrow> (\<And>g lv castOpt f tys args. stmt \<noteq> CoreStmt_AssignCall g lv castOpt f tys args)
         \<Longrightarrow> stmt_sim n stmt"
proof -
  show "stmts_sim n stmts"
  proof (cases n)
    case 0
    show ?thesis unfolding 0 by (rule stmts_sim_0)
  next
    case (Suc k)
    have k: "k < n" unfolding Suc by simp
    show ?thesis
    proof (cases stmts)
      case Nil
      show ?thesis unfolding Suc Nil by (rule stmts_sim_Nil)
    next
      case (Cons a rest)
      show ?thesis unfolding Suc Cons by (rule stmts_sim_Cons[OF ST[OF k] SS[OF k]])
    qed
  qed
next
  assume nc1: "\<And>g x ty castOpt f tys args. stmt \<noteq> CoreStmt_VarDeclCall g x ty castOpt f tys args"
    and nc2: "\<And>g lv castOpt f tys args. stmt \<noteq> CoreStmt_AssignCall g lv castOpt f tys args"
  show "stmt_sim n stmt"
  proof (cases n)
    case 0
    show ?thesis unfolding 0 by (rule stmt_sim_0)
  next
    case (Suc k)
    have k: "k < n" unfolding Suc by simp
    have le: "j < n" if "j \<le> k" for j using that unfolding Suc by simp
    show ?thesis
    proof (cases stmt)
      case (CoreStmt_VarDecl g x vor ty t)
      show ?thesis
      proof (cases vor)
        case Var
        show ?thesis unfolding Suc CoreStmt_VarDecl Var by (rule stmt_sim_VarDecl_Var[OF T[OF k]])
      next
        case Ref
        show ?thesis unfolding Suc CoreStmt_VarDecl Ref
          by (rule stmt_sim_VarDecl_Ref[OF T[OF le] TS[OF le] PL[OF le] LV[OF le]])
      qed
    next
      case (CoreStmt_VarDeclCall g x ty castOpt f tys args)
      with nc1 show ?thesis by blast
    next
      case (CoreStmt_Fix x ty)
      show ?thesis unfolding CoreStmt_Fix by (rule stmt_sim_Fix)
    next
      case (CoreStmt_Obtain x ty c)
      show ?thesis unfolding CoreStmt_Obtain by (rule stmt_sim_Obtain)
    next
      case (CoreStmt_Use t)
      show ?thesis unfolding CoreStmt_Use by (rule stmt_sim_Use)
    next
      case (CoreStmt_Assign g lv t)
      show ?thesis unfolding Suc CoreStmt_Assign by (rule stmt_sim_Assign_all[OF T[OF k] LV[OF k]])
    next
      case (CoreStmt_AssignCall g lv castOpt f tys args)
      with nc2 show ?thesis by blast
    next
      case (CoreStmt_Swap g lv1 lv2)
      show ?thesis unfolding Suc CoreStmt_Swap by (rule stmt_sim_Swap[OF LV[OF k] LV[OF k]])
    next
      case (CoreStmt_Return t)
      show ?thesis unfolding Suc CoreStmt_Return by (rule stmt_sim_Return[OF T[OF k]])
    next
      case (CoreStmt_Assert c body)
      show ?thesis unfolding CoreStmt_Assert by (rule stmt_sim_Assert)
    next
      case (CoreStmt_Assume c)
      show ?thesis unfolding CoreStmt_Assume by (rule stmt_sim_Assume)
    next
      case (CoreStmt_While g c invs decr body)
      show ?thesis unfolding Suc CoreStmt_While by (rule stmt_sim_While[OF T[OF k] SS[OF k] ST[OF k]])
    next
      case (CoreStmt_Match g scrut arms)
      show ?thesis unfolding Suc CoreStmt_Match by (rule stmt_sim_Match[OF T[OF k] SS[OF k]])
    next
      case (CoreStmt_ShowHide sh x)
      show ?thesis unfolding CoreStmt_ShowHide by (rule stmt_sim_ShowHide)
    next
      case (CoreStmt_Block body)
      show ?thesis unfolding Suc CoreStmt_Block by (rule stmt_sim_Block[OF SS[OF k]])
    qed
  qed
qed

end

end
