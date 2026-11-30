theory SimTermStep
  imports SimTermAddr
begin

(* ========================================================================== *)
(* The simulation of terms: the induction step                                *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

(* The term part of the induction step of the simulation: if the claims hold
   at every fuel below n, the four claims about terms hold at n. Stage 6e
   ties the knot by one induction on the fuel, with the statement and call
   parts of the step (stages 6b and 6c).

   Of the claims at lower fuel, the step uses the four about terms and the
   call claim (for a call inside a term). The statement claims are not
   needed: a term reaches a function body only through a call. *)

context codegen_sim
begin

theorem term_step:
  assumes T: "\<And>j tm. j < n \<Longrightarrow> term_sim j tm"
    and TS: "\<And>j tms. j < n \<Longrightarrow> terms_sim j tms"
    and PL: "\<And>j tm. j < n \<Longrightarrow> place_sim j tm"
    and LV: "\<And>j tm. j < n \<Longrightarrow> lvalue_sim j tm"
    and CL: "\<And>j f tys args. j < n \<Longrightarrow> call_sim j f tys args"
  shows "term_sim n tm" and "terms_sim n tms" and "place_sim n tm" and "lvalue_sim n tm"
proof -
  have all: "term_sim n tm \<and> terms_sim n tms \<and> place_sim n tm \<and> lvalue_sim n tm" for tm tms
  proof (cases n)
    case 0
    show ?thesis unfolding 0 using term_sim_0 terms_sim_0 place_sim_0 lvalue_sim_0 by blast
  next
    case (Suc k)
    have k: "k < n" unfolding Suc by simp
    note T' = T[OF k] and TS' = TS[OF k] and PL' = PL[OF k] and LV' = LV[OF k] and CL' = CL[OF k]
    \<comment> \<open>the forms that are their own place\<close>
    have own_LitArray: "term_sim_own (Suc k) (CoreTm_LitArray ety ts)" for ety ts
      by (rule term_sim_own_LitArray[OF TS'])
    have own_VariantCtor: "term_sim_own (Suc k) (CoreTm_VariantCtor c tys t)" for c tys t
      by (rule term_sim_own_VariantCtor[OF T'])
    have own_Record: "term_sim_own (Suc k) (CoreTm_Record flds)" for flds
    proof (rule term_sim_own_Record)
      fix j t assume "j < k"
      then have "j < n" unfolding Suc by simp
      then show "term_sim j t" by (rule T)
    qed
    have own_Call: "term_sim_own (Suc k) (CoreTm_FunctionCall f tys args)" for f tys args
      by (rule term_sim_own_FunctionCall[OF CL'])
    have own_Match: "term_sim_own (Suc k) (CoreTm_Match s arms)" for s arms
      by (rule term_sim_own_Match[OF T' T'])
    have own_Sizeof: "term_sim_own (Suc k) (CoreTm_Sizeof t)" for t
      by (rule term_sim_own_Sizeof[OF T'])
    have own_Default: "term_sim_own (Suc k) (CoreTm_Default ty)" for ty
      by (rule term_sim_own_Default)
    \<comment> \<open>terms\<close>
    have tm: "term_sim (Suc k) t" for t
    proof (cases t)
      case (CoreTm_LitBool b)
      show ?thesis unfolding CoreTm_LitBool by (rule term_sim_LitBool)
    next
      case (CoreTm_LitInt i)
      show ?thesis unfolding CoreTm_LitInt by (rule term_sim_LitInt)
    next
      case (CoreTm_LitArray ety ts)
      show ?thesis unfolding CoreTm_LitArray by (rule term_sim_own_term[OF own_LitArray])
    next
      case (CoreTm_Var x)
      show ?thesis unfolding CoreTm_Var by (rule term_sim_Var)
    next
      case (CoreTm_Cast ty t1)
      show ?thesis unfolding CoreTm_Cast by (rule term_sim_Cast[OF T'])
    next
      case (CoreTm_Unop op t1)
      show ?thesis unfolding CoreTm_Unop by (rule term_sim_Unop[OF T'])
    next
      case (CoreTm_Binop op t1 t2)
      show ?thesis
      proof (cases "binop_of op")
        case None
        show ?thesis unfolding CoreTm_Binop by (rule term_sim_Binop_sc[OF None T' T'])
      next
        case (Some cop)
        show ?thesis unfolding CoreTm_Binop by (rule term_sim_Binop[OF Some T' T'])
      qed
    next
      case (CoreTm_Let x t1 t2)
      show ?thesis unfolding CoreTm_Let by (rule term_sim_Let[OF T' T'])
    next
      case (CoreTm_Quantifier q x ty t1)
      show ?thesis unfolding CoreTm_Quantifier by (rule term_sim_Quantifier)
    next
      case (CoreTm_FunctionCall f tys args)
      show ?thesis unfolding CoreTm_FunctionCall by (rule term_sim_own_term[OF own_Call])
    next
      case (CoreTm_VariantCtor c tys t1)
      show ?thesis unfolding CoreTm_VariantCtor by (rule term_sim_own_term[OF own_VariantCtor])
    next
      case (CoreTm_Record flds)
      show ?thesis unfolding CoreTm_Record by (rule term_sim_own_term[OF own_Record])
    next
      case (CoreTm_RecordProj t1 f)
      show ?thesis unfolding CoreTm_RecordProj by (rule term_sim_RecordProj[OF PL'])
    next
      case (CoreTm_VariantProj t1 c)
      show ?thesis unfolding CoreTm_VariantProj by (rule term_sim_VariantProj[OF PL'])
    next
      case (CoreTm_ArrayProj t1 idxs)
      show ?thesis unfolding CoreTm_ArrayProj by (rule term_sim_ArrayProj[OF PL' TS'])
    next
      case (CoreTm_Match s arms)
      show ?thesis unfolding CoreTm_Match by (rule term_sim_own_term[OF own_Match])
    next
      case (CoreTm_Sizeof t1)
      show ?thesis unfolding CoreTm_Sizeof by (rule term_sim_own_term[OF own_Sizeof])
    next
      case (CoreTm_Allocated t1)
      show ?thesis unfolding CoreTm_Allocated by (rule term_sim_Allocated)
    next
      case (CoreTm_Default ty)
      show ?thesis unfolding CoreTm_Default by (rule term_sim_own_term[OF own_Default])
    qed
    \<comment> \<open>lists of terms\<close>
    have tms: "terms_sim (Suc k) ts" for ts
    proof (cases ts)
      case Nil
      show ?thesis unfolding Nil by (rule terms_sim_Nil)
    next
      case (Cons t ts')
      show ?thesis unfolding Cons by (rule terms_sim_Cons[OF T' TS'])
    qed
    \<comment> \<open>places\<close>
    have pl: "place_sim (Suc k) t" for t
    proof (cases t)
      case (CoreTm_LitBool b)
      show ?thesis unfolding CoreTm_LitBool by (rule place_sim_LitBool)
    next
      case (CoreTm_LitInt i)
      show ?thesis unfolding CoreTm_LitInt by (rule place_sim_LitInt)
    next
      case (CoreTm_LitArray ety ts)
      show ?thesis unfolding CoreTm_LitArray by (rule place_sim_LitArray[OF own_LitArray])
    next
      case (CoreTm_Var x)
      show ?thesis unfolding CoreTm_Var by (rule place_sim_Var)
    next
      case (CoreTm_Cast ty t1)
      show ?thesis
      proof (cases "is_array_type ty")
        case True
        show ?thesis unfolding CoreTm_Cast by (rule place_sim_Cast_array[OF True PL'])
      next
        case False
        show ?thesis unfolding CoreTm_Cast by (rule place_sim_Cast_other[OF False tm])
      qed
    next
      case (CoreTm_Unop op t1)
      show ?thesis unfolding CoreTm_Unop by (rule place_sim_Unop[OF tm])
    next
      case (CoreTm_Binop op t1 t2)
      show ?thesis unfolding CoreTm_Binop by (rule place_sim_Binop[OF tm])
    next
      case (CoreTm_Let x t1 t2)
      show ?thesis unfolding CoreTm_Let by (rule place_sim_Let[OF tm])
    next
      case (CoreTm_Quantifier q x ty t1)
      show ?thesis unfolding CoreTm_Quantifier by (rule place_sim_Quantifier)
    next
      case (CoreTm_FunctionCall f tys args)
      show ?thesis unfolding CoreTm_FunctionCall by (rule place_sim_FunctionCall[OF own_Call])
    next
      case (CoreTm_VariantCtor c tys t1)
      show ?thesis unfolding CoreTm_VariantCtor by (rule place_sim_VariantCtor[OF own_VariantCtor])
    next
      case (CoreTm_Record flds)
      show ?thesis unfolding CoreTm_Record by (rule place_sim_Record[OF own_Record])
    next
      case (CoreTm_RecordProj t1 f)
      show ?thesis unfolding CoreTm_RecordProj by (rule place_sim_RecordProj[OF PL'])
    next
      case (CoreTm_VariantProj t1 c)
      show ?thesis unfolding CoreTm_VariantProj by (rule place_sim_VariantProj[OF PL'])
    next
      case (CoreTm_ArrayProj t1 idxs)
      show ?thesis unfolding CoreTm_ArrayProj by (rule place_sim_ArrayProj[OF PL' TS'])
    next
      case (CoreTm_Match s arms)
      show ?thesis unfolding CoreTm_Match by (rule place_sim_Match[OF own_Match])
    next
      case (CoreTm_Sizeof t1)
      show ?thesis unfolding CoreTm_Sizeof by (rule place_sim_Sizeof[OF own_Sizeof])
    next
      case (CoreTm_Allocated t1)
      show ?thesis unfolding CoreTm_Allocated by (rule place_sim_Allocated)
    next
      case (CoreTm_Default ty)
      show ?thesis unfolding CoreTm_Default by (rule place_sim_Default[OF own_Default])
    qed
    \<comment> \<open>lvalues\<close>
    have lv: "lvalue_sim (Suc k) t" for t
    proof (cases "lvalue_shape t")
      case False
      show ?thesis by (rule lvalue_sim_other[OF False])
    next
      case True
      show ?thesis
      proof (cases t)
        case (CoreTm_Var x)
        show ?thesis unfolding CoreTm_Var by (rule lvalue_sim_Var)
      next
        case (CoreTm_Cast ty t1)
        show ?thesis unfolding CoreTm_Cast by (rule lvalue_sim_Cast[OF LV'])
      next
        case (CoreTm_RecordProj t1 f)
        show ?thesis unfolding CoreTm_RecordProj by (rule lvalue_sim_RecordProj[OF LV'])
      next
        case (CoreTm_VariantProj t1 c)
        show ?thesis unfolding CoreTm_VariantProj by (rule lvalue_sim_VariantProj[OF LV'])
      next
        case (CoreTm_ArrayProj t1 idxs)
        show ?thesis unfolding CoreTm_ArrayProj by (rule lvalue_sim_ArrayProj[OF LV' TS'])
      qed (use True in simp_all)
    qed
    show ?thesis unfolding Suc using tm tms pl lv by blast
  qed
  show "term_sim n tm" and "terms_sim n tms" and "place_sim n tm" and "lvalue_sim n tm"
    using all by blast+
qed

end

end
