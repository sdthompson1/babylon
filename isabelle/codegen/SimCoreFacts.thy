theory SimCoreFacts
  imports CodeGenTyping RepValDefault "../interpreter/TypeSoundness" "../interpreter/CoreInterpFrame"
          "../interpreter/CoreInterpWorld" "../interpreter/CoreInterpPreservation"
          "../interpreter/CoreInterpOwned" "../interpreter/NonLvalueUnallocated"
begin

(* ========================================================================== *)
(* Facts about Core that the simulation proof uses                            *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* Groups of facts about Core's typing and interpreter, none of which
   mentions MiniC:
    - the types of a term (term_types, SizeBound.thy) with an arbitrary
      predicate, where stage 5's term_fits has "fits at pointer size 0 and
      the zero size assignment";
    - runtime types, and the payloads of a module with no ghost datatype,
      have no mathematical types;
    - the environment and the state of a Let;
    - the interpreter does not change IS_Datatypes;
    - a pure call inside a term: the state it returns is the state it was
      started in, and its result is not allocated. *)


section \<open>Every type of a term satisfies a predicate\<close>

definition term_tys_all :: "(CoreType \<Rightarrow> bool) \<Rightarrow> CoreTyEnv \<Rightarrow> CoreTerm \<Rightarrow> bool" where
  "term_tys_all Q env tm = (\<exists>tys. term_types env tm = Some tys \<and> (\<forall>ty \<in> set tys. Q ty))"

lemma term_fits_term_tys_all: "term_fits env tm = term_tys_all (fits env) env tm"
  by (simp add: term_fits_def term_tys_all_def)

lemma term_tys_all_type:
  assumes "term_tys_all Q env tm"
  obtains ty where "core_term_type env NotGhost tm = Some ty" and "Q ty"
  using assms unfolding term_tys_all_def term_types.simps[of env tm]
  by (auto split: option.splits)

(* One layer of term_types: the type of the term, then the types of its
   subterms. *)
lemma term_tys_all_unfold:
  assumes "term_tys_all Q env tm"
  shows "\<exists>ty tys. core_term_type env NotGhost tm = Some ty \<and> Q ty
          \<and> (case tm of
              CoreTm_LitArray _ tms \<Rightarrow> map_option concat (those (map (term_types env) tms))
            | CoreTm_Cast _ t \<Rightarrow> term_types env t
            | CoreTm_Unop _ t \<Rightarrow> term_types env t
            | CoreTm_Binop _ t1 t2 \<Rightarrow>
                (case (term_types env t1, term_types env t2) of
                   (Some l1, Some l2) \<Rightarrow> Some (l1 @ l2) | _ \<Rightarrow> None)
            | CoreTm_Let x t1 t2 \<Rightarrow>
                (case core_term_type env NotGhost t1 of
                   None \<Rightarrow> None
                 | Some rhsTy \<Rightarrow>
                     (case (term_types env t1, term_types (let_env env x rhsTy) t2) of
                        (Some l1, Some l2) \<Rightarrow> Some (l1 @ l2) | _ \<Rightarrow> None))
            | CoreTm_FunctionCall _ tys args \<Rightarrow>
                map_option (\<lambda>ls. tys @ concat ls) (those (map (term_types env) args))
            | CoreTm_VariantCtor _ tys t \<Rightarrow> map_option (\<lambda>l. tys @ l) (term_types env t)
            | CoreTm_Record flds \<Rightarrow> map_option concat (those (map (term_types env \<circ> snd) flds))
            | CoreTm_RecordProj t _ \<Rightarrow> term_types env t
            | CoreTm_VariantProj t _ \<Rightarrow> term_types env t
            | CoreTm_ArrayProj t idxs \<Rightarrow>
                (case (term_types env t, those (map (term_types env) idxs)) of
                   (Some l, Some ls) \<Rightarrow> Some (l @ concat ls) | _ \<Rightarrow> None)
            | CoreTm_Match s arms \<Rightarrow>
                (case (term_types env s, those (map (term_types env \<circ> snd) arms)) of
                   (Some l, Some ls) \<Rightarrow> Some (l @ concat ls) | _ \<Rightarrow> None)
            | CoreTm_Sizeof t \<Rightarrow> term_types env t
            | _ \<Rightarrow> Some []) = Some tys
          \<and> (\<forall>ty \<in> set tys. Q ty)"
  using assms unfolding term_tys_all_def term_types.simps[of env tm]
  by (auto split: option.splits)

lemma term_tys_all_of_those:
  assumes "those (map (term_types env) ts) = Some ls" and "\<forall>ty \<in> set (concat ls). Q ty" and "t \<in> set ts"
  shows "term_tys_all Q env t"
proof -
  from those_Some_elem[OF assms(1), of "term_types env t"] assms(3) obtain l where "term_types env t = Some l" "l \<in> set ls"
    by auto
  then show ?thesis using assms(2) by (auto simp: term_tys_all_def)
qed

(* The destructors, one per term form that has subterms. *)
lemma term_tys_all_LitArray:
  assumes "term_tys_all Q env (CoreTm_LitArray ety tms)" and "t \<in> set tms"
  shows "term_tys_all Q env t"
proof -
  from term_tys_all_unfold[OF assms(1)] obtain ty tys ls where th: "those (map (term_types env) tms) = Some ls"
    and tys: "tys = ty # concat ls" and f: "\<forall>ty \<in> set tys. Q ty"
    by (auto split: option.splits)
  show ?thesis using term_tys_all_of_those[OF th _ assms(2)] f tys by simp
qed

lemma term_tys_all_Cast: "term_tys_all Q env (CoreTm_Cast ty t) \<Longrightarrow> term_tys_all Q env t"
  using term_tys_all_unfold[of Q env "CoreTm_Cast ty t"] by (auto simp: term_tys_all_def split: option.splits)

lemma term_tys_all_Unop: "term_tys_all Q env (CoreTm_Unop op t) \<Longrightarrow> term_tys_all Q env t"
  using term_tys_all_unfold[of Q env "CoreTm_Unop op t"] by (auto simp: term_tys_all_def split: option.splits)

lemma term_tys_all_Binop: "term_tys_all Q env (CoreTm_Binop op t1 t2) \<Longrightarrow> term_tys_all Q env t1 \<and> term_tys_all Q env t2"
  using term_tys_all_unfold[of Q env "CoreTm_Binop op t1 t2"] by (auto simp: term_tys_all_def split: option.splits)

lemma term_tys_all_Let:
  assumes "term_tys_all Q env (CoreTm_Let x t1 t2)" and "core_term_type env NotGhost t1 = Some rhsTy"
  shows "term_tys_all Q env t1 \<and> term_tys_all Q (let_env env x rhsTy) t2"
proof -
  from term_tys_all_unfold[OF assms(1)] obtain ty tys l1 l2 where
    "term_types env t1 = Some l1" "term_types (let_env env x rhsTy) t2 = Some l2"
    "tys = ty # l1 @ l2" "\<forall>ty \<in> set tys. Q ty"
    using assms(2) by (auto split: option.splits)
  then show ?thesis by (auto simp: term_tys_all_def)
qed

lemma term_tys_all_FunctionCall:
  assumes "term_tys_all Q env (CoreTm_FunctionCall f tys args)"
  shows "(\<forall>t \<in> set args. term_tys_all Q env t) \<and> (\<forall>ty \<in> set tys. Q ty)"
proof -
  from term_tys_all_unfold[OF assms(1)] obtain ty tys' ls where th: "those (map (term_types env) args) = Some ls"
    and tys': "tys' = ty # tys @ concat ls" and f: "\<forall>ty \<in> set tys'. Q ty"
    by (auto split: option.splits)
  show ?thesis using term_tys_all_of_those[OF th, of Q] f tys' by auto
qed

lemma term_tys_all_VariantCtor:
  "term_tys_all Q env (CoreTm_VariantCtor c tys t) \<Longrightarrow> term_tys_all Q env t \<and> (\<forall>ty \<in> set tys. Q ty)"
  using term_tys_all_unfold[of Q env "CoreTm_VariantCtor c tys t"] by (auto simp: term_tys_all_def split: option.splits)

lemma term_tys_all_Record:
  assumes "term_tys_all Q env (CoreTm_Record flds)" and "(f, t) \<in> set flds"
  shows "term_tys_all Q env t"
proof -
  from term_tys_all_unfold[OF assms(1)] obtain ty tys ls where th: "those (map (term_types env \<circ> snd) flds) = Some ls"
    and tys: "tys = ty # concat ls" and fi: "\<forall>ty \<in> set tys. Q ty"
    by (auto split: option.splits)
  have th': "those (map (term_types env) (map snd flds)) = Some ls" using th by (simp add: map_map[symmetric] comp_def)
  have mem: "t \<in> set (map snd flds)" using assms(2) by (force simp: image_iff)
  show ?thesis using term_tys_all_of_those[OF th' _ mem] fi tys by simp
qed

lemma term_tys_all_RecordProj: "term_tys_all Q env (CoreTm_RecordProj t f) \<Longrightarrow> term_tys_all Q env t"
  using term_tys_all_unfold[of Q env "CoreTm_RecordProj t f"] by (auto simp: term_tys_all_def split: option.splits)

lemma term_tys_all_VariantProj: "term_tys_all Q env (CoreTm_VariantProj t c) \<Longrightarrow> term_tys_all Q env t"
  using term_tys_all_unfold[of Q env "CoreTm_VariantProj t c"] by (auto simp: term_tys_all_def split: option.splits)

lemma term_tys_all_ArrayProj:
  assumes "term_tys_all Q env (CoreTm_ArrayProj t idxs)"
  shows "term_tys_all Q env t \<and> (\<forall>i \<in> set idxs. term_tys_all Q env i)"
proof -
  from term_tys_all_unfold[OF assms(1)] obtain ty tys l ls where tt: "term_types env t = Some l"
    and th: "those (map (term_types env) idxs) = Some ls"
    and tys: "tys = ty # l @ concat ls" and f: "\<forall>ty \<in> set tys. Q ty"
    by (auto split: option.splits)
  show ?thesis using term_tys_all_of_those[OF th, of Q] f tys tt by (auto simp: term_tys_all_def)
qed

lemma term_tys_all_Match:
  assumes "term_tys_all Q env (CoreTm_Match s arms)"
  shows "term_tys_all Q env s \<and> (\<forall>(p, body) \<in> set arms. term_tys_all Q env body)"
proof -
  from term_tys_all_unfold[OF assms(1)] obtain ty tys l ls where ts: "term_types env s = Some l"
    and th: "those (map (term_types env \<circ> snd) arms) = Some ls"
    and tys: "tys = ty # l @ concat ls" and f: "\<forall>ty \<in> set tys. Q ty"
    by (auto split: option.splits)
  have th': "those (map (term_types env) (map snd arms)) = Some ls" using th by (simp add: map_map[symmetric] comp_def)
  show ?thesis
  proof (intro conjI ballI)
    show "term_tys_all Q env s" using ts f tys by (auto simp: term_tys_all_def)
    fix pb assume "pb \<in> set arms"
    then have "snd pb \<in> set (map snd arms)" by auto
    then have "term_tys_all Q env (snd pb)" using term_tys_all_of_those[OF th', of Q] f tys by auto
    then show "case pb of (p, body) \<Rightarrow> term_tys_all Q env body" by (cases pb) auto
  qed
qed

lemma term_tys_all_Sizeof: "term_tys_all Q env (CoreTm_Sizeof t) \<Longrightarrow> term_tys_all Q env t"
  using term_tys_all_unfold[of Q env "CoreTm_Sizeof t"] by (auto simp: term_tys_all_def split: option.splits)

(* Every type of a term satisfies Q, and every call site in it satisfies C.
   (The simulation takes Q to be "fits at the actual sizes" and C to be "the
   sizes of the type arguments are within the callee's bound": szok and
   callok, SimRel.thy.) *)
definition term_all :: "(CoreType \<Rightarrow> bool) \<Rightarrow> (string \<times> CoreType list \<Rightarrow> bool) \<Rightarrow> CoreTyEnv \<Rightarrow> CoreTerm \<Rightarrow> bool" where
  "term_all Q C env tm = (term_tys_all Q env tm \<and> (\<forall>c \<in> set (term_calls tm). C c))"

lemma term_allI: "term_tys_all Q env tm \<Longrightarrow> (\<And>c. c \<in> set (term_calls tm) \<Longrightarrow> C c) \<Longrightarrow> term_all Q C env tm"
  unfolding term_all_def by blast

lemma term_all_tys: "term_all Q C env tm \<Longrightarrow> term_tys_all Q env tm"
  unfolding term_all_def by blast

lemma term_all_calls: "term_all Q C env tm \<Longrightarrow> c \<in> set (term_calls tm) \<Longrightarrow> C c"
  unfolding term_all_def by blast

lemma term_all_type:
  assumes "term_all Q C env tm"
  obtains ty where "core_term_type env NotGhost tm = Some ty" and "Q ty"
  using term_tys_all_type[OF term_all_tys[OF assms]] .

lemma term_all_LitArray:
  assumes "term_all Q C env (CoreTm_LitArray ety tms)" and "t \<in> set tms"
  shows "term_all Q C env t"
  using term_tys_all_LitArray[OF term_all_tys[OF assms(1)] assms(2)] assms
  unfolding term_all_def by auto

lemma term_all_Cast: "term_all Q C env (CoreTm_Cast ty t) \<Longrightarrow> term_all Q C env t"
  using term_tys_all_Cast[of Q env ty t] unfolding term_all_def by auto

lemma term_all_Unop: "term_all Q C env (CoreTm_Unop op t) \<Longrightarrow> term_all Q C env t"
  using term_tys_all_Unop[of Q env op t] unfolding term_all_def by auto

lemma term_all_Binop: "term_all Q C env (CoreTm_Binop op t1 t2) \<Longrightarrow> term_all Q C env t1 \<and> term_all Q C env t2"
  using term_tys_all_Binop[of Q env op t1 t2] unfolding term_all_def by auto

lemma term_all_Let:
  assumes "term_all Q C env (CoreTm_Let x t1 t2)" and "core_term_type env NotGhost t1 = Some rhsTy"
  shows "term_all Q C env t1 \<and> term_all Q C (let_env env x rhsTy) t2"
  using term_tys_all_Let[OF term_all_tys[OF assms(1)] assms(2)] assms(1)
  unfolding term_all_def by auto

(* A call: the arguments, the type arguments, and the call site itself. *)
lemma term_all_FunctionCall:
  assumes "term_all Q C env (CoreTm_FunctionCall f tys args)"
  shows "(\<forall>t \<in> set args. term_all Q C env t) \<and> (\<forall>ty \<in> set tys. Q ty)"
  using term_tys_all_FunctionCall[OF term_all_tys[OF assms]] assms
  unfolding term_all_def by auto

lemma term_all_FunctionCall_site: "term_all Q C env (CoreTm_FunctionCall f tys args) \<Longrightarrow> C (f, tys)"
  unfolding term_all_def by simp

lemma term_all_VariantCtor:
  "term_all Q C env (CoreTm_VariantCtor c tys t) \<Longrightarrow> term_all Q C env t \<and> (\<forall>ty \<in> set tys. Q ty)"
  using term_tys_all_VariantCtor[of Q env c tys t] unfolding term_all_def by auto

lemma term_all_Record:
  assumes "term_all Q C env (CoreTm_Record flds)" and "(f, t) \<in> set flds"
  shows "term_all Q C env t"
  using term_tys_all_Record[OF term_all_tys[OF assms(1)] assms(2)] assms
  unfolding term_all_def by force

lemma term_all_RecordProj: "term_all Q C env (CoreTm_RecordProj t f) \<Longrightarrow> term_all Q C env t"
  using term_tys_all_RecordProj[of Q env t f] unfolding term_all_def by auto

lemma term_all_VariantProj: "term_all Q C env (CoreTm_VariantProj t c) \<Longrightarrow> term_all Q C env t"
  using term_tys_all_VariantProj[of Q env t c] unfolding term_all_def by auto

lemma term_all_ArrayProj:
  assumes "term_all Q C env (CoreTm_ArrayProj t idxs)"
  shows "term_all Q C env t \<and> (\<forall>i \<in> set idxs. term_all Q C env i)"
  using term_tys_all_ArrayProj[OF term_all_tys[OF assms]] assms
  unfolding term_all_def by auto

lemma term_all_Match:
  assumes "term_all Q C env (CoreTm_Match s arms)"
  shows "term_all Q C env s \<and> (\<forall>(p, body) \<in> set arms. term_all Q C env body)"
  using term_tys_all_Match[OF term_all_tys[OF assms]] assms
  unfolding term_all_def by force

lemma term_all_Sizeof: "term_all Q C env (CoreTm_Sizeof t) \<Longrightarrow> term_all Q C env t"
  using term_tys_all_Sizeof[of Q env t] unfolding term_all_def by auto



section \<open>Runtime types have no mathematical types\<close>

lemma is_runtime_type_g_math_free: "is_runtime_type_g G R ty \<Longrightarrow> math_free ty"
  by (induction ty) (auto simp: list_all_iff)

lemma is_runtime_type_math_free: "is_runtime_type env ty \<Longrightarrow> math_free ty"
  unfolding is_runtime_type_def by (rule is_runtime_type_g_math_free)

(* In a module with no ghost datatype every payload is a runtime type. *)
lemma ghost_free_tables_math_free:
  assumes "ghost_datatypes env = {}" and "tyenv_well_formed env"
  shows "tables_math_free env"
  unfolding tables_math_free_def
proof (intro allI impI)
  fix ctor dt tyvars payloadTy
  assume lk: "fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)"
  have ng: "dt \<notin> ghost_datatypes env" using assms(1) by simp
  show "math_free payloadTy"
    by (rule is_runtime_type_g_math_free[OF tyenv_nonghost_payloads_runtime_g[OF assms(2) lk ng]])
qed


section \<open>The environment and the state of a Let\<close>

(* let_env (SizeBound.thy) is the environment in which core_term_type types
   the body of a Let. *)
lemma let_env_wf:
  assumes "tyenv_well_formed env" and "core_term_type env NotGhost t1 = Some ty1"
  shows "tyenv_well_formed (let_env env x ty1)"
proof -
  have wk: "is_well_kinded env ty1" by (rule core_term_type_well_kinded[OF assms(2,1)])
  have rt: "NotGhost = NotGhost \<longrightarrow> is_runtime_type env ty1"
    using core_term_type_notghost_runtime[OF assms(2,1)] by simp
  from tyenv_well_formed_declare_var[OF assms(1) wk rt,
         where var = x and c = "finsert x (TE_ConstLocals env)"]
  show ?thesis by (simp add: let_env_def)
qed

(* bind_const_local_sound is for the environment of a quantifier's body, which
   differs from let_env in TE_GhostLocals only; state_matches_env does not
   read that field. *)
lemma let_env_state:
  fixes state :: "'w InterpState"
  assumes "state_matches_env state env storeTyping" and "tyenv_well_formed env"
    and "core_term_type env NotGhost t1 = Some ty1"
    and "value_has_type env v (apply_subst (IS_TyArgs state) ty1)"
  shows "state_matches_env (bind_const_local x v state) (let_env env x ty1)
           (storeTyping @ [apply_subst (IS_TyArgs state) ty1])"
proof -
  let ?envQ = "env \<lparr> TE_LocalVars := fmupd x ty1 (TE_LocalVars env),
                     TE_GhostLocals := finsert x (TE_GhostLocals env),
                     TE_ConstLocals := finsert x (TE_ConstLocals env) \<rparr>"
  have wk: "is_well_kinded env ty1" by (rule core_term_type_well_kinded[OF assms(3,2)])
  have eq: "state_matches_env s (let_env env x ty1) st = state_matches_env s ?envQ st"
    for s :: "'w InterpState" and st
    by (rule state_matches_env_cong_env) (simp_all add: let_env_def)
  show ?thesis
    unfolding eq by (rule bind_const_local_sound(1)[OF assms(1,2) wk assms(4)])
qed


section \<open>The interpreter does not change the datatype table\<close>

(* interp_function_call_static (CoreInterpPreservation.thy) covers the other
   static fields but not IS_Datatypes; this is the same induction for that
   field. *)

definition datatypes_eq :: "'w InterpState \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "datatypes_eq state state' \<equiv> IS_Datatypes state' = IS_Datatypes state"

lemma datatypes_eq_refl: "datatypes_eq state state"
  by (simp add: datatypes_eq_def)

lemma datatypes_eq_trans:
  assumes "datatypes_eq s1 s2" and "datatypes_eq s2 s3"
  shows "datatypes_eq s1 s3"
  using assms by (simp add: datatypes_eq_def)

lemma datatypes_eq_restore_scope:
  assumes "datatypes_eq state state'"
  shows "datatypes_eq state (restore_scope state state')"
  using assms by (simp add: datatypes_eq_def)

lemma datatypes_eq_restore_scope_mode:
  assumes "datatypes_eq (state \<lparr> IS_Ghost := g \<rparr>) state'"
  shows "datatypes_eq state (restore_scope state state')"
  using assms by (simp add: datatypes_eq_def)

lemma datatypes_eq_bind_mutable_local:
  "datatypes_eq state (bind_mutable_local varName val state)"
  by (simp add: datatypes_eq_def Let_def)

lemma datatypes_eq_bind_var_local:
  "datatypes_eq state (bind_var_local mode varName val state)"
  by (simp add: datatypes_eq_def Let_def)

lemma datatypes_eq_reset_ghost:
  assumes "datatypes_eq (state \<lparr> IS_Ghost := g \<rparr>) state'"
  shows "datatypes_eq state (state' \<lparr> IS_Ghost := IS_Ghost state \<rparr>)"
  using assms by (simp add: datatypes_eq_def)

lemma process_one_arg_keeps_datatypes:
  assumes "process_one_arg arg (Inr state) = Inr state'"
  shows "IS_Datatypes state' = IS_Datatypes state"
proof -
  obtain name vr gh refRes valRes where arg_eq: "arg = ((name, vr, gh), refRes, valRes)"
    by (cases arg) auto
  show ?thesis
  proof (cases vr)
    case Var
    show ?thesis
    proof (cases valRes)
      case (Inl err)
      with arg_eq Var assms show ?thesis by simp
    next
      case (Inr val)
      with arg_eq Var assms show ?thesis by (auto simp: Let_def)
    qed
  next
    case Ref
    show ?thesis
    proof (cases refRes)
      case (Inl err)
      with arg_eq Ref assms show ?thesis by simp
    next
      case (Inr addrPath)
      obtain addr path where addrPath_eq: "addrPath = (addr, path)" by (cases addrPath)
      show ?thesis
      proof (cases valRes)
        case Inl
        with arg_eq Ref Inr addrPath_eq assms show ?thesis by simp
      next
        case (Inr v)
        with arg_eq Ref \<open>refRes = Inr addrPath\<close> addrPath_eq assms show ?thesis by auto
      qed
    qed
  qed
qed

lemma fold_process_one_arg_keeps_datatypes:
  assumes "fold process_one_arg args (Inr state) = Inr state'"
  shows "IS_Datatypes state' = IS_Datatypes state"
  using assms
proof (induction args arbitrary: state)
  case Nil
  then show ?case by simp
next
  case (Cons arg args)
  show ?case
  proof (cases "process_one_arg arg (Inr state)")
    case (Inl err)
    then have "fold process_one_arg (arg # args) (Inr state) = Inl err"
      by (simp add: fold_process_one_arg_error)
    with Cons.prems show ?thesis by simp
  next
    case (Inr state1)
    from Inr Cons.prems have "fold process_one_arg args (Inr state1) = Inr state'"
      by simp
    from Cons.IH[OF this] process_one_arg_keeps_datatypes[OF Inr] show ?thesis by simp
  qed
qed

lemma apply_ref_updates_keeps_datatypes:
  assumes "apply_ref_updates state lvs vs = Inr state'"
  shows "IS_Datatypes state' = IS_Datatypes state"
  using assms
proof (induction state lvs vs arbitrary: state' rule: apply_ref_updates.induct)
  case (1 state)
  then show ?case by simp
next
  case (2 state addr path rest_lvals newVal rest_vals)
  show ?case
  proof (cases "update_value_at_path (IS_Store state ! addr) path newVal")
    case (Inl err)
    with 2 show ?thesis by simp
  next
    case (Inr updated_val)
    let ?state1 = "state \<lparr> IS_Store := (IS_Store state)[addr := updated_val] \<rparr>"
    from Inr 2(2) have rec: "apply_ref_updates ?state1 rest_lvals rest_vals = Inr state'"
      by simp
    from "2.IH"[OF Inr refl rec] show ?thesis by simp
  qed
qed simp_all

lemma perform_swap_keeps_datatypes:
  assumes "perform_swap state lv1 lv2 = Inr state'"
  shows "IS_Datatypes state' = IS_Datatypes state"
proof -
  obtain addr1 path1 where lv1_eq: "lv1 = (addr1, path1)" by (cases lv1)
  obtain addr2 path2 where lv2_eq: "lv2 = (addr2, path2)" by (cases lv2)
  from assms lv1_eq lv2_eq
  show ?thesis
    by (auto simp: Let_def split: sum.splits)
qed

lemma interp_keeps_datatypes_aux:
  shows "\<forall>(state :: 'w InterpState) res.
           interp_statement d fuel state stmt = Inr res \<longrightarrow>
             datatypes_eq state (result_state res)"
    and "\<forall>(state :: 'w InterpState) res.
           interp_statement_list d fuel state stmts = Inr res \<longrightarrow>
             datatypes_eq state (result_state res)"
    and "\<forall>(state :: 'w InterpState) state' retVal.
           interp_function_call d fuel state fnName argTys argTms = Inr (state', retVal) \<longrightarrow>
             datatypes_eq state state'"
proof (induction fuel arbitrary: stmt stmts fnName argTys argTms rule: nat.induct)
  case zero
  {
    case 1 show ?case by simp
  next
    case 2 show ?case by simp
  next
    case 3 show ?case by simp
  }
next
  case (Suc fuel)
  note IH_stmt = Suc.IH(1)
  note IH_stmt_list = Suc.IH(2)
  note IH_call = Suc.IH(3)
  {
    case (1 stmt) show ?case
    proof (intro allI impI)
      fix state :: "'w InterpState" and res :: "'w ExecResult"
      assume H: "interp_statement d (Suc fuel) state stmt = Inr res"
      show "datatypes_eq state (result_state res)"
      proof (cases stmt)
        case (CoreStmt_VarDecl g varName vr ty initTm)
        show ?thesis
        proof (cases vr)
          case Var
          from Var H CoreStmt_VarDecl obtain initVal where
            vp: "value_position (raise_mode state g)
                   (interp_term d fuel (raise_mode state g) initTm) = Inr initVal"
            by (auto split: sum.splits)
          note iv = value_position_InrD[OF vp]
          note cc = vp[unfolded iv]
          from Var H[symmetric] CoreStmt_VarDecl iv cc show ?thesis
            by (simp add: datatypes_eq_def Let_def)
        next
          case Ref
          \<comment> \<open>Two branches: const-base (copy) or writable-base (alias). \<close>
          from Ref H CoreStmt_VarDecl obtain baseName where
            base: "lvalue_base_name initTm = Some baseName"
            by (cases "lvalue_base_name initTm") simp_all
          show ?thesis
          proof (cases "baseName |\<in>| IS_ConstLocals state
                        \<or> (fmlookup (IS_Locals state) baseName = None
                           \<and> fmlookup (IS_Refs state) baseName = None)")
            case True
            with Ref H CoreStmt_VarDecl base obtain val where
              iv: "interp_term d fuel (raise_mode state g) initTm = Inr val"
              by (auto split: sum.splits)
            from Ref H[symmetric] CoreStmt_VarDecl base True iv show ?thesis
              by (simp add: datatypes_eq_def Let_def)
          next
            case False
            with Ref H CoreStmt_VarDecl base obtain addrPath tmVal where
              lv: "interp_writable_lvalue d fuel (raise_mode state g) initTm = Inr addrPath" and
              tv: "interp_term d fuel (raise_mode state g) initTm = Inr tmVal"
              by (auto split: sum.splits)
            from Ref H[symmetric] CoreStmt_VarDecl base False lv tv show ?thesis
              by (simp add: datatypes_eq_def)
          qed
        qed
      next
        case (CoreStmt_VarDeclCall g varName varTy castOpt fnName argTys argTms)
        \<comment> \<open>Run the call (giving newState), apply the cast, then alloc and bind. \<close>
        from H CoreStmt_VarDeclCall obtain newState retVal where
          call: "interp_function_call d fuel (raise_mode state g) fnName argTys argTms
                   = Inr (newState, retVal)"
          by (auto split: sum.splits prod.splits)
        from IH_call call have "datatypes_eq (raise_mode state g) newState" by blast
        \<comment> \<open>The statement puts the mode of the original state back.\<close>
        hence call_eq: "datatypes_eq state (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>)"
          by (rule datatypes_eq_reset_ghost)
        from H CoreStmt_VarDeclCall call obtain initVal where
          vp0: "value_position (raise_mode state g) (apply_cast_opt castOpt retVal) = Inr initVal"
          by (auto split: sum.splits)
        note cast = value_position_InrD[OF vp0] vp0[unfolded value_position_InrD[OF vp0]]
        from H[symmetric] CoreStmt_VarDeclCall call cast
        have "datatypes_eq (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>) (result_state res)"
          by (simp add: datatypes_eq_def Let_def)
        with call_eq show ?thesis by (rule datatypes_eq_trans)
      next
        case (CoreStmt_Fix _ _) with H show ?thesis by simp
      next
        case (CoreStmt_Obtain obLoc varName varTy condTm)
        show ?thesis
        proof (cases d)
          case d_zero: QZero
          with H CoreStmt_Obtain show ?thesis by simp
        next
          case d_Suc: (QSup df)
          from H[symmetric] CoreStmt_Obtain d_Suc obtain witness where
            res_eq: "res = Continue (bind_mutable_local varName witness state)"
            by (auto simp del: bind_mutable_local.simps split: sum.splits)
          show ?thesis
            by (simp only: res_eq result_state.simps datatypes_eq_bind_mutable_local)
        qed
      next
        case (CoreStmt_Use _) with H show ?thesis by simp
      next
        case (CoreStmt_Assign g lhsLv rhsTm)
        from H CoreStmt_Assign obtain addr path where
          lv: "interp_writable_lvalue d fuel (raise_mode state g) lhsLv = Inr (addr, path)"
          by (auto split: sum.splits)
        from H CoreStmt_Assign lv obtain rhsVal where
          vp: "value_position (raise_mode state g)
                 (interp_term d fuel (raise_mode state g) rhsTm) = Inr rhsVal"
          by (auto split: sum.splits)
        note rv = value_position_InrD[OF vp]
        note cc = vp[unfolded rv]
        from H CoreStmt_Assign lv rv cc obtain newVal where
          upd: "update_value_at_path (IS_Store state ! addr) path rhsVal = Inr newVal"
          by (auto simp: Let_def split: sum.splits)
        from H[symmetric] CoreStmt_Assign lv rv cc upd show ?thesis
          by (simp add: datatypes_eq_def Let_def)
      next
        case (CoreStmt_AssignCall g lhsLv castOpt fnName argTys argTms)
        \<comment> \<open>Run the call (newState), apply cast, resolve lhs in newState, store. \<close>
        from H CoreStmt_AssignCall obtain newState retVal where
          call: "interp_function_call d fuel (raise_mode state g) fnName argTys argTms
                   = Inr (newState, retVal)"
          by (auto split: sum.splits prod.splits)
        from IH_call call have "datatypes_eq (raise_mode state g) newState" by blast
        \<comment> \<open>The statement puts the mode of the original state back.\<close>
        hence call_eq: "datatypes_eq state (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>)"
          by (rule datatypes_eq_reset_ghost)
        from H CoreStmt_AssignCall call obtain rhsVal where
          vp0: "value_position (raise_mode state g) (apply_cast_opt castOpt retVal) = Inr rhsVal"
          by (auto split: sum.splits)
        note cast = value_position_InrD[OF vp0] vp0[unfolded value_position_InrD[OF vp0]]
        from H CoreStmt_AssignCall call cast obtain addr path where
          lv: "interp_writable_lvalue d fuel newState lhsLv = Inr (addr, path)"
          by (auto split: sum.splits)
        from H CoreStmt_AssignCall lv call cast obtain newVal where
          upd: "update_value_at_path (IS_Store newState ! addr) path rhsVal = Inr newVal"
          by (auto simp: Let_def split: sum.splits)
        from H[symmetric] CoreStmt_AssignCall lv call cast upd
        have "datatypes_eq (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>) (result_state res)"
          by (simp add: datatypes_eq_def Let_def)
        with call_eq show ?thesis by (rule datatypes_eq_trans)
      next
        case (CoreStmt_Swap g lhsTm rhsTm)
        from H CoreStmt_Swap obtain lhsLv where
          lhs: "interp_writable_lvalue d fuel (raise_mode state g) lhsTm = Inr lhsLv"
          by (auto split: sum.splits)
        with H CoreStmt_Swap obtain rhsLv where
          rhs: "interp_writable_lvalue d fuel (raise_mode state g) rhsTm = Inr rhsLv"
          by (auto split: sum.splits)
        with H CoreStmt_Swap lhs obtain newState where
          sw: "perform_swap state lhsLv rhsLv = Inr newState"
          and res_eq: "res = Continue newState"
          by (auto split: sum.splits)
        from perform_swap_keeps_datatypes[OF sw] res_eq show ?thesis
          by (simp add: datatypes_eq_def)
      next
        case (CoreStmt_Return tm)
        with H obtain val where
          "interp_term d fuel state tm = Inr val"
          and res_eq: "res = Return state val"
          by (auto split: sum.splits)
        then show ?thesis by (simp add: datatypes_eq_refl)
      next
        case (CoreStmt_Assert condOpt proofBody)
        show ?thesis
        proof (cases condOpt)
          case None
          with H CoreStmt_Assert show ?thesis by simp
        next
          case (Some condTm)
          from H CoreStmt_Assert Some obtain condVal where
            cv: "interp_term d fuel (state \<lparr> IS_Ghost := Ghost \<rparr>) condTm = Inr condVal"
            by (auto split: sum.splits)
          have "res = Continue state"
          proof (cases condVal)
            case (CV_Bool b)
            with H CoreStmt_Assert Some cv show ?thesis by (cases b) simp_all
          qed (use H CoreStmt_Assert Some cv in simp_all)
          then show ?thesis by (simp add: datatypes_eq_refl)
        qed
      next
        case (CoreStmt_Assume _) with H
        have "res = Continue state" by simp
        then show ?thesis by (simp add: datatypes_eq_refl)
      next
        case (CoreStmt_While g condTm invars decr bodyStmts)
        \<comment> \<open>The run succeeded, so the invariants were evaluated and all held. \<close>
        from H CoreStmt_While obtain invarVals where
          iv: "interp_term_list d fuel (state \<lparr> IS_Ghost := Ghost \<rparr>) invars = Inr invarVals" and
          ie: "conditions_error invarVals = None"
          by (auto split: sum.splits option.splits)
        note [simp] = iv ie
        from H CoreStmt_While obtain condVal where
          vp: "value_position (raise_mode state g)
                 (interp_term d fuel (raise_mode state g) condTm) = Inr condVal"
          by (auto split: sum.splits)
        note cv = value_position_InrD[OF vp] vp[unfolded value_position_InrD[OF vp]]
        show ?thesis
        proof (cases condVal)
          case (CV_Bool b)
          show ?thesis
          proof (cases b)
            case False
            with CoreStmt_While H cv CV_Bool
            have "res = Continue state" by simp
            then show ?thesis by (simp add: datatypes_eq_refl)
          next
            case True
            \<comment> \<open>The decreases-term (if any) was evaluated before the body. \<close>
            with CoreStmt_While H cv CV_Bool
            obtain decrVal where
              dv: "eval_decreases (interp_term d fuel (state \<lparr> IS_Ghost := Ghost \<rparr>)) decr = Inr decrVal"
              by (auto split: sum.splits)
            note [simp] = dv
            from CoreStmt_While H cv CV_Bool True
            obtain bodyRes where
              body: "interp_statement_list d fuel (raise_mode state g) bodyStmts = Inr bodyRes"
              by (auto split: sum.splits)
            from IH_stmt_list body
            have body_eq: "datatypes_eq (raise_mode state g) (result_state bodyRes)" by blast
            show ?thesis
            proof (cases bodyRes)
              case (Continue state1)
              let ?rs = "restore_scope state state1"
              from body_eq Continue have eq1: "datatypes_eq (raise_mode state g) state1" by simp
              have eq_rs: "datatypes_eq state ?rs"
                by (rule datatypes_eq_restore_scope_mode[OF eq1])
              \<comment> \<open>The decreases-term was evaluated again after the body, and the
                  check passed. \<close>
              from CoreStmt_While H cv CV_Bool True body Continue
              obtain decrVal' where
                dv': "eval_decreases (interp_term d fuel (?rs \<lparr> IS_Ghost := Ghost \<rparr>)) decr
                        = Inr decrVal'" and
                de: "decreases_error (map_option DE_Value decrVal) decrVal' = None"
                by (auto split: sum.splits option.splits)
              from CoreStmt_While H cv CV_Bool True body Continue dv' de
              have rec_eq: "interp_statement d fuel ?rs
                               (CoreStmt_While g condTm invars decr bodyStmts) = Inr res"
                by simp
              from IH_stmt rec_eq
              have "datatypes_eq ?rs (result_state res)" by blast
              with eq_rs show ?thesis by (rule datatypes_eq_trans)
            next
              case (Return state1 v)
              from body_eq Return have eq1: "datatypes_eq (raise_mode state g) state1" by simp
              from CoreStmt_While H cv CV_Bool True body Return
              have res_eq: "res = Return (restore_scope state state1) v"
                by simp
              show ?thesis
                by (simp only: res_eq result_state.simps datatypes_eq_restore_scope_mode[OF eq1])
            qed
          qed
        \<comment> \<open>Non-bool cond value: TypeError, contradicts H. \<close>
        qed (use CoreStmt_While H cv in simp_all)
      next
        case (CoreStmt_Match g scrutTm arms)
        from H CoreStmt_Match obtain scrutVal where
          sv: "interp_term d fuel (raise_mode state g) scrutTm = Inr scrutVal"
          by (auto split: sum.splits)
        from H CoreStmt_Match sv obtain armStmts where
          arm: "find_matching_arm scrutVal arms = Inr armStmts"
          by (auto split: sum.splits)
        from H CoreStmt_Match sv arm obtain bodyRes where
          body: "interp_statement_list d fuel (raise_mode state g) armStmts = Inr bodyRes"
          by (auto split: sum.splits)
        from IH_stmt_list body
        have body_eq: "datatypes_eq (raise_mode state g) (result_state bodyRes)" by blast
        show ?thesis
        proof (cases bodyRes)
          case (Continue state1)
          from body_eq Continue have eq1: "datatypes_eq (raise_mode state g) state1" by simp
          from CoreStmt_Match H sv arm body Continue
          have res_eq: "res = Continue (restore_scope state state1)" by simp
          show ?thesis
            by (simp only: res_eq result_state.simps datatypes_eq_restore_scope_mode[OF eq1])
        next
          case (Return state1 v)
          from body_eq Return have eq1: "datatypes_eq (raise_mode state g) state1" by simp
          from CoreStmt_Match H sv arm body Return
          have res_eq: "res = Return (restore_scope state state1) v" by simp
          show ?thesis
            by (simp only: res_eq result_state.simps datatypes_eq_restore_scope_mode[OF eq1])
        qed
      next
        case (CoreStmt_ShowHide _ _) with H
        have "res = Continue state" by simp
        then show ?thesis by (simp add: datatypes_eq_refl)
      next
        case (CoreStmt_Block body)
        from H CoreStmt_Block obtain bodyRes where
          body: "interp_statement_list d fuel state body = Inr bodyRes"
          by (auto split: sum.splits)
        from IH_stmt_list body
        have body_eq: "datatypes_eq state (result_state bodyRes)" by blast
        show ?thesis
        proof (cases bodyRes)
          case (Continue state1)
          from body_eq Continue have eq1: "datatypes_eq state state1" by simp
          from CoreStmt_Block H body Continue
          have res_eq: "res = Continue (restore_scope state state1)" by simp
          show ?thesis
            by (simp only: res_eq result_state.simps datatypes_eq_restore_scope[OF eq1])
        next
          case (Return state1 v)
          from body_eq Return have eq1: "datatypes_eq state state1" by simp
          from CoreStmt_Block H body Return
          have res_eq: "res = Return (restore_scope state state1) v" by simp
          show ?thesis
            by (simp only: res_eq result_state.simps datatypes_eq_restore_scope[OF eq1])
        qed
      qed
    qed
  next
    case (2 stmts) show ?case
    proof (intro allI impI)
      fix state :: "'w InterpState" and res :: "'w ExecResult"
      assume H: "interp_statement_list d (Suc fuel) state stmts = Inr res"
      show "datatypes_eq state (result_state res)"
      proof (cases stmts)
        case Nil
        with H have "res = Continue state" by simp
        then show ?thesis by (simp add: datatypes_eq_refl)
      next
        case (Cons stmt1 rest)
        with H obtain res1 where
          r1: "interp_statement d fuel state stmt1 = Inr res1"
          by (auto split: sum.splits)
        from IH_stmt r1 have eq1: "datatypes_eq state (result_state res1)" by blast
        show ?thesis
        proof (cases res1)
          case (Continue state1)
          from eq1 Continue have step1: "datatypes_eq state state1" by simp
          from Cons H r1 Continue
          have rec: "interp_statement_list d fuel state1 rest = Inr res" by simp
          from IH_stmt_list rec have step2: "datatypes_eq state1 (result_state res)" by blast
          from step1 step2 show ?thesis by (rule datatypes_eq_trans)
        next
          case (Return state1 v)
          from Cons H r1 Return have "res = Return state1 v" by simp
          with eq1 Return show ?thesis by simp
        qed
      qed
    qed
  next
    case (3 fnName argTys argTms) show ?case
    proof (intro allI impI)
      fix state :: "'w InterpState" and state' :: "'w InterpState" and retVal
      assume H0: "interp_function_call d (Suc fuel) state fnName argTys argTms = Inr (state', retVal)"
      \<comment> \<open>Take the call apart: the function, the state with the arguments bound, and
          the body's result. The contract checks passed and did not change the state,
          so the body's result is the call's result. \<close>
      let ?refResults = "\<lambda>f. map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms"
      let ?valResults = "\<lambda>f. map_args (interp_term d fuel) state (IF_Args f) argTms"
      from interp_function_call_InrE[OF H0] obtain f preCallState m where
        f_lookup: "fmlookup (IS_Functions state) fnName = Some f" and
        len_eq: "length argTms = length (IF_Args f)" and
        tyLen_eq: "length argTys = length (IF_TyArgs f)" and
        fold_eq: "fold process_one_arg (zip (IF_Args f) (zip (?refResults f) (?valResults f)))
                    (Inr (state \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||},
                                  IS_TyArgs := fmap_of_list (zip (IF_TyArgs f)
                                                 (map (apply_subst (IS_TyArgs state)) argTys)) \<rparr>))
                  = Inr preCallState" and
        body: "call_body (interp_statement_list d fuel) state f
                 (map (apply_subst (IS_TyArgs state)) argTys)
                 (?refResults f) (?valResults f) (update_decreases_entry fnName m preCallState)
               = Inr (state', retVal)"
        by blast
      \<comment> \<open>The body runs with the decreases-entry of the function set. \<close>
      let ?enterState = "update_decreases_entry fnName m preCallState"
      from fold_process_one_arg_keeps_datatypes[OF fold_eq]
      have pre_gf: "IS_Datatypes preCallState = IS_Datatypes state"
        by simp

      show "datatypes_eq state state'"
      proof (cases "IF_Body f")
        case (Inl bodyStmts)
        \<comment> \<open>Babylon body. \<close>
        from body Inl
        obtain bodyRes where bodyEval:
          "interp_statement_list d fuel ?enterState bodyStmts = Inr bodyRes"
          by (cases "interp_statement_list d fuel ?enterState bodyStmts")
             (simp_all add: call_body_def)
        show ?thesis
        proof (cases bodyRes)
          case (Continue _)
          with body Inl bodyEval show ?thesis
            by (simp add: call_body_def)
        next
          case (Return postCallState bodyRetVal)
          from IH_stmt_list bodyEval
          have "datatypes_eq ?enterState (result_state bodyRes)" by blast
          with Return have body_eq: "datatypes_eq preCallState postCallState"
            by (simp add: datatypes_eq_def)
          from body Inl bodyEval Return
          have state'_eq: "state' = restore_scope state postCallState"
            by (simp add: call_body_def split: sum.splits)
          from state'_eq body_eq pre_gf show ?thesis
            by (simp add: datatypes_eq_def)
        qed
      next
        case (Inr externFun)
        \<comment> \<open>Extern function. \<close>
        let ?tys = "map (apply_subst (IS_TyArgs state)) argTys"
        let ?vals = "rights (?valResults f)"
        let ?refs = "rights (map (\<lambda>((_, vr, _), refResult).
                                      if vr = Ref then refResult else Inl TypeError)
                                 (zip (IF_Args f) (?refResults f)))"
        from call_body_extern_InrD[OF Inr body]
        obtain newWorld refUpdates where
          ext_eq: "externFun (IS_World state) ?tys ?vals = Some (newWorld, refUpdates, retVal)" and
          final_eq: "apply_ref_updates (state \<lparr> IS_World := newWorld \<rparr>) ?refs refUpdates
                       = Inr state'"
          by (elim exE conjE)
        let ?stateW = "state \<lparr> IS_World := newWorld \<rparr>"
        from apply_ref_updates_keeps_datatypes[OF final_eq] show ?thesis
          by (simp add: datatypes_eq_def)
      qed
    qed
  }
qed

theorem interp_function_call_keeps_datatypes:
  assumes "interp_function_call d fuel state fnName argTys argTms = Inr (state', retVal)"
  shows "IS_Datatypes state' = IS_Datatypes state"
  using interp_keeps_datatypes_aux(3)[rule_format, OF assms] by (simp add: datatypes_eq_def)


section \<open>A pure call inside a term\<close>

(* interp_term throws away the state that a call returns. For a function
   that is_pure_fun accepts (no ref parameter, not impure) that state is
   the state before the call. *)

(* No ref parameter: the call can change no cell of the caller's store. *)
lemma pure_fun_no_ref_addrs:
  assumes "is_pure_fun state fnName"
  shows "call_ref_addrs state fnName argTms = {}"
proof -
  have False if lk: "fmlookup (IS_Functions state) fnName = Some f"
    and i: "i < length (IF_Args f)" and r: "fst (snd (IF_Args f ! i)) = Ref" for f i
  proof -
    from assms lk have "\<not> list_ex (\<lambda>(_, vr, _). vr = Ref) (IF_Args f)" by simp
    moreover have "IF_Args f ! i \<in> set (IF_Args f)" using i by simp
    ultimately show False using r by (auto simp: list_ex_iff case_prod_beta)
  qed
  then show ?thesis unfolding call_ref_addrs_def by blast
qed

(* Every field but the world, from is_pure_fun alone. (The interpreter does
   not check purity: in a state whose function table is not well-typed, the
   body of a function with IF_Impure = False could call an impure extern
   function, which changes the world.) *)
lemma pure_call_state_upto_world:
  fixes state :: "'w InterpState"
  assumes pure: "is_pure_fun state fnName"
    and call: "interp_function_call d fuel state fnName tyArgs argTms = Inr (state', v)"
  shows "state' = state \<lparr> IS_World := IS_World state' \<rparr>"
proof -
  note fr = interp_function_call_frame[OF call]
  note st = static_parts_eqD[OF interp_function_call_static[OF call]]
  have dt: "IS_Datatypes state' = IS_Datatypes state"
    by (rule interp_function_call_keeps_datatypes[OF call])
  have store: "IS_Store state' = IS_Store state"
  proof (rule nth_equalityI)
    show "length (IS_Store state') = length (IS_Store state)" by (rule fr(5))
    fix a assume "a < length (IS_Store state')"
    then have a: "a < length (IS_Store state)" using fr(5) by simp
    have "a \<notin> call_ref_addrs state fnName argTms"
      using pure_fun_no_ref_addrs[OF pure] by simp
    from fr(6)[OF a this] show "IS_Store state' ! a = IS_Store state ! a" .
  qed
  show ?thesis
    by (rule InterpState.equality)
       (simp_all add: fr(1-3) st dt store interp_function_call_owned[OF call])
qed

(* The world too, when the function table respects purity
   (CoreInterpWorld.thy). *)
lemma pure_call_state_purity:
  fixes state :: "'w InterpState"
  assumes pure: "is_pure_fun state fnName"
    and rp: "funs_respect_purity funInfos (IS_Functions state)"
    and info: "fmlookup funInfos fnName = Some info" and np: "\<not> FI_Impure info"
    and call: "interp_function_call d fuel state fnName tyArgs argTms = Inr (state', v)"
  shows "state' = state"
proof -
  have w: "IS_World state' = IS_World state"
    by (rule pure_function_call_keeps_world[OF rp info np call])
  have "state' = state \<lparr> IS_World := IS_World state' \<rparr>"
    by (rule pure_call_state_upto_world[OF pure call])
  also have "\<dots> = state" unfolding w by simp
  finally show ?thesis .
qed

(* In a state that matches a type environment the function table does. *)
lemma pure_call_state:
  fixes state :: "'w InterpState"
  assumes pure: "is_pure_fun state fnName"
    and sme: "state_matches_env state env storeTyping"
    and call: "interp_function_call d fuel state fnName tyArgs argTms = Inr (state', v)"
  shows "state' = state"
proof -
  from pure obtain f where lk: "fmlookup (IS_Functions state) fnName = Some f"
    and ni: "\<not> IF_Impure f"
    by (auto split: option.splits)
  from sme have fe: "funs_exist_in_state state env" and ne: "no_extra_funs state env"
    by (simp_all add: state_matches_env_def)
  from ne lk obtain info where info: "fmlookup (TE_Functions env) fnName = Some info"
    unfolding no_extra_funs_def by (cases "fmlookup (TE_Functions env) fnName") auto
  from fe[unfolded funs_exist_in_state_def, rule_format, OF info] lk
  have "fun_info_matches_interp_fun env info f" by simp
  then have np: "\<not> FI_Impure info" using ni by (simp add: fun_info_matches_interp_fun_def)
  show ?thesis
    by (rule pure_call_state_purity[OF pure funs_exist_in_state_respect_purity[OF fe] info np call])
qed

end
