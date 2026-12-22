theory EraseGhostModuleSimulation
  imports EraseGhostSimulation EraseGhostModuleTyping ErasedIsGhostFree GhostFreeQuantifierFree
begin

(* The ghost erasure simulation, for a module.

   erase_ghost_simulation (EraseGhostSimulation.thy) is about two states
   related by state_erased. This theory applies it to the states that
   make_interp_state builds for a module m and for erase_ghost_module m, and
   to a call of a function that is not ghost: if the call succeeds in the
   state of m, the call without its ghost arguments succeeds in the state of
   the erased module, at the same depth and fuel, with the same return value.
   The state of the erased module is the erased state of m, and the final
   state of the call is the erased final state of the call in m
   (erase_ghost_state; erase_ghost_module_simulation, at the end, and
   erase_ghost_module_simulation_noargs for a function without parameters,
   such as main).

   The two states are not related by state_erased, which asks for equal
   constructor tables: the erased module has lost its ghost datatypes. So the
   proof goes through a third state, `mid`: the state of the erased module
   with the constructor tables of the state of m.

    - The state of m and mid are related by state_erased, and the simulation
      gives the call in mid.
    - The state of the erased module is mid with smaller tables (tables_sub),
      so the call in it is a TypeError or the same as in mid
      (CoreInterpTables.thy), and it is not a TypeError because the erased
      module is well-typed (type soundness). *)


(* ========================================================================== *)
(* The erased module is closed *)
(* ========================================================================== *)

(* Globals are not erased, and the signatures and the definitions of the
   functions are filtered by the same predicate. *)
lemma core_module_closed_erase_ghost_module:
  assumes "core_module_closed m"
  shows "core_module_closed (erase_ghost_module m)"
  using assms unfolding core_module_closed_def
  by (simp add: erase_ghost_module_def)


(* ========================================================================== *)
(* The function of the erased module *)
(* ========================================================================== *)

lemma drop_ghost_zip:
  "drop_ghost flags (zip xs ys) = zip (drop_ghost flags xs) (drop_ghost flags ys)"
proof (induction flags arbitrary: xs ys)
  case Nil
  show ?case by simp
next
  case (Cons gh flags)
  show ?case by (cases xs; cases ys; cases gh) (simp_all add: Cons.IH)
qed

(* The InterpFun of an erased function is the erased InterpFun of the
   function. *)
lemma make_interp_fun_erase_ghost:
  assumes "fmlookup funs name = Some info"
  shows "make_interp_fun (erase_ghost_funinfo info) (erase_ghost_function funs name cf)
           (map_sum (erase_ghost_statement_list funs) id body)
         = erase_ghost_interp_fun funs name (make_interp_fun info cf body)"
proof -
  have "map snd (filter (\<lambda>(_, _, gh). gh = NotGhost) (FI_TmArgs info))
          = drop_ghost (param_ghost_flags info) (map snd (FI_TmArgs info))"
    unfolding param_ghost_flags_def by (simp add: drop_ghost_map drop_ghost_params)
  thus ?thesis
    using assms
    by (simp add: make_interp_fun_def erase_ghost_interp_fun_def erase_ghost_args_def
                  drop_ghost_zip)
qed


(* ========================================================================== *)
(* The two initial states *)
(* ========================================================================== *)

(* What make_interp_state builds for a normalized module. *)
lemma make_interp_state_normalizedE:
  assumes "CM_TypeSubst m = fmempty"
    and "make_interp_state world externs externAlloc m = Inr state"
  obtains funs where
    "build_interp_funs externs (CM_TyEnv m) (sorted_list_of_fmap (CM_Functions m)) = Inr funs"
    and "state = base_interp_state (CM_TyEnv m) world externAlloc
                   \<lparr> IS_Globals := CM_GlobalVars m, IS_Functions := funs \<rparr>"
proof -
  have n: "normalize_module m = m" by (rule normalize_module_id_when_empty[OF assms(1)])
  from assms(2) that show ?thesis
    unfolding make_interp_state_def n Let_def by (auto split: sum.splits)
qed

(* If make_interp_state succeeds on a closed module, it succeeds on the erased
   module: the extern functions of the erased module are extern functions of
   the module. *)
lemma make_interp_state_erase_ghost_succeeds:
  fixes state :: "'w InterpState"
  assumes closed: "core_module_closed m"
    and norm: "CM_TypeSubst m = fmempty"
    and mk: "make_interp_state world externs externAlloc m = Inr state"
  shows "\<exists>erased :: 'w InterpState.
           make_interp_state world externs externAlloc (erase_ghost_module m) = Inr erased"
proof (rule make_interp_state_succeeds[OF core_module_closed_erase_ghost_module[OF closed]])
  fix f cfE
  assume lkE: "fmlookup (CM_Functions (erase_ghost_module m)) f = Some cfE"
    and nb: "CF_Body cfE = None"
  from lkE obtain cf where
    lk: "fmlookup (CM_Functions m) f = Some cf" and
    ng: "tyenv_nonghost_fun (CM_TyEnv m) f" and
    cfE: "cfE = erase_ghost_function (TE_Functions (CM_TyEnv m)) f cf"
    unfolding erase_ghost_module_fun_lookup by blast
  from nb cfE have nb0: "CF_Body cf = None" by simp
  from ng obtain info where info: "fmlookup (TE_Functions (CM_TyEnv m)) f = Some info"
    unfolding tyenv_nonghost_fun_def by (auto split: option.splits)
  from make_interp_state_normalizedE[OF norm mk] obtain funs where
    bif: "build_interp_funs externs (CM_TyEnv m) (sorted_list_of_fmap (CM_Functions m))
            = Inr funs"
    by blast
  have mem: "(f, cf) \<in> set (sorted_list_of_fmap (CM_Functions m))"
    using lk by (simp add: sorted_list_of_fmap_mem_iff)
  from build_interp_funs_lookup_some[OF bif mem distinct_map_fst_sorted_list_of_fmap info] nb0
  show "f |\<in>| fmdom externs" by (auto intro: fmdomI)
qed

(* The function table of the state of the erased module: each function that is
   not ghost is the erased function of the state of the module. *)
lemma make_interp_state_erase_ghost_funs_erased:
  fixes state erased :: "'w InterpState"
  assumes closed: "core_module_closed m"
    and norm: "CM_TypeSubst m = fmempty"
    and mk: "make_interp_state world externs externAlloc m = Inr state"
    and mkE: "make_interp_state world externs externAlloc (erase_ghost_module m) = Inr erased"
  shows "funs_erased (CM_TyEnv m) state erased"
  unfolding funs_erased_def
proof (intro allI impI, elim conjE)
  fix name info
  let ?env = "CM_TyEnv m"
  let ?ft = "TE_Functions ?env"
  let ?mE = "erase_ghost_module m"
  assume info: "fmlookup ?ft name = Some info" and ng: "FI_Ghost info = NotGhost"
  have normE: "CM_TypeSubst ?mE = fmempty" using norm by simp
  from make_interp_state_normalizedE[OF norm mk] obtain funs where
    bif: "build_interp_funs externs ?env (sorted_list_of_fmap (CM_Functions m)) = Inr funs" and
    st: "state = base_interp_state ?env world externAlloc
                   \<lparr> IS_Globals := CM_GlobalVars m, IS_Functions := funs \<rparr>"
    by blast
  have fs: "IS_Functions state = funs" by (simp add: st)
  from make_interp_state_normalizedE[OF normE mkE] obtain funsE where
    bifE: "build_interp_funs externs (CM_TyEnv ?mE) (sorted_list_of_fmap (CM_Functions ?mE))
             = Inr funsE" and
    stE: "erased = base_interp_state (CM_TyEnv ?mE) world externAlloc
                     \<lparr> IS_Globals := CM_GlobalVars ?mE, IS_Functions := funsE \<rparr>"
    by blast
  have fsE: "IS_Functions erased = funsE" by (simp add: stE)
  \<comment> \<open>The function is defined in the module, and its erasure in the erased module.\<close>
  from closed info obtain cf where lk: "fmlookup (CM_Functions m) name = Some cf"
    unfolding core_module_closed_def by (metis fmlookup_dom_iff)
  let ?cfE = "erase_ghost_function ?ft name cf"
  have nf: "tyenv_nonghost_fun ?env name"
    using info ng by (auto simp: tyenv_nonghost_fun_def split: option.splits)
  have lkE: "fmlookup (CM_Functions ?mE) name = Some ?cfE"
    unfolding erase_ghost_module_fun_lookup using lk nf by blast
  have infoE: "fmlookup (TE_Functions (CM_TyEnv ?mE)) name = Some (erase_ghost_funinfo info)"
    unfolding erase_ghost_module_simps erase_ghost_tyenv_fun_lookup using info ng by blast
  have mem: "(name, cf) \<in> set (sorted_list_of_fmap (CM_Functions m))"
    using lk by (simp add: sorted_list_of_fmap_mem_iff)
  have memE: "(name, ?cfE) \<in> set (sorted_list_of_fmap (CM_Functions ?mE))"
    using lkE by (simp add: sorted_list_of_fmap_mem_iff)
  from build_interp_funs_lookup_some[OF bif mem distinct_map_fst_sorted_list_of_fmap info]
  obtain body where
    f: "fmlookup funs name = Some (make_interp_fun info cf body)" and
    body: "case CF_Body cf of
             Some stmts \<Rightarrow> body = Inl stmts
           | None \<Rightarrow> (\<exists>externFun. fmlookup externs name = Some externFun
                                 \<and> body = Inr externFun)"
    by blast
  from build_interp_funs_lookup_some[OF bifE memE distinct_map_fst_sorted_list_of_fmap infoE]
  obtain bodyE where
    fE: "fmlookup funsE name = Some (make_interp_fun (erase_ghost_funinfo info) ?cfE bodyE)" and
    bodyE: "case CF_Body ?cfE of
              Some stmts \<Rightarrow> bodyE = Inl stmts
            | None \<Rightarrow> (\<exists>externFun. fmlookup externs name = Some externFun
                                  \<and> bodyE = Inr externFun)"
    by blast
  have "bodyE = map_sum (erase_ghost_statement_list ?ft) id body"
    using body bodyE by (cases "CF_Body cf") auto
  with fE have "fmlookup funsE name
                  = Some (erase_ghost_interp_fun ?ft name (make_interp_fun info cf body))"
    by (simp add: make_interp_fun_erase_ghost[OF info])
  with f show "fmlookup (IS_Functions erased) name
                 = map_option (erase_ghost_interp_fun ?ft name) (fmlookup (IS_Functions state) name)"
    by (simp add: fs fsE)
qed


(* ========================================================================== *)
(* The erased state *)
(* ========================================================================== *)

(* A state with its static parts erased: the functions that are not ghost,
   each of them erased, and the constructor tables of the erased environment.

   This is the state of the erased program when the state has no frame and an
   empty store, as the state built for a module has, and the state after a
   call made from it. Inside a function the two runs have different stores,
   and what relates them is state_erased (ErasedState.thy). *)
definition erase_ghost_state :: "CoreTyEnv \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState" where
  "erase_ghost_state env st =
     st \<lparr> IS_Functions := fmmap_keys (erase_ghost_interp_fun (TE_Functions env))
                             (fmfilter (tyenv_nonghost_fun env) (IS_Functions st)),
          IS_Datatypes := TE_Datatypes (erase_ghost_tyenv env),
          IS_DataCtors := TE_DataCtors (erase_ghost_tyenv env),
          IS_DataCtorsByType := TE_DataCtorsByType (erase_ghost_tyenv env) \<rparr>"

lemma erase_ghost_state_simps [simp]:
  "IS_Globals (erase_ghost_state env st) = IS_Globals st"
  "IS_Locals (erase_ghost_state env st) = IS_Locals st"
  "IS_Refs (erase_ghost_state env st) = IS_Refs st"
  "IS_Store (erase_ghost_state env st) = IS_Store st"
  "IS_Owned (erase_ghost_state env st) = IS_Owned st"
  "IS_ConstLocals (erase_ghost_state env st) = IS_ConstLocals st"
  "IS_TyArgs (erase_ghost_state env st) = IS_TyArgs st"
  "IS_Ghost (erase_ghost_state env st) = IS_Ghost st"
  "IS_Decreases (erase_ghost_state env st) = IS_Decreases st"
  "IS_World (erase_ghost_state env st) = IS_World st"
  "IS_ExternAlloc (erase_ghost_state env st) = IS_ExternAlloc st"
  by (simp_all add: erase_ghost_state_def)

(* The interpreter state of the erased module is the erased interpreter state
   of the module. *)
theorem make_interp_state_erase_ghost:
  fixes state :: "'w InterpState"
  assumes closed: "core_module_closed m"
    and norm: "CM_TypeSubst m = fmempty"
    and mk: "make_interp_state world externs externAlloc m = Inr state"
  shows "make_interp_state world externs externAlloc (erase_ghost_module m)
         = Inr (erase_ghost_state (CM_TyEnv m) state)"
proof -
  let ?env = "CM_TyEnv m"
  let ?ft = "TE_Functions ?env"
  let ?mE = "erase_ghost_module m"
  have normE: "CM_TypeSubst ?mE = fmempty" using norm by simp
  from make_interp_state_erase_ghost_succeeds[OF closed norm mk]
  obtain erased :: "'w InterpState" where
    mkE: "make_interp_state world externs externAlloc ?mE = Inr erased"
    by blast
  from make_interp_state_normalizedE[OF norm mk] obtain funs where
    st: "state = base_interp_state ?env world externAlloc
                   \<lparr> IS_Globals := CM_GlobalVars m, IS_Functions := funs \<rparr>"
    by blast
  from make_interp_state_normalizedE[OF normE mkE] obtain funsE where
    bifE: "build_interp_funs externs (CM_TyEnv ?mE) (sorted_list_of_fmap (CM_Functions ?mE))
             = Inr funsE" and
    stE: "erased = base_interp_state (CM_TyEnv ?mE) world externAlloc
                     \<lparr> IS_Globals := CM_GlobalVars ?mE, IS_Functions := funsE \<rparr>"
    by blast
  have fe: "funs_erased ?env state erased"
    by (rule make_interp_state_erase_ghost_funs_erased[OF closed norm mk mkE])
  \<comment> \<open>The function table: the functions that are not ghost, erased, and no other.\<close>
  have "funsE = fmmap_keys (erase_ghost_interp_fun ?ft) (fmfilter (tyenv_nonghost_fun ?env) funs)"
  proof (rule fmap_ext)
    fix name
    show "fmlookup funsE name
            = fmlookup (fmmap_keys (erase_ghost_interp_fun ?ft)
                          (fmfilter (tyenv_nonghost_fun ?env) funs)) name"
    proof (cases "tyenv_nonghost_fun ?env name")
      case True
      then obtain info where "fmlookup ?ft name = Some info" and "FI_Ghost info = NotGhost"
        by (auto simp: tyenv_nonghost_fun_def split: option.splits)
      with fe have "fmlookup (IS_Functions erased) name
                      = map_option (erase_ghost_interp_fun ?ft name)
                                   (fmlookup (IS_Functions state) name)"
        unfolding funs_erased_def by blast
      with True show ?thesis by (simp add: st stE)
    next
      case False
      have "fmlookup funsE name = None"
      proof (rule ccontr)
        assume "fmlookup funsE name \<noteq> None"
        then obtain f where "fmlookup funsE name = Some f" by auto
        from build_interp_funs_lookup_inv[OF bifE this] obtain infoE where
          "fmlookup (TE_Functions (CM_TyEnv ?mE)) name = Some infoE"
          by blast
        hence "\<exists>info. fmlookup ?ft name = Some info \<and> FI_Ghost info = NotGhost"
          unfolding erase_ghost_module_simps erase_ghost_tyenv_fun_lookup by blast
        hence "tyenv_nonghost_fun ?env name" by (auto simp: tyenv_nonghost_fun_def)
        with False show False ..
      qed
      with False show ?thesis by simp
    qed
  qed
  hence "erased = erase_ghost_state ?env state"
    by (simp add: st stE erase_ghost_state_def base_interp_state_def cong del: fmfilter_cong)
  with mkE show ?thesis by simp
qed


(* ========================================================================== *)
(* A call made at module scope *)
(* ========================================================================== *)

(* A call from the state built for a module changes only the world: the state
   has no frame and an empty store, and the call gives both back. (IS_Datatypes
   is left out, because the lemmas about what a call keeps do not speak of
   this table; for a well-typed call it is kept too, by type soundness.) *)
lemma make_interp_state_call_world_only:
  fixes state :: "'w InterpState"
  assumes mk: "make_interp_state world externs externAlloc m = Inr state"
    and run: "interp_function_call d fuel state fnName tyArgs argTms = Inr (state', retVal)"
  shows "state' = state \<lparr> IS_World := IS_World state', IS_Datatypes := IS_Datatypes state' \<rparr>"
proof -
  from mk have "IS_Store state = []"
    by (auto simp: make_interp_state_def base_interp_state_def Let_def split: sum.splits)
  with interp_function_call_frame(5)[OF run] have store: "IS_Store state' = IS_Store state"
    by simp
  note static = static_parts_eqD[OF interp_function_call_static[OF run]]
  note frame = interp_function_call_frame(1-3)[OF run]
  show ?thesis
    by (rule InterpState.equality)
       (simp_all add: static frame store interp_function_call_owned[OF run])
qed

(* So the erased state after the call is the erased state before it, with the
   new world. *)
lemma erase_ghost_state_call:
  fixes state :: "'w InterpState"
  assumes mk: "make_interp_state world externs externAlloc m = Inr state"
    and run: "interp_function_call d fuel state fnName tyArgs argTms = Inr (state', retVal)"
  shows "erase_ghost_state env state'
         = (erase_ghost_state env state) \<lparr> IS_World := IS_World state' \<rparr>"
  by (subst make_interp_state_call_world_only[OF mk run])
     (simp add: erase_ghost_state_def cong del: fmfilter_cong)

(* The environment of a module has no local variable, so no term is a writable
   lvalue in it. *)
lemma module_scope_not_writable_lvalue:
  assumes "tyenv_module_scope env"
  shows "\<not> is_writable_lvalue env tm"
  using assms
  by (induction env tm rule: is_writable_lvalue.induct)
     (simp_all add: tyenv_module_scope_def tyenv_var_writable_def)


(* ========================================================================== *)
(* The simulation *)
(* ========================================================================== *)

(* Running a function of the erased module is running it in the module: if a
   call of a function that is not ghost succeeds in the state built from m,
   then the same call without its ghost arguments succeeds in the state built
   from the erased module, at the same depth and fuel, with the same return
   value. The state built from the erased module is the erased state of m
   (erase_ghost_state), and the final state of the call is the erased final
   state of the call in m.

   The hypotheses on the call are those of the type soundness theorem
   (interp_function_call_sound) for a call from executable code, and one more:
   the type arguments are runtime types, so that they are well-kinded in the
   erased module, which has lost its ghost datatypes. At module scope no term
   is a writable lvalue, so the hypothesis about Ref parameters says that the
   function has none.

   The extern functions are assumed to satisfy their contracts at both
   signatures, the full one and the erased one. The second follows from the
   first (extern_fun_contract_erase_ghost, ExternContractErasure.thy). *)
theorem erase_ghost_module_simulation:
  fixes state :: "'w InterpState"
  assumes wt: "core_module_well_typed m"
      and closed: "core_module_closed m"
      and norm: "CM_TypeSubst m = fmempty"
      and externs_ok: "\<And>name info E.
             \<lbrakk> fmlookup (TE_Functions (CM_TyEnv m)) name = Some info;
               fmlookup externs name = Some E \<rbrakk>
             \<Longrightarrow> extern_fun_contract (CM_TyEnv m) info E"
      and externs_okE: "\<And>name info E.
             \<lbrakk> fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv m))) name = Some info;
               fmlookup externs name = Some E \<rbrakk>
             \<Longrightarrow> extern_fun_contract (erase_ghost_tyenv (CM_TyEnv m)) info E"
      and mk: "make_interp_state world externs externAlloc m = Inr state"
      and fi: "fmlookup (TE_Functions (CM_TyEnv m)) fnName = Some funInfo"
      and ng: "FI_Ghost funInfo = NotGhost"
      and args_typed: "list_all2 (\<lambda>tm (ty, _, g).
              core_term_type (CM_TyEnv m) (param_mode NotGhost g) tm
                = Some (apply_subst (fmap_of_list (zip (FI_TyArgs funInfo) tyArgs)) ty))
            argTms (FI_TmArgs funInfo)"
      and len_ty: "length tyArgs = length (FI_TyArgs funInfo)"
      and wk: "list_all (is_well_kinded (CM_TyEnv m)) tyArgs"
      and rt: "list_all (is_runtime_type (CM_TyEnv m)) tyArgs"
      and refs_w: "\<forall>i < length argTms.
            fst (snd (FI_TmArgs funInfo ! i)) = Ref \<longrightarrow> is_writable_lvalue (CM_TyEnv m) (argTms ! i)"
      and run: "interp_function_call d fuel state fnName tyArgs argTms = Inr (newState, retVal)"
  shows "make_interp_state world externs externAlloc (erase_ghost_module m)
         = Inr (erase_ghost_state (CM_TyEnv m) state)"
    and "interp_function_call d fuel (erase_ghost_state (CM_TyEnv m) state) fnName tyArgs
           (erase_ghost_args (TE_Functions (CM_TyEnv m)) fnName
              (map (erase_ghost_term (TE_Functions (CM_TyEnv m))) argTms))
         = Inr (erase_ghost_state (CM_TyEnv m) newState, retVal)"
proof -
  let ?env = "CM_TyEnv m"
  let ?ft = "TE_Functions ?env"
  let ?E = "erase_ghost_tyenv ?env"
  let ?mE = "erase_ghost_module m"
  let ?sub = "fmap_of_list (zip (FI_TyArgs funInfo) tyArgs)"
  let ?infoE = "erase_ghost_funinfo funInfo"
  let ?argsE = "drop_ghost (param_ghost_flags funInfo) (map (erase_ghost_term ?ft) argTms)"
  have argsE_eq: "erase_ghost_args ?ft fnName (map (erase_ghost_term ?ft) argTms) = ?argsE"
    by (simp add: erase_ghost_args_def fi)
  have n: "normalize_module m = m" by (rule normalize_module_id_when_empty[OF norm])
  have normE: "CM_TypeSubst ?mE = fmempty" using norm by simp
  have nE: "normalize_module ?mE = ?mE" by (rule normalize_module_id_when_empty[OF normE])
  have wtE: "core_module_well_typed ?mE" by (rule erase_ghost_module_well_typed[OF wt norm])
  have closedE: "core_module_closed ?mE"
    by (rule core_module_closed_erase_ghost_module[OF closed])
  have gfE: "core_module_ghost_free ?mE" by (rule erase_ghost_module_ghost_free)
  have wf: "tyenv_well_formed ?env"
    using core_module_well_typed_env_well_formed[OF wt] unfolding n .
  have scope: "tyenv_module_scope ?env"
    using wt unfolding core_module_well_typed_def normalized_module_well_typed_def n by blast
  have relT: "tyenv_erased ?env ?E"
    by (rule tyenv_erased_erase_ghost_tyenv) (use scope in \<open>simp add: tyenv_module_scope_def\<close>)

  \<comment> \<open>The three states.\<close>
  define erased where "erased = erase_ghost_state ?env state"
  have mkE: "make_interp_state world externs externAlloc ?mE = Inr erased"
    unfolding erased_def by (rule make_interp_state_erase_ghost[OF closed norm mk])
  define mid where
    "mid = erased \<lparr> IS_Datatypes := IS_Datatypes state,
                    IS_DataCtors := IS_DataCtors state,
                    IS_DataCtorsByType := IS_DataCtorsByType state \<rparr>"
  from make_interp_state_normalizedE[OF norm mk] obtain funs where
    state_eq: "state = base_interp_state ?env world externAlloc
                         \<lparr> IS_Globals := CM_GlobalVars m, IS_Functions := funs \<rparr>"
    by blast
  from make_interp_state_normalizedE[OF normE mkE] obtain funsE where
    erased_eq: "erased = base_interp_state (CM_TyEnv ?mE) world externAlloc
                           \<lparr> IS_Globals := CM_GlobalVars ?mE, IS_Functions := funsE \<rparr>"
    by blast

  \<comment> \<open>The state of the module and mid are related.\<close>
  have fe: "funs_erased ?env state mid"
    using make_interp_state_erase_ghost_funs_erased[OF closed norm mk mkE]
    by (simp add: funs_erased_def mid_def)
  have rel: "state_erased ?env [] state mid"
    using fe
    unfolding state_erased_def heap_erased_def store_erased_def owned_erased_def
              locals_erased_def ghost_locals_separate_def
    by (simp add: mid_def state_eq erased_eq base_interp_state_def)

  \<comment> \<open>The function has no Ref parameter.\<close>
  have len_tm: "length argTms = length (FI_TmArgs funInfo)"
    using args_typed by (rule list_all2_lengthD)
  have vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs funInfo)"
    unfolding list_all_length
  proof (intro allI impI)
    fix i assume i: "i < length (FI_TmArgs funInfo)"
    obtain pty vor gh where p: "FI_TmArgs funInfo ! i = (pty, vor, gh)"
      by (cases "FI_TmArgs funInfo ! i")
    from refs_w i len_tm p module_scope_not_writable_lvalue[OF scope] have "vor \<noteq> Ref"
      by auto
    thus "case FI_TmArgs funInfo ! i of (_, vor, _) \<Rightarrow> vor = Var"
      by (cases vor) (simp_all add: p)
  qed

  \<comment> \<open>The arguments are those of a call in executable code.\<close>
  have cargs: "call_args_notghost ?env funInfo argTms"
    unfolding call_args_notghost_def
  proof (rule list.rel_mono_strong[OF args_typed])
    fix tm p
    assume pin: "p \<in> set (FI_TmArgs funInfo)"
      and t: "case p of (ty, _, g) \<Rightarrow>
                core_term_type ?env (param_mode NotGhost g) tm = Some (apply_subst ?sub ty)"
    obtain pty vor gh where p: "p = (pty, vor, gh)" by (cases p)
    from vars pin p have "vor = Var" by (auto simp: list_all_iff)
    with t p show "case p of (_, vr, gh) \<Rightarrow>
                     (gh = NotGhost \<longrightarrow> notghost_typed ?env tm) \<and>
                     (gh = Ghost \<longrightarrow> vr = Ref \<longrightarrow> ghost_lvalue_ok ?env Ghost tm)"
      by (auto simp: notghost_typed_def param_mode_def)
  qed

  \<comment> \<open>The arguments that are kept are typed in the erased module, against the
      parameters that are kept.\<close>
  have argsE0: "list_all2 (\<lambda>tm (pty, vor, gh).
                    core_term_type ?E (param_mode NotGhost gh) tm = Some (apply_subst ?sub pty))
                  ?argsE (FI_TmArgs ?infoE)"
    unfolding param_ghost_flags_def erase_ghost_funinfo_simps
  proof (rule args_typed_erased_aux[where tc = "core_term_type ?env"
                                      and tcE = "core_term_type ?E"
                                      and e = "erase_ghost_term ?ft"
                                      and f = "apply_subst ?sub", OF args_typed])
    fix tm ty0
    assume "tm \<in> set argTms" and t: "core_term_type ?env NotGhost tm = Some ty0"
    show "core_term_type ?E NotGhost (erase_ghost_term ?ft tm) = Some ty0"
      by (rule core_term_type_erased[OF t wf relT])
  qed
  have lenE: "length ?argsE = length (FI_TmArgs ?infoE)"
    using argsE0 by (rule list_all2_lengthD)
  have argsE: "list_all2 (\<lambda>tm (ty, _, g).
                   core_term_type ?E (param_mode NotGhost g) tm
                     = Some (apply_subst (fmap_of_list (zip (FI_TyArgs ?infoE) tyArgs)) ty))
                 ?argsE (FI_TmArgs ?infoE)"
    using argsE0 by simp
  have refsE: "\<forall>i < length ?argsE.
                 fst (snd (FI_TmArgs ?infoE ! i)) = Ref \<longrightarrow> is_writable_lvalue ?E (?argsE ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length ?argsE" and r: "fst (snd (FI_TmArgs ?infoE ! i)) = Ref"
    from i lenE have i': "i < length (FI_TmArgs ?infoE)" by simp
    from nth_mem[OF i'] have "FI_TmArgs ?infoE ! i \<in> set (FI_TmArgs funInfo)" by simp
    with vars have "fst (snd (FI_TmArgs ?infoE ! i)) = Var"
      by (auto simp: list_all_iff)
    with r show "is_writable_lvalue ?E (?argsE ! i)" by simp
  qed
  have wkE: "list_all (is_well_kinded ?E) tyArgs"
    using tyenv_erased_runtime_type_list[OF relT wk rt] by simp
  \<comment> \<open>They have no quantifier in them.\<close>
  have sigsE: "sigs_no_ghost_params (TE_Functions ?E)"
    using gfE unfolding core_module_ghost_free_def sigs_no_ghost_params_def by simp
  have qfE: "list_all core_term_quantifier_free ?argsE"
    unfolding list_all_length
  proof (intro allI impI)
    fix i assume i: "i < length ?argsE"
    obtain pty vor gh where p: "FI_TmArgs ?infoE ! i = (pty, vor, gh)"
      by (cases "FI_TmArgs ?infoE ! i")
    from i lenE have i': "i < length (FI_TmArgs ?infoE)" by simp
    from nth_mem[OF i'] p have gh: "gh = NotGhost" by simp
    from list_all2_nthD[OF argsE0 i] p gh have "notghost_typed ?E (?argsE ! i)"
      by (simp add: notghost_typed_def param_mode_def)
    thus "core_term_quantifier_free (?argsE ! i)"
      by (rule notghost_typed_quantifier_free[OF _ sigsE])
  qed

  \<comment> \<open>The call in mid.\<close>
  have sme: "state_matches_env state ?env []"
    using make_interp_state_matches_env[OF wt closed _ mk] externs_ok unfolding n by blast
  hence fes: "funs_exist_in_state state ?env" by (simp add: state_matches_env_def)
  from erase_ghost_simulation_call[OF fes rel fi ng cargs run]
  obtain newMid where
    runMid: "interp_function_call d fuel mid fnName tyArgs ?argsE = Inr (newMid, retVal)" and
    relNew: "state_erased ?env [] newState newMid"
    unfolding argsE_eq by blast
  from relNew have world: "IS_World newMid = IS_World newState"
    by (simp add: state_erased_def heap_erased_def)

  \<comment> \<open>The state of the erased module is mid with smaller tables.\<close>
  have ts: "tables_sub erased mid"
    unfolding tables_sub_def
    by (simp add: mid_def state_eq erased_eq base_interp_state_def)
  have "funs_quantifier_free (IS_Functions erased)"
    by (rule make_interp_state_funs_quantifier_free[OF wtE gfE normE mkE])
  hence qf: "funs_quantifier_free (IS_Functions mid)" by (simp add: mid_def)
  from interp_function_call_tables_sub[OF ts qf qfE runMid]
  have alt: "interp_function_call d fuel erased fnName tyArgs ?argsE = Inl TypeError
             \<or> (\<exists>newErased. interp_function_call d fuel erased fnName tyArgs ?argsE
                               = Inr (newErased, retVal)
                             \<and> tables_sub newErased newMid)" .

  \<comment> \<open>The call in the state of the erased module is not a TypeError.\<close>
  have smeE: "state_matches_env erased ?E []"
    using make_interp_state_matches_env[OF wtE closedE _ mkE] externs_okE unfolding nE
    by simp
  have wfE: "tyenv_well_formed ?E"
    using core_module_well_typed_env_well_formed[OF wtE] unfolding nE by simp
  have fiE: "fmlookup (TE_Functions ?E) fnName = Some ?infoE"
    unfolding erase_ghost_tyenv_fun_lookup using fi ng by blast
  have snd: "sound_function_call_result erased ?E [] (apply_subst ?sub (FI_ReturnType funInfo))
               (interp_function_call d fuel erased fnName tyArgs ?argsE)"
    by (rule interp_function_call_sound[where ghost = NotGhost,
                                         OF smeE wfE fiE argsE _ _ _ _ wkE refsE])
       (simp_all add: ng len_ty make_interp_state_IS_Ghost[OF mkE])
  hence "interp_function_call d fuel erased fnName tyArgs ?argsE \<noteq> Inl TypeError" by auto
  with alt obtain newErased where
    runE: "interp_function_call d fuel erased fnName tyArgs ?argsE = Inr (newErased, retVal)" and
    tsNew: "tables_sub newErased newMid"
    by blast
  from tsNew have "IS_World newErased = IS_World newMid"
    unfolding tables_sub_iff by auto
  with world have worldE: "IS_World newErased = IS_World newState" by simp

  \<comment> \<open>Its final state is the state of the erased module with the new world, which
      is the erased final state.\<close>
  from snd[unfolded runE] obtain storeTyping' where
    "state_matches_env newErased ?E storeTyping'" by auto
  with smeE have dtE: "IS_Datatypes newErased = IS_Datatypes erased"
    by (simp add: state_matches_env_def tables_match_def)
  have "newErased = erased \<lparr> IS_World := IS_World newErased,
                                IS_Datatypes := IS_Datatypes newErased \<rparr>"
    by (rule make_interp_state_call_world_only[OF mkE runE])
  also have "\<dots> = erased \<lparr> IS_World := IS_World newState \<rparr>"
    by (rule InterpState.equality) (simp_all add: worldE dtE)
  also have "\<dots> = erase_ghost_state ?env newState"
    unfolding erased_def by (rule erase_ghost_state_call[OF mk run, symmetric])
  finally have "newErased = erase_ghost_state ?env newState" .
  with runE
  show "interp_function_call d fuel (erase_ghost_state ?env state) fnName tyArgs
          (erase_ghost_args ?ft fnName (map (erase_ghost_term ?ft) argTms))
        = Inr (erase_ghost_state ?env newState, retVal)"
    unfolding argsE_eq erased_def by simp
  show "make_interp_state world externs externAlloc ?mE = Inr (erase_ghost_state ?env state)"
    using mkE unfolding erased_def .
qed

(* The same for a function without parameters, such as main. *)
corollary erase_ghost_module_simulation_noargs:
  fixes state :: "'w InterpState"
  assumes wt: "core_module_well_typed m"
      and closed: "core_module_closed m"
      and norm: "CM_TypeSubst m = fmempty"
      and externs_ok: "\<And>name info E.
             \<lbrakk> fmlookup (TE_Functions (CM_TyEnv m)) name = Some info;
               fmlookup externs name = Some E \<rbrakk>
             \<Longrightarrow> extern_fun_contract (CM_TyEnv m) info E"
      and externs_okE: "\<And>name info E.
             \<lbrakk> fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv m))) name = Some info;
               fmlookup externs name = Some E \<rbrakk>
             \<Longrightarrow> extern_fun_contract (erase_ghost_tyenv (CM_TyEnv m)) info E"
      and mk: "make_interp_state world externs externAlloc m = Inr state"
      and fi: "fmlookup (TE_Functions (CM_TyEnv m)) fnName = Some funInfo"
      and ng: "FI_Ghost funInfo = NotGhost"
      and noargs: "FI_TmArgs funInfo = []" and notyargs: "FI_TyArgs funInfo = []"
      and run: "interp_function_call d fuel state fnName [] [] = Inr (newState, retVal)"
  shows "make_interp_state world externs externAlloc (erase_ghost_module m)
         = Inr (erase_ghost_state (CM_TyEnv m) state)"
    and "interp_function_call d fuel (erase_ghost_state (CM_TyEnv m) state) fnName [] []
         = Inr (erase_ghost_state (CM_TyEnv m) newState, retVal)"
proof -
  let ?ft = "TE_Functions (CM_TyEnv m)"
  show "make_interp_state world externs externAlloc (erase_ghost_module m)
        = Inr (erase_ghost_state (CM_TyEnv m) state)"
    by (rule make_interp_state_erase_ghost[OF closed norm mk])
  have "interp_function_call d fuel (erase_ghost_state (CM_TyEnv m) state) fnName []
          (erase_ghost_args ?ft fnName (map (erase_ghost_term ?ft) []))
        = Inr (erase_ghost_state (CM_TyEnv m) newState, retVal)"
    by (rule erase_ghost_module_simulation(2)
               [OF wt closed norm externs_ok externs_okE mk fi ng _ _ _ _ _ run])
       (simp_all add: noargs notyargs)
  thus "interp_function_call d fuel (erase_ghost_state (CM_TyEnv m) state) fnName [] []
        = Inr (erase_ghost_state (CM_TyEnv m) newState, retVal)"
    by (simp add: erase_ghost_args_def fi)
qed

end
