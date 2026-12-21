theory EraseGhostModuleSimulation
  imports EraseGhostSimulation EraseGhostModuleTyping ErasedIsGhostFree GhostFreeQuantifierFree
begin

(* The ghost erasure simulation, for a module.

   erase_ghost_simulation (EraseGhostSimulation.thy) is about two states
   related by state_erased. This theory applies it to the states that
   make_interp_state builds for a module m and for erase_ghost_module m, and
   to a call of a function without parameters, such as main: if the call
   succeeds in the state of m, it succeeds in the state of the erased module,
   at the same depth and fuel, with the same return value and the same final
   world (erase_ghost_module_simulation_noargs, at the end).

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
(* The simulation *)
(* ========================================================================== *)

(* Running a function of the erased module is running it in the module: if a
   call of a function without parameters that is not ghost succeeds in the
   state built from m, then the same call succeeds in the state built from
   the erased module, at the same depth and fuel, with the same return value
   and the same final world.

   The extern functions are assumed to satisfy their contracts at both
   signatures, the full one and the erased one. The second follows from the
   first (extern_fun_contract_erase_ghost, ExternContractErasure.thy). *)
theorem erase_ghost_module_simulation_noargs:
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
  shows "\<exists>erased newErased.
           make_interp_state world externs externAlloc (erase_ghost_module m) = Inr erased
         \<and> interp_function_call d fuel erased fnName [] [] = Inr (newErased, retVal)
         \<and> IS_World newErased = IS_World newState"
proof -
  let ?env = "CM_TyEnv m"
  let ?E = "erase_ghost_tyenv ?env"
  let ?mE = "erase_ghost_module m"
  have n: "normalize_module m = m" by (rule normalize_module_id_when_empty[OF norm])
  have normE: "CM_TypeSubst ?mE = fmempty" using norm by simp
  have nE: "normalize_module ?mE = ?mE" by (rule normalize_module_id_when_empty[OF normE])
  have wtE: "core_module_well_typed ?mE" by (rule erase_ghost_module_well_typed[OF wt norm])
  have closedE: "core_module_closed ?mE"
    by (rule core_module_closed_erase_ghost_module[OF closed])
  have gfE: "core_module_ghost_free ?mE" by (rule erase_ghost_module_ghost_free)

  \<comment> \<open>The three states.\<close>
  from make_interp_state_erase_ghost_succeeds[OF closed norm mk]
  obtain erased :: "'w InterpState" where
    mkE: "make_interp_state world externs externAlloc ?mE = Inr erased"
    by blast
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

  \<comment> \<open>The call in mid.\<close>
  have sme: "state_matches_env state ?env []"
    using make_interp_state_matches_env[OF wt closed _ mk] externs_ok unfolding n by blast
  hence fes: "funs_exist_in_state state ?env" by (simp add: state_matches_env_def)
  have cargs: "call_args_notghost ?env funInfo []"
    by (simp add: call_args_notghost_def noargs)
  from erase_ghost_simulation_call[OF fes rel fi ng cargs run]
  obtain newMid where
    runMid: "interp_function_call d fuel mid fnName [] [] = Inr (newMid, retVal)" and
    relNew: "state_erased ?env [] newState newMid"
    by (auto simp: erase_ghost_args_def split: option.splits)
  from relNew have world: "IS_World newMid = IS_World newState"
    by (simp add: state_erased_def heap_erased_def)

  \<comment> \<open>The state of the erased module is mid with smaller tables.\<close>
  have ts: "tables_sub erased mid"
    unfolding tables_sub_def
    by (simp add: mid_def state_eq erased_eq base_interp_state_def)
  have "funs_quantifier_free (IS_Functions erased)"
    by (rule make_interp_state_funs_quantifier_free[OF wtE gfE normE mkE])
  hence qf: "funs_quantifier_free (IS_Functions mid)" by (simp add: mid_def)
  from interp_function_call_tables_sub[OF ts qf _ runMid]
  have alt: "interp_function_call d fuel erased fnName [] [] = Inl TypeError
             \<or> (\<exists>newErased. interp_function_call d fuel erased fnName [] []
                               = Inr (newErased, retVal)
                             \<and> tables_sub newErased newMid)"
    by simp

  \<comment> \<open>The call in the state of the erased module is not a TypeError.\<close>
  have smeE: "state_matches_env erased ?E []"
    using make_interp_state_matches_env[OF wtE closedE _ mkE] externs_okE unfolding nE
    by simp
  have wfE: "tyenv_well_formed ?E"
    using core_module_well_typed_env_well_formed[OF wtE] unfolding nE by simp
  have fiE: "fmlookup (TE_Functions ?E) fnName = Some (erase_ghost_funinfo funInfo)"
    unfolding erase_ghost_tyenv_fun_lookup using fi ng by blast
  have "sound_function_call_result erased ?E [] (FI_ReturnType funInfo)
          (interp_function_call d fuel erased fnName [] [])"
    by (rule interp_function_call_sound[where ghost = NotGhost, OF smeE wfE fiE])
       (simp_all add: noargs notyargs ng make_interp_state_IS_Ghost[OF mkE])
  hence "interp_function_call d fuel erased fnName [] [] \<noteq> Inl TypeError" by auto
  with alt obtain newErased where
    runE: "interp_function_call d fuel erased fnName [] [] = Inr (newErased, retVal)" and
    tsNew: "tables_sub newErased newMid"
    by blast
  from tsNew have "IS_World newErased = IS_World newMid"
    unfolding tables_sub_iff by auto
  with mkE runE world show ?thesis by auto
qed

end
