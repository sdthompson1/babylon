(* The correctness proofs for compile_modules. We prove:

   1) compile_modules_elab: If compilation succeeded, then the program
      was successfully elaborated and linked, the linked module is
      well-typed, and the main function has the expected signature.

   2) compile_modules_correct: If compilation succeeded, and the Core
      main function runs to a successful result, then the generated
      MiniC program also runs to a successful result, and has the same
      effect on the "world" as the Core program did.

   Both are compositions of the individual stages: the elaborator
   (ElabProgramCorrect.thy), make_interp_state (MakeInterpStateCorrect.thy),
   ghost erasure (EraseGhostModuleSimulation.thy, ExternContractErasure.thy),
   match compilation (MatchCompilePassSimulation.thy) and the code generator
   (CodeGenCorrect.thy).
   
   Nothing is said about Core programs that run to an error. The three
   possible errors are:
    - TypeError. This is ruled out by type soundness (combined with
      compile_modules_elab, which says that the program is well-typed).
    - Non-termination (InsufficientFuel). This can only happen if the
      program wasn't annotated with "decreases" terms everywhere they
      are needed (see CoreTermination.thy).
    - RuntimeError. This means the program did something illegal, e.g.
      dividing by zero, or exceeding the bounds of an array.

   The plan is for a future verifier pass to rule out both non-termination
   and RuntimeErrors, so that we can have a theorem that says that if the
   Babylon program was successfully verified, then it certainly runs to
   a normal result (not any kind of error). This is future work.
*)

theory CompileModulesCorrect
  imports
    CompileModules
    "../elaborator/ElabProgramCorrect"
    "../interpreter/MakeInterpStateCorrect"
    "../ghost_erasure/ExternContractErasure"
    "../ghost_erasure/EraseGhostModuleSimulation"
    "../core_passes/MatchCompilePassSimulation"
    "../codegen/CodeGenCorrect"
begin

(* ========================================================================== *)
(* Helpers for theorem 1 *)
(* ========================================================================== *)

(* The stages of compile_modules, read off a successful result: with M the
   linked module, N = normalize_module M, E = erase_ghost_module N and
   C = match_compile_module E, every check passed and prog is the code
   generated for C. *)
lemma compile_modules_SuccessE:
  assumes "compile_modules mainName bms = CR_Success prog"
  obtains ps M where "elab_program bms = Inr ps"
    and "whole_program_link ps = Inr M"
    and "check_main_signature (normalize_module M) mainName = None"
    and "core_module_match_scrutinees_ok (erase_ghost_module (normalize_module M))"
    and "sizeable_check codegen_ptr_size_bound
           (match_compile_module (erase_ghost_module (normalize_module M))) = None"
    and "codegen_module (extern_name_map bms) mainName
           (match_compile_module (erase_ghost_module (normalize_module M))) = Inr prog"
  using assms unfolding compile_modules_def Let_def
  by (auto split: if_splits sum.splits option.splits)


(* ========================================================================== *)
(* Theorem 1: compile_modules_elab *)
(* ========================================================================== *)

(* If compile_modules succeeds, then the modules were elaborated and linked
   into one Core module M, M is well-typed, and the main function is declared
   in M (after normalization) as an executable function with no parameters
   and no return value. *)
theorem compile_modules_elab:
  assumes "compile_modules mainName bms = CR_Success prog"
  shows "\<exists>ps M info.
           elab_program bms = Inr ps \<and> whole_program_link ps = Inr M
         \<and> core_module_well_typed M
         \<and> fmlookup (TE_Functions (CM_TyEnv (normalize_module M))) mainName = Some info
         \<and> FI_Ghost info = NotGhost \<and> FI_TyArgs info = [] \<and> FI_TmArgs info = []
         \<and> FI_ReturnType info = CoreTy_Record []"
proof -
  from assms obtain ps M where ep: "elab_program bms = Inr ps"
    and link: "whole_program_link ps = Inr M"
    and cm: "check_main_signature (normalize_module M) mainName = None"
    by (rule compile_modules_SuccessE)
  have wt: "core_module_well_typed M" by (rule elab_program_well_typed[OF ep link])
  from cm obtain info where
    "fmlookup (TE_Functions (CM_TyEnv (normalize_module M))) mainName = Some info"
    and "FI_Ghost info = NotGhost" and "FI_TyArgs info = []" and "FI_TmArgs info = []"
    and "FI_ReturnType info = CoreTy_Record []"
    by (rule check_main_signature_None)
  with ep link wt show ?thesis by blast
qed


(* ========================================================================== *)
(* Helpers for theorem 2 *)
(* ========================================================================== *)

(* The state that make_interp_state builds for a module is the one it builds
   for the normalized module. *)
lemma make_interp_state_normalize_module:
  "make_interp_state w externs externAlloc (normalize_module m)
     = make_interp_state w externs externAlloc m"
  unfolding make_interp_state_def by (simp add: normalize_module_idempotent)

(* A well-typed, closed module has no abstract types after normalization. *)
lemma closed_module_no_abstract_types:
  assumes wt: "core_module_well_typed m" and closed: "core_module_closed m"
  shows "TE_AbstractTypes (CM_TyEnv (normalize_module m)) = {||}"
proof -
  have "tyenv_well_formed (CM_TyEnv (normalize_module m))"
    by (rule core_module_well_typed_env_well_formed[OF wt])
  then have "TE_AbstractTypes (CM_TyEnv (normalize_module m))
               |\<subseteq>| TE_TypeVars (CM_TyEnv (normalize_module m))"
    unfolding tyenv_well_formed_def tyenv_abstract_types_subset_def by blast
  moreover have "TE_TypeVars (CM_TyEnv (normalize_module m)) = {||}"
    using closed core_module_closed_normalize_module[of m]
    unfolding core_module_closed_def by blast
  ultimately show ?thesis by auto
qed

(* The stages before the code generator, from the normalized module N to
   the module C that code is generated for (ghost erasure, then match
   compilation), with the interpreter state and the run of main as
   hypotheses. N is a well-typed, closed module with an empty substitution
   (the normalized linked module) whose match scrutinees are in order, and
   the extern functions have the contract at the full signature. Then C
   satisfies the hypotheses of the code generator's theorems: it is well
   typed, closed, ghost free and normalized; the extern functions have the
   contract at its signatures, which are the erased ones; and main runs in
   its state to the same value and the same world. *)
lemma compile_normalized_stages:
  fixes w :: 'w and coreExterns :: "(string, 'w ExternFunc) fmap"
  assumes wt: "core_module_well_typed N"
    and closed: "core_module_closed N"
    and norm: "CM_TypeSubst N = fmempty"
    and main: "fmlookup (TE_Functions (CM_TyEnv N)) mainName = Some info"
    and ng: "FI_Ghost info = NotGhost"
    and notyargs: "FI_TyArgs info = []" and noargs: "FI_TmArgs info = []"
    and ok: "core_module_match_scrutinees_ok (erase_ghost_module N)"
    and contract: "\<And>f info E.
           \<lbrakk> fmlookup (TE_Functions (CM_TyEnv N)) f = Some info;
             fmlookup coreExterns f = Some E \<rbrakk>
           \<Longrightarrow> extern_fun_contract (CM_TyEnv N) info E"
    and mk: "make_interp_state w coreExterns externAlloc N = Inr st"
    and run: "interp_function_call d fuel st mainName [] [] = Inr (st', v)"
  obtains stC stC' fuelC where
    "core_module_well_typed (match_compile_module (erase_ghost_module N))"
    and "core_module_closed (match_compile_module (erase_ghost_module N))"
    and "core_module_ghost_free (match_compile_module (erase_ghost_module N))"
    and "CM_TypeSubst (match_compile_module (erase_ghost_module N)) = fmempty"
    and "CM_TyEnv (match_compile_module (erase_ghost_module N)) = erase_ghost_tyenv (CM_TyEnv N)"
    and "\<And>f infoE E. \<lbrakk> fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv N))) f = Some infoE;
                         fmlookup coreExterns f = Some E \<rbrakk>
                       \<Longrightarrow> extern_fun_contract (erase_ghost_tyenv (CM_TyEnv N)) infoE E"
    and "make_interp_state w coreExterns externAlloc (match_compile_module (erase_ghost_module N)) = Inr stC"
    and "interp_function_call d fuelC stC mainName [] [] = Inr (stC', v)"
    and "IS_World stC' = IS_World st'"
proof -
  let ?env = "CM_TyEnv N"
  let ?envE = "erase_ghost_tyenv ?env"
  let ?E = "erase_ghost_module N"
  let ?C = "match_compile_module ?E"

  \<comment> \<open>The environment of N, and the extern contract at the erased signature.\<close>
  have nN: "normalize_module N = N" by (rule normalize_module_id_when_empty[OF norm])
  have wf: "tyenv_well_formed ?env"
    using core_module_well_typed_env_well_formed[OF wt] unfolding nN .
  have abs: "TE_AbstractTypes ?env = {||}"
    using closed_module_no_abstract_types[OF wt closed] unfolding nN .
  have contractE: "extern_fun_contract ?envE infoE E"
    if lk: "fmlookup (TE_Functions ?envE) f = Some infoE"
      and ex: "fmlookup coreExterns f = Some E" for f infoE E
  proof -
    from lk obtain info0 where lk0: "fmlookup (TE_Functions ?env) f = Some info0"
      and ng0: "FI_Ghost info0 = NotGhost" and infoE: "infoE = erase_ghost_funinfo info0"
      unfolding erase_ghost_tyenv_fun_lookup by blast
    show ?thesis unfolding infoE
      by (rule extern_fun_contract_erase_ghost[OF wf abs lk0 ng0 contract[OF lk0 ex]])
  qed

  \<comment> \<open>From N to E: ghost erasure.\<close>
  define stE where "stE = erase_ghost_state ?env st"
  define stE' where "stE' = erase_ghost_state ?env st'"
  have mkE: "make_interp_state w coreExterns externAlloc ?E = Inr stE"
    unfolding stE_def by (rule make_interp_state_erase_ghost[OF closed norm mk])
  have runE: "interp_function_call d fuel stE mainName [] [] = Inr (stE', v)"
    unfolding stE_def stE'_def
    by (rule erase_ghost_module_simulation_noargs(2)[OF wt closed norm _ _ mk main ng
              noargs notyargs run])
       ((rule contract; assumption), (rule contractE; assumption))
  have worldE: "IS_World stE' = IS_World st'" by (simp add: stE'_def)
  have wtE: "core_module_well_typed ?E" by (rule erase_ghost_module_well_typed[OF wt norm])
  have closedE: "core_module_closed ?E" by (rule core_module_closed_erase_ghost_module[OF closed])
  have gfE: "core_module_ghost_free ?E" by (rule erase_ghost_module_ghost_free)
  have normE: "CM_TypeSubst ?E = fmempty" using norm by simp
  have contractE': "extern_fun_contract (CM_TyEnv ?E) infoE E"
    if "fmlookup (TE_Functions (CM_TyEnv ?E)) f = Some infoE"
      and "fmlookup coreExterns f = Some E" for f infoE E
    using contractE[of f infoE E] that by simp
  have mainE: "fmlookup (TE_Functions (CM_TyEnv ?E)) mainName = Some (erase_ghost_funinfo info)"
    unfolding erase_ghost_module_simps erase_ghost_tyenv_fun_lookup using main ng by blast
  have noargsE: "FI_TmArgs (erase_ghost_funinfo info) = []"
    and notyargsE: "FI_TyArgs (erase_ghost_funinfo info) = []"
    using noargs notyargs by (simp_all add: erase_ghost_funinfo_def)

  \<comment> \<open>From E to C: match compilation.\<close>
  have mkC: "make_interp_state w coreExterns externAlloc ?C = Inr (mc_state stE)"
    by (rule match_compile_module_simulation_noargs(1)[OF wtE closedE gfE ok normE _
              mkE mainE noargsE notyargsE runE])
       (rule contractE'; assumption)
  have "\<exists>fuelC. interp_function_call d fuelC (mc_state stE) mainName [] []
                  = Inr (mc_state stE', v)"
    by (rule match_compile_module_simulation_noargs(2)[OF wtE closedE gfE ok normE _
              mkE mainE noargsE notyargsE runE])
       (rule contractE'; assumption)
  then obtain fuelC where
    runC: "interp_function_call d fuelC (mc_state stE) mainName [] [] = Inr (mc_state stE', v)"
    by blast
  have wtC: "core_module_well_typed ?C" by (rule match_compile_module_well_typed[OF wtE normE ok])
  have closedC: "core_module_closed ?C" using closedE by (simp add: match_compile_module_closed)
  have gfC: "core_module_ghost_free ?C" by (rule match_compile_module_ghost_free[OF gfE])
  have normC: "CM_TypeSubst ?C = fmempty" using normE by simp
  have envC: "CM_TyEnv ?C = ?envE" by simp
  have worldC: "IS_World (mc_state stE') = IS_World st'" using worldE by simp
  show thesis
    by (rule that[OF wtC closedC gfC normC envC _ mkC runC worldC]) (rule contractE; assumption)
qed

(* The composition, from the normalized module to the MiniC program, with the
   interpreter state and the run of main as hypotheses. N is a well-typed,
   closed module with an empty substitution (the normalized linked module);
   the checks of compile_modules after normalization have passed; the
   extern functions have the contract at the full signature, and a MiniC
   model at the erased one. *)
lemma compile_normalized_correct:
  fixes w :: 'w and coreExterns :: "(string, 'w ExternFunc) fmap"
    and minicExterns :: "(string, 'w MExtern) fmap" and enc :: MEncoding
  assumes wt: "core_module_well_typed N"
    and closed: "core_module_closed N"
    and norm: "CM_TypeSubst N = fmempty"
    and main: "fmlookup (TE_Functions (CM_TyEnv N)) mainName = Some info"
    and ng: "FI_Ghost info = NotGhost"
    and notyargs: "FI_TyArgs info = []" and noargs: "FI_TmArgs info = []"
    and ok: "core_module_match_scrutinees_ok (erase_ghost_module N)"
    and sz: "sizeable_check P (match_compile_module (erase_ghost_module N)) = None"
    and cg: "codegen_module cnames mainName (match_compile_module (erase_ghost_module N))
               = Inr prog"
    and venc: "valid_encoding enc" and ple: "enc_ptr_size enc \<le> P"
    and h0: "hmap 0 = MP_Null" and hinj: "inj hmap"
    and contract: "\<And>f info E.
           \<lbrakk> fmlookup (TE_Functions (CM_TyEnv N)) f = Some info;
             fmlookup coreExterns f = Some E \<rbrakk>
           \<Longrightarrow> extern_fun_contract (CM_TyEnv N) info E"
    and rep: "\<And>f info E.
           \<lbrakk> fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv N))) f = Some info;
             fmlookup coreExterns f = Some E \<rbrakk>
           \<Longrightarrow> \<exists>X. fmlookup minicExterns f = Some X
                 \<and> extern_rep (erase_ghost_tyenv (CM_TyEnv N)) enc hmap info E X"
    and mk: "make_interp_state w coreExterns externAlloc N = Inr st"
    and run: "interp_function_call d fuel st mainName [] [] = Inr (st', v)"
  shows "\<exists>fuel' mem'. run_program fuel' enc minicExterns prog w
           = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)"
proof (rule compile_normalized_stages[OF wt closed norm main ng notyargs noargs ok contract mk run])
  let ?C = "match_compile_module (erase_ghost_module N)"
  fix stC stC' :: "'w InterpState" and fuelC
  assume wtC: "core_module_well_typed ?C" and closedC: "core_module_closed ?C"
    and gfC: "core_module_ghost_free ?C" and normC: "CM_TypeSubst ?C = fmempty"
    and envC: "CM_TyEnv ?C = erase_ghost_tyenv (CM_TyEnv N)"
    and contractE: "\<And>f infoE E. \<lbrakk> fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv N))) f = Some infoE;
                                   fmlookup coreExterns f = Some E \<rbrakk>
                                 \<Longrightarrow> extern_fun_contract (erase_ghost_tyenv (CM_TyEnv N)) infoE E"
    and mkC: "make_interp_state w coreExterns externAlloc ?C = Inr stC"
    and runC: "interp_function_call d fuelC stC mainName [] [] = Inr (stC', v)"
    and worldC: "IS_World stC' = IS_World st'"
  have szC: "core_module_sizeable P ?C" using sz by (simp add: core_module_sizeable_def)

  \<comment> \<open>From C to MiniC: the code generator.\<close>
  have ext: "\<forall>f infoE E. fmlookup (TE_Functions (CM_TyEnv ?C)) f = Some infoE
                \<and> fmlookup coreExterns f = Some E
                \<longrightarrow> extern_fun_contract (CM_TyEnv ?C) infoE E
                  \<and> (\<exists>X. fmlookup minicExterns f = Some X
                         \<and> extern_rep (CM_TyEnv ?C) enc hmap infoE E X)"
    unfolding envC using contractE rep by blast
  have "\<exists>fuel' mem'. run_program fuel' enc minicExterns prog w
          = Inr (IS_World stC', mem', MV_Int Signed IntBits_32 0)"
    by (rule codegen_correct[OF wtC closedC gfC normC szC cg venc ple h0 hinj ext mkC runC])
  then show ?thesis using worldC by simp
qed

(* ========================================================================== *)
(* Theorem 2: compile_modules_correct *)
(* ========================================================================== *)

(* Let bms be the input Babylon modules, and assume that compile_modules
   succeeds, producing the MiniC program prog.

   Let M be the linked Core module (which exists, by compile_modules_elab).

   Let enc be the target's encoding (assumed valid, with pointers of
   codegen_ptr_size_bound or less), and let hmap be the target's handle
   map (assumed injective, with handle 0 mapping to the null pointer).

   Let coreExterns be the Core models for each extern function, and
   minicExterns the corresponding MiniC models. Assume that the Core
   models obey the rules for extern functions (extern_fun_contract)
   and that the MiniC models are faithful representations of the Core
   models (extern_rep).

   Then the Core interpreter state for M exists, and if the program's
   main function runs in it to a normal result, then the MiniC program
   terminates without undefined behaviour, and returns 0, in the same
   final world.
*)
theorem compile_modules_correct:
  fixes w :: 'w
  assumes "compile_modules mainName bms = CR_Success prog"
      and "elab_program bms = Inr ps" and "whole_program_link ps = Inr M"
      and "valid_encoding enc" and "enc_ptr_size enc \<le> codegen_ptr_size_bound"
      and "hmap 0 = MP_Null" and "inj hmap"
      and "\<And>f cf. \<lbrakk> fmlookup (CM_Functions M) f = Some cf; CF_Body cf = None \<rbrakk>
             \<Longrightarrow> f |\<in>| fmdom coreExterns"
      and "\<And>f info E.
             \<lbrakk> fmlookup (TE_Functions (CM_TyEnv (normalize_module M))) f = Some info;
               fmlookup coreExterns f = Some E \<rbrakk>
             \<Longrightarrow> extern_fun_contract (CM_TyEnv (normalize_module M)) info E"
      and "\<And>f info E.
             \<lbrakk> fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv (normalize_module M)))) f
                 = Some info;
               fmlookup coreExterns f = Some E \<rbrakk>
             \<Longrightarrow> \<exists>X. fmlookup minicExterns f = Some X
                 \<and> extern_rep (erase_ghost_tyenv (CM_TyEnv (normalize_module M)))
                              enc hmap info E X"
  shows "\<exists>st. make_interp_state w coreExterns externAlloc M = Inr st
            \<and> (\<forall>d fuel st' v.
                 interp_function_call d fuel st mainName [] [] = Inr (st', v)
                 \<longrightarrow> (\<exists>fuel' mem'. run_program fuel' enc minicExterns prog w
                       = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)))"
proof -
  let ?N = "normalize_module M"
  note ep = assms(2) and link = assms(3)
  from assms(1) obtain ps' M' where ep': "elab_program bms = Inr ps'"
    and link': "whole_program_link ps' = Inr M'"
    and cm': "check_main_signature (normalize_module M') mainName = None"
    and ok': "core_module_match_scrutinees_ok (erase_ghost_module (normalize_module M'))"
    and sz': "sizeable_check codegen_ptr_size_bound
               (match_compile_module (erase_ghost_module (normalize_module M'))) = None"
    and cg': "codegen_module (extern_name_map bms) mainName
               (match_compile_module (erase_ghost_module (normalize_module M'))) = Inr prog"
    by (rule compile_modules_SuccessE)
  have M': "M' = M" using ep ep' link link' by simp
  note cm = cm'[unfolded M'] and ok = ok'[unfolded M'] and sz = sz'[unfolded M']
    and cg = cg'[unfolded M']

  have wtM: "core_module_well_typed M" by (rule elab_program_well_typed[OF ep link])
  have closedM: "core_module_closed M" by (rule elab_program_closed[OF ep link])
  have wtN: "core_module_well_typed ?N" by (rule normalize_module_preserves_well_typed[OF wtM])
  have closedN: "core_module_closed ?N" using closedM by simp
  have normN: "CM_TypeSubst ?N = fmempty" by (rule normalized_module_has_empty_subst)
  from cm obtain info where main: "fmlookup (TE_Functions (CM_TyEnv ?N)) mainName = Some info"
    and ng: "FI_Ghost info = NotGhost" and notyargs: "FI_TyArgs info = []"
    and noargs: "FI_TmArgs info = []"
    by (rule check_main_signature_None)

  have "\<exists>st. make_interp_state w coreExterns externAlloc M = Inr st"
    by (rule make_interp_state_succeeds[OF closedM]) (rule assms(8); assumption)
  then obtain st where mk: "make_interp_state w coreExterns externAlloc M = Inr st"
    by blast
  have mkN: "make_interp_state w coreExterns externAlloc ?N = Inr st"
    using mk by (simp add: make_interp_state_normalize_module)
  have "\<exists>fuel' mem'. run_program fuel' enc minicExterns prog w
          = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)"
    if run: "interp_function_call d fuel st mainName [] [] = Inr (st', v)" for d fuel st' v
    by (rule compile_normalized_correct[OF wtN closedN normN main ng notyargs noargs ok sz cg
              assms(4-7) _ _ mkN run])
       ((rule assms(9); assumption), (rule assms(10); assumption))
  with mk show ?thesis by blast
qed

end
