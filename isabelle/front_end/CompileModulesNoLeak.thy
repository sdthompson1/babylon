(* CompileModulesNoLeak: the program that compile_modules makes does not
   leak.

   compile_modules_no_leak stands beside compile_modules_correct
   (CompileModulesCorrect.thy), with one more hypothesis about the extern
   functions and one more conjunct in its conclusion: when the MiniC main
   has returned, the live blocks are those of the globals. It is the same
   composition of the theorems of the stages, with codegen_no_leak
   (CodeGenNoLeak.thy) for the code generator. *)

theory CompileModulesNoLeak
  imports CompileModulesCorrect "../codegen/CodeGenNoLeak"
begin

(* The composition from the normalized module, as compile_normalized_correct,
   with the hypothesis that no model leaks, at the erased signature. *)
lemma compile_normalized_no_leak:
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
    and noleak: "\<And>f info E X.
           \<lbrakk> fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv N))) f = Some info;
             fmlookup coreExterns f = Some E; fmlookup minicExterns f = Some X \<rbrakk>
           \<Longrightarrow> extern_no_leak (erase_ghost_tyenv (CM_TyEnv N)) enc hmap info E X"
    and mk: "make_interp_state w coreExterns externAlloc N = Inr st"
    and run: "interp_function_call d fuel st mainName [] [] = Inr (st', v)"
  shows "\<exists>fuel' mem' mem0 G.
           alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
         \<and> run_program fuel' enc minicExterns prog w
             = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)
         \<and> live_blocks mem' = live_blocks mem0"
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
  have ext: "\<forall>f infoE E. fmlookup (TE_Functions (CM_TyEnv ?C)) f = Some infoE
                \<and> fmlookup coreExterns f = Some E
                \<longrightarrow> extern_fun_contract (CM_TyEnv ?C) infoE E
                  \<and> (\<exists>X. fmlookup minicExterns f = Some X
                         \<and> extern_rep (CM_TyEnv ?C) enc hmap infoE E X)"
    unfolding envC using contractE rep by blast
  have nl: "\<forall>f infoE E X. fmlookup (TE_Functions (CM_TyEnv ?C)) f = Some infoE
                \<and> fmlookup coreExterns f = Some E \<and> fmlookup minicExterns f = Some X
                \<longrightarrow> extern_no_leak (CM_TyEnv ?C) enc hmap infoE E X"
    unfolding envC using noleak by blast
  have "\<exists>fuel' mem' mem0 G.
           alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
         \<and> run_program fuel' enc minicExterns prog w
             = Inr (IS_World stC', mem', MV_Int Signed IntBits_32 0)
         \<and> live_blocks mem' = live_blocks mem0"
    by (rule codegen_no_leak[OF wtC closedC gfC normC szC cg venc ple h0 hinj ext nl mkC runC])
  then show ?thesis using worldC by simp
qed

(* The program that compile_modules makes does not leak.

   The hypotheses are those of compile_modules_correct, and: every model
   of minicExterns satisfies extern_no_leak against the supplied extern
   function of the same name, at the non-ghost signature (the signature at
   which extern_rep is asked). Then, besides what compile_modules_correct
   says, the blocks that are live when the MiniC main has returned are the
   blocks of the globals: those of mem0, the memory in which run_program
   calls main. *)
theorem compile_modules_no_leak:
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
      and "\<And>f info E X.
             \<lbrakk> fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv (normalize_module M)))) f
                 = Some info;
               fmlookup coreExterns f = Some E; fmlookup minicExterns f = Some X \<rbrakk>
             \<Longrightarrow> extern_no_leak (erase_ghost_tyenv (CM_TyEnv (normalize_module M)))
                                enc hmap info E X"
  shows "\<exists>st. make_interp_state w coreExterns externAlloc M = Inr st
            \<and> (\<forall>d fuel st' v.
                 interp_function_call d fuel st mainName [] [] = Inr (st', v)
                 \<longrightarrow> (\<exists>fuel' mem' mem0 G.
                        alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
                      \<and> run_program fuel' enc minicExterns prog w
                          = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)
                      \<and> live_blocks mem' = live_blocks mem0))"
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
  have "\<exists>fuel' mem' mem0 G.
           alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
         \<and> run_program fuel' enc minicExterns prog w
             = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)
         \<and> live_blocks mem' = live_blocks mem0"
    if run: "interp_function_call d fuel st mainName [] [] = Inr (st', v)" for d fuel st' v
    by (rule compile_normalized_no_leak[OF wtN closedN normN main ng notyargs noargs ok sz cg
              assms(4-7) _ _ _ mkN run])
       ((rule assms(9); assumption), (rule assms(10); assumption), (rule assms(11); assumption))
  with mk show ?thesis by blast
qed

end
