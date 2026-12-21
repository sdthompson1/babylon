theory CodeGenNoLeak
  imports CodeGenCorrect
begin

(* ========================================================================== *)
(* The generated program does not leak                                        *)
(* (minic/DESIGN.md, section 8)                                               *)
(* ========================================================================== *)

(* When the Core interpreter runs main to a normal result and no extern
   function leaks, the generated MiniC program leaves no block behind: the
   blocks that are live when its main has returned are the blocks of the
   globals, which were live when main was called.

   The hypotheses are those of codegen_correct and one more: every model
   of minicExterns satisfies extern_no_leak (ExternRep.thy) against the
   ExternFunc of the same name. mem0 is the memory in which run_program
   calls main: the blocks of the globals and nothing else. The first two
   conjuncts of the conclusion are codegen_correct again, so that the
   theorem can be read alone.

   The proof is that of codegen_correct (run_main, CodeGenCorrect.thy),
   with the simulation taken tight: the new hypothesis is what the setting
   of the start asks of the models then. *)

theorem codegen_no_leak:
  fixes w :: 'w and coreExterns :: "(string, 'w ExternFunc) fmap"
    and minicExterns :: "(string, 'w MExtern) fmap" and enc :: MEncoding
  assumes wt: "core_module_well_typed m"
    and closed: "core_module_closed m"
    and gf: "core_module_ghost_free m"
    and norm: "CM_TypeSubst m = fmempty"
    and sz: "core_module_sizeable P m"
    and cg: "codegen_module cnames mainName m = Inr prog"
    and venc: "valid_encoding enc" and ple: "enc_ptr_size enc \<le> P"
    and h0: "hmap 0 = MP_Null" and hinj: "inj hmap"
    and ext: "\<forall>f info E. fmlookup (TE_Functions (CM_TyEnv m)) f = Some info
                 \<and> fmlookup coreExterns f = Some E
                 \<longrightarrow> extern_fun_contract (CM_TyEnv m) info E
                   \<and> (\<exists>M. fmlookup minicExterns f = Some M
                          \<and> extern_rep (CM_TyEnv m) enc hmap info E M)"
    and nl: "\<forall>f info E M. fmlookup (TE_Functions (CM_TyEnv m)) f = Some info
                 \<and> fmlookup coreExterns f = Some E \<and> fmlookup minicExterns f = Some M
                 \<longrightarrow> extern_no_leak (CM_TyEnv m) enc hmap info E M"
    and mk: "make_interp_state w coreExterns externAlloc m = Inr st"
    and run: "interp_function_call d fuel st mainName [] [] = Inr (st', v)"
  shows "\<exists>fuel' mem' mem0 G.
           alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
         \<and> run_program fuel' enc minicExterns prog w
             = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)
         \<and> live_blocks mem' = live_blocks mem0"
proof -
  define ctx :: "'w MContext" where "ctx = \<lparr> MC_Enc = enc, MC_Prog = prog, MC_Externs = minicExterns \<rparr>"
  have ctx_ext: "MC_Externs ctx = minicExterns" by (simp add: ctx_def)
  have ext': "\<forall>f info E. fmlookup (TE_Functions (CM_TyEnv m)) f = Some info \<and> fmlookup coreExterns f = Some E
                \<longrightarrow> extern_fun_contract (CM_TyEnv m) info E
                    \<and> (\<exists>M. fmlookup (MC_Externs ctx) f = Some M
                           \<and> extern_rep (CM_TyEnv m) enc hmap info E M
                           \<and> (True \<longrightarrow> extern_no_leak (CM_TyEnv m) enc hmap info E M))"
  proof (intro allI impI)
    fix f info E
    assume a: "fmlookup (TE_Functions (CM_TyEnv m)) f = Some info \<and> fmlookup coreExterns f = Some E"
    from ext[rule_format, OF a] obtain M where c: "extern_fun_contract (CM_TyEnv m) info E"
      and M: "fmlookup minicExterns f = Some M" and er: "extern_rep (CM_TyEnv m) enc hmap info E M"
      by blast
    from nl[rule_format, of f info E M] a M have "extern_no_leak (CM_TyEnv m) enc hmap info E M" by blast
    with c M er show "extern_fun_contract (CM_TyEnv m) info E
                    \<and> (\<exists>M. fmlookup (MC_Externs ctx) f = Some M
                           \<and> extern_rep (CM_TyEnv m) enc hmap info E M
                           \<and> (True \<longrightarrow> extern_no_leak (CM_TyEnv m) enc hmap info E M))"
      unfolding ctx_ext by blast
  qed
  interpret codegen_start m cnames mainName prog enc P hmap d ctx True coreExterns externAlloc w st
    by unfold_locales (rule wt closed gf norm sz cg venc ple h0 hinj mk ext' | simp add: ctx_def)+
  from run_main[OF run] show ?thesis unfolding ctx_ext by simp
qed

end
