theory CodeGenCorrect
  imports InitFrame
begin

(* ========================================================================== *)
(* Stage 6: the simulation theorem of the code generator                      *)
(* (minic/DESIGN.md, section 8)                                               *)
(* ========================================================================== *)

(* When the Core interpreter runs main to a normal result, the generated
   MiniC program terminates without undefined behaviour, in the same world,
   returning 0.

   The hypotheses are those of codegen_well_typed (CodeGenTyping.thy), a
   valid encoding whose pointer size is within the bound P of the size
   check, the handle map, and the hypothesis about extern functions: every
   ExternFunc of coreExterns that has a signature satisfies its contract
   and has a model in minicExterns, under the same name, that is related to
   it by extern_rep (ExternRep.thy).

   The proof: the globals are allocated and their initialisation runs
   (global_init); the relation of the first frame holds of the state that
   make_interp_state builds and the MiniC state after the initialisation
   (init_frame); the call of the Core main is an instance of the call claim
   (call_sim, from sim_all); then the generated main returns 0.

   The proof is made once, in the setting of the start of the program
   (run_main), for either value of the parameter `tight` of the simulation.
   When it holds, the extern functions are known not to leak, and the
   conclusion also says which blocks are live when main has returned: the
   call of the Core main left no new block that is not on the stack list of
   the generated main (new_on_stack), the return frees that list, and the
   blocks that were live before the call, those of the globals, are
   untouched. That is the theorem about leaks (CodeGenNoLeak.thy). *)

context codegen_start
begin

lemma ctx_record: "\<lparr> MC_Enc = enc, MC_Prog = prog, MC_Externs = MC_Externs ctx \<rparr> = ctx"
  using ctx_enc ctx_prog by (cases ctx) simp

theorem run_main:
  assumes run: "interp_function_call d fuel st mainName [] [] = Inr (st', v)"
  shows "\<exists>fuel' mem' mem0 G.
           alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
         \<and> run_program fuel' enc (MC_Externs ctx) prog w
             = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)
         \<and> (tight \<longrightarrow> live_blocks mem' = live_blocks mem0)"
proof -

  (* The Core main. *)
  have cm: "check_main m mainName = None" by (rule generated_parts)
  obtain cf info where cf: "fmlookup (CM_Functions m) mainName = Some cf"
    and info: "fmlookup (TE_Functions (CM_TyEnv m)) mainName = Some info"
    and noty: "FI_TyArgs info = []" and noargs: "FI_TmArgs info = []"
    and ret: "FI_ReturnType info = CoreTy_Record []"
    by (rule check_main_None[OF cm])

  (* The globals, and the state after their initialisation. *)
  from global_init[of w] obtain init G mem0 and ms0 :: "'w MState" where
    mainf: "lookup_fun prog ''main'' = Some (main_fun mainName init)"
    and alloc: "alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)"
    and irun: "runs ctx \<lparr> MS_Mem = mem0, MS_Globals = G, MS_Locals = fmempty, MS_Stack = [], MS_World = w \<rparr>
                 init ms0 MO_Normal"
    and g0: "MS_Globals ms0 = G" and l0: "MS_Locals ms0 = fmempty" and s0: "MS_Stack ms0 = []"
    and w0: "MS_World ms0 = w"
    and wf0: "mem_wf (MS_Mem ms0)" and used: "fmdom G |\<subseteq>| fun_used"
    and globs: "\<forall>g ty. fmlookup (TE_GlobalVars (CM_TyEnv m)) g = Some ty \<longrightarrow>
          (\<exists>b. fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
               \<and> (\<forall>v. fmlookup (CM_GlobalVars m) g = Some v \<longrightarrow>
                     cell_rep (CM_TyEnv m) enc hmap (MS_Mem ms0) ty v (b, 0)))"
    and live0: "live_blocks (MS_Mem ms0) = live_blocks mem0"
    by (elim exE conjE)
  let ?start = "\<lparr> MS_Mem = mem0, MS_Globals = G, MS_Locals = fmempty, MS_Stack = [], MS_World = w \<rparr> :: 'w MState"
  let ?cg = "par_cg mainName cf info 0"
  let ?s = "\<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>"

  (* The relation of the first frame. *)
  have fr: "frame_rel ?cg (init_fm ms0) st ms0" and nm: "names_ok ms0 ?s"
    by (rule init_frame[OF cf info noty noargs w0 l0 wf0 used[folded g0] globs[folded g0]])+

  (* The call of the Core main, as the generated main has it. *)
  have fl: "fmlookup (TE_Functions (CG_TyEnv ?cg)) mainName = Some info"
    using info same_tablesD(4)[OF par_env_tables, of cf info 0] by simp
  have rk: "ret_kind (FI_ReturnType info) = RK_Unit" unfolding ret by (simp add: ret_kind_def)
  have lc: "lower_call ?cg mainName [] [] ?s = Inr (([MS_Call None mainName []], CR_Unit), ?s)"
    unfolding lower_call.simps cg_bind_def fl
    by (simp add: cg_lift_def cg_return_def Let_def noty noargs rk)
  have cs: "call_sim fuel mainName [] []" by (rule sim_all)
  have typed: "call_args_typed (CG_TyEnv ?cg) info [] []"
    unfolding call_args_typed_def by (simp add: noty noargs)
  have szret: "szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) [])) (FI_ReturnType info))"
    unfolding szok_def size_fits_def ret by simp
  have cok: "callok st (mainName, [])" unfolding callok_def by simp
  from cs[unfolded call_sim_def, rule_format, OF lc fr nm fl typed _ _ _ _ _ szret cok run]
  obtain ms1 where crun: "runs ctx ms0 [MS_Call None mainName []] ms1 MO_Normal"
    and ef: "ext_frame {} {} ms0 ms1" and world: "IS_World st' = MS_World ms1"
    and nos: "tight \<longrightarrow> new_on_stack ms0 ms1"
    by (auto simp: noargs)

  (* The body of the generated main. *)
  let ?zero = "MV_Int Signed IntBits_32 0"
  have r1: "runs1 ctx ms1 (MS_Return (Some (ME_Int Signed IntBits_32 0))) ms1 (MO_Return (Some ?zero))"
    by (rule runs1_Return_Some) (simp add: int_fits_signed)
  have brun: "runs ctx ?start (MF_Body (main_fun mainName init)) ms1 (MO_Return (Some ?zero))"
    using runs_append[OF irun runs_append[OF crun runs_single[OF r1]]] by (simp add: main_fun_def)

  (* Leaving the frame of main. *)
  from ef obtain new where stk: "MS_Stack ms1 = new @ MS_Stack ms0" and dn: "distinct new"
    and live: "\<forall>b \<in> set new. MM_Next (MS_Mem ms0) \<le> b \<and> b < MM_Next (MS_Mem ms1)
                 \<and> fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
    unfolding ext_frame_def by blast
  have "\<exists>mem2. mem_free_all (MS_Mem ms1) (MS_Stack ms1) = Some mem2
           \<and> (\<forall>b. fmlookup (MM_Blocks mem2) b
                  = (if b \<in> set (MS_Stack ms1) then None else fmlookup (MM_Blocks (MS_Mem ms1)) b))"
    using mem_free_all_live[of "MS_Stack ms1" "MS_Mem ms1"] dn live unfolding stk s0 by auto
  then obtain mem2 where fa: "mem_free_all (MS_Mem ms1) (MS_Stack ms1) = Some mem2"
    and lk2: "\<And>b. fmlookup (MM_Blocks mem2) b
                  = (if b \<in> set (MS_Stack ms1) then None else fmlookup (MM_Blocks (MS_Mem ms1)) b)"
    by blast
  let ?ms2 = "ms1 \<lparr> MS_Mem := mem2, MS_Locals := MS_Locals ?start, MS_Stack := MS_Stack ?start \<rparr>"
  have se: "scope_exit ?start ms1 = Some ?ms2" unfolding scope_exit_def fa by simp

  have "calls ctx ?start ''main'' [] ?ms2 (Some ?zero)"
  proof (rule calls_fun[where fn = "main_fun mainName init" and ?ms0.0 = ?start and ?ms1.0 = ms1
                          and out = "MO_Return (Some ?zero)"])
    show "lookup_fun (MC_Prog ctx) ''main'' = Some (main_fun mainName init)" using mainf by (simp add: ctx_prog)
    show "MF_Extern (main_fun mainName init) = None" by (simp add: main_fun_def)
    show "bind_params (MC_Enc ctx) (?start \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>)
            (MF_Params (main_fun mainName init)) [] = Some ?start"
      by (simp add: main_fun_def)
    show "runs ctx ?start (MF_Body (main_fun mainName init)) ms1 (MO_Return (Some ?zero))" by (rule brun)
    show "check_return (MF_Ret (main_fun mainName init)) (MO_Return (Some ?zero)) = Some (Some ?zero)"
      by (simp add: check_return_def main_fun_def int_fits_signed)
    show "scope_exit ?start ms1 = Some ?ms2" by (rule se)
  qed
  then obtain fuel' where cf': "call_fun fuel' ctx ?start ''main'' [] = Inr (?ms2, Some ?zero)"
    unfolding calls_def by blast
  have rp: "run_program fuel' enc (MC_Externs ctx) prog w = Inr (IS_World st', mem2, ?zero)"
    unfolding run_program_def alloc ctx_record using cf' by (simp add: world)
  \<comment> \<open>the blocks that are live at the end\<close>
  have lv: "live_blocks mem2 = live_blocks mem0" if t: tight
  proof -
    from nos t have nw: "new_on_stack ms0 ms1" by simp
    from ef have fk: "frame_kept {} {} (MS_Mem ms0) (MS_Mem ms1)" unfolding ext_frame_def by blast
    have a: "fmlookup (MM_Blocks mem2) b \<noteq> None \<longleftrightarrow> fmlookup (MM_Blocks (MS_Mem ms0)) b \<noteq> None" for b
    proof
      assume l2: "fmlookup (MM_Blocks mem2) b \<noteq> None"
      then have ns: "b \<notin> set (MS_Stack ms1)" and l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None"
        unfolding lk2 by (auto split: if_splits)
      show "fmlookup (MM_Blocks (MS_Mem ms0)) b \<noteq> None"
      proof (rule ccontr)
        assume "\<not> fmlookup (MM_Blocks (MS_Mem ms0)) b \<noteq> None"
        then have "fmlookup (MM_Blocks (MS_Mem ms0)) b = None" by simp
        from nw[unfolded new_on_stack_def, rule_format, OF l1 this] ns show False by simp
      qed
    next
      assume l0: "fmlookup (MM_Blocks (MS_Mem ms0)) b \<noteq> None"
      then obtain data where d: "fmlookup (MM_Blocks (MS_Mem ms0)) b = Some data" by blast
      from fk[unfolded frame_kept_def, THEN conjunct1, rule_format, OF d]
      have l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b \<noteq> None" by auto
      from wf0 d have "b < MM_Next (MS_Mem ms0)" unfolding mem_wf_def by blast
      with live have "b \<notin> set new" by auto
      then have "b \<notin> set (MS_Stack ms1)" unfolding stk s0 by simp
      with l1 show "fmlookup (MM_Blocks mem2) b \<noteq> None" unfolding lk2 by simp
    qed
    have "live_blocks mem2 = live_blocks (MS_Mem ms0)" unfolding live_blocks_def using a by simp
    then show ?thesis unfolding live0 .
  qed
  from alloc rp lv show ?thesis by blast
qed

end

theorem codegen_correct:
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
    and mk: "make_interp_state w coreExterns externAlloc m = Inr st"
    and run: "interp_function_call d fuel st mainName [] [] = Inr (st', v)"
  shows "\<exists>fuel' mem'.
           run_program fuel' enc minicExterns prog w
             = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)"
proof -
  define ctx :: "'w MContext" where "ctx = \<lparr> MC_Enc = enc, MC_Prog = prog, MC_Externs = minicExterns \<rparr>"
  have ctx_ext: "MC_Externs ctx = minicExterns" by (simp add: ctx_def)
  have ext': "\<forall>f info E. fmlookup (TE_Functions (CM_TyEnv m)) f = Some info \<and> fmlookup coreExterns f = Some E
                \<longrightarrow> extern_fun_contract (CM_TyEnv m) info E
                    \<and> (\<exists>M. fmlookup (MC_Externs ctx) f = Some M
                           \<and> extern_rep (CM_TyEnv m) enc hmap info E M
                           \<and> (False \<longrightarrow> extern_no_leak (CM_TyEnv m) enc hmap info E M))"
    unfolding ctx_ext using ext by simp
  interpret codegen_start m cnames mainName prog enc P hmap d ctx False coreExterns externAlloc w st
    by unfold_locales (rule wt closed gf norm sz cg venc ple h0 hinj mk ext' | simp add: ctx_def)+
  from run_main[OF run] show ?thesis unfolding ctx_ext by blast
qed

end
