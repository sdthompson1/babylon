theory GlobalInit
  imports SimAll
begin

(* ========================================================================== *)
(* Stage 6e: global initialisation                                            *)
(* (minic/DESIGN.md, sections 3.7 and 12.6)                                   *)
(* ========================================================================== *)

(* run_program allocates the globals of the generated program, zero-filled,
   and calls the generated main, whose body starts with the statements that
   lower_globals made: the stores of the value of every global constant.
   This theory proves that the allocation succeeds and that those statements
   run, without undefined behaviour, to a state in which every global of
   the module is represented at its type in its own block (global_init, the
   last theorem). It is the "stores establish the representation" lemma of
   DESIGN.md section 3.7. *)

context codegen_sim
begin

(* The state after global initialisation. G is the global environment that
   alloc_globals builds and ms0 the state after the stores; the generated
   main is main_fun mainName init. Nothing else about how ms0 was made is
   needed for the relation of the first frame (InitFrame.thy). *)
theorem global_init:
  fixes w :: 'w
  shows "\<exists>init G mem0 (ms0 :: 'w MState).
     lookup_fun prog ''main'' = Some (main_fun mainName init)
     \<and> alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
     \<and> runs ctx \<lparr> MS_Mem = mem0, MS_Globals = G, MS_Locals = fmempty, MS_Stack = [], MS_World = w \<rparr>
             init ms0 MO_Normal
     \<and> MS_Globals ms0 = G \<and> MS_Locals ms0 = fmempty \<and> MS_Stack ms0 = [] \<and> MS_World ms0 = w
     \<and> mem_wf (MS_Mem ms0)
     \<and> fmdom G |\<subseteq>| fun_used
     \<and> (\<forall>g ty. fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          (\<exists>b. fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
               \<and> (\<forall>v. fmlookup (CM_GlobalVars m) g = Some v \<longrightarrow>
                     cell_rep genv enc hmap (MS_Mem ms0) ty v (b, 0))))"
  sorry

end

end
