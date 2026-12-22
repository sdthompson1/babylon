(* CompileModules: the compiler after the front end, from the renamed
   Babylon modules to a MiniC program (compile_modules).

   compile_packages (CodeExport.thy) runs the front end and calls it; the code
   generation setup and the export are there, so that a theory about
   compile_modules does not need them. *)

theory CompileModules
  imports
    ShowError
    "../ghost_erasure/EraseGhost"
    "../core_passes/MatchCompilePass"
    "../codegen/SizeBound"
    "../codegen/ExternNames"
    "../codegen/CodeGen"
begin

(* ========================================================================== *)
(* Results and error messages                                                 *)
(* ========================================================================== *)

(* Result of a compiler run: either success, with the generated MiniC
   program, or a list of human-readable error messages. *)
datatype CompileResult =
  CR_Success MProgram
  | CR_Errors "string list"

(* The pointer size bound P at which the static size check of
   codegen/SizeBound.thy is run (minic/DESIGN.md, section 3.2): the
   theorems about the generated code take enc_ptr_size enc <= P as a
   hypothesis, so the generated code is covered on every target whose
   pointers are at most this many bytes. This is the only place where the
   bound is a literal. *)
definition codegen_ptr_size_bound :: nat where
  "codegen_ptr_size_bound = 8"

(* The size check's errors in the user's terms. *)
fun size_error_to_strings :: "SizeError \<Rightarrow> string list" where
  "size_error_to_strings (SE_DatatypeCycle []) =
     [''internal compiler error: datatype dependency analysis failed'']"
| "size_error_to_strings (SE_DatatypeCycle ds) =
     [''recursive datatypes are not supported: '' @ ShowError.intercalate '', '' (map quote ds)]"
| "size_error_to_strings (SE_TooManyCtors d) =
     [''datatype '' @ quote d @ '' has more than 4294967296 constructors'']"
| "size_error_to_strings (SE_CallCycle []) =
     [''internal compiler error: call graph analysis failed (a call to an unknown function)'']"
| "size_error_to_strings (SE_CallCycle fs) =
     [''recursive functions are not supported: '' @ ShowError.intercalate '', '' (map quote fs)]"
| "size_error_to_strings (SE_BodyNotTyped f) =
     [''internal compiler error: the body of function '' @ quote f @ '' does not typecheck'']"
| "size_error_to_strings (SE_SizeTooLarge f ty bounds) =
     [''in function '' @ quote f @ '', the type '' @ quote (core_type_to_string ty)
      @ '' may need more than 18446744073709551615 bytes''
      @ (if bounds = [] then []
         else '' (with the type parameters bounded by ''
              @ ShowError.intercalate '', ''
                  (map (\<lambda>(v, n). v @ '' <= '' @ nat_to_string n @ '' bytes'') bounds)
              @ '')'')]"
| "size_error_to_strings (SE_GlobalTooLarge g ty) =
     [''the type '' @ quote (core_type_to_string ty) @ '' of the global '' @ quote g
      @ '' needs more than 18446744073709551615 bytes'']"
| "size_error_to_strings (SE_GlobalValueTooLarge g ty) =
     [''in the value of the global '' @ quote g @ '', the type '' @ quote (core_type_to_string ty)
      @ '' may need more than 18446744073709551615 bytes'']"

(* The code generator's errors in the user's terms (CodeGen.thy, section
   3.9 of minic/DESIGN.md). 

   CGE_MainMissing and CGE_MainWrongType can also be raised directly by
   check_main_declaration, below (they are not strictly speaking code generator
   errors in that case). *)
fun cg_error_to_strings :: "CGError \<Rightarrow> string list" where
  "cg_error_to_strings (CGE_MainMissing f) =
     [''main function '' @ quote f @ '' not found (or not exported in module interface)'']"
| "cg_error_to_strings (CGE_MainWrongType f) =
     [quote f @ '' has the wrong type - expected a non-ghost function with no arguments and no return value'']"
| "cg_error_to_strings CGE_FunctionNamedMain =
     [''a function or global is named '' @ quote ''main'' @ '', which the generated C program needs for itself'']"
| "cg_error_to_strings (CGE_DollarName x) =
     [''the name '' @ quote x @ '' contains the character '' @ quote [dollar] @ '', which the code generator reserves'']"
| "cg_error_to_strings (CGE_NameIsFunction f x) =
     [''in function '' @ quote f @ '', the variable '' @ quote x @ '' has the name of a function'']"
| "cg_error_to_strings (CGE_GlobalIsFunction g) =
     [''the global '' @ quote g @ '' has the name of a function'']"
| "cg_error_to_strings (CGE_DuplicateParam f x) =
     [''function '' @ quote f @ '' has two parameters named '' @ quote x]"
| "cg_error_to_strings (CGE_ParamCount f) =
     [''internal compiler error: function '' @ quote f @ '': parameter names and signature disagree'']"
| "cg_error_to_strings (CGE_GlobalHandle g) =
     [''the global '' @ quote g @ '' holds a non-null value of an extern type'']"
| "cg_error_to_strings (CGE_GlobalAllocated g) =
     [''not implemented: the global '' @ quote g
      @ '' holds an array with elements at a type with an allocatable dimension'']"
| "cg_error_to_strings (CGE_Ghost f) =
     [''internal compiler error: a ghost construct survived erasure in function '' @ quote f]"
| "cg_error_to_strings (CGE_RefCast f x) =
     [''not implemented: in function '' @ quote f @ '', the reference '' @ quote x
      @ '' goes through a cast of an array with an allocatable dimension'']"
| "cg_error_to_strings (CGE_Internal f msg) =
     [''internal compiler error: in '' @ quote f @ '': '' @ msg]"


(* ========================================================================== *)
(* Check main's signature, at the Babylon level *)
(* ========================================================================== *)

(* Get the list of (term-namespace) names bound by a declaration.
   After the renamer, these are the qualified names. *)
fun decl_term_names :: "BabDeclaration \<Rightarrow> string list" where
  "decl_term_names (BabDecl_Const dc) = [DC_Name dc]"
| "decl_term_names (BabDecl_Function df) = [DF_Name df]"
| "decl_term_names (BabDecl_Datatype dd) = map (\<lambda>(_, name, _). name) (DD_Ctors dd)"
| "decl_term_names (BabDecl_Typedef _) = []"

(* Requirements on main: NotGhost, no type or term args, no return type. *)
fun decl_main_ok :: "BabDeclaration \<Rightarrow> bool" where
  "decl_main_ok (BabDecl_Function df) =
     (DF_Ghost df = NotGhost \<and> DF_TyArgs df = [] \<and> DF_TmArgs df = [] \<and> DF_ReturnType df = None)"
| "decl_main_ok _ = False"

(* Check that the given name, mainName, is declared by a declaration that is
   decl_main_ok. 

   Note that each (term-namespace) name can be bound only once (it would be a duplicate
   definition error otherwise), so using "find" to find the first instance suffices.
*)
definition check_main_declaration :: "BabModule list \<Rightarrow> string \<Rightarrow> CGError option" where
  "check_main_declaration mods mainName =
    (case find (\<lambda>d. mainName \<in> set (decl_term_names d)) (concat (map Mod_Interface mods)) of
       None \<Rightarrow> Some (CGE_MainMissing mainName)
     | Some d \<Rightarrow> if decl_main_ok d then None else Some (CGE_MainWrongType mainName))"

lemma check_main_declaration_None:
  assumes "check_main_declaration mods mainName = None"
  obtains bm df where "bm \<in> set mods" and "BabDecl_Function df \<in> set (Mod_Interface bm)"
    and "DF_Name df = mainName" and "DF_Ghost df = NotGhost" and "DF_TyArgs df = []"
    and "DF_TmArgs df = []" and "DF_ReturnType df = None"
proof -
  from assms obtain d where
    f: "find (\<lambda>d. mainName \<in> set (decl_term_names d)) (concat (map Mod_Interface mods)) = Some d"
    and ok: "decl_main_ok d"
    unfolding check_main_declaration_def by (auto split: option.splits if_splits)
  from ok obtain df where d: "d = BabDecl_Function df" by (cases d) auto
  from f obtain i where "i < length (concat (map Mod_Interface mods))"
    and "d = concat (map Mod_Interface mods) ! i" and "mainName \<in> set (decl_term_names d)"
    unfolding find_Some_iff by blast
  then have "d \<in> set (concat (map Mod_Interface mods))" and "mainName \<in> set (decl_term_names d)"
    using nth_mem by blast+
  then obtain bm where "bm \<in> set mods" and "BabDecl_Function df \<in> set (Mod_Interface bm)"
    and "DF_Name df = mainName"
    using d by auto
  then show thesis using ok d that by auto
qed


(* ========================================================================== *)
(* Check main's signature, at the Core level *)
(* ========================================================================== *)

(* Check that the Core signature for mainName is as expected.

   Theoretically, this check is not needed, because if the Babylon main is correct
   (check_main_declaration), then the Core main will be correct as well. But this is
   not proved, so we check it again at runtime. *)
definition check_main_signature :: "CoreModule \<Rightarrow> string \<Rightarrow> CGError option" where
  "check_main_signature m mainName =
    (case fmlookup (TE_Functions (CM_TyEnv m)) mainName of
       None \<Rightarrow> Some (CGE_MainMissing mainName)
     | Some info \<Rightarrow>
         if FI_Ghost info = NotGhost \<and> FI_TyArgs info = [] \<and> FI_TmArgs info = []
            \<and> FI_ReturnType info = CoreTy_Record []
         then None else Some (CGE_MainWrongType mainName))"

lemma check_main_signature_None:
  assumes "check_main_signature m mainName = None"
  obtains info where "fmlookup (TE_Functions (CM_TyEnv m)) mainName = Some info"
    and "FI_Ghost info = NotGhost" and "FI_TyArgs info = []" and "FI_TmArgs info = []"
    and "FI_ReturnType info = CoreTy_Record []"
  using assms unfolding check_main_signature_def by (auto split: option.splits if_splits)


(* ========================================================================== *)
(* compile_modules                                                            *)
(* ========================================================================== *)

(* From the modules that the front end produced to a MiniC program.
   mainName is the Core name of the main function.

   This checks the explicit C names of extern functions
   (invalid_extern_names), elaborates all the modules to Core (which includes
   typechecking them), checks the declaration of main
   (check_main_declaration), runs the whole-program link, normalizes the
   linked module (normalize_module), erases ghost code, compiles the pattern
   matches to flat ones (match_compile_module), runs the static checks of the
   code generator on the result (sizeable_check), and generates the MiniC
   program (codegen_module).

   Three facts that should always be true of elaborator output are not
   proved yet: that the link succeeds, that main has in Core the signature
   of its declaration (check_main_signature), and the hypothesis of the
   match compilation pass (every non-flat match has a variable scrutinee).
   They are checked at runtime below, and an internal compiler error is
   reported if a check fails. The acyclicity parts of sizeable_check cannot
   fail on elaborator output either, but the size bound computed by
   sizeable_check is a property of the program and does genuinely have to
   be checked.

   What a successful result means is proved in CompileModulesCorrect.thy:
   compile_modules_elab (the modules were elaborated and linked into a
   well-typed Core module with a main of the expected signature) and
   compile_modules_correct (if the Core main runs to a normal result, the
   MiniC program terminates without undefined behaviour in the same
   world). Both are about a successful run, and take the three facts above
   from the runtime checks. *)
definition compile_modules :: "string \<Rightarrow> BabModule list \<Rightarrow> CompileResult" where
  "compile_modules mainName babModules =
    (if invalid_extern_names babModules \<noteq> []
     then CR_Errors (map (\<lambda>loc. loc_prefix loc @ ''Invalid '' @ quote ''extern'' @ '' name'')
                         (invalid_extern_names babModules))
     else
     (case elab_program babModules of
        Inl err \<Rightarrow> CR_Errors (pipeline_error_to_strings err)
      | Inr ps \<Rightarrow>
         (case check_main_declaration babModules mainName of
            Some err \<Rightarrow> CR_Errors (cg_error_to_strings err)
          | None \<Rightarrow>
             (case whole_program_link ps of
                Inl err \<Rightarrow> CR_Errors (whole_program_link_error_to_strings err)
              | Inr linked \<Rightarrow>
                  (let normalized = normalize_module linked
                   in case check_main_signature normalized mainName of
                        Some err \<Rightarrow>
                          CR_Errors (map ((@) ''internal compiler error: '') (cg_error_to_strings err))
                      | None \<Rightarrow>
                          (let erased = erase_ghost_module normalized
                           in if \<not> core_module_match_scrutinees_ok erased
                              then CR_Errors [''internal error: match scrutinee is not a variable'']
                              else (let compiled = match_compile_module erased
                                    in case sizeable_check codegen_ptr_size_bound compiled of
                                         Some err \<Rightarrow> CR_Errors (size_error_to_strings err)
                                       | None \<Rightarrow>
                                           (case codegen_module (extern_name_map babModules)
                                                   mainName compiled of
                                              Inl err \<Rightarrow> CR_Errors (cg_error_to_strings err)
                                            | Inr prog \<Rightarrow> CR_Success prog))))))))"

end
