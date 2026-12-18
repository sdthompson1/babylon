theory CodeExport
  imports
    CompileModules
    "../minic/MiniCPrint"
    "../minic/MiniCExample"
    "HOL-Library.Code_Binary_Nat"

    (* TODO: maybe explore other performance options, e.g. Code_Target_Numeral, or
       red-black tree implementations of fmaps. Deferred for now, as setting these
       kinds of things up might be difficult, and performance is not a priority
       right now anyway. *)

begin

(* Break circular dependency between the generated Set and List modules
   (Haskell does not allow circular imports). Map both to the same Haskell
   module name so they're in one file. *)
code_identifier
  code_module Set \<rightharpoonup> (Haskell) Set_Impl
  | code_module List \<rightharpoonup> (Haskell) Set_Impl

(* Code Export *)

(* Main compiler entry point for testing.

   The input is a list of (module name, module source text) pairs; the first
   module in the list is the root module for compilation purposes. All the
   modules are placed into a single package named "main".

   This runs the front end (lexer, parser, loader, renamer), and then, if that
   succeeds, compile_modules (CompileModules.thy), which does everything else:
   from the elaboration of the modules to the generation of the MiniC program.
   The main function is the function main of the root module. The driver runs
   extern_clashes on the program and prints it (minic/DESIGN.md, section 11).

   What is proved of the result is about compile_modules
   (compile_modules_correct, CompileModulesCorrect.thy; minic/DESIGN.md,
   section 8.1). The front end before it, the printer and extern_clashes
   are not covered by a theorem; the facts about elaborator output that are
   not proved are checked at runtime by compile_modules, and are listed in
   its comment. *)
fun run_compiler :: "(string \<times> string) list \<Rightarrow> CompileResult"
  where
"run_compiler [] = CR_Errors [''no input modules'']"
| "run_compiler ((rootModName, rootModText) # otherModules) =
  (let rawPkg = \<lparr> RP_Name = ''main'',
                  RP_Dependencies = [],
                  RP_ExportedModules = [],
                  RP_Modules = (rootModName, rootModText) # otherModules \<rparr>
   in case compiler_front_end [rawPkg] ''main'' rootModName of
        Inl errs \<Rightarrow> CR_Errors (map frontend_error_to_string errs)
      | Inr babModules \<Rightarrow> compile_modules (''main:'' @ rootModName @ ''.main'') babModules)"

(* Also exported: the MiniC-to-C printer (print_program, with its options:
   default_print_opts, and the two ways of printing MS_Uninit), the check
   that no extern C name clashes with a mangled name (extern_clashes, with
   extern_clash_message for reporting), and the hand-written MiniC example
   programs with the stdout the MiniC interpreter computes for them
   (minic_examples), which the driver (Main.hs, option --minic) checks and
   prints to a .c file for the C-level check described in minic/DESIGN.md.
   The driver applies the same check and printer to the program that
   run_compiler generates (option -o). *)
export_code run_compiler CR_Success CR_Errors
  print_program default_print_opts PO_Uninit_update UP_Memset UP_Omit
  extern_clashes extern_clash_message minic_examples
  in Haskell

end
