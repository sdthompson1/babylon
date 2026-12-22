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

(* Main compiler entry point.

   The input is a list of packages (RawPackage, BabLoader.thy: for each its
   name, its dependencies, its exported modules and the texts of its modules),
   the name of the root package, the names of the root modules (modules of the
   root package: everything they import is compiled with them), and the name of
   the main function, given as a module of the root package and a function of
   that module. The main module should be one of the root modules, or imported
   by one, as the main function is looked for among the loaded modules.

   This runs the front end (lexer, parser, loader, renamer), and then, if that
   succeeds, compile_modules (CompileModules.thy), which does everything else:
   from the elaboration of the modules to the generation of the MiniC program.
   The driver runs extern_clashes on the program and prints it
   (minic/DESIGN.md, section 11).

   What is proved of the result is about compile_modules
   (compile_modules_correct, CompileModulesCorrect.thy; minic/DESIGN.md,
   section 8.1). The front end before it, the printer and extern_clashes
   are not covered by a theorem; the facts about elaborator output that are
   not proved are checked at runtime by compile_modules, and are listed in
   its comment. *)
definition compile_packages ::
    "RawPackage list \<Rightarrow> string \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> string \<Rightarrow> CompileResult"
  where
"compile_packages rawPkgs rootPkgName rootModNames mainModName mainFunName =
  (case compiler_front_end rawPkgs rootPkgName rootModNames of
     Inl errs \<Rightarrow> CR_Errors (map frontend_error_to_string errs)
   | Inr babModules \<Rightarrow>
       compile_modules (full_module_name rootPkgName mainModName @ ''.'' @ mainFunName)
                       babModules)"

(* Also exported: the constructor of RawPackage, with which the driver (babv,
   isabelle/driver) builds the input of compile_packages; the MiniC-to-C
   printer (print_program, with its options: default_print_opts, and the two
   ways of printing MS_Uninit) and the check that no extern C name clashes
   with a mangled name (extern_clashes, with extern_clash_message for
   reporting), which the driver applies to the program that compile_packages
   generates; and the hand-written MiniC example programs with the stdout the
   MiniC interpreter computes for them (minic_examples), which a second
   driver (minic-example) checks and prints to a .c file for the C-level
   check described in minic/DESIGN.md. *)
export_code compile_packages RawPackage_ext CR_Success CR_Errors
  print_program default_print_opts PO_Uninit_update UP_Memset UP_Omit
  extern_clashes extern_clash_message minic_examples
  in Haskell

end
