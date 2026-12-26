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


(* Main compiler entry point.

   Inputs the Babylon source text (in the form of a RawPackage list),
   and information about what is to be compiled (root package name,
   exported modules, location of the main function), and outputs
   either a compiled MiniC program, or a list of errors.

   The compilation is split into compiler_front_end (the unverified
   part: lexer, parser, loader, renamer) and compile_modules (the
   verified part: elaborator, linking, ghost erasure, match compilation,
   code generation).

   For what precisely is verified, and under what assumptions, see
   the theorems proved in CompileModulesCorrect.thy.
*)
definition compile_packages ::
    "RawPackage list \<Rightarrow> string \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> string \<Rightarrow> CompileResult"
  where
"compile_packages rawPkgs rootPkgName rootModNames mainModName mainFunName =
  (case compiler_front_end rawPkgs rootPkgName rootModNames of
     Inl errs \<Rightarrow> CR_Errors (map frontend_error_to_string errs)
   | Inr babModules \<Rightarrow>
       compile_modules (full_module_name rootPkgName mainModName @ ''.'' @ mainFunName)
                       babModules)"


(* Generate Haskell code for compile_packages and various other helpers
   needed by the babv driver (isabelle/driver/Babv/Main.hs and its
   imported Haskell files).

   Also export minic_examples, which is a small smoke test for the MiniC
   semantics, tested by isabelle/driver/Babv/MiniCExample.hs.
*)
export_code compile_packages RawPackage_ext CR_Success CR_Errors
  print_program default_print_opts PO_Uninit_update UP_Memset UP_Omit
  extern_clashes extern_clash_message minic_examples
  in Haskell

end
