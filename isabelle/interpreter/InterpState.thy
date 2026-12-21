theory InterpState
  imports "../core/CoreValue"
begin

(* Lvalue path component *)
datatype LValuePath =
  LVPath_RecordProj string
  | LVPath_VariantProj string
  | LVPath_ArrayProj "int list"
  | LVPath_ArrayCast "CoreDimension list"


(* Externally defined functions *)
(* The ExternFunc is passed a "world" and the (type and term) arguments of the call,
   and returns the new world, new values of any ref arguments, and the call's return value;
   or None, if the function is not defined at these arguments. *)
type_synonym 'w ExternFunc =
  "'w \<Rightarrow> CoreType list \<Rightarrow> CoreValue list \<Rightarrow> ('w \<times> CoreValue list \<times> CoreValue) option"


(* An entry in the IS_Decreases table (see below). DE_Bottom is considered to be less than
   any DE_Value. *)
datatype DecreasesEntry = DE_Bottom | DE_Value CoreValue


(* Function info for the interpreter *)
record 'w InterpFun =
  (* Type arguments *)
  IF_TyArgs :: "string list"

  (* Term arguments (name, whether passed by value or reference, and whether
     the parameter is ghost). *)
  IF_Args :: "(string \<times> VarOrRef \<times> GhostOrNot) list"

  (* The function body: Inl for a Babylon body (list of statements), or
     Inr for an external function. *)
  IF_Body :: "CoreStatement list + 'w ExternFunc"

  (* The function's decreases-term, if it has one (CF_Decreases). It refers to
     the parameters by their own names, as the body does. *)
  IF_Decreases :: "CoreTerm option"

  (* Whether the function is marked "impure" (i.e. is allowed to read or
     write to the external world). *)
  IF_Impure :: bool

  (* Whether the function is ghost. *)
  IF_Ghost :: GhostOrNot

  (* The function's contract, as in FI_Requires / FI_Ensures. These refer to the
     parameters by the positional names of ContractNames.thy. *)
  IF_Requires :: "CoreTerm list"
  IF_Ensures :: "CoreTerm list"


(* Interpreter state *)
record 'world InterpState =

  (* Global constants: map to their value *)
  IS_Globals :: "(string, CoreValue) fmap"

  (* Local variables: map to address in the store *)
  IS_Locals :: "(string, nat) fmap"

  (* Writable "ref" variables: map to address and path in the store *)
  (* Note: read-only "refs" are not stored here; instead they are copied and stored directly
     in IS_Locals. A compiler would likely create a read-only pointer, rather than copying,
     but copying is semantically equivalent for immutable values. *)
  IS_Refs :: "(string, nat \<times> LValuePath list) fmap"

  (* Store: maps address to value *)
  IS_Store :: "CoreValue list"

  (* Addresses of the store cells made by an executable `var` declaration.
     Such a cell must not hold an allocated value when its scope ends. *)
  IS_Owned :: "nat fset"

  (* Names of read-only variables (constants).
     The interpreter will produce a TypeError if an attempt is made to
     assign to or swap any of these names. This is a subset of the local
     names appearing in IS_Locals \<union> IS_Refs; globals (IS_Globals) are
     implicitly read-only and do not need to be listed here. *)
  IS_ConstLocals :: "string fset"

  (* Runtime type-variable bindings for the current function frame.
     Maps each type parameter (by name) to a ground CoreType. *)
  IS_TyArgs :: "(string, CoreType) fmap"

  (* Whether the code being run is ghost or executable.

     This is used to enforce the rule that when evaluating a term in "value position",
     the result must be non-allocated (otherwise RuntimeError). (This rule only applies
     in NotGhost mode, so the interpreter needs to track the current mode.)

     IS_Ghost does *not* affect whether the interpreter is willing to evaluate ghost-only
     constructs (quantifier terms, MathReal computations, and so on); that is instead
     enforced by typing. (Arguably, the interpreter *could* raise a TypeError when something
     non-executable is attempted in NotGhost mode, but this has not been implemented.)

     IS_Ghost changes from NotGhost to Ghost when the interpreter encounters a ghost
     construct (e.g. an Assert statement), and changes back again afterwards. *)
  IS_Ghost :: GhostOrNot

  (* This table is used to check that function decreases-terms do indeed
     decrease at calls.
     The table contains one entry for each function that has a decreases-term and is active
     somewhere on the call stack. It records the most recently seen decreases-value for that
     function (or DE_Bottom during evaluation of the decreases-term itself). *)
  IS_Decreases :: "(string, DecreasesEntry) fmap"

  (* The datatypes of the program (name to number of type parameters), their
     data constructors (constructor name to datatype name, type parameters and
     payload type), and each datatype's constructors in declaration order.
     These are copies of the type environment's TE_Datatypes, TE_DataCtors
     and TE_DataCtorsByType tables. The first constructor in a datatype's
     list is the one used to evaluate CoreTm_Default at that datatype. *)
  IS_Datatypes :: "(string, nat) fmap"
  IS_DataCtors :: "(string, string \<times> string list \<times> CoreType) fmap"
  IS_DataCtorsByType :: "(string, string list) fmap"

  (* Available functions (ghost functions included) *)
  IS_Functions :: "(string, 'world InterpFun) fmap"

  (* Current "world state" for extern functions *)
  IS_World :: 'world

  (* Allocation oracle for extern types. Given an extern type (identified by
     its name and alloc level) and a handle, this determines whether that handle
     counts as "allocated". This is a question that is decided by the external
     environment, not the interpreter itself.

     Note that the interpreter does not consult IS_ExternAlloc n l h when
     l = CoreAlloc_IfNotDefault and h = 0, or at all when l = CoreAlloc_Never;
     this means that an oracle cannot "override" the built-in assumptions about
     allocated-ness of CoreAlloc_IfNotDefault or CoreAlloc_Never types. *)
  IS_ExternAlloc :: "string \<Rightarrow> CoreAllocLevel \<Rightarrow> nat \<Rightarrow> bool"

end
