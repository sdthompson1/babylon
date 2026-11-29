# MiniC: design of the verified code generator

This document describes the verified code generator that translates a
linked, normalized, ghost-erased, match-compiled `CoreModule` into "MiniC",
a small fragment of C, and the MiniC semantics, typing and printer defined
in this directory. It says how things are. How they came to be is in the
git history.

What exists:

- MiniC: its syntax, memory model, semantics, typing judgement and
  (unverified) printer (sections 1, 2, 5 and 11).
- The generator `codegen_module` (section 3). It is executable, exported to
  Haskell and run by the driver, and tested end to end (section 11.5).
- The typing theorem `codegen_well_typed`: the generator's output is a
  well-formed, well-typed MiniC program. Proved (section 8).
- The representation relation between Core values and bytes, with its
  lemmas (section 4). The store-level relation, the ownership invariant and
  the hypothesis about extern functions (sections 4 and 6.2) are defined,
  with almost nothing proved about them yet.

What does not exist: the simulation theorem `codegen_correct`, which says
that the generated program does what the Core interpreter does. Section 8
states it as it is expected to be proved. In the project's plan that proof
is "stage 6"; this document calls it the simulation proof. Section 9 lists
what it has to establish, and section 10 the rules of Core that exist
because of it.

Each of sections 3.1 to 3.9 describes a part of the compilation scheme and
ends with an "As definitions" paragraph that names the functions which
implement it.

The theories in this directory:

| Theory | Contents |
| --- | --- |
| `MiniCSyntax.thy` | C types, expressions, statements, functions, programs; syntactic well-formedness |
| `MiniCMemory.thy` | bytes, block/offset pointers, the abstract integer encoding and its laws, the little-endian instance, load/store/copy/alloc/free |
| `MiniCMemoryLemmas.thy` | slices and splices of byte lists, `ptr_off`, `mem_read`/`mem_write`/`mem_load`/`mem_store` on sub-ranges |
| `MiniCSemantics.thy` | states, extern models, pure expression evaluation, the fuelled statement interpreter, `run_program` |
| `MiniCFuelMono.thy` | fuel monotonicity |
| `MiniCTyping.thy` | the typing judgement `program_well_typed`, and `expr_type_sound` |
| `MiniCPrint.thy` | the (unverified) printer to C, `print_program`; the extern C name clash check `extern_clashes` (section 3.9) |
| `MiniCExample.thy` | the hand-written example programs, their extern models, their evaluation and typing by `eval`, and the list `minic_examples` the driver exports |

The theories of the code generator proper are in `isabelle/codegen/`:

| Theory | Contents |
| --- | --- |
| `codegen/CoreLayout.thy` | tag sizes and constructor tags, dimensions and Fortran-order element offsets, the descriptor layout, `type_size` (fuelled `tsz`) with its congruence, substitution and monotonicity lemmas |
| `codegen/DatatypeAcyclic.thy` | the datatype dependency graph, `datatypes_acyclic` (SCCs by `KosarajuMain`) and its soundness: the datatype equation of `type_size` |
| `codegen/SizeExpr.thy` | `size_expr`, `field_offset_expr`, `elem_offset_expr`, `size_fits`, and the evaluation lemmas (`size_expr_eval`, ...); `field_offset` |
| `codegen/SizeBound.thy` | the call graph and its order, the per-function bounds, `core_module_sizeable P m` and its static soundness |
| `codegen/RepVal.thy` | `scalar_ty`/`scalar_val`, `rep_val`, the length, scalar, reachable-block and frame lemmas, variant junk |
| `codegen/RepValPath.thy` | `PathLoc`, `path_step`/`path_loc`, `val_owned`, the projection and update lemmas |
| `codegen/RepValDefault.thy` | `default_value_rep_zero` |
| `codegen/StateRep.thy` | the store-level relation, the ownership invariant, `extern_rep` and the `print_i32` instance |
| `codegen/ExternNames.thy` | the extern C-name map `extern_name_map` over the renamed Babylon modules, and the check `invalid_extern_names` (section 3.9) |
| `codegen/CodeGenEnv.thy` | the generator's error type `CGError`, state monad `CG`, names (`fresh_name`, `local_name`), C types, sizes and offsets of Core types, `VarRep`/`LazyLv`, the environment `CGEnv` (sections 3.1, 3.5) |
| `codegen/CodeGenTerm.thy` | `lower_term`, `lower_addr`, `lower_call`, lazy addresses, matches (sections 3.3 to 3.5) |
| `codegen/CodeGen.thy` | `freeze_lvalue`, `lower_stmt`/`lower_stmts`, globals (`init_value`, `lower_globals`), functions, `main`, the name checks and `codegen_module` (sections 3.6 to 3.9) |
| `codegen/CodeGenTypingBase.thy` | typing facts about MiniC and about the size and offset expressions (`u64_ok`, `sizes_in`, `size_of_ok`, ...) |
| `codegen/CodeGenTypingInv.thy` | the invariant `cg_ok` (the static half of the per-frame relation that the simulation proof needs), `scope_ok`, `lowered_ok`, and the lemmas about declarations, stores, calls and lowered lists |
| `codegen/CodeGenTypingHelpers.thy` | Core typing facts the proof needs, `fits`/`term_fits`, variables, lazy addresses, casts, temporaries, matches |
| `codegen/CodeGenTypingTerm.thy` | one lemma per term form and the term theorem `lower_ok` (terms, addresses, calls) |
| `codegen/CodeGenTypingStmt.thy` | size facts of statements, the proof-top-level flag, one lemma per statement form and `lower_stmt_ok_all` |
| `codegen/CodeGenTyping.thy` | global values, parameters, functions, the generated `main`, and `codegen_well_typed` (section 8) |

All of them are part of the main `Babylon` session (`isabelle/ROOT`). To
iterate on one theory without rebuilding the session, use
`isabelle process -d . -l Babylon -T minic/<Theory>` from `isabelle/`.
`front_end/CodeExport.thy` exports the compiler pipeline `run_compiler`,
`print_program`, `extern_clashes` and `minic_examples` to Haskell, and the
driver `isabelle/Main.hs` runs them (section 11.1).


## 1. The MiniC language

### 1.1 Overview

MiniC is the subset of C that the existing C code generator (`src/codegen.c`)
actually emits, cleaned up so that it has a simple semantics:

- Every variable is an object in byte-addressed memory. A *scalar* variable
  holds one C scalar: an exact-width integer (`int8_t` ... `uint64_t`) or a
  pointer (`char *` or `void *`). A *buffer* variable is a `char[n]` array
  whose size may be a run-time expression (a C99 VLA).
- Expressions are pure. They may read memory (`ME_Var` reads a scalar
  variable, `ME_Load` reads a scalar at an address) but cannot call, assign,
  store or allocate. Expression evaluation can still fail (undefined
  behaviour), for example a load from a dead block.
- Everything with an effect is a statement: declarations, assignment to a
  scalar variable, store through a pointer, `memmove`, `memset`, "these
  bytes are undefined" (`MS_Uninit`, below), `if`, `while (1)`/`break`,
  blocks, calls (whose scalar result may be assigned to a scalar variable)
  and `return`. There is no `abort()`: MiniC has no
  defined abnormal termination, because the generated code never needs one
  (sections 3.2 and 3.3).
- Names are plain strings. The unverified printer (section 11) mangles them.
  An extern function carries its C name (`MF_Extern = Some cname`) and is
  printed under that name, unmangled.

The concrete grammar is in `MiniCSyntax.thy`. The following table says why
each construct is there (section 3 gives the lowering that uses it).

| Construct | Needed for |
| --- | --- |
| `CTy_Int s b` | all Babylon scalars; `bool` is `uint8_t` 0/1 |
| `CTy_CharPtr`, `CTy_VoidPtr` | addresses of aggregates / `ref` parameters; extern types. Semantically identical; the distinction is only for printing extern prototypes (`docs/c-interface.md`: extern types are `void *`) |
| `ME_Int s b i` | literals, tags, constant sizes and offsets |
| `ME_PtrSize` | `sizeof(void*)`, the size of an extern type and of the pointer in an array descriptor. A run-time value, because the pointer size is a parameter of the model |
| `ME_Var`, `ME_AddrOf` | reading a scalar variable; the address of any variable (`(char*)&x` for a scalar, `x` for a buffer) |
| `ME_Load ty p` | reading a scalar field/element out of a byte buffer (`memcpy(&tmp, p, sizeof tmp)`) |
| `ME_Unop`, `ME_Binop`, `ME_Cast` | Core's unary/binary operators and integer casts |
| `CB_Max` | variant sizes (`tag + max payload`) and `max(1, n)` for VLA sizes |
| `CB_Shl`, `CB_Shr` | Core's shifts, which C does not define in all cases (section 5.3) |
| `ME_PtrAdd` | field offsets, element addresses, the payload of a variant |
| `MS_DeclScalar`, `MS_DeclBuf` | locals and temporaries |
| `MS_Assign`, `MS_Store`, `MS_Copy`, `MS_Zero` | scalar assignment; writing a scalar into a buffer; aggregate copies (`memmove`); default values (`memset 0`) |
| `MS_Uninit p n` | makes the `n` bytes at `p` undefined (`MB_Undef`), as if never written. Emitted for the bytes after the payload of a variant (section 3.3). It has no C counterpart of its own: the printer realises it either as `memset(p, 0, n)` or as nothing (section 11.2), and the generator does not have to know which. Both are sound: a defined execution never decodes those bytes, so what the C object holds there is irrelevant |
| `MS_If`, `MS_Loop`, `MS_Break` | Core `if`/`match`/`while` (`while` is `while (1) { if (!c) break; ... }` as in `codegen.c`) |
| `MS_Block` | Core blocks and match arms (fresh scope) |
| `MS_Call` | calls; the scalar result goes to a scalar variable, an aggregate result goes through a return-buffer pointer argument |
| `MS_Return` | return |

Deliberately omitted: `switch` (matches become `if` chains, which are easier
to print and to reason about), `for`/`while (c)` (one loop form), pointer
comparisons and pointer-integer conversions (never needed: executable Core
has no equality at extern types), `struct` types (aggregates are byte
buffers, exactly as `docs/c-interface.md` describes them), expression-level
side effects (calls, `++`, assignment), `goto`, floating point, bit-fields,
`static` locals, string literals (Core has none after elaboration: they are
array literals or hoisted constants).

### 1.2 Well-formedness and typing

`program_wf` (in `MiniCSyntax.thy`) is the small amount of static
well-formedness the interpreter relies on: distinct function and global
names, distinct parameter names in each function, `main` exists as
`int main(void)` and is not extern, every call names a function of the
program with the right number of arguments, `break` only inside a loop,
integer literals in range.

`program_well_typed` (in `MiniCTyping.thy`) is the typing judgement, an
executable function. Its purpose is the typing theorem of section 8: a
well-typed program is one a C compiler accepts, so it checks what a C
compiler checks and the interpreter does not:

- every variable is declared before use; no name is declared twice in one
  scope (the parameters count as declared in the outermost scope of the
  body); no variable (global, parameter or local) has the name of a
  function, since C has one namespace for both and the interpreter keeps
  them apart. Only MiniC names are compared: the C name of an extern
  function is not a MiniC name, and the clashes it can cause are in terms
  of the printer's mangled names, so they are the business of a separate
  check, `extern_clashes` (section 3.9), not of the typing judgement;
- `expr_type env e` gives the C type of an expression or `None`: the
  operands of a binop are integers of one type (except the count of a
  shift, which may have any integer type), comparisons and `!` yield
  `uint8_t`, loads and `ME_PtrAdd` need a pointer operand, casts are
  integer-to-integer or pointer-to-pointer, literals fit their type;
- assignments, stores, arguments, call results and returns are
  *compatible* with the declared type: identical, or both pointer types
  (`char *` and `void *` convert implicitly in C, and the semantics does not
  distinguish them: `val_has_ty (MV_Ptr p) ty = is_ptr_ty ty`);
- `return;` only in a void function, `return e;` only in a non-void one;
  the result of a call is assigned only if the function is non-void.

It does not check that a non-void body ends in a `return` (C does not
require it; falling off the end is UB in MiniC, and in C when the result is
used), nor `break` placement (`program_wf`). The lemma `expr_type_sound`
shows that a well-typed expression evaluates, when it evaluates, to a value
of its type (`val_has_ty`), given `valid_encoding` and an environment that
describes the state (`env_matches`). Statement-level soundness (the
execution of well-typed statements preserves `env_matches`) is not proved.

The printer uses `expr_type` too, to know the type of every arithmetic
result (section 11.2).


## 2. The memory model

### 2.1 Values, bytes, blocks

Memory (`MMem`) is a finite map from block numbers to byte lists, plus the
next block number. Blocks are never reused: a freed block disappears, so a
dangling pointer is detected forever. A pointer is `MP_Null` or
`MP_Addr block offset`, with `offset` a byte offset in `[0, size]` (one past
the end is allowed, as in C; dereferencing it is not).

A byte (`MByte`) is `MB_Undef` (never written), `MB_Byte n` (0..255), or
`MB_Frag block offset i`, fragment `i` of the stored pointer
`MP_Addr block offset`. Fragments are the CompCert device for storing a
pointer without an integer representation: a pointer reads back only from a
complete, in-order run of its fragments; any other byte pattern decodes as
undefined. The null pointer is stored as `ptr_size` zero bytes and all-zero
bytes read back as null (assumption A3 of section 5).

Expression values (`MVal`) are width-tagged integers `MV_Int s b i` (with
`i` in range) and pointers `MV_Ptr p`. Nothing else is ever stored or
computed: no Core values, no symbolic typed values.

A load of a scalar of type `ty` at `p` reads `ty_width ty` bytes and decodes
them; a store encodes and writes. `MS_Copy` (`memmove`) reads the source
bytes, undefined ones included, and writes them unchanged, so a copy of a
variant with uninitialised payload bytes is fine and the copy is just as
(un)defined as the original. Only decoding is undefined behaviour: of an
integer, from a range containing `MB_Undef` or a pointer fragment; of a
pointer, from anything but all-zero bytes or the complete, in-order run of
the fragments of one pointer.

### 2.2 The integer encoding

The encoding is a record parameter `MEncoding` (pointer size, `encode`,
`decode`) with the validity predicate `valid_encoding`:

- the pointer size is positive and below `2^64` (`ME_PtrSize` evaluates
  to a `uint64_t` value unconditionally, so this is what makes that value
  well-formed);
- an in-range integer of type `(s, b)` encodes to exactly `byte_width b`
  bytes, each < 256, and decodes back to itself (so encoding is injective,
  `valid_encoding_injective`);
- any `byte_width b` bytes decode to an in-range integer (no trap
  representations, C99 7.18.1.1);
- zero encodes as all-zero bytes (`calloc`/static zero-fill give Core
  default values; assumption A4).

Nothing fixes the byte order. `le_encoding` is the little-endian two's
complement instance, proved valid (`valid_le_encoding`), and is what makes
the interpreter runnable (`MiniCExample.thy`). The lemmas and theorems
quantify over every valid encoding.

The encoding is a record with a validity predicate rather than a locale:
the semantics functions take `enc` as an explicit argument, so
`value`/`eval` work without locale interpretation and the code export
stays simple. The price is an explicit `valid_encoding enc`
hypothesis on every lemma that needs the laws.

### 2.3 How each Core type is laid out

Exactly as `docs/c-interface.md`:

| Core type | Bytes | Layout |
| --- | --- | --- |
| `bool` | 1 | `uint8_t`, 0 or 1 |
| `iN`/`uN` | N/8 | the encoding of the value at that type |
| extern type | `ptr_size` | a `void *`; the default value is null |
| record `{f1: T1, ..., fn: Tn}` | `Σ |Ti|` | fields in declaration order, packed, no padding |
| datatype with constructors `C0 .. Ck` | `tagsize + max_i |payload_i|` | tag (`uint8_t` if k+1 ≤ 256, `uint16_t` if ≤ 65536, else `uint32_t`) holding the constructor's index, then the payload; the bytes after the payload are unused and may be undefined |
| fixed array `T[n1, ..., nd]` | `|T| · Π ni` | elements contiguous in Fortran order (first index varies fastest): element `[i1, ..., id]` at `|T| · (i1 + n1·(i2 + n2·(...)))` |
| allocatable `T[*,...]` / incomplete `T[,...]` (d dims) | `ptr_size + 8d` | descriptor: a `char *` to the element data (laid out as a fixed array of the run-time sizes), then one `uint64_t` per dimension |
| type variable `T` | run-time | the size is a `uint64_t` parameter of the enclosing function |

Variant tags, descriptor sizes and the index arithmetic are all encoded
integers, so the generated code never observes byte order.

*As definitions (`codegen/CoreLayout.thy`, with `datatypes_acyclic` and
the datatype equation in `codegen/DatatypeAcyclic.thy` and the MiniC
expressions in `codegen/SizeExpr.thy`).*
`type_size env P sz ty` is the byte size of a Core type, parametrised by
the datatype tables of a `CoreTyEnv` (`TE_DataCtors`, `TE_DataCtorsByType`;
the interpreter's `IS_DataCtors` tables are the same values), the pointer
size `P` and an assignment `sz` of sizes to type variables; `gsize env P ty`
is the size of a ground type (`sz` is irrelevant: `type_size_ground`). The
recursion through datatype payloads is fuelled (`tsz`), with the fuel fixed
at one more than the number of datatypes (`dt_fuel`); under
`datatypes_acyclic env` this is enough fuel and the datatype equation
`type_size_Datatype` (tag plus maximum payload) holds. A fuelled definition
was preferred to a well-founded one because it is executable as is and
every lemma downstream only needs the datatype equation. `CoreTy_MathInt`
and `CoreTy_MathReal` have size 0 (ghost-free input never has them). The
other functions: `tag_bits`/`tag_size`/`tag_ty` from the number of
constructors (`get_tag_size` of `codegen.c`), `ctor_tag` (the index in the
`TE_DataCtorsByType` list), `field_offset` (sum of the sizes of the
preceding fields), `elem_offset esz sizes idx` (= `esz * flat_index`,
Fortran order: `flat_index [n1, n2, ..] [i1, i2, ..] = i1 + n1 (i2 + n2 ..)`;
note that `all_indices` of `CoreValue.thy` enumerates with the *last* index
fastest, so `elem_offset` is not a position in that list), `desc_size P d`
and `desc_dim_offset P k` for descriptors, and the payload offset of a
variant, which is `tag_size`. Monotonicity: `type_size_mono` (in `sz` and
`P`); bounds: `field_offset_bound`, `elem_offset_bound`,
`field_offset_disjoint`, `elem_offset_disjoint`, `desc_dim_offset_bound`.
The MiniC expressions `size_expr`, `field_offset_expr`, `elem_offset_expr`
(section 3.2) build the `uint64_t` arithmetic from a caller-supplied map
from type-variable names to expressions and fold ground types to literals
(`ME_PtrSize` stays symbolic).

### 2.4 Stack, heap, globals

All three live in the one `MMem`:

- *Stack.* Every declaration (`MS_DeclScalar`, `MS_DeclBuf`) and every
  parameter binding allocates a fresh block of undefined bytes (a parameter
  block holds the argument value). The state records the blocks of the
  current scope (`MS_Stack`); leaving a scope (`exec_scope`, or returning
  from `call_fun`) frees them. Pointers into them are then dangling, as in C
  after the lifetime of an automatic object ends. Loop bodies, `if`
  branches and blocks are scopes; a loop body is a fresh scope per
  iteration.
- *Heap.* Only extern models allocate and free heap blocks (the generated
  code never calls `malloc`); the model gives them the whole memory.
- *Globals.* `run_program` allocates one block per global, zero-filled
  (static storage is zero-initialised in C), before calling `main`. Globals
  are never freed.

`mem_alloc` never fails: the model assumes the C implementation can provide
every automatic object the program declares (assumption A6). Heap exhaustion
is modelled by the extern (section 6).

### 2.5 Undefined behaviour

`eval_expr` returns `None`, and the statement interpreter `Inl MErr_UB`, for
anything a C compiler may miscompile and for anything implementation-defined
that section 5 does not assume: out-of-range arithmetic (every arithmetic
operator computes the mathematical result and requires it to fit the operand
type, which is stricter than C for unsigned types), division or modulo by
zero, a modulo whose *quotient* does not fit the operand type (`INT_MIN %
-1`: the remainder would fit, but C11 6.5.5p6 leaves `a % b` undefined
when `a / b` is not representable, and the printer prints `CB_Mod` as `%`;
section 10), shift counts outside `[0, width)`, out-of-range integer conversions
(to signed *and* unsigned types; C would wrap for unsigned, but the generated
code never relies on it), reads or writes outside a live block, null
dereference, pointer arithmetic leaving `[0, size]` of a live block,
decoding a scalar from undefined bytes or pointer fragments, a zero-sized
buffer declaration, reading a buffer variable as a scalar, calling a
function that does not exist, falling off the end of a non-void function,
`break` outside a loop, a mismatch between an argument and its parameter
type, and an extern model returning `None` (its precondition failed). The
list is not complete: every other way of being ill-typed at run time is
undefined too (a value of the wrong type assigned, stored or returned, a
`return` with a value in a void function or without one in a non-void
one, the wrong number of arguments, an unbound variable, operands of
different integer types, an out-of-range literal), and so is an extern
function that has no model.

The model is deliberately *stricter* than C wherever that costs nothing:
everything MiniC defines, every conforming C implementation (under the
assumptions of section 5) defines in the same way, which is the direction
the unverified printer needs.

The one place where the model is *more permissive* than C is aliasing.
Memory is untyped bytes: a block has no declared type and no effective type
(C99 6.5p6), and `mem_load`/`mem_store` accept any scalar type at any
in-range offset of any live block. So MiniC defines, for example, storing an
`int32_t` into a `char[8]` buffer and loading it back, or storing an
`int32_t` into the first four bytes of a `uint64_t` scalar variable and then
reading the variable, both of which C99 6.5p7 (the "strict aliasing" rule)
forbids when done through a typed lvalue such as `*(int32_t *)p`. This is
sound only because of the printer obligation P1 of section 5.2: every access
through a pointer is printed as `memcpy`/`memmove`/`memset`, which are
character-type accesses and are permitted by 6.5p7 whatever the effective
type of the object; and the only typed accesses the printer emits are to
named scalar variables at their declared type (`ME_Var`, `MS_Assign`), which
the semantics also performs at the declared type (`MVar_Scalar ty`). The
generated code of section 3 never reads a location at a type other than the
one it was written at, but nothing in the semantics requires that, and the
justification is the printing convention, not the memory model.


## 3. The compilation scheme

### 3.1 Shape of the generator

One step, Core to MiniC, with no intermediate language. The generator is a
type-directed traversal in the style of `codegen.c`: lowering a Core term
produces a list of MiniC statements (declarations of temporaries and the
statements that fill them) and a *result expression*, which is the value for
a scalar-typed term and a `char *` pointer to the bytes for an
aggregate-typed term:

    lower_term :: CGEnv ⇒ CoreTerm ⇒ (MStmt list × MExpr) CG

`CGEnv` holds the Core typing context at the current point and the
representation of each Core variable in scope (section 3.5); `CG` is a
state-and-error monad whose state has a counter for fresh names and the set
of names in use. Every lowered term needs its Core type, which the
generator recomputes with `core_term_type` (the input is well-typed, so
this always succeeds).

Why no intermediate language: the two things an IL would buy are (a)
separating "flatten terms into statements with temporaries" from "lay out
values as bytes", and (b) a smaller simulation proof per pass. For this
pipeline (a) is not a real separation, because the lowering of every term
form is determined by the layout (a record literal *is* a sequence of
byte copies at offsets), and an ANF-style Core IL would still need a
semantics and a typing theorem of its own, plus a pass proof. The
simulation proof is organised by Core term form either way. The lemma
shape expected for terms is

    interp_term d fuel st tm = Inr v  ∧  state_rep R st mem ∧ tm lowers to (stmts, e)
      ⟹ ∃mem'. exec_stmts (stmts) from mem reaches mem' normally
             ∧ mem' extends mem (changes only fresh blocks)
             ∧ e evaluates in mem' to a value/pointer representing v

which is a one-level simulation with a frame condition, the same shape for
every form (`state_rep`, the relation between the two states, does not
exist yet: section 8). The decision is reversible: if the proof finds the
term cases too large, the lowering of terms to statements can be split off
without changing MiniC.

**As definitions (`codegen/CodeGenEnv.thy`, `CodeGenTerm.thy`,
`CodeGen.thy`).** `CGEnv` is a record of plain data: `CG_TyEnv`, the Core
typing context at the current point, threaded exactly as
`core_statement_type` and `core_term_type` thread it (the generator
re-types every subterm with `core_term_type (CG_TyEnv cg) NotGhost`, and
computes the context after a declaration with `core_statement_type` itself,
`env_after`, so it agrees with the typechecker by definition); `CG_Vars`,
the representation of every Core variable in scope (section 3.5; globals
included, locals shadow them); `CG_Ret`, how the enclosing function returns
(`RetKind`: `RK_Scalar cty`, `RK_Unit`, `RK_Buf`); and `CG_Fun`, the
function's name for error messages. The generator monad
`'a CG = CGState ⇒ CGError + 'a × CGState` has as state a counter and the
finite set `CS_Used` of every MiniC name in use in the current function.
Every failure is a value of the structured type `CGError`
(`CGE_MainMissing`, `CGE_MainWrongType`, `CGE_FunctionNamedMain`,
`CGE_DollarName`, `CGE_NameIsFunction`, `CGE_GlobalIsFunction`,
`CGE_DuplicateParam`, `CGE_ParamCount`, `CGE_GlobalHandle`, `CGE_Ghost`,
`CGE_Internal f msg`), which `cg_error_to_strings` in `CodeExport.thy`
turns into a message in the user's terms. The lowering functions are
`lower_term`, `lower_addr` and `lower_call` (mutually recursive,
`CodeGenTerm.thy`; `lower_addr` gives the address of a term: of the lvalue
for an lvalue, the place for a non-lvalue aggregate, and a fresh temporary
holding the value for a non-lvalue scalar, which is how a scalar is passed
to a parameter of type-variable type; for a term that is not an lvalue the
address is never inside the storage of a variable, see the note on `Let`
in the list below), `freeze_lvalue`,
`lower_stmt`/`lower_stmts`, `init_value`, `lower_globals`,
`lower_function`, `lower_functions` and `codegen_module` (`CodeGen.thy`).
None of them takes fuel: they terminate by a measure on the term or
statement (`lower_addr` calls `lower_term` on the same term, so the
recursion is not structural), and the only fuelled functions they use are
the size functions of section 2.3. The whole generator is exported to
Haskell through `CodeExport.thy`.

*Names.* MiniC names are unique per function, not per scope. Core allows a
nested scope to rebind a name of an outer one, and two sibling `Let`s of one
name in one scope (`test/cases/codegen/Let.b`), while a lazy reference
(section 3.5) declared in the outer scope must keep addressing the outer
variable after the inner one is declared; with unique names a lazy reference
can simply mention the MiniC name of its base. A Core local keeps its own
name if it is not yet in use in the function and otherwise becomes `x$n`
with the counter value `n` (`local_name`); temporaries are `hint$n`
(`fresh_name`: `arr$3`, `sc$7`, ...); the size parameter of `T` is `size$T`
and the return buffer `ret$`. The names of functions, globals, parameters
and type parameters are checked not to contain `$` (section 3.9); the names
of locals are not checked, and the generator does not rely on any of it:
every new name is tested against `CS_Used`, and a repetition is an internal
error, so the typing proof needs only "every name in scope is among those in
use" (`scope_ok`, section 8) and no lemma about the naming scheme.

### 3.2 Sizes, offsets and the static size bound

The size of a (ground or generic) Core type is a `uint64_t` MiniC
expression built as in `get_size_of_type` of `codegen.c`:

    size(bool) = size(u8) = size(i8) = 1, ..., size(u64) = 8
    size(extern type) = ME_PtrSize
    size(T) = ME_Var "size$T"         (type parameter T of the enclosing function)
    size({f1: T1, ...}) = size(T1) + ...
    size(D<args>) = tagsize(D) + max_i size(payload_i[args/params])
    size(T[n1, ..., nd]) = size(T) * n1 * ... * nd
    size(T[*, ...]) = size(T[, ...]) = ME_PtrSize + 8d

and the offset of a field is the sum of the sizes of the fields before it.
The size functions are fuelled, so they always terminate; datatype
acyclicity (a hypothesis of the theorems) is what makes the fuel
sufficient, so that the equation for a datatype holds (section 2.3).
When the type is ground the generator folds the expression to a literal,
except for `ME_PtrSize`, which stays symbolic (the printer prints
`sizeof(void*)`).

Sizes in a generic function are computed in `uint64_t` at run time from
the size parameters, and the generator emits the size expressions above
directly, with no run-time checks, exactly as `codegen.c` does. A Core run
does not care about sizes (a Core value has no size), so in principle a
Core program could instantiate a generic function at a type whose size
exceeds `2^64 - 1` bytes and run normally in Core while the `uint64_t`
arithmetic in C wraps. Such a program could not run on any real machine
(it would exhaust memory long before), so the theorems simply exclude it,
by a static hypothesis `core_module_sizeable` that an executable checker
establishes over the Core module:

1. **The call graph is acyclic.** Babylon has no recursion (the elaborator
   rejects self-recursive and mutually recursive declarations: `check_sccs`
   in `ElabModule.thy`), so every elaborated module satisfies this. The
   checker computes a topological order of the functions, callers before
   callees, and fails if there is none. No separate "no recursion"
   hypothesis is needed: it is part of this one.
2. **A bound per size parameter, computed top-down.** In that order, each
   function `f` gets an upper bound `B_f(T)` for every type parameter `T`:
   `main` has none; for every call site `f<ty1, ..., tym>` inside a function
   `g`, the bound `B_f(Ti)` is the maximum, over all call sites of `f` in
   the program, of `|tyi|` evaluated with `g`'s size parameters set to
   `g`'s bounds. Every size expression is built from sums, maxima and
   products by literal array dimensions of the size parameters, so it is
   monotone in them, and evaluating it at the bounds gives an upper bound
   on its value at every actual instantiation.
3. **Every size fits.** Every size and offset expression that the
   generator emits in the body of `f` (sections 3.3 to 3.6), evaluated at
   `B_f`, is below `2^64`, and so is the size of the type of every global
   (typedefs are expanded by the elaborator, so a tower of record typedefs
   is one type and is covered here).

This is an over-approximation (a function called as `f<big, small>` and
`f<small, big>` is bounded by `(big, big)` and could be rejected although
every actual instantiation fits), which only rejects contrived programs,
and it is linear in the size of the program; the exact alternative,
enumerating every instantiation reachable from `main`, can be exponential
in the call depth, like monomorphisation.

**The pointer size bound `P`.** `type_size` depends on the pointer size,
which is a parameter of the memory model (`enc_ptr_size enc`), so the
checker evaluates every size at a pointer size `P`, and the simulation
theorem is to take `enc_ptr_size enc ≤ P` as a hypothesis (section 8):
sizes are monotone in the pointer size (`type_size_mono`), so `P` bounds
every smaller pointer size, and the soundness lemmas below are stated for
every `P' ≤ P`. The checker and the lemmas take `P` as a variable; the
pipeline fixes it in one place, the constant `codegen_ptr_size_bound` (8)
next to the call of the checker in `run_compiler` (`CodeExport.thy`). This
is a hypothesis of the theorems about the target, not an assumption about
the C implementation (section 5.2).

**As definitions (`codegen/SizeBound.thy`).** `core_module_sizeable P m` is
the executable checker: `call_cycle` and `call_order` (Kosaraju SCCs of the
call graph, `fun_calls`; a cycle, or a call of a function that does not
exist, is the error `SE_CallCycle`), `compute_bounds` (the bounds `B_f`,
computed by `process_fun` in call order from the type arguments of every
call site, `term_calls`/`stmt_calls`), and
`check_fun_sizes`/`check_global_sizes`, which test `size_fits` (every
intermediate value of the size expression fits a `uint64_t`, including the
element count and the element size of a fixed array) for every type of a
function's body (`fun_types`: parameter and return types, the types of all
subterms, declared types, cast types, the type arguments of variant
constructors, the type arguments and instantiated return types of calls,
`term_types`/`stmt_types`) at the bounds, and for every global's type.
`datatypes_acyclic` (`codegen/DatatypeAcyclic.thy`: SCCs of the datatype
dependency graph, self-loops included) is checked first by `sizeable_check`,
with `SE_DatatypeCycle`; `SE_TooManyCtors` rejects a datatype with more than
`2^32` constructors (so that `dt_tags_fit` holds and the tag is one of the
three C types).

**Soundness, static part (proved):** if the checker accepts, then (a) for
every function `g`, every call site in `g` of `f` with type arguments
`tys`, and every assignment bounded by `B_g`, `type_size` of each `tyi` is
at most `B_f(Ti)` (`sizeable_call_bound`, by monotonicity); (b) every type
of `g`'s body fits under any assignment bounded by `B_g`
(`sizeable_fun_type_fits`); (c) the type of every global fits
(`sizeable_global_fits`); (d) `datatypes_acyclic` holds
(`sizeable_acyclic`), and every datatype has at most `2^32` constructors
(`sizeable_tags_fit`). "Fits" is `size_fits`, which is slightly more than
a size below `2^64`: every size the expression computes on the way must
be below `2^64` too (a fixed array with no elements has size 0 whatever
its element type, but the expression still computes the element size).

**Dynamic part (not proved; it belongs to the simulation proof):** "in
every state of a Core run from `main`, `IS_TyArgs` of the running function
`f` is bounded by `B_f`" is an induction over the interpreter whose only
interesting case is the call (`calleeTyArgs` in `interp_function_call`):
the callee's instantiation is the call site's syntactic type arguments
under the caller's instantiation, so (a) gives the bound. The simulation
proof performs that induction anyway and is to carry the bound as part of
its invariant (there is no "current function" in `InterpState`, so the
lemma cannot be stated without an invariant of that shape). With (b),
every type whose size the generated code computes then fits under the
actual assignment, and `size_expr_eval` (`SizeExpr.thy`) applies: for a
valid encoding, at its pointer size, if the type-variable expressions
evaluate to the assignment and `size_fits` holds, `size_expr` evaluates to
`type_size`, with no undefined step. The theorem of section 8 can thus
have a single conclusion, "corresponds", with no trap or abort anywhere.

*Rejected alternative:* run-time overflow guards on every size
computation, with `abort()` on overflow and a theorem concluding
"corresponds or aborts". They are local and cheap but add a statement form
and an error outcome to MiniC that nothing else needs, weaken the theorem,
and make the generated code differ from `codegen.c`. The only argument for
them would be polymorphic recursion, which Babylon does not have.

### 3.3 Terms

Notation: `⟦tm⟧ = (S, e)` means `tm` lowers to statements `S` and result
`e`; `|ty|` is the size expression of section 3.2; `tmp` is a fresh name;
`e : ty` means the C scalar type of a Core scalar type. "Place" means the
address of the bytes of an aggregate. For a scalar-typed term the result is
its value; for an aggregate-typed term the result is a place.

| Core term | Lowering |
| --- | --- |
| `LitBool b` | `ME_Int Unsigned 8 (0/1)` |
| `LitInt i` | `ME_Int s b i` with `(s, b) = get_type_for_int i` (the type Core gives the literal) |
| `LitArray ty [t1..tn]` | `MS_DeclBuf tmp (max 1 (n·|ty|))`; for each `tk`: `⟦tk⟧`, then store (scalar) or `MS_Copy` (aggregate) into `tmp + k·|ty|`; result `ME_AddrOf tmp` |
| `Var x` | by the representation of `x` (section 3.5): the value of a scalar variable, a load through a pointer, or a place |
| `Cast (iN/uN) t` | `ME_Cast (CTy_Int s b) ⟦t⟧` |
| `Cast (T[, ...]) t`, `t : T[n1, ..]` (fixed to descriptor) | declare a descriptor buffer `tmp` of size `ME_PtrSize + 8d`; `MS_Store CharPtr tmp ⟦t⟧`, or, if some `nk` is zero, `MS_Zero tmp ME_PtrSize` (the data pointer of a descriptor is null if and only if the array has no elements: `rep_val`, `RepVal.thy`; the null pointer is all-zero bytes, A3); store each `nk` as a `uint64_t` at `tmp + ptrsize + 8k`; result `ME_AddrOf tmp` |
| `Cast (T[n1, ..]) t`, `t : T[, ..]` (descriptor to fixed) | result `ME_Load CharPtr ⟦t⟧` (the data pointer), if every `nk` is non-zero. Core raises `RuntimeError` if the run-time sizes differ from the cast's, so no check is generated. If some `nk` is zero, the array has no elements and the data pointer is null, which is not a place (`MS_Copy` from or to the null pointer is undefined even for zero bytes, as `memmove` is in C; and the place may be passed on to a callee that knows the size only at run time, or to an extern function). A value of zero bytes can be at any valid address, so the result is then `⟦t⟧` itself, the address of the descriptor |
| `Cast` between dims of the same category | `⟦t⟧` |
| `Unop Negate/Complement/Not t` | `ME_Unop CU_Neg/CU_Compl/CU_Not ⟦t⟧` |
| `Binop op t1 t2`, arithmetic, bitwise, comparison | `ME_Binop ⟦t1⟧ ⟦t2⟧` (Core requires identical operand types; comparisons yield `uint8_t`) |
| `Binop ShiftLeft/ShiftRight` | `ME_Binop CB_Shl/CB_Shr`, Core semantics, printed as the idiom of section 5.3 |
| `Binop And/Or/Implies t1 t2` | `MS_DeclScalar tmp u8; tmp = ⟦t1⟧` (for `Implies`: `!⟦t1⟧`); `MS_If tmp [⟦t2⟧; tmp = e2] []` for `And`, `MS_If tmp [] [⟦t2⟧; tmp = e2]` for `Or`/`Implies`; result `ME_Var tmp`. The right operand's statements run only when needed, which is Core's short-circuit semantics |
| `Let x t1 t2` | `⟦t1⟧`; bind `x`: scalar: `MS_DeclScalar x ty; x = e1`; aggregate: `MS_DeclScalar x CharPtr; x = e1` (an alias of the place, no copy; see section 3.5); then `⟦t2⟧` |
| `FunctionCall f tys args` (pure) | section 3.4 |
| `VariantCtor C tys t` (type `D<..>`) | `MS_DeclBuf tmp |D<..>|`; `MS_Uninit tmp |D<..>|`; `MS_Store tagty tmp (index of C)`; `⟦t⟧` copied/stored at `tmp + tagsize`; result `ME_AddrOf tmp`. As in `codegen_variant`, the bytes after the payload hold no value. The `MS_Uninit` says so explicitly, and leaves it to the printer (section 11.2) whether those bytes are zeroed in C (which keeps gcc's `-Wuninitialized` quiet when the variant is later copied: section 11.4) or simply left alone (no `memset` per construction). The lowering is the same either way |
| `Record [(f1, t1) ..]` | `MS_DeclBuf tmp |rec|`; each field copied/stored at its offset |
| `RecordProj t f` | place `⟦t⟧ + offset(f)`; if the field is scalar, `ME_Load ty` of it |
| `VariantProj t C` | place `⟦t⟧ + tagsize`; load if scalar. Core raises `RuntimeError` if the constructor differs, so no check |
| `ArrayProj t [i1 .. id]`, fixed dims | place `⟦t⟧ + |T| · (i1 + n1·(i2 + ...))` in `uint64_t`; load if scalar. Core raises `RuntimeError` for an out-of-bounds index, so no bounds check; and in-bounds index arithmetic cannot overflow when the array fits in memory (section 4) |
| `ArrayProj t [..]`, descriptor | `data = ME_Load CharPtr ⟦t⟧`, dims `nk = ME_Load u64 (⟦t⟧ + ptrsize + 8k)`, then as above |
| `Match s arms` (flat patterns) | `⟦s⟧`; for a variant scrutinee `tag = ME_Load tagty ⟦s⟧`, for a bool/int scrutinee `tag = ⟦s⟧`; declare the result `tmp` (scalar or buffer of the arm type); an `MS_If` chain comparing `tag` with each arm's literal (constructor index, `0/1`, or integer), each arm `⟦body⟧` copied/stored into `tmp`; the *last* arm is the final `else`, unconditionally, whether it is a wildcard or not. Core picks the first arm whose literal matches and raises `RuntimeError` when none does, so when the last arm is reached in a normal Core run its literal is the one that matches, and the no-match case needs no code at all (`codegen.c`'s `switch` without `default` falls through in the same way). A match with no arms always raises in Core; it lowers to the declaration of `tmp` alone. Result `tmp` |
| `Sizeof t`, descriptor | 1-d: `ME_Load u64 (⟦t⟧ + ptrsize)`; d-d: a record temp filled with the d loads |
| `Sizeof t`, fixed | literals (a `uint64_t` literal, or a record temp of them) |
| `Default ty` | scalar: `ME_Int s b 0` or null; aggregate: `MS_DeclBuf tmp (max 1 |ty|); MS_Zero tmp |ty|`. Correct because the default value of every type is all-zero bytes: false, 0, null, records of defaults, the first constructor (tag 0) with the default payload, fixed arrays of defaults, empty allocatable arrays (null pointer, zero sizes). This is proved (`default_value_rep_zero`, section 4) |

The match compiler's output is handled by the `Match` row: it
emits `CoreTm_Match`/`CoreStmt_Match` whose scrutinees are
`CoreTm_Var`, `CoreTm_VariantProj` and `CoreTm_RecordProj` chains over the
variable `match@@n` that the elaborator bound in a `Let` (terms) or
`VarDecl` (statements), and whose patterns are flat. Projection chains
lower to pointer arithmetic with no copies, so re-evaluating the scrutinee
at each level of the tree is free. Pattern variables do not exist in Core:
the elaborator binds them with `Let`s (terms) or `VarDecl`s (statements) of
projections of `match@@n` inside the arm body, which are ordinary terms and
statements here.

Ghost constructs (`Quantifier`, `Allocated`, math types) cannot occur in a
ghost-free module and are not handled.

**As definitions (`lower_term` in `CodeGenTerm.thy`).** The table
is implemented row by row (`load_at`, `store_at`, `temp_for`,
`temp_store` and `temp_result` are the shared helpers: a scalar's result
is its value, an aggregate's its place), with these refinements:

- Buffer sizes are `buf_size |ty|`, which is `|ty|` itself when the size
  expression is syntactically positive (`expr_positive`: every literal but
  `0`, every descriptor size, products and sums of such) and `max 1 |ty|`
  otherwise, so that constant sizes print as constants rather than as
  VLAs (gcc 13 at `-O2` reports a spurious dangling pointer for a VLA
  descriptor temporary passed to an inlined function).
- The element address of an `ArrayProj` is `elem_addr`, built with
  `elem_offset_raw`: the raw `uint64_t` arithmetic, without the literal
  folding of `elem_offset_expr`, because an out-of-bounds literal
  index (a `RuntimeError` in Core, on a path a normal run never takes)
  folded to a literal could exceed `uint64_t`, which `program_wf` forbids,
  whereas unfolded it is merely arithmetic that is never executed.
- The short-circuit operators create their `uint8_t` temporary before the
  right operand is lowered, so that the generator's state follows the
  order of the statements (the typing proof threads the state).
- A `Let` of a scalar binds `VR_Scalar x cty`, of an aggregate `VR_Ptr x`
  (the place; section 3.5).
- The result of a `Let`, when its address is wanted (`lower_addr`), is
  copied into a fresh temporary, whether it is a scalar or an aggregate
  (`temp_store`). The place that `lower_term` gives for an aggregate `Let`
  is the place of its body, which may be a variable, and
  `f(a, let n = 1 in a)` with a `ref` first parameter would otherwise pass
  the address of `a` twice: Core's aliasing check accepts the call, because
  the second argument is not an lvalue, and the callee's write through the
  first would show through the second (`test/cases/codegen/NonLvalueArg.b`).
  Every other form that is not an lvalue already has storage of its own (a
  literal's, constructor's or `Match` result's temporary, a return buffer),
  and a projection or cast of such a term stays inside it. The copy is made
  for every aggregate `Let`, also where sharing would be harmless, such as
  `(let n = 1 in a).x`.
- A pure call of a `void` function used as a term of the unit type gets a
  one-byte dummy buffer as its place.
- The arms of a `Match` are each an `MS_Block` (or the branch of an
  `MS_If`), built by `if_chain`: the last arm is unconditional and a
  wildcard arm ends the chain. `match_tag` holds the tag (loaded from the
  place of a variant scrutinee) or the value of a bool/integer scrutinee
  in a fresh variable; `arm_cond` is the comparison of each arm.
- A `Default` of an extern type (a null pointer) is a fresh `void *`
  variable zeroed with `MS_Zero` (A3: the null pointer is all-zero bytes);
  of an integer type the literal `0`; of an aggregate a zeroed buffer.
- `Quantifier` and `Allocated` are the error `CGE_Ghost`.

### 3.4 Calls, size passing, `ref` arguments

A Core function `f<T1..Tm>(a1: ty1 [ref], ..., an: tyn [ref]): rty` becomes
the MiniC function

    [ret$ : char*]           if rty is an aggregate other than the unit type {}
    size$T1 .. size$Tm : u64
    a1 .. an : CTy            scalar by-value parameter: its C scalar type;
                              aggregate by-value parameter, or ref: char*
    returning: rty's scalar type; void for aggregates and for the unit type

which matches "Calling C Functions from Babylon" in `docs/c-interface.md`
(ghost arguments have been erased). The unit type `{}` (the return type the
elaborator gives a procedure, with an implicit `return {}` at the end of the
body) is treated as `void`: no return buffer and `return;`. Core cannot
distinguish a procedure from a function declared `: {}`, so both must get
the same prototype; `codegen.c` does the same.
(`test/cases/codegen/UnitReturn.b` exercises this, including an extern.)

A call `f<ty1..tym>(e1..en)` lowers to:

1. if `rty` is a non-unit aggregate, `MS_DeclBuf ret (max 1 |rty|)`;
2. for each argument: a scalar by-value argument is `⟦ei⟧`; an aggregate
   by-value argument is the place `⟦ei⟧` (no copy, as in `codegen.c`); a
   `ref` argument is the address of the lvalue `ei` (section 3.5);
3. `MS_Call x f (ret?, |ty1|, ..., |tym|, args)` where `x` is a fresh
   scalar for a scalar result, none otherwise;
4. result: `ME_Var x`, or `ME_AddrOf ret`, or nothing for unit.

Core evaluates all arguments (as lvalues and rvalues) before the call and
the generated code does the same; argument expressions are pure, so the
order does not matter. Generic functions receive one `uint64_t` size per
type parameter and compute every size and offset from them (section 3.2);
there is no monomorphisation.

**Aliasing.** Core binds a `ref` parameter to an address and a *path*
(`IS_Refs`) that is re-resolved on every access, and a by-value parameter
to a *copy* of the argument. MiniC passes pointers in both cases. The two
agree only if no `ref` argument overlaps another argument of the same
call: if `f(ref a[0], ref a)` reallocated `a` through its second parameter
and then wrote through its first, Core would write into the new array
while C writes into freed memory; if `f(x, ref x)` wrote through its
second parameter and then read its first, Core would see the old copy and
C the new value. Babylon's verifier rejects such calls (`verify_aliasing`
in `src/verifier_terms.c`: for every pair of arguments of which at least
one is `ref`, the two lvalue chains must not overlap, with array indices
compared by the SMT solver). Core makes the same condition part of its
semantics: such a call is a `RuntimeError`. So the condition is part of
"the Core run reaches a normal result", the simulation theorem of section
8 needs no hypothesis about aliasing, and the disjointness of the `ref`
regions that `extern_rep` asks for (section 6.2) follows from the run.
(Rejected: a hypothesis stated over an instrumented or trace-producing
interpreter, which is heavier.)

The check is in `interp_function_call` (`CoreInterp.thy`; its lemmas are
in `CoreInterpLemmas.thy`). The call binds the arguments (`fold
process_one_arg`) and then evaluates `call_args_alias (IF_Args f)
(map_args (interp_lvalue d fuel False) state (IF_Args f) argTms)`, before
the contract checks and the body (`map_args` evaluates each argument in
the mode of its parameter, see `arg_state`):

- `interp_lvalue d fuel writable state tm` is the interpreter's lvalue
  resolver, one of the mutually recursive functions
  (`interp_writable_lvalue` abbreviates `interp_lvalue d fuel True`). The
  mode `writable` decides whether a read-only base variable (in
  `IS_ConstLocals`) is a `TypeError` (`True`: ref declarations,
  assignments, swaps and the `ref` arguments of a call) or accepted
  (`False`: the aliasing check, since a by-value argument may be a const
  local that a `ref` argument aliases). In either mode a global is
  `TypeError` to this resolver: globals live in `IS_Globals`, not in the
  store, so they have no address. This loses nothing. A `ref` *argument*
  cannot target a global (it must be writable); a `ref` *declaration* whose
  base is a global does not go through `interp_lvalue` at all but copies
  the value into a const local (section 3.5), so no `IS_Refs` entry ever
  points at a global; and a by-value argument that names a global is
  immutable, so it cannot be aliased by anything a callee can write. Any
  term outside `lvalue_shape` is likewise `TypeError` and takes no part in
  the check. The index terms are evaluated by `interp_term_list` at the
  fuel of the enclosing level.
- `lvalues_alias`: same address and, with `LVPath_ArrayCast` steps removed
  (`strip_casts`), one path a prefix of the other (`path_prefix`); the
  index lists of `LVPath_ArrayProj` steps are compared as values, where the
  verifier compares them symbolically.
- `args_alias args lvs`: some pair `i ≠ j` of arguments with at least one
  bound `Ref` has aliasing resolutions (`pair_alias`, `res_alias`).
- `call_args_alias args lvs`, on the list of resolutions: `Some
  InsufficientFuel` if any resolution ran out of fuel (keeps the result
  monotone in the fuel), `Some RuntimeError` if `args_alias`, else `None`;
  the call returns `Inl err` on `Some err`.

It applies to every call (extern functions included) and every pair of
arguments, ghost calls and ghost arguments included, as the verifier does.
A call that succeeds passed the check
(`interp_function_call_Inr_no_alias`), and the check fails only with
`InsufficientFuel` or `RuntimeError` (`call_args_alias_Some_sound`).

What the check guarantees, and all that the simulation needs for a
Core-to-Core call, is that a `ref` argument's bytes are disjoint from those
of every other argument: a by-value argument that is an lvalue (a const
local, a cast of an lvalue, ...) may share bytes with another by-value
argument or with a local of the caller, since neither side writes them
during the call. A by-value argument that is not an lvalue shares nothing
with the caller's variables: its place is storage of its own (`lower_addr`,
section 3.3), and its value is not allocated, so it reaches none of the
caller's heap blocks. The second half is the statement I1 of section 4,
which follows from the place/value rules (section 10) and is expected to
hold but is not yet proved.

**Passes must keep lvalues.** The check looks only at arguments that are
lvalues, so no pass between the elaborator and the generator may turn an
argument that is not an lvalue into an lvalue, or the reverse:
`f(ref a, match x { case _ => a })` is accepted (the match term is not an
lvalue), and compiling the match to its bare arm would give `f(ref a, a)`,
which the check rejects. The match compiler therefore never compiles a
match term to a bare arm: a tree with a single leaf is wrapped in a match
with one wildcard arm, as it is for statements (`compile_match_term` in
`MatchCompilePass.thy`; a compiled match is always a match,
`compile_match_term_is_Match`). The generator lowers that match like any
flat match. The two Core-to-Core simulations carry the check across with
`interp_lvalue_rel` (`CoreInterpLvalueRel`): for a transformation of state
and term that keeps the shape of lvalues, turns non-lvalues into
non-lvalues and relates the addresses of locals, an argument that
evaluates as an rvalue in both states resolves to no lvalue in both, or to
lvalues with the same path and related addresses.

**As definitions (`lower_call` in `CodeGenTerm.thy`;
`fun_params`, `param_rep`, `lower_function` in `CodeGen.thy`).** The kind
of every parameter and of the result is decided by the *declared* types of
the callee's signature, as the C prototype is: `param_by_ptr ty vor` holds
for a `ref` and for any declared type that is not a scalar, a type variable
included (`param_cty` is then `char *`); `ret_kind` of the declared return
type is `RK_Scalar cty`, `RK_Unit` for `{}`, or `RK_Buf`. Hence a scalar
argument passed to a parameter of type-variable type is materialised in a
temporary and its address passed (`lower_addr`), and the result of a call
whose declared return type is a type variable instantiated at a scalar is
loaded from the return buffer (`call_result_expr`, applied by the caller
to the `CallRes` of `lower_call`: `CR_Scalar e`, `CR_Place p` or
`CR_Unit`). The parameter list is `fun_params cf info`: `ret$` if
`RK_Buf`, then `size$T` for every type parameter, then the Core parameter
names with their `param_cty`; the size arguments of a call are `size_of`
of the type arguments over the caller's `size$T` variables. A parameter
whose name is already in use (a function name, a global name, or a
repeated parameter) is rejected by `check_fun_names` (section 3.9). An
extern function (`CF_Body = None`) gets the same prototype with
`MF_Extern = Some cname` (section 3.9) and no body. The relation
`extern_rep` classifies by the instantiated type instead, which is a known
defect (risk 19).

### 3.5 Variables, `ref` locals, lazy references

The generator's environment records, for each Core variable in scope, how
it is represented:

| Core binding | MiniC representation | Reading `x` | Address of `x` |
| --- | --- | --- | --- |
| mutable local (`VarDecl Var`, `VarDeclCall`) of scalar type | `MS_DeclScalar x ty` | `ME_Var x` | `ME_AddrOf x` |
| mutable local of aggregate type | `MS_DeclBuf x (max 1 |ty|)` | place `ME_AddrOf x` | `ME_AddrOf x` |
| by-value parameter of scalar type | scalar parameter | `ME_Var x` | `ME_AddrOf x` |
| by-value parameter of aggregate type | `char *` parameter | place `ME_Var x` | `ME_Var x` |
| `Let`-bound of scalar type | `MS_DeclScalar x ty` | `ME_Var x` | `ME_AddrOf x` |
| `Let`-bound of aggregate type | `MS_DeclScalar x CharPtr` holding the place of the rhs | place `ME_Var x` | `ME_Var x` |
| `ref` parameter (any type) | `char *` parameter | `ME_Load ty (ME_Var x)` if scalar, else place `ME_Var x` | `ME_Var x` |
| `ref` local, not lazy | `MS_DeclScalar x CharPtr` = address of the lvalue at declaration | as a `ref` parameter | `ME_Var x` |
| `ref` local, lazy | no MiniC variable; the generator remembers the lvalue term with its array indices frozen into fresh `uint64_t` locals | the address is recomputed from the base variable and the frozen indices at every use | ditto |
| global constant | global variable (section 3.7) | `ME_Var g` / place `ME_AddrOf g` | `ME_AddrOf g` |
| type parameter `T` | `uint64_t` parameter `size$T` | | |

*Lazy references* (`needs_lazy_ref` in `codegen.c`): the address of an
element of an allocatable array is only valid until the array is
reallocated (freed and allocated again through a `ref` to the array). Core
re-resolves the path at every access, so a Core `ref r = a[i]` followed by
a reallocation of `a` and a use of `r` accesses element `i` of the *new*
array (or raises `RuntimeError` if `i` is now out of range). To match, a
`ref` local whose lvalue passes through an allocatable-array projection
(`a[i]`, `a[i].f`, `r[i]` for a `ref` parameter `r` of allocatable type,
...) is not represented by a pointer but by the lvalue term itself, with
each index expression evaluated once, at the declaration, into a fresh
`uint64_t` local (Core evaluates the indices once too: `interp_writable_lvalue`
stores the index *values* in the path). Every use re-emits the address
computation. A `ref` parameter is never lazy: the callee cannot reach the
array the pointer points into except through its own `ref` parameters,
which the aliasing check makes disjoint, so the pointer stays valid
for the whole call.

Refs through a variant payload (`ref r = v.C`) or through an array cast
are stable pointers: the bytes do not move. If the variant is re-tagged
during `r`'s lifetime, Core raises `RuntimeError` on the next use, so no
correspondence is required; if it is overwritten with the same constructor,
both sides read the new payload.

*A `ref` local is valid where it is declared.* The non-lazy lowering
computes the address at the declaration (`lower_addr`), and pointer
arithmetic that leaves the block is undefined in MiniC (`ptr_add`, section
2.5) even if the pointer is never used. So Core must not accept a
declaration whose path does not resolve. `interp_lvalue` alone does not say
so: it evaluates the indices but does not look at the value the path leads
into, so `ref r = a[20]` resolves for an `a` of ten elements. The `VarDecl
Ref` equation of `interp_statement` therefore evaluates the term as an
rvalue as well (`interp_term`, in the same state and mode) and requires
that to succeed; the value is not used, and the term stays in a place
position (no `value_position` check, so a `ref` to an allocated element is
legal). An out-of-bounds index, a projection of the wrong constructor or
an array cast to the wrong size is thus a `RuntimeError` at the
declaration, whether or not the reference is used later. This is the rule
a `ref` *argument* already had (`process_one_arg` requires both results,
section 3.4), and a `ref` to a read-only base had it too, because that
branch copies the value. It holds for a lazy reference as well, although
the lazy lowering computes no address at the declaration. The check is
about the declaration only: a reference can still stop resolving later
(the variant is re-tagged, or the array is reallocated to a smaller
size), and that is an error at the next use, as described above.

*A `ref` to a read-only base* (a const local or a global): Core copies the
value (`bind_const_local`) instead of aliasing. The generated code aliases
(a pointer into the base). The two agree because neither the base nor the
new variable can be written while the latter is live. The same holds for a
`Let`-bound aggregate (the `Let` body is a pure term) and for a by-value
aggregate parameter (the caller is suspended; by the aliasing check the
callee's `ref` parameters do not overlap it). Section 4 says how the
representation relation accommodates this sharing.

**As definitions (`CodeGenEnv.thy`, `CodeGenTerm.thy`,
`CodeGen.thy`).** `VarRep` has one constructor per kind of row of the
table: `VR_Scalar x cty` (a scalar MiniC variable holding the value:
mutable scalar locals, scalar parameters, scalar `Let`s, scalar globals),
`VR_Buf x` (a buffer holding the bytes: mutable aggregate locals,
aggregate globals), `VR_Ptr x` (a `char *` holding the address: aggregate
by-value parameters, aggregate `Let`s, `ref` parameters, non-lazy `ref`
locals) and `VR_Lazy ll`. A lazy reference is not a Core term but a syntax
tree `LazyLv` (`LL_Base rep ty`, `LL_Field ll f ty`, `LL_Payload ll c ty`,
`LL_Index ll vs ty` with the frozen index variables `vs`, `LL_Cast ll ty`),
each node annotated with the Core type of the sub-lvalue it denotes, so
that offsets are computed without re-typing, and whose base carries the
base variable's *representation* rather than its Core name (which a nested
scope could shadow; the MiniC name is unique, section 3.1). `needs_lazy`
is `needs_lazy_ref` of `codegen.c`: the lvalue passes through an
`ArrayProj` of a type with an allocatable dimension (`has_alloc_dim`) or
through a variable that is itself lazy. `freeze_lvalue` evaluates each
index once into a fresh `uint64_t` local `idx$n` and builds the `LazyLv`;
`lazy_addr` recomputes the address at every use (through the descriptor
for an allocatable array, which may have been reallocated since).
`read_rep` and `addr_rep` read or address a variable through its
representation; `rep_addr` is the address of a non-lazy one. The
representation of a global is `global_rep` (section 3.7), of a parameter
`param_rep`.

### 3.6 Statements

| Core statement | Lowering |
| --- | --- |
| `VarDecl NotGhost x Var ty t` | declare `x` as in section 3.5; `⟦t⟧`; `MS_Assign x e` (scalar) or `MS_Copy (ME_AddrOf x) e |ty|` (aggregate) |
| `VarDeclCall x ty cast f tys args` | declare `x`; the call of section 3.4; apply the cast (an integer cast of the scalar result, or an array cast of the result place as in section 3.3); copy/assign into `x` |
| `VarDecl NotGhost r Ref ty lv` | section 3.5: either `MS_DeclScalar r CharPtr; r = address(lv)`, or (lazy) freeze the indices of `lv` into fresh locals and record the term |
| `Assign NotGhost lv t` | `ty` is the type of `lv`; `⟦t⟧`; `a = address(lv)`; `MS_Store ty a e` (scalar) or `MS_Copy a e |ty|` (aggregate; `memmove`, since `lv` and `t` may overlap, e.g. `x := x`). The right-hand side is in a value position, where Core makes an allocated value a `RuntimeError` (`value_position`, section 10), so the byte copy never duplicates ownership of a heap block |
| `AssignCall lv cast f tys args` | the call of section 3.4 (a completed `MS_Call` statement, its result in a fresh variable or in the return buffer); the cast; and only then `a = address(lv)` and the store/copy, exactly as for `Assign`. So the lhs is resolved *after* the call, in the state the call leaves: this is Core's order (rhs first, as the verifier assumes; section 10), and it also covers a call that reallocates an array the lvalue goes through |
| `Swap NotGhost lv1 lv2` | `p1 = address(lv1); p2 = address(lv2)`, each in a fresh `char *` variable; `MS_DeclBuf/DeclScalar tmp`; `tmp := *p1; *p1 := *p2; *p2 := tmp` as three copies/stores through the two pointers. So both lvalues are resolved in the state *before* the swap, as Core resolves them (section 10): the address expression of one may read what the other holds (`swap i, a[i]`), and must not be evaluated again after a store. The lvalues are of the same type and either identical or disjoint. Ownership of allocated values moves with the bytes |
| `Return t` | scalar: `⟦t⟧; MS_Return (Some e)`; unit: `MS_Return None`; aggregate: `⟦t⟧; MS_Copy (ME_Var ret$) e |rty|; MS_Return None`. (`call_body` applies `value_position` to the returned value, so returning an allocated value to executable code is a `RuntimeError`) |
| `While NotGhost c [] None body` | `MS_Loop (⟦c⟧ @ [MS_If (ME_Unop CU_Not e) [MS_Break] []] @ ⟦body⟧)` |
| `Match NotGhost s arms` | as the term form, with each arm's statements in an `MS_Block` (a fresh scope, as `interp_statement` runs it) and no result temporary |
| `Block body` | `MS_Block ⟦body⟧` |

Statements that a ghost-free module cannot contain (`Fix`, `Obtain`, `Use`,
`Assert`, `Assume`, `ShowHide`, ghost-flagged statements, invariants,
decreases terms) are not handled.

Function bodies: the statements of the body, with sizes and offsets as
inline expressions over the size parameters (section 3.2). Core's
`call_body` raises `RuntimeError` if the body falls off the end without
`return`, so the generated body need not end with one.

**As definitions (`lower_stmt`/`lower_stmts` in `CodeGen.thy`).** As the
table. The context after a `VarDecl` or
`VarDeclCall` is `env_after`, the typechecker's own `core_statement_type`;
`decl_local`/`init_local` declare (with `local_name`) and initialise a
local; `lower_store` stores through a Core lvalue; `cast_call_res` applies
the optional cast of a `VarDeclCall`/`AssignCall` to the `CallRes` and
`call_store` stores it (nothing for a `void` result; a result that comes
back through the buffer at a scalar instantiated type is loaded first).
`AssignCall` is `lower_call`, `cast_call_res` and then `call_store` with
`lower_store` on the left-hand side itself, so every statement the lvalue
needs (index evaluations, loads through references and descriptors) comes
after the `MS_Call`; nothing of the left-hand side is evaluated before the
call. (`freeze_lvalue` is used for lazy `ref` locals only.) `Swap` binds
the address of each operand, right after the statements `lower_addr` gives
for it, to a fresh pointer variable `addr$n` (`bind_addr`), and exchanges
through the two pointers with a `swap$n` temporary; the address
expressions themselves occur once each. `Return` follows
`CG_Ret`; `return {}` is a bare `MS_Return None`, any other unit-typed
term is still lowered (for its temporaries) before it. `While`, `Block`
and the arms of a `Match` lower their bodies in `cg_nested cg` (the
proof-top-level flag cleared, as the typechecker does; nothing else
changes), each arm in an `MS_Block` by `if_chain`. The ghost statement
forms and the ghost-flagged forms are the error `CGE_Ghost`.

### 3.7 Global constants

`CM_GlobalVars` maps each global to a `CoreValue`; its type is in
`TE_GlobalVars` of the type environment. Each global `g` becomes a MiniC
global (`MG_Scalar ty` or `MG_Buf |ty|`), which C zero-initialises, and the
generated `main` begins with statements that store its value:

- scalars: an `MS_Store` of the literal at the address of `g`;
- records, variants, fixed arrays: stores of the scalar leaves at their
  offsets (variant tag included; unused payload bytes stay zero);
- a `CV_Array` at an allocatable or incomplete array type (a hoisted string
  literal `Mod.str@@n` has the fixed type `u8[N]`, but a constant declared
  at type `u8[]` has an incomplete type and the same kind of value): the
  element data goes into a separate global buffer `g$data$k` (one per
  occurrence, initialised like a fixed array), and the descriptor part of
  `g` is filled with `MS_Store CharPtr (ME_AddrOf g$data$k)` and the sizes.
  The pointer is an address of a global, which is why these constants
  cannot be byte literals; if the array has no elements (some size is
  zero) no data buffer is made and the pointer stays null;
- `CV_Extern _ _ 0` is null; a non-zero handle cannot occur in a
  compile-time value (the generator rejects it);
- `CV_Int`/`CV_Real` cannot occur (ghost-free).

Storing a literal is not a copy of an allocated value, so no ownership
question arises; the data buffers are static and never freed (a constant of
allocatable type with a non-empty value would be an "allocated" constant,
which Babylon's verifier rejects; the design handles it anyway).

Constants are initialised at program start rather than by the lazily
initialised accessor functions of `docs/c-interface.md` ("Accessing Babylon
Constants from C"). Reasons: the output is one `.c` file and no external C
code reads Babylon constants, so the accessor convention buys nothing; a
plain global with static initialisation in `main` is one statement form
(`MS_Store`) the generator already has, needs no `static` locals or
function-level laziness in MiniC, and its correctness is to be an ordinary
"stores establish the representation" lemma (not proved yet; `globals_rep`
of section 4 is what it has to establish). Static initialiser lists
(`= {10, 0, 0, 0}`) are out, since they would fix the byte order. The cost
is that a C program that calls into the generated code without going
through its `main` sees zeroed constants; such programs are not supported.

**As definitions (`CodeGen.thy`).** `global_decl env ty` is `MG_Scalar cty`
or `MG_Buf (buf_size |ty|)`; `global_rep` is the corresponding `VarRep` and
`global_reps` the initial `CG_Vars` of every function body. `init_value env
g ty v base` yields the stores for the value `v` at the address `base`
(leaves at their offsets, `elem_offset_expr` with literal indices for array
elements) and the extra data-buffer globals, named `g$data$n` by
`fresh_name` from the module-level state, so that they are distinct from
every function, global and other data buffer; `lower_globals` runs it for
every entry of `CM_GlobalVars` in name order with `base = ME_AddrOf g`. Two
checks beyond the scheme: the instantiated payload type of a variant value,
and the element type and element count of a descriptor-array value, must fit
(`size_fits` at the zero assignment), because the offsets and the data
buffer's size are literals, which `program_wf` requires to fit `uint64_t`.
On `core_module_sizeable` input they are expected always to pass, which is
not proved; the checks exist so that the typing theorem needs no hypothesis
about global *values*. A non-null extern handle is `CGE_GlobalHandle`; a
math value is an internal error.

### 3.8 The generated `main`

    int main(void) { <global initialisation>; <Core main>(); return 0; }

that is, an `MFun` named `main` with `MF_Ret = Some CTy_I32` whose body is
the stores of section 3.7, then `MS_Call None "<Mod>.main" []`, then
`MS_Return (Some 0)`. The name of the Core main function is a parameter of
the generator (the driver knows the root module). The Core main is a
procedure (`{}` return, no parameters, no type parameters); the generator
checks this. `run_program` in the semantics mirrors the C start-up: allocate
the globals zero-filled, call `main`, return its `int`.

**As definitions (`CodeGen.thy`).** `main_fun mainName init`
is the `MFun` above; `check_main` requires `mainName` to be in
`CM_Functions` and `TE_Functions` with no type parameters, no parameters
and return type `{}`, else `CGE_MainMissing` or `CGE_MainWrongType` (this
rejects `test/cases/typechecker/MissingMain.b` and `MainWrongType.b`, as
`bab compile` does). The Core name of the root module's `main` is
`main:Root.main`: the loader puts the modules into a package named `main`
(`run_compiler` in `CodeExport.thy`).

### 3.9 Extern functions and their C names

An extern Core function (`CF_Body = None`) becomes an `MFun` with
`MF_Extern = Some cname` and no body; its parameter list is computed as in
section 3.4, so its prototype (section 11.2) is the one
`docs/c-interface.md` prescribes, and the existing implementations
(`packages/coretypes/src/Array.c`, `Test.c`) work unchanged. Calls to it
are ordinary `MS_Call`s; the interpreter dispatches on `MF_Extern` to the
model (section 6).

How `cname` reaches the generator: the elaborator sees `DF_ExternName` but
drops it, and nothing in Core records it. The route is a *side map*, not a
Core change (`codegen/ExternNames.thy`). `extern_name_map mods` is a
function over the parsed and renamed `BabModule list` (the input of
`elab_program`): for every `DF_Extern` function declaration in each
module's interface and implementation it has the entry `(DF_Name df,
cname)`, with `cname = DF_ExternName df` if given and the unqualified name
otherwise (`unqualify`, as `get_extern_name` in `codegen.c`). The renamer
(`front_end/BabRenamer.thy`) has already replaced `DF_Name` by the
qualified name `Mod.name`, which is exactly the key `elab_function_decl`
(`ElabDecl.thy`) uses for `TE_Functions` and `CM_Functions`, so the map
agrees with the elaborator's naming without touching the elaborator or any
of its theorems (the string hoisting that `elab_program` applies first
does not rename functions). `run_compiler` passes `extern_name_map
babModules` to `codegen_module`, which uses the entry of each `CF_Body =
None` function and falls back to `unqualified f` if there is none. This
keeps `CoreModule`, `InterpFun`, the linker and all their proofs
untouched, which is right because the C name is irrelevant to every
theorem (only the unverified printer consumes it). The rejected
alternative, a field `CF_ExternName :: string option` on `CoreFunction`,
is more robust against the map and the module going out of sync but
touches every construction site of `CoreFunction` in the elaborator and
linker. Explicit C names are validated: `invalid_extern_names` lists the
declarations whose explicit C name is not a C identifier (non-empty; a
letter, then letters, digits and `_`; `is_valid_extern_name`, as in
`src/typechecker.c`), and `run_compiler` reports them before elaboration,
which rejects `test/cases/typechecker/ExternName.b`.

*The checks on the generator's input, as definitions (`CodeGen.thy`).*
`check_module_names`: no function or global is named `main`
(`CGE_FunctionNamedMain`), no function or global name contains `$`
(`CGE_DollarName`), no global has the name of a function
(`CGE_GlobalIsFunction`); function names are distinct because
`CM_Functions` is a map. Per function, `check_fun_names`: the parameter
names and the signature have the same length (`CGE_ParamCount`), the
parameter names are distinct (`CGE_DuplicateParam`), no parameter or type
parameter name contains `$` (`CGE_DollarName`), no parameter has the name
of a function (`CGE_NameIsFunction`), and every MiniC parameter name
(`ret$`, the `size$T`, the parameters) is reserved against the names in
use, which are the functions, the globals with their data buffers, and
`main`: a Core parameter named like one of those is therefore rejected (as
`CGE_Internal`: elaborator output never has a parameter named like a
global, since globals are qualified `Mod.name`). The second check runs
when each function is lowered, the first before anything is. Locals need
no check, since `local_name` renames one that clashes (section 3.1).

**Name clashes.** C has one namespace for functions
and objects, and the generated file contains three kinds of identifier:
mangled MiniC function and global names, mangled parameter and local names,
and the C names of externs, printed verbatim. The typing judgement requires
every variable name to differ from every MiniC function name (section 1.2).
Nothing in well-typed Core guarantees that: the elaborator's function names
are qualified (`Mod.name`, with a dot no variable name has), but that is a
property of the elaborator's output, not of Core, so the generator cannot
rely on it in a theorem about arbitrary well-typed Core. And the C name of
an extern is chosen by the programmer, so nothing at all keeps it apart
from the generator's names.

The principle for this and for every similar gap between pipeline stages:
no unchecked hypothesis. Where a property of stage N's output is needed by
stage N+1 and is an invariant of stage N, it is proved. Where it is not
(it depends on what the user wrote), an executable check between the two
stages fails the compilation with a message that explains the problem in
the user's terms (which function, which variable, which C name; Core has
no source locations yet, so no line numbers), and the theorem about stage
N+1 is stated for the case where the check passed. The checks are inside
the executable code, so the correctness theorems acquire no hypotheses
from them: the generator is a partial function, and the theorems say what
holds of its output when it produces one. Concretely:

- *On its input*, the generator makes the checks listed above: no global
  and no parameter has the name of a function, no function or global is
  named `main`,
  and the names of functions, globals, parameters and type parameters
  contain no `$`, which the generator's own names contain. (Function names
  are distinct because `CM_Functions` is a map; a local that clashes is
  renamed.) Each failure is a structured error that the driver turns into
  a message. For elaborator output these checks cannot fail (qualified
  function names, no `$` in Babylon identifiers). That is not proved, and
  the run-time check stands in for the proof.
- *After generating, before printing*, `extern_clashes` (`MiniCPrint.thy`)
  checks the MiniC program against the extern C names, which only the
  printer consumes and which must be compared *after mangling* (a local `z`
  prints as `zz`; it clashes with an extern named `zz`, not with one named
  `z`): no global variable and no non-extern function may have a mangled
  name equal to an extern's C name (both would be declared at file scope),
  and at a call of an extern, no variable in scope (parameter or local)
  may have a mangled name equal to the C name being called (the variable
  would hide the function and C rejects the call). A variable that merely
  shares an extern's C name, with no call of that extern in its scope,
  hides it harmlessly and is allowed. Two externs with the same C name are
  not checked: C accepts the repeated prototype when the types agree and
  the C compiler reports it when they do not. The result is a list of
  `MExternClash` values (`EC_Global`, `EC_Function`, `EC_Local`), each
  naming the function, variable and C name involved, with
  `extern_clash_message` for the driver; an empty list means the program
  may be printed. The driver runs the check on every program it is about
  to print, generated or hand-written (section 11.1); the two examples
  pass it by `eval`.

The extern C names are deliberately not among the `fun_names` of the
typing judgement. That would compare them with *unmangled* MiniC names,
which is the wrong comparison (it would reject a local `z` against an
extern `z`, which prints fine, and accept a local `z` against an extern
`zz`, which does not), and it would put a printer concern into the
judgement. The judgement is only about the MiniC namespace, and mangling
stays in `MiniCPrint.thy`.


## 4. The representation relation

Defined in `codegen/RepVal.thy` (the relation, scalars, reachable blocks,
the frame lemma), `codegen/RepValPath.thy` (paths and updates) and
`codegen/RepValDefault.thy` (default values); the store-level part is in
`codegen/StateRep.thy`. The relation is parametrised by the type
environment (datatype tables), an encoding, and a *handle map*
`hmap :: nat ⇒ MPtr` giving the MiniC pointer value of each Core extern
handle (section 6); `hmap 0 = MP_Null` and injectivity are hypotheses of
the theorems that need them, not of the relation. Sizes are measured at the
encoding's pointer size and the zero assignment (`gsz env enc ty`, the
types are closed).

`rep_val env enc hmap mem ty v bs` ("`bs` are the `|ty|` bytes of `v` at
type `ty`, with heap blocks in `mem`") is defined by recursion on the value,
in a *slice* formulation: each component of an aggregate is represented by
the slice of `bs` at its offset (`slice off n bs = take n (drop off bs)`,
`MiniCMemoryLemmas.thy`), and the length of `bs` is the size of the type:

- `CV_Bool b` at `bool`: `bs = encode_val (MV_U8 (if b then 1 else 0))`;
- `CV_FiniteInt s b i` at `iN`/`uN`: `int_fits s b i` and
  `bs = encode_val (MV_Int s b i)`;
- `CV_Record fvs` at a record type with distinct field names: `|bs|` is the
  record's size and, field by field (`list_all2`), the names agree and the
  field's value is represented by the slice at `field_offset`;
- `CV_Variant C p` at `D<args>`: `C`'s entry in `TE_DataCtors` names `D`
  and has as many type variables as there are arguments, `C` is one of
  `D`'s constructors, `|bs| = |D<args>|`, the first `tag_size` bytes encode
  `ctor_tag C` at the tag type, and the payload is represented by the slice
  of `|payload[args]|` bytes after the tag (the bytes after that are
  unconstrained: `rep_val_variant_junk`);
- `CV_Array al sizes elems` at fixed dims (`al` is the value's allocatable
  flag, which `rep_val` does not read: the type decides): `sizes` match the
  dims, the element
  map's domain is `all_indices sizes`, `|bs| = |T| · count`, and element
  `idx` is represented by the slice at `elem_offset`;
- `CV_Array al sizes elems` at allocatable/incomplete dims: `sizes` match the
  dims and are valid (each fits `uint64_t`), `count < 2^64` and
  `|T| · count < 2^64`, `|bs| = desc_size`, dimension `k` is the `uint64_t`
  `sizes ! k` at `desc_dim_offset k` (`desc_dims_ok`), and the first
  `ptr_size` bytes encode a pointer `p` such that: if the count is zero, `p`
  is null; otherwise `|T| · count` bytes are readable at `p`, the whole of
  a live block when a dimension is allocatable (`data_region_ok`: an
  allocatable array owns its data; an incomplete array `T[]` may be a view
  of a region inside a block, a cast of a fixed array), and element `idx`
  is represented by the slice of those bytes at `elem_offset`;
- `CV_Extern n l h` at `CoreTy_Extern n l`: `bs = encode_ptr (hmap h)`;
- `CV_Int`, `CV_Real`: never represented.

So the data pointer of a descriptor is null if and only if the array has no
elements: with elements the data must be readable, and nothing is readable
at the null pointer, not even zero bytes. Everything that makes a
descriptor keeps to this. In the generated code, a default value is
all-zero bytes, a global with no elements gets no data buffer (section
3.7), and the cast of a fixed array with a zero dimension stores null, not
the address of the array (section 3.3). In the extern code, `Test.c`'s
allocation functions store `NULL` when a dimension is zero, `Array.c`'s
have a non-zero element count as a precondition, and the `free` functions
of both write a null pointer.

The byte size bound `|ty| < 2^64` is *not* a clause: the static checker of
section 3.2 establishes it for every type a run instantiates, and only the
descriptor clause needs bounds of its own (so that the generated index
arithmetic is defined), which the extern hypothesis delivers for the arrays
an extern allocates.

*Lemmas.* `rep_val_length` (`|bs| = |ty|`, for a valid encoding);
`scalar_ty`/`scalar_val` (the C scalar type of a scalar Core type and the
MiniC value of a scalar Core value: `bool` is `uint8_t`, integers are
themselves, extern handles are `void *` through `hmap`) with
`rep_val_scalar` (the bytes of a scalar are the encoding of its MiniC
value), `rep_val_scalar_decode`, `rep_val_scalar_load` (`mem_load` from a
region holding the bytes returns the value), `rep_val_scalar_store`
(storing the value gives representing bytes) and `rep_val_scalar_mem` (no
memory dependence); the elimination lemmas `rep_val_Record_E`,
`rep_val_Variant_E`, `rep_val_FixedArray_E`, `rep_val_Desc_E`;
`rep_val_Array_weaken`/`rep_val_Array_strengthen` (retyping an array at
dims of the same category, dropping or, given the block facts, adding
ownership).

*Reachable blocks and the frame lemma.* `reach_blocks env enc mem ty v bs`
is the set of heap blocks the representation refers to: the block a
descriptor's pointer points into, and recursively the blocks of the
elements, fields and payload. It is computed from the bytes,
because the pointers are in the bytes, not in the Core
value. `rep_val_frame`: if `mem'` agrees with `mem` on `reach_blocks`
(`blocks_agree`: same `fmlookup` in `MM_Blocks`), `rep_val` transfers to
`mem'`; `rep_val_frame_write` is the instance for a write to an unreachable
block; `reach_blocks_agree` says the set itself only depends on those
blocks. The ownership invariant is phrased with `reach_blocks`.

*Paths* (`RepValPath.thy`). `step_get`/`step_put` take one `LValuePath`
step of `get_value_at_path`/`update_value_at_path`
(`get_value_at_path_Cons`, `update_value_at_path_Cons`). A location
`PathLoc` is `PL_Here off` (an offset within the bytes of the enclosing
value) or `PL_Mem p` (a pointer into the heap, after a descriptor step);
`loc_compose` composes them and `loc_ptr p l` is the absolute pointer when
the enclosing value is in memory at `p`. `path_step env enc mem ty bs s`
gives, for one step, the type, the bytes and the location of the
sub-value: a field at `field_offset`, a payload at `tag_size`, an element
of a fixed array at `elem_offset` (index in bounds), an element of a
descriptor by decoding the pointer and the sizes from the bytes
(`desc_ptr`, `desc_sizes`) and reading `|T|` bytes at `elem_offset` in the
data (`PL_Mem`), and an array cast as the same bytes retyped, provided the
cast keeps the category (fixed vs descriptor), does not add ownership
(`allocatable_dims dims' ⟶ allocatable_dims dims`, which every Core cast
satisfies: `dim_cast_ok`) and has well-kinded dims (as `type_at_path`
requires). A fixed-to-descriptor or descriptor-to-fixed cast has no
location: there the generator creates a temporary descriptor or loads the
data pointer (section 3.3; for a fixed type with no elements, the
descriptor it creates has a null data pointer, and the cast to the fixed
type uses the address of the descriptor instead of its data pointer),
which the simulation proof is to handle with `rep_val_Array_weaken` and
the descriptor clause. `path_loc` iterates
`path_step`; the type it computes is `type_at_path` (`path_loc_type`).

The projection lemma `path_loc_sound_conj` (parts `path_loc_rep`,
`path_loc_reach`, `path_loc_Mem_reach`, `path_loc_Here`,
`path_loc_Mem_read`): if `rep_val ty v bs`, `path_loc` gives `(ty', bs',
l)` and `get_value_at_path v path = Inr v'`, then `rep_val ty' v' bs'`, the
blocks reachable from `v'` are among those of `v`, a memory location is in
a block reachable from `v` and its bytes read back from the memory, and an
in-place location is the slice at its offset, inside the bytes.

The update lemma `path_update_sound`: if moreover `val_owned ty v bs`, the
path's casts are admissible for an update (`path_casts_ok`),
`update_value_at_path v path v' = Inr w`, the new value is represented in
the new memory (`rep_val mem' ty' v' bs'`), and the update is at the
location (`update_at`): for `PL_Here off` the new bytes are `splice off bs'
bs` and `mem'` agrees with `mem` on the blocks reachable from `v` minus
those reachable from the old target; for `PL_Mem q` the new memory is
`mem_write mem q bs'` and the bytes are unchanged; then `rep_val mem' ty w`
of the new bytes. Per clause the reassembly lemmas are
`rep_val_Record_update`, `rep_val_Variant_update`,
`rep_val_FixedArray_update`, `rep_val_Desc_update`, and the byte-level
reasoning of an in-place step is `inplace_step_bytes`. `val_owned`
(ownership within a value) says the reachable blocks of distinct
components are disjoint and a descriptor's data block is reachable from
none of its elements: it is what makes a write through the path leave every
other component's blocks untouched. `path_casts_ok` excludes one case: an
ownership-dropping cast (`T[*]` to `T[]`) followed by an in-place update of
the whole cast array (the new `T[]` value does not promise to own its
data, so the `T[*]` cell could not); an update that goes on into the heap
data through such a cast is fine. No Core statement reaches the excluded
case: a non-ghost `Assign`, `AssignCall` or `Swap` must be at a complete
type, and the lvalue at such a cast has type `T[]` (section 9, risk 15).
The one whole write that does go through it is the write-back of a `ref`
parameter after an extern call, which `results_rep` must pin down
(section 6.2).

*Default values* (`RepValDefault.thy`): `default_value_rep_zero`: if
`default_value fuel st ty = Inr v` with the interpreter's tables equal to
`env`'s, `valid_encoding enc`, `datatypes_acyclic env`, `dt_tables_ok env`
(payloads well-kinded in their type variables, distinct type variables,
`TE_DataCtorsByType` consistent with `TE_DataCtors`, no abstract types:
`tyenv_well_formed` of a normalized module gives it, `dt_tables_ok_of_wf`),
`tables_math_free env` and `math_free ty` (no `CoreTy_MathInt`/`MathReal`,
which have no representation; after ghost erasure every remaining payload
is math-free), `is_well_kinded env ty` (uniform array dims) and
`hmap 0 = MP_Null`, then `v` is represented by `|ty|` zero bytes, in every
memory. No size bound is needed.

*The store-level relation* (`StateRep.thy`). A *region* is a pair (block,
offset); `cell_rep env enc hmap mem ty v r` says the `|ty|` bytes at the
region are readable and represent `v`; `cell_reach` is `reach_blocks` of
those bytes and `cell_owned` is `val_owned` of them plus "the region's own
block is not among the reachable heap blocks". `store_rep env enc hmap mem
store storeTyping regions`: one region per cell of `IS_Store`, typed by
`storeTyping` exactly as `state_matches_env`'s `store_well_typed`;
`globals_rep ... globals gregion`: every global of `IS_Globals` is
represented at `gregion g` with its `TE_GlobalVars` type. `state_rep_store
env enc hmap st storeTyping ms regions gregion root` is their conjunction
with equal worlds (`IS_World st = MS_World ms`) and the ownership
conditions below; `regions`, `gregion` and `root` are parameters that the
per-frame relation, which does not exist yet (section 8), is to supply
(the generator's environment knows which block each variable lives in),
and so are the facts about `IS_Locals`,
`IS_Refs` and `IS_TyArgs`: a mutable local maps to the region of its block,
a `ref` to a pointer variable whose value is `loc_ptr` of the cell's region
and `path_loc` of its path (or to a lazy term), a type parameter to a size
variable holding `|T|` (section 3.5). MiniC may have any number of extra
blocks (temporaries; dead frames' leftovers do not exist, since scopes free
them).

*Ownership* (`store_owned`, `globals_owned`, `writable_unshared`). These
are definitions only: nothing is proved about them, and the simulation
proof may have to change them. Core makes an allocated value in a value
position a `RuntimeError` (the place/value rules of section 10), so a
normal Core run never has two *mutable* cells holding the same allocated
array; dropping one (leaving a scope) is a leak in C and harmless to the
theorem (the block simply stays live and unreferenced).
`store_owned env enc mem store storeTyping regions root` states ownership
as: every cell is `cell_owned`, and for cells `i ≠ j` with different roots
the regions are disjoint (`regions_disjoint`, byte ranges in the same block
do not overlap) and the reachable heap blocks are disjoint. The *root map*
`root :: nat ⇒ nat` is the exception for sharing. Where Core copies, the
generated code may share: a cell created by `bind_const_local` (a by-value
parameter, a `Let` variable, a `ref` to a read-only base) holds a copy of a
value in Core, and in MiniC it is a pointer to the place of the term it
was bound to. When that term is an lvalue, the cell shares its region and
heap blocks with the cell the lvalue is based on, and has that cell's
root; every other cell is its own root. `globals_owned` gives the globals
their own blocks (offset 0), distinct from each other, from every cell's
region and from every reachable heap block. Sharing is sound because such
a const cell and its origin are never written while both are live: a `Let`
body is pure; a by-value parameter's origin belongs to a suspended caller
and, by the aliasing check, is not reachable through the callee's `ref`
parameters; a read-only base is never written. The invariant intended for
the simulation is `writable_unshared root W n`: every cell in `W` (the set
of locations writable from the current frame: its mutable cells and its
`ref` targets) is its own root and no other cell has it as root.

*One root per cell* is expected to be enough, because a const cell has at
most one origin. That rests on two facts about terms that are not lvalues:

- In executable code, a term that is not an lvalue evaluates to a value
  that is not allocated, and it has a complete type, looking under any
  array cast ("I1"). The fields of a record, the payload of a
  constructor, the elements of an array literal, the body of a `Let` and
  the arms of a `Match` are value positions, where Core checks the value
  (`value_position`) and typing requires a complete type, and the result
  of a call is checked in `call_body`. A value of complete type that is
  not allocated reaches no heap block: every allocatable array in it has
  no elements, a descriptor with no elements has a null data pointer
  (above), and `reach_blocks` gives the empty set for it (read off the
  definition; not a lemma). Without this, the temporary of `{f = a, g =
  b}` would be a byte copy of two descriptors, a const cell bound to it
  would share heap blocks with two cells, and no assignment of roots
  would satisfy `store_owned`.
- The place that `lower_addr` gives for a term that is not an lvalue is
  never inside the storage of a variable (section 3.3).

So a const cell bound to a term that is not an lvalue is bound to a
temporary, shares with no other cell, and can be its own root. A const
cell bound to an lvalue is a name for the place of that lvalue, and an
lvalue has one base cell: that cell is the root. The region is in
general a sub-range of the root's (`let x = a.f in ...`) or lies in a
heap block that the root reaches (`let x = a[i] in ...` with `a: T[*]`).
What is not established:

- I1 is not proved. For a constructor, a `Let`, a `Match` or a call it
  follows from the run itself, since the check was made on that very
  value. For a projection or a cast of a term that is not an lvalue it
  needs an induction over the evaluation, and it needs the values to be
  well formed (`value_has_type`: an allocatable array of size zero that
  still had entries in its element map would test as not allocated).
- A view of incomplete type has not been examined. A cast from a fixed
  type to `T[]` makes a descriptor temporary whose data pointer points
  into the cell of the lvalue that was cast, or into another temporary
  (`g([1, 2, 3])`). A const cell bound to it has a region of its own and
  yet reads bytes of another cell's region.
- `writable_unshared`, read literally, fails while the body of `let x = a
  in ...` is evaluated: the cell of `x` has root `a`, and `a` is
  writable. It may have to hold at statement boundaries only.

*Rejected:* copying by-value aggregates and `Let` values into fresh
regions, so that no two cells share a region. It would not remove
heap-block sharing (an lvalue argument may hold an allocated array, and a
byte copy of it shares the block), so the invariant would be no simpler,
and it costs a copy per call.

A by-value *scalar* parameter is a genuine copy (C passes it by value) and
needs no exception.


## 5. The C dialect

### 5.1 Standard version

**Target: C99** (ISO/IEC 9899:1999), with the explicit assumptions A1 to A8
below. Reasons:

- `docs/c-interface.md`, `Array.c` and `Test.c` assume C99 (`<stdint.h>`,
  `<stdbool.h>`, `SIZE_MAX`), and the C compiler (`src/codegen.c`) targets
  "C99 or later" with a similar list of assumptions (VLAs, A2, A5 and A7;
  it assumes nothing about pointer representations, where this design has
  A3), so this is the baseline of the project.
- The generated code needs variable-length arrays for temporaries and
  locals of generic type. VLAs are mandatory in C99; C11 and C17 make them
  optional (`__STDC_NO_VLA__`), and C23 makes variably-modified *types*
  mandatory but automatic VLA *objects* still optional. So a later standard
  would not reduce the assumption list here; it would add one.
- C23 would make two's complement a theorem of the standard and remove A2,
  but C23 toolchains are not yet universal (gcc 13 has only partial
  `-std=c2x` support) and every target the project cares about
  satisfies A2 anyway. If C23 is adopted later, nothing in MiniC changes;
  only A2 is deleted from this list.

`check_example.sh` (section 11) compiles the examples with
`gcc -std=c99 -Wall -Wextra -pedantic -Werror`, and with `-std=c11` and
`-std=c17`, which accept the same code when VLAs are supported.

### 5.2 Assumptions about the C implementation

All of them are checkable at compile time or are properties of every
mainstream target; the printer emits `#if`/`#error` guards for A1, A2 and
A5 at the top of the generated file (section 11.2).

- **A1. `CHAR_BIT` is 8**, so `sizeof(intN_t) = N/8` and the byte counts of
  section 2.3 are exact. (Follows from the existence of `uint8_t`, which
  must have exactly 8 bits with no padding; stated anyway.)
- **A2. Two's complement, no padding, no traps** for every signed integer
  type the generated code can be promoted to (`int`, `long`, ...), not only
  the exact-width types (which C99 7.18.1.1 already guarantees). Observable
  only in `~`, `&`, `|`, `^` on negative values of narrow signed types
  (promoted to `int`) and in the shift idiom of section 5.3; Core's
  semantics for these are two's complement (`and`/`or`/`xor` on `int`,
  complement `-i - 1`).
- **A3. A null pointer is all-zero bytes, and all-zero bytes read back as a
  null pointer.** `docs/c-interface.md` assumes it for the default value of
  extern types, `free_array` writes `NULL` into descriptors, `calloc` and
  static storage produce zero bytes that are read as null descriptors.
  Built into `encode_ptr`/`decode_ptr`.
- **A4. Zero is all-zero bytes at every integer width.** A theorem under A2,
  but the encoding is abstract, so it is a law of `valid_encoding`.
- **A5. Right shift of a negative signed value is an arithmetic shift**
  (implementation-defined in every C version). `CB_Shr` has Core's
  `drop_bit` semantics, which on negative values is the arithmetic shift.
- **A6. Memory for automatic objects is available.** `mem_alloc` never
  fails, so the model has no stack overflow and no VLA failure; the C
  implementation is assumed to provide every automatic object the program
  declares, and every object size fits `size_t` (sizes are computed in
  `uint64_t` and passed to `memmove`/`memset`/VLA declarations; a size that
  does not fit `size_t` could not be allocated on that target anyway).
- **A7. The exact-width types `int8_t` ... `uint64_t` exist** (C99 makes
  them optional; `docs/c-interface.md` requires them).
- **A8. `memcpy`, `memmove`, `memset` and the pointer arithmetic the printer
  emits behave as the standard says** (no assumption beyond C99, listed so
  that the list is complete: the generated code uses no other library
  functions, and all pointer arithmetic stays inside one object).

Not assumed: anything about `sizeof(int)`, `sizeof(void*)` (a parameter),
endianness (abstract encoding), alignment (every multi-byte access to a
buffer goes through `memmove`/`memcpy`), anything about strict aliasing or
effective types (C99 6.5p6-7: every access through a pointer is a
character-type access, which is always permitted, and the only typed
accesses are to scalar variables at their declared type; see P1 below and
section 2.5), the result of out-of-range conversion to a signed type (UB in
MiniC; never performed by a Core run that reaches a normal result), unsigned
wrap-around in the generated arithmetic (UB in MiniC, so never relied on;
the shift helpers of section 5.3 do use C's modular unsigned arithmetic,
which the standard defines), the value of an uninitialised object (UB to
decode).

**Obligation on the printer.** The assumptions above are about
the C implementation; the following is a constraint on how MiniC is printed,
without which the untyped memory model of section 2 would not be sound
against C.

- **P1. No typed access through a pointer.** `ME_Load ty p` is printed as a
  `memcpy` of `sizeof(T)` bytes from `p` into a temporary of type `T`, and
  `MS_Store ty p e` as a `memcpy` from a temporary into `p` (or as helper
  functions that do exactly that); `MS_Copy` and `MS_Zero` are `memmove` and
  `memset`, and `MS_Uninit` is `memset` or nothing (section 11.2). The
  printer never emits `*(T *)p` for any `T` other than `char`,
  and never folds `ME_Load ty (ME_AddrOf x)` or `MS_Store ty (ME_AddrOf x) e`
  into a direct read or write of `x`, since that is only correct when `ty` is
  the declared type of `x`, which the printer cannot see. The only accesses
  printed through a typed lvalue are `ME_Var x` and `MS_Assign x e`, which
  are reads and writes of the scalar variable `x` at its own declared type,
  and `ME_AddrOf x` is `(char *)&x` for a scalar and `x` for a buffer.
  `codegen.c` follows the same convention (`memmove` for reads through
  `ref` parameters and lazy references, `memcpy` for field and element
  reads and in its shift idiom), and so does `Array.c` for descriptors.

### 5.3 Shifts

Core's `ShiftLeft`/`ShiftRight` require `0 ≤ count < width` and a result
that fits the operand type; otherwise `RuntimeError`. MiniC's `CB_Shl` and
`CB_Shr` have exactly that semantics (the count may be an integer of any
width; the result has the left operand's type). The printer lowers them to
the idiom of `shift_binop` in `codegen.c`, as helper functions emitted once
per type at the top of the file (`print_helpers_for` in `MiniCPrint.thy`):

    static inline int32_t bab_shl_i32(int32_t x, uint64_t n) {
        uint32_t u = (((uint32_t) x) + 0u) << n;        /* unsigned, so defined; +0u defeats promotion to int */
        int32_t r; memcpy(&r, &u, sizeof r); return r;  /* bytes back, no signed conversion */
    }
    static inline uint16_t bab_shl_u16(uint16_t x, uint64_t n) { return (uint16_t) ((x + 0u) << n); }
    static inline int64_t  bab_shr_i64(int64_t x, uint64_t n) { return (int64_t) (x >> n); }   /* A5 */

Why this is right under the MiniC precondition: for a signed left shift
whose mathematical result `r = x · 2^n` fits the type, the unsigned
computation gives `(x mod 2^W) · 2^n mod 2^W = r mod 2^W`, and copying
those bytes back yields `r` by A2. Unsigned shifts are defined by the
standard once promotion to a signed type is defeated by `+ 0u` (if `int`
is wider than the operand, `x + 0u` has type `unsigned int` or wider; if
`int` is narrower than or equal to the operand, no promotion happens). The
count is converted to the helper's parameter type exactly, since it is
below the width.


## 6. Extern functions on the MiniC side

### 6.1 The model

An extern function is modelled by a value of type

    'w MExtern = 'w ⇒ MMem ⇒ MVal list ⇒ ('w × MMem × MVal option) option

keyed by the MiniC function name in the interpreter's context
(`MC_Externs`); for a generated program that is the Core function name,
not the C name. It receives the world, the whole memory and the argument
values exactly as C would (return-buffer pointer first, then one `uint64_t`
per type parameter, then the arguments: scalars by value, aggregates and
`ref`s as pointers), and returns the new world, the new memory and the
scalar result (`None` for void). `None` overall means the call was outside
the model's precondition (for example a dangling pointer argument) and is
undefined behaviour. The model may read and write memory through the
pointers it was given and may allocate and free heap blocks; this is what
`alloc_array` and `free_array` do. `MiniCExample.thy` contains models of
`alloc_array`, `free_array` and the `print_*` functions of `Test.c` written
in this style (a `print_*` model appends to a world that is the text
printed so far); supplying a model is a few lines per function.

### 6.2 The hypothesis of the final theorem: `extern_rep`

Defined in `codegen/StateRep.thy`; nothing uses it yet, since the theorem it
is a hypothesis of (section 8) is not proved. It is stated for an extern `f`
with Core implementation `E :: 'w ExternFunc`, MiniC model `M :: 'w MExtern`
and `FunInfo` `info`:

> `extern_rep env enc hmap info E M`: for every world `w`, instantiation
> `tys` of `f`'s type parameters, Core argument values `vs` of the
> instantiated parameter types (`inst_param_types`, `value_has_type`),
> memory `mem` and MiniC argument list `as` such that `args_rep` holds
> (`as` is the return-buffer pointer if the return type is a non-unit
> aggregate, then `|tys|` as `uint64_t`s, then the arguments: a scalar
> by-value argument is its `scalar_val`, an aggregate by-value or `ref`
> argument is a pointer to a region holding its bytes by `rep_val`
> (`arg_rep`); the return buffer, if any, is a readable region of `|rty|`
> bytes; each `ref` region and the return region is disjoint from every
> other region, `protected_disjoint`):
> if `E w vs = (w', refUpds, ret)` then `M w mem as = Some (w', mem', r)`
> for some `mem'` and `r` such that
>   - `mem_agrees_outside mem mem' R X`: every block live in `mem` and not
>     in `X` (the heap blocks reachable from the `ref` arguments, which the
>     extern may free or reallocate) is live in `mem'` with the same length
>     and the same bytes outside the regions `R` (the `ref` regions and the
>     return region); new blocks may appear;
>   - `results_rep`: the `ref` regions in `mem'` represent `refUpds` (one
>     per `Ref` parameter, in parameter order, `ref_args`), each update owns
>     its blocks (`val_owned`) and reaches only blocks that were not live in
>     `mem` (allocations) or that the argument reached before; for a `ref`
>     parameter whose type has a `CoreDim_Unknown` dimension
>     (`has_unknown_dim`) the bytes of the `ref` region are the same in
>     `mem'` as in `mem`; the result is
>     represented in the return buffer (`r = None`), or `r` is its
>     `scalar_val`, or (unit type) `r = None` and `ret = {}`; `hmap` gives
>     the pointers of extern handles throughout (so it is a fixed injection
>     shared by all externs).

*Why `protected_disjoint`, and not all regions pairwise disjoint (risk
17).* The aliasing check of section 3.4 only separates each `ref` argument
from the other arguments, and lets by-value arguments share bytes with
each other and with the caller's locals (`f(x, x)`, or
`f(cast<T[n]>(a), a[0])` with `a` allocatable, are normal Core runs). The
generated call site passes the *place* of a by-value aggregate argument
(no copy, section 3.4), so on `f(x, x)` a premise of pairwise disjointness
would be false and the contract would give nothing. `args_rep` therefore
lists the regions with a flag (the return region and the `ref` regions are
protected, by-value aggregates are not) and requires each protected region
to be disjoint from every other region in the list. This is exactly what
the aliasing check guarantees, `mem_agrees_outside` and `results_rep` only
ever mention the protected regions, and an extern cannot write a by-value
argument, so no model needs more.

*Why the bytes of a `ref` region of incomplete array type are unchanged
(risk 18).* For `ext(ref x: T[])` called with a `T[*]` cell the `ref`
region is the cell's own descriptor (the cast keeps the location, section
4), and Core writes the extern's new value back through the cast
(`apply_ref_updates`), keeping the sizes. If `results_rep` only asked that
the region represent that value, own its blocks and reach nothing but
fresh or previously reached blocks, a model could leave a descriptor
pointing at a fresh block or at an interior offset of the old data block,
and the `T[*]` cell would no longer own a block it can free: this is the
whole write through an ownership-dropping cast that `path_casts_ok`
excludes, and the only one executable Core can perform (risk 15). So for
a `ref` parameter whose type has a `CoreDim_Unknown` dimension the bytes
of the `ref` region must be the same in `mem'` as in `mem`; the extern may
change only the contents of the data block. (Only the top-level dimensions
matter: a record with a `T[]` field cannot be the type of an executable
cell, since array casts apply only at the top of a type.)

*A known defect (risk 19):* `arg_rep` and `ret_by_buffer` decide "scalar or
pointer" by the *instantiated* type, whereas the C prototype of a generic
extern (and the generated call site, section 3.4) decides by the *declared*
type: `ext<T>(x: T)` called at `i32` passes a `char *` to the bytes of the
`i32`, and a declared return type `T` always goes through the return buffer.
`extern_rep` is therefore stated wrongly for an extern with a by-value
parameter or return of type-variable type instantiated at a scalar; no test
makes an executable call of such an extern (`alloc_array<T>` takes `ref
array: T[*]`). The fix is to compute the kinds from
`FI_TmArgs`/`FI_ReturnType` before substitution, as the generator does
(`param_by_ptr`, `ret_kind` in `CodeGenEnv.thy`).

Because the Core `ExternFunc` is total and deterministic in `(w, vs)`,
whether an allocation succeeds is decided by `w`: `E` returns `false` (and
unchanged refs) in exactly the worlds where the allocation "fails", and the
hypothesis forces `M` to return the representation of that same result, so
the MiniC extern fails exactly when the Core one does and never with `None`
on well-represented arguments. For `Test.c`'s `alloc_array`, which `abort`s
on exhaustion, the Core and MiniC models both always succeed, and the
correspondence with the real C program holds under A6 extended to the heap.

Externs are called in Core with the caller's `ref` lvalues resolved and
their updates written back by `apply_ref_updates`; on the MiniC side the
extern writes through the pointers directly. The regions are disjoint by
the aliasing check, so the two agree.

*Sanity check.* `print_i32_extern_rep`: the model `print_int_model` of
`MiniCExample.thy` satisfies `extern_rep` against the Core function
`print_i32_core` (one by-value `i32`, unit result, the world extended by
the printed line) with the obvious `FunInfo`. `alloc_array`'s model has
not been shown to satisfy it: the proof needs `mem_alloc`'s fresh block,
the descriptor stores through `mem_store`, and the zero-filled block as
the representation of `default_value` elements (`default_value_rep_zero`),
that is, a page of memory-model lemmas that the simulation proof needs
anyway; nothing in the definition is known to be in its way (risk 7).


## 7. The example (`MiniCExample.thy`)

The hand-written program `example_prog` exercises the features that the
generator uses, written in the style of the generator of section 3 (names
unmangled, sizes as expressions). It is not generator output and differs
from it in details: a scalar global is assigned directly, the size
parameter is called `szT`, and the generic function takes the data pointer
of the array where generated code would pass the descriptor. It has:

- a record `{x: i32, y: i32}` (8 bytes) built field by field;
- a variant `Shape = Circle(i32) | Rect({x: i32, y: i32})` (1 + 8 bytes),
  constructed with `Rect`, matched with an `if` chain on the tag;
- a fixed array `i32[3]` built with stores and summed by a loop;
- an allocatable array `i32[*]` (descriptor of `ptrsize + 8` bytes),
  allocated by the extern `alloc_array`, filled, two of its elements
  swapped by a generic function, and freed by `free_array`;
- a generic function `swap_elems<T>(szT, p: char*, i: u64, j: u64)` that
  swaps elements `i` and `j` of the array at `p` through a temporary of
  `szT` bytes (it computes every address from the size, as generic code
  must);
- a function with a `ref` parameter, `incr(ref r: i32)`, adding 1 through
  the pointer;
- the externs `print_i32`, `print_u64`, `print_bool` and `print_string` of
  `Test.c`, whose models append to the world what the C functions print
  (section 11.4).

What it computes and the documented result: `main` prints, in this order,

| printed | from |
| --- | --- |
| `35` | `area(Rect{5, 7})` |
| `27` | `area(Circle(3))` (3·r·r), through a copy of the variant whose unused payload bytes are undefined |
| `6` | `sum3([1, 2, 3])` |
| `42` | `v` after `incr(ref v)` |
| `30` | `arr[0]` after `alloc_array(arr, 3)`, filling with 10, 20, 30 and `swap_elems<i32>(arr, 0, 2)` |
| `3` | `sizeof(arr)` |
| `0` | `sizeof(arr)` after `free_array(arr)` |
| `true` | `print_bool(v > 30 && v == 42)` with short-circuit evaluation |
| `hi` | `print_string(greeting)`, the bytes of the global constant `"hi"`, read through its descriptor (no newline) |
| `142` | `K + v`, with the global constant `K = 100` |

each on its own line except `hi`, and returns 0. The world of the extern
models is the text printed so far, so the lemma `example_run` in
`MiniCExample.thy` checks by `eval` that `run_program` with `le_encoding`
returns `Inr (example_expected, _, MV_Int Signed IntBits_32 0)` where
`example_expected` is exactly that text. `example_prog_wf` checks
`program_wf` and `example_prog_well_typed` checks `program_well_typed` the
same way. A second program, `example_prog_array`, is the same program with
the `bool`-returning `alloc_array` of `packages/coretypes/src/Array.c`
(its result is stored in a `uint8_t` and printed, adding a `true` line after
`42`), with its own `eval` lemmas. Section 11 describes how both are
printed, compiled and run.


## 8. The two target theorems

The typing theorem is proved (`codegen/CodeGenTyping.thy`). The simulation
theorem is not; it is written out below as it is expected to be stated.
`state_rep` (the per-frame part on top of `state_rep_store`) does not exist
yet. `rep_val`, `extern_rep` and `hmap` are those of sections 4 and 6.2;
`datatypes_acyclic` (every datatype is non-recursive) and
`core_module_sizeable P m` are those of section 3.2 (the static size bound
at pointer size `P`, which includes acyclicity of the call graph and of the
datatypes, the tag-size bound, and the facts that every closed type of the
program and every type of a body has a byte size below `2^64` at the
bounds). `sizeable_check` in `run_compiler` establishes
`core_module_sizeable codegen_ptr_size_bound m`, and `enc_ptr_size enc ≤ P`
is the hypothesis that connects it to the encoding. The aliasing condition
is a `RuntimeError` of the Core check (section 3.4), so it is covered by
"normal result". The name checks of section 3.9 are inside `codegen_module`
(it returns `Inl` of a `CGError` when one fails) and `extern_clashes` runs
on its output in the driver, so neither appears as a hypothesis.

    theorem codegen_well_typed:                   (* proved *)
      assumes "core_module_well_typed m"
          and "core_module_closed m"
          and "core_module_ghost_free m"
          and "CM_TypeSubst m = fmempty"            (* normalized *)
          and "core_module_sizeable P m"            (* implies datatypes_acyclic (CM_TyEnv m) *)
          and "codegen_module cnames mainName m = Inr prog"
      shows "program_wf prog" and "program_well_typed prog"

It needs neither `core_module_flat m` (the lowering of a match is typed
whether or not the patterns are flat; flatness matters to the simulation,
not to typing) nor any fact about `mainName`'s signature, which the
generator checks itself (`check_main`, section 3.8). `P` is arbitrary: the
proof only uses that every type the generator takes the size of fits at
pointer size `0` and the zero assignment (`fits`), which
`core_module_sizeable P m` gives for every `P` by anti-monotonicity, and
every literal size the generated code contains is such a size.

*How it is proved, and what the simulation proof can reuse.* The invariant
`cg_ok prog E cg` (`CodeGenTypingInv.thy`) relates the generator's
environment to the Core context and a MiniC typing environment `E`: the
context is well formed, the size parameter `size$T` of every type variable
in scope is in `E` (`sizes_in`), every Core variable's representation is
typed in `E` for the variable's Core type (`rep_ok`, with `ll_ok` for lazy
lvalues: every node well kinded and of fitting size, the index variables
`uint64_t`), `CG_Ret` is the kind of the context's return type with `ret$`
in `E` when it is `RK_Buf`, the return type fits, every datatype's tags
fit, and the program has every function of the signature table with the
prototype of section 3.4 (`prog_ok`). This is the static half of the
per-frame relation that the simulation proof needs. `scope_ok prog sc st`
says that every name of the MiniC scope `sc`, and every function name, is
in `CS_Used st`, so that every fresh name can be declared. `lowered_ok prog
rt sc st S st' sc'` is the conclusion every lowering lemma has: `stmts_ok`
accepts `S` from `sc` to `sc'` at return type `rt`, the environment only
grows (`env_le`), `scope_ok` holds again, `S` is `stmts_wf` in and out of
loops, and `CS_Used` grew. The term theorem `lower_ok`
(`CodeGenTypingTerm.thy`) is a mutual induction over `lower_term`,
`lower_addr` and `lower_call`, one lemma per term form: under `cg_ok`,
`scope_ok` and `term_fits`, the lowering of a well-typed term gives
`lowered_ok` statements and a result of type `res_cty ty` (the scalar type
or `char *`). Its corollaries `lower_term_ok`, `lower_addr_ok` and
`lower_call_ok` are the form to use from outside. The statement theorem
`lower_stmt_ok_all` (`CodeGenTypingStmt.thy`) says likewise that the
lowered statements are `lowered_ok` and the new environment satisfies
`cg_ok` for the typechecker's new context, one lemma per statement form.
The size facts `term_fits`/`stmt_fits`/`stmts_fits` (every type in
`term_types`/`stmt_types` fits) come from `sizeable_fun_type_fits`; they
are at pointer size `0` and the zero assignment, which is enough for
typing only. `CodeGenTyping.thy` does the module: the global values, the
invariant at the start of a function body (`fun_cg_ok`), the functions
(`lower_function_ok`) and the generated `main`.

    theorem codegen_correct:                      (* not proved *)
      fixes w :: 'w and coreExterns :: "(string, 'w ExternFunc) fmap"
        and minicExterns :: "(string, 'w MExtern) fmap" and enc :: MEncoding
      assumes (the hypotheses of codegen_well_typed)
          and "valid_encoding enc" and "enc_ptr_size enc ≤ P"
          and "hmap 0 = MP_Null" and "inj hmap"
          and "∀f info E. fmlookup (TE_Functions (CM_TyEnv m)) f = Some info
                 ∧ fmlookup coreExterns f = Some E
                 ⟶ extern_fun_contract (CM_TyEnv m) info E
                   ∧ (∃M. fmlookup minicExterns f = Some M
                          ∧ extern_rep (CM_TyEnv m) enc hmap info E M)"
          and "make_interp_state w coreExterns externAlloc m = Inr st"
          and "interp_function_call d fuel st mainName [] [] = Inr (st', v)"
      shows "∃fuel' mem'.
               run_program fuel' enc minicExterns prog w
                 = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)"

The conclusion says: the MiniC program terminates (some fuel suffices),
never reaches `MErr_UB` (the result is `Inr`; MiniC has no other failure
besides fuel), ends in the same world as the Core run (hence with the same
sequence of extern calls: the world type is universally quantified, so
instantiating `'w` with a trace of calls makes the worlds the traces), and
returns 0. `externAlloc` is arbitrary: Core's allocation oracle only
influences which runs are `RuntimeError`s, and the hypothesis is a normal
result. Non-termination, `TypeError`, `RuntimeError` and
`InsufficientFuel` of the Core run are out of scope. The match patterns
must be flat for the simulation; whether that is a hypothesis
(`core_module_flat m`) or follows from another one is for the proof to
settle.

*The mode.* The interpreter's state has a field `IS_Ghost`, and `NotGhost`
there means that executable code is being run; it is in that mode that
`value_position` makes its check (section 10). The theorem needs no
hypothesis about it: `make_interp_state` gives a state in `NotGhost` mode
(`make_interp_state_IS_Ghost`), a statement or a call hands back the mode
it was started in (`interp_statement_static`,
`interp_function_call_static`), and the mode is raised only by a statement
with a ghost flag or by the argument of a ghost parameter, neither of
which a ghost-free module has (`GhostFree.thy`; read off the definitions,
not a lemma). The per-frame relation has to say `IS_Ghost st = NotGhost`
all the same, for two reasons. The term parts of `type_soundness` assume
that the state is in the mode the term is typed in, and its statement
parts that a state in `NotGhost` mode runs a function that is not ghost.
And a simulation claim starts from a normal Core result, so in `NotGhost`
mode every value that was in a value position is known not to be
allocated, which is what makes the generated byte copies right.


## 9. Risks, and what the simulation proof has to establish

Each entry says what could go wrong, how the design deals with it, and
where it stands: *settled* (by a definition, a check or a proof), *open*
(the simulation proof has to establish it), or a *known defect*. The
numbers are referred to from elsewhere and do not change.

1. **Aliasing between call arguments** (section 3.4). Core and C disagree
   on aliased `ref`/value arguments. Settled by the Core run-time check
   (`call_args_alias` in `interp_function_call`), which makes the condition
   part of "normal result". Two things must stay true for it to be enough.
   The check depends on which arguments are lvalues, so no Core-to-Core
   pass may turn an argument that is not an lvalue into an lvalue or the
   reverse (`compile_match_term_is_Match`). And the generator, which passes
   the place of an lvalue argument without a copy, must give every other
   argument storage of its own; `lower_addr` does, by construction
   (section 3.3).
2. **Size overflow in generic code** (section 3.2). The `uint64_t` size
   arithmetic of a generic function could wrap for an instantiation at a
   huge type. The static bound `core_module_sizeable` is checked by an
   executable function over the module (`SizeBound.thy`), and its static
   soundness is proved (the bounds are consistent along every call site,
   every type fits at the bounds). Open: the dynamic part, that every
   instantiation a Core run performs respects the bounds, which is one
   case (the call) of the simulation's invariant.
3. **Sharing between const cells and their origins** (sections 3.5, 4). The
   representation relation cannot be a plain injection from cells to
   regions. `store_owned` takes a root map (cells with the same root may
   share, others are disjoint in regions and heap blocks) and
   `writable_unshared` states the intended invariant (`StateRep.thy`).
   Open: both are definitions with nothing proved, and whether one root
   per cell is enough rests on facts that are not established (section 4,
   "One root per cell").
4. **Undefined payload bytes of variants.** A model that made every read of
   an undefined byte UB would break at the first variant copy. Settled:
   `MB_Undef` is copyable and only decoding is UB (section 2.1), the
   generator marks the bytes after a payload with `MS_Uninit` (section
   3.3), and the representation relation leaves them unconstrained
   (`rep_val_variant_junk`).
5. **Lazy references** (section 3.5). The generator's environment, not
   MiniC, carries them, so the proof must relate a Core `(addr, path)` to
   an address that is recomputed at every use. The indices are frozen as
   Core freezes them; `LazyLv`, `needs_lazy`, `freeze_lvalue` and
   `lazy_addr` are defined and typed (`ll_ok`); and the path lemmas
   (`path_loc_sound_conj`, `path_update_sound`, section 4) are proved, in
   place and through descriptors, for reads and updates. Open: the
   semantic correspondence itself.
6. **Fuel.** Core and MiniC fuel are unrelated. The theorem is existential
   in the MiniC fuel, `MiniCFuelMono.thy` gives monotonicity, and the
   simulation lemmas are to be stated as "for some fuel" and combined by
   monotonicity.
7. **Extern hypothesis strength** (section 6.2). Too weak and the array
   lemmas fail (without the frame condition a `print` could clobber a
   local); too strong and `Array.c` does not satisfy it (for example by
   requiring `calloc(0, n)` to return null, which C does not promise).
   `extern_rep` demands only a frame condition and representation of the
   results; the zero-element case is constrained by representation
   (section 4) but no allocator has to get it from `calloc`. Both
   allocation conventions (`Test.c`'s `void` one and `Array.c`'s `bool`
   one) run correctly against the models of `MiniCExample.thy` (section
   11.4), and `print_i32`'s model is proved to satisfy `extern_rep`. Open:
   no allocating model has been shown to satisfy it.
8. **Integer promotion and `int` width.** Settled: MiniC arithmetic is
   mathematical with a fits check, Core guarantees the fit, and the only
   promotion-sensitive operations (shifts) go through the helpers of
   section 5.3 under A2 and A5. The fits check of `CB_Mod` is on the
   quotient as well as on the remainder, at every width, so that it does
   not depend on whether C promotes the operands (section 10).
9. **Default values are all-zero bytes.** The `Default` lowering relies on
   it. Settled: `valid_encoding` has the zero law, `encode_ptr` of null is
   zero bytes, and `default_value_rep_zero` (`RepValDefault.thy`) is
   proved, under the hypotheses listed in section 4.
10. **Datatype and call-graph acyclicity.** `size` of a recursive datatype
    would not terminate, and the size bound of section 3.2 needs a
    topological order of the functions. Settled by checks in the pipeline:
    `datatypes_acyclic`, and `core_module_sizeable`, which computes the
    function order itself and fails on a cycle. The elaborator also
    rejects recursive functions and recursive datatypes (`check_sccs`),
    but nothing is proved about that and nothing needs to be (section
    3.9).
11. **The printer is unverified.** Precedence, integer literal syntax
    (`INT64_MIN`), integer promotion, the shift helpers and the aliasing
    obligation P1 of section 5.2 are all places for silent errors. (The
    mangling is the one part of the printer with theorems: it is injective
    and never produces a reserved name, section 11.2.) Printing
    `ME_Load`/`MS_Store` as typed dereferences instead of `memcpy` would
    make nearly every generated function violate C99 6.5p7 (every field
    read comes out of a `char` buffer), which gcc at `-O2` does exploit,
    while leaving the Isabelle side unchanged. What limits the risk
    (section 11.2): the MiniC AST is small and the printer parenthesises
    everything, casts every arithmetic result to its MiniC type, prints
    every literal with its type's macro, and implements P1 by helper
    functions, so each rule is one line of `MiniCPrint.thy`; the examples
    are compiled with `-Wall -Wextra -pedantic -Werror` at `-O0` and `-O2`
    under three standards and compared with the interpreter byte for byte
    (section 11.4); and the codegen tests are an independent oracle
    (section 11.5). The known gaps are in sections 11.2 (reserved
    identifiers) and 11.3.
12. **Zero-sized aggregates** (`{}`, `T[0]`). C forbids zero-length arrays,
    so every buffer declaration uses `max 1 |ty|` (`buf_size`, section 3.3,
    which omits the `max` when the size is syntactically positive), and the
    unit type is `void` in signatures; this is settled for typing
    (`buf_size_ok`). A copy of 0 bytes is fine only if both pointers are
    valid (`memmove(d, NULL, 0)` is undefined in C, and `MS_Copy`
    likewise), so the place of a zero-sized value must never be null. The
    one construct that could make it so is the cast from an empty
    descriptor to a fixed array type with a zero dimension, which
    therefore gives the address of the descriptor and not its null data
    pointer (`cast_place`, section 3.3). Open: that no place is null is a
    claim, not a lemma.
13. **A `ref` with an invalid path** (for example into a variant that has
    been re-tagged). Reading it is a `RuntimeError` in Core
    (`CoreTm_Var`), and declaring it is one too (section 3.5), so such
    runs are excluded. Open: the proof must show that the generated load
    is executed only where Core resolves the path, which holds because the
    lowering reads through the pointer exactly there.
14. **Extern handles.** `hmap` must be a single injection for the whole
    run, so that an extern cannot return the same handle as a different
    pointer. Settled: `hmap` is a parameter of the theorem, shared by all
    `extern_rep` instances.
15. **Whole-array assignment through an ownership-dropping cast** (section
    4). A `ref r: T[]` bound to a cast of a `T[*]` cell keeps the cell's
    location (a cast within one category). `r = x` with `x` a `T[]` value
    would make Core copy `x`'s elements into the `T[*]` cell while C
    copies `x`'s descriptor, so the cell would no longer own its data.
    `path_update_sound` excludes exactly this case (`path_casts_ok`). No
    Babylon code reaches it: a non-ghost `CoreStmt_Assign`, `AssignCall`
    or `Swap` requires the lvalue's type to be complete
    (`core_statement_type`, `is_complete_type`), and the lvalue at an
    ownership-dropping cast (`T[*]` to `T[]`, the only such cast under
    `dim_cast_ok`) has type `T[]`. Any further step either indexes into
    the elements (an update in the heap data, which `path_casts_ok`
    admits) or is a `T[]`-to-`T[n]` cast, which changes category and so
    is the descriptor-to-fixed case of section 3.3. Ghost code may assign
    at `T[]`, but it is erased before generation. Open: the simulation
    proof has to turn this argument into the premise `path_casts_ok` of
    each write. The one whole write through such a cast that executable
    Core does perform is the write-back of a `ref` parameter after an
    extern call (`apply_ref_updates`); risk 18 covers it.
16. **Pipeline order** (section 10). Ghost erasure must run on the
    normalized module: a datatype whose payload is an abstract type
    realized by a runtime type is ghost until the substitution is applied,
    and erasing first would delete it. Settled: `run_compiler` normalizes
    first.
17. **Extern argument disjointness** (section 6.2). An extern call
    `f(x, x)` is a normal Core run, and the call site passes the place of
    `x` twice. Settled: `args_rep` asks only that the `ref` regions and
    the return region be disjoint from every other region
    (`protected_disjoint`), which the aliasing check guarantees.
18. **Extern write-back through an ownership-dropping cast** (section
    6.2). For `ext(ref x: T[])` called with a `T[*]` cell, a model that
    replaced the descriptor would leave the cell without a block it can
    free. Settled: `results_rep` requires the bytes of such a `ref` region
    to be unchanged; the extern writes elements, not the descriptor.
19. **Scalar-instantiated generic extern parameters** (section 6.2). Known
    defect: `arg_rep`/`ret_by_buffer` classify an argument by its
    instantiated type, the C prototype by the declared one, so
    `extern_rep` is wrong for `ext<T>(x: T)` at `T = i32`. No test has
    such an extern. To be fixed by classifying with the declared types, as
    the generator does.
20. **Parameters named like globals** (section 3.9). The generator keeps a
    parameter's Core name as its MiniC name and reserves it against every
    name in use, globals included, so a Core function whose parameter has
    a global's name is rejected (`CGE_Internal`). Elaborator output cannot
    have one (globals are qualified `Mod.name`, parameters are not). If
    Core ever allows it, `lower_function` can rename the parameter as
    `local_name` renames a local, at the cost of the C prototype's
    parameter names.


## 10. Rules of Core that the generator relies on, and deferred items

The simulation theorem is about every normal Core run. Wherever the
generated code would be undefined, or would do something else than Core,
on a run that Core accepts, either Core or the generator has to give way.
This section lists the rules of Core's semantics and of the pipeline that
are as they are for that reason. They are the semantics that both
compilers implement, and none of them may be changed without changing the
generator (and `src/codegen.c`) with it. Most are also rules of the C
verifier; the agreement between Core and the verifier is by inspection,
since nothing about the verifier is formalised.

**The pipeline order.** `run_compiler` runs: front end, the check of
extern C names, elaboration, link, normalization, ghost erasure, match
compilation, `sizeable_check`, `codegen_module`. Normalization must come
before ghost erasure (risk 16), and the erasure and match-compilation
theorems assume a normalized module. The size check runs on the module
that is generated from.

**Aliased arguments are a `RuntimeError`** (section 3.4), and no pass may
change which arguments are lvalues.

**A value position does not hold an allocated value (the place/value
rules).** Core binds a by-value parameter to a copy of the argument, and
both compilers pass an aggregate argument as a pointer. For an argument
that is an lvalue the aliasing check makes that sound. For any other
argument it is sound only if the argument shares nothing with a variable,
and that is what these rules give. Without them, `f(a, {x = a})` with a
`ref` first parameter and `a: i32[*]` allocated would pass a record whose
field is a byte copy of `a`'s descriptor, and a write through `a` in the
callee would show through the by-value argument. The rules say nothing
about arguments; they forbid the duplication of an allocated value
wherever it could happen:

- Every subterm sits in a *place position*, where only its location is
  needed, or in a *value position*, where its contents are. The place
  positions are a call argument, the base of a projection, the operand of
  `sizeof` and of an array cast, the right-hand side of a `Let` and of a
  `ref` declaration, a match scrutinee, the left-hand side of an
  assignment and the operands of a swap. Everything else is a value
  position, including the fields of a record, the payload of a
  constructor, the elements of an array literal, and the results of a
  `Let` and of a `Match` (so the results of `if`, `match` and `let` in the
  source language).
- R1: in executable code, the value of a term in a value position must
  not be allocated; otherwise `RuntimeError`. R2: such a term must have a
  complete type; this is a typing rule (`complete_if_executable` in
  `core_term_type`). R3: `CoreTm_Default` must not produce an allocated
  value. R4: a function called by executable code must not return an
  allocated value, whether it has a Core body or is extern. None of them
  applies to ghost code.
- `value_position state r` (`CoreInterp.thy`; the comment above it states
  the rules) passes the result `r` of a subterm through, or turns it into
  a `RuntimeError` when the state is in `NotGhost` mode and the value is
  allocated. Every equation of the interpreter applies it to its subterms
  in value positions, `call_body` applies it to the returned value (R4)
  and the `CoreTm_Default` equation to the default value (R3).
- The mode is the field `IS_Ghost` of the state; `NotGhost` means that
  executable code is being run. It is only ever raised: by a statement
  with a ghost flag, for its own terms, its call and its nested statements
  (`raise_mode`), and for the argument of a ghost parameter (`arg_state`).
  A function body runs in the mode of the call, and a statement or a call
  hands back the mode it started in. A call of a ghost function in
  `NotGhost` mode is a `TypeError`.
- An array value records whether it is allocatable (the first argument of
  `CV_Array`), so `is_allocated` takes no type. An array cast sets the
  flag from its target type, so it is not the identity on values, and a
  cast to an allocatable type of a value that is not allocatable is a
  `TypeError`. `rep_val`, `reach_blocks`, `val_owned` and `init_value` do
  not read the flag (section 4).

What follows for the generator: in executable code a term that is not an
lvalue never evaluates to an allocated value ("I1"; expected, not proved,
see section 4), so a byte copy of such a value duplicates no ownership.
The result of a `Let` or `Match` is a value position, so it gets storage
of its own, which is why `lower_addr` copies the result of a `Let`
(section 3.3) and why `f(a, let n = 1 in a)` does not pass `a` twice. The
C compiler does the same (`codegen_let`), checks R2 in its typechecker
and R1 in its verifier, and its match compiler keeps a match term a
non-lvalue as the Isabelle one does. The rules as a programmer sees them
are in `docs/lang-ref.md` ("Restrictions on allocated values"). Tests:
`typechecker/ValuePosIncomplete.b`, `verifier/ValuePosAlloc.b`,
`verifier/ValuePosAllocRun.b`, `verifier/MatchNoTests.b`,
`codegen/NonLvalueArg.b`, and `SizeofNonLvalue.b` in `codegen` and in
`verifier`.

**An assignment from a call evaluates the right-hand side first.** For
`lv = f(args);` where the call has side effects (`CoreStmt_AssignCall`;
it is the only statement in which the order of two evaluations can be
observed, since index expressions and arguments are pure and an impure
call can only be a whole right-hand side), the order is: run the call,
including the write-back of its `ref` arguments; apply the cast; resolve
the left-hand side *in the state after the call*; store. So in `a[i] =
f(i);`, with `f` setting a `ref` parameter `i` of the caller, the element
written is the one selected by the new `i`. `lower_stmt` stores through
`lower_store` after the call (section 3.6), and `codegen_assign_stmt` in
`src/codegen.c` evaluates a call right-hand side as completed C
statements before generating any part of the left-hand side. A `ref`
*local* is resolved when it is declared (section 3.5), so `ref r = a[i]; r
= f(i);` stores to the element selected at the declaration. Tests:
`AssignCallOrder.b` in `codegen` and in `verifier`.

**A swap resolves both operands before it writes either.**
`interp_statement` resolves both lvalues in the state before the swap and
then exchanges the values at the two `(addr, path)`s (`perform_swap`). The
address of one operand can depend on what the other holds (an index, or
the data pointer of a descriptor), as in `swap i, a[i]`, so the generated
code must not evaluate an address expression again after a store: it
holds both addresses in pointer variables before the first store (section
3.6; `bind_addr`), and `codegen_swap_stmt` in `src/codegen.c` computes the
address of the operand it writes last into a pointer temporary, unless
that operand is a plain variable. Tests: `SwapOrder.b` in `codegen` and in
`verifier`.

**`%` is defined only when `/` is.** `a % b` at a finite integer type is a
`RuntimeError` when `b` is zero and also when the quotient does not fit
the type, which at a signed type is `MIN % -1`. The remainder would fit,
but C11 6.5.5p6 leaves `a % b` undefined when `a / b` is not
representable (on x86 the division instruction traps), and the printer
prints `CB_Mod` as C's `%`. In Core, the `CoreBinop_Modulo` equation of
`eval_binop` applies `generic_integer_binop tdiv` first and keeps its
error (the mathematical `int` is unaffected); in MiniC, `eval_int_binop`
gives `None` for `CB_Mod` when `c_tdiv i1 i2` does not fit the type. The
rule is the same at every width, so at `int8_t` and `int16_t` MiniC is
stricter than C, which promotes those operands to `int`. In
`CoreInterpLemmas.thy`, `tdiv_fits_iff` says that for operands of the
type and a non-zero divisor the quotient fails to fit only for `MIN / -1`
at a signed type, `tmod_fits` that the remainder always fits, and
`eval_binop_Modulo_finite` restates the equation in those terms. There
are no such lemmas about MiniC's `c_tdiv` and `c_tmod`, which are the
same functions defined a second time. Compile-time constants follow the
rule (`ConstFold.thy` uses `eval_binop`; `modulo_quotient_overflows` in
`src/eval_const.c`). Tests: `typechecker/ConstModOverflow.b` and
`codegen/ModBoundary.b`.

**A `ref` declaration is valid where it is declared** (section 3.5). The
`VarDecl Ref` equation evaluates the term as an rvalue too, so `ref r =
a[i];` with `i` out of bounds is a `RuntimeError` even if `r` is never
used. The generated code computes `a + |T| * i` at the declaration, which
would be undefined (`ptr_add`). The verifier rejects such a declaration
as well (`f4` of `test/cases/verifier/Ref.b`).

**An array cast to a fixed type with no elements is a normal run.** Core
accepts `var x: i32[0] = a;` for an empty `a: i32[*]`, so the cast must
give a usable place although the descriptor's data pointer is null. It
gives the address of the descriptor (section 3.3), in both compilers
(`codegen_cast` in `src/codegen.c`). Test: `codegen/EmptyArrayCast.b`,
whose output does not depend on the rule; `gcc -fsanitize=undefined` shows
the difference.

Deferred:

- Proving that elaboration output has acyclic datatypes (`check_sccs` in
  `ElabModule.thy` rejects recursive datatypes) would let the theorems be
  stated without the `datatypes_acyclic` check. The check stays in the
  pipeline, by the principle of section 3.9. The same goes for the name
  checks of section 3.9, which cannot fail on elaborator output.
- The dynamic size bound ("`IS_TyArgs` of the running function is bounded by
  `B_f` in every state of a run") is part of the simulation's invariant
  (section 3.2); it is not a separate lemma because `InterpState` has no
  notion of the current function.
- `val_owned` preservation (the ownership tree is maintained by updates
  whose new value's blocks are fresh) is stated only as a definition
  (section 4); the simulation proof proves what it needs of it.
- I1 (section 4), and with it the question whether one root per cell is
  enough.
- `extern_rep` should classify parameters and results by the declared
  types (risk 19), and no allocating extern model has been shown to
  satisfy it (section 6.2).
- Running generated MiniC programs in the Haskell driver, as a second
  oracle next to the C output, needs code equations for the interpreter
  without `Suc` on the left-hand side: `CodeExport.thy` uses
  `Code_Binary_Nat`, whose `Suc`-elimination preprocessor handles one
  `Suc` equation per `f 0` equation, and `exec_stmt` and friends match on
  the fuel *and* on the statement. One `[code]` lemma per equation of the
  form `exec_stmt fuel ctx st s = (if fuel = 0 then Inl MErr_Fuel else
  ...)`, proved by `cases fuel`, would do it. Until then the driver
  exports the documented expected output of the hand-written examples
  (section 11.4). (`type_size`'s `tsz` is fuelled too, but its fuel
  equations are already of the `if fuel = 0` form.)


## 11. The printer and the C-level validation

### 11.1 Building, printing, compiling, running

From `isabelle/`, the full build with export (it checks every theory,
including the `eval` of the examples, and writes the Haskell code):

    isabelle export -d. -x 'Babylon.CodeExport:code/**' Babylon
    cd export/Babylon.CodeExport/code/export1 && cp ../../../../Main.hs . && ghc -O Main.hs

Then, from the root of the repository:

    ./isabelle/minic/check_example.sh            # all examples
    ./isabelle/minic/check_example.sh example    # one of them
    ./test/isabelle_codegen_test.sh [FILTER]     # the codegen tests (section 11.5)

The compiler mode of the driver is

    Main [--uninit=memset|omit] [-o out.c] [Name=]Root.b [[Name=]Other.b ...]

which runs the whole pipeline of `run_compiler` (`CodeExport.thy`: front
end, the extern-name check, elaboration, link, normalization, ghost
erasure, match compilation, `sizeable_check`, `codegen_module`), then
`extern_clashes` on the generated program, reporting each clash on stderr
and exiting with status 1 if there are any, and, if `-o` was given,
prints the program to the file with the chosen `MS_Uninit` mode. Without
`-o` it reports success or failure only; `test/isabelle_test.sh` runs it
that way on its test cases (section 11.5), so the generator and the clash
check are exercised on all of them.

`check_example.sh` runs, for each example `NAME` (by default `example` and
`example_array`, the two entries of `minic_examples` in
`MiniCExample.thy`) and each `MODE` in `memset`, `omit` (the two ways of
printing `MS_Uninit`, section 11.2):

    isabelle/export/Babylon.CodeExport/code/export1/Main --minic --uninit=MODE NAME NAME-MODE.c NAME.expected

which first runs `extern_clashes` (section 3.9) on the program, reporting
each clash on stderr and exiting with status 1 if there are any, and
otherwise writes the printed C to `NAME-MODE.c` and the expected stdout of
the program (the text that the `eval` lemmas tie to the interpreter,
section 11.4) to `NAME.expected`; compiles `NAME-MODE.c` with
`gcc -std=c99 -Wall -Wextra -pedantic -Werror`, and again with `-std=c11`
and `-std=c17`, each at `-O0` and `-O2`; links it; runs it; and compares
the output and the exit status (0) with the interpreter's. In the `omit`
mode `-Wno-uninitialized -Wno-maybe-uninitialized` is added: that mode
copies a variant with never-written bytes, which is the warning the
`memset` mode exists to avoid (section 11.4), and the point of checking it
is that the output is still right. (`--uninit=` may be left out of a
`Main --minic` call; the default is `memset`.) The files are left in
`$TMPDIR/minic-check` (default `/tmp/minic-check`) for inspection. This
script checks the semantics and the printer against a C compiler, on
programs whose result the interpreter has computed; the generator is
exercised by the two test scripts of section 11.5.

Linking: `example` is linked against `test/test-support-0.1/src/Test.c`
(the `print_*` functions and the always-succeeding `void alloc_array`,
`void free_array` that `test/test-support-0.1/src/Test.b` declares);
`example_array` is the same program calling `packages/coretypes/src/Array.c`'s
`bool alloc_array` instead, linked against `Array.c` plus `Test.c` compiled
with its `alloc_*_array` and `free_*_array` functions renamed by `-D`
macros (`-Dalloc_array=test_alloc_array` and so on), because the two files
define the same symbols with different prototypes and cannot be linked
together as they are. (A real program imports either `Test` or `Array`,
never both.)

### 11.2 What the printer emits

`print_program` (`MiniCPrint.thy`) is a plain traversal of the syntax. The
generated file is, in order: a comment; `#include <limits.h>`, `<stdint.h>`,
`<string.h>`; `#error` guards for A1 (`CHAR_BIT != 8`), A2
(`(-1 & 3) != 3`, which holds only in two's complement) and A5
(`(-1 >> 1) != -1`); the helper functions; the globals; one prototype per
function (so that definition order is irrelevant); the function
definitions. Conventions:

- **Types.** `CTy_Int s b` is `int8_t` ... `uint64_t`; `CTy_CharPtr` is
  `char *`; `CTy_VoidPtr` is `void *`. A void function is `void`; `main` is
  printed as `int main(void)` whatever its `MF_Ret` (`-Wmain` would
  complain about `int32_t main`); a function without parameters is `f(void)`.
- **Expressions are fully parenthesised**, so precedence never matters.
- **Every arithmetic result is cast back to its MiniC type**:
  `((int32_t) ((a) + (b)))`, `((uint8_t) (~(x)))`, `((uint8_t) ((a) < (b)))`,
  `((uint8_t) (!(e)))`. The cast undoes C's integer promotions; without it
  `~x` on a `uint8_t` is a negative `int`, and `x == 255` would then be
  false. For a value that fits the type the cast is exact, so under the
  MiniC precondition (the result fits) C computes the same value. The
  printer gets the type from `expr_type` of the operand (of the left
  operand, for a binary operator), for which it threads the typing
  environment through the statements exactly as `stmts_ok` does; if the
  operand has no type the cast is simply omitted.
- **P1 (no typed access through a pointer):** `ME_Load ty p` is
  `bab_load_<ty>(p)` and `MS_Store ty p e` is `bab_store_<ty>(p, e)`, where
  the helpers are `static inline` functions doing a `memcpy` of `sizeof v`
  bytes into or out of a local `v` of type `ty` (`<ty>` is `i8` ... `u64`,
  `cp` for `char *`, `vp` for `void *`). `MS_Copy` is `memmove`, `MS_Zero`
  is `memset(p, 0, n)`. `ME_AddrOf x` is `((char *) &x)` for a scalar and
  `x` for a buffer (which decays to `char *`); `ME_PtrAdd p i` is
  `(((char *) (p)) + (i))`, the cast making it valid for a `void *` operand
  too. `ME_PtrSize` is `((uint64_t) sizeof(void *))`. All helpers are
  emitted in every file; `static inline` keeps the unused ones from
  triggering `-Wunused-function`.
- **`MS_Uninit` is printed according to the printer options.**
  `print_program` takes a `PrintOpts` record; its one field so far,
  `PO_Uninit`, is `UP_Memset` (the default, `default_print_opts`) or
  `UP_Omit`. With `UP_Memset`, `MS_Uninit p n` is `memset(p, 0, n)`: the C
  object is fully defined, so gcc's `-Wuninitialized` has nothing to say
  about a later `memmove` of it (section 11.4), at the cost of one `memset`
  per variant construction. With `UP_Omit` nothing is printed and the bytes
  are whatever the C implementation left there. Both are correct: the
  semantics makes the bytes `MB_Undef`, a defined execution never decodes
  them, and zero and "whatever was there" are both C states that `MB_Undef`
  stands for. Putting the choice in the printer keeps it out of the
  generator (which just emits `MS_Uninit`) and out of the proofs. The
  driver's `--uninit=memset|omit` selects it (section 11.1).
- **Shifts** are the helpers `bab_shl_<ty>`/`bab_shr_<ty>` of section 5.3
  (the idiom of `shift_binop` in `codegen.c`), taking the count as a
  `uint64_t`. **`CB_Max`** is the helper `bab_max_<ty>`, except at file
  scope, in the size of a global buffer, where no call is allowed in a
  constant expression and it is printed as `(((a) > (b)) ? (a) : (b))`.
- **Literals** use the `INTn_C`/`UINTn_C` macros of `<stdint.h>`:
  `INT32_C(5)`, `(-INT32_C(5))`, and `((-INT64_C(9223372036854775807)) - 1)`
  for the most negative value of a signed type, whose magnitude does not
  fit the type (the case split of `codegen_int_literal` in `codegen.c`,
  which writes the last case differently).
- **Statements.** `T x;` and `char x[n];` (a VLA when `n` is not constant)
  for declarations; `x = e;`; `if (c) { ... } else { ... }` (no `else` when
  the else branch is empty); `while (1) { ... }`; `break;`; `{ ... }`;
  `f(args);` or `x = f(args);`; `return;` or `return e;`. Every `if` branch,
  loop body and block is a compound statement, i.e. a C scope, matching
  `exec_scope`.
- **Globals** are file-scope variables with no initialiser (`int32_t K;`,
  `char greeting[n];` with `n` the printed size expression), so static storage
  zero-fills them, as `alloc_globals` does; the generated `main` stores the
  initial values (section 3.7). Globals and functions are not `static`
  (an unused `static` object would warn under `-Wall`).
- **Names** are mangled as `mangle_name` in `codegen.c` and
  `docs/c-interface.md` ("Calling Babylon Functions from C"): `.` to `z_`,
  `/` to `zs`, `@` to `za`, `^` to `zh`, `-` to `zm`, `z` to `zz`, a leading
  `_` to `zu`, `$` to `zd` (so that names such as the generator's temporaries
  can contain `$`; `codegen.c` has the same case, unused, for consistency);
  and, beyond `codegen.c` (which rejects any other character), any other
  character to `zx` followed by two hex digits. A name that comes out equal
  to a C keyword (C99, C11 and C23), one of `memcpy`, `memmove`, `memset`,
  `size_t`, `NULL`, `CHAR_BIT`, the `<stdint.h>` type and `INTn_C` macro
  names, or one of the helper names gets a `z` appended (as `codegen.c` does
  for its own list). Extern functions are printed under their C name
  (`MF_Extern = Some cname`), unmangled, both in the prototype and at each
  call; the prototype has the form of `docs/c-interface.md` because the
  parameter list of an extern `MFun` already does (section 3.9). A C name
  may coincide with a mangled name; `extern_clashes` (section 3.9) finds
  the cases where that makes the file invalid, and the driver refuses to
  print a program with any.
- **Mangling is injective and never reserved** (`mangle_injective`,
  `inj_mangle`, `mangle_not_reserved` in `MiniCPrint.thy`): two distinct
  MiniC names print as distinct C identifiers, and no printed identifier is
  on the reserved list. The `z` suffix does not break injectivity, although
  it looks as if it might (`int` mangles to `intz`): every `z` that the
  character encoding writes starts a two- or four-character code (`zz`,
  `zx3f`, ...), so a reserved name followed by a lone `z` is not the encoding
  of anything, provided no reserved name itself ends in `z`, which is
  checked by computation over the list (`reserved_names_facts`). In
  particular `intz` itself mangles to `intzz`. The proof goes through a
  decoder, `unmangle_chars`, that is a left inverse of the character
  encoding (`unmangle_mangle_chars`); the decoder exists only for the proof
  and is not exported.
- **Reserved identifiers.** Mangled names never start with `_`, so they do
  not collide with the identifiers C reserves. One residual risk, shared
  with `codegen.c`: a mangled name can collide with a macro of an included
  header (`INT32_MAX`, ...) or with a C library function (`free`, `abort`)
  if the MiniC name is unqualified, which only the hand-written examples
  have (generated functions and globals are qualified `Mod.name`; locals
  are not, and a local named `abort` shadows the library function
  harmlessly; if the same function calls an extern of that C name while
  the local is in scope, `extern_clashes` reports it). The typing
  judgement rules out MiniC-level collisions between variables and
  functions, and this collision is not MiniC-level, so it is outside the
  theorems.

### 11.3 What the printer relies on

- The C name of an extern is just a string, and the printer has no way to
  check the prototype it prints against the C definition. `Test.c` and
  `Array.c` define their functions with the types that
  `docs/c-interface.md` prescribes (`uint8_t` for `bool`, `char *` for
  aggregates and `ref`s, `uint64_t` for sizes), which are the types the
  printer prints.
- `-pedantic` is clean: the printed code uses no extension (the only
  construct that would be one, `void *` arithmetic, is avoided by the cast
  in `ME_PtrAdd`).
- The codegen test (section 11.5) compiles with `-Wall -Wextra -pedantic
  -Werror` plus the `-Wno-...` flags of `test/config/babylon/babylon.toml`
  (`-Wno-overflow -Wno-div-by-zero -Wno-stringop-overread`, which the C
  compiler's own tests need) and `-Wno-unused-variable
  -Wno-unused-but-set-variable -Wno-unused-parameter`: the generator
  declares a MiniC variable for every Core local and parameter whether or
  not it is ever read (the elaborator's `call@@tmp` of a procedure call, a
  shadowed `let` variable, the tag of a match whose arms are all wildcards,
  a parameter the Babylon function ignores) and does no dead-variable
  analysis, and that is where the warning-free property stops.
- `-Wreturn-type` (in `-Wall`) warns about a non-void function whose body
  can fall off the end. The generator (section 3.6) need not end every body
  with a `return`, because Core raises `RuntimeError` there; such a program
  would print with a warning. The example's functions all end in `return`.

### 11.4 The validation of the examples

The extern models of `MiniCExample.thy` have the *text printed so far* as
their world: `print_i32`/`print_u64` append the decimal number and a
newline, `print_bool` appends `true` or `false` and a newline,
`print_string` appends the bytes of the string up to its null terminator
(no newline), exactly as `Test.c` writes them. So the interpreter's final
world *is* the expected stdout, `example_expected`, and the driver writes
it to `NAME.expected` for a byte-for-byte comparison. The `eval` lemma
`example_run` checks the interpreter against it, `example_prog_well_typed`
checks the typing judgement and `example_prog_extern_clashes` checks that
no extern C name clashes with a mangled name, all by `eval`.

`check_example.sh` passes (gcc 13, x86-64 Linux, glibc): both examples, in
both `MS_Uninit` printing modes, compile under `-std=c99`, `-std=c11` and
`-std=c17`, at `-O0` and `-O2`, with `-Wall -Wextra -pedantic -Werror`
(plus `-Wno-uninitialized -Wno-maybe-uninitialized` in the `omit` mode),
link against `Test.c` (and `Array.c`), return 0 and print exactly
`example_expected` and `example_array_expected`. Two things about it are
not obvious:

1. **The driver cannot run the interpreter.** `CodeExport.thy` uses
   `Code_Binary_Nat`, and the interpreter's equations match on `Suc fuel`
   together with the statement, which its `Suc`-elimination preprocessor
   does not handle (section 10). The driver therefore writes the
   documented expected text, and the `eval` lemmas are what tie that text
   to the interpreter.
2. **Why `MS_Uninit` exists and why `memset` is its default printing.** A
   variant is built leaving the bytes after its payload undefined (as
   `codegen_variant` does in `codegen.c`) and may then be copied. That is
   valid C (the object's address is taken and `char` has no trap
   representation), and the semantics defines it (section 2.1), but gcc
   13's `-Wuninitialized` reports the variable as used uninitialized at
   `-O2` when `memmove` is glibc's fortified inline wrapper (the warning
   disappears with `-D_FORTIFY_SOURCE=0`). Zeroing the buffer in the
   lowering of `VariantCtor` would silence it, at the cost of a `memset`
   per variant construction for everyone, including users who do not
   compile with `-Wuninitialized`, and an option to turn that off would
   have to be threaded through the generator. Instead the lowering emits
   `MS_Uninit` (section 3.3), whose semantics is exactly the situation
   (the bytes are undefined), and the printer chooses between `memset` and
   nothing (section 11.2). The example is checked in both modes, and
   `undef_copy_prog` keeps the semantics' handling of never-written bytes
   checked in the interpreter.

### 11.5 The codegen tests

`test/isabelle_codegen_test.sh`, run from the root of the repository, is
the end-to-end oracle of the generator: for every test program in
`test/cases/codegen` (the single `.b` files and the `multi.txt`
directories with `Main.b` as root, exactly as `isabelle_test.sh`
enumerates them) and for each `MS_Uninit` mode (`memset`, `omit`) it
compiles the program together with `test/test-support-0.1/src/Test.b` to
one `.c` file with `Main -o`, compiles that with `gcc -std=c99` and the
flags of section 11.3 at `-O0` and at `-O2`, links it against `Test.c`,
runs it, and requires exit status 0, an empty stderr and a stdout equal
to the test's `.output` file with the `//` comments stripped (as
`run_test` in `test/run_tests.sh` does). The files are left in
`$TMPDIR/isabelle-codegen-test`. All the tests pass, in both modes and at
both optimisation levels.

The tests compare standard output only, so they do not detect undefined
behaviour that happens to give the right output. Compiling a generated
file with `gcc -fsanitize=undefined` does; `EmptyArrayCast.b` is a test
whose point shows only that way (section 10).

`test/isabelle_test.sh` runs the compiler without `-o` on the tests of
the `codegen`, `parser`, `renamer`, `typechecker` and `verifier`
directories and checks only whether it succeeds. In the first four it
expects failure on exactly the tests that have a `.errors` file; in
`verifier` it expects success on exactly the tests whose root module
defines `main` (the generator requires one, as `bab compile` does, and
nothing on the Isabelle side verifies).

A second oracle, running the generated MiniC in the interpreter, does not
exist; section 10 records what it needs.
