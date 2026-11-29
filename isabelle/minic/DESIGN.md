# MiniC: design of the verified code generator (stages 3a to 5)

This document is the design for the verified code generator that will
translate a linked, ghost-erased, match-compiled, normalized `CoreModule`
into "MiniC", a small fragment of C, and for the MiniC semantics, typing and
printer defined in this directory. Stage 3a produced the design and the
semantics; its decisions (the static size bound of section 3.2, the encoding
as a record in section 2.2, the global initialisation in section 3.7 and the
extern name map in section 3.9) were reviewed and accepted on 2026-10-23.
Stage 3b added the typing judgement (section 1.2), the printer and the
C-level validation of the example (section 11). Stage 4 added the layout,
the static size checker and the representation relation (sections 2.3,
3.2, 4 and 6.2); stage 5 the generator itself, its driver, the end-to-end
test over the codegen tests, and the typing theorem (sections 3, 8 and
11.5). Each of sections 3.1 to 3.9 ends with an "as definitions" paragraph
saying how the scheme was implemented and where it deviates.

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

The theories of the code generator proper live in `isabelle/codegen/`
(stages 4 to 6); those of stages 4 and 5:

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
| `codegen/CodeGenTypingInv.thy` | the invariant `cg_ok` (the static half of stage 6's per-frame relation), `scope_ok`, `lowered_ok`, and the lemmas about declarations, stores, calls and lowered lists |
| `codegen/CodeGenTypingHelpers.thy` | Core typing facts the proof needs, `fits`/`term_fits`, variables, lazy addresses, casts, temporaries, matches |
| `codegen/CodeGenTypingTerm.thy` | one lemma per term form and the term theorem `lower_ok` (terms, addresses, calls) |
| `codegen/CodeGenTypingStmt.thy` | size facts of statements, the proof-top-level flag, one lemma per statement form and `lower_stmt_ok_all` |
| `codegen/CodeGenTyping.thy` | global values, parameters, functions, the generated `main`, and `codegen_well_typed` (section 8) |

They are part of the main `Babylon` session (`isabelle/ROOT`); the separate
`Babylon_MiniC` session of stage 3a is gone. To iterate on one theory
without rebuilding the session, use
`isabelle process -d . -l Babylon -T minic/<Theory>` from `isabelle/`.
`front_end/CodeExport.thy` exports `print_program`, `extern_clashes` and
`minic_examples` to Haskell, and the driver `isabelle/Main.hs` checks an
example for extern name clashes and prints it to a `.c` file (`Main --minic`,
section 11).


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
names, `main` exists as `int main(void)`, every call names a function of the
program with the right number of arguments, `break` only inside a loop,
integer literals in range.

`program_well_typed` (in `MiniCTyping.thy`) is the typing judgement, an
executable function. Its purpose is theorem 1 of section 8: a well-typed
program is one a C compiler accepts, so it checks what a C compiler checks
and the interpreter does not:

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
require it; falling off the end and using the result is UB in both), nor
`break` placement (`program_wf`). The lemma `expr_type_sound` shows that a
well-typed expression evaluates, when it evaluates, to a value of its type
(`val_has_ty`), given `valid_encoding` and an environment that describes the
state (`env_matches`). Statement-level soundness is not needed yet.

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
(un)defined as the original. Only decoding a scalar from a range containing
`MB_Undef` or a pointer fragment is undefined behaviour.

### 2.2 The integer encoding

The encoding is a record parameter `MEncoding` (pointer size, `encode`,
`decode`) with the validity predicate `valid_encoding`:

- the pointer size is positive and below `2^64` (added in stage 3b:
  `ME_PtrSize` evaluates to a `uint64_t` value unconditionally, so this is
  what makes that value well-formed; it is a consequence of A6, sizes fit
  `uint64_t`);
- an in-range integer of type `(s, b)` encodes to exactly `byte_width b`
  bytes, each < 256, and decodes back to itself (so encoding is injective,
  `valid_encoding_injective`);
- any `byte_width b` bytes decode to an in-range integer (no trap
  representations, C99 7.18.1.1);
- zero encodes as all-zero bytes (`calloc`/static zero-fill give Core
  default values; assumption A4).

Nothing fixes the byte order. `le_encoding` is the little-endian two's
complement instance, proved valid (`valid_le_encoding`), and is what makes
the interpreter runnable (`MiniCExample.thy`). The theorems of stages 4 to 6
will quantify over every valid encoding.

The encoding is a record with a validity predicate rather than a locale:
the semantics functions take `enc` as an explicit argument, so
`value`/`eval` work without locale interpretation and the code export in
stage 3b stays simple. The price is an explicit `valid_encoding enc`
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

*As definitions (stage 4, `codegen/CoreLayout.thy`, `codegen/SizeExpr.thy`).*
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
type, and an extern model returning `None` (its precondition failed).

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

    lower_term :: CGEnv ⇒ CoreTerm ⇒ CGState ⇒ (MStmt list × MExpr × CGState)

`CGEnv` holds the datatype tables, the function signatures, the type
parameters in scope and the representation of each Core variable in scope
(section 3.5); `CGState` is a counter for fresh temporaries. Every lowered
term needs its Core type, which the generator recomputes with
`core_term_type` (the input is well-typed, so this always succeeds).

Why no intermediate language: the two things an IL would buy are (a)
separating "flatten terms into statements with temporaries" from "lay out
values as bytes", and (b) a smaller simulation proof per pass. For this
pipeline (a) is not a real separation, because the lowering of every term
form is determined by the layout (a record literal *is* a sequence of
byte copies at offsets), and an ANF-style Core IL would still need a
semantics and a typing theorem of its own, plus a pass proof. The stage 6
proof is organised by Core term form either way. The lemma shape for terms
is

    interp_term d fuel st tm = Inr v  ∧  state_rep R st mem ∧ tm lowers to (stmts, e)
      ⟹ ∃mem'. exec_stmts (stmts) from mem reaches mem' normally
             ∧ mem' extends mem (changes only fresh blocks)
             ∧ e evaluates in mem' to a value/pointer representing v

which is a one-level simulation with a frame condition, the same shape for
every form. The decision is reversible: if stage 6 finds the term cases too
large, the lowering of terms to statements can be split off later without
changing MiniC.

**As definitions (stage 5, `codegen/CodeGenEnv.thy`, `CodeGenTerm.thy`,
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
Everything is structurally recursive (nothing is fuelled) and the whole
generator is exported to Haskell through `CodeExport.thy`.

*Names: one deviation from the scheme as written.* MiniC names are unique
per function, not per scope. Core allows a nested scope to rebind a name of
an outer one, and two sibling `Let`s of one name in one scope
(`test/cases/codegen/Let.b`), while a lazy reference (section 3.5) declared
in the outer scope must keep addressing the outer variable after the inner
one is declared; with unique names a lazy reference can simply mention the
MiniC name of its base. A Core local keeps its own name if it is not yet in
use in the function and otherwise becomes `x$n` with the counter value `n`
(`local_name`); temporaries are `hint$n` (`fresh_name`: `arr$3`, `sc$7`,
...); the size parameter of `T` is `size$T` and the return buffer `ret$`.
Core names never contain `$` (checked before generating, section 3.9), but
the generator does not rely on it: every new name is tested against
`CS_Used`, and a repetition is an internal error, so the typing proof needs
only "every name in scope is among those in use" (`scope_ok`, section 8)
and no lemma about the naming scheme.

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
Datatype acyclicity (a hypothesis of the theorems) makes `size` terminate.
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
   `B_f`, is below `2^64`; and every closed type of the program has a size
   below `2^64` (typedefs are expanded by the elaborator, so a tower of
   record typedefs is a closed type and is covered here).

This is an over-approximation (a function called as `f<big, small>` and
`f<small, big>` is bounded by `(big, big)` and could be rejected although
every actual instantiation fits), which only rejects contrived programs,
and it is linear in the size of the program; the exact alternative,
enumerating every instantiation reachable from `main`, can be exponential
in the call depth, like monomorphisation.

**The pointer size bound `P`.** `type_size` depends on the pointer size,
which is a parameter of the memory model (`enc_ptr_size enc`), so the
checker evaluates every size at a pointer size `P` and the theorems take
`enc_ptr_size enc ≤ P` as a hypothesis: sizes are monotone in the pointer
size (`type_size_mono`), so `P` bounds every smaller pointer size. The
checker, the lemmas and the theorems take `P` as a variable; the literal
`8` appears in exactly one place, the constant `codegen_ptr_size_bound`
next to the call of the checker in `run_compiler` (`CodeExport.thy`). This
is a hypothesis of the theorems about the target, not an assumption about
the C implementation (section 5.2).

**As definitions (stage 4, `codegen/SizeBound.thy`).** `core_module_sizeable
P m` is the executable checker: `call_order` (Kosaraju SCCs of the call
graph, `fun_calls`; a cycle is the error `SE_CallCycle`), `compute_bounds`
(the bounds `B_f`, computed by `process_fun` in call order from the type
arguments of every call site, `term_calls`/`stmt_calls`), and
`check_fun_sizes`/`check_global_sizes`, which test `size_fits` (every
intermediate value of the size expression fits a `uint64_t`, including the
element count and the element size of a fixed array) for every type of a
function's body (`fun_types`: parameter and return types, the types of all
subterms, declared types, cast types, the type arguments and instantiated
return types of calls, `term_types`/`stmt_types`) at the bounds, and for
every global's type. `datatypes_acyclic` (`codegen/DatatypeAcyclic.thy`:
SCCs of the datatype dependency graph, self-loops included) is checked
first by `sizeable_check`, with `SE_DatatypeCycle`; `SE_TooManyCtors`
rejects a datatype with more than `2^32` constructors (so that
`dt_tags_fit` holds and the tag is one of the three C types).

**Soundness, static part (stage 4):** if the checker accepts, then (a) for
every function `g`, every call site in `g` of `f` with type arguments
`tys`, and every assignment bounded by `B_g`, `type_size` of each `tyi` is
at most `B_f(Ti)` (`sizeable_call_bound`, by monotonicity); (b) every type
of `g`'s body has size below `2^64` under any assignment bounded by `B_g`
(`sizeable_fun_type_fits`); (c) every closed type of the program has size below
`2^64` (`sizeable_global_fits`); (d) `datatypes_acyclic` holds
(`sizeable_acyclic`), and every datatype has at most `2^32` constructors (`sizeable_tags_fit`). **Dynamic part (stage 6):** "in every state of a
Core run from `main`, `IS_TyArgs` of the running function `f` is bounded by
`B_f`" is an induction over the interpreter whose only interesting case is
the call (`calleeTyArgs` in `interp_function_call`): the callee's
instantiation is the call site's syntactic type arguments under the
caller's instantiation, so (a) gives the bound. The simulation proof of
stage 6 performs that induction anyway and carries the bound as part of its
invariant (there is no "current function" in `InterpState`, so the lemma
cannot be stated without an invariant of that shape). Consequently every
size expression the generated code evaluates has a mathematical value
below `2^64`, and since every intermediate value of a monotone non-negative
expression is at most its final value, the `uint64_t` arithmetic computes
it exactly (`size_expr_eval` in `SizeExpr.thy`: if the type-variable
expressions evaluate to the assignment and `size_fits` holds, `size_expr`
evaluates to `type_size`, with no undefined step). The theorem of section 8
thus has a single conclusion, "corresponds", with no trap or abort
anywhere.

*Rejected alternative:* run-time overflow guards on every size
computation, with `abort()` on overflow and a theorem concluding
"corresponds or aborts". They are local and cheap but add a statement form
and an error outcome to MiniC that nothing else needs, weaken the theorem,
and make the generated code differ from `codegen.c`. The only argument for
them was polymorphic recursion, which Babylon does not have.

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
| `Default ty` | scalar: `ME_Int s b 0` or null; aggregate: `MS_DeclBuf tmp (max 1 |ty|); MS_Zero tmp |ty|`. Correct because the default value of every type is all-zero bytes: false, 0, null, records of defaults, the first constructor (tag 0) with the default payload, fixed arrays of defaults, empty allocatable arrays (null pointer, zero sizes). Stage 4 proves this (`default_value_rep_zero`) |

The match-compiler's output (stage 1) is handled by the `Match` row: it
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

**As definitions (stage 5, `lower_term` in `CodeGenTerm.thy`).** The table
is implemented row by row (`load_at`, `store_at`, `temp_for`,
`temp_store` and `temp_result` are the shared helpers: a scalar's result
is its value, an aggregate's its place), with these refinements:

- Buffer sizes are `buf_size |ty|`, which is `|ty|` itself when the size
  expression is syntactically positive (`expr_positive`: every literal but
  `0`, every descriptor size, products and sums of such) and `max 1 |ty|`
  otherwise, so that constant sizes print as constants rather than as
  VLAs (gcc 13 at `-O2` reported a spurious dangling pointer to a VLA
  descriptor temporary passed to an inlined function; section 11.5).
- The element address of an `ArrayProj` is `elem_addr`, built with
  `elem_offset_raw`: the raw `uint64_t` arithmetic, without the literal
  folding of `elem_offset_expr` (stage 4), because an out-of-bounds literal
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
(ghost arguments no longer exist). The unit type `{}` (the return type the
elaborator gives a procedure, with an implicit `return {}` at the end of the
body) is treated as `void`: no return buffer and `return;`. Core cannot
distinguish a procedure from a function declared `: {}`, so both must get
the same prototype; `codegen.c` was changed (October 2026) to agree, as
before then it gave an explicitly `{}`-returning function a `ret`
parameter like any other aggregate. (`test/cases/codegen/UnitReturn.b`
exercises this, including an extern.)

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

**Aliasing hypothesis.** Core binds a `ref` parameter to an address and a
*path* (`IS_Refs`) that is re-resolved on every access, and a by-value
parameter to a *copy* of the argument. MiniC passes pointers in both cases.
The two agree only if no `ref` argument overlaps another argument of the
same call: if `f(ref a[0], ref a)` reallocated `a` through its second
parameter and then wrote through its first, Core would write into the new
array while C writes into freed memory; if `f(x, ref x)` wrote through its
second parameter and then read its first, Core would see the old copy and
C the new value. Babylon's verifier rejects such calls
(`verify_aliasing` in `src/verifier_terms.c`: for every pair of arguments
of which at least one is `ref`, the two lvalue chains must not overlap,
with array indices compared by the SMT solver), but neither the Core
typechecker nor `CoreInterp` checks it. The simulation theorem therefore
needs the hypothesis that the Core run never performs such a call. Since
the hypothesis is about the run, not the program, the proposal for stage 4
is:

> **Proposal (Core change, stage 4):** in `interp_function_call`, after
> resolving the arguments, raise `RuntimeError` if two arguments, at least
> one of which is bound `Ref`, resolve to lvalues `(addr, path)` with the
> same address and with one path a prefix of the other (ignoring
> `LVPath_ArrayCast` steps). For this, by-value arguments that are lvalues
> need to be resolved too, including those with a read-only base (a
> "readable lvalue" variant of `interp_writable_lvalue`). Non-lvalue
> arguments cannot alias anything. This mirrors the verifier exactly (the
> verifier's SMT index comparison becomes an actual comparison of the
> index values) and makes the condition part of "the Core run reaches a
> normal result", exactly as stage 2 did for copies of allocated values.

The alternative, a hypothesis stated over an instrumented or trace-producing
Core interpreter, is heavier and is not recommended.

*Status (end of stage 4): implemented.* `interp_function_call`
(`CoreInterp.thy`) binds the arguments (`fold process_one_arg`) and then
runs `call_args_alias (IF_Args f) (map_args (interp_lvalue d fuel False)
state (IF_Args f) argTms)` before the contract checks and the body
(`map_args` evaluates each argument in the mode of its parameter, see
`arg_state`):

- `interp_lvalue d fuel writable state tm` is the interpreter's lvalue
  resolver (one of the mutually recursive functions; it was
  `interp_writable_lvalue`, which is now the abbreviation
  `interp_lvalue d fuel True`). The mode `writable` decides whether a
  read-only base variable (in `IS_ConstLocals`) is a `TypeError` (`True`:
  ref declarations, assignments, swaps and the `ref` arguments of a call)
  or accepted (`False`: the aliasing check, since a by-value argument may be
  a const local that a `ref` argument aliases). In either mode a global is
  `TypeError` to this resolver: globals live in `IS_Globals`, not in the
  store, so they have no address. This loses nothing. A `ref` *argument*
  cannot target a global (it must be writable); a `ref` *declaration* whose
  base is a global does not go through `interp_lvalue` at all but copies
  the value into a const local (section 3.5), so no `IS_Refs` entry ever
  points at a global; and a by-value argument that names a global is
  immutable, so it cannot be aliased by anything a callee can write. Any
  term outside `lvalue_shape` is likewise `TypeError` and takes no part in
  the check. The index terms are evaluated by `interp_term_list`
  at the fuel of the enclosing level, as before.
- `lvalues_alias`: same address and, with `LVPath_ArrayCast` steps removed
  (`strip_casts`), one path a prefix of the other (`path_prefix`); the
  index lists of `LVPath_ArrayProj` steps are compared as values.
- `args_alias args lvs`: some pair `i ≠ j` of arguments with at least one
  bound `Ref` has aliasing resolutions (`pair_alias`, `res_alias`).
- `call_args_alias args lvs`, on the list of resolutions: `Some
  InsufficientFuel` if any resolution ran out of fuel (keeps the result
  monotone in the fuel), `Some RuntimeError` if `args_alias`, else `None`;
  the call returns `Inl err` on `Some err`.

It applies to every call (extern functions included) and every pair of
arguments, ghost calls and ghost arguments included, as the verifier does.
Differences from the proposal: none in substance; the "readable lvalue"
variant is the non-writable mode of the one resolver rather than a copy of
it. (A first version had a separate copy, `lvalue_of_term`, parametrised by
the index evaluator; it was folded into `interp_lvalue` to remove the
duplication. The only cost is that the mode is an argument of the mutually
recursive definition, so the fuel and depth monotonicity inductions carry
it; every other lemma reads unchanged through the abbreviation.)

What it guarantees, and all that the simulation needs for a Core-to-Core
call, is that a `ref` argument's bytes are disjoint from those of every
other argument: a by-value argument that is an lvalue (a const local, a
cast of an lvalue, ...) may share bytes with another by-value argument or
with a local of the caller, since neither side writes them during the
call. A by-value argument that is not an lvalue shares nothing with the
caller's variables: its place is storage of its own (`lower_addr`, section
3.3), and its value is not allocated, so it reaches none of the caller's
heap blocks. The second half comes from the place/value rules (section
10): before them, `f(a, {x = a})` passed a record that held a copy of
`a`'s descriptor. It is the statement I1 of section 4, which is expected
to hold and is not yet proved. The premise of the extern contract
(`args_rep`, section 6.2) was stronger at the end of stage 4, all argument
regions pairwise disjoint; see there and risk 17 of section 9.

The dependent proofs were repaired as stage 2 did for the copy check.
Fuel and depth monotonicity (`CoreInterpFuelMono`): the non-writable
resolutions of the arguments are covered by the same induction case as the
writable ones, and agree with more fuel or depth unless one ran out of fuel
(`call_args_alias_not_fuelD`); frame, world, preservation and type
soundness need nothing new (`interp_function_call_InrE` keeps its
facts, of which there are now six; a call that succeeds passed the check,
`interp_function_call_Inr_no_alias`; the check fails only with
`InsufficientFuel` or `RuntimeError`, `call_args_alias_Some_sound`). The
two simulations carry the check across by `interp_lvalue_rel`
(`CoreInterpLvalueRel`): for a transformation of state and term that keeps
the shape of lvalues, turns non-lvalues into non-lvalues and relates the
addresses of locals, an argument that evaluates as an rvalue in both states
resolves to no lvalue in both, or to lvalues with the same path and related
addresses. Ghost erasure then uses that the erased call's argument pairs
are the full call's pairs at the non-ghost positions
(`args_alias_sublist_rel`, `call_args_alias_None_rel`,
`notghost_positions` in `CoreTyEnv`); match compilation uses the same with
the identity selection (`call_args_alias_None_map`).

**One change to the match compiler was necessary** (`MatchCompilePass.thy`,
`compile_match_term`): a non-flat match whose first arm is a wildcard
compiled to the bare arm body, so `f(ref a, match x { case _ => a; ... })`
(accepted: the match term is not an lvalue) compiled to `f(ref a, a)`,
which the check rejects, and the match-compilation simulation would have
been false. A single-leaf tree is now wrapped in a match with one wildcard
arm, as `compile_match_statement` already did for statements; a compiled
match is always a match (`compile_match_term_is_Match`), so the pass never
turns a non-lvalue into an lvalue. (`lvalue_base_name_match_compile_term`
is unchanged.) The generated C is unaffected: the extra flat match is a
test-free match that stage 5 lowers as any flat match.

With the check in place, the simulation theorem of section 8 needs no
aliasing hypothesis over the run, and `extern_rep`'s disjointness of the
`ref` regions (section 6.2) follows from the Core run reaching a normal
result.

**As definitions (stage 5, `lower_call` in `CodeGenTerm.thy`;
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
`MF_Extern = Some cname` (section 3.9) and no body. The stage 4 relation
`extern_rep` still classifies by the instantiated type (risk 19).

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
which the aliasing hypothesis makes disjoint, so the pointer stays valid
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
aggregate parameter (the caller is suspended; by the aliasing hypothesis the
callee's `ref` parameters do not overlap it). Section 4 says how the
representation relation accommodates this sharing.

**As definitions (stage 5, `CodeGenEnv.thy`, `CodeGenTerm.thy`,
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

**As definitions (stage 5, `lower_stmt`/`lower_stmts` in
`CodeGen.thy`).** As the table. The context after a `VarDecl` or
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

- scalars: `MS_Assign g lit`;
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
function-level laziness in MiniC, and its correctness is the ordinary
"stores establish the representation" lemma. Static initialiser lists
(`= {10, 0, 0, 0}`) are out, since they would fix the byte order. The cost
is that a C program that calls into the generated code without going
through its `main` sees zeroed constants; such programs are not supported.

**As definitions (stage 5, `CodeGen.thy`).** `global_decl env ty` is
`MG_Scalar cty` or `MG_Buf (buf_size |ty|)`; `global_rep` is the
corresponding `VarRep` and `global_reps` the initial `CG_Vars` of every
function body. `init_value env g ty v base` yields the stores for the
value `v` at the address `base` (leaves at their offsets, `elem_offset_expr`
with literal indices for array elements) and the extra data-buffer globals,
named `g$data$n` by `fresh_name` from the module-level state, so that they
are distinct from every function, global and other data buffer;
`lower_globals` runs it for every entry of `CM_GlobalVars` in name order
with `base = ME_AddrOf g`. Two checks beyond the scheme: the instantiated
payload type of a variant value, and the element type and element count of
a descriptor-array value, must fit (`size_fits` at the zero assignment),
because the offsets and the data buffer's size are literals, which
`program_wf` requires to fit `uint64_t`. On `core_module_sizeable` input
they always do (every closed type fits); the checks exist so that the
typing theorem needs no hypothesis about global *values*. A non-null extern
handle is `CGE_GlobalHandle`; a math value is an internal error.

### 3.8 The generated `main`

    int main(void) { <global initialisation>; <Core main>(); return 0; }

that is, an `MFun` named `main` with `MF_Ret = Some CTy_I32` whose body is
the stores of section 3.7, then `MS_Call None "<Mod>.main" []`, then
`MS_Return (Some 0)`. The name of the Core main function is a parameter of
the generator (the driver knows the root module). The Core main is a
procedure (`{}` return, no parameters, no type parameters); the generator
checks this. `run_program` in the semantics mirrors the C start-up: allocate
the globals zero-filled, call `main`, return its `int`.

**As definitions (stage 5, `CodeGen.thy`).** `main_fun mainName init`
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
drops it, and nothing in Core records it. The chosen route is a *side
map*, not a Core change: `elab_program` additionally returns a map
from the qualified Core name of each extern function to its C name
(`DF_ExternName` if given, otherwise the unqualified Babylon name, as
`get_extern_name` in `codegen.c`); `whole_program_link` is not involved
(names are qualified, so the maps of the modules are simply united); the
driver passes the map to the generator, which uses the entry for each
`CF_Body = None` function (and falls back to the unqualified name if there is
none). This keeps `CoreModule`, `InterpFun`, the linker and all their proofs
untouched, which is right because the C name is irrelevant to every theorem
(only the unverified printer consumes it). The rejected alternative, a
field `CF_ExternName :: string option` on `CoreFunction`, is more robust
against the map and the module going out of sync but touches every
construction site of `CoreFunction` in the elaborator and linker.
**As definitions (stage 5, `codegen/ExternNames.thy`).** The route taken
is a function over the parsed and renamed `BabModule list` (the input of
`elab_program`), not a change to `elab_program`: `extern_name_map mods`
collects, for every `DF_Extern` function declaration in each module's
interface and implementation, `(DF_Name df, cname)` with `cname =
DF_ExternName df` if given and the unqualified name otherwise
(`unqualify`). The renamer (`front_end/BabRenamer.thy`) has already
replaced `DF_Name` by the qualified name `Mod.name`, which is exactly the
key `elab_function_decl` (`ElabDecl.thy`) uses for `TE_Functions` and
`CM_Functions`, so the map agrees with the elaborator's naming without
touching the elaborator or any of its theorems (the string hoisting that
`elab_program` applies first does not rename functions). `run_compiler`
passes `extern_name_map babModules` to `codegen_module`, which uses the
entry of each `CF_Body = None` function and falls back to `unqualified f`
if there is none. The optional validation is done too:
`invalid_extern_names` lists the declarations whose explicit C name is not
a C identifier (non-empty; a letter, then letters, digits and `_`;
`is_valid_extern_name`, as in `src/typechecker.c`), and `run_compiler`
reports them before elaboration, which rejects
`test/cases/typechecker/ExternName.b` as expected.

*The checks before generating, as definitions (stage 5, `CodeGen.thy`).*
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
use, which include the globals: a Core parameter named like a global is
therefore rejected (as `CGE_Internal`, since elaborator output never has
one: globals are qualified `Mod.name`). Locals need no check, since
`local_name` renames one that clashes (section 3.1).

**Name clashes** (decided 2026-10-31). C has one namespace for functions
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

- *Before generating* (stage 5), the generator checks its Core input: the
  function names are distinct; no parameter, local or global has the name
  of a function; and no name contains `$`, which the generator's
  temporaries contain, so that the temporaries are fresh by construction
  rather than by a proof about a counter. Each failure is a
  structured error that the driver turns into a message. For elaborator
  output these checks cannot fail (qualified function names, no `$` in
  Babylon identifiers); proving that, so that the checks become redundant
  for the real pipeline, is deferred, and the run-time check stands in for
  the proof meanwhile.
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
  may be printed. This check is already implemented and run by
  `Main --minic` (section 11.1); the two examples pass it by `eval`.

This check replaces an earlier arrangement in which the extern C names
were part of `fun_names` in the typing judgement. That compared them with
*unmangled* MiniC names, which is the wrong comparison (it rejected local
`z` against extern `z`, which prints fine, and accepted local `z` against
extern `zz`, which does not), and it put a printer concern into the
judgement. Now the judgement is only about the MiniC namespace and
mangling stays in `MiniCPrint.thy`.


## 4. The representation relation (stage 4)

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
blocks. Stage 6's ownership invariant is phrased with `reach_blocks`.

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
which stage 6 handles with `rep_val_Array_weaken` and the descriptor
clause. `path_loc` iterates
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
per-frame part of stage 6 supplies (the generator's environment knows which
block each variable lives in), and so are the facts about `IS_Locals`,
`IS_Refs` and `IS_TyArgs`: a mutable local maps to the region of its block,
a `ref` to a pointer variable whose value is `loc_ptr` of the cell's region
and `path_loc` of its path (or to a lazy term), a type parameter to a size
variable holding `|T|` (section 3.5). MiniC may have any number of extra
blocks (temporaries; dead frames' leftovers do not exist, since scopes free
them).

*Ownership.* Because Core makes an allocated value in a value position a
`RuntimeError` (the place/value rules of section 10; stage 2 had the check
for `var`, assignment and `return` only), a normal Core run never has two
*mutable* cells holding the same allocated array; dropping one (leaving a
scope) is a leak in C and harmless to the theorem (the block simply stays
live and unreferenced).
`store_owned env enc mem store storeTyping regions root` states ownership
as: every cell is `cell_owned`, and for cells `i ≠ j` with different roots
the regions are disjoint (`regions_disjoint`, byte ranges in the same block
do not overlap) and the reachable heap blocks are disjoint. The *root map*
`root :: nat ⇒ nat` is the exception for sharing: a cell created by
`bind_const_local` (a by-value parameter, a `Let` variable, a `ref` to a
read-only base) may share its region and heap blocks with the cell it was
copied from, and has that cell's root; every other cell is its own root.
`globals_owned` gives the globals their own blocks (offset 0), distinct
from each other, from every cell's region and from every reachable heap
block. Sharing is sound because such a const cell and its origin are never
written while both are live: a `Let` body is pure; a by-value parameter's
origin belongs to a suspended caller and (aliasing hypothesis) is not
reachable through the callee's `ref` parameters; a read-only base is never
written. The invariant that the simulation maintains is therefore
`writable_unshared root W n`: every cell in `W` (the set of locations
writable from the current frame: its mutable cells and its `ref` targets)
is its own root and no other cell has it as root, which every statement
form preserves and every call establishes for the callee. Nothing is
proved about `writable_unshared` in this stage.

*What the place/value rules change here* (an interim note of 2026-11-29;
stage 6 is to work it out and rewrite this part). The paragraph above
speaks of "the cell it was copied from", as if a const cell always had
one origin. When it was written that was not so. A term that is not an
lvalue could hold an allocated value: the temporary of `{f = a, g = b}`
was a byte copy of two descriptors, so a const cell bound to it (a
by-value parameter, a `Let` variable) shared heap blocks with two cells,
and no assignment of roots satisfied `store_owned`. The rules of section
10 remove that case, in two steps:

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
  definition; not a lemma).
- The place that `lower_addr` gives for a term that is not an lvalue is
  never inside the storage of a variable (section 3.3).

So a const cell bound to a term that is not an lvalue is bound to a
temporary, shares with no other cell, and can be its own root. A const
cell bound to an lvalue is a name for the place of that lvalue, and an
lvalue has one base cell: that cell is the root. The region is in
general a sub-range of the root's (`let x = a.f in ...`) or lies in a
heap block that the root reaches (`let x = a[i] in ...` with `a: T[*]`).
One root per cell is therefore expected to be enough. What is not
established:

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

A by-value *scalar* parameter is a genuine copy (C passes it by value) and
needs no exception.


## 5. The C dialect

### 5.1 Standard version

**Target: C99** (ISO/IEC 9899:1999), with the explicit assumptions A1 to A8
below. Reasons:

- `docs/c-interface.md`, `Array.c` and `Test.c` already assume C99
  (`<stdint.h>`, `<stdbool.h>`, `SIZE_MAX`), and the existing compiler
  (`src/codegen.c`) targets "C99 or later" with the same assumption list,
  so this is the established baseline of the project.
- The generated code needs variable-length arrays for temporaries and
  locals of generic type. VLAs are mandatory in C99; C11 and C17 make them
  optional (`__STDC_NO_VLA__`), and C23 makes variably-modified *types*
  mandatory but automatic VLA *objects* still optional. So a later standard
  would not reduce the assumption list here; it would add one.
- C23 would make two's complement a theorem of the standard and remove A2,
  but C23 toolchains are not yet universal (the sandbox's gcc 13 has only
  partial `-std=c2x` support) and every target the project cares about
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
- **A8. `memmove`, `memset` and the pointer arithmetic the printer emits
  behave as the standard says** (no assumption beyond C99, listed so that
  the list is complete: the generated code uses no other library
  functions, and all pointer arithmetic stays inside one object).

Not assumed: anything about `sizeof(int)`, `sizeof(void*)` (a parameter),
endianness (abstract encoding), alignment (every multi-byte access to a
buffer goes through `memmove`/`memcpy`), anything about strict aliasing or
effective types (C99 6.5p6-7: every access through a pointer is a
character-type access, which is always permitted, and the only typed
accesses are to scalar variables at their declared type; see P1 below and
section 2.5), the result of out-of-range conversion to a signed type (UB in
MiniC; never performed by a Core run that reaches a normal result), unsigned
wrap-around (UB in MiniC; never relied on), the value of an uninitialised
object (UB to decode).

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
  `codegen.c` already follows this convention everywhere (`memmove` for
  reads through `ref` parameters and lazy references, `memcpy` for field
  and element reads, the shift helpers of section 5.3), and so does
  `Array.c` for descriptors.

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

keyed by the Core function name in the interpreter's context
(`MC_Externs`). It receives the world, the whole memory and the argument
values exactly as C would (return-buffer pointer first, then one `uint64_t`
per type parameter, then the arguments: scalars by value, aggregates and
`ref`s as pointers), and returns the new world, the new memory and the
scalar result (`None` for void). `None` overall means the call was outside
the model's precondition (for example a dangling pointer argument) and is
undefined behaviour. The model may read and write memory through the
pointers it was given and may allocate and free heap blocks; this is what
`alloc_array` and `free_array` do. `MiniCExample.thy` contains models of
`alloc_array`, `free_array` and the `print_*` functions of `Test.c` written
in this style (a `print_*` model appends to a world that is a list of
printed values); supplying a model is a few lines per function.

### 6.2 The hypothesis of the final theorem: `extern_rep`

Defined in `codegen/StateRep.thy`, for an extern `f` with Core
implementation `E :: 'w ExternFunc`, MiniC model `M :: 'w MExtern` and
`FunInfo` `info`:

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

*Stage 5 changed two things here (decided 2026-11-06; risks 17 and 18 of
section 9).* The first version of `args_rep` required all pointer argument
regions to be pairwise disjoint, which is stronger than what the aliasing
check of section 3.4 provides: the check only separates each `ref`
argument from the other arguments, and lets by-value arguments share bytes
with each other and with the caller's locals (`f(x, x)`, or
`f(cast<T[n]>(a), a[0])` with `a` allocatable, are fine in Core and pass
the check). Since the generated call site passes the *place* of a by-value
aggregate argument (no copy, section 3.4), `f(x, x)` to an extern would
have built an `as` on which `args_rep` was false, and the contract would
have given nothing. `args_rep` now requires `protected_disjoint`: the
regions are listed with a flag (the return region and the `ref` regions
are protected, by-value aggregates are not), and a protected region must
be disjoint from every other region in the list. This is exactly what the
aliasing check guarantees, `mem_agrees_outside` and `results_rep` only
ever mention the protected regions, and an extern cannot write a by-value
argument, so no model needs more.

The first version of `results_rep` was, conversely, too weak for a `ref`
parameter of incomplete array type. For `ext(ref x: T[])` called with a
`T[*]` cell the `ref` region is the cell's own descriptor (the cast keeps
the location, section 4), and Core writes the extern's new value back
through the cast (`apply_ref_updates`), keeping the sizes. `results_rep`
only asked that the region represent that value, own its blocks and reach
nothing but fresh or previously reached blocks, so a model could have left
a descriptor pointing at a fresh block or at an interior offset of the old
data block, and the `T[*]` cell would no longer have owned a block it can
free: this is the whole write through an ownership-dropping cast that
`path_casts_ok` excludes, and the only one executable Core can perform
(risk 15). The clause added says that for a `ref` parameter whose type has
a `CoreDim_Unknown` dimension the bytes of the `ref` region are the same
in `mem'` as in `mem`; the extern may change only the contents of the
data block. (Only the top-level dimensions matter: a record with a `T[]`
field cannot be the type of an executable cell, since array casts apply
only at the top of a type.)

*A gap found in stage 5, left for stage 6 (risk 19):* `arg_rep` and
`ret_by_buffer` decide "scalar or pointer" by the *instantiated* type,
whereas the C prototype of a generic extern (and the generated call site,
section 3.4) decides by the *declared* type: `ext<T>(x: T)` called at
`i32` passes a `char *` to the bytes of the `i32`, and a declared return
type `T` always goes through the return buffer. `extern_rep` is therefore
stated wrongly for an extern with a by-value parameter or return of
type-variable type instantiated at a scalar; no extern in the test suite
has one (`alloc_array<T>` takes `ref array: T[*]`). The fix is to compute
the kinds from `FI_TmArgs`/`FI_ReturnType` before substitution, as the
generator does (`param_by_ptr`, `ret_kind` in `CodeGenEnv.thy`).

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
the aliasing hypothesis, so the two agree.

*Sanity check.* `print_i32_extern_rep`: the model `print_int_model` of
`MiniCExample.thy` satisfies `extern_rep` against the Core function
`print_i32_core` (one by-value `i32`, unit result, the world extended by
the printed line) with the obvious `FunInfo`. `alloc_array`'s model was not
attempted in this stage: its proof needs `mem_alloc`'s fresh block, the
descriptor stores through `mem_store`, and the zero-filled block as the
representation of `default_value` elements (`default_value_rep_zero`),
i.e. a page of memory-model lemmas that stage 6 will need anyway; nothing
in the definition is known to be in its way (risk 7).


## 7. The example (`MiniCExample.thy`)

The hand-written program `example_prog` exercises every feature the
deliverable lists, written exactly as the generator of section 3 would
write it (names unmangled, sizes as expressions):

- a record `{x: i32, y: i32}` (8 bytes) built field by field;
- a variant `Shape = Circle(i32) | Rect({x: i32, y: i32})` (1 + 8 bytes),
  constructed with `Rect`, matched with an `if` chain on the tag;
- a fixed array `i32[3]` built with stores and summed by a loop;
- an allocatable array `i32[*]` (descriptor of `ptrsize + 8` bytes),
  allocated by the extern `alloc_array`, filled, summed with a generic
  function, and freed by `free_array`;
- a generic function `sum_bytes<T>(size$T, p: char*, n: u64): u64` that
  walks an array of `n` elements of size `size$T` and adds up the first
  byte of each element (it uses only the size, as generic code must);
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

The typing theorem is proved (stage 5, `codegen/CodeGenTyping.thy`); the
simulation theorem is written out as it is expected to be stated in stage
6. `state_rep` (the per-frame part on top of `state_rep_store`) does not
exist yet; `rep_val`, `extern_rep`, `hmap`
(section 4, 6.2), `datatypes_acyclic` (every datatype is non-recursive) and
`core_module_sizeable P m` (the static size bound of section 3.2 at pointer
size `P`, which includes acyclicity of the call graph and of the datatypes,
the tag-size bound, and the facts that every closed type of the program and
every type of a body has a byte size below `2^64` at the bounds) are stage
4's; `sizeable_check` in `run_compiler` establishes
`core_module_sizeable codegen_ptr_size_bound m`, and `enc_ptr_size enc ≤ P`
is the hypothesis that connects it to the encoding. The aliasing condition
is written as a `RuntimeError` of the Core check (section 3.4), so it is
covered by "normal result". The name checks of section 3.9 are inside
`codegen_module` (it returns `Inl` of a `CGError` when one fails) and
`extern_clashes` runs on its output in the driver, so neither appears as a
hypothesis.

    theorem codegen_well_typed:                   (* proved, stage 5 *)
      assumes "core_module_well_typed m"
          and "core_module_closed m"
          and "core_module_ghost_free m"
          and "CM_TypeSubst m = fmempty"            (* normalized *)
          and "core_module_sizeable P m"            (* implies datatypes_acyclic (CM_TyEnv m) *)
          and "codegen_module cnames mainName m = Inr prog"
      shows "program_wf prog" and "program_well_typed prog"

Compared with the statement planned for it, two hypotheses turned out to
be unnecessary: `core_module_flat m` (the lowering of a match is typed
whether or not the patterns are flat; flatness matters to the simulation,
not to typing) and the facts about `mainName`'s signature, which the
generator checks itself (`check_main`, section 3.8). `P` is arbitrary:
the proof only uses that every type the generator takes the size of fits
at pointer size `0` and the zero assignment (`fits`), which
`core_module_sizeable P m` gives for every `P` by anti-monotonicity, and
every literal size the generated code contains is such a size.

*How it is proved* (the theories of the table at the top). The invariant
`cg_ok prog E cg` (`CodeGenTypingInv.thy`) relates the generator's
environment to the Core context and a MiniC typing environment `E`: the
context is well formed, the size parameter `size$T` of every type variable
in scope is in `E` (`sizes_in`), every Core variable's representation is
typed in `E` for the variable's Core type (`rep_ok`, with `ll_ok` for lazy
lvalues: every node well kinded and of fitting size, the index variables
`uint64_t`), `CG_Ret` is the kind of the context's return type with `ret$`
in `E` when it is `RK_Buf`, the return type fits, every datatype's tags fit,
and the program has every function of the signature table with the
prototype of section 3.4 (`prog_ok`). This is the static half of the
per-frame relation stage 6 needs. `scope_ok prog sc st` says that every
name of the MiniC scope `sc`, and every function name, is in `CS_Used st`,
so that every fresh name can be declared; `lowered_ok prog rt sc st S st'
sc'` is the conclusion every lowering lemma has: `stmts_ok` accepts `S`
from `sc` to `sc'` at return type `rt`, the environment only grows
(`env_le`), `scope_ok` holds again, `S` is `stmts_wf` in and out of loops,
and `CS_Used` grew. The term theorem `lower_ok` (`CodeGenTypingTerm.thy`)
proves `lt_ok`/`la_ok`/`lc_ok` (for `lower_term`, `lower_addr`,
`lower_call`: under `cg_ok`, `scope_ok` and `term_fits`, the lowering of a
well-typed term gives `lowered_ok` statements and a result of type
`res_cty ty`, the scalar type or `char *`) by mutual induction over the
lowering functions, one lemma per term form; the statement theorem
`lower_stmt_ok_all` (`CodeGenTypingStmt.thy`) likewise proves `ls_ok`/
`lss_ok` (the lowered statements are `lowered_ok` and the new environment
satisfies `cg_ok` for the typechecker's new context), one lemma per
statement form, with a side theory showing that `term_types`/`stmt_types`
and the typing of ghost-free statements are invariant under the
proof-top-level flag (stage 4's `stmt_types` keeps the environment for a
`Block` body while the typechecker clears `TE_ProofTopLevel`). The size
facts `term_fits`/`stmt_fits`/`stmts_fits` (every type in `term_types`/
`stmt_types` fits) come from `sizeable_fun_type_fits`. `CodeGenTyping.thy`
does the module: `init_value_ok`/`init_value_names` (a global value's
stores are typed in any environment that has its data buffers; the buffer
names are fresh and distinct), `fun_cg_ok` (the invariant at the start of a
body: globals through `globals_env prog`, parameters through
`fun_params`), `lower_function_ok` (`fun_ok` and `fun_wf`),
`lower_globals_names`/`lower_globals_init_ok` (the generated globals are
distinct and each is a Core global or a fresh data buffer), and the
theorem, in which `prog_ok` follows from `lower_functions` producing one
function per entry of `CM_Functions` and the generated `main` is typed
from `pure_ok` of the initialisation statements.

    theorem codegen_correct:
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
influences which copies are `RuntimeError`s, and the hypothesis is a normal
result. Non-termination, `TypeError`, `RuntimeError` and
`InsufficientFuel` of the Core run are out of scope, as the task says.

*The mode* (added 2026-11-29). Since the place/value rules (section 10)
the interpreter's state has a field `IS_Ghost`, and `NotGhost` there means
that executable code is being run; it is in that mode that
`value_position` makes its check. The theorem needs no hypothesis about
it: `make_interp_state` gives a state in `NotGhost` mode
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


## 9. Risks for stages 4 to 6 and how the design mitigates them

1. **Aliasing between call arguments** (section 3.4). Core and C disagree on
   aliased `ref`/value arguments. Mitigation: the Core runtime check, so
   the condition becomes part of "normal result". Status: implemented in
   stage 4 (`call_args_alias` in `interp_function_call`), with every
   dependent proof repaired. Discharged, with one new fact learned: the
   check is sensitive to which arguments are lvalues, so a Core-to-Core
   pass must not turn a non-lvalue argument into an lvalue; the match
   compiler did, for a single-leaf match term, and was changed (section
   3.4). Any future pass (and stage 5's own treatment of by-value
   aggregate arguments, which passes the place of an lvalue argument
   without a copy) must keep this property. Stage 5: `lower_addr`
   materialises every non-lvalue argument in a temporary by construction
   (section 3.4), so the generator keeps it. (This was not true of an
   aggregate `Let` until `lower_addr` was changed to copy its result; see
   section 3.3.)
2. **Size overflow in generic code** (section 3.2). The `uint64_t` size
   arithmetic of a generic function could wrap for an instantiation at a
   huge type. Mitigation: the static bound `core_module_sizeable`, checked
   by an executable function over the module (`SizeBound.thy`); its static
   soundness (the bounds are consistent along every call site, every type
   fits at the bounds) is proved; the dynamic part, that every
   instantiation a Core run performs respects the bounds, is one case (the
   call) of stage 6's invariant (section 3.2). Reduced to that case.
3. **Sharing between const cells and their origins** (sections 3.5, 4). The
   representation relation cannot be a plain injection from cells to
   regions. Mitigation: `store_owned` takes a root map (cells with the same
   root may share, others are disjoint in regions and heap blocks) and
   `writable_unshared` states the invariant (`StateRep.thy`); the
   alternative (copy by-value aggregates and `Let` values into fresh
   regions) removes region sharing but not heap-block sharing, so it would
   not simplify the invariant and would cost a copy per call. Defined, not
   yet used. Since the place/value rules (section 10) the case that made
   one root per cell doubtful, a temporary that reaches the heap blocks of
   two cells, no longer arises in a normal run; the interim note at the
   end of "Ownership" in section 4 says what is expected now and what is
   still to be established.
4. **Undefined payload bytes of variants.** A model that made every read of
   an undefined byte UB would break at the first variant copy. Mitigation:
   `MB_Undef` is copyable; only decoding is UB; the relation's `junk`.
   The generated code marks the bytes after a variant's payload undefined
   with `MS_Uninit` (section 3.3), so variant copies do copy undefined
   bytes, which the semantics defines; the printer may zero them in C
   (section 11.2), which the semantics need not know about, since zero
   bytes are among the C states that `MB_Undef` stands for.
5. **Lazy references** (section 3.5). The generator's environment, not
   MiniC, carries them; the proof must relate a Core `(addr, path)` to a
   recomputed address. Mitigation: freeze indices as Core does; the path
   resolution lemmas (`path_loc_sound_conj`, `path_update_sound`, section
   4) are proved, in-place and through descriptors, for reads and updates.
   Stage 5 defined them (`LazyLv`, `needs_lazy`, `freeze_lvalue`,
   `lazy_addr`, section 3.5) and proved their typing (`ll_ok`); the
   semantic correspondence is stage 6's. Reduced to that.
6. **Fuel.** Core and MiniC fuel are unrelated. Mitigation: the theorem is
   existential in MiniC fuel; `MiniCFuelMono.thy` gives monotonicity, and
   the simulation lemmas are stated as "for some fuel", combined with
   monotonicity when composing.
7. **Extern hypothesis strength** (section 6.2). Too weak and the array
   lemmas fail (e.g. without the frame condition a `print` could clobber a
   local); too strong and `Array.c` does not satisfy it (e.g. requiring
   `calloc(0, n)` to return null, which C does not promise). Mitigation:
   the hypothesis demands only a frame condition and representation of the
   results. Representation does constrain the zero-element case (the data
   pointer of an array with no elements is null, section 4), but no
   allocator has to get that from `calloc`: `Test.c` stores `NULL` itself
   when a dimension is zero, and an empty allocation is outside the
   precondition of `Array.c`'s functions. The comparison of section 11.4
   against the real `Array.c`/`Test.c` is the sanity check (both allocation
   conventions, `Test.c`'s `void` one and `Array.c`'s `bool` one, run
   correctly against the models of `MiniCExample.thy`). `extern_rep` is
   defined and `print_i32`'s model satisfies it; `alloc_array`'s model is
   not yet shown to (section 6.2), so the risk is reduced, not discharged.
8. **Integer promotion and `int` width.** Mitigation: MiniC arithmetic is
   mathematical with a fits check, Core guarantees the fit, and the only
   promotion-sensitive operations (shifts) go through the helpers of
   section 5.3 under A2/A5. (The fits check of `CB_Mod` is on the quotient
   as well as on the remainder, at every width, so that it does not depend
   on whether C promotes the operands; section 10.)
9. **Default values are all-zero bytes.** The `Default` lowering relies on
   it. Mitigation: `valid_encoding` has the zero law, `encode_ptr` null is
   zero bytes, and `default_value_rep_zero` (`RepValDefault.thy`) is
   proved by induction over the fuel. Discharged (under the hypotheses
   listed in section 4, all of which stage 6 has).
10. **Datatype and call-graph acyclicity / sizes.** `size` of a recursive
    datatype would not terminate, and the size bound of section 3.2 needs
    a topological order of the functions. Mitigation: `datatypes_acyclic`
    hypothesis, and the `core_module_sizeable` checker computes the
    function order itself and fails on a cycle. The elaborator rejects
    recursive functions and recursive datatypes (`check_sccs` covers
    datatype declarations through `bab_declaration_names`;
    `test/cases/typechecker/Datatype.b`); the pipeline runs the checks
    anyway (section 3.9), so no elaborator proof is needed. Discharged.
11. **The printer** is unverified; precedence, integer literal syntax
    (`INT64_MIN`), integer promotion, the shift helpers and the aliasing
    obligation P1 of section 5.2 are all places for silent errors (the
    mangling is the one part of the printer with theorems: it is injective
    and never produces a reserved name, section 11.2). Printing
    `ME_Load`/`MS_Store` as typed dereferences instead of `memcpy` would make
    nearly every generated function violate C99 6.5p7 (every field read
    comes out of a `char` buffer), which gcc at `-O2` does exploit, while
    leaving the Isabelle side unchanged. Mitigation (section 11.2): the MiniC
    AST is small and the printer parenthesises everything, casts every
    arithmetic result to its MiniC type, prints every literal with its
    type's macro, and implements P1 by helper functions, so each rule is one
    line of `MiniCPrint.thy`; the examples are compiled with `-Wall -Wextra
    -pedantic -Werror` at `-O0` and `-O2` under three standards and compared
    with the interpreter byte for byte (section 11.4); from stage 5 on the
    codegen tests in `test/cases/codegen` are an independent oracle (all
    67 pass; section 11.5). Known gaps are listed in section 11.2 (reserved
    identifiers) and 11.3. Reduced.
12. **Zero-sized aggregates** (`{}`, `T[0]`). C forbids zero-length arrays.
    Mitigation: every buffer declaration uses `max 1 |ty|` (`buf_size`,
    section 3.3, which omits the `max` when the size is syntactically
    positive); copies of 0 bytes are fine, provided that both pointers are
    valid (`memmove(d, NULL, 0)` is undefined in C, and `MS_Copy` likewise),
    so the place of a zero-sized value must never be null: the one cast
    that could make it so, from an empty descriptor to a fixed array type
    with a zero dimension, gives the address of the descriptor instead of
    its null data pointer (`cast_place`, section 3.3); the unit type is
    `void` in signatures. Discharged for typing (`buf_size_ok`).
13. **Evaluation of `CoreTm_Var` for a `ref` with an invalid path** (e.g. a
    re-tagged variant) is a `RuntimeError` in Core, so excluded; but the
    proof must show the generated load is then never executed, which it is,
    because the lowering reads through the pointer exactly where Core
    resolves the path.
14. **Extern handles.** `hmap` must be a single injection for the whole run,
    so an extern cannot "return the same handle as a different pointer".
    Mitigation: `hmap` is a parameter of the theorem, shared by all
    `extern_rep` instances.
15. **Whole-array assignment through an ownership-dropping cast** (new,
    stage 4; section 4; resolved for Babylon code, open for externs). A
    `ref r: T[]` bound to a cast of a `T[*]` cell keeps the cell's location
    (same-category cast); `r = x` with `x` a `T[]` value would make Core
    copy `x`'s elements into the `T[*]` cell while C copies `x`'s
    descriptor, so the cell would no longer own its data.
    `path_update_sound` excludes exactly this case (`path_casts_ok`).
    *Resolution.* Core cannot express the write in executable code: a
    non-ghost `CoreStmt_Assign`, `AssignCall` or `Swap` requires the
    lvalue's type to be complete (`core_statement_type`,
    `is_complete_type`: no `CoreDim_Unknown`), and the lvalue at an
    ownership-dropping cast (`T[*]` to `T[]`, the only such cast under
    `dim_cast_ok`) has type `T[]`. Any further step either indexes into
    the elements (an update in the heap data, which `path_casts_ok`
    admits) or is a `T[]`-to-`T[n]` cast, which changes category and so
    is the descriptor-to-fixed case of section 3.3, not this one. Ghost
    code may assign at `T[]` (the interpreter then keeps the runtime
    sizes, `update_value_at_path`), but ghost code is erased before
    generation. The elaborator cannot produce the case either: it puts an
    array cast in lvalue position only as the `ref` argument of an impure
    call (`apply_call_coercions`, `check_ref_args`); `BabTm_Cast` admits
    numeric targets only, a `ref` declaration takes no coercion, and
    `elab_assign_pure`, `elab_assign_impure` and `elab_swap` reject an
    incomplete lhs in executable code, as does the C compiler. *What
    remains.* The write-back of a `ref` parameter after an extern call
    (`apply_ref_updates`) is a whole write through the cast in executable
    Core, so `results_rep` must say that an extern leaves the descriptor
    of a `T[]` `ref` unchanged (section 6.2, risk 18).
16. **Pipeline order** (found in stage 4, section 10). Ghost erasure must
    run on the normalized module: a datatype whose payload is an abstract
    type realized by a runtime type is ghost until the substitution is
    applied, and erasing first deleted it. Fixed in `run_compiler`; the
    size checker found it because it types every erased body.
17. **Extern argument disjointness** (found in stage 4, section 6.2). The
    extern premise `args_rep` required all pointer argument regions to be
    pairwise disjoint, by-value aggregates included, but the aliasing check
    only separates `ref` arguments from the others, and the call site
    passes the place of a by-value aggregate without copying. An extern
    call `f(x, x)` therefore satisfied Core but not `args_rep`.
    *Discharged in stage 5:* `args_rep` now requires `protected_disjoint`,
    "each `ref` region and the return region is disjoint from every other
    region" (`mem_agrees_outside` and `results_rep` only ever mention
    those), which is exactly what the aliasing check guarantees;
    `print_i32_extern_rep` is re-proved.
18. **Extern write-back through an ownership-dropping cast** (found in
    stage 4 while resolving risk 15; section 6.2). For `ext(ref x: T[])`
    called with a `T[*]` cell, Core writes the extern's new value for `x`
    back through a path ending in the cast (`apply_ref_updates`, sizes
    preserved by `update_value_at_path`), and MiniC passes the cell's own
    descriptor as the `ref` region. `results_rep` let the model put any
    descriptor there that represents the new value and reaches only
    fresh or previously reached blocks, e.g. a fresh block or an interior
    offset of the old one; the `T[*]` cell would then no longer own a
    freeable block, which is the case `path_casts_ok` excludes.
    *Discharged in stage 5:* `results_rep` now says that for a `ref`
    parameter whose type has a `CoreDim_Unknown` dimension
    (`has_unknown_dim`) the bytes of the `ref` region are unchanged (the
    extern writes elements, not the descriptor). A C extern cannot do
    otherwise anyway, since it does not know whether the descriptor it was
    handed is resizable.
19. **Scalar-instantiated generic extern parameters** (found in stage 5,
    section 6.2). `arg_rep`/`ret_by_buffer` classify an argument by its
    instantiated type, the C prototype by the declared one; `extern_rep`
    is wrong for `ext<T>(x: T)` at `T = i32`. No test has such an extern.
    To fix in stage 6 by classifying with the declared types, as the
    generator does.
20. **Parameters named like globals** (found in stage 5, section 3.9). The
    generator keeps a parameter's Core name as its MiniC name and reserves
    it against every name in use, globals included, so a Core function
    whose parameter has a global's name is rejected (`CGE_Internal`).
    Elaborator output cannot have one (globals are qualified `Mod.name`,
    parameters are not), so no test is affected; if Core ever allows it,
    `lower_function` can rename the parameter as `local_name` renames a
    local, at the cost of the C prototype's parameter names.


## 10. Proposals for changes outside this directory, and deferred items

Implemented in stage 4: the argument aliasing check in `CoreInterp`
(section 3.4), with the match compiler's single-leaf term matches wrapped
in a one-arm match so that the pass keeps non-lvalues non-lvalues (section
3.4); the `core_module_sizeable`/`datatypes_acyclic`
checks run in `run_compiler` (`CodeExport.thy`, after match compilation,
with user-level messages), and the pipeline now normalizes the linked
module (`normalize_module`) *before* ghost erasure: erasing first deleted
every datatype whose payload is an abstract type realized by a runtime type
(such a datatype counts as ghost until the substitution is applied), which
broke six test programs once the size checker typed the erased bodies; the
erasure and match-compilation theorems assume a normalized module anyway.

Implemented in stage 5: the extern C-name map, as a function over the
renamed modules rather than a change to `elab_program` (section 3.9,
`ExternNames.thy`), with the validity check of explicit C names; the
checks of section 3.9 inside `codegen_module`; the driver option `-o`
and the end-to-end test (section 11.5). Found in stage 5 (the elaborator
could not change in that stage) and fixed afterwards:

- **`<==` chains associated the wrong way in the elaborator.**
  `process_binop_chain` (`ElabTerm.thy`) right-associated a chain
  `A <== B <== C` as `A <== (B <== C)`, whereas the C compiler reverses the
  chain and then right-associates (`break_implies_chain` in
  `src/typechecker.c`), i.e. `C ==> (B ==> A)`, so the chain is
  left-associative. The constants `imp_by_left_assoc` and `imp_by_4` of
  `test/cases/codegen/Bitwise.b` therefore evaluated to `false` instead of
  `true` under the Isabelle pipeline. `process_binop_chain` now folds a
  `<==` chain to the left (`fold_binop_left`), which gives
  `C ==> (B ==> A)`; only `==>` chains go through `fold_implies_right`.

Fixed between stages 5 and 6 (before the simulation proof, so that the
interpreter is the semantics we want and both compilers implement it).
The first, the third, the fourth and the fifth are changes to Core's
semantics, and the fourth also changes Core's typing and syntax and both
code generators. The second and the sixth change the code generators
only:

- **An assignment from a call evaluates the right-hand side first.** For
  `lv = f(args);` where the call has side effects (in Core,
  `CoreStmt_AssignCall`; it is the only statement in which the order of two
  evaluations can be observed, since index expressions and arguments are
  pure and an impure call can only be a whole right-hand side), the four
  components disagreed. The verifier (`verify_assign_stmt`) translates the
  call and then builds the reference chain of the lhs in the state after
  it; `interp_statement` resolved the lhs with `interp_lvalue` *before* the
  call and stored at the remembered `(addr, path)`; the generator followed
  the interpreter (it froze the index expressions of the lhs with
  `freeze_lvalue` before the call); and `src/codegen.c` generated the lhs
  before the rhs, so whatever the lhs needed as a preliminary statement (a
  load through a `ref`, the data pointer of an allocatable array) ran
  before the call and the rest after it. So for `a[i] = f(i);`, with `f`
  setting a `ref` parameter `i` of the caller, a verified program stored
  to the element selected by the old `i`, possibly out of bounds, under
  both compilers. The rule, decided by the project owner on 2026-11-11, is
  the verifier's (as in Rust and Python, not Java): run the call, including
  the write-back of its `ref` arguments; apply the cast; resolve the lhs
  *in the state after the call*; store. `interp_statement`'s `AssignCall`
  equation was reordered accordingly (no theorem statement changed: type
  soundness, fuel and depth monotonicity, the frame, static-parts and world
  lemmas, ghost invisibility, the erasure simulation and the match-compiler
  simulation were re-proved with the lvalue fact taken at the post-call
  state), `lower_stmt` now stores through `lower_store` after the call
  (section 3.6; `store_lazy` is gone), and `codegen_assign_stmt` in
  `src/codegen.c` evaluates a call rhs into a temporary (or, for an
  aggregate result, takes a pointer to its buffer) as completed C
  statements before generating any part of the lhs. A `ref` *local* is
  unaffected: it is resolved when it is declared (section 3.5), so `ref r =
  a[i]; r = f(i);` still stores to the element selected at the
  declaration. `CoreStmt_Assign` is unchanged (its rhs is pure). The
  agreement with the verifier is by inspection, not by proof (nothing about
  the verifier is formalised). Test: `test/cases/codegen/AssignCallOrder.b`.
- **A swap resolves both operands before it writes either.** For
  `swap lv1, lv2;` the verifier (`verify_swap_stmt`) builds both reference
  chains and then updates through them, and `interp_statement` resolves
  both lvalues with `interp_lvalue` in the state before the swap and then
  exchanges the values at the two `(addr, path)`s (`perform_swap`). Both
  compilers instead evaluated the address of one operand again after the
  first store, and that address can depend on what the other operand
  holds (an index, or the data pointer of a descriptor): the generator
  emitted `tmp = *a1; *a1 = *a2; *a2 = tmp` with `a1` and `a2` as
  *expressions*, so `a2` was evaluated in the state after the store to
  `a1` (wrong for `swap i, a[i]`), and `codegen_swap_stmt` in
  `src/codegen.c` generated `tmp = rhs; rhs = lhs; lhs = tmp`, with the
  lhs generated again after the rhs was written (wrong for `swap a[i],
  i`). A verified program could therefore exchange with the wrong element
  or store out of bounds, under one compiler or the other. Core and the
  verifier were right and are unchanged (the language reference described
  a third reading, `tmp = e1; e1 = e2; e2 = tmp`, and was corrected). The
  generator now holds both addresses in pointer variables before the
  first store (section 3.6; `bind_addr`), and `codegen_swap_stmt`
  generates `tmp = B; B = A; A = tmp` with the address of `A` computed
  beforehand into a pointer temporary, unless `A` is a plain variable
  (not a lazy reference), whose address cannot change; when exactly one
  operand is a plain variable it is taken as `A`. Tests:
  `test/cases/codegen/SwapOrder.b` and `test/cases/verifier/SwapOrder.b`.
- **`%` is defined only when `/` is.** For `a % b` at a finite integer
  type the verifier uses the precondition of `/` (`$can_div_<ty>`: `b` is
  not zero, and at a signed type not both `a = MIN` and `b = -1`; the
  comment in `test/cases/verifier/Division.b` says why). `eval_binop`
  required only a non-zero divisor and a result that fits, so `MIN % -1`
  was a normal Core run with the value 0; MiniC's `CB_Mod` agreed with
  Core; and the printer prints `CB_Mod` as C's `%`, which C11 6.5.5p6
  leaves undefined when the quotient is not representable (on x86 the
  division instruction traps: the output of the Isabelle compiler for `x %
  y` with `x = INT32_MIN` and `y = -1` died with `SIGFPE` at `-O0` and
  printed 0 at `-O2`). So the claim of section 2.5, that C defines
  everything MiniC defines and in the same way, was false for this one
  operation, at `int32_t` and `int64_t` (C promotes narrower operands to
  `int`, where the result is 0). No verified program was affected. The
  rule, decided by the project owner on 2026-11-12, is the verifier's.
  `CoreBinop_Modulo` is a `RuntimeError` whenever the quotient does not
  fit (its equation applies `generic_integer_binop tdiv` first and keeps
  the error; the mathematical `int` is unaffected), and `eval_int_binop`
  gives `None` for `CB_Mod` when `c_tdiv i1 i2` does not fit the type; the
  generated C is unchanged. The rule is the same at every width, so at
  `int8_t` and `int16_t` MiniC is stricter than C. In
  `CoreInterpLemmas.thy`, `tdiv_fits_iff` proves that for operands of the
  type and a non-zero divisor the quotient fails to fit only for `MIN /
  -1` at a signed type,
  `tmod_fits` that the remainder always fits, and
  `eval_binop_Modulo_finite` restates the new equation in the verifier's
  terms. Type soundness (`eval_binop_sound_finite`) was re-proved; no
  theorem statement changed. Compile-time constants follow the rule: the
  elaborator evaluates them with `eval_binop` (`ConstFold.thy`), and
  `src/eval_const.c`, which rejected `INT64_MIN % -1` but folded the
  narrower cases to 0, now checks the quotient against the type of the
  term (`modulo_quotient_overflows`). Tests:
  `test/cases/typechecker/ConstModOverflow.b`, and
  `test/cases/codegen/ModBoundary.b` for the operand pairs next to the
  forbidden one, at run time.
- **A value position does not hold an allocated value (the place/value
  rules).** Core binds a by-value parameter to a copy of the argument, and
  both compilers pass an aggregate argument as a pointer. For an argument
  that is an lvalue the aliasing check makes that sound (section 3.4). For
  an argument that is not an lvalue nothing did. With `f(ref a: i32[*], r:
  R)`, `R = {x: i32[*]}` and `a` allocated, `f(a, {x = a})` passed a
  record whose field was a byte copy of `a`'s descriptor, so a write
  through `a` in the callee showed through `r`. With `f(ref a: P, b: P)`,
  `f(a, let n = 1 in a)` passed the address of `a` twice, although
  nothing is allocated there.
  And `f(x, match c { case true => p; case false => x })` with `p: i32[]`
  passed a new view of `x`. The verifier accepted all three and proved a
  result that the compiled code did not give, under both compilers, and
  they were normal Core runs, so the simulation theorem was false for
  them. The aliasing check does not see such arguments: it compares
  lvalues, on the assumption that anything else is a fresh copy. The
  rules, decided by the project owner between 2026-11-12 and 2026-11-19,
  make the assumption true. They do it at the cause, which is that an
  allocated value was being duplicated, and say nothing about arguments:
  - Every subterm sits in a *place position*, where only its location is
    needed, or in a *value position*, where its contents are. The place
    positions are a call argument, the base of a projection, the operand
    of `sizeof` and of an array cast, the right-hand side of a `Let` and
    of a `ref` declaration, a match scrutinee, the left-hand side of an
    assignment and the operands of a swap. Everything else is a value
    position, including the fields of a record, the payload of a
    constructor, the elements of an array literal, and the results of a
    `Let` and of a `Match` (so the results of `if`, `match` and `let` in
    the source language).
  - R1: in executable code, the value of a term in a value position must
    not be allocated; in Core it is a `RuntimeError`. R2: such a term
    must have a complete type; this is a typing rule. R3: `CoreTm_Default`
    must not produce an allocated value. R4: a function called by
    executable code must not return an allocated value, whether it has a
    Core body or is extern. None of them applies to ghost code. The copy
    check of stage 2 was R1 at three positions (`var`, assignment,
    `return`), and is replaced.
  - The two calls in which nothing is allocated were a fault of the
    compilers and get no rule: the result of a `Let` or `Match` is a
    value position, so a compiler has to give it storage of its own.

  What follows, and what the simulation is expected to use: in executable
  code a term that is not an lvalue never evaluates to an allocated value
  ("I1"; not yet proved, see section 4). The aliasing check is unchanged.
  Of the three calls above, the first is now a `RuntimeError` in Core and
  an error in the verifier, the third a type error, and the second is
  accepted and compiled with a copy.

  The changes to Core (`CoreInterp.thy`, where the comment above
  `value_position` states the rules; merged 2026-11-20):
  - `value_position state r` passes the result `r` of a subterm through,
    or turns it into a `RuntimeError` when the state is in `NotGhost` mode
    and the value is allocated. Every equation of the interpreter applies
    it to its subterms in value positions; `call_body` applies it to the
    returned value (R4, both branches) and the `CoreTm_Default` equation
    to the default value (R3). `copy_check` is gone.
  - The state has a field `IS_Ghost`, and `NotGhost` means that
    executable code is being run. The mode is only ever raised: by a
    statement with a ghost flag, for its own terms, its call and its
    nested statements (`raise_mode`), and for the argument of a ghost
    parameter (`arg_state`). A function body runs in the mode of the
    call, and a statement or a call hands back the mode it started in. A
    call of a ghost function in `NotGhost` mode is a `TypeError`.
    `IF_Args` holds triples (name, `VarOrRef`, `GhostOrNot`).
  - An array value records whether it is allocatable (the first argument
    of `CV_Array`), so `is_allocated` takes no type. An array cast sets
    the flag from its target type, so it is no longer the identity on
    values, and a cast to an allocatable type of a value that is not
    allocatable is a `TypeError`. `rep_val`, `reach_blocks`, `val_owned`
    and `init_value` do not read the flag (section 4).
  - Typing: `core_term_type` requires a complete type at the value
    positions in `NotGhost` mode (`complete_if_executable`), and the
    elaborator makes the same checks. Two type annotations that the
    interpreter no longer read are gone from the syntax, those of
    `CoreStmt_Assign` and `CoreTm_Allocated`, and so is the field
    `IF_ReturnType` of the interpreter's functions. The rule that the
    operand of `sizeof` is an lvalue was redundant and is gone.
  - Theorem statements that changed: `type_soundness` (its term,
    term-list, lvalue and call parts assume that the state is in the
    mode the term is typed in, its statement parts that a state in
    `NotGhost` mode is running a function that is not ghost);
    `match_compile_simulation` (two hypotheses about the mode);
    `eval_const_interp_agree` (no global constant is allocated). The
    commit messages of the branch `place-value-core` name the lemmas.

  The changes to the generator (2026-11-27): `lower_addr` copies the
  result of a `Let` into a temporary for every type, where it copied a
  scalar only (section 3.3; `materialise_store_ok` was generalised for
  it), and `lower_stmt` computes the type of an assignment with `ty_of`,
  the annotation being gone. `codegen_well_typed` is unchanged.

  The changes to the C compiler: R2 in the typechecker and R1 in the
  verifier ("Can't copy, value might be allocated"; inside an expression
  the obligation is generated for variables and their projections only,
  and a call result is taken to be not allocated); the match compiler no
  longer compiles a match term that needs no test to its bare arm, which
  the Isabelle pass has not done since stage 4 (section 3.4);
  `codegen_let` copies an aggregate result into a temporary.

  Tests: `typechecker/ValuePosIncomplete.b`, `verifier/ValuePosAlloc.b`,
  `verifier/ValuePosAllocRun.b`, `verifier/MatchNoTests.b`,
  `codegen/NonLvalueArg.b`, and `SizeofNonLvalue.b` in `codegen` and in
  `verifier`; `codegen/MatchIncomplete.b` was removed, since R2 rejects
  it. The rules as a programmer sees them are in `docs/lang-ref.md`
  ("Restrictions on allocated values").
- **A `ref` declaration checks that the reference is valid.** For `ref r
  = a[i];` with `a` writable, `i` out of bounds and `r` never used,
  `interp_statement` bound the reference without looking at the path (an
  invalid path was an error only where `r` was used), so the run was
  normal; the non-lazy lowering computes `a + |T| * i` at the declaration,
  which is undefined in MiniC (`ptr_add`) and in C. The verifier rejects
  the declaration ("Array index might be out of bounds"; `f4` of
  `test/cases/verifier/Ref.b`), so no verified program was affected, but
  the simulation theorem is about every normal Core run. The rule, decided
  by the project owner on 2026-11-27, is the verifier's: the reference
  must be valid where it is declared. The `VarDecl Ref` equation now
  evaluates the term as an rvalue too, in its writable-base branch
  (section 3.5); `ref` arguments and `ref`s to a read-only base already
  did. The change only turns normal runs into `RuntimeError`s, so the
  generator is unchanged. No theorem statement changed: fuel and depth
  monotonicity, type soundness, the frame, static-parts and world lemmas,
  ghost invisibility, the erasure simulation and the match-compiler
  simulation were re-proved with the extra evaluation. Nothing the
  elaborator produces is affected except the declaration above: the
  `ref`s it makes for the scrutinee and the pattern variables of a `match`
  statement are read at once, or are projections that the pattern has
  already tested.
- **An array cast at a fixed type with no elements.** `var x: i32[0] =
  a;`, where `a` is an empty `i32[*]`, is accepted by the verifier and is
  a normal Core run (the sizes match). Both generators lowered the cast
  from a descriptor to a fixed type as the descriptor's data pointer,
  which is null for an array with no elements, so the statement became
  `memmove(x, NULL, 0)`: undefined in C, and in MiniC, where `MS_Copy`
  reads through the pointer even for zero bytes. Leaving out zero-sized
  copies would not have been enough, because the null pointer was the
  *place* of the `i32[0]` value and went wherever a place goes: to a
  callee that knows the size only at run time, through a `ref`
  parameter, to an extern function. So the fix is at the cast, the one
  construct that turns a data pointer into a place without an in-bounds
  index. When the target type has a zero dimension, which is known
  statically, the result is the address of the descriptor itself
  (`cast_place`, section 3.3; `codegen_cast` in `src/codegen.c`). The
  opposite cast was changed with it: a descriptor made from a fixed
  array with a zero dimension now holds a null data pointer and not the
  address of the array (`build_desc`, `desc_data_store`), so that it
  satisfies the descriptor clause of `rep_val` (section 4). Core is
  unchanged, and no theorem statement changed apart from the typing
  lemmas `cast_place_ok` and `build_desc_ok`. Test:
  `test/cases/codegen/EmptyArrayCast.b`; its output is the same with the
  old code and the new, and it is `gcc -fsanitize=undefined` that tells
  them apart.

Still proposed / deferred:

- Proving that elaboration output has acyclic datatypes (`check_sccs` in
  `ElabModule.thy` rejects recursive datatypes) would let the theorems be
  stated without the `datatypes_acyclic` check; deferred, the check stays in
  the pipeline by the principle of section 3.9.
- The dynamic size bound ("`IS_TyArgs` of the running function is bounded by
  `B_f` in every state of a run") is part of stage 6's invariant (section
  3.2); it is not a separate lemma because `InterpState` has no notion of
  the current function.
- `val_owned` preservation (the ownership tree is maintained by updates
  whose new value's blocks are fresh) is stated only as a definition
  (section 4); stage 6 proves what it needs of it.
- Running generated MiniC programs in the Haskell driver (as a second
  oracle next to the C output; the optional deliverable 6 of stage 5, not
  done) needs code equations for the interpreter without `Suc` on the
  left-hand side: `CodeExport.thy` uses `Code_Binary_Nat`, whose
  `Suc`-elimination preprocessor handles one `Suc` equation per `f 0`
  equation, and `exec_stmt` and friends match on the fuel *and* on the
  statement. One `[code]` lemma per equation of the form
  `exec_stmt fuel ctx st s = (if fuel = 0 then Inl MErr_Fuel else ...)`,
  proved by `cases fuel`, would do it; nothing in stages 3b to 5 needs it,
  so the driver exports the documented expected output of the hand-written
  examples instead (section 11.4). (`type_size`'s `tsz` is fuelled too,
  but its fuel equations are already of the `if fuel = 0` form.)
- `extern_rep` should classify parameters and results by the declared
  types (risk 19), stage 6.


## 11. The printer and the C-level validation (stage 3b)

### 11.1 Building, printing, compiling, running

From `isabelle/`, the full build with export (it checks every theory,
including the `eval` of the examples, and writes the Haskell code):

    isabelle export -d. -x 'Babylon.CodeExport:code/**' Babylon
    cd export/Babylon.CodeExport/code/export1 && cp ../../../../Main.hs . && ghc -O Main.hs

Then, from the root of the repository:

    ./isabelle/minic/check_example.sh            # all examples
    ./isabelle/minic/check_example.sh example    # one of them
    ./test/isabelle_codegen_test.sh [FILTER]     # the codegen tests (stage 5, section 11.5)

The compiler mode of the driver (stage 5) is

    Main [--uninit=memset|omit] [-o out.c] [Name=]Root.b [[Name=]Other.b ...]

which runs the whole pipeline of `run_compiler` (`CodeExport.thy`: front
end, the extern-name check, elaboration, link, normalization, ghost
erasure, match compilation, `sizeable_check`, `codegen_module`), then
`extern_clashes` on the generated program, reporting clashes as `--minic`
does, and, if `-o` was given, prints the program to the file with the
chosen `MS_Uninit` mode. Without `-o` it reports success or failure only;
`test/isabelle_test.sh` runs it that way on every test case, so the
generator and the clash check are exercised on all of them (a test whose
root module has no `main` now fails as expected, as it does under
`bab compile`).

The script runs, for each example `NAME` in `minic_examples`
(`MiniCExample.thy`) and each `MODE` in `memset`, `omit` (the two ways of
printing `MS_Uninit`, section 11.2):

    isabelle/export/Babylon.CodeExport/code/export1/Main --minic --uninit=MODE NAME NAME-MODE.c NAME.expected

which first runs `extern_clashes` (section 3.9) on the program, reporting
each clash on stderr and exiting with status 1 if there are any, and
otherwise writes the printed C to `NAME-MODE.c` and the stdout that the
MiniC interpreter computes for the program (the world of the extern models,
section 11.4) to `NAME.expected`; compiles `NAME-MODE.c` with
`gcc -std=c99 -Wall -Wextra -pedantic -Werror`, and again with `-std=c11`
and `-std=c17`, each at `-O0` and `-O2`; links it; runs it; and compares
the output and the exit status (0) with the interpreter's. In the `omit`
mode `-Wno-uninitialized -Wno-maybe-uninitialized` is added: that mode
copies a variant with never-written bytes, which is the warning the
`memset` mode exists to avoid (section 11.4), and the point of checking it
is that the output is still right. (`--uninit=` may be left out of a
`Main --minic` call; the default is `memset`.) The files are left in
`$TMPDIR/minic-check` (default `/tmp/minic-check`) for inspection.
Nothing in `test/isabelle_test.sh` exercises MiniC; this script is the
MiniC check.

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
  printer gets the type from `expr_type`, for which it threads the typing
  environment through the statements exactly as `stmts_ok` does; if an
  expression is ill-typed the cast is simply omitted.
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
  constant expression and it is printed as `((a) > (b) ? (a) : (b))`.
- **Literals** use the `INTn_C`/`UINTn_C` macros of `<stdint.h>`:
  `INT32_C(5)`, `(-INT32_C(5))`, and `((-INT64_C(9223372036854775807)) - 1)`
  for the most negative value of a signed type, whose magnitude does not
  fit the type (the same three cases as `codegen_int_literal` in
  `codegen.c`).
- **Statements.** `T x;` and `char x[n];` (a VLA when `n` is not constant)
  for declarations; `x = e;`; `if (c) { ... } else { ... }` (no `else` when
  the else branch is empty); `while (1) { ... }`; `break;`; `{ ... }`;
  `f(args);` or `x = f(args);`; `return;` or `return e;`. Every `if` branch,
  loop body and block is a compound statement, i.e. a C scope, matching
  `exec_scope`.
- **Globals** are file-scope variables with no initialiser (`int32_t K;`,
  `char greeting[((uint64_t) sizeof(void *)) + 8];`), so static storage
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

- The prototype mismatches that `Test.c` has always had with the
  `docs/c-interface.md` prototypes and that `codegen.c`'s output relies on:
  `print_bool` is declared `void print_bool(uint8_t)` in the generated file
  and defined `void print_bool(bool)` in `Test.c`, and `print_string` is
  declared with `char *` and defined with `void *`. These are compatible on
  every mainstream ABI (both are passed the same way), which is a property
  of `Test.c` rather than of the printer; `Array.c` uses `char *` and
  `uint64_t` exactly as prescribed. A C name of an extern is just a string
  and the printer has no way to check it against anything.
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

### 11.4 The validation and what it found

The extern models of `MiniCExample.thy` have the *text printed so far* as
their world (it was a list of integers in stage 3a): `print_i32`/`print_u64`
append the decimal number and a newline, `print_bool` appends `true` or
`false` and a newline, `print_string` appends the bytes of the string up to
its null terminator (no newline), exactly as `Test.c` writes them. So the
interpreter's final world *is* the expected stdout, `example_expected`, and
the driver writes it to `NAME.expected` for a byte-for-byte comparison.
The `eval` lemma `example_run` checks the interpreter against it,
`example_prog_well_typed` checks the typing judgement and
`example_prog_extern_clashes` checks that no extern C name clashes with a
mangled name, all by `eval`.

Outcome (gcc 13.3, x86-64 Linux, glibc with `_FORTIFY_SOURCE` on by
default at `-O2`): both examples, in both `MS_Uninit` printing modes,
compile under `-std=c99`, `-std=c11` and `-std=c17`, at `-O0` and `-O2`,
with `-Wall -Wextra -pedantic -Werror` (plus `-Wno-uninitialized
-Wno-maybe-uninitialized` in the `omit` mode, see item 2), link against
`Test.c` (and `Array.c`), return 0 and print exactly `example_expected` and
`example_array_expected`. Two things were found and fixed on the way:

1. **The driver cannot run the interpreter.** `CodeExport.thy` uses
   `Code_Binary_Nat`, and the interpreter's equations match on `Suc fuel`
   together with the statement, which its `Suc`-elimination preprocessor
   does not handle (section 10). The driver therefore writes the documented
   expected text, and the `eval` lemmas are what tie it to the interpreter.
   No change to the semantics.
2. **`memmove` of a partially initialised buffer.** The stage 3a example
   built `Circle(3)` leaving the four bytes after the payload undefined (as
   `codegen_variant` does) and then copied the variant. That is valid C
   (the object's address is taken and `char` has no trap representation),
   and the semantics defines it (section 2.1), but gcc 13's
   `-Wuninitialized` reports `'sh2' is used uninitialized` at `-O2` when
   `memmove` is glibc's fortified inline wrapper (the warning disappears
   with `-D_FORTIFY_SOURCE=0`). The first fix had the lowering of
   `VariantCtor` zero the buffer with `MS_Zero`, which silences the warning
   but costs a `memset` per variant construction for everyone, including
   users who do not compile with `-Wuninitialized`, and which would have
   needed an option threaded through the generator to turn off. Instead
   the lowering emits `MS_Uninit` (section 3.3), whose semantics is exactly
   the situation (the bytes are undefined), and the printer chooses between
   `memset` and nothing (section 11.2). The example uses `MS_Uninit` and
   is checked in both modes; `undef_copy_prog` also keeps the semantics'
   handling of never-written bytes checked in the interpreter. The
   semantics gained the statement; the memory model is unchanged.

Not a finding, but confirmed: the `print_bool`/`print_string` prototype
mismatches of `Test.c` (section 11.3) are harmless on this ABI, as they
have always been for `codegen.c`'s output.

### 11.5 The codegen tests (stage 5)

`test/isabelle_codegen_test.sh`, run from the root of the repository, is
the end-to-end oracle of the generator: for every test program in
`test/cases/codegen` (63 single `.b` files and the `multi.txt`
directories with `Main.b` as root, exactly as `isabelle_test.sh`
enumerates them) and for each `MS_Uninit` mode (`memset`, `omit`) it
compiles the program together with `test/test-support-0.1/src/Test.b` to
one `.c` file with `Main -o`, compiles that with `gcc -std=c99` and the
flags of section 11.3 at `-O0` and at `-O2`, links it against `Test.c`,
runs it, and requires exit status 0, an empty stderr and a stdout equal
to the test's `.output` file with the `//` comments stripped (as
`run_test` in `test/run_tests.sh` does). The files are left in
`$TMPDIR/isabelle-codegen-test`.

Outcome (gcc 13.3, x86-64 Linux; last run 2026-11-29): all 69 tests pass
in both modes and at both optimisation levels. (At the end of stage 5
there were 64 tests and `Bitwise.b` failed: its constants
`imp_by_left_assoc` and `imp_by_4` came out `false` because the
elaborator associated `<==` chains the wrong way;
that has since been fixed in the elaborator. The 65th test,
`AssignCallOrder.b`, was added with the evaluation-order fix for an
assignment from a call, the 66th, `SwapOrder.b`, with the fix of `swap`,
and the 67th, `ModBoundary.b`, with the rule for `%`. With the
place/value rules `MatchIncomplete.b` was removed and `SizeofNonLvalue.b`
and `NonLvalueArg.b` were added, and `EmptyArrayCast.b` came with the fix
of the casts at an empty fixed type. See section 10 for all of these.)
What the tests found and changed on the way:

1. **Unique names per function** (section 3.1): `Let.b` declares two
   sibling `let`s of one name in one scope, which C rejects as a
   redeclaration, and a lazy reference must address its base by a name
   that no nested scope can shadow.
2. **Declared types decide the parameter kinds** (section 3.4): the C
   prototype of a generic function is fixed while its instantiations vary,
   so a scalar argument to a type-variable parameter goes through a
   temporary and its address, and a scalar result declared at a type
   variable is loaded from the return buffer.
3. **Constant buffer sizes, not VLAs** (`buf_size`, section 3.3): gcc 13
   at `-O2` reported a false "dangling pointer" (`-Wdangling-pointer`,
   under `-Werror`) for a VLA descriptor temporary of `MatchIncomplete.b`
   (a test that has since been removed) passed to an inlined function;
   with the `max 1` omitted for syntactically positive sizes the buffer
   is an ordinary array.
4. **Unused variables** (section 11.3): the three `-Wno-unused-...` flags.
5. **`main` is required** by the generator, so the verifier-category tests
   of `isabelle_test.sh` whose root module has no `main` now fail as they
   do under `bab compile` (they all have `.errors` files and are only
   verified by the C test suite); `isabelle_test.sh` expects this, and the
   three formerly unexpected typechecker results (`ExternName.b`,
   `MainWrongType.b`, `MissingMain.b`) are now rejected as expected, so it
   reports 349 of 349 (355 of 355 with the tests added since:
   `AssignCallOrder.b` and `SwapOrder.b`, one of each in `codegen` and
   one in `verifier`, `ModBoundary.b` in `codegen` and
   `ConstModOverflow.b` in `typechecker`; and 362 of 362 on 2026-11-29,
   with the tests that section 10 lists for the place/value rules and
   for the casts at an empty fixed type).

The optional second oracle (running the generated MiniC in the
interpreter, deliverable 6 of stage 5) was not built; section 10 records
what it needs.
