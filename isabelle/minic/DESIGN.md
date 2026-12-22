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
  lemmas (section 4), and the two hypotheses about extern functions,
  `extern_rep` and `extern_no_leak` (section 6.2), with six extern
  functions whose models are proved to satisfy both.
- The simulation theorem `codegen_correct`: when the Core interpreter runs
  `main` to a normal result, the generated program terminates without
  undefined behaviour, in the same world, returning 0. Proved (section 8).
- Its proof (section 12): the fuel-free execution layer of MiniC, the
  relation between a Core state and a MiniC state, the claims of the
  simulation, the proof of every claim at a fuel from the claims at lower
  fuel (terms, `term_step`; statements, `stmt_step`; the call of every
  function of the module, with a body or extern, `call_step_all` and
  `call_stmt_step_all`), the induction on the fuel (`sim_all`), global
  initialisation (`global_init`) and the relation of the first frame
  (`init_frame`).
- The theorem `codegen_no_leak`: under the same hypotheses, and if no
  extern function leaks (`extern_no_leak`), the blocks that are live when
  the generated `main` has returned are the blocks of the globals. Proved
  (section 8), by the same simulation with one more conclusion in its
  claims (the accounting of blocks, section 12.4).
- The theorem of the whole compiler, `compile_modules_correct`: the same
  conclusion for the program that `compile_modules` generates from the
  Babylon modules, with hypotheses about the target and the extern
  functions only. Proved, by composing `codegen_correct` with the theorems
  of the stages before the generator (section 8.1); and
  `compile_modules_no_leak`, the same composition with `codegen_no_leak`.

In the project's plan the simulation proof is "stage 6". Section 8 has the
theorems of the generator and, in section 8.1, the theorems of the
whole compiler, section 9 what the simulation proof had to establish and
where each point stands, section 10 the rules of Core that exist because
of it and what is deferred, and section 12 the proof.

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
| `MiniCExec.thy` | the fuel-free execution judgements `runs1`/`runs`/`runs_scope`/`calls` and their rules, `mem_wf`, `live_blocks`, the relations `keeps`, `mextw` and `mext` between states (`mextwt`, with the flag that switches the accounting of new blocks on), the accounting itself (`acct`, `new_on_stack`), and the frame lemmas (section 12.2) |
| `MiniCTyping.thy` | the typing judgement `program_well_typed`, and `expr_type_sound` |
| `MiniCPrint.thy` | the (unverified) printer to C, `print_program`; the extern C name clash check `extern_clashes` (section 3.9) |
| `MiniCExample.thy` | the hand-written example programs, their extern models, their evaluation and typing by `eval`, and the list `minic_examples` the driver exports |

One result of the simulation proof is about Core alone and is in
`isabelle/interpreter/`: `DeepUnallocated.thy` and
`NonLvalueUnallocated.thy` (a term that is not an lvalue evaluates to a
value that is not allocated; section 12.7).

The theories of the code generator proper are in `isabelle/codegen/`:

| Theory | Contents |
| --- | --- |
| `codegen/CoreLayout.thy` | tag sizes and constructor tags, dimensions and Fortran-order element offsets, the descriptor layout, `type_size` (fuelled `tsz`) with its congruence, substitution and monotonicity lemmas |
| `codegen/DatatypeAcyclic.thy` | the datatype dependency graph, `datatypes_acyclic` (SCCs by `KosarajuMain`) and its soundness: the datatype equation of `type_size` |
| `codegen/SizeExpr.thy` | `size_expr`, `field_offset_expr`, `elem_offset_expr`, `size_fits`, and the evaluation lemmas (`size_expr_eval`, ...); `field_offset` |
| `codegen/SizeBound.thy` | the call graph and its order, the per-function bounds, the data buffers of a global's value (`buffer_types`), `core_module_sizeable P m` and its static soundness |
| `codegen/RepVal.thy` | `scalar_ty`/`scalar_val`, `rep_val`, the length, scalar, reachable-block and frame lemmas, variant junk |
| `codegen/RepValPath.thy` | `PathLoc`, `path_step`/`path_loc`, `val_owned`, the projection and update lemmas |
| `codegen/RepValDefault.thy` | `default_value_rep_zero` |
| `codegen/StateRep.thy` | the store-level relation and the ownership invariant |
| `codegen/ExternRep.thy` | the hypothesis about extern functions, `extern_rep`, and the notions that it shares with the write set of a frame: `piece_range`, `piece_reach`, `region_apart`, `frame_kept`; the hypothesis of the theorems about leaks, `extern_no_leak`, with `results_X` (section 6.2) |
| `codegen/DefaultValue.thy` | `default_value` succeeds at some fuel for every type when the datatypes are acyclic (`default_value_terminates`); the total default `dflt_of` (section 6.2) |
| `codegen/ExternModels.thy` | six extern functions, each with a Core function, a MiniC model, the proofs that the two are related by `extern_rep` and that the model satisfies `extern_no_leak`, and a lemma that says where the Core function is defined (section 6.2). Not imported by the simulation |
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
| `codegen/SimOps.thy` | Core's operators, casts and short-circuit rules against MiniC's (section 12.2) |
| `codegen/PlaceOf.thy` | `place_of`, the place of a path, with casts that change category; its frame, its soundness and its agreement with `path_loc`; `rep_val_FixedArray_I`, `rep_val_Desc_I` (section 12.3) |
| `codegen/RepValUnalloc.thy` | `rep_val` and `reach_blocks` do not read the flag of an array; `unallocated_reach_empty` (section 12.7) |
| `codegen/RepValCount.thy` | how many blocks a value owns: `nblk`, `reach_card`, `nblk_update` (section 4, "Counting") |
| `codegen/SimCoreFacts.thy` | facts about the Core side: `term_all`, the environment and state of a `Let`, a pure call returns the state it was given, the result of a call is not allocated |
| `codegen/SimLower.thy` | lowering only adds names to `CS_Used` |
| `codegen/SimRel.thy`, `SimRelFrame.thy`, `SimRelVars.thy`, `SimRelBind.thy` | the locale `codegen_sim`, the frame map, the per-frame relation `frame_rel`, results (`val_at`, `stable`, `res_ok`), and the interface lemmas of the relation (section 12.3) |
| `codegen/SimClaims.thy` | the claims of the simulation, the statement invariant, `anchored` and `frozen`, and the accounting of blocks in the claims (`mut_reach`, `leak_step`) (section 12.4) |
| `codegen/SimLeak.thy` | the accounting for a step that changes no cell and for a store, by counting (`leak_step_grow`, `leak_store`, `mut_reach_card`) (section 12.4) |
| `codegen/SimTermBase.thy`, `SimTermStore.thy`, `SimPlace.thy`, `SimPlaceCast.thy` | steps common to the term cases: declarations, scopes, stores into temporaries, the address computations as steps of `place_of` |
| `codegen/SimTerm1.thy`, `SimTermVar.thy`, `SimTermProj.thy`, `SimTermCast.thy`, `SimTermCtl.thy`, `SimTermMatch.thy`, `SimTermLet.thy`, `SimTermCall.thy`, `SimTermAgg.thy`, `SimTermArr.thy`, `SimTermAddr.thy` | the term cases, one lemma per equation of `lower_term` and `lower_addr` (section 12.5) |
| `codegen/SimTermStep.thy` | `term_step`, the term part of the induction step (section 12.1) |
| `codegen/SimAll.thy` | `sim_all`: the eight claims at every fuel (section 12.6) |
| `codegen/SizeFitsPayload.thy` | `size_fits_payload`: the instantiated payload type of a constructor of a datatype that fits also fits |
| `codegen/GlobalInitBase.thy`, `GlobalInitValue.thy`, `GlobalInit.thy` | global initialisation: the allocation of the globals, the claim about the stores of one value (`init_value_claim`), and `global_init` (section 12.6) |
| `codegen/InitFrame.thy` | the relation of the first frame, `init_frame` (section 12.6) |
| `codegen/CodeGenCorrect.thy` | `run_main` (the run of the generated program, in the setting of the start, with or without the accounting) and `codegen_correct` (sections 8 and 12.6) |
| `codegen/CodeGenNoLeak.thy` | `codegen_no_leak` (section 8) |

The theories of the statement cases and of the call cases are listed where
the cases are described, in sections 12.8 to 12.11.

All of them are part of the main `Babylon` session (`isabelle/ROOT`). To
iterate on one theory without rebuilding the session, use
`isabelle process -d . -l Babylon -T minic/<Theory>` from `isabelle/`.
`front_end/CompileModules.thy` has `compile_modules`, the compiler after
the front end (from the renamed Babylon modules to a MiniC program), with
the error messages and the two checks on `main` (section 3.8).
`front_end/CompileModulesCorrect.thy` has the two theorems about it,
`compile_modules_elab` and `compile_modules_correct`, and
`front_end/CompileModulesNoLeak.thy` the third, `compile_modules_no_leak`
(section 8.1).
`front_end/CodeExport.thy` has `compile_packages` (the front end, then
`compile_modules`) and exports it, `print_program`, `extern_clashes` and
`minic_examples` to Haskell; the driver in `isabelle/driver` runs them
(`babv` and `minic-example`, section 11.1).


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

A block is never reused and a freed block is gone, so "the program does
not leak" has a simple form: when `main` has returned, the live blocks
(`live_blocks`, `MiniCExec.thy`) are those of the globals. That is the
theorem `codegen_no_leak` of section 8.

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
shape for terms is

    interp_term d fuel st tm = Inr v  ∧  frame_rel cg fm st ms ∧ tm lowers to (stmts, e)
      ⟹ ∃ms'. stmts run from ms to ms' normally
             ∧ ms' extends ms (changes only fresh blocks)
             ∧ e evaluates in ms' to a value/pointer representing v

which is a one-level simulation with a frame condition, the same shape for
every form. It is the claim `term_sim` of section 12.4, and it is proved
for every term form (section 12.5).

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
`CGE_DuplicateParam`, `CGE_ParamCount`, `CGE_GlobalHandle`,
`CGE_GlobalAllocated`, `CGE_Ghost`, `CGE_RefCast f x`, `CGE_Internal f
msg`), which `cg_error_to_strings` in `CompileModules.thy` turns into a
message in the user's terms. What is a `CGError` and what is not: a
`CGError` is an internal error that is not expected to happen
(`CGE_Internal`, `CGE_Ghost`, `CGE_ParamCount`), a refusal of Core that
Babylon cannot express (`CGE_RefCast`, section 3.5; `CGE_GlobalAllocated`
and `CGE_GlobalHandle`, section 3.7), or an error about the shape of the
program that has nothing to do with sizes (the errors about `main` and
about names, sections 3.8 and 3.9). A program that a user can write and
that is refused because a size which the generated code computes does not
fit in 64 bits is refused by the size check, with a `SizeError` (section
3.2), never by the generator. The lowering functions are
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
   is one type and is covered here), and the size of every data buffer of
   a global's value (below).

This is an over-approximation (a function called as `f<big, small>` and
`f<small, big>` is bounded by `(big, big)` and could be rejected although
every actual instantiation fits), which only rejects contrived programs,
and it is linear in the size of the program; the exact alternative,
enumerating every instantiation reachable from `main`, can be exponential
in the call depth, like monomorphisation.

**The data buffers of a global's value.** The type of a global is not
all that the generated code computes a size of. A constant of incomplete
array type has its elements in a data buffer that the generator makes
from the value (section 3.7), and the size of the buffer, `|T| * count`,
is in no type of the module: the size of `T[]` is that of its descriptor,
and `size_fits` of a descriptor type does not even ask that `T` fits. In

    extern type H;
    datatype D = A | B(H[1152921504606846976]);   // 2^60 handles
    const g: D[] = [A, A];

`D` fits (`2^63 + 1` bytes at pointer size 8) and the value has three
nodes, but the buffer has `2 * |D|` bytes. So the checker also walks the
value of every global along its declared type, and **wherever the value
has an array at an array type whose dimensions are not all fixed, the
fixed array type `T[n1, .., nd]` with the value's sizes must fit**. That
type is the one the array had before its conversion and the layout of its
data buffer, and the rule is the one for a fixed array type of a local
(the count is below `2^64`, `|T| * count` is below `2^64`, and `T` fits).
It also refuses an empty array whose element type does not fit, for which
no buffer is made; there is no exemption. A function needs no such check:
an executable local has a complete type, so an incomplete type in a
function is a view of storage that was declared as a fixed array, whose
type is one of the function's types, or that an extern function allocated
at run time; in a constant the conversion from `D[2]` to `D[]` is
evaluated at compile time and only the value at type `D[]` is left in the
module.

**The pointer size bound `P`.** `type_size` depends on the pointer size,
which is a parameter of the memory model (`enc_ptr_size enc`), so the
checker evaluates every size at a pointer size `P`, and the simulation
theorem takes `enc_ptr_size enc ≤ P` as a hypothesis (section 8):
sizes are monotone in the pointer size (`type_size_mono`), so `P` bounds
every smaller pointer size, and the soundness lemmas below are stated for
every `P' ≤ P`. The checker and the lemmas take `P` as a variable; the
pipeline fixes it in one place, the constant `codegen_ptr_size_bound` (8)
next to the call of the checker in `compile_modules` (`CompileModules.thy`). This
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
`term_types`/`stmt_types`) at the bounds, for every global's type
(`SE_GlobalTooLarge`), and for every type of `buffer_types env ty v`, for
a global with value `v` and declared type `ty` (`SE_GlobalValueTooLarge`,
whose message names the global and the type `T[n]`, as the message for a
local does). `buffer_types` walks a value along its type: the fields of a
record at their types, the payload of a variant at the instantiated
payload type, and at `CoreTy_Array elemTy dims` the type `CoreTy_Array
elemTy (map CoreDim_Fixed sizes)` when the dimensions are not all fixed,
and in every case the elements at `elemTy`. It goes over the entries of
the element map and not over `all_indices` of the sizes, which can be long
for an array without elements (sizes `[2^60, 0]`).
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
(`sizeable_global_fits`), and so does every type of `buffer_types` of its
value (`sizeable_global_buffer_fits`); (d) `datatypes_acyclic` holds
(`sizeable_acyclic`), and every datatype has at most `2^32` constructors
(`sizeable_tags_fit`). "Fits" is `size_fits`, which is slightly more than
a size below `2^64`: every size the expression computes on the way must
be below `2^64` too (a fixed array with no elements has size 0 whatever
its element type, but the expression still computes the element size).

**Dynamic part (proved, as part of the simulation proof, whose relation
carries the bound as the clause `sizes_rel`, section 12.3; its one
interesting case, the call of a function with a body, is in sections 12.9
and 12.10; an extern function has no frame; the first frame, that of
`main`, has no type parameter):** "in
every state of a Core run from `main`, `IS_TyArgs` of the running function
`f` is bounded by `B_f`" is an induction over the interpreter whose only
interesting case is the call (`calleeTyArgsMap` in `interp_function_call`):
the callee's instantiation is the call site's syntactic type arguments
under the caller's instantiation, so (a) gives the bound. The simulation
proof performs that induction anyway and carries the bound as part of
its invariant (there is no "current function" in `InterpState`, so the
lemma cannot be stated without an invariant of that shape). With (b),
every type whose size the generated code computes then fits under the
actual assignment, and `size_expr_eval` (`SizeExpr.thy`) applies: for a
valid encoding, at its pointer size, if the type-variable expressions
evaluate to the assignment and `size_fits` holds, `size_expr` evaluates to
`type_size`, with no undefined step. The theorem of section 8 thus
has a single conclusion, "corresponds", with no trap or abort anywhere.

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
8 needs no hypothesis about aliasing, and what the premise of `extern_rep`
says of the `ref` arguments of an extern call (they are apart from each
other and from what the by-value arguments let the function read, section
6.2) follows from the run.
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
caller's heap blocks. Both halves are a conclusion of the place claim of
the simulation, which is proved for every term (`place_sim`, section
12.4): the place of a term that is not an lvalue, and every block that
its value reaches, are in blocks that the term's own statements
allocated.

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
`MF_Extern = Some cname` (section 3.9) and no body. The hypothesis
`extern_rep` classifies the arguments and the result of an extern function
in the same way, by the declared types (section 6.2).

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

Refs through a variant payload (`ref r = v.C`) or through a cast of an
array of fixed size are stable pointers: the bytes do not move. If the
variant is re-tagged during `r`'s lifetime, Core raises `RuntimeError` on
the next use, so no correspondence is required; if it is overwritten with
the same constructor, both sides read the new payload.

*Not implemented: a `ref` local, not lazy, through a cast of an array
with an allocatable dimension* (`ref r = (x as T[])[i]`, or `ref r = (x
as T[3])`, with `x: T[*]`). The cast has a type without an allocatable
dimension, so the rule above does not make the reference lazy, and a
pointer would point into the data of `x`, which moves when `x` is
reallocated or swapped with another array, while Core resolves the path
again. The generator refuses the declaration (`CGE_RefCast`, a "not
implemented" error: the Core program is not wrong). The elaborator does
not produce it: the surface language has no array cast, and a `ref`
declaration takes no coercion. A lazy reference through such a cast is
generated: it reads the descriptor at every use.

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
through a variable that is itself lazy. `casts_alloc` is the test for
`CGE_RefCast`: the lvalue has, somewhere on its spine, a cast of a term
whose static type has an allocatable dimension; `lower_stmt` makes it for
a `ref` declaration that is not lazy. `freeze_lvalue` evaluates each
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
| `VarDecl NotGhost r Ref ty lv` | section 3.5: either `MS_DeclScalar r CharPtr; r = address(lv)`, or (lazy) freeze the indices of `lv` into fresh locals and record the term. Not lazy and through a cast of an array with an allocatable dimension: refused, `CGE_RefCast` |
| `Assign NotGhost lv t` | `ty` is the type of `lv`; `⟦t⟧`; `a = address(lv)`; `MS_Store ty a e` (scalar) or `MS_Copy a e |ty|` (aggregate; `memmove`, since `lv` and `t` may overlap, e.g. `x := x`). The right-hand side is in a value position, where Core makes an allocated value a `RuntimeError` (`value_position`, section 10), so the byte copy never duplicates ownership of a heap block |
| `AssignCall lv cast f tys args` | the call of section 3.4 (a completed `MS_Call` statement, its result in a fresh variable or in the return buffer); the cast; and only then `a = address(lv)` and the store/copy, exactly as for `Assign`. So the lhs is resolved *after* the call, in the state the call leaves: this is Core's order (rhs first, as the verifier assumes; section 10), and it also covers a call that reallocates an array the lvalue goes through |
| `Swap NotGhost lv1 lv2` | `p1 = address(lv1); p2 = address(lv2)`, each in a fresh `char *` variable; `MS_DeclBuf/DeclScalar tmp`; `tmp := *p1; *p1 := *p2; *p2 := tmp` as three copies/stores through the two pointers. So both lvalues are resolved in the state *before* the swap, as Core resolves them (section 10): the address expression of one may read what the other holds (`swap i, a[i]`), and must not be evaluated again after a store. The two lvalues have one complete type, so they are the same location up to array casts, or neither contains the other, and the two places are one place or disjoint byte ranges (proved, section 12.8). Ownership of allocated values moves with the bytes |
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
- a `CV_Array` at an incomplete array type (a hoisted string literal
  `Mod.str@@n` has the fixed type `u8[N]`, but a constant declared at type
  `u8[]` has an incomplete type and the same kind of value): the element
  data goes into a separate global buffer `g$data$k` (one per occurrence,
  initialised like a fixed array), and the descriptor part of `g` is
  filled with `MS_Store CharPtr (ME_AddrOf g$data$k)` and the sizes. The
  pointer is an address of a global, which is why these constants cannot
  be byte literals; if the array has no elements (some size is zero) no
  data buffer is made and the pointer stays null;
- a `CV_Array` at a type with an allocatable dimension has no elements
  (the rule below): the sizes are stored and the pointer stays null;
- `CV_Extern _ _ 0` is null; a non-zero handle cannot occur in a
  compile-time value (the generator rejects it);
- `CV_Int`/`CV_Real` cannot occur (ghost-free).

Storing a literal is not a copy of an allocated value, so no ownership
question arises; the data buffers are static and never freed.

**An array of allocatable type in a global must be empty.** Wherever
`init_value` meets an array value at a type with an allocatable dimension
(`T[*]`, `T[*,*]`, ...), as the value of a global or anywhere inside it (a
field, an element, a payload), the array must have no elements; otherwise
the generator fails with `CGE_GlobalAllocated`, which names the global. A
global of incomplete array type (`T[]`) is not touched by the rule and
keeps its data buffer. The decision is by the type (`allocatable_dims`, as
`rep_val` decides) and not by the flag of the value, which `init_value`
does not read, nor by `allocated`, which is not defined at an incomplete
array type; for an array at an allocatable type "has elements" and
"allocated" agree. The reason: for an array with elements at an
allocatable type, `rep_val` asks that the data pointer point to the start
of a block whose bytes are exactly the data (`data_region_ok` with `owned
= True`, section 4). A data buffer has at least one byte, so for elements
of size 0 (`{}[*]` with three elements) the representation could not hold,
although the generated program would be right. The rule refuses more than
that corner because it is simple to state. It is a refusal of Core that
Babylon is believed not to express: both compilers reject a non-empty
constant of allocatable type, and no compile-time expression allocates;
that the elaborator never produces such a global is not proved (section
10). With the rule, `data_region_ok` with `owned = True` never has to be
established by the initialisation: data buffers remain for arrays of
incomplete type, where nothing is asked of the block but that the bytes
can be read.

Constants are initialised at program start rather than by the lazily
initialised accessor functions of `docs/c-interface.md` ("Accessing Babylon
Constants from C"). Reasons: the output is one `.c` file and no external C
code reads Babylon constants, so the accessor convention buys nothing; a
plain global with static initialisation in `main` is one statement form
(`MS_Store`) the generator already has, needs no `static` locals or
function-level laziness in MiniC, and its correctness is an ordinary
"stores establish the representation" lemma (`global_init`, section 12.6;
it gives `globals_rep` of section 4 for the state in which `main` is
called). Static initialiser lists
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
(`size_fits` at pointer size 0 and the zero assignment), because the
offsets and the data buffer's size are literals, which `program_wf`
requires to fit `uint64_t`. The checks exist so that the typing theorem
needs no hypothesis about global *values*; a failure is an internal error.
On `core_module_sizeable` input and a well-typed value they cannot fail:
every type that `init_value` reaches fits at the bound `P`, hence at
pointer size 0 (`size_fits_anti_mono`), the payload by `size_fits_payload`
and the array because the size check asks that `T[sizes]` fits wherever
the value has an array at a type whose dimensions are not all fixed
(section 3.2). That is an argument and not a lemma about `init_value`; the
simulation does not need it, since it starts from a successful run of the
generator. The array check is not what the run needs: at pointer size 0 a
handle and a descriptor have fewer bytes than they really have, so the
size of a data buffer could pass it and still overflow; what the
initialisation proof uses is the size check at `P`
(`sizeable_global_buffer_fits`). A non-null extern handle is
`CGE_GlobalHandle`, an array with elements at a type with an allocatable
dimension `CGE_GlobalAllocated`; a math value is an internal error.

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
and return type `{}`, else `CGE_MainMissing` or `CGE_MainWrongType`. The
Core name of the main function is `pkg/Mod.f`, for the root package
`pkg`, its `main-module` `Mod` and its `main-function` `f` (from
`package.toml`; `compile_packages` in `CodeExport.thy` puts the name
together): the loader names a module by its package and its name within
the package (section 3.9).

**The checks on `main` before the generator (`CompileModules.thy`).**
`check_main` sees the erased module, and that is too late for the user's
errors: a ghost parameter of `main` is gone, a ghost `main` is gone
altogether, and in Core a declared return type `{}` is the return type of
a function without one. So `compile_modules` checks `main` twice more.

- `check_main_declaration mods mainName`, on the Babylon declaration, is
  the check for the user, and it is the one of `bab compile`
  (`typecheck_main_function`, `src/typechecker.c`). The name must be bound
  by a declaration in the interface of a module, else `CGE_MainMissing`
  (`test/cases/typechecker/MissingMain.b`; a `main` in the implementation
  only is missing too). The declaration must be a function that is not
  ghost and has no type parameters, no parameters (ghost or not) and no
  declared return type, else `CGE_MainWrongType` (`MainWrongType.b`). It
  may be extern. The renamer has made every declared name the qualified
  one (section 3.9), so the name identifies the module. The search is
  among the term-level names (`decl_term_names`: a constant, a function,
  the constructors of a datatype), because types have a namespace of
  their own and a type named `main` is no obstacle. It runs after
  `elab_program` has succeeded, so type errors are reported first.
- `check_main_signature m mainName`, on the normalized linked module,
  requires `mainName` in `TE_Functions` with `FI_Ghost = NotGhost`, no
  type parameters, no parameters and return type `{}`
  (`check_main_signature_None`). These are the facts that a theorem about
  the Core `main` needs, and they follow from the first check by
  `elab_fun_signature` (`ElabDecl.thy`), but that is not proved; so it is
  a run-time check whose failure is an internal compiler error, by the
  principle of section 3.9.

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
qualified name `Mod.name`, where `Mod` is the full name of the module:
the loader (`bab_loader/BabLoader.thy`, `full_module_name`) writes it as
`package/Module`, with the slash that `bab` and `docs/c-interface.md`
use, so that the C names of the generated functions are the same as
`bab`'s (`ChessLogic.f` of the package `chess` is `chess/ChessLogic.f`,
printed as `chesszsChessLogicz_f`, section 11.2). The qualified name is
exactly the key `elab_function_decl`
(`ElabDecl.thy`) uses for `TE_Functions` and `CM_Functions`, so the map
agrees with the elaborator's naming without touching the elaborator or any
of its theorems (the string hoisting that `elab_program` applies first
does not rename functions). `compile_modules` passes `extern_name_map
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
`src/typechecker.c`), and `compile_modules` reports them before elaboration,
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
parameter after an extern call, which `results_rep` pins down (section
6.2, risk 18).

`path_update_sound` is stated over `path_loc`, so it says nothing of a
path with a cast that changes the category of an array. The simulation of
an assignment and of a swap has the update for every path that leads to a
complete type, along `place_of` (`place_update_node`, section 12.8), and
uses `path_update_sound` for the single in-place steps of it.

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
represented at `gregion g` with its `TE_GlobalVars` type. The per-frame
relation `frame_rel` (section 12.3) is built on `cell_rep` and
`globals_rep`: its frame map
supplies the store typing, the regions and the regions of the globals
(its clause `cells_rep` is `store_rep` without the cells that have no
bytes of their own, the alias cells of section 12.3),
and its other clauses are the facts about `IS_Locals`, `IS_Refs` and
`IS_TyArgs`: a mutable local maps to the region of its block, a `ref` to a
pointer variable that holds a place of its path in the cell's region (or
to a lazy term), a type parameter to a size variable holding `|T|`
(section 3.5). MiniC may have any number of extra blocks (temporaries;
dead frames' leftovers do not exist, since scopes free them).

*Ownership.* Core makes an allocated value in a value position a
`RuntimeError` (the place/value rules of section 10), so a normal Core run
never has two *mutable* cells holding the same allocated array. Nor does
it drop one that is allocated: the cell of an executable `var` (an
*owner*, `IS_Owned`) must not hold an allocated value when its scope
ends, and an assignment must not replace one (the leak rules of section
10). The relation does not use these two rules, and `codegen_correct`
does not need them: a block that nothing refers to would simply stay
live. They are what the theorem that the generated program does not leak
starts from (`codegen_no_leak`, section 8): its accounting of blocks is a
conclusion of the statement and call claims (`leak_step`, section 12.4),
and the two cases that use the rules are the exit of a scope and the
assignment. Where Core copies, the
generated code may share: a cell created by `bind_const_local` (a by-value
parameter, a `Let` variable, a `ref` to a read-only base) holds a copy of a
value in Core, and in MiniC it is a pointer to the place of the term it
was bound to. When that term is an lvalue, the cell shares its region and
its heap blocks with the cell the lvalue is based on, or with a global
constant, which is an lvalue with no cell. Sharing is sound because such a
const cell and its origin are never written while both are live: a `Let`
body is pure; a by-value parameter's origin belongs to a suspended caller
and, by the aliasing check, is not reachable through the callee's `ref`
parameters; a read-only base and a global are never written.

The simulation states ownership by saying which cells can be *written*,
and nothing about which cells share:

- The relation has a set `FM_Mut` of mutable cells, and its clause
  `mut_owned` (section 12.3) is about them only: each owns its heap blocks
  as a tree (`cell_owned`) and reaches heap blocks only, two of them are
  disjoint in regions and in
  reachable blocks, and none is in or reaches the block of a global. A
  const cell is constrained by nothing but the footprint and its bound
  (what it reaches is a heap block or older than the cell, `heap_ok`). So
  the cell of
  `x` in `let x = a in ...` may be the place of `a`, a const cell may be
  bound to a global record (`let x = g in ...` puts the place of `g` in a
  pointer variable), and a parameter of type `T[]` may be a descriptor
  temporary whose data pointer points into another cell or into the block
  of a global: its `cell_reach` contains that block (at every descriptor
  type `reach_blocks` counts the block that the data pointer points into,
  whatever kind of block it is), and no clause forbids it.
- What keeps a const cell from being changed under its reader is an
  invariant that holds between statements and not inside a term,
  `stmt_inv` (section 12.4): every cell that is not mutable is apart
  from the frame's *write set*, the frame's own mutable cells and the
  targets of its `ref` parameters. Apart means: its bytes and the byte
  ranges that its representation reads (for a `T[]` view, the data) are
  disjoint from the ranges that can be written, and it neither lies in
  nor reaches a heap block that the write set owns. The comparison is of
  bytes and not of blocks, because a view of one part of a record may be
  passed next to a `ref` to another part of it. It is not part
  of the relation because it fails while the body of `let x = a in ...`
  is evaluated, when the cell of `x` is the place of the writable `a`;
  inside a term nothing is written, so nothing is needed. Every statement
  case maintains it (section 12.8), and the call establishes it for the
  callee (section 12.10).

Ownership is not stated with a *root map* over whole cells (cells with the
same root may share, others are disjoint). One root per cell is not enough
for the shapes above: a `T[]` view has a region of its own and reaches
another cell's block, so the reach of one cell has to be compared with the
region of another, by byte ranges; and a const cell may lie in or reach
the block of a global. `StateRep.thy` has the notions for one cell
(`cell_rep`, `cell_reach`, `cell_owned`) and for the globals
(`globals_rep`); the conditions between cells are `mut_owned` and
`stmt_inv`.

Two facts about terms that are not lvalues make the sharing above the
only sharing there is. Both are conclusions of the place claim, proved
for every term (section 12.4):

- The place that `lower_addr` gives for a term that is not an lvalue is
  in a block that the term's own statements allocated (a temporary or a
  return buffer), never inside the storage of a variable.
- Every block that its value reaches is such a block too. For a value
  that Core checked in a value position (the fields of a record, the
  payload of a constructor, the elements of an array literal, the result
  of a `Let`, a `Match` or a call) the set is empty: a value of complete
  type that is not allocated reaches no heap block
  (`unallocated_reach_empty`, section 12.7; every allocatable array in it
  has no elements, and a descriptor with no elements has a null data
  pointer). Without this, the temporary of `{f = a, g = b}` would be a
  byte copy of two descriptors and would share heap blocks with two
  cells.

So a const cell bound to a term that is not an lvalue is bound to storage
that no older cell shares, and a const cell bound to an lvalue is a name
for the place of that lvalue: in general a sub-range of the base cell's
region (`let x = a.f in ...`), or a place in a heap block that the base
cell reaches (`let x = a[i] in ...` with `a: T[*]`), or a place in the
block of a global.

The statement about the interpreter alone, that in executable code a
well-typed term that is not an lvalue evaluates to a value that is not
allocated ("I1"), is proved: `non_lvalue_not_allocated`
(`interpreter/NonLvalueUnallocated.thy`, section 12.7). The simulation of
terms does not use it: the two facts above are what it needs, and they
say more (where the place is) and less (a descriptor temporary made by a
cast of such a term does reach a block, a new one).

*Counting* (`RepValCount.thy`). The update lemmas above and those of the
simulation bound what a value reaches after a change from above: no more
than before, and what the new part reaches. The bound from below, which
is what "no block was lost" needs, comes from counting and not from a
second set of update lemmas. `nblk env ty v` is the number of arrays in
the value `v` of type `ty` that have a data block: those at a dimension
list that is not fixed, with at least one element. It is a function of
the type and the Core value alone. `reach_card`: a represented value that
owns what it reaches (`rep_val`, `val_owned`) reaches a finite set of
exactly `nblk env ty v` blocks, in whatever memory and through whatever
bytes. `nblk_update`: for a typed value `v`, Core's update at a path
(`update_value_at_path v path v' = Inr w`, where the value `vo` was)
satisfies `nblk ty w + nblk ty' vo = nblk ty v + nblk ty' v'`. So when
the set of blocks that a cell reaches after a change is known to be
inside a set of the same finite cardinality, the two are equal. A value
that is not allocated, at a complete type, and a value that reaches no
block have `nblk = 0` (`unalloc_nblk`, `reach_empty_nblk`,
`SimLeak.thy`).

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
printed so far); supplying a model is a few lines per function. They are
there to run the examples (section 7). The models that are proved to
satisfy the hypothesis are in `codegen/ExternModels.thy` (section 6.2).

### 6.2 The hypothesis of the final theorem: `extern_rep`

Defined in `codegen/ExternRep.thy`, outside any locale. It is a hypothesis
of `codegen_correct` (section 8) and, at the ghost-erased signature, of
`compile_modules_correct` (section 8.1); the relation of the simulation carries
it for every extern function of the module (`funs_rel`, section 12.3), and
the two call claims are proved from it for a function without a body
(section 12.11). The theorems about leaks have a second hypothesis beside
it, `extern_no_leak` ("A function that does not leak", below).
`extern_rep` is stated for an extern `f` with Core implementation
`E :: 'w ExternFunc`, MiniC model `M :: 'w MExtern` and `FunInfo` `info`.
The Core function is applied to the world, the instantiation and the
argument values, as the interpreter applies it (`call_body`):

> `extern_rep env enc hmap info E M`: for every world `w`, every
> instantiation `tys` of `f`'s type parameters at ground, well-kinded,
> complete types without mathematical types and of a size below `2^64`,
> all Core values `vs` of the instantiated parameter types
> (`inst_param_types`, `value_has_type`), every well-formed memory `mem`
> (`mem_wf`) and all MiniC values `retArgs` and `argVals` such that
> `args_rep env enc hmap info tys vs mem retArgs argVals` holds:
> if `E w tys vs = Some (w', refUpds, ret)` then the model, applied to `w`,
> `mem` and the list `retArgs @ sizes @ argVals` (`sizes` the sizes of
> `tys` as `uint64_t`s), returns `Some (w', mem', r)` for some `mem'` and
> `r` such that
>   - `frame_kept (pieces_R pcs) (pieces_X pcs) mem mem'`, for `pcs` the
>     pieces of the call (below): every block live in `mem` that is not a
>     block of a piece is live in `mem'` with the same length and the same
>     bytes outside the ranges of the pieces, and a block that was dead in
>     `mem` is dead in `mem'`; new blocks may appear;
>   - `MM_Next mem ≤ MM_Next mem'` and `mem_wf mem'`;
>   - `results_rep`: `refUpds` has one value for each `ref` parameter, in
>     parameter order, and the pointer that was passed for the parameter
>     points, in `mem'`, to bytes that represent it (`rep_val`), which owns
>     the blocks that it reaches (`val_owned`); the blocks of its piece in
>     `mem'` are blocks of the pieces of the call or new (`{MM_Next mem
>     ..}`); for a `ref` parameter of an incomplete type the bytes at the
>     pointer are the same in `mem'` as in `mem`; the new values of two
>     `ref` parameters reach no block in common; and the result `ret` is
>     the returned scalar (`r = Some` of its `scalar_val`), or is
>     represented in the return buffer (`r = None`), or (unit type) `r =
>     None`.
>
> Where `E w tys vs = None` nothing is asked of the model: it may return
> anything there, `None` included.
>
> `hmap` gives the pointers of extern handles throughout (so it is a fixed
> injection shared by all externs).

*The pieces of a call.* A *piece* is a byte range and a set of blocks: the
range may be written, the blocks may be changed in any way, freed
included. `ptr_piece env enc mem ty v p` is the piece of a pointer `p` to
the bytes of a value `v` of type `ty`. At a complete type its range is the
`|ty|` bytes at `p` (`piece_range`; no range for a fixed array with no
elements, `empty_array`) and its blocks are the blocks that the value
reaches (`piece_reach`, which is `reach_blocks` there): the heap blocks
that the value owns. At an incomplete type `T[]` the range is the data
that the descriptor at `p` points to, and the blocks are what the elements
reach: not the descriptor, which is a view and is not written (risk 18),
and not the block of the data, of which the array is only a part.
`call_pieces` is the list of the pieces of a call: the return buffer, if
there is one (its range and no block), and `ptr_piece` of every `ref`
argument. `pieces_R` is the set of the ranges and `pieces_X` the union of
the block sets.

These are the notions of the write set of a frame (section 12.4), which
is stated with the same definitions (`wr_range` and `wr_reach` there are
`piece_range` and `piece_reach` at the module's environment, `frame_kept`
is the memory part of the frame clause `ext_frame`): what a `ref`
parameter lets an extern function write is what a `ref` parameter lets a
Core function write, the piece of a target. For the caller, the piece of
a `ref` argument is therefore a piece of its own write set, or a part of
one.

*The arguments* (`args_rep`, `arg_rep`). `retArgs` is the pointer to the
return buffer, a readable range of the size of the instantiated return
type, if `ret_kind` of the *declared* return type is `RK_Buf`, and is
empty otherwise. An argument is a scalar or a pointer according to
`param_by_ptr` of the *declared* parameter type:

- a scalar by-value argument is its `scalar_val`;
- any other by-value argument is a pointer to bytes that represent the
  value. The function only reads them, and what it reads is apart from
  what the call may write (`region_apart` against the ranges and the
  blocks of the pieces): the bytes of the value, and the byte ranges that
  its representation reads outside them (`reach_ranges`: the data of a
  by-value view, and so on down), are disjoint from every range of a
  piece; the block of the pointer is in no block of a piece, and the
  value reaches none. A value of a complete fixed array type with no
  elements (`placeless`) has no bytes, and nothing is asked of where its
  address lies among the ranges, only of its block;
- a `ref` argument is a pointer to bytes that represent the value, which
  owns the blocks that it reaches (`val_owned`). If its type is
  incomplete, the descriptor at the pointer is disjoint from every range
  of a piece and its block is in no block of a piece.

And the pieces of the call are apart (`pieces_apart`): two of them have
disjoint ranges and disjoint blocks, and the range of none is in a block
of any.

*Why the declared types decide (risk 19).* The C prototype of a generic
extern function is made from the declared types, and so is the generated
call (section 3.4): `ext<T>(x: T)` called at `i32` passes a `char *` to
the bytes of the `i32`, and a declared return type `T` always goes through
the return buffer. The representation and the size are those of the
instantiated type. `id<T>(x: T): T` is the model that tests it (below).

*Why the frame condition is stated over pieces (risk 21).* For a `ref`
parameter of an incomplete array type the function is given a descriptor,
and the data that it points to need not be a block of its own. In
`fill(r.buf)` with `type R = {buf: u8[4], n: i32}` and `extern function
fill(ref bytes: u8[])` the generated call passes a descriptor temporary
whose data pointer is the address of `r`. After the call the cell of `r`
has to represent Core's value, in which `n` is what it was, so the
function may write the four bytes of `buf` and no other byte of the block;
likewise for one row of a matrix, and for `fill(m[0])` while a const view
of `m[1]` is live. `get_random_seed(ref bytes: u8[])` of `packages/random`
and `read_bytes` of `packages/io` have this shape. The statement
invariant compares bytes and not blocks for the same reason (section
12.4).

*Why `region_apart`, and not all regions pairwise disjoint (risk 17).* The
aliasing check of section 3.4 only separates each `ref` argument from the
other arguments, and lets by-value arguments share bytes with each other
and with the caller's locals (`f(x, x)`, or `f(cast<T[n]>(a), a[0])` with
`a` allocatable, are normal Core runs). The generated call site passes the
*place* of a by-value aggregate argument (no copy, section 3.4), so on
`f(x, x)` a premise of pairwise disjointness would be false and the
hypothesis would give nothing. The premise therefore separates what the
function may write (the pieces) from each other and from everything that a
by-value argument lets it read, and says nothing about two by-value
arguments. That is what the aliasing check guarantees. "Everything that
it lets the function read" includes the data of a by-value view: for
`ext(ref x: u8[4], s: u8[])` called with a view `s` of `x`, Core passes a
copy of the elements and C the same bytes twice, so no C function gives
Core's result; the aliasing check excludes the call, and the premise has
to exclude it too, or no honest model could satisfy the hypothesis.

*Why the bytes of a `ref` region of incomplete array type are unchanged
(risk 18).* For `ext(ref x: T[])` called with a `T[*]` cell the pointer is
the address of the cell's own descriptor (the cast keeps the location,
section 4), and Core writes the extern's new value back through the cast
(`apply_ref_updates`), keeping the sizes. If `results_rep` only asked that
the bytes at the pointer represent that value, a model could leave a
descriptor pointing at a new block or at an interior offset of the old
data block, and the `T[*]` cell would no longer own a block it can free:
this is the whole write through an ownership-dropping cast that
`path_casts_ok` excludes, and the only one executable Core can perform
(risk 15). So for a `ref` parameter of an incomplete type the bytes at the
pointer must be the same in `mem'` as in `mem`; the extern may change only
the elements. (Only the top-level dimensions matter: a record with a `T[]`
field cannot be the type of an executable cell, since array casts apply
only at the top of a type.)

*What an update may reach.* The value handed back through a `ref`
parameter owns its blocks, and they are blocks of the pieces of the call
or blocks that did not exist before it (at or above `MM_Next mem`, which
with `mem_wf` makes them apart from everything the caller has). They may
be blocks of the piece of *another* `ref` argument: an extern function
that exchanges two `T[*]` arrays is allowed what a Core function with two
`ref` parameters and a `swap` is allowed. Two updates reach no block in
common: otherwise a function that allocates one block and stores its
address in two `T[*]` parameters would satisfy the hypothesis and leave
the caller with two cells that own one block. A block of a piece that no
update reaches is one that the function freed or dropped; `extern_rep`
says nothing of it, and neither of a block that the function allocated
and that no update reaches. That is the business of `extern_no_leak`.

*A function that does not leak: `extern_no_leak`.* A predicate of its
own (`ExternRep.thy`), with the arguments of `extern_rep`. It is a
hypothesis of `codegen_no_leak` (section 8) and, at the ghost-erased
signature, of `compile_modules_no_leak` (section 8.1), and of no other
theorem: `codegen_correct` covers a model that leaks.

> `extern_no_leak env enc hmap info E M`: under the premises of
> `extern_rep` (the world, the type arguments, the values, `mem_wf mem`,
> `args_rep`), if `E w tys vs = Some (w', refUpds, ret)` and the model,
> applied to `w`, `mem` and the same argument list, returns `Some (w'',
> mem', r)`, then, with `U = results_X env enc info tys mem' argVals
> refUpds`:
>   - *nothing is allocated and kept back*: every block `b` with `MM_Next
>     mem ≤ b` that is live in `mem'` is in `U`;
>   - *nothing is dropped*: every block of `pieces_X` of the pieces of the
>     call that is live in `mem'` is in `U`.

`results_X` is the set of blocks that the new values of the `ref`
parameters reach in `mem'`: the union, over the `ref` parameters, of the
block set of `ptr_piece` in `mem'` of the pointer that was passed, at the
parameter's type and the value that `E` handed back (what the value
reaches at a complete type, what the elements reach at `T[]`). So what
the function allocated, it handed back through a `ref` parameter or
freed; and what it was given through a `ref` parameter and did not hand
back, it freed. In C terms: every `malloc` of the function is matched by
a `free` in it or by a descriptor of a `ref` argument that points to the
block when it returns, and a block that a descriptor of a `ref` argument
pointed to on entry is pointed to by one on exit or has been freed.

- The model's result is a premise (`M .. = Some (w'', mem', r)`), where
  `extern_rep` concludes that there is one; the model is a function, so
  it is the same result. The two hypotheses are used together:
  `extern_no_leak` alone does not say that `mem'` represents the
  updates, and the proof of the call (section 12.11) takes from
  `extern_rep` that each update owns what it reaches and that two updates
  reach no block in common.
- With `frame_kept` and `mem_wf mem` (from `extern_rep`) the first
  clause covers every block that is live in `mem'` and was not live in
  `mem`: a block that was dead stays dead, and a live block of a
  well-formed memory is below `MM_Next`.
- The result `ret` is not mentioned: Core checks that it is not allocated
  (R4 of section 10), so it reaches no block.
- The data of a view. For a `ref` parameter of type `T[]` the piece has
  the blocks that the *elements* reach and not the block of the data
  (above, "The pieces of a call"), so neither clause speaks of the data
  block: it is not new, it is in no piece, and by `frame_kept` it stays
  live. A function must not free the data of a `ref T[]`, and
  `extern_rep` already says so.
- An extern handle is opaque: `reach_blocks` of a `CV_Extern` is empty.
  A model that allocates a MiniC block for a handle (and hands the handle
  back as the result or inside a `ref` value) does not satisfy the first
  clause, and the theorems about leaks do not apply to a program that is
  linked with it. They say nothing about resources other than MiniC
  blocks.
- Where `E` is undefined nothing is asked, as in `extern_rep`.

`extern_no_leak_same_blocksI` is the easy case: a model that never
changes which blocks are live, for a function whose `ref` arguments reach
no block, satisfies the hypothesis.

*What is a premise and what is not asked.* `mem_wf mem` is a premise
because a model that allocates at `MM_Next` would overwrite a live block
of an ill-formed memory. The premises on the type arguments hold of every
call of executable code (section 3.2), and the size bound makes
`MV_U64 (int |ty|)` a `uint64_t`. The hypothesis does not ask that the
result owns its blocks or reaches only new ones: Core checks the result
of an extern function as it checks a Core callee's (`value_position`, R4
of section 10), so it is not allocated and reaches nothing. It does not
ask that the result of a function of unit type is `{}`: that is a
statement about `E`, and the typing clause of `extern_fun_contract` gives
it.

*The type arguments (risk 22).* `'w ExternFunc`
(`interpreter/InterpState.thy`) is a partial function of the world, the
type arguments of the call and the argument values (`None` where the
function is not defined; "The Core function is partial", below):

    'w ExternFunc = 'w ⇒ CoreType list ⇒ CoreValue list ⇒ ('w × CoreValue list × CoreValue) option

It takes the type arguments because the results of a generic function may
depend on them. `alloc_array<T>(ref array: T[*], dim: u64)` is the
example: its arguments, an empty array and a number, are typed at every
`T`, and the array that it hands back holds `dim` default values of `T`
(an array value holds its elements, and a default `i32` is not a default
`bool`), so a function of the world and the values alone could not be
typed at every instantiation and return an element. The list that
`call_body` passes is the call's type arguments with the caller's own
type variables replaced (`map (apply_subst (IS_TyArgs st)) tys` for a
call with type arguments `tys` in the state `st`): one ground type for
each type parameter of the function, in order, the list of which the
`IS_TyArgs` of a callee is made. They are the types whose sizes the
generated call passes (section 3.4), and they need not be runtime types:
an extern function can be called from ghost code.

`extern_fun_contract` (`interpreter/ExternContract.thy`), a hypothesis of
`codegen_correct` (section 8) and of the well-formedness of the
interpreter's state that type soundness starts from
(`MakeInterpStateCorrect.thy`), speaks of the function applied to all
three. It has three clauses. The first two are about the inputs at which
the function is defined: like `extern_rep`, each is an implication from
the equation `E w tys vs = Some (w', refUpds, ret)` and asks nothing
where `E w tys vs = None`. The typing clause `extern_fun_well_typed`
says: for every world, every list `tys` of ground, well-kinded types, one
for each type parameter, and all values typed at the parameter types
instantiated by `tys`, if `E w tys vs = Some (w', refUpds, ret)` then
`ret` and `refUpds` have the return type and the types of the `ref`
parameters instantiated by `tys`. The other two clauses are stated for
all type arguments. A function that is not `impure` returns the world it
was given, wherever it returns (whether it returns may depend on the
world).

The third clause, ghost independence (`extern_fun_ghost_independent`), is
an equation, for every world, all type arguments and every list `vs` with
one value for each parameter:

    E w tys (drop_ghost (param_ghost_flags info) vs)
      = map_option (λ(w', refUpds, ret).
            (w', drop_ghost (ref_param_ghost_flags info) refUpds, ret))
          (E w tys vs)

The call without the ghost arguments is the full call with the updates of
the ghost `ref` parameters dropped: it is defined exactly where the full
call is, at the same type arguments, with the same world and return
value. The C function is not given the ghost arguments, so neither its
results nor whether it has any can depend on them. Three lemmas read the
equation: `extern_fun_ghost_independentD` (from a defined full call to
the short one, the direction that the simulation of ghost erasure uses),
`extern_fun_ghost_independent_NoneD` (an undefined full call is undefined
without the ghost arguments) and `extern_fun_ghost_independent_SomeE` (a
result of the short call comes from a result of the full call). Two full
argument lists that differ only in ghost arguments have the same short
list, so `E` is defined at both or at neither. Of a function without
ghost parameters the equation says only that a defined call hands back at
most one update for each `ref` parameter (`ghost_independentI` of
`ExternModels.thy`).

`extern_rep` is stated for the same application: its `tys` is the
instantiation that the interpreter passes. Beyond ghost independence the
contract does not say where a function is defined (section 10).

The contract at the signature of the source program gives the contract at
the ghost-erased signature, which is the one that the passes after ghost
erasure work with. `extern_fun_contract_erase_ghost`
(`ghost_erasure/ExternContractErasure.thy`): in a well-formed environment
`env` without abstract types, an `E` that has the contract at the
signature `info` of a function that is not ghost has it at
`erase_ghost_funinfo info` in `erase_ghost_tyenv env`. The typing clause
is the one with content. The ghost arguments that a call at the erased
signature lacks are filled in with a value of their type; ghost
independence says that the full call has the same result up to the ghost
`ref` updates; the typing clause at the full signature types that result;
and the types of the result are well-kinded in the erased environment,
where a value keeps its type. Two facts carry this.
`ground_type_inhabited` (`interpreter/TypeInhabited.thy`): in a
well-formed environment without abstract types every ground, well-kinded
type has a value. `value_has_type_erase_ghost_tyenv`
(`ghost_erasure/EraseGhostValueTyping.thy`): a value typed in `env` at a
type that is well-kinded in `erase_ghost_tyenv env` is typed there
(`value_has_type_erase_ghost_tyenvD` is the other direction, for any
type). The environment must have no abstract types: a ghost parameter
whose type is an abstract type has no value, so the typing clause at the
full signature would say nothing about the call. The environment of a
closed, well-typed module has none.

A Core function with the behaviour of `alloc_array` satisfies the contract:
`alloc_array_core_contract` (`interpreter/ExternContractExample.thy`), for
the signature above and any `dflt` such that `dflt ty` is a value of every
ground, well-kinded type `ty`, proves `extern_fun_contract` of the function
that, given `[ty]` and `[a, n]`, hands back the allocatable array of `n`
elements `dflt ty` and the unit value. There is such a `dflt`
(`codegen/DefaultValue.thy`): `default_value` takes fuel, and the fuel
that it needs grows with the type, but with acyclic datatypes it does not
run out at some fuel for every type (`default_value_terminates`, from
`default_value_has_outcome` of `interpreter/DefaultValueOutcome.thy`,
which asks only that the datatypes are acyclic through their first
constructors; `datatypes_acyclic_first_ctor` says that acyclic datatypes
are, and the condition is also the last clause of `tyenv_well_formed`);
`dflt_of st ty` is its result at the least such fuel, and it has
the type (`dflt_of_typed`). The state is read only for its datatype
tables.

*The Core function is partial.* `E w tys vs = None` says that the extern
function is not defined at that world, those type arguments and those
values. In the interpreter the call is then a `RuntimeError`
(`call_body`): the error arises where the function is applied, after the
arguments have been evaluated, the aliasing check has passed and, in a
program that still has its contracts, the `requires` of the function
hold; before `apply_ref_updates`. `extern_rep` asks nothing at such an
input, and the contract only that the call without the ghost arguments is
`None` as well, so the model may do anything there, return
`None` (undefined behaviour) included; and `codegen_correct`, which
starts from a normal Core run, says nothing of a run that reaches such a
call. For a function that is defined everywhere the interpreter, the
contract and the hypothesis say what they would say of a total function.

Where `E` is defined it is deterministic in `(w, tys, vs)`, so whether an
allocation succeeds is decided by `w`: `E` returns `false` (and unchanged
refs) in exactly the worlds where the allocation "fails", and the
hypothesis forces `M` to return the representation of that same result,
so the MiniC extern fails exactly when the Core one does and never with
`None` on well-represented arguments at which `E` is defined.

The declared `requires` of an extern function is not a premise of the
hypothesis, and need not be. Contracts are erased before generation, and
`codegen_correct` is about the erased program; but a Core function that
is `None` outside its `requires` gives the erased program a
`RuntimeError` at the call where the full program has one (there the
false `requires` is the error, `checked_call`, and the function is not
looked at). So a C function that relies on its `requires`, as
`docs/c-interface.md` lets it, has an honest pair: the Core function is
`None` outside the `requires`, which stands for the false `requires`, and
the model does there what the C function does: it is `None` where the C
function has undefined behaviour (`incr_both`, below), and it may hand back a
memory that represents no Core value (`alloc_array` at size 0, below).
Where a Core function is defined is not tied
to the declaration, though: it may be defined outside the `requires` (the
other functions below are defined everywhere) and undefined inside it.
And where a `requires` mentions a ghost parameter (`f(x: i32, ghost p:
int) requires x < p`), a function with the contract cannot be `None`
exactly outside it: by ghost independence it is defined at `[x, p]` for
every `p` or for none. The honest function is then `None`, with or
without `p`, at the `x` at which no `p` makes the `requires` true: the
inputs that the C function, which sees `x` alone, need not handle. At any
other `x` it may be defined, and is then defined at `[x, p]` also where
the `requires` is false: the full program never applies it there (the
false `requires` is the error), and the erased program, if it comes to
the call, runs it.
A model has no outcome "the program stops". A C function that aborts
(`Test.c`'s `alloc_array` aborts when `calloc` fails, which it must when
`dim * |T|` is `2^64` or more, a size at which no array has a
representation) would have a Core function that is `None` where it
aborts: a Core run that reaches the abort is a `RuntimeError`, and the
theorem says nothing about it.

What a reader must not conclude: a Core function that is `None`
everywhere satisfies the contract and is related by `extern_rep` to every
model. The two hypotheses say that the model does what the Core function
does where that is defined. That a Core function is defined where it
should be has to be read off the function itself (for the pairs below,
the lemmas `.._defined`); and of a particular run it is part of the
premise that the Core run is normal: every extern function was defined
at every call of that run.

Externs are called in Core with the caller's `ref` lvalues resolved and
their updates written back by `apply_ref_updates`; on the MiniC side the
extern writes through the pointers directly. The pieces are apart by the
aliasing check, so the two agree.

*Honest models satisfy it* (`codegen/ExternModels.thy`). A hypothesis that
asked too much of a model would make the theorem say nothing about the C
functions that exist, and no proof that uses the hypothesis would show
it. So for six extern functions, each chosen for a clause, there is a
`FunInfo`, a Core function with `extern_fun_contract`, a MiniC model that
does what the C function does, and the lemma that the two are related by
`extern_rep`, for every environment and every valid encoding. Since the
hypothesis asks nothing where the Core function is `None`, each Core
function also has a lemma that says where it is defined. Each pair also
satisfies `extern_no_leak` (the lemmas `.._extern_no_leak`, below the
table). The theory is not imported by the simulation.

| Function | Core function, model | Lemma | The clause it tests |
| --- | --- | --- | --- |
| `print_i32(i: i32)` | `print_i32_core`, `print_int_model` | `print_i32_extern_rep` | no piece; the world changes |
| `free_array<T>(ref array: T[*])` with `requires forall (i: u64) i < sizeof(array) ==> !allocated(array[i])` (`Test.b`) | `free_array_core`, `free_array_model` | `free_array_extern_rep` | a block of the piece is freed and the descriptor is written. `rep_val` at `T[*]` gives a whole block at offset 0, which is what the model needs in order not to return `None`. The Core function is `None` where an element holds an allocated array |
| `alloc_array<T>(ref arr: T[*], size: u64): bool` of `packages/coretypes` (`Array.b`, `Array.c`) | `alloc_array_oracle env enc ask dflt`, `alloc_array_oracle_model enc ask` | `alloc_array_extern_rep` (any `dflt` whose values are represented by zero bytes), `alloc_array_default_extern_rep` (at `dflt_of st`) | the type argument on the Core side; the world decides; a new block above `MM_Next`, which the update reaches; `default_value_rep_zero` |
| `fill(ref bytes: u8[])` | `fill_core` (every element 0), `fill_model` (reads the descriptor, zeroes the elements) | `fill_extern_rep` | the piece is the range of the elements, with no block; the descriptor is read and unchanged; the premise that the descriptor is apart from the range is used |
| `id<T>(x: T): T` | `id_core`, `id_model` (copies `size` bytes to the buffer) | `id_extern_rep` | risk 19: a pointer and a buffer at every `T`; `region_apart` is what shows that the copy does not overwrite what the argument's representation reads |
| `foo(ref x: i32, y: i32): i32 = "bar"` with `requires x < I32_MAX; requires y < I32_MAX;` (example 3 of `docs/c-interface.md`) | `incr_both_core`, `incr_both_model` | `incr_both_extern_rep` | a C function that relies on its `requires`: the Core function is `None` outside them, and the model is `None` where the C function has undefined behaviour |

Where the Core functions are defined: `print_i32_core`, `fill_core` and
`id_core` at every input (`print_i32_core_defined`, `fill_core_defined`,
`id_core_defined`); `free_array_core` exactly where its argument is not
an array one of whose elements holds an allocated array
(`free_array_core_defined`; "allocated" is `is_allocated` with the
oracle that says no of every handle, since an `ExternFunc` is not given
the oracle of the state and a handle has no block);
`alloc_array_oracle` exactly at one type argument, an array with no
elements and a size that is not 0 (`alloc_array_oracle_defined`);
`incr_both_core` exactly at two integers below `I32_MAX` (`incr_both_core_defined`),
which at two values of the type `i32` means that it is undefined exactly
where one of them is `I32_MAX` (`incr_both_core_undefined_typed`).

The pair for `alloc_array` has an oracle `ask :: 'w ⇒ nat ⇒ bool × 'w` on
both sides: for a world and a number of bytes, whether the request
succeeds, and the world after it. The lemmas hold for every oracle, so
"always succeeds" and real exhaustion are instances. The Core function is
defined where the two `requires` of the declaration hold (`sizeof(arr) ==
0`, `size != 0`) and is `None` everywhere else. The model does what the
code of the C function does at every input, with no special case: at
`size = 0` it asks for 0 bytes, and if the request is granted it stores
the address of the block and returns `true` (`calloc(0, ..)` may return a
pointer that is not null, and an empty array is represented by the null
pointer only); at an array that is not empty it overwrites the descriptor
and so drops the block that the array had. Both are outside the
`requires`, and nothing is asked of the model there. Inside them: when
`size * |T|` is `2^64` or more both sides return `false` and leave the
array and the world as they were, which is what the C function does
(`calloc` fails). Otherwise the oracle is asked; if it grants, the Core
function hands back `size` default values of `T` and `true`, and the
model allocates a block of zero bytes and writes the descriptor.

The pair for `incr_both` shows what the partial Core function is for. The C
function reads the `int32_t` at the pointer, increments it, writes it
back and returns `y + 1`; where `x` or `y` is `I32_MAX` it has signed
overflow, which is undefined behaviour, and the `requires` of the
declaration exclude exactly that. `incr_both_core` is `None` if either number
is `I32_MAX` or more, and otherwise leaves the world as it is, hands back
`x + 1` for the `ref` parameter and returns `y + 1`. `incr_both_model` does
what the C function does: it loads the `int32_t`, is `None` if either
number is `I32_MAX`, and otherwise stores the incremented number and
returns `y + 1`. So Core's `None` is the false `requires` and the
model's `None` is C's undefined behaviour, and `extern_rep` relates the
two functions without a premise about the `requires`.

*The models do not leak.* `extern_no_leak` is proved for the same pairs,
for every environment and every valid encoding unless said otherwise:

| Lemma | Why |
| --- | --- |
| `print_i32_extern_no_leak`, `id_extern_no_leak`, `fill_extern_no_leak`, `incr_both_extern_no_leak` | by `extern_no_leak_same_blocksI`: the model only writes, and the function has no `ref` parameter or one whose values reach no block (an `i32`; a view of `u8`, whose data is not a block of the piece) |
| `free_array_extern_no_leak` (in a well-formed environment) | where the Core function is defined no element holds an allocated array, so the elements reach no block (`unallocated_reach_empty`, which is what needs the well-formed environment) and the piece of the argument is the block of its data, or nothing for an empty array; the model frees that block and allocates none |
| `alloc_array_extern_no_leak` (any `dflt` whose values are represented by zero bytes), `alloc_array_default_extern_no_leak` (at `dflt_of st`) | where the Core function is defined the array is empty, so the piece has no block; the model allocates one block when the oracle grants, and that block is the data of the array that it hands back; when the request is refused or too large it allocates nothing |

`free_array` is the pair in which the hypothesis decides where the Core
function is defined. The C function frees the data of the array and
nothing that an element owns. On an array of non-empty allocatable
arrays the elements' blocks are blocks of the piece, stay live and are
reached by nothing afterwards, so the second clause fails there; the
`requires` of the declaration excludes exactly these arrays, and the Core
function is `None` on them, as a function that relies on its `requires`
is ("The Core function is partial", above). `extern_fun_contract` and
`extern_rep` hold of the pair as before.

`Test.c`'s `alloc_array`, which the tests link, still has no model. An
honest pair for it would have a Core function that is undefined where the
C function aborts ("The Core function is partial", above); none is in the
session. `print_i32_info` is declared `impure`, as a function that
changes the world has to be for `extern_fun_respects_purity`; the
declaration in `Test.b` is not.

*Against `docs/c-interface.md`.* The document says how the arguments are
passed (scalars by value, everything else and every `ref` as a pointer, a
generic `T` as a pointer, the return buffer first, one size for each type
parameter), that a by-value aggregate is not written, that the descriptor
of a `ref T[]` is not written and only its elements may be, that the
result is not allocated, that an array with no elements has a null
pointer and any other a pointer to allocated heap memory, what `impure`
means for a C function (a function that is not `impure` does no input or
output, reads and changes no global state, and its results depend on its
arguments only), and the aliasing rules: the memory reachable from a
`ref` argument overlaps neither that of another `ref` argument nor that
of a by-value argument nor the return buffer, which Babylon guarantees on
entry and the C function must keep true on exit (so that two values
handed back through `ref` parameters share no block, as "What an update
may reach" above asks). It also says that the compiler verifies the
`requires` of an extern function at every call site, so that the C
function may rely on them; `incr_both` is a pair for such a function. It
does not say what `extern_no_leak` asks: that a block which the function
allocates is freed by it or left in the descriptor of a `ref` argument,
and that a block which a `ref` argument owned on entry is freed or still
owned by a `ref` argument on exit ("Writing to arrays" there says what a
function may do to a descriptor, not that the old block must not be
lost). Two things that `extern_rep` asks are left
implicit there: that nothing of the caller's memory is written other than
the return buffer, the bytes of the `ref` arguments and the blocks that
they own (the document says what may be written and that a by-value
argument is read-only, not that this is all); and that a pointer stored
into a descriptor points to the start of a block which is either one that
a `ref` argument owned or a new one (the document says "allocated heap
memory").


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

Both are proved: the typing theorem in `codegen/CodeGenTyping.thy`, the
simulation theorem in `codegen/CodeGenCorrect.thy`. Section 12 describes
the proof of the second (the relation between the two states, the claims,
the step of the induction, and the start: section 12.6). A third theorem,
`codegen_no_leak` (`codegen/CodeGenNoLeak.thy`, at the end of this
section), strengthens the second: the generated program leaves no block
behind.
`rep_val`, `extern_rep` and `hmap` are those of sections 4 and 6.2;
`datatypes_acyclic` (every datatype is non-recursive) and
`core_module_sizeable P m` are those of section 3.2 (the static size bound
at pointer size `P`, which includes acyclicity of the call graph and of the
datatypes, the tag-size bound, and the facts that every closed type of the
program, every type of a body and every data buffer of a global's value
has a byte size below `2^64` at the bounds). `sizeable_check` in `compile_modules` establishes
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
prototype of section 3.4 (`prog_ok`). The simulation's relation
(`frame_rel`, section 12.3) does not contain it: its clauses describe the
MiniC state directly. `scope_ok prog sc st`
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

    theorem codegen_correct:                      (* proved *)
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
`InsufficientFuel` of the Core run are out of scope. A call of an extern
function at an input where its Core function is not defined is a
`RuntimeError` (section 6.2), so the premise that the run is normal also
says that every extern function was defined at every call of the run.
There is no
hypothesis that the match patterns are flat (`core_module_flat m`), and
none is needed: the lowering of a match fails on a pattern that is not
flat (`arm_cond`), and every claim of the simulation starts from a
successful lowering, so a module with such a pattern has no `prog`. The hypothesis
about extern functions quantifies over every name of `coreExterns` that
has a signature, which is the form that `make_interp_state_matches_env`
takes; `make_interp_state` consults `coreExterns` only for the functions
of the module without a body, so a user of the theorem can leave every
other entry out. In the other direction, a closed module whose functions
without a body all have an entry in `coreExterns` has a state
(`make_interp_state_succeeds`, `MakeInterpStateCorrect.thy`); the
theorem takes the state as a hypothesis all the same, and
`compile_modules_correct` (section 8.1) obtains it that way. `main` itself may be an extern function (`check_main`
does not look at the body); the theorem covers that.

*How it is proved* (section 12.6 has the details). The locale of the
simulation is interpreted at the context that `run_program` builds. The
allocation of the globals succeeds and their initialisation runs
(`global_init`), to a state of which the relation of the first frame
holds, with the state that `make_interp_state` built (`init_frame`). The
call of the Core `main` is then an instance of the call claim `call_sim`,
which holds at every fuel (`sim_all`): it gives the run of the call
statement and the equality of the worlds. The generated `main` returns 0
and its frame, in which nothing was declared, is left.

*The extern functions.* The hypothesis about them is `extern_rep` of
section 6.2, with the model looked up under the Babylon name of the
function, as `call_fun` looks it up. The simulation uses it through the
relation: `funs_rel` (section 12.3) says of every function of the module
without a body that the `ExternFunc` which the interpreter's state has
for it and the model which the MiniC context has for it are related by
`extern_rep`. The interpreter's state never changes its functions, so the
clause is established once, for the state that `make_interp_state`
builds, from this hypothesis (`st_funs_rel`, `InitFrame.thy`); only the
functions of the module without a body matter to it. `extern_fun_contract`
is needed
for the well-formedness of that state (`state_matches_env`, from which
the simulation takes it); the call claims are proved from the typing of
the results that type soundness gives, and do not use the contract
otherwise. What the two hypotheses ask where a Core function is not
defined (nothing), and what that means for a C function that relies on
its `requires` or that aborts, is in section 6.2, "The Core function is
partial".

*The mode.* The interpreter's state has a field `IS_Ghost`, and `NotGhost`
there means that executable code is being run; it is in that mode that
`value_position` makes its check (section 10). The theorem needs no
hypothesis about it: `make_interp_state` gives a state in `NotGhost` mode
(`make_interp_state_IS_Ghost`), a statement or a call hands back the mode
it was started in (`interp_statement_static`,
`interp_function_call_static`), and the mode is raised only by a statement
with a ghost flag or by the argument of a ghost parameter, neither of
which a ghost-free module has (`GhostFree.thy`; read off the definitions,
not a lemma). The per-frame relation says `IS_Ghost st = NotGhost`
(clause 3 of `frame_rel`, section 12.3), for two reasons. The term parts of `type_soundness` assume
that the state is in the mode the term is typed in, and its statement
parts that a state in `NotGhost` mode runs a function that is not ghost.
And a simulation claim starts from a normal Core result, so in `NotGhost`
mode every value that was in a value position is known not to be
allocated, which is what makes the generated byte copies right.

**The generated program does not leak.**

    theorem codegen_no_leak:                      (* proved *)
      assumes (the hypotheses of codegen_correct)
          and "∀f info E M. fmlookup (TE_Functions (CM_TyEnv m)) f = Some info
                 ∧ fmlookup coreExterns f = Some E ∧ fmlookup minicExterns f = Some M
                 ⟶ extern_no_leak (CM_TyEnv m) enc hmap info E M"
      shows "∃fuel' mem' mem0 G.
               alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
             ∧ run_program fuel' enc minicExterns prog w
                 = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)
             ∧ live_blocks mem' = live_blocks mem0"

`mem0` is the memory in which `run_program` calls the generated `main`:
the blocks of the globals, zero-filled, and nothing else (section 2.4).
`mem'` is the memory when `main` has returned. So the blocks that are
live at the end are exactly those of the globals: every block that the
run allocated, on the stack or by an extern function, has been freed. A
block is never reused and a freed block is gone, so a block that was
lost at any point of the run would still be live at the end, and the
statement about the end covers the whole run. The first two conjuncts
are `codegen_correct` again, so that the theorem can be read alone.

The new hypothesis is `extern_no_leak` of section 6.2 for every extern
function and its model. It is a hypothesis of its own, and
`codegen_correct` does not have it: a program that is linked with a
model that leaks is still simulated.

*How it is proved.* The locale of the simulation has a boolean parameter
`tight` of which nothing is assumed (section 12.1). When it holds, the
relation says of every extern function that its model does not leak
(`extern_ok`, section 12.3), and the claims conclude that no block was
lost (section 12.4, "The accounting of blocks"). The proof of the run of
the program is made once, for either value (`run_main`,
`CodeGenCorrect.thy`, section 12.6), with the conclusion `tight ⟶
live_blocks mem' = live_blocks mem0`; `codegen_correct` is its instance
at `False` and `codegen_no_leak` at `True`. The Core rules that it rests
on are the two leak rules of section 10: L1 at the exit of a scope and
of a function body, L2 at an assignment. The swap and the write-back of
an extern function's `ref` results, which Core does not check, need no
rule: a swap loses neither value, and the write-back is what
`extern_no_leak` is about.

*What the theorem does not say.*

- Nothing about a run that does not end normally: a Core run that is a
  `RuntimeError` (which includes every violation of the leak rules, and
  a call of an extern function where its Core function is not defined),
  a Core run that does not terminate, or a C function that aborts
  (`Test.c`'s `alloc_array` on exhaustion, which has no model).
- Nothing about extern handles, or about any resource other than MiniC
  blocks: a value of an extern type reaches no block (section 6.2).
- Nothing about the states in between, other than through the argument
  above.
- Nothing about C: the printer is not verified, and nothing relates a
  model to the C function that is linked in. The tests run the generated
  programs under `valgrind` (section 11.5).
- That a verified Babylon program has no `RuntimeError` is the
  verifier's business, and nothing about the verifier is formalised.

### 8.1 The whole compiler: `compile_modules_correct`

`codegen_correct` is about the generator, and its hypotheses are about the
module that the generator is given. `front_end/CompileModulesCorrect.thy`
composes it with the theorems of the stages before the generator into two
theorems about `compile_modules` (`CompileModules.thy`; section 10 lists
its steps), whose hypotheses are about the result of the compiler, the
target and the extern functions. `front_end/CompileModulesNoLeak.thy`
does the same with `codegen_no_leak` (`compile_modules_no_leak`, at the
end of this section). Write `M` for the linked module and
`N = normalize_module M`.

    theorem compile_modules_elab:                 (* proved *)
      assumes "compile_modules mainName bms = CR_Success prog"
      shows "∃ps M info.
               elab_program bms = Inr ps ∧ whole_program_link ps = Inr M
             ∧ core_module_well_typed M
             ∧ fmlookup (TE_Functions (CM_TyEnv (normalize_module M))) mainName = Some info
             ∧ FI_Ghost info = NotGhost ∧ FI_TyArgs info = [] ∧ FI_TmArgs info = []
             ∧ FI_ReturnType info = CoreTy_Record []"

    theorem compile_modules_correct:              (* proved *)
      fixes w :: 'w
      assumes "compile_modules mainName bms = CR_Success prog"
          and "elab_program bms = Inr ps" and "whole_program_link ps = Inr M"
          and "valid_encoding enc" and "enc_ptr_size enc ≤ codegen_ptr_size_bound"
          and "hmap 0 = MP_Null" and "inj hmap"
          and "⋀f cf. ⟦ fmlookup (CM_Functions M) f = Some cf; CF_Body cf = None ⟧
                 ⟹ f |∈| fmdom coreExterns"
          and "⋀f info E.
                 ⟦ fmlookup (TE_Functions (CM_TyEnv (normalize_module M))) f = Some info;
                   fmlookup coreExterns f = Some E ⟧
                 ⟹ extern_fun_contract (CM_TyEnv (normalize_module M)) info E"
          and "⋀f info E.
                 ⟦ fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv (normalize_module M)))) f
                     = Some info;
                   fmlookup coreExterns f = Some E ⟧
                 ⟹ ∃X. fmlookup minicExterns f = Some X
                     ∧ extern_rep (erase_ghost_tyenv (CM_TyEnv (normalize_module M)))
                                  enc hmap info E X"
      shows "∃st. make_interp_state w coreExterns externAlloc M = Inr st
                ∧ (∀d fuel st' v.
                     interp_function_call d fuel st mainName [] [] = Inr (st', v)
                     ⟶ (∃fuel' mem'. run_program fuel' enc minicExterns prog w
                           = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)))"

The first says what a successful compilation went through: the modules
were elaborated and linked into one Core module `M`, which is well-typed,
and `mainName` is in `N` a function that is not ghost, without type
parameters, parameters or a return value.

The second says what the generated program does. Its second and third
hypotheses only name `ps` and `M`, which exist by the first theorem and
are determined by `bms`. The others are, in order:

- the encoding and the handle map, which are parameters of the target
  (sections 2.2 and 4); the pointer size is within the bound that
  `compile_modules` runs the size check at, `codegen_ptr_size_bound`;
- every function that `M` declares without a body is supplied in
  `coreExterns`;
- every supplied function satisfies the extern contract at its signature
  in `N`, the signature of the source program (ghost parameters and
  contract included);
- every supplied function has a MiniC model under the same name, related
  to it by `extern_rep` at its signature in `erase_ghost_tyenv (CM_TyEnv
  N)`. That is the signature without the ghost parameters, which is the
  one of the C prototype, and so the one that a model can be stated at;
  this is why `erase_ghost_tyenv` appears in the statement.

The conclusion: the interpreter's state for `M` exists, and whenever the
Core `main` runs in it to a normal result, the MiniC program terminates
without undefined behaviour and returns 0, in the same final world. What
was said of the conclusion of `codegen_correct` applies: the Core runs
that are not normal are out of scope, and `externAlloc` is arbitrary. The
run of `main` is that of the source program, with its ghost code and its
pattern matches as the elaborator left them; the state of `M` is the
state of `N` (`make_interp_state` normalizes).

The theorems are about a successful result, and do not say when there is
one. Three facts that are believed of every elaborator output are not
proved, and `compile_modules` checks them at run time (section 10): that
the link succeeds, that `main` has in Core the signature of its
declaration (`check_main_signature`), and that every match that is not
flat has a variable as its scrutinee (`core_module_match_scrutinees_ok`).
The proof takes each of them from the check. The size check
(`sizeable_check`) is a property of the program and is taken from the
check likewise.

*How it is proved.* By composition. `compile_modules_SuccessE` reads the
steps off the definition; `compile_normalized_correct` goes from `N` to
the MiniC program with the state and the run as hypotheses; the theorem
obtains the state and applies it. With `E = erase_ghost_module N` and
`C = match_compile_module E`:

| Step | Fact |
| --- | --- |
| `M` is well-typed and closed | `elab_program_well_typed`, `elab_program_closed` |
| the state of `M` exists | `make_interp_state_succeeds` |
| `N` is well-typed and closed, with an empty substitution | `normalize_module_preserves_well_typed`, `core_module_closed_normalize_module`, `normalized_module_has_empty_subst` |
| the state of `N` is the state of `M` | `make_interp_state_normalize_module` |
| `main` in `N` | `check_main_signature_None` |
| `N` has no abstract types | `closed_module_no_abstract_types` (well-formedness and closedness) |
| the contract at the erased signature | `extern_fun_contract_erase_ghost` (section 6.2) |
| from `N` to `E`: the same call, at the same fuel, to the same world | `erase_ghost_module_simulation_noargs`; `erase_ghost_module_well_typed`, `erase_ghost_module_ghost_free`, `core_module_closed_erase_ghost_module` |
| from `E` to `C`: the same call, at some fuel, to the same world | `match_compile_module_simulation_noargs`; `match_compile_module_well_typed`, `match_compile_module_ghost_free`, `match_compile_module_closed` |
| `C` is sizeable | the check, `core_module_sizeable_def` |
| from `C` to MiniC | `codegen_correct` |

The environment of `C` is that of `E`, `erase_ghost_tyenv (CM_TyEnv N)`,
so the two extern hypotheses of `codegen_correct` are the erased contract
and the `extern_rep` hypothesis as stated. The rows from "`N` has no
abstract types" to "from `E` to `C`" are one lemma,
`compile_normalized_stages`: `C` is well typed, closed, ghost free and
normalized, the extern functions have the contract at its signatures,
and `main` runs in its state to the same world.

**The compiled program does not leak.**

    theorem compile_modules_no_leak:              (* proved *)
      fixes w :: 'w
      assumes (the hypotheses of compile_modules_correct)
          and "⋀f info E X.
                 ⟦ fmlookup (TE_Functions (erase_ghost_tyenv (CM_TyEnv (normalize_module M)))) f
                     = Some info;
                   fmlookup coreExterns f = Some E; fmlookup minicExterns f = Some X ⟧
                 ⟹ extern_no_leak (erase_ghost_tyenv (CM_TyEnv (normalize_module M)))
                                    enc hmap info E X"
      shows "∃st. make_interp_state w coreExterns externAlloc M = Inr st
                ∧ (∀d fuel st' v.
                     interp_function_call d fuel st mainName [] [] = Inr (st', v)
                     ⟶ (∃fuel' mem' mem0 G.
                            alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
                          ∧ run_program fuel' enc minicExterns prog w
                              = Inr (IS_World st', mem', MV_Int Signed IntBits_32 0)
                          ∧ live_blocks mem' = live_blocks mem0))"

The new hypothesis: every model satisfies `extern_no_leak` against the
supplied function of the same name, at the signature without the ghost
parameters, which is the signature at which `extern_rep` is asked. The
conclusion is that of `compile_modules_correct` with the conjunct of
`codegen_no_leak`: whenever the Core `main` of the source program runs
to a normal result, the blocks that are live when the MiniC `main` has
returned are those of the globals. The run that the premise speaks of is
the run of the source program, with its ghost code; ghost erasure keeps
the two leak checks (section 10), so a run that is normal there is
normal after erasure, where the generator's theorem starts.

It is proved as `compile_modules_correct` is
(`compile_normalized_no_leak`, from `compile_normalized_stages` and
`codegen_no_leak`). The hypothesis is stated at the environment of `C`
already, so no lemma about erasure is needed for it. What was said of
`codegen_no_leak` ("What the theorem does not say") applies.

*What the theorem does not cover.* It starts from the modules that the
front end produced (`bms`) and from the Core module that the elaborator
and the linker make of them: the lexer, the parser, the loader and the
renamer are outside it, and of the elaborator it uses that the output is
well-typed and closed. It ends at the MiniC program: the printer to C is
not verified, and `extern_clashes` is run by the driver (section 11).
And it takes the models of the extern functions as given: nothing here
relates a model to the C function that is linked in.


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
   every type fits at the bounds). Settled also in its dynamic part, that
   every instantiation a Core run performs respects the bounds. The
   relation carries it (`sizes_rel`, section 12.3), and the case that has
   to establish it, the call, is proved for a function with a body
   (sections 12.9 and 12.10: the size premise of every claim includes the
   bound of each call site, `callok`, which the step theorems derive for
   the callee's body from `sizeable_call_bound`). An extern function has
   no frame; its call passes the sizes of the instantiated type arguments,
   which are below `2^64` by the premise of the caller (section 12.11).
   The premise for `main` is trivial: it has no type parameter and its
   call no type argument (section 12.6). One size was outside the bound
   until the size check was extended to it: the data buffer of a global's
   value (section 3.2).
3. **Sharing between const cells and their origins** (sections 3.5, 4). The
   representation relation cannot be a plain injection from cells to
   regions. The relation of the simulation constrains the mutable cells
   only (`mut_owned`), lets a const cell share with anything, and leaves
   the protection of const cells to an invariant between statements
   (`stmt_inv`). Settled for terms: every term case is proved against it,
   the aliasing `Let` included, and a term that is not an lvalue is proved
   to have storage of its own that reaches no older block (section 12.4).
   `stmt_inv` compares byte ranges, so that a `T[]` view of a part of a
   cell passed next to a `ref` into another part satisfies it, and the
   lemma that an assignment needs of it is proved (`prot_write`); the
   statement cases of section 12.8 maintain it, and the call of a function
   with a body establishes it for the callee (section 12.10). After the
   call of an extern function it holds again because the frame condition
   of `extern_rep` is stated over the same byte ranges (section 12.11).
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
   place and through descriptors, for reads and updates. The relation
   says what a lazy tree denotes (`ll_at`, section 12.3), and the use of
   one is proved: `lazy_addr` computes a place of the reference's path
   (`lazy_addr_sim`). The declaration establishes `ll_at` for the tree
   that `freeze_lvalue` builds (`ref_freeze`, section 12.8).
6. **Fuel.** Core and MiniC fuel are unrelated. The theorem is existential
   in the MiniC fuel, and `MiniCFuelMono.thy` gives monotonicity. Settled:
   the simulation is stated with the fuel-free judgements `runs1`, `runs`,
   `runs_scope` and `calls` of `MiniCExec.thy` ("for some fuel"), whose
   rules hide the monotonicity argument (section 12.2).
7. **Extern hypothesis strength** (section 6.2). Too weak and the array
   lemmas fail (without the frame condition a `print` could clobber a
   local); too strong and `Array.c` does not satisfy it (for example by
   requiring `calloc(0, n)` to return null, which C does not promise).
   Nothing but the proofs on the two sides checks a hypothesis. Settled
   on both sides: the two call claims are proved from `extern_rep` for
   every extern function (section 12.11), so it is not too weak; and six
   models, each for a clause, are proved to satisfy it, an allocating and
   a freeing one among them (`ExternModels.thy`, section 6.2), so it is
   not too strong for those. Both allocation conventions (`Test.c`'s
   `void` one and `Array.c`'s `bool` one) also run correctly against the
   models of `MiniCExample.thy` (section 11.4). The hypothesis is asked
   only where the Core function is defined, so a C function that is
   undefined outside its `requires` has an honest pair (`incr_both`, and
   `Array.c`'s `alloc_array`, which may store a pointer that represents
   no array at size 0; section 6.2). A C function that aborts (`Test.c`'s
   `alloc_array` at impossible sizes) has no model in the session: its
   Core function would be undefined where it aborts.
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
    3.9). A weaker condition is part of typing: `tyenv_well_formed` asks
    that the datatypes are acyclic through their first constructors
    (`tyenv_first_ctor_acyclic`, `core/FirstCtorAcyclic.thy`), which
    with `tyenv_datatypes_nonempty` gives every datatype a value. It
    holds of a linked module because `link_modules` tests it on the
    normalized result (`link_first_ctor_ok`; the error is
    `LinkFirstCtorCycle`, an internal compiler error if the whole-program
    link reports it), and of the elaborator's environments because the
    elaborator tests it when it records the realization of an abstract
    type (`realization_cyclic`, `elaborator/ElabDecl.thy`).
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
    pointer (`cast_place`, section 3.3). Settled for terms: the place
    claim concludes, for every term and every size, that the place is an
    address in a live block (`val_at`, section 12.3). Settled for
    statements: the cell of a declared variable is the block of its MiniC
    variable, and a store, the copies of a swap and the copy of a `return`
    go through places at which the memory can be read (`lv_place_read`,
    `ret_buf_ok`), which are addresses in live blocks. The places that a
    call makes (a parameter, a return buffer) are for the call case.
13. **A `ref` with an invalid path** (for example into a variant that has
    been re-tagged). Reading it is a `RuntimeError` in Core
    (`CoreTm_Var`), and declaring it is one too (section 3.5), so such
    runs are excluded. Settled for terms: the `Var` case loads through
    the reference only from a normal result of `interp_term`, which is
    `get_value_at_path` of the cell, so the path is valid there (section
    12.5); and the lvalue claim has the validity of the path as a premise.
    Of its consumers, the assignment supplies the premise from the
    success of the update, the swap from the two values that
    `perform_swap` reads, and the `ref` declaration from the value that
    Core reads at the declaration (section 12.8). A `ref` argument
    supplies it because the call evaluates every argument as a term too
    (`lvalue_value_path`, section 12.10), whatever is called.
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
    at `T[]`, but it is erased before generation. Settled for the
    assignment and the swap: their cases take the completeness of the
    written type from the typing of the statement, and the update is
    proved for every path that leads to a complete type
    (`place_update_node`, section 12.8), with `path_casts_ok` discharged
    at the single steps. The one whole write through such a cast that executable
    Core does perform is the write-back of a `ref` parameter after an
    extern call (`apply_ref_updates`); risk 18 covers it, and the extern
    call is proved with it (`casts_leaf`, section 12.11).
16. **Pipeline order** (section 10). Ghost erasure must run on the
    normalized module: a datatype whose payload is an abstract type
    realized by a runtime type is ghost until the substitution is applied,
    and erasing first would delete it. Settled: `compile_modules`
    normalizes first.
17. **Extern argument disjointness** (section 6.2). An extern call
    `f(x, x)` is a normal Core run, and the call site passes the place of
    `x` twice. Settled: `args_rep` asks only that the pieces of the call
    (the return buffer and what the `ref` arguments let the function
    write) be apart from each other (`pieces_apart`) and from what every
    by-value argument lets it read (`region_apart`), which the aliasing
    check guarantees; the premise is proved at every call site
    (`xs_args_rep`, section 12.11). A by-value argument of an empty fixed
    array type is exempt from the comparison of ranges, as it is in the
    sharing clause of the statement invariant.
18. **Extern write-back through an ownership-dropping cast** (section
    6.2). For `ext(ref x: T[])` called with a `T[*]` cell, a model that
    replaced the descriptor would leave the cell without a block it can
    free. Settled: `results_rep` requires the bytes at such a `ref`
    pointer to be unchanged; the extern writes elements, not the
    descriptor. The proof uses it where a `ref` argument is a view of an
    array of the caller (`casts_leaf`, section 12.11).
19. **Scalar-instantiated generic extern parameters** (section 6.2). The
    C prototype of a generic extern function and the generated call
    classify an argument and the result by the declared type, so
    `ext<T>(x: T)` at `T = i32` is passed a pointer. Settled: `arg_rep`
    and `args_rep` classify with `param_by_ptr` and `ret_kind` of the
    declared types, as the generator does; `id<T>(x: T): T` has a model
    (`id_extern_rep`).
20. **Parameters named like globals** (section 3.9). The generator keeps a
    parameter's Core name as its MiniC name and reserves it against every
    name in use, globals included, so a Core function whose parameter has
    a global's name is rejected (`CGE_Internal`). Elaborator output cannot
    have one (globals are qualified `Mod.name`, parameters are not). If
    Core ever allows it, `lower_function` can rename the parameter as
    `local_name` renames a local, at the cost of the C prototype's
    parameter names.
21. **Block granularity of the extern frame condition** (section 6.2).
    For a `ref` parameter of an incomplete array type, the block that the
    data pointer points into may hold other parts of a cell of the caller
    (`fill(r.buf)`), which a frame condition over blocks would let the
    model change. Settled: the frame condition of `extern_rep` is stated
    over the pieces of the call, with the definitions of the write set of
    a frame: through a `ref T[]` the function may write the range of the
    elements and the blocks that the elements reach, and nothing else of
    the block of the data. `fill` has a model (`fill_extern_rep`).
22. **Generic extern functions on the Core side** (section 6.2). The
    results of a generic extern function may depend on its type arguments
    (`alloc_array<T>` hands back default values of `T`), and a Core
    function that was not told them could not satisfy
    `extern_fun_contract` and behave so. Settled: an `ExternFunc` is given
    the type arguments of the call, the contract and `extern_rep` are
    stated for the function applied to them, and a function with the
    behaviour of `alloc_array` satisfies the contract
    (`alloc_array_core_contract`) and, with the default values of
    `default_value`, is related to a model that allocates
    (`alloc_array_default_extern_rep`). The list that the interpreter
    passes at a call is the list whose sizes the generated call passes
    (section 12.11).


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

**The pipeline order.** `compile_packages` (`CodeExport.thy`) runs the front
end and then `compile_modules` (`CompileModules.thy`), which runs: the
check of extern C names, elaboration, the check of the declaration of
`main`, link, normalization, the check of the Core signature of `main`
(section 3.8), ghost erasure, the check of the match scrutinees, match
compilation, `sizeable_check`, `codegen_module`. Normalization must come
before ghost erasure (risk 16), and the erasure and match-compilation
theorems assume a normalized module. The size check runs on the module
that is generated from. Three of the steps check at run time a fact that
is true of elaborator output but not proved, and report an internal
compiler error if it fails: the link, the Core signature of `main`, and
the match scrutinees. `compile_modules_correct` (section 8.1) is about a
successful result, and takes these three facts from the checks.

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
lvalue never evaluates to an allocated value ("I1", proved:
`non_lvalue_not_allocated`, section 12.7), and a value that is not
allocated, at a complete type, reaches no heap block
(`unallocated_reach_empty`), so a byte copy of it duplicates no
ownership.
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

**An allocated value is not lost (the leak rules).** The place/value
rules keep an allocated value from being copied; two further rules keep
one from being dropped. Like R1 to R4 they apply in `NotGhost` mode only,
and a violation is a `RuntimeError`:

- L1: the cell of a `var` declaration that was executed in `NotGhost`
  mode must not hold an allocated value when its scope ends. The state
  records these cells, the *owners*, in the field `IS_Owned` (a set of
  addresses of `IS_Store`): `bind_var_local mode x v`, which the two
  declaration equations (`CoreStmt_VarDecl .. Var ..`,
  `CoreStmt_VarDeclCall`) apply to the mode of the declaration, is
  `bind_mutable_local x v` and in `NotGhost` mode also adds the address of
  the new cell. Nothing else adds to the set, so these are not owners: a
  by-value parameter, the variable of a `Let`, of a quantifier and of a
  `ref` declaration with a read-only base (all of them hold copies), the
  variable of an `obtain`, and every `var` that is declared in `Ghost`
  mode, which includes a `var` in a ghost loop, in a ghost match and in
  the body of a function that was called from ghost code. Whether a cell
  is checked is thus fixed when it is made, and the exit does not look at
  the mode. `scope_leaks old new` says that an owner of `new` at an
  address from `length (IS_Store old)` on holds an allocated value, and
  `leave_scope old new` is a `RuntimeError` in that case and `Inr
  (restore_scope old new)` otherwise. The interpreter leaves a scope of
  statements through `leave_scope` in six places: a block and a match arm
  (each with the outcomes `Continue` and `Return`), the body of a loop
  (after an iteration, and at a `Return`), and a Core body in `call_body`
  (after the check of R4). A `return` from nested scopes passes through
  the exit of each. `restore_scope` puts back `IS_Owned` of the old state
  with the other fields of the frame; a call does not clear the field,
  since the store is one list for all active calls.
- L2: the value that an assignment replaces must not be allocated.
  `CoreStmt_Assign` and `CoreStmt_AssignCall` read the value at the
  resolved left-hand side (`get_value_at_path`) in the state in which they
  update it, and `overwrite_error`, applied to the result in the mode of
  the statement, keeps an error of the read and makes an allocated value
  a `RuntimeError`. For an assignment from a call the state is the one
  after the call, so `a = g(a);`, where `g` allocates its `ref` argument
  and returns an empty array, is an error. The left-hand side stays a
  place position: what is checked is the value that the assignment
  destroys.
- Not checked: the write-back of the `ref` arguments of an extern function
  (`apply_ref_updates`), which is how memory is freed (`free_array` turns
  an allocated array into an empty one, and Core cannot tell that from a
  loss); a swap, which loses neither value; and ghost code. A returned
  value is covered by R4, and a value that is not an lvalue is never
  allocated in executable code (I1, above), so no temporary can be lost.

`interpreter/CoreInterpOwned.thy` has what a successful run says about
the rules. A successful exit dropped no allocated owner
(`leave_scope_Inr`). A successful call hands back the caller's `IS_Owned`
(`interp_function_call_owned`); a statement or a statement list changes
the set only at addresses from the old store length on
(`interp_statement_owned`, `interp_statement_list_owned`, stated with
`owned_step`; `.._owned_below` are the corollaries for one address), and
statements and calls keep every owner inside the store
(`owned_in_bounds`; `.._owned_in_bounds`). A successful assignment in
`NotGhost` mode replaced a value that was not allocated
(`interp_Assign_InrE`, `interp_AssignCall_InrE`, which take the equation
apart). An executable `var` declaration makes the cell that it binds an
owner (`interp_VarDecl_owner`, `interp_VarDeclCall_owner`).

The generator does not rely on the two rules, and `codegen_correct` does
not need them: no clause of the relation or of the statement invariant
mentions `IS_Owned` (`frame_bind_mut`, section 12.8, is stated for
`bind_var_local` in any mode). The theorem that the generated program
does not leak (`codegen_no_leak`, section 8) rests on them, through the
accounting of blocks in the conclusions of the claims (section 12.4):
the exit of a scope and of a function body takes from a successful
`leave_scope old new` that `scope_leaks old new` is false (L1), so that
a cell which the exit drops reaches no block; and the two assignments
take from the interpreter's equation that `overwrite_error` gave no
error, so that the value which is replaced is not allocated (L2,
`overwrite_error_None_iff`) and the cell reaches after the store what it
reached before. The two declarations take from
`interp_VarDecl_owner` and `interp_VarDeclCall_owner` that the new cell
is an owner. What Core leaves unchecked is covered otherwise: a swap
loses no block by counting (section 12.8), and the write-back of an
extern function's `ref` results by the hypothesis `extern_no_leak`
(section 6.2). In the passes before the generator, ghost erasure relates the
owners of the two states (`owned_erased`, a conjunct of `heap_erased`,
`ghost_erasure/ErasedState.thy`: an erased cell is an owner exactly when
the full cell it stands for is one, every full owner is an embedded cell,
and every erased owner is a cell), which is what carries the two checks
from the full run to the erased one; match compilation adds no
declaration and its relation `mc_state` does not mention the field. The C
verifier has both rules (`src/verifier_statements.c`: "var deallocated"
in `verify_var_decl_stmt`, and `check_assign_allocated_conditions`), and
the language reference states them as rules 1 and 3 of "Restrictions on
allocated values". The agreement of Core with the verifier is by
inspection, as for the other rules; the interpreter cannot be run on the
tests, since it evaluates quantifiers.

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
- The second half of I1 as first stated, that a term that is not an
  lvalue has a complete type, looking under any array cast. Nothing needed
  it (section 12.7).
- Deriving the Core function of an extern from its model (a possible
  task). `extern_rep` relates a Core function and a model that are both
  given. A model alone determines the
  Core function, if it does what a C programmer has to observe anyway
  (`docs/c-interface.md`): it is defined at every represented input
  inside the `requires` and writes only the pieces of the call; its
  results represent well-typed Core values; the new world and the values
  that the results represent depend only on the world and the Core
  values of the arguments, not on addresses, padding bytes or other
  memory; and it leaves the world alone if the function is not `impure`.
  The task would be a predicate on the model alone that says this, a Core
  function defined from the model by choice (nothing runs an
  `ExternFunc`, so it need not be executable; it is `Some` where the
  model is defined at every representation of the input, and `None`
  elsewhere), the proof that
  the pair has `extern_rep` and `extern_fun_contract`, and a corollary of
  `codegen_correct` that takes the models only. The converse, that a
  pair with `extern_rep` and the contract satisfies the predicate, would
  show that the predicate does not ask too much, and would give it for
  the models of `ExternModels.thy`. It needs a lemma that does not exist
  yet: at a type, bytes and a memory represent at most one well-typed
  value. The other direction does not hold: a Core function with
  `extern_fun_contract` need not have a model. It may inspect its type
  arguments, of which the model gets only the sizes; it may hand back an
  array that has no representation (`2^64` bytes or more); it may hand
  back a `ref T[]` argument with other sizes, where the descriptor is not
  written.
- Where an extern function must be defined. `extern_fun_contract` says
  what the results of a Core function are like where it has results, and
  of where it is defined only that the ghost arguments do not decide it
  (ghost independence, section 6.2): a function may be undefined inside its
  declared `requires` (one that aborts when the heap is exhausted would
  be), and a function that is `None` everywhere has the contract (section
  6.2). No theorem of the session needs more: the full program checks the
  `requires` itself, and every theorem starts from a run that succeeded.
  A theorem that a verified program has no `RuntimeError` (the verifier
  is future work) would have to assume of every extern function that it
  is defined wherever its `requires` hold. That would be a predicate of
  its own beside `extern_fun_contract`, and a function that aborts does
  not satisfy it.
- `print_i32` and the other print functions of `Test.b`, and `print` and
  `println` of `Console.b`, are not declared `impure` although they change
  the world. `print_i32_info` of `ExternModels.thy` is, as
  `extern_fun_respects_purity` needs.
- `docs/c-interface.md` and `extern_rep` are not compared point by point
  anywhere but in section 6.2 ("Against `docs/c-interface.md`"), which
  lists the two things that the document leaves implicit.
- That the elaborator never produces a global with a non-empty array at a
  type with an allocatable dimension is believed and not proved. If it
  holds, the refusal `CGE_GlobalAllocated` (section 3.7) never fires on a
  Babylon program. None of the single-file programs of `test/cases`
  triggers it.
- The C compiler has no size check. It accepts a constant whose data
  buffer does not fit (the program of section 3.2) and emits a static
  array of that size, where the Isabelle compiler reports a size error;
  the same holds of the other errors of `sizeable_check`.
- `codegen_correct` is about the generator alone;
  `compile_modules_correct` (section 8.1) composes it with the simulation
  theorems of ghost erasure and match compilation and with the typing
  theorems of the elaborator. Both passes have their theorem for a
  function without parameters that is run from the state that
  `make_interp_state` builds for the module, which is the form that the
  composition takes: `match_compile_module_simulation_noargs`
  (`core_passes/MatchCompilePassSimulation.thy`) and
  `erase_ghost_module_simulation_noargs`
  (`ghost_erasure/EraseGhostModuleSimulation.thy`). Each is the case
  without arguments of a theorem about a call with arguments
  (`match_compile_module_simulation`, `erase_ghost_module_simulation`),
  which the composition does not use. The second says that
  a call that succeeds in the state of a closed, well-typed module `m`
  succeeds in the state of `erase_ghost_module m`, at the same fuel, with
  the same return value. Like the first, it gives the two states as
  functions of the states of `m`: the state of `erase_ghost_module m` is
  `erase_ghost_state` of the state of `m` (the functions that are not
  ghost, erased, and the constructor tables of the erased environment;
  `make_interp_state_erase_ghost`), and the final state is
  `erase_ghost_state` of the final state in `m`. The function describes
  the erased run only at module scope, where there is no frame and the
  store is empty (a call made there changes only the world:
  `make_interp_state_call_world_only`); inside a function the two runs
  are related by `state_erased`. The theorem asks for the extern
  contract at both signatures, and section 6.2 has the lemma that gives
  the erased one from the full one. What stays outside the theorem: the
  three facts about elaborator output that `compile_modules` checks at
  run time, the front end before the elaborator, and the printer from
  MiniC to C, which is not verified (section 11).
- A `main` without a body (an extern function) is accepted, by
  `check_main_declaration` and by `check_main`. The theorem covers it.
- That no extern handle is lost. `codegen_no_leak` (section 8) is about
  MiniC blocks, and a value of an extern type reaches none; a theorem
  about the resources behind handles would need a notion of them on both
  sides. A model that allocates a MiniC block for a handle does not
  satisfy `extern_no_leak`.
- A statement about leaks for a run that does not end normally, or about
  the states in between. `codegen_no_leak` speaks of the end of a normal
  run (which covers the whole of such a run, since a lost block stays
  live). The claims carry the accounting from the state in which a
  statement starts (`leak_step`), and no invariant says that the heap
  blocks of the frame map (`FM_Heap`) are exactly the blocks that the
  mutable cells reach: that set is still only an upper bound.
- That a global is never allocated is not a rule of Core. The generator
  refuses a global that would hold a block (`CGE_GlobalAllocated`,
  section 3.7), which is what the theorem about leaks needs: the blocks
  of the globals are those of `mem0`.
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

From the root of the repository, the full build (it checks every theory,
including the `eval` of the examples, writes the Haskell code and
compiles it with the driver):

    make babv

The rule runs `isabelle export -d isabelle -O build/babv-export -p 3 -x
'Babylon.CodeExport:code/**' Babylon` (after removing the previous
export, and only if a `.thy` file or `ROOT` is newer than the last one),
then `ghc -O -XStrictData` on the driver, `isabelle/driver/Babv/*.hs`,
with `build/babv-export` on the include path and the object files in
`build/babv-obj`. Without `-XStrictData` the source locations that the
generated parser computes stay unevaluated for the whole run, which
costs several times the memory. There are two executables: `build/babv`,
the compiler, and `build/minic-example`, the printer of the hand-written
examples. `isabelle/README.md` describes `babv` for its users.

Then:

    make check-babv                              # everything below
    ./isabelle/minic/check_example.sh            # all examples
    ./isabelle/minic/check_example.sh example    # one of them
    ./test/isabelle_codegen_test.sh [FILTER]     # the codegen tests (section 11.5)

The compiler is

    babv translate [-r root] [-p package-path]... [-o output-path] [--uninit=memset|omit]

with the command line of `bab translate` (`src/main.c`). The driver
reads the root package (`package.toml` in the root) and its dependencies
as `bab` does (a port of `src/package.c`, in `Babv/Package.hs`; the
search path is the `-p` directories and then `paths` of `[packages]` in
`babylon.toml`), and makes of each package a `RawPackage`
(`BabLoader.thy`) with every module under its `src`, each with its file
name for the error messages and its text, which is read only if the
loader asks for it. It then runs `compile_packages` (`CodeExport.thy`:
the front end, then `compile_modules`, whose steps are listed in section
10) with the exported modules and the main module of the root package
as the root modules, and `main-module` and `main-function` as the main
function; a root package without both is refused. Then it runs
`extern_clashes` on the generated program, reporting each clash on
stderr and exiting with status 1 if there are any, and prints the
program to `<output-path>/c/<root package>.c` (default output path:
`buildv` in the root) with the chosen `MS_Uninit` mode (default `omit`).
The exit status is 0 on success, 1 for an error the user can put right
(a compile error, a bad option, a missing or malformed file) and 3 for
an uncaught exception, so that the tests can tell a crash from a
failure.

`check_example.sh` runs, for each example `NAME` (by default `example` and
`example_array`, the two entries of `minic_examples` in
`MiniCExample.thy`) and each `MODE` in `memset`, `omit` (the two ways of
printing `MS_Uninit`, section 11.2):

    build/minic-example --uninit=MODE NAME NAME-MODE.c NAME.expected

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
`minic-example` call; the default there is `memset`.) The files are left in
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
  option `--uninit=memset|omit` of the two drivers selects it (section
  11.1). `minic-example` prints with `default_print_opts` (`UP_Memset`)
  unless told otherwise; `babv translate` prints with `UP_Omit` unless
  told otherwise, which is what `bab` generates (`codegen_variant` writes
  no `memset`).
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
makes a package of the program as `run_test` in `test/run_tests.sh` does
(`package.toml` from `test/package_template.toml`, the sources linked
into `src/`; the module `Test` comes from the package
`test/test-support-0.1`), translates it to one `.c` file with
`babv translate`, compiles that with `gcc -std=c99` and the
flags of section 11.3 at `-O0` and at `-O2`, links it against `Test.c`,
runs it, and requires exit status 0, an empty stderr and a stdout equal
to the test's `.output` file with the `//` comments stripped (as
`run_test` in `test/run_tests.sh` does). The files are left in
`$TMPDIR/isabelle-codegen-test`. All the tests pass, in both modes and at
both optimisation levels.

With the option `--leak-check` (off by default) every program is run
under `valgrind --leak-check=full --show-leak-kinds=all
--errors-for-leak-kinds=all --error-exitcode=99`, and a test fails if a
block is still allocated at exit. All the tests pass with it. This is
the check at the level of C of what `codegen_no_leak` (section 8) says
of MiniC, with the C functions of `Test.c` in the place of the models.

The tests compare standard output only, so they do not detect undefined
behaviour that happens to give the right output. Compiling a generated
file with `gcc -fsanitize=undefined` does; `EmptyArrayCast.b` is a test
whose point shows only that way (section 10).

`test/isabelle_test.sh` runs `babv translate` in the same way on the
tests of the `codegen`, `parser`, `renamer`, `typechecker` and `verifier`
directories and checks only whether it succeeds. In the first four it
expects failure on exactly the tests that have a `.errors` file; in
`verifier` it expects success on exactly the tests whose root module
defines `main` (`compile_modules` requires one, as `bab compile` does,
and nothing on the Isabelle side verifies).

`test/isabelle_package_test.sh` is about the driver's reading of
packages. It runs `babv translate` on the six packages of
`test/package_tests` (the tests of `bab`'s package loader), checking the
exit status against a table in the script: `diamond_import` succeeds
(two versions of a dependency are asked for, and the higher is used);
two fail on their TOML; three fail because their root package has no
`main-function`. It also translates the example packages
`example01-hello` to `example14-gcd` and `chess` (with its dependencies
`gfx-engine` and `coretypes`) and requires that `gcc -std=c99
-fsyntax-only` accepts each C file.

A second oracle, running the generated MiniC in the interpreter, does not
exist; section 10 records what it needs.


## 12. The simulation proof (stage 6)

### 12.1 The plan, and what is proved

`codegen_correct` (section 8) is proved by one induction on the fuel of the
Core interpreter, for its six functions together, in the manner of the
match compiler's simulation (`core_passes/MatchCompilePassSimTerms.thy`).
There are eight *claims*, each a predicate on the fuel (section 12.4):
six for the functions of the interpreter other than the call, and two for
the call (inside a term, and as a statement);
every case of the induction step is a lemma that takes the claims it needs
at lower fuel as assumptions; one induction ties the knot at the end. The
work is in five parts:

| Part | Content | State |
| --- | --- | --- |
| 6a | the MiniC execution layer; the correspondence of the operators; the per-frame relation; the claims; the term, term-list, place and lvalue claims for every equation of `lower_term` and `lower_addr`, with the call claim as an assumption; I1 (section 12.7) | proved |
| 6b | statements without calls | proved: the frame map, the relation and the statement invariant as sections 12.3 and 12.4 describe them, with their interface for statements; the cases of section 12.8 (the statement list, the declaration of a `var` and of a `ref`, an assignment and a swap through any paths, array casts included, a block, `return`, `while`, `match`); and the statement part of the induction step, `stmt_step` |
| 6c | `anchored` at every type; Core-to-Core calls: `lower_call`, `lower_function` | `anchored` is defined at every type, with its lemmas (section 12.4); the call claim in its form without `ref` parameters, `call_sim`, is proved for every function that has a body: `call_step` (section 12.9); the form for the two call statements, `call_stmt_sim` (section 12.4), is proved for every function that has a body too: `call_stmt_step` (section 12.10); the two statements are proved from it (section 12.8), so that `stmt_step` is about every statement |
| 6d | extern calls, with `extern_rep` restated (risks 19 and 21) | proved: the hypothesis `extern_rep` as section 6.2 has it, with models that satisfy it; the relation carries it for every function without a body (`funs_rel`, section 12.3); both call claims are proved for an extern function (`call_step_extern`, `call_stmt_step_extern`, section 12.11), and so for every function of the module: `call_step_all`, `call_stmt_step_all` |
| 6e | the induction on the fuel, global initialisation, the first frame, the generated `main`, `codegen_correct` | proved: `sim_all`, `global_init`, `init_frame` (section 12.6) and `codegen_correct` (section 8); for it the generator refuses an array with elements at an allocatable type in a global (section 3.7) and the size check covers the data buffers of a global's value (section 3.2) |

What 6a proves is the theorem `term_step` (`SimTermStep.thy`):

    theorem term_step:
      assumes "⋀j tm. j < n ⟹ term_sim j tm"
          and "⋀j tms. j < n ⟹ terms_sim j tms"
          and "⋀j tm. j < n ⟹ place_sim j tm"
          and "⋀j tm. j < n ⟹ lvalue_sim j tm"
          and "⋀j f tys args. j < n ⟹ call_sim j f tys args"
      shows "term_sim n tm" and "terms_sim n tms"
        and "place_sim n tm" and "lvalue_sim n tm"

in the locale `codegen_sim` (`SimRel.thy`), which fixes the module `m`, the
program `prog` with `codegen_module cnames mainName m = Inr prog`, the
hypotheses of `codegen_well_typed`, the encoding `enc` with `valid_encoding
enc` and `enc_ptr_size enc ≤ P`, the handle map with `hmap 0 = MP_Null` and
`inj hmap`, the depth `d` of the Core interpreter (it never changes in
executable code), and the MiniC context `ctx` of the program and the
encoding. The locale assumes nothing about the extern functions: the
relation says of each that its Core function and the model that `ctx` has
for it are related by `extern_rep` (`funs_rel`, section 12.3).

The locale has one more parameter, a boolean `tight`, of which nothing is
assumed. It says whether the simulation accounts for the blocks. When it
holds, the relation says of every extern function that its model also
satisfies `extern_no_leak` (section 6.2), and the claims conclude that no
block was lost ("The accounting of blocks", section 12.4); when it does
not, those conclusions are empty and the simulation is the one of
`codegen_correct`, for models that may leak. Everything is proved once,
for either value: `codegen_correct` interprets the locale at `False` and
`codegen_no_leak` at `True` (section 12.6). The condition is a parameter
because the new hypothesis is a predicate of its own beside `extern_rep`
and the accounting is false for a module whose models leak; and it
reaches the relation `mextw` of the term claims, which is defined outside
the locale, as an argument (section 12.2). The statements of the step
theorems below are the same for either value; the accounting is inside
the claims.

The statement claims are not used by `term_step`: a term reaches a function
body only through a call.

The statement cases are lemmas of the same form, `stmt_sim (Suc k) (...)`
from the claims of the parts at fuel `k` (section 12.8): `stmts_sim_Nil`
and `stmts_sim_Cons`, `stmt_sim_VarDecl_Var`, `stmt_sim_VarDecl_Ref`,
`stmt_sim_Assign`, `stmt_sim_Swap`, `stmt_sim_Block`, `stmt_sim_Return`,
`stmt_sim_While`, `stmt_sim_Match`, and the two statements with a call,
`stmt_sim_VarDeclCall` and `stmt_sim_AssignCall`. Four of them load the statement
invariant where it is weakest: the composition of two statements (the
list), a new mutable cell (the `var`), a store with ownership and sharing
(the assignment), and a scope exit (the block). Together they give the
theorem `stmt_step` (`SimStmtStep.thy`), in the same locale:

    theorem stmt_step:
      assumes "⋀j tm. j < n ⟹ term_sim j tm"
          and "⋀j tms. j < n ⟹ terms_sim j tms"
          and "⋀j tm. j < n ⟹ place_sim j tm"
          and "⋀j tm. j < n ⟹ lvalue_sim j tm"
          and "⋀j stmt. j < n ⟹ stmt_sim j stmt"
          and "⋀j stmts. j < n ⟹ stmts_sim j stmts"
          and "⋀j f tys args. j < n ⟹ call_stmt_sim j f tys args"
      shows "stmts_sim n stmts" and "stmt_sim n stmt"

`interp_statement (Suc k)` evaluates its terms and runs its call at fuel
`k`, so the claims are needed below `n` only. The call claim that
`stmt_step` assumes is the form for the two call statements,
`call_stmt_sim` (section 12.4); a call inside a term is the business of
`term_step`, which assumes `call_sim`. No statement case has a hypothesis
beyond the claims of its parts.

The call part of the step is the theorem `call_step` (`SimCallClaim.thy`),
in the same locale:

    theorem call_step:
      assumes "⋀j tm. j < n ⟹ term_sim j tm"
          and "⋀j tm. j < n ⟹ place_sim j tm"
          and "⋀j stmts. j < n ⟹ stmts_sim j stmts"
          and "fmlookup (CM_Functions m) f = Some cf"
          and "CF_Body cf = Some body"
      shows "call_sim n f tys args"

`interp_function_call (Suc k)` evaluates the arguments and runs the body at
fuel `k`, so the claims are needed below `n` only. `call_sim` is the call
claim in its form without `ref` parameters (section 12.4), the one that
`term_step` assumes. The hypothesis that `f` has a body is all that is
asked of `f`: a function of the module without a body is an extern
function, whose case is `call_step_extern` (below). Section 12.9 says how
the proof goes.

The same for the form of the claim that the two call statements use is the
theorem `call_stmt_step` (`SimCallStmt.thy`), in the same locale:

    theorem call_stmt_step:
      assumes "⋀j tm. j < n ⟹ term_sim j tm"
          and "⋀j tms. j < n ⟹ terms_sim j tms"
          and "⋀j tm. j < n ⟹ place_sim j tm"
          and "⋀j tm. j < n ⟹ lvalue_sim j tm"
          and "⋀j stmts. j < n ⟹ stmts_sim j stmts"
          and "fmlookup (CM_Functions m) f = Some cf"
          and "CF_Body cf = Some body"
      shows "call_stmt_sim n f tys args"

Section 12.10 says how the proof goes.

For a function without a body the two claims are `call_step_extern`
(`SimCallExtern.thy`) and `call_stmt_step_extern` (`SimCallExtStmt.thy`),
with `CF_Body cf = None` in place of the body and without the assumption
about `stmts_sim`: the model runs no Core. Section 12.11 says how they
go. By cases on `CF_Body`, the call part of the step for every function of
the module (`SimCallExtStmt.thy`):

    theorem call_step_all:
      assumes "⋀j tm. j < n ⟹ term_sim j tm"
          and "⋀j tm. j < n ⟹ place_sim j tm"
          and "⋀j stmts. j < n ⟹ stmts_sim j stmts"
          and "fmlookup (CM_Functions m) f = Some cf"
      shows "call_sim n f tys args"

    theorem call_stmt_step_all:
      assumes "⋀j tm. j < n ⟹ term_sim j tm"
          and "⋀j tms. j < n ⟹ terms_sim j tms"
          and "⋀j tm. j < n ⟹ place_sim j tm"
          and "⋀j tm. j < n ⟹ lvalue_sim j tm"
          and "⋀j stmts. j < n ⟹ stmts_sim j stmts"
          and "fmlookup (CM_Functions m) f = Some cf"
      shows "call_stmt_sim n f tys args"

`term_step`, `stmt_step` and these two are the step of the induction. The
induction itself is a strong induction on the fuel with no base case of
its own (`SimAll.thy`, in the same locale):

    theorem sim_all:
      shows "term_sim n tm" and "terms_sim n tms"
        and "place_sim n tm" and "lvalue_sim n tm"
        and "stmt_sim n stmt" and "stmts_sim n stmts"
        and "call_sim n f tys args" and "call_stmt_sim n f tys args"

The two call claims for a name `f` that is not a function of the module
hold vacuously (`call_sim_not_fun`, `call_stmt_sim_not_fun`): a claim has
the premise that `f` has a signature in the typing context, whose
function table is the module's (`fr_tables`), and a closed module has a
function for every signature.

### 12.2 The execution layer (`MiniCExec.thy`)

*Fuel-free judgements.* `runs1 ctx ms s ms' out`, `runs ctx ms S ms' out`,
`runs_scope ctx ms S ms' out` and `calls ctx ms f vals ms' ret` say that
`exec_stmt`, `exec_stmts`, `exec_scope` and `call_fun` give that result
for some fuel. Their rules are derived from the fuelled definitions with
the monotonicity lemmas (risk 6): the empty list, cons and append
(`runs_Cons`, `runs_append`, `runs_snoc`, and the forms for an abrupt
outcome), each simple statement (`runs1_DeclScalar`, `runs1_DeclBuf`,
`runs1_Assign`, `runs1_Store`, `runs1_Copy`, `runs1_Zero`, `runs1_Uninit`),
`runs1_If` with its two special cases, `runs1_Block` over `runs_scope_I`
(the body runs with an empty stack list, and `scope_exit` frees what it
allocated), the loop one iteration at a time (`runs1_Loop_continue`,
`runs1_Loop_break`, `runs1_Loop_return`), `runs1_Call_None`/`_Some` over
`calls`, with `calls_fun` and `calls_extern`, and the two `return` rules.

*Later states.* Three relations between MiniC states are used, each
reflexive and transitive:

- `keeps F ms ms'`: every variable of `ms` has the same binding in `ms'`
  (`vars_le`), and every block of the set `F` is the same in both memories
  (`mem_agree`). This is the frame condition of a *result*: an expression
  or a representation that depends on the blocks of `F` only is unchanged
  by anything that `keeps F`.
- `mextw n ms ms'`: what the execution of generated statements does when
  the only old blocks it writes are at or above `n`. The globals and the
  world are unchanged; every variable keeps its binding; `MM_Next` only
  grows; the blocks below `n` are unchanged; a block below the old
  `MM_Next` keeps its liveness and its length; the stack list of the
  current scope grew by blocks that are new, live and distinct (so that
  the enclosing `scope_exit` can free them); a well-formed memory stays
  well formed; and, when the simulation is tight, `new_on_stack ms ms'`:
  every block that is live in `ms'` and was not live in `ms` is on the
  stack list of `ms'`, so the statements left no block that the enclosing
  scope does not free.
- `mext ms ms'` is `mextw (MM_Next (MS_Mem ms)) ms ms'`: no old block was
  written. It is the "extends" of the term claim: the statements of a term
  write only blocks that they allocate.

The definition is `mextwt t n ms ms'`, with the boolean `t` in front of
the last clause, and `mextt t`; inside the locale `codegen_sim`, `mextw`
and `mext` are these at `t = tight` (abbreviations, `SimRel.thy`). The
last clause is under a condition because the statements of a term may
call an extern function, whose model may leave a block behind unless it
is known not to leak. Every rule is proved for either value of `t`, under
the name it had (`mextw_trans`, `mextw_scope_exit`, ...), so no term case
mentions the flag. `mextw_new` reads the clause, `mextw_weaken` drops it
(`mextwt False`), and `mextw_tightI` adds it. The clause is stated with
"was not live" and not with "at or above the old `MM_Next`": it is then
reflexive without `mem_wf`, and it is an instance of the accounting
below.

`mextw` with a smaller `n` is what happens *inside* a term: the arms of a
`Match` and the right operand of a short-circuit operator run in a nested
scope and assign to a temporary that the enclosing term declared before
the scope was entered. `mextw_scope_exit` is the rule for leaving a scope:
if the body takes the state with an empty stack list to a state that
`mextw n` it, the exit succeeds and the state after it `mextw n` the state
before the scope (the blocks freed are exactly the ones the body
allocated, and they are new; with the accounting, every new block of the
body was on its stack list, so none is live after the exit).
`mextw_keeps` turns `mextw n` into `keeps F`
for `F` below `n`.

`mem_wf mem` says that every live block is below `MM_Next`, so that a
fresh block is fresh (`mem_wf_fresh`); allocation, writes and frees
preserve it.

*The accounting of blocks.* `live_blocks mem` is the set of blocks that
`mem` has. For two sets of blocks `R` and `R'`:

    acct R ms R' ms' ⟷
      (∀b. b live in ms' ⟶ (b live in ms ⟶ b ∈ R) ⟶ b ∈ set (MS_Stack ms') ∨ b ∈ R')

A block that is live in `ms'`, and that either was not live in `ms` or
was in `R`, is on the stack list of `ms'` or in `R'`. With `R` the blocks
that some owner reaches before and `R'` those that some owner reaches
after, it says that the step lost no block: one that it allocated and did
not free, and one that was owned and is still live, is a block that the
current scope frees when it is left or a block that is still owned. It is
reflexive, monotone (`acct_mono`: smaller `R`, larger `R'`), and two
steps compose when the second did not take a block off the stack list
(`acct_trans`); it reads the first state through its memory only
(`acct_stack_start`). `new_on_stack ms ms'` is `acct {} ms {} ms'`
(`new_on_stack_acct`) and gives `acct R ms R ms'` for every `R`
(`new_on_stack_acct_same`). Section 12.4 has the use: `R` and `R'` are
what the mutable cells reach.

*Frame lemmas.* An expression that evaluates in a state evaluates to the
same value in every `mext` of it (`eval_expr_mext`, `eval_exprs_mext`,
`eval_size_mext`, `eval_ptr_mext`, and the same for `mem_read` and
`mem_load`); a declaration with a fresh name is a `mext` (`mext_declare`);
a write or a store to a block at or above `n` is a `mextw n`
(`mextw_write`, `mextw_store`) and `keeps` every set of blocks that does
not contain the block written (`keeps_write`).

Preservation of `env_matches` by the execution of well-typed statements is
not proved (section 1.2 still says so). The simulation does not need it:
the relation gives the kinds and blocks of the variables directly
(section 12.3), and the claims carry what the generator's naming needs.

`SimOps.thy` has the correspondence of the operators, which does not
depend on the relation: `unop_sim_typed`, `binop_sim_typed` (every operator
with `binop_of op = Some cop`, on finite integers and, for `==` and `!=`,
on booleans; `%` is an error on both sides when the quotient does not fit),
`cast_sim_typed`, and for the three short-circuit operators
`short_circuit_sim` with `logical_binop_rhs`. Each starts from the typing
of the Core term in `NotGhost` mode, which leaves only finite integers and
booleans (`runtime_numeric_finite`). `c_tdiv = tdiv` and `c_tmod = tmod`.

### 12.3 The per-frame relation (`SimRel.thy`)

`frame_rel cg fm st ms` relates the Core state `st` and the MiniC state
`ms` for the function that is being executed, whose generator environment
is `cg`. The *frame map* `fm` holds what the relation needs and neither
state has:

| Field | Content |
| --- | --- |
| `FM_Fun` | the Core function being executed (for the dynamic size bound) |
| `FM_Typing` | the store typing of `state_matches_env` |
| `FM_Regions` | the region (block and offset) of every cell of `IS_Store` |
| `FM_GRegion` | the region of every global constant |
| `FM_Foot` | the *footprint*: the set of blocks that the relation reads |
| `FM_Mut` | the cells that can be written (made by `bind_mutable_local`, which a `var` declaration reaches through `bind_var_local`, in this frame or in a caller's) |
| `FM_Heap` | the *heap blocks*: a set that contains every block that a mutable cell reaches (blocks that extern calls allocated). They are on no stack list, and no scope exit frees one. The set is an upper bound: no clause says that a block of it is reached by a cell, or is live |
| `FM_Bound` | for every cell, `MM_Next` when the cell was bound: what the cell reaches is a heap block or older than the cell |
| `FM_Alias` | the *alias cells*, which have no bytes of their own: for each, the region and the type of its base (a const cell or a global) and the path of the cell's location in the base |
| `FM_Base`, `FM_StoreBase`, `FM_Ret` | the first block and the first cell of this frame, and the region of the return buffer; read only by the statement and call claims |
| `FM_Wr` | the *targets* of the frame's `ref` parameters: for each, the cell (of a caller), the path, and the pointer that the parameter holds; read only by the statement and call claims |
| `FM_Keep` | the *kept paths*: cells of the callers with paths, which have to be valid paths when the frame returns (the targets of the callers); read only by clause 7 of the statement invariant |

*Where a cell is.* `cell_loc fm a path` is the region and the type of the
cell `a` with the path, `(FM_Regions fm ! a, FM_Typing fm ! a, path)`; for
an alias cell with `FM_Alias fm a = Some (r, ty, p)` it is `(r, ty, p @
path)`, the region and the type of the base with the path of the cell
followed by the path. `cell_ty`, `cell_ptr` and `cell_pfx` are its three
parts for the empty path.

The clauses, with the reason for each:

1. `tyenv_well_formed (CG_TyEnv cg)`, `same_tables (CG_TyEnv cg)` (the
   datatype, constructor, function and global tables are those of the
   module's environment `genv`, so that sizes and representations can be
   taken in `genv`, which is closed) and `TE_FunctionGhost (CG_TyEnv cg) =
   NotGhost`.
2. `state_matches_env st (CG_TyEnv cg) (FM_Typing fm)`. It makes the Core
   values typed, which the type-directed `rep_val` needs, and it is the
   hypothesis of `type_soundness`.
3. `IS_Ghost st = NotGhost` (section 8), and the types that the type
   variables are instantiated at are complete and free of mathematical
   types (`typesubst_complete`, `math_free`): they are type arguments of
   executable calls. The mode is what makes `value_position` a source of
   facts: the claims start from a normal result, so every value that was
   in a value position is known not to be allocated.
4. `IS_World st = MS_World ms`.
5. `mem_wf (MS_Mem ms)`.
6. `cells_rep`, and `globals_rep` of `StateRep.thy`: every cell of the
   store that has bytes of its own (that is not an alias cell) is
   represented in its region at its type, and every global in its; the
   frame map has a type, a region and a bound for every cell.
7. `foot_ok`: the footprint is below `MM_Next`, and it contains the block
   of every cell that has bytes of its own and of every global, and every
   block that their
   representations reach (`cell_reach`). The footprint is what a later
   state has to keep for the relation to survive (`frame_rel_keeps`), and
   it is the first half of the set of blocks that a result may depend on
   (section 12.4).
8. `mut_owned`: every cell of `FM_Mut` has bytes of its own and a complete
   type, owns its heap blocks as a tree (`cell_owned`) and reaches heap
   blocks only (`cell_reach` is inside `FM_Heap`); two of them have
   disjoint regions and reach disjoint
   blocks, and neither is in a block the other reaches; none is in, or
   reaches, the block of a global. The cells outside `FM_Mut` (the const
   cells) are not mentioned: they may overlap anything. Section 4 says why
   this replaces the root map of `store_owned`. The type is complete
   because a mutable cell is made by a `var` declaration; so a location
   of incomplete type inside it can only be a `T[]` view that an array
   cast made. It reaches heap blocks only because what is assigned to it
   is not allocated (it reaches no block at all) and a swap exchanges
   what two mutable cells reach.
9. `vars_rel`: every Core variable `x` that the generator has a
   representation for is at a location of the Core state (`var_loc`: a
   cell with a path, for a local or a `ref`; or a global), and the
   representation denotes that location: `rep_at fm tyargs ms rep (r, ty,
   path)`, where `(r, ty, path)` is `cell_loc` of the cell and the path,
   or the region and the type of the global with the empty path
   (`loc_root`). Kind by kind (the table of section
   3.5): for `VR_Scalar n cty` and `VR_Buf n`, the path is empty and the
   block of the MiniC variable `n` is the region; for `VR_Ptr n`, the
   pointer variable holds a *place* of the path in the region (`place_of`,
   below; for a const cell or a by-value parameter the path is empty and
   the place is the region itself); for `VR_Lazy ll`, the tree spells the
   path, each `LL_Index` node's variables holding the indices that Core
   froze, and every node's static type is the type of the path so far at
   the instantiation and fits (`node_ok`). The static types of a node and
   of its base are also related as written: the type of an `LL_Index` node
   is the element type of its base's type, and an `LL_Cast` node and its
   base have the same element type. (`lazy_addr` computes the element size
   and the cast from the base's static type; at the instantiation alone, a
   type variable instantiated at an array type would not give that the
   element type as written fits.) The kind of the representation goes with
   the *static* type of the variable (`rep_kind_ok`): `VR_Scalar` when
   `scalar_ty` of it is `Some`, and never when it is a type variable; and
   the tree of a lazy reference has that static type as the type of its
   root node (`ll_type`), which is what relates the tree of a lazy
   variable to its declared type when another lazy reference is declared
   on it.
10. `sizes_rel`: for every type variable `T` in scope, the MiniC variable
    `size$T` holds `asz st T`, the size of the type that `T` is
    instantiated at, and that size is at most `fun_bound P m (FM_Fun fm) T`
    (the dynamic size bound of section 3.2).
11. `CG_Ret cg` is the kind of the function's return type.
12. `heap_ok`: the heap blocks are below `MM_Next`; the bound of every
    cell is at most `MM_Next`, and a cell that has bytes of its own
    reaches only heap blocks and blocks below its bound; a global and what
    it reaches are below `FM_Base`. This is what a scope exit needs: the
    blocks that it frees are on the scope's stack list, so they are no
    heap blocks (`stmt_inv`, section 12.4), and they were allocated after
    the scope was entered, when every surviving cell was already bound.
    So no surviving cell reaches a freed block. A mutable cell reaches
    heap blocks only (clause 8); a const cell can reach a stack block (a
    parameter of type `T[]` is a descriptor that points into a variable of
    the caller), but one that is older than the cell. The clause is an
    inclusion and not an equation ("the heap blocks are exactly the live
    blocks on no stack list"), so that it survives the statements of a
    term with the frame map unchanged. The theorem about leaks does not
    make it exact: its accounting is stated with what the mutable cells
    reach (`mut_reach`, section 12.4) and not with `FM_Heap`, and is a
    conclusion of the claims, not a clause here.
13. `alias_ok`: an alias cell is a name for a location that is never
    written. Its base is an older const cell that has bytes of its own,
    or a global; the value of the cell is the value at the path in the
    base's value, and its type the type there.
14. `funs_rel`: the functions of the Core state are those of the module.
    For every function `f` of `CM_Functions m`, `IS_Functions st` has an
    entry with the parameter names and the decreases-term of the module's
    function (the term is `None`: the module is ghost free, `funs_relD`)
    and, if the function has a body, with that body. If it has none, the
    entry is an
    `ExternFunc` `E` with `extern_ok f E`: the module has a `FunInfo`
    `info` for `f`, the MiniC context has a model `M` for `f`
    (`MC_Externs ctx`, under the Babylon name, as `call_fun` looks it up),
    `extern_rep genv enc hmap info E M` (section 6.2), and `tight ⟶
    extern_no_leak genv enc hmap info E M`: when the simulation is tight,
    the model loses no block.
    `state_matches_env` relates `IS_Functions` to the signatures only:
    there the body is some statement list that is typed. The interpreter
    runs the body it finds in the state and the generated program runs the
    lowering of the module's, so without this clause the call claim would
    be false for a related state whose function table holds another typed
    body; and it is through this clause that the hypothesis of the theorem
    about extern functions reaches the call of one, and likewise the
    hypothesis of the theorem about leaks. `make_interp_state`
    builds a state with the first property, the second is the hypothesis
    of `codegen_correct` (section 8) and, for the last conjunct, of
    `codegen_no_leak`, and the interpreter never changes
    `IS_Functions`, so no case has to keep the clause (`funs_rel_cong`).
    That the `ExternFunc` has `extern_fun_contract` is not in the clause:
    `state_matches_env` has it.
15. `gvars_ok`: every global constant of the module is a MiniC global, of
    the kind that `global_rep` says, in the block of its region; and every
    MiniC global has a name that was in use when the functions were lowered
    (`fun_used`: the functions, the globals, `main`, and what the
    initialisers of the globals took). `vars_rel` says the first of a
    global only while no local shadows it, and a callee starts with no
    locals but its parameters; the second is what makes a fresh name of the
    generator fresh in a callee's state. No statement changes `MS_Globals`.
16. `FM_Heap fm ⊆ FM_Foot fm`: the heap blocks are in the footprint. A
    block that a call's statements allocate (the return buffer, a
    parameter) is therefore no heap block, and a footprint bounds the heap
    blocks that a frame's mutable cells reach.

*Alias cells.* For `ref r = lv` whose base variable is read-only, Core
copies the value into a new const cell (`bind_const_local`), and the
generator, when the reference is lazy (`needs_lazy`), binds `r` to the tree
of the lvalue with its indices frozen: `ref r = a[1];` with `a` a by-value
parameter of type `i32[*]` is `idx$0 = 1;` and every use of `r` is
`load_cp(a) + 4 * idx$0`. The tree denotes the location of the *base* with
the frozen path, and `ll_at` asks for a path that ends in the step of each
node; the new cell with the empty path cannot satisfy it. And when the
lvalue ends in a cast to a descriptor type, `lazy_addr` builds a new
descriptor at every use, so there are no bytes that could be the cell's
own. So such a cell is an alias cell: the frame map records the region and
the type of the base and the frozen path, `cell_loc` of the cell is that
location, and clauses 6, 7 and 12 skip the cell. Nothing else changes:
`vars_rel` is as before over `cell_loc`. The generated code agrees with
Core because the base is never written while `r` is live (section 3.5);
in the relation that is `alias_ok`, which is kept because neither the
alias cell nor its base is mutable. A reference to a read-only base that
is not lazy is a pointer to the place of the lvalue, and its cell has that
place as its region, as for an aggregate `Let`.

No clause mentions the owners of the Core state (`IS_Owned`), and none
says that a block is live or that every live block is accounted for. The
theorem about leaks adds no clause to the relation or to the statement
invariant: what it needs is concluded by the claims, from the state in
which a claim starts (section 12.4, "The accounting of blocks"). As a
clause, "a mutable cell is an owner" would have to be kept by every
lemma that changes the Core state, and would not be available to the
call inside a term, which has no invariant.

The relation has no MiniC typing environment and does not contain `cg_ok`
(section 8): its clauses give the kinds and the blocks of the variables
directly. It does not read `MS_Stack` either, so it holds unchanged inside
a nested scope (`frame_rel_stack`). That every name of the MiniC state is
in `CS_Used` is not a clause of the relation but a premise and a conclusion
of every claim (`names_ok ms s`), because it is about the generator's
state `s`, which changes with every lowering.

*Places* (`PlaceOf.thy`). `place_of G env enc mem ty q0 path q` says that
the pointer `q` is a place of the path `path` in a value of type `ty` whose
bytes are at `q0`, each address on the way being in a block of `G`. It is
the notion of "where an lvalue is" for the relation and for the lvalue
claim, in place of `loc_ptr` of `path_loc` (section 4), because `path_loc`
has no location for a cast that changes category. One step
(`step_place`): a field or a payload is at its offset; an element of a
fixed array is at its offset, and an element of a descriptor is at its
offset from the data pointer that memory holds; a cast within a category
is the same address; a cast from a descriptor to a fixed type is the data
pointer, or the same address when the fixed type has no elements; and a
cast from a fixed type to a descriptor type is *any* pointer at which
memory holds a descriptor of the array (`view_desc`: the dimensions, and
the address of the array as data pointer, or null when the array has no
elements). So `place_of` is a relation and not a function. It agrees with
`path_loc` where that is defined (`place_of_path_loc`), it depends on the
blocks of `G` only (`place_of_agree`), and the bytes at a place represent
the value at the path (`place_of_sound`).

*Results.* `val_at F ms q gty v`: `q` is an address in a block of `F`, the
`|gty|` bytes there are readable and represent `v` at the closed type
`gty`, and every block that the representation reaches is in `F`. So a
place is never the null pointer, also when the size is 0 (risk 12).
`stable F ms e`: `e` has the same value in every state that `keeps F`.
`res_ok F st ms e ty v` is the result clause of the term claim. Whether a
result is a value or a place is decided by the *static* type: if
`scalar_ty ty = Some cty`, `e` is `stable F` and evaluates to `scalar_val`
of `v`, of C type `cty`; otherwise (a type variable included) `place_ok`:
`e` is `stable F` and evaluates to a pointer `q` with `val_at F ms q (ity st
ty) v`, where `ity st ty` is the type instantiated with `IS_TyArgs st`.

*The interface.* The term cases are proved against these lemmas and do not
unfold the relation:

- later states: `frame_rel_mext` (the relation survives the statements of
  a term), `frame_rel_mextw` (and statements that write blocks above the
  footprint), `frame_rel_keeps` (a state that keeps the footprint, with
  the same globals), `frame_rel_stack`, `frame_rel_foot` (a larger
  footprint, below `MM_Next`);
- results: `res_ok_keeps`, `res_ok_mono`, `place_ok_keeps`, `val_at_keeps`,
  `val_at_mono`, `stable_keeps` and the rules that build `stable` for each
  expression form; `res_ok_scalarI/D`, `res_ok_placeI/D`, `place_okI/E`;
  `place_ok_load_at` (the value at a place, as a result);
- variables: `frame_rel_var` (the location of a variable, its
  representation, the value at the root and the type at the path),
  `frame_rel_cell` (a cell as `val_at`), `frame_rel_cell_loc` (the
  location of any cell, alias or not, with the value of its base),
  `frame_rel_lvalue_Var`,
  `rep_at_addr` (the address of a representation that is not lazy, as a
  `place_of`), `rep_at_scalar_read`, `place_of_val_at`;
- typing: `fr_term_typed` and `fr_terms_typed` (type soundness, for the
  value of a term at the instantiated type), `fr_type_wk`,
  `fr_ity_complete`;
- values that are not allocated: `value_position_reach` (a value that
  passed the check of a value position, at a complete static type, reaches
  no block);
- sizes: `eval_cg_size` (the expression `cg_size cg ty` evaluates to
  `|ity st ty|` and is `stable` in the footprint), `eval_field_off`,
  `eval_buf_size`, `gsz_fits`;
- binding: `frame_rel_bind_const` (the relation after `bind_const_local`,
  for a `Let`: the region of the new cell is the block of the new scalar
  variable, or the place of the right-hand side, which a new pointer
  variable holds; the footprint grows by the blocks that the region is in
  and that the value reaches).

The statement cases are proved against a second layer, about the relation
and the statement invariant together (section 12.4 has the notions):

- the frame clause (`SimStmtRel.thy`): `ext_frame_trans` (two frame
  clauses compose when the write set of the second is inside that of the
  first up to new blocks, `wr_le`), `ext_frame_write` (a write inside the
  write set, or to a new block), `mext_ext_frame`, `ext_frame_mono`;
- what does not read the store values: `vars_rel_cong`, `aux_rel_cong`;
- the invariant in a later state: `stmt_inv_mext` and `frame_wr_mext`
  (after the statements of a term, with the same write set),
  `stmt_inv_stack` and `stmt_inv_nested`, `frame_rel_nested` (in a nested
  scope: the invariant does not depend on which variables are visible
  except through the stability clause, and `cg_nested` changes no
  variable), `aux_stableD` (what the frame's variables say, in any state
  that the frame clause allows);
- two statements: `stmt_post_seq`;
- the accounting of blocks (`SimClaims.thy`, `SimLeak.thy`; section
  12.4): `leak_step_trans`, `leak_step_mext` (the statements of a term),
  `leak_step_keeps`, `leak_step_grow` and `leak_step_grow_same` (a step
  that changes no old cell), `leak_store` (a store over a value that is
  not allocated), `leak_scope_exit`;
- a `var` declaration (`SimStmtBind.thy`): `frame_bind_mut`, the relation
  and the invariant after `bind_var_local` (in either mode: the relation
  does not read `IS_Owned`), for a new cell in the block
  of the new MiniC variable that holds a value reaching no block; the new
  cell is a new piece of the write set, in a new block;
- a store: in `SimStmtPlace.thy`, `lvalue_writable` (what `interp_lvalue`
  resolves in writable mode is one of the frame's own cells or extends the
  path of a target), `prot_write` (a write inside the write set leaves the
  representation, the reach and the ranges of a protected cell unchanged)
  and `place_of_owned` (the value at a place inside an owned value is
  owned); in `SimPlaceUpdate.thy`, the
  update of a value along `place_of` (`place_update_node`,
  `place_update_write`, `target_update`: section 12.8); in
  `SimStmtStore.thy`, `frame_store` (the relation, the invariant and the
  frame clause after a store through a place of a writable location, for
  every path, array casts included; that the bytes written are inside the
  write set is `fstore_written` and `fstore_ri` there, and for the two
  writes of a swap `wp_ri`, `SimStmtSwapFrame.thy`);
- a change of mutable cells (`SimStmtChange.thy`):
  `frame_change`, the relation, the invariant and the bound on the write
  set from what holds of each mutable cell, each protected cell and each
  piece after the change; `frame_store` is its instance for a store into
  one cell; and its instance for a swap, which changes two at once
  (`SimStmtSwapFrame.thy`, `SimStmtSwap.thy`): `frame_swap_any`, the
  state after the two writes of a swap of two writable locations of one
  complete type. `frame_change` is about a change that allocates and
  frees nothing; `frame_change_heap` (`SimExtChange.thy`, section 12.11)
  is the same for a change with new blocks, another world and another set
  of heap blocks, which is what an extern call makes;
- a `ref` declaration (`SimStmtBindRef.thy`): `frame_bind_ref` and
  `frame_bind_alias` (section 12.8);
- a scope exit (`SimStmtScope.thy`): `frame_scope_exit`, the relation and
  the invariant for the outer environment after `restore_scope` against
  `scope_exit`, with the frame map cut back to the surviving cells
  (`fm_cut`); and `leak_scope_exit`, with the same premises, the body's
  `leak_step` and `¬ scope_leaks`: the exit loses no block.

### 12.4 The claims (`SimClaims.thy`, `SimStmtCall.thy`)

All eight are about a Core run in `NotGhost` mode from a state related to
the MiniC state, of a term or statement that is typed in `NotGhost` mode
in the generator's environment, all of whose types fit at the actual sizes
and all of whose call sites respect the dynamic size bound (`term_szok cg
st tm`: every type in `term_types` satisfies `size_fits` at `enc_ptr_size
enc` under the size assignment `asz st`, which is `szok st`; and every call
site `f<tys>` in `term_calls` satisfies `callok st`: at the sizes `asz st`,
the size of each type argument is at most `fun_bound P m f` of the type
parameter it instantiates. `stmt_szok` and `stmts_szok` are the same over
`stmt_types` and `stmt_calls`), and whose lowering succeeded. Both parts
of the size hypothesis read the state through `IS_TyArgs` only. For the
body of a function they come from the static soundness of
`core_module_sizeable` (`sizeable_fun_type_fits`, `sizeable_call_bound`)
and `sizes_rel` at the function's entry (`callee_szok`, section 12.9); the
second part is there because no claim otherwise knows that a call it meets
is a call site of the running function, and the callee's `sizes_rel` cannot
be established without the bound. Each concludes that the generated statements *run* (`runs`, so
some MiniC fuel suffices and there is no undefined behaviour) to a state
that the claim describes.

**`term_sim fuel tm`.** If `lower_term cg tm s = Inr ((S, e), s')`,
`frame_rel cg fm st ms`, `names_ok ms s`, `core_term_type (CG_TyEnv cg)
NotGhost tm = Some ty`, `term_szok cg st tm` and `interp_term d fuel st tm =
Inr v`, then there is `ms'` with `runs ctx ms S ms' MO_Normal`, `mext ms
ms'`, `names_ok ms' s'` and

    res_ok (FM_Foot fm ∪ new_blocks ms ms') st ms' e ty v

where `new_blocks ms ms'` are the blocks from the old `MM_Next` to the new.
The relation after the statements is not a conclusion: a term does not
change the Core state, and `frame_rel_mext` gives the relation for `st` and
`ms'`.

The result is described by *the value at the state after the statements,
and the set of blocks it depends on*: the footprint and the blocks that
the statements allocated. It stays valid in every later state that keeps
those blocks. This is what an array literal needs: it declares the array
temporary first, then runs the statements of all the elements, then
stores them all, so the result of element `k` must survive the stores of
the elements before it into a block that is *older* than element `k`'s
own statements. That block is in neither part of the set, so the stores
keep it. (A formulation "valid in every extension of the state after the
statements" would not do.)

**`term_sim_own fuel tm`** is the same with one more conclusion, for the
forms that are their own place (an array literal, a constructor, a record,
a call, a `Match`, a `Sizeof`, a `Default`): when the type is not scalar,
`e` evaluates to a pointer `q` with `val_at (new_blocks ms ms') ms' q (ity
st ty) v`. The place *and everything the value reaches* are in blocks that
the term's own statements allocated.

**`terms_sim fuel tms`**, for `cg_mapM (lower_term cg) tms`: all the
statements run, one list after the other, and every result is `res_ok` in
the state after all of them, with the footprint and all the new blocks.

**`place_sim fuel tm`** is the first reading of `lower_addr`, the place of
a value: under the premises of `term_sim` with `lower_addr` for
`lower_term`, the address `a` satisfies `place_ok (FM_Foot fm ∪ new_blocks
ms ms') st ms' a ty v`, whatever the term is and whatever its type (a
scalar is materialised in a temporary). If moreover `tm` is not an lvalue
(`is_lvalue`), the place is `val_at (new_blocks ms ms')`, as in
`term_sim_own`. This is the clause that stage 6c needs of a by-value
argument that is not an lvalue: its storage and everything it reaches are
apart from every cell and from every block that existed before, so no
`ref` argument can alias it.

**`lvalue_sim fuel tm`** is the second reading, the location of an
lvalue: if `interp_lvalue d fuel w st tm = Inr (adr, path)` (in either
mode `w`) and the path is valid, `get_value_at_path (IS_Store st ! adr)
path = Inr v`, then `adr` is a cell of the store and the address is
`stable` and evaluates to a pointer `q` with `lv_place (FM_Foot fm ∪
new_blocks ms ms') fm ms' adr path q`, that is

    place_of (FM_Foot fm ∪ new_blocks ms ms') genv enc (MS_Mem ms')
             (cell_ty fm adr) (cell_ptr fm adr) (cell_pfx fm adr @ path) q

a place of the path in the location of the cell (`cell_loc`, section
12.3): for a cell with bytes of its own, the path in the cell's region at
the cell's type; for an alias cell, the path of the cell followed by the
path, in the region of its base. `interp_lvalue` does not check that the path it returns is valid, and the
address computation for an invalid path can be undefined, hence the
premise. Every consumer has it: an assignment and a swap write through
the path, and a `ref` declaration and a `ref` argument evaluate the term
as an rvalue too (section 10).

**`call_sim fuel f tys args`** is the call claim in its form *without
`ref` parameters*: about `lower_call` against `interp_function_call`, with
the typing of the call taken apart (`call_args_typed`; the type arguments
complete and runtime types, which Core's typing of a call in executable
code checks and the callee runs at), for a function all of whose parameters
are by value (`Var`), under `callok st (f, tys)`, the sizes of the
arguments, the type arguments and the instantiated return type. Its
conclusion: the statements run to some `ms'` with `names_ok`; the frame
clause `ext_frame {} {} ms ms'` (below: nothing that existed before the
call's statements was written or freed); `IS_World st' = MS_World ms'` for
the state `st'` that Core returns; when the simulation is tight,
`new_on_stack ms ms'` (section 12.2: the call left no block behind that
is not on the caller's stack list); and `call_res_ok`: a scalar declared
return type comes back as a stable expression with the value, the unit
type as nothing with `v = CV_Record []`, anything else as a pointer into
the return buffer with `val_at (new_blocks ms ms')` at the instantiated
return type. The claim has no invariant of the caller among its premises
and concludes nothing about `st'` but its world: with no target the
callee's write set at entry is empty, and its one user in a term, a pure
call, has `st' = st` from Core (`pure_call_state`) and the relation from
`frame_rel_mext`: the frame clause, the equal worlds and `new_on_stack`
together are `mext ms ms'` (`ext_frame_mext`). A call that has `ref`
parameters occurs only as a statement of its own, and has the second
claim.

**`call_stmt_sim fuel f tys args`** (`SimStmtCall.thy`) is the call claim
for the two call statements. Its premises are those of `call_sim` without
the restriction to `Var` parameters, with every `ref` argument a writable
lvalue (`is_writable_lvalue`, from the typing of the call) and with the
statement invariant of the caller, `stmt_inv cg fm st ms`. The invariant
is a premise because the callee's invariant on entry needs the caller's:
that a `ref` argument resolves to a location the caller can write
(`lvalue_writable`), that it is inside the caller's write set, and that
the caller's const cells and the globals are apart from it (`share_ok`).
It cannot be a premise of `call_sim`, which `term_step` uses where no
invariant is available. The conclusion is that of a statement that
continues, with the caller's environment `cg` unchanged (a call declares
temporaries only): the statements run to some `ms'` with `names_ok`; the
frame clause with the caller's write set, `ext_frame (frame_R fm st ms)
(frame_X fm st ms) ms ms'`; a frame map `fm'` with `fm_kept fm fm'` (it
differs from the caller's in the footprint and the heap blocks) and
`FM_Heap fm' ⊆ FM_Heap fm ∪ new_blocks ms ms'`; `frame_rel cg fm' st' ms'`
and `stmt_inv cg fm' st' ms'` for the state `st'` that Core's call
returns; `wr_le` of the write set after the call against the one before;
`call_res_ok` as in `call_sim`, relative to `FM_Foot fm' ∪ new_blocks
ms ms'`; and `leak_step fm st ms fm' st' ms'` (below, "The accounting of
blocks"): the call lost no block. The frame clause is stated with the
whole write set of the
caller and not with the locations of the `ref` arguments: the caller's
invariant is a premise, so the arguments are inside its write set, and the
whole write set is what `stmt_post` of the two statements asks for. What
the claim does not say and its users take from Core: the store has the
length it had and the type arguments, the locals and the references are
the caller's (`interp_function_call_frame`), and the returned value has
the instantiated return type (`call_value_typed`, from type soundness).

`ext_frame R X ms ms'` is the frame clause of the statement and call
claims on the MiniC side. A statement or a call writes cells and frees
and allocates heap blocks, so it cannot be `mext`. Outside the byte ranges
`R` and the blocks `X`, every block that was live is live with the same
bytes, and a dead block stays dead; the globals and the old variable
bindings are kept; the stack list grew by new live blocks; a well-formed
memory stays well formed. The world may change. Its memory part is
`frame_kept R X mem mem'` (`ExternRep.thy`), which is also the frame
condition of the hypothesis about extern functions. With `R = X = {}` and
equal worlds it is `mext` (`ext_frame_mext`). This clause is what
protects the pending temporaries of an enclosing term (the value of `f(x)`
while `g(y)` runs in `f(x) + g(y)`), about which the relation says nothing.

The frame clause of a call is at the granularity of the pieces of the
caller's write set (below), not of whole cells. Of the memory that
existed at the call, the callee writes only what its `ref` parameters
name, and the range and the blocks of every `ref` argument are inside a
piece of the caller (`ce_wr_inside`, section 12.10); a call inside a
term, which has no `ref` parameter, has the empty write set. A whole-cell
frame clause would not do: a caller that has a const cell viewing one part
of a cell and passes a `ref` to another part of it down could not
re-establish its const cell from "the callee wrote somewhere in the cell".

**What a frame can write.** The *write set* of a frame is read off the
frame map and the store, not off the variables that are visible, so that
it is the same inside a nested scope as outside, also when a variable is
shadowed. It is made of *pieces*, each with a byte range and a set of
blocks:

- the frame's *own* mutable cells (`fm_own`: the cells from `FM_StoreBase`
  on that are in `FM_Mut`, in scope or not): the whole region of the cell,
  and the blocks that the cell reaches;
- the targets `(a, p, q)` of `FM_Wr`, each at the place `q` that the `ref`
  parameter holds: for a target of complete type `ty`, the `|ty|` bytes at
  `q` and the blocks that the value at the path reaches; for a target of
  type `T[]`, not the descriptor at `q` (it is a view and cannot be
  assigned) but the data it points to, and the blocks that the elements
  reach (`wr_range`, `wr_reach`: these are `piece_range` and
  `piece_reach` of `ExternRep.thy` at the module's environment, the
  definitions with which the pieces of an extern call are stated, section
  6.2). A target whose path is not valid at the
  moment is no piece. A target whose type is a fixed array with no
  elements (`empty_array`: `i32[0]`) has no range (`wr_range` is
  `(MP_Null, 0)`): nothing is written through it, and it is the one
  location in a mutable cell whose place the cell does not determine. The
  cast of a view with no elements to such a type stays at the descriptor
  of the view (`cast_place`, `step_place`: the data pointer of that
  descriptor is null), and the descriptor of a view is a temporary about
  whose whereabouts no claim says anything (the `zero` case of `twin`,
  section 12.8). The ranges of the pieces are compared with
  `ptr_regions_disjoint`, under which a range of no bytes is not disjoint
  from a range that it lies strictly inside, so a range `(q, 0)` at such
  a place could not be shown apart from the other pieces. Every other
  location in a mutable cell has its range inside the cell's bytes or in
  a block that the cell reaches (`loc_piece_in_cell`, section 12.10).

`frame_R fm st ms` is the set of the ranges and `frame_X fm st ms` the
union of the block sets. The blocks of a piece are heap blocks that the
piece owns: an assignment drops them and an extern call frees or replaces
them, so they may change in any way, where the ranges are only written.

**`stmt_sim fuel stmt`** and **`stmts_sim fuel stmts`** are about
`lower_stmt` and `lower_stmts`. Their premises add the *statement
invariant* `stmt_inv cg fm st ms`, which holds between statements and not
inside a term. Its clauses, with the reason for each:

1. `env_wr`: what the variables can write is in the write set. A local
   that is not const is one of the frame's own mutable cells, and a
   reference points into one of them or its path extends the path of a
   target. (`lvalue_writable` turns this into a fact about what
   `interp_lvalue` resolves in writable mode.) And what is const cannot
   be written: the cell of a const local is not a mutable cell, and a
   reference is never const (Core binds a `ref` to a read-only base as a
   const local that holds a copy, `bind_const_local`), so a const name is
   a local or a global. This is what the declaration of a `ref` to a
   read-only base needs: the cell or global that the new cell is a name
   for is protected by the sharing clause.
2. `targets_ok`: every target is a location in a mutable cell of a caller
   (below `FM_StoreBase`), at a place in memory older than the frame;
   its path is valid; its type is complete, or `T[]` with `T` complete;
   and two targets do not alias (`lvalues_alias`, the aliasing check of
   the call).
3. `pieces_ok`: two pieces have disjoint ranges and reach disjoint
   blocks; no piece's range is in a block of `frame_X`; what a piece
   reaches is heap blocks. So a store through one piece leaves the others
   alone, and the write set after it is the write set before it or
   smaller.
4. `share_ok` (sharing): every const cell that has bytes of its own, and
   every global, is apart from the write set (`prot_ok`). Its own bytes
   and the byte ranges that its representation reads outside them
   (`reach_ranges`, `RepValRanges.thy`: for a descriptor, the data it
   points to, and what the elements read in turn) are disjoint from every
   range of `frame_R`; it is in no block of `frame_X` and reaches none.
   The ranges are compared as *bytes*, not as blocks: a parameter of type
   `T[]` can be a view of one part of a block while a `ref` parameter is
   another part of the same block (`f(r.n, r.a)`, section 12.10). A const
   cell holds a copy in Core and may be a pointer to the original in
   MiniC, and this is the clause that keeps it from being written under
   its reader (`prot_write`). One kind of cell is exempt from the
   comparison of its own bytes: a cell of an empty fixed array type of
   complete elements (`placeless`), which has no bytes. Nothing is asked
   of where its address lies among the ranges of the write set, only that
   its block is in no block of `frame_X` (which keeps the address valid).
   `ptr_regions_disjoint` is strict for a range of no bytes (one that lies
   strictly inside another is not disjoint from it); no write can change
   such a cell; and its address may be one of which the invariant knows
   the block only: the pointer that a frame holds for a `ref` to an empty
   array is the place of a component, or the descriptor of a view (an
   empty array seen through a descriptor has the descriptor's place,
   section 3.4), somewhere in a caller. It is the type that has no range
   as a piece either (`wr_range`, clause 1). `reach_blocks` is unchanged and keeps its
   other uses (the footprint, `keeps`, ownership); `reach_ranges` is the
   finer notion next to it, with its own frame lemma
   (`rep_val_ranges_frame`: a representation is unchanged when memory
   agrees on its ranges).
5. `aux_stable` (stability): what the frame's MiniC variables say stays
   true under every write that the frame may make. `aux_rel` is the part
   of the relation that is about those variables and not about the
   cells: `vars_rel` and `sizes_rel` (the representation of a pointer or
   of a lazy reference reads pointer and index variables and
   descriptors), `ptrs_rel` (below), `ret$` holding the address of the
   return region, and for every target that the pointer is a place of the
   path (with the bytes of the descriptor, for a target of type `T[]`).
   The clause says that
   `aux_rel` holds in every state `ms'` with `ext_frame (frame_R ∪
   ret_range) frame_X ms ms'`. The relation alone does not give this:
   nothing in it says that the block of a pointer variable is apart from
   a buffer that an assignment writes. And it is how the relation of an
   enclosing scope comes back when a nested scope is left, also for a
   variable that the nested scope shadowed and about which the body's
   relation says nothing: the body's frame clause is inside the write set
   of the scope's entry, and `rep_at` does not read the Core store. It is
   stated semantically (over all later states) and not as "the auxiliary
   blocks are apart from the write set" because the memory that the place
   of a reference depends on is a walk through descriptors that has no
   simple description; and in this form it composes for free: a statement
   that satisfies its frame clause preserves it (`ext_frame_trans`).

   `ptrs_rel` is about the variables that have an address (`rep_addr`),
   and it relates the state `ms` of the invariant with the later state
   `ms'`. A pointer variable holds the same pointer `q` in both, and `q`
   is *anchored* in `ms'`; a variable that is held in a buffer or in a
   scalar has its cell anchored. That a pointer variable holds *a* place of
   its location (`vars_rel`) is not enough for a reference that is
   declared on it: `ref r = y.f` computes its pointer once, from the
   pointer that `y` holds at the declaration, so that pointer has to be
   the one `y` holds later, and the walk from it has to be possible later
   (section 12.8). The same is said of the pointer variable at the root of
   the tree of a lazy reference (`ll_base`, with the static type of the
   root node, `ll_base_ty`): the tree reads that variable at every use,
   whatever has become of the Core variable that the pointer variable was
   made for. `ref r = p.a[0]` with `p` a `ref` parameter and `a`
   allocatable is lazy, with the variable of `p` at its root; after `var
   p` in a nested scope the environment maps `p` to something else, the
   first two conjuncts say nothing of the old variable any more, and
   `f(r)` still computes the argument from it (`gaps-6c/Shadow.b`).

   `anchored F mem0 mem ty q` says that `q` is in the footprint and, by
   the type, one of three things:

   - *a complete type*: the bytes can be read at `q` in `mem`. They may
     have been written: a step into a record, a variant or a fixed array
     is an offset and reads nothing.
   - *an incomplete type `T[]` with `T` complete* (`array_of_complete`):
     the descriptor at `q` has in `mem` the bytes it had in `mem0`, and
     its data pointer, unless it is null, is in the footprint and the data
     range can be read there (also when the range is empty: an array of
     elements of size 0 has a data pointer, and its elements are places).
     The data may have been written: it can be the data of a target of
     the frame.
   - *any other incomplete type* (a record with a field of type `T[]`, an
     array of descriptors: `{a: i32[]}`, `i32[][2]`): the place is
     *frozen* for some value, `∃v. frozen F mem0 mem ty v q`.

   `frozen F mem0 mem ty v q`: `q` is in the footprint; the bytes at `q`
   in `mem0` represent `v` at `ty`; what they reach is in `F`; and `mem`
   agrees with `mem0` (`ranges_agree`) on the bytes at `q` and on every
   byte range that the representation reads (`reach_ranges`). So the value
   is represented at `q` in `mem` too, with the same ranges (`frozenE`).
   The walk into a value of the third kind reads descriptors inside it, so
   nothing less than this would do; and a location of such a type is
   read-only (the type of a mutable cell is complete, and so is what its
   paths lead to, up to one array cast), so nothing less is needed. The
   front end accepts such a type for a parameter (`function f(p: {arr:
   i32[], n: i32})`) and builds no value of one (a value of an incomplete
   array type cannot be put into a record or an array), so such a function
   is called from ghost code or from C only. The generator compiles it all
   the same, and the invariant can hold in its body.

   The second case is not the third restricted to a type: the data of a
   view may be written, and a frozen place may not. A frozen place is
   anchored at every type (`frozen_anchored`).

   The value of the third case is under a quantifier because `ptrs_rel`
   speaks of the variables and of the Core state, and several lemmas
   change the state under it (`ptrs_rel_cong`); with the value at the
   variable's location as an argument, each would have to show that the
   value of a read-only location did not change. `rep_val` is not
   injective (the flag of an array value, the handle of an extern value),
   but `frozen` does not depend on which of the values that the bytes
   represent is taken (`frozen_value`), because the byte ranges are
   determined by the bytes (`reach_ranges_bytes`, `PlaceRanges.thy`: the
   fields are aligned with the field types, the tag gives the
   constructor, the sizes of an array come from its dimensions or from
   its descriptor). So a walk takes the value it follows.

   What is proved of the two notions (`SimAnchor.thy`): each holds with a
   larger footprint (`_mono`), in a memory that agrees on the footprint
   (`_agree`), relative to another memory in which the place is anchored
   or frozen as well (`_rebase`), and with a larger footprint relative to
   a memory that agrees on the smaller one (`_shift`). `frozen_rebase`
   turns two agreements with one memory into an agreement of the two
   others; `ranges_agree mem mem'` says nothing of a block that is dead
   in `mem`, so this needs that the ranges of a represented value are in
   live blocks (`reach_ranges_live`). One step from a frozen place, of any
   kind, array casts included, is the same place in the later memory and
   is frozen again (`frozen_step`; the descriptor that a cast of a fixed
   array to a descriptor type makes is outside the value, in a new block,
   and the two memories have to agree on it). Along a whole path there
   is one such hypothesis for every cast of that kind on the way; no case
   needs a frozen place at the end of a path (a by-value aggregate
   parameter has the empty path, and the walk of a `ref` declaration goes
   step by step with the new blocks in hand: `walk_anch`), so that is not
   stated. The three lemmas for a step from an anchored place of one of
   the first two kinds are `anchor_step_here`, `anchor_step_desc` and
   `anchor_step_cast`.

   How it is established for a cell that nothing writes: a const cell
   that has bytes of its own, and a global, are apart from the write set
   (`prot_ok`, clause 4), so in every state that the frame clause allows
   the region of the cell is frozen at the cell's type, whatever the
   type, and so anchored (`prot_frozen`, `prot_anchored`, `SimStmtRel.thy`;
   the range of the return buffer has to be in no block of the cell).
   This is the form in which stage 6c has it of a by-value aggregate
   parameter, whose pointer variable holds the region of its const cell.
6. `ret_buf_ok`: the return region `FM_Ret`, if there is one, is in a
   block older than the frame (so the range of the return buffer in the
   frame clause is in no block that the frame allocates) and outside the
   footprint (the frame clause of every statement allows a write of that
   range, whatever the way the function returns, and a protected pointer
   of clause 8 has to stay protected under it); and a function
   that returns through a buffer has the region: writable, of the size of
   the return type, in a block older than the frame that is no heap block
   and is outside the footprint. Nothing that the relation or the
   invariant reads is in the buffer, because the cells, the globals, what
   they reach, the pieces of the write set and the blocks of the frame's
   variables are all in the footprint; so a `return` can write it
   (`frame_rel_keeps`).
7. `keep_ok` (the kept paths): every path of `FM_Keep` is in a cell older
   than the frame (below `FM_StoreBase`) and is valid; and every target
   of the frame in that cell either extends it, as a list (`pt = p @
   rest`), or does not alias it. The clause is there for the frame's
   callers: when a call returns, `targets_ok` of the caller asks that
   each of its targets be a valid path again, and Core's frame theorem for
   a call (`interp_function_call_frame`) is at the granularity of cells
   (a cell changes only if it is the base of a `ref` argument), so it says
   nothing of a target of the caller that lies in the same cell as a
   passed `ref` at another path; nor does the callee's invariant, whose
   second clause speaks of the callee's targets. So the frame map of a
   callee holds the targets of its caller, and the caller's kept paths,
   as its kept paths. A write of the frame is at a path that extends one
   of its targets or is in a cell of its own, so it leaves a kept path
   valid: in the first case of the clause because an update below a path
   keeps the path (`update_get_prefix`), in the second because the two do
   not alias (`update_get_other`; `keep_write`, `SimStmtRel.thy`). The
   path has to be extended as a list and not up to casts: an update *at*
   `[f]` can make `[f, cast]` invalid. Validity cannot be dropped from
   `targets_ok` instead: a target that became valid again later would add
   a range to `frame_R`, against `wr_le`. The clause reads the frame map
   through `FM_Keep`, `FM_Wr` and `FM_StoreBase` and the state through
   the cells below `FM_StoreBase` (`keep_ok_cong`), so only a store has
   anything to show; `fm_kept` keeps `FM_Keep`. The frame of a function
   that is entered without `ref` parameters (section 12.9) has no kept
   path: nothing that existed before is written while it runs.
8. `ptrs_apart`: the pointers of the frame's variables are apart from the
   write set. It is about every pointer variable that a representation
   reads (a `VR_Ptr` variable; the variable at the root of a lazy tree),
   with the pointer `q` that it holds and the type `ty` of its location
   (for a lazy tree, of its root node), and says two things
   (`ptr_apart`):

   - if the location is read-only (`ro_loc`: a global, or a cell that is
     not mutable), `q` is protected as a const cell is (clause 4): a
     value is represented at `q`, and its bytes and the byte ranges that
     the representation reads are disjoint from every range of the write
     set, in none of its blocks (`prot_in`, which is `prot_ok` against
     any write set);
   - if `ty` is incomplete, the bytes at `q` are disjoint from every range
     of the write set and in none of its blocks. In a mutable cell such a
     type is `T[]` and these bytes are the descriptor of a view.

   The frame hands these pointers on, and the cells do not say where they
   point: a reference declared on the variable is computed from the
   pointer, and when the variable is passed by value the pointer becomes
   the region of a const cell of the callee, which the callee's clause 4
   wants protected against the callee's targets. `g(ref r: i32[], ref n:
   i32) { f(r, n); }` with `f(x: i32[], ref m: i32)` passes the descriptor
   that `r` points to, which a caller of `g` built (`gaps-6c/PassView.b`);
   `ref v: i32[] = c` with `c` a const parameter leaves in `v` a
   descriptor that the declaration built, in a block of its own.
   `ptrs_rel` says of such a pointer that it keeps its bytes in every
   state that the frame clause allows; that is not the geometric fact
   (a range of no bytes inside the descriptor changes nothing and is not
   disjoint from it in the sense of `ptr_regions_disjoint`, which is what
   clause 4 and `extern_rep` compare with). The piece of a target of type
   `T[]` is its data and not its descriptor, so the second part is not
   `pieces_ok` either. The clause is kept by one lemma for every
   statement (`ptrs_apart_step`, `SimStmtRel.thy`): the variable holds
   the pointer it held (`ptrs_rel`), a protected place is frozen under the
   frame clause (`prot_in_frozen`), and the write set after the statement
   is inside the one before up to new blocks (`wr_le`). A declaration of a
   variable that is no reference adds no pointer; the declaration of a
   reference establishes it (section 12.8); a function that is entered
   without `ref` parameters has an empty write set (`ptrs_apart_now`).

   One fact of this kind needs no clause: no pointer variable of the frame
   (and no pointer variable at the root of a lazy tree) points into a
   block of `frame_X`, at any type (`ptr_var_out`, `lazy_base_out`,
   `SimCallEmpty.thy`). It follows from clause 5: the state in which such
   a block is freed is one that the frame clause allows
   (`ext_frame_drop`), and the pointer would not be anchored in it
   (`anchored_live`). The entry of a callee uses it for a pointer at an
   empty fixed array type, of which clause 8 says nothing when the
   location can be written.

And: the frame's blocks and cells are above `FM_Base` and `FM_StoreBase`;
every block of the stack list of the current scope is below `MM_Next` and
is no heap block.

Their conclusion `stmt_post`: the statements run to `MO_Normal` if Core
continues and to `MO_Return` if it returns; the frame clause `ext_frame
(frame_R fm st ms ∪ ret_range) (frame_X fm st ms) ms ms'`, with the write
set of the state *before* the statement and the return region; the store
has not become shorter, and the frame map is kept for the cells that
existed before (`fm_kept`: the type, the region, the bound, whether the
cell is an alias and whether it is mutable; also the function, the bases,
the return region, the targets, the kept paths; the footprint does not shrink, a freed
block stays in it); a heap block that is new to the frame map is a new
block; nothing was lost, `leak_step fm st ms fm' (result_state res) ms'`
(below); the relation and the invariant hold for the state that Core gives
(with the environment after the statement, or with some environment of
the same return kind after a return, because the generator's environment
after a list describes variables that the state no longer has); the write
set has not grown except by new blocks (`wr_le`: every range of the write
set after is a range of the write set before or lies in a new block, and
so does every block), which is what makes the frame clauses of two
statements compose although the second is about a later write set
(`stmt_post_seq`); and after a return `ret_ok`: the MiniC return value is
the scalar, or there is none, or the bytes of the return region represent
the value in *some* memory. The last is about the bytes only: Core makes
no check at a `return` (a function may return a value that holds an
allocated array; the check is made when the call returns, `call_body`),
so the value may reach blocks outside the buffer, and a scope that the
`return` leaves may free some of them. The caller (stage 6c) has the
check: a value that passed it reaches no block, and then bytes that
represent it in one memory represent it in every memory.

**The accounting of blocks.** This is what `codegen_no_leak` (section 8)
is proved from. It is one conclusion of the statement and call claims,
and one clause of `mext` for the terms; no claim has a premise for it,
and the relation and the invariant are as they are without it.

`mut_reach fm st ms` is what the mutable cells reach: the union of
`cell_reach` over the cells of `FM_Mut fm`, each at its type and region
in the memory of `ms` with its value in `st`. These are the blocks that
the frames own. For a step from `(fm, st, ms)` to `(fm', st', ms')`:

    leak_step fm st ms fm' st' ms' ⟷
        (∀a ∈ FM_Mut fm'. length (IS_Store st) ≤ a ⟶ a |∈| IS_Owned st')
      ∧ (∀a < length (IS_Store st). a |∈| IS_Owned st ⟶ a |∈| IS_Owned st')
      ∧ (tight ⟶ acct (mut_reach fm st ms) ms (mut_reach fm' st' ms') ms')

- A mutable cell that was made since the start is an owner of the Core
  state (`IS_Owned`, section 10). This is the link between the frame map
  and Core's rule L1: when the scope of such a cell is left, Core has
  checked that it holds no allocated value.
- A cell that was an owner is one still.
- When the simulation is tight, the blocks are accounted for (`acct`,
  section 12.2): a block that is live at the end, and that either was not
  live at the start or was reached by a mutable cell then, is on the
  stack list of the current scope or is reached by a mutable cell now.
  So a block that the step allocated is one that the scope will free or
  one that a cell owns, and a block that a cell owned was freed or is
  still owned.

Why this form. It is stated from the start state of the claim, so it
needs no premise ("every heap block is reached by a cell" as an
invariant would be one, and would have to hold where a claim is used).
It does not mention `FM_Heap`, which stays an upper bound (section 12.3).
It composes by itself: `leak_step_trans` needs `fm_kept` of the second
step, a store that did not shrink in the first, and a stack list that
lost no block in the second, all of which the claims conclude anyway.
And at the end of the run it is the theorem: the first frame has no
mutable cell, so for the call of `main` it says that every new live
block is on the stack list of the generated `main`.

The first two conjuncts are about owners and not about blocks, and they
hold whether or not the simulation is tight. "Every mutable cell is an
owner" is not a clause of the relation, though it would hold: every lemma
that changes the Core state under the relation would then owe a fact
about `IS_Owned`, where now only the two declarations and the exits say
anything of it. Nor is it a clause of the statement invariant: the call
inside a term (`call_sim`) has no invariant and needs it of the callee's
cells. Stated from the start state it is needed of new cells only, and
the cells that a scope exit drops are new since the entry of the scope.

How a claim gets it:

- *The statements of a term* lose nothing: `mext` gives `new_on_stack`
  and keeps the footprint, so the cells reach what they reached
  (`mut_reach_keeps`, `leak_step_mext`). `leak_step_keeps` is the same
  for any step that leaves the Core state and the frame map alone.
- *A step that changes no old cell* (`leak_step_grow`, `SimLeak.thy`):
  every new block is on the stack list, the footprint is kept, the old
  cells have their values, and the frame map keeps them (`fm_kept`). New
  cells may have been made; a new mutable cell has to be an owner, which
  is what the two declarations show (`interp_VarDecl_owner`,
  `interp_VarDeclCall_owner`: the module is ghost free and the state is
  in `NotGhost` mode, so the declaration is executable). The new cell
  reaches nothing, which `acct` does not even need.
- *A store* (`leak_store`, `SimLeak.thy`), with the premises of
  `frame_store` (section 12.8) and one more: the value that is replaced
  is not allocated (L2). `frame_store` says that the cell reaches no more
  after the store than before. That it reaches no less is by counting
  (section 4, "Counting"): the cell owns what it reaches before and
  after (`mut_cell_card`), `nblk_update` says that the count changed by
  the difference of the new part and the old, and both are 0
  (`unalloc_nblk` for the old part, `reach_empty_nblk` for the new). A
  subset of a finite set with the same number of elements is the set.
  Every other mutable cell is unchanged.
- *A swap* (`leak_swap`, `SimStmtSwap.thy`): the same count over all
  mutable cells at once (`mut_reach_card`: they are apart, so the union
  has the sum of the counts). `frame_swap` bounds the union after the two
  writes by the union before; Core's two updates exchange two parts of
  one type, so the sum of the counts is the same (`nblk_update` twice).
  Core has no rule for a swap and none is needed.
- *A scope exit* (`leak_scope_exit`, `SimStmtScope.thy`): below.
- *Two steps*: `leak_step_trans`; in `stmt_post_seq` and `stmt_res_seq`
  the first step's `leak_step` is one more premise.
- *The calls*: sections 12.9 to 12.11.

*The scope exit* is where L1 is used. The body's claim gives `leak_step`
from the state at the entry (with an empty stack list, which the clause
does not read: `leak_step_stack`) to the body's last state, and the Core
exit succeeded, so `¬ scope_leaks st st'`. A block that is live after
the MiniC exit was live before it and was not on the body's stack list,
which the exit freed; so by the body's accounting a mutable cell reached
it. That cell is not one that the exit drops: a dropped cell was made in
the scope, so it is an owner (first conjunct), so Core checked that its
value is not allocated, and a mutable cell whose value is not allocated
reaches no block (`mut_unalloc_reach`, from `unallocated_reach_empty`: a
mutable cell has a complete type). So the cell survives, and it reaches
after the exit what it reached before (`sx_cell_reach`). Without L1 this
is where a block would stay live with nothing reaching it.
`stmt_res_scope`, `stmt_post_scope` and `arms_stmt_run` take `¬
scope_leaks` as a premise; the cases get it from the interpreter's
equation by the `simp` that reads a successful `leave_scope` as
`restore_scope` (`leave_scope_case_Inr`).

### 12.5 The term cases

One lemma per equation, each taking the claims of the subterms at fuel `k`
and concluding its claim at `Suc k`. `SimTermStep.thy` assembles them.

| Theory | Cases |
| --- | --- |
| `SimTermBase.thy`, `SimTermStore.thy` | the common steps: a declaration followed by an assignment; a result in a later state (`res_ok_later`); a scope (`runs_scope_mextw`); `store_at` (`runs_store_at`), `temp_for` and `temp_store` (`temp_for_decl`, `runs_temp_store`) |
| `SimTerm1.thy` | `LitBool`, `LitInt`, `Unop`, an ordinary `Binop`, and the list claim |
| `SimPlace.thy`, `SimPlaceCast.thy` | the address computations of the generator as steps of `place_of`: `step_field`, `step_payload`, `step_index` (with the evaluation of `elem_offset_raw`), `step_cast` (with `build_desc`) |
| `SimTermVar.thy` | `Var`, in the three claims, over the four representations; `lazy_addr_sim` |
| `SimTermProj.thy` | `RecordProj`, `VariantProj`, `ArrayProj` on a fixed array and on a descriptor, each in the three claims |
| `SimTermCast.thy` | `Cast`: the numeric cast, and the array cast in the three claims |
| `SimTermCtl.thy` | the three short-circuit operators |
| `SimTermMatch.thy` | `Match` |
| `SimTermLet.thy` | `Let`, `Default`, `Sizeof` |
| `SimTermCall.thy` | `FunctionCall`, from the call claim |
| `SimTermAgg.thy`, `SimTermArr.thy` | `VariantCtor`, `Record`; `LitArray` |
| `SimTermAddr.thy` | fuel 0; `Quantifier` and `Allocated` (no type in `NotGhost` mode, so the claims are vacuous); the place claim of the forms that are not lvalue-shaped; the lvalue claim of the forms that `interp_lvalue` rejects |

How the cases go:

- *A value operand* (`Unop`, `Binop`, the numeric `Cast`, an index): the
  subterm is in a value position, and its result is carried over the
  statements of the next operand by `res_ok_later`.
- *`Var`*: the relation gives the location and the representation
  (`frame_rel_var`). A scalar variable is read; a buffer is its own place;
  a pointer variable and a lazy reference give a place of the path, by
  `rep_at_addr` or by `lazy_addr_sim`, which follows the tree node by node
  with the address steps of `SimPlace.thy`. The value is loaded only where
  Core resolved the path: the claim starts from `interp_term ... = Inr v`,
  which for a `ref` is `get_value_at_path` of the cell, so the path is
  valid and `place_of_val_at` gives the bytes (risk 13).
- *Projections and array casts*: the base is in a place position, so the
  place claim gives its place whether it is an lvalue or not; the result
  is one `step_place` further. For a base that is not an lvalue, the place
  claim's clause carries over: a sub-place of storage that the term's
  statements allocated is in that storage, and so is what it reaches.
- *The short-circuit operators and `Match`*: the enclosing term declares
  the result temporary; a nested scope runs the right operand, or the
  chosen arm, and assigns to it (`mextw` below the temporary's block is
  kept; the scope exit frees the inner blocks); the result is the
  temporary. The arm that runs is the one `find_matching_arm` chose,
  because the conditions of the earlier arms are false (`arm_cond_decides`
  over the tag that `match_tag` loaded).
- *`Let`*: the right-hand side is in a place position. For a scalar type
  the generator declares a variable and assigns the value; for any other
  type it declares a pointer to the place. In both cases
  `frame_rel_bind_const` gives the relation for `bind_const_local x v1 st`
  and the same MiniC state with the new variable, with a footprint that
  now contains the place and what it reaches; the claim of the body is
  then used with that frame map. The const cell *aliases* the place of the
  right-hand side: nothing has to be said about sharing, because the
  relation constrains the mutable cells only.
- *`LitArray`, `Record`, `VariantCtor`*: a buffer temporary, and
  `store_at` of each component at its offset. The components are in value
  positions, so each value is not allocated and its bytes reach no block
  (`value_position_reach`); the representation of the whole is assembled
  from the pieces (`rep_val_FixedArray_I`, and the record and variant
  clauses of `rep_val`), and it reaches no block either. The bytes of a
  variant after its payload are left undefined (`MS_Uninit`), which the
  representation allows (risk 4).
- *`FunctionCall`*: the callee is pure, so the state that the call returns
  is the state before it (`pure_call_state`: equal locals, refs, type
  arguments, store and world, by the frame, world and static-parts lemmas
  of the interpreter), the call claim's frame clause `ext_frame {} {}` with
  the equal worlds is `mext` (`ext_frame_mext`), and the relation for the
  returned state is the relation for `st` in the later state
  (`frame_rel_mext`). The result is `call_res_ok`; a unit result is given
  a dummy place.
- *`Default`*: zero bytes represent the default value
  (`default_value_rep_zero`) and reach no block (`reach_blocks_zero`).
- *`Sizeof`*: for a fixed array type the sizes are literals and the
  operand's statements are not run at all (Core evaluates the operand,
  which changes nothing); for a descriptor the operand's place is
  computed and the sizes are read from the descriptor, where the
  descriptor clause of `rep_val` says they are the sizes of the value.
  One dimension gives a `u64` value, several a record of them in a buffer
  temporary.
- *The place of a term that is not lvalue-shaped* (`SimTermAddr.thy`): the
  forms that are their own place get it from `term_sim_own`; a scalar
  result is assigned to a temporary; the result of a `Let` is copied to a
  temporary by `temp_store` whatever its type, and since the body of a
  `Let` is a value position, the copy reaches no block.

### 12.6 Tying the knot: the induction, global initialisation, the first frame, the call of `main`

Every statement case is proved (section 12.8), the two statements with a
call from the claim `call_stmt_sim` (section 12.4), and both call claims
are proved for every function of the module (sections 12.9 to 12.11). The
induction on the fuel is `sim_all` (section 12.1). What this section
describes is the start of the run, where the relation is established for
the first time, and the end of the proof of `codegen_correct` and of
`codegen_no_leak` (section 8), which is one proof (`run_main`).

| Theory | Contents |
| --- | --- |
| `SimAll.thy` | the call claims for a name that is not a function; `sim_all` |
| `SizeFitsPayload.thy` | `size_fits_payload` (the variant case of the initialisation needs the fit of the instantiated payload type at the real pointer size) |
| `GlobalInitBase.thy` | `alloc_globals_ok`; the globals of the generated program (`globals_parts`, `gvs_typed`, `gvs_buffers_fit`, `globals_sizes`, `globals_names`); the locale `ginit` with the memories of the shape of the allocated one (`shaped`), `base_at`, `inblock`, `upd_in`, `zero_on`, `fresh_bufs`, `rep_in`, `store_run`; the claim `init_claim` and its sequence lemma `init_seq` |
| `GlobalInitValue.thy` | one lemma for each form of value (`claim_scalar`, `claim_extern`, `claim_variant`, `claim_record`, `claim_fixed_array`, `claim_desc_empty`, `claim_desc_data`) and `init_value_claim` |
| `GlobalInit.thy` | `global_block`, `globals_run`, `global_init` |
| `InitFrame.thy` | the locale `codegen_start`, the frame map `init_fm`, `init_frame` |
| `CodeGenCorrect.thy` | `run_main`, `codegen_correct` |
| `CodeGenNoLeak.thy` | `codegen_no_leak` |

**Global initialisation** (`global_init`, in the locale `codegen_sim`).
For the globals and the initialisation statements `init` of the generated
program: `alloc_globals` succeeds, and from the state in which `call_fun`
starts the generated `main` (the allocated memory and globals, no locals,
an empty stack, the world `w`) the statements `init` run normally to a
state `ms0` that has the same globals, locals, stack and world and a
well-formed memory, in which every name of the global environment is in
`fun_used`, and in which every global of the module is bound as
`global_decl` says, to a block of its own, where its value is represented
at its type (`cell_rep`); and the live blocks of `ms0` are those of the
allocated memory `mem0`, because the initialisation stores into the
blocks of the globals and allocates and frees nothing (the memories of
the initialisation are `shaped`, below). Nothing else about how `ms0` was
made is used afterwards.

- *The allocation* (`alloc_globals_ok`). `alloc_globals` gives the k-th
  entry of the list the k-th new block, zero-filled, of the width of the
  scalar type or of the size that the buffer's expression has, and fails
  only when a size expression has no value or the value 0. A buffer has
  `buf_size` of its size, which is at least one byte; that the size
  expression of the buffer of a global has a value follows from the fit
  of the global's type (`sizeable_global_fits`), and that of a data
  buffer, `|T| * count`, from the fit of the fixed array type of the
  buffer (`sizeable_global_buffer_fits`, section 3.2;
  `init_value_bufs_gen`). The types of globals are closed and every
  offset is a literal, so the size lemmas underneath the relation's
  interface are used (`size_expr_eval` at the zero assignment), not those
  that need `frame_rel`, which does not hold yet.
- *The setting* (the locale `ginit`). The stores never change which
  blocks exist or how long they are, so every state of the initialisation
  is `gstate mem` for a memory `mem` of the shape of the allocated one
  (`shaped`), and the block of a global is a function of its name
  (`gblk`). `base_at e b off` says that the pointer expression `e` denotes
  the address `(b, off)` in every such state; `upd_in mem mem' W B` that
  `mem'` differs from `mem` only in the bytes of `W` and the blocks of
  `B`; `zero_on` that a range is still zero; `fresh_bufs` that data
  buffers are as the allocation left them.
- *The claim about one value*, `init_claim ty v b off gs S`: from any
  memory of the shape in which the `|ty|` bytes at `(b, off)` are zero
  and the data buffers `gs` are fresh, the statements `S` run, change
  only those bytes and the blocks of `gs`, and afterwards the bytes
  represent `v` at `ty` (`rep_val`), which reaches only blocks of `gs`.
  `init_value_claim` proves it of what `init_value` returns, for a value
  typed at a type that fits, the types of whose data buffers fit, by the
  induction rule of `init_value`. The bytes that are not stored stay zero
  and are what the relation wants: the bytes after a variant's payload
  are unconstrained, a null data pointer and a null handle are encoded as
  zero bytes (`hmap 0 = MP_Null`). A record and an array are sequences of
  claims at disjoint ranges of one block (`init_seq`, `seq_in_block`);
  the representation of an earlier component survives the stores of a
  later one because they write neither its bytes nor a block that it
  reaches (`rep_val_frame`). An array at a type with an allocatable
  dimension has no elements, since the generator refused every other
  (section 3.7), so its descriptor is the sizes and a pointer that stays
  null (`claim_desc_empty`). An array with elements at an incomplete type
  has its elements in a data buffer, which is another block, and its
  descriptor holds the address of the buffer (`claim_desc_data`); the
  buffer may be longer than the data (one byte for no data), which
  `data_region_ok` with `owned = False` allows.
- *All the globals* (`globals_run`): `init_seq` once more, over the
  globals of the module, each in its own block from offset 0.

**The first frame** (`init_frame`, in the locale `codegen_start`, which
extends `codegen_sim` by the state `st` with `make_interp_state w
coreExterns externAlloc m = Inr st` and by the hypothesis of the theorem
about extern functions, for the models of the context: the contract,
`extern_rep`, and `tight ⟶ extern_no_leak`). For a state `ms0`
as `global_init` gives it:

    frame_rel (par_cg mainName cf info 0) (init_fm ms0) st ms0
    names_ok ms0 ⦇CS_Counter = 0, CS_Used = fun_used⦈

The environment `par_cg mainName cf info 0` (section 12.9) is that of a
function of `main`'s signature before any parameter is bound: the globals
as `global_reps`, the typing context of the body with no local. The frame
map `init_fm ms0` has no cell, no target and no heap block; the region of
a global is the block of its MiniC variable; the footprint is every block
that exists and `FM_Base` the first block after them. Clause by clause
(the numbers of section 12.3): the environment (1) is that of
`frame_rel_enter0`; `state_matches_env` (2) is
`make_interp_state_matches_env`, whose premise is the contract half of
the hypothesis about extern functions, moved to the typing context of the
body by `cleared_state_matches_partial_env_zero`; the mode and the type
arguments (3) and the world (4) are read off `make_interp_state`;
`mem_wf` (5) and `globals_rep` (6) are `global_init`'s; what a global
reaches is below `MM_Next` (`rep_val_reach_below`), hence in the footprint
(7) and below `FM_Base` (12); the clauses about cells (8, 13, 16) are
empty; `vars_rel` (9) has the globals only; `sizes_rel` (10) is empty
because `main` has no type parameter; `funs_rel` (14) says that the
functions of the state are the module's (`build_interp_funs`) and that
each function without a body has `extern_ok`, which is the other half of
the hypothesis, instantiated at the function (`st_funs_rel`); `gvars_ok`
(15) is `global_init`'s. The frame map has no mutable cell, so
`mut_reach` of it is empty.

**The call of `main` and the end.** `check_main` gives the Core `main` no
type parameter, no parameter and the unit return type, so `lower_call`
of it with no arguments is `[MS_Call None mainName []]` by computation,
the statement that the generated `main` has after the initialisation, and
the premises of `call_sim fuel mainName [] []` other than the relation
are about empty lists. Its conclusion gives the run of the call from
`ms0`, the equality of the worlds and `ext_frame {} {}`: the stack after
the call is that of `ms0`, which is empty, extended by live blocks. Then
`MS_Return (Some 0)`; `calls_fun` for the generated `main`, with
`check_return` at `int32_t` and the exit of a scope whose blocks are
live; and `run_program_def`. This is `run_main` (`CodeGenCorrect.thy`,
in `codegen_start`), which concludes the run of the program and `tight ⟶
live_blocks mem' = live_blocks mem0`.

*The live blocks at the end.* When the simulation is tight, `call_sim`
also gives `new_on_stack ms0 ms'`: a block that is live after the call
and was not live in `ms0` is on the stack list of the generated `main`,
which the return frees. A block that was live in `ms0` is live with its
length after the call (`ext_frame {} {}`), is on no stack list (the list
of `ms0` is empty and grew by new blocks), and so is live at the end.
Hence the live blocks of the final memory are those of `ms0`, which are
those of `mem0` (`global_init`). An extern `main` is covered by the same
claim: it has no `ref` parameter, so `extern_no_leak` says that its
model leaves no new block.

`codegen_correct` and `codegen_no_leak` interpret `codegen_start` at
`tight = False` and at `tight = True`. At `False` the hypothesis of the
locale about extern functions is that of `codegen_correct`; at `True` it
is that with `extern_no_leak` for every model, which the two hypotheses
of `codegen_no_leak` give together.

**What the start found.** Two things, both about the value of a global.
An array with elements at an allocatable type cannot be represented when
its elements have size 0, which is the reason for the refusal of section
3.7. And the size of a data buffer was checked nowhere at the real
pointer size: the theorem as first stated was false, with a Babylon
program as a counterexample, and the size check was extended (section
3.2).

### 12.7 What the term proof found

**Datatype payloads are complete.** `is_complete_type` does not look into
the payloads of a datatype: for `CoreTy_Datatype` it asks only that the
type arguments be complete. That is right because a well-formed
environment has complete payload types: `tyenv_payloads_complete`
(`core/CoreTyEnvWellFormed.thy`), a clause of `tyenv_well_formed`, says
that every entry of `TE_DataCtors` has a complete payload type, for ghost
datatypes too (the rule of the language reference: "Datatype payloads
must always be complete types"). So a constructor's payload type at
complete type arguments is complete (`tyenv_payload_instance_complete`),
and a value of complete type has no incomplete array anywhere inside it.
The simulation uses the clause in one place, the constructor case of
`unallocated_reach_empty`, and is false without it. Were

    datatype D = C(i32[]);        const g: D = C([1, 2, 3]);
    var x: D = g;   x.C[0] = 5;

accepted, Core would copy the value of `g` into `x` (it is not allocated,
and `D` is a complete type) and the assignment would leave `g` alone,
while the generated code would copy the bytes of `g`, which are a
descriptor whose data pointer points at the data of `g`, so that the
assignment would change `g`; likewise for an extern function returning
such a value. (This was read off the definitions and not run: the driver
takes no hand-built Core, and the elaborator rejects the datatype.)

**I1, and what the term cases use instead.** I1 is proved as a statement
about the interpreter and typing alone (`interpreter/NonLvalueUnallocated.thy`,
which imports no theory of the generator):

    theorem non_lvalue_deep_unallocated:
      assumes "state_matches_env st env storeTyping" and "tyenv_well_formed env"
          and "IS_Ghost st = NotGhost"
          and "core_term_type env NotGhost tm = Some ty"
          and "interp_term d fuel st tm = Inr v"
          and "¬ is_lvalue tm"
      shows "deep_unallocated (IS_ExternAlloc st) v"

with the corollary `non_lvalue_not_allocated` (`¬ is_allocated
(IS_ExternAlloc st) v`). `deep_unallocated` (`interpreter/DeepUnallocated.thy`)
is the hereditary form: no part of the value is allocated, looking at
every entry of every element map. "Not allocated" does not pass from a
value to its parts by itself (an allocatable array of size zero that still
had entries would test as not allocated), and a typed value that is not
allocated is deeply so (`value_has_type_deep_unallocated`). The proof is a
structural induction on the term whose hypothesis is used only for a
projection or an array cast of a base that is not an lvalue; every other
form is settled by its own equation of `interp_term`: the check of a value
position on the result (`Let`, `Match`, `Default`), the check of
`call_body` on the result of a call (`call_result_not_allocated`), a value
built from checked components (`Record`, `VariantCtor`, `LitArray`), or a
value with nothing allocatable in it. The half of I1 about types (the
term has a complete type, looking under any array cast) is not proved;
nothing needed it.

No term case uses I1. What the cases need is on the MiniC side, and it
is the clause of the place claim about terms that are not lvalues: the
place and what the value reaches are in blocks that the term's
statements allocated. It is proved form by form together with the claim.
At the leaves (the components of a record, a constructor and an array
literal, the result of a `Let`, a `Match` or a call, a default value) it
comes from the check that Core made on that very value, through

    theorem unallocated_reach_empty:
      assumes "valid_encoding enc" and "tyenv_well_formed env"
          and "rep_val env enc hmap mem ty v bs" and "value_has_type env v ty"
          and "is_complete_type ty" and "¬ is_allocated extAlloc v"
      shows "reach_blocks env enc mem ty v bs = {}"

and along a projection or a cast of a term that is not an lvalue it is
inherited from the base: a sub-place of a temporary is in the temporary.
There the clause is weaker than "reaches no block" (a descriptor
temporary made by a cast points at another temporary) and it is all that
stage 6c needs. I1 with `unallocated_reach_empty` gives the stronger
"reaches no block" for a term of complete type that is not an lvalue; no
case needed that form.

**No place is null** (risk 12). `val_at` asks for an address in a block,
and the place claim concludes it for every term, of any size.

**An array cast and the flag.** `rep_val` and `reach_blocks` do not read
the flag of an array value (`rep_val_Array_flag`,
`reach_blocks_Array_flag`), so a cast changes no byte. The address step
of a cast needs one fact about the flag all the same, that the cast does
not make the array allocatable (`step_get` checks it): the typing of a
cast gives it (`cast_ok_alloc_dims`), and for a lazy reference the type of
the value at the base does.

**Lazy references** need the two clauses about the static types of
neighbouring nodes that section 12.3 describes. `ll_ok` (section 8) has
both, so stage 6b can establish them where `freeze_lvalue` builds the
tree.

### 12.8 The statement cases

One lemma per equation of `lower_stmt` and `lower_stmts`, each taking the
claims of its parts at fuel `k` and concluding its claim at `Suc k`. They
are proved from the interface of section 12.3 and do not unfold
`frame_rel` or `stmt_inv`.

| Theory | Content |
| --- | --- |
| `RepValRanges.thy` | `reach_ranges`, the byte ranges that a representation reads outside its own bytes, and its frame lemmas |
| `PlaceRanges.thy` | the ranges along a walk: the bytes and the ranges of a component lie inside those of the whole (`path_step_ranges`, `step_place_ranges`, with `covered`); the ranges are determined by the bytes (`reach_ranges_bytes`) and are in live blocks (`reach_ranges_live`) |
| `SimAnchor.thy` | `anchored` and `frozen` (section 12.4) in other memories and one step further: the transfer lemmas, `frozen_value`, `frozen_anchored`, `frozen_step`, the three `anchor_step` lemmas, and `walk_anch` with its steps |
| `RepValUpdate.thy`, `CorePathFacts.thy` | paths without casts have a location (`path_loc_defined`); the location of a path with a prefix; an update with a value that reaches no block (`path_update_unalloc`: the cell reaches no more than before and owns what it reaches); `get` and `update` at a prefix (`update_get_prefix`: the value found there is the updated one up to the flag of an array, `flag_eq`) and at a path that does not alias (`update_get_other`), for paths with array casts; what `interp_lvalue` resolves in writable mode |
| `SimStmtRel.thy`, `SimStmtBind.thy`, `SimStmtPlace.thy`, `SimStmtStore.thy`, `SimStmtScope.thy` | the interface for statements (section 12.3) |
| `SimPlaceUpdate.thy` | the update of a value at a place, through any path: `own_at` and `upd_at` (a node, and what its update says), `upd_gen` (the same for a new leaf value that owns blocks), `place_update_node`, `place_update_write` and `place_update_own`, `twin_walk` (two walks of one path), `target_update` and `target_update_own` (a store seen from a target of the frame) |
| `RepValOwn.thy`, `RepValTwo.thy` | a record or a fixed array with one component replaced by a value that owns blocks of its own, and with two components replaced |
| `CoreTypeAcyclic.thy`, `CorePathNorm.thy` | a type does not contain itself (`no_type_cycle`), so two paths of one type in one value are the same up to casts or neither is a prefix of the other (`same_type_paths`); the normal form of a path, with the casts that are followed by another step dropped (`norm_path`), which has the same type, value and update, and in which two paths that are apart part at two different steps after a common prefix without casts (`norm_paths_apart`) |
| `SimPlaceSwap.thy`, `SimPlaceSame.thy` | the exchange of two leaves of a node (`exchange_node`) and below a target (`exchange_target`); one leaf replaced and then a write apart (`part_update`, `target_part_update`); a target that neither write is below (`target_untouched`); two paths that differ in casts only lead to one place and one value (`same_place`, `same_path_value`) |
| `SimStmtChange.thy`, `SimStmtSwapFrame.thy` | `frame_change` and `frame_swap` (section 12.3) |
| `SimStmtLower.thy` | what does not depend on the states: the helpers of `lower_stmt` only add names (`lower_stmt_used_le`); the environment after a statement is the one that the typing gives (`lower_stmt_env`); introduction and elimination rules for the claims and for `stmt_post`; the size hypotheses of the parts |
| `SimLeak.thy` | the accounting of blocks (section 12.4) for a step that changes no old cell and for a store: `cell_card`, `mut_cell_card`, `mut_reach_card`, `unalloc_nblk`, `reach_empty_nblk`, `leak_step_grow`, `leak_step_grow_same`, `leak_store`. It is the first import of the theories that use it |
| `SimStmtList.thy` | `stmts_sim_Nil`, `stmts_sim_Cons` |
| `SimStmtDecl.thy` | the declaration of a local with the store of its first value (`decl_init_run`); `stmt_sim_VarDecl_Var` |
| `SimStmtAssign.thy` | `stmt_sim_Assign` |
| `SimStmtBlock.thy` | `stmt_sim_Block` |
| `SimStmtCtl.thy` | `stmt_res`, the conclusion `stmt_post` with the run as a parameter: its composition (`stmt_res_seq`), under `mext`, through a scope (`stmt_res_scope`) and at a `break` (`frame_scope_break`) |
| `SimStmtReturn.thy`, `SimStmtWhile.thy`, `SimStmtMatch.thy` | `stmt_sim_Return`, `stmt_sim_While`, `stmt_sim_Match` |
| `SimStmtRefAddr.thy`, `SimStmtRefFreeze.thy` | `ref_addr` and `ref_freeze`: what the address, or the tree with its indices frozen, of the lvalue of a `ref` declaration denotes, now and in every later state |
| `SimStmtBindRef.thy` | `frame_bind_ref` and `frame_bind_alias`: the relation and the invariant after `bind_ref`, and after `bind_const_local` for a `ref` to a read-only base |
| `SimRefApart.thy` | clause 8 for a new reference: the types along a path of a mutable cell (`okty_path`), `view_end`; a part of a protected value is protected (`prot_at`, `prot_at_step`, `prot_at_walk`); the root of a read-only location (`ro_root_prot`), the pointer of a base variable (`base_ptr_apart_ro`); `ref_ptr_apart_ro`, `ref_ptr_apart_rw`; the root of a frozen tree (`freeze_base_rep`, `freeze_lazy_base`) |
| `SimStmtRef.thy` | `stmt_sim_VarDecl_Ref` |
| `SimStmtSwap.thy` | `frame_swap_any`, `swap_code` (the temporary and the three moves), `stmt_sim_Swap` |
| `SimStmtCall.thy` | the claim `call_stmt_sim` (section 12.4); the result of a call as the result of a term (`call_res_expr_ok`) and its cast (`cast_result_run`, `call_res_cast`); the declaration of a local that holds the unit value, with nothing to store (`decl_unit_run`); `stmt_sim_VarDeclCall`, `stmt_sim_AssignCall` |
| `SimStmtStep.thy` | the cases in which `lower_stmt` fails (fuel 0 is in the claims; a `Ghost` flag; the six ghost forms), and `stmt_step`: the two statement claims at fuel `n` from the claims below `n`, for every statement |

How the cases go. Each case also concludes `leak_step` (section 12.4,
"The accounting of blocks", which says how); below it is mentioned where
the case has something of its own to show.

- *The statement list.* The relation and the invariant that the first
  statement leaves are the premises of the rest, for the environment that
  the generator hands on (`lower_stmt_env`, with `TE_ProofGoal` still
  `None`). The frame clause of the rest is about the write set after the
  first statement, and `stmt_post_seq` turns it into one about the write
  set before it (`ext_frame_trans` with `wr_le`; the stack list of the
  state between holds no block of the write set, because the write set's
  blocks are heap blocks). The two `leak_step`s compose
  (`leak_step_trans`). A `Return` in the first statement leaves the
  rest undone, and its conclusion is the conclusion of the list.
- *The declaration of a `var`.* The initialiser is in a value position, at
  a complete type: its value reaches no block (`value_position_reach`).
  The declaration and the store into the new variable write only new
  blocks (`decl_init_run`: `decl_local` and `init_local`, run in a state
  in which the result of a term is valid, leave the new variable in a new
  block, holding the value), so the whole is `mext`, which is `ext_frame`
  with nothing written. `frame_bind_mut` gives the relation and the
  invariant for `bind_var_local` with the frame map extended by the
  new cell: its
  region is the block of the new variable, its bound the current
  `MM_Next`, and it is mutable. The new cell is a new piece of the write
  set, in a new block and reaching nothing, which `wr_le` allows; the
  older const cells are apart from it because it is in a new block. No
  block is lost (`leak_step_grow`): the statements are `mext`, the old
  cells are untouched, and the new cell is an owner
  (`interp_VarDecl_owner`).
- *An assignment.* The statements of the right-hand side and of the
  address are `mext`; the relation and the invariant survive them with
  the same write set (`stmt_inv_mext`, `frame_wr_mext`). The lvalue
  resolves to a writable location (`lvalue_writable`) of the type of the
  right-hand side (`fr_lvalue_typed`), at the place that `lvalue_sim`
  gives, or at the block of the MiniC scalar when the lvalue is a variable
  held in one. The last statement writes there the bytes that represent
  the value (a store of the scalar, or a copy from the place of the
  right-hand side: `MS_Copy` reads before it writes, so the two may
  overlap). `frame_store` does the rest: the cell that is written, by
  `place_update_write` (it is owned; the new sub-value reaches nothing,
  so the cell reaches no more than before and still owns it); every other
  mutable cell by `mut_owned`; every const cell and every global by the
  sharing clause (`prot_write`); what the variables say by the stability
  clause; and the write is inside the piece that is written (the cell, or
  the target whose path the path extends), which gives the frame clause.
  The pieces after the store have the ranges they had and reach no more.
  These are the hypotheses of `frame_change` (below, with the swap) for a
  change of one cell, and `frame_store` is that instance of it. That the
  cell reaches no *less* is `leak_store`: the value that Core read at the
  left-hand side before the update is not allocated (L2: the equation
  gives `overwrite_error .. = None`), and then the count of the cell's
  blocks is unchanged (section 12.4).
- *The two statements with a call* (`VarDeclCall`, `AssignCall`). The
  claim `call_stmt_sim` at the lower fuel gives the state after the
  call's statements: the caller's relation and invariant for the state
  `st1` that Core's call returns, under a frame map `fm1` kept from the
  caller's, the frame clause with the caller's write set, `wr_le`, and the
  result (`call_res_ok`). Core's call puts the mode, the type arguments
  and the variables back and keeps the length of the store
  (`interp_function_call_frame`), so the size hypotheses and the
  instantiated types are those of the caller. What follows is what
  follows the term of a `var` declaration or of an assignment, from
  `(fm1, st1)`. The result of the call is the result of a term of the
  instantiated return type (`call_res_expr_ok`: the value, or the return
  buffer, loaded if the instantiated type is scalar). The optional cast
  (`cast_call_res`) is a numeric cast of the value or an array cast of
  the place (`cast_result_run`, with `cast_place_ok` of the term case); its
  statements are `mext`. Core applies the cast and checks the value in the
  caller's state before the call (`value_position`), so the value reaches
  no block (`value_position_reach`), and it is typed by type soundness
  (`call_value_typed`, `apply_cast_opt_sound`). Then, for a declaration,
  the new variable and the store of its first value (`decl_init_run`, as
  in `stmt_sim_VarDecl_Var`) and `frame_bind_mut`; for an
  assignment, `assign_store` with the left-hand side resolved by
  `lvalue_sim` in the state after the call, which is Core's order, and
  `frame_store`. The frame clause of the call and the statements after it
  compose by `ext_frame_trans` (`ext_frame_then_mext` for the part that is
  `mext`), `fm_kept` and `wr_le` by transitivity. A call that returns the
  unit type has no result (`CR_Unit`) and `call_store` gives no statement:
  the variable is declared and holds the unit value, which has no bytes
  (`decl_unit_run`); and Core's update of the left-hand side with the unit
  value puts back the value that was there (`update_value_at_path_same`),
  so the state after the call is the state after the assignment. The
  accounting is the call's `leak_step` composed with that of the
  declaration (`leak_step_grow`, the new cell an owner by
  `interp_VarDeclCall_owner`) or of the store (`leak_store`, with the
  value at the left-hand side read in the state after the call, as L2
  reads it).
- *The update along a path with array casts* (`SimPlaceUpdate.thy`).
  `path_loc` has no location for a cast that changes the category of an
  array, so the update is proved along `place_of`, one node at a time. A
  node is a value at a place that owns what it reaches and whose block it
  does not reach (`own_at`); a view (`T[]`, at a place that may be a
  temporary) is not a node: the fixed array of its data is, so that a cast
  to `T[]` and an index, or a cast to `T[]` and back, is the fixed array
  underneath. `place_update_node` goes up the path: the leaf (the bytes
  written represent the new value, which reaches no block); a field, a
  payload or an element of a fixed array (`upd_at_inplace`, by
  `path_update_sound` for the one step); the data of a descriptor
  (`upd_at_desc`); an array at another type of the same category
  (`upd_at_retype`). It is stated against a change of the memory in one
  byte range (reads apart from the range are kept, the other blocks agree,
  the block lengths are kept), of which one `mem_write` is an instance
  (`place_update_write`). Three things are particular to casts. An array
  with no elements: below it there are only casts, the place of a cast
  back to a fixed type is the descriptor of the view and not in the cell
  at all, the write has no bytes and changes nothing (`zero_update`); so
  `frame_store` treats a write of no bytes apart (`fstore_empty`) and
  asks that the write be inside the write set only when it has bytes.
  `place_of` is a relation (the descriptor of a view is any descriptor of
  the array), so the walk of the store need not pass the place that the
  frame map records for a target of a `ref` parameter: `twin_walk` says
  that two walks of one path end at one place, at two descriptors with
  one data pointer, or at two places of an array with no elements, and
  `target_update` gives the update of the target as a node at its recorded
  place from that (for a target of type `T[]`, the node is the fixed array
  of its data, whose bytes and reach are the range and the reach of the
  piece). And the value that Core finds at the target's path after the
  update can differ from the updated value in the flag of an array
  (`flag_eq`), which no part of the representation reads.
- *A swap.* Core resolves both lvalues in the state before the swap,
  reads the two values, updates the first location with the second value
  and then, in the store that results, the second location with the first
  value (`perform_swap`). The generated code binds each address to a
  pointer variable right after its statements, declares the temporary, and
  makes three moves. Everything up to and including the first move writes
  new blocks only, so it is `mext` from the start state, and a place that
  `lvalue_sim` found is still a place of its path at the end of it (the
  walk reads only blocks that existed: `lv_place_later`). What is left is
  two writes, of the bytes of the second place at the first and then of
  the bytes of the first at the second, and `frame_swap_any` gives the
  relation, the invariant and the frame clause after them. (The third
  move of an aggregate evaluates the size of the type between the two
  writes, where the relation does not hold; the size parameters are still
  held there by the stability clause, because the first write is inside
  the write set: `eval_cg_size_sizes`.)

  An exchange is not two stores. When the type holds an allocatable array
  (`swap a, b` of two `i32[*]` variables, `swap m[0], m[1]` of two such
  elements), both places hold the bytes of the second value between the
  two writes, so nothing owns the block of that value there, and
  `frame_store`, whose stored value reaches no block, does not apply. The
  proof goes from the start state to the state after both writes, with no
  relation in between. The two locations have one complete type, so
  (`genv_same_type_paths`) they are in two cells; or in one cell at paths
  of which neither is a prefix of the other, casts dropped; or in one cell
  at paths that differ in casts only.

  In the first two cases (`frame_swap`) the two leaves are apart, and the
  two writes commute (`mem_write_commute`), so each leaf can be replaced
  from the start memory, where both places were found. Every mutable cell
  and every piece of the write set gets one description after both
  writes: what it reached without the two leaves, plus what the second
  leaf reached if it holds the first, plus what the first reached if it
  holds the second. A cell or a target that holds neither leaf is
  unchanged (`own_at_write_apart`, `target_untouched`); one that holds one
  of them is updated by a value that owns blocks apart from the rest of
  it, and the other write is apart from it (`part_update`,
  `target_part_update`, by `upd_gen`: the update lemma for a new leaf that
  owns blocks `X'`, after which the node reaches what it reached, less
  what the old leaf reached, plus `X'`); one that holds both is an
  exchange inside one node (`exchange_node`): along the common prefix of
  the two normal forms by `place_update_node` in the context of two
  changed ranges, and at the node where they part by the two components
  (`exchange_parts`; elements of the data of a descriptor, or under a
  view, likewise). `frame_change` then gives the relation and the
  invariant from these descriptions; it asks that the union of what the
  mutable cells reach has not grown, and not each cell's reach, because a
  swap of two cells exchanges what they reach (`wr_le` allows the same of
  the pieces). For the same reason the accounting of a swap is about the
  union (`leak_swap`): the mutable cells are apart and own what they
  reach, so the union has as many blocks as the cells' values have arrays
  with a data block (`mut_reach_card`); Core's two updates put each of
  two values of one type where the other was, so that number is the same
  after the swap (`nblk_update`, twice); and the union after is inside
  the union before. So they are equal, and a write allocates nothing.

  In the third case (`frame_swap_same`) nothing changes. The two values
  are equal: they differ at most in the flag of an array value, which
  their one type decides (`same_path_value`), so each of Core's two
  updates puts back what was there (`update_self`). The two places are one
  place, or the type has no bytes (`same_place`): the normal forms of the
  two paths have their casts at the end, the two walks end at twin places
  (`twin_walk`), and a walk through casts only, of an array with elements,
  keeps the place of the elements in sight (the place itself at a fixed
  type, the data pointer of the descriptor otherwise), which is where a
  cast to a fixed type ends, while a walk that ends at an allocatable type
  never left the descriptor it started at. So the two writes write what
  is there.
- *A block.* The body's claim is used from the state with an empty stack
  list, in `cg_nested cg` (`stmt_inv_stack`, `stmt_inv_nested`). The Core
  exit is `leave_scope`, and a successful one is `restore_scope` and
  dropped no allocated owner (`¬ scope_leaks`), which the accounting of
  the exit uses (`leak_scope_exit`, section 12.4). Then
  `frame_scope_exit`: `scope_exit` succeeds and frees exactly the blocks
  that the body declared; the cells that survive `restore_scope` are the
  ones that existed before, with the regions they had (`fm_kept`), and
  none of them reaches a freed block (`heap_ok`, and the stack list holds
  no heap block), so their representations are those of the body's final
  state; the frame map is cut back to them (`fm_cut`). The relation of
  the *outer* environment comes from the stability clause of the entry
  state, applied to the frame clause from the entry to the state after
  the exit, and not from the body's relation, whose environment may have
  shadowed an outer variable. A `Return` passes through the exit, and the
  return region still holds the value because its block is older than the
  frame.
- *`return`.* The value of the term is a result (`term_sim`, or
  `place_sim` for `RK_Buf`). `RK_Scalar`: `MS_Return (Some e)`, and
  `ret_ok` is the scalar clause of the result. `RK_Unit`: `MS_Return
  None`. `RK_Buf`: a copy of `|rty|` bytes from the place to `ret$`, then
  `MS_Return None`; the stability clause gives the pointer, `ret_buf_ok`
  a writable region outside the footprint, so the copy keeps the relation
  and the invariant (`frame_rel_keeps`), and the frame clause admits the
  write (`ret_range`). Nothing is lost (`leak_step_keeps`): the copy
  allocates nothing and keeps the footprint.
- *`while` and `match`.* The body of a loop and the arm of a match are
  nested scopes: the claim of the list in `cg_nested cg` from the state
  with an empty stack list, then the scope exit, as in a block
  (`stmt_res_scope`). The MiniC loop body holds the statements of the
  condition as well, so its temporaries are freed at the end of each
  iteration, and on the last one by the scope exit that `MS_Break` passes
  through (`frame_scope_break`); the next iteration is `stmt_sim` at lower
  fuel for the same statement, and the frame clauses of the iterations
  compose (`stmt_res_seq`), as do their `leak_step`s. Each exit is a
  `leave_scope` in Core, and the cases hand `¬ scope_leaks` to
  `stmt_res_scope` and `arms_stmt_run`. The tag and the conditions of a match are
  those of the term form (`SimTermMatch.thy`).
- *The declaration of a `ref`.* Core and the generator each choose
  between two things, independently. Core looks at the base variable of
  the lvalue: if it can be written, the new name is bound to the address
  and the path that the lvalue resolves to (`bind_ref`, no new cell); if
  it is read-only (a const local or a global), to a new const cell that
  holds a copy of the value (`bind_const_local`). The static test
  `is_writable_lvalue` and the interpreter's test on the state agree
  (`ref_base_writable`). The generator looks at the shape of the lvalue:
  a lazy reference (`needs_lazy`, `freeze_lvalue`, `VR_Lazy`) or a pointer
  variable (`lower_addr`, `VR_Ptr`). In all four combinations the
  representation of the new variable denotes the *location of the
  lvalue*: the root of the location of the base variable, with the base's
  path followed by the path `rest` that the lvalue spells after it; and it
  does so in every state that the frame clause allows (`ref_pkg`).

  For a pointer this is `ref_addr`, by induction along the lvalue and not
  through `lvalue_sim`: the address that `lower_addr` computes is reached
  from *the* pointer `q0` of the base variable (the value of its address
  expression) by `rest`, in the final state and in every memory that
  agrees on the blocks that the statements allocated and in which `q0` is
  anchored; and it is anchored there. A step into a record, a variant or
  a fixed array is an offset; a step from a descriptor reads the
  descriptor, which is unchanged; a cast to a descriptor type gives a
  descriptor in a new block. Inside the induction the clause about the
  other memories carries `walk_anch` (`SimAnchor.thy`): the place is
  anchored at a complete type or at `T[]` with `T` complete, or it is
  frozen with the value that the walk has there, which is the case of a
  base of any other incomplete type (a read-only value with descriptors
  inside it) and of everything below it; a step of the first kind is one
  of the three `anchor_step` lemmas and a step of the second is
  `frozen_step`. An anchored base gives `walk_anch` for the value at the
  base, and `walk_anch` gives `anchored` at the end, so the statement of
  `ref_addr` speaks of `anchored` only. (`lvalue_sim` would not do: `place_of` is a
  relation at a cast to a descriptor type, so it does not link the address
  with the pointer that the base variable holds; it speaks of one state;
  and `interp_lvalue` fails on a global base.) The anchoring of `q0` comes
  from `ptrs_rel` (section 12.4), for a base that is a pointer variable
  and for one that is a buffer or a scalar. For a lazy reference it is
  `ref_freeze`: the tree denotes the location in every later state in
  which the base's representation denotes its root and the index
  variables are unchanged, and its type is the static type of the lvalue.

  Then, for a writable base, `frame_bind_ref`: the frame map changes only
  in its footprint, the new reference points into an own cell or extends
  a target (`lvalue_writable`), and no piece is added. For a read-only
  base, `frame_bind_alias`, for a pointer and a lazy reference alike: the
  new const cell is recorded as an *alias cell* (section 12.3) of the root
  of the base with the path `p0 @ rest`; alias cells have no bytes of
  their own and are skipped by the clauses about cells, so what is owed is
  `alias_ok` and the clauses about the variable. A pointer that is not
  lazy does not pass through a cast of an array with an allocatable
  dimension: the generator refuses that declaration (`CGE_RefCast`,
  section 3.5), because the pointer would not be stable (a swap of two
  allocatable arrays moves their data). Neither kind of `ref`
  declaration makes a mutable cell or changes an old one, and its
  statements are `mext`, so nothing is lost (`leak_step_grow_same`).

  The declaration also establishes clause 8 of the invariant for the new
  variable (`SimRefApart.thy`). For a lazy reference the pointer variable
  at the root of the new tree is that of the base variable, with the same
  type of the root node (`freeze_base_rep`, `freeze_lazy_base`), so the
  clause is the base variable's. For a pointer, the address is a walk
  from the pointer `q0` of the base variable with the descriptors of its
  views in new blocks (`lvalue_walk`, section 12.10; the run of the
  address is the one that `ref_addr` describes, `runs_det`). If the base
  is read-only, `q0` is protected (the base's own clause when it is a
  pointer variable; `ro_root_prot` when it is a buffer or a scalar: the
  root of a read-only location is a const cell with bytes of its own or
  a global), and a part of a protected value is protected (`prot_at`,
  `prot_at_step`, `prot_at_walk`: the bytes and the ranges of a component
  are inside those of the whole, `step_place_ranges`, and a new block is
  apart from a write set that is in the footprint). If the base can be
  written, only an address at an incomplete type owes anything. The type
  at a path of a mutable cell is complete or an array of complete
  elements (`okty_path`), so such a walk ends in array casts, and
  (`view_end`) either one of them is a cast of a fixed array, whose
  descriptor is new, or they are casts between descriptor types of one
  size and the address is `q0` itself, a view, with the base variable's
  own clause. A cast of an array with an allocatable dimension, whose
  descriptor lies inside the cell and so inside the write set, is the
  declaration that the generator refuses: `lvalue_walk` concludes
  `no_alloc_cast` (`PlaceWalk.thy`) for an lvalue without `casts_alloc`
  and a base that is not lazy.

### 12.9 The call of a function without `ref` parameters

`call_sim` (section 12.4) for a function of the module that has a body,
`call_sim_body`, from `term_sim`, `place_sim` and `stmts_sim` at the fuel
below; `call_step` (section 12.1) is its statement for every fuel. The
proof follows the generated statements: the declaration of the return
buffer or of the result variable, the arguments, the `MS_Call`, and for a
scalar result the store into the result variable.

| Theory | Content |
| --- | --- |
| `SimCallFun.thy` | the function that a call runs: `generated_body` (the `MFun` that the program has for a function with a body: its parameters `fun_params`, its return type, and its body, the lowering of the Core body in the environment `fun_cg` from the generator state that `check_fun_names` leaves), `generated_body_typed` (the body is typed in that environment in `NotGhost` mode and is ghost free), `fun_info_exec` (no function of the module is ghost, has a ghost parameter or a contract) |
| `SimCallBind.thy` | `bind_params`: the i-th parameter is a scalar variable in block `MM_Next + i` that holds its argument; older blocks, the globals and the world are unchanged (`bind_params_Some`, `bind_params_exists`, `bind_params_wf`) |
| `SimCallEnter.thy` | the generator environment after `k` parameters (`par_cg`; with all of them it is `fun_cg`), the Core state before any argument is bound (`cleared`, `callee_tyargs`), the relation for it (`frame_rel_enter0`), one by-value parameter (`frame_rel_param`) and the fold over all of them (`frame_rel_params`) |
| `SimCallEntry.thy` | a represented value is frozen, so anchored, in its own memory (`val_at_frozen`, `val_at_anchored`); `ptrs_rel` and `ptrs_apart` in the state itself (`ptrs_rel_now`, `ptrs_apart_now`); the statement invariant of a frame with no target and no mutable cell of its own (`stmt_inv_entry0`) |
| `SimCallArgs.thy` | the arguments as `lower_call` lowers them (`call_args_sim`): `place_sim` for a parameter that is passed by pointer, `term_sim` for a scalar one; every result is valid after the last statement (`arg_ok`) |
| `SimCallPure.thy` | entering: `call_enter_pure`, the relation, the statement invariant and `names_ok` between the two states that the body starts in |
| `SimCallRet.thy` | leaving: `call_leave_pure`, from `stmt_post` of the body in its `Return` branch |
| `SimCallStep.thy` | the `MS_Call`: `call_done` (what the `MS_Call` of a function without `ref` parameters has done, whatever was called; when the simulation is tight, no block that it made is live after it) and `call_done_new`, `call_run_pure` (entering, the body by `stmts_sim`, leaving; it concludes `call_done`), `callee_szok` (the size hypothesis of the body), `call_core_args` (Core's side up to the point where the callee matters) and `call_core_pure` (Core's side of a successful call of a function with a body), `ext_frame_call` (the frame clause of the whole call) |
| `SimCallClaim.thy` | what the typing of a call gives (`call_ret_well_kinded`, `call_ret_complete`, `call_result_typed`), the arguments up to the `MS_Call` (`call_mid_args`), the arguments and the call from the state after the declaration (`call_mid_ok`, and `call_mid_pure`, which concludes it), the end of the claim from `call_mid_ok` (`call_sim_tail`), `call_sim_body`, `call_step` |

*What does not depend on the callee.* The proof is split at the point
where the callee matters, so that the extern case (section 12.11) shares
the rest: Core's side up to `call_body` (`call_core_args`), the arguments
up to the `MS_Call` (`call_mid_args`), and the end of the claim
(`call_sim_tail`) are lemmas for a function with a body and for an extern
function alike. What the middle has to deliver is stated once:
`call_done` for the `MS_Call`, and `call_mid_ok` for the arguments with
the `MS_Call`, from any state after the declaration.

*Core's side* (`call_core_pure`). `funs_rel` (section 12.3) gives the
interpreter's function the body and the parameter names of the module's.
The module is ghost free, so no parameter is ghost and every argument is
evaluated in the caller's state itself (`arg_state` is the identity), the
function has no decreases-term, so that nothing is checked for one and the
body starts in the state with the arguments bound
(`interp_function_call_no_decreases_InrE`), and it has no contract, so that
`checked_call` is `call_body`. A successful
call therefore is: every argument evaluates, in the caller's state `st`, to
a value; `process_one_arg` folded over the cleared state gives the state
`stn` that the body starts in; the body runs to `Return post v`; `v` passes
`value_position` in `st`; `leave_scope st post` succeeds; and the state
returned is `restore_scope st post`. (Core also evaluates every argument as an lvalue, for the `ref`
parameters and for the aliasing check; with no `ref` parameter neither
result is used.)

*The callee's frame map* (`call_enter_pure`). It is the caller's frame map
with `FM_Fun` the callee; `FM_Base` the value of `MM_Next` at the
`MS_Call` and `FM_StoreBase` the length of the store; no target and no
kept path; the footprint `F1` with the blocks of the parameters, where `F1` is the
caller's footprint with the blocks that the arguments' statements
allocated; and one new const cell per parameter (`fm_push`), with the
`MM_Next` of the entry state as its bound. The region of a parameter's
cell is where the bytes of its value are (`param_arg_ok`): for a scalar
parameter the block of the parameter's own variable, which `bind_params`
filled with the encoded value; for any other parameter the place that the
argument's address denotes, which the parameter's variable holds
(`VR_Ptr` with the empty path). Core binds such a parameter to a copy of
the value and the generated code passes the address; with no `ref`
parameter nothing can write the place while the callee runs, so the two
agree, and the cell may lie inside a cell of the caller or in a temporary
of the call. The caller's cells stay in the frame map: the relation is
about the whole store. The return region `FM_Ret` is the return buffer if
the function returns through one and nothing otherwise, so that the range
that a `return` may write (`ret_range`) is empty for the other two return
kinds. The buffer is declared by the call's own statements before the
arguments are evaluated; it is in no block of `F1`, which is `ret_buf_ok`
for the callee.

The type of a parameter at the callee's type arguments is the type of the
argument at the caller's (`callee_ity`, from `apply_subst_compose_zip`),
and the size parameters hold the sizes of the call's type arguments under
the caller's instantiation, which `callok` of the call site bounds by
`fun_bound` of the callee: that is `sizes_rel` for the callee
(`frame_rel_enter0`). `names_ok` holds for the generator state after
`check_fun_names`: the names bound in the callee's state are its
parameters and the globals, and the globals are in `fun_used`
(`gvars_ok`). No parameter is named like a global (`check_fun_names`), so
the globals are visible in the callee as `vars_rel` asks.

*The invariant at entry* (`stmt_inv_entry0`). With no target and no
mutable cell of its own the frame's write set is empty (`wr_tags_empty`),
so the clauses about targets, pieces and kept paths say nothing, `share_ok` is about
an empty set of ranges, and every state that the frame clause allows keeps
the whole footprint: the only range that may be written is the return
buffer, which is outside it. So `aux_stable` is `aux_rel` in the entry
state carried along `keeps`, and `ptrs_rel` in the entry state is
`ptrs_rel_now`: the place of every pointer variable holds a value, and a
place that holds a value is frozen in its own memory. This is where the
third case of `anchored` (section 12.4) is used for a by-value parameter
of any type.

*The body* (`call_run_pure`). The statement-list claim at the fuel below,
for the lowering of the body in `fun_cg`, with the size hypothesis of
`callee_szok`: the callee's sizes are within its static bound (`sizes_rel`
for its type parameters, zero for every other name), so every type of the
body fits (`sizeable_fun_type_fits`) and every call site in the body
respects the bound of its callee (`sizeable_call_bound`).

*Leaving* (`call_leave_pure`). `stmt_post` of the body in its `Return`
branch (a body that ends without a `return` is an error in Core) gives the
outcome `MO_Return` with the value as the `RetKind` says (`ret_ok`), so
`check_return` succeeds; the frame clause of the body with the write set
at entry, which is empty: nothing older than the frame was written or
freed, except bytes of the return buffer. The stack list of the callee at
its end is the parameters' blocks and blocks that the body declared, all
live and distinct, so `scope_exit` succeeds and frees exactly them. Hence
every block older than the call is as it was, except the return buffer,
which is live with its length. The world of the final state is the world
of the state that Core returns (`fr_world` of the callee's relation at its
end).

*No block of the call is left* (the last conjunct of `call_done`: when
the simulation is tight, no block from `MM_Next` of the state `ms1` of
the `MS_Call` on is live after it). Such a block, if it is live after
the exit, was not on the callee's stack list, so by the body's
`leak_step` (from the entry state, in which the new blocks are the
parameters', which are on the stack list) a mutable cell reaches it at
the end of the body. A cell of the callee is an owner (the first
conjunct of `leak_step`), and Core's `leave_scope` at the end of the
body found no allocated value in it (`¬ scope_leaks st post`, which
`call_core_pure` hands on), so it reaches nothing (`mut_unalloc_reach`).
A cell of the caller holds the value it held at the entry, since the
function has no `ref` parameter (`call_core_pure` also says that the
body changed no cell of the caller), in blocks that the body did not
write; so it reaches what it reached, which are heap blocks older than
the call. Hence there is no such block. `call_done_new` turns this into
the claim's `new_on_stack ms ms2` from the state `ms` before the
arguments: a block that is live after the call and was not live in `ms`
is older than the `MS_Call`, was live in `ms1` (the return buffer is),
and so is a block of the arguments' statements, on the caller's stack
list.

*The result and the frame clause* (`call_sim_tail`). The frame clause of
the claim, `ext_frame {} {}`, is from the state before the call's
statements (`ext_frame_call`): relative to it the return buffer and the
result variable are new blocks, and the stack list grew by the blocks that
the call's statements declared, which are still live. For a function that
returns through the buffer, `ret_ok` says that the bytes of the buffer
represent the value in some memory. The value passed Core's check when
the call returned (`value_position`) and has the instantiated return type
(`call_result_typed`, from type soundness), which is complete
(`call_ret_complete`); so it reaches no block in any memory
(`unallocated_reach_empty`), the bytes represent it in the final memory
too (`rep_val_frame`), and the buffer is a place of the value in a new
block that reaches nothing: `call_res_ok`. For a scalar return type the
`MS_Call` stores the returned value in the result variable, a write to a
block that the call's statements declared. For the unit type nothing comes
back, and the typing of the value makes it `CV_Record []`.

*What the form without `ref` parameters does not need.* The caller's
statement invariant; the aliasing check of the call (it compares a `ref`
argument with another argument); the second reading of `lower_addr`
(`lvalue_sim`); and any statement about the Core state that the call
returns other than its world. The accounting needs no invariant either:
`leak_step` of the body is a conclusion of `stmts_sim`, and what it says
of the caller's cells is used only to see that they reach no block of
the call.

### 12.10 The call of a function with `ref` parameters

`call_stmt_sim` (section 12.4) for a function of the module that has a
body, `call_stmt_sim_body`, from the term, term-list, place and lvalue
claims and `stmts_sim` at the fuel below; `call_stmt_step` (section 12.1)
is its statement for every fuel. The proof has the shape of section 12.9:
the declaration of the return buffer or of the result variable, the
arguments, the entry of the callee's frame, the body by `stmts_sim` at the
lower fuel, the exit. What is new against section 12.9 is the `ref`
arguments, the callee's invariant on entry when there are targets, and
the caller's relation and invariant after the call, which section 12.9
does not need (there the caller's state is unchanged and its memory is
extended).

| Theory | Content |
| --- | --- |
| `SimCallCore.thy` | for a call with any parameters: Core's side with the `ref` arguments' locations and the outcome of the aliasing check (`call_core_any` up to the point where the callee matters, for both kinds of function; `call_core` for a function with a body; `call_args_alias_NoneD`); an lvalue that resolves and evaluates has a valid path with that value (`lvalue_value_path`); the arguments with the locations of those that are lvalues (`arg_loc`, `call_args_loc`) |
| `SimCallFrame.thy` | the relation at the entry of a function with any parameters: the fields of a frame map that the relation does not read (`frame_rel_fields`), one `ref` parameter (`frame_rel_param_ref`), what the fold keeps and makes (`parg_inv`, `pcells`), the fold of `process_one_arg` (`frame_rel_pargs`) |
| `SimCallOut.thy` | the relation, the invariant and the write set in a state that differs in blocks outside the footprint (`inv_outside`; `ptr_apart_agree`) |
| `SimCallLeave.thy` | leaving a callee's frame as the exit of a scope (`call_leave`, from `frame_scope_exit`) |
| `SimCallEnterRef.thy` | the relation, `names_ok` and the cells at the entry of a callee with any parameters, from `bind_params` and the arguments (`param_cell`, `param_arg_region`, `call_enter_rel`) |
| `SimCallGeom.thy` | the geometry of locations in a mutable cell: `inside`, `gnode`, `gnode_step`, `gnode_walk`, `children_apart`; the piece is the same at two places of one path (`twin_piece`); `loc_piece_in_cell`, `loc_pieces_apart`, `cells_pieces_apart`; `pieces_ok_targets` (a frame whose write set is its targets has `pieces_ok`) |
| `PlaceWalk.thy` | `place_ofT T`: `place_of` with the descriptor of every cast from a fixed to a descriptor type in a block of `T` (`view_step`); it implies `place_of`, and has the same structure lemmas (`place_ofT_append`, `place_ofT_snoc`, `place_ofT_mono`, `place_ofT_agree`); `no_alloc_cast` (no cast step of a path is taken at an array type with an allocatable dimension). Outside the locale |
| `SimRefWalk.thy` | the address of any lvalue as a walk from its base: `rep_base`, `walk_base` (the base: a representation that is not lazy, its pointer, its location), `base_walk` (the walk, `place_ofT` over the new blocks), `base_walk_step`; the tree of a lazy reference (`lazy_walk`; `ll_steps`, the number of steps from the root of the tree); `ref_walk` and its cases; `lvalue_walk` (for a base that is not lazy and an lvalue without `casts_alloc` it concludes `no_alloc_cast`; for a lazy base, that the type at the base is the instance of the root's type and that the lazy part of the path has `ll_steps` steps); a run has one result (`runs_det`) |
| `SimCallWalk.thy` | a walk in another memory: `reads_on`, `desc_kept`, `walk_kept_step`, `walk_kept`; the piece of a location below a descriptor is in blocks that the descriptor reaches (`read_step_below`, `below_desc`) |
| `SimCallArgWalk.thy` | the walks to the arguments of a call, in the state after all of them: `arg_walk` (the facts of `lvalue_walk`, later; `T` the blocks that the arguments' statements allocated), `arg_walk_later`, `call_args_walk` (the list of arguments once more, with the walks); the root of a lazy reference's tree has the same path in every state (`ll_at_base`); a pointer variable of a callee's environment is a parameter's own (`par_cg_lookup`, `par_cg_ptr`); where a walk ends at an incomplete type, casts of allocatable arrays allowed (`view_end2`); a location of a mutable cell is a node with a piece (`loc_piece`), a descriptor is apart from its own data (`desc_self_apart`), the ranges that a node reads are its range or in blocks that it reaches (`node_ranges`), the data of a descriptor node is readable (`gnode_desc_data`), the type after a step that is no cast is complete (`okty_path_last`) |
| `SimCallEmpty.thy` | where a place of no bytes is: no pointer variable points into a block that the frame may free (`ptr_var_out`), where a walk ends that ends with casts (`cast_end`), the place of a component and the blocks below its node (`child_block`) |
| `SimCallEnterInv.thy` | the locale `call_entry` (the hypotheses of the entry) and the callee's invariant on entry, clause by clause |
| `SimCallView.thy` | the locale `call_exit`, which extends it with what the body's `stmt_post` gives: the caller's relation and invariant in the callee's final memory (`call_view`) |
| `SimCallStmt.thy` | the accounting from the call to the callee's final state (`cv_leak`); what the `MS_Call` gives (`call_out`, for the Core state that the call returns, with `leak_step`); the call site (the locale `call_site`: what holds in the state in which the arguments have been evaluated, whatever is called; `call_args_apart`, `call_mid_site`); the `MS_Call` of a function with a body (`call_run`); the arguments and the `MS_Call` (`call_stmt_mid_ok`, and `call_mid`, which concludes it); the end of the claim (`call_finish`, `call_stmt_sim_tail`); the claim (`call_stmt_sim_body`, `call_stmt_step`) |

*Entering a frame with targets.* Section 12.9 has the frame map
and the entry of a callee without `ref` parameters. The two first steps
of the general entry are in `SimCallCore.thy`. Core's side, `call_core`:
every argument is evaluated as a writable lvalue and as a term in the
caller's state; the argument of a `ref` parameter resolved to a location;
and for two arguments one of which is a `ref`, the locations that they
resolve to in the mode that is not writable do not alias. And the
arguments, `call_args_loc`: in the state after the statements of all of
them, every result is valid as in section 12.9, and every argument that is
passed by pointer and that Core resolves as an lvalue, in either mode,
evaluates to a place of the location that it resolved to (`arg_loc`). The
two facts about one argument are the place claim and the lvalue claim
about the same statements (`runs_det`); the premise of the lvalue claim,
that the path is valid, holds because the argument was evaluated as a term
too (`lvalue_value_path`). This covers a `ref` argument and a by-value
argument that is an lvalue alike.

The relation at the entry is proved for any parameters (`call_enter_rel`,
`SimCallEnterRef.thy`, from `frame_rel_pargs`, `SimCallFrame.thy`): the
callee's frame map is the caller's with the callee's bases and return
region, the targets and the kept paths described below, and one const cell
per by-value parameter (`pcells` with `param_cell` says which value, type
and region each of these cells has); a `ref` parameter adds no cell
(`frame_rel_param_ref`). Two lemmas for the exit are proved as well. The
relation and the invariant do not read blocks outside the footprint
(`inv_outside`, `SimCallOut.thy`): this is for the return buffer, which the
callee fills, and for the store of a scalar result into the call's result
variable. And leaving the callee's frame is the exit of a scope
(`call_leave`, `SimCallLeave.thy`, by `frame_scope_exit` of section 12.8),
once the caller's relation and invariant are known for the callee's final
memory with the caller's variables.

The geometry of the locations in a mutable cell is proved
(`SimCallGeom.thy`). A walk from the bytes of an owned value of complete
type is followed node by node (`gnode`: the bytes at the place represent
the value there, which owns what it reaches; the type is complete or a
view of complete elements; at a complete type the block of the place is
not reached by the value). One step, of any kind, array casts included,
leads to a node whose piece is *inside* the piece of the node it came
from: what it reaches is reached by that node, and its range is inside
that node's range or in a block that the node reaches (`gnode_step`,
`gnode_walk`; `inside`). Two components of one node by two different
steps that are no casts are apart (`children_apart`, from
`two_parts_apart` and `elem_offset_disjoint`). So the piece of a location
`(a, p, q)` of a mutable cell is inside the piece of the cell, and its
range is in no block that it reaches (`loc_piece_in_cell`); the pieces of
two locations of one cell that do not alias are apart
(`loc_pieces_apart`: the two paths, without the casts that are followed by
another step, part at a node, `norm_paths_apart`), and so are those of
locations in two cells (`cells_pieces_apart`, by `mut_owned`). A frame
whose write set is its targets therefore has `pieces_ok`
(`pieces_ok_targets`): this is clause 3 of the callee's invariant on
entry. The lemmas are about `piece` of a tag `WT_Target a p q` for any
location, not only for a target of the frame map, and for any `frame_rel`.

The entry and the exit are two locales: `call_entry`
(`SimCallEnterInv.thy`) has the hypotheses of the entry and proves the
callee's invariant clause by clause; `call_exit` (`SimCallView.thy`)
extends it with what the body's `stmt_post` gives and proves the caller's
relation and invariant in the callee's final memory. `call_run`
(`SimCallStmt.thy`) builds both, from a call site: the locale `call_site`
has what holds in the state in which the arguments have been evaluated
(the caller's relation and invariant, the sizes, the return buffer, the
values, the locations and places of the `ref` arguments, the outcome of
the aliasing check, `arg_apart` and the walks), and `call_mid_site`
establishes it for a function with a body and for an extern function
alike. What the `MS_Call` then has to deliver is `call_out`, for the Core
state that the call returns; the arguments with the `MS_Call`, from any
state after the declaration, are `call_stmt_mid_ok`, and the end of the
claim (`call_stmt_sim_tail`, with `call_finish`) is proved from it for
both kinds of function. `call_out` includes the accounting of the
`MS_Call`, `leak_step fm st ms1 fm2 st' ms2` from the state `ms1` in
which the arguments have been evaluated (`co_leak`); the end of the
claim composes it with the arguments' statements, which are `mext`
(`leak_step_mext`, `leak_step_trans`), and, for a scalar result, with
the store into the result variable, a write outside the footprint
(`leak_step_write_out`). The entry does not ask for a body either
(`call_entry` needs the parameter names, the bound parameters and Core's
binding of the arguments), which section 12.11 uses. The rest of this
section says how the entry and the exit go.
The callee's
frame map has
`FM_Wr` the targets: for each `ref` parameter the cell and the path that
`interp_lvalue` gave and the pointer that `call_args_loc` gave, which the
parameter's variable holds. A `ref` parameter is an entry of `IS_Refs`,
and its representation is the `VR_Ptr` clause of `rep_at` as it stands.

The callee's `stmt_inv` on entry, clause by clause. `env_wr`: the callee
has no mutable local yet, and the path of each reference is the path of
its target. `targets_ok`: the target's cell is one the caller could write
(`lvalue_writable` in the caller), so it is mutable and below the new
`FM_StoreBase`; the place is in memory that existed before the call; the
path is valid because the call evaluated the argument as an rvalue too;
the type of a `ref` parameter is complete or `T[]`; two targets do not
alias because the call passed the aliasing check. `pieces_ok`: there is
no own cell, and two targets are apart by the geometry above
(`pieces_ok_targets`: two valid paths of one owned cell, neither a prefix
of the other up to casts, have disjoint places and reach disjoint blocks;
targets in two cells are apart by `mut_owned`). `share_ok`: an older const cell and a
global were apart from the caller's write set, and every target is inside
it (`ce_wr_inside`, below); a new const cell bound to an lvalue is apart
from the targets by the aliasing check and the same lemma about two
paths, as byte ranges (`ce_share_loc`; for an argument of an empty fixed
array type, which has no bytes, see "A place of no bytes" below); one
bound to a term
that is not an lvalue is in new blocks with
everything it reaches (`place_sim`). What the list of arguments hands to
the entry for this is `arg_apart` (`call_args_apart`, `SimCallStmt.thy`,
proved): the pointer passed for a by-value argument that is not scalar is
a place of a location that the argument resolves to in a mutable cell of
the caller, or is protected against the caller's write set. An argument
that is not an lvalue is in new blocks (`call_args_new`: the second
conclusion of the place claim, carried through the list). An lvalue has a
base variable; if its location is read-only (a const cell, an alias cell,
a global), the pointer of the base is protected (the sharing clause, or
clause 8 for a pointer variable and for the root of a lazy tree:
`walk_base_apart_ro`) and so is every part of it along the walk
(`prot_at_walk`, the descriptors that casts made on the way being in new
blocks); if it is in a mutable cell, the argument resolves in the mode
that is not writable (`lvalue_resolves`: an lvalue that evaluates and
whose base is a local or a reference resolves; only one whose base is a
global does not). `aux_stable`: the parameters'
variables are in new blocks, and the place of a target does not depend on
the bytes of the targets.

The two shapes of `test/cases/codegen/ViewAlias.b` that block granularity
excluded. In `f(r.n, r.a)` with `type R = {a: i32[3], n: i32}` and
`function f(ref n: i32, b: i32[])`, the one target is `(r, [n], q)` with
`q` at offset 12 of the block of `r`; its piece has the range of 4 bytes
at `q` and reaches nothing. The const cell of `b` is a descriptor in a
temporary of the caller whose data pointer points to offset 0 of the same
block: its own bytes are in another block, its `reach_ranges` is the one
range of 12 bytes at offset 0, disjoint from the piece's range, and
`frame_X` is empty, so `prot_ok` holds. (Its `cell_reach` contains the
block of `r`, which is why the comparison of blocks failed.) In `h(m[0],
m[1])` with `function h(ref x: i32[3], b: i32[])` the target is the first
row, 12 bytes at offset 0, and `b` views the second, 12 bytes at offset
12. The statement `n = 5` of `f` resolves to the target's location, the
write is inside the piece (`fstore_written`), and `prot_write` keeps the
representation of `b`: that lemma is proved, for exactly this situation.

Leaving a frame with targets. Section 12.9 has the exit of a callee
without `ref` parameters, which concludes nothing about the caller's
relation. Here the body runs by `stmts_sim`, `call_fun` frees the
callee's blocks and restores the caller's variables, and `restore_scope`
cuts the store back. The callee's relation at the end is about the whole
store, so it gives the representation, the footprint, the ownership and
the heap clause of the caller's cells in the final memory, and the freed
blocks are not reached by them for the same reason as at a scope exit
(`heap_ok`, and the callee's stack list holds no heap block). The callee's
frame clause is `ext_frame` with its write set at entry, which is the
targets; the call claim hands it to the caller for any `R` and `X` that
cover the `ref` arguments, and the caller takes its own write set. Then
the caller's stability clause gives `vars_rel`, `sizes_rel` and the places
of its own targets in the final state (`aux_stableD`), and its const cells
and the globals, which were apart from its write set, have the bytes and
the ranges they had (`rep_val_ranges_frame`), so `share_ok` holds again
with the same geometry. The caller's pieces: its own cells and the cells
of its targets are mutable cells of the callee's relation, so they are
owned and apart (`mut_owned`), and two targets in one cell are apart by
the lemma about two paths. With a caller that is itself a callee of the
same shape (a function with the parameters of `f` that passes its `ref`
on, with its view `b` live), the write set that it hands down is its
target, 4 bytes, and not the cell of `r`: this is why the frame clause of
the call claim is not stated with whole cells. `ret_ok` gives
`call_res_ok`.

*No block is lost by the call* (`cv_leak`, in the locale `call_exit`,
stated in `SimCallStmt.thy`; `call_run`). Three steps. From the state
`msE` of the call to the callee's final state in the caller's shape
(`fmv`, `str`, `msv`, below): `cv_leak`, from the body's `leak_step` and
`¬ scope_leaks st post`, which `call_core` hands on. A block that is
live when the body has returned and is not on the callee's stack list is
reached by a mutable cell then: by the body's accounting, since a block
of the entry state is a parameter's, on the stack list, or older than
the call, and then a cell of the caller reached it. That cell is not one
that the callee made (an owner in which Core found no allocated value
reaches nothing), and a parameter's cell is not mutable; so it is a cell
of the caller, which the view has as the callee left it. Then the exit
of the callee's frame, which is the exit of a scope: `leak_scope_exit`
(section 12.4) with the premises that `call_leave` gives to
`frame_scope_exit`. Then from `msE` back to `ms1`: the two differ in
the return buffer, which is live in both and outside the footprint.

What is proved of the exit (`SimCallView.thy`, in the locale `call_exit`).
The callee's final state is looked at in the caller's shape (section
12.9, `call_leave`): `msv` is the callee's final MiniC state with the
caller's variables, `str` the Core state that the call returns, and `fmv`
the callee's exit frame map cut to the caller's cells, with the caller's
bases, return region, targets and kept paths and the footprint `FM_Foot
fm` with the blocks of `FM_Foot fm'` that are newer than the call. For
these: `frame_rel` (`cv_frame_rel`), `stmt_inv` (`cv_stmt_inv`), the frame
clause from the state `msE` of the call (`cv_ext`), `fm_kept`, the heap
blocks, and `wr_le` (`cv_wr_le`, from `cv_range` and `cv_reach`). How the clauses go:

- The cells: their representation, ownership (`mut_owned`), the heap
  clause and the alias clause are those of the callee's exit relation,
  which is about the whole store, restricted to the caller's cells (the
  cells of the caller have the same type, region, bound and mutability in
  the callee's frame maps: `parg_inv` at the entry, `fm_kept` through the
  body).
- The footprint is smaller than the callee's, so what a cell reaches has
  to be shown to be in it: a mutable cell reaches heap blocks, which are
  old heap blocks of the caller or new (`cv_heap_foot`); a const cell and
  a global are protected by the caller's sharing clause in `msE`, the
  callee's frame clause is inside the caller's (`cv_up`), so they are
  frozen (`prot_frozen`), and the value that the store has for the cell
  when the callee returns is represented by the same bytes, so it reaches
  the same blocks through the same ranges (`cv_same`: the ranges are
  determined by the bytes, `reach_ranges_bytes`; no frame theorem of Core
  for a const cell is needed).
- `vars_rel`, `sizes_rel`, `ptrs_rel` and the places of the caller's
  targets: the caller's stability clause in `msE` (`cv_aux`).
  `aux_stable` for the view: a state that the view's write set allows
  from `msv` is one that the caller's allows from `msE` (`ext_frame_trans`
  with `wr_le`; the stack list of the view is the callee's, and the frame
  clause is taken with the caller's stack list under it,
  `ext_frame_restack`).
- `targets_ok` and `keep_ok`: the caller's targets and kept paths are
  kept paths of the callee, so they are valid in the store that the
  callee leaves (`cv_keep_post`, from the callee's `keep_ok`).
- `pieces_ok`: the pieces of any frame are apart, by ownership for its
  own cells and by the geometry for its targets (`pieces_ok_geom`, for the
  view's own relation and the places that the stability clause gives).
- `share_ok` and clause 8: what was protected at the call is protected in
  the view, because the write set has grown by new blocks only (`cv_prot`,
  `ptrs_apart_step`).
- `ret_buf_ok`: the caller's own return buffer is in no block that the
  callee may change.

Four facts about one owned cell and paths into it carry the argument:

- *Two paths.* Two valid paths of one owned cell, neither a prefix of the
  other up to casts, have pieces that are apart: disjoint ranges, disjoint
  reached blocks, and the range of the one in no block of the other, for
  any two types (`loc_pieces_apart`, `SimCallGeom.thy`, above). This gives
  `pieces_ok` for the callee's targets at entry (`pieces_ok_targets`) and
  for the caller's pieces at exit (`pieces_ok_geom`, `SimCallView.thy`:
  own cells and targets). The walk
  to the one reads no byte that a write inside the other's piece can
  change, which is the part of `aux_stable` that is about the places of
  the targets. Its three parts:
  - *Where the walk goes* (`lvalue_walk`, `SimRefWalk.thy`), for every
    lvalue. The address that `lower_addr` gives is reached from the
    pointer of the *base* (the base variable's representation, or for a
    lazy reference the representation at the root of its tree,
    `rep_base`; that pointer is a place of the base's own path in the
    region of its root) by the rest of the path, and the descriptor of
    every cast from a fixed to a descriptor type on the way is in a block
    that the lvalue's statements allocated (`place_ofT`, `PlaceWalk.thy`:
    `place_of` with that one fact added). `ref_addr` (section 12.8) says
    more, of fewer lvalues: for one that indexes or casts no allocatable
    array and has no lazy base, the address stays a place in every memory
    in which the base variable is anchored.
  - *What the walk reads* (`walk_kept`, `SimCallWalk.thy`). A walk from a
    node of an owned value can be taken again in another memory that
    agrees on the blocks of those view descriptors, in which the first
    place is readable, and in which every descriptor that the walk reads
    and no cast made (the first place, a field, an element) has the bytes
    it had and readable data (`desc_kept`), where the path reads on
    (`reads_on`: a path that ends in casts between descriptor types reads
    nothing more). A step into a record, a variant or a fixed array reads
    nothing, and that its place is readable follows.
  - *That a memory which the callee's frame clause allows has kept those
    descriptors* (`ce_tgt_kept`, `SimCallEnterInv.thy`). The part of the path that belongs to the base variable
    (the pointer that a `ref` of the caller holds, with the view
    descriptor that it may point to) is stable by the caller's own
    invariant (`ce_base_kept`): a state that the callee's frame clause
    allows is, with the caller's variables, one that the caller's frame
    clause allows, relative to the state of the call with the return
    buffer of the call as it is later (`ce_kept_up`, `ce_ext_up`,
    `ce_caller_aux`: the callee's write set is inside the caller's, and
    the buffer, which is not, is a block that nothing of the caller's
    reads, `inv_outside`). So the caller's `vars_rel` and `ptrs_rel` hold
    there: the base pointer is the same, it is a place of the base's
    path, and it is anchored at the base's type (for a lazy base: the
    third conjunct of `ptrs_rel`, and the path of the root of the tree is
    the same in every state, `ll_at_base`, because the lazy part of the
    path has one step per node of the tree, `ll_steps`). The rest of the
    path is `walk_kept`. Each descriptor that it reads and no cast made
    is the range of the piece of a prefix of the path, at a complete type
    `T[*]`, and is kept if it is apart from the callee's write set
    (`ce_desc_kept`), and it is (`ce_desc_apart`), with its block and the
    block of its data. It is apart from a target that does not alias the
    prefix by `loc_pieces_apart`. A target that aliases the prefix is at or
    below it up to casts (above it, it would alias the target of the walk,
    which the call's check excludes). The two paths in normal form share
    the prefix without its casts, whose place is one (`place_path_loc`),
    and the casts from there to the array keep the place: a cast to an
    allocatable array is from one (`alloc_casts_same`). The walk from
    there to the target reads the descriptor, so the target's piece is in
    blocks that the array reaches (`below_desc`, `SimCallWalk.thy`), which
    the block of a complete `T[*]` is not (the fifth fact of `gnode`), and
    does not reach the data block (`below_desc_data`: an element does not,
    by ownership, and a cast to a fixed type is the array of the
    elements).

  Two shapes that the front end accepts need more than the cells say,
  and the invariant has a clause for each (section 12.4), which the entry
  uses:
  - *A lazy reference whose base pointer variable is shadowed*, passed as
    a `ref` argument (`gaps-6c/Shadow.b`). The third conjunct of
    `ptrs_rel` says that the pointer variable at the root of the tree
    holds the same pointer, anchored, in every state that the caller's
    frame clause allows, of which the callee's are some.
  - *A view parameter passed on by value next to a `ref` argument*
    (`gaps-6c/PassView.b`). The cell of the by-value parameter in the
    callee has as its region the descriptor that the caller's pointer
    variable points to; clause 8 of the caller (`ptrs_apart`) says that
    it is apart from the caller's write set, which contains the callee's.
    The callee's own clause 8 at entry (`ce_apart`, proved): a by-value
    aggregate parameter holds the region of its const cell, which is
    protected (from the sharing clause); a `ref` parameter of a view type
    holds the descriptor of its argument, which is new, or a `T[*]` in a
    cell of the caller (apart from the data, which is the piece), or the
    view of a pointer variable of the caller (`ce_arg_view_apart`, from
    `view_end2`, `SimCallArgWalk.thy`: where a walk ends at an incomplete
    type).
- *A location is inside the write set*, for every path: the range and
  the blocks of a `ref` argument are inside the piece of the caller that
  it extends, or in a block that the piece reaches (`ce_wr_inside`,
  `SimCallEnterInv.thy`, proved; `ce_R_inside`, `ce_X_sub`). For a
  location in an own mutable cell of the caller it is
  `loc_piece_in_cell`. For one whose path extends the path `p0` of a
  target of the caller, the walk to it passes a place of `p0`, from which
  `gnode_walk` gives the claim; that place may be another one than the
  caller's pointer (two walks of one path differ in the descriptors of
  views only, `twin_walk`), and the piece is the same at both
  (`twin_piece`). The geometry is taken in the callee's own relation,
  where the caller's cells and pieces are what they were
  (`ce_piece_old`). It turns the callee's frame clause into the caller's,
  and protection in the caller into protection in the callee
  (`prot_in_inside`, `ce_prot`): this is the sharing clause for the
  caller's const cells, for the globals and for an argument that is
  protected in the caller (`ce_share_old`, `ce_share_global`,
  `ce_share_new`); the cell of a scalar parameter is a new block
  (`prot_in_blocks`). (For the frame's own statements the same notion
  is about the bytes that a store writes: `fstore_written`,
  `SimStmtStore.thy`.)
- *What a piece reaches after the call* (`cv_reach`, `SimCallView.thy`,
  proved). `wr_le` for the caller says that its pieces reach, after the
  call, only blocks that its write set reached before, or new ones. The
  callee's `stmt_post` says this of the targets (`cv_callee_X`, with
  `ce_X_sub`). A piece of the caller with a target of the callee below it
  reaches what the target's value reaches and what the bytes outside the
  target lead to, which the call did not change. The ranges are what
  they were (`cv_range`). For the blocks:
  - A block that a value reaches is the data block of a descriptor at a
    path without casts below it (`desc_at`, `reach_desc_path`: the
    definition of `reach_blocks` read along `path_loc`).
  - `cnode a kp q ty v bs v' bs'` says that the location `(a, kp)` of a
    mutable cell of the caller, `kp` without casts, has the same place
    `q` in the memory of the entry (value `v`, bytes `bs`) and in the
    memory of the exit (`v'`, `bs'`). A path without casts has one place
    (`cf_place_unique`), which is what lets a node that is reached in
    two ways be identified.
  - With no target of the callee at or above a node, the bytes that say
    where its components are (the tag of a variant, a descriptor) are
    unchanged (`cv_tag_kept`, `cv_desc_kept`, from `cv_node_kept`): a
    target that does not alias the node is apart from all of it
    (`loc_pieces_apart`, `cells_pieces_apart`), and one strictly below
    it is inside one component, after the tag or in a block that the
    node reaches (`cv_below_apart`). So a step that the exit takes is a
    step of the entry, to the same place (`step_sync`, `cv_step`), and
    so is a walk (`cv_sync`).
  - A target of the callee that is the node up to casts (`cv_at_target`):
    what a component of the node reaches at the exit is reached by the
    target (`cv_under_target`; `loc_child` gives the component of a
    location at the place of the path without casts, whatever casts the
    location's own path has), and so is the data block of the node if
    the target is the node itself or an allocatable array at the same
    place (`alloc_casts_same`). If the target is a view or a fixed array
    of the node's data, the callee cannot write the node's descriptor
    (`cv_at_apart`), and the block is the one of the entry.
  - `cv_desc` puts these together by induction along the path to the
    descriptor: the block is reached by a target of the callee at the
    exit, or by the node at the entry.
  - For an own cell of the caller this is the claim, from the cell. A
    target `(a, p, q)` of the caller has a path with casts; the node at
    `strip_casts p` is reached from the cell by a walk that the entry
    takes too (a target of the callee extends a target of the caller as
    a list, so none is strictly above it), and the piece is that node
    (an allocatable array at the same place, when the block is the data
    block of the piece itself) or its components are components of the
    node.
- *The caller's targets are valid paths after the call* (`targets_ok` of
  the caller). This is what clause 7 of the invariant, the kept paths
  (section 12.4), is for, and the statements keep it. At the entry, the
  frame map of a callee has the caller's targets and the caller's kept
  paths as its `FM_Keep`, and `keep_ok` for it holds (`ce_keep`) because a
  `ref` argument in a cell older
  than the caller's frame extends a target of the caller as a list
  (`env_wr` and what `interp_lvalue` resolves in writable mode), and two
  targets of the caller do not alias (`lvalues_alias_extend`). At the
  exit, the callee's `keep_ok` is the validity of the caller's targets
  and of the caller's kept paths in the store that Core hands back
  (`cv_targets_ok`, `cv_keep`).

And `call_res_ok` says that the returned aggregate reaches only new
blocks, which holds because the result is not allocated, at a complete
type. The same is true of the result of an extern function: `call_body`
makes the same check of it (`value_position`, R4), and the return type of
every function that is not ghost is complete
(`tyenv_fun_return_types_complete`, a clause of `tyenv_well_formed`;
`call_ret_complete` does not ask for a body), so the extern case has no
other argument for it (section 12.11).

**A place of no bytes: a by-value argument of an empty fixed array
type.** `step_place` takes a cast of a descriptor to a fixed type with no
elements by the place of the descriptor itself (section 3.4), so a `ref`
parameter of type `T[0]` whose argument is a view holds the address of a
descriptor that an outer frame built, at a complete type, in a mutable
cell. The invariant says where a pointer variable points only through
the cell (the geometry of `SimCallGeom.thy`, which gives an empty array
no range), or by clause 8, which speaks of read-only locations and of
incomplete types. When the function passes that parameter on by value
next to a `ref` argument (`gaps-6c/EmptyRef.b` in the development notes,
which the front end accepts and whose code is right), the callee has a
const cell at that address. The sharing clause asks of such a cell only
that its block is in no block of the callee's `frame_X` (`placeless`,
clause 4 of section 12.4): that the address does not lie strictly inside
a range of the write set cannot be known of it, is false of other
pointers at such a type (a `ref` to an empty array that is a field of an
own cell has its address inside the cell's range), and is not needed,
since a cell with no bytes has nothing that a write can change. The block
(`ce_arg_empty_out`, `SimCallEnterInv.thy`), by where the walk to the
argument ends (`cast_end`, `SimCallEmpty.thy`: the last casts keep the
place unless one of them makes a descriptor, and a fixed type from which
a cast leads to an empty one is empty):

- in a block that the arguments' statements allocated (a cast of a fixed
  array made a descriptor), which is newer than the footprint;
- at the pointer of the base variable of the caller: no pointer variable
  of a frame points into a block of its `frame_X` (`ptr_var_out`,
  `lazy_base_out`, from the caller's stability clause, section 12.4), and
  the callee's `frame_X` is inside the caller's (`ce_X_sub`); or at the
  cell of the base itself, whose block no target reaches (`ce_cell_live`);
- at the place of a component of a location in the cell (the last step of
  the path that is no cast). No target is at or above that location (it
  would alias the argument). A target that does not alias the location is
  apart from its piece, and the component is in the block of the piece's
  range or in a block that the piece reaches; a target that aliases it is
  strictly below it, so what it reaches, a component of the node at the
  location's path without casts reaches, and the place of a component is
  in no block that a component of its node reaches: a component inside
  the bytes of the node is in the node's block, which the node does not
  reach, and an element of a descriptor is in the data block, which no
  element reaches (`ce_child_out`, from `child_block` and `loc_child`).

The premise of `extern_rep` exempts a by-value argument of such a type
from the comparison of ranges in the same way (`region_apart`, section
6.2), and for the same reason.


### 12.11 The call of an extern function

Both call claims for a function of the module without a body:
`call_sim_extern` and `call_stmt_sim_extern`, from the term, term-list,
place and lvalue claims at the fuel below; `call_step_extern` and
`call_stmt_step_extern` (section 12.1) are their statements for every
fuel. The statement claims are not needed: `interp_function_call (Suc k)`
evaluates the arguments at fuel `k` and then applies the `ExternFunc`,
which takes no fuel. The proofs have the shape of sections 12.9 and 12.10
and share their parts that do not depend on the callee: Core's side up to
`call_body`, the declaration of the return buffer or of the result
variable, the arguments, the end of the claim. What is particular is one
step in place of "enter the frame, run the body, leave": the model runs,
the hypothesis `extern_rep` (section 6.2), which the relation has for the
function (`funs_rel`, `extern_ok`), says what it does, and the caller's
relation and invariant have to be shown in the memory that it hands back,
for the store that `apply_ref_updates` gives.

| Theory | Content |
| --- | --- |
| `SimCallFun.thy` | `generated_extern`: for a function without a body the program has an `MFun` with `MF_Extern = Some cname`, the parameters `fun_params cf info` and the return type of `ret_kind` |
| `SimCallExtern.thy` | the form without `ref` parameters: Core's side (`call_core_extern_pure`), the `MS_Call` (`call_run_extern`), the arguments with it (`call_mid_extern`), `call_sim_extern`, `call_step_extern` |
| `SimCallExtCore.thy` | Core's side for any parameters (`call_core_extern`); the locations of the `ref` arguments as `call_body` picks them (`rights_pick`) |
| `SimExtChange.thy` | the frame map with other heap blocks and a larger footprint (`aux_rel_foot`); `frame_change_heap`: the relation, the invariant and the bound on the write set after a change of mutable cells that allocates and frees heap blocks |
| `RepValLive.thy` | a block that a represented value reaches is live (`rep_val_reach_live`, `rep_val_reach_below`). Outside the locale |
| `SimLeaves.thy` | several parts of a value replaced at once: leaves (`MLeaf`, `leaf_ok`, `leaves_apart`, `node_frame`), `leaves_update`, `desc_kept`; Core's updates of the `ref` arguments in one cell as updates at leaves (`rupds`, `leaf_val`, `apply_ref_updates_cell`) |
| `SimLeafLoc.thy` | a location whose path ends in casts, seen from the node at its path without casts: `casts_shape`, `casts_update`, `rupds_root`, `desc_leaf`, `place_of_nocast_unique`, `loc_subnode`; the leaf that stands for a `ref` argument (`casts_leaf`); the piece of such a location after the node has changed (`casts_piece`); `casts_alloc` |
| `SimCallExtArgs.thy` | the typing of the state that a call returns (`call_state_typed`); the pieces of the call at a call site (`xpcs`); the locale `ext_entry` (the call site as the entry of a frame without cells); the premise of the hypothesis (`xs_args_rep`) |
| `SimCallExtRun.thy` | the locale `ext_exit` (what the hypothesis says of the memory that the model handed back): the states, the frame clause, the heap blocks, the `ref` arguments as the caller sees them; the locale `ext_root` (a node of the caller and the arguments below it: `xr_leaf`, `xr_new`); the cells (`xx_cell`), the targets (`xx_target`) and the pieces (`xx_piece`, `xx_pdisj`) after the call; `xx_after`; counting what the updates change (`desc_count`, `piece_reach_card`, `nblk_rupds`, `ref_updates_typed`, `xx_arg_card`, `xx_cell_eq`) and `xx_leak`; the `MS_Call` (`xs_call`) |
| `SimCallExtStmt.thy` | `call_run_extern_any`, `call_mid_extern_any`, `call_stmt_sim_extern`, `call_stmt_step_extern`; `call_step_all`, `call_stmt_step_all` |

*The function that is called.* `generated_extern` gives the `MFun`, and
`calls_extern` (section 12.2) runs the model that the context has for the
name on the argument values, if they have the types of the prototype. The
relation gives the model and `extern_rep` for it and for the `ExternFunc`
that the interpreter applies (`extern_ok`). The list of types that
`call_body` passes to the `ExternFunc` is `map (ity st) tys`, the type
arguments of the call under the caller's instantiation; the generated
call passes the values of `map (cg_size cg) tys`, which are the sizes of
those types (`sizes_rel` and the size premise of the claim), so this list
is the instantiation at which the hypothesis is used. Its premises about
the types (ground, well kinded, complete, without mathematical types, of
a size below `2^64`) are from the typing of the call, `frame_rel` and the
size premise. The instantiated signature under `zip (FI_TyArgs info)` of
that list is the signature of the call under the caller's instantiation
(`callee_ity`, as for a Core callee).

*The form without `ref` parameters* (`SimCallExtern.thy`). Core's side
(`call_core_extern_pure`, from `call_core_args`): with no `ref` parameter
`apply_ref_updates` has nothing to do, and the state that comes back is
the caller's with the new world. The `MS_Call` (`call_run_extern`): the
premise `args_rep` follows from what the arguments' claims give
(`arg_ok`). A by-value argument that is passed by pointer is a place in
the footprint that reaches only blocks of the footprint (`val_at`), and
the only piece of the call is the return buffer, a block outside the
footprint with no block set, so `region_apart` holds block by block and
`pieces_apart` has nothing to compare. The conclusion gives `call_done`
(section 12.9): `frame_kept` with the one range of the return buffer and
no block says that every older block is as it was except the buffer's;
`MM_Next`, `mem_wf` and the world are conclusions of the hypothesis; and
of `results_rep` only the clause about the result is used. `ext_frame {}
{}` says nothing of new blocks, so the model may allocate; when the
simulation is tight, `extern_no_leak` says that it kept none: with no
`ref` parameter `results_X` is empty, so no block from `MM_Next` on is
live in `mem'`, which is the last conjunct of `call_done`. The rest is
`call_sim_tail`.

*Core's side with `ref` parameters* (`call_core_extern`, from
`call_core_any`). The facts about the arguments are those of a function
with a body: each is evaluated as a writable lvalue and as a term in the
caller's state, a `ref` argument resolves to a location, and two
arguments one of which is a `ref` do not alias. Then, in place of the
body: `E` applied to the world, `map (ity st) tys` and the values is
defined, since the call returned, and gives `Some (w', us, v)`;
`apply_ref_updates`, on the caller's state with the world
`w'`, over the locations of the `ref` arguments in parameter order, gives
the state `st'` that the call returns; and `v` passes `value_position`.
The fold of `process_one_arg` succeeds for an extern function too; its
result is not used by Core, and the lemma hands it on because the entry
below is stated with it. That `st'` is typed with the store typing of the
caller is type soundness (`call_state_typed`), and so is the type of `v`.
The lemma also hands on `extern_fun_well_typed genv info E` (from
`state_matches_env`), which types the updates `us` at the types of the
`ref` parameters (`ref_updates_typed`); the accounting below needs them
typed one by one.

*The premise of the hypothesis at a call site* (`xs_args_rep`). The call
site (`call_site`, section 12.10) is looked at as the entry of a callee
whose frame has no cell of its own and the locations of the `ref`
arguments as its targets: the locale `call_entry` of section 12.10 does
not ask for a body, and `ext_entry` extends it with the four typing facts
of `call_site` that it lacks. `xs_call` builds it, from
`check_fun_names`, `bind_params_exists` and `call_enter`. The entry state
is used for this only (its parameter blocks have the numbers of the
blocks that the model allocates, so it says nothing of the state after
the call), and what is in blocks of the footprint is the same in it and
in the memory of the call (`xe_same`). Then the premise is the callee's
invariant on entry, read for the pieces of the call:

- the piece of the `n`-th `ref` argument (`ptr_piece` of its pointer, its
  type and its value) *is* the piece of the target of the entry for its
  location (`xe_ref`), so `pieces_apart` for the `ref` arguments is
  clause 3 of the entry's invariant (`ce_pieces`), and the return buffer,
  a block outside the footprint, is apart from them all;
- a by-value argument that is passed by pointer is protected at the entry
  as the cell of the parameter is (`ce_share_new`, with `ce_share_loc`
  for an lvalue in a mutable cell and `ce_prot` for one that was
  protected in the caller), which is `region_apart` against the pieces of
  the call;
- a `ref` argument owns what it reaches because it is a node of an owned
  cell (`gnode`), and the descriptor of a `ref` view is apart from the
  pieces by clause 8 of the entry (`ce_apart`, `ce_arg_view_apart`).

*The model runs* (`xs_call`). `extern_repD` at the world, `map (ity st)
tys`, the values, the memory of the call (well formed by the relation) and the
argument values gives the memory `mem'` and the result `r` with
`frame_kept` over the pieces of the call, `MM_Next`, `mem_wf` and
`results_rep`; `calls_extern` is the call, to the state `ms1` with the
world `w'` and the memory `mem'`. What is left is `call_out` (section
12.10) for it: the locale `ext_exit` has the hypotheses, and `xx_after`
is the proof.

*The caller's state after the model ran* (`ext_exit`, `xx_after`). As in
section 12.10 the caller's relation and invariant are first moved to the
memory of the call with the return buffer as the model left it (`xmemE`;
the buffer is outside the footprint and the write set, `inv_outside`).
From there to `mem'` the model's change is one that the caller's frame
clause allows (`xx_ef`): the ranges and blocks of the pieces of the call
are inside the caller's write set (`ce_R_inside`, `ce_X_sub`), so
`frame_kept` over the pieces gives `ext_frame` over `frame_R` and
`frame_X`. The Core state is the caller's with another store and another
world (`apply_ref_updates_store`), and the store differs only at mutable
cells, at the locations of the `ref` arguments. So this is a change of
mutable cells, and `frame_change_heap` concludes `call_out` from what
holds of each mutable cell, each protected cell and each piece
afterwards.

`frame_change_heap` (`SimExtChange.thy`) is `frame_change` of section 12.8
for a change that allocates and frees. The memory may have new blocks and
the world may differ. The new frame map is the old with the heap blocks
`H2` and the footprint `FM_Foot fm ∪ H2`, where `H2` is any set of old
heap blocks and new blocks that keeps every heap block outside the old
`frame_X`. Its hypotheses: every mutable cell is represented, owns what
it reaches, and reaches only blocks of `H2`, which are blocks that
mutable cells reached before or new ones; two mutable cells reach no
block in common; a cell that was protected has its representation, its
reach and its ranges; a piece of the write set has the range it had and
reaches blocks of `H2` that are blocks of the old `frame_X` or new; two
pieces reach no block in common; the targets and the kept paths are
valid. A block that was freed, or that nothing reaches any more, may be
left out of `H2`: `foot_ok` and `heap_ok` hold because the footprint only
grows and every reach is inside `H2`. For the call, `H2` is `xH2`: the
heap blocks that are in no piece of the call, and what the updates reach
(`xnew`). A block of a piece that no update reaches (freed, or dropped by
a model that overwrites a descriptor) leaves the heap blocks; a block
that the model allocated and no update reaches is in no set. That a
reached block is below the new `MM_Next` is `rep_val_reach_below`: the
hypothesis bounds the new blocks from below only. `extern_rep` allows a
model to drop a block or to keep one back; that it did neither is the
other hypothesis, and the accounting of the call ("No block is lost by
the model", below) does not go through `FM_Heap`.

- *A protected cell* (`xx_prot`) is frozen in every state that the frame
  clause allows (`prot_in_frozen`).
- *The targets and the kept paths* (`xx_tgt`, `xx_keep`): a `ref`
  argument in a cell older than the frame extends a target or does not
  alias it, and an update at a path keeps every path that it extends or
  does not alias valid (`apply_ref_updates_valid`).
- *A mutable cell* (`xx_cell`) and *a piece* (`xx_piece`, `xx_pdisj`):
  the rest of this section.

*A node and the arguments below it.* Several `ref` arguments may be parts
of one cell (`ext2(r.a, r.b)`), and the model has written through all of
them before the caller sees the memory again. `place_update_node` of
section 12.8 carries one changed leaf up to its node between two memories
that differ in one range, with a new leaf that reaches nothing; here
there are any number of leaves, they own blocks, and a new leaf may reach
a block that the old value of *another* leaf reached (a swap of two
arrays by an extern function). So the node is built in the new memory
from all its components at once, with no memory in between
(`leaves_update`, `SimLeaves.thy`, by induction on the paths, from
`record_all` and `fixed_array_all` of `RepValTwo.thy`):

- a *leaf* (`MLeaf`) is a path from the node without casts, the type and
  the place there, the new value, a set `ML_Old` of blocks that the old
  value reached and a set `ML_Reach` that holds what the new value
  reaches (`leaf_ok`: the new value is represented at the place in the
  new memory and owns what it reaches);
- the leaves are apart (`leaves_apart`): no path is a prefix of another,
  and the sets `ML_Reach` of two are disjoint;
- the two memories are related by `frame_kept R X`, and of `R` and `X`
  only the bytes of the leaves and the blocks of the `ML_Old` concern the
  node (`node_frame`): a byte of a range of `R` in the bytes of the node,
  or in a block that the node reaches apart from the `ML_Old`, is in the
  bytes of a leaf; no block of `X` is the node's own or one that it still
  reaches; and what the new leaves reach is apart from what it still
  reaches.

Then, in the new memory, the node is represented by the value that Core's
updates at the leaves give, one after the other (`upds`), owns what it
reaches, and reaches what it reached apart from the `ML_Old`, and the
`ML_Reach`. A descriptor `T[*]` on the way, below which every leaf is
below an element, has the bytes that it had (`desc_kept`).

*A `ref` argument as a leaf: the casts at the end of its path.* The path
of a location may end in array casts (`fill(a)` with `a: u8[*]` has the
location `(a, [cast u8[]])`), and the update that `apply_ref_updates`
writes through them keeps the sizes and the flag of the array that is
there (`casts_update`; risk 15). The leaf of an argument is therefore the
node `S` at its path *without* the casts (`strip_casts`), which is of a
complete type and has one place (`place_of_nocast_unique`), and the new
value of the leaf is what the casts make of the update (`leaf_val`). Seen
from `S`, the location at the end of a walk of casts is in one of four
positions (`casts_shape`):

1. at `S` itself, at an array type of the same kind (a fixed array with
   elements as a fixed array, an allocatable array as an allocatable
   array);
2. `S` is a fixed array and the location is a view whose data pointer is
   the place of `S` (`fill(r.buf)`: the descriptor is a temporary of the
   call);
3. `S` is an allocatable array with elements and the location is not
   allocatable: the fixed array of its data, at the data pointer, or a
   view with that data pointer, whose descriptor may be the descriptor
   of `S` itself (`fill(a)` with `a: u8[*]`: a cast between descriptor
   types keeps the place, so the pointer that is passed is the address
   of the cell) or a temporary;
4. the array has no elements, and then the place may be anything (the
   cast of an empty view to an empty fixed array stays at the
   descriptor).

`casts_leaf` turns what `results_rep` says of the argument at its pointer
into the leaf: `S` is represented in the new memory by the leaf value,
and reaches what the piece of the update reaches. Where the location is a
view (positions 2 and 3) this needs that the descriptor at the pointer
has the bytes it had, so that the new elements are where the old ones
were, with the same sizes: that is the clause of the hypothesis for a
`ref` parameter of incomplete type (risk 18), and in position 3 with the
descriptor of `S` itself it is what leaves the cell with a block that it
owns. In position 3 the leaf is the descriptor `S` with its bytes
unchanged and new elements in the data block (`desc_leaf`), and the data
block is put into `ML_Old` and `ML_Reach` both: it is reached before and
after, and it is in no piece of the call, the piece of a view being its
elements. In position 4 the update puts back the value that was there
and there is no leaf.
`rupds_root` says that Core's updates of the locations in one cell, as
`apply_ref_updates` makes them, are the updates `upds` at these leaves
(two arguments do not alias, so their paths without casts are apart).

*A root: a cell, or the node below a target* (`ext_root`, `xr_new`). The
locale fixes a mutable cell and a node `K` of it at a path without casts,
of a complete type, such that every `ref` argument in the cell is below
`K` or does not alias it. The arguments below it are leaves of `K`
(`xr_leaf`); those that do not alias it are apart from its bytes and from
what it reaches apart from the arguments' old values (`xx_apart`, by
`loc_pieces_apart` of section 12.10), which is `node_frame`; and
`leaves_update` gives `xr_new`: after the call `K` is represented by the
value that Core's store has at its path, owns what it reaches, and
reaches what it reached without the old values of the arguments below
it, and what their updates reach. For a mutable cell the root is the cell
(`xx_cell`). That the updates of two arguments reach no block in common
is the clause of the hypothesis, and that an update reaches no block that
a cell still reaches is because such a block is in no piece of the call
and is not new.

*The caller's pieces* (`xx_piece`, `xx_pdisj`). A piece of an own cell is
the cell. A target `(a, p0, q0)` of the caller has a path that may end in
casts, and an argument in its cell extends it or does not alias it; the
root is the node at `strip_casts p0` (`xx_subnode`, from `loc_subnode`),
and `casts_piece` reads the piece of the target off the node after the
call, by the four positions in the other direction (`xx_target`). The
range is the one it had: the descriptor of a view target is unchanged by
the stability clause of the caller (`ar_read` of `aux_stable`), and that
of a `T[*]` node under a view target by the last clause of `xr_new`,
since no cast makes a type allocatable (`casts_alloc`), so no argument
below it is the array itself at an allocatable type. If the node below
the target is an empty fixed array, the value there is an empty array
after the call by typing and the piece reaches nothing; the place of
such a node need not be in a block that the call leaves alone, so the
node lemma is not used for it. A piece after the call reaches blocks of
`frame_X` without the old values of the arguments below it, and the new
values of those (`xx_tag`); no argument is below two pieces
(`xx_bl_disj`), which with the clause about two updates gives that two
pieces reach no block in common.

*No block is lost by the model* (`xx_leak`, `SimCallExtRun.thy`: the
`leak_step` of `call_out`). The locale `ext_exit` has three assumptions
for it: the updates are typed (`ust`), and the two clauses of
`extern_no_leak` under `tight` for the memory that the model handed back
(`nl1`, `nl2`); `xs_call` supplies them from `extern_ok`. `xx_cell`
bounds what a mutable cell `c` reaches after the call from above: what
it reached, less what the old values of the `ref` arguments in it
reached (`xold n`), plus what their updates reach (`xnew n`).
`xx_cell_eq` makes it an equation, by counting as for an assignment
(section 12.4):

- Core's updates of the `ref` arguments in one cell are updates at paths
  that are apart, so they change `nblk` of the cell's value by the sum of
  the differences between the new values and the old (`nblk_rupds`, from
  `nblk_update`; this is where each update has to be typed, because the
  value after one update is the container of the next).
- The old value of a `ref` argument is a node of its cell (`gnode_walk`,
  section 12.10), so it owns what it reaches; the new value owns what it
  reaches by `results_rep`. So each piece is finite and has `nblk` of the
  value blocks (`piece_reach_card`, `xx_arg_card`), up to one: the piece
  of a view `T[]` leaves out the block of the data, which `nblk` counts.
  `desc_count` is that one block, a function of the type and the bytes
  of the descriptor, and the descriptor has the same bytes before and
  after the call (`results_rep`), so it cancels.
- The pieces `xold n` of the arguments in a cell are apart and inside
  what the cell reached, and the `xnew n` are apart from each other and
  from what the cell still reaches. So the right-hand side has as many
  blocks as the cell's new value, which is what the cell reaches after
  the call (`cell_card`); a finite set inside another with as many
  elements is that set.

Then the accounting. `results_X` is the union of the `xnew n`
(`xx_resX`). A block that is live in `mem'` and was not live before is
at or above the old `MM_Next` (`mem_wf`), so the first clause of the
hypothesis puts it into some `xnew n`, and the cell of that argument
reaches it. A block that a mutable cell reached before and that is live:
if it is a block of a piece of the call, the second clause puts it into
some `xnew n`; if it is not, it is in no `xold n`, and the cell that
reached it still does. The stack list is not involved: a model declares
nothing.

*The shapes.* `alloc_array(a, n)` and `free_array(a)` for a local `a`:
the piece of the call is the caller's piece of the cell; the cell is the
root and the argument the leaf at the empty path; the freed block leaves
`H2` and the new one joins it. For `r.arr` in a record the leaf is at the
path of the field, and the other fields are represented as before
because their bytes are outside the range and what they reach is outside
the blocks. For the caller's own `ref` parameter the root is the node
below the target. `fill(r.buf)`: the piece is the four bytes of `buf`
with no block (position 2), so `r.n` keeps its bytes; `fill(a)` with `a:
u8[*]`: position 3, the piece is the range of the data, the descriptor is
unchanged and the cell owns the block as before; `fill(m[0])` while a
view of `m[1]` is live: the protected cell reads the range of row 1,
which the sharing clause has disjoint from row 0, and `frame_kept` is
byte-wise. A lazy reference into an allocatable array that the call
frees or reallocates holds no pointer into the data (its tree is read
again at every use), so the stability clause is kept as for any change
inside the write set.

*What the proofs needed of the hypothesis.* Every clause of the
conclusion is used: the world; `frame_kept` over the pieces (the cells,
the protected cells, the pending temporaries of an enclosing term);
`MM_Next` and `mem_wf` (`ext_frame`); of `results_rep`, the
representation and the ownership of each update (the leaves), the bound
on what its piece reaches (`wr_le`, `heap_ok`), the unchanged descriptor
(positions 2 and 3), that two updates reach no block in common (`mut_owned`,
`pieces_ok`), and the result. Of `extern_fun_contract` the typing clause
is used for the updates (the accounting); otherwise
the typing of the returned state and of the result is type soundness of
the call, which has the contract through `state_matches_env`. Of
`extern_no_leak` both clauses are used, and only when the simulation is
tight; they are used together with `extern_rep` (the ownership of each
update, that two updates reach no block in common, and the unchanged
descriptor of a view).
