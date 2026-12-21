theory ExternRep
  imports PlaceOf RepValRanges RepValDefault CodeGenEnv
begin

(* ========================================================================== *)
(* The hypothesis on the models of extern functions: extern_rep               *)
(* (minic/DESIGN.md, section 6.2)                                             *)
(* ========================================================================== *)

(* An extern function has a Core side (an ExternFunc of the interpreter's
   state, which is given the world, the type arguments and the argument
   values, and hands back the new world, the new values of the ref
   parameters and the result, or None where the function is not defined)
   and a MiniC side (a model, MExtern, which is given the world, the memory
   and the arguments as the C function gets them). extern_rep relates the
   two. It is a hypothesis of the simulation theorem (DESIGN.md section 8),
   so nothing in this theory depends on the simulation: the notions that it
   shares with the write set of a frame (SimClaims.thy) are defined here,
   for any environment and encoding. *)


section \<open>What can be written through a pointer: a piece\<close>

(* A fixed array type with no elements. A value of it has no bytes and no
   elements; and it is the one type whose values have no place of their
   own: the cast of a view with no elements to such a type stays at the
   descriptor of the view (step_place; the data pointer of that descriptor
   is null), and that descriptor may be a temporary. *)
definition empty_array :: "CoreType \<Rightarrow> bool" where
  "empty_array ty \<longleftrightarrow> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> dims_all_fixed dims \<and> dims_count dims = 0)"

lemma empty_array_Array [simp]:
  "empty_array (CoreTy_Array elemTy dims) = (dims_all_fixed dims \<and> dims_count dims = 0)"
  unfolding empty_array_def by simp

lemma empty_array_gsz: "empty_array ty \<Longrightarrow> gsz env enc ty = 0"
  unfolding empty_array_def by auto

(* A complete type whose values have no bytes and no place of their own: the
   empty fixed arrays of complete elements. A location of such a type has no
   range that could be written (piece_range), and a protected region of such
   a type has no bytes that could be compared with a write set (region_apart):
   the address at which it is seen need not be that of a component of
   anything. *)
definition placeless :: "CoreType \<Rightarrow> bool" where
  "placeless ty \<longleftrightarrow> is_complete_type ty \<and> empty_array ty"

lemma placelessD:
  assumes "placeless ty"
  shows "is_complete_type ty" and "empty_array ty"
  using assms unfolding placeless_def by simp_all

lemma placeless_gsz: "placeless ty \<Longrightarrow> gsz env enc ty = 0"
  unfolding placeless_def by (simp add: empty_array_gsz)

(* What can be written through a pointer q of type ty that points to the
   bytes bs of the value v: a byte range, and a set of blocks. At a complete
   type: the bytes themselves, and every block that the value reaches may
   be changed in any way (they are heap blocks that the value owns: an
   assignment drops them, an extern function frees or replaces them). At an
   incomplete type T[]: not the descriptor, which is a view and is never
   written, but the data that it points to, and what the elements reach.

   A fixed array with no elements has no range: nothing is written through
   it, and its place may be the descriptor of a view (empty_array). *)
definition piece_range :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> MByte list \<Rightarrow> MPtr \<times> nat" where
  "piece_range env enc ty q bs =
     (if is_complete_type ty then (if empty_array ty then (MP_Null, 0) else (q, gsz env enc ty))
      else (case ty of
              CoreTy_Array elemTy dims \<Rightarrow>
                (case (desc_ptr enc bs, desc_sizes enc (length dims) bs) of
                   (Some p, Some sizes) \<Rightarrow> (p, gsz env enc elemTy * sizes_count sizes)
                 | _ \<Rightarrow> (MP_Null, 0))
            | _ \<Rightarrow> (MP_Null, 0)))"

definition piece_reach :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> nat set" where
  "piece_reach env enc mem ty v bs =
     (if is_complete_type ty then reach_blocks env enc mem ty v bs
      else reach_blocks env enc mem ty v bs
           - (case desc_ptr enc bs of Some (MP_Addr blk off) \<Rightarrow> {blk} | _ \<Rightarrow> {}))"

(* A piece: a byte range and a set of blocks. Pieces are apart when two of
   them have disjoint ranges and disjoint blocks, and the range of none is
   in a block of any (its own included). *)
type_synonym Piece = "(MPtr \<times> nat) \<times> nat set"

definition pieces_R :: "Piece list \<Rightarrow> (MPtr \<times> nat) set" where
  "pieces_R pcs = fst ` set pcs"

definition pieces_X :: "Piece list \<Rightarrow> nat set" where
  "pieces_X pcs = \<Union> (snd ` set pcs)"

definition pieces_apart :: "Piece list \<Rightarrow> bool" where
  "pieces_apart pcs \<longleftrightarrow>
     (\<forall>k < length pcs. \<not> ptr_in (pieces_X pcs) (fst (fst (pcs ! k))))
     \<and> (\<forall>k < length pcs. \<forall>l < length pcs. k \<noteq> l \<longrightarrow>
          ptr_regions_disjoint (fst (pcs ! k)) (fst (pcs ! l)) \<and> snd (pcs ! k) \<inter> snd (pcs ! l) = {})"

(* The piece of a pointer p to a value v of type ty. *)
definition ptr_piece :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MPtr \<Rightarrow> Piece" where
  "ptr_piece env enc mem ty v p =
     (case mem_read mem p (gsz env enc ty) of
        Some bs \<Rightarrow> (piece_range env enc ty p bs, piece_reach env enc mem ty v bs)
      | None \<Rightarrow> ((MP_Null, 0), {}))"


section \<open>What is only read: protection from a write set\<close>

(* The byte ranges that the representation of the value in a region reads
   outside the region (reach_ranges: for a descriptor, the data that it
   points to, and what the elements read in turn). *)
definition region_ranges :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> Region \<Rightarrow> (MPtr \<times> nat) set" where
  "region_ranges env enc mem ty v r =
     (case region_bytes env enc mem ty r of
        Some bs \<Rightarrow> reach_ranges env enc mem ty v bs
      | None \<Rightarrow> {})"

(* The value v of type ty in the region r is apart from the write set (R,
   X): its bytes, and the byte ranges that its representation reads, are
   disjoint from every range of R; it is in no block of X and reaches none.
   The ranges are compared as bytes, not as blocks: a view of one part of a
   block may be read while another part of the same block is written.

   A region of an empty fixed array type (placeless) has no bytes, and
   nothing is asked of where its address lies among the ranges:
   ptr_regions_disjoint is strict for a range of no bytes (one that lies
   strictly inside another range is not disjoint from it), and no write can
   change such a value. Its block is in no block of X, as for every region:
   that is what keeps the address valid. *)
definition region_apart :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> (MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> MMem
                       \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> Region \<Rightarrow> bool" where
  "region_apart env enc R X mem ty v r \<longleftrightarrow>
     (\<forall>rg \<in> R.
         (placeless ty \<or> ptr_regions_disjoint (region_ptr r, gsz env enc ty) rg)
         \<and> (\<forall>rg' \<in> region_ranges env enc mem ty v r. ptr_regions_disjoint rg' rg))
     \<and> fst r \<notin> X
     \<and> cell_reach env enc mem ty v r \<inter> X = {}"


section \<open>What a call leaves alone\<close>

(* The memory mem' after a statement or a call, against the memory mem
   before it, for the byte ranges R that may have been written and the
   blocks X that may have been changed in any way, freed included: every
   other block that was live is live with the same length and the same
   bytes outside the ranges, and a dead block stays dead. New blocks may
   appear. *)
definition frame_kept :: "(MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> MMem \<Rightarrow> MMem \<Rightarrow> bool" where
  "frame_kept R X mem mem' \<longleftrightarrow>
     (\<forall>b data. fmlookup (MM_Blocks mem) b = Some data \<longrightarrow> b \<notin> X \<longrightarrow>
        (\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
           \<and> (\<forall>k < length data.
                 (\<forall>(p, n) \<in> R. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                 \<longrightarrow> data' ! k = data ! k)))
     \<and> (\<forall>b < MM_Next mem. fmlookup (MM_Blocks mem) b = None \<longrightarrow> fmlookup (MM_Blocks mem') b = None)"


section \<open>The arguments of a call\<close>

(* The instantiated parameter and return types of a call of f at tys. *)
definition inst_param_types :: "FunInfo \<Rightarrow> CoreType list \<Rightarrow> (CoreType \<times> VarOrRef) list" where
  "inst_param_types info tys =
    map (\<lambda>(ty, vor, _). (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) ty, vor)) (FI_TmArgs info)"

definition inst_ret_type :: "FunInfo \<Rightarrow> CoreType list \<Rightarrow> CoreType" where
  "inst_ret_type info tys = apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)"

(* The ref parameters, by their positions. The Core function hands back one
   new value for each, in this order (call_body, extern_fun_well_typed). *)
definition ref_params :: "FunInfo \<Rightarrow> nat list" where
  "ref_params info = filter (\<lambda>i. fst (snd (FI_TmArgs info ! i)) = Ref) [0..<length (FI_TmArgs info)]"

definition arg_ptr :: "MVal \<Rightarrow> MPtr" where
  "arg_ptr a = (case a of MV_Ptr p \<Rightarrow> p | _ \<Rightarrow> MP_Null)"

lemma arg_ptr_Ptr [simp]: "arg_ptr (MV_Ptr p) = p"
  by (simp add: arg_ptr_def)

(* The k-th ref parameter of a call: its instantiated type, its Core
   argument and the pointer that is passed for it. *)
definition ref_ty :: "FunInfo \<Rightarrow> CoreType list \<Rightarrow> nat \<Rightarrow> CoreType" where
  "ref_ty info tys k = fst (inst_param_types info tys ! (ref_params info ! k))"

definition ref_val :: "FunInfo \<Rightarrow> CoreValue list \<Rightarrow> nat \<Rightarrow> CoreValue" where
  "ref_val info vs k = vs ! (ref_params info ! k)"

definition ref_ptr :: "FunInfo \<Rightarrow> MVal list \<Rightarrow> nat \<Rightarrow> MPtr" where
  "ref_ptr info argVals k = arg_ptr (argVals ! (ref_params info ! k))"

(* What a call may write: the return buffer (a range, and no block), and
   the piece of every ref argument. For the caller these are pieces of its
   own write set, or parts of them. *)
definition call_pieces :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> FunInfo \<Rightarrow> CoreType list \<Rightarrow> CoreValue list
                           \<Rightarrow> MMem \<Rightarrow> MVal list \<Rightarrow> MVal list \<Rightarrow> Piece list" where
  "call_pieces env enc info tys vs mem retArgs argVals =
     map (\<lambda>a. ((arg_ptr a, gsz env enc (inst_ret_type info tys)), {})) retArgs
     @ map (\<lambda>k. ptr_piece env enc mem (ref_ty info tys k) (ref_val info vs k) (ref_ptr info argVals k))
           [0..<length (ref_params info)]"

(* One argument, for the parameter with the declared type pty and the
   instantiated type ty, against the write set (R, X) of the call. Whether
   it is passed as a scalar or as a pointer is decided by the declared type,
   as the C prototype is (param_by_ptr: a ref, and any type that is not a
   scalar, a type variable included).

   - A scalar by-value argument is its MiniC value.
   - Any other by-value argument is a pointer to bytes that represent the
     value. The function only reads them, and what it reads is apart from
     what the call may write (region_apart).
   - A ref argument is a pointer to bytes that represent the value, which
     owns the blocks that it reaches. If the type is incomplete (a view
     T[]) the function writes the elements and not the descriptor, and the
     descriptor is apart from what the call may write. *)
definition arg_rep :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> (nat \<Rightarrow> MPtr) \<Rightarrow> (MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> MMem
                       \<Rightarrow> CoreType \<Rightarrow> VarOrRef \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MVal \<Rightarrow> bool" where
  "arg_rep env enc hmap R X mem pty vor ty v a \<longleftrightarrow>
     (if \<not> param_by_ptr pty vor then scalar_val hmap v = Some a
      else (\<exists>b off bs. a = MV_Ptr (MP_Addr b off)
              \<and> mem_read mem (MP_Addr b off) (gsz env enc ty) = Some bs
              \<and> rep_val env enc hmap mem ty v bs
              \<and> (if vor = Ref
                  then val_owned env enc mem ty v bs
                       \<and> (\<not> is_complete_type ty \<longrightarrow>
                            (\<forall>rg \<in> R. ptr_regions_disjoint (MP_Addr b off, gsz env enc ty) rg) \<and> b \<notin> X)
                  else region_apart env enc R X mem ty v (b, off))))"

(* The arguments of a call as the C function gets them (DESIGN.md section
   3.4): retArgs is the pointer to the return buffer if the declared return
   type is neither a scalar nor the unit type (ret_kind), and argVals the
   arguments. (Between the two the function gets the sizes of the type
   arguments: extern_rep.) The pieces of the call are apart. *)
definition args_rep :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> (nat \<Rightarrow> MPtr) \<Rightarrow> FunInfo \<Rightarrow> CoreType list \<Rightarrow> CoreValue list
                        \<Rightarrow> MMem \<Rightarrow> MVal list \<Rightarrow> MVal list \<Rightarrow> bool" where
  "args_rep env enc hmap info tys vs mem retArgs argVals \<longleftrightarrow>
     (let pcs = call_pieces env enc info tys vs mem retArgs argVals
      in length vs = length (FI_TmArgs info) \<and> length argVals = length (FI_TmArgs info)
         \<and> (case ret_kind (FI_ReturnType info) of
              RK_Buf \<Rightarrow> (\<exists>p. retArgs = [MV_Ptr p] \<and> ptr_range_ok mem p (gsz env enc (inst_ret_type info tys)))
            | _ \<Rightarrow> retArgs = [])
         \<and> (\<forall>i < length (FI_TmArgs info).
              arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem
                (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))
                (fst (inst_param_types info tys ! i)) (vs ! i) (argVals ! i))
         \<and> pieces_apart pcs)"


section \<open>The results of a call\<close>

(* The results in the memory mem' that the model hands back.

   - The pointer of the k-th ref parameter points to bytes that represent
     the k-th new value, which owns the blocks that it reaches. The blocks
     of its piece are blocks of the pieces of the call (of any ref
     argument: a function may move a block from one ref parameter to
     another, as a swap of two T[*] arrays does), or new. For a ref
     parameter of an incomplete type the descriptor has the bytes that it
     had: the caller may own it as a T[*] cell (DESIGN.md, risk 18).
   - The new values of two ref parameters reach no block in common.
   - The result is the returned scalar, or it is represented in the return
     buffer, or (unit type) nothing is returned. *)
definition results_rep :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> (nat \<Rightarrow> MPtr) \<Rightarrow> FunInfo \<Rightarrow> CoreType list \<Rightarrow> CoreValue list
                           \<Rightarrow> MMem \<Rightarrow> MMem \<Rightarrow> MVal list \<Rightarrow> MVal list
                           \<Rightarrow> CoreValue list \<Rightarrow> CoreValue \<Rightarrow> MVal option \<Rightarrow> bool" where
  "results_rep env enc hmap info tys vs mem mem' retArgs argVals refUpds ret r \<longleftrightarrow>
     length refUpds = length (ref_params info)
     \<and> (\<forall>k < length (ref_params info).
          \<exists>bs. mem_read mem' (ref_ptr info argVals k) (gsz env enc (ref_ty info tys k)) = Some bs
             \<and> rep_val env enc hmap mem' (ref_ty info tys k) (refUpds ! k) bs
             \<and> val_owned env enc mem' (ref_ty info tys k) (refUpds ! k) bs
             \<and> piece_reach env enc mem' (ref_ty info tys k) (refUpds ! k) bs
                 \<subseteq> pieces_X (call_pieces env enc info tys vs mem retArgs argVals) \<union> {MM_Next mem ..}
             \<and> (\<not> is_complete_type (ref_ty info tys k) \<longrightarrow>
                  mem_read mem (ref_ptr info argVals k) (gsz env enc (ref_ty info tys k)) = Some bs))
     \<and> (\<forall>k < length (ref_params info). \<forall>l < length (ref_params info). k \<noteq> l \<longrightarrow>
          snd (ptr_piece env enc mem' (ref_ty info tys k) (refUpds ! k) (ref_ptr info argVals k))
          \<inter> snd (ptr_piece env enc mem' (ref_ty info tys l) (refUpds ! l) (ref_ptr info argVals l)) = {})
     \<and> (case ret_kind (FI_ReturnType info) of
          RK_Scalar cty \<Rightarrow> (\<exists>mv. r = Some mv \<and> scalar_val hmap ret = Some mv)
        | RK_Unit \<Rightarrow> r = None
        | RK_Buf \<Rightarrow> r = None
            \<and> (\<exists>p bs. retArgs = [MV_Ptr p] \<and> mem_read mem' p (gsz env enc (inst_ret_type info tys)) = Some bs
                  \<and> rep_val env enc hmap mem' (inst_ret_type info tys) ret bs))"


section \<open>The hypothesis\<close>

(* extern_rep env enc hmap info E M: the model M does what the Core
   function E does, for a function with the signature info.

   For every world, every instantiation tys of the type parameters at
   closed, complete types that have a representation and a size below
   2^64, all Core values vs of the instantiated parameter types, every well
   formed memory and all MiniC arguments that represent the values in it
   (args_rep): if E is defined at the world, tys and vs, then the model,
   given the world, the memory and the arguments (the return buffer, the
   sizes of the type arguments, the arguments), returns the world that E
   returns, and a memory mem' such that

   - outside the ranges and the blocks of the pieces of the call (the
     return buffer, and for each ref argument its bytes and the blocks that
     it reaches, or for a view its elements and what they reach) every
     block of the old memory is as it was (frame_kept);
   - no block number is reused, and mem' is well formed;
   - the results are represented (results_rep).

   Where E is not defined (None), nothing is asked of the model.

   hmap gives the pointers of extern handles; it is the same for every
   function (DESIGN.md, risk 14). *)
definition extern_rep :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> (nat \<Rightarrow> MPtr) \<Rightarrow> FunInfo \<Rightarrow> 'w ExternFunc \<Rightarrow> 'w MExtern \<Rightarrow> bool" where
  "extern_rep env enc hmap info E M \<longleftrightarrow>
    (\<forall>w tys vs mem retArgs argVals.
       length tys = length (FI_TyArgs info)
       \<longrightarrow> (\<forall>ty \<in> set tys. type_tyvars ty = {} \<and> is_well_kinded env ty \<and> is_complete_type ty \<and> math_free ty
                            \<and> gsz env enc ty < u64_max)
       \<longrightarrow> list_all2 (value_has_type env) vs (map fst (inst_param_types info tys))
       \<longrightarrow> mem_wf mem
       \<longrightarrow> args_rep env enc hmap info tys vs mem retArgs argVals
       \<longrightarrow> (\<forall>w' refUpds ret. E w tys vs = Some (w', refUpds, ret) \<longrightarrow>
              (\<exists>mem' r. M w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
                          = Some (w', mem', r)
                 \<and> frame_kept (pieces_R (call_pieces env enc info tys vs mem retArgs argVals))
                              (pieces_X (call_pieces env enc info tys vs mem retArgs argVals)) mem mem'
                 \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
                 \<and> results_rep env enc hmap info tys vs mem mem' retArgs argVals refUpds ret r)))"

(* The hypothesis, taken apart. *)
lemma extern_repD:
  assumes "extern_rep env enc hmap info E M"
    and "length tys = length (FI_TyArgs info)"
    and "\<forall>ty \<in> set tys. type_tyvars ty = {} \<and> is_well_kinded env ty \<and> is_complete_type ty \<and> math_free ty
                         \<and> gsz env enc ty < u64_max"
    and "list_all2 (value_has_type env) vs (map fst (inst_param_types info tys))"
    and "mem_wf mem"
    and "args_rep env enc hmap info tys vs mem retArgs argVals"
    and "E w tys vs = Some (w', refUpds, ret)"
  obtains mem' r where
    "M w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals) = Some (w', mem', r)"
    and "frame_kept (pieces_R (call_pieces env enc info tys vs mem retArgs argVals))
                    (pieces_X (call_pieces env enc info tys vs mem retArgs argVals)) mem mem'"
    and "MM_Next mem \<le> MM_Next mem'" and "mem_wf mem'"
    and "results_rep env enc hmap info tys vs mem mem' retArgs argVals refUpds ret r"
proof -
  from assms(1)[unfolded extern_rep_def, rule_format, OF assms(2) _ assms(4,5,6,7)] assms(3)
  show thesis using that by auto
qed


section \<open>A function that does not leak\<close>

(* The blocks that the new values of the ref parameters reach in the memory
   mem' that the model hands back: the block sets of their pieces there
   (what the value reaches at a complete type, what the elements reach at
   an incomplete one). *)
definition results_X :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> FunInfo \<Rightarrow> CoreType list \<Rightarrow> MMem \<Rightarrow> MVal list
                         \<Rightarrow> CoreValue list \<Rightarrow> nat set" where
  "results_X env enc info tys mem' argVals refUpds =
     (\<Union>k < length (ref_params info).
        snd (ptr_piece env enc mem' (ref_ty info tys k) (refUpds ! k) (ref_ptr info argVals k)))"

(* extern_no_leak env enc hmap info E M: the model M loses no block, for a
   function with the signature info and the Core function E. It is a
   hypothesis of the theorems about leaks (codegen_no_leak), beside
   extern_rep.

   Under the premises of extern_rep, at a call at which E is defined and
   the model returns a memory mem':

   - nothing is allocated and kept back: every block that did not exist
     before the call (from MM_Next mem on) and is live in mem' is reached by
     the new value of a ref parameter;
   - nothing is dropped: every block that the old value of a ref argument
     reached (a block of a piece of the call) and that is live in mem' is
     reached by the new value of a ref parameter.

   So what the function allocated it handed back or freed, and what it was
   given and did not hand back it freed. The result is not mentioned: Core
   checks that it is not allocated, so it reaches no block. *)
definition extern_no_leak :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> (nat \<Rightarrow> MPtr) \<Rightarrow> FunInfo \<Rightarrow> 'w ExternFunc \<Rightarrow> 'w MExtern
                              \<Rightarrow> bool" where
  "extern_no_leak env enc hmap info E M \<longleftrightarrow>
    (\<forall>w tys vs mem retArgs argVals.
       length tys = length (FI_TyArgs info)
       \<longrightarrow> (\<forall>ty \<in> set tys. type_tyvars ty = {} \<and> is_well_kinded env ty \<and> is_complete_type ty \<and> math_free ty
                            \<and> gsz env enc ty < u64_max)
       \<longrightarrow> list_all2 (value_has_type env) vs (map fst (inst_param_types info tys))
       \<longrightarrow> mem_wf mem
       \<longrightarrow> args_rep env enc hmap info tys vs mem retArgs argVals
       \<longrightarrow> (\<forall>w' refUpds ret w'' mem' r.
              E w tys vs = Some (w', refUpds, ret)
              \<longrightarrow> M w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals) = Some (w'', mem', r)
              \<longrightarrow> (\<forall>b. MM_Next mem \<le> b \<longrightarrow> b \<in> live_blocks mem'
                        \<longrightarrow> b \<in> results_X env enc info tys mem' argVals refUpds)
                \<and> (\<forall>b \<in> pieces_X (call_pieces env enc info tys vs mem retArgs argVals).
                        b \<in> live_blocks mem' \<longrightarrow> b \<in> results_X env enc info tys mem' argVals refUpds)))"

(* The hypothesis, taken apart. *)
lemma extern_no_leakD:
  assumes "extern_no_leak env enc hmap info E M"
    and "length tys = length (FI_TyArgs info)"
    and "\<forall>ty \<in> set tys. type_tyvars ty = {} \<and> is_well_kinded env ty \<and> is_complete_type ty \<and> math_free ty
                         \<and> gsz env enc ty < u64_max"
    and "list_all2 (value_has_type env) vs (map fst (inst_param_types info tys))"
    and "mem_wf mem"
    and "args_rep env enc hmap info tys vs mem retArgs argVals"
    and "E w tys vs = Some (w', refUpds, ret)"
    and "M w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals) = Some (w'', mem', r)"
  shows "\<And>b. MM_Next mem \<le> b \<Longrightarrow> b \<in> live_blocks mem'
              \<Longrightarrow> b \<in> results_X env enc info tys mem' argVals refUpds"
    and "\<And>b. b \<in> pieces_X (call_pieces env enc info tys vs mem retArgs argVals) \<Longrightarrow> b \<in> live_blocks mem'
              \<Longrightarrow> b \<in> results_X env enc info tys mem' argVals refUpds"
proof -
  note H = assms(1)[unfolded extern_no_leak_def, rule_format, OF assms(2) _ assms(4,5,6,7,8)]
  show "\<And>b. MM_Next mem \<le> b \<Longrightarrow> b \<in> live_blocks mem'
              \<Longrightarrow> b \<in> results_X env enc info tys mem' argVals refUpds"
    using H assms(3) by blast
  show "\<And>b. b \<in> pieces_X (call_pieces env enc info tys vs mem retArgs argVals) \<Longrightarrow> b \<in> live_blocks mem'
              \<Longrightarrow> b \<in> results_X env enc info tys mem' argVals refUpds"
    using H assms(3) by blast
qed

(* A model that allocates nothing and frees nothing, of a function whose
   ref arguments reach no block (their types hold no allocatable array),
   does not leak. *)
lemma extern_no_leak_same_blocksI:
  assumes same: "\<And>w mem args w'' mem' r. M w mem args = Some (w'', mem', r) \<Longrightarrow> live_blocks mem' = live_blocks mem"
    and noX: "\<And>tys vs mem retArgs argVals.
                length tys = length (FI_TyArgs info) \<Longrightarrow>
                list_all2 (value_has_type env) vs (map fst (inst_param_types info tys)) \<Longrightarrow>
                args_rep env enc hmap info tys vs mem retArgs argVals \<Longrightarrow>
                pieces_X (call_pieces env enc info tys vs mem retArgs argVals) = {}"
  shows "extern_no_leak env enc hmap info E M"
  unfolding extern_no_leak_def
proof (intro allI impI conjI ballI)
  fix w tys vs mem retArgs argVals w' refUpds ret w'' mem' r b
  assume wf: "mem_wf mem"
    and M: "M w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals) = Some (w'', mem', r)"
    and nb: "MM_Next mem \<le> b" and lv: "b \<in> live_blocks mem'"
  from lv same[OF M] have "b \<in> live_blocks mem" by simp
  with mem_wf_live[OF wf] nb show "b \<in> results_X env enc info tys mem' argVals refUpds" by fastforce
next
  fix w tys vs mem retArgs argVals w' refUpds ret w'' mem' r b
  assume "length tys = length (FI_TyArgs info)"
    and "list_all2 (value_has_type env) vs (map fst (inst_param_types info tys))"
    and "args_rep env enc hmap info tys vs mem retArgs argVals"
    and "b \<in> pieces_X (call_pieces env enc info tys vs mem retArgs argVals)"
  with noX show "b \<in> results_X env enc info tys mem' argVals refUpds" by blast
qed

(* With no ref parameter the call has no piece but the return buffer. *)
lemma ref_params_Var:
  assumes "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
  shows "ref_params info = []"
  using assms unfolding ref_params_def by (auto simp: filter_empty_conv list_all_iff split_beta)

end
