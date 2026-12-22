theory SimRel
  imports PlaceOf RepValUnalloc SimCoreFacts SimOps ExternRep
begin

(* ========================================================================== *)
(* The simulation proof: the per-frame relation                               *)
(* (minic/DESIGN.md, section 12.3)                                            *)
(* ========================================================================== *)

(* Stage 6 proves that the generated MiniC program does what the Core
   interpreter does (codegen_correct, DESIGN.md section 8). This theory
   defines the relation between a Core state and a MiniC state on which
   that proof rests, for the frame of the function that is being executed,
   and proves the lemmas through which the proof uses it.

   The relation frame_rel cg fm st ms is over the generator's environment cg
   (which says how every Core variable in scope is represented) and a frame
   map fm, which holds what neither state records: the type and the region
   of every cell of the Core store, the regions of the globals, the
   footprint, and the name of the running function.

   What the relation says, clause by clause, is in the comment above
   frame_rel. Three points decide its shape:

    - The result of a term often lives in a temporary that no Core cell
      corresponds to, and has to stay valid while later statements run. So
      the relation has a footprint (FM_Foot): the blocks it reads. A result
      is described at the state after its statements together with the set
      of blocks it depends on, and stays valid in every later state that
      keeps those blocks (keeps, MiniCExec.thy).

    - A const cell (the variable of a Let, a by-value parameter, a ref to a
      read-only base) holds a copy in Core and is a pointer to the original
      in MiniC. The relation therefore asks nothing about how the regions
      of const cells lie: they may overlap anything. Only the cells that
      can be written (FM_Mut) own their bytes and their heap blocks.

    - The relation does not read MS_Stack, so it holds inside a nested MiniC
      scope as it does outside. *)


section \<open>Names\<close>

(* Every name bound in the MiniC state is among the names the generator has
   in use, so that a fresh name of the generator is fresh in the state. *)
definition names_ok :: "'w MState \<Rightarrow> CGState \<Rightarrow> bool" where
  "names_ok ms s \<longleftrightarrow> (\<forall>x. MiniCSemantics.lookup_var ms x \<noteq> None \<longrightarrow> x |\<in>| CS_Used s)"

lemma names_ok_fresh:
  "names_ok ms s \<Longrightarrow> x |\<notin>| CS_Used s \<Longrightarrow> MiniCSemantics.lookup_var ms x = None"
  unfolding names_ok_def by blast

lemma names_ok_used_le: "names_ok ms s \<Longrightarrow> used_le s s' \<Longrightarrow> names_ok ms s'"
  unfolding names_ok_def used_le_def by (meson fsubsetD)

lemma names_ok_cong:
  "names_ok ms s \<Longrightarrow> MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms \<Longrightarrow> names_ok ms' s"
  unfolding names_ok_def by simp

lemma names_ok_declare:
  assumes "names_ok ms s" and "CS_Used s' = finsert x (CS_Used s)"
  shows "names_ok (declare_var ms x mk k) s'"
  using assms unfolding names_ok_def by (auto simp: lookup_var_declare)

(* Leaving a scope puts the outer bindings back. *)
lemma names_ok_vars_le:
  assumes "names_ok ms' s'" and "vars_le ms ms'"
  shows "names_ok ms s'"
  using assms unfolding names_ok_def vars_le_def by (metis not_Some_eq)


section \<open>Core locations\<close>

(* Where a Core variable lives: a cell of the store with a path into its
   value (the empty path for a local, the path of the reference for a ref),
   or a global constant. The order of the lookups is that of the CoreTm_Var
   equation of interp_term. *)
datatype CLoc = CL_Cell nat "LValuePath list" | CL_Global string

definition var_loc :: "'w InterpState \<Rightarrow> string \<Rightarrow> CLoc option" where
  "var_loc st x =
    (case fmlookup (IS_Locals st) x of
       Some a \<Rightarrow> Some (CL_Cell a [])
     | None \<Rightarrow>
        (case fmlookup (IS_Refs st) x of
           Some (a, path) \<Rightarrow> Some (CL_Cell a path)
         | None \<Rightarrow>
            (case fmlookup (IS_Globals st) x of
               Some v \<Rightarrow> Some (CL_Global x)
             | None \<Rightarrow> None)))"

(* The value at a location. *)
fun loc_value :: "'w InterpState \<Rightarrow> CLoc \<Rightarrow> InterpError + CoreValue" where
  "loc_value st (CL_Cell a path) = get_value_at_path (IS_Store st ! a) path"
| "loc_value st (CL_Global g) = (case fmlookup (IS_Globals st) g of Some v \<Rightarrow> Inr v | None \<Rightarrow> Inl TypeError)"

lemma interp_term_Var_loc:
  "interp_term d (Suc k) st (CoreTm_Var x)
   = (case var_loc st x of Some loc \<Rightarrow> loc_value st loc | None \<Rightarrow> Inl TypeError)"
  by (simp add: var_loc_def split: option.splits)


section \<open>The frame map\<close>

(* What the relation needs and neither state has.
    - FM_Fun: the Core function that is being executed (for the dynamic
      size bound).
    - FM_Typing: the store typing of state_matches_env.
    - FM_Regions: the region (block and offset) of every cell of IS_Store.
    - FM_GRegion: the region of every global constant.
    - FM_Foot: the footprint, the set of blocks that the relation reads.
    - FM_Mut: the cells that can be written (made by bind_mutable_local, in
      this frame or in a caller's).
    - FM_Heap: the heap blocks, that is the blocks that extern calls
      allocated and have not freed. They are on no stack list, and a scope
      exit frees none of them.
    - FM_Bound: for every cell, MM_Next when the cell was bound. A cell
      reaches heap blocks and blocks below its bound only, so that the
      blocks of a scope that was entered after the cell was bound are
      not reached by it.
    - FM_Alias: the cells that have no bytes of their own and are names
      for a read-only location (the cell that Core makes for a lazy ref to
      a read-only base): the region and the type of the base, which is a
      const cell or a global, and the path of the location in it.
   The remaining fields are read only by the statement and call claims
   (SimClaims.thy):
    - FM_Base: the first block of this frame (MM_Next when the function was
      entered); older blocks belong to the callers.
    - FM_StoreBase: the length of IS_Store when the function was entered.
    - FM_Ret: the region of the return buffer, for a function that returns
      through one.
    - FM_Wr: the targets of the frame's ref parameters, each a cell of a
      caller with a path, and the pointer that the parameter holds. With
      the frame's own mutable cells they are what the frame can write.
    - FM_Keep: the kept paths, each a cell of a caller with a path: the
      targets of the callers of this frame, which have to be valid paths
      again when the frame returns (keep_ok, SimClaims.thy). *)
record FrameMap =
  FM_Fun       :: string
  FM_Typing    :: "CoreType list"
  FM_Regions   :: "Region list"
  FM_GRegion   :: "string \<Rightarrow> Region"
  FM_Foot      :: "nat set"
  FM_Mut       :: "nat set"
  FM_Base      :: nat
  FM_StoreBase :: nat
  FM_Ret       :: "Region option"
  FM_Heap      :: "nat set"
  FM_Bound     :: "nat list"
  FM_Alias     :: "nat \<Rightarrow> (Region \<times> CoreType \<times> LValuePath list) option"
  FM_Wr        :: "(nat \<times> LValuePath list \<times> MPtr) set"
  FM_Keep      :: "(nat \<times> LValuePath list) set"

(* Where a cell is: its region and its type, with the path into it; or, for
   an alias cell, the region and the type of its base with the path of the
   cell's location followed by the path. *)
definition cell_loc :: "FrameMap \<Rightarrow> nat \<Rightarrow> LValuePath list \<Rightarrow> Region \<times> CoreType \<times> LValuePath list" where
  "cell_loc fm a path =
     (case FM_Alias fm a of
        None \<Rightarrow> (FM_Regions fm ! a, FM_Typing fm ! a, path)
      | Some (r, ty, p) \<Rightarrow> (r, ty, p @ path))"

lemma cell_loc_plain: "FM_Alias fm a = None \<Longrightarrow> cell_loc fm a path = (FM_Regions fm ! a, FM_Typing fm ! a, path)"
  by (simp add: cell_loc_def)

lemma cell_loc_alias: "FM_Alias fm a = Some (r, ty, p) \<Longrightarrow> cell_loc fm a path = (r, ty, p @ path)"
  by (simp add: cell_loc_def)

(* The three parts of the location of a cell: the type and the pointer of
   its base, and the path of the cell in the base (empty for a cell with
   bytes of its own). *)
definition cell_ty :: "FrameMap \<Rightarrow> nat \<Rightarrow> CoreType" where
  "cell_ty fm a = fst (snd (cell_loc fm a []))"

definition cell_ptr :: "FrameMap \<Rightarrow> nat \<Rightarrow> MPtr" where
  "cell_ptr fm a = region_ptr (fst (cell_loc fm a []))"

definition cell_pfx :: "FrameMap \<Rightarrow> nat \<Rightarrow> LValuePath list" where
  "cell_pfx fm a = snd (snd (cell_loc fm a []))"

lemma cell_parts_plain:
  assumes "FM_Alias fm a = None"
  shows "cell_ty fm a = FM_Typing fm ! a" and "cell_ptr fm a = region_ptr (FM_Regions fm ! a)"
    and "cell_pfx fm a = []"
  using assms by (simp_all add: cell_ty_def cell_ptr_def cell_pfx_def cell_loc_def)

lemma cell_parts_loc:
  assumes "\<And>path. cell_loc fm a path = (r, ty, p @ path)"
  shows "cell_ty fm a = ty" and "cell_ptr fm a = region_ptr r" and "cell_pfx fm a = p"
  using assms[of "[]"] by (simp_all add: cell_ty_def cell_ptr_def cell_pfx_def)

(* The location of a cell with a path is that of the cell with the path
   appended. *)
lemma cell_loc_split: "\<exists>r ty p. \<forall>path. cell_loc fm a path = (r, ty, p @ path)"
proof (cases "FM_Alias fm a")
  case None
  then have "\<forall>path. cell_loc fm a path = (FM_Regions fm ! a, FM_Typing fm ! a, [] @ path)"
    by (simp add: cell_loc_def)
  then show ?thesis by blast
next
  case (Some x)
  obtain r ty p where x: "x = (r, ty, p)" by (rule prod_cases3)
  have "\<forall>path. cell_loc fm a path = (r, ty, p @ path)" using Some x by (simp add: cell_loc_def)
  then show ?thesis by blast
qed


section \<open>Decoded bytes\<close>

(* A valid encoding is a bijection between the integers of a type and the
   byte lists of its width: the round trip makes it injective, and the two
   sets have the same size. So decoding is injective too. *)
lemma valid_encoding_encode_decode:
  assumes ve: "valid_encoding enc" and len: "length xs = byte_width b" and bytes: "\<forall>x \<in> set xs. x < 256"
  shows "enc_encode enc s b (enc_decode enc s b xs) = xs"
proof -
  let ?A = "{i. int_fits s b i}"
  let ?B = "{ys. set ys \<subseteq> {..<256::nat} \<and> length ys = byte_width b}"
  let ?f = "enc_encode enc s b"
  have finB: "finite ?B" by (rule finite_lists_length_eq) simp
  have cardB: "card ?B = 2 ^ bit_size b"
    using card_lists_length_eq[of "{..<256::nat}" "byte_width b"] by (simp add: pow_256_byte_width)
  have cardA: "card ?A = 2 ^ bit_size b"
  proof (cases s)
    case Unsigned
    have "?A = {0 ..< 2 ^ bit_size b}" unfolding Unsigned int_fits_unsigned by auto
    then show ?thesis by simp
  next
    case Signed
    have A: "?A = {- (2 ^ (bit_size b - 1)) ..< 2 ^ (bit_size b - 1)}"
      unfolding Signed int_fits_signed by auto
    have "(2::int) ^ bit_size b = 2 * 2 ^ (bit_size b - 1)"
      using bit_size_pos[of b] by (cases "bit_size b") simp_all
    then have "card ?A = nat (2 ^ bit_size b)" unfolding A by simp
    then show ?thesis by simp
  qed
  have inj: "inj_on ?f ?A"
  proof (rule inj_onI)
    fix i j assume "i \<in> ?A" and "j \<in> ?A" and "?f i = ?f j"
    then show "i = j" using valid_encoding_injective[OF ve, of s b i j] by blast
  qed
  have sub: "?f ` ?A \<subseteq> ?B"
  proof
    fix ys assume "ys \<in> ?f ` ?A"
    then obtain i where i: "int_fits s b i" and ys: "ys = ?f i" by blast
    show "ys \<in> ?B"
      unfolding ys using valid_encoding_length[OF ve i] valid_encoding_bytes[OF ve i] by auto
  qed
  have "card (?f ` ?A) = card ?B" unfolding card_image[OF inj] cardA cardB ..
  from card_subset_eq[OF finB sub this] have img: "?f ` ?A = ?B" .
  have "xs \<in> ?B" using len bytes by auto
  with img obtain i where i: "int_fits s b i" and xs: "xs = ?f i" by blast
  show ?thesis unfolding xs valid_encoding_round_trip[OF ve i] ..
qed

lemma decode_ptr_bytes: "decode_ptr enc bs = Some p \<Longrightarrow> encode_ptr enc p = bs"
  unfolding decode_ptr_def by (auto split: if_splits list.splits MByte.splits nat.splits)

(* The bytes that decode to a value are the encoding of the value. *)
lemma decode_val_bytes:
  assumes "valid_encoding enc" and "decode_val enc cty bs = Some mv"
  shows "encode_val enc mv = bs"
proof (cases cty)
  case (CTy_Int s b)
  from assms(2) obtain xs where d: "defined_bytes bs = Some xs" and len: "length xs = byte_width b"
    and bytes: "\<forall>x \<in> set xs. x < 256" and mv: "mv = MV_Int s b (enc_decode enc s b xs)"
    unfolding CTy_Int by (auto simp: decode_int_def split: option.splits if_splits)
  show ?thesis
    unfolding mv encode_val.simps valid_encoding_encode_decode[OF assms(1) len bytes]
    by (rule defined_bytes_Some[OF d, symmetric])
next
  case CTy_CharPtr
  from assms(2) obtain p where mv: "mv = MV_Ptr p" and d: "decode_ptr enc bs = Some p"
    unfolding CTy_CharPtr by auto
  show ?thesis unfolding mv encode_val.simps by (rule decode_ptr_bytes[OF d])
next
  case CTy_VoidPtr
  from assms(2) obtain p where mv: "mv = MV_Ptr p" and d: "decode_ptr enc bs = Some p"
    unfolding CTy_VoidPtr by auto
  show ?thesis unfolding mv encode_val.simps by (rule decode_ptr_bytes[OF d])
qed


section \<open>The values of expressions\<close>

(* Every value of an expression is well formed: an integer is in the range
   of its type. *)
lemma eval_expr_has_ty:
  assumes ve: "valid_encoding enc"
  shows "eval_expr enc ms e = Some v \<Longrightarrow> \<exists>ty. val_has_ty v ty"
proof (induction e arbitrary: v)
  case (ME_Int s b i)
  then have "int_fits s b i" and "v = MV_Int s b i" by (auto split: if_splits)
  then have "val_has_ty v (CTy_Int s b)" by simp
  then show ?case ..
next
  case ME_PtrSize
  then have "val_has_ty v CTy_U64" using valid_encoding_ptr_size_fits[OF ve] by auto
  then show ?case ..
next
  case (ME_Var x)
  then obtain ty b where "mem_load enc (MS_Mem ms) ty (MP_Addr b 0) = Some v"
    by (auto split: option.splits MVar.splits)
  from mem_load_has_ty[OF ve this] show ?case ..
next
  case (ME_AddrOf x)
  then obtain p where "v = MV_Ptr p" by (auto split: option.splits)
  then have "val_has_ty v CTy_CharPtr" by simp
  then show ?case ..
next
  case (ME_Load ty e)
  then obtain p where "mem_load enc (MS_Mem ms) ty p = Some v"
    by (auto split: option.splits MVal.splits)
  from mem_load_has_ty[OF ve this] show ?case ..
next
  case (ME_Unop op e)
  from ME_Unop.prems obtain v0 where ev: "eval_expr enc ms e = Some v0" and un: "MiniCSemantics.eval_unop op v0 = Some v"
    by (auto split: option.splits)
  from ME_Unop.IH[OF ev] obtain ty0 where ty0: "val_has_ty v0 ty0" ..
  from un obtain s b i where v0: "v0 = MV_Int s b i" by (cases v0) (auto simp: MiniCSemantics.eval_unop_def)
  from ty0 have "val_has_ty v0 (CTy_Int s b)" unfolding v0 by (cases ty0) simp_all
  from eval_unop_has_ty[OF this un] show ?case ..
next
  case (ME_Binop op e1 e2)
  from ME_Binop.prems obtain v1 v2 where ev1: "eval_expr enc ms e1 = Some v1"
    and ev2: "eval_expr enc ms e2 = Some v2" and bin: "MiniCSemantics.eval_binop op v1 v2 = Some v"
    by (auto split: option.splits)
  from ME_Binop.IH(1)[OF ev1] obtain ty1 where ty1: "val_has_ty v1 ty1" ..
  from ME_Binop.IH(2)[OF ev2] obtain ty2 where ty2: "val_has_ty v2 ty2" ..
  from bin obtain s1 b1 i1 s2 b2 i2 where v1: "v1 = MV_Int s1 b1 i1" and v2: "v2 = MV_Int s2 b2 i2"
    by (cases v1; cases v2) (auto simp: MiniCSemantics.eval_binop_def)
  from ty1 have t1: "val_has_ty v1 (CTy_Int s1 b1)" unfolding v1 by (cases ty1) simp_all
  from ty2 have t2: "val_has_ty v2 (CTy_Int s2 b2)" unfolding v2 by (cases ty2) simp_all
  from eval_binop_has_ty[OF t1 t2 bin] show ?case ..
next
  case (ME_Cast ty e)
  then obtain v0 where "eval_cast ty v0 = Some v" by (auto split: option.splits)
  from eval_cast_has_ty[OF this] show ?case ..
next
  case (ME_PtrAdd e1 e2)
  then obtain p where "v = MV_Ptr p" by (auto split: option.splits MVal.splits)
  then have "val_has_ty v CTy_CharPtr" by simp
  then show ?case ..
qed

lemma eval_expr_u64_nonneg:
  assumes "valid_encoding enc" and "eval_expr enc ms e = Some (MV_U64 i)"
  shows "0 \<le> i"
proof -
  from eval_expr_has_ty[OF assms] obtain ty where "val_has_ty (MV_U64 i) ty" ..
  then have "int_fits Unsigned IntBits_64 i" by (cases ty) simp_all
  then show ?thesis unfolding int_fits_unsigned by simp
qed

(* The operators of a size expression, taken apart. *)
lemma eval_binop_u64_AddD:
  "MiniCSemantics.eval_binop CB_Add v1 v2 = Some (MV_U64 i) \<Longrightarrow> \<exists>x y. v1 = MV_U64 x \<and> v2 = MV_U64 y \<and> i = x + y"
  by (cases v1; cases v2)
     (auto simp: MiniCSemantics.eval_binop_def eval_cmp_binop_def eval_int_binop_def split: if_splits simp del: int_fits_simps)

lemma eval_binop_u64_MulD:
  "MiniCSemantics.eval_binop CB_Mul v1 v2 = Some (MV_U64 i) \<Longrightarrow> \<exists>x y. v1 = MV_U64 x \<and> v2 = MV_U64 y \<and> i = x * y"
  by (cases v1; cases v2)
     (auto simp: MiniCSemantics.eval_binop_def eval_cmp_binop_def eval_int_binop_def split: if_splits simp del: int_fits_simps)

lemma eval_binop_u64_MaxD:
  "MiniCSemantics.eval_binop CB_Max v1 v2 = Some (MV_U64 i) \<Longrightarrow> \<exists>x y. v1 = MV_U64 x \<and> v2 = MV_U64 y \<and> i = max x y"
  by (cases v1; cases v2)
     (auto simp: MiniCSemantics.eval_binop_def eval_cmp_binop_def eval_int_binop_def split: if_splits simp del: int_fits_simps)

(* A syntactically positive size expression has a positive value. *)
lemma expr_positive_eval:
  assumes ve: "valid_encoding enc"
  shows "expr_positive e \<Longrightarrow> eval_expr enc ms e = Some (MV_U64 i) \<Longrightarrow> 0 < i"
proof (induction e arbitrary: i rule: expr_positive.induct)
  case (1 s b j)
  then show ?case by (auto split: if_splits simp del: int_fits_simps)
next
  case 2
  then show ?case using valid_encoding_ptr_size_pos[OF ve] by auto
next
  case (3 a b)
  from "3.prems"(2) obtain v1 v2 where ev1: "eval_expr enc ms a = Some v1"
    and ev2: "eval_expr enc ms b = Some v2" and bin: "MiniCSemantics.eval_binop CB_Add v1 v2 = Some (MV_U64 i)"
    by (auto split: option.splits)
  from eval_binop_u64_AddD[OF bin] obtain x y where v1: "v1 = MV_U64 x" and v2: "v2 = MV_U64 y"
    and i: "i = x + y" by blast
  have x0: "0 \<le> x" by (rule eval_expr_u64_nonneg[OF ve ev1[unfolded v1]])
  have y0: "0 \<le> y" by (rule eval_expr_u64_nonneg[OF ve ev2[unfolded v2]])
  from "3.prems"(1) have "expr_positive a \<or> expr_positive b" by simp
  then show ?case
  proof
    assume "expr_positive a"
    from "3.IH"(1)[OF this ev1[unfolded v1]] y0 show ?thesis unfolding i by simp
  next
    assume "expr_positive b"
    from "3.IH"(2)[OF this ev2[unfolded v2]] x0 show ?thesis unfolding i by simp
  qed
next
  case (4 a b)
  from "4.prems"(2) obtain v1 v2 where ev1: "eval_expr enc ms a = Some v1"
    and ev2: "eval_expr enc ms b = Some v2" and bin: "MiniCSemantics.eval_binop CB_Mul v1 v2 = Some (MV_U64 i)"
    by (auto split: option.splits)
  from eval_binop_u64_MulD[OF bin] obtain x y where v1: "v1 = MV_U64 x" and v2: "v2 = MV_U64 y"
    and i: "i = x * y" by blast
  from "4.prems"(1) have pa: "expr_positive a" and pb: "expr_positive b" by simp_all
  from "4.IH"(1)[OF pa ev1[unfolded v1]] "4.IH"(2)[OF pb ev2[unfolded v2]]
  show ?case unfolding i by simp
next
  case (5 a b)
  from "5.prems"(2) obtain v1 v2 where ev1: "eval_expr enc ms a = Some v1"
    and ev2: "eval_expr enc ms b = Some v2" and bin: "MiniCSemantics.eval_binop CB_Max v1 v2 = Some (MV_U64 i)"
    by (auto split: option.splits)
  from eval_binop_u64_MaxD[OF bin] obtain x y where v1: "v1 = MV_U64 x" and v2: "v2 = MV_U64 y"
    and i: "i = max x y" by blast
  from "5.prems"(1) have "expr_positive a \<or> expr_positive b" by simp
  then show ?case
  proof
    assume "expr_positive a"
    from "5.IH"(1)[OF this ev1[unfolded v1]] show ?thesis unfolding i by simp
  next
    assume "expr_positive b"
    from "5.IH"(2)[OF this ev2[unfolded v2]] show ?thesis unfolding i by simp
  qed
qed simp_all


section \<open>The setting\<close>

(* The fixed parameters of the simulation: the module and the program
   generated from it, under the hypotheses of codegen_well_typed; a valid
   encoding whose pointer size is within the bound of the size check; the
   handle map; the depth of the Core interpreter, which executable code
   never changes; the MiniC context.

   The last parameter, tight, says whether the simulation accounts for the
   blocks: when it holds, the models of the extern functions are known not
   to leak (extern_ok, below), and the claims conclude that no block is
   lost. Nothing is assumed of it: codegen_correct takes it to be False,
   and the theorem about leaks takes it to be True. *)
locale codegen_sim =
  fixes m :: CoreModule and cnames :: "(string, string) fmap" and mainName :: string
    and prog :: MProgram and enc :: MEncoding and P :: nat and hmap :: "nat \<Rightarrow> MPtr"
    and d :: QDepth and ctx :: "'w MContext" and tight :: bool
  assumes wt: "core_module_well_typed m" and closed: "core_module_closed m"
    and gf: "core_module_ghost_free m" and norm: "CM_TypeSubst m = fmempty"
    and sizeable: "core_module_sizeable P m"
    and generated: "codegen_module cnames mainName m = Inr prog"
    and venc: "valid_encoding enc" and ptr_le: "enc_ptr_size enc \<le> P"
    and hmap0: "hmap 0 = MP_Null" and hmap_inj: "inj hmap"
    and ctx_enc: "MC_Enc ctx = enc" and ctx_prog: "MC_Prog ctx = prog"
begin

abbreviation genv :: CoreTyEnv where "genv \<equiv> CM_TyEnv m"

(* What the statements of a term do to a MiniC state (MiniCExec.thy), with
   the accounting of new blocks when the simulation is tight. *)
abbreviation mextw :: "nat \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "mextw \<equiv> mextwt tight"

abbreviation mext :: "'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "mext ms ms' \<equiv> mextwt tight (MM_Next (MS_Mem ms)) ms ms'"

(* The module's environment: well formed, closed, with acyclic datatypes
   whose tags fit and whose payloads have no mathematical types. *)
lemma genv_wf: "tyenv_well_formed genv"
  using wt norm core_module_well_typed_on_normalized
  unfolding normalized_module_well_typed_def by blast

lemma genv_closed: "TE_TypeVars genv = {||}"
  using closed unfolding core_module_closed_def by blast

lemma genv_no_abstract: "TE_AbstractTypes genv = {||}"
  using genv_wf genv_closed unfolding tyenv_well_formed_def tyenv_abstract_types_subset_def by simp

lemma genv_acyclic: "datatypes_acyclic genv"
  by (rule sizeable_acyclic[OF sizeable])

lemma genv_tags: "dt_tags_fit genv dt"
  by (rule all_tags_fit[OF sizeable])

lemma genv_tables_ok: "dt_tables_ok genv"
  by (rule dt_tables_ok_of_wf[OF genv_wf genv_no_abstract])

lemma genv_math_free: "tables_math_free genv"
  using gf genv_wf unfolding core_module_ghost_free_def by (intro ghost_free_tables_math_free) blast+


(* The names in use when the functions are lowered: the functions, the
   globals, main, and what the initialisers of the globals took. *)
definition fun_used :: "string fset" where
  "fun_used =
     (case lower_globals m \<lparr> CS_Counter = 0,
                              CS_Used = fset_of_list (module_fun_names m) |\<union>| fmdom (TE_GlobalVars genv) |\<union>| {|''main''|} \<rparr> of
        Inr (r, gst') \<Rightarrow> CS_Used gst'
      | Inl e \<Rightarrow> {||})"


section \<open>Sizes and instantiated types\<close>

(* The actual size assignment of a state: the size of the type that each
   type variable is instantiated at. *)
definition asz :: "'w InterpState \<Rightarrow> string \<Rightarrow> nat" where
  "asz st = type_subst_sizes genv (enc_ptr_size enc) (\<lambda>_. 0) (IS_TyArgs st)"

(* A static type at the instantiation of the state. *)
abbreviation ity :: "'w InterpState \<Rightarrow> CoreType \<Rightarrow> CoreType" where
  "ity st ty \<equiv> apply_subst (IS_TyArgs st) ty"

lemma gsz_ity: "gsz genv enc (ity st ty) = type_size genv (enc_ptr_size enc) (asz st) ty"
  unfolding asz_def by (rule type_size_subst)

(* The environment of a function body has the tables of the module. *)
definition same_tables :: "CoreTyEnv \<Rightarrow> bool" where
  "same_tables env \<longleftrightarrow>
     TE_Datatypes env = TE_Datatypes genv \<and> TE_DataCtors env = TE_DataCtors genv
     \<and> TE_DataCtorsByType env = TE_DataCtorsByType genv \<and> TE_Functions env = TE_Functions genv
     \<and> TE_GlobalVars env = TE_GlobalVars genv"

lemma same_tablesD:
  assumes "same_tables env"
  shows "TE_Datatypes env = TE_Datatypes genv" and "TE_DataCtors env = TE_DataCtors genv"
    and "TE_DataCtorsByType env = TE_DataCtorsByType genv" and "TE_Functions env = TE_Functions genv"
    and "TE_GlobalVars env = TE_GlobalVars genv"
  using assms unfolding same_tables_def by blast+

lemma same_tables_let [simp]: "same_tables (let_env env x ty) = same_tables env"
  by (simp add: same_tables_def let_env_def)

lemma same_tables_type_size:
  "same_tables env \<Longrightarrow> type_size env P' sz ty = type_size genv P' sz ty"
  by (rule type_size_cong_env) (simp_all add: same_tables_def)

lemma same_tables_size_fits:
  "same_tables env \<Longrightarrow> size_fits env P' sz ty = size_fits genv P' sz ty"
  by (rule size_fits_cong_env) (simp_all add: same_tables_def)

(* Every type of a term fits at the actual sizes (where stage 5's
   term_fits is at pointer size 0 and the zero assignment). *)
definition szok :: "'w InterpState \<Rightarrow> CoreType \<Rightarrow> bool" where
  "szok st ty \<longleftrightarrow> size_fits genv (enc_ptr_size enc) (asz st) ty"

(* A call site f<tys> respects the dynamic size bound (DESIGN.md section
   3.2): at the actual sizes, the size of every type argument is within the
   static bound of the callee for its type parameter. For a call site of
   the running function this is sizeable_call_bound (SizeBound.thy), from
   the bound of the running function (sizes_rel); it is what gives the
   callee its own bound. Like szok, it depends on the state through
   IS_TyArgs only. *)
definition callok :: "'w InterpState \<Rightarrow> string \<times> CoreType list \<Rightarrow> bool" where
  "callok st c \<longleftrightarrow>
     (\<forall>info i. fmlookup (TE_Functions genv) (fst c) = Some info \<longrightarrow>
        i < length (snd c) \<longrightarrow> i < length (FI_TyArgs info) \<longrightarrow>
        type_size genv (enc_ptr_size enc) (asz st) (snd c ! i) \<le> fun_bound P m (fst c) (FI_TyArgs info ! i))"

lemma callokD:
  assumes "callok st (f, tys)" and "fmlookup (TE_Functions genv) f = Some info"
    and "i < length tys" and "i < length (FI_TyArgs info)"
  shows "type_size genv (enc_ptr_size enc) (asz st) (tys ! i) \<le> fun_bound P m f (FI_TyArgs info ! i)"
  using assms unfolding callok_def by fastforce

(* Every type of a term fits at the actual sizes, and every call site in it
   respects the dynamic size bound. *)
abbreviation term_szok :: "CGEnv \<Rightarrow> 'w InterpState \<Rightarrow> CoreTerm \<Rightarrow> bool" where
  "term_szok cg st tm \<equiv> term_all (szok st) (callok st) (CG_TyEnv cg) tm"


section \<open>Values in memory\<close>

(* A scalar MiniC variable, in a block of F, holds a value. *)
definition var_holds :: "nat set \<Rightarrow> 'w MState \<Rightarrow> string \<Rightarrow> CTy \<Rightarrow> MVal \<Rightarrow> bool" where
  "var_holds F ms n cty mv \<longleftrightarrow>
     (\<exists>b. MiniCSemantics.lookup_var ms n = Some (MVar_Scalar cty b) \<and> b \<in> F
          \<and> mem_load enc (MS_Mem ms) cty (MP_Addr b 0) = Some mv)"

(* The bytes at q represent the value v at the ground type gty; q is in a
   block of F and the representation reaches only blocks of F. *)
definition val_at :: "nat set \<Rightarrow> 'w MState \<Rightarrow> MPtr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "val_at F ms q gty v \<longleftrightarrow>
     ptr_in F q
     \<and> (\<exists>bs. mem_read (MS_Mem ms) q (gsz genv enc gty) = Some bs
            \<and> rep_val genv enc hmap (MS_Mem ms) gty v bs
            \<and> reach_blocks genv enc (MS_Mem ms) gty v bs \<subseteq> F)"

(* An expression whose value depends only on the variable bindings and on
   the blocks of F. *)
definition stable :: "nat set \<Rightarrow> 'w MState \<Rightarrow> MExpr \<Rightarrow> bool" where
  "stable F ms e \<longleftrightarrow> (\<forall>ms'. keeps F ms ms' \<longrightarrow> eval_expr enc ms' e = eval_expr enc ms e)"

(* The result of an address computation: the expression evaluates to a
   place of the value, and keeps doing so. *)
definition place_ok :: "nat set \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> MExpr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "place_ok F st ms e ty v \<longleftrightarrow>
     stable F ms e \<and> (\<exists>q. eval_expr enc ms e = Some (MV_Ptr q) \<and> val_at F ms q (ity st ty) v)"

(* The result of a term (DESIGN.md section 3.1): the value, for a term whose
   static type is scalar; a place of the value otherwise. The static type
   decides: in a generic function a term of type T is a place also when T is
   instantiated at a scalar type. The bytes at the place represent the value
   at the instantiated type. *)
definition res_ok :: "nat set \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> MExpr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "res_ok F st ms e ty v \<longleftrightarrow>
     (case scalar_ty ty of
        Some cty \<Rightarrow> stable F ms e
                    \<and> (\<exists>mv. scalar_val hmap v = Some mv \<and> val_has_ty mv cty \<and> eval_expr enc ms e = Some mv)
      | None \<Rightarrow> place_ok F st ms e ty v)"

(* The blocks allocated between two states. *)
definition new_blocks :: "'w MState \<Rightarrow> 'w MState \<Rightarrow> nat set" where
  "new_blocks ms ms' = {MM_Next (MS_Mem ms) ..< MM_Next (MS_Mem ms')}"


section \<open>Representations of variables\<close>

(* rep_at fm tyargs ms rep (r, ty, path): the representation rep denotes
   the location that is the path `path` in the value of type ty whose bytes
   are in the region r (the table of DESIGN.md section 3.5):
    - VR_Scalar, VR_Buf: the block of the MiniC variable is the region;
    - VR_Ptr: the pointer variable holds a place of the path (for a const
      cell or a by-value parameter the path is empty and the place is the
      region itself; for a ref it is a place of the reference's path);
    - VR_Lazy: the tree of the lazy reference spells the path, each index
      variable holding the index that Core froze in it.
   Every node of a lazy reference carries a static type; node_ok says that
   it is the type of the path so far, at the instantiation, and that it
   fits (the offsets are computed from it). The static types of a node and
   of its base are related as written, not only at the instantiation: the
   type of an index node is the element type of its base's type (lazy_addr
   computes the element size from the base's type), and a cast node and its
   base have the same element type (the two types are the arguments of
   cast_place). freeze_lvalue builds only such trees (ll_ok,
   CodeGenTypingInv.thy). *)
definition node_ok :: "TypeSubst \<Rightarrow> CoreType \<Rightarrow> CoreType \<Rightarrow> LValuePath list \<Rightarrow> bool" where
  "node_ok tyargs sty ty path \<longleftrightarrow>
     type_at_path genv ty path = Some (apply_subst tyargs sty)
     \<and> size_fits genv (enc_ptr_size enc) (type_subst_sizes genv (enc_ptr_size enc) (\<lambda>_. 0) tyargs) sty"

fun rep_at :: "FrameMap \<Rightarrow> TypeSubst \<Rightarrow> 'w MState \<Rightarrow> VarRep \<Rightarrow> Region \<times> CoreType \<times> LValuePath list \<Rightarrow> bool"
and ll_at :: "FrameMap \<Rightarrow> TypeSubst \<Rightarrow> 'w MState \<Rightarrow> LazyLv \<Rightarrow> Region \<times> CoreType \<times> LValuePath list \<Rightarrow> bool" where
  "rep_at fm tyargs ms (VR_Scalar n cty) (r, ty, path) =
     (path = [] \<and> scalar_ty ty = Some cty
      \<and> (\<exists>b. MiniCSemantics.lookup_var ms n = Some (MVar_Scalar cty b) \<and> r = (b, 0)))"
| "rep_at fm tyargs ms (VR_Buf n) (r, ty, path) =
     (path = [] \<and> (\<exists>b. MiniCSemantics.lookup_var ms n = Some (MVar_Buf b) \<and> r = (b, 0)))"
| "rep_at fm tyargs ms (VR_Ptr n) (r, ty, path) =
     (\<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
          \<and> place_of (FM_Foot fm) genv enc (MS_Mem ms) ty (region_ptr r) path q)"
| "rep_at fm tyargs ms (VR_Lazy ll) loc = ll_at fm tyargs ms ll loc"
| "ll_at fm tyargs ms (LL_Base rep sty) (r, ty, path) =
     ((\<forall>ll. rep \<noteq> VR_Lazy ll) \<and> rep_at fm tyargs ms rep (r, ty, path) \<and> node_ok tyargs sty ty path)"
| "ll_at fm tyargs ms (LL_Field ll f sty) (r, ty, path) =
     (\<exists>path1. path = path1 @ [LVPath_RecordProj f] \<and> ll_at fm tyargs ms ll (r, ty, path1)
             \<and> node_ok tyargs sty ty path)"
| "ll_at fm tyargs ms (LL_Payload ll c sty) (r, ty, path) =
     (\<exists>path1. path = path1 @ [LVPath_VariantProj c] \<and> ll_at fm tyargs ms ll (r, ty, path1)
             \<and> node_ok tyargs sty ty path)"
| "ll_at fm tyargs ms (LL_Index ll vs sty) (r, ty, path) =
     (\<exists>path1 idx. path = path1 @ [LVPath_ArrayProj idx] \<and> ll_at fm tyargs ms ll (r, ty, path1)
             \<and> list_all2 (\<lambda>x i. var_holds (FM_Foot fm) ms x CTy_U64 (MV_U64 i)) vs idx
             \<and> node_ok tyargs sty ty path \<and> (\<exists>dims. ll_type ll = CoreTy_Array sty dims))"
| "ll_at fm tyargs ms (LL_Cast ll sty) (r, ty, path) =
     (\<exists>path1 ety dims. path = path1 @ [LVPath_ArrayCast dims] \<and> sty = CoreTy_Array ety dims
             \<and> ll_at fm tyargs ms ll (r, ty, path1) \<and> node_ok tyargs sty ty path
             \<and> (\<exists>dimsF. ll_type ll = CoreTy_Array ety dimsF))"

(* The region, the type and the path of a location. *)
fun loc_root :: "FrameMap \<Rightarrow> CLoc \<Rightarrow> Region \<times> CoreType \<times> LValuePath list" where
  "loc_root fm (CL_Cell a path) = cell_loc fm a path"
| "loc_root fm (CL_Global g) = (FM_GRegion fm g, the (fmlookup (TE_GlobalVars genv) g), [])"


section \<open>The relation\<close>

(* The kind of a representation goes with the STATIC type of the variable,
   as the result of a term does (res_ok): a variable held in a scalar has a
   scalar static type, and one held in a buffer has not. (A variable whose
   static type is a type variable is a buffer or a pointer, also when the
   type variable is instantiated at a scalar type.) The tree of a lazy
   reference has the static type of the variable as the type of its root
   node: a lazy reference that is declared on a lazy base puts new nodes on
   the base's tree, and the types of a node and of its base are related as
   written (ll_at). *)
fun rep_kind_ok :: "CoreType \<Rightarrow> VarRep \<Rightarrow> bool" where
  "rep_kind_ok sty (VR_Scalar n cty) = (scalar_ty sty = Some cty)"
| "rep_kind_ok sty (VR_Buf n) = (scalar_ty sty = None)"
| "rep_kind_ok sty (VR_Ptr n) = True"
| "rep_kind_ok sty (VR_Lazy ll) = (ll_type ll = sty)"

(* Every Core variable that the generator has a representation for is at a
   location of the Core state, and the representation denotes it. *)
definition vars_rel :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "vars_rel cg fm st ms \<longleftrightarrow>
     (\<forall>x rep. fmlookup (CG_Vars cg) x = Some rep \<longrightarrow>
        (\<exists>loc. var_loc st x = Some loc \<and> rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc))
        \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep))"

(* The size parameters (DESIGN.md section 3.2): size$T holds the size of
   the type that T is instantiated at, which is within the static bound of
   the running function (the dynamic size bound). *)
definition sizes_rel :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "sizes_rel cg fm st ms \<longleftrightarrow>
     (\<forall>T. T |\<in>| TE_TypeVars (CG_TyEnv cg) \<longrightarrow>
        var_holds (FM_Foot fm) ms (size_param T) CTy_U64 (MV_U64 (int (asz st T)))
        \<and> asz st T \<le> fun_bound P m (FM_Fun fm) T)"

(* Every cell of the store that has bytes of its own (that is not an alias
   cell) is represented in its region, at its type. The frame map has a
   type, a region and a bound for every cell. (This is store_rep of
   StateRep.thy, without the alias cells.) *)
definition cells_rep :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "cells_rep fm st ms \<longleftrightarrow>
     length (FM_Regions fm) = length (IS_Store st) \<and> length (FM_Typing fm) = length (IS_Store st)
     \<and> length (FM_Bound fm) = length (IS_Store st)
     \<and> (\<forall>a < length (IS_Store st). FM_Alias fm a = None \<longrightarrow>
          cell_rep genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a))"

(* The cells and the globals are in the footprint, with what they reach. *)
definition foot_ok :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "foot_ok fm st ms \<longleftrightarrow>
     FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}
     \<and> (\<forall>a < length (IS_Store st). FM_Alias fm a = None \<longrightarrow>
          fst (FM_Regions fm ! a) \<in> FM_Foot fm
          \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm)
     \<and> (\<forall>g v ty. fmlookup (IS_Globals st) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          fst (FM_GRegion fm g) \<in> FM_Foot fm
          \<and> cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm)"

(* Ownership of the cells that can be written (DESIGN.md section 4): each
   has bytes of its own and a complete type, owns its heap blocks as a tree
   (cell_owned) and reaches heap blocks only; two of them have disjoint
   regions and reach disjoint blocks, and none of them lies in, or reaches,
   the block of a global or the region of another. Const cells are not
   mentioned: they may share with anything. *)
definition mut_owned :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "mut_owned fm st ms \<longleftrightarrow>
     (\<forall>a \<in> FM_Mut fm. a < length (IS_Store st)
        \<and> FM_Alias fm a = None \<and> is_complete_type (FM_Typing fm ! a)
        \<and> cell_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
        \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<subseteq> FM_Heap fm
        \<and> (\<forall>g v. fmlookup (IS_Globals st) g = Some v \<longrightarrow>
              fst (FM_Regions fm ! a) \<noteq> fst (FM_GRegion fm g)
              \<and> fst (FM_GRegion fm g)
                  \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)))
     \<and> (\<forall>a \<in> FM_Mut fm. \<forall>a' \<in> FM_Mut fm. a \<noteq> a' \<longrightarrow>
          regions_disjoint (FM_Regions fm ! a) (gsz genv enc (FM_Typing fm ! a))
                           (FM_Regions fm ! a') (gsz genv enc (FM_Typing fm ! a'))
          \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
            \<inter> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a') (IS_Store st ! a') (FM_Regions fm ! a') = {}
          \<and> fst (FM_Regions fm ! a)
              \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a') (IS_Store st ! a') (FM_Regions fm ! a'))"

(* The heap blocks, and what a cell may reach. The heap blocks exist (they
   are below MM_Next). A cell reaches heap blocks and blocks that are older
   than the cell (below its bound, which is at most MM_Next): a mutable
   cell reaches heap blocks only (mut_owned), and a const cell reaches what
   it reached when it was bound. A global, with what it reaches, is older
   than the frame. So when a scope is left, no cell that survives reaches
   a block that the exit frees: those blocks are on the scope's stack list,
   hence no heap blocks, and they were allocated after the scope was
   entered, when every surviving cell was already bound. *)
definition heap_ok :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "heap_ok fm st ms \<longleftrightarrow>
     FM_Heap fm \<subseteq> {..<MM_Next (MS_Mem ms)}
     \<and> (\<forall>a < length (IS_Store st). FM_Bound fm ! a \<le> MM_Next (MS_Mem ms)
          \<and> (FM_Alias fm a = None \<longrightarrow>
               cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
               \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a}))
     \<and> (\<forall>g v ty. fmlookup (IS_Globals st) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          fst (FM_GRegion fm g) < FM_Base fm
          \<and> cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g) \<subseteq> {..<FM_Base fm})"

(* An alias cell is a name for a location that is never written: the path p
   in the value of an older const cell that has bytes of its own, or in the
   value of a global. Its value is the value at that location, and its
   type the type there. (Core copies the value when a ref to a read-only
   base is declared; the generated code, when the reference is lazy,
   computes the address in the base at every use, and for a reference that
   ends in a cast to a descriptor type it builds a new descriptor each
   time, so that there are no bytes that could be the cell's own.) *)
definition alias_ok :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "alias_ok fm st \<longleftrightarrow>
     (\<forall>a r ty p. a < length (IS_Store st) \<longrightarrow> FM_Alias fm a = Some (r, ty, p) \<longrightarrow>
        type_at_path genv ty p = Some (FM_Typing fm ! a)
        \<and> (\<exists>v0. get_value_at_path v0 p = Inr (IS_Store st ! a)
             \<and> ((\<exists>c < a. FM_Alias fm c = None \<and> c \<notin> FM_Mut fm
                         \<and> r = FM_Regions fm ! c \<and> ty = FM_Typing fm ! c \<and> v0 = IS_Store st ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fm g))))"

(* The functions of the Core state are those of the module: the interpreter
   runs, for f, the body and the parameter names of CM_Functions m, which
   are what the generator lowered. (state_matches_env relates IS_Functions
   to the signatures only: the body is some statement list that is typed.)
   make_interp_state builds such a state and the interpreter never changes
   IS_Functions.

   A function of the module without a body is an extern function. The
   interpreter applies the ExternFunc that its state has for the name, and
   the generated program calls the model that the MiniC context has for it
   (MC_Externs): the two are related by extern_rep (ExternRep.thy), the
   hypothesis of the simulation theorem about extern functions. (That the
   ExternFunc has extern_fun_contract is part of state_matches_env.) When
   the simulation is tight, the model also loses no block (extern_no_leak,
   ExternRep.thy). *)
definition extern_ok :: "string \<Rightarrow> 'w ExternFunc \<Rightarrow> bool" where
  "extern_ok f E \<longleftrightarrow>
     (\<exists>info M. fmlookup (TE_Functions genv) f = Some info \<and> fmlookup (MC_Externs ctx) f = Some M
               \<and> extern_rep genv enc hmap info E M
               \<and> (tight \<longrightarrow> extern_no_leak genv enc hmap info E M))"

definition funs_rel :: "'w InterpState \<Rightarrow> bool" where
  "funs_rel st \<longleftrightarrow>
     (\<forall>f cf. fmlookup (CM_Functions m) f = Some cf \<longrightarrow>
        (\<exists>ifn. fmlookup (IS_Functions st) f = Some ifn \<and> map fst (IF_Args ifn) = CF_Args cf
           \<and> (case CF_Body cf of Some body \<Rightarrow> IF_Body ifn = Inl body
               | None \<Rightarrow> (\<exists>E. IF_Body ifn = Inr E \<and> extern_ok f E))
           \<and> IF_Decreases ifn = CF_Decreases cf))"

(* The last fact: the module is ghost-free, so no function has a
   decreases-term, and a call is not checked (see
   interp_function_call_no_decreases_InrE). *)
lemma funs_relD:
  assumes "funs_rel st" and "fmlookup (CM_Functions m) f = Some cf"
  obtains ifn where "fmlookup (IS_Functions st) f = Some ifn" and "map fst (IF_Args ifn) = CF_Args cf"
    and "\<And>body. CF_Body cf = Some body \<Longrightarrow> IF_Body ifn = Inl body"
    and "CF_Body cf = None \<Longrightarrow> \<exists>E. IF_Body ifn = Inr E \<and> extern_ok f E"
    and "IF_Decreases ifn = None"
proof -
  from assms obtain ifn where a: "fmlookup (IS_Functions st) f = Some ifn" "map fst (IF_Args ifn) = CF_Args cf"
    and b: "case CF_Body cf of Some body \<Rightarrow> IF_Body ifn = Inl body
            | None \<Rightarrow> (\<exists>E. IF_Body ifn = Inr E \<and> extern_ok f E)"
    and c: "IF_Decreases ifn = CF_Decreases cf"
    unfolding funs_rel_def by blast
  from gf assms(2) have "CF_Decreases cf = None"
    unfolding core_module_ghost_free_def by blast
  with c have dn: "IF_Decreases ifn = None" by simp
  show thesis by (rule that[OF a _ _ dn]) (use b in \<open>simp_all split: option.splits\<close>)
qed

lemma funs_rel_cong: "funs_rel st \<Longrightarrow> IS_Functions st' = IS_Functions st \<Longrightarrow> funs_rel st'"
  unfolding funs_rel_def by simp

(* The global variables of the MiniC state. Every global constant of the
   module is a MiniC global, of the kind that global_rep says, in the block
   of its region; and every MiniC global has a name that was in use when
   the functions were lowered (fun_used), so that the generator's fresh
   names are fresh in a callee's state too. vars_rel says the first of a
   global only while no local shadows it, and a function starts with no
   locals but its parameters. No statement changes MS_Globals. *)
definition gvars_ok :: "FrameMap \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "gvars_ok fm ms \<longleftrightarrow>
     fmdom (MS_Globals ms) |\<subseteq>| fun_used
     \<and> (\<forall>g ty. fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          (\<exists>b. FM_GRegion fm g = (b, 0)
             \<and> fmlookup (MS_Globals ms) g
                 = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)))"

lemma gvars_ok_cong:
  "gvars_ok fm ms \<Longrightarrow> MS_Globals ms' = MS_Globals ms \<Longrightarrow> FM_GRegion fm' = FM_GRegion fm \<Longrightarrow> gvars_ok fm' ms'"
  unfolding gvars_ok_def by simp

(* The per-frame relation. Clause by clause:
    1. the environment of the generator is well formed, has the tables of
       the module, and is that of a function that is not ghost;
    2. the Core state matches it under the store typing (so the Core values
       are typed, which rep_val needs, and type_soundness applies);
    3. the Core state is in executable mode (DESIGN.md section 8), and the
       types the type variables are instantiated at are complete and have
       no mathematical types (they are type arguments of executable calls);
    4. the worlds are equal;
    5. the memory is well formed, and the footprint is below MM_Next;
    6. every cell of the store that has bytes of its own is represented in
       its region, at its type, and every global in its region;
    7. the cells, the globals and what they reach are in the footprint;
    8. the cells that can be written own what they reach;
    9. every variable's representation denotes its location;
   10. the size parameters hold the sizes, within the static bound;
   11. CG_Ret is the kind of the function's return type;
   12. what a cell reaches is a heap block or older than the cell;
   13. an alias cell holds the value of the location it is a name for;
   14. the functions of the Core state are those of the module;
   15. the globals of the module are MiniC globals, in their regions;
   16. the heap blocks are in the footprint. *)
definition frame_rel :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "frame_rel cg fm st ms \<longleftrightarrow>
     tyenv_well_formed (CG_TyEnv cg) \<and> same_tables (CG_TyEnv cg)
     \<and> TE_FunctionGhost (CG_TyEnv cg) = NotGhost
     \<and> state_matches_env st (CG_TyEnv cg) (FM_Typing fm)
     \<and> IS_Ghost st = NotGhost \<and> typesubst_complete (IS_TyArgs st)
     \<and> (\<forall>ty \<in> fmran' (IS_TyArgs st). math_free ty)
     \<and> IS_World st = MS_World ms
     \<and> mem_wf (MS_Mem ms)
     \<and> cells_rep fm st ms
     \<and> globals_rep genv enc hmap (MS_Mem ms) (IS_Globals st) (FM_GRegion fm)
     \<and> foot_ok fm st ms
     \<and> mut_owned fm st ms
     \<and> vars_rel cg fm st ms
     \<and> sizes_rel cg fm st ms
     \<and> CG_Ret cg = ret_kind (TE_ReturnType (CG_TyEnv cg))
     \<and> heap_ok fm st ms
     \<and> alias_ok fm st
     \<and> funs_rel st
     \<and> gvars_ok fm ms
     \<and> FM_Heap fm \<subseteq> FM_Foot fm"

lemma frame_relD:
  assumes "frame_rel cg fm st ms"
  shows fr_wf: "tyenv_well_formed (CG_TyEnv cg)" and fr_tables: "same_tables (CG_TyEnv cg)"
    and fr_notghost_fun: "TE_FunctionGhost (CG_TyEnv cg) = NotGhost"
    and fr_matches: "state_matches_env st (CG_TyEnv cg) (FM_Typing fm)"
    and fr_mode: "IS_Ghost st = NotGhost" and fr_tyargs_complete: "typesubst_complete (IS_TyArgs st)"
    and fr_tyargs_math_free: "\<forall>ty \<in> fmran' (IS_TyArgs st). math_free ty"
    and fr_world: "IS_World st = MS_World ms"
    and fr_mem_wf: "mem_wf (MS_Mem ms)"
    and fr_cells: "cells_rep fm st ms"
    and fr_globals: "globals_rep genv enc hmap (MS_Mem ms) (IS_Globals st) (FM_GRegion fm)"
    and fr_foot: "foot_ok fm st ms"
    and fr_owned: "mut_owned fm st ms"
    and fr_vars: "vars_rel cg fm st ms"
    and fr_sizes: "sizes_rel cg fm st ms"
    and fr_ret: "CG_Ret cg = ret_kind (TE_ReturnType (CG_TyEnv cg))"
    and fr_heap: "heap_ok fm st ms"
    and fr_alias: "alias_ok fm st"
    and fr_funs: "funs_rel st"
    and fr_gvars: "gvars_ok fm ms"
    and fr_heap_foot: "FM_Heap fm \<subseteq> FM_Foot fm"
  using assms unfolding frame_rel_def by blast+

(* The parts of cells_rep. *)
lemma cells_repD:
  assumes "cells_rep fm st ms"
  shows cells_rep_regions: "length (FM_Regions fm) = length (IS_Store st)"
    and cells_rep_typing: "length (FM_Typing fm) = length (IS_Store st)"
    and cells_rep_bound: "length (FM_Bound fm) = length (IS_Store st)"
    and cells_rep_cell: "\<And>a. a < length (IS_Store st) \<Longrightarrow> FM_Alias fm a = None \<Longrightarrow>
          cell_rep genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
  using assms unfolding cells_rep_def by blast+


section \<open>Interface: results\<close>

(* The lemmas from here on are the interface of the relation: the cases of
   the simulation are proved from them, not by unfolding frame_rel, so that
   a change to the relation re-proves this theory and leaves the cases
   alone. *)

lemma new_blocks_mono:
  "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1) \<Longrightarrow> MM_Next (MS_Mem ms1') \<le> MM_Next (MS_Mem ms')
   \<Longrightarrow> new_blocks ms1 ms1' \<subseteq> new_blocks ms ms'"
  by (auto simp: new_blocks_def)

lemma new_blocks_Un:
  "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms1) \<Longrightarrow> MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2)
   \<Longrightarrow> new_blocks ms ms1 \<union> new_blocks ms1 ms2 = new_blocks ms ms2"
  by (auto simp: new_blocks_def)

lemma new_blocks_declare [simp]:
  "new_blocks ms (declare_var ms x mk k) = {MM_Next (MS_Mem ms)}"
  by (auto simp: new_blocks_def)

lemma var_holds_mono: "var_holds F ms n cty mv \<Longrightarrow> F \<subseteq> F' \<Longrightarrow> var_holds F' ms n cty mv"
  unfolding var_holds_def by blast

lemma var_holds_keeps:
  assumes "var_holds F ms n cty mv" and "keeps F ms ms'"
  shows "var_holds F ms' n cty mv"
proof -
  from assms(1) obtain b where lk: "MiniCSemantics.lookup_var ms n = Some (MVar_Scalar cty b)"
    and b: "b \<in> F" and ld: "mem_load enc (MS_Mem ms) cty (MP_Addr b 0) = Some mv"
    unfolding var_holds_def by blast
  have lk': "MiniCSemantics.lookup_var ms' n = Some (MVar_Scalar cty b)"
    by (rule keeps_vars[OF assms(2) lk])
  have ld': "mem_load enc (MS_Mem ms') cty (MP_Addr b 0) = Some mv"
    using mem_load_agree[OF keeps_agree[OF assms(2)] b] ld by simp
  show ?thesis unfolding var_holds_def using lk' b ld' by blast
qed

(* stable, as rules. (The quantified equation of stable_def rewrites its
   own instance: never give it to simp.) *)
lemma stableI:
  "(\<And>ms'. keeps F ms ms' \<Longrightarrow> eval_expr enc ms' e = eval_expr enc ms e) \<Longrightarrow> stable F ms e"
  unfolding stable_def by blast

lemma stableD: "stable F ms e \<Longrightarrow> keeps F ms ms' \<Longrightarrow> eval_expr enc ms' e = eval_expr enc ms e"
  unfolding stable_def by blast

lemma var_holds_eval:
  assumes "var_holds F ms n cty mv"
  shows "eval_expr enc ms (ME_Var n) = Some mv" and "stable F ms (ME_Var n)"
proof -
  from assms obtain b where lk: "MiniCSemantics.lookup_var ms n = Some (MVar_Scalar cty b)"
    and b: "b \<in> F" and ld: "mem_load enc (MS_Mem ms) cty (MP_Addr b 0) = Some mv"
    unfolding var_holds_def by blast
  show "eval_expr enc ms (ME_Var n) = Some mv" using lk ld by simp
  show "stable F ms (ME_Var n)"
  proof (rule stableI)
    fix ms' assume k: "keeps F ms ms'"
    show "eval_expr enc ms' (ME_Var n) = eval_expr enc ms (ME_Var n)"
      by (rule eval_Var_keeps[OF k lk b])
  qed
qed

lemma var_holds_has_ty: "var_holds F ms n cty mv \<Longrightarrow> val_has_ty mv cty"
  unfolding var_holds_def using mem_load_has_ty[OF venc] by blast

lemma val_atE:
  assumes "val_at F ms q gty v"
  obtains b off bs where "q = MP_Addr b off" and "b \<in> F"
    and "mem_read (MS_Mem ms) q (gsz genv enc gty) = Some bs"
    and "rep_val genv enc hmap (MS_Mem ms) gty v bs"
    and "reach_blocks genv enc (MS_Mem ms) gty v bs \<subseteq> F"
proof -
  from assms obtain bs where p: "ptr_in F q"
    and rd: "mem_read (MS_Mem ms) q (gsz genv enc gty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) gty v bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) gty v bs \<subseteq> F"
    unfolding val_at_def by blast
  from p obtain b off where q: "q = MP_Addr b off" and b: "b \<in> F" by (rule ptr_in_AddrE)
  show thesis by (rule that[OF q b rd rep reach])
qed

lemma val_at_mono: "val_at F ms q gty v \<Longrightarrow> F \<subseteq> F' \<Longrightarrow> val_at F' ms q gty v"
  unfolding val_at_def using ptr_in_mono by blast

(* The same in a memory that agrees on the blocks of F (when the states
   differ in more than keeps allows, e.g. in their variables). *)
lemma val_at_agree:
  assumes "val_at F ms q gty v" and "mem_agree F (MS_Mem ms) (MS_Mem ms')"
  shows "val_at F ms' q gty v"
proof -
  from assms(1) obtain b off bs where q: "q = MP_Addr b off" and b: "b \<in> F"
    and rd: "mem_read (MS_Mem ms) q (gsz genv enc gty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) gty v bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) gty v bs \<subseteq> F"
    by (rule val_atE)
  have ag: "blocks_agree (MS_Mem ms) (MS_Mem ms') (reach_blocks genv enc (MS_Mem ms) gty v bs)"
    using assms(2) reach unfolding blocks_agree_def mem_agree_def by blast
  have rd': "mem_read (MS_Mem ms') q (gsz genv enc gty) = Some bs"
    using mem_read_agree[OF assms(2) b] rd unfolding q by simp
  have rep': "rep_val genv enc hmap (MS_Mem ms') gty v bs" by (rule rep_val_frame[OF venc rep ag])
  have reach': "reach_blocks genv enc (MS_Mem ms') gty v bs \<subseteq> F"
    unfolding reach_blocks_agree[OF ag] by (rule reach)
  have p: "ptr_in F q" unfolding q using b by simp
  show ?thesis unfolding val_at_def using p rd' rep' reach' by blast
qed

lemma val_at_keeps:
  assumes "val_at F ms q gty v" and "keeps F ms ms'"
  shows "val_at F ms' q gty v"
  by (rule val_at_agree[OF assms(1) keeps_agree[OF assms(2)]])

lemma val_atI:
  assumes "ptr_in F q" and "mem_read (MS_Mem ms) q (gsz genv enc gty) = Some bs"
    and "rep_val genv enc hmap (MS_Mem ms) gty v bs"
    and "reach_blocks genv enc (MS_Mem ms) gty v bs \<subseteq> F"
  shows "val_at F ms q gty v"
  using assms unfolding val_at_def by blast

lemma stable_mono: "stable F ms e \<Longrightarrow> F \<subseteq> F' \<Longrightarrow> stable F' ms e"
  unfolding stable_def using keeps_mono by blast

lemma stable_keeps:
  assumes "stable F ms e" and "keeps F ms ms'"
  shows "stable F ms' e" and "eval_expr enc ms' e = eval_expr enc ms e"
proof -
  show eq: "eval_expr enc ms' e = eval_expr enc ms e" by (rule stableD[OF assms])
  show "stable F ms' e"
  proof (rule stableI)
    fix ms'' assume k: "keeps F ms' ms''"
    show "eval_expr enc ms'' e = eval_expr enc ms' e"
      unfolding eq by (rule stableD[OF assms(1) keeps_trans[OF assms(2) k]])
  qed
qed

lemma stable_Int [simp]: "stable F ms (ME_Int s b i)"
  by (simp add: stable_def)

lemma stable_PtrSize [simp]: "stable F ms ME_PtrSize"
  by (simp add: stable_def)

lemma stable_AddrOf:
  "MiniCSemantics.lookup_var ms x = Some mvar \<Longrightarrow> stable F ms (ME_AddrOf x)"
proof (rule stableI)
  fix ms' assume lk: "MiniCSemantics.lookup_var ms x = Some mvar" and k: "keeps F ms ms'"
  show "eval_expr enc ms' (ME_AddrOf x) = eval_expr enc ms (ME_AddrOf x)"
    by (rule eval_AddrOf_keeps[OF k lk])
qed

lemma stable_Unop: "stable F ms e \<Longrightarrow> stable F ms (ME_Unop op e)"
proof (rule stableI)
  fix ms' assume s: "stable F ms e" and k: "keeps F ms ms'"
  show "eval_expr enc ms' (ME_Unop op e) = eval_expr enc ms (ME_Unop op e)"
    by (simp only: eval_expr.simps stableD[OF s k])
qed

lemma stable_Binop: "stable F ms e1 \<Longrightarrow> stable F ms e2 \<Longrightarrow> stable F ms (ME_Binop op e1 e2)"
proof (rule stableI)
  fix ms' assume s1: "stable F ms e1" and s2: "stable F ms e2" and k: "keeps F ms ms'"
  show "eval_expr enc ms' (ME_Binop op e1 e2) = eval_expr enc ms (ME_Binop op e1 e2)"
    by (simp only: eval_expr.simps stableD[OF s1 k] stableD[OF s2 k])
qed

lemma stable_Cast: "stable F ms e \<Longrightarrow> stable F ms (ME_Cast cty e)"
proof (rule stableI)
  fix ms' assume s: "stable F ms e" and k: "keeps F ms ms'"
  show "eval_expr enc ms' (ME_Cast cty e) = eval_expr enc ms (ME_Cast cty e)"
    by (simp only: eval_expr.simps stableD[OF s k])
qed

lemma stable_Load:
  assumes "stable F ms p" and "eval_expr enc ms p = Some (MV_Ptr q)" and "ptr_in F q"
  shows "stable F ms (ME_Load cty p)"
proof (rule stableI)
  fix ms' assume k: "keeps F ms ms'"
  from assms(3) obtain b off where q: "q = MP_Addr b off" and b: "b \<in> F" by (rule ptr_in_AddrE)
  show "eval_expr enc ms' (ME_Load cty p) = eval_expr enc ms (ME_Load cty p)"
    by (rule eval_Load_keeps[OF k stableD[OF assms(1) k] assms(2)[unfolded q] b])
qed

lemma stable_PtrAdd:
  assumes "stable F ms p" and "stable F ms i" and "eval_expr enc ms p = Some (MV_Ptr q)" and "ptr_in F q"
  shows "stable F ms (ME_PtrAdd p i)"
proof (rule stableI)
  fix ms' assume k: "keeps F ms ms'"
  from assms(4) obtain b off where q: "q = MP_Addr b off" and b: "b \<in> F" by (rule ptr_in_AddrE)
  show "eval_expr enc ms' (ME_PtrAdd p i) = eval_expr enc ms (ME_PtrAdd p i)"
    by (rule eval_PtrAdd_keeps[OF k stableD[OF assms(1) k] stableD[OF assms(2) k] assms(3)[unfolded q] b])
qed

(* CodeGenEnv.ptr_add folds a zero literal offset away. *)
lemma stable_ptr_add:
  assumes "stable F ms p" and "stable F ms i" and "eval_expr enc ms p = Some (MV_Ptr q)" and "ptr_in F q"
  shows "stable F ms (CodeGenEnv.ptr_add p i)"
proof (cases "i = u64_lit 0")
  case True
  show ?thesis unfolding CodeGenEnv.ptr_add_def if_P[OF True] by (rule assms(1))
next
  case False
  show ?thesis unfolding CodeGenEnv.ptr_add_def if_not_P[OF False] by (rule stable_PtrAdd[OF assms])
qed

(* The two forms of a result. *)
lemma res_ok_scalarD:
  assumes "res_ok F st ms e ty v" and "scalar_ty ty = Some cty"
  obtains mv where "scalar_val hmap v = Some mv" and "val_has_ty mv cty"
    and "eval_expr enc ms e = Some mv" and "stable F ms e"
  using assms unfolding res_ok_def by auto

lemma res_ok_scalarI:
  assumes "scalar_ty ty = Some cty" and "scalar_val hmap v = Some mv" and "val_has_ty mv cty"
    and "eval_expr enc ms e = Some mv" and "stable F ms e"
  shows "res_ok F st ms e ty v"
  using assms unfolding res_ok_def by auto

lemma res_ok_placeD: "res_ok F st ms e ty v \<Longrightarrow> scalar_ty ty = None \<Longrightarrow> place_ok F st ms e ty v"
  unfolding res_ok_def by simp

lemma res_ok_placeI: "place_ok F st ms e ty v \<Longrightarrow> scalar_ty ty = None \<Longrightarrow> res_ok F st ms e ty v"
  unfolding res_ok_def by simp

lemma place_okE:
  assumes "place_ok F st ms e ty v"
  obtains q where "eval_expr enc ms e = Some (MV_Ptr q)" and "val_at F ms q (ity st ty) v" and "stable F ms e"
  using assms unfolding place_ok_def by blast

lemma place_okI:
  assumes "eval_expr enc ms e = Some (MV_Ptr q)" and "val_at F ms q (ity st ty) v" and "stable F ms e"
  shows "place_ok F st ms e ty v"
  using assms unfolding place_ok_def by blast

lemma place_ok_mono:
  assumes "place_ok F st ms e ty v" and "F \<subseteq> F'"
  shows "place_ok F' st ms e ty v"
proof -
  from assms(1) obtain q where ev: "eval_expr enc ms e = Some (MV_Ptr q)"
    and va: "val_at F ms q (ity st ty) v" and s: "stable F ms e" by (rule place_okE)
  show ?thesis by (rule place_okI[OF ev val_at_mono[OF va assms(2)] stable_mono[OF s assms(2)]])
qed

lemma place_ok_keeps:
  assumes "place_ok F st ms e ty v" and "keeps F ms ms'"
  shows "place_ok F st ms' e ty v"
proof -
  from assms(1) obtain q where ev: "eval_expr enc ms e = Some (MV_Ptr q)"
    and va: "val_at F ms q (ity st ty) v" and s: "stable F ms e" by (rule place_okE)
  have ev': "eval_expr enc ms' e = Some (MV_Ptr q)" unfolding stableD[OF s assms(2)] by (rule ev)
  show ?thesis by (rule place_okI[OF ev' val_at_keeps[OF va assms(2)] stable_keeps(1)[OF s assms(2)]])
qed

lemma res_ok_mono:
  assumes "res_ok F st ms e ty v" and "F \<subseteq> F'"
  shows "res_ok F' st ms e ty v"
proof (cases "scalar_ty ty")
  case None
  show ?thesis by (rule res_ok_placeI[OF place_ok_mono[OF res_ok_placeD[OF assms(1) None] assms(2)] None])
next
  case (Some cty)
  from res_ok_scalarD[OF assms(1) Some] obtain mv where sv: "scalar_val hmap v = Some mv"
    and ht: "val_has_ty mv cty" and ev: "eval_expr enc ms e = Some mv" and s: "stable F ms e" by blast
  show ?thesis by (rule res_ok_scalarI[OF Some sv ht ev stable_mono[OF s assms(2)]])
qed

lemma res_ok_keeps:
  assumes "res_ok F st ms e ty v" and "keeps F ms ms'"
  shows "res_ok F st ms' e ty v"
proof (cases "scalar_ty ty")
  case None
  show ?thesis by (rule res_ok_placeI[OF place_ok_keeps[OF res_ok_placeD[OF assms(1) None] assms(2)] None])
next
  case (Some cty)
  from res_ok_scalarD[OF assms(1) Some] obtain mv where sv: "scalar_val hmap v = Some mv"
    and ht: "val_has_ty mv cty" and ev: "eval_expr enc ms e = Some mv" and s: "stable F ms e" by blast
  have ev': "eval_expr enc ms' e = Some mv" unfolding stableD[OF s assms(2)] by (rule ev)
  show ?thesis by (rule res_ok_scalarI[OF Some sv ht ev' stable_keeps(1)[OF s assms(2)]])
qed

(* A scalar type is its own instance. *)
lemma scalar_ty_ity: "scalar_ty ty = Some cty \<Longrightarrow> apply_subst tyargs ty = ty"
  by (cases ty) simp_all

(* The value at a place of scalar type is loaded from it. *)
lemma val_at_scalar_load:
  assumes "val_at F ms q gty v" and "scalar_ty gty = Some cty"
  obtains mv where "scalar_val hmap v = Some mv" and "val_has_ty mv cty"
    and "mem_load enc (MS_Mem ms) cty q = Some mv"
proof -
  from assms(1) obtain bs where rd: "mem_read (MS_Mem ms) q (gsz genv enc gty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) gty v bs"
    unfolding val_at_def by blast
  from rep_val_scalar[OF assms(2) rep] obtain mv where sv: "scalar_val hmap v = Some mv"
    and ht: "val_has_ty mv cty" and "bs = encode_val enc mv" by blast
  have ld: "mem_load enc (MS_Mem ms) cty q = Some mv"
    using rep_val_scalar_load[OF venc assms(2) rep rd] sv by simp
  show thesis by (rule that[OF sv ht ld])
qed

(* load_at: the result of a term from a place of its value. *)
lemma place_ok_load_at:
  assumes "place_ok F st ms p ty v"
  shows "res_ok F st ms (load_at ty p) ty v"
proof (cases "scalar_ty ty")
  case None
  have la: "load_at ty p = p" by (simp add: load_at_def None)
  show ?thesis unfolding la by (rule res_ok_placeI[OF assms None])
next
  case (Some cty)
  have la: "load_at ty p = ME_Load cty p" by (simp add: load_at_def Some)
  from assms obtain q where ev: "eval_expr enc ms p = Some (MV_Ptr q)"
    and va: "val_at F ms q (ity st ty) v" and s: "stable F ms p" by (rule place_okE)
  have ity: "ity st ty = ty" by (rule scalar_ty_ity[OF Some])
  from val_at_scalar_load[OF va[unfolded ity] Some] obtain mv where sv: "scalar_val hmap v = Some mv"
    and ht: "val_has_ty mv cty" and ld: "mem_load enc (MS_Mem ms) cty q = Some mv" by blast
  have pin: "ptr_in F q" using va unfolding val_at_def by blast
  have ev': "eval_expr enc ms (ME_Load cty p) = Some mv" using ev ld by simp
  show ?thesis unfolding la by (rule res_ok_scalarI[OF Some sv ht ev' stable_Load[OF s ev pin]])
qed

(* A scalar value held in a variable is a place of the value: the block of
   the variable. *)
lemma var_holds_val_at:
  assumes "MiniCSemantics.lookup_var ms n = Some (MVar_Scalar cty b)"
    and "mem_load enc (MS_Mem ms) cty (MP_Addr b 0) = Some mv"
    and "scalar_ty gty = Some cty" and "scalar_val hmap v = Some mv"
    and "value_has_type genv v gty" and "b \<in> F"
  shows "val_at F ms (MP_Addr b 0) gty v"
proof -
  from mem_load_read[OF assms(2)] obtain bs where
    rd: "mem_read (MS_Mem ms) (MP_Addr b 0) (ty_width enc cty) = Some bs"
    and dec: "decode_val enc cty bs = Some mv" by blast
  have bs: "bs = encode_val enc mv" by (rule decode_val_bytes[OF venc dec, symmetric])
  have w: "ty_width enc cty = gsz genv enc gty" by (rule scalar_ty_width[OF assms(3)])
  have shape: "case v of CV_Bool _ \<Rightarrow> gty = CoreTy_Bool
               | CV_FiniteInt s' b' i' \<Rightarrow> gty = CoreTy_FiniteInt s' b' \<and> int_fits s' b' i'
               | CV_Extern n' l' _ \<Rightarrow> gty = CoreTy_Extern n' l'
               | _ \<Rightarrow> False"
    using assms(4,5) by (cases v) simp_all
  have rep: "rep_val genv enc hmap (MS_Mem ms) gty v bs"
    unfolding bs by (rule rep_val_scalar_I[OF assms(4) shape])
  have reach: "reach_blocks genv enc (MS_Mem ms) gty v bs = {}"
    by (rule reach_blocks_scalar[OF assms(3) rep])
  show ?thesis by (rule val_atI[OF _ rd[unfolded w] rep]) (simp_all add: reach assms(6))
qed


section \<open>Interface: sizes\<close>

(* The generator computes sizes in the environment of the function body;
   the relation measures them in the module's. They are the same. *)
lemma fr_type_size:
  "frame_rel cg fm st ms \<Longrightarrow> type_size (CG_TyEnv cg) P' sz ty = type_size genv P' sz ty"
  using fr_tables same_tables_type_size by blast

(* The size parameters of the type variables of a well-kinded type hold
   the actual sizes. *)
lemma fr_size_param:
  assumes "frame_rel cg fm st ms" and "is_well_kinded (CG_TyEnv cg) ty" and "T \<in> type_tyvars ty"
  shows "var_holds (FM_Foot fm) ms (size_param T) CTy_U64 (MV_U64 (int (asz st T)))"
proof -
  have "T |\<in>| TE_TypeVars (CG_TyEnv cg)"
    using is_well_kinded_type_tyvars_subset[OF assms(2)] assms(3) by blast
  then show ?thesis using fr_sizes[OF assms(1)] unfolding sizes_rel_def by blast
qed

(* So they evaluate to the actual sizes, in every state that keeps the
   footprint. *)
lemma fr_tv_eval_keeps:
  assumes "frame_rel cg fm st ms" and "is_well_kinded (CG_TyEnv cg) ty" and "keeps (FM_Foot fm) ms ms'"
  shows "tv_eval enc ms' size_tv (asz st) ty"
  unfolding tv_eval_def size_tv_def
proof
  fix T assume T: "T \<in> type_tyvars ty"
  show "eval_expr enc ms' (ME_Var (size_param T)) = Some (MV_U64 (int (asz st T)))"
    by (rule var_holds_eval(1)[OF var_holds_keeps[OF fr_size_param[OF assms(1,2) T] assms(3)]])
qed

(* The size parameters evaluate to the actual sizes. *)
lemma fr_tv_eval:
  assumes "frame_rel cg fm st ms" and "is_well_kinded (CG_TyEnv cg) ty"
  shows "tv_eval enc ms size_tv (asz st) ty"
  by (rule fr_tv_eval_keeps[OF assms keeps_refl])

(* The size expression of a type evaluates to the size of its instance,
   and depends only on the footprint. *)
lemma eval_cg_size:
  assumes "frame_rel cg fm st ms" and "is_well_kinded (CG_TyEnv cg) ty" and "szok st ty"
  shows "eval_expr enc ms (cg_size cg ty) = Some (MV_U64 (int (gsz genv enc (ity st ty))))"
    and "stable (FM_Foot fm) ms (cg_size cg ty)"
proof -
  have sf: "size_fits (CG_TyEnv cg) (enc_ptr_size enc) (asz st) ty"
    using assms(3) unfolding szok_def same_tables_size_fits[OF fr_tables[OF assms(1)]] .
  have ev: "eval_expr enc ms' (cg_size cg ty) = Some (MV_U64 (int (gsz genv enc (ity st ty))))"
    if k: "keeps (FM_Foot fm) ms ms'" for ms'
  proof -
    have "eval_expr enc ms' (size_expr (CG_TyEnv cg) size_tv ty)
          = Some (MV_U64 (int (type_size (CG_TyEnv cg) (enc_ptr_size enc) (asz st) ty)))"
      by (rule size_expr_eval[OF venc sf fr_tv_eval_keeps[OF assms(1,2) k]])
    then show ?thesis
      by (simp only: cg_size_def size_of_def gsz_ity fr_type_size[OF assms(1)])
  qed
  show here: "eval_expr enc ms (cg_size cg ty) = Some (MV_U64 (int (gsz genv enc (ity st ty))))"
    by (rule ev[OF keeps_refl])
  show "stable (FM_Foot fm) ms (cg_size cg ty)"
    by (rule stableI) (simp only: ev here)
qed

lemma gsz_fits: "szok st ty \<Longrightarrow> gsz genv enc (ity st ty) < u64_max"
  unfolding szok_def gsz_ity by (rule size_fits_lt)

(* The offset of a field. *)
lemma ity_Record: "ity st (CoreTy_Record flds) = CoreTy_Record (map (\<lambda>(n, t). (n, ity st t)) flds)"
  by simp

lemma field_offset_ity:
  "field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) (map (\<lambda>(n, t). (n, ity st t)) flds) f
   = field_offset genv (enc_ptr_size enc) (asz st) flds f"
  unfolding field_offset_def by (induction flds) (auto simp: gsz_ity)

lemma eval_field_off:
  assumes "frame_rel cg fm st ms" and "is_well_kinded (CG_TyEnv cg) (CoreTy_Record flds)"
    and "szok st (CoreTy_Record flds)"
  shows "eval_expr enc ms (field_off (CG_TyEnv cg) flds f)
         = Some (MV_U64 (int (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) (map (\<lambda>(n, t). (n, ity st t)) flds) f)))"
    and "stable (FM_Foot fm) ms (field_off (CG_TyEnv cg) flds f)"
proof -
  let ?off = "field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) (map (\<lambda>(n, t). (n, ity st t)) flds) f"
  have sf: "size_fits (CG_TyEnv cg) (enc_ptr_size enc) (asz st) (CoreTy_Record flds)"
    using assms(3) unfolding szok_def same_tables_size_fits[OF fr_tables[OF assms(1)]] .
  have off: "field_offset (CG_TyEnv cg) (enc_ptr_size enc) (asz st) flds f = ?off"
    unfolding field_offset_ity unfolding field_offset_def fr_type_size[OF assms(1)] ..
  have ev: "eval_expr enc ms' (field_off (CG_TyEnv cg) flds f) = Some (MV_U64 (int ?off))"
    if k: "keeps (FM_Foot fm) ms ms'" for ms'
    unfolding field_off_def off[symmetric]
    by (rule field_offset_expr_eval[OF venc sf fr_tv_eval_keeps[OF assms(1,2) k]])
  show here: "eval_expr enc ms (field_off (CG_TyEnv cg) flds f) = Some (MV_U64 (int ?off))"
    by (rule ev[OF keeps_refl])
  show "stable (FM_Foot fm) ms (field_off (CG_TyEnv cg) flds f)"
    by (rule stableI) (simp only: ev here)
qed

(* The size of a buffer declaration: at least the size, and not zero. *)
lemma eval_buf_size:
  assumes "eval_expr enc ms e = Some (MV_U64 (int n))" and "n < u64_max"
  obtains k where "eval_size enc ms (buf_size e) = Some k" and "k \<noteq> 0" and "n \<le> k"
proof (cases "expr_positive e")
  case True
  have pos: "0 < int n" by (rule expr_positive_eval[OF venc True assms(1)])
  have "eval_size enc ms (buf_size e) = Some n"
    unfolding buf_size_def if_P[OF True] eval_size_def eval_int_def assms(1) by simp
  then show thesis by (rule that) (use pos in simp_all)
next
  case False
  obtain k where k: "k = max 1 n" by simp
  have one: "eval_expr enc ms (u64_lit 1) = Some (MV_U64 (int 1))"
    by (rule eval_u64_lit_Some) (simp add: u64_max_def)
  have ev: "eval_expr enc ms (e_max (u64_lit 1) e) = Some (MV_U64 (int k))"
    unfolding k by (rule eval_e_max[OF one assms(1) _ assms(2)]) (simp add: u64_max_def)
  have "eval_size enc ms (buf_size e) = Some k"
    unfolding buf_size_def if_not_P[OF False] eval_size_def eval_int_def ev by simp
  then show thesis by (rule that) (simp_all add: k)
qed


end

end
