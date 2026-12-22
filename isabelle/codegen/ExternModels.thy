theory ExternModels
  imports ExternRep DefaultValue RepValUnalloc RepValUpdate "../minic/MiniCExample"
begin

(* ========================================================================== *)
(* Honest models satisfy extern_rep                                           *)
(* (minic/DESIGN.md, section 6.2)                                             *)
(* ========================================================================== *)

(* extern_rep (ExternRep.thy) is a hypothesis of the simulation theorem. If
   it asked too much of a model the theorem would say nothing about the C
   functions that exist, and no proof that uses the hypothesis would show
   it. This theory is the check: for six extern functions, each chosen for
   a clause of the hypothesis, a Core function with extern_fun_contract and
   a MiniC model that does what the C function does, related by extern_rep.

   The hypothesis asks nothing where the Core function is not defined. For
   each Core function a lemma says where it is defined (.._defined): three
   of them everywhere, free_array, alloc_array and incr_both where their
   `requires` hold.

   The same pairs satisfy extern_no_leak, the hypothesis of the theorems
   about leaks (the last section).

   The theory is not imported by the simulation. *)


section \<open>Helpers\<close>

lemma frame_kept_refl: "frame_kept R X mem mem"
  unfolding frame_kept_def by simp

lemma drop_ghost_all:
  assumes "\<forall>g \<in> set flags. g = NotGhost" and "length xs \<le> length flags"
  shows "drop_ghost flags xs = xs"
proof -
  have f: "filter (\<lambda>(gh, _). gh = NotGhost) (zip flags xs) = zip flags xs"
    by (rule filter_True) (use assms(1) in \<open>auto dest: set_zip_leftD\<close>)
  have "map snd (zip flags xs) = xs" using assms(2)
  proof (induction flags arbitrary: xs)
    case (Cons g gs)
    then show ?case by (cases xs) auto
  qed simp
  then show ?thesis by (simp add: drop_ghost_def f)
qed

(* A function without ghost parameters that hands back, where it is defined,
   at most one new value for each ref parameter is ghost independent. *)
lemma ghost_independentI:
  fixes E :: "'w ExternFunc"
  assumes ng: "\<forall>p \<in> set (FI_TmArgs info). snd (snd p) = NotGhost"
    and len: "\<And>w tys vals w' us r. E w tys vals = Some (w', us, r)
                \<Longrightarrow> length us \<le> length (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs info))"
  shows "extern_fun_ghost_independent info E"
  unfolding extern_fun_ghost_independent_def
proof (intro allI impI)
  fix world :: 'w and tys :: "CoreType list" and vals :: "CoreValue list"
  assume l: "length vals = length (FI_TmArgs info)"
  have dv: "drop_ghost (param_ghost_flags info) vals = vals"
    by (rule drop_ghost_all) (use ng l in \<open>auto simp: param_ghost_flags_def split_beta\<close>)
  show "E world tys (drop_ghost (param_ghost_flags info) vals)
          = map_option (\<lambda>(newWorld, refUpdates, retVal).
                (newWorld, drop_ghost (ref_param_ghost_flags info) refUpdates, retVal))
              (E world tys vals)"
  proof (cases "E world tys vals")
    case None
    then show ?thesis by (simp add: dv)
  next
    case (Some res)
    obtain w' us r where res: "res = (w', us, r)" by (cases res)
    have du: "drop_ghost (ref_param_ghost_flags info) us = us"
      by (rule drop_ghost_all)
         (use ng len[OF Some[unfolded res]] in \<open>auto simp: ref_param_ghost_flags_def split_beta\<close>)
    show ?thesis by (simp add: dv Some res du)
  qed
qed

(* The results of a function with one ref parameter and the unit type. *)
lemma results_rep_one_unit:
  assumes "ref_params info = [i]" and "ret_kind (FI_ReturnType info) = RK_Unit"
    and "mem_read mem' (ref_ptr info argVals 0) (gsz env enc (ref_ty info tys 0)) = Some bs"
    and "rep_val env enc hmap mem' (ref_ty info tys 0) u bs"
    and "val_owned env enc mem' (ref_ty info tys 0) u bs"
    and "piece_reach env enc mem' (ref_ty info tys 0) u bs
           \<subseteq> pieces_X (call_pieces env enc info tys vs mem retArgs argVals) \<union> {MM_Next mem ..}"
    and "\<not> is_complete_type (ref_ty info tys 0)
           \<Longrightarrow> mem_read mem (ref_ptr info argVals 0) (gsz env enc (ref_ty info tys 0)) = Some bs"
  shows "results_rep env enc hmap info tys vs mem mem' retArgs argVals [u] (CV_Record []) None"
  unfolding results_rep_def assms(1,2) using assms(3-7) by auto

(* The empty allocatable array is represented by a descriptor of zero
   bytes, in any memory; it reaches no block. *)
lemma empty_alloc_array_rep:
  assumes venc: "valid_encoding enc"
  shows "rep_val env enc hmap mem (CoreTy_Array ty [CoreDim_Allocatable]) (CV_Array al [0] fmempty)
           (replicate (enc_ptr_size enc + 8) (MB_Byte 0))"
    and "reach_blocks env enc mem (CoreTy_Array ty [CoreDim_Allocatable]) (CV_Array al [0] fmempty)
           (replicate (enc_ptr_size enc + 8) (MB_Byte 0)) = {}"
    and "val_owned env enc mem (CoreTy_Array ty [CoreDim_Allocatable]) (CV_Array al [0] fmempty)
           (replicate (enc_ptr_size enc + 8) (MB_Byte 0))"
proof -
  let ?P = "enc_ptr_size enc"
  let ?bs = "replicate (?P + 8) (MB_Byte 0)"
  have nf: "\<not> dims_all_fixed [CoreDim_Allocatable]" by (simp add: dims_all_fixed_def)
  have tk: "take ?P ?bs = encode_ptr enc MP_Null" by simp
  have dp: "decode_ptr enc (take ?P ?bs) = Some MP_Null"
    unfolding tk by (rule decode_ptr_encode_ptr[OF venc])
  have dd: "desc_dims_ok enc [0] ?bs"
    using desc_dims_ok_zero[OF venc, of 1] by (simp add: desc_size_def)
  show "rep_val env enc hmap mem (CoreTy_Array ty [CoreDim_Allocatable]) (CV_Array al [0] fmempty) ?bs"
    using nf tk dd by (simp add: sizes_valid_def sizes_count_def desc_size_def u64_max_def)
  show "reach_blocks env enc mem (CoreTy_Array ty [CoreDim_Allocatable]) (CV_Array al [0] fmempty) ?bs = {}"
    using nf dp by simp
  show "val_owned env enc mem (CoreTy_Array ty [CoreDim_Allocatable]) (CV_Array al [0] fmempty) ?bs"
    using nf dp by simp
qed


section \<open>print_i32: no region, the world changes\<close>

(* extern function print_i32(i: i32) of Test.b: one by-value i32 argument,
   unit result, the world extended by the printed line.

   The signature here is impure (FI_Impure = True), as a function that
   changes the world has to be (extern_fun_respects_purity). Test.b
   declares print_i32 without `impure` (as it does the other print
   functions, and Console.b its own); that declaration is expected to
   change. *)
definition print_i32_info :: FunInfo where
  "print_i32_info = \<lparr> FI_TyArgs = [], FI_TmArgs = [(CoreTy_FiniteInt Signed IntBits_32, Var, NotGhost)],
                      FI_ReturnType = CoreTy_Record [], FI_Ghost = NotGhost, FI_Impure = True,
                      FI_Requires = [], FI_Ensures = [] \<rparr>"

definition print_i32_core :: "ExampleWorld ExternFunc" where
  "print_i32_core w tys vs =
    (case vs of [CV_FiniteInt _ _ i] \<Rightarrow> Some (w @ int_to_string i @ newline, [], CV_Record [])
     | _ \<Rightarrow> Some (w, [], CV_Record []))"

lemma print_i32_core_shape: "\<exists>w'. print_i32_core w tys vs = Some (w', [], CV_Record [])"
  unfolding print_i32_core_def by (simp split: list.split CoreValue.split)

(* The function is defined at every input. *)
lemma print_i32_core_defined: "print_i32_core w tys vs \<noteq> None"
  using print_i32_core_shape[of w tys vs] by auto

lemma print_i32_contract: "extern_fun_contract env print_i32_info print_i32_core"
  unfolding extern_fun_contract_def
proof (intro conjI)
  show "extern_fun_well_typed env print_i32_info print_i32_core"
    unfolding extern_fun_well_typed_def Let_def
  proof (intro allI impI)
    fix world tys vals newWorld refUpdates retVal
    assume "print_i32_core world tys vals = Some (newWorld, refUpdates, retVal)"
    with print_i32_core_shape[of world tys vals]
    have r: "refUpdates = []" "retVal = CV_Record []" by auto
    show "value_has_type env retVal
            (apply_subst (fmap_of_list (zip (FI_TyArgs print_i32_info) tys)) (FI_ReturnType print_i32_info)) \<and>
          list_all2 (value_has_type env) refUpdates
            (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs print_i32_info) tys)) ty)
                 (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs print_i32_info)))"
      unfolding r by (simp add: print_i32_info_def)
  qed
  show "extern_fun_respects_purity print_i32_info print_i32_core"
    unfolding extern_fun_respects_purity_def by (simp add: print_i32_info_def)
  show "extern_fun_ghost_independent print_i32_info print_i32_core"
  proof (rule ghost_independentI)
    show "\<forall>p \<in> set (FI_TmArgs print_i32_info). snd (snd p) = NotGhost" by (simp add: print_i32_info_def)
    fix w tys vals w' us r
    assume "print_i32_core w tys vals = Some (w', us, r)"
    with print_i32_core_shape[of w tys vals]
    show "length us \<le> length (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs print_i32_info))"
      by auto
  qed
qed

lemma print_i32_extern_rep:
  "extern_rep env enc hmap print_i32_info print_i32_core print_int_model"
  unfolding extern_rep_def
proof (intro allI impI)
  fix w tys vs mem retArgs argVals w' refUpds ret
  assume tl: "length tys = length (FI_TyArgs print_i32_info)"
    and T: "list_all2 (value_has_type env) vs (map fst (inst_param_types print_i32_info tys))"
    and wf: "mem_wf mem"
    and A: "args_rep env enc hmap print_i32_info tys vs mem retArgs argVals"
    and call: "print_i32_core w tys vs = Some (w', refUpds, ret)"
  have tys: "tys = []" using tl by (simp add: print_i32_info_def)
  have ptys: "inst_param_types print_i32_info tys = [(CoreTy_FiniteInt Signed IntBits_32, Var)]"
    by (simp add: inst_param_types_def print_i32_info_def)
  have rk: "ret_kind (FI_ReturnType print_i32_info) = RK_Unit" by (simp add: print_i32_info_def ret_kind_def)
  have rp: "ref_params print_i32_info = []" by (simp add: ref_params_def print_i32_info_def)
  have nbp: "\<not> param_by_ptr (CoreTy_FiniteInt Signed IntBits_32) Var" by (simp add: param_by_ptr_def)
  have tm: "FI_TmArgs print_i32_info = [(CoreTy_FiniteInt Signed IntBits_32, Var, NotGhost)]"
    by (simp add: print_i32_info_def)
  from A have lv: "length vs = 1" and la: "length argVals = 1" and ra: "retArgs = []"
    and ar: "arg_rep env enc hmap (pieces_R (call_pieces env enc print_i32_info tys vs mem retArgs argVals))
               (pieces_X (call_pieces env enc print_i32_info tys vs mem retArgs argVals)) mem
               (CoreTy_FiniteInt Signed IntBits_32) Var (CoreTy_FiniteInt Signed IntBits_32) (vs ! 0) (argVals ! 0)"
    unfolding args_rep_def Let_def rk tm ptys by auto
  from lv obtain v where vs: "vs = [v]" by (auto simp: length_Suc_conv)
  from la obtain a where av: "argVals = [a]" by (auto simp: length_Suc_conv)
  from ar have sv: "scalar_val hmap v = Some a" unfolding arg_rep_def vs av using nbp by simp
  from T obtain i where v: "v = CV_FiniteInt Signed IntBits_32 i"
    unfolding vs ptys by (cases v) auto
  from sv have a: "a = MV_Int Signed IntBits_32 i" unfolding v by simp
  have "print_i32_core w tys vs = Some (w @ int_to_string i @ newline, [], CV_Record [])"
    unfolding print_i32_core_def vs v by simp
  with call have E: "w' = w @ int_to_string i @ newline" "refUpds = []" "ret = CV_Record []" by simp_all
  have M: "print_int_model w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
           = Some (w @ int_to_string i @ newline, mem, None)"
    unfolding print_int_model_def ra tys av a by simp
  have res: "results_rep env enc hmap print_i32_info tys vs mem mem retArgs argVals [] (CV_Record []) None"
    unfolding results_rep_def rp rk by simp
  show "\<exists>mem' r. print_int_model w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
                     = Some (w', mem', r)
             \<and> frame_kept (pieces_R (call_pieces env enc print_i32_info tys vs mem retArgs argVals))
                          (pieces_X (call_pieces env enc print_i32_info tys vs mem retArgs argVals)) mem mem'
             \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
             \<and> results_rep env enc hmap print_i32_info tys vs mem mem' retArgs argVals refUpds ret r"
    unfolding E
    using M frame_kept_refl res wf by (intro exI[of _ mem] exI[of _ None]) simp
qed


section \<open>free_array: a block of the piece is freed, the descriptor is written\<close>

(* extern function free_array<T>(ref array: T[*]) of Test.b. The Core
   function hands back the empty array. The model frees the block that the
   descriptor points to and writes zero bytes over the descriptor. *)
definition free_array_info :: FunInfo where
  "free_array_info = \<lparr> FI_TyArgs = [''T''],
                       FI_TmArgs = [(CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable], Ref, NotGhost)],
                       FI_ReturnType = CoreTy_Record [], FI_Ghost = NotGhost, FI_Impure = False,
                       FI_Requires = [], FI_Ensures = [] \<rparr>"

definition free_array_core :: "'w ExternFunc" where
  "free_array_core w tys vs =
    (if \<exists>al sizes elems u. vs = [CV_Array al sizes elems] \<and> u \<in> fmran' elems \<and> is_allocated (\<lambda>_ _ _. False) u
     then None
     else Some (w, [CV_Array True [0] fmempty], CV_Record []))"

(* The function is defined exactly where no element of the array holds an
   allocated array (the `requires` of the declaration in Test.b: the C
   function frees the data of the array and nothing that an element owns,
   so on any other array it would lose the elements' blocks). An extern
   handle is not looked at: the function is not given the state's oracle,
   and a handle has no block. *)
lemma free_array_core_defined:
  "free_array_core w tys vs \<noteq> None
   \<longleftrightarrow> \<not> (\<exists>al sizes elems u. vs = [CV_Array al sizes elems] \<and> u \<in> fmran' elems \<and> is_allocated (\<lambda>_ _ _. False) u)"
  by (simp add: free_array_core_def)

lemma free_array_core_shape:
  assumes "free_array_core w tys vs = Some (w', us, r)"
  shows "w' = w" and "us = [CV_Array True [0] fmempty]" and "r = CV_Record []"
  using assms unfolding free_array_core_def by (auto split: if_splits)

lemma empty_alloc_array_typed:
  assumes "is_well_kinded env ty" and "type_tyvars ty = {}"
  shows "value_has_type env (CV_Array True [0] fmempty) (CoreTy_Array ty [CoreDim_Allocatable])"
  using assms
  by (auto simp: allocatable_dims_def array_dims_well_kinded_def fmap_matches_sizes_def sizes_valid_def)

lemma free_array_contract: "extern_fun_contract env free_array_info (free_array_core :: 'w ExternFunc)"
  unfolding extern_fun_contract_def
proof (intro conjI)
  show "extern_fun_well_typed env free_array_info (free_array_core :: 'w ExternFunc)"
    unfolding extern_fun_well_typed_def Let_def
  proof (intro allI impI, elim conjE)
    fix world newWorld :: 'w and tys :: "CoreType list" and vals refUpdates :: "CoreValue list"
      and retVal :: CoreValue
    assume len: "length tys = length (FI_TyArgs free_array_info)"
      and tys_ok: "\<forall>ty' \<in> set tys. type_tyvars ty' = {} \<and> is_well_kinded env ty'"
      and call: "free_array_core world tys vals = Some (newWorld, refUpdates, retVal)"
    from len obtain ty where tys: "tys = [ty]" by (auto simp: free_array_info_def length_Suc_conv)
    from tys_ok tys have gr: "type_tyvars ty = {}" and wk: "is_well_kinded env ty" by simp_all
    show "value_has_type env retVal
            (apply_subst (fmap_of_list (zip (FI_TyArgs free_array_info) tys)) (FI_ReturnType free_array_info)) \<and>
          list_all2 (value_has_type env) refUpdates
            (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs free_array_info) tys)) ty)
                 (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs free_array_info)))"
      using empty_alloc_array_typed[OF wk gr] free_array_core_shape[OF call] by (auto simp: free_array_info_def tys)
  qed
  show "extern_fun_respects_purity free_array_info (free_array_core :: 'w ExternFunc)"
    unfolding extern_fun_respects_purity_def by (auto dest: free_array_core_shape)
  show "extern_fun_ghost_independent free_array_info (free_array_core :: 'w ExternFunc)"
    by (rule ghost_independentI) (auto simp: free_array_info_def dest: free_array_core_shape)
qed

lemma free_array_extern_rep:
  assumes venc: "valid_encoding enc"
  shows "extern_rep env enc hmap free_array_info (free_array_core :: ExampleWorld ExternFunc) (free_array_model enc)"
  unfolding extern_rep_def
proof (intro allI impI)
  fix w w' :: ExampleWorld and tys vs mem retArgs argVals refUpds ret
  assume tl: "length tys = length (FI_TyArgs free_array_info)"
    and tyok: "\<forall>ty \<in> set tys. type_tyvars ty = {} \<and> is_well_kinded env ty \<and> is_complete_type ty \<and> math_free ty
                               \<and> gsz env enc ty < u64_max"
    and T: "list_all2 (value_has_type env) vs (map fst (inst_param_types free_array_info tys))"
    and wf: "mem_wf mem"
    and A: "args_rep env enc hmap free_array_info tys vs mem retArgs argVals"
    and call: "free_array_core w tys vs = Some (w', refUpds, ret)"
  note E = free_array_core_shape[OF call]
  let ?P = "enc_ptr_size enc"
  let ?Z = "replicate (?P + 8) (MB_Byte 0)"
  from tl obtain ty where tys: "tys = [ty]" by (auto simp: free_array_info_def length_Suc_conv)
  let ?aty = "CoreTy_Array ty [CoreDim_Allocatable]"
  have tm: "FI_TmArgs free_array_info = [(CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable], Ref, NotGhost)]"
    by (simp add: free_array_info_def)
  have ptys: "inst_param_types free_array_info tys = [(?aty, Ref)]"
    by (simp add: inst_param_types_def free_array_info_def tys)
  have rk: "ret_kind (FI_ReturnType free_array_info) = RK_Unit" by (simp add: free_array_info_def ret_kind_def)
  have rp: "ref_params free_array_info = [0]" by (simp add: ref_params_def free_array_info_def)
  have nf: "\<not> dims_all_fixed [CoreDim_Allocatable]" by (simp add: dims_all_fixed_def)
  have sz: "gsz env enc ?aty = ?P + 8" using nf by (simp add: desc_size_def)
  have cty: "is_complete_type ?aty" using tyok tys by simp
  have bp: "param_by_ptr (CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable]) Ref" by (simp add: param_by_ptr_def)
  define pcs where "pcs = call_pieces env enc free_array_info tys vs mem retArgs argVals"
  from A have lv: "length vs = 1" and la: "length argVals = 1" and ra: "retArgs = []"
    and ar: "arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem
               (CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable]) Ref ?aty (vs ! 0) (argVals ! 0)"
    and ap: "pieces_apart pcs"
    unfolding args_rep_def Let_def rk tm ptys pcs_def[symmetric] by auto
  from lv obtain v where vs: "vs = [v]" by (auto simp: length_Suc_conv)
  from la obtain a where av: "argVals = [a]" by (auto simp: length_Suc_conv)
  from ar[unfolded arg_rep_def vs av] bp obtain b off bs where a: "a = MV_Ptr (MP_Addr b off)"
    and rd0: "mem_read mem (MP_Addr b off) (gsz env enc ?aty) = Some bs"
    and rep: "rep_val env enc hmap mem ?aty v bs"
    by auto
  note rd = rd0[unfolded sz]
  let ?X = "reach_blocks env enc mem ?aty v bs"
  have rt0: "ref_ty free_array_info tys 0 = ?aty" by (simp add: ref_ty_def ptys rp)
  have rv0: "ref_val free_array_info vs 0 = v" by (simp add: ref_val_def rp vs)
  have rq0: "ref_ptr free_array_info argVals 0 = MP_Addr b off" by (simp add: ref_ptr_def rp av a)
  have pp: "ptr_piece env enc mem ?aty v (MP_Addr b off) = ((MP_Addr b off, ?P + 8), ?X)"
    unfolding ptr_piece_def rd0 option.case piece_range_def piece_reach_def
    using cty nf by (simp add: desc_size_def)
  have pc: "pcs = [((MP_Addr b off, ?P + 8), ?X)]"
    unfolding pcs_def call_pieces_def ra rp by (simp add: rt0 rv0 rq0 pp)
  have R: "pieces_R pcs = {(MP_Addr b off, ?P + 8)}" and X: "pieces_X pcs = ?X"
    unfolding pc by (simp_all add: pieces_R_def pieces_X_def)
  from ap have bX: "b \<notin> ?X" unfolding pieces_apart_def X unfolding pc by simp
  from mem_read_Some_block[OF rd] obtain data where
    lkb: "fmlookup (MM_Blocks mem) b = Some data" and bnd: "off + (?P + 8) \<le> length data"
    by auto
  from T obtain al sizes elems where v: "v = CV_Array al sizes elems"
    unfolding vs ptys by (cases v) auto
  \<comment> \<open>what the model does after the block was freed (m1): the descriptor is zeroed\<close>
  have tail: "\<exists>mem' r. free_array_model enc w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
                          = Some (w, mem', r)
               \<and> frame_kept (pieces_R pcs) (pieces_X pcs) mem mem'
               \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
               \<and> results_rep env enc hmap free_array_info tys vs mem mem' retArgs argVals
                     [CV_Array True [0] fmempty] (CV_Record []) r"
    if ld: "mem_load enc mem CTy_CharPtr (MP_Addr b off) = Some (MV_Ptr p)"
      and fr: "(case p of MP_Null \<Rightarrow> Some mem
                | MP_Addr blk o' \<Rightarrow> if o' = 0 then mem_free mem blk else None) = Some m1"
      and nx1: "MM_Next m1 = MM_Next mem" and wf1: "mem_wf m1"
      and blk1: "\<And>c. fmlookup (MM_Blocks m1) c = fmlookup (MM_Blocks mem) c
                      \<or> (c \<in> ?X \<and> fmlookup (MM_Blocks m1) c = None)"
    for p m1
  proof -
    have lkb1: "fmlookup (MM_Blocks m1) b = Some data" using blk1[of b] bX lkb by auto
    define m2 where "m2 = m1 \<lparr> MM_Blocks := fmupd b (take off data @ ?Z @ drop (off + (?P + 8)) data) (MM_Blocks m1) \<rparr>"
    have wr: "mem_write m1 (MP_Addr b off) ?Z = Some m2"
      unfolding m2_def using lkb1 bnd by (simp add: mem_write_def)
    have M: "free_array_model enc w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
             = Some (w, m2, None)"
      unfolding free_array_model_def ra tys av a using ld fr wr by simp
    have rd2: "mem_read m2 (MP_Addr b off) (gsz env enc ?aty) = Some ?Z"
      unfolding sz using mem_read_mem_write[OF wr] by simp
    have fk: "frame_kept (pieces_R pcs) (pieces_X pcs) mem m2"
      unfolding frame_kept_def R X
    proof (intro conjI allI impI)
      fix c dc assume lc: "fmlookup (MM_Blocks mem) c = Some dc" and cX: "c \<notin> ?X"
      have l1: "fmlookup (MM_Blocks m1) c = Some dc" using blk1[of c] cX lc by auto
      show "\<exists>data'. fmlookup (MM_Blocks m2) c = Some data' \<and> length data' = length dc
              \<and> (\<forall>k < length dc.
                    (\<forall>(p, n) \<in> {(MP_Addr b off, ?P + 8)}. \<forall>ofs. p = MP_Addr c ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                    \<longrightarrow> data' ! k = dc ! k)"
      proof (cases "c = b")
        case True
        with lc lkb have dc: "dc = data" by simp
        show ?thesis
          unfolding True dc m2_def using bnd
          by (auto simp: nth_append)
      next
        case False
        then show ?thesis using l1 by (simp add: m2_def)
      qed
    next
      fix c assume "c < MM_Next mem" and dead: "fmlookup (MM_Blocks mem) c = None"
      then have "c \<noteq> b" using lkb by auto
      moreover have "fmlookup (MM_Blocks m1) c = None" using blk1[of c] dead by auto
      ultimately show "fmlookup (MM_Blocks m2) c = None" by (simp add: m2_def)
    qed
    have nx2: "MM_Next mem \<le> MM_Next m2" by (simp add: m2_def nx1)
    have wf2: "mem_wf m2" by (rule mem_wf_write[OF wf1 wr])
    note E = empty_alloc_array_rep(1)[OF venc, of env hmap m2 ty True]
             empty_alloc_array_rep(2)[OF venc, of env m2 ty True]
             empty_alloc_array_rep(3)[OF venc, of env m2 ty True]
    have res: "results_rep env enc hmap free_array_info tys vs mem m2 retArgs argVals
                 [CV_Array True [0] fmempty] (CV_Record []) None"
      unfolding results_rep_def rp rk
      using cty E rd2
      by (simp add: rt0 rv0 rq0 piece_reach_def)
    show ?thesis using M fk nx2 wf2 res by blast
  qed
  show "\<exists>mem' r. free_array_model enc w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
                     = Some (w', mem', r)
             \<and> frame_kept (pieces_R (call_pieces env enc free_array_info tys vs mem retArgs argVals))
                          (pieces_X (call_pieces env enc free_array_info tys vs mem retArgs argVals)) mem mem'
             \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
             \<and> results_rep env enc hmap free_array_info tys vs mem mem' retArgs argVals refUpds ret r"
    unfolding E pcs_def[symmetric]
  proof (rule rep_val_Desc_E[OF rep[unfolded v] nf])
    fix p
    assume tk: "take ?P bs = encode_ptr enc p"
      and z: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
      and nz: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims [CoreDim_Allocatable]) p
                                      (gsz env enc ty * sizes_count sizes) data
                              \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                                   rep_val env enc hmap mem ty v
                                     (slice (elem_offset (gsz env enc ty) sizes idx) (gsz env enc ty) data))"
    have rdp: "mem_read mem (MP_Addr b off) ?P = Some (take ?P bs)"
      using mem_read_sub[OF rd, of 0 ?P] by (simp add: slice_def)
    have ld: "mem_load enc mem CTy_CharPtr (MP_Addr b off) = Some (MV_Ptr p)"
      by (rule mem_load_of_read[where bs = "take ?P bs"]) (simp_all add: rdp tk decode_ptr_encode_ptr[OF venc])
    show "\<exists>mem' r. free_array_model enc w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
                          = Some (w, mem', r)
               \<and> frame_kept (pieces_R pcs) (pieces_X pcs) mem mem'
               \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
               \<and> results_rep env enc hmap free_array_info tys vs mem mem' retArgs argVals
                     [CV_Array True [0] fmempty] (CV_Record []) r"
    proof (cases p)
      case MP_Null
      show ?thesis by (rule tail[OF ld, of mem]) (simp_all add: MP_Null wf)
    next
      case (MP_Addr blk o')
      with z have cnt: "sizes_count sizes \<noteq> 0" by auto
      from nz[OF cnt] obtain dd where "data_region_ok mem True p (gsz env enc ty * sizes_count sizes) dd"
        by (auto simp: allocatable_dims_def)
      then have o0: "o' = 0" and live: "fmlookup (MM_Blocks mem) blk = Some dd"
        unfolding data_region_ok_def MP_Addr by auto
      have inX: "blk \<in> ?X"
        unfolding v using nf tk decode_ptr_encode_ptr[OF venc, of p] by (simp add: MP_Addr)
      define m1 where "m1 = mem \<lparr> MM_Blocks := fmdrop blk (MM_Blocks mem) \<rparr>"
      have fre: "mem_free mem blk = Some m1"
        unfolding mem_free_def m1_def using live by (simp add: fmdomI)
      show ?thesis
      proof (rule tail[OF ld, of m1])
        show "(case p of MP_Null \<Rightarrow> Some mem | MP_Addr blk o' \<Rightarrow> if o' = 0 then mem_free mem blk else None) = Some m1"
          by (simp add: MP_Addr o0 fre)
        show "MM_Next m1 = MM_Next mem" by (simp add: m1_def)
        show "mem_wf m1" by (rule mem_wf_free[OF wf fre])
        fix c
        show "fmlookup (MM_Blocks m1) c = fmlookup (MM_Blocks mem) c \<or> (c \<in> ?X \<and> fmlookup (MM_Blocks m1) c = None)"
          using inX by (cases "c = blk") (simp_all add: m1_def)
      qed
    qed
  qed
qed


section \<open>alloc_array: the type arguments, the world decides, a new block, default values\<close>

(* extern impure function alloc_array<T>(ref arr: T[*], size: u64): bool of
   packages/coretypes/src/Array.b, with its C function (Array.c):

     bool alloc_array(uint64_t elem_size, char *array, uint64_t new_dim) {
         if (new_dim > SIZE_MAX) return false;
         void *ptr = calloc(new_dim, elem_size);
         if (ptr != NULL) { write_array_1d(array, ptr, new_dim); return true; }
         else return false;
     }

   The declaration has two `requires`: sizeof(arr) == 0 and size != 0. The
   Core function is defined where they hold, and nowhere else (None):
   outside them nothing is asked of the model. (At size = 0 the C function
   may write a non-null pointer into the descriptor, as calloc(0, ..) may
   return one, and the empty array is represented by a null pointer only;
   at an array that is not empty it drops the block that the array had.)
   The model does what the C function does at every input.

   Whether an allocation succeeds is decided by the world. Both sides are
   given an oracle `ask`: for the world and a number of bytes requested, whether
   the request succeeds, and the world after it. The lemmas hold for every
   oracle ("always succeeds" and real exhaustion are instances).

   - size * |T| is 2^64 or more: calloc fails, and no array of that size
     has a representation. Both sides return false and leave the array and
     the world as they were.
   - Otherwise the oracle is asked. If it refuses, both sides return false
     and leave the array as it was. If it grants, the Core function hands
     back the array of `size` default values of T (it is given T) and true;
     the model allocates a block of size * |T| zero bytes and writes its
     address and `size` into the descriptor. A default value is
     represented by zero bytes.

   Test.c's alloc_array (which the tests link, and which aborts when calloc
   fails) has no model here. *)
definition alloc_array_info :: FunInfo where
  "alloc_array_info = \<lparr> FI_TyArgs = [''T''],
                        FI_TmArgs = [(CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable], Ref, NotGhost),
                                     (CoreTy_FiniteInt Unsigned IntBits_64, Var, NotGhost)],
                        FI_ReturnType = CoreTy_Bool, FI_Ghost = NotGhost, FI_Impure = True,
                        FI_Requires = [], FI_Ensures = [] \<rparr>"

definition alloc_array_oracle :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> ('w \<Rightarrow> nat \<Rightarrow> bool \<times> 'w) \<Rightarrow> (CoreType \<Rightarrow> CoreValue)
                                  \<Rightarrow> 'w ExternFunc" where
  "alloc_array_oracle env enc ask dflt w tys vals =
    (case (tys, vals) of
       ([ty], [CV_Array al sizes elems, CV_FiniteInt _ _ n]) \<Rightarrow>
         if sizes \<noteq> [0] \<or> n = 0 then None
         else if \<not> gsz env enc ty * nat n < u64_max then Some (w, [CV_Array al sizes elems], CV_Bool False)
         else (case ask w (gsz env enc ty * nat n) of
                 (ok, w') \<Rightarrow>
                   if ok then Some (w', [CV_Array True [n] (fmap_of_list (map (\<lambda>idx. (idx, dflt ty)) (all_indices [n])))],
                                    CV_Bool True)
                   else Some (w', [CV_Array al sizes elems], CV_Bool False))
     | _ \<Rightarrow> None)"

definition alloc_array_oracle_model :: "MEncoding \<Rightarrow> ('w \<Rightarrow> nat \<Rightarrow> bool \<times> 'w) \<Rightarrow> 'w MExtern" where
  "alloc_array_oracle_model enc ask w mem args =
    (case args of
       [MV_Int Unsigned IntBits_64 sz, MV_Ptr arr, MV_Int Unsigned IntBits_64 n] \<Rightarrow>
         if \<not> nat sz * nat n < u64_max then Some (w, mem, Some (MV_U8 0))
         else (case ask w (nat sz * nat n) of
                 (ok, w') \<Rightarrow>
                   if \<not> ok then Some (w', mem, Some (MV_U8 0))
                   else (let (m1, b) = mem_alloc mem (replicate (nat sz * nat n) (MB_Byte 0))
                         in case mem_store enc m1 CTy_CharPtr arr (MV_Ptr (MP_Addr b 0)) of
                              None \<Rightarrow> None
                            | Some m2 \<Rightarrow>
                                (case MiniCMemory.ptr_add m2 arr (int (enc_ptr_size enc)) of
                                   None \<Rightarrow> None
                                 | Some arr' \<Rightarrow>
                                     (case mem_store enc m2 CTy_U64 arr' (MV_U64 n) of
                                        None \<Rightarrow> None
                                      | Some m3 \<Rightarrow> Some (w', m3, Some (MV_U8 1))))))
     | _ \<Rightarrow> None)"

(* The function is defined exactly at one type argument, an array with no
   elements and a size that is not 0. *)
lemma alloc_array_oracle_defined:
  "alloc_array_oracle env enc ask dflt w tys vals \<noteq> None
   \<longleftrightarrow> (\<exists>ty al elems sg bits n. tys = [ty] \<and> vals = [CV_Array al [0] elems, CV_FiniteInt sg bits n] \<and> n \<noteq> 0)"
  unfolding alloc_array_oracle_def
  by (auto split: list.splits CoreValue.splits prod.splits)

(* Where it is defined the function hands back one ref update. *)
lemma alloc_array_oracle_shape:
  assumes "alloc_array_oracle env enc ask dflt w tys vals = Some (w', us, r)"
  shows "\<exists>u. us = [u]"
  using assms unfolding alloc_array_oracle_def
  by (auto split: list.splits CoreValue.splits prod.splits if_splits)

lemma alloc_array_oracle_contract:
  fixes dflt :: "CoreType \<Rightarrow> CoreValue"
  assumes dflt: "\<And>ty. type_tyvars ty = {} \<Longrightarrow> is_well_kinded env ty \<Longrightarrow> value_has_type env (dflt ty) ty"
  shows "extern_fun_contract env alloc_array_info (alloc_array_oracle env' enc ask dflt :: 'w ExternFunc)"
  unfolding extern_fun_contract_def
proof (intro conjI)
  show "extern_fun_well_typed env alloc_array_info (alloc_array_oracle env' enc ask dflt :: 'w ExternFunc)"
    unfolding extern_fun_well_typed_def Let_def
  proof (intro allI impI, elim conjE)
    fix world newWorld :: 'w and tys :: "CoreType list" and vals refUpdates :: "CoreValue list"
      and retVal :: CoreValue
    let ?s = "fmap_of_list (zip (FI_TyArgs alloc_array_info) tys)"
    assume len: "length tys = length (FI_TyArgs alloc_array_info)"
      and tys_ok: "\<forall>ty' \<in> set tys. type_tyvars ty' = {} \<and> is_well_kinded env ty'"
      and vals_ok: "list_all2 (value_has_type env) vals
                      (map (\<lambda>(ty, _). apply_subst ?s ty) (FI_TmArgs alloc_array_info))"
      and call: "alloc_array_oracle env' enc ask dflt world tys vals = Some (newWorld, refUpdates, retVal)"
    from len obtain ty where tys: "tys = [ty]" by (auto simp: alloc_array_info_def length_Suc_conv)
    from tys_ok tys have gr: "type_tyvars ty = {}" and wk: "is_well_kinded env ty" by simp_all
    from vals_ok obtain a vn where vals: "vals = [a, vn]"
      and at: "value_has_type env a (CoreTy_Array ty [CoreDim_Allocatable])"
      and nt: "value_has_type env vn (CoreTy_FiniteInt Unsigned IntBits_64)"
      unfolding tys by (auto simp: alloc_array_info_def list_all2_Cons2)
    from nt obtain n where vn: "vn = CV_FiniteInt Unsigned IntBits_64 n" and n: "int_fits Unsigned IntBits_64 n"
      by (cases vn) auto
    from at obtain al sizes elems where a: "a = CV_Array al sizes elems" by (cases a) auto
    have arr: "value_has_type env
                 (CV_Array True [n] (fmap_of_list (map (\<lambda>idx. (idx, dflt ty)) (all_indices [n]))))
                 (CoreTy_Array ty [CoreDim_Allocatable])"
      by (rule alloc_array_value_typed[OF dflt[OF gr wk] wk gr n])
    show "value_has_type env retVal (apply_subst ?s (FI_ReturnType alloc_array_info)) \<and>
          list_all2 (value_has_type env) refUpdates
            (map (\<lambda>(ty, _). apply_subst ?s ty)
                 (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs alloc_array_info)))"
      using call[unfolded alloc_array_oracle_def tys vals vn a] arr at[unfolded a]
      by (auto simp: alloc_array_info_def tys split: prod.splits if_splits)
  qed
  show "extern_fun_respects_purity alloc_array_info (alloc_array_oracle env' enc ask dflt :: 'w ExternFunc)"
    unfolding extern_fun_respects_purity_def by (simp add: alloc_array_info_def)
  show "extern_fun_ghost_independent alloc_array_info (alloc_array_oracle env' enc ask dflt :: 'w ExternFunc)"
  proof (rule ghost_independentI)
    show "\<forall>p \<in> set (FI_TmArgs alloc_array_info). snd (snd p) = NotGhost" by (simp add: alloc_array_info_def)
    fix w w' :: 'w and tys vals us r
    assume "alloc_array_oracle env' enc ask dflt w tys vals = Some (w', us, r)"
    from alloc_array_oracle_shape[OF this]
    show "length us \<le> length (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs alloc_array_info))"
      by (auto simp: alloc_array_info_def)
  qed
qed

(* Two writes, one after the other, into one block. *)
lemma mem_write_two:
  assumes lk: "fmlookup (MM_Blocks mem) b = Some data" and bnd: "off + length xs + length ys \<le> length data"
  shows "\<exists>m1. mem_write mem (MP_Addr b off) xs = Some m1
            \<and> MiniCMemory.ptr_add m1 (MP_Addr b off) (int (length xs)) = Some (MP_Addr b (off + length xs))
            \<and> mem_write m1 (MP_Addr b (off + length xs)) ys
                = Some (mem \<lparr> MM_Blocks := fmupd b (take off data @ xs @ ys @ drop (off + length xs + length ys) data)
                                                  (MM_Blocks mem) \<rparr>)"
proof -
  let ?d1 = "take off data @ xs @ drop (off + length xs) data"
  let ?m1 = "mem \<lparr> MM_Blocks := fmupd b ?d1 (MM_Blocks mem) \<rparr>"
  have w1: "mem_write mem (MP_Addr b off) xs = Some ?m1" using lk bnd by (simp add: mem_write_def)
  have l1: "length ?d1 = length data" using bnd by simp
  have pa: "MiniCMemory.ptr_add ?m1 (MP_Addr b off) (int (length xs)) = Some (MP_Addr b (off + length xs))"
    using bnd l1 by (simp add: MiniCMemory.ptr_add_def nat_add_distrib)
  have t: "take (off + length xs) ?d1 = take off data @ xs" using bnd by simp
  have dr: "drop (off + length xs + length ys) ?d1 = drop (off + length xs + length ys) data"
    using bnd by (simp add: add.commute add.left_commute)
  have w2: "mem_write ?m1 (MP_Addr b (off + length xs)) ys
              = Some (mem \<lparr> MM_Blocks := fmupd b (take off data @ xs @ ys @ drop (off + length xs + length ys) data)
                                                (MM_Blocks mem) \<rparr>)"
    unfolding mem_write_def using bnd l1 t dr by simp
  show ?thesis using w1 pa w2 by blast
qed

lemma alloc_array_extern_rep:
  fixes dflt :: "CoreType \<Rightarrow> CoreValue" and ask :: "'w \<Rightarrow> nat \<Rightarrow> bool \<times> 'w"
  assumes venc: "valid_encoding enc"
    and dz: "\<And>ty mem. type_tyvars ty = {} \<Longrightarrow> is_well_kinded env ty \<Longrightarrow> is_complete_type ty \<Longrightarrow> math_free ty
                \<Longrightarrow> rep_val env enc hmap mem ty (dflt ty) (replicate (gsz env enc ty) (MB_Byte 0))"
  shows "extern_rep env enc hmap alloc_array_info (alloc_array_oracle env enc ask dflt)
           (alloc_array_oracle_model enc ask)"
  unfolding extern_rep_def
proof (intro allI impI)
  fix w w0 :: 'w and tys vs mem retArgs argVals refUpds ret0
  assume tl: "length tys = length (FI_TyArgs alloc_array_info)"
    and tyok: "\<forall>ty \<in> set tys. type_tyvars ty = {} \<and> is_well_kinded env ty \<and> is_complete_type ty \<and> math_free ty
                               \<and> gsz env enc ty < u64_max"
    and T: "list_all2 (value_has_type env) vs (map fst (inst_param_types alloc_array_info tys))"
    and wf: "mem_wf mem"
    and A: "args_rep env enc hmap alloc_array_info tys vs mem retArgs argVals"
    and call: "alloc_array_oracle env enc ask dflt w tys vs = Some (w0, refUpds, ret0)"
  let ?P = "enc_ptr_size enc"
  from tl obtain ty where tys: "tys = [ty]" by (auto simp: alloc_array_info_def length_Suc_conv)
  let ?aty = "CoreTy_Array ty [CoreDim_Allocatable]"
  let ?u64 = "CoreTy_FiniteInt Unsigned IntBits_64"
  define esz where "esz = gsz env enc ty"
  from tyok tys have gr: "type_tyvars ty = {}" and wk: "is_well_kinded env ty" and cpl: "is_complete_type ty"
    and mfr: "math_free ty" and eszb: "esz < u64_max"
    by (simp_all add: esz_def)
  have tm: "FI_TmArgs alloc_array_info = [(CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable], Ref, NotGhost),
                                          (?u64, Var, NotGhost)]"
    by (simp add: alloc_array_info_def)
  have ptys: "inst_param_types alloc_array_info tys = [(?aty, Ref), (?u64, Var)]"
    by (simp add: inst_param_types_def alloc_array_info_def tys)
  have rk: "ret_kind (FI_ReturnType alloc_array_info) = RK_Scalar CTy_U8"
    by (simp add: alloc_array_info_def ret_kind_def)
  have rp: "ref_params alloc_array_info = [0]" by (simp add: ref_params_def alloc_array_info_def)
  have nf: "\<not> dims_all_fixed [CoreDim_Allocatable]" by (simp add: dims_all_fixed_def)
  have sz: "gsz env enc ?aty = ?P + 8" using nf by (simp add: desc_size_def)
  have cty: "is_complete_type ?aty" using cpl by simp
  have bp: "param_by_ptr (CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable]) Ref" by (simp add: param_by_ptr_def)
  have nbp: "\<not> param_by_ptr ?u64 Var" by (simp add: param_by_ptr_def)
  define pcs where "pcs = call_pieces env enc alloc_array_info tys vs mem retArgs argVals"
  from A have lv: "length vs = 2" and la: "length argVals = 2" and ra: "retArgs = []"
    and ar: "\<forall>i < 2. arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem
               (fst (FI_TmArgs alloc_array_info ! i)) (fst (snd (FI_TmArgs alloc_array_info ! i)))
               (fst (inst_param_types alloc_array_info tys ! i)) (vs ! i) (argVals ! i)"
    and ap: "pieces_apart pcs"
    unfolding args_rep_def Let_def rk pcs_def[symmetric] by (auto simp: tm)
  from lv obtain v vn where vs: "vs = [v, vn]" by (auto simp: length_Suc_conv numeral_2_eq_2)
  from la obtain a an where av: "argVals = [a, an]" by (auto simp: length_Suc_conv numeral_2_eq_2)
  from ar[rule_format, of 0] have ar0: "arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem
               (CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable]) Ref ?aty v a"
    by (simp add: tm ptys vs av)
  from ar[rule_format, of 1] have ar1: "arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem ?u64 Var ?u64 vn an"
    by (simp add: tm ptys vs av)
  from ar0[unfolded arg_rep_def] bp obtain b off bs where a: "a = MV_Ptr (MP_Addr b off)"
    and rd0: "mem_read mem (MP_Addr b off) (gsz env enc ?aty) = Some bs"
    and rep: "rep_val env enc hmap mem ?aty v bs"
    and own: "val_owned env enc mem ?aty v bs"
    by auto
  note rd = rd0[unfolded sz]
  from ar1 have sv: "scalar_val hmap vn = Some an" unfolding arg_rep_def using nbp by simp
  from T obtain n where vn: "vn = CV_FiniteInt Unsigned IntBits_64 n" and nfit: "int_fits Unsigned IntBits_64 n"
    unfolding vs ptys by (cases vn) auto
  from sv have an: "an = MV_Int Unsigned IntBits_64 n" unfolding vn by simp
  from nfit have n0: "0 \<le> n" and nmax: "nat n < u64_max" by (auto simp: u64_max_def nat_less_iff)
  \<comment> \<open>the Core function is defined: the array is empty and the size is not 0\<close>
  from T obtain al0 sizes0 elems0 where v: "v = CV_Array al0 sizes0 elems0"
    unfolding vs ptys by (cases v) auto
  from call[unfolded alloc_array_oracle_def tys vs vn v] have s0: "sizes0 = [0]" and nn: "n \<noteq> 0"
    by (auto split: if_splits)
  let ?X = "reach_blocks env enc mem ?aty v bs"
  have rt0: "ref_ty alloc_array_info tys 0 = ?aty" by (simp add: ref_ty_def ptys rp)
  have rv0: "ref_val alloc_array_info vs 0 = v" by (simp add: ref_val_def rp vs)
  have rq0: "ref_ptr alloc_array_info argVals 0 = MP_Addr b off" by (simp add: ref_ptr_def rp av a)
  have pp: "ptr_piece env enc mem ?aty v (MP_Addr b off) = ((MP_Addr b off, ?P + 8), ?X)"
    unfolding ptr_piece_def rd0 option.case piece_range_def piece_reach_def
    using cty nf by (simp add: desc_size_def)
  have pc: "pcs = [((MP_Addr b off, ?P + 8), ?X)]"
    unfolding pcs_def call_pieces_def ra rp by (simp add: rt0 rv0 rq0 pp)
  have R: "pieces_R pcs = {(MP_Addr b off, ?P + 8)}" and X: "pieces_X pcs = ?X"
    unfolding pc by (simp_all add: pieces_R_def pieces_X_def)
  from mem_read_Some_block[OF rd] obtain data where
    lkb: "fmlookup (MM_Blocks mem) b = Some data" and bnd: "off + (?P + 8) \<le> length data"
    by auto
  have args: "retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals
              = [MV_U64 (int esz), MV_Ptr (MP_Addr b off), MV_U64 n]"
    by (simp add: ra tys av a an esz_def)
  let ?M = "alloc_array_oracle_model enc ask w mem [MV_U64 (int esz), MV_Ptr (MP_Addr b off), MV_U64 n]"
  let ?E = "alloc_array_oracle env enc ask dflt w tys vs"
  \<comment> \<open>nothing is allocated: the array is as it was\<close>
  have res_same: "results_rep env enc hmap alloc_array_info tys vs mem mem retArgs argVals [v] (CV_Bool False)
                    (Some (MV_U8 0))"
    unfolding results_rep_def rp rk pcs_def[symmetric] X using rd0 rep own cpl
    by (simp add: rt0 rv0 rq0 piece_reach_def)
  have same: "\<exists>w' u ret mem' r. ?E = Some (w', [u], ret) \<and> ?M = Some (w', mem', r)
               \<and> frame_kept (pieces_R pcs) (pieces_X pcs) mem mem'
               \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
               \<and> results_rep env enc hmap alloc_array_info tys vs mem mem' retArgs argVals [u] ret r"
    if "?E = Some (w', [v], CV_Bool False)" and "?M = Some (w', mem, Some (MV_U8 0))" for w'
    using that frame_kept_refl[of "pieces_R pcs" "pieces_X pcs" mem] res_same wf by blast
  obtain ok w1 where orc: "ask w (esz * nat n) = (ok, w1)" by (rule prod.exhaust)
  have G: "\<exists>w' u ret mem' r. ?E = Some (w', [u], ret) \<and> ?M = Some (w', mem', r)
               \<and> frame_kept (pieces_R pcs) (pieces_X pcs) mem mem'
               \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
               \<and> results_rep env enc hmap alloc_array_info tys vs mem mem' retArgs argVals [u] ret r"
  proof (cases "esz * nat n < u64_max")
    case False
    \<comment> \<open>too big\<close>
    show ?thesis
    proof (rule same)
      show "?E = Some (w, [v], CV_Bool False)"
        unfolding alloc_array_oracle_def tys vs vn v using False s0 nn by (simp add: esz_def)
      show "?M = Some (w, mem, Some (MV_U8 0))"
        unfolding alloc_array_oracle_model_def using False by simp
    qed
  next
    case True
    then have fits: "esz * nat n < u64_max" .
    show ?thesis
    proof (cases ok)
      case False
      \<comment> \<open>the world refuses\<close>
      show ?thesis
      proof (rule same)
        show "?E = Some (w1, [v], CV_Bool False)"
          unfolding alloc_array_oracle_def tys vs vn v using s0 nn fits orc False by (simp add: esz_def)
        show "?M = Some (w1, mem, Some (MV_U8 0))"
          unfolding alloc_array_oracle_model_def using nn fits orc False by simp
      qed
    next
      case True
      define elems where "elems = fmap_of_list (map (\<lambda>idx. (idx, dflt ty)) (all_indices [n]))"
      define u where "u = CV_Array True [n] elems"
      have E: "?E = Some (w1, [u], CV_Bool True)"
        unfolding alloc_array_oracle_def tys vs vn v u_def elems_def using s0 nn fits orc True by (simp add: esz_def)
      define zs where "zs = replicate (esz * nat n) (MB_Byte 0)"
      define blk where "blk = MM_Next mem"
      define m1 where "m1 = fst (mem_alloc mem zs)"
      have al: "mem_alloc mem (replicate (esz * nat n) (MB_Byte 0)) = (m1, blk)"
        by (simp add: m1_def blk_def mem_alloc_def zs_def)
      have bblk: "b \<noteq> blk" using wf lkb unfolding mem_wf_def blk_def by auto
      have lkb1: "fmlookup (MM_Blocks m1) b = Some data"
        unfolding m1_def using lkb bblk by (simp add: mem_alloc_def blk_def)
      define desc where "desc = encode_ptr enc (MP_Addr blk 0) @ encode_val enc (MV_U64 n)"
      have e8: "length (enc_encode enc Unsigned IntBits_64 n) = 8"
        using valid_encoding_length[OF venc nfit] by (simp only: byte_width.simps)
      have l8: "length (encode_val enc (MV_U64 n)) = 8" by (simp add: e8)
      have ldesc: "length desc = ?P + 8" by (simp add: desc_def e8)
      define m3 where "m3 = m1 \<lparr> MM_Blocks := fmupd b (take off data @ desc @ drop (off + (?P + 8)) data) (MM_Blocks m1) \<rparr>"
      from mem_write_two[OF lkb1, of off "encode_ptr enc (MP_Addr blk 0)" "encode_val enc (MV_U64 n)"] bnd l8
      obtain m2 where w1: "mem_write m1 (MP_Addr b off) (encode_ptr enc (MP_Addr blk 0)) = Some m2"
        and pa: "MiniCMemory.ptr_add m2 (MP_Addr b off) (int ?P) = Some (MP_Addr b (off + ?P))"
        and w2: "mem_write m2 (MP_Addr b (off + ?P)) (encode_val enc (MV_U64 n)) = Some m3"
        unfolding m3_def desc_def by (auto simp: add.assoc)
      have M: "?M = Some (w1, m3, Some (MV_U8 1))"
        unfolding alloc_array_oracle_model_def using w1 pa w2 nfit nn fits orc True
        by (simp add: mem_store_def al)
      \<comment> \<open>the memory that comes back\<close>
      have lk3b: "fmlookup (MM_Blocks m3) b = Some (take off data @ desc @ drop (off + (?P + 8)) data)"
        by (simp add: m3_def)
      have lk3: "fmlookup (MM_Blocks m3) c = (if c = blk then Some zs else fmlookup (MM_Blocks mem) c)"
        if "c \<noteq> b" for c
        using that by (simp add: m3_def m1_def mem_alloc_def blk_def)
      have nx3: "MM_Next mem \<le> MM_Next m3" by (simp add: m3_def m1_def mem_alloc_def)
      have wf1: "mem_wf m1" unfolding m1_def using mem_wf_alloc[OF wf] by simp
      have wf3: "mem_wf m3" using mem_wf_write[OF mem_wf_write[OF wf1 w1] w2] .
      have rd3: "mem_read m3 (MP_Addr b off) (?P + 8) = Some desc"
        unfolding mem_read_def using lk3b bnd ldesc by simp
      have fk: "frame_kept (pieces_R pcs) (pieces_X pcs) mem m3"
        unfolding frame_kept_def R X
      proof (intro conjI allI impI)
        fix c dc assume lc: "fmlookup (MM_Blocks mem) c = Some dc" and cX: "c \<notin> ?X"
        have cblk: "c \<noteq> blk" using wf lc unfolding mem_wf_def blk_def by auto
        show "\<exists>data'. fmlookup (MM_Blocks m3) c = Some data' \<and> length data' = length dc
                \<and> (\<forall>k < length dc.
                      (\<forall>(p, n) \<in> {(MP_Addr b off, ?P + 8)}. \<forall>ofs. p = MP_Addr c ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                      \<longrightarrow> data' ! k = dc ! k)"
        proof (cases "c = b")
          case True
          with lc lkb have dc: "dc = data" by simp
          show ?thesis unfolding True dc lk3b using bnd ldesc by (auto simp: nth_append)
        next
          case False
          then show ?thesis using lk3[OF False] lc cblk by simp
        qed
      next
        fix c assume c: "c < MM_Next mem" and dead: "fmlookup (MM_Blocks mem) c = None"
        then have "c \<noteq> b" "c \<noteq> blk" using lkb by (auto simp: blk_def)
        then show "fmlookup (MM_Blocks m3) c = None" using lk3[of c] dead by simp
      qed
      \<comment> \<open>the new array is represented\<close>
      have tk: "take ?P desc = encode_ptr enc (MP_Addr blk 0)" by (simp add: desc_def)
      have dec: "decode_ptr enc (take ?P desc) = Some (MP_Addr blk 0)"
        unfolding tk by (rule decode_ptr_encode_ptr[OF venc])
      have cnt: "sizes_count [n] = nat n" by (simp add: sizes_count_def)
      have el: "val = dflt ty \<and> index_in_bounds [n] idx" if "fmlookup elems idx = Some val" for idx val
        using that unfolding elems_def by (auto simp: fmlookup_of_list in_all_indices_iff[symmetric] dest!: map_of_SomeD)
      have lzs: "length zs = esz * nat n" by (simp add: zs_def)
      have sl: "slice (elem_offset esz [n] idx) esz zs = replicate esz (MB_Byte 0)" if "index_in_bounds [n] idx" for idx
        unfolding zs_def
        by (rule slice_replicate) (use elem_offset_bound[OF that, of esz] in \<open>simp add: cnt mult.commute\<close>)
      have dzr: "rep_val env enc hmap m3 ty (dflt ty) (replicate esz (MB_Byte 0))"
        unfolding esz_def by (rule dz[OF gr wk cpl mfr])
      have er: "reach_blocks env enc m3 ty (dflt ty) (replicate esz (MB_Byte 0)) = {}"
        by (rule reach_blocks_zero[OF venc dzr])
      have rdz: "mem_read m3 (MP_Addr blk 0) (esz * nat n) = Some zs"
        unfolding mem_read_def using lk3[OF bblk[symmetric]] lzs by simp
      have rep3: "rep_val env enc hmap m3 ?aty u desc"
        unfolding u_def
      proof (rule rep_val_Desc_I[OF nf, where p = "MP_Addr blk 0"])
        show "sizes_match_dims [n] [CoreDim_Allocatable]" by simp
        show "fmdom elems = fset_of_list (all_indices [n])" by (simp add: elems_def comp_def)
        show "sizes_valid [n]" using nfit by (simp add: sizes_valid_def)
        show "sizes_count [n] < u64_max" unfolding cnt by (rule nmax)
        show "gsz env enc ty * sizes_count [n] < u64_max" unfolding cnt using fits by (simp add: esz_def)
        show "length desc = desc_size ?P (length [CoreDim_Allocatable])" by (simp add: ldesc desc_size_def)
        show "desc_dims_ok enc [n] desc"
          unfolding desc_dims_ok_def by (simp add: desc_dim_offset_def desc_def slice_def e8)
        show "take ?P desc = encode_ptr enc (MP_Addr blk 0)" by (rule tk)
        show "sizes_count [n] = 0 \<Longrightarrow> MP_Addr blk 0 = MP_Null" unfolding cnt using n0 nn by simp
        have dro: "data_region_ok m3 (allocatable_dims [CoreDim_Allocatable]) (MP_Addr blk 0)
                     (gsz env enc ty * sizes_count [n]) zs"
          unfolding data_region_ok_def cnt esz_def[symmetric]
          using rdz lk3[OF bblk[symmetric]] by (simp add: allocatable_dims_def)
        have "\<forall>idx val. fmlookup elems idx = Some val \<longrightarrow>
                rep_val env enc hmap m3 ty val (slice (elem_offset (gsz env enc ty) [n] idx) (gsz env enc ty) zs)"
          unfolding esz_def[symmetric] using el sl dzr by auto
        with dro show "\<exists>data. data_region_ok m3 (allocatable_dims [CoreDim_Allocatable]) (MP_Addr blk 0)
                                (gsz env enc ty * sizes_count [n]) data
                \<and> (\<forall>idx val. fmlookup elems idx = Some val \<longrightarrow>
                     rep_val env enc hmap m3 ty val (slice (elem_offset (gsz env enc ty) [n] idx) (gsz env enc ty) data))"
          by blast
      qed
      have elr: "reach_blocks env enc m3 ty val (slice (elem_offset esz [n] idx) esz zs) = {}"
        if "fmlookup elems idx = Some val" for idx val
        using el[OF that] sl er by simp
      have reach3: "reach_blocks env enc m3 ?aty u desc = {blk}"
        unfolding u_def using nf dec rdz elr by (auto simp: cnt esz_def[symmetric])
      have own3: "val_owned env enc m3 ?aty u desc"
      proof -
        have "val_owned env enc m3 ty val (slice (elem_offset esz [n] idx) esz zs)"
          if "fmlookup elems idx = Some val" for idx val
          by (rule reach_empty_owned[OF elr[OF that]])
        then show ?thesis unfolding u_def using nf dec rdz elr
          by (simp add: cnt esz_def[symmetric])
      qed
      have res: "results_rep env enc hmap alloc_array_info tys vs mem m3 retArgs argVals [u] (CV_Bool True)
                   (Some (MV_U8 1))"
        unfolding results_rep_def rp rk pcs_def[symmetric] X using rd3[folded sz] rep3 own3 reach3 cpl
        by (simp add: rt0 rv0 rq0 piece_reach_def blk_def)
      show ?thesis using E M fk nx3 wf3 res by blast
    qed
  qed
  then obtain w' u ret mem' r where E: "?E = Some (w', [u], ret)"
    and G': "?M = Some (w', mem', r)"
      "frame_kept (pieces_R pcs) (pieces_X pcs) mem mem'" "MM_Next mem \<le> MM_Next mem'" "mem_wf mem'"
      "results_rep env enc hmap alloc_array_info tys vs mem mem' retArgs argVals [u] ret r"
    by blast
  from call[unfolded E] have eq: "w0 = w'" "refUpds = [u]" "ret0 = ret" by auto
  show "\<exists>mem' r. alloc_array_oracle_model enc ask w mem
                     (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
                     = Some (w0, mem', r)
             \<and> frame_kept (pieces_R (call_pieces env enc alloc_array_info tys vs mem retArgs argVals))
                          (pieces_X (call_pieces env enc alloc_array_info tys vs mem retArgs argVals)) mem mem'
             \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
             \<and> results_rep env enc hmap alloc_array_info tys vs mem mem' retArgs argVals refUpds ret0 r"
    unfolding eq pcs_def[symmetric] args using G' by blast
qed

(* With the interpreter's default values (dflt_of, DefaultValue.thy), for the
   tables of an executable module. *)
lemma dflt_of_rep_zero:
  fixes st :: "'w InterpState"
  assumes venc: "valid_encoding enc" and acyc: "datatypes_acyclic env" and tabs: "dt_tables_ok env"
    and mf: "tables_math_free env" and hmap0: "hmap 0 = MP_Null"
    and sme: "state_matches_env st env storeTyping" and wf: "tyenv_well_formed env"
    and gr: "type_tyvars ty = {}" and wk: "is_well_kinded env ty" and mfr: "math_free ty"
  shows "rep_val env enc hmap mem ty (dflt_of st ty) (replicate (gsz env enc ty) (MB_Byte 0))"
proof -
  from sme have dc: "IS_DataCtors st = TE_DataCtors env"
    and bt: "IS_DataCtorsByType st = TE_DataCtorsByType env"
    unfolding state_matches_env_def tables_match_def by simp_all
  let ?f = "LEAST f. default_value f st ty \<noteq> Inl InsufficientFuel"
  have ne: "default_value ?f st ty \<noteq> Inl InsufficientFuel"
    by (rule LeastI_ex[OF default_value_terminates[OF acyc dc bt]])
  from default_value_sound_main[OF sme wf wk gr, of ?f] ne dv_no_runtime(1)[of ?f st ty]
  obtain v where dv: "default_value ?f st ty = Inr v"
    by (cases "default_value ?f st ty") (auto elim: sound_error_result.elims)
  have eq: "dflt_of st ty = v" unfolding dflt_of_def dv by simp
  show ?thesis unfolding eq
    by (rule default_value_rep_zero[where hmap = hmap and st = st, OF venc acyc tabs mf hmap0 dc bt wk mfr dv])
qed

theorem alloc_array_default_extern_rep:
  fixes st :: "'w InterpState" and ask :: "'w \<Rightarrow> nat \<Rightarrow> bool \<times> 'w"
  assumes "valid_encoding enc" and "datatypes_acyclic env" and "dt_tables_ok env"
    and "tables_math_free env" and "hmap 0 = MP_Null"
    and "state_matches_env st env storeTyping" and "tyenv_well_formed env"
  shows "extern_rep env enc hmap alloc_array_info (alloc_array_oracle env enc ask (dflt_of st))
           (alloc_array_oracle_model enc ask)"
    and "extern_fun_contract env alloc_array_info (alloc_array_oracle env enc ask (dflt_of st) :: 'w ExternFunc)"
proof -
  show "extern_rep env enc hmap alloc_array_info (alloc_array_oracle env enc ask (dflt_of st))
          (alloc_array_oracle_model enc ask)"
    by (rule alloc_array_extern_rep[OF assms(1)]) (rule dflt_of_rep_zero[where hmap = hmap, OF assms])
  show "extern_fun_contract env alloc_array_info (alloc_array_oracle env enc ask (dflt_of st) :: 'w ExternFunc)"
    by (rule alloc_array_oracle_contract) (rule dflt_of_typed[OF assms(2,6,7)])
qed


section \<open>id: the declared type decides; the return buffer\<close>

(* extern function id<T>(x: T): T. The parameter and the result have a type
   variable as their declared type, so the C function gets a pointer to the
   bytes of the argument and a return buffer, also when T is a scalar type
   (DESIGN.md, risk 19):

     void id(char *ret, uint64_t size, char *x) { memcpy(ret, x, size); } *)
definition id_info :: FunInfo where
  "id_info = \<lparr> FI_TyArgs = [''T''], FI_TmArgs = [(CoreTy_Var ''T'', Var, NotGhost)],
               FI_ReturnType = CoreTy_Var ''T'', FI_Ghost = NotGhost, FI_Impure = False,
               FI_Requires = [], FI_Ensures = [] \<rparr>"

definition id_core :: "'w ExternFunc" where
  "id_core w tys vs = (case vs of [v] \<Rightarrow> Some (w, [], v) | _ \<Rightarrow> Some (w, [], CV_Record []))"

(* The function is defined at every input. *)
lemma id_core_defined: "id_core w tys vs \<noteq> None"
  by (simp add: id_core_def split: list.split)

definition id_model :: "'w MExtern" where
  "id_model w m args =
    (case args of
       [MV_Ptr ret, MV_Int Unsigned IntBits_64 sz, MV_Ptr x] \<Rightarrow>
         (case mem_read m x (nat sz) of
            None \<Rightarrow> None
          | Some bs \<Rightarrow> (case mem_write m ret bs of None \<Rightarrow> None | Some m' \<Rightarrow> Some (w, m', None)))
     | _ \<Rightarrow> None)"

lemma id_contract: "extern_fun_contract env id_info (id_core :: 'w ExternFunc)"
  unfolding extern_fun_contract_def
proof (intro conjI)
  show "extern_fun_well_typed env id_info (id_core :: 'w ExternFunc)"
    unfolding extern_fun_well_typed_def Let_def
  proof (intro allI impI, elim conjE)
    fix world newWorld :: 'w and tys :: "CoreType list" and vals refUpdates :: "CoreValue list"
      and retVal :: CoreValue
    assume len: "length tys = length (FI_TyArgs id_info)"
      and vals_ok: "list_all2 (value_has_type env) vals
                      (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs id_info) tys)) ty) (FI_TmArgs id_info))"
      and call: "id_core world tys vals = Some (newWorld, refUpdates, retVal)"
    from len obtain ty where tys: "tys = [ty]" by (auto simp: id_info_def length_Suc_conv)
    from vals_ok obtain v where vals: "vals = [v]" and vt: "value_has_type env v ty"
      unfolding tys by (auto simp: id_info_def list_all2_Cons2)
    show "value_has_type env retVal
            (apply_subst (fmap_of_list (zip (FI_TyArgs id_info) tys)) (FI_ReturnType id_info)) \<and>
          list_all2 (value_has_type env) refUpdates
            (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs id_info) tys)) ty)
                 (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs id_info)))"
      using vt call by (auto simp: id_core_def id_info_def tys vals)
  qed
  show "extern_fun_respects_purity id_info (id_core :: 'w ExternFunc)"
    unfolding extern_fun_respects_purity_def by (auto simp: id_core_def split: list.splits)
  show "extern_fun_ghost_independent id_info (id_core :: 'w ExternFunc)"
    by (rule ghost_independentI) (auto simp: id_info_def id_core_def split: list.splits)
qed

(* A write that is disjoint from a set of byte ranges leaves them as they
   were. *)
lemma ranges_agree_write:
  assumes wr: "mem_write mem (MP_Addr b off) new = Some mem'"
    and dj: "\<forall>rg \<in> Rs. ptr_regions_disjoint rg (MP_Addr b off, length new)"
  shows "ranges_agree mem mem' Rs"
proof (rule ranges_agreeI)
  fix c o' n d assume mem: "(MP_Addr c o', n) \<in> Rs" and lk: "fmlookup (MM_Blocks mem) c = Some d"
  note lk' = mem_write_lookup[OF wr, of c]
  show "\<exists>d'. fmlookup (MM_Blocks mem') c = Some d' \<and> length d' = length d
            \<and> (\<forall>k. o' \<le> k \<longrightarrow> k < o' + n \<longrightarrow> k < length d \<longrightarrow> d' ! k = d ! k)"
  proof (cases "c = b")
    case False
    then show ?thesis using lk' lk by simp
  next
    case True
    from wr lk have bnd: "off + length new \<le> length d"
      unfolding True by (auto simp: mem_write_def split: if_splits)
    from dj[rule_format, OF mem] have ap: "o' + n \<le> off \<or> off + length new \<le> o'"
      unfolding True by (simp add: ptr_regions_disjoint_def)
    show ?thesis
      using lk' lk bnd ap unfolding True
      by (auto simp: splice_def nth_append)
  qed
qed

lemma id_extern_rep:
  assumes venc: "valid_encoding enc"
  shows "extern_rep env enc hmap id_info (id_core :: 'w ExternFunc) id_model"
  unfolding extern_rep_def
proof (intro allI impI)
  fix w w' :: 'w and tys vs mem retArgs argVals refUpds ret
  assume tl: "length tys = length (FI_TyArgs id_info)"
    and T: "list_all2 (value_has_type env) vs (map fst (inst_param_types id_info tys))"
    and wf: "mem_wf mem"
    and A: "args_rep env enc hmap id_info tys vs mem retArgs argVals"
    and call: "id_core w tys vs = Some (w', refUpds, ret)"
  from tl obtain ty where tys: "tys = [ty]" by (auto simp: id_info_def length_Suc_conv)
  define n where "n = gsz env enc ty"
  have tm: "FI_TmArgs id_info = [(CoreTy_Var ''T'', Var, NotGhost)]" by (simp add: id_info_def)
  have ptys: "inst_param_types id_info tys = [(ty, Var)]" by (simp add: inst_param_types_def id_info_def tys)
  have rty: "inst_ret_type id_info tys = ty" by (simp add: inst_ret_type_def id_info_def tys)
  have rk: "ret_kind (FI_ReturnType id_info) = RK_Buf" by (simp add: id_info_def ret_kind_def)
  have rp: "ref_params id_info = []" by (simp add: ref_params_def id_info_def)
  have bp: "param_by_ptr (CoreTy_Var ''T'') Var" by (simp add: param_by_ptr_def)
  define pcs where "pcs = call_pieces env enc id_info tys vs mem retArgs argVals"
  from A obtain pr where lv: "length vs = 1" and la: "length argVals = 1" and ra: "retArgs = [MV_Ptr pr]"
    and pro: "ptr_range_ok mem pr n"
    and ar: "arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem (CoreTy_Var ''T'') Var ty (vs ! 0) (argVals ! 0)"
    unfolding args_rep_def Let_def rk tm ptys rty pcs_def[symmetric] n_def by auto
  from lv obtain v where vs: "vs = [v]" by (auto simp: length_Suc_conv)
  from la obtain a where av: "argVals = [a]" by (auto simp: length_Suc_conv)
  have pc: "pcs = [((pr, n), {})]"
    unfolding pcs_def call_pieces_def ra rp rty n_def by simp
  have R: "pieces_R pcs = {(pr, n)}" and X: "pieces_X pcs = {}"
    unfolding pc by (simp_all add: pieces_R_def pieces_X_def)
  from ar[unfolded arg_rep_def vs av R X] bp obtain b off bs where a: "a = MV_Ptr (MP_Addr b off)"
    and rd: "mem_read mem (MP_Addr b off) n = Some bs"
    and rep: "rep_val env enc hmap mem ty v bs"
    and prot: "region_apart env enc {(pr, n)} {} mem ty v (b, off)"
    unfolding n_def by auto
  \<comment> \<open>the model copies the bytes into the buffer\<close>
  from pro obtain br or' dr where pr: "pr = MP_Addr br or'" and lkr: "fmlookup (MM_Blocks mem) br = Some dr"
    and bnd: "or' + n \<le> length dr"
    by (auto simp: ptr_range_ok_def split: MPtr.splits option.splits)
  have lbs: "length bs = n" by (rule mem_read_length[OF rd])
  define m2 where "m2 = mem \<lparr> MM_Blocks := fmupd br (take or' dr @ bs @ drop (or' + n) dr) (MM_Blocks mem) \<rparr>"
  have wr: "mem_write mem pr bs = Some m2"
    unfolding m2_def pr using lkr bnd lbs by (simp add: mem_write_def)
  have M: "id_model w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals) = Some (w, m2, None)"
    unfolding id_model_def ra tys av a using rd wr by (simp add: n_def)
  have rd2: "mem_read m2 pr n = Some bs"
    using mem_read_mem_write[OF wr[unfolded pr]] lbs by (simp add: pr)
  \<comment> \<open>what the representation of the argument reads was not written\<close>
  have rr: "region_ranges env enc mem ty v (b, off) = reach_ranges env enc mem ty v bs"
    unfolding region_ranges_def region_bytes_def region_ptr_def using rd by (simp add: n_def)
  have dj: "\<forall>rg \<in> reach_ranges env enc mem ty v bs. ptr_regions_disjoint rg (MP_Addr br or', length bs)"
    using prot unfolding region_apart_def rr lbs pr by simp
  have ag: "ranges_agree mem m2 (reach_ranges env enc mem ty v bs)"
    by (rule ranges_agree_write[OF wr[unfolded pr] dj])
  have rep2: "rep_val env enc hmap m2 ty v bs"
    using rep_val_ranges_frame_both[OF venc rep ag] by simp
  have fk: "frame_kept (pieces_R pcs) (pieces_X pcs) mem m2"
    unfolding frame_kept_def R X
  proof (intro conjI allI impI)
    fix c dc assume lc: "fmlookup (MM_Blocks mem) c = Some dc"
    show "\<exists>data'. fmlookup (MM_Blocks m2) c = Some data' \<and> length data' = length dc
            \<and> (\<forall>k < length dc.
                  (\<forall>(p, n') \<in> {(pr, n)}. \<forall>ofs. p = MP_Addr c ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n'))
                  \<longrightarrow> data' ! k = dc ! k)"
    proof (cases "c = br")
      case True
      with lc lkr have dc: "dc = dr" by simp
      show ?thesis unfolding True dc m2_def pr using bnd lbs by (auto simp: nth_append)
    next
      case False
      then show ?thesis using lc by (simp add: m2_def)
    qed
  next
    fix c assume "fmlookup (MM_Blocks mem) c = None"
    then show "fmlookup (MM_Blocks m2) c = None" using lkr by (auto simp: m2_def)
  qed
  have res: "results_rep env enc hmap id_info tys vs mem m2 retArgs argVals [] v None"
    unfolding results_rep_def rp rk rty ra using rd2 rep2 by (simp add: n_def)
  from call have E: "w' = w" "refUpds = []" "ret = v" by (auto simp: id_core_def vs)
  show "\<exists>mem' r. id_model w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
                     = Some (w', mem', r)
             \<and> frame_kept (pieces_R (call_pieces env enc id_info tys vs mem retArgs argVals))
                          (pieces_X (call_pieces env enc id_info tys vs mem retArgs argVals)) mem mem'
             \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
             \<and> results_rep env enc hmap id_info tys vs mem mem' retArgs argVals refUpds ret r"
    unfolding E pcs_def[symmetric]
    using M fk res mem_wf_write[OF wf wr] by (intro exI[of _ m2] exI[of _ None]) (simp add: m2_def)
qed


section \<open>fill: a ref parameter of incomplete array type\<close>

(* extern function fill(ref bytes: u8[]). The C function gets a pointer to
   a descriptor (the data pointer, then the number of elements) and writes
   the elements:

     void fill(char *desc) {
         char *data; uint64_t n;
         memcpy(&data, desc, sizeof data); memcpy(&n, desc + sizeof data, 8);
         for (uint64_t i = 0; i < n; i++) data[i] = 0;
     }

   It does not write the descriptor, and of the block that the elements are
   in it writes the elements only: the caller may have passed a part of a
   record (fill(r.buf) with r: {buf: u8[4], n: i32}), and r.n is in the
   same block (DESIGN.md, risk 21). The piece of the call is the range of
   the elements, with no block. *)
definition fill_info :: FunInfo where
  "fill_info = \<lparr> FI_TyArgs = [],
                 FI_TmArgs = [(CoreTy_Array (CoreTy_FiniteInt Unsigned IntBits_8) [CoreDim_Unknown], Ref, NotGhost)],
                 FI_ReturnType = CoreTy_Record [], FI_Ghost = NotGhost, FI_Impure = False,
                 FI_Requires = [], FI_Ensures = [] \<rparr>"

definition fill_core :: "'w ExternFunc" where
  "fill_core w tys vs =
    (case vs of
       [CV_Array al sizes elems] \<Rightarrow>
         Some (w, [CV_Array al sizes (fmmap (\<lambda>_. CV_FiniteInt Unsigned IntBits_8 0) elems)], CV_Record [])
     | _ \<Rightarrow> Some (w, [], CV_Record []))"

definition fill_model :: "MEncoding \<Rightarrow> 'w MExtern" where
  "fill_model enc w mem args =
    (case args of
       [MV_Ptr dp] \<Rightarrow>
         (case mem_read mem dp (enc_ptr_size enc + 8) of
            Some bs \<Rightarrow>
              (case (desc_ptr enc bs, desc_sizes enc 1 bs) of
                 (Some p, Some [n]) \<Rightarrow>
                   if n = 0 then Some (w, mem, None)
                   else (case mem_write mem p (replicate (nat n) (MB_Byte 0)) of
                           Some mem' \<Rightarrow> Some (w, mem', None)
                         | None \<Rightarrow> None)
               | _ \<Rightarrow> None)
          | None \<Rightarrow> None)
     | _ \<Rightarrow> None)"

lemma fill_core_shape: "\<exists>us. fill_core w tys vs = Some (w, us, CV_Record []) \<and> length us \<le> 1"
  unfolding fill_core_def by (simp split: list.split CoreValue.split)

(* The function is defined at every input. *)
lemma fill_core_defined: "fill_core w tys vs \<noteq> None"
  using fill_core_shape[of w tys vs] by auto

lemma fill_contract: "extern_fun_contract env fill_info (fill_core :: 'w ExternFunc)"
  unfolding extern_fun_contract_def
proof (intro conjI)
  let ?u8 = "CoreTy_FiniteInt Unsigned IntBits_8"
  show "extern_fun_well_typed env fill_info (fill_core :: 'w ExternFunc)"
    unfolding extern_fun_well_typed_def Let_def
  proof (intro allI impI, elim conjE)
    fix world newWorld :: 'w and tys :: "CoreType list" and vals refUpdates :: "CoreValue list"
      and retVal :: CoreValue
    assume len: "length tys = length (FI_TyArgs fill_info)"
      and vals_ok: "list_all2 (value_has_type env) vals
                      (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs fill_info) tys)) ty) (FI_TmArgs fill_info))"
      and call: "fill_core world tys vals = Some (newWorld, refUpdates, retVal)"
    from vals_ok obtain v where vals: "vals = [v]"
      and vt: "value_has_type env v (CoreTy_Array ?u8 [CoreDim_Unknown])"
      by (auto simp: fill_info_def list_all2_Cons2)
    from vt obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
    have "value_has_type env (CV_Array al sizes (fmmap (\<lambda>_. CV_FiniteInt Unsigned IntBits_8 0) elems))
            (CoreTy_Array ?u8 [CoreDim_Unknown])"
      using vt unfolding v by (auto simp: fmap_matches_sizes_def)
    then show "value_has_type env retVal
            (apply_subst (fmap_of_list (zip (FI_TyArgs fill_info) tys)) (FI_ReturnType fill_info)) \<and>
          list_all2 (value_has_type env) refUpdates
            (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs fill_info) tys)) ty)
                 (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs fill_info)))"
      using call by (auto simp: fill_core_def fill_info_def vals v)
  qed
  show "extern_fun_respects_purity fill_info (fill_core :: 'w ExternFunc)"
    unfolding extern_fun_respects_purity_def
  proof (intro allI impI)
    fix world newWorld :: 'w and tys vals refUpdates retVal
    assume "fill_core world tys vals = Some (newWorld, refUpdates, retVal)"
    with fill_core_shape[of world tys vals] show "newWorld = world" by auto
  qed
  show "extern_fun_ghost_independent fill_info (fill_core :: 'w ExternFunc)"
  proof (rule ghost_independentI)
    show "\<forall>p \<in> set (FI_TmArgs fill_info). snd (snd p) = NotGhost" by (simp add: fill_info_def)
    fix w w' :: 'w and tys vals us r
    assume "fill_core w tys vals = Some (w', us, r)"
    with fill_core_shape[of w tys vals]
    show "length us \<le> length (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs fill_info))"
      by (auto simp: fill_info_def)
  qed
qed

lemma fill_extern_rep:
  assumes venc: "valid_encoding enc"
  shows "extern_rep env enc hmap fill_info (fill_core :: 'w ExternFunc) (fill_model enc)"
  unfolding extern_rep_def
proof (intro allI impI)
  fix w w' :: 'w and tys vs mem retArgs argVals refUpds ret
  assume tl: "length tys = length (FI_TyArgs fill_info)"
    and T: "list_all2 (value_has_type env) vs (map fst (inst_param_types fill_info tys))"
    and wf: "mem_wf mem"
    and A: "args_rep env enc hmap fill_info tys vs mem retArgs argVals"
    and call: "fill_core w tys vs = Some (w', refUpds, ret)"
  let ?P = "enc_ptr_size enc"
  let ?u8 = "CoreTy_FiniteInt Unsigned IntBits_8"
  let ?aty = "CoreTy_Array ?u8 [CoreDim_Unknown]"
  have tys: "tys = []" using tl by (simp add: fill_info_def)
  have tm: "FI_TmArgs fill_info = [(?aty, Ref, NotGhost)]" by (simp add: fill_info_def)
  have ptys: "inst_param_types fill_info tys = [(?aty, Ref)]" by (simp add: inst_param_types_def fill_info_def)
  have rk: "ret_kind (FI_ReturnType fill_info) = RK_Unit" by (simp add: fill_info_def ret_kind_def)
  have rp: "ref_params fill_info = [0]" by (simp add: ref_params_def fill_info_def)
  have nf: "\<not> dims_all_fixed [CoreDim_Unknown]" by (simp add: dims_all_fixed_def)
  have sz: "gsz env enc ?aty = ?P + 8" using nf by (simp add: desc_size_def)
  have ncty: "\<not> is_complete_type ?aty" by simp
  have bp: "param_by_ptr ?aty Ref" by (simp add: param_by_ptr_def)
  define pcs where "pcs = call_pieces env enc fill_info tys vs mem retArgs argVals"
  from A have lv: "length vs = 1" and la: "length argVals = 1" and ra: "retArgs = []"
    and ar: "arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem ?aty Ref ?aty (vs ! 0) (argVals ! 0)"
    unfolding args_rep_def Let_def rk tm ptys pcs_def[symmetric] by auto
  from lv obtain v where vs: "vs = [v]" by (auto simp: length_Suc_conv)
  from la obtain a where av: "argVals = [a]" by (auto simp: length_Suc_conv)
  from ar[unfolded arg_rep_def vs av] bp ncty obtain b off bs where a: "a = MV_Ptr (MP_Addr b off)"
    and rd0: "mem_read mem (MP_Addr b off) (gsz env enc ?aty) = Some bs"
    and rep: "rep_val env enc hmap mem ?aty v bs"
    and dd0: "\<forall>rg \<in> pieces_R pcs. ptr_regions_disjoint (MP_Addr b off, gsz env enc ?aty) rg"
    by auto
  note rd = rd0[unfolded sz]
  from T have vt: "value_has_type env v ?aty" unfolding vs ptys by simp
  from vt obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
  from vt have elty: "\<forall>idx val. fmlookup elems idx = Some val \<longrightarrow> value_has_type env val ?u8"
    unfolding v by simp
  from rep_val_Desc_E[OF rep[unfolded v] nf] obtain p where
    D: "sizes_match_dims sizes [CoreDim_Unknown]" "fmdom elems = fset_of_list (all_indices sizes)"
       "sizes_valid sizes" "sizes_count sizes < u64_max" "gsz env enc ?u8 * sizes_count sizes < u64_max"
       "length bs = desc_size ?P (length [CoreDim_Unknown])" "desc_dims_ok enc sizes bs"
       "take ?P bs = encode_ptr enc p"
    and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
    and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims [CoreDim_Unknown]) p
                       (gsz env enc ?u8 * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val env enc hmap mem ?u8 v
                              (slice (elem_offset (gsz env enc ?u8) sizes idx) (gsz env enc ?u8) data))"
    by blast
  from D(1) obtain n where sizes: "sizes = [n]" by (cases sizes; cases "tl sizes") auto
  have cnt: "sizes_count [n] = nat n" by (simp add: sizes_count_def)
  have dp: "desc_ptr enc bs = Some p" by (rule desc_ptr_of_take[OF venc D(8)])
  have ds: "desc_sizes enc 1 bs = Some [n]" using desc_sizes_of_dims_ok[OF venc D(3) D(7)] by (simp add: sizes)
  let ?zs = "replicate (nat n) (MB_Byte 0)"
  \<comment> \<open>an array of bytes reaches the block of its elements and no other\<close>
  have er: "reach_blocks env enc mm ?u8 val x = {}" if "value_has_type env val ?u8" for mm val x
    using that by (cases val) auto
  have eo: "val_owned env enc mm ?u8 val x" if "value_has_type env val ?u8" for mm val x
    by (rule reach_empty_owned[OF er[OF that]])
  have pX: "piece_reach env enc mm ?aty (CV_Array al' [n] es) bs = {}"
    if "\<forall>idx val. fmlookup es idx = Some val \<longrightarrow> value_has_type env val ?u8" for mm al' es
    unfolding piece_reach_def using nf dp that er
    by (auto simp: desc_ptr_def split: MPtr.splits option.splits)
  have oX: "val_owned env enc mm ?aty (CV_Array al' [n] es) bs"
    if "\<forall>idx val. fmlookup es idx = Some val \<longrightarrow> value_has_type env val ?u8" for mm al' es
    using nf dp that er eo
    by (auto simp: desc_ptr_def split: MPtr.splits option.splits)
  have pr: "piece_range env enc ?aty (MP_Addr b off) bs = (p, nat n)"
    unfolding piece_range_def using dp ds by (simp add: cnt)
  have rt0: "ref_ty fill_info tys 0 = ?aty" by (simp add: ref_ty_def ptys rp)
  have rv0: "ref_val fill_info vs 0 = v" by (simp add: ref_val_def rp vs)
  have rq0: "ref_ptr fill_info argVals 0 = MP_Addr b off" by (simp add: ref_ptr_def rp av a)
  have pp: "ptr_piece env enc mem ?aty v (MP_Addr b off) = ((p, nat n), {})"
    unfolding ptr_piece_def rd0 option.case pr v sizes pX[OF elty] ..
  have pc: "pcs = [((p, nat n), {})]"
    unfolding pcs_def call_pieces_def ra rp by (simp add: rt0 rv0 rq0 pp)
  have R: "pieces_R pcs = {(p, nat n)}" and X: "pieces_X pcs = {}"
    unfolding pc by (simp_all add: pieces_R_def pieces_X_def)
  have dd: "ptr_regions_disjoint (MP_Addr b off, ?P + 8) (p, nat n)"
    using dd0 unfolding R sz by simp
  have args: "retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals = [MV_Ptr (MP_Addr b off)]"
    by (simp add: ra tys av a)
  define es where "es = fmmap (\<lambda>_. CV_FiniteInt Unsigned IntBits_8 0) elems"
  from call have E: "w' = w" "refUpds = [CV_Array al [n] es]" "ret = CV_Record []"
    by (auto simp: fill_core_def vs v sizes es_def)
  have esl: "val = CV_FiniteInt Unsigned IntBits_8 0 \<and> index_in_bounds [n] idx" if "fmlookup es idx = Some val" for idx val
  proof -
    from that obtain v0 where "fmlookup elems idx = Some v0" and "val = CV_FiniteInt Unsigned IntBits_8 0"
      unfolding es_def by (cases "fmlookup elems idx") auto
    then have val: "val = CV_FiniteInt Unsigned IntBits_8 0" and dm: "idx |\<in>| fmdom elems"
      by (auto intro: fmdomI)
    have "index_in_bounds [n] idx" using dm[unfolded D(2) sizes fset_of_list_elem in_all_indices_iff] .
    with val show ?thesis by simp
  qed
  have esty: "\<forall>idx val. fmlookup es idx = Some val \<longrightarrow> value_has_type env val ?u8"
  proof (intro allI impI)
    fix idx val assume "fmlookup es idx = Some val"
    from esl[OF this] show "value_has_type env val ?u8" by simp
  qed
  \<comment> \<open>the model writes the elements\<close>
  have G: "\<exists>mem'. fill_model enc w mem [MV_Ptr (MP_Addr b off)] = Some (w, mem', None)
              \<and> frame_kept {(p, nat n)} {} mem mem' \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
              \<and> mem_read mem' (MP_Addr b off) (?P + 8) = Some bs
              \<and> (n \<noteq> 0 \<longrightarrow> mem_read mem' p (nat n) = Some ?zs)"
  proof (cases "n = 0")
    case True
    have "fill_model enc w mem [MV_Ptr (MP_Addr b off)] = Some (w, mem, None)"
      unfolding fill_model_def using rd dp ds True by simp
    then show ?thesis using frame_kept_refl[of "{(p, nat n)}" "{}" mem] wf rd True by blast
  next
    case False
    from D(3) have n0: "0 \<le> n" by (simp add: sizes sizes_valid_def)
    have c0: "sizes_count sizes \<noteq> 0" unfolding sizes cnt using False n0 by simp
    from nonempty[OF c0] obtain data where "mem_read mem p (nat n) = Some data"
      unfolding data_region_ok_def sizes cnt by auto
    from mem_read_Some_block[OF this] obtain pb po dpb where pe: "p = MP_Addr pb po"
      and lkp: "fmlookup (MM_Blocks mem) pb = Some dpb" and bndp: "po + nat n \<le> length dpb"
      by auto
    define m2 where "m2 = mem \<lparr> MM_Blocks := fmupd pb (take po dpb @ ?zs @ drop (po + nat n) dpb) (MM_Blocks mem) \<rparr>"
    have wr: "mem_write mem (MP_Addr pb po) ?zs = Some m2"
      unfolding m2_def using lkp bndp by (simp add: mem_write_def)
    have M: "fill_model enc w mem [MV_Ptr (MP_Addr b off)] = Some (w, m2, None)"
      unfolding fill_model_def using rd dp ds False wr by (simp add: pe)
    have rdz: "mem_read m2 p (nat n) = Some ?zs"
      using mem_read_mem_write[OF wr] by (simp add: pe)
    have ag: "ranges_agree mem m2 {(MP_Addr b off, ?P + 8)}"
      by (rule ranges_agree_write[OF wr]) (use dd in \<open>simp add: pe\<close>)
    have rdd: "mem_read m2 (MP_Addr b off) (?P + 8) = Some bs"
      by (rule ranges_agree_read[OF ag _ rd]) simp
    have fk: "frame_kept {(p, nat n)} {} mem m2"
      unfolding frame_kept_def
    proof (intro conjI allI impI)
      fix c dc assume lc: "fmlookup (MM_Blocks mem) c = Some dc"
      show "\<exists>data'. fmlookup (MM_Blocks m2) c = Some data' \<and> length data' = length dc
              \<and> (\<forall>k < length dc.
                    (\<forall>(q, n') \<in> {(p, nat n)}. \<forall>ofs. q = MP_Addr c ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n'))
                    \<longrightarrow> data' ! k = dc ! k)"
      proof (cases "c = pb")
        case True
        with lc lkp have dc: "dc = dpb" by simp
        show ?thesis unfolding True dc m2_def pe using bndp by (auto simp: nth_append)
      next
        case False
        then show ?thesis using lc by (simp add: m2_def)
      qed
    next
      fix c assume "fmlookup (MM_Blocks mem) c = None"
      then show "fmlookup (MM_Blocks m2) c = None" using lkp by (auto simp: m2_def)
    qed
    show ?thesis using M fk mem_wf_write[OF wf wr] rdd rdz False by (auto simp: m2_def)
  qed
  then obtain mem' where M: "fill_model enc w mem [MV_Ptr (MP_Addr b off)] = Some (w, mem', None)"
    and fk: "frame_kept {(p, nat n)} {} mem mem'" and nx: "MM_Next mem \<le> MM_Next mem'" and wf': "mem_wf mem'"
    and rdd: "mem_read mem' (MP_Addr b off) (?P + 8) = Some bs"
    and rdz: "n \<noteq> 0 \<longrightarrow> mem_read mem' p (nat n) = Some ?zs"
    by blast
  \<comment> \<open>the new array is represented by the same descriptor\<close>
  have rep': "rep_val env enc hmap mem' ?aty (CV_Array al [n] es) bs"
  proof (rule rep_val_Desc_I[OF nf, where p = p])
    show "sizes_match_dims [n] [CoreDim_Unknown]" by simp
    show "fmdom es = fset_of_list (all_indices [n])" using D(2) by (simp add: es_def sizes)
    show "sizes_valid [n]" using D(3) by (simp add: sizes)
    show "sizes_count [n] < u64_max" using D(4) by (simp add: sizes)
    show "gsz env enc ?u8 * sizes_count [n] < u64_max" using D(5) by (simp add: sizes)
    show "length bs = desc_size ?P (length [CoreDim_Unknown])" by (rule D(6))
    show "desc_dims_ok enc [n] bs" using D(7) by (simp add: sizes)
    show "take ?P bs = encode_ptr enc p" by (rule D(8))
    show "sizes_count [n] = 0 \<Longrightarrow> p = MP_Null" using empty by (simp add: sizes)
    assume "sizes_count [n] \<noteq> 0"
    then have nn: "n \<noteq> 0" unfolding cnt by auto
    have dro: "data_region_ok mem' (allocatable_dims [CoreDim_Unknown]) p (gsz env enc ?u8 * sizes_count [n]) ?zs"
      unfolding data_region_ok_def cnt using rdz nn by (simp add: allocatable_dims_def)
    have "rep_val env enc hmap mem' ?u8 val (slice (elem_offset (gsz env enc ?u8) [n] idx) (gsz env enc ?u8) ?zs)"
      if lk: "fmlookup es idx = Some val" for idx val
    proof -
      from esl[OF lk] have val: "val = CV_FiniteInt Unsigned IntBits_8 0" and ib: "index_in_bounds [n] idx" by simp_all
      have "slice (elem_offset 1 [n] idx) 1 ?zs = replicate 1 (MB_Byte 0)"
        by (rule slice_replicate) (use elem_offset_bound[OF ib, of 1] in \<open>simp add: cnt\<close>)
      then show ?thesis unfolding val using encode_val_zero[OF venc, of Unsigned IntBits_8] by simp
    qed
    with dro show "\<exists>data. data_region_ok mem' (allocatable_dims [CoreDim_Unknown]) p (gsz env enc ?u8 * sizes_count [n]) data
            \<and> (\<forall>idx val. fmlookup es idx = Some val \<longrightarrow>
                 rep_val env enc hmap mem' ?u8 val (slice (elem_offset (gsz env enc ?u8) [n] idx) (gsz env enc ?u8) data))"
      by blast
  qed
  have res: "results_rep env enc hmap fill_info tys vs mem mem' retArgs argVals [CV_Array al [n] es] (CV_Record []) None"
  proof (rule results_rep_one_unit[OF rp rk, where bs = bs])
    show "mem_read mem' (ref_ptr fill_info argVals 0) (gsz env enc (ref_ty fill_info tys 0)) = Some bs"
      unfolding rq0 rt0 sz by (rule rdd)
    show "rep_val env enc hmap mem' (ref_ty fill_info tys 0) (CV_Array al [n] es) bs"
      unfolding rt0 by (rule rep')
    show "val_owned env enc mem' (ref_ty fill_info tys 0) (CV_Array al [n] es) bs"
      unfolding rt0 by (rule oX[OF esty])
    show "piece_reach env enc mem' (ref_ty fill_info tys 0) (CV_Array al [n] es) bs
            \<subseteq> pieces_X (call_pieces env enc fill_info tys vs mem retArgs argVals) \<union> {MM_Next mem ..}"
      unfolding rt0 pX[OF esty] by simp
    show "mem_read mem (ref_ptr fill_info argVals 0) (gsz env enc (ref_ty fill_info tys 0)) = Some bs"
      unfolding rq0 rt0 by (rule rd0)
  qed
  show "\<exists>mem' r. fill_model enc w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
                     = Some (w', mem', r)
             \<and> frame_kept (pieces_R (call_pieces env enc fill_info tys vs mem retArgs argVals))
                          (pieces_X (call_pieces env enc fill_info tys vs mem retArgs argVals)) mem mem'
             \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
             \<and> results_rep env enc hmap fill_info tys vs mem mem' retArgs argVals refUpds ret r"
    unfolding E pcs_def[symmetric] args R X
    using M fk nx wf' res by blast
qed

section \<open>incr_both: a function that relies on its `requires`\<close>

(* Example 3 of docs/c-interface.md:

     extern function foo(ref x: i32, y: i32): i32 = "bar"
         requires x < I32_MAX;
         requires y < I32_MAX;

     int32_t bar(char *x, int32_t y) {
         int32_t x_value;
         memcpy(&x_value, x, sizeof(int32_t));
         x_value++;
         memcpy(x, &x_value, sizeof(int32_t));
         return y + 1;
     }

   The C function relies on the `requires`: where x or y is I32_MAX it has
   signed overflow, which is undefined behaviour. The Core function is not
   defined there (None), so nothing is asked of the model; and the model,
   which does what the C function does, is None there too (a model's None
   is undefined behaviour). Elsewhere the Core function hands back x + 1
   and y + 1, and the model reads the int32_t at the pointer, writes it
   back incremented and returns y + 1.

   The signature is that of the erased program (no contract), as the others
   in this theory. *)
definition incr_both_info :: FunInfo where
  "incr_both_info = \<lparr> FI_TyArgs = [],
                FI_TmArgs = [(CoreTy_FiniteInt Signed IntBits_32, Ref, NotGhost),
                             (CoreTy_FiniteInt Signed IntBits_32, Var, NotGhost)],
                FI_ReturnType = CoreTy_FiniteInt Signed IntBits_32, FI_Ghost = NotGhost, FI_Impure = False,
                FI_Requires = [], FI_Ensures = [] \<rparr>"

definition i32_max :: int where
  "i32_max = 2147483647"

definition incr_both_core :: "'w ExternFunc" where
  "incr_both_core w tys vs =
    (case vs of
       [CV_FiniteInt _ _ x, CV_FiniteInt _ _ y] \<Rightarrow>
         if x < i32_max \<and> y < i32_max
         then Some (w, [CV_FiniteInt Signed IntBits_32 (x + 1)], CV_FiniteInt Signed IntBits_32 (y + 1))
         else None
     | _ \<Rightarrow> None)"

definition incr_both_model :: "MEncoding \<Rightarrow> 'w MExtern" where
  "incr_both_model enc w mem args =
    (case args of
       [MV_Ptr xp, MV_Int Signed IntBits_32 y] \<Rightarrow>
         (case mem_load enc mem CTy_I32 xp of
            Some (MV_Int _ _ x) \<Rightarrow>
              \<comment> \<open>x_value++ or y + 1 overflows: undefined behaviour\<close>
              if x = i32_max \<or> y = i32_max then None
              else (case mem_store enc mem CTy_I32 xp (MV_Int Signed IntBits_32 (x + 1)) of
                      Some mem' \<Rightarrow> Some (w, mem', Some (MV_Int Signed IntBits_32 (y + 1)))
                    | None \<Rightarrow> None)
          | _ \<Rightarrow> None)
     | _ \<Rightarrow> None)"

(* The function is defined exactly at two integers below I32_MAX (the two
   `requires` of the declaration). *)
lemma incr_both_core_defined:
  "incr_both_core w tys vs \<noteq> None
   \<longleftrightarrow> (\<exists>s b x s' b' y. vs = [CV_FiniteInt s b x, CV_FiniteInt s' b' y] \<and> x < i32_max \<and> y < i32_max)"
  unfolding incr_both_core_def by (auto split: list.splits CoreValue.splits)

(* At two values of the type i32: it is undefined exactly where one of them
   is I32_MAX. *)
lemma incr_both_core_undefined_typed:
  assumes "value_has_type env vx (CoreTy_FiniteInt Signed IntBits_32)"
    and "value_has_type env vy (CoreTy_FiniteInt Signed IntBits_32)"
  shows "incr_both_core w tys [vx, vy] = None
         \<longleftrightarrow> vx = CV_FiniteInt Signed IntBits_32 i32_max \<or> vy = CV_FiniteInt Signed IntBits_32 i32_max"
proof -
  from assms(1) obtain x where vx: "vx = CV_FiniteInt Signed IntBits_32 x" and xfit: "int_fits Signed IntBits_32 x"
    by (cases vx) auto
  from assms(2) obtain y where vy: "vy = CV_FiniteInt Signed IntBits_32 y" and yfit: "int_fits Signed IntBits_32 y"
    by (cases vy) auto
  show ?thesis
    unfolding incr_both_core_def vx vy using xfit yfit by (auto simp: int_fits.simps i32_max_def)
qed

lemma incr_both_contract: "extern_fun_contract env incr_both_info (incr_both_core :: 'w ExternFunc)"
  unfolding extern_fun_contract_def
proof (intro conjI)
  let ?i32 = "CoreTy_FiniteInt Signed IntBits_32"
  show "extern_fun_well_typed env incr_both_info (incr_both_core :: 'w ExternFunc)"
    unfolding extern_fun_well_typed_def Let_def
  proof (intro allI impI, elim conjE)
    fix world newWorld :: 'w and tys :: "CoreType list" and vals refUpdates :: "CoreValue list"
      and retVal :: CoreValue
    assume vals_ok: "list_all2 (value_has_type env) vals
                      (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs incr_both_info) tys)) ty) (FI_TmArgs incr_both_info))"
      and call: "incr_both_core world tys vals = Some (newWorld, refUpdates, retVal)"
    from vals_ok obtain vx vy where vals: "vals = [vx, vy]"
      and xt: "value_has_type env vx ?i32" and yt: "value_has_type env vy ?i32"
      by (auto simp: incr_both_info_def list_all2_Cons2)
    from xt obtain x where vx: "vx = CV_FiniteInt Signed IntBits_32 x" and xfit: "int_fits Signed IntBits_32 x"
      by (cases vx) auto
    from yt obtain y where vy: "vy = CV_FiniteInt Signed IntBits_32 y" and yfit: "int_fits Signed IntBits_32 y"
      by (cases vy) auto
    from call[unfolded incr_both_core_def vals vx vy] have lt: "x < i32_max" "y < i32_max"
      and r: "refUpdates = [CV_FiniteInt Signed IntBits_32 (x + 1)]" "retVal = CV_FiniteInt Signed IntBits_32 (y + 1)"
      by (auto split: if_splits)
    from xfit yfit lt have "int_fits Signed IntBits_32 (x + 1)" "int_fits Signed IntBits_32 (y + 1)"
      by (simp_all add: int_fits.simps i32_max_def)
    then show "value_has_type env retVal
            (apply_subst (fmap_of_list (zip (FI_TyArgs incr_both_info) tys)) (FI_ReturnType incr_both_info)) \<and>
          list_all2 (value_has_type env) refUpdates
            (map (\<lambda>(ty, _). apply_subst (fmap_of_list (zip (FI_TyArgs incr_both_info) tys)) ty)
                 (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs incr_both_info)))"
      unfolding r by (simp add: incr_both_info_def)
  qed
  show "extern_fun_respects_purity incr_both_info (incr_both_core :: 'w ExternFunc)"
    unfolding extern_fun_respects_purity_def
    by (auto simp: incr_both_core_def split: list.splits CoreValue.splits if_splits)
  show "extern_fun_ghost_independent incr_both_info (incr_both_core :: 'w ExternFunc)"
    by (rule ghost_independentI)
       (auto simp: incr_both_info_def incr_both_core_def split: list.splits CoreValue.splits if_splits)
qed

lemma incr_both_extern_rep:
  assumes venc: "valid_encoding enc"
  shows "extern_rep env enc hmap incr_both_info (incr_both_core :: 'w ExternFunc) (incr_both_model enc)"
  unfolding extern_rep_def
proof (intro allI impI)
  fix w w' :: 'w and tys vs mem retArgs argVals refUpds ret
  assume tl: "length tys = length (FI_TyArgs incr_both_info)"
    and T: "list_all2 (value_has_type env) vs (map fst (inst_param_types incr_both_info tys))"
    and wf: "mem_wf mem"
    and A: "args_rep env enc hmap incr_both_info tys vs mem retArgs argVals"
    and call: "incr_both_core w tys vs = Some (w', refUpds, ret)"
  let ?i32 = "CoreTy_FiniteInt Signed IntBits_32"
  have tys: "tys = []" using tl by (simp add: incr_both_info_def)
  have tm: "FI_TmArgs incr_both_info = [(?i32, Ref, NotGhost), (?i32, Var, NotGhost)]" by (simp add: incr_both_info_def)
  have ptys: "inst_param_types incr_both_info tys = [(?i32, Ref), (?i32, Var)]"
    by (simp add: inst_param_types_def incr_both_info_def)
  have rk: "ret_kind (FI_ReturnType incr_both_info) = RK_Scalar CTy_I32" by (simp add: incr_both_info_def ret_kind_def)
  have rp: "ref_params incr_both_info = [0]" by (simp add: ref_params_def incr_both_info_def)
  have sz: "gsz env enc ?i32 = 4" by simp
  have bp: "param_by_ptr ?i32 Ref" by (simp add: param_by_ptr_def)
  have nbp: "\<not> param_by_ptr ?i32 Var" by (simp add: param_by_ptr_def)
  define pcs where "pcs = call_pieces env enc incr_both_info tys vs mem retArgs argVals"
  from A have lv: "length vs = 2" and la: "length argVals = 2" and ra: "retArgs = []"
    and ar: "\<forall>i < 2. arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem
               (fst (FI_TmArgs incr_both_info ! i)) (fst (snd (FI_TmArgs incr_both_info ! i)))
               (fst (inst_param_types incr_both_info tys ! i)) (vs ! i) (argVals ! i)"
    unfolding args_rep_def Let_def rk pcs_def[symmetric] by (auto simp: tm)
  from lv obtain vx vy where vs: "vs = [vx, vy]" by (auto simp: length_Suc_conv numeral_2_eq_2)
  from la obtain a ay where av: "argVals = [a, ay]" by (auto simp: length_Suc_conv numeral_2_eq_2)
  from ar[rule_format, of 0] have ar0: "arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem ?i32 Ref ?i32 vx a"
    by (simp add: tm ptys vs av)
  from ar[rule_format, of 1] have ar1: "arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem ?i32 Var ?i32 vy ay"
    by (simp add: tm ptys vs av)
  from ar0[unfolded arg_rep_def] bp obtain b off bs where a: "a = MV_Ptr (MP_Addr b off)"
    and rd0: "mem_read mem (MP_Addr b off) (gsz env enc ?i32) = Some bs"
    and rep: "rep_val env enc hmap mem ?i32 vx bs"
    by auto
  note rd = rd0[unfolded sz]
  from rep obtain x where vx: "vx = CV_FiniteInt Signed IntBits_32 x" and xfit: "int_fits Signed IntBits_32 x"
    and bs: "bs = encode_val enc (MV_Int Signed IntBits_32 x)"
    unfolding rep_val_FiniteInt_iff by blast
  from ar1 have sv: "scalar_val hmap vy = Some ay" unfolding arg_rep_def using nbp by simp
  from T obtain y where vy: "vy = CV_FiniteInt Signed IntBits_32 y" and yfit: "int_fits Signed IntBits_32 y"
    unfolding vs ptys by (cases vy) auto
  from sv have ay: "ay = MV_Int Signed IntBits_32 y" unfolding vy by simp
  \<comment> \<open>the Core function is defined: neither number is I32_MAX\<close>
  from call[unfolded incr_both_core_def vs vx vy] have xlt: "x < i32_max" and ylt: "y < i32_max"
    and E: "w' = w" "refUpds = [CV_FiniteInt Signed IntBits_32 (x + 1)]"
           "ret = CV_FiniteInt Signed IntBits_32 (y + 1)"
    by (auto split: if_splits)
  have x1fit: "int_fits Signed IntBits_32 (x + 1)" and y1fit: "int_fits Signed IntBits_32 (y + 1)"
    using xfit yfit xlt ylt by (simp_all add: int_fits.simps i32_max_def)
  \<comment> \<open>the piece of the call: the four bytes of x, and no block\<close>
  have rt0: "ref_ty incr_both_info tys 0 = ?i32" by (simp add: ref_ty_def ptys rp)
  have rv0: "ref_val incr_both_info vs 0 = vx" by (simp add: ref_val_def rp vs)
  have rq0: "ref_ptr incr_both_info argVals 0 = MP_Addr b off" by (simp add: ref_ptr_def rp av a)
  have pp: "ptr_piece env enc mem ?i32 vx (MP_Addr b off) = ((MP_Addr b off, 4), {})"
    unfolding ptr_piece_def rd0 option.case piece_range_def piece_reach_def vx
    by (simp add: empty_array_def)
  have pc: "pcs = [((MP_Addr b off, 4), {})]"
    unfolding pcs_def call_pieces_def ra rp by (simp add: rt0 rv0 rq0 pp)
  have R: "pieces_R pcs = {(MP_Addr b off, 4)}" and X: "pieces_X pcs = {}"
    unfolding pc by (simp_all add: pieces_R_def pieces_X_def)
  from mem_read_Some_block[OF rd] obtain data where
    lkb: "fmlookup (MM_Blocks mem) b = Some data" and bnd: "off + 4 \<le> length data"
    by auto
  \<comment> \<open>the model reads x and writes x + 1\<close>
  have dec: "decode_val enc CTy_I32 bs = Some (MV_Int Signed IntBits_32 x)"
    unfolding bs by (rule decode_val_encode_val[OF venc]) (use xfit in simp)
  have ld: "mem_load enc mem CTy_I32 (MP_Addr b off) = Some (MV_Int Signed IntBits_32 x)"
    by (rule mem_load_of_read[OF _ dec]) (simp add: rd)
  define new where "new = encode_val enc (MV_Int Signed IntBits_32 (x + 1))"
  have lnew: "length new = 4"
    unfolding new_def using valid_encoding_length[OF venc x1fit] by simp
  define m2 where "m2 = mem \<lparr> MM_Blocks := fmupd b (take off data @ new @ drop (off + 4) data) (MM_Blocks mem) \<rparr>"
  have wr: "mem_write mem (MP_Addr b off) new = Some m2"
    unfolding m2_def using lkb bnd lnew by (simp add: mem_write_def)
  have st: "mem_store enc mem CTy_I32 (MP_Addr b off) (MV_Int Signed IntBits_32 (x + 1)) = Some m2"
    unfolding mem_store_def using wr x1fit by (simp add: new_def)
  have M: "incr_both_model enc w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
           = Some (w, m2, Some (MV_Int Signed IntBits_32 (y + 1)))"
    unfolding incr_both_model_def ra tys av a ay using ld st xlt ylt by simp
  have rd2: "mem_read m2 (MP_Addr b off) 4 = Some new"
    using mem_read_mem_write[OF wr] by (simp add: lnew)
  have fk: "frame_kept (pieces_R pcs) (pieces_X pcs) mem m2"
    unfolding frame_kept_def R X
  proof (intro conjI allI impI)
    fix c dc assume lc: "fmlookup (MM_Blocks mem) c = Some dc"
    show "\<exists>data'. fmlookup (MM_Blocks m2) c = Some data' \<and> length data' = length dc
            \<and> (\<forall>k < length dc.
                  (\<forall>(p, n) \<in> {(MP_Addr b off, 4)}. \<forall>ofs. p = MP_Addr c ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                  \<longrightarrow> data' ! k = dc ! k)"
    proof (cases "c = b")
      case True
      with lc lkb have dc: "dc = data" by simp
      show ?thesis unfolding True dc m2_def using bnd lnew by (auto simp: nth_append)
    next
      case False
      then show ?thesis using lc by (simp add: m2_def)
    qed
  next
    fix c assume "fmlookup (MM_Blocks mem) c = None"
    then show "fmlookup (MM_Blocks m2) c = None" using lkb by (auto simp: m2_def)
  qed
  \<comment> \<open>the new value of x is represented where x was\<close>
  have rep2: "rep_val env enc hmap m2 ?i32 (CV_FiniteInt Signed IntBits_32 (x + 1)) new"
    unfolding rep_val_FiniteInt_iff new_def using x1fit by simp
  have res: "results_rep env enc hmap incr_both_info tys vs mem m2 retArgs argVals
               [CV_FiniteInt Signed IntBits_32 (x + 1)] (CV_FiniteInt Signed IntBits_32 (y + 1))
               (Some (MV_Int Signed IntBits_32 (y + 1)))"
    unfolding results_rep_def rp rk using rd2 rep2
    by (simp add: rt0 rv0 rq0 piece_reach_def)
  show "\<exists>mem' r. incr_both_model enc w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
                   = Some (w', mem', r)
           \<and> frame_kept (pieces_R (call_pieces env enc incr_both_info tys vs mem retArgs argVals))
                        (pieces_X (call_pieces env enc incr_both_info tys vs mem retArgs argVals)) mem mem'
           \<and> MM_Next mem \<le> MM_Next mem' \<and> mem_wf mem'
           \<and> results_rep env enc hmap incr_both_info tys vs mem mem' retArgs argVals refUpds ret r"
    unfolding E pcs_def[symmetric]
    using M fk res mem_wf_write[OF wf wr]
    by (intro exI[of _ m2] exI[of _ "Some (MV_Int Signed IntBits_32 (y + 1))"]) (simp add: m2_def)
qed


section \<open>The models do not leak: extern_no_leak\<close>

(* extern_no_leak (ExternRep.thy) for the pairs above. Four of the models
   only write, and their ref arguments, if they have any, are of a type
   whose values reach no block. free_array frees the one block that its
   argument reaches (the Core function is undefined where an element
   reaches another). alloc_array allocates one block, and the array that
   it hands back has it as its data; where it hands back the array that it
   was given, it allocated nothing. *)

lemma live_blocks_write: "mem_write m p new = Some m' \<Longrightarrow> live_blocks m' = live_blocks m"
  unfolding live_blocks_def mem_write_def
  by (auto split: MPtr.splits option.splits if_splits)

lemma live_blocks_store: "mem_store enc m ty p v = Some m' \<Longrightarrow> live_blocks m' = live_blocks m"
  by (rule live_blocks_write[OF mem_store_write])

(* The blocks of the pieces of a call are those of its ref arguments. *)
lemma call_pieces_X:
  "pieces_X (call_pieces env enc info tys vs mem retArgs argVals)
   = (\<Union>k < length (ref_params info).
        snd (ptr_piece env enc mem (ref_ty info tys k) (ref_val info vs k) (ref_ptr info argVals k)))"
  unfolding pieces_X_def call_pieces_def by auto

lemma call_pieces_X_one:
  assumes "ref_params info = [i]"
  shows "pieces_X (call_pieces env enc info tys vs mem retArgs argVals)
         = snd (ptr_piece env enc mem (ref_ty info tys 0) (ref_val info vs 0) (ref_ptr info argVals 0))"
  unfolding call_pieces_X assms by (simp add: lessThan_Suc)

lemma results_X_one:
  assumes "ref_params info = [i]"
  shows "results_X env enc info tys mem' argVals refUpds
         = snd (ptr_piece env enc mem' (ref_ty info tys 0) (refUpds ! 0) (ref_ptr info argVals 0))"
  unfolding results_X_def assms by (simp add: lessThan_Suc)

lemma ptr_piece_no_blocks:
  assumes "\<And>bs. piece_reach env enc mem ty v bs = {}"
  shows "snd (ptr_piece env enc mem ty v p) = {}"
  unfolding ptr_piece_def using assms by (simp split: option.split)

lemma piece_reach_FiniteInt: "piece_reach env enc mem (CoreTy_FiniteInt s b) v bs = {}"
  unfolding piece_reach_def by (cases v) simp_all

(* A view of an array of integers: the data is not a block of the piece, and
   the elements reach nothing. *)
lemma piece_reach_int_view:
  "piece_reach env enc mem (CoreTy_Array (CoreTy_FiniteInt s b) [CoreDim_Unknown]) v bs = {}"
proof (cases v)
  case (CV_Array al sizes elems)
  have el: "reach_blocks env enc mem (CoreTy_FiniteInt s b) u bs' = {}" for u bs' by (cases u) simp_all
  show ?thesis
    unfolding piece_reach_def CV_Array
    by (auto simp: desc_ptr_def dims_all_fixed_def el split: option.splits MPtr.splits)
qed (simp_all add: piece_reach_def)

lemma print_i32_extern_no_leak:
  "extern_no_leak env enc hmap print_i32_info print_i32_core print_int_model"
proof (rule extern_no_leak_same_blocksI)
  fix w mem args w'' mem' r
  assume "print_int_model w mem args = Some (w'', mem', r)"
  then show "live_blocks mem' = live_blocks mem"
    unfolding print_int_model_def by (auto split: list.splits MVal.splits)
next
  fix tys vs mem retArgs argVals
  show "pieces_X (call_pieces env enc print_i32_info tys vs mem retArgs argVals) = {}"
    unfolding call_pieces_X by (simp add: ref_params_def print_i32_info_def)
qed

lemma id_extern_no_leak:
  "extern_no_leak env enc hmap id_info (id_core :: 'w ExternFunc) id_model"
proof (rule extern_no_leak_same_blocksI)
  fix w :: 'w and mem args w'' mem' r
  assume "id_model w mem args = Some (w'', mem', r)"
  then show "live_blocks mem' = live_blocks mem"
    unfolding id_model_def
    by (auto split: list.splits MVal.splits Signedness.splits IntBits.splits option.splits
             dest: live_blocks_write)
next
  fix tys vs mem retArgs argVals
  show "pieces_X (call_pieces env enc id_info tys vs mem retArgs argVals) = {}"
    unfolding call_pieces_X by (simp add: ref_params_def id_info_def)
qed

lemma fill_extern_no_leak:
  "extern_no_leak env enc hmap fill_info (fill_core :: 'w ExternFunc) (fill_model enc)"
proof (rule extern_no_leak_same_blocksI)
  fix w :: 'w and mem args w'' mem' r
  assume "fill_model enc w mem args = Some (w'', mem', r)"
  then show "live_blocks mem' = live_blocks mem"
    unfolding fill_model_def
    by (auto split: list.splits MVal.splits option.splits if_splits dest: live_blocks_write)
next
  fix tys :: "CoreType list" and vs mem retArgs argVals
  assume "length tys = length (FI_TyArgs fill_info)"
  then have tys: "tys = []" by (simp add: fill_info_def)
  have rp: "ref_params fill_info = [0]" by (simp add: ref_params_def fill_info_def)
  have rt: "ref_ty fill_info tys 0 = CoreTy_Array (CoreTy_FiniteInt Unsigned IntBits_8) [CoreDim_Unknown]"
    unfolding ref_ty_def rp by (simp add: inst_param_types_def fill_info_def tys)
  show "pieces_X (call_pieces env enc fill_info tys vs mem retArgs argVals) = {}"
    unfolding call_pieces_X_one[OF rp] rt by (rule ptr_piece_no_blocks[OF piece_reach_int_view])
qed

lemma incr_both_extern_no_leak:
  "extern_no_leak env enc hmap incr_both_info (incr_both_core :: 'w ExternFunc) (incr_both_model enc)"
proof (rule extern_no_leak_same_blocksI)
  fix w :: 'w and mem args w'' mem' r
  assume "incr_both_model enc w mem args = Some (w'', mem', r)"
  then show "live_blocks mem' = live_blocks mem"
    unfolding incr_both_model_def
    by (auto split: list.splits MVal.splits Signedness.splits IntBits.splits option.splits if_splits
             dest: live_blocks_store)
next
  fix tys :: "CoreType list" and vs mem retArgs argVals
  assume "length tys = length (FI_TyArgs incr_both_info)"
  then have tys: "tys = []" by (simp add: incr_both_info_def)
  have rp: "ref_params incr_both_info = [0]" by (simp add: ref_params_def incr_both_info_def)
  have rt: "ref_ty incr_both_info tys 0 = CoreTy_FiniteInt Signed IntBits_32"
    unfolding ref_ty_def rp by (simp add: inst_param_types_def incr_both_info_def tys)
  show "pieces_X (call_pieces env enc incr_both_info tys vs mem retArgs argVals) = {}"
    unfolding call_pieces_X_one[OF rp] rt by (rule ptr_piece_no_blocks[OF piece_reach_FiniteInt])
qed

(* free_array. The argument reaches the block of its data and nothing else,
   because no element holds an allocated array (where the Core function is
   defined); the model frees that block. So no block of the piece is live
   afterwards, and none is new. The environment has to be well formed for
   the step from "not allocated" to "reaches no block"
   (unallocated_reach_empty). *)
lemma free_array_extern_no_leak:
  assumes venc: "valid_encoding enc" and wfe: "tyenv_well_formed env"
  shows "extern_no_leak env enc hmap free_array_info (free_array_core :: ExampleWorld ExternFunc)
           (free_array_model enc)"
  unfolding extern_no_leak_def
proof (intro allI impI)
  fix w w' w'' :: ExampleWorld and tys vs mem retArgs argVals refUpds ret mem' r
  assume tl: "length tys = length (FI_TyArgs free_array_info)"
    and tyok: "\<forall>ty \<in> set tys. type_tyvars ty = {} \<and> is_well_kinded env ty \<and> is_complete_type ty \<and> math_free ty
                               \<and> gsz env enc ty < u64_max"
    and T: "list_all2 (value_has_type env) vs (map fst (inst_param_types free_array_info tys))"
    and wf: "mem_wf mem"
    and A: "args_rep env enc hmap free_array_info tys vs mem retArgs argVals"
    and call: "free_array_core w tys vs = Some (w', refUpds, ret)"
    and M: "free_array_model enc w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
              = Some (w'', mem', r)"
  let ?P = "enc_ptr_size enc"
  let ?Z = "replicate (?P + 8) (MB_Byte 0)"
  from tl obtain ty where tys: "tys = [ty]" by (auto simp: free_array_info_def length_Suc_conv)
  let ?aty = "CoreTy_Array ty [CoreDim_Allocatable]"
  have tm: "FI_TmArgs free_array_info = [(CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable], Ref, NotGhost)]"
    by (simp add: free_array_info_def)
  have ptys: "inst_param_types free_array_info tys = [(?aty, Ref)]"
    by (simp add: inst_param_types_def free_array_info_def tys)
  have rk: "ret_kind (FI_ReturnType free_array_info) = RK_Unit" by (simp add: free_array_info_def ret_kind_def)
  have rp: "ref_params free_array_info = [0]" by (simp add: ref_params_def free_array_info_def)
  have nf: "\<not> dims_all_fixed [CoreDim_Allocatable]" by (simp add: dims_all_fixed_def)
  have sz: "gsz env enc ?aty = ?P + 8" using nf by (simp add: desc_size_def)
  have cty: "is_complete_type ?aty" and cel: "is_complete_type ty" using tyok tys by simp_all
  have bp: "param_by_ptr (CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable]) Ref" by (simp add: param_by_ptr_def)
  define pcs where "pcs = call_pieces env enc free_array_info tys vs mem retArgs argVals"
  from A have lv: "length vs = 1" and la: "length argVals = 1" and ra: "retArgs = []"
    and ar: "arg_rep env enc hmap (pieces_R pcs) (pieces_X pcs) mem
               (CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable]) Ref ?aty (vs ! 0) (argVals ! 0)"
    unfolding args_rep_def Let_def rk tm ptys pcs_def[symmetric] by auto
  from lv obtain v where vs: "vs = [v]" by (auto simp: length_Suc_conv)
  from la obtain a where av: "argVals = [a]" by (auto simp: length_Suc_conv)
  from ar[unfolded arg_rep_def vs av] bp obtain b off bs where a: "a = MV_Ptr (MP_Addr b off)"
    and rd0: "mem_read mem (MP_Addr b off) (gsz env enc ?aty) = Some bs"
    and rep: "rep_val env enc hmap mem ?aty v bs"
    by auto
  note rd = rd0[unfolded sz]
  from T have vt: "value_has_type env v ?aty" unfolding vs ptys by simp
  from value_has_type_Array[OF vt] obtain sizes elems where v: "v = CV_Array True sizes elems"
    and elt: "\<And>idx u. fmlookup elems idx = Some u \<Longrightarrow> value_has_type env u ty"
    by (auto simp: allocatable_dims_def)
  \<comment> \<open>no element holds an allocated array\<close>
  have nal: "\<not> is_allocated (\<lambda>_ _ _. False) u" if "fmlookup elems idx = Some u" for idx u
    using call fmran'I[OF that] unfolding free_array_core_def vs v by (auto split: if_splits)
  \<comment> \<open>the piece of the call: what the argument reaches\<close>
  let ?X = "reach_blocks env enc mem ?aty v bs"
  have rt0: "ref_ty free_array_info tys 0 = ?aty" by (simp add: ref_ty_def ptys rp)
  have rv0: "ref_val free_array_info vs 0 = v" by (simp add: ref_val_def rp vs)
  have rq0: "ref_ptr free_array_info argVals 0 = MP_Addr b off" by (simp add: ref_ptr_def rp av a)
  have pp: "snd (ptr_piece env enc mem ?aty v (MP_Addr b off)) = ?X"
    unfolding ptr_piece_def rd0 option.case piece_reach_def using cty by simp
  have X: "pieces_X pcs = ?X"
    unfolding pcs_def call_pieces_X_one[OF rp] rt0 rv0 rq0 by (rule pp)
  \<comment> \<open>the descriptor, and what the argument reaches: the block of its data\<close>
  obtain p where tk: "take ?P bs = encode_ptr enc p"
    and nz: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims [CoreDim_Allocatable]) p
                                      (gsz env enc ty * sizes_count sizes) data
                              \<and> (\<forall>idx u. fmlookup elems idx = Some u \<longrightarrow>
                                   rep_val env enc hmap mem ty u
                                     (slice (elem_offset (gsz env enc ty) sizes idx) (gsz env enc ty) data))"
    and z: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
  proof (rule rep_val_Desc_E[OF rep[unfolded v] nf])
    fix p0
    assume a: "take ?P bs = encode_ptr enc p0"
      and b: "sizes_count sizes = 0 \<Longrightarrow> p0 = MP_Null"
      and c: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims [CoreDim_Allocatable]) p0
                                      (gsz env enc ty * sizes_count sizes) data
                              \<and> (\<forall>idx u. fmlookup elems idx = Some u \<longrightarrow>
                                   rep_val env enc hmap mem ty u
                                     (slice (elem_offset (gsz env enc ty) sizes idx) (gsz env enc ty) data))"
    show thesis by (rule that[of p0, OF a c b])
  qed
  have dp: "decode_ptr enc (take ?P bs) = Some p" unfolding tk by (rule decode_ptr_encode_ptr[OF venc])
  have Xsub: "?X \<subseteq> (case p of MP_Null \<Rightarrow> {} | MP_Addr blk o' \<Rightarrow> {blk})"
  proof (cases p)
    case MP_Null
    then show ?thesis unfolding v using nf dp by simp
  next
    case (MP_Addr blk o')
    with z have cnt: "sizes_count sizes \<noteq> 0" by auto
    from nz[OF cnt] obtain data where dr: "data_region_ok mem True p (gsz env enc ty * sizes_count sizes) data"
      and els: "\<And>idx u. fmlookup elems idx = Some u \<Longrightarrow>
                  rep_val env enc hmap mem ty u (slice (elem_offset (gsz env enc ty) sizes idx) (gsz env enc ty) data)"
      by (auto simp: allocatable_dims_def)
    from dr have rdd: "mem_read mem (MP_Addr blk o') (gsz env enc ty * sizes_count sizes) = Some data"
      unfolding data_region_ok_def MP_Addr by auto
    have el0: "reach_blocks env enc mem ty u (slice (elem_offset (gsz env enc ty) sizes idx) (gsz env enc ty) data) = {}"
      if lk: "fmlookup elems idx = Some u" for idx u
      by (rule unallocated_reach_empty[OF venc wfe els[OF lk] elt[OF lk] cel nal[OF lk]])
    show ?thesis unfolding v MP_Addr using nf dp[unfolded MP_Addr] rdd el0 by auto
  qed
  \<comment> \<open>what the model did\<close>
  have rdp: "mem_read mem (MP_Addr b off) ?P = Some (take ?P bs)"
    using mem_read_sub[OF rd, of 0 ?P] by (simp add: slice_def)
  have ld: "mem_load enc mem CTy_CharPtr (MP_Addr b off) = Some (MV_Ptr p)"
    by (rule mem_load_of_read[where bs = "take ?P bs"]) (simp_all add: rdp tk decode_ptr_encode_ptr[OF venc])
  from M[unfolded free_array_model_def ra tys av a] ld obtain m1 where
    fr: "(case p of MP_Null \<Rightarrow> Some mem | MP_Addr blk o' \<Rightarrow> if o' = 0 then mem_free mem blk else None) = Some m1"
    and wr: "mem_write m1 (MP_Addr b off) ?Z = Some mem'"
    by (auto split: option.splits)
  have l1: "live_blocks mem' = live_blocks m1" by (rule live_blocks_write[OF wr])
  have l2: "live_blocks m1 = live_blocks mem - (case p of MP_Null \<Rightarrow> {} | MP_Addr blk o' \<Rightarrow> {blk})"
    using fr unfolding live_blocks_def mem_free_def
    by (cases p) (auto split: if_splits)
  show "(\<forall>b'. MM_Next mem \<le> b' \<longrightarrow> b' \<in> live_blocks mem'
              \<longrightarrow> b' \<in> results_X env enc free_array_info tys mem' argVals refUpds)
      \<and> (\<forall>b' \<in> pieces_X (call_pieces env enc free_array_info tys vs mem retArgs argVals).
              b' \<in> live_blocks mem' \<longrightarrow> b' \<in> results_X env enc free_array_info tys mem' argVals refUpds)"
  proof (intro conjI allI ballI impI)
    fix b' assume "MM_Next mem \<le> b'" and "b' \<in> live_blocks mem'"
    with l1 l2 mem_wf_live[OF wf, of b'] show "b' \<in> results_X env enc free_array_info tys mem' argVals refUpds"
      by auto
  next
    fix b' assume "b' \<in> pieces_X (call_pieces env enc free_array_info tys vs mem retArgs argVals)"
      and "b' \<in> live_blocks mem'"
    with X[unfolded pcs_def] Xsub l1 l2 show "b' \<in> results_X env enc free_array_info tys mem' argVals refUpds"
      by auto
  qed
qed

(* alloc_array. The argument is an array with no elements, which reaches no
   block. The model allocates one block or none, and frees none. If it
   allocated one it returns true, so the Core function handed back the
   array of `size` elements (the two functions agree: alloc_array_extern_rep),
   whose data is a block that did not exist before: the new one. *)
lemma alloc_array_model_blocks:
  assumes "alloc_array_oracle_model enc ask w mem args = Some (w'', mem', r)"
  shows "(mem' = mem \<and> r = Some (MV_U8 0))
       \<or> (live_blocks mem' = insert (MM_Next mem) (live_blocks mem) \<and> r = Some (MV_U8 1))"
proof -
  have al: "live_blocks m1 = insert (MM_Next mem) (live_blocks mem)" if "mem_alloc mem bs0 = (m1, b)" for bs0 m1 b
    using that unfolding live_blocks_def mem_alloc_def by auto
  from assms show ?thesis
    unfolding alloc_array_oracle_model_def
    by (auto split: list.splits MVal.splits Signedness.splits IntBits.splits prod.splits option.splits if_splits
             simp: Let_def dest!: live_blocks_store al)
qed

lemma alloc_array_extern_no_leak:
  fixes dflt :: "CoreType \<Rightarrow> CoreValue" and ask :: "'w \<Rightarrow> nat \<Rightarrow> bool \<times> 'w"
  assumes venc: "valid_encoding enc"
    and dz: "\<And>ty mem. type_tyvars ty = {} \<Longrightarrow> is_well_kinded env ty \<Longrightarrow> is_complete_type ty \<Longrightarrow> math_free ty
                \<Longrightarrow> rep_val env enc hmap mem ty (dflt ty) (replicate (gsz env enc ty) (MB_Byte 0))"
  shows "extern_no_leak env enc hmap alloc_array_info (alloc_array_oracle env enc ask dflt)
           (alloc_array_oracle_model enc ask)"
  unfolding extern_no_leak_def
proof (intro allI impI)
  fix w w' w'' :: 'w and tys vs mem retArgs argVals refUpds ret mem' r
  let ?info = alloc_array_info
  let ?E = "alloc_array_oracle env enc ask dflt"
  assume tl: "length tys = length (FI_TyArgs ?info)"
    and tyok: "\<forall>ty \<in> set tys. type_tyvars ty = {} \<and> is_well_kinded env ty \<and> is_complete_type ty \<and> math_free ty
                               \<and> gsz env enc ty < u64_max"
    and T: "list_all2 (value_has_type env) vs (map fst (inst_param_types ?info tys))"
    and wf: "mem_wf mem"
    and A: "args_rep env enc hmap ?info tys vs mem retArgs argVals"
    and call: "?E w tys vs = Some (w', refUpds, ret)"
    and M: "alloc_array_oracle_model enc ask w mem (retArgs @ map (\<lambda>ty. MV_U64 (int (gsz env enc ty))) tys @ argVals)
              = Some (w'', mem', r)"
  let ?P = "enc_ptr_size enc"
  from tl obtain ty where tys: "tys = [ty]" by (auto simp: alloc_array_info_def length_Suc_conv)
  let ?aty = "CoreTy_Array ty [CoreDim_Allocatable]"
  have nf: "\<not> dims_all_fixed [CoreDim_Allocatable]" by (simp add: dims_all_fixed_def)
  have cty: "is_complete_type ?aty" using tyok tys by simp
  have rp: "ref_params ?info = [0]" by (simp add: ref_params_def alloc_array_info_def)
  have ptys: "inst_param_types ?info tys = [(?aty, Ref), (CoreTy_FiniteInt Unsigned IntBits_64, Var)]"
    by (simp add: inst_param_types_def alloc_array_info_def tys)
  have rt0: "ref_ty ?info tys 0 = ?aty" by (simp add: ref_ty_def ptys rp)
  have rk: "ret_kind (FI_ReturnType ?info) = RK_Scalar CTy_U8" by (simp add: alloc_array_info_def ret_kind_def)
  \<comment> \<open>the model does what the Core function does\<close>
  from extern_repD[OF alloc_array_extern_rep[OF venc dz, of ask] tl tyok T wf A call] M
  have res: "results_rep env enc hmap ?info tys vs mem mem' retArgs argVals refUpds ret r" by auto
  \<comment> \<open>the argument is an array with no elements\<close>
  from call obtain al elems sg bits n where vs: "vs = [CV_Array al [0] elems, CV_FiniteInt sg bits n]" and n0: "n \<noteq> 0"
    using alloc_array_oracle_defined[of env enc ask dflt w tys vs] by auto
  have X: "pieces_X (call_pieces env enc ?info tys vs mem retArgs argVals) = {}"
  proof -
    define v0 where "v0 = vs ! 0"
    have v0e: "v0 = CV_Array al [0] elems" unfolding v0_def vs by simp
    have tm: "FI_TmArgs ?info = [(CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable], Ref, NotGhost),
                                 (CoreTy_FiniteInt Unsigned IntBits_64, Var, NotGhost)]"
      by (simp add: alloc_array_info_def)
    have bp: "param_by_ptr (CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable]) Ref" by (simp add: param_by_ptr_def)
    from A have ar: "\<forall>i < length (FI_TmArgs ?info). arg_rep env enc hmap
               (pieces_R (call_pieces env enc ?info tys vs mem retArgs argVals))
               (pieces_X (call_pieces env enc ?info tys vs mem retArgs argVals)) mem
               (fst (FI_TmArgs ?info ! i)) (fst (snd (FI_TmArgs ?info ! i)))
               (fst (inst_param_types ?info tys ! i)) (vs ! i) (argVals ! i)"
      unfolding args_rep_def Let_def by blast
    have ar0: "arg_rep env enc hmap
               (pieces_R (call_pieces env enc ?info tys vs mem retArgs argVals))
               (pieces_X (call_pieces env enc ?info tys vs mem retArgs argVals)) mem
               (CoreTy_Array (CoreTy_Var ''T'') [CoreDim_Allocatable]) Ref ?aty v0 (argVals ! 0)"
      using ar[rule_format, of 0] unfolding tm ptys v0_def by simp
    from ar0[unfolded arg_rep_def] bp obtain b off bs where a0: "argVals ! 0 = MV_Ptr (MP_Addr b off)"
      and rd0: "mem_read mem (MP_Addr b off) (gsz env enc ?aty) = Some bs"
      and rep0: "rep_val env enc hmap mem ?aty v0 bs"
      by auto
    from rep_val_Desc_E[OF rep0[unfolded v0e] nf] obtain p where tk: "take ?P bs = encode_ptr enc p"
      and pn: "p = MP_Null"
      by (auto simp: sizes_count_def)
    have "decode_ptr enc (take ?P bs) = Some p" unfolding tk by (rule decode_ptr_encode_ptr[OF venc])
    then have dn: "decode_ptr enc (take ?P bs) = Some MP_Null" unfolding pn .
    have "reach_blocks env enc mem ?aty (CV_Array al [0] elems) bs = {}" using nf dn by simp
    then have "piece_reach env enc mem ?aty (CV_Array al [0] elems) bs = {}" unfolding piece_reach_def using cty by simp
    then have "snd (ptr_piece env enc mem ?aty (CV_Array al [0] elems) (MP_Addr b off)) = {}"
      unfolding ptr_piece_def rd0 option.case by simp
    moreover have "ref_val ?info vs 0 = CV_Array al [0] elems" unfolding ref_val_def rp by (simp add: vs)
    moreover have "ref_ptr ?info argVals 0 = MP_Addr b off" unfolding ref_ptr_def rp by (simp add: a0)
    ultimately show ?thesis
      unfolding call_pieces_X_one[OF rp] rt0 by simp
  qed
  show "(\<forall>b'. MM_Next mem \<le> b' \<longrightarrow> b' \<in> live_blocks mem'
              \<longrightarrow> b' \<in> results_X env enc ?info tys mem' argVals refUpds)
      \<and> (\<forall>b' \<in> pieces_X (call_pieces env enc ?info tys vs mem retArgs argVals).
              b' \<in> live_blocks mem' \<longrightarrow> b' \<in> results_X env enc ?info tys mem' argVals refUpds)"
  proof (intro conjI allI ballI impI)
    fix b' assume "b' \<in> pieces_X (call_pieces env enc ?info tys vs mem retArgs argVals)"
    with X show "b' \<in> results_X env enc ?info tys mem' argVals refUpds" by simp
  next
    fix b' assume nb: "MM_Next mem \<le> b'" and lv: "b' \<in> live_blocks mem'"
    from alloc_array_model_blocks[OF M] show "b' \<in> results_X env enc ?info tys mem' argVals refUpds"
    proof (elim disjE conjE)
      assume "mem' = mem"
      with lv mem_wf_live[OF wf, of b'] nb show ?thesis by simp
    next
      assume l: "live_blocks mem' = insert (MM_Next mem) (live_blocks mem)" and r: "r = Some (MV_U8 1)"
      from lv l mem_wf_live[OF wf, of b'] nb have b': "b' = MM_Next mem" by auto
      \<comment> \<open>the model returned true, so the Core function handed back the new array\<close>
      from res[unfolded results_rep_def rk] r have sv: "scalar_val hmap ret = Some (MV_U8 1)" by auto
      from call sv have ru: "refUpds = [CV_Array True [n] (fmap_of_list (map (\<lambda>idx. (idx, dflt ty)) (all_indices [n])))]"
        unfolding alloc_array_oracle_def tys vs
        by (auto split: if_splits prod.splits)
      let ?u = "CV_Array True [n] (fmap_of_list (map (\<lambda>idx. (idx, dflt ty)) (all_indices [n])))"
      define u0 where "u0 = refUpds ! 0"
      have u0e: "u0 = ?u" unfolding u0_def ru by simp
      from res[unfolded results_rep_def rp] obtain bs0 where
        rd0: "mem_read mem' (ref_ptr ?info argVals 0) (gsz env enc (ref_ty ?info tys 0)) = Some bs0"
        and rep0: "rep_val env enc hmap mem' (ref_ty ?info tys 0) u0 bs0"
        and sub0: "piece_reach env enc mem' (ref_ty ?info tys 0) u0 bs0
                    \<subseteq> pieces_X (call_pieces env enc ?info tys vs mem retArgs argVals) \<union> {MM_Next mem ..}"
        unfolding u0_def by auto
      obtain bs' where
        rd': "mem_read mem' (ref_ptr ?info argVals 0) (gsz env enc ?aty) = Some bs'"
        and rep': "rep_val env enc hmap mem' ?aty ?u bs'"
        and sub: "piece_reach env enc mem' ?aty ?u bs'
                    \<subseteq> pieces_X (call_pieces env enc ?info tys vs mem retArgs argVals) \<union> {MM_Next mem ..}"
        using rd0 rep0 sub0 unfolding rt0 u0e by blast
      from T have "0 \<le> n" unfolding vs ptys by auto
      with n0 have cnt: "sizes_count [n] \<noteq> 0" by (simp add: sizes_count_def)
      have "\<exists>p data. take ?P bs' = encode_ptr enc p
                \<and> data_region_ok mem' True p (gsz env enc ty * sizes_count [n]) data"
        by (rule rep_val_Desc_E[OF rep' nf]) (use cnt in \<open>auto simp: allocatable_dims_def\<close>)
      then obtain p data where tk: "take ?P bs' = encode_ptr enc p"
        and dr: "data_region_ok mem' True p (gsz env enc ty * sizes_count [n]) data"
        by blast
      from dr obtain blk where p: "p = MP_Addr blk 0" and lb: "fmlookup (MM_Blocks mem') blk = Some data"
        unfolding data_region_ok_def by auto
      have dp: "decode_ptr enc (take ?P bs') = Some (MP_Addr blk 0)"
        unfolding tk p by (rule decode_ptr_encode_ptr[OF venc])
      have "blk \<in> reach_blocks env enc mem' ?aty ?u bs'" using nf dp by simp
      then have inr: "blk \<in> piece_reach env enc mem' ?aty ?u bs'" unfolding piece_reach_def using cty by simp
      with sub X have "MM_Next mem \<le> blk" by auto
      moreover from lb have "blk \<in> live_blocks mem'" by (simp add: live_blocks_def)
      ultimately have "blk = MM_Next mem" using l mem_wf_live[OF wf, of blk] by auto
      with inr b' have "b' \<in> snd (ptr_piece env enc mem' ?aty ?u (ref_ptr ?info argVals 0))"
        unfolding ptr_piece_def rd' by simp
      then show ?thesis unfolding results_X_one[OF rp] rt0 ru by simp
    qed
  qed
qed

theorem alloc_array_default_extern_no_leak:
  fixes st :: "'w InterpState" and ask :: "'w \<Rightarrow> nat \<Rightarrow> bool \<times> 'w"
  assumes "valid_encoding enc" and "datatypes_acyclic env" and "dt_tables_ok env"
    and "tables_math_free env" and "hmap 0 = MP_Null"
    and "state_matches_env st env storeTyping" and "tyenv_well_formed env"
  shows "extern_no_leak env enc hmap alloc_array_info (alloc_array_oracle env enc ask (dflt_of st))
           (alloc_array_oracle_model enc ask)"
  by (rule alloc_array_extern_no_leak[OF assms(1)]) (rule dflt_of_rep_zero[where hmap = hmap, OF assms])

end
