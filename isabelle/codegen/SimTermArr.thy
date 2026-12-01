theory SimTermArr
  imports SimTermAgg
begin

(* ========================================================================== *)
(* The simulation of terms: array literals *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

section \<open>Helpers: lists and the value of a literal\<close>

(* A map over the positions of a list, written with zip (as the generator
   writes the stores of an array literal) and with nth. *)
lemma map_zip_upt:
  "length es = n \<Longrightarrow> map (\<lambda>(k, e). f k e) (zip [0..<n] es) = map (\<lambda>k. f k (es ! k)) [0..<n]"
  by (rule nth_equalityI) simp_all

(* The elements of the value of an array literal (make_1d_array). *)
lemma lit_array_elems:
  assumes "fmlookup (fmap_of_list (zip (map (\<lambda>i. [int i]) [0..<length vals]) vals)) idx = Some v"
  shows "\<exists>i < length vals. idx = [int i] \<and> v = vals ! i"
proof -
  from assms have "(idx, v) \<in> set (zip (map (\<lambda>i. [int i]) [0..<length vals]) vals)"
    by (simp add: fmlookup_of_list map_of_SomeD)
  then obtain i where i: "i < length vals" and a: "map (\<lambda>i. [int i]) [0..<length vals] ! i = idx"
    and b: "vals ! i = v"
    by (auto simp: in_set_zip)
  from a i have "idx = [int i]" by simp
  with i b show ?thesis by blast
qed

(* The indices of a well-typed array value are those of its sizes. *)
lemma array_typed_dom:
  "value_has_type env (CV_Array al sizes elems) (CoreTy_Array ety dims)
   \<Longrightarrow> fmdom elems = fset_of_list (all_indices sizes)"
  by (simp add: fmap_matches_sizes_def)

(* The offset of an element of a one-dimensional array. *)
lemma elem_offset_1d: "elem_offset esz [n] [int i] = esz * i"
  by (simp add: elem_offset_def)


context codegen_sim
begin

section \<open>Helpers: sizes and reachable blocks\<close>

(* The size expression of the type of an array literal is the one the
   generator writes for its buffer. *)
lemma cg_size_lit_array:
  "cg_size cg (CoreTy_Array ety [CoreDim_Fixed (int n)]) = e_mul (cg_size cg ety) (u64_lit n)"
proof -
  have af: "dims_all_fixed [CoreDim_Fixed (int n)]" by (simp add: dims_all_fixed_def)
  have dc: "dims_count [CoreDim_Fixed (int n)] = n" by (simp add: dims_count_def)
  show ?thesis
    unfolding cg_size_def size_of_def size_expr_def tsz_expr.simps if_P[OF af] dc by (rule refl)
qed

(* A fixed array all of whose elements reach no block reaches no block. *)
lemma reach_blocks_FixedArray_empty:
  assumes "dims_all_fixed dims"
    and "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow>
           reach_blocks genv enc mem elemTy v
             (slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) bs) = {}"
  shows "reach_blocks genv enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs = {}"
  using assms by auto


section \<open>The stores of the elements\<close>

(* The stores of the first j elements into the buffer (the block b, which
   the results of the elements do not depend on: b is not in F). The
   results are valid in the state before the stores, and stay valid during
   them, since the stores write the block b only. Afterwards the range of
   each element that was stored holds the bytes of its value. *)
lemma array_stores:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and wk: "is_well_kinded (CG_TyEnv cg) ety" and cpl: "is_complete_type ety"
    and szs: "0 < n \<Longrightarrow> szok st ety"
    and lk: "MiniCSemantics.lookup_var ms tmp = Some (MVar_Buf b)"
    and foot: "FM_Foot fm \<subseteq> {..<b}" and bF: "b \<notin> F"
    and blk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
    and room: "gsz genv enc (ity st ety) * n \<le> length data"
    and les: "length es = n" and lvs: "length vals = n"
    and res: "\<And>i. i < n \<Longrightarrow> res_ok F st ms (es ! i) ety (vals ! i)"
    and vts: "\<And>i. i < n \<Longrightarrow> value_has_type genv (vals ! i) (ity st ety)"
    and na: "\<forall>v \<in> set vals. \<not> is_allocated (IS_ExternAlloc st) v"
    and fits: "gsz genv enc (ity st ety) * n < u64_max" and nfit: "n < u64_max"
  shows "j \<le> n \<Longrightarrow>
         \<exists>ms' data'. runs ctx ms (map (\<lambda>k. store_at cg ety (CodeGenEnv.ptr_add (ME_AddrOf tmp)
                                                   (e_mul (cg_size cg ety) (u64_lit k))) (es ! k)) [0..<j])
                        ms' MO_Normal
           \<and> mextw b ms ms' \<and> keeps F ms ms'
           \<and> MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms
           \<and> fmlookup (MM_Blocks (MS_Mem ms')) b = Some data' \<and> length data' = length data
           \<and> (\<forall>i < j. unalloc_rep (ity st ety) (vals ! i)
                         (slice (gsz genv enc (ity st ety) * i) (gsz genv enc (ity st ety)) data'))"
proof (induction j)
  case 0
  show ?case by (intro exI[of _ ms] exI[of _ data]) (simp add: blk)
next
  case (Suc j)
  let ?esz = "gsz genv enc (ity st ety)"
  let ?f = "\<lambda>k. store_at cg ety (CodeGenEnv.ptr_add (ME_AddrOf tmp)
                                    (e_mul (cg_size cg ety) (u64_lit k))) (es ! k)"
  from Suc.prems have jn: "j < n" and jle: "j \<le> n" by simp_all
  from Suc.IH[OF jle] obtain msj dataj where
    runj: "runs ctx ms (map ?f [0..<j]) msj MO_Normal"
    and xj: "mextw b ms msj" and kj: "keeps F ms msj"
    and lvj: "MiniCSemantics.lookup_var msj = MiniCSemantics.lookup_var ms"
    and blkj: "fmlookup (MM_Blocks (MS_Mem msj)) b = Some dataj" and ldj: "length dataj = length data"
    and repsj: "\<forall>i < j. unalloc_rep (ity st ety) (vals ! i) (slice (?esz * i) ?esz dataj)"
    by (elim exE conjE)
  \<comment> \<open>the state before the store of element j\<close>
  have frj: "frame_rel cg fm st msj" by (rule frame_rel_mextw[OF fr xj foot])
  have lkj: "MiniCSemantics.lookup_var msj tmp = Some (MVar_Buf b)" unfolding lvj by (rule lk)
  have szk: "szok st ety" by (rule szs) (use jn in simp)
  have rj: "res_ok F st msj (es ! j) ety (vals ! j)" by (rule res_ok_keeps[OF res[OF jn] kj])
  note vtj = vts[OF jn]
  have fj: "?esz * j < u64_max" by (rule le_less_trans[OF mult_le_mono2[OF jle] fits])
  have jl: "j < u64_max" using jn nfit by simp
  have offv: "eval_expr enc msj (e_mul (cg_size cg ety) (u64_lit j)) = Some (MV_U64 (int (?esz * j)))"
    by (rule eval_e_mul[OF eval_cg_size(1)[OF frj wk szk] eval_u64_lit_Some[OF jl] fj])
  have "?esz * Suc j \<le> ?esz * n" using jn by (intro mult_le_mono2) simp
  then have rng: "?esz * j + ?esz \<le> length dataj" using room ldj by simp
  \<comment> \<open>the store\<close>
  have "\<exists>bs m'. runs1 ctx msj (?f j) (msj \<lparr> MS_Mem := m' \<rparr>) MO_Normal
          \<and> mem_write (MS_Mem msj) (MP_Addr b (?esz * j)) bs = Some m'
          \<and> fmlookup (MM_Blocks m') b = Some (splice (?esz * j) bs dataj)
          \<and> length bs = ?esz
          \<and> rep_val genv enc hmap m' (ity st ety) (vals ! j) bs"
    by (rule buf_store[OF frj wk szk rj vtj lkj blkj offv rng bF]) (intro exI conjI)
  then obtain bs m2 where
    run2: "runs1 ctx msj (?f j) (msj \<lparr> MS_Mem := m2 \<rparr>) MO_Normal"
    and wr2: "mem_write (MS_Mem msj) (MP_Addr b (?esz * j)) bs = Some m2"
    and blk2: "fmlookup (MM_Blocks m2) b = Some (splice (?esz * j) bs dataj)"
    and len2: "length bs = ?esz"
    and rep2: "rep_val genv enc hmap m2 (ity st ety) (vals ! j) bs"
    by (elim exE conjE)
  let ?ms' = "msj \<lparr> MS_Mem := m2 \<rparr>" and ?data' = "splice (?esz * j) bs dataj"
  have vj: "vals ! j \<in> set vals" using jn lvs by simp
  have vp: "value_position st (Inr (vals ! j)) = Inr (vals ! j)"
    using na vj by (simp add: value_position_Inr_iff)
  have ur: "unalloc_rep (ity st ety) (vals ! j) bs"
    by (rule unalloc_repI[OF rep2 value_position_reach(2)[OF fr vp vtj cpl rep2]])
  \<comment> \<open>the state after it\<close>
  have unf: "map ?f [0..<Suc j] = map ?f [0..<j] @ [?f j]" by simp
  have run: "runs ctx ms (map ?f [0..<Suc j]) ?ms' MO_Normal"
    unfolding unf by (rule runs_snoc[OF runj run2])
  have x: "mextw b ms ?ms'" by (rule mextw_trans'[OF xj mextw_write[OF wr2 le_refl]])
  have kp: "keeps F ms ?ms'" by (rule keeps_trans[OF kj keeps_write[OF wr2 bF]])
  have "MiniCSemantics.lookup_var ?ms' = MiniCSemantics.lookup_var msj" by simp
  then have lv: "MiniCSemantics.lookup_var ?ms' = MiniCSemantics.lookup_var ms" unfolding lvj .
  have blk': "fmlookup (MM_Blocks (MS_Mem ?ms')) b = Some ?data'" using blk2 by simp
  have wrng: "?esz * j + length bs \<le> length dataj" using rng len2 by simp
  have ld': "length ?data' = length data" using length_splice[OF wrng] ldj by simp
  have reps': "\<forall>i < Suc j. unalloc_rep (ity st ety) (vals ! i) (slice (?esz * i) ?esz ?data')"
  proof (intro allI impI)
    fix i assume i: "i < Suc j"
    show "unalloc_rep (ity st ety) (vals ! i) (slice (?esz * i) ?esz ?data')"
    proof (cases "i = j")
      case True
      have "slice (?esz * j) ?esz ?data' = bs" using slice_splice_same[OF wrng] len2 by simp
      then show ?thesis unfolding True using ur by simp
    next
      case False
      with i have ij: "i < j" by simp
      have "?esz * Suc i \<le> ?esz * j" using ij by (intro mult_le_mono2) simp
      then have dj: "?esz * i + ?esz \<le> ?esz * j \<or> ?esz * j + length bs \<le> ?esz * i" by simp
      have "slice (?esz * i) ?esz ?data' = slice (?esz * i) ?esz dataj"
        by (rule slice_splice_disjoint[OF dj wrng])
      then show ?thesis using repsj ij by simp
    qed
  qed
  show ?case
    by (intro exI[of _ ?ms'] exI[of _ ?data'] conjI) (rule run x kp lv blk' ld' reps')+
qed


section \<open>Array literals\<close>

(* The array temporary is declared first, then all the statements of the
   elements run, then all the stores. The result of element k has to
   survive the stores of the elements before it, which write the array
   temporary: a block that is older than the element's own statements and
   not in the footprint. *)
lemma term_sim_own_LitArray:
  assumes IH: "terms_sim k tms"
  shows "term_sim_own (Suc k) (CoreTm_LitArray ety tms)"
proof (rule term_sim_ownI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_LitArray ety tms) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_LitArray ety tms) = Some ty"
    and sz: "term_szok cg st (CoreTm_LitArray ety tms)"
    and ev: "interp_term d (Suc k) st (CoreTm_LitArray ety tms) = Inr v"
  let ?env = "CG_TyEnv cg"
  let ?n = "length tms"
  let ?esz = "gsz genv enc (ity st ety)"
  let ?store = "\<lambda>tmp k e. store_at cg ety (CodeGenEnv.ptr_add (ME_AddrOf tmp)
                                              (e_mul (cg_size cg ety) (u64_lit k))) e"
  \<comment> \<open>typing\<close>
  note lat = lit_array_typed[OF ty]
  from ty have wke: "is_well_kinded ?env ety" and cpl: "is_complete_type ety"
    by (auto split: if_splits)
  have tys: "list_all2 (\<lambda>tm ty. core_term_type ?env NotGhost tm = Some ty) tms (replicate ?n ety)"
    using lat(2) by (simp add: list_all2_conv_all_nth)
  have sc: "scalar_ty ty = None" unfolding lat(1) by simp
  have wkd: "is_well_kinded ?env ty" by (rule fr_type_wk[OF fr ty])
  from term_all_type[OF sz] ty have szd: "szok st ty" by auto
  have szt: "\<forall>t \<in> set tms. term_szok cg st t" using term_all_LitArray[OF sz] by blast
  have sze: "szok st ety" if "0 < ?n"
  proof -
    from that have m: "tms ! 0 \<in> set tms" by simp
    from term_all_type[OF szt[rule_format, OF m]] obtain ty0 where
      "core_term_type ?env NotGhost (tms ! 0) = Some ty0" and "szok st ty0" by blast
    with lat(2) m show ?thesis by auto
  qed
  have ityA: "ity st ty = CoreTy_Array (ity st ety) [CoreDim_Fixed (int ?n)]" unfolding lat(1) by simp
  have gszA: "gsz genv enc (ity st ty) = ?esz * ?n"
    unfolding ityA by (simp add: dims_all_fixed_def dims_count_def)
  have fits: "?esz * ?n < u64_max" using gsz_fits[OF szd] unfolding gszA .
  have decl: "buf_size (e_mul (cg_size cg ety) (u64_lit ?n)) = buf_size (cg_size cg ty)"
    unfolding lat(1) cg_size_lit_array by (rule refl)
  \<comment> \<open>the lowering\<close>
  have unf: "lower_term cg (CoreTm_LitArray ety tms) s =
      cg_bind (fresh_name (CG_Fun cg) ''arr'')
        (\<lambda>tmp. cg_bind (cg_mapM (lower_term cg) tms)
          (\<lambda>rs. cg_return ([MS_DeclBuf tmp (buf_size (e_mul (cg_size cg ety) (u64_lit ?n)))]
                             @ concat (map fst rs)
                             @ map (\<lambda>(k, e). ?store tmp k e) (zip [0..<?n] (map snd rs)), ME_AddrOf tmp))) s"
    unfolding lower_term.simps by (simp add: cg_bind_def)
  from low[unfolded unf] obtain tmp s1 where fn: "fresh_name (CG_Fun cg) ''arr'' s = Inr (tmp, s1)"
    and r1: "cg_bind (cg_mapM (lower_term cg) tms)
          (\<lambda>rs. cg_return ([MS_DeclBuf tmp (buf_size (e_mul (cg_size cg ety) (u64_lit ?n)))]
                             @ concat (map fst rs)
                             @ map (\<lambda>(k, e). ?store tmp k e) (zip [0..<?n] (map snd rs)), ME_AddrOf tmp)) s1
          = Inr ((S, e), s')"
    by (rule cg_bind_InrE)
  from r1 obtain rs s2 where lm0: "cg_mapM (lower_term cg) tms s1 = Inr (rs, s2)"
    and r2: "cg_return ([MS_DeclBuf tmp (buf_size (e_mul (cg_size cg ety) (u64_lit ?n)))]
                             @ concat (map fst rs)
                             @ map (\<lambda>(k, e). ?store tmp k e) (zip [0..<?n] (map snd rs)), ME_AddrOf tmp) s2
          = Inr ((S, e), s')"
    by (rule cg_bind_InrE)
  from r2 have S: "S = [MS_DeclBuf tmp (buf_size (cg_size cg ty))] @ concat (map fst rs)
                       @ map (\<lambda>(k, e). ?store tmp k e) (zip [0..<?n] (map snd rs))"
    and e: "e = ME_AddrOf tmp" and s2: "s2 = s'"
    unfolding decl by (auto simp: cg_return_def)
  note lm = lm0[unfolded s2]
  \<comment> \<open>the Core run\<close>
  from ev obtain vals where vpl: "value_position_list st (interp_term_list d k st tms) = Inr vals"
    and v: "v = make_1d_array vals"
    by (auto split: sum.splits simp del: make_1d_array.simps)
  from vpl[unfolded value_position_list_Inr_iff] fr_mode[OF fr]
  have evl: "interp_term_list d k st tms = Inr vals"
    and na: "\<forall>v \<in> set vals. \<not> is_allocated (IS_ExternAlloc st) v"
    by simp_all
  \<comment> \<open>the buffer\<close>
  let ?b = "MM_Next (MS_Mem ms)"
  from buf_decl[OF fr nm fn wkd szd sc] obtain ms1 data1 where
    run1: "runs ctx ms [MS_DeclBuf tmp (buf_size (cg_size cg ty))] ms1 MO_Normal"
    and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and nx1: "MM_Next (MS_Mem ms1) = Suc ?b"
    and lk1: "MiniCSemantics.lookup_var ms1 tmp = Some (MVar_Buf ?b)"
    and blk1: "fmlookup (MM_Blocks (MS_Mem ms1)) ?b = Some data1"
    and le1: "gsz genv enc (ity st ty) \<le> length data1"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have bnx: "?b < MM_Next (MS_Mem ms1)" using nx1 by simp
  \<comment> \<open>the statements of the elements, all of them\<close>
  from terms_simD[OF IH lm fr1 nm1 tys szt evl] obtain ms2 where
    run2: "runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and nm2: "names_ok ms2 s'"
    and lrs: "length rs = ?n" and lvs: "length vals = ?n"
    and res0: "\<And>i. i < ?n \<Longrightarrow>
           res_ok (FM_Foot fm \<union> new_blocks ms1 ms2) st ms2 (snd (rs ! i)) (replicate ?n ety ! i) (vals ! i)"
    by blast
  let ?F = "FM_Foot fm \<union> new_blocks ms1 ms2"
  let ?es = "map snd rs"
  have les: "length ?es = ?n" using lrs by simp
  have res: "res_ok ?F st ms2 (?es ! i) ety (vals ! i)" if "i < ?n" for i
    using res0[OF that] that lrs by simp
  have vts: "value_has_type genv (vals ! i) (ity st ety)" if "i < ?n" for i
    using list_all2_nthD[OF fr_terms_typed[OF fr tys evl], of i] that lvs by simp
  have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr1 ext2])
  have lk2: "MiniCSemantics.lookup_var ms2 tmp = Some (MVar_Buf ?b)" by (rule mextw_var[OF ext2 lk1])
  have blk2: "fmlookup (MM_Blocks (MS_Mem ms2)) ?b = Some data1" using mextw_below[OF ext2 bnx] blk1 by simp
  have bF: "?b \<notin> ?F" using fr_foot_below[OF fr] nx1 by (auto simp: new_blocks_def)
  have room: "?esz * ?n \<le> length data1" using le1 unfolding gszA .
  \<comment> \<open>the stores\<close>
  have "\<exists>ms3 data3. runs ctx ms2 (map (\<lambda>k. ?store tmp k (?es ! k)) [0..<?n]) ms3 MO_Normal
           \<and> mextw ?b ms2 ms3 \<and> keeps ?F ms2 ms3
           \<and> MiniCSemantics.lookup_var ms3 = MiniCSemantics.lookup_var ms2
           \<and> fmlookup (MM_Blocks (MS_Mem ms3)) ?b = Some data3 \<and> length data3 = length data1
           \<and> (\<forall>i < ?n. unalloc_rep (ity st ety) (vals ! i) (slice (?esz * i) ?esz data3))"
    by (rule array_stores[OF fr2 wke cpl sze lk2 fr_foot_below[OF fr] bF blk2 room les lvs res vts na
                             fits lat(3) le_refl])
  then obtain ms3 data3 where
    run3: "runs ctx ms2 (map (\<lambda>k. ?store tmp k (?es ! k)) [0..<?n]) ms3 MO_Normal"
    and x23: "mextw ?b ms2 ms3"
    and lv3: "MiniCSemantics.lookup_var ms3 = MiniCSemantics.lookup_var ms2"
    and blk3: "fmlookup (MM_Blocks (MS_Mem ms3)) ?b = Some data3" and ld3: "length data3 = length data1"
    and reps: "\<forall>i < ?n. unalloc_rep (ity st ety) (vals ! i) (slice (?esz * i) ?esz data3)"
    by (elim exE conjE)
  have stores: "map (\<lambda>(k, e). ?store tmp k e) (zip [0..<?n] ?es) = map (\<lambda>k. ?store tmp k (?es ! k)) [0..<?n]"
    by (rule map_zip_upt[OF les])
  have ext02: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have ext: "mext ms ms3" by (rule mextw_trans'[OF ext02 x23])
  have run: "runs ctx ms S ms3 MO_Normal"
    unfolding S stores by (rule runs_append[OF run1 runs_append[OF run2 run3]])
  have nm3: "names_ok ms3 s'" by (rule names_ok_cong[OF nm2 lv3])
  have lk3: "MiniCSemantics.lookup_var ms3 tmp = Some (MVar_Buf ?b)" unfolding lv3 by (rule lk2)
  \<comment> \<open>the value in the buffer\<close>
  let ?elems = "fmap_of_list (zip (map (\<lambda>i. [int i]) [0..<length vals]) vals)"
  let ?aty = "CoreTy_Array (ity st ety) [CoreDim_Fixed (int ?n)]"
  have veq: "v = CV_Array False [int (length vals)] ?elems" unfolding v by simp
  have vt: "value_has_type genv (CV_Array False [int (length vals)] ?elems) ?aty"
    using fr_term_typed(1)[OF fr ty ev] unfolding veq ityA .
  let ?bs = "slice 0 (?esz * ?n) data3"
  have room3: "?esz * ?n \<le> length data3" using room ld3 by simp
  have rd: "mem_read (MS_Mem ms3) (MP_Addr ?b 0) (?esz * ?n) = Some ?bs"
    using mem_read_block[OF blk3, of 0 "?esz * ?n"] room3 by simp
  have af: "dims_all_fixed [CoreDim_Fixed (int ?n)]" by (simp add: dims_all_fixed_def)
  have el: "unalloc_rep (ity st ety) w
              (slice (elem_offset ?esz [int (length vals)] idx) ?esz ?bs)"
    if lk: "fmlookup ?elems idx = Some w" for idx w
  proof -
    from lit_array_elems[OF lk] obtain i where i: "i < length vals" and idx: "idx = [int i]"
      and w: "w = vals ! i" by blast
    from i lvs have i': "i < ?n" by simp
    have "?esz * Suc i \<le> ?esz * ?n" using i' by (intro mult_le_mono2) simp
    then have inside: "?esz * i + ?esz \<le> ?esz * ?n" by simp
    have sl: "slice (?esz * i) ?esz ?bs = slice (?esz * i) ?esz data3"
      using slice_slice[OF inside, of 0 data3] by simp
    show ?thesis unfolding idx w elem_offset_1d sl using reps i' by blast
  qed
  have rep: "rep_val genv enc hmap (MS_Mem ms3) ?aty (CV_Array False [int (length vals)] ?elems) ?bs"
  proof (rule rep_val_FixedArray_I[OF af])
    show "sizes_match_dims [int (length vals)] [CoreDim_Fixed (int ?n)]" using lvs by simp
    show "fmdom ?elems = fset_of_list (all_indices [int (length vals)])"
      by (rule array_typed_dom[OF vt])
    show "length ?bs = ?esz * sizes_count [int (length vals)]"
      using room3 lvs by (simp add: sizes_count_def)
    fix idx w assume "fmlookup ?elems idx = Some w"
    from el[OF this]
    show "rep_val genv enc hmap (MS_Mem ms3) (ity st ety) w
            (slice (elem_offset ?esz [int (length vals)] idx) ?esz ?bs)"
      by (rule unalloc_repD(1))
  qed
  have reach: "reach_blocks genv enc (MS_Mem ms3) ?aty (CV_Array False [int (length vals)] ?elems) ?bs = {}"
  proof (rule reach_blocks_FixedArray_empty[OF af])
    fix idx w assume "fmlookup ?elems idx = Some w"
    from el[OF this]
    show "reach_blocks genv enc (MS_Mem ms3) (ity st ety) w
            (slice (elem_offset ?esz [int (length vals)] idx) ?esz ?bs) = {}"
      by (rule unalloc_repD(2))
  qed
  have bnew: "?b \<in> new_blocks ms ms3"
    using mextw_next[OF x23] mext_next[OF ext2] nx1 by (simp add: new_blocks_def)
  have va: "val_at (new_blocks ms ms3) ms3 (MP_Addr ?b 0) (ity st ty) v"
  proof -
    have sub: "reach_blocks genv enc (MS_Mem ms3) ?aty (CV_Array False [int (length vals)] ?elems) ?bs
               \<subseteq> new_blocks ms ms3"
      unfolding reach by simp
    have rd': "mem_read (MS_Mem ms3) (MP_Addr ?b 0) (gsz genv enc ?aty) = Some ?bs"
      using rd gszA unfolding ityA by simp
    show ?thesis unfolding ityA veq by (rule val_atI[OF _ rd' rep sub]) (simp add: bnew)
  qed
  have ev3: "eval_expr enc ms3 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr ?b 0))" by (rule buf_addr[OF lk3])
  have stb: "stable (FM_Foot fm \<union> new_blocks ms ms3) ms3 (ME_AddrOf tmp)" by (rule stable_AddrOf[OF lk3])
  have po: "place_ok (FM_Foot fm \<union> new_blocks ms ms3) st ms3 (ME_AddrOf tmp) ty v"
    by (rule place_okI[OF ev3 val_at_mono[OF va] stb]) simp
  have r: "res_ok (FM_Foot fm \<union> new_blocks ms ms3) st ms3 (ME_AddrOf tmp) ty v"
    by (rule res_ok_placeI[OF po sc])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v
              \<and> (scalar_ty ty = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    unfolding e using run ext nm3 r ev3 va by blast
qed

end

end
