theory SimPlaceCast
  imports SimPlace
begin

(* ========================================================================== *)
(* The simulation of terms: the place of an array cast *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Helpers: writing a buffer piece by piece\<close>

(* A buffer is followed through a sequence of writes by what a read of its
   first D bytes gives. *)
lemma buf_write_step:
  assumes rd: "mem_read mem (MP_Addr b 0) D = Some bs" and le: "off + length new \<le> D"
  obtains m' where "mem_write mem (MP_Addr b off) new = Some m'"
    and "mem_read m' (MP_Addr b 0) D = Some (splice off new bs)"
proof -
  from mem_write_sub[OF rd le] obtain m' where w: "mem_write mem (ptr_off (MP_Addr b 0) off) new = Some m'"
    by blast
  have r: "mem_read m' (MP_Addr b 0) D = Some (splice off new bs)"
    by (rule mem_read_after_write_sub[OF rd le w])
  show thesis by (rule that[OF _ r]) (use w in simp)
qed

lemma run_store_buf:
  fixes ms :: "'w MState"
  assumes ep: "eval_expr enc ms pe = Some (MV_Ptr (MP_Addr b off))"
    and ev: "eval_expr enc ms e = Some v" and ht: "val_has_ty v cty"
    and rd: "mem_read (MS_Mem ms) (MP_Addr b 0) D = Some bs" and le: "off + ty_width enc cty \<le> D"
  obtains m' where "runs1 ctx ms (MS_Store cty pe e) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and "mem_write (MS_Mem ms) (MP_Addr b off) (encode_val enc v) = Some m'"
    and "mem_read m' (MP_Addr b 0) D = Some (splice off (encode_val enc v) bs)"
proof -
  have len: "length (encode_val enc v) = ty_width enc cty" by (rule length_encode_val[OF venc ht])
  from buf_write_step[OF rd le[folded len]] obtain m' where
    w: "mem_write (MS_Mem ms) (MP_Addr b off) (encode_val enc v) = Some m'"
    and r: "mem_read m' (MP_Addr b 0) D = Some (splice off (encode_val enc v) bs)"
    by blast
  have st: "mem_store enc (MS_Mem ms) cty (MP_Addr b off) v = Some m'"
    unfolding mem_store_def using ht w by simp
  have pp: "eval_ptr enc ms pe = Some (MP_Addr b off)" unfolding eval_ptr_def using ep by simp
  have run: "runs1 ctx ms (MS_Store cty pe e) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    by (rule runs1_Store[of ctx, unfolded ctx_enc, OF pp ev st])
  show thesis by (rule that[OF run w r])
qed

lemma run_zero_buf:
  fixes ms :: "'w MState"
  assumes ep: "eval_expr enc ms pe = Some (MV_Ptr (MP_Addr b off))"
    and en: "eval_size enc ms ne = Some n"
    and rd: "mem_read (MS_Mem ms) (MP_Addr b 0) D = Some bs" and le: "off + n \<le> D"
  obtains m' where "runs1 ctx ms (MS_Zero pe ne) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and "mem_write (MS_Mem ms) (MP_Addr b off) (replicate n (MB_Byte 0)) = Some m'"
    and "mem_read m' (MP_Addr b 0) D = Some (splice off (replicate n (MB_Byte 0)) bs)"
proof -
  have le': "off + length (replicate n (MB_Byte 0)) \<le> D" using le by simp
  from buf_write_step[OF rd le'] obtain m' where
    w: "mem_write (MS_Mem ms) (MP_Addr b off) (replicate n (MB_Byte 0)) = Some m'"
    and r: "mem_read m' (MP_Addr b 0) D = Some (splice off (replicate n (MB_Byte 0)) bs)"
    by blast
  have pp: "eval_ptr enc ms pe = Some (MP_Addr b off)" unfolding eval_ptr_def using ep by simp
  have run: "runs1 ctx ms (MS_Zero pe ne) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    by (rule runs1_Zero[of ctx, unfolded ctx_enc, OF pp en w])
  show thesis by (rule that[OF run w r])
qed


section \<open>Building a descriptor\<close>

(* The stores of the dimensions of a descriptor in the buffer tmp (block b):
   after the first i of them, the first i dimensions are in place, and the
   bytes of the data pointer are as they were. Nothing but block b is
   written. *)
lemma desc_dims_run:
  fixes ms :: "'w MState"
  assumes lk: "MiniCSemantics.lookup_var ms tmp = Some (MVar_Buf b)"
    and rd: "mem_read (MS_Mem ms) (MP_Addr b 0) (desc_size (enc_ptr_size enc) (length dims)) = Some bs"
    and fit: "desc_size (enc_ptr_size enc) (length dims) < u64_max"
    and dm: "\<forall>k < length dims. dim_size (dims ! k) < u64_max"
  shows "i \<le> length dims \<Longrightarrow>
    \<exists>ms' bs'. runs ctx ms (map (\<lambda>k. MS_Store CTy_U64 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (dim_off k))
                                             (u64_lit (dim_size (dims ! k)))) [0..<i]) ms' MO_Normal
       \<and> mextw b ms ms' \<and> MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms
       \<and> mem_read (MS_Mem ms') (MP_Addr b 0) (desc_size (enc_ptr_size enc) (length dims)) = Some bs'
       \<and> take (enc_ptr_size enc) bs' = take (enc_ptr_size enc) bs
       \<and> (\<forall>k < i. slice (desc_dim_offset (enc_ptr_size enc) k) 8 bs'
                     = encode_val enc (MV_U64 (int (dim_size (dims ! k)))))"
proof (induction i)
  case 0
  show ?case using rd by (intro exI[of _ ms] exI[of _ bs]) simp
next
  case (Suc i)
  let ?ps = "enc_ptr_size enc" and ?D = "desc_size (enc_ptr_size enc) (length dims)"
  let ?f = "\<lambda>k. MS_Store CTy_U64 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (dim_off k)) (u64_lit (dim_size (dims ! k)))"
  let ?o = "desc_dim_offset ?ps i"
  let ?v = "MV_U64 (int (dim_size (dims ! i)))"
  from Suc.prems have i: "i < length dims" by simp
  from Suc.IH i obtain ms1 bs1 where run1: "runs ctx ms (map ?f [0..<i]) ms1 MO_Normal"
    and ext1: "mextw b ms ms1" and lk1: "MiniCSemantics.lookup_var ms1 = MiniCSemantics.lookup_var ms"
    and rd1: "mem_read (MS_Mem ms1) (MP_Addr b 0) ?D = Some bs1"
    and tk1: "take ?ps bs1 = take ?ps bs"
    and dims1: "\<forall>k < i. slice (desc_dim_offset ?ps k) 8 bs1 = encode_val enc (MV_U64 (int (dim_size (dims ! k))))"
    by auto
  have len1: "length bs1 = ?D" by (rule mem_read_length[OF rd1])
  have bnd: "?o + 8 \<le> ?D" by (rule desc_dim_offset_bound[OF i])
  have lt: "?ps + 8 * i < u64_max" using bnd fit by (simp add: desc_dim_offset_def)
  have ep: "eval_expr enc ms1 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr b 0))" using lk lk1 by simp
  have e1: "eval_expr enc ms1 ME_PtrSize = Some (MV_U64 (int ?ps))" by simp
  have e2: "eval_expr enc ms1 (u64_lit (8 * i)) = Some (MV_U64 (int (8 * i)))"
    by (rule eval_u64_lit_Some) (use lt in simp)
  have eof: "eval_expr enc ms1 (dim_off i) = Some (MV_U64 (int ?o))"
    unfolding dim_off_def desc_dim_offset_def by (rule eval_e_add[OF e1 e2 lt])
  have le: "?o \<le> ?D" using bnd by simp
  have "eval_expr enc ms1 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (dim_off i)) = Some (MV_Ptr (ptr_off (MP_Addr b 0) ?o))"
    by (rule eval_cg_ptr_add[OF ep eof rd1 le])
  hence ea: "eval_expr enc ms1 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (dim_off i)) = Some (MV_Ptr (MP_Addr b ?o))"
    by simp
  have ev: "eval_expr enc ms1 (u64_lit (dim_size (dims ! i))) = Some ?v"
    by (rule eval_u64_lit_Some[OF dm[rule_format, OF i]])
  have ht: "val_has_ty ?v CTy_U64" using dm[rule_format, OF i] by (simp add: u64_max_def)
  have le8: "?o + ty_width enc CTy_U64 \<le> ?D" using bnd by simp
  from run_store_buf[OF ea ev ht rd1 le8] obtain m' where
    run2: "runs1 ctx ms1 (?f i) (ms1 \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and w: "mem_write (MS_Mem ms1) (MP_Addr b ?o) (encode_val enc ?v) = Some m'"
    and rd2: "mem_read m' (MP_Addr b 0) ?D = Some (splice ?o (encode_val enc ?v) bs1)"
    by blast
  let ?ms2 = "ms1 \<lparr> MS_Mem := m' \<rparr>" and ?bs2 = "splice ?o (encode_val enc ?v) bs1"
  have lenv: "length (encode_val enc ?v) = 8" using length_encode_val[OF venc ht] by simp
  have run: "runs ctx ms (map ?f [0..<Suc i]) ?ms2 MO_Normal"
    using runs_snoc[OF run1 run2] by simp
  have ext: "mextw b ms ?ms2" by (rule mextw_trans'[OF ext1 mextw_write[OF w le_refl]])
  have lk2: "MiniCSemantics.lookup_var ?ms2 = MiniCSemantics.lookup_var ms" using lk1 by simp
  have rd2': "mem_read (MS_Mem ?ms2) (MP_Addr b 0) ?D = Some ?bs2" using rd2 by simp
  have tk2: "take ?ps ?bs2 = take ?ps bs"
    unfolding tk1[symmetric]
    by (rule take_splice_before) (use len1 bnd in \<open>simp_all add: desc_dim_offset_def\<close>)
  have dims2: "\<forall>k < Suc i. slice (desc_dim_offset ?ps k) 8 ?bs2 = encode_val enc (MV_U64 (int (dim_size (dims ! k))))"
  proof (intro allI impI)
    fix k assume k: "k < Suc i"
    show "slice (desc_dim_offset ?ps k) 8 ?bs2 = encode_val enc (MV_U64 (int (dim_size (dims ! k))))"
    proof (cases "k = i")
      case True
      have "slice ?o (length (encode_val enc ?v)) ?bs2 = encode_val enc ?v"
        by (rule slice_splice_same) (use lenv len1 bnd in simp)
      thus ?thesis unfolding True lenv .
    next
      case False
      with k have ki: "k < i" by simp
      have "slice (desc_dim_offset ?ps k) 8 ?bs2 = slice (desc_dim_offset ?ps k) 8 bs1"
        by (rule slice_splice_before) (use ki len1 bnd in \<open>simp_all add: desc_dim_offset_def\<close>)
      thus ?thesis using dims1 ki by simp
    qed
  qed
  show ?case using run ext lk2 rd2' tk2 dims2 by blast
qed

(* build_desc: the descriptor temporary is a new block; when the statements
   have run it holds the data pointer (the place of the fixed array, or
   null when the array has no elements) and the dimensions. *)
lemma build_desc_run:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and bd: "build_desc cg dims (CoreTy_Array elemTy dims') p s = Inr ((S, p'), s')"
    and wk': "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims')" and sz': "szok st (CoreTy_Array elemTy dims')"
    and nfx: "\<not> dims_all_fixed dims'" and len: "length dims' = length dims"
    and dm: "\<forall>k < length dims. dim_size (dims ! k) < u64_max"
    and ev: "eval_expr enc ms p = Some (MV_Ptr q1)"
  obtains ms' bs where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' p' = Some (MV_Ptr (MP_Addr (MM_Next (MS_Mem ms)) 0))"
    and "\<And>F. stable F ms' p'"
    and "MM_Next (MS_Mem ms) < MM_Next (MS_Mem ms')"
    and "mem_read (MS_Mem ms') (MP_Addr (MM_Next (MS_Mem ms)) 0) (desc_size (enc_ptr_size enc) (length dims')) = Some bs"
    and "take (enc_ptr_size enc) bs = encode_ptr enc (if dims_count dims = 0 then MP_Null else q1)"
    and "desc_dims_ok enc (map (\<lambda>d. int (dim_size d)) dims) bs"
proof -
  let ?b = "MM_Next (MS_Mem ms)" and ?ps = "enc_ptr_size enc"
  let ?toTy = "CoreTy_Array elemTy dims'"
  let ?D = "desc_size ?ps (length dims)"
  from bd obtain tmp where fn: "fresh_name (CG_Fun cg) ''desc'' s = Inr (tmp, s')"
    and S: "S = [MS_DeclBuf tmp (buf_size (cg_size cg ?toTy)), desc_data_store dims (ME_AddrOf tmp) p]
               @ map (\<lambda>k. MS_Store CTy_U64 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (dim_off k))
                                     (u64_lit (dim_size (dims ! k)))) [0..<length dims]"
    and p': "p' = ME_AddrOf tmp"
    by (auto simp: build_desc_def elim!: cg_bind_InrE)
  let ?f = "\<lambda>k. MS_Store CTy_U64 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (dim_off k)) (u64_lit (dim_size (dims ! k)))"
  note f = fresh_name_Inr[OF fn]
  have fresh: "MiniCSemantics.lookup_var ms tmp = None" by (rule names_ok_fresh[OF nm f(1)])
  (* the declaration *)
  have gs: "gsz genv enc (ity st ?toTy) = ?D" using nfx len by simp
  have fit: "?D < u64_max" using gsz_fits[OF sz'] unfolding gs .
  note evs = eval_cg_size(1)[OF fr wk' sz']
  from eval_buf_size[OF evs gsz_fits[OF sz']] obtain n where
    szn: "eval_size enc ms (buf_size (cg_size cg ?toTy)) = Some n" and nz: "n \<noteq> 0"
    and le: "gsz genv enc (ity st ?toTy) \<le> n"
    by blast
  let ?ms1 = "declare_var ms tmp MVar_Buf n"
  have run1: "runs ctx ms [MS_DeclBuf tmp (buf_size (cg_size cg ?toTy))] ?ms1 MO_Normal"
    by (rule runs_decl_buf(1)[OF fresh szn[folded ctx_enc] nz])
  have ext1: "mext ms ?ms1" by (rule mext_declare[OF fresh])
  have nm1: "names_ok ?ms1 s'" by (rule names_ok_declare[OF nm f(2)])
  have lk1: "MiniCSemantics.lookup_var ?ms1 tmp = Some (MVar_Buf ?b)" by (simp add: lookup_var_declare)
  have rd1: "mem_read (MS_Mem ?ms1) (MP_Addr ?b 0) ?D = Some (slice 0 ?D (replicate n MB_Undef))"
    by (rule mem_read_block[OF declare_var_block]) (use le gs in simp)
  have ep1: "eval_expr enc ?ms1 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr ?b 0))" using lk1 by simp
  have ev1: "eval_expr enc ?ms1 p = Some (MV_Ptr q1)"
    by (rule eval_expr_mext[OF ext1 fr_mem_wf[OF fr] ev])
  (* the data pointer *)
  let ?q = "if dims_count dims = 0 then MP_Null else q1"
  have "\<exists>m2 bs2. runs1 ctx ?ms1 (desc_data_store dims (ME_AddrOf tmp) p) (?ms1 \<lparr> MS_Mem := m2 \<rparr>) MO_Normal
          \<and> mextw ?b ?ms1 (?ms1 \<lparr> MS_Mem := m2 \<rparr>)
          \<and> mem_read m2 (MP_Addr ?b 0) ?D = Some bs2 \<and> take ?ps bs2 = encode_ptr enc ?q"
  proof (cases "dims_count dims = 0")
    case True
    have en: "eval_size enc ?ms1 ME_PtrSize = Some ?ps" by (simp add: eval_size_def eval_int_def)
    have le0: "0 + ?ps \<le> ?D" by (simp add: desc_size_def)
    from run_zero_buf[OF ep1 en rd1 le0] obtain m2 where
      r: "runs1 ctx ?ms1 (MS_Zero (ME_AddrOf tmp) ME_PtrSize) (?ms1 \<lparr> MS_Mem := m2 \<rparr>) MO_Normal"
      and w: "mem_write (MS_Mem ?ms1) (MP_Addr ?b 0) (replicate ?ps (MB_Byte 0)) = Some m2"
      and rd: "mem_read m2 (MP_Addr ?b 0) ?D
               = Some (splice 0 (replicate ?ps (MB_Byte 0)) (slice 0 ?D (replicate n MB_Undef)))"
      by blast
    have "slice 0 (length (replicate ?ps (MB_Byte 0)))
            (splice 0 (replicate ?ps (MB_Byte 0)) (slice 0 ?D (replicate n MB_Undef)))
          = replicate ?ps (MB_Byte 0)"
      by (rule slice_splice_same) (use le gs in \<open>simp add: desc_size_def\<close>)
    hence tk: "take ?ps (splice 0 (replicate ?ps (MB_Byte 0)) (slice 0 ?D (replicate n MB_Undef)))
               = encode_ptr enc ?q"
      using True by (simp add: slice_0)
    have dds: "desc_data_store dims (ME_AddrOf tmp) p = MS_Zero (ME_AddrOf tmp) ME_PtrSize"
      unfolding desc_data_store_def using True by simp
    show ?thesis unfolding dds using r mextw_write[OF w le_refl] rd tk by blast
  next
    case False
    have ht: "val_has_ty (MV_Ptr q1) CTy_CharPtr" by simp
    have le0: "0 + ty_width enc CTy_CharPtr \<le> ?D" by (simp add: desc_size_def)
    from run_store_buf[OF ep1 ev1 ht rd1 le0] obtain m2 where
      r: "runs1 ctx ?ms1 (MS_Store CTy_CharPtr (ME_AddrOf tmp) p) (?ms1 \<lparr> MS_Mem := m2 \<rparr>) MO_Normal"
      and w: "mem_write (MS_Mem ?ms1) (MP_Addr ?b 0) (encode_val enc (MV_Ptr q1)) = Some m2"
      and rd: "mem_read m2 (MP_Addr ?b 0) ?D
               = Some (splice 0 (encode_val enc (MV_Ptr q1)) (slice 0 ?D (replicate n MB_Undef)))"
      by blast
    have "slice 0 (length (encode_ptr enc q1))
            (splice 0 (encode_ptr enc q1) (slice 0 ?D (replicate n MB_Undef)))
          = encode_ptr enc q1"
      by (rule slice_splice_same) (use le gs in \<open>simp add: desc_size_def\<close>)
    hence tk: "take ?ps (splice 0 (encode_val enc (MV_Ptr q1)) (slice 0 ?D (replicate n MB_Undef)))
               = encode_ptr enc ?q"
      using False by (simp add: slice_0)
    have dds: "desc_data_store dims (ME_AddrOf tmp) p = MS_Store CTy_CharPtr (ME_AddrOf tmp) p"
      unfolding desc_data_store_def using False by simp
    show ?thesis unfolding dds using r mextw_write[OF w le_refl] rd tk by blast
  qed
  then obtain m2 bs2 where
    run2: "runs1 ctx ?ms1 (desc_data_store dims (ME_AddrOf tmp) p) (?ms1 \<lparr> MS_Mem := m2 \<rparr>) MO_Normal"
    and ext2: "mextw ?b ?ms1 (?ms1 \<lparr> MS_Mem := m2 \<rparr>)"
    and rd2: "mem_read m2 (MP_Addr ?b 0) ?D = Some bs2" and tk2: "take ?ps bs2 = encode_ptr enc ?q"
    by blast
  let ?ms2 = "?ms1 \<lparr> MS_Mem := m2 \<rparr>"
  (* the dimensions *)
  have lk2: "MiniCSemantics.lookup_var ?ms2 tmp = Some (MVar_Buf ?b)" using lk1 by simp
  have rd2': "mem_read (MS_Mem ?ms2) (MP_Addr ?b 0) ?D = Some bs2" using rd2 by simp
  from desc_dims_run[OF lk2 rd2' fit dm le_refl] obtain ms3 bs3 where
    run3: "runs ctx ?ms2 (map ?f [0..<length dims]) ms3 MO_Normal"
    and ext3: "mextw ?b ?ms2 ms3"
    and lk3: "MiniCSemantics.lookup_var ms3 = MiniCSemantics.lookup_var ?ms2"
    and rd3: "mem_read (MS_Mem ms3) (MP_Addr ?b 0) ?D = Some bs3"
    and tk3: "take ?ps bs3 = take ?ps bs2"
    and dims3: "\<forall>k < length dims. slice (desc_dim_offset ?ps k) 8 bs3
                   = encode_val enc (MV_U64 (int (dim_size (dims ! k))))"
    by (elim exE conjE)
  have run: "runs ctx ms S ms3 MO_Normal"
    unfolding S using runs_append[OF run1 runs_Cons[OF run2 run3]] by simp
  have ext13: "mextw ?b ?ms1 ms3" by (rule mextw_trans'[OF ext2 ext3])
  have ext: "mext ms ms3" by (rule mextw_trans'[OF ext1 ext13])
  have nm3: "names_ok ms3 s'" by (rule names_ok_cong[OF nm1]) (simp add: lk3)
  have lk3': "MiniCSemantics.lookup_var ms3 tmp = Some (MVar_Buf ?b)" using lk3 lk1 by simp
  have ep3: "eval_expr enc ms3 p' = Some (MV_Ptr (MP_Addr ?b 0))" unfolding p' using lk3' by simp
  have stb: "stable F ms3 p'" for F unfolding p' by (rule stable_AddrOf[OF lk3'])
  have nx: "?b < MM_Next (MS_Mem ms3)" using mextw_next[OF ext13] by simp
  have tk: "take ?ps bs3 = encode_ptr enc ?q" using tk3 tk2 by simp
  have ddo: "desc_dims_ok enc (map (\<lambda>d. int (dim_size d)) dims) bs3"
    unfolding desc_dims_ok_def using dims3 by simp
  show thesis by (rule that[OF run ext nm3 ep3 stb nx rd3[folded len] tk ddo])
qed


section \<open>An array cast\<close>

(* The dimensions of a well-kinded fixed array type are unsigned 64-bit
   numbers. *)
lemma fixed_dims_sizes:
  assumes wk: "array_dims_well_kinded dims" and fx: "dims_all_fixed dims"
  shows "map (\<lambda>d. int (dim_size d)) dims = dims_sizes dims" and "sizes_valid (dims_sizes dims)"
    and "\<forall>k < length dims. dim_size (dims ! k) < u64_max"
proof -
  have each: "0 \<le> dim_fixed d \<and> dim_fixed d < int u64_max" if "d \<in> set dims" for d
  proof -
    from fx that have c: "dim_category d = DimCat_Fixed" by (simp add: dims_all_fixed_def list_all_iff)
    from wk that have r: "dim_in_range d" by (simp add: array_dims_well_kinded_def list_all_iff)
    from c r show ?thesis by (cases d) (simp_all add: u64_max_def)
  qed
  show "map (\<lambda>d. int (dim_size d)) dims = dims_sizes dims"
    unfolding dims_sizes_def using each by (simp add: dim_size_def)
  show "sizes_valid (dims_sizes dims)"
    unfolding sizes_valid_def dims_sizes_def list_all_iff
  proof
    fix x assume "x \<in> set (map dim_fixed dims)"
    then obtain d where "d \<in> set dims" and x: "x = dim_fixed d" by auto
    from each[OF this(1)] show "0 \<le> x \<and> x \<le> snd (int_range Unsigned IntBits_64)"
      unfolding x by (simp add: u64_max_def)
  qed
  show "\<forall>k < length dims. dim_size (dims ! k) < u64_max"
  proof (intro allI impI)
    fix k assume "k < length dims"
    from each[OF nth_mem[OF this]] show "dim_size (dims ! k) < u64_max"
      by (simp add: dim_size_def nat_less_iff)
  qed
qed

(* The typing of an array cast keeps the cast from making an array
   allocatable. *)
lemma cast_ok_alloc_dims:
  assumes "cast_ok env (CoreTy_Array ety dims) (CoreTy_Array ety' dims')"
  shows "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
  using assms dim_cast_ok_allocatable_dims[of dims dims'] by (auto simp: cast_ok_def)

(* cast_place: the identity between dimensions of the same category; a new
   descriptor temporary from fixed to descriptor (build_desc), which is a
   view of the array at q1; the data pointer from descriptor to fixed, or
   the descriptor's own address when the fixed type has no elements. The
   statements (those of build_desc, or none) allocate the temporary, so
   the value and the address are described with the new blocks added. *)
lemma step_cast:
  assumes "frame_rel cg fm st ms" and "names_ok ms s"
    and "cast_place cg (CoreTy_Array elemTy dims) (CoreTy_Array elemTy dims') p s = Inr ((S, p'), s')"
    and "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims)" and "szok st (CoreTy_Array elemTy dims)"
    and "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims')" and "szok st (CoreTy_Array elemTy dims')"
    and "eval_expr enc ms p = Some (MV_Ptr q1)" and "stable F ms p"
    and "FM_Foot fm \<subseteq> F" and "G \<subseteq> F" and "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and "val_at G ms q1 (ity st (CoreTy_Array elemTy dims)) v1"
    and "step_get v1 (LVPath_ArrayCast dims') = Some v'"
    and "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
  obtains ms' q where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' p' = Some (MV_Ptr q)"
    and "stable (F \<union> new_blocks ms ms') ms' p'"
    and "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
           (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') q"
    and "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
         = Some (ity st (CoreTy_Array elemTy dims'))"
proof -
  note fr = assms(1) and nm = assms(2) and cp = assms(3) and wk = assms(4) and sz = assms(5)
    and wk' = assms(6) and sz' = assms(7) and ep = assms(8) and sp = assms(9)
    and FF = assms(10) and GF = assms(11) and below = assms(12) and va = assms(13) and sg = assms(14)
    and alloc = assms(15)
  let ?ety = "ity st elemTy"
  let ?aty = "CoreTy_Array ?ety dims"
  let ?ps = "enc_ptr_size enc"
  have ity: "ity st (CoreTy_Array elemTy dims) = ?aty" by simp
  have wkd: "array_dims_well_kinded dims" and wkd': "array_dims_well_kinded dims'"
    using wk wk' by simp_all
  have ty: "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
            = Some (ity st (CoreTy_Array elemTy dims'))"
    using wkd' alloc by simp
  (* the array value *)
  from sg obtain al sizes elems where v1: "v1 = CV_Array al sizes elems"
    and md': "sizes_match_dims sizes dims'"
    by (cases v1) (auto split: if_splits)
  from va[unfolded ity] obtain b off bs where q1: "q1 = MP_Addr b off" and bG: "b \<in> G"
    and rd: "mem_read (MS_Mem ms) q1 (gsz genv enc ?aty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ?aty v1 bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) ?aty v1 bs \<subseteq> G"
    by (rule val_atE)
  note repA = rep[unfolded v1]
  have md: "sizes_match_dims sizes dims" by (rule rep_val_Array_E[OF repA]) simp
  have len: "length dims' = length dims"
    using sizes_match_dims_length[OF md] sizes_match_dims_length[OF md'] by simp
  have pinG: "ptr_in G q1" unfolding q1 using bG by simp
  have pinF: "ptr_in F q1" by (rule ptr_in_mono[OF pinG GF])
  note R = that
  (* the cast that has no statements and gives the place of its operand *)
  have same: thesis
    if S: "S = []" and p': "p' = p" and s': "s' = s"
      and st: "step_place G genv enc (MS_Mem ms) ?aty q1 (LVPath_ArrayCast dims') q1"
  proof -
    have nb: "new_blocks ms ms = {}" by (simp add: new_blocks_def)
    show thesis
    proof (rule R[of ms q1])
      show "runs ctx ms S ms MO_Normal" unfolding S by simp
      show "mext ms ms" by simp
      show "names_ok ms s'" unfolding s' by (rule nm)
      show "eval_expr enc ms p' = Some (MV_Ptr q1)" unfolding p' by (rule ep)
      show "stable (F \<union> new_blocks ms ms) ms p'" unfolding p' nb using sp by simp
      show "step_place (G \<union> new_blocks ms ms) genv enc (MS_Mem ms)
              (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') q1"
        unfolding nb ity using st by simp
      show "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
            = Some (ity st (CoreTy_Array elemTy dims'))"
        by (rule ty)
    qed
  qed
  show thesis
  proof (cases "dims_all_fixed dims = dims_all_fixed dims'")
    case True
    (* the same category *)
    from cp True have r: "S = []" "p' = p" "s' = s" by (simp_all add: cast_place_def)
    have st: "step_place G genv enc (MS_Mem ms) ?aty q1 (LVPath_ArrayCast dims') q1"
      unfolding step_place_cast using True pinG by simp
    show ?thesis by (rule same[OF r st])
  next
    case cat: False
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case True
      (* fixed to descriptor: a new descriptor that is a view of the array *)
      with cat have nfx: "\<not> dims_all_fixed dims'" by simp
      from cp cat True have bd: "build_desc cg dims (CoreTy_Array elemTy dims') p s = Inr ((S, p'), s')"
        by (simp add: cast_place_def)
      note fd = fixed_dims_sizes[OF wkd True]
      from build_desc_run[OF fr nm bd wk' sz' nfx len fd(3) ep] obtain ms' bs' where
        run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
        and ep': "eval_expr enc ms' p' = Some (MV_Ptr (MP_Addr (MM_Next (MS_Mem ms)) 0))"
        and stb: "\<And>F. stable F ms' p'"
        and nx: "MM_Next (MS_Mem ms) < MM_Next (MS_Mem ms')"
        and rd': "mem_read (MS_Mem ms') (MP_Addr (MM_Next (MS_Mem ms)) 0) (desc_size ?ps (length dims')) = Some bs'"
        and tk: "take ?ps bs' = encode_ptr enc (if dims_count dims = 0 then MP_Null else q1)"
        and ddo: "desc_dims_ok enc (map (\<lambda>d. int (dim_size d)) dims) bs'"
        by blast
      let ?q = "MP_Addr (MM_Next (MS_Mem ms)) 0"
      have cnt: "dims_count dims < u64_max"
        using sz[unfolded szok_def size_fits_def] True by simp
      have fit: "gsz genv enc ?ety * dims_count dims < u64_max" using gsz_fits[OF sz] True by simp
      have vd: "view_desc genv enc (MS_Mem ms') ?ety dims (length dims') q1 ?q"
        unfolding view_desc_def using rd' tk ddo[unfolded fd(1)] fd(2) cnt fit by blast
      have inq: "ptr_in (G \<union> new_blocks ms ms') ?q" using nx by (simp add: new_blocks_def)
      have in1: "ptr_in (G \<union> new_blocks ms ms') q1" by (rule ptr_in_mono[OF pinG]) simp
      have st: "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
                  (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') ?q"
        unfolding ity step_place_cast using cat True in1 inq vd by simp
      show ?thesis by (rule R[OF run ext nm' ep' stb st ty])
    next
      case False
      (* descriptor to fixed *)
      with cat have fx': "dims_all_fixed dims'" by simp
      show ?thesis
      proof (cases "dims_count dims' = 0")
        case True
        (* no elements: the address of the descriptor itself *)
        from cp cat False True have r: "S = []" "p' = p" "s' = s" by (simp_all add: cast_place_def)
        have st: "step_place G genv enc (MS_Mem ms) ?aty q1 (LVPath_ArrayCast dims') q1"
          unfolding step_place_cast using cat False True pinG by simp
        show ?thesis by (rule same[OF r st])
      next
        case nz: False
        (* the data pointer, which is not null and points into a block that the value reaches *)
        from cp cat False nz have S: "S = []" and p': "p' = desc_data p" and s': "s' = s"
          by (simp_all add: cast_place_def)
        have szs: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF md' fx'])
        have cpos: "sizes_count sizes \<noteq> 0" using nz unfolding szs by simp
        have "\<exists>p0 data. take ?ps bs = encode_ptr enc p0
                \<and> data_region_ok (MS_Mem ms) (allocatable_dims dims) p0
                     (gsz genv enc ?ety * sizes_count sizes) data"
        proof (rule rep_val_Desc_E[OF repA False])
          fix p0
          assume a: "take ?ps bs = encode_ptr enc p0"
            and dd: "sizes_count sizes \<noteq> 0 \<Longrightarrow>
               \<exists>data. data_region_ok (MS_Mem ms) (allocatable_dims dims) p0
                        (gsz genv enc ?ety * sizes_count sizes) data
                    \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                         rep_val genv enc hmap (MS_Mem ms) ?ety v
                           (slice (elem_offset (gsz genv enc ?ety) sizes idx) (gsz genv enc ?ety) data))"
          from dd[OF cpos] obtain data where
            "data_region_ok (MS_Mem ms) (allocatable_dims dims) p0 (gsz genv enc ?ety * sizes_count sizes) data"
            by blast
          with a show ?thesis by blast
        qed
        then obtain p0 data where tk: "take ?ps bs = encode_ptr enc p0"
          and dr: "data_region_ok (MS_Mem ms) (allocatable_dims dims) p0
                     (gsz genv enc ?ety * sizes_count sizes) data"
          by (elim exE conjE)
        from dr have drd: "mem_read (MS_Mem ms) p0 (gsz genv enc ?ety * sizes_count sizes) = Some data"
          unfolding data_region_ok_def by simp
        then obtain blk boff where p0: "p0 = MP_Addr blk boff" by (cases p0) (simp_all add: mem_read_def)
        have blk: "blk \<in> G"
          by (rule subsetD[OF reach[unfolded v1] reach_blocks_Desc[OF venc False tk[unfolded p0]]])
        have pinG0: "ptr_in G p0" unfolding p0 using blk by simp
        have gs: "gsz genv enc ?aty = desc_size ?ps (length dims)" using False by simp
        note rdd = rd[unfolded gs]
        have "mem_read (MS_Mem ms) (ptr_off q1 0) ?ps = Some (slice 0 ?ps bs)"
          by (rule mem_read_sub[OF rdd]) (simp add: desc_size_def)
        hence rdp: "mem_read (MS_Mem ms) q1 ?ps = Some (take ?ps bs)" by (simp add: slice_0)
        have "mem_load enc (MS_Mem ms) CTy_CharPtr q1 = decode_val enc CTy_CharPtr (encode_ptr enc p0)"
          unfolding mem_load_def using rdp tk by simp
        also have "\<dots> = Some (MV_Ptr p0)" using decode_ptr_encode_ptr[OF venc, of p0] by simp
        finally have ldp: "mem_load enc (MS_Mem ms) CTy_CharPtr q1 = Some (MV_Ptr p0)" .
        have edd: "eval_expr enc ms (desc_data p) = Some (MV_Ptr p0)"
          unfolding desc_data_def using ep ldp by simp
        have sdd: "stable F ms (desc_data p)" unfolding desc_data_def by (rule stable_Load[OF sp ep pinF])
        have nb: "new_blocks ms ms = {}" by (simp add: new_blocks_def)
        have st: "step_place G genv enc (MS_Mem ms) ?aty q1 (LVPath_ArrayCast dims') p0"
          unfolding step_place_cast using cat False nz pinG pinG0 rdd tk by auto
        show ?thesis
        proof (rule R[of ms p0])
          show "runs ctx ms S ms MO_Normal" unfolding S by simp
          show "mext ms ms" by simp
          show "names_ok ms s'" unfolding s' by (rule nm)
          show "eval_expr enc ms p' = Some (MV_Ptr p0)" unfolding p' by (rule edd)
          show "stable (F \<union> new_blocks ms ms) ms p'" unfolding p' nb using sdd by simp
          show "step_place (G \<union> new_blocks ms ms) genv enc (MS_Mem ms)
                  (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') p0"
            unfolding nb ity using st by simp
          show "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
                = Some (ity st (CoreTy_Array elemTy dims'))"
            by (rule ty)
        qed
      qed
    qed
  qed
qed

end

end
