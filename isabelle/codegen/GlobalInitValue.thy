theory GlobalInitValue
  imports GlobalInitBase SizeFitsPayload
begin

(* ========================================================================== *)
(* Stage 6e: the initialisation of one global value                           *)
(* (minic/DESIGN.md, sections 3.7 and 12.6)                                   *)
(* ========================================================================== *)

(* The statements that init_value makes for a value initialise it
   (init_value_claim, the last lemma): they run from zero bytes and leave
   the representation of the value. There is one lemma for each form of
   value (claim_scalar, claim_extern, claim_variant, claim_record,
   claim_fixed_array, claim_desc_empty, claim_desc_data), each from the
   claims of the components, and then the induction over init_value. *)

section \<open>Indices\<close>

lemma distinct_cons_product:
  "distinct js \<Longrightarrow> distinct rest \<Longrightarrow> distinct (concat (map (\<lambda>i. map (\<lambda>idx. i # idx) rest) js))"
  by (induction js) (auto simp: distinct_map inj_on_def)

lemma distinct_all_indices: "distinct (all_indices sizes)"
proof (induction sizes)
  case Nil
  show ?case by simp
next
  case (Cons n ns)
  have "distinct (map int [0..<nat n])" by (simp add: distinct_map inj_on_def)
  from distinct_cons_product[OF this Cons] show ?case by (simp add: Let_def)
qed

(* A size or an index as a literal. *)
lemma eval_int_lit:
  "0 \<le> n \<Longrightarrow> n < int u64_max \<Longrightarrow> eval_expr enc ms (u64_lit (nat n)) = Some (MV_U64 n)"
  by (simp add: u64_max_def)

lemma sizes_valid_range: "sizes_valid sizes \<Longrightarrow> n \<in> set sizes \<Longrightarrow> 0 \<le> n \<and> n < int u64_max"
  unfolding sizes_valid_def list_all_iff by (auto simp: u64_max_def)


context ginit
begin

section \<open>Reading a block\<close>

lemma read_inblock:
  assumes "inblock b (off + n)" and "shaped mem"
  obtains bs where "mem_read mem (MP_Addr b off) n = Some bs"
proof -
  from inblock_shaped[OF assms] obtain bs where lk: "fmlookup (MM_Blocks mem) b = Some bs"
    and le: "off + n \<le> length bs" by blast
  show thesis by (rule that[OF mem_read_block[OF lk le]])
qed

lemma read_slice:
  assumes "mem_read mem (MP_Addr b off) n = Some bs" and "mem_read mem (MP_Addr b (off + k)) n' = Some bs'"
    and "k + n' \<le> n"
  shows "bs' = slice k n' bs"
  using mem_read_sub[OF assms(1,3)] assms(2) by simp

lemma read_take:
  assumes "mem_read mem (MP_Addr b off) n = Some bs" and "mem_read mem (MP_Addr b off) n' = Some bs'"
    and "n' \<le> n"
  shows "bs' = take n' bs"
  using mem_read_sub[OF assms(1), of 0 n'] assms(2,3) by (simp add: slice_0)

lemma zero_on_prefix: "zero_on mem b off n \<Longrightarrow> n' \<le> n \<Longrightarrow> zero_on mem b off n'"
  using zero_on_sub[of mem b off n 0 n'] by simp

lemma zero_on_block:
  assumes "fmlookup (MM_Blocks mem) b = Some (replicate n (MB_Byte 0))" and "k \<le> n"
  shows "zero_on mem b 0 k"
  unfolding zero_on_def mem_read_def using assms by (simp add: min_absorb1)

(* The bytes of W that lie in a block of B' need not be listed. *)
lemma upd_in_weaken:
  assumes "upd_in mem mem' W B" and "\<And>b i. (b, i) \<in> W \<Longrightarrow> b \<in> B' \<or> (b, i) \<in> W'" and "B \<subseteq> B'"
  shows "upd_in mem mem' W' B'"
  unfolding upd_in_def
proof (intro conjI allI impI)
  show "shaped mem'" by (rule upd_in_shaped[OF assms(1)])
next
  fix b bs bs' i
  assume nb: "b \<notin> B'" and lk: "fmlookup (MM_Blocks mem) b = Some bs" and lk': "fmlookup (MM_Blocks mem') b = Some bs'"
    and i: "i < length bs" and nw: "(b, i) \<notin> W'"
  have "b \<notin> B" using nb assms(3) by blast
  moreover have "(b, i) \<notin> W" using assms(2)[of b i] nb nw by blast
  ultimately show "bs' ! i = bs ! i" using assms(1) lk lk' i unfolding upd_in_def by blast
qed


section \<open>Scalars\<close>

(* One store of a scalar value. *)
lemma claim_scalar:
  assumes sc: "scalar_ty ty = Some cty"
    and ev: "\<And>mem. eval_expr enc (gstate mem) e = Some mv" and vt: "val_has_ty mv cty"
    and rv: "\<And>mem. rep_val genv enc hmap mem ty v (encode_val enc mv)"
    and rb: "\<And>mem bs. reach_blocks genv enc mem ty v bs = {}"
    and ba: "base_at base b off" and ib: "inblock b (off + gsz genv enc ty)"
  shows "init_claim ty v b off [] [MS_Store cty base e]"
  unfolding init_claim_def
proof (intro allI impI)
  fix mem assume sh: "shaped mem"
  have w: "ty_width enc cty = gsz genv enc ty" by (rule scalar_ty_width[OF sc])
  from store_run[OF sh ba ev vt ib[folded w]] obtain mem' where
    run: "runs ctx (gstate mem) [MS_Store cty base e] (gstate mem') MO_Normal"
    and wr: "mem_write mem (MP_Addr b off) (encode_val enc mv) = Some mem'"
    and u: "upd_in mem mem' ({b} \<times> {off ..< off + ty_width enc cty}) {}" by blast
  have len: "length (encode_val enc mv) = gsz genv enc ty" using length_encode_val[OF venc vt] w by simp
  have rd: "mem_read mem' (MP_Addr b off) (gsz genv enc ty) = Some (encode_val enc mv)"
    using mem_read_mem_write[OF wr] unfolding len .
  have ri: "rep_in mem' ty v b off {}" unfolding rep_in_def using rd rv rb by blast
  show "\<exists>mem'. runs ctx (gstate mem) [MS_Store cty base e] (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + gsz genv enc ty}) (gblk ` fst ` set [])
          \<and> rep_in mem' ty v b off (gblk ` fst ` set [])"
    using run u[unfolded w] ri by auto
qed

(* The null handle of an extern type: no store, the bytes stay zero. *)
lemma claim_extern: "init_claim (CoreTy_Extern n l) (CV_Extern n l 0) b off [] []"
  unfolding init_claim_def
proof (intro allI impI)
  fix mem assume sh: "shaped mem" and z: "zero_on mem b off (gsz genv enc (CoreTy_Extern n l))"
  have rd: "mem_read mem (MP_Addr b off) (gsz genv enc (CoreTy_Extern n l)) = Some (encode_ptr enc MP_Null)"
    using z unfolding zero_on_def by simp
  have rv: "rep_val genv enc hmap mem (CoreTy_Extern n l) (CV_Extern n l 0) (encode_ptr enc MP_Null)"
    unfolding rep_val.simps hmap0 by simp
  have ri: "rep_in mem (CoreTy_Extern n l) (CV_Extern n l 0) b off {}"
    unfolding rep_in_def using rd rv by (intro exI[of _ "encode_ptr enc MP_Null"]) simp
  have run: "runs ctx (gstate mem) [] (gstate mem) MO_Normal" by simp
  have u: "upd_in mem mem ({b} \<times> {off ..< off + gsz genv enc (CoreTy_Extern n l)}) {}" by (rule upd_in_refl[OF sh])
  show "\<exists>mem'. runs ctx (gstate mem) [] (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + gsz genv enc (CoreTy_Extern n l)}) (gblk ` fst ` set [])
          \<and> rep_in mem' (CoreTy_Extern n l) (CV_Extern n l 0) b off (gblk ` fst ` set [])"
    using run u ri by auto
qed


section \<open>Variants\<close>

(* The store of the tag, then the payload after it. The bytes after the
   payload stay as they were (rep_val says nothing of them). *)
lemma claim_variant:
  assumes lk: "fmlookup (TE_DataCtors genv) c = Some (dt, tyvars, payloadTy)" and len: "length tyvars = length args"
    and pc: "init_claim (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) pv b (off + tag_size genv dt) gs S"
    and ba: "base_at base b off" and ib: "inblock b (off + gsz genv enc (CoreTy_Datatype dt args))"
    and nb: "b \<notin> gblk ` fst ` set gs"
  shows "init_claim (CoreTy_Datatype dt args) (CV_Variant c pv) b off gs
           (MS_Store (tag_ty genv dt) base (tag_lit genv dt c) # S)"
proof -
  let ?pty = "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
  let ?ts = "tag_size genv dt" and ?n = "gsz genv enc (CoreTy_Datatype dt args)" and ?B = "gblk ` fst ` set gs"
  let ?psz = "gsz genv enc ?pty"
  let ?tv = "MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c))"
  let ?st = "MS_Store (tag_ty genv dt) base (tag_lit genv dt c)"
  have cin: "c \<in> set (dt_ctors genv dt)" by (rule ctor_in_dt_ctors[OF genv_wf lk])
  have inside: "?ts + ?psz \<le> ?n" by (rule payload_inside[OF genv_acyclic genv_tables_ok cin lk len])
  have fits: "int_fits Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c))" by (rule ctor_tag_fits[OF cin genv_tags])
  have vty: "val_has_ty ?tv (tag_ty genv dt)" using fits by (simp add: tag_ty_def)
  have tw: "ty_width enc (tag_ty genv dt) = ?ts" by (simp add: tag_ty_def tag_size_def)
  have ibt: "inblock b (off + ty_width enc (tag_ty genv dt))"
    unfolding tw by (rule inblock_mono[OF ib]) (use inside in simp)
  have lent: "length (encode_val enc ?tv) = ?ts" using length_encode_val[OF venc vty] tw by simp
  show ?thesis
    unfolding init_claim_def
  proof (intro allI impI)
    fix mem assume sh: "shaped mem" and z: "zero_on mem b off ?n" and fr: "fresh_bufs mem gs"
    have ev: "eval_expr enc (gstate mem) (tag_lit genv dt c) = Some ?tv" using fits by (simp add: tag_lit_def)
    from store_run[OF sh ba ev vty ibt] obtain mem1 where
      run1: "runs ctx (gstate mem) [?st] (gstate mem1) MO_Normal"
      and wr: "mem_write mem (MP_Addr b off) (encode_val enc ?tv) = Some mem1"
      and u1: "upd_in mem mem1 ({b} \<times> {off ..< off + ?ts}) {}" unfolding tw by blast
    have sh1: "shaped mem1" by (rule upd_in_shaped[OF u1])
    have z0: "zero_on mem b (off + ?ts) ?psz" by (rule zero_on_sub[OF z inside])
    have z1: "zero_on mem1 b (off + ?ts) ?psz" by (rule zero_on_upd[OF z0 u1 sh]) auto
    have fr1: "fresh_bufs mem1 gs" by (rule fresh_bufs_upd[OF fr u1 sh]) (use nb in auto)
    from pc[unfolded init_claim_def, rule_format, OF sh1 z1 fr1] obtain mem2 where
      run2: "runs ctx (gstate mem1) S (gstate mem2) MO_Normal"
      and u2: "upd_in mem1 mem2 ({b} \<times> {off + ?ts ..< off + ?ts + ?psz}) ?B"
      and rp: "rep_in mem2 ?pty pv b (off + ?ts) ?B" by blast
    have sh2: "shaped mem2" by (rule upd_in_shaped[OF u2])
    have run: "runs ctx (gstate mem) (?st # S) (gstate mem2) MO_Normal" using runs_append[OF run1 run2] by simp
    have u: "upd_in mem mem2 ({b} \<times> {off ..< off + ?n}) ?B"
      by (rule upd_in_mono[OF upd_in_trans[OF u1 u2 sh]]) (use inside in auto)
    obtain bs where rd: "mem_read mem2 (MP_Addr b off) ?n = Some bs" by (rule read_inblock[OF ib sh2])
    have lenbs: "length bs = ?n" by (rule mem_read_length[OF rd])
    (* the tag *)
    have rt1: "mem_read mem1 (MP_Addr b off) ?ts = Some (encode_val enc ?tv)"
      using mem_read_mem_write[OF wr] unfolding lent .
    have rt2: "mem_read mem2 (MP_Addr b off) ?ts = mem_read mem1 (MP_Addr b off) ?ts"
      by (rule upd_in_read[OF u2 sh1 nb]) auto
    have tk: "take ?ts bs = encode_val enc ?tv"
      by (rule read_take[OF rd rt2[unfolded rt1], symmetric]) (use inside in simp)
    (* the payload *)
    from rp obtain pbs where prd: "mem_read mem2 (MP_Addr b (off + ?ts)) ?psz = Some pbs"
      and prv: "rep_val genv enc hmap mem2 ?pty pv pbs" and prb: "reach_blocks genv enc mem2 ?pty pv pbs \<subseteq> ?B"
      unfolding rep_in_def by blast
    have pbs: "pbs = slice ?ts ?psz bs" by (rule read_slice[OF rd prd inside])
    have rv: "rep_val genv enc hmap mem2 (CoreTy_Datatype dt args) (CV_Variant c pv) bs"
      unfolding rep_val.simps CoreType.case lk option.case prod.case
      using len cin lenbs tk prv[unfolded pbs] by blast
    have rb: "reach_blocks genv enc mem2 (CoreTy_Datatype dt args) (CV_Variant c pv) bs \<subseteq> ?B"
      unfolding reach_blocks_Variant_payload[OF lk] using prb[unfolded pbs] .
    show "\<exists>mem'. runs ctx (gstate mem) (?st # S) (gstate mem') MO_Normal
            \<and> upd_in mem mem' ({b} \<times> {off ..< off + ?n}) ?B
            \<and> rep_in mem' (CoreTy_Datatype dt args) (CV_Variant c pv) b off ?B"
      unfolding rep_in_def using run u rd rv rb by blast
  qed
qed


section \<open>Components one after another in a block\<close>

(* n components in the block b from off: component k has type T k, value
   V k and offset Ofs k, and rs ! k is what init_value made for it. Their
   byte ranges lie inside N bytes and are pairwise disjoint. (The fields of
   a record; the elements of an array.) *)
lemma seq_in_block:
  fixes T :: "nat \<Rightarrow> CoreType" and V :: "nat \<Rightarrow> CoreValue" and Ofs :: "nat \<Rightarrow> nat"
  assumes lenr: "length rs = n"
    and el: "\<And>k. k < n \<Longrightarrow> init_claim (T k) (V k) b (off + Ofs k) (fst (rs ! k)) (snd (rs ! k))"
    and inside: "\<And>k. k < n \<Longrightarrow> Ofs k + gsz genv enc (T k) \<le> N"
    and disj: "\<And>j k. j < n \<Longrightarrow> k < n \<Longrightarrow> j \<noteq> k
                 \<Longrightarrow> Ofs j + gsz genv enc (T j) \<le> Ofs k \<or> Ofs k + gsz genv enc (T k) \<le> Ofs j"
    and names: "distinct (map fst (concat (map fst rs)))"
    and inGL: "set (concat (map fst rs)) \<subseteq> set GL"
    and nb: "b \<notin> gblk ` fst ` set (concat (map fst rs))"
    and ib: "inblock b (off + N)"
    and sh: "shaped mem" and z: "zero_on mem b off N" and fr: "fresh_bufs mem (concat (map fst rs))"
  shows "\<exists>mem' bs. runs ctx (gstate mem) (concat (map snd rs)) (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + N}) (gblk ` fst ` set (concat (map fst rs)))
          \<and> mem_read mem' (MP_Addr b off) N = Some bs
          \<and> (\<forall>k < n. rep_val genv enc hmap mem' (T k) (V k) (slice (Ofs k) (gsz genv enc (T k)) bs)
                   \<and> reach_blocks genv enc mem' (T k) (V k) (slice (Ofs k) (gsz genv enc (T k)) bs)
                       \<subseteq> gblk ` fst ` set (fst (rs ! k)))"
proof -
  define mk where "mk = (\<lambda>k. \<lparr> II_Bufs = fst (rs ! k), II_Stmts = snd (rs ! k), II_Ty = T k, II_Val = V k,
                               II_Blk = b, II_Off = off + Ofs k \<rparr>)"
  define cs where "cs = map mk [0..<n]"
  have lcs: "length cs = n" by (simp add: cs_def)
  have csk: "cs ! k = mk k" if "k < n" for k using that by (simp add: cs_def)
  have cs_set: "\<exists>k < n. c = mk k" if "c \<in> set cs" for c using that by (auto simp: cs_def)
  have sub_k: "set (fst (rs ! k)) \<subseteq> set (concat (map fst rs))" if "k < n" for k
    using that lenr by (auto intro!: bexI[of _ "rs ! k"])
  have stmts: "map II_Stmts cs = map snd rs"
    by (rule nth_equalityI) (use lenr in \<open>simp_all add: cs_def mk_def\<close>)
  have bufs: "map (\<lambda>c. map fst (II_Bufs c)) cs = map (\<lambda>r. map fst (fst r)) rs"
    by (rule nth_equalityI) (use lenr in \<open>simp_all add: cs_def mk_def\<close>)
  have cl: "\<forall>c \<in> set cs. ii_claim c"
  proof
    fix c assume "c \<in> set cs"
    from cs_set[OF this] obtain k where k: "k < n" and c: "c = mk k" by blast
    show "ii_claim c" unfolding c mk_def using el[OF k] by simp
  qed
  have names': "distinct (concat (map (\<lambda>c. map fst (II_Bufs c)) cs))"
    unfolding bufs using names by (simp add: map_concat comp_def)
  have inGL': "\<forall>c \<in> set cs. fst ` set (II_Bufs c) \<subseteq> fst ` set GL"
  proof
    fix c assume "c \<in> set cs"
    from cs_set[OF this] obtain k where k: "k < n" and c: "c = mk k" by blast
    have "set (fst (rs ! k)) \<subseteq> set GL" using sub_k[OF k] inGL by blast
    then show "fst ` set (II_Bufs c) \<subseteq> fst ` set GL" unfolding c mk_def by auto
  qed
  have nbk: "b \<notin> gblk ` fst ` set (fst (rs ! k))" if k: "k < n" for k
  proof -
    have "gblk ` fst ` set (fst (rs ! k)) \<subseteq> gblk ` fst ` set (concat (map fst rs))"
      by (intro image_mono sub_k[OF k])
    then show ?thesis using nb by blast
  qed
  have nb': "\<forall>c \<in> set cs. \<forall>c' \<in> set cs. II_Blk c \<notin> ii_B c'"
  proof (intro ballI)
    fix c c' assume "c \<in> set cs" and "c' \<in> set cs"
    from cs_set[OF this(1)] cs_set[OF this(2)] obtain j k where k: "k < n" and c: "c = mk j" and c': "c' = mk k"
      by blast
    show "II_Blk c \<notin> ii_B c'" unfolding c c' mk_def using nbk[OF k] by simp
  qed
  have dj: "\<forall>i < length cs. \<forall>j < length cs. i \<noteq> j \<longrightarrow> ii_W (cs ! i) \<inter> ii_W (cs ! j) = {}"
  proof (intro allI impI)
    fix i j assume i: "i < length cs" and j: "j < length cs" and ne: "i \<noteq> j"
    from disj[OF i[unfolded lcs] j[unfolded lcs] ne]
    show "ii_W (cs ! i) \<inter> ii_W (cs ! j) = {}"
      unfolding csk[OF i[unfolded lcs]] csk[OF j[unfolded lcs]] mk_def by auto
  qed
  have z': "\<forall>c \<in> set cs. zero_on mem (II_Blk c) (II_Off c) (gsz genv enc (II_Ty c))"
  proof
    fix c assume "c \<in> set cs"
    from cs_set[OF this] obtain k where k: "k < n" and c: "c = mk k" by blast
    show "zero_on mem (II_Blk c) (II_Off c) (gsz genv enc (II_Ty c))"
      unfolding c mk_def using zero_on_sub[OF z inside[OF k]] by simp
  qed
  have fr': "\<forall>c \<in> set cs. fresh_bufs mem (II_Bufs c)"
  proof
    fix c assume "c \<in> set cs"
    from cs_set[OF this] obtain k where k: "k < n" and c: "c = mk k" by blast
    show "fresh_bufs mem (II_Bufs c)" unfolding c mk_def using fresh_bufs_subset[OF fr sub_k[OF k]] by simp
  qed
  from init_seq[OF cl names' inGL' nb' dj sh z' fr'] obtain mem' where
    run: "runs ctx (gstate mem) (concat (map II_Stmts cs)) (gstate mem') MO_Normal"
    and u: "upd_in mem mem' (\<Union>c \<in> set cs. ii_W c) (\<Union>c \<in> set cs. ii_B c)"
    and rep: "\<forall>c \<in> set cs. rep_in mem' (II_Ty c) (II_Val c) (II_Blk c) (II_Off c) (ii_B c)"
    by blast
  have sh': "shaped mem'" by (rule upd_in_shaped[OF u])
  have u': "upd_in mem mem' ({b} \<times> {off ..< off + N}) (gblk ` fst ` set (concat (map fst rs)))"
  proof (rule upd_in_mono[OF u])
    show "(\<Union>c \<in> set cs. ii_W c) \<subseteq> {b} \<times> {off ..< off + N}"
    proof
      fix x assume "x \<in> (\<Union>c \<in> set cs. ii_W c)"
      then obtain c where c: "c \<in> set cs" and x: "x \<in> ii_W c" by blast
      from cs_set[OF c] obtain k where k: "k < n" and ck: "c = mk k" by blast
      show "x \<in> {b} \<times> {off ..< off + N}" using x inside[OF k] unfolding ck mk_def by auto
    qed
    show "(\<Union>c \<in> set cs. ii_B c) \<subseteq> gblk ` fst ` set (concat (map fst rs))"
    proof
      fix x assume "x \<in> (\<Union>c \<in> set cs. ii_B c)"
      then obtain c where c: "c \<in> set cs" and x: "x \<in> ii_B c" by blast
      from cs_set[OF c] obtain k where k: "k < n" and ck: "c = mk k" by blast
      have sub: "gblk ` fst ` set (fst (rs ! k)) \<subseteq> gblk ` fst ` set (concat (map fst rs))"
        by (intro image_mono sub_k[OF k])
      have xi: "x \<in> gblk ` fst ` set (fst (rs ! k))" using x unfolding ck mk_def by simp
      show "x \<in> gblk ` fst ` set (concat (map fst rs))" by (rule subsetD[OF sub xi])
    qed
  qed
  obtain bs where rd: "mem_read mem' (MP_Addr b off) N = Some bs" by (rule read_inblock[OF ib sh'])
  have each: "rep_val genv enc hmap mem' (T k) (V k) (slice (Ofs k) (gsz genv enc (T k)) bs)
              \<and> reach_blocks genv enc mem' (T k) (V k) (slice (Ofs k) (gsz genv enc (T k)) bs)
                  \<subseteq> gblk ` fst ` set (fst (rs ! k))"
    if k: "k < n" for k
  proof -
    have "mk k \<in> set cs" using k by (auto simp: cs_def)
    from rep[rule_format, OF this] have "rep_in mem' (T k) (V k) b (off + Ofs k) (gblk ` fst ` set (fst (rs ! k)))"
      by (simp add: mk_def)
    then obtain bk where rdk: "mem_read mem' (MP_Addr b (off + Ofs k)) (gsz genv enc (T k)) = Some bk"
      and rv: "rep_val genv enc hmap mem' (T k) (V k) bk"
      and rb: "reach_blocks genv enc mem' (T k) (V k) bk \<subseteq> gblk ` fst ` set (fst (rs ! k))"
      unfolding rep_in_def by blast
    have bk: "bk = slice (Ofs k) (gsz genv enc (T k)) bs" by (rule read_slice[OF rd rdk inside[OF k]])
    show ?thesis using rv rb unfolding bk by blast
  qed
  show ?thesis using run[unfolded stmts] u' rd each by blast
qed


section \<open>Records\<close>

lemma claim_record:
  assumes dist: "distinct (map fst ftys)" and len: "length fvs = length ftys" and lenr: "length rs = length ftys"
    and el: "\<And>i. i < length ftys \<Longrightarrow> fst (fvs ! i) = fst (ftys ! i)
              \<and> init_claim (snd (ftys ! i)) (snd (fvs ! i)) b
                  (off + field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys (fst (ftys ! i)))
                  (fst (rs ! i)) (snd (rs ! i))"
    and names: "distinct (map fst (concat (map fst rs)))"
    and inGL: "set (concat (map fst rs)) \<subseteq> set GL"
    and nb: "b \<notin> gblk ` fst ` set (concat (map fst rs))"
    and ib: "inblock b (off + gsz genv enc (CoreTy_Record ftys))"
  shows "init_claim (CoreTy_Record ftys) (CV_Record fvs) b off (concat (map fst rs)) (concat (map snd rs))"
  unfolding init_claim_def
proof (intro allI impI)
  let ?N = "gsz genv enc (CoreTy_Record ftys)"
  let ?T = "\<lambda>k. snd (ftys ! k)" and ?V = "\<lambda>k. snd (fvs ! k)"
  let ?O = "\<lambda>k. field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys (fst (ftys ! k))"
  let ?B = "gblk ` fst ` set (concat (map fst rs))"
  fix mem assume sh: "shaped mem" and z: "zero_on mem b off ?N" and fr: "fresh_bufs mem (concat (map fst rs))"
  have mo: "map_of ftys (fst (ftys ! k)) = Some (snd (ftys ! k))" if "k < length ftys" for k
    using dist that by (simp add: map_of_eq_Some_iff)
  have "\<exists>mem' bs. runs ctx (gstate mem) (concat (map snd rs)) (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + ?N}) ?B
          \<and> mem_read mem' (MP_Addr b off) ?N = Some bs
          \<and> (\<forall>k < length ftys. rep_val genv enc hmap mem' (?T k) (?V k) (slice (?O k) (gsz genv enc (?T k)) bs)
                   \<and> reach_blocks genv enc mem' (?T k) (?V k) (slice (?O k) (gsz genv enc (?T k)) bs)
                       \<subseteq> gblk ` fst ` set (fst (rs ! k)))"
  proof (rule seq_in_block[where T = ?T and V = ?V and Ofs = ?O, OF lenr _ _ _ names inGL nb ib sh z fr])
    fix k assume k: "k < length ftys"
    show "init_claim (?T k) (?V k) b (off + ?O k) (fst (rs ! k)) (snd (rs ! k))" using el[OF k] by blast
    show "?O k + gsz genv enc (?T k) \<le> ?N" by (rule field_offset_bound[OF mo[OF k]])
  next
    fix j k assume "j < length ftys" and "k < length ftys" and "j \<noteq> k"
    then show "?O j + gsz genv enc (?T j) \<le> ?O k \<or> ?O k + gsz genv enc (?T k) \<le> ?O j"
      by (rule field_offset_disjoint[OF dist])
  qed
  then obtain mem' bs where run: "runs ctx (gstate mem) (concat (map snd rs)) (gstate mem') MO_Normal"
    and u: "upd_in mem mem' ({b} \<times> {off ..< off + ?N}) ?B"
    and rd: "mem_read mem' (MP_Addr b off) ?N = Some bs"
    and each: "\<forall>k < length ftys. rep_val genv enc hmap mem' (?T k) (?V k) (slice (?O k) (gsz genv enc (?T k)) bs)
                   \<and> reach_blocks genv enc mem' (?T k) (?V k) (slice (?O k) (gsz genv enc (?T k)) bs)
                       \<subseteq> gblk ` fst ` set (fst (rs ! k))"
    by (elim exE conjE)
  have lenbs: "length bs = ?N" by (rule mem_read_length[OF rd])
  have rv: "rep_val genv enc hmap mem' (CoreTy_Record ftys) (CV_Record fvs) bs"
  proof (rule rep_val_Record_I[OF dist lenbs len])
    fix i assume i: "i < length ftys"
    show "fst (fvs ! i) = fst (ftys ! i)
          \<and> rep_val genv enc hmap mem' (snd (ftys ! i)) (snd (fvs ! i)) (slice (?O i) (gsz genv enc (snd (ftys ! i))) bs)"
      using el[OF i] each[rule_format, OF i] by blast
  qed
  have rb: "reach_blocks genv enc mem' (CoreTy_Record ftys) (CV_Record fvs) bs \<subseteq> ?B"
  proof -
    let ?f = "\<lambda>((n1 :: string, v), (n2, fty)).
                reach_blocks genv enc mem' fty v
                  (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs)"
    have "?f x \<subseteq> ?B" if "x \<in> set (zip fvs ftys)" for x
    proof -
      from that obtain i where i: "i < length (zip fvs ftys)" and x: "x = zip fvs ftys ! i"
        by (auto simp: in_set_conv_nth)
      have il: "i < length ftys" using i by simp
      obtain n1 v where a: "fvs ! i = (n1, v)" by (cases "fvs ! i")
      obtain n2 fty where b': "ftys ! i = (n2, fty)" by (cases "ftys ! i")
      have "set (fst (rs ! i)) \<subseteq> set (concat (map fst rs))" using il lenr by (auto intro!: bexI[of _ "rs ! i"])
      then have sub: "gblk ` fst ` set (fst (rs ! i)) \<subseteq> ?B" by (intro image_mono)
      have e: "?f x = reach_blocks genv enc mem' (snd (ftys ! i)) (snd (fvs ! i))
                        (slice (?O i) (gsz genv enc (snd (ftys ! i))) bs)"
        unfolding x using i a b' by simp
      show ?thesis unfolding e using each[rule_format, OF il] sub by blast
    qed
    then show ?thesis unfolding reach_blocks.simps CoreType.case set_map by blast
  qed
  show "\<exists>mem'. runs ctx (gstate mem) (concat (map snd rs)) (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + ?N}) ?B
          \<and> rep_in mem' (CoreTy_Record ftys) (CV_Record fvs) b off ?B"
    unfolding rep_in_def using run u rd rv rb by blast
qed


section \<open>The elements of an array\<close>

(* The elements of an array one after another in the block b from off; rs
   is what init_value made for them, in the order of all_indices. *)
lemma elems_in_block:
  assumes fms: "fmap_matches_sizes sizes elems"
    and lenr: "length rs = length (all_indices sizes)"
    and el: "\<forall>k < length (all_indices sizes).
               init_claim elemTy (the (fmlookup elems (all_indices sizes ! k))) b
                 (off + elem_offset (gsz genv enc elemTy) sizes (all_indices sizes ! k)) (fst (rs ! k)) (snd (rs ! k))"
    and names: "distinct (map fst (concat (map fst rs)))"
    and inGL: "set (concat (map fst rs)) \<subseteq> set GL"
    and nb: "b \<notin> gblk ` fst ` set (concat (map fst rs))"
    and ib: "inblock b (off + gsz genv enc elemTy * sizes_count sizes)"
    and sh: "shaped mem" and z: "zero_on mem b off (gsz genv enc elemTy * sizes_count sizes)"
    and fr: "fresh_bufs mem (concat (map fst rs))"
  shows "\<exists>mem' bs. runs ctx (gstate mem) (concat (map snd rs)) (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + gsz genv enc elemTy * sizes_count sizes})
                (gblk ` fst ` set (concat (map fst rs)))
          \<and> mem_read mem' (MP_Addr b off) (gsz genv enc elemTy * sizes_count sizes) = Some bs
          \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                rep_val genv enc hmap mem' elemTy v
                  (slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) bs)
                \<and> reach_blocks genv enc mem' elemTy v
                    (slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) bs)
                    \<subseteq> gblk ` fst ` set (concat (map fst rs)))"
proof -
  let ?ix = "all_indices sizes" and ?E = "gsz genv enc elemTy"
  let ?T = "\<lambda>k :: nat. elemTy" and ?V = "\<lambda>k. the (fmlookup elems (all_indices sizes ! k))"
  let ?O = "\<lambda>k. elem_offset (gsz genv enc elemTy) sizes (all_indices sizes ! k)"
  let ?B = "gblk ` fst ` set (concat (map fst rs))"
  have inb: "index_in_bounds sizes (?ix ! k)" if "k < length ?ix" for k
    using nth_mem[OF that] in_all_indices_iff by blast
  have "\<exists>mem' bs. runs ctx (gstate mem) (concat (map snd rs)) (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + ?E * sizes_count sizes}) ?B
          \<and> mem_read mem' (MP_Addr b off) (?E * sizes_count sizes) = Some bs
          \<and> (\<forall>k < length ?ix. rep_val genv enc hmap mem' (?T k) (?V k) (slice (?O k) (gsz genv enc (?T k)) bs)
                   \<and> reach_blocks genv enc mem' (?T k) (?V k) (slice (?O k) (gsz genv enc (?T k)) bs)
                       \<subseteq> gblk ` fst ` set (fst (rs ! k)))"
  proof (rule seq_in_block[where T = ?T and V = ?V and Ofs = ?O, OF lenr _ _ _ names inGL nb ib sh z fr])
    fix k assume k: "k < length ?ix"
    show "init_claim elemTy (?V k) b (off + ?O k) (fst (rs ! k)) (snd (rs ! k))" by (rule el[rule_format, OF k])
    show "?O k + ?E \<le> ?E * sizes_count sizes" by (rule elem_offset_bound[OF inb[OF k]])
  next
    fix j k assume j: "j < length ?ix" and k: "k < length ?ix" and ne: "j \<noteq> k"
    have "?ix ! j \<noteq> ?ix ! k" using distinct_all_indices[of sizes] j k ne by (simp add: nth_eq_iff_index_eq)
    then show "?O j + ?E \<le> ?O k \<or> ?O k + ?E \<le> ?O j" by (rule elem_offset_disjoint[OF inb[OF j] inb[OF k]])
  qed
  then obtain mem' bs where run: "runs ctx (gstate mem) (concat (map snd rs)) (gstate mem') MO_Normal"
    and u: "upd_in mem mem' ({b} \<times> {off ..< off + ?E * sizes_count sizes}) ?B"
    and rd: "mem_read mem' (MP_Addr b off) (?E * sizes_count sizes) = Some bs"
    and each: "\<forall>k < length ?ix. rep_val genv enc hmap mem' elemTy (?V k) (slice (?O k) ?E bs)
                   \<and> reach_blocks genv enc mem' elemTy (?V k) (slice (?O k) ?E bs)
                       \<subseteq> gblk ` fst ` set (fst (rs ! k))"
    by (elim exE conjE)
  have all: "rep_val genv enc hmap mem' elemTy v (slice (elem_offset ?E sizes idx) ?E bs)
             \<and> reach_blocks genv enc mem' elemTy v (slice (elem_offset ?E sizes idx) ?E bs) \<subseteq> ?B"
    if lk: "fmlookup elems idx = Some v" for idx v
  proof -
    have "idx |\<in>| fmdom elems" using lk by (rule fmdomI)
    then have "idx \<in> set ?ix" using fms unfolding fmap_matches_sizes_def by (simp add: fset_of_list.rep_eq)
    then obtain k where k: "k < length ?ix" and e: "?ix ! k = idx" by (auto simp: in_set_conv_nth)
    have vk: "?V k = v" unfolding e lk by simp
    have "rs ! k \<in> set rs" using k lenr by simp
    then have "set (fst (rs ! k)) \<subseteq> set (concat (map fst rs))" by auto
    then have sub: "gblk ` fst ` set (fst (rs ! k)) \<subseteq> ?B" by (intro image_mono)
    note ek = each[rule_format, OF k]
    show ?thesis unfolding vk[symmetric] e[symmetric]
      by (rule conjI[OF ek[THEN conjunct1] subset_trans[OF ek[THEN conjunct2] sub]])
  qed
  show ?thesis using run u rd all by blast
qed


section \<open>Arrays whose dimensions are all fixed\<close>

lemma claim_fixed_array:
  assumes fx: "dims_all_fixed dims" and smd: "sizes_match_dims sizes dims" and fms: "fmap_matches_sizes sizes elems"
    and lenr: "length rs = length (all_indices sizes)"
    and el: "\<forall>k < length (all_indices sizes).
               init_claim elemTy (the (fmlookup elems (all_indices sizes ! k))) b
                 (off + elem_offset (gsz genv enc elemTy) sizes (all_indices sizes ! k)) (fst (rs ! k)) (snd (rs ! k))"
    and names: "distinct (map fst (concat (map fst rs)))"
    and inGL: "set (concat (map fst rs)) \<subseteq> set GL"
    and nb: "b \<notin> gblk ` fst ` set (concat (map fst rs))"
    and ib: "inblock b (off + gsz genv enc (CoreTy_Array elemTy dims))"
  shows "init_claim (CoreTy_Array elemTy dims) (CV_Array al sizes elems) b off (concat (map fst rs)) (concat (map snd rs))"
  unfolding init_claim_def
proof (intro allI impI)
  let ?ty = "CoreTy_Array elemTy dims" and ?v = "CV_Array al sizes elems" and ?E = "gsz genv enc elemTy"
  let ?B = "gblk ` fst ` set (concat (map fst rs))"
  fix mem assume sh: "shaped mem" and z: "zero_on mem b off (gsz genv enc ?ty)" and fr: "fresh_bufs mem (concat (map fst rs))"
  have sizes: "sizes = dims_sizes dims" by (rule sizes_match_dims_fixed[OF smd fx])
  have N: "gsz genv enc ?ty = ?E * sizes_count sizes" unfolding sizes using fx by simp
  have dom: "fmdom elems = fset_of_list (all_indices sizes)" using fms unfolding fmap_matches_sizes_def by simp
  from elems_in_block[OF fms lenr el names inGL nb ib[unfolded N] sh z[unfolded N] fr] obtain mem' bs where
    run: "runs ctx (gstate mem) (concat (map snd rs)) (gstate mem') MO_Normal"
    and u: "upd_in mem mem' ({b} \<times> {off ..< off + ?E * sizes_count sizes}) ?B"
    and rd: "mem_read mem' (MP_Addr b off) (?E * sizes_count sizes) = Some bs"
    and each: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                rep_val genv enc hmap mem' elemTy v (slice (elem_offset ?E sizes idx) ?E bs)
                \<and> reach_blocks genv enc mem' elemTy v (slice (elem_offset ?E sizes idx) ?E bs) \<subseteq> ?B"
    by (elim exE conjE)
  have lenbs: "length bs = ?E * sizes_count sizes" by (rule mem_read_length[OF rd])
  have rv: "rep_val genv enc hmap mem' ?ty ?v bs"
    by (rule rep_val_FixedArray_I[OF fx smd dom lenbs]) (use each in blast)
  have rb: "reach_blocks genv enc mem' ?ty ?v bs \<subseteq> ?B"
  proof -
    have e: "reach_blocks genv enc mem' ?ty ?v bs
             = \<Union> {reach_blocks genv enc mem' elemTy v (slice (elem_offset ?E sizes idx) ?E bs) | idx v. fmlookup elems idx = Some v}"
      using fx by simp
    show ?thesis unfolding e using each by blast
  qed
  show "\<exists>mem'. runs ctx (gstate mem) (concat (map snd rs)) (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + gsz genv enc ?ty}) ?B
          \<and> rep_in mem' ?ty ?v b off ?B"
    unfolding rep_in_def N using run u rd rv rb by blast
qed


section \<open>Descriptors\<close>

(* The offset of a dimension of a descriptor. *)
lemma eval_dim_off:
  assumes "desc_dim_offset (enc_ptr_size enc) k < u64_max"
  shows "eval_expr enc ms (dim_off k) = Some (MV_U64 (int (desc_dim_offset (enc_ptr_size enc) k)))"
proof -
  have a: "eval_expr enc ms ME_PtrSize = Some (MV_U64 (int (enc_ptr_size enc)))" by simp
  have b: "eval_expr enc ms (u64_lit (8 * k)) = Some (MV_U64 (int (8 * k)))"
    by (rule eval_u64_lit_Some) (use assms in \<open>simp add: desc_dim_offset_def\<close>)
  show ?thesis unfolding dim_off_def desc_dim_offset_def
    by (rule eval_e_add[OF a b]) (use assms in \<open>simp add: desc_dim_offset_def\<close>)
qed

(* The stores of the first n sizes of a descriptor at (b, off). *)
lemma dim_stores_run:
  assumes ba: "base_at base b off" and sv: "sizes_valid sizes"
    and lt: "desc_size (enc_ptr_size enc) (length sizes) < u64_max"
    and ib: "inblock b (off + desc_size (enc_ptr_size enc) (length sizes))"
    and sh: "shaped mem" and n: "n \<le> length sizes"
  shows "\<exists>mem'. runs ctx (gstate mem)
                  (map (\<lambda>k. MS_Store CTy_U64 (ptr_add base (dim_off k)) (u64_lit (nat (sizes ! k)))) [0..<n])
                  (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off + enc_ptr_size enc ..< off + desc_size (enc_ptr_size enc) n}) {}
          \<and> (\<forall>k < n. mem_read mem' (MP_Addr b (off + desc_dim_offset (enc_ptr_size enc) k)) 8
                       = Some (encode_val enc (MV_U64 (sizes ! k))))"
  using n
proof (induction n)
  case 0
  have "runs ctx (gstate mem) [] (gstate mem) MO_Normal" by simp
  moreover have "upd_in mem mem ({b} \<times> {off + enc_ptr_size enc ..< off + desc_size (enc_ptr_size enc) 0}) {}"
    by (rule upd_in_refl[OF sh])
  ultimately show ?case by auto
next
  case (Suc n)
  let ?p = "enc_ptr_size enc"
  let ?st = "\<lambda>k. MS_Store CTy_U64 (ptr_add base (dim_off k)) (u64_lit (nat (sizes ! k)))"
  let ?o = "desc_dim_offset ?p n"
  let ?mv = "MV_U64 (sizes ! n)"
  have nl: "n < length sizes" and nle: "n \<le> length sizes" using Suc.prems by simp_all
  from Suc.IH[OF nle] obtain mem1 where
    run1: "runs ctx (gstate mem) (map ?st [0..<n]) (gstate mem1) MO_Normal"
    and u1: "upd_in mem mem1 ({b} \<times> {off + ?p ..< off + desc_size ?p n}) {}"
    and rd1: "\<forall>k < n. mem_read mem1 (MP_Addr b (off + desc_dim_offset ?p k)) 8 = Some (encode_val enc (MV_U64 (sizes ! k)))"
    by blast
  have sh1: "shaped mem1" by (rule upd_in_shaped[OF u1])
  have dle: "?o + 8 \<le> desc_size ?p (length sizes)" by (rule desc_dim_offset_bound[OF nl])
  have dlt: "?o < u64_max" using dle lt by simp
  have ibn: "inblock b (off + ?o)" by (rule inblock_mono[OF ib]) (use dle in simp)
  have evo: "\<And>ms :: 'w MState. eval_expr enc ms (dim_off n) = Some (MV_U64 (int ?o))" by (rule eval_dim_off[OF dlt])
  have ban: "base_at (ptr_add base (dim_off n)) b (off + ?o)" by (rule base_at_ptr_add[OF ba evo ibn])
  note range = sizes_valid_range[OF sv nth_mem[OF nl]]
  have ev: "eval_expr enc (gstate mem1) (u64_lit (nat (sizes ! n))) = Some ?mv"
    by (rule eval_int_lit[OF range[THEN conjunct1] range[THEN conjunct2]])
  have vt: "val_has_ty ?mv CTy_U64" using range unfolding val_has_ty.simps int_fits_u64 by simp
  have w8: "ty_width enc CTy_U64 = 8" by simp
  have ib8: "inblock b (off + ?o + ty_width enc CTy_U64)" unfolding w8 by (rule inblock_mono[OF ib]) (use dle in simp)
  from store_run[OF sh1 ban ev vt ib8] obtain mem2 where
    run2: "runs ctx (gstate mem1) [?st n] (gstate mem2) MO_Normal"
    and wr: "mem_write mem1 (MP_Addr b (off + ?o)) (encode_val enc ?mv) = Some mem2"
    and u2: "upd_in mem1 mem2 ({b} \<times> {off + ?o ..< off + ?o + 8}) {}"
    unfolding w8 by blast
  have run: "runs ctx (gstate mem) (map ?st [0..<Suc n]) (gstate mem2) MO_Normal"
    using runs_append[OF run1 run2] by simp
  have u: "upd_in mem mem2 ({b} \<times> {off + ?p ..< off + desc_size ?p (Suc n)}) {}"
    by (rule upd_in_mono[OF upd_in_trans[OF u1 u2 sh]]) (auto simp: desc_size_def desc_dim_offset_def)
  have len8: "length (encode_val enc ?mv) = 8" using length_encode_val[OF venc vt] unfolding w8 .
  have rdn: "mem_read mem2 (MP_Addr b (off + ?o)) 8 = Some (encode_val enc ?mv)"
    using mem_read_mem_write[OF wr] unfolding len8 .
  have rdk: "mem_read mem2 (MP_Addr b (off + desc_dim_offset ?p k)) 8 = Some (encode_val enc (MV_U64 (sizes ! k)))"
    if k: "k < Suc n" for k
  proof (cases "k = n")
    case True
    show ?thesis unfolding True by (rule rdn)
  next
    case False
    then have kn: "k < n" using k by simp
    have e: "mem_read mem2 (MP_Addr b (off + desc_dim_offset ?p k)) 8 = mem_read mem1 (MP_Addr b (off + desc_dim_offset ?p k)) 8"
      by (rule upd_in_read[OF u2 sh1]) (use kn in \<open>auto simp: desc_dim_offset_def\<close>)
    show ?thesis unfolding e by (rule rd1[rule_format, OF kn])
  qed
  show ?case using run u rdk by blast
qed

(* An array without elements at a type whose dimensions are not all fixed:
   the sizes are stored, and the data pointer stays null. *)
lemma claim_desc_empty:
  assumes nf: "\<not> dims_all_fixed dims" and smd: "sizes_match_dims sizes dims" and fms: "fmap_matches_sizes sizes elems"
    and cz: "sizes_count sizes = 0"
    and lt: "gsz genv enc (CoreTy_Array elemTy dims) < u64_max"
    and ba: "base_at base b off" and ib: "inblock b (off + gsz genv enc (CoreTy_Array elemTy dims))"
  shows "init_claim (CoreTy_Array elemTy dims) (CV_Array al sizes elems) b off []
           (map (\<lambda>k. MS_Store CTy_U64 (ptr_add base (dim_off k)) (u64_lit (nat (sizes ! k)))) [0..<length sizes])"
  unfolding init_claim_def
proof (intro allI impI)
  let ?p = "enc_ptr_size enc" and ?ty = "CoreTy_Array elemTy dims" and ?v = "CV_Array al sizes elems"
  let ?N = "gsz genv enc (CoreTy_Array elemTy dims)"
  let ?S = "map (\<lambda>k. MS_Store CTy_U64 (ptr_add base (dim_off k)) (u64_lit (nat (sizes ! k)))) [0..<length sizes]"
  fix mem assume sh: "shaped mem" and z: "zero_on mem b off ?N"
  have ld: "length sizes = length dims" by (rule sizes_match_dims_length[OF smd])
  have N: "?N = desc_size ?p (length sizes)" using nf ld by simp
  have sv: "sizes_valid sizes" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    using fms unfolding fmap_matches_sizes_def by simp_all
  from dim_stores_run[OF ba sv lt[unfolded N] ib[unfolded N] sh le_refl] obtain mem' where
    run: "runs ctx (gstate mem) ?S (gstate mem') MO_Normal"
    and u: "upd_in mem mem' ({b} \<times> {off + ?p ..< off + desc_size ?p (length sizes)}) {}"
    and rdd: "\<forall>k < length sizes. mem_read mem' (MP_Addr b (off + desc_dim_offset ?p k)) 8
                 = Some (encode_val enc (MV_U64 (sizes ! k)))"
    by blast
  have sh': "shaped mem'" by (rule upd_in_shaped[OF u])
  obtain bs where rd: "mem_read mem' (MP_Addr b off) ?N = Some bs" by (rule read_inblock[OF ib sh'])
  have lenbs: "length bs = desc_size ?p (length dims)" using mem_read_length[OF rd] N ld by simp
  have ple: "?p \<le> ?N" unfolding N by (simp add: desc_size_def)
  (* the pointer *)
  have zp: "zero_on mem b off ?p" by (rule zero_on_prefix[OF z ple])
  have rp: "mem_read mem' (MP_Addr b off) ?p = mem_read mem (MP_Addr b off) ?p"
    by (rule upd_in_read[OF u sh]) auto
  have rp': "mem_read mem' (MP_Addr b off) ?p = Some (replicate ?p (MB_Byte 0))"
    unfolding rp using zp unfolding zero_on_def .
  have tk: "take ?p bs = replicate ?p (MB_Byte 0)" by (rule read_take[OF rd rp' ple, symmetric])
  have tkp: "take ?p bs = encode_ptr enc MP_Null" using tk by simp
  (* the sizes *)
  have dd: "desc_dims_ok enc sizes bs"
    unfolding desc_dims_ok_def
  proof (intro allI impI)
    fix k assume k: "k < length sizes"
    have le: "desc_dim_offset ?p k + 8 \<le> ?N" unfolding N by (rule desc_dim_offset_bound[OF k])
    show "slice (desc_dim_offset ?p k) 8 bs = encode_val enc (MV_U64 (sizes ! k))"
      by (rule read_slice[OF rd rdd[rule_format, OF k] le, symmetric])
  qed
  have rv: "rep_val genv enc hmap mem' ?ty ?v bs"
    by (rule rep_val_Desc_I[where p = MP_Null, OF nf smd dom sv _ _ lenbs dd tkp]) (use cz in simp_all)
  have dp: "decode_ptr enc (take ?p bs) = Some MP_Null" unfolding tkp by (rule decode_ptr_encode_ptr[OF venc])
  have rb: "reach_blocks genv enc mem' ?ty ?v bs \<subseteq> {}" using nf dp by simp
  have ri: "rep_in mem' ?ty ?v b off {}" unfolding rep_in_def using rd rv rb by blast
  have u': "upd_in mem mem' ({b} \<times> {off ..< off + ?N}) {}"
    unfolding N by (rule upd_in_mono[OF u]) (auto simp: desc_size_def)
  show "\<exists>mem'. runs ctx (gstate mem) ?S (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + ?N}) (gblk ` fst ` set [])
          \<and> rep_in mem' ?ty ?v b off (gblk ` fst ` set [])"
    using run u' ri by auto
qed

(* An array with elements at an incomplete array type: the address of the
   data buffer and the sizes are stored in the descriptor, and the elements
   in the data buffer. *)
lemma claim_desc_data:
  assumes nf: "\<not> dims_all_fixed dims" and na: "\<not> allocatable_dims dims"
    and smd: "sizes_match_dims sizes dims" and fms: "fmap_matches_sizes sizes elems"
    and nz: "sizes_count sizes \<noteq> 0"
    and cnt: "sizes_count sizes < u64_max" and prod: "gsz genv enc elemTy * sizes_count sizes < u64_max"
    and lt: "gsz genv enc (CoreTy_Array elemTy dims) < u64_max"
    and dG: "fmlookup G data \<noteq> None"
    and dz: "\<exists>n. gsz genv enc elemTy * sizes_count sizes \<le> n
                 \<and> fmlookup (MM_Blocks M0) (gblk data) = Some (replicate n (MB_Byte 0))"
    and lenr: "length rs = length (all_indices sizes)"
    and el: "\<forall>k < length (all_indices sizes).
               init_claim elemTy (the (fmlookup elems (all_indices sizes ! k))) (gblk data)
                 (0 + elem_offset (gsz genv enc elemTy) sizes (all_indices sizes ! k)) (fst (rs ! k)) (snd (rs ! k))"
    and names: "distinct (map fst ((data, mg) # concat (map fst rs)))"
    and inGL: "set ((data, mg) # concat (map fst rs)) \<subseteq> set GL"
    and nb: "b \<notin> gblk ` fst ` set ((data, mg) # concat (map fst rs))"
    and ba: "base_at base b off" and ib: "inblock b (off + gsz genv enc (CoreTy_Array elemTy dims))"
  shows "init_claim (CoreTy_Array elemTy dims) (CV_Array al sizes elems) b off ((data, mg) # concat (map fst rs))
           (MS_Store CTy_CharPtr base (ME_AddrOf data)
            # map (\<lambda>k. MS_Store CTy_U64 (ptr_add base (dim_off k)) (u64_lit (nat (sizes ! k)))) [0..<length sizes]
            @ concat (map snd rs))"
  unfolding init_claim_def
proof (intro allI impI)
  let ?p = "enc_ptr_size enc" and ?ty = "CoreTy_Array elemTy dims" and ?v = "CV_Array al sizes elems"
  let ?N = "gsz genv enc (CoreTy_Array elemTy dims)" and ?E = "gsz genv enc elemTy"
  let ?D = "gsz genv enc elemTy * sizes_count sizes" and ?db = "gblk data"
  let ?gs = "concat (map fst rs)"
  let ?B = "gblk ` fst ` set (concat (map fst rs))"
  let ?st = "MS_Store CTy_CharPtr base (ME_AddrOf data)"
  let ?S = "map (\<lambda>k. MS_Store CTy_U64 (ptr_add base (dim_off k)) (u64_lit (nat (sizes ! k)))) [0..<length sizes]"
  let ?pv = "MV_Ptr (MP_Addr (gblk data) 0)"
  fix mem assume sh: "shaped mem" and z: "zero_on mem b off ?N" and fr: "fresh_bufs mem ((data, mg) # ?gs)"
  have ld: "length sizes = length dims" by (rule sizes_match_dims_length[OF smd])
  have N: "?N = desc_size ?p (length sizes)" using nf ld by simp
  have sv: "sizes_valid sizes" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    using fms unfolding fmap_matches_sizes_def by simp_all
  have ple: "?p \<le> ?N" unfolding N by (simp add: desc_size_def)
  have bdb: "b \<noteq> ?db" and nbB: "b \<notin> ?B" using nb by auto
  have dnB: "?db \<notin> ?B"
  proof
    assume "?db \<in> ?B"
    then obtain n where n: "n \<in> fst ` set ?gs" and e: "gblk data = gblk n" by blast
    have dGL: "data \<in> fst ` set GL" using inGL by force
    have nGL: "n \<in> fst ` set GL" using n inGL by auto
    have "data = n" by (rule inj_onD[OF gblk_inj e dGL nGL])
    then show False using names n by auto
  qed
  (* the pointer *)
  have evp: "eval_expr enc (gstate mem) (ME_AddrOf data) = Some ?pv"
    using base_at_AddrOf[OF dG] sh unfolding base_at_def by blast
  have vtp: "val_has_ty ?pv CTy_CharPtr" by simp
  have wp: "ty_width enc CTy_CharPtr = ?p" by simp
  have ibp: "inblock b (off + ty_width enc CTy_CharPtr)" unfolding wp by (rule inblock_mono[OF ib]) (use ple in simp)
  from store_run[OF sh ba evp vtp ibp] obtain mem1 where
    run1: "runs ctx (gstate mem) [?st] (gstate mem1) MO_Normal"
    and wr: "mem_write mem (MP_Addr b off) (encode_val enc ?pv) = Some mem1"
    and u1: "upd_in mem mem1 ({b} \<times> {off ..< off + ?p}) {}" unfolding wp by blast
  have sh1: "shaped mem1" by (rule upd_in_shaped[OF u1])
  have lenp: "length (encode_val enc ?pv) = ?p" using length_encode_val[OF venc vtp] unfolding wp .
  have rp1: "mem_read mem1 (MP_Addr b off) ?p = Some (encode_val enc ?pv)"
    using mem_read_mem_write[OF wr] unfolding lenp .
  (* the sizes *)
  from dim_stores_run[OF ba sv lt[unfolded N] ib[unfolded N] sh1 le_refl] obtain mem2 where
    run2: "runs ctx (gstate mem1) ?S (gstate mem2) MO_Normal"
    and u2: "upd_in mem1 mem2 ({b} \<times> {off + ?p ..< off + desc_size ?p (length sizes)}) {}"
    and rdd2: "\<forall>k < length sizes. mem_read mem2 (MP_Addr b (off + desc_dim_offset ?p k)) 8
                  = Some (encode_val enc (MV_U64 (sizes ! k)))"
    by blast
  have sh2: "shaped mem2" by (rule upd_in_shaped[OF u2])
  have u12: "upd_in mem mem2 ({b} \<times> {off ..< off + ?N}) {}"
    unfolding N by (rule upd_in_mono[OF upd_in_trans[OF u1 u2 sh]]) (auto simp: desc_size_def)
  (* the data buffer is as the allocation left it *)
  have fr2: "fresh_bufs mem2 ((data, mg) # ?gs)"
  proof (rule fresh_bufs_upd[OF fr u12 sh])
    show "gblk ` fst ` set ((data, mg) # ?gs) \<inter> {} = {}" by simp
  next
    fix n i assume "n \<in> fst ` set ((data, mg) # ?gs)"
    then have "gblk n \<in> gblk ` fst ` set ((data, mg) # ?gs)" by (rule imageI)
    then have "gblk n \<noteq> b" using nb by metis
    then show "(gblk n, i) \<notin> {b} \<times> {off ..< off + ?N}" by simp
  qed
  from dz obtain n where nle: "?D \<le> n" and blk0: "fmlookup (MM_Blocks M0) ?db = Some (replicate n (MB_Byte 0))"
    by blast
  have blk2: "fmlookup (MM_Blocks mem2) ?db = Some (replicate n (MB_Byte 0))"
    using fr2 blk0 unfolding fresh_bufs_def by simp
  have zd: "zero_on mem2 ?db 0 ?D" by (rule zero_on_block[OF blk2 nle])
  have ibd: "inblock ?db (0 + ?D)" unfolding inblock_def using blk0 nle by simp
  have frd: "fresh_bufs mem2 ?gs" by (rule fresh_bufs_subset[OF fr2]) auto
  have names': "distinct (map fst ?gs)" using names by simp
  have inGL': "set ?gs \<subseteq> set GL" using inGL by simp
  from elems_in_block[OF fms lenr el names' inGL' dnB ibd sh2 zd frd] obtain mem3 dbs where
    run3: "runs ctx (gstate mem2) (concat (map snd rs)) (gstate mem3) MO_Normal"
    and u3: "upd_in mem2 mem3 ({?db} \<times> {0 ..< 0 + ?D}) ?B"
    and rdat: "mem_read mem3 (MP_Addr ?db 0) ?D = Some dbs"
    and each: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                rep_val genv enc hmap mem3 elemTy v (slice (elem_offset ?E sizes idx) ?E dbs)
                \<and> reach_blocks genv enc mem3 elemTy v (slice (elem_offset ?E sizes idx) ?E dbs) \<subseteq> ?B"
    by (elim exE conjE)
  have sh3: "shaped mem3" by (rule upd_in_shaped[OF u3])
  have run: "runs ctx (gstate mem) (?st # ?S @ concat (map snd rs)) (gstate mem3) MO_Normal"
    using runs_append[OF run1 runs_append[OF run2 run3]] by simp
  have u: "upd_in mem mem3 ({b} \<times> {off ..< off + ?N}) (insert ?db ?B)"
  proof (rule upd_in_weaken[OF upd_in_trans[OF u12 u3 sh]])
    fix b' i assume "(b', i) \<in> {b} \<times> {off ..< off + ?N} \<union> {?db} \<times> {0 ..< 0 + ?D}"
    then show "b' \<in> insert ?db ?B \<or> (b', i) \<in> {b} \<times> {off ..< off + ?N}" by auto
  next
    show "{} \<union> ?B \<subseteq> insert ?db ?B" by auto
  qed
  (* the bytes of the descriptor *)
  obtain bs where rd: "mem_read mem3 (MP_Addr b off) ?N = Some bs" by (rule read_inblock[OF ib sh3])
  have lenbs: "length bs = desc_size ?p (length dims)" using mem_read_length[OF rd] N ld by simp
  have rp2: "mem_read mem2 (MP_Addr b off) ?p = mem_read mem1 (MP_Addr b off) ?p"
    by (rule upd_in_read[OF u2 sh1]) auto
  have rp3: "mem_read mem3 (MP_Addr b off) ?p = mem_read mem2 (MP_Addr b off) ?p"
    by (rule upd_in_read[OF u3 sh2 nbB]) (use bdb in auto)
  have rp3': "mem_read mem3 (MP_Addr b off) ?p = Some (encode_val enc ?pv)" unfolding rp3 rp2 by (rule rp1)
  have tk: "take ?p bs = encode_val enc ?pv" by (rule read_take[OF rd rp3' ple, symmetric])
  have tkp: "take ?p bs = encode_ptr enc (MP_Addr ?db 0)" using tk by simp
  have dd: "desc_dims_ok enc sizes bs"
    unfolding desc_dims_ok_def
  proof (intro allI impI)
    fix k assume k: "k < length sizes"
    have le: "desc_dim_offset ?p k + 8 \<le> ?N" unfolding N by (rule desc_dim_offset_bound[OF k])
    have e: "mem_read mem3 (MP_Addr b (off + desc_dim_offset ?p k)) 8
             = mem_read mem2 (MP_Addr b (off + desc_dim_offset ?p k)) 8"
      by (rule upd_in_read[OF u3 sh2 nbB]) (use bdb in auto)
    have rk: "mem_read mem3 (MP_Addr b (off + desc_dim_offset ?p k)) 8 = Some (encode_val enc (MV_U64 (sizes ! k)))"
      unfolding e by (rule rdd2[rule_format, OF k])
    show "slice (desc_dim_offset ?p k) 8 bs = encode_val enc (MV_U64 (sizes ! k))"
      by (rule read_slice[OF rd rk le, symmetric])
  qed
  have reg: "data_region_ok mem3 (allocatable_dims dims) (MP_Addr ?db 0) ?D dbs"
    unfolding data_region_ok_def using rdat na by simp
  have rv: "rep_val genv enc hmap mem3 ?ty ?v bs"
  proof (rule rep_val_Desc_I[where p = "MP_Addr ?db 0", OF nf smd dom sv cnt prod lenbs dd tkp])
    assume "sizes_count sizes = 0"
    then show "MP_Addr ?db 0 = MP_Null" using nz by simp
  next
    show "\<exists>data. data_region_ok mem3 (allocatable_dims dims) (MP_Addr ?db 0) ?D data
            \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                  rep_val genv enc hmap mem3 elemTy v (slice (elem_offset ?E sizes idx) ?E data))"
      using reg each by blast
  qed
  have dp: "decode_ptr enc (take ?p bs) = Some (MP_Addr ?db 0)" unfolding tkp by (rule decode_ptr_encode_ptr[OF venc])
  have rb: "reach_blocks genv enc mem3 ?ty ?v bs \<subseteq> insert ?db ?B"
  proof -
    have e: "reach_blocks genv enc mem3 ?ty ?v bs
             = insert ?db (\<Union> {reach_blocks genv enc mem3 elemTy v (slice (elem_offset ?E sizes idx) ?E dbs)
                                | idx v. fmlookup elems idx = Some v})"
      using nf dp rdat by simp
    show ?thesis unfolding e using each by blast
  qed
  have B: "gblk ` fst ` set ((data, mg) # ?gs) = insert ?db ?B" by simp
  show "\<exists>mem'. runs ctx (gstate mem) (?st # ?S @ concat (map snd rs)) (gstate mem') MO_Normal
          \<and> upd_in mem mem' ({b} \<times> {off ..< off + ?N}) (gblk ` fst ` set ((data, mg) # ?gs))
          \<and> rep_in mem' ?ty ?v b off (gblk ` fst ` set ((data, mg) # ?gs))"
    unfolding B rep_in_def using run u rd rv rb by blast
qed


section \<open>The initialisation of one value\<close>

(* The block of a data buffer whose size expression has a value: it is as
   long as the value says, and zero after the allocation. *)
lemma data_block:
  assumes inl: "(data, MG_Buf e) \<in> set GL"
    and ev: "\<And>ms :: 'w MState. eval_expr enc ms e0 = Some (MV_U64 (int n))" and lt: "n < u64_max"
    and e: "e = buf_size e0"
  shows "fmlookup G data \<noteq> None"
    and "\<exists>k. n \<le> k \<and> fmlookup (MM_Blocks M0) (gblk data) = Some (replicate k (MB_Byte 0))"
proof -
  from global_at_gblk[OF inl] obtain k where k: "eval_size enc (closed_state w) e = Some k"
    and lkG: "fmlookup G data = Some (MVar_Buf (gblk data))"
    and blk: "fmlookup (MM_Blocks M0) (gblk data) = Some (replicate k (MB_Byte 0))"
    unfolding global_at_def by auto
  show "fmlookup G data \<noteq> None" using lkG by simp
  from eval_size_buf_size[OF venc ev lt] obtain k' where le: "n \<le> k'"
    and all: "\<forall>ms :: 'w MState. eval_size enc ms (buf_size e0) = Some k'" by blast
  have "k = k'" using k all[rule_format, of "closed_state w"] unfolding e by simp
  then show "\<exists>k. n \<le> k \<and> fmlookup (MM_Blocks M0) (gblk data) = Some (replicate k (MB_Byte 0))"
    using le blk by blast
qed

(* The induction over init_value. The type environment is a variable of the
   induction, equal to that of the module. *)
lemma init_value_claim_gen:
  "init_value env g ty v base s = Inr ((gs, S), s') \<Longrightarrow> env = genv \<Longrightarrow> value_has_type genv v ty
   \<Longrightarrow> size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty
   \<Longrightarrow> \<forall>bty \<in> set (buffer_types genv ty v). size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) bty
   \<Longrightarrow> base_at base b off \<Longrightarrow> inblock b (off + gsz genv enc ty)
   \<Longrightarrow> set gs \<subseteq> set GL \<Longrightarrow> b \<notin> gblk ` fst ` set gs
   \<Longrightarrow> init_claim ty v b off gs S"
proof (induction env g ty v base arbitrary: s gs S s' b off rule: init_value.induct)
  case (1 env g ty bb base)
  from 1(1) have gs: "gs = []" and S: "S = [MS_Store CTy_U8 base (ME_Int Unsigned IntBits_8 (if bb then 1 else 0))]"
    by (auto simp: cg_return_def)
  from 1(3) have ty: "ty = CoreTy_Bool" by simp
  have fits: "int_fits Unsigned IntBits_8 (if bb then 1 else 0)" by (simp add: int_fits.simps)
  show ?case unfolding gs S ty
  proof (rule claim_scalar[where mv = "MV_U8 (if bb then 1 else 0)", OF _ _ _ _ _ 1(6) 1(7)[unfolded ty]])
    show "scalar_ty CoreTy_Bool = Some CTy_U8" by simp
    show "\<And>mem. eval_expr enc (gstate mem) (ME_Int Unsigned IntBits_8 (if bb then 1 else 0)) = Some (MV_U8 (if bb then 1 else 0))"
      using fits by simp
    show "val_has_ty (MV_U8 (if bb then 1 else 0)) CTy_U8" using fits by simp
    show "\<And>mem. rep_val genv enc hmap mem CoreTy_Bool (CV_Bool bb) (encode_val enc (MV_U8 (if bb then 1 else 0)))"
      by simp
    show "\<And>mem bs. reach_blocks genv enc mem CoreTy_Bool (CV_Bool bb) bs = {}" by simp
  qed
next
  case (2 env g ty sg bt i base)
  from 2(1) have gs: "gs = []" and S: "S = [MS_Store (CTy_Int sg bt) base (ME_Int sg bt i)]"
    by (auto simp: cg_return_def)
  from 2(3) have ty: "ty = CoreTy_FiniteInt sg bt" and fits: "int_fits sg bt i" by simp_all
  show ?case unfolding gs S ty
  proof (rule claim_scalar[where mv = "MV_Int sg bt i", OF _ _ _ _ _ 2(6) 2(7)[unfolded ty]])
    show "scalar_ty (CoreTy_FiniteInt sg bt) = Some (CTy_Int sg bt)" by simp
    show "\<And>mem. eval_expr enc (gstate mem) (ME_Int sg bt i) = Some (MV_Int sg bt i)" using fits by simp
    show "val_has_ty (MV_Int sg bt i) (CTy_Int sg bt)" using fits by simp
    show "\<And>mem. rep_val genv enc hmap mem (CoreTy_FiniteInt sg bt) (CV_FiniteInt sg bt i) (encode_val enc (MV_Int sg bt i))"
      using fits by simp
    show "\<And>mem bs. reach_blocks genv enc mem (CoreTy_FiniteInt sg bt) (CV_FiniteInt sg bt i) bs = {}" by simp
  qed
next
  case (3 env g ty fvs base)
  note env = 3(3)
  obtain ftys where ty: "ty = CoreTy_Record ftys" using 3(4) by (cases ty) auto
  let ?p = "enc_ptr_size enc"
  let ?f = "\<lambda>(f, v). cg_bind (cg_lift g ''unknown field in a global value'' (map_of ftys f))
                       (\<lambda>fty. init_value env g fty v (ptr_add base (field_off env ftys f)))"
  from 3(2) obtain rs where lm: "cg_mapM ?f fvs s = Inr (rs, s')" and gs: "gs = concat (map fst rs)"
    and S: "S = concat (map snd rs)"
    unfolding init_value.simps ty by (auto simp: cg_return_def elim!: cg_bind_InrE)
  have dist: "distinct (map fst ftys)"
    and la: "list_all2 (\<lambda>(name1, fldVal) (name2, fldTy). name1 = name2 \<and> value_has_type genv fldVal fldTy) fvs ftys"
    using 3(4) unfolding ty by simp_all
  have len: "length fvs = length ftys" by (rule list_all2_lengthD[OF la])
  note lr = cg_mapM_list_all2[OF lm]
  have lenr: "length rs = length ftys" using list_all2_lengthD[OF lr] len by simp
  have closed: "type_tyvars (CoreTy_Record ftys) = {}" using value_has_type_ground[OF 3(4)] ty by simp
  have sfr: "size_fits genv ?p (\<lambda>_. 0) (CoreTy_Record ftys)" using 3(5) ty by simp
  have names: "distinct (map fst gs)" using init_value_names[OF 3(2) 3(4)[folded env]] by blast
  have el: "fst (fvs ! i) = fst (ftys ! i)
            \<and> init_claim (snd (ftys ! i)) (snd (fvs ! i)) b
                (off + field_offset genv ?p (\<lambda>_. 0) ftys (fst (ftys ! i))) (fst (rs ! i)) (snd (rs ! i))"
    if i: "i < length ftys" for i
  proof -
    obtain f v where fv: "fvs ! i = (f, v)" by (cases "fvs ! i")
    obtain f' fty where ft: "ftys ! i = (f', fty)" by (cases "ftys ! i")
    have iv': "i < length fvs" using i len by simp
    from list_all2_nthD[OF la iv'] have ff: "f' = f" and vt: "value_has_type genv v fty" unfolding fv ft by simp_all
    have x: "(f, v) \<in> set fvs" using nth_mem[OF iv'] fv by simp
    have "(f, fty) \<in> set ftys" using nth_mem[OF i] ft ff by simp
    then have mo: "map_of ftys f = Some fty" using dist by simp
    from list_all2_nthD[OF lr iv'] obtain s1 s2 where fx: "?f (f, v) s1 = Inr (rs ! i, s2)" unfolding fv by blast
    then have fx': "cg_bind (cg_lift g ''unknown field in a global value'' (map_of ftys f))
                 (\<lambda>fty. init_value env g fty v (ptr_add base (field_off env ftys f))) s1 = Inr (rs ! i, s2)"
      by simp
    from fx' obtain fty' s1' where cl: "cg_lift g ''unknown field in a global value'' (map_of ftys f) s1 = Inr (fty', s1')"
      and iv: "init_value env g fty' v (ptr_add base (field_off env ftys f)) s1' = Inr (rs ! i, s2)"
      by (rule cg_bind_InrE)
    have fty': "fty' = fty" using cl mo by (simp add: cg_lift_Inr)
    obtain gs' S' where r: "rs ! i = (gs', S')" by (cases "rs ! i")
    have sff: "size_fits genv ?p (\<lambda>_. 0) fty"
      using tsz_fits_Record_fld[OF sfr[unfolded size_fits_def] map_of_SomeD[OF mo]] unfolding size_fits_def by simp
    have bt: "\<forall>bty \<in> set (buffer_types genv fty v). size_fits genv ?p (\<lambda>_. 0) bty"
      using 3(6)[unfolded ty] buffer_types_field[OF x mo, of genv] by blast
    let ?o = "field_offset genv ?p (\<lambda>_. 0) ftys f"
    have fb: "?o + gsz genv enc fty \<le> gsz genv enc (CoreTy_Record ftys)" by (rule field_offset_bound[OF mo])
    have ev: "\<And>ms :: 'w MState. eval_expr enc ms (field_off env ftys f) = Some (MV_U64 (int ?o))"
      unfolding field_off_def env by (rule field_offset_expr_eval[OF venc sfr tv_eval_ground[OF closed]])
    have ibf: "inblock b (off + ?o + gsz genv enc fty)" by (rule inblock_mono[OF 3(8)[unfolded ty]]) (use fb in simp)
    have ibo: "inblock b (off + ?o)" by (rule inblock_mono[OF ibf]) simp
    have baf: "base_at (ptr_add base (field_off env ftys f)) b (off + ?o)" by (rule base_at_ptr_add[OF 3(7) ev ibo])
    have rin: "rs ! i \<in> set rs" using i lenr by simp
    have sub: "set gs' \<subseteq> set gs" unfolding gs using rin r by (auto intro!: bexI[of _ "rs ! i"])
    have gsub: "set gs' \<subseteq> set GL" using sub 3(9) by blast
    have nb': "b \<notin> gblk ` fst ` set gs'" using 3(10) sub by blast
    have ic: "init_claim fty v b (off + ?o) gs' S'"
      by (rule 3(1)[OF ty x refl cl[unfolded fty'] iv[unfolded fty' r] env vt sff bt baf ibf gsub nb'])
    show ?thesis unfolding fv ft r using ic ff by simp
  qed
  show ?case unfolding ty gs S
  proof (rule claim_record[OF dist len lenr _ names[unfolded gs] 3(9)[unfolded gs] 3(10)[unfolded gs] 3(8)[unfolded ty]])
    fix i assume "i < length ftys"
    then show "fst (fvs ! i) = fst (ftys ! i)
            \<and> init_claim (snd (ftys ! i)) (snd (fvs ! i)) b
                (off + field_offset genv ?p (\<lambda>_. 0) ftys (fst (ftys ! i))) (fst (rs ! i)) (snd (rs ! i))"
      by (rule el)
  qed
next
  case (4 env g ty c p base)
  note env = 4(3)
  obtain dtName args where ty: "ty = CoreTy_Datatype dtName args" using 4(4) by (cases ty) auto
  obtain tyvars payloadTy where lk: "fmlookup (TE_DataCtors genv) c = Some (dtName, tyvars, payloadTy)"
    and len: "length tyvars = length args"
    and vt: "value_has_type genv p (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)"
    using 4(4) unfolding ty by (auto split: option.splits)
  let ?pty = "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
  let ?ts = "tag_size genv dtName"
  have lke: "fmlookup (TE_DataCtors env) c = Some (dtName, tyvars, payloadTy)" using lk env by simp
  from 4(2) have chk: "size_fits env 0 (\<lambda>_. 0) ?pty"
    unfolding init_value.simps ty lke by (auto simp: cg_fail_def split: if_splits)
  from 4(2) obtain S' where iv: "init_value env g ?pty p (ptr_add base (tag_off env dtName)) s = Inr ((gs, S'), s')"
    and S: "S = MS_Store (tag_ty env dtName) base (tag_lit env dtName c) # S'"
    unfolding init_value.simps ty lke using chk by (auto simp: cg_return_def elim!: cg_bind_InrE)
  have cin: "c \<in> set (dt_ctors genv dtName)" by (rule ctor_in_dt_ctors[OF genv_wf lk])
  have inside: "?ts + gsz genv enc ?pty \<le> gsz genv enc (CoreTy_Datatype dtName args)"
    by (rule payload_inside[OF genv_acyclic genv_tables_ok cin lk len])
  have sfp: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ?pty"
    by (rule size_fits_payload[OF genv_acyclic genv_tables_ok 4(5)[unfolded ty] cin lk len])
  have bt: "\<forall>bty \<in> set (buffer_types genv ?pty p). size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) bty"
    using 4(6) unfolding ty buffer_types_payload[OF lk] .
  have ibp: "inblock b (off + ?ts + gsz genv enc ?pty)" by (rule inblock_mono[OF 4(8)[unfolded ty]]) (use inside in simp)
  have ibt: "inblock b (off + ?ts)" by (rule inblock_mono[OF ibp]) simp
  have tlt: "?ts < u64_max" using inside size_fits_lt[OF 4(5)[unfolded ty]] by simp
  have tev: "\<And>ms :: 'w MState. eval_expr enc ms (tag_off env dtName) = Some (MV_U64 (int ?ts))"
    unfolding tag_off_def env by (rule eval_u64_lit_Some[OF tlt])
  have bap: "base_at (ptr_add base (tag_off env dtName)) b (off + ?ts)" by (rule base_at_ptr_add[OF 4(7) tev ibt])
  have pc: "init_claim ?pty p b (off + ?ts) gs S'"
    by (rule 4(1)[OF ty lke refl refl _ iv env vt sfp bt bap ibp 4(9) 4(10)]) (use chk in simp)
  show ?case unfolding S ty env by (rule claim_variant[OF lk len pc 4(7) 4(8)[unfolded ty] 4(10)])
next
  case (5 env g ty al sizes elems base)
  note env = 5(3)
  obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" using 5(4) by (cases ty) auto
  have closed: "type_tyvars elemTy = {}" and vts: "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow> value_has_type genv v elemTy"
    and fms: "fmap_matches_sizes sizes elems" and smd: "sizes_match_dims sizes dims"
    using 5(4) unfolding ty by auto
  let ?p = "enc_ptr_size enc"
  let ?E = "gsz genv enc elemTy"
  let ?esz = "size_of env elemTy"
  let ?ns = "map (\<lambda>n. u64_lit (nat n)) sizes"
  let ?off = "\<lambda>idx. elem_offset_expr ?esz ?ns (map (\<lambda>i. u64_lit (nat i)) idx)"
  let ?ef = "\<lambda>data idx. (case fmlookup elems idx of
                 Some v \<Rightarrow> init_value env g elemTy v (ptr_add data (?off idx))
               | None \<Rightarrow> cg_fail (CGE_Internal g ''missing array element in a global value''))"
  let ?initElems = "\<lambda>data. cg_mapM (?ef data) (all_indices sizes)"
  let ?dimStores = "map (\<lambda>k. MS_Store CTy_U64 (ptr_add base (dim_off k)) (u64_lit (nat (sizes ! k)))) [0..<length sizes]"
  let ?chk = "size_fits env 0 (\<lambda>_. 0) elemTy \<and> sizes_count sizes < u64_max
              \<and> type_size env 0 (\<lambda>_. 0) elemTy * sizes_count sizes < u64_max"
  have unf: "init_value env g ty (CV_Array al sizes elems) base =
      (if dims_all_fixed dims then cg_bind (?initElems base) (\<lambda>rs. cg_return (concat (map fst rs), concat (map snd rs)))
       else if \<not> ?chk then cg_fail (CGE_Internal g ''global array value too large'')
       else if allocatable_dims dims \<and> sizes_count sizes \<noteq> 0 then cg_fail (CGE_GlobalAllocated g)
       else if sizes_count sizes = 0 then cg_return ([], ?dimStores)
       else cg_bind (fresh_name g (g @ [dollar] @ ''data'')) (\<lambda>data.
            cg_bind (?initElems (ME_AddrOf data)) (\<lambda>rs.
            cg_return ((data, MG_Buf (buf_size (e_mul ?esz (u64_lit (sizes_count sizes))))) # concat (map fst rs),
                       MS_Store CTy_CharPtr base (ME_AddrOf data) # ?dimStores @ concat (map snd rs)))))"
    unfolding init_value.simps ty by (simp only: Let_def CoreType.case)
  have names: "distinct (map fst gs)" using init_value_names[OF 5(2) 5(4)[folded env]] by blast
  have sv: "sizes_valid sizes" using fms unfolding fmap_matches_sizes_def by simp
  (* the elements, in a block bb from oo *)
  have elems: "length rs = length (all_indices sizes)
       \<and> (\<forall>k < length (all_indices sizes).
             init_claim elemTy (the (fmlookup elems (all_indices sizes ! k))) bb
               (oo + elem_offset ?E sizes (all_indices sizes ! k)) (fst (rs ! k)) (snd (rs ! k)))"
    if ie: "?initElems data s1 = Inr (rs, s2)" and bad: "base_at data bb oo"
      and ibd: "inblock bb (oo + ?E * sizes_count sizes)"
      and cnt: "sizes_count sizes < u64_max" and prod: "?E * sizes_count sizes < u64_max"
      and sfe: "size_fits genv ?p (\<lambda>_. 0) elemTy"
      and sub: "set (concat (map fst rs)) \<subseteq> set GL" and nbb: "bb \<notin> gblk ` fst ` set (concat (map fst rs))"
    for data rs s1 s2 bb oo
  proof -
    note lr = cg_mapM_list_all2[OF ie]
    have lenr: "length rs = length (all_indices sizes)" using list_all2_lengthD[OF lr] by simp
    have one: "init_claim elemTy (the (fmlookup elems (all_indices sizes ! k))) bb
               (oo + elem_offset ?E sizes (all_indices sizes ! k)) (fst (rs ! k)) (snd (rs ! k))"
      if k: "k < length (all_indices sizes)" for k
    proof -
      define idx where "idx = all_indices sizes ! k"
      have idx: "idx \<in> set (all_indices sizes)" unfolding idx_def by (rule nth_mem[OF k])
      have inb: "index_in_bounds sizes idx" using idx in_all_indices_iff by blast
      obtain v where lk: "fmlookup elems idx = Some v" using fmap_matches_sizes_lookup[OF fms idx] by blast
      from list_all2_nthD[OF lr k] obtain s3 s4 where fr: "?ef data idx s3 = Inr (rs ! k, s4)"
        unfolding idx_def by blast
      have iv: "init_value env g elemTy v (ptr_add data (?off idx)) s3 = Inr (rs ! k, s4)" using fr lk by simp
      obtain gs' S' where r: "rs ! k = (gs', S')" by (cases "rs ! k")
      have bt: "\<forall>bty \<in> set (buffer_types genv elemTy v). size_fits genv ?p (\<lambda>_. 0) bty"
        using 5(6)[unfolded ty] buffer_types_elem[OF lk, of genv elemTy dims al sizes] by blast
      have evs: "eval_expr enc ms ?esz = Some (MV_U64 (int ?E))" for ms :: "'w MState"
        unfolding env by (rule size_of_closed_eval[OF closed sfe])
      have evn: "list_all2 (\<lambda>e n. eval_expr enc ms e = Some (MV_U64 n)) ?ns sizes" for ms :: "'w MState"
      proof -
        have "\<forall>n \<in> set sizes. eval_expr enc ms (u64_lit (nat n)) = Some (MV_U64 n)"
        proof
          fix n assume "n \<in> set sizes"
          note range = sizes_valid_range[OF sv this]
          show "eval_expr enc ms (u64_lit (nat n)) = Some (MV_U64 n)"
            by (rule eval_int_lit[OF range[THEN conjunct1] range[THEN conjunct2]])
        qed
        then show ?thesis unfolding list.rel_map list_all2_same .
      qed
      have evi: "list_all2 (\<lambda>e i. eval_expr enc ms e = Some (MV_U64 i)) (map (\<lambda>i. u64_lit (nat i)) idx) idx"
        for ms :: "'w MState"
      proof -
        have "\<forall>i \<in> set idx. eval_expr enc ms (u64_lit (nat i)) = Some (MV_U64 i)"
        proof
          fix i assume "i \<in> set idx"
          then obtain j where j: "j < length idx" and e: "idx ! j = i" by (auto simp: in_set_conv_nth)
          have jl: "j < length sizes" using j inb unfolding index_in_bounds_def by simp
          have lo: "0 \<le> i" and hi: "i < sizes ! j" using inb jl e unfolding index_in_bounds_def by auto
          note range = sizes_valid_range[OF sv nth_mem[OF jl]]
          have hi': "i < int u64_max" using hi range by linarith
          show "eval_expr enc ms (u64_lit (nat i)) = Some (MV_U64 i)" by (rule eval_int_lit[OF lo hi'])
        qed
        then show ?thesis unfolding list.rel_map list_all2_same .
      qed
      have off: "eval_expr enc ms (?off idx) = Some (MV_U64 (int (elem_offset ?E sizes idx)))" for ms :: "'w MState"
        by (rule elem_offset_expr_eval[OF evs evn evi inb cnt prod])
      have eb: "elem_offset ?E sizes idx + ?E \<le> ?E * sizes_count sizes" by (rule elem_offset_bound[OF inb])
      have ibe: "inblock bb (oo + elem_offset ?E sizes idx + ?E)" by (rule inblock_mono[OF ibd]) (use eb in simp)
      have ibo: "inblock bb (oo + elem_offset ?E sizes idx)" by (rule inblock_mono[OF ibe]) simp
      have bae: "base_at (ptr_add data (?off idx)) bb (oo + elem_offset ?E sizes idx)"
        by (rule base_at_ptr_add[OF bad off ibo])
      have rin: "rs ! k \<in> set rs" using k lenr by simp
      have sub': "set gs' \<subseteq> set (concat (map fst rs))" using rin r by (auto intro!: bexI[of _ "rs ! k"])
      have gsub: "set gs' \<subseteq> set GL" using sub sub' by blast
      have nb': "bb \<notin> gblk ` fst ` set gs'" using nbb sub' by blast
      have "init_claim elemTy v bb (oo + elem_offset ?E sizes idx) gs' S'"
        by (rule 5(1)[OF ty refl refl idx lk iv[unfolded r] env vts[OF lk] sfe bt bae ibe gsub nb'])
      then show ?thesis unfolding idx_def[symmetric] using lk r by simp
    qed
    show ?thesis using lenr one by blast
  qed
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    from 5(2)[unfolded unf] obtain rs where ie: "?initElems base s = Inr (rs, s')" and gs: "gs = concat (map fst rs)"
      and S: "S = concat (map snd rs)"
      using True by (auto simp: cg_return_def elim!: cg_bind_InrE)
    have sizes: "sizes = dims_sizes dims" by (rule sizes_match_dims_fixed[OF smd True])
    have cnt_eq: "dims_count dims = sizes_count sizes" unfolding sizes by simp
    have N: "gsz genv enc (CoreTy_Array elemTy dims) = ?E * sizes_count sizes" using True cnt_eq by simp
    have cnt: "sizes_count sizes < u64_max" and prod: "?E * sizes_count sizes < u64_max"
      and sfe: "size_fits genv ?p (\<lambda>_. 0) elemTy"
      using 5(5)[unfolded ty] True unfolding size_fits_def type_size_def cnt_eq[symmetric] by simp_all
    note e = elems[OF ie 5(7) 5(8)[unfolded ty N] cnt prod sfe 5(9)[unfolded gs] 5(10)[unfolded gs]]
    show ?thesis unfolding ty gs S
      by (rule claim_fixed_array[OF True smd fms e[THEN conjunct1] e[THEN conjunct2] names[unfolded gs]
                                    5(9)[unfolded gs] 5(10)[unfolded gs] 5(8)[unfolded ty]])
  next
    case False
    have chk: "?chk" using 5(2)[unfolded unf] False by (auto simp: cg_fail_def split: if_splits)
    have lt: "gsz genv enc (CoreTy_Array elemTy dims) < u64_max" by (rule size_fits_lt[OF 5(5)[unfolded ty]])
    show ?thesis
    proof (cases "sizes_count sizes = 0")
      case True
      have gs: "gs = []" and S: "S = ?dimStores" using 5(2)[unfolded unf] False chk True by (auto simp: cg_return_def)
      show ?thesis unfolding ty gs S
        by (rule claim_desc_empty[OF False smd fms True lt 5(7) 5(8)[unfolded ty]])
    next
      case nz: False
      have na: "\<not> allocatable_dims dims"
        using 5(2)[unfolded unf] False chk nz by (auto simp: cg_fail_def split: if_splits)
      let ?buf = "MG_Buf (buf_size (e_mul ?esz (u64_lit (sizes_count sizes))))"
      from 5(2)[unfolded unf] obtain data st1 rs where fr: "fresh_name g (g @ [dollar] @ ''data'') s = Inr (data, st1)"
        and ie: "?initElems (ME_AddrOf data) st1 = Inr (rs, s')"
        and gs: "gs = (data, ?buf) # concat (map fst rs)"
        and S: "S = MS_Store CTy_CharPtr base (ME_AddrOf data) # ?dimStores @ concat (map snd rs)"
        using False chk nz na by (auto simp: cg_return_def elim!: cg_bind_InrE)
      have "size_fits genv ?p (\<lambda>_. 0) (CoreTy_Array elemTy (map CoreDim_Fixed sizes))"
        using 5(6)[unfolded ty] buffer_types_array[OF False, of elemTy sizes genv al elems] by blast
      then have cnt: "sizes_count sizes < u64_max" and prod: "?E * sizes_count sizes < u64_max"
        and sfe: "size_fits genv ?p (\<lambda>_. 0) elemTy"
        unfolding size_fits_fixed_of_sizes by blast+
      have evs: "eval_expr enc ms ?esz = Some (MV_U64 (int ?E))" for ms :: "'w MState"
        unfolding env by (rule size_of_closed_eval[OF closed sfe])
      have evc: "eval_expr enc ms (u64_lit (sizes_count sizes)) = Some (MV_U64 (int (sizes_count sizes)))"
        for ms :: "'w MState" by (rule eval_u64_lit_Some[OF cnt])
      have evm: "\<And>ms :: 'w MState. eval_expr enc ms (e_mul ?esz (u64_lit (sizes_count sizes)))
                 = Some (MV_U64 (int (?E * sizes_count sizes)))"
        by (rule eval_e_mul[OF evs evc prod])
      have inl: "(data, ?buf) \<in> set GL" using 5(9) unfolding gs by simp
      note db = data_block[OF inl evm prod refl]
      have bad: "base_at (ME_AddrOf data) (gblk data) 0" by (rule base_at_AddrOf[OF db(1)])
      have ibd: "inblock (gblk data) (0 + ?E * sizes_count sizes)" using db(2) unfolding inblock_def by auto
      have sub: "set (concat (map fst rs)) \<subseteq> set GL" using 5(9) unfolding gs by simp
      have nbb: "gblk data \<notin> gblk ` fst ` set (concat (map fst rs))"
      proof
        assume "gblk data \<in> gblk ` fst ` set (concat (map fst rs))"
        then obtain n where n: "n \<in> fst ` set (concat (map fst rs))" and e: "gblk data = gblk n" by blast
        have dGL: "data \<in> fst ` set GL" using inl by force
        have nGL: "n \<in> fst ` set GL" using n sub by auto
        have "data = n" by (rule inj_onD[OF gblk_inj e dGL nGL])
        then show False using names n unfolding gs by auto
      qed
      note e = elems[OF ie bad ibd cnt prod sfe sub nbb]
      show ?thesis unfolding ty gs S
        by (rule claim_desc_data[OF False na smd fms nz cnt prod lt db(1) db(2) e[THEN conjunct1] e[THEN conjunct2]
                                    names[unfolded gs] 5(9)[unfolded gs] 5(10)[unfolded gs] 5(7) 5(8)[unfolded ty]])
    qed
  qed
next
  case (8 env g ty n l h base)
  from 8(1) have h: "h = 0" and gs: "gs = []" and S: "S = []"
    by (auto simp: cg_return_def cg_fail_def split: if_splits)
  from 8(3) have ty: "ty = CoreTy_Extern n l" by simp
  show ?case unfolding gs S ty h by (rule claim_extern)
qed (simp_all add: cg_fail_def)

(* The statements that init_value makes for a value initialise it
   (init_claim): for a value typed at a closed type that fits, the types
   of whose data buffers fit, a base that denotes an address with the
   bytes of the type inside its block, and data buffers that are globals
   of the program, none of them the block of the base. *)
lemma init_value_claim:
  "init_value genv g ty v base s = Inr ((gs, S), s') \<Longrightarrow> value_has_type genv v ty
   \<Longrightarrow> size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty
   \<Longrightarrow> \<forall>bty \<in> set (buffer_types genv ty v). size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) bty
   \<Longrightarrow> base_at base b off \<Longrightarrow> inblock b (off + gsz genv enc ty)
   \<Longrightarrow> set gs \<subseteq> set GL \<Longrightarrow> b \<notin> gblk ` fst ` set gs
   \<Longrightarrow> init_claim ty v b off gs S"
  by (rule init_value_claim_gen[OF _ refl])

end

end
