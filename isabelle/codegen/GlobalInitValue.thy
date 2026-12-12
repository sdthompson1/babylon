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


section \<open>The initialisation of one value\<close>

(* The statements that init_value makes for a value initialise it
   (init_claim): for a value typed at a closed type that fits, the types
   of whose data buffers fit, a base that denotes an address with the
   bytes of the type inside its block, and data buffers that are globals
   of the program, none of them the block of the base. By the induction
   rule of init_value. *)
lemma init_value_claim:
  "init_value genv g ty v base s = Inr ((gs, S), s') \<Longrightarrow> value_has_type genv v ty
   \<Longrightarrow> size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty
   \<Longrightarrow> \<forall>bty \<in> set (buffer_types genv ty v). size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) bty
   \<Longrightarrow> base_at base b off \<Longrightarrow> inblock b (off + gsz genv enc ty)
   \<Longrightarrow> set gs \<subseteq> set GL \<Longrightarrow> b \<notin> gblk ` fst ` set gs
   \<Longrightarrow> init_claim ty v b off gs S"
  sorry

end

end
