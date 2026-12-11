theory GlobalInit
  imports SimAll
begin

(* ========================================================================== *)
(* Stage 6e: global initialisation                                            *)
(* (minic/DESIGN.md, sections 3.7 and 12.6)                                   *)
(* ========================================================================== *)

(* run_program allocates the globals of the generated program, zero-filled,
   and calls the generated main, whose body starts with the statements that
   lower_globals made: the stores of the value of every global constant.
   This theory proves that the allocation succeeds and that those statements
   run, without undefined behaviour, to a state in which every global of
   the module is represented at its type in its own block (global_init, the
   last theorem). It is the "stores establish the representation" lemma of
   DESIGN.md section 3.7. *)

section \<open>Lists\<close>

(* A monadic map gives one result for each element. *)
lemma cg_mapM_list_all2:
  "cg_mapM f xs st = Inr (ys, st') \<Longrightarrow> list_all2 (\<lambda>x y. \<exists>s1 s2. f x s1 = Inr (y, s2)) xs ys"
proof (induction xs arbitrary: st ys)
  case Nil
  then show ?case by (simp add: cg_return_def)
next
  case (Cons x xs)
  from Cons.prems obtain y st1 ys' where fx: "f x st = Inr (y, st1)" and rest: "cg_mapM f xs st1 = Inr (ys', st')"
    and ys: "ys = y # ys'"
    by (auto simp: cg_return_def elim!: cg_bind_InrE)
  show ?case unfolding ys using fx Cons.IH[OF rest] by auto
qed

lemma distinct_concat_tl: "distinct (concat xss) \<Longrightarrow> distinct (concat (map tl xss))"
proof (induction xss)
  case Nil
  show ?case by simp
next
  case (Cons xs xss)
  have a: "set (tl xs) \<subseteq> set xs" by (cases xs) auto
  have t: "x \<in> set ys" if "x \<in> set (tl ys)" for x :: 'a and ys using that by (cases ys) auto
  have b: "set (concat (map tl xss)) \<subseteq> set (concat xss)"
  proof
    fix x assume "x \<in> set (concat (map tl xss))"
    then obtain ys where "ys \<in> set xss" and "x \<in> set (tl ys)" by auto
    then show "x \<in> set (concat xss)" using t by auto
  qed
  from Cons show ?case using a b by (auto simp: distinct_tl)
qed

(* In a concatenation without repetition, the head of a part is not in the
   tail of a part. *)
lemma distinct_concat_hd_tl:
  assumes "distinct (concat xss)" and "xs \<in> set xss" and "ys \<in> set xss" and "xs \<noteq> []"
  shows "hd xs \<notin> set (tl ys)"
proof (cases "xs = ys")
  case True
  have "distinct ys" using assms(1,3) by (simp add: distinct_concat_iff)
  then show ?thesis using assms(4) unfolding True by (cases ys) auto
next
  case False
  have "set xs \<inter> set ys = {}" using assms(1,2,3) False by (simp add: distinct_concat_iff)
  moreover have "hd xs \<in> set xs" using assms(4) by simp
  moreover have "set (tl ys) \<subseteq> set ys" by (cases ys) auto
  ultimately show ?thesis by blast
qed


section \<open>The data buffers of a global value\<close>

(* The size of a buffer declaration: not zero, at least the size, the same
   in every state when the size is. *)
lemma eval_size_buf_size:
  assumes ve: "valid_encoding enc"
    and ev: "\<And>ms :: 'w MState. eval_expr enc ms e = Some (MV_U64 (int n))" and lt: "n < u64_max"
  shows "\<exists>k. k \<noteq> 0 \<and> n \<le> k \<and> (\<forall>ms :: 'w MState. eval_size enc ms (buf_size e) = Some k)"
proof (cases "expr_positive e")
  case True
  have pos: "0 < int n" by (rule expr_positive_eval[OF ve True ev[of undefined]])
  have "eval_size enc ms (buf_size e) = Some n" for ms :: "'w MState"
    unfolding buf_size_def if_P[OF True] eval_size_def eval_int_def ev by simp
  then show ?thesis using pos by auto
next
  case False
  have "eval_size enc ms (buf_size e) = Some (max 1 n)" for ms :: "'w MState"
  proof -
    have one: "eval_expr enc ms (u64_lit 1) = Some (MV_U64 (int 1))"
      by (rule eval_u64_lit_Some) (simp add: u64_max_def)
    have evm: "eval_expr enc ms (e_max (u64_lit 1) e) = Some (MV_U64 (int (max 1 n)))"
      by (rule eval_e_max[OF one ev _ lt]) (simp add: u64_max_def)
    show ?thesis unfolding buf_size_def if_not_P[OF False] eval_size_def eval_int_def evm by simp
  qed
  then show ?thesis by (intro exI[of _ "max 1 n"]) auto
qed

(* The data buffers of a global value: each is a buffer whose size
   expression has a value that is not zero, the same in every state. The
   check of init_value at the pointer-size bound is what makes the product
   of the element size and the element count fit at the pointer size of
   the encoding. *)
lemma init_value_bufs_gen:
  fixes enc :: MEncoding
  assumes ve: "valid_encoding enc"
  shows "init_value env P g ty v base st = Inr ((gs, S), st') \<Longrightarrow> value_has_type env v ty
   \<Longrightarrow> enc_ptr_size enc \<le> P
   \<Longrightarrow> \<forall>(n, mg) \<in> set gs. \<exists>e k. mg = MG_Buf e \<and> k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)"
proof (induction env P g ty v base arbitrary: st gs S st' rule: init_value.induct)
  case (3 env P g ty fvs base)
  obtain fldTys where ty: "ty = CoreTy_Record fldTys" using 3(3) by (cases ty) auto
  let ?f = "\<lambda>(f, v). cg_bind (cg_lift g ''unknown field in a global value'' (map_of fldTys f))
                       (\<lambda>fty. init_value env P g fty v (ptr_add base (field_off env fldTys f)))"
  from 3(2) obtain rs where lm: "cg_mapM ?f fvs st = Inr (rs, st')" and gs: "gs = concat (map fst rs)"
    unfolding init_value.simps ty by (auto simp: cg_return_def elim!: cg_bind_InrE)
  have "\<forall>r \<in> set rs. \<forall>(n, mg) \<in> set (fst r). \<exists>e k. mg = MG_Buf e \<and> k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)"
  proof (rule cg_mapM_all[OF lm])
    fix x r st1 st2
    assume x: "x \<in> set fvs" and fx: "?f x st1 = Inr (r, st2)"
    obtain f v where xfv: "x = (f, v)" by (cases x)
    obtain fty where mo: "map_of fldTys f = Some fty" and vt: "value_has_type env v fty"
      using value_has_type_Record[OF 3(3)[unfolded ty] x[unfolded xfv]] by blast
    have fx': "cg_bind (cg_lift g ''unknown field in a global value'' (map_of fldTys f))
                 (\<lambda>fty. init_value env P g fty v (ptr_add base (field_off env fldTys f))) st1 = Inr (r, st2)"
      using fx unfolding xfv by simp
    from fx' obtain fty' st1' where cl: "cg_lift g ''unknown field in a global value'' (map_of fldTys f) st1 = Inr (fty', st1')"
      and iv: "init_value env P g fty' v (ptr_add base (field_off env fldTys f)) st1' = Inr (r, st2)"
      by (rule cg_bind_InrE)
    have fty': "fty' = fty" and st1': "st1' = st1" using cl mo by (simp_all add: cg_lift_Inr)
    obtain gs' S' where r: "r = (gs', S')" by (cases r)
    show "\<forall>(n, mg) \<in> set (fst r). \<exists>e k. mg = MG_Buf e \<and> k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)"
      using 3(1)[OF ty x xfv[symmetric] cl iv[unfolded st1' r] vt[folded fty'] 3(4)] unfolding r by simp
  qed
  then show ?case unfolding gs by auto
next
  case (4 env P g ty c p base)
  obtain dtName args where ty: "ty = CoreTy_Datatype dtName args" using 4(3) by (cases ty) auto
  obtain tyvars payloadTy where lk: "fmlookup (TE_DataCtors env) c = Some (dtName, tyvars, payloadTy)"
    and vt: "value_has_type env p (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)"
    using 4(3) unfolding ty by (auto split: option.splits)
  let ?pty = "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
  from 4(2) have chk: "size_fits env 0 (\<lambda>_. 0) ?pty"
    unfolding init_value.simps ty lk by (auto simp: cg_fail_def split: if_splits)
  from 4(2) obtain S' where iv: "init_value env P g ?pty p (ptr_add base (tag_off env dtName)) st = Inr ((gs, S'), st')"
    unfolding init_value.simps ty lk using chk by (auto simp: cg_return_def elim!: cg_bind_InrE)
  show ?case by (rule 4(1)[OF ty lk refl refl _ iv vt 4(4)]) (use chk in simp)
next
  case (5 env P g ty al sizes elems base)
  obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" using 5(3) by (cases ty) auto
  have closed: "type_tyvars elemTy = {}" and vts: "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow> value_has_type env v elemTy"
    and fms: "fmap_matches_sizes sizes elems"
    using 5(3) unfolding ty by auto
  let ?esz = "size_of env elemTy"
  let ?ns = "map (\<lambda>n. u64_lit (nat n)) sizes"
  let ?off = "\<lambda>idx. elem_offset_expr ?esz ?ns (map (\<lambda>i. u64_lit (nat i)) idx)"
  let ?ef = "\<lambda>data idx. (case fmlookup elems idx of
                 Some v \<Rightarrow> init_value env P g elemTy v (ptr_add data (?off idx))
               | None \<Rightarrow> cg_fail (CGE_Internal g ''missing array element in a global value''))"
  let ?initElems = "\<lambda>data. cg_mapM (?ef data) (all_indices sizes)"
  let ?dimStores = "map (\<lambda>k. MS_Store CTy_U64 (ptr_add base (dim_off k)) (u64_lit (nat (sizes ! k)))) [0..<length sizes]"
  let ?chk = "size_fits env 0 (\<lambda>_. 0) elemTy \<and> sizes_count sizes < u64_max
              \<and> type_size env 0 (\<lambda>_. 0) elemTy * sizes_count sizes < u64_max"
  let ?Q = "\<lambda>(n :: string, mg). \<exists>e k. mg = MG_Buf e \<and> k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)"
  have unf: "init_value env P g ty (CV_Array al sizes elems) base =
      (if dims_all_fixed dims then cg_bind (?initElems base) (\<lambda>rs. cg_return (concat (map fst rs), concat (map snd rs)))
       else if \<not> ?chk then cg_fail (CGE_Internal g ''global array value too large'')
       else if allocatable_dims dims \<and> sizes_count sizes \<noteq> 0 then cg_fail (CGE_GlobalAllocated g)
       else if sizes_count sizes = 0 then cg_return ([], ?dimStores)
       else if \<not> (size_fits env P (\<lambda>_. 0) elemTy \<and> type_size env P (\<lambda>_. 0) elemTy * sizes_count sizes < u64_max)
            then cg_fail (CGE_GlobalTooLarge g)
       else cg_bind (fresh_name g (g @ [dollar] @ ''data'')) (\<lambda>data.
            cg_bind (?initElems (ME_AddrOf data)) (\<lambda>rs.
            cg_return ((data, MG_Buf (buf_size (e_mul ?esz (u64_lit (sizes_count sizes))))) # concat (map fst rs),
                       MS_Store CTy_CharPtr base (ME_AddrOf data) # ?dimStores @ concat (map snd rs)))))"
    unfolding init_value.simps ty by (simp only: Let_def CoreType.case)
  have elems: "\<And>data rs st1 st2. ?initElems data st1 = Inr (rs, st2) \<Longrightarrow> \<forall>r \<in> set rs. \<forall>x \<in> set (fst r). ?Q x"
  proof -
    fix data rs st1 st2
    assume ie: "?initElems data st1 = Inr (rs, st2)"
    show "\<forall>r \<in> set rs. \<forall>x \<in> set (fst r). ?Q x"
    proof (rule cg_mapM_all[OF ie])
      fix idx r st3 st4
      assume idx: "idx \<in> set (all_indices sizes)" and fr: "?ef data idx st3 = Inr (r, st4)"
      obtain v where lk: "fmlookup elems idx = Some v" using fmap_matches_sizes_lookup[OF fms idx] by blast
      have iv: "init_value env P g elemTy v (ptr_add data (?off idx)) st3 = Inr (r, st4)" using fr lk by simp
      obtain gs' S' where r: "r = (gs', S')" by (cases r)
      show "\<forall>x \<in> set (fst r). ?Q x"
        using 5(1)[OF ty refl refl idx lk iv[unfolded r] vts[OF lk] 5(4)] unfolding r by simp
    qed
  qed
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    from 5(2)[unfolded unf] obtain rs where ie: "?initElems base st = Inr (rs, st')" and gs: "gs = concat (map fst rs)"
      using True by (auto simp: cg_return_def elim!: cg_bind_InrE)
    show ?thesis unfolding gs using elems[OF ie] by auto
  next
    case False
    have chk: "?chk" using 5(2)[unfolded unf] False by (auto simp: cg_fail_def split: if_splits)
    show ?thesis
    proof (cases "sizes_count sizes = 0")
      case True
      have "gs = []" using 5(2)[unfolded unf] False chk True by (auto simp: cg_return_def)
      then show ?thesis by simp
    next
      case nz: False
      have na: "\<not> allocatable_dims dims" using 5(2)[unfolded unf] False chk nz by (auto simp: cg_fail_def split: if_splits)
      have pc: "size_fits env P (\<lambda>_. 0) elemTy \<and> type_size env P (\<lambda>_. 0) elemTy * sizes_count sizes < u64_max"
        using 5(2)[unfolded unf] False chk nz na by (auto simp: cg_fail_def split: if_splits)
      from 5(2)[unfolded unf] obtain data st1 rs where fr: "fresh_name g (g @ [dollar] @ ''data'') st = Inr (data, st1)"
        and ie: "?initElems (ME_AddrOf data) st1 = Inr (rs, st')"
        and gs: "gs = (data, MG_Buf (buf_size (e_mul ?esz (u64_lit (sizes_count sizes))))) # concat (map fst rs)"
        using False chk nz na pc by (auto simp: cg_return_def elim!: cg_bind_InrE)
      (* the data buffer *)
      have sf: "size_fits env (enc_ptr_size enc) (\<lambda>_. 0) elemTy"
        by (rule size_fits_anti_mono[where sz' = "\<lambda>_. 0", OF _ 5(4)]) (use pc in simp_all)
      have le: "type_size env (enc_ptr_size enc) (\<lambda>_. 0) elemTy \<le> type_size env P (\<lambda>_. 0) elemTy"
        by (rule type_size_mono[OF _ 5(4)]) simp
      have bound: "type_size env (enc_ptr_size enc) (\<lambda>_. 0) elemTy * sizes_count sizes < u64_max"
        using pc mult_le_mono1[OF le, of "sizes_count sizes"] by linarith
      have evs: "eval_expr enc ms ?esz = Some (MV_U64 (int (type_size env (enc_ptr_size enc) (\<lambda>_. 0) elemTy)))"
        for ms :: "'w MState"
        unfolding size_of_def by (rule size_expr_eval[OF ve sf tv_eval_ground[OF closed]])
      have evc: "eval_expr enc ms (u64_lit (sizes_count sizes)) = Some (MV_U64 (int (sizes_count sizes)))"
        for ms :: "'w MState" by (rule eval_u64_lit_Some) (use chk in blast)
      have evm: "eval_expr enc ms (e_mul ?esz (u64_lit (sizes_count sizes)))
                 = Some (MV_U64 (int (type_size env (enc_ptr_size enc) (\<lambda>_. 0) elemTy * sizes_count sizes)))"
        for ms :: "'w MState" by (rule eval_e_mul[OF evs evc bound])
      from eval_size_buf_size[OF ve evm bound]
      have hd: "?Q (data, MG_Buf (buf_size (e_mul ?esz (u64_lit (sizes_count sizes)))))" by auto
      show ?thesis unfolding gs using hd elems[OF ie] by auto
    qed
  qed
qed (auto simp: cg_fail_def cg_return_def split: if_splits)


(* One initialisation: the value II_Val of type II_Ty is stored at offset
   II_Off of block II_Blk by the statements II_Stmts, which use the data
   buffers II_Bufs. (The parts of what init_value did for one value.) *)
record InitItem =
  II_Bufs  :: "(string \<times> MGlobal) list"
  II_Stmts :: "MStmt list"
  II_Ty    :: CoreType
  II_Val   :: CoreValue
  II_Blk   :: nat
  II_Off   :: nat


section \<open>The allocation of the globals\<close>

(* The global xg (a name and its declaration) is allocated in block b: its
   variable is bound to the block, and the block is zero-filled, of the
   width of the scalar type or the size that the buffer's expression has. *)
definition global_at :: "MEncoding \<Rightarrow> 'w \<Rightarrow> MMem \<Rightarrow> MEnv \<Rightarrow> string \<times> MGlobal \<Rightarrow> nat \<Rightarrow> bool" where
  "global_at enc w mem G xg b \<longleftrightarrow>
     (case snd xg of
        MG_Scalar ty \<Rightarrow> fmlookup G (fst xg) = Some (MVar_Scalar ty b)
                        \<and> fmlookup (MM_Blocks mem) b = Some (replicate (ty_width enc ty) (MB_Byte 0))
      | MG_Buf e \<Rightarrow> (\<exists>n. eval_size enc (closed_state w) e = Some n \<and> n \<noteq> 0
                        \<and> fmlookup G (fst xg) = Some (MVar_Buf b)
                        \<and> fmlookup (MM_Blocks mem) b = Some (replicate n (MB_Byte 0))))"

(* alloc_globals succeeds when the names are distinct and every buffer size
   evaluates to a size that is not zero. It gives the k-th global the k-th
   new block, and changes nothing else. *)
lemma alloc_globals_ok:
  assumes "\<forall>x e. (x, MG_Buf e) \<in> set gl \<longrightarrow> (\<exists>n. eval_size enc (closed_state w) e = Some n \<and> n \<noteq> 0)"
    and "distinct (map fst gl)"
  shows "\<exists>mem' G'. alloc_globals enc w mem G gl = Some (mem', G')
     \<and> MM_Next mem' = MM_Next mem + length gl
     \<and> (\<forall>b. b < MM_Next mem \<or> MM_Next mem + length gl \<le> b \<longrightarrow> fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks mem) b)
     \<and> fmdom G' = fmdom G |\<union>| fset_of_list (map fst gl)
     \<and> (\<forall>x. x \<notin> fst ` set gl \<longrightarrow> fmlookup G' x = fmlookup G x)
     \<and> (\<forall>i < length gl. global_at enc w mem' G' (gl ! i) (MM_Next mem + i))
     \<and> (mem_wf mem \<longrightarrow> mem_wf mem')"
  using assms
proof (induction gl arbitrary: mem G)
  case Nil
  show ?case by simp
next
  case (Cons xg gl)
  obtain x mg where xg: "xg = (x, mg)" by (cases xg)
  have sz: "\<forall>x e. (x, MG_Buf e) \<in> set gl \<longrightarrow> (\<exists>n. eval_size enc (closed_state w) e = Some n \<and> n \<noteq> 0)"
    using Cons.prems(1) by auto
  have dist: "distinct (map fst gl)" and xn: "x \<notin> fst ` set gl" using Cons.prems(2) xg by auto
  (* the block of the first global *)
  have "\<exists>bs mv. alloc_globals enc w mem G (xg # gl)
                  = alloc_globals enc w (fst (mem_alloc mem bs)) (fmupd x mv G) gl
          \<and> global_at enc w (fst (mem_alloc mem bs)) (fmupd x mv G) xg (MM_Next mem)"
  proof (cases mg)
    case (MG_Scalar ty)
    show ?thesis
      unfolding xg MG_Scalar
      by (intro exI[of _ "replicate (ty_width enc ty) (MB_Byte 0)"] exI[of _ "MVar_Scalar ty (MM_Next mem)"])
         (simp add: global_at_def mem_alloc_def)
  next
    case (MG_Buf e)
    from Cons.prems(1) obtain n where n: "eval_size enc (closed_state w) e = Some n" and n0: "n \<noteq> 0"
      unfolding xg MG_Buf by auto
    show ?thesis
      unfolding xg MG_Buf
      by (intro exI[of _ "replicate n (MB_Byte 0)"] exI[of _ "MVar_Buf (MM_Next mem)"])
         (use n0 in \<open>simp add: global_at_def mem_alloc_def n\<close>)
  qed
  then obtain bs mv where step: "alloc_globals enc w mem G (xg # gl)
                  = alloc_globals enc w (fst (mem_alloc mem bs)) (fmupd x mv G) gl"
    and at: "global_at enc w (fst (mem_alloc mem bs)) (fmupd x mv G) xg (MM_Next mem)" by blast
  let ?m1 = "fst (mem_alloc mem bs)"
  let ?G1 = "fmupd x mv G"
  have nx1: "MM_Next ?m1 = Suc (MM_Next mem)" by (simp add: mem_alloc_def)
  have lk1: "\<And>b. b \<noteq> MM_Next mem \<Longrightarrow> fmlookup (MM_Blocks ?m1) b = fmlookup (MM_Blocks mem) b"
    by (simp add: mem_alloc_def)
  from Cons.IH[OF sz dist, of ?m1 ?G1] obtain mem' G' where
    al: "alloc_globals enc w ?m1 ?G1 gl = Some (mem', G')"
    and nx: "MM_Next mem' = MM_Next ?m1 + length gl"
    and old: "\<forall>b. b < MM_Next ?m1 \<or> MM_Next ?m1 + length gl \<le> b \<longrightarrow> fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks ?m1) b"
    and dom: "fmdom G' = fmdom ?G1 |\<union>| fset_of_list (map fst gl)"
    and oth: "\<forall>y. y \<notin> fst ` set gl \<longrightarrow> fmlookup G' y = fmlookup ?G1 y"
    and ats: "\<forall>i < length gl. global_at enc w mem' G' (gl ! i) (MM_Next ?m1 + i)"
    and wf: "mem_wf ?m1 \<longrightarrow> mem_wf mem'"
    by (elim exE conjE)
  have at0: "global_at enc w mem' G' xg (MM_Next mem)"
  proof -
    have a: "fmlookup G' x = fmlookup ?G1 x" using oth xn by blast
    have b: "fmlookup (MM_Blocks mem') (MM_Next mem) = fmlookup (MM_Blocks ?m1) (MM_Next mem)"
      using old nx1 by simp
    show ?thesis using at unfolding global_at_def xg by (simp add: a b split: MGlobal.splits)
  qed
  have ats': "\<forall>i < length (xg # gl). global_at enc w mem' G' ((xg # gl) ! i) (MM_Next mem + i)"
  proof (intro allI impI)
    fix i assume i: "i < length (xg # gl)"
    show "global_at enc w mem' G' ((xg # gl) ! i) (MM_Next mem + i)"
    proof (cases i)
      case 0
      then show ?thesis using at0 by simp
    next
      case (Suc j)
      then show ?thesis using ats[rule_format, of j] i nx1 by simp
    qed
  qed
  have old': "\<forall>b. b < MM_Next mem \<or> MM_Next mem + length (xg # gl) \<le> b \<longrightarrow> fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks mem) b"
    using old lk1 nx1 by auto
  have dom': "fmdom G' = fmdom G |\<union>| fset_of_list (map fst (xg # gl))" unfolding dom xg by auto
  have oth': "\<forall>y. y \<notin> fst ` set (xg # gl) \<longrightarrow> fmlookup G' y = fmlookup G y"
    using oth unfolding xg by auto
  have wf': "mem_wf mem \<longrightarrow> mem_wf mem'" using wf mem_wf_alloc[of mem bs] by blast
  show ?case
    unfolding step al using nx nx1 old' dom' oth' ats' wf' by simp
qed


context codegen_sim
begin

section \<open>The globals of the generated program\<close>

(* The generator state in which the globals are lowered, and the globals of
   the module in the order in which they are lowered. *)
abbreviation gst0 :: CGState where
  "gst0 \<equiv> \<lparr> CS_Counter = 0,
            CS_Used = fset_of_list (module_fun_names m) |\<union>| fmdom (TE_GlobalVars genv) |\<union>| {|''main''|} \<rparr>"

abbreviation gvs :: "(string \<times> CoreValue) list" where
  "gvs \<equiv> sorted_list_of_fmap (CM_GlobalVars m)"

(* The size of a closed type that fits is the value of its size expression,
   in any state: the types of globals are closed and their offsets are
   literals, so the relation's size lemmas (eval_cg_size), which need
   frame_rel, are not used here. *)
lemma size_of_closed_eval:
  assumes "type_tyvars ty = {}" and "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty"
  shows "eval_expr enc ms (size_of genv ty) = Some (MV_U64 (int (gsz genv enc ty)))"
  unfolding size_of_def by (rule size_expr_eval[OF venc assms(2) tv_eval_ground[OF assms(1)]])

(* A global of the module: typed at its declared type, which is closed and
   fits at the pointer size of the encoding. *)
lemma gvs_typed:
  assumes "(g, v) \<in> set gvs"
  shows "\<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty \<and> value_has_type genv v ty
              \<and> size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty \<and> type_tyvars ty = {}"
proof -
  have nwt: "normalized_module_well_typed m" using wt norm core_module_well_typed_on_normalized by blast
  then have gwt: "module_globals_well_typed genv (CM_GlobalVars m)"
    unfolding normalized_module_well_typed_def by blast
  from assms have "fmlookup (CM_GlobalVars m) g = Some v" by (simp add: in_sorted_list_of_fmap)
  then obtain ty where ty: "fmlookup (TE_GlobalVars genv) g = Some ty" and vt: "value_has_type genv v ty"
    using gwt unfolding module_globals_well_typed_def by blast
  have sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" by (rule sizeable_global_fits[OF sizeable ty ptr_le])
  have cl: "type_tyvars ty = {}" by (rule global_type_closed[OF genv_wf genv_closed ty])
  show ?thesis using ty vt sf cl by blast
qed

(* The parts of the generated program that are about the globals: the
   generated main, and the lowering of the globals one by one. *)
lemma globals_parts:
  obtains init rs gst' where "lookup_fun prog ''main'' = Some (main_fun mainName init)"
    and "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')"
    and "MP_Globals prog = concat (map fst rs)" and "init = concat (map snd rs)"
    and "fun_used = CS_Used gst'"
proof -
  obtain globals init gst' funs where
    cmn: "check_module_names m = None" and cm: "check_main m mainName = None"
    and lg: "lower_globals P m gst0 = Inr ((globals, init), gst')"
    and lfs: "lower_functions m cnames (fset_of_list (module_fun_names m)) fun_used (sorted_list_of_fmap (CM_Functions m))
         = Inr funs"
    and prog: "prog = \<lparr> MP_Globals = globals, MP_Funcs = funs @ [main_fun mainName init] \<rparr>"
    and U: "fun_used = CS_Used gst'"
    by (rule generated_parts)
  from lg obtain rs where lgm: "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')"
    and globals: "globals = concat (map fst rs)" and init: "init = concat (map snd rs)"
    unfolding lower_globals_unfold by (auto elim!: cg_bind_InrE simp: cg_return_def)
  have funs_names: "map MF_Name funs = module_fun_names m"
  proof -
    have "list_all2 (\<lambda>fc mf. MF_Name mf = fst fc) (sorted_list_of_fmap (CM_Functions m)) funs"
      using lower_functions_Inr[OF lfs] by (rule list_all2_mono) (rule lower_function_name)
    then show ?thesis unfolding module_fun_names_def by (induction rule: list_all2_induct) simp_all
  qed
  have "find (\<lambda>x. MF_Name x = ''main'') funs = None"
    using check_module_names_None(1)[OF cmn] unfolding funs_names[symmetric] find_None_iff by (auto simp: image_iff)
  then have ml: "lookup_fun prog ''main'' = Some (main_fun mainName init)"
    by (simp add: lookup_fun_def prog find_append_cases main_fun_def)
  show thesis by (rule that[OF ml lgm _ init U]) (simp add: prog globals)
qed

(* The data buffers of a global value of the module (init_value_bufs_gen). *)
lemma init_value_bufs:
  "init_value genv P g ty v base s = Inr ((gs, S), s') \<Longrightarrow> value_has_type genv v ty
   \<Longrightarrow> \<forall>(n, mg) \<in> set gs. \<exists>e k. mg = MG_Buf e \<and> k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)"
  by (rule init_value_bufs_gen[OF venc _ _ ptr_le])

(* Every buffer among the globals of the program has such a size. *)
lemma globals_sizes:
  assumes "(x, MG_Buf e) \<in> set (MP_Globals prog)"
  shows "\<exists>k. k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)"
proof -
  obtain init rs gst' where lgm: "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')"
    and gl: "MP_Globals prog = concat (map fst rs)"
    by (rule globals_parts)
  have "\<forall>r \<in> set rs. \<forall>(n, mg) \<in> set (fst r). \<forall>e. mg = MG_Buf e \<longrightarrow>
          (\<exists>k. k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k))"
  proof (rule cg_mapM_all[OF lgm])
    fix xv r st1 st2
    assume x: "xv \<in> set gvs" and fx: "lower_global_f genv P xv st1 = Inr (r, st2)"
    obtain g v where xgv: "xv = (g, v)" by (cases xv)
    from fx obtain ty gs S where gty: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and iv: "init_value genv P g ty v (ME_AddrOf g) st1 = Inr ((gs, S), st2)"
      and r: "r = ((g, global_decl genv ty) # gs, S)"
      unfolding xgv by (rule lower_global_f_InrE)
    from gvs_typed[OF x[unfolded xgv]] gty have vt: "value_has_type genv v ty"
      and sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cl: "type_tyvars ty = {}" by auto
    have decl: "\<exists>k. k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e' = Some k)"
      if d: "global_decl genv ty = MG_Buf e'" for e'
    proof -
      from d have e': "e' = buf_size (size_of genv ty)"
        unfolding global_decl_def by (auto split: option.splits)
      have lt: "gsz genv enc ty < u64_max" by (rule size_fits_lt[OF sf])
      have "\<exists>k. eval_size enc ms e' = Some k \<and> k = (if expr_positive (size_of genv ty) then gsz genv enc ty else max 1 (gsz genv enc ty)) \<and> k \<noteq> 0"
        for ms :: "'w MState"
      proof (cases "expr_positive (size_of genv ty)")
        case True
        have pos: "0 < int (gsz genv enc ty)"
          by (rule expr_positive_eval[OF venc True size_of_closed_eval[OF cl sf, of ms]])
        show ?thesis
          unfolding e' buf_size_def if_P[OF True] eval_size_def eval_int_def size_of_closed_eval[OF cl sf]
          using pos by simp
      next
        case False
        have one: "eval_expr enc ms (u64_lit 1) = Some (MV_U64 (int 1))"
          by (rule eval_u64_lit_Some) (simp add: u64_max_def)
        have ev: "eval_expr enc ms (e_max (u64_lit 1) (size_of genv ty)) = Some (MV_U64 (int (max 1 (gsz genv enc ty))))"
          by (rule eval_e_max[OF one size_of_closed_eval[OF cl sf] _ lt]) (simp add: u64_max_def)
        show ?thesis
          unfolding e' buf_size_def if_not_P[OF False] eval_size_def eval_int_def ev using False by simp
      qed
      then show ?thesis by metis
    qed
    from init_value_bufs[OF iv vt]
    have bufs: "\<forall>(n, mg) \<in> set gs. \<exists>e k. mg = MG_Buf e \<and> k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)" .
    show "\<forall>(n, mg) \<in> set (fst r). \<forall>e. mg = MG_Buf e \<longrightarrow>
            (\<exists>k. k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k))"
      unfolding r using decl bufs by auto
  qed
  then show ?thesis using assms unfolding gl by fastforce
qed

(* The names of the globals of the program are distinct and in use when the
   functions are lowered. *)
lemma globals_names:
  shows "distinct (map fst (MP_Globals prog))" and "set (map fst (MP_Globals prog)) \<subseteq> fset fun_used"
proof -
  obtain init rs gst' where lgm: "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')"
    and gl: "MP_Globals prog = concat (map fst rs)" and U: "fun_used = CS_Used gst'"
    by (rule globals_parts)
  have domG: "fmdom (TE_GlobalVars genv) = fmdom (CM_GlobalVars m)"
    using closed unfolding core_module_closed_def by blast
  have gvs_used: "set (map fst gvs) \<subseteq> fset (CS_Used gst0)"
    by (auto simp: set_sorted_list_of_fmap_keys domG)
  have vt: "\<And>g v. (g, v) \<in> set gvs \<Longrightarrow> \<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty \<and> value_has_type genv v ty"
    using gvs_typed by blast
  note gn = lower_globals_names[OF lgm distinct_sorted_list_of_fmap_keys gvs_used vt]
  show "distinct (map fst (MP_Globals prog))" unfolding gl using gn by blast
  show "set (map fst (MP_Globals prog)) \<subseteq> fset fun_used" unfolding gl U using gn by blast
qed

end


section \<open>The setting of the initialisation\<close>

(* The globals are allocated: G is the global environment and M0 the
   memory that alloc_globals gives. The initialisation runs in states that
   differ in the memory only (gstate), and it never changes the size of a
   block or which blocks are live (shaped). *)
locale ginit = codegen_sim m cnames mainName prog enc P hmap d ctx
  for m and cnames and mainName and prog and enc and P and hmap and d and ctx :: "'w MContext" +
  fixes w :: 'w and G :: MEnv and M0 :: MMem
  assumes galloc: "alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (M0, G)"
begin

abbreviation GL :: "(string \<times> MGlobal) list" where "GL \<equiv> MP_Globals prog"

definition gstate :: "MMem \<Rightarrow> 'w MState" where
  "gstate mem = \<lparr> MS_Mem = mem, MS_Globals = G, MS_Locals = fmempty, MS_Stack = [], MS_World = w \<rparr>"

lemma gstate_simps [simp]:
  "MS_Mem (gstate mem) = mem" "MS_Globals (gstate mem) = G" "MS_Locals (gstate mem) = fmempty"
  "MS_Stack (gstate mem) = []" "MS_World (gstate mem) = w"
  by (simp_all add: gstate_def)

lemma gstate_mem_upd [simp]: "gstate mem \<lparr> MS_Mem := mem' \<rparr> = gstate mem'"
  by (simp add: gstate_def)

lemma lookup_gstate [simp]: "MiniCSemantics.lookup_var (gstate mem) x = fmlookup G x"
  by (simp add: MiniCSemantics.lookup_var_def)

(* The block of a global, by name. *)
definition gblk :: "string \<Rightarrow> nat" where
  "gblk n = (case fmlookup G n of Some mv \<Rightarrow> var_block mv | None \<Rightarrow> 0)"

lemma galloc_facts:
  shows M0_next: "MM_Next M0 = length GL" and M0_wf: "mem_wf M0"
    and G_dom: "fmdom G = fset_of_list (map fst GL)"
    and G_at: "\<And>i. i < length GL \<Longrightarrow> global_at enc w M0 G (GL ! i) i"
proof -
  have sz: "\<forall>x e. (x, MG_Buf e) \<in> set GL \<longrightarrow> (\<exists>n. eval_size enc (closed_state w) e = Some n \<and> n \<noteq> 0)"
    using globals_sizes by blast
  from alloc_globals_ok[OF sz globals_names(1), of empty_mem fmempty]
  have a: "MM_Next M0 = MM_Next empty_mem + length GL \<and> fmdom G = fmdom fmempty |\<union>| fset_of_list (map fst GL)
           \<and> (\<forall>i < length GL. global_at enc w M0 G (GL ! i) (MM_Next empty_mem + i))
           \<and> (mem_wf empty_mem \<longrightarrow> mem_wf M0)"
    unfolding galloc by simp
  show "MM_Next M0 = length GL" using a by (simp add: empty_mem_def)
  show "mem_wf M0" using a mem_wf_empty by blast
  show "fmdom G = fset_of_list (map fst GL)" using a by simp
  show "\<And>i. i < length GL \<Longrightarrow> global_at enc w M0 G (GL ! i) i" using a by (simp add: empty_mem_def)
qed

lemma gblk_nth: "i < length GL \<Longrightarrow> gblk (fst (GL ! i)) = i"
  using G_at[of i] unfolding global_at_def gblk_def by (auto split: MGlobal.splits)

lemma gblk_inj: "inj_on gblk (fst ` set GL)"
proof (rule inj_onI)
  fix x y assume "x \<in> fst ` set GL" and "y \<in> fst ` set GL" and e: "gblk x = gblk y"
  then obtain i j where i: "i < length GL" "x = fst (GL ! i)" and j: "j < length GL" "y = fst (GL ! j)"
    by (auto simp: in_set_conv_nth)
  from e have "i = j" unfolding i(2) j(2) gblk_nth[OF i(1)] gblk_nth[OF j(1)] .
  then show "x = y" using i j by simp
qed

(* A global of the program, by name and declaration. *)
lemma global_at_gblk:
  assumes "(n, mg) \<in> set GL"
  shows "global_at enc w M0 G (n, mg) (gblk n)"
proof -
  from assms obtain i where i: "i < length GL" and e: "GL ! i = (n, mg)" by (auto simp: in_set_conv_nth)
  have "gblk n = i" using gblk_nth[OF i] e by simp
  then show ?thesis using G_at[OF i] e by simp
qed


section \<open>Memories of the shape of M0\<close>

definition shaped :: "MMem \<Rightarrow> bool" where
  "shaped mem \<longleftrightarrow> MM_Next mem = MM_Next M0
     \<and> (\<forall>b. map_option length (fmlookup (MM_Blocks mem) b) = map_option length (fmlookup (MM_Blocks M0) b))"

lemma shaped_M0 [simp]: "shaped M0" by (simp add: shaped_def)

lemma shaped_len:
  assumes "shaped mem" and "shaped mem'" and "fmlookup (MM_Blocks mem) b = Some bs"
  obtains bs' where "fmlookup (MM_Blocks mem') b = Some bs'" and "length bs' = length bs"
proof -
  have "map_option length (fmlookup (MM_Blocks mem') b) = Some (length bs)"
    using assms unfolding shaped_def by (metis option.simps(9))
  then show thesis using that by (cases "fmlookup (MM_Blocks mem') b") auto
qed

lemma shaped_wf: "shaped mem \<Longrightarrow> mem_wf mem"
proof -
  assume s: "shaped mem"
  show "mem_wf mem"
    unfolding mem_wf_def
  proof (intro allI impI)
    fix b bs assume lk: "fmlookup (MM_Blocks mem) b = Some bs"
    from shaped_len[OF s shaped_M0 lk] obtain bs' where "fmlookup (MM_Blocks M0) b = Some bs'" by blast
    then show "b < MM_Next mem" using M0_wf s unfolding mem_wf_def shaped_def by auto
  qed
qed

(* A write keeps the shape. *)
lemma shaped_write:
  assumes "shaped mem" and "mem_write mem (MP_Addr b off) new = Some mem'"
  shows "shaped mem'"
proof -
  from assms(2) obtain bs where lk: "fmlookup (MM_Blocks mem) b = Some bs" and le: "off + length new \<le> length bs"
    by (auto simp: mem_write_def split: option.splits if_splits)
  have same: "fmlookup (MM_Blocks mem') b = Some (take off bs @ new @ drop (off + length new) bs)"
    using mem_write_lookup_same[OF assms(2)] lk by simp
  have "map_option length (fmlookup (MM_Blocks mem') b') = map_option length (fmlookup (MM_Blocks mem) b')" for b'
  proof (cases "b' = b")
    case True
    show ?thesis unfolding True same lk using le by simp
  next
    case False
    show ?thesis unfolding mem_write_lookup_other[OF assms(2) False] ..
  qed
  then show ?thesis using assms(1) mem_write_next[OF assms(2)] unfolding shaped_def by simp
qed

(* The pointer expression e denotes the address (b, off), in every memory of
   the shape. *)
definition base_at :: "MExpr \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "base_at e b off \<longleftrightarrow> (\<forall>mem. shaped mem \<longrightarrow> eval_expr enc (gstate mem) e = Some (MV_Ptr (MP_Addr b off)))"

(* k bytes from the start of block b are inside it. *)
definition inblock :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "inblock b k \<longleftrightarrow> (\<exists>bs. fmlookup (MM_Blocks M0) b = Some bs \<and> k \<le> length bs)"

lemma inblock_mono: "inblock b k \<Longrightarrow> k' \<le> k \<Longrightarrow> inblock b k'"
  unfolding inblock_def by auto

lemma inblock_shaped:
  assumes "inblock b k" and "shaped mem"
  obtains bs where "fmlookup (MM_Blocks mem) b = Some bs" and "k \<le> length bs"
proof -
  from assms(1) obtain bs0 where lk0: "fmlookup (MM_Blocks M0) b = Some bs0" and k: "k \<le> length bs0"
    unfolding inblock_def by blast
  from shaped_len[OF shaped_M0 assms(2) lk0] obtain bs where "fmlookup (MM_Blocks mem) b = Some bs"
    and "length bs = length bs0" by blast
  then show thesis using that k by simp
qed

lemma base_at_AddrOf:
  assumes "fmlookup G n \<noteq> None"
  shows "base_at (ME_AddrOf n) (gblk n) 0"
  using assms unfolding base_at_def gblk_def by auto

(* An offset whose expression has the same value in every state. *)
lemma base_at_ptr_add:
  assumes ba: "base_at e b off" and k: "\<And>ms :: 'w MState. eval_expr enc ms ke = Some (MV_U64 (int k))"
    and ib: "inblock b (off + k)"
  shows "base_at (ptr_add e ke) b (off + k)"
  unfolding base_at_def
proof (intro allI impI)
  fix mem assume sh: "shaped mem"
  from inblock_shaped[OF ib sh] obtain bs where lk: "fmlookup (MM_Blocks mem) b = Some bs"
    and le: "off + k \<le> length bs" by blast
  have ev: "eval_expr enc (gstate mem) e = Some (MV_Ptr (MP_Addr b off))" using ba sh unfolding base_at_def by blast
  show "eval_expr enc (gstate mem) (ptr_add e ke) = Some (MV_Ptr (MP_Addr b (off + k)))"
  proof (cases "ke = u64_lit 0")
    case True
    have "k = 0" using k[of "gstate mem"] unfolding True by (simp split: if_splits)
    then show ?thesis unfolding ptr_add_def if_P[OF True] using ev by simp
  next
    case False
    have "MiniCMemory.ptr_add mem (MP_Addr b off) (int k) = Some (MP_Addr b (off + k))"
      unfolding MiniCMemory.ptr_add_def using lk le by (simp add: nat_add_distrib)
    then show ?thesis unfolding ptr_add_def if_not_P[OF False] using ev k[of "gstate mem"] by simp
  qed
qed


section \<open>Changes of the memory\<close>

(* mem' has the shape, and differs from mem only in the bytes of W (block
   and offset) and in the blocks of B. *)
definition upd_in :: "MMem \<Rightarrow> MMem \<Rightarrow> (nat \<times> nat) set \<Rightarrow> nat set \<Rightarrow> bool" where
  "upd_in mem mem' W B \<longleftrightarrow> shaped mem'
     \<and> (\<forall>b bs bs' i. b \<notin> B \<longrightarrow> fmlookup (MM_Blocks mem) b = Some bs \<longrightarrow> fmlookup (MM_Blocks mem') b = Some bs'
           \<longrightarrow> i < length bs \<longrightarrow> (b, i) \<notin> W \<longrightarrow> bs' ! i = bs ! i)"

lemma upd_in_shaped: "upd_in mem mem' W B \<Longrightarrow> shaped mem'"
  unfolding upd_in_def by blast

lemma upd_in_refl: "shaped mem \<Longrightarrow> upd_in mem mem W B"
  unfolding upd_in_def by simp

lemma upd_in_mono: "upd_in mem mem' W B \<Longrightarrow> W \<subseteq> W' \<Longrightarrow> B \<subseteq> B' \<Longrightarrow> upd_in mem mem' W' B'"
  unfolding upd_in_def by blast

lemma upd_in_trans:
  assumes a: "upd_in mem mem1 W B" and b: "upd_in mem1 mem2 W' B'" and sh: "shaped mem"
  shows "upd_in mem mem2 (W \<union> W') (B \<union> B')"
  unfolding upd_in_def
proof (intro conjI allI impI)
  show "shaped mem2" by (rule upd_in_shaped[OF b])
next
  fix b0 bs bs2 i
  assume nb: "b0 \<notin> B \<union> B'" and lk: "fmlookup (MM_Blocks mem) b0 = Some bs"
    and lk2: "fmlookup (MM_Blocks mem2) b0 = Some bs2" and i: "i < length bs" and nw: "(b0, i) \<notin> W \<union> W'"
  from shaped_len[OF sh upd_in_shaped[OF a] lk] obtain bs1 where lk1: "fmlookup (MM_Blocks mem1) b0 = Some bs1"
    and len1: "length bs1 = length bs" by blast
  have "bs1 ! i = bs ! i" using a nb lk lk1 i nw unfolding upd_in_def by blast
  moreover have "bs2 ! i = bs1 ! i" using b nb lk1 lk2 i nw len1 unfolding upd_in_def by auto
  ultimately show "bs2 ! i = bs ! i" by simp
qed

(* A block that is not touched is the same. *)
lemma upd_in_block:
  assumes u: "upd_in mem mem' W B" and sh: "shaped mem" and nb: "b \<notin> B" and nw: "\<And>i. (b, i) \<notin> W"
  shows "fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks mem) b"
proof (cases "fmlookup (MM_Blocks mem) b")
  case None
  have "map_option length (fmlookup (MM_Blocks mem') b) = map_option length (fmlookup (MM_Blocks mem) b)"
    using sh upd_in_shaped[OF u] unfolding shaped_def by simp
  then show ?thesis unfolding None by simp
next
  case (Some bs)
  from shaped_len[OF sh upd_in_shaped[OF u] Some] obtain bs' where lk': "fmlookup (MM_Blocks mem') b = Some bs'"
    and len: "length bs' = length bs" by blast
  have "bs' = bs"
  proof (rule nth_equalityI[OF len])
    fix i assume "i < length bs'"
    then show "bs' ! i = bs ! i" using u nb Some lk' nw len unfolding upd_in_def by auto
  qed
  then show ?thesis unfolding Some lk' by simp
qed

(* A range that is not touched reads the same. *)
lemma upd_in_read:
  assumes u: "upd_in mem mem' W B" and sh: "shaped mem" and nb: "b \<notin> B"
    and nw: "\<And>i. off \<le> i \<Longrightarrow> i < off + n \<Longrightarrow> (b, i) \<notin> W"
  shows "mem_read mem' (MP_Addr b off) n = mem_read mem (MP_Addr b off) n"
proof (cases "fmlookup (MM_Blocks mem) b")
  case None
  have "map_option length (fmlookup (MM_Blocks mem') b) = map_option length (fmlookup (MM_Blocks mem) b)"
    using sh upd_in_shaped[OF u] unfolding shaped_def by simp
  then have "fmlookup (MM_Blocks mem') b = None" unfolding None by simp
  then show ?thesis using None by (simp add: mem_read_def)
next
  case (Some bs)
  from shaped_len[OF sh upd_in_shaped[OF u] Some] obtain bs' where lk': "fmlookup (MM_Blocks mem') b = Some bs'"
    and len: "length bs' = length bs" by blast
  show ?thesis
  proof (cases "off + n \<le> length bs")
    case False
    then show ?thesis using Some lk' len by (simp add: mem_read_def)
  next
    case True
    have "take n (drop off bs') = take n (drop off bs)"
    proof (rule nth_equalityI)
      show "length (take n (drop off bs')) = length (take n (drop off bs))" using len by simp
    next
      fix i assume "i < length (take n (drop off bs'))"
      then have i: "i < n" by simp
      have "bs' ! (off + i) = bs ! (off + i)"
        using u nb Some lk' nw[of "off + i"] i True unfolding upd_in_def by auto
      then show "take n (drop off bs') ! i = take n (drop off bs) ! i" using i True len by simp
    qed
    then show ?thesis using Some lk' len True by (simp add: mem_read_def)
  qed
qed

(* The n bytes at (b, off) are zero (and inside the block). *)
definition zero_on :: "MMem \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "zero_on mem b off n \<longleftrightarrow> mem_read mem (MP_Addr b off) n = Some (replicate n (MB_Byte 0))"

lemma zero_on_sub:
  assumes "zero_on mem b off n" and "k + n' \<le> n"
  shows "zero_on mem b (off + k) n'"
proof -
  have "mem_read mem (ptr_off (MP_Addr b off) k) n' = Some (slice k n' (replicate n (MB_Byte 0)))"
    by (rule mem_read_sub[OF assms(1)[unfolded zero_on_def] assms(2)])
  moreover have "slice k n' (replicate n (MB_Byte 0)) = replicate n' (MB_Byte 0)"
    using assms(2) by (simp add: slice_def)
  ultimately show ?thesis unfolding zero_on_def by simp
qed

lemma zero_on_upd:
  assumes "zero_on mem b off n" and "upd_in mem mem' W B" and "shaped mem" and "b \<notin> B"
    and "\<And>i. off \<le> i \<Longrightarrow> i < off + n \<Longrightarrow> (b, i) \<notin> W"
  shows "zero_on mem' b off n"
proof -
  have e: "mem_read mem' (MP_Addr b off) n = mem_read mem (MP_Addr b off) n"
    by (rule upd_in_read[OF assms(2,3,4)]) (rule assms(5))
  show ?thesis using assms(1) unfolding zero_on_def e .
qed

(* The data buffers of gs are as the allocation left them. *)
definition fresh_bufs :: "MMem \<Rightarrow> (string \<times> MGlobal) list \<Rightarrow> bool" where
  "fresh_bufs mem gs \<longleftrightarrow> (\<forall>n \<in> fst ` set gs. fmlookup (MM_Blocks mem) (gblk n) = fmlookup (MM_Blocks M0) (gblk n))"

lemma fresh_bufs_M0 [simp]: "fresh_bufs M0 gs" by (simp add: fresh_bufs_def)

lemma fresh_bufs_subset: "fresh_bufs mem gs \<Longrightarrow> set gs' \<subseteq> set gs \<Longrightarrow> fresh_bufs mem gs'"
  unfolding fresh_bufs_def by auto

lemma fresh_bufs_upd:
  assumes "fresh_bufs mem gs" and "upd_in mem mem' W B" and "shaped mem"
    and "gblk ` fst ` set gs \<inter> B = {}" and "\<And>n i. n \<in> fst ` set gs \<Longrightarrow> (gblk n, i) \<notin> W"
  shows "fresh_bufs mem' gs"
  unfolding fresh_bufs_def
proof
  fix n assume n: "n \<in> fst ` set gs"
  have "fmlookup (MM_Blocks mem') (gblk n) = fmlookup (MM_Blocks mem) (gblk n)"
    by (rule upd_in_block[OF assms(2,3)]) (use n assms(4,5) in auto)
  then show "fmlookup (MM_Blocks mem') (gblk n) = fmlookup (MM_Blocks M0) (gblk n)"
    using assms(1) n unfolding fresh_bufs_def by simp
qed

(* The value v is represented at (b, off), and reaches only blocks of Bv. *)
definition rep_in :: "MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> bool" where
  "rep_in mem ty v b off Bv \<longleftrightarrow>
     (\<exists>bs. mem_read mem (MP_Addr b off) (gsz genv enc ty) = Some bs
           \<and> rep_val genv enc hmap mem ty v bs \<and> reach_blocks genv enc mem ty v bs \<subseteq> Bv)"

lemma rep_in_upd:
  assumes r: "rep_in mem ty v b off Bv" and u: "upd_in mem mem' W B" and sh: "shaped mem"
    and nb: "b \<notin> B" and nw: "\<And>i. off \<le> i \<Longrightarrow> i < off + gsz genv enc ty \<Longrightarrow> (b, i) \<notin> W"
    and bv: "Bv \<inter> B = {}" and bw: "\<And>b' i. b' \<in> Bv \<Longrightarrow> (b', i) \<notin> W"
  shows "rep_in mem' ty v b off Bv"
proof -
  from r obtain bs where rd: "mem_read mem (MP_Addr b off) (gsz genv enc ty) = Some bs"
    and rv: "rep_val genv enc hmap mem ty v bs" and rb: "reach_blocks genv enc mem ty v bs \<subseteq> Bv"
    unfolding rep_in_def by blast
  have e: "mem_read mem' (MP_Addr b off) (gsz genv enc ty) = mem_read mem (MP_Addr b off) (gsz genv enc ty)"
    by (rule upd_in_read[OF u sh nb]) (rule nw)
  have rd': "mem_read mem' (MP_Addr b off) (gsz genv enc ty) = Some bs"
    unfolding e by (rule rd)
  have ag: "blocks_agree mem mem' (reach_blocks genv enc mem ty v bs)"
    unfolding blocks_agree_def
  proof
    fix b' assume "b' \<in> reach_blocks genv enc mem ty v bs"
    then have b': "b' \<in> Bv" using rb by blast
    show "fmlookup (MM_Blocks mem') b' = fmlookup (MM_Blocks mem) b'"
      by (rule upd_in_block[OF u sh]) (use b' bv bw in auto)
  qed
  have rv': "rep_val genv enc hmap mem' ty v bs" by (rule rep_val_frame[OF venc rv ag])
  have rb': "reach_blocks genv enc mem' ty v bs \<subseteq> Bv" unfolding reach_blocks_agree[OF ag] by (rule rb)
  show ?thesis unfolding rep_in_def using rd' rv' rb' by blast
qed

lemma rep_in_mono: "rep_in mem ty v b off Bv \<Longrightarrow> Bv \<subseteq> Bv' \<Longrightarrow> rep_in mem ty v b off Bv'"
  unfolding rep_in_def by blast


section \<open>One store\<close>

(* A store of a value at an address inside a block: it runs, and changes
   the bytes of the value's width at the address only. *)
lemma store_run:
  assumes sh: "shaped mem" and ba: "base_at pe b off"
    and ev: "eval_expr enc (gstate mem) e = Some mv" and ty: "val_has_ty mv cty"
    and ib: "inblock b (off + ty_width enc cty)"
  shows "\<exists>mem'. runs ctx (gstate mem) [MS_Store cty pe e] (gstate mem') MO_Normal
           \<and> mem_write mem (MP_Addr b off) (encode_val enc mv) = Some mem'
           \<and> upd_in mem mem' ({b} \<times> {off ..< off + ty_width enc cty}) {}"
proof -
  have len: "length (encode_val enc mv) = ty_width enc cty" by (rule length_encode_val[OF venc ty])
  from inblock_shaped[OF ib sh] obtain bs where lk: "fmlookup (MM_Blocks mem) b = Some bs"
    and le: "off + ty_width enc cty \<le> length bs" by blast
  let ?new = "take off bs @ encode_val enc mv @ drop (off + ty_width enc cty) bs"
  let ?mem' = "mem \<lparr> MM_Blocks := fmupd b ?new (MM_Blocks mem) \<rparr>"
  have w: "mem_write mem (MP_Addr b off) (encode_val enc mv) = Some ?mem'"
    unfolding mem_write_def using lk le len by simp
  have st: "mem_store enc mem cty (MP_Addr b off) mv = Some ?mem'" by (simp add: mem_store_def ty w)
  have ep: "eval_ptr enc (gstate mem) pe = Some (MP_Addr b off)"
    using ba sh unfolding base_at_def eval_ptr_def by simp
  have "runs1 ctx (gstate mem) (MS_Store cty pe e) (gstate mem \<lparr> MS_Mem := ?mem' \<rparr>) MO_Normal"
    by (rule runs1_Store[where p = "MP_Addr b off" and v = mv]) (simp_all add: ctx_enc ep ev st)
  then have run: "runs ctx (gstate mem) [MS_Store cty pe e] (gstate ?mem') MO_Normal"
    using runs_single by simp
  have sh': "shaped ?mem'" by (rule shaped_write[OF sh w])
  have u: "upd_in mem ?mem' ({b} \<times> {off ..< off + ty_width enc cty}) {}"
    unfolding upd_in_def
  proof (intro conjI allI impI)
    show "shaped ?mem'" by (rule sh')
  next
    fix b0 bs0 bs' i
    assume lk0: "fmlookup (MM_Blocks mem) b0 = Some bs0" and lk': "fmlookup (MM_Blocks ?mem') b0 = Some bs'"
      and i: "i < length bs0" and nw: "(b0, i) \<notin> {b} \<times> {off ..< off + ty_width enc cty}"
    show "bs' ! i = bs0 ! i"
    proof (cases "b0 = b")
      case False
      then show ?thesis using lk0 lk' by simp
    next
      case True
      have bs0: "bs0 = bs" using lk0 lk True by simp
      have bs': "bs' = ?new" using lk' True by simp
      from nw True have out: "i < off \<or> off + ty_width enc cty \<le> i" by auto
      show ?thesis unfolding bs' bs0 using out i le len bs0
        by (auto simp: nth_append)
    qed
  qed
  show ?thesis using run w u by blast
qed


section \<open>The claim about one initialisation, and a sequence of them\<close>

(* The statements S initialise the value v of type ty at (b, off), with the
   data buffers gs: from any memory of the shape in which the bytes of the
   value are still zero and the buffers are as the allocation left them,
   they run, change only those bytes and those buffers, and afterwards the
   bytes represent the value, which reaches only the buffers. *)
definition init_claim :: "CoreType \<Rightarrow> CoreValue \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (string \<times> MGlobal) list \<Rightarrow> MStmt list \<Rightarrow> bool" where
  "init_claim ty v b off gs S \<longleftrightarrow>
     (\<forall>mem. shaped mem \<longrightarrow> zero_on mem b off (gsz genv enc ty) \<longrightarrow> fresh_bufs mem gs \<longrightarrow>
        (\<exists>mem'. runs ctx (gstate mem) S (gstate mem') MO_Normal
            \<and> upd_in mem mem' ({b} \<times> {off ..< off + gsz genv enc ty}) (gblk ` fst ` set gs)
            \<and> rep_in mem' ty v b off (gblk ` fst ` set gs)))"

abbreviation ii_W :: "InitItem \<Rightarrow> (nat \<times> nat) set" where
  "ii_W c \<equiv> {II_Blk c} \<times> {II_Off c ..< II_Off c + gsz genv enc (II_Ty c)}"

abbreviation ii_B :: "InitItem \<Rightarrow> nat set" where
  "ii_B c \<equiv> gblk ` fst ` set (II_Bufs c)"

abbreviation ii_claim :: "InitItem \<Rightarrow> bool" where
  "ii_claim c \<equiv> init_claim (II_Ty c) (II_Val c) (II_Blk c) (II_Off c) (II_Bufs c) (II_Stmts c)"

(* Initialisations one after another: of the fields of a record, of the
   elements of an array, of the globals of the module. Their byte ranges
   are pairwise disjoint, their buffers have distinct names, and no value
   lies in a buffer of one of them. *)
lemma init_seq:
  assumes cl: "\<forall>c \<in> set cs. ii_claim c"
    and names: "distinct (concat (map (\<lambda>c. map fst (II_Bufs c)) cs))"
    and inGL: "\<forall>c \<in> set cs. fst ` set (II_Bufs c) \<subseteq> fst ` set GL"
    and nb: "\<forall>c \<in> set cs. \<forall>c' \<in> set cs. II_Blk c \<notin> ii_B c'"
    and dj: "\<forall>i < length cs. \<forall>j < length cs. i \<noteq> j \<longrightarrow> ii_W (cs ! i) \<inter> ii_W (cs ! j) = {}"
    and sh: "shaped mem"
    and z: "\<forall>c \<in> set cs. zero_on mem (II_Blk c) (II_Off c) (gsz genv enc (II_Ty c))"
    and fr: "\<forall>c \<in> set cs. fresh_bufs mem (II_Bufs c)"
  shows "\<exists>mem'. runs ctx (gstate mem) (concat (map II_Stmts cs)) (gstate mem') MO_Normal
          \<and> upd_in mem mem' (\<Union>c \<in> set cs. ii_W c) (\<Union>c \<in> set cs. ii_B c)
          \<and> (\<forall>c \<in> set cs. rep_in mem' (II_Ty c) (II_Val c) (II_Blk c) (II_Off c) (ii_B c))"
  using cl names inGL nb dj z fr
proof (induction cs rule: rev_induct)
  case Nil
  have "runs ctx (gstate mem) [] (gstate mem) MO_Normal" by simp
  moreover have "upd_in mem mem {} {}" by (rule upd_in_refl[OF sh])
  ultimately show ?case by auto
next
  case (snoc c cs)
  let ?W1 = "\<Union>c' \<in> set cs. ii_W c'" and ?B1 = "\<Union>c' \<in> set cs. ii_B c'"
  have cl1: "\<forall>c' \<in> set cs. ii_claim c'" and clc: "ii_claim c" using snoc.prems(1) by simp_all
  have names1: "distinct (concat (map (\<lambda>c. map fst (II_Bufs c)) cs))"
    and namesc: "\<forall>c' \<in> set cs. fst ` set (II_Bufs c') \<inter> fst ` set (II_Bufs c) = {}"
    using snoc.prems(2) by auto
  have inGL1: "\<forall>c' \<in> set cs. fst ` set (II_Bufs c') \<subseteq> fst ` set GL"
    and inGLc: "fst ` set (II_Bufs c) \<subseteq> fst ` set GL" using snoc.prems(3) by simp_all
  have nb1: "\<forall>c1 \<in> set cs. \<forall>c' \<in> set cs. II_Blk c1 \<notin> ii_B c'"
    and nbc: "\<forall>c' \<in> set cs. II_Blk c \<notin> ii_B c' \<and> II_Blk c' \<notin> ii_B c" and nbcc: "II_Blk c \<notin> ii_B c"
    using snoc.prems(4) by simp_all
  have dj1: "\<forall>i < length cs. \<forall>j < length cs. i \<noteq> j \<longrightarrow> ii_W (cs ! i) \<inter> ii_W (cs ! j) = {}"
  proof (intro allI impI)
    fix i j assume i: "i < length cs" and j: "j < length cs" and ne: "i \<noteq> j"
    from snoc.prems(5)[rule_format, of i j] i j ne
    show "ii_W (cs ! i) \<inter> ii_W (cs ! j) = {}" by (simp add: nth_append)
  qed
  have djc: "\<forall>c' \<in> set cs. ii_W c' \<inter> ii_W c = {}"
  proof
    fix c' assume "c' \<in> set cs"
    then obtain j where j: "j < length cs" and e: "cs ! j = c'" by (auto simp: in_set_conv_nth)
    from snoc.prems(5)[rule_format, of j "length cs"] j
    show "ii_W c' \<inter> ii_W c = {}" by (simp add: nth_append e)
  qed
  have z1: "\<forall>c' \<in> set cs. zero_on mem (II_Blk c') (II_Off c') (gsz genv enc (II_Ty c'))"
    and zc: "zero_on mem (II_Blk c) (II_Off c) (gsz genv enc (II_Ty c))" using snoc.prems(6) by simp_all
  have fr1: "\<forall>c' \<in> set cs. fresh_bufs mem (II_Bufs c')" and frc: "fresh_bufs mem (II_Bufs c)"
    using snoc.prems(7) by simp_all
  (* the buffers of c are no buffers of an earlier one *)
  have bdj: "ii_B c' \<inter> ii_B c = {}" if c': "c' \<in> set cs" for c'
  proof (rule ccontr)
    assume "ii_B c' \<inter> ii_B c \<noteq> {}"
    then obtain x y where x: "x \<in> fst ` set (II_Bufs c')" and y: "y \<in> fst ` set (II_Bufs c)" and e: "gblk x = gblk y"
      by auto
    have "x = y" by (rule inj_onD[OF gblk_inj e]) (use x y inGL1 inGLc c' in auto)
    then show False using x y namesc c' by auto
  qed
  from snoc.IH[OF cl1 names1 inGL1 nb1 dj1 z1 fr1] obtain mem1 where
    run1: "runs ctx (gstate mem) (concat (map II_Stmts cs)) (gstate mem1) MO_Normal"
    and u1: "upd_in mem mem1 ?W1 ?B1"
    and rep1: "\<forall>c' \<in> set cs. rep_in mem1 (II_Ty c') (II_Val c') (II_Blk c') (II_Off c') (ii_B c')"
    by blast
  have sh1: "shaped mem1" by (rule upd_in_shaped[OF u1])
  (* c starts from zero bytes and fresh buffers *)
  have zc1: "zero_on mem1 (II_Blk c) (II_Off c) (gsz genv enc (II_Ty c))"
  proof (rule zero_on_upd[OF zc u1 sh])
    show "II_Blk c \<notin> ?B1" using nbc by auto
  next
    fix i assume "II_Off c \<le> i" and "i < II_Off c + gsz genv enc (II_Ty c)"
    then have "(II_Blk c, i) \<in> ii_W c" by simp
    then show "(II_Blk c, i) \<notin> ?W1" using djc by blast
  qed
  have frc1: "fresh_bufs mem1 (II_Bufs c)"
  proof (rule fresh_bufs_upd[OF frc u1 sh])
    show "ii_B c \<inter> ?B1 = {}" using bdj by blast
  next
    fix n i assume "n \<in> fst ` set (II_Bufs c)"
    then have g: "gblk n \<in> ii_B c" by blast
    show "(gblk n, i) \<notin> ?W1"
    proof
      assume "(gblk n, i) \<in> ?W1"
      then obtain c' where c': "c' \<in> set cs" and e: "II_Blk c' = gblk n" by auto
      from nbc[rule_format, OF c'] have "II_Blk c' \<notin> ii_B c" by blast
      then show False using g unfolding e by blast
    qed
  qed
  from clc[unfolded init_claim_def, rule_format, OF sh1 zc1 frc1] obtain mem2 where
    run2: "runs ctx (gstate mem1) (II_Stmts c) (gstate mem2) MO_Normal"
    and u2: "upd_in mem1 mem2 (ii_W c) (ii_B c)"
    and repc: "rep_in mem2 (II_Ty c) (II_Val c) (II_Blk c) (II_Off c) (ii_B c)"
    by blast
  have run: "runs ctx (gstate mem) (concat (map II_Stmts (cs @ [c]))) (gstate mem2) MO_Normal"
    using runs_append[OF run1 run2] by simp
  have u: "upd_in mem mem2 (\<Union>c' \<in> set (cs @ [c]). ii_W c') (\<Union>c' \<in> set (cs @ [c]). ii_B c')"
    by (rule upd_in_mono[OF upd_in_trans[OF u1 u2 sh]]) auto
  have rep: "rep_in mem2 (II_Ty c') (II_Val c') (II_Blk c') (II_Off c') (ii_B c')" if c': "c' \<in> set cs" for c'
  proof (rule rep_in_upd[OF rep1[rule_format, OF c'] u2 sh1])
    show "II_Blk c' \<notin> ii_B c" using nbc c' by blast
  next
    fix i assume "II_Off c' \<le> i" and "i < II_Off c' + gsz genv enc (II_Ty c')"
    then have "(II_Blk c', i) \<in> ii_W c'" by simp
    then show "(II_Blk c', i) \<notin> ii_W c" using djc c' by blast
  next
    show "ii_B c' \<inter> ii_B c = {}" by (rule bdj[OF c'])
  next
    fix b' i assume b': "b' \<in> ii_B c'"
    from nbc[rule_format, OF c'] have "II_Blk c \<notin> ii_B c'" by blast
    then have "b' \<noteq> II_Blk c" using b' by blast
    then show "(b', i) \<notin> ii_W c" by simp
  qed
  show ?case using run u rep repc by auto
qed


section \<open>The initialisation of one value\<close>

(* The statements that init_value makes for a value initialise it
   (init_claim): for a value typed at a closed type that fits, a base that
   denotes an address with the bytes of the type inside its block, and
   data buffers that are globals of the program, none of them the block of
   the base. By the induction rule of init_value. *)
lemma init_value_claim:
  "init_value genv P g ty v base s = Inr ((gs, S), s') \<Longrightarrow> value_has_type genv v ty
   \<Longrightarrow> size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty
   \<Longrightarrow> base_at base b off \<Longrightarrow> inblock b (off + gsz genv enc ty)
   \<Longrightarrow> set gs \<subseteq> set GL \<Longrightarrow> b \<notin> gblk ` fst ` set gs
   \<Longrightarrow> init_claim ty v b off gs S"
  sorry


section \<open>The initialisation of the globals\<close>

(* The block of a global of the module is live and has room for its type;
   its variable is bound. *)
lemma global_block:
  assumes gty: "fmlookup (TE_GlobalVars genv) g = Some ty" and inl: "(g, global_decl genv ty) \<in> set GL"
    and sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cl: "type_tyvars ty = {}"
  shows "fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty (gblk g) | None \<Rightarrow> MVar_Buf (gblk g))"
    and "\<exists>n. gsz genv enc ty \<le> n \<and> fmlookup (MM_Blocks M0) (gblk g) = Some (replicate n (MB_Byte 0))"
proof -
  note at = global_at_gblk[OF inl]
  show "fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty (gblk g) | None \<Rightarrow> MVar_Buf (gblk g))"
    using at unfolding global_at_def global_decl_def by (auto split: option.splits)
  show "\<exists>n. gsz genv enc ty \<le> n \<and> fmlookup (MM_Blocks M0) (gblk g) = Some (replicate n (MB_Byte 0))"
  proof (cases "scalar_ty ty")
    case (Some cty)
    have "fmlookup (MM_Blocks M0) (gblk g) = Some (replicate (ty_width enc cty) (MB_Byte 0))"
      using at unfolding global_at_def global_decl_def Some by simp
    then show ?thesis using scalar_ty_width[OF Some, of enc genv] by auto
  next
    case None
    from at obtain n where n: "eval_size enc (closed_state w) (buf_size (size_of genv ty)) = Some n"
      and lk: "fmlookup (MM_Blocks M0) (gblk g) = Some (replicate n (MB_Byte 0))"
      unfolding global_at_def global_decl_def None by auto
    have lt: "gsz genv enc ty < u64_max" by (rule size_fits_lt[OF sf])
    obtain k where k: "eval_size enc (closed_state w) (buf_size (size_of genv ty)) = Some k" and le: "gsz genv enc ty \<le> k"
      by (rule eval_buf_size[OF size_of_closed_eval[OF cl sf] lt])
    from n k have "n = k" by simp
    then show ?thesis using lk le by auto
  qed
qed

(* The initialisation statements of all the globals run from the allocated
   memory, and afterwards every global is represented in its block. *)
lemma globals_run:
  assumes lgm: "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')" and gl: "GL = concat (map fst rs)"
  shows "\<exists>mem'. runs ctx (gstate M0) (concat (map snd rs)) (gstate mem') MO_Normal \<and> shaped mem'
          \<and> (\<forall>g v ty. (g, v) \<in> set gvs \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty
                \<longrightarrow> cell_rep genv enc hmap mem' ty v (gblk g, 0))"
proof -
  define mk where "mk = (\<lambda>(gv :: string \<times> CoreValue, r :: (string \<times> MGlobal) list \<times> MStmt list).
      \<lparr> II_Bufs = tl (fst r), II_Stmts = snd r, II_Ty = the (fmlookup (TE_GlobalVars genv) (fst gv)),
        II_Val = snd gv, II_Blk = gblk (fst gv), II_Off = 0 \<rparr>)"
  define cs where "cs = map mk (zip gvs rs)"
  note la = cg_mapM_list_all2[OF lgm]
  have len: "length rs = length gvs" using list_all2_lengthD[OF la] by simp
  have lcs: "length cs = length gvs" unfolding cs_def using len by simp
  (* one global *)
  have one: "\<exists>ty gs S s1 s2. fmlookup (TE_GlobalVars genv) g = Some ty
               \<and> init_value genv P g ty v (ME_AddrOf g) s1 = Inr ((gs, S), s2)
               \<and> rs ! i = ((g, global_decl genv ty) # gs, S)
               \<and> cs ! i = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
    if i: "i < length gvs" and gv: "gvs ! i = (g, v)" for i g v
  proof -
    from list_all2_nthD[OF la i] gv obtain s1 s2 where f: "lower_global_f genv P (g, v) s1 = Inr (rs ! i, s2)" by auto
    from f obtain ty gs S where gty: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and iv: "init_value genv P g ty v (ME_AddrOf g) s1 = Inr ((gs, S), s2)"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)"
      by (rule lower_global_f_InrE)
    have "cs ! i = mk (gvs ! i, rs ! i)" unfolding cs_def using i len by simp
    then have "cs ! i = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
      unfolding gv r mk_def by (simp add: gty)
    then show ?thesis using gty iv r by blast
  qed
  have stmts: "map II_Stmts cs = map snd rs"
    by (rule nth_equalityI) (use lcs len one in \<open>auto simp: mk_def cs_def\<close>)
  have bufs: "map (\<lambda>c. map fst (II_Bufs c)) cs = map tl (map (\<lambda>r. map fst (fst r)) rs)"
    by (rule nth_equalityI) (use lcs len in \<open>auto simp: mk_def cs_def map_tl\<close>)
  have names_GL: "map fst GL = concat (map (\<lambda>r. map fst (fst r)) rs)" unfolding gl by (simp add: map_concat comp_def)
  have dGL: "distinct (concat (map (\<lambda>r. map fst (fst r)) rs))"
    using globals_names(1) unfolding names_GL .
  (* the parts of an item *)
  have item: "\<exists>i g v ty gs S s1 s2. i < length gvs \<and> gvs ! i = (g, v) \<and> fmlookup (TE_GlobalVars genv) g = Some ty
               \<and> init_value genv P g ty v (ME_AddrOf g) s1 = Inr ((gs, S), s2)
               \<and> rs ! i = ((g, global_decl genv ty) # gs, S)
               \<and> c = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
    if c: "c \<in> set cs" for c
  proof -
    from c obtain i where i: "i < length gvs" and e: "cs ! i = c" using lcs by (auto simp: in_set_conv_nth)
    obtain g v where gv: "gvs ! i = (g, v)" by (cases "gvs ! i")
    from one[OF i gv] e show ?thesis using i gv by blast
  qed
  have in_GL: "set (fst (rs ! i)) \<subseteq> set GL" if "i < length gvs" for i
    unfolding gl using that len by (auto intro!: bexI[of _ "rs ! i"])
  (* the premises of init_seq *)
  have cl: "\<forall>c \<in> set cs. ii_claim c"
  proof
    fix c assume "c \<in> set cs"
    from item[OF this] obtain i g v ty gs S s1 s2 where i: "i < length gvs" and gv: "gvs ! i = (g, v)"
      and gty: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and iv: "init_value genv P g ty v (ME_AddrOf g) s1 = Inr ((gs, S), s2)"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)"
      and c: "c = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
      by blast
    have mem: "(g, v) \<in> set gvs" using i gv by (metis nth_mem)
    from gvs_typed[OF mem] gty have vt: "value_has_type genv v ty"
      and sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cty: "type_tyvars ty = {}" by auto
    have inl: "(g, global_decl genv ty) \<in> set GL" and gsub: "set gs \<subseteq> set GL" using in_GL[OF i] unfolding r by auto
    note gb = global_block[OF gty inl sf cty]
    have ba: "base_at (ME_AddrOf g) (gblk g) 0" by (rule base_at_AddrOf) (simp add: gb(1))
    have ib: "inblock (gblk g) (0 + gsz genv enc ty)" using gb(2) unfolding inblock_def by auto
    have ri: "rs ! i \<in> set rs" using i len by simp
    have mi: "map fst (fst (rs ! i)) \<in> set (map (\<lambda>r. map fst (fst r)) rs)" using ri by auto
    have "hd (map fst (fst (rs ! i))) \<notin> set (tl (map fst (fst (rs ! i))))"
      by (rule distinct_concat_hd_tl[OF dGL mi mi]) (simp add: r)
    then have gn: "g \<notin> fst ` set gs" unfolding r by simp
    have nbk: "gblk g \<notin> gblk ` fst ` set gs"
    proof
      assume "gblk g \<in> gblk ` fst ` set gs"
      then obtain n where n: "n \<in> fst ` set gs" and e: "gblk g = gblk n" by blast
      have gG: "g \<in> fst ` set GL" using inl by force
      have nG: "n \<in> fst ` set GL" using n gsub by auto
      have "g = n" by (rule inj_onD[OF gblk_inj e gG nG])
      then show False using gn n by simp
    qed
    show "ii_claim c" unfolding c using init_value_claim[OF iv vt sf ba ib gsub nbk] by simp
  qed
  have names: "distinct (concat (map (\<lambda>c. map fst (II_Bufs c)) cs))"
    unfolding bufs by (rule distinct_concat_tl[OF dGL])
  have inGL: "\<forall>c \<in> set cs. fst ` set (II_Bufs c) \<subseteq> fst ` set GL"
  proof
    fix c assume "c \<in> set cs"
    from item[OF this] obtain i g ty gs S where i: "i < length gvs"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)" and b: "II_Bufs c = gs" by auto
    show "fst ` set (II_Bufs c) \<subseteq> fst ` set GL" unfolding b using in_GL[OF i] unfolding r by auto
  qed
  have nb: "\<forall>c \<in> set cs. \<forall>c' \<in> set cs. II_Blk c \<notin> ii_B c'"
  proof (intro ballI)
    fix c c' assume c: "c \<in> set cs" and c': "c' \<in> set cs"
    from item[OF c] obtain i g ty gs S where i: "i < length gvs"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)" and blk: "II_Blk c = gblk g" by auto
    from item[OF c'] obtain j g' ty' gs' S' where j: "j < length gvs"
      and r': "rs ! j = ((g', global_decl genv ty') # gs', S')" and b': "II_Bufs c' = gs'" by auto
    have ri: "rs ! i \<in> set rs" and rj: "rs ! j \<in> set rs" using i j len by simp_all
    have mi: "map fst (fst (rs ! i)) \<in> set (map (\<lambda>r. map fst (fst r)) rs)" using ri by auto
    have mj: "map fst (fst (rs ! j)) \<in> set (map (\<lambda>r. map fst (fst r)) rs)" using rj by auto
    have "hd (map fst (fst (rs ! i))) \<notin> set (tl (map fst (fst (rs ! j))))"
      by (rule distinct_concat_hd_tl[OF dGL mi mj]) (simp add: r)
    then have gn: "g \<notin> fst ` set gs'" unfolding r r' by simp
    show "II_Blk c \<notin> ii_B c'"
      unfolding blk b'
    proof
      assume "gblk g \<in> gblk ` fst ` set gs'"
      then obtain n where n: "n \<in> fst ` set gs'" and e: "gblk g = gblk n" by blast
      have gG: "g \<in> fst ` set GL" using in_GL[OF i] unfolding r by force
      have nG: "n \<in> fst ` set GL" using in_GL[OF j] n unfolding r' by auto
      have "g = n" by (rule inj_onD[OF gblk_inj e gG nG])
      then show False using gn n by simp
    qed
  qed
  have blk_i: "II_Blk (cs ! i) = gblk (fst (gvs ! i))" if "i < length gvs" for i
    using one[OF that, of "fst (gvs ! i)" "snd (gvs ! i)"] by auto
  have gname: "fst (gvs ! i) \<in> fst ` set GL" if i: "i < length gvs" for i
  proof -
    from one[OF i, of "fst (gvs ! i)" "snd (gvs ! i)"] obtain ty gs S where
      r: "rs ! i = ((fst (gvs ! i), global_decl genv ty) # gs, S)" by auto
    show ?thesis using in_GL[OF i] unfolding r by force
  qed
  have dj: "\<forall>i < length cs. \<forall>j < length cs. i \<noteq> j \<longrightarrow> ii_W (cs ! i) \<inter> ii_W (cs ! j) = {}"
  proof (intro allI impI)
    fix i j assume i: "i < length cs" and j: "j < length cs" and ne: "i \<noteq> j"
    have "fst (gvs ! i) \<noteq> fst (gvs ! j)"
      using distinct_sorted_list_of_fmap_keys[of "CM_GlobalVars m"] i j ne lcs
      by (simp add: distinct_conv_nth)
    then have "gblk (fst (gvs ! i)) \<noteq> gblk (fst (gvs ! j))"
      using inj_onD[OF gblk_inj _ gname gname] i j lcs by auto
    then show "ii_W (cs ! i) \<inter> ii_W (cs ! j) = {}" using blk_i i j lcs by auto
  qed
  have z: "\<forall>c \<in> set cs. zero_on M0 (II_Blk c) (II_Off c) (gsz genv enc (II_Ty c))"
  proof
    fix c assume "c \<in> set cs"
    from item[OF this] obtain i g v ty gs S where i: "i < length gvs" and gv: "gvs ! i = (g, v)"
      and gty: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)"
      and c: "c = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
      by blast
    have mem: "(g, v) \<in> set gvs" using i gv by (metis nth_mem)
    from gvs_typed[OF mem] gty have sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cty: "type_tyvars ty = {}" by auto
    have inl: "(g, global_decl genv ty) \<in> set GL" using in_GL[OF i] unfolding r by auto
    from global_block(2)[OF gty inl sf cty] obtain n where n: "gsz genv enc ty \<le> n"
      and lk: "fmlookup (MM_Blocks M0) (gblk g) = Some (replicate n (MB_Byte 0))" by blast
    show "zero_on M0 (II_Blk c) (II_Off c) (gsz genv enc (II_Ty c))"
      unfolding c zero_on_def mem_read_def using lk n by (simp add: min_absorb1)
  qed
  have fr: "\<forall>c \<in> set cs. fresh_bufs M0 (II_Bufs c)" by simp
  from init_seq[OF cl names inGL nb dj shaped_M0 z fr] obtain mem' where
    run: "runs ctx (gstate M0) (concat (map II_Stmts cs)) (gstate mem') MO_Normal"
    and u: "upd_in M0 mem' (\<Union>c \<in> set cs. ii_W c) (\<Union>c \<in> set cs. ii_B c)"
    and rep: "\<forall>c \<in> set cs. rep_in mem' (II_Ty c) (II_Val c) (II_Blk c) (II_Off c) (ii_B c)"
    by blast
  have cr: "cell_rep genv enc hmap mem' ty v (gblk g, 0)"
    if mem: "(g, v) \<in> set gvs" and gty: "fmlookup (TE_GlobalVars genv) g = Some ty" for g v ty
  proof -
    from mem obtain i where i: "i < length gvs" and gv: "gvs ! i = (g, v)" by (auto simp: in_set_conv_nth)
    from one[OF i gv] gty obtain gs S where
      c: "cs ! i = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>" by auto
    have "cs ! i \<in> set cs" using i lcs by simp
    from rep[rule_format, OF this] have "rep_in mem' ty v (gblk g) 0 (gblk ` fst ` set gs)" unfolding c by simp
    then show ?thesis unfolding rep_in_def cell_rep_def region_bytes_def region_ptr_def by auto
  qed
  show ?thesis using run[unfolded stmts] upd_in_shaped[OF u] cr by blast
qed

end


context codegen_sim
begin

(* The state after global initialisation. G is the global environment that
   alloc_globals builds and ms0 the state after the stores; the generated
   main is main_fun mainName init. Nothing else about how ms0 was made is
   needed for the relation of the first frame (InitFrame.thy). *)
theorem global_init:
  fixes w :: 'w
  shows "\<exists>init G mem0 (ms0 :: 'w MState).
     lookup_fun prog ''main'' = Some (main_fun mainName init)
     \<and> alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
     \<and> runs ctx \<lparr> MS_Mem = mem0, MS_Globals = G, MS_Locals = fmempty, MS_Stack = [], MS_World = w \<rparr>
             init ms0 MO_Normal
     \<and> MS_Globals ms0 = G \<and> MS_Locals ms0 = fmempty \<and> MS_Stack ms0 = [] \<and> MS_World ms0 = w
     \<and> mem_wf (MS_Mem ms0)
     \<and> fmdom G |\<subseteq>| fun_used
     \<and> (\<forall>g ty. fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          (\<exists>b. fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
               \<and> (\<forall>v. fmlookup (CM_GlobalVars m) g = Some v \<longrightarrow>
                     cell_rep genv enc hmap (MS_Mem ms0) ty v (b, 0))))"
proof -
  obtain init rs gst' where ml: "lookup_fun prog ''main'' = Some (main_fun mainName init)"
    and lgm: "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')"
    and gl: "MP_Globals prog = concat (map fst rs)" and init: "init = concat (map snd rs)"
    and U: "fun_used = CS_Used gst'"
    by (rule globals_parts)
  have sz: "\<forall>x e. (x, MG_Buf e) \<in> set (MP_Globals prog) \<longrightarrow> (\<exists>n. eval_size enc (closed_state w) e = Some n \<and> n \<noteq> 0)"
    using globals_sizes by blast
  from alloc_globals_ok[OF sz globals_names(1), of empty_mem fmempty] obtain M0 G where
    al: "alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (M0, G)" by blast
  interpret I: ginit m cnames mainName prog enc P hmap d ctx w G M0
    by unfold_locales (rule al)
  from I.globals_run[OF lgm gl] obtain mem' where
    run: "runs ctx (I.gstate M0) (concat (map snd rs)) (I.gstate mem') MO_Normal" and sh: "I.shaped mem'"
    and cr: "\<forall>g v ty. (g, v) \<in> set gvs \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty
                \<longrightarrow> cell_rep genv enc hmap mem' ty v (I.gblk g, 0)"
    by blast
  have domG: "fmdom (TE_GlobalVars genv) = fmdom (CM_GlobalVars m)"
    using closed unfolding core_module_closed_def by blast
  have used: "fmdom G |\<subseteq>| fun_used"
  proof -
    have "fset (fmdom G) \<subseteq> fset fun_used"
      unfolding I.G_dom using globals_names(2) by (simp add: fset_of_list.rep_eq)
    then show ?thesis by (simp add: less_eq_fset.rep_eq)
  qed
  have globs: "\<exists>b. fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
               \<and> (\<forall>v. fmlookup (CM_GlobalVars m) g = Some v \<longrightarrow> cell_rep genv enc hmap mem' ty v (b, 0))"
    if gty: "fmlookup (TE_GlobalVars genv) g = Some ty" for g ty
  proof -
    have "g |\<in>| fmdom (CM_GlobalVars m)" unfolding domG[symmetric] using gty by (rule fmdomI)
    then obtain v0 where gv0: "fmlookup (CM_GlobalVars m) g = Some v0" by (auto simp: fmlookup_dom_iff)
    then have mem: "(g, v0) \<in> set gvs" by (simp add: in_sorted_list_of_fmap)
    from gvs_typed[OF mem] gty have sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cl: "type_tyvars ty = {}" by auto
    from mem obtain i where i: "i < length gvs" and gvi: "gvs ! i = (g, v0)" by (auto simp: in_set_conv_nth)
    from list_all2_nthD[OF cg_mapM_list_all2[OF lgm] i] gvi obtain s1 s2 where
      f: "lower_global_f genv P (g, v0) s1 = Inr (rs ! i, s2)" by auto
    from f gty obtain gs S where r: "rs ! i = ((g, global_decl genv ty) # gs, S)"
      by (auto elim!: lower_global_f_InrE)
    have "rs ! i \<in> set rs" using i list_all2_lengthD[OF cg_mapM_list_all2[OF lgm]] by simp
    then have inl: "(g, global_decl genv ty) \<in> set (MP_Globals prog)" unfolding gl using r by (auto intro!: bexI[of _ "rs ! i"])
    note gb = I.global_block[OF gty inl sf cl]
    have "cell_rep genv enc hmap mem' ty v (I.gblk g, 0)" if "fmlookup (CM_GlobalVars m) g = Some v" for v
      using cr gty that by (simp add: in_sorted_list_of_fmap)
    then show ?thesis using gb(1) by blast
  qed
  show ?thesis
    apply (rule exI[of _ init], rule exI[of _ G], rule exI[of _ M0], rule exI[of _ "I.gstate mem'"])
    using ml al run[folded init] I.shaped_wf[OF sh] used globs by (simp add: I.gstate_def)
qed

end

end
