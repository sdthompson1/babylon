theory RepValOwn
  imports RepValUpdate
begin

(* ========================================================================== *)
(* A component replaced by a value that owns blocks of its own                *)
(* (minic/DESIGN.md, section 12.6)                                            *)
(* ========================================================================== *)

(* unalloc_Record_step and unalloc_elems with unalloc_FixedArray
   (RepValUpdate.thy) say what a record or a fixed array reaches and owns
   when one component is replaced by a value that reaches no more than the
   old component did. Here the new component reaches blocks Y that are
   apart from what the other components reach: then the whole reaches what
   the others reached and Y, and owns it. (With Y the reach of the old
   component these are the lemmas of RepValUpdate.thy. They are what an
   update with a value that owns blocks needs: an exchange, the result of
   an allocation.) *)

(* The record with field f replaced; bs are its bytes before and bs''
   after. *)
lemma own_Record_step:
  assumes old: "rep_val env enc hmap mem (CoreTy_Record ftys) (CV_Record fvs) bs"
    and own: "val_owned env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
    and fty: "map_of ftys f = Some fty"
    and fv: "map_of fvs f = Some v1"
    and frame: "\<And>S. S \<subseteq> reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs \<Longrightarrow>
                  S \<inter> reach_blocks env enc mem fty v1
                        (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs) = {} \<Longrightarrow>
                  blocks_agree mem mem' S"
    and same: "\<And>ofs n. ofs + n \<le> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f
                    \<or> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f + gsz env enc fty \<le> ofs \<Longrightarrow>
                 ofs + n \<le> length bs \<Longrightarrow> slice ofs n bs'' = slice ofs n bs"
    and new: "reach_blocks env enc mem' fty w1
                (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs'') \<subseteq> Y"
    and apart: "Y \<inter> (reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs
                      - reach_blocks env enc mem fty v1
                          (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs)) = {}"
    and newo: "val_owned env enc mem' fty w1
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs'')"
  shows "reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record (AList.update f w1 fvs)) bs''
           \<subseteq> (reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs
                - reach_blocks env enc mem fty v1
                    (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty) bs)) \<union> Y
         \<and> val_owned env enc mem' (CoreTy_Record ftys) (CV_Record (AList.update f w1 fvs)) bs''"
proof -
  let ?fo = "field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys"
  let ?fvs' = "AList.update f w1 fvs"
  let ?F = "\<lambda>k. fld_reach env enc mem ftys bs (zip fvs ftys ! k)"
  let ?F' = "\<lambda>k. fld_reach env enc mem' ftys bs'' (zip ?fvs' ftys ! k)"
  let ?Rv = "reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
  from rep_val_Record_E[OF old] obtain
    dist: "distinct (map fst ftys)" and lenbs: "length bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v (slice (?fo n2) (gsz env enc fty) bs)) fvs ftys"
    by auto
  have lens: "length fvs = length ftys" using flds by (rule list_all2_lengthD)
  have names: "\<And>i. i < length ftys \<Longrightarrow> fst (fvs ! i) = fst (ftys ! i)"
  proof -
    fix i assume i: "i < length ftys"
    from list_all2_nthD[OF flds, of i] i lens show "fst (fvs ! i) = fst (ftys ! i)"
      by (cases "fvs ! i"; cases "ftys ! i") auto
  qed
  have distv: "distinct (map fst fvs)"
    using dist names lens by (simp add: distinct_conv_nth)
  from map_of_SomeD[OF fv] obtain i where i: "i < length fvs" and fvi: "fvs ! i = (f, v1)"
    by (auto simp: in_set_conv_nth)
  have i': "i < length ftys" using i lens by simp
  have "fst (ftys ! i) = f" using names[OF i'] fvi by simp
  hence ftyi: "ftys ! i = (f, fty)" using map_of_nth_distinct[OF dist i'] fty by simp
  have fin: "f \<in> fst ` set fvs" using map_of_SomeD[OF fv] by (metis fst_conv imageI)
  note U = AList_update_nth[OF distv fin, of w1]
  have len': "length ?fvs' = length ftys" using U lens by simp
  have lz: "length (zip fvs ftys) = length ftys" using lens by simp
  have lz': "length (zip ?fvs' ftys) = length ftys" using len' by simp
  note own_d = conjunct1[OF own[unfolded val_owned.simps CoreType.case lz], rule_format]
  note own_o = conjunct2[OF own[unfolded val_owned.simps CoreType.case lz]]
  \<comment> \<open>The updated field.\<close>
  have zi0: "zip fvs ftys ! i = ((f, v1), (f, fty))" using i i' fvi ftyi by simp
  have upd_i: "?fvs' ! i = (f, w1)" using U i fvi by simp
  have zi: "zip ?fvs' ftys ! i = ((f, w1), (f, fty))" using i' len' upd_i ftyi by simp
  have Fi: "?F i = reach_blocks env enc mem fty v1 (slice (?fo f) (gsz env enc fty) bs)"
    unfolding fld_reach_def zi0 by simp
  have F'i: "?F' i = reach_blocks env enc mem' fty w1 (slice (?fo f) (gsz env enc fty) bs'')"
    unfolding fld_reach_def zi by simp
  \<comment> \<open>The other fields: the same bytes, the same blocks.\<close>
  have sibs: "?F' j = ?F j \<and> ?F j \<subseteq> ?Rv - ?F i
              \<and> (\<exists>nj vj gty. zip ?fvs' ftys ! j = ((nj, vj), (nj, gty))
                    \<and> val_owned env enc mem' gty vj (slice (?fo nj) (gsz env enc gty) bs''))"
    if j: "j < length ftys" and ji: "j \<noteq> i" for j
  proof -
    obtain nj gty where ftyj: "ftys ! j = (nj, gty)" by (cases "ftys ! j")
    have nj: "fst (ftys ! j) = nj" using ftyj by simp
    obtain vj where fvj: "fvs ! j = (nj, vj)" using names[OF j] nj by (cases "fvs ! j") simp
    have njf: "nj \<noteq> f" using distinct_fst_nth_eq[OF dist j i'] ftyj ftyi ji by auto
    have fvj': "?fvs' ! j = (nj, vj)" using U j lens fvj njf by simp
    have moj: "map_of ftys nj = Some gty"
      unfolding map_of_eq_Some_iff[OF dist] using nth_mem[OF j] ftyj by simp
    have bnd: "?fo nj + gsz env enc gty \<le> length bs"
      using field_offset_bound[OF moj, of env "enc_ptr_size enc" "\<lambda>_. 0"] lenbs by simp
    have disj: "?fo nj + gsz env enc gty \<le> ?fo f \<or> ?fo f + gsz env enc fty \<le> ?fo nj"
      using field_offset_disjoint[OF dist j i' ji, where env = env and P = "enc_ptr_size enc" and sz = "\<lambda>_. 0"]
            ftyi ftyj by simp
    have sm: "slice (?fo nj) (gsz env enc gty) bs'' = slice (?fo nj) (gsz env enc gty) bs"
      by (rule same[OF disj bnd])
    let ?Rj = "reach_blocks env enc mem gty vj (slice (?fo nj) (gsz env enc gty) bs)"
    have zj: "zip fvs ftys ! j = ((nj, vj), (nj, gty))" using j lens fvj ftyj by simp
    have zj': "zip ?fvs' ftys ! j = ((nj, vj), (nj, gty))" using j len' fvj' ftyj by simp
    have Rj: "?F j = ?Rj" unfolding fld_reach_def zj by simp
    have sub: "?Rj \<subseteq> reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
      by (rule reach_blocks_Record_fld_nth[OF _ j fvj ftyj]) (use j lens in simp)
    have disjR: "?Rj \<inter> reach_blocks env enc mem fty v1 (slice (?fo f) (gsz env enc fty) bs) = {}"
      using own_d[OF j i' ji] unfolding Rj Fi .
    have agree: "blocks_agree mem mem' ?Rj" by (rule frame[OF sub disjR])
    have r: "reach_blocks env enc mem' gty vj (slice (?fo nj) (gsz env enc gty) bs'') = ?Rj"
      unfolding sm by (rule reach_blocks_agree[OF agree])
    have "zip fvs ftys ! j \<in> set (zip fvs ftys)" by (rule nth_mem) (unfold lz, rule j)
    hence o: "val_owned env enc mem gty vj (slice (?fo nj) (gsz env enc gty) bs)"
      using bspec[OF own_o, of "zip fvs ftys ! j"] unfolding zj by simp
    have o': "val_owned env enc mem' gty vj (slice (?fo nj) (gsz env enc gty) bs'')"
      unfolding sm val_owned_agree[OF agree] by (rule o)
    have "?F' j = ?F j" unfolding Rj unfolding fld_reach_def zj' using r by simp
    moreover have "?F j \<subseteq> ?Rv - ?F i" unfolding Rj Fi using sub disjR by blast
    ultimately show ?thesis using zj' o' by blast
  qed
  have newi: "?F' i \<subseteq> Y" unfolding F'i by (rule new)
  have aparti: "Y \<inter> (?Rv - ?F i) = {}" unfolding Fi by (rule apart)
  have reach: "reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record ?fvs') bs'' \<subseteq> (?Rv - ?F i) \<union> Y"
  proof
    fix b assume "b \<in> reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record ?fvs') bs''"
    then obtain x where x: "x \<in> set (zip ?fvs' ftys)" and b: "b \<in> fld_reach env enc mem' ftys bs'' x"
      unfolding reach_blocks_Record_UN by blast
    from x[unfolded in_set_conv_nth lz'] obtain k where k: "k < length ftys" and xk: "zip ?fvs' ftys ! k = x"
      by blast
    show "b \<in> (?Rv - ?F i) \<union> Y"
    proof (cases "k = i")
      case True
      with newi b xk show ?thesis by blast
    next
      case False
      from sibs[OF k False] b xk show ?thesis by blast
    qed
  qed
  have owned: "val_owned env enc mem' (CoreTy_Record ftys) (CV_Record ?fvs') bs''"
    unfolding val_owned.simps CoreType.case lz'
  proof (intro conjI allI impI ballI)
    fix a b assume a: "a < length ftys" and b: "b < length ftys" and ab: "a \<noteq> b"
    show "?F' a \<inter> ?F' b = {}"
    proof (cases "a = i")
      case True
      with ab have bi: "b \<noteq> i" by simp
      from sibs[OF b bi] newi aparti show ?thesis unfolding True by blast
    next
      case ai: False
      show ?thesis
      proof (cases "b = i")
        case True
        from sibs[OF a ai] newi aparti show ?thesis unfolding True by blast
      next
        case False
        from sibs[OF a ai] sibs[OF b False] own_d[OF a b ab] show ?thesis by simp
      qed
    qed
  next
    fix x assume x: "x \<in> set (zip ?fvs' ftys)"
    from x[unfolded in_set_conv_nth lz'] obtain k where k: "k < length ftys" and xk: "zip ?fvs' ftys ! k = x"
      by blast
    show "case x of ((n1, v), (n2, fty)) \<Rightarrow> val_owned env enc mem' fty v (slice (?fo n2) (gsz env enc fty) bs'')"
    proof (cases "k = i")
      case True
      have "x = ((f, w1), (f, fty))" using xk True zi by simp
      thus ?thesis using newo by simp
    next
      case False
      from sibs[OF k False] obtain nj vj gty where "zip ?fvs' ftys ! k = ((nj, vj), (nj, gty))"
        and "val_owned env enc mem' gty vj (slice (?fo nj) (gsz env enc gty) bs'')" by blast
      thus ?thesis using xk by auto
    qed
  qed
  show ?thesis using reach[unfolded Fi] owned ..
qed

(* A fixed array with the element idx replaced; bs are its bytes before and
   bs'' after. *)
lemma own_FixedArray_step:
  fixes bs bs'' :: "MByte list"
  assumes fixed: "dims_all_fixed dims"
    and lk: "fmlookup elems idx = Some v1"
    and disj: "\<And>i1 u1 i2 u2. fmlookup elems i1 = Some u1 \<Longrightarrow> fmlookup elems i2 = Some u2 \<Longrightarrow> i1 \<noteq> i2 \<Longrightarrow>
                 reach_blocks env enc mem elemTy u1 (slice (elem_offset (gsz env enc elemTy) sizes i1) (gsz env enc elemTy) bs)
                 \<inter> reach_blocks env enc mem elemTy u2 (slice (elem_offset (gsz env enc elemTy) sizes i2) (gsz env enc elemTy) bs) = {}"
    and owns: "\<And>i u. fmlookup elems i = Some u \<Longrightarrow>
                 val_owned env enc mem elemTy u (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs)"
    and sib: "\<And>i u. i \<noteq> idx \<Longrightarrow> fmlookup elems i = Some u \<Longrightarrow>
                slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs''
                  = slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs
                \<and> blocks_agree mem mem'
                     (reach_blocks env enc mem elemTy u (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs))"
    and new: "reach_blocks env enc mem' elemTy w1
                (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs'') \<subseteq> Y"
    and apart: "Y \<inter> (reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
                      - reach_blocks env enc mem elemTy v1
                          (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs)) = {}"
    and newo: "val_owned env enc mem' elemTy w1
                 (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs'')"
  shows "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes (fmupd idx w1 elems)) bs''
           \<subseteq> (reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
                - reach_blocks env enc mem elemTy v1
                    (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs)) \<union> Y
         \<and> val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes (fmupd idx w1 elems)) bs''"
proof
  let ?esz = "gsz env enc elemTy"
  let ?R = "\<lambda>i u. reach_blocks env enc mem elemTy u (slice (elem_offset ?esz sizes i) ?esz bs)"
  let ?R' = "\<lambda>i u. reach_blocks env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz bs'')"
  let ?Rv = "reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
  \<comment> \<open>another element: the same bytes, the same blocks, apart from the old element\<close>
  have S: "fmlookup elems i = Some u \<and> ?R' i u = ?R i u \<and> ?R i u \<subseteq> ?Rv - ?R idx v1
           \<and> val_owned env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz bs'')"
    if l: "fmlookup (fmupd idx w1 elems) i = Some u" and ne: "i \<noteq> idx" for i u
  proof -
    from l ne have l0: "fmlookup elems i = Some u" by simp
    note s = sib[OF ne l0]
    have r: "?R' i u = ?R i u" unfolding conjunct1[OF s] by (rule reach_blocks_agree[OF conjunct2[OF s]])
    have o: "val_owned env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz bs'')"
      unfolding conjunct1[OF s] val_owned_agree[OF conjunct2[OF s]] by (rule owns[OF l0])
    have "?R i u \<subseteq> ?Rv" by (rule reach_blocks_FixedArray_elem[OF fixed l0])
    with disj[OF l0 lk ne] have "?R i u \<subseteq> ?Rv - ?R idx v1" by blast
    with l0 r o show ?thesis by blast
  qed
  show "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes (fmupd idx w1 elems)) bs''
        \<subseteq> (?Rv - ?R idx v1) \<union> Y"
  proof
    fix b assume "b \<in> reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes (fmupd idx w1 elems)) bs''"
    then obtain i u where l: "fmlookup (fmupd idx w1 elems) i = Some u" and b: "b \<in> ?R' i u"
      using fixed by auto
    show "b \<in> (?Rv - ?R idx v1) \<union> Y"
    proof (cases "i = idx")
      case True
      with l have "u = w1" by simp
      with b new True show ?thesis by blast
    next
      case False
      from S[OF l False] b show ?thesis by blast
    qed
  qed
  have E2: "?R' i1 u1 \<inter> ?R' i2 u2 = {}"
    if l1: "fmlookup (fmupd idx w1 elems) i1 = Some u1" and l2: "fmlookup (fmupd idx w1 elems) i2 = Some u2"
      and ne: "i1 \<noteq> i2" for i1 u1 i2 u2
  proof (cases "i1 = idx")
    case True
    with ne have n2: "i2 \<noteq> idx" by simp
    from l1 True have u1: "u1 = w1" by simp
    from S[OF l2 n2] new apart show ?thesis unfolding True u1 by blast
  next
    case n1: False
    show ?thesis
    proof (cases "i2 = idx")
      case True
      from l2 True have u2: "u2 = w1" by simp
      from S[OF l1 n1] new apart show ?thesis unfolding True u2 by blast
    next
      case False
      from S[OF l1 n1] S[OF l2 False] have a1: "fmlookup elems i1 = Some u1" and a2: "fmlookup elems i2 = Some u2"
        and r1: "?R' i1 u1 = ?R i1 u1" and r2: "?R' i2 u2 = ?R i2 u2" by blast+
      from disj[OF a1 a2 ne] show ?thesis unfolding r1 r2 .
    qed
  qed
  have E3: "val_owned env enc mem' elemTy u (slice (elem_offset ?esz sizes i) ?esz bs'')"
    if l: "fmlookup (fmupd idx w1 elems) i = Some u" for i u
  proof (cases "i = idx")
    case True
    with l have "u = w1" by simp
    with newo True show ?thesis by simp
  next
    case False
    from S[OF l False] show ?thesis by blast
  qed
  show "val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes (fmupd idx w1 elems)) bs''"
    using fixed E2 E3 by simp
qed

end
