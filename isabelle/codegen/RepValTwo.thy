theory RepValTwo
  imports RepValOwn PlaceOf
begin

(* ========================================================================== *)
(* Two components replaced at once                                            *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* A swap exchanges two parts of one value. Between its two writes the value
   does not own what it reaches (both parts hold the same value), so the
   lemmas for one replaced component (RepValOwn.thy) cannot be used twice.
   Here a record with two fields replaced, and a fixed array with two
   elements replaced, are shown to be represented and to own what they
   reach, from the same facts about the two new components and about the
   components that stay.

   Each is an instance of a lemma that builds the value from all its
   components: every component is represented and owns what it reaches,
   inside a set A k of blocks, and the sets of two components are
   disjoint. *)


section \<open>A record, from its fields\<close>

lemma record_all:
  assumes dist: "distinct (map fst ftys)" and len: "length fvs' = length ftys"
    and lenbs: "length bs'' = gsz env enc (CoreTy_Record ftys)"
    and el: "\<And>k. k < length ftys \<Longrightarrow> \<exists>n v fty. fvs' ! k = (n, v) \<and> ftys ! k = (n, fty)
               \<and> rep_val env enc hmap mem' fty v
                   (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n) (gsz env enc fty) bs'')
               \<and> val_owned env enc mem' fty v
                   (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n) (gsz env enc fty) bs'')
               \<and> reach_blocks env enc mem' fty v
                   (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n) (gsz env enc fty) bs'') \<subseteq> A k"
    and disj: "\<And>a b. a < length ftys \<Longrightarrow> b < length ftys \<Longrightarrow> a \<noteq> b \<Longrightarrow> A a \<inter> A b = {}"
  shows "rep_val env enc hmap mem' (CoreTy_Record ftys) (CV_Record fvs') bs''"
    and "val_owned env enc mem' (CoreTy_Record ftys) (CV_Record fvs') bs''"
    and "reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record fvs') bs'' \<subseteq> (\<Union>k < length ftys. A k)"
proof -
  let ?fo = "field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys"
  have lz: "length (zip fvs' ftys) = length ftys" using len by simp
  have zk: "\<exists>n v fty. zip fvs' ftys ! k = ((n, v), (n, fty))
               \<and> rep_val env enc hmap mem' fty v (slice (?fo n) (gsz env enc fty) bs'')
               \<and> val_owned env enc mem' fty v (slice (?fo n) (gsz env enc fty) bs'')
               \<and> fld_reach env enc mem' ftys bs'' (zip fvs' ftys ! k) \<subseteq> A k"
    if k: "k < length ftys" for k
  proof -
    from el[OF k] obtain n v fty where a: "fvs' ! k = (n, v)" and b: "ftys ! k = (n, fty)"
      and r: "rep_val env enc hmap mem' fty v (slice (?fo n) (gsz env enc fty) bs'')"
      and o: "val_owned env enc mem' fty v (slice (?fo n) (gsz env enc fty) bs'')"
      and s: "reach_blocks env enc mem' fty v (slice (?fo n) (gsz env enc fty) bs'') \<subseteq> A k"
      by (elim exE conjE)
    have z: "zip fvs' ftys ! k = ((n, v), (n, fty))" using k len a b by simp
    have f: "fld_reach env enc mem' ftys bs'' (zip fvs' ftys ! k) \<subseteq> A k" unfolding z fld_reach_def using s by simp
    show ?thesis using z r o f by blast
  qed
  have zkA: "fld_reach env enc mem' ftys bs'' (zip fvs' ftys ! k) \<subseteq> A k" if "k < length ftys" for k
    using zk[OF that] by (elim exE conjE)
  have zkO: "case zip fvs' ftys ! k of ((n1, v), (n2, fty)) \<Rightarrow>
               val_owned env enc mem' fty v (slice (?fo n2) (gsz env enc fty) bs'')" if "k < length ftys" for k
  proof -
    from zk[OF that] obtain n v fty where z: "zip fvs' ftys ! k = ((n, v), (n, fty))"
      and o: "val_owned env enc mem' fty v (slice (?fo n) (gsz env enc fty) bs'')" by (elim exE conjE)
    show ?thesis unfolding z using o by simp
  qed
  have l2: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
              rep_val env enc hmap mem' fty v (slice (?fo n2) (gsz env enc fty) bs'')) fvs' ftys"
  proof (rule list_all2_all_nthI[OF len])
    fix k assume "k < length fvs'"
    then have k: "k < length ftys" using len by simp
    from el[OF k] obtain n v fty where a: "fvs' ! k = (n, v)" and b: "ftys ! k = (n, fty)"
      and r: "rep_val env enc hmap mem' fty v (slice (?fo n) (gsz env enc fty) bs'')" by (elim exE conjE)
    show "(case fvs' ! k of (n1, v) \<Rightarrow> \<lambda>(n2, fty). n1 = n2 \<and>
              rep_val env enc hmap mem' fty v (slice (?fo n2) (gsz env enc fty) bs'')) (ftys ! k)"
      unfolding a b using r by simp
  qed
  show "rep_val env enc hmap mem' (CoreTy_Record ftys) (CV_Record fvs') bs''"
    using dist lenbs l2 by simp
  show "val_owned env enc mem' (CoreTy_Record ftys) (CV_Record fvs') bs''"
    unfolding val_owned.simps CoreType.case lz
  proof (intro conjI allI impI ballI)
    fix a b assume a: "a < length ftys" and b: "b < length ftys" and ab: "a \<noteq> b"
    from zkA[OF a] zkA[OF b] disj[OF a b ab]
    show "fld_reach env enc mem' ftys bs'' (zip fvs' ftys ! a)
          \<inter> fld_reach env enc mem' ftys bs'' (zip fvs' ftys ! b) = {}" by blast
  next
    fix x assume "x \<in> set (zip fvs' ftys)"
    then obtain k where k: "k < length ftys" and xk: "zip fvs' ftys ! k = x" unfolding in_set_conv_nth lz by blast
    from zkO[OF k] xk
    show "case x of ((n1, v), (n2, fty)) \<Rightarrow> val_owned env enc mem' fty v (slice (?fo n2) (gsz env enc fty) bs'')"
      by simp
  qed
  show "reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record fvs') bs'' \<subseteq> (\<Union>k < length ftys. A k)"
  proof
    fix b assume "b \<in> reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record fvs') bs''"
    then obtain x where x: "x \<in> set (zip fvs' ftys)" and b: "b \<in> fld_reach env enc mem' ftys bs'' x"
      unfolding reach_blocks_Record_UN by blast
    from x obtain k where k: "k < length ftys" and xk: "zip fvs' ftys ! k = x" unfolding in_set_conv_nth lz by blast
    from zkA[OF k] b xk k show "b \<in> (\<Union>k < length ftys. A k)" by blast
  qed
qed

(* A record with the fields f and g replaced; bs are its bytes before and
   bs'' after. Outside the two fields the bytes are the same, and the
   blocks that the other fields reach are the same. The new fields are
   represented, own what they reach, inside Y1 and Y2, which are disjoint
   and apart from what the other fields reach. *)
lemma two_Record_step:
  assumes venc: "valid_encoding enc"
    and old: "rep_val env enc hmap mem (CoreTy_Record ftys) (CV_Record fvs) bs"
    and own: "val_owned env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
    and fty1: "map_of ftys f = Some fty1" and fv1: "map_of fvs f = Some v1"
    and fty2: "map_of ftys g = Some fty2" and fv2: "map_of fvs g = Some v2" and fg: "f \<noteq> g"
    and R1: "R1 = reach_blocks env enc mem fty1 v1
                    (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty1) bs)"
    and R2: "R2 = reach_blocks env enc mem fty2 v2
                    (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys g) (gsz env enc fty2) bs)"
    and Rv: "Rv = reach_blocks env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
    and frame: "\<And>S. S \<subseteq> Rv \<Longrightarrow> S \<inter> R1 = {} \<Longrightarrow> S \<inter> R2 = {} \<Longrightarrow> blocks_agree mem mem' S"
    and same: "\<And>ofs n. ofs + n \<le> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f
                    \<or> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f + gsz env enc fty1 \<le> ofs \<Longrightarrow>
                 ofs + n \<le> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys g
                    \<or> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys g + gsz env enc fty2 \<le> ofs \<Longrightarrow>
                 ofs + n \<le> length bs \<Longrightarrow> slice ofs n bs'' = slice ofs n bs"
    and len'': "length bs'' = length bs"
    and rep1: "rep_val env enc hmap mem' fty1 w1
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty1) bs'')"
    and own1: "val_owned env enc mem' fty1 w1
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty1) bs'')"
    and new1: "reach_blocks env enc mem' fty1 w1
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty1) bs'') \<subseteq> Y1"
    and rep2: "rep_val env enc hmap mem' fty2 w2
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys g) (gsz env enc fty2) bs'')"
    and own2: "val_owned env enc mem' fty2 w2
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys g) (gsz env enc fty2) bs'')"
    and new2: "reach_blocks env enc mem' fty2 w2
                 (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys g) (gsz env enc fty2) bs'') \<subseteq> Y2"
    and y12: "Y1 \<inter> Y2 = {}" and apart: "(Y1 \<union> Y2) \<inter> (Rv - R1 - R2) = {}"
  shows "rep_val env enc hmap mem' (CoreTy_Record ftys) (CV_Record (AList.update g w2 (AList.update f w1 fvs))) bs''"
    and "val_owned env enc mem' (CoreTy_Record ftys) (CV_Record (AList.update g w2 (AList.update f w1 fvs))) bs''"
    and "reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record (AList.update g w2 (AList.update f w1 fvs))) bs''
         \<subseteq> (Rv - R1 - R2) \<union> Y1 \<union> Y2"
proof -
  let ?fo = "field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys"
  let ?fvs1 = "AList.update f w1 fvs"
  let ?fvs' = "AList.update g w2 ?fvs1"
  let ?F = "\<lambda>k. fld_reach env enc mem ftys bs (zip fvs ftys ! k)"
  from rep_val_Record_E[OF old] obtain
    dist: "distinct (map fst ftys)" and lenbs: "length bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v (slice (?fo n2) (gsz env enc fty) bs)) fvs ftys"
    by auto
  have lens: "length fvs = length ftys" using flds by (rule list_all2_lengthD)
  have names: "fst (fvs ! k) = fst (ftys ! k)" if k: "k < length ftys" for k
    using list_all2_nthD[OF flds, of k] k lens by (cases "fvs ! k"; cases "ftys ! k") auto
  have distv: "distinct (map fst fvs)" using dist names lens by (simp add: distinct_conv_nth)
  \<comment> \<open>the two positions\<close>
  from map_of_SomeD[OF fv1] obtain i1 where i1: "i1 < length fvs" and fvi1: "fvs ! i1 = (f, v1)"
    by (auto simp: in_set_conv_nth)
  from map_of_SomeD[OF fv2] obtain i2 where i2: "i2 < length fvs" and fvi2: "fvs ! i2 = (g, v2)"
    by (auto simp: in_set_conv_nth)
  have i1': "i1 < length ftys" and i2': "i2 < length ftys" using i1 i2 lens by simp_all
  have i12: "i1 \<noteq> i2" using fvi1 fvi2 fg by auto
  have "fst (ftys ! i1) = f" using names[OF i1'] fvi1 by simp
  then have ftyi1: "ftys ! i1 = (f, fty1)" using map_of_nth_distinct[OF dist i1'] fty1 by simp
  have "fst (ftys ! i2) = g" using names[OF i2'] fvi2 by simp
  then have ftyi2: "ftys ! i2 = (g, fty2)" using map_of_nth_distinct[OF dist i2'] fty2 by simp
  \<comment> \<open>the list of the new fields\<close>
  have fin1: "f \<in> fst ` set fvs" using map_of_SomeD[OF fv1] by (metis fst_conv imageI)
  note U1 = AList_update_nth[OF distv fin1, of w1]
  have len1: "length ?fvs1 = length fvs" using U1 by simp
  have nth1: "?fvs1 ! k = (if fst (fvs ! k) = f then (f, w1) else fvs ! k)" if "k < length fvs" for k
    using U1 that by simp
  have fst1: "fst (?fvs1 ! k) = fst (fvs ! k)" if "k < length fvs" for k using nth1[OF that] by simp
  have distv1: "distinct (map fst ?fvs1)" using distv fst1 len1 by (simp add: distinct_conv_nth)
  have "?fvs1 ! i2 \<in> set ?fvs1" by (rule nth_mem) (use i2 len1 in simp)
  moreover have "fst (?fvs1 ! i2) = g" using fst1[OF i2] fvi2 by simp
  ultimately have fin2: "g \<in> fst ` set ?fvs1" by (metis imageI)
  note U2 = AList_update_nth[OF distv1 fin2, of w2]
  have len': "length ?fvs' = length ftys" using U2 len1 lens by simp
  have nth': "?fvs' ! k = (if fst (fvs ! k) = g then (g, w2) else if fst (fvs ! k) = f then (f, w1) else fvs ! k)"
    if k: "k < length fvs" for k
    using U2 k len1 fst1[OF k] nth1[OF k] by simp
  have new_i1: "?fvs' ! i1 = (f, w1)" using nth'[OF i1] fvi1 fg by simp
  have new_i2: "?fvs' ! i2 = (g, w2)" using nth'[OF i2] fvi2 by simp
  \<comment> \<open>the old record\<close>
  have lz: "length (zip fvs ftys) = length ftys" using lens by simp
  note own_d = conjunct1[OF own[unfolded val_owned.simps CoreType.case lz], rule_format]
  note own_o = conjunct2[OF own[unfolded val_owned.simps CoreType.case lz]]
  have zi1: "zip fvs ftys ! i1 = ((f, v1), (f, fty1))" using i1 i1' fvi1 ftyi1 by simp
  have zi2: "zip fvs ftys ! i2 = ((g, v2), (g, fty2))" using i2 i2' fvi2 ftyi2 by simp
  have F1: "?F i1 = R1" unfolding fld_reach_def zi1 R1 by simp
  have F2: "?F i2 = R2" unfolding fld_reach_def zi2 R2 by simp
  \<comment> \<open>the fields that stay\<close>
  have sibs: "\<exists>n v fty. ?fvs' ! k = (n, v) \<and> ftys ! k = (n, fty)
               \<and> rep_val env enc hmap mem' fty v (slice (?fo n) (gsz env enc fty) bs'')
               \<and> val_owned env enc mem' fty v (slice (?fo n) (gsz env enc fty) bs'')
               \<and> reach_blocks env enc mem' fty v (slice (?fo n) (gsz env enc fty) bs'') \<subseteq> ?F k
               \<and> ?F k \<subseteq> Rv - R1 - R2"
    if k: "k < length ftys" and k1: "k \<noteq> i1" and k2: "k \<noteq> i2" for k
  proof -
    obtain nk gty where ftyk: "ftys ! k = (nk, gty)" by (cases "ftys ! k")
    obtain vk where fvk: "fvs ! k = (nk, vk)" using names[OF k] ftyk by (cases "fvs ! k") simp
    have nkf: "nk \<noteq> f" using distinct_fst_nth_eq[OF dist k i1'] ftyk ftyi1 k1 by auto
    have nkg: "nk \<noteq> g" using distinct_fst_nth_eq[OF dist k i2'] ftyk ftyi2 k2 by auto
    have fvk': "?fvs' ! k = (nk, vk)" using nth'[of k] k lens fvk nkf nkg by simp
    have mok: "map_of ftys nk = Some gty"
      unfolding map_of_eq_Some_iff[OF dist] using nth_mem[OF k] ftyk by simp
    have bnd: "?fo nk + gsz env enc gty \<le> length bs"
      using field_offset_bound[OF mok, of env "enc_ptr_size enc" "\<lambda>_. 0"] lenbs by simp
    have d1: "?fo nk + gsz env enc gty \<le> ?fo f \<or> ?fo f + gsz env enc fty1 \<le> ?fo nk"
      using field_offset_disjoint[OF dist k i1' k1, where env = env and P = "enc_ptr_size enc" and sz = "\<lambda>_. 0"]
            ftyi1 ftyk by simp
    have d2: "?fo nk + gsz env enc gty \<le> ?fo g \<or> ?fo g + gsz env enc fty2 \<le> ?fo nk"
      using field_offset_disjoint[OF dist k i2' k2, where env = env and P = "enc_ptr_size enc" and sz = "\<lambda>_. 0"]
            ftyi2 ftyk by simp
    have sm: "slice (?fo nk) (gsz env enc gty) bs'' = slice (?fo nk) (gsz env enc gty) bs"
      by (rule same[OF d1 d2 bnd])
    let ?Rk = "reach_blocks env enc mem gty vk (slice (?fo nk) (gsz env enc gty) bs)"
    have zk: "zip fvs ftys ! k = ((nk, vk), (nk, gty))" using k lens fvk ftyk by simp
    have Fk: "?F k = ?Rk" unfolding fld_reach_def zk by simp
    have sub: "?Rk \<subseteq> Rv" unfolding Rv
      by (rule reach_blocks_Record_fld_nth[OF _ k fvk ftyk]) (use k lens in simp)
    have dj1: "?Rk \<inter> R1 = {}" using own_d[OF k i1' k1] unfolding Fk F1 .
    have dj2: "?Rk \<inter> R2 = {}" using own_d[OF k i2' k2] unfolding Fk F2 .
    have agree: "blocks_agree mem mem' ?Rk" by (rule frame[OF sub dj1 dj2])
    have repk: "rep_val env enc hmap mem gty vk (slice (?fo nk) (gsz env enc gty) bs)"
      using list_all2_nthD[OF flds, of k] k lens fvk ftyk by simp
    have r: "rep_val env enc hmap mem' gty vk (slice (?fo nk) (gsz env enc gty) bs'')"
      unfolding sm by (rule rep_val_frame[OF venc repk agree])
    have "zip fvs ftys ! k \<in> set (zip fvs ftys)" by (rule nth_mem) (unfold lz, rule k)
    then have o: "val_owned env enc mem gty vk (slice (?fo nk) (gsz env enc gty) bs)"
      using bspec[OF own_o, of "zip fvs ftys ! k"] unfolding zk by simp
    have o': "val_owned env enc mem' gty vk (slice (?fo nk) (gsz env enc gty) bs'')"
      unfolding sm val_owned_agree[OF agree] by (rule o)
    have re: "reach_blocks env enc mem' gty vk (slice (?fo nk) (gsz env enc gty) bs'') \<subseteq> ?F k"
      unfolding sm Fk using reach_blocks_agree[OF agree] by simp
    have in3: "?F k \<subseteq> Rv - R1 - R2" unfolding Fk using sub dj1 dj2 by blast
    show ?thesis using fvk' ftyk r o' re in3 by blast
  qed
  define A where "A k = (if k = i1 then Y1 else if k = i2 then Y2 else ?F k)" for k
  have el: "\<exists>n v fty. ?fvs' ! k = (n, v) \<and> ftys ! k = (n, fty)
               \<and> rep_val env enc hmap mem' fty v (slice (?fo n) (gsz env enc fty) bs'')
               \<and> val_owned env enc mem' fty v (slice (?fo n) (gsz env enc fty) bs'')
               \<and> reach_blocks env enc mem' fty v (slice (?fo n) (gsz env enc fty) bs'') \<subseteq> A k"
    if k: "k < length ftys" for k
  proof (cases "k = i1")
    case True
    show ?thesis unfolding True A_def using new_i1 ftyi1 rep1 own1 new1 by simp
  next
    case n1: False
    show ?thesis
    proof (cases "k = i2")
      case True
      show ?thesis unfolding True A_def using new_i2 ftyi2 rep2 own2 new2 i12 by simp
    next
      case False
      from sibs[OF k n1 False] show ?thesis unfolding A_def using n1 False by auto
    qed
  qed
  have Asub: "A k \<subseteq> Rv - R1 - R2" if "k < length ftys" "k \<noteq> i1" "k \<noteq> i2" for k
    using sibs[OF that] that by (auto simp: A_def)
  have disj: "A a \<inter> A b = {}" if a: "a < length ftys" and b: "b < length ftys" and ab: "a \<noteq> b" for a b
  proof -
    consider (s) "a \<noteq> i1" "a \<noteq> i2" "b \<noteq> i1" "b \<noteq> i2"
      | (a1) "a = i1" "b = i2" | (a2) "a = i2" "b = i1"
      | (a1s) "a = i1" "b \<noteq> i1" "b \<noteq> i2" | (a2s) "a = i2" "b \<noteq> i1" "b \<noteq> i2"
      | (b1s) "b = i1" "a \<noteq> i1" "a \<noteq> i2" | (b2s) "b = i2" "a \<noteq> i1" "a \<noteq> i2"
      using ab by blast
    then show ?thesis
    proof cases
      case s
      then show ?thesis using own_d[OF a b ab] by (simp add: A_def)
    next
      case a1
      then show ?thesis using y12 i12 by (simp add: A_def)
    next
      case a2
      then show ?thesis using y12 i12 by (auto simp: A_def)
    next
      case a1s
      from Asub[OF b a1s(2,3)] apart show ?thesis unfolding a1s(1) by (auto simp: A_def)
    next
      case a2s
      from Asub[OF b a2s(2,3)] apart i12 show ?thesis unfolding a2s(1) by (auto simp: A_def)
    next
      case b1s
      from Asub[OF a b1s(2,3)] apart show ?thesis unfolding b1s(1) by (auto simp: A_def)
    next
      case b2s
      from Asub[OF a b2s(2,3)] apart i12 show ?thesis unfolding b2s(1) by (auto simp: A_def)
    qed
  qed
  have lenbs'': "length bs'' = gsz env enc (CoreTy_Record ftys)" using len'' lenbs by simp
  note R = record_all[OF dist len' lenbs'' el disj]
  show "rep_val env enc hmap mem' (CoreTy_Record ftys) (CV_Record ?fvs') bs''" by (rule R(1))
  show "val_owned env enc mem' (CoreTy_Record ftys) (CV_Record ?fvs') bs''" by (rule R(2))
  have "(\<Union>k < length ftys. A k) \<subseteq> (Rv - R1 - R2) \<union> Y1 \<union> Y2"
  proof
    fix x assume "x \<in> (\<Union>k < length ftys. A k)"
    then obtain k where k: "k < length ftys" and x: "x \<in> A k" by blast
    show "x \<in> (Rv - R1 - R2) \<union> Y1 \<union> Y2"
    proof (cases "k = i1 \<or> k = i2")
      case True
      with x show ?thesis by (auto simp: A_def split: if_splits)
    next
      case False
      with Asub[OF k] x show ?thesis by blast
    qed
  qed
  with R(3) show "reach_blocks env enc mem' (CoreTy_Record ftys) (CV_Record ?fvs') bs'' \<subseteq> (Rv - R1 - R2) \<union> Y1 \<union> Y2"
    by blast
qed


(* Two fields of a record that owns what it reaches: their bytes are apart
   and they reach different blocks. *)
lemma two_fields_apart:
  assumes old: "rep_val env enc hmap mem (CoreTy_Record ftys) (CV_Record fvs) bs"
    and own: "val_owned env enc mem (CoreTy_Record ftys) (CV_Record fvs) bs"
    and fty1: "map_of ftys f = Some fty1" and fv1: "map_of fvs f = Some v1"
    and fty2: "map_of ftys g = Some fty2" and fv2: "map_of fvs g = Some v2" and fg: "f \<noteq> g"
  shows "field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f + gsz env enc fty1
           \<le> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys g
         \<or> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys g + gsz env enc fty2
           \<le> field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f"
    and "reach_blocks env enc mem fty1 v1
           (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys f) (gsz env enc fty1) bs)
         \<inter> reach_blocks env enc mem fty2 v2
           (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys g) (gsz env enc fty2) bs) = {}"
proof -
  let ?fo = "field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys"
  let ?F = "\<lambda>k. fld_reach env enc mem ftys bs (zip fvs ftys ! k)"
  from rep_val_Record_E[OF old] obtain
    dist: "distinct (map fst ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty v (slice (?fo n2) (gsz env enc fty) bs)) fvs ftys"
    by auto
  have lens: "length fvs = length ftys" using flds by (rule list_all2_lengthD)
  have names: "fst (fvs ! k) = fst (ftys ! k)" if k: "k < length ftys" for k
    using list_all2_nthD[OF flds, of k] k lens by (cases "fvs ! k"; cases "ftys ! k") auto
  from map_of_SomeD[OF fv1] obtain i1 where i1: "i1 < length fvs" and fvi1: "fvs ! i1 = (f, v1)"
    by (auto simp: in_set_conv_nth)
  from map_of_SomeD[OF fv2] obtain i2 where i2: "i2 < length fvs" and fvi2: "fvs ! i2 = (g, v2)"
    by (auto simp: in_set_conv_nth)
  have i1': "i1 < length ftys" and i2': "i2 < length ftys" using i1 i2 lens by simp_all
  have i12: "i1 \<noteq> i2" using fvi1 fvi2 fg by auto
  have "fst (ftys ! i1) = f" using names[OF i1'] fvi1 by simp
  then have ftyi1: "ftys ! i1 = (f, fty1)" using map_of_nth_distinct[OF dist i1'] fty1 by simp
  have "fst (ftys ! i2) = g" using names[OF i2'] fvi2 by simp
  then have ftyi2: "ftys ! i2 = (g, fty2)" using map_of_nth_distinct[OF dist i2'] fty2 by simp
  show "?fo f + gsz env enc fty1 \<le> ?fo g \<or> ?fo g + gsz env enc fty2 \<le> ?fo f"
    using field_offset_disjoint[OF dist i1' i2' i12, where env = env and P = "enc_ptr_size enc" and sz = "\<lambda>_. 0"]
          ftyi1 ftyi2 by simp
  have lz: "length (zip fvs ftys) = length ftys" using lens by simp
  note own_d = conjunct1[OF own[unfolded val_owned.simps CoreType.case lz], rule_format]
  have zi1: "zip fvs ftys ! i1 = ((f, v1), (f, fty1))" using i1 i1' fvi1 ftyi1 by simp
  have zi2: "zip fvs ftys ! i2 = ((g, v2), (g, fty2))" using i2 i2' fvi2 ftyi2 by simp
  have F1: "?F i1 = reach_blocks env enc mem fty1 v1 (slice (?fo f) (gsz env enc fty1) bs)"
    unfolding fld_reach_def zi1 by simp
  have F2: "?F i2 = reach_blocks env enc mem fty2 v2 (slice (?fo g) (gsz env enc fty2) bs)"
    unfolding fld_reach_def zi2 by simp
  show "reach_blocks env enc mem fty1 v1 (slice (?fo f) (gsz env enc fty1) bs)
        \<inter> reach_blocks env enc mem fty2 v2 (slice (?fo g) (gsz env enc fty2) bs) = {}"
    using own_d[OF i1' i2' i12] unfolding F1 F2 .
qed


section \<open>A fixed array, from its elements\<close>

lemma fixed_array_all:
  assumes fx: "dims_all_fixed dims" and match: "sizes_match_dims sizes dims"
    and dom: "fmdom elems' = fset_of_list (all_indices sizes)"
    and len: "length bs'' = gsz env enc elemTy * sizes_count sizes"
    and el: "\<And>idx v. fmlookup elems' idx = Some v \<Longrightarrow>
               rep_val env enc hmap mem' elemTy v
                 (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs'')
               \<and> val_owned env enc mem' elemTy v
                 (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs'')
               \<and> reach_blocks env enc mem' elemTy v
                 (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs'') \<subseteq> A idx"
    and disj: "\<And>i j u w. fmlookup elems' i = Some u \<Longrightarrow> fmlookup elems' j = Some w \<Longrightarrow> i \<noteq> j
                 \<Longrightarrow> A i \<inter> A j = {}"
  shows "rep_val env enc hmap mem' (CoreTy_Array elemTy dims) (CV_Array al sizes elems') bs''"
    and "val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al sizes elems') bs''"
    and "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al sizes elems') bs''
         \<subseteq> (\<Union>idx \<in> {i. fmlookup elems' i \<noteq> None}. A idx)"
proof -
  show "rep_val env enc hmap mem' (CoreTy_Array elemTy dims) (CV_Array al sizes elems') bs''"
    by (rule rep_val_FixedArray_I[OF fx match dom len]) (use el in blast)
  show "val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al sizes elems') bs''"
    unfolding val_owned.simps CoreType.case if_P[OF fx]
  proof (intro conjI allI impI)
    fix i u j w assume i: "fmlookup elems' i = Some u" and j: "fmlookup elems' j = Some w" and ij: "i \<noteq> j"
    from el[OF i] el[OF j] disj[OF i j ij]
    show "reach_blocks env enc mem' elemTy u (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs'')
          \<inter> reach_blocks env enc mem' elemTy w (slice (elem_offset (gsz env enc elemTy) sizes j) (gsz env enc elemTy) bs'')
          = {}" by blast
  next
    fix idx v assume "fmlookup elems' idx = Some v"
    from el[OF this]
    show "val_owned env enc mem' elemTy v (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs'')"
      by blast
  qed
  show "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al sizes elems') bs''
         \<subseteq> (\<Union>idx \<in> {i. fmlookup elems' i \<noteq> None}. A idx)"
    unfolding reach_blocks.simps CoreType.case if_P[OF fx] using el by fastforce
qed

(* A fixed array with the elements i1 and i2 replaced. *)
lemma two_FixedArray_step:
  fixes bs bs'' :: "MByte list"
  assumes venc: "valid_encoding enc"
    and old: "rep_val env enc hmap mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and own: "val_owned env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and fx: "dims_all_fixed dims"
    and lk1: "fmlookup elems i1 = Some v1" and lk2: "fmlookup elems i2 = Some v2" and i12: "i1 \<noteq> i2"
    and R1: "R1 = reach_blocks env enc mem elemTy v1
                    (slice (elem_offset (gsz env enc elemTy) sizes i1) (gsz env enc elemTy) bs)"
    and R2: "R2 = reach_blocks env enc mem elemTy v2
                    (slice (elem_offset (gsz env enc elemTy) sizes i2) (gsz env enc elemTy) bs)"
    and Rv: "Rv = reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and sib: "\<And>i u. i \<noteq> i1 \<Longrightarrow> i \<noteq> i2 \<Longrightarrow> fmlookup elems i = Some u \<Longrightarrow>
                slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs''
                  = slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs
                \<and> blocks_agree mem mem'
                     (reach_blocks env enc mem elemTy u (slice (elem_offset (gsz env enc elemTy) sizes i) (gsz env enc elemTy) bs))"
    and len'': "length bs'' = length bs"
    and rep1: "rep_val env enc hmap mem' elemTy w1
                 (slice (elem_offset (gsz env enc elemTy) sizes i1) (gsz env enc elemTy) bs'')"
    and own1: "val_owned env enc mem' elemTy w1
                 (slice (elem_offset (gsz env enc elemTy) sizes i1) (gsz env enc elemTy) bs'')"
    and new1: "reach_blocks env enc mem' elemTy w1
                 (slice (elem_offset (gsz env enc elemTy) sizes i1) (gsz env enc elemTy) bs'') \<subseteq> Y1"
    and rep2: "rep_val env enc hmap mem' elemTy w2
                 (slice (elem_offset (gsz env enc elemTy) sizes i2) (gsz env enc elemTy) bs'')"
    and own2: "val_owned env enc mem' elemTy w2
                 (slice (elem_offset (gsz env enc elemTy) sizes i2) (gsz env enc elemTy) bs'')"
    and new2: "reach_blocks env enc mem' elemTy w2
                 (slice (elem_offset (gsz env enc elemTy) sizes i2) (gsz env enc elemTy) bs'') \<subseteq> Y2"
    and y12: "Y1 \<inter> Y2 = {}" and apart: "(Y1 \<union> Y2) \<inter> (Rv - R1 - R2) = {}"
  shows "rep_val env enc hmap mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes (fmupd i2 w2 (fmupd i1 w1 elems))) bs''"
    and "val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes (fmupd i2 w2 (fmupd i1 w1 elems))) bs''"
    and "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes (fmupd i2 w2 (fmupd i1 w1 elems))) bs''
         \<subseteq> (Rv - R1 - R2) \<union> Y1 \<union> Y2"
proof -
  let ?esz = "gsz env enc elemTy"
  let ?sl = "\<lambda>i. slice (elem_offset ?esz sizes i) ?esz bs" and ?sl'' = "\<lambda>i. slice (elem_offset ?esz sizes i) ?esz bs''"
  let ?R = "\<lambda>i u. reach_blocks env enc mem elemTy u (?sl i)"
  let ?elems' = "fmupd i2 w2 (fmupd i1 w1 elems)"
  note E = rep_val_FixedArray_E[OF old fx]
  have match: "sizes_match_dims sizes dims" using old by simp
  note own_f = own[unfolded val_owned.simps CoreType.case if_P[OF fx]]
  note odisj = conjunct1[OF own_f, rule_format] and oowns = conjunct2[OF own_f, rule_format]
  have d1: "i1 |\<in>| fmdom elems" using lk1 by (rule fmdomI)
  have d2: "i2 |\<in>| fmdom elems" using lk2 by (rule fmdomI)
  have dom: "fmdom ?elems' = fset_of_list (all_indices sizes)"
    using E(2) d1 d2 by (simp add: finsert_absorb)
  have len: "length bs'' = ?esz * sizes_count sizes" using len'' E(3) by simp
  define A where "A i = (if i = i1 then Y1 else if i = i2 then Y2 else (case fmlookup elems i of Some u \<Rightarrow> ?R i u | None \<Rightarrow> {}))" for i
  have sibA: "A i \<subseteq> Rv - R1 - R2" if n1: "i \<noteq> i1" and n2: "i \<noteq> i2" for i
  proof (cases "fmlookup elems i")
    case None
    then show ?thesis using n1 n2 by (simp add: A_def)
  next
    case (Some u)
    have "?R i u \<subseteq> Rv" unfolding Rv by (rule reach_blocks_FixedArray_elem[OF fx Some])
    moreover have "?R i u \<inter> R1 = {}" unfolding R1 by (rule odisj[OF Some lk1 n1])
    moreover have "?R i u \<inter> R2 = {}" unfolding R2 by (rule odisj[OF Some lk2 n2])
    ultimately show ?thesis using Some n1 n2 by (auto simp: A_def)
  qed
  have el: "rep_val env enc hmap mem' elemTy v (?sl'' idx) \<and> val_owned env enc mem' elemTy v (?sl'' idx)
            \<and> reach_blocks env enc mem' elemTy v (?sl'' idx) \<subseteq> A idx"
    if lk: "fmlookup ?elems' idx = Some v" for idx v
  proof (cases "idx = i2")
    case True
    with lk have "v = w2" by simp
    then show ?thesis unfolding True A_def using rep2 own2 new2 i12 by simp
  next
    case n2: False
    show ?thesis
    proof (cases "idx = i1")
      case True
      with lk n2 have "v = w1" by simp
      then show ?thesis unfolding True A_def using rep1 own1 new1 by simp
    next
      case n1: False
      from lk n1 n2 have lk0: "fmlookup elems idx = Some v" by simp
      note S = sib[OF n1 n2 lk0]
      note sm = conjunct1[OF S] and ag = conjunct2[OF S]
      have r: "rep_val env enc hmap mem' elemTy v (?sl'' idx)"
        unfolding sm by (rule rep_val_frame[OF venc E(4)[OF lk0] ag])
      have o: "val_owned env enc mem' elemTy v (?sl'' idx)"
        unfolding sm val_owned_agree[OF ag] by (rule oowns[OF lk0])
      have re: "reach_blocks env enc mem' elemTy v (?sl'' idx) \<subseteq> A idx"
        unfolding sm reach_blocks_agree[OF ag] using n1 n2 lk0 by (simp add: A_def)
      show ?thesis using r o re by blast
    qed
  qed
  have disj: "A i \<inter> A j = {}" if li: "fmlookup ?elems' i = Some u" and lj: "fmlookup ?elems' j = Some w" and ij: "i \<noteq> j"
    for i j u w
  proof -
    consider (s) "i \<noteq> i1" "i \<noteq> i2" "j \<noteq> i1" "j \<noteq> i2"
      | (a1) "i = i1" "j = i2" | (a2) "i = i2" "j = i1"
      | (a1s) "i = i1" "j \<noteq> i1" "j \<noteq> i2" | (a2s) "i = i2" "j \<noteq> i1" "j \<noteq> i2"
      | (b1s) "j = i1" "i \<noteq> i1" "i \<noteq> i2" | (b2s) "j = i2" "i \<noteq> i1" "i \<noteq> i2"
      using ij by blast
    then show ?thesis
    proof cases
      case s
      from li s have li0: "fmlookup elems i = Some u" by simp
      from lj s have lj0: "fmlookup elems j = Some w" by simp
      show ?thesis using odisj[OF li0 lj0 ij] s li0 lj0 by (simp add: A_def)
    next
      case a1
      then show ?thesis using y12 i12 by (simp add: A_def)
    next
      case a2
      then show ?thesis using y12 i12 by (auto simp: A_def)
    next
      case a1s
      from sibA[OF a1s(2,3)] apart show ?thesis unfolding a1s(1) by (auto simp: A_def)
    next
      case a2s
      from sibA[OF a2s(2,3)] apart i12 show ?thesis unfolding a2s(1) by (auto simp: A_def)
    next
      case b1s
      from sibA[OF b1s(2,3)] apart show ?thesis unfolding b1s(1) by (auto simp: A_def)
    next
      case b2s
      from sibA[OF b2s(2,3)] apart i12 show ?thesis unfolding b2s(1) by (auto simp: A_def)
    qed
  qed
  note R = fixed_array_all[OF fx match dom len el disj, where al = al']
  show "rep_val env enc hmap mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes ?elems') bs''" by (rule R(1))
  show "val_owned env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes ?elems') bs''" by (rule R(2))
  have "(\<Union>idx \<in> {i. fmlookup ?elems' i \<noteq> None}. A idx) \<subseteq> (Rv - R1 - R2) \<union> Y1 \<union> Y2"
  proof
    fix x assume "x \<in> (\<Union>idx \<in> {i. fmlookup ?elems' i \<noteq> None}. A idx)"
    then obtain k where x: "x \<in> A k" by blast
    show "x \<in> (Rv - R1 - R2) \<union> Y1 \<union> Y2"
    proof (cases "k = i1")
      case True
      with x have "x \<in> Y1" by (simp add: A_def)
      then show ?thesis by blast
    next
      case n1: False
      show ?thesis
      proof (cases "k = i2")
        case True
        with x i12 have "x \<in> Y2" by (simp add: A_def)
        then show ?thesis by blast
      next
        case False
        from sibA[OF n1 False] x show ?thesis by blast
      qed
    qed
  qed
  note sub = this
  from R(3) sub show "reach_blocks env enc mem' (CoreTy_Array elemTy dims) (CV_Array al' sizes ?elems') bs''
         \<subseteq> (Rv - R1 - R2) \<union> Y1 \<union> Y2" by (rule subset_trans)
qed

end
