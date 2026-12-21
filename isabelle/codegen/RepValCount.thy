theory RepValCount
  imports PlaceOf "../interpreter/TypeSoundnessHelpers1"
begin

(* ========================================================================== *)
(* How many blocks a value owns                                               *)
(* (minic/DESIGN.md, section 4)                                               *)
(* ========================================================================== *)

(* The update lemmas of the simulation bound what a cell reaches after a
   change from above: it reaches no more than it did (and what the new part
   reaches). That no block was lost is the bound from below, and it comes
   from counting. The number of blocks that a value reaches, when it owns
   them as a tree (val_owned), does not depend on the memory or on the
   bytes: it is the number of its arrays that have a data block, which are
   the arrays with a dimension that is not fixed and with at least one
   element (nblk, a function of the type and the Core value). So

     - reach_card: a represented value that owns what it reaches reaches
       exactly nblk blocks;
     - nblk_update: Core's update of a value at a path changes the number
       by the difference between the new part and the old one.

   A set of blocks that is inside another finite one and has as many
   elements is the same set. *)


section \<open>The number of blocks\<close>

function nblk :: "CoreTyEnv \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> nat" where
  "nblk env ty (CV_Record fvs) =
    (case ty of
       CoreTy_Record ftys \<Rightarrow> sum_list (map (\<lambda>((n1, v), (n2, fty)). nblk env fty v) (zip fvs ftys))
     | _ \<Rightarrow> 0)"
| "nblk env ty (CV_Variant ctor payload) =
    (case ty of
       CoreTy_Datatype dt args \<Rightarrow>
         (case fmlookup (TE_DataCtors env) ctor of
            Some (dt2, tyvars, payloadTy) \<Rightarrow> nblk env (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
          | None \<Rightarrow> 0)
     | _ \<Rightarrow> 0)"
| "nblk env ty (CV_Array al sizes elems) =
    (case ty of
       CoreTy_Array elemTy dims \<Rightarrow>
         (if dims_all_fixed dims \<or> sizes_count sizes = 0 then 0 else 1)
         + (\<Sum>idx \<in> fset (fmdom elems). nblk env elemTy (the (fmlookup elems idx)))
     | _ \<Rightarrow> 0)"
| "nblk env ty (CV_Bool b) = 0"
| "nblk env ty (CV_FiniteInt s b i) = 0"
| "nblk env ty (CV_Int i) = 0"
| "nblk env ty (CV_Real r) = 0"
| "nblk env ty (CV_Extern n l h) = 0"
  by pat_completeness auto

termination
proof (relation "measure (\<lambda>(env, ty, v). size v)")
  fix env :: CoreTyEnv and ty :: CoreType and al sizes and elems :: "(int list, CoreValue) fmap"
    and elemTy :: CoreType and dims idx
  assume "idx \<in> fset (fmdom elems)"
  then obtain v where lk: "fmlookup elems idx = Some v" by (auto simp: fmlookup_dom_iff)
  from size_array_lookup[OF lk, of al sizes]
  show "((env, elemTy, the (fmlookup elems idx)), (env, ty, CV_Array al sizes elems))
          \<in> measure (\<lambda>(env, ty, v). size v)"
    using lk by simp
qed (auto dest!: set_zip_leftD intro: size_record_field' size_array_lookup')

lemma nblk_Variant_payload:
  "fmlookup (TE_DataCtors env) ctor = Some (dt2, tyvars, payloadTy) \<Longrightarrow>
   nblk env (CoreTy_Datatype dt args) (CV_Variant ctor payload)
   = nblk env (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload"
  by simp


section \<open>Sets that are apart\<close>

lemma card_Union_list:
  assumes "\<And>i j. i < length xs \<Longrightarrow> j < length xs \<Longrightarrow> i \<noteq> j \<Longrightarrow> f (xs ! i) \<inter> f (xs ! j) = {}"
    and "\<And>x. x \<in> set xs \<Longrightarrow> finite (f x)"
  shows "finite (\<Union> (set (map f xs))) \<and> card (\<Union> (set (map f xs))) = sum_list (map (\<lambda>x. card (f x)) xs)"
  using assms
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have d: "f (xs ! i) \<inter> f (xs ! j) = {}" if "i < length xs" "j < length xs" "i \<noteq> j" for i j
    using Cons.prems(1)[of "Suc i" "Suc j"] that by simp
  have fin: "finite (f y)" if "y \<in> set xs" for y using Cons.prems(2)[of y] that by simp
  note IH = Cons.IH[OF d fin]
  have apart: "f x \<inter> \<Union> (set (map f xs)) = {}"
  proof -
    have "f x \<inter> f y = {}" if y: "y \<in> set xs" for y
    proof -
      from y obtain j where j: "j < length xs" and yj: "y = xs ! j" by (auto simp: in_set_conv_nth)
      from Cons.prems(1)[of 0 "Suc j"] j show ?thesis unfolding yj by simp
    qed
    then show ?thesis by auto
  qed
  have fx: "finite (f x)" using Cons.prems(2)[of x] by simp
  have "\<Union> (set (map f (x # xs))) = f x \<union> \<Union> (set (map f xs))" by simp
  moreover have "card (f x \<union> \<Union> (set (map f xs))) = card (f x) + card (\<Union> (set (map f xs)))"
    by (rule card_Un_disjoint[OF fx conjunct1[OF IH] apart])
  ultimately show ?case using IH fx by simp
qed

(* The same for the elements of an array. *)
lemma card_elems:
  fixes elems :: "(int list, CoreValue) fmap"
  assumes each: "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow> finite (g idx v) \<and> card (g idx v) = c v"
    and disj: "\<And>idx1 v1 idx2 v2. fmlookup elems idx1 = Some v1 \<Longrightarrow> fmlookup elems idx2 = Some v2
                 \<Longrightarrow> idx1 \<noteq> idx2 \<Longrightarrow> g idx1 v1 \<inter> g idx2 v2 = {}"
  shows "finite (\<Union> {g idx v | idx v. fmlookup elems idx = Some v})
         \<and> card (\<Union> {g idx v | idx v. fmlookup elems idx = Some v})
             = (\<Sum>idx \<in> fset (fmdom elems). c (the (fmlookup elems idx)))"
proof -
  let ?I = "fset (fmdom elems)" and ?A = "\<lambda>idx. g idx (the (fmlookup elems idx))"
  have lk: "\<exists>v. fmlookup elems idx = Some v" if "idx \<in> ?I" for idx
    using that by (auto simp: fmlookup_dom_iff)
  have eq: "\<Union> {g idx v | idx v. fmlookup elems idx = Some v} = \<Union> (?A ` ?I)"
  proof (intro set_eqI iffI)
    fix b assume "b \<in> \<Union> {g idx v | idx v. fmlookup elems idx = Some v}"
    then obtain idx v where l: "fmlookup elems idx = Some v" and b: "b \<in> g idx v" by blast
    from l have "idx \<in> ?I" by (auto intro: fmdomI)
    with l b show "b \<in> \<Union> (?A ` ?I)" by force
  next
    fix b assume "b \<in> \<Union> (?A ` ?I)"
    then obtain idx where i: "idx \<in> ?I" and b: "b \<in> ?A idx" by blast
    from lk[OF i] obtain v where l: "fmlookup elems idx = Some v" by blast
    with b show "b \<in> \<Union> {g idx v | idx v. fmlookup elems idx = Some v}" by auto
  qed
  have fin: "\<forall>idx \<in> ?I. finite (?A idx)"
  proof
    fix idx assume "idx \<in> ?I"
    from lk[OF this] obtain v where l: "fmlookup elems idx = Some v" by blast
    from each[OF l] show "finite (?A idx)" using l by simp
  qed
  have dj: "\<forall>i \<in> ?I. \<forall>j \<in> ?I. i \<noteq> j \<longrightarrow> ?A i \<inter> ?A j = {}"
  proof (intro ballI impI)
    fix i j assume "i \<in> ?I" "j \<in> ?I" and ne: "i \<noteq> j"
    from lk[OF this(1)] lk[OF this(2)] obtain vi vj where li: "fmlookup elems i = Some vi"
      and lj: "fmlookup elems j = Some vj" by blast
    from disj[OF li lj ne] show "?A i \<inter> ?A j = {}" using li lj by simp
  qed
  have c: "card (\<Union> (?A ` ?I)) = (\<Sum>idx \<in> ?I. card (?A idx))"
    by (rule card_UN_disjoint[OF finite_fset fin dj])
  have s: "(\<Sum>idx \<in> ?I. card (?A idx)) = (\<Sum>idx \<in> ?I. c (the (fmlookup elems idx)))"
  proof (rule sum.cong[OF refl])
    fix idx assume "idx \<in> ?I"
    from lk[OF this] obtain v where l: "fmlookup elems idx = Some v" by blast
    from each[OF l] show "card (?A idx) = c (the (fmlookup elems idx))" using l by simp
  qed
  have "finite (\<Union> (?A ` ?I))" using fin by simp
  then show ?thesis unfolding eq using c s by simp
qed


section \<open>A value that owns what it reaches reaches nblk blocks\<close>

theorem reach_card:
  assumes venc: "valid_encoding enc"
    and "rep_val env enc hmap mem ty v bs" and "val_owned env enc mem ty v bs"
  shows "finite (reach_blocks env enc mem ty v bs) \<and> card (reach_blocks env enc mem ty v bs) = nblk env ty v"
  using assms(2,3)
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  from rep_val_Record_E[OF CV_Record.prems(1)] obtain ftys where
    ty: "ty = CoreTy_Record ftys"
    and flds: "list_all2 (\<lambda>(n1, w) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty w
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) fvs ftys"
    by blast
  let ?f = "\<lambda>((n1, w), (n2, fty)). reach_blocks env enc mem fty w
              (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
  have fr: "fld_reach env enc mem ftys bs = ?f" by (auto simp: fld_reach_def fun_eq_iff)
  note O = CV_Record.prems(2)[unfolded ty val_owned.simps CoreType.case fr]
  note O1 = O[THEN conjunct1, rule_format] and O2 = O[THEN conjunct2, rule_format]
  have disj: "?f (zip fvs ftys ! i) \<inter> ?f (zip fvs ftys ! j) = {}"
    if "i < length (zip fvs ftys)" "j < length (zip fvs ftys)" "i \<noteq> j" for i j
    by (rule O1[OF that])
  have each: "finite (?f x) \<and> card (?f x) = (case x of ((n1, w), (n2, fty)) \<Rightarrow> nblk env fty w)"
    if x: "x \<in> set (zip fvs ftys)" for x
  proof -
    obtain n1 w n2 fty where xe: "x = ((n1, w), (n2, fty))" by (cases x) auto
    have in_fvs: "(n1, w) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
    let ?sl = "slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs"
    have r: "rep_val env enc hmap mem fty w ?sl"
      using flds[unfolded list_all2_iff] x[unfolded xe] by auto
    have o: "val_owned env enc mem fty w ?sl"
      using O2[OF x[unfolded xe]] by simp
    from CV_Record.IH[OF in_fvs snds_pair r o] show ?thesis unfolding xe by simp
  qed
  have fin: "finite (?f x)" if "x \<in> set (zip fvs ftys)" for x using each[OF that] by blast
  note C = card_Union_list[of "zip fvs ftys" ?f, OF disj fin]
  have s: "sum_list (map (\<lambda>x. card (?f x)) (zip fvs ftys))
           = sum_list (map (\<lambda>((n1, v), (n2, fty)). nblk env fty v) (zip fvs ftys))"
    by (rule arg_cong[of _ _ sum_list], rule map_cong[OF refl]) (use each in auto)
  show ?case unfolding ty reach_blocks.simps(1) CoreType.case nblk.simps(1) using C s by simp
next
  case (CV_Variant ctor payload)
  from rep_val_Variant_E[OF CV_Variant.prems(1)] obtain dt args tyvars payloadTy where
    ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)"
    and lens: "length tyvars = length args" and ctor_in: "ctor \<in> set (dt_ctors env dt)"
    and len: "length bs = gsz env enc (CoreTy_Datatype dt args)"
    and tag: "take (tag_size env dt) bs = encode_val enc (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor)))"
    and r: "rep_val env enc hmap mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    by blast
  have o: "val_owned env enc mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    using CV_Variant.prems(2)[unfolded ty] by (simp add: lk)
  show ?case unfolding ty reach_blocks_Variant_payload[OF lk] nblk_Variant_payload[OF lk]
    by (rule CV_Variant.IH[OF r o])
next
  case (CV_Array al sizes elems)
  from rep_val_Array_E[OF CV_Array.prems(1)] obtain elemTy dims where
    ty: "ty = CoreTy_Array elemTy dims"
    and match: "sizes_match_dims sizes dims" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    by blast
  note R = CV_Array.prems(1)[unfolded ty]
  note W = CV_Array.prems(2)[unfolded ty]
  let ?esz = "gsz env enc elemTy"
  let ?c = "nblk env elemTy"
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    let ?g = "\<lambda>idx w. reach_blocks env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)"
    note O = W[unfolded val_owned.simps CoreType.case if_P[OF True]]
    have each: "finite (?g idx w) \<and> card (?g idx w) = ?c w" if lk: "fmlookup elems idx = Some w" for idx w
    proof -
      have r: "rep_val env enc hmap mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)"
        by (rule rep_val_FixedArray_E(4)[OF R True lk])
      have o: "val_owned env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)"
        by (rule O[THEN conjunct2, rule_format, OF lk])
      show ?thesis by (rule CV_Array.IH[OF fmran'I[OF lk] r o])
    qed
    have disj: "?g idx1 v1 \<inter> ?g idx2 v2 = {}"
      if "fmlookup elems idx1 = Some v1" "fmlookup elems idx2 = Some v2" "idx1 \<noteq> idx2" for idx1 v1 idx2 v2
      by (rule O[THEN conjunct1, rule_format, OF that])
    note C = card_elems[of elems ?g ?c, OF each disj]
    have re: "reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs
              = \<Union> {?g idx v | idx v. fmlookup elems idx = Some v}"
      using True by simp
    have nb: "nblk env (CoreTy_Array elemTy dims) (CV_Array al sizes elems)
              = (\<Sum>idx \<in> fset (fmdom elems). ?c (the (fmlookup elems idx)))"
      using True by simp
    show ?thesis unfolding ty re nb by (rule C)
  next
    case False
    from rep_val_Desc_E[OF R False] obtain p where
      D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
         "sizes_valid sizes" "sizes_count sizes < u64_max" "gsz env enc elemTy * sizes_count sizes < u64_max"
         "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
      and D8: "take (enc_ptr_size enc) bs = encode_ptr enc p"
      and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
      and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                         (?esz * sizes_count sizes) data
                         \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                              rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
      by blast
    have dp: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some p"
      unfolding D8 by (rule decode_ptr_encode_ptr[OF venc])
    show ?thesis
    proof (cases "sizes_count sizes = 0")
      case True
      have pn: "p = MP_Null" by (rule empty[OF True])
      have "fmlookup elems idx = None" for idx by (rule no_elems_of_count_0[OF dom True])
      then have de: "fmdom elems = {||}" by (metis fmdom_notD fmdom_notI fempty_iff fset_eqI)
      have re0: "reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs = {}"
        using False dp pn by simp
      have nb0: "nblk env (CoreTy_Array elemTy dims) (CV_Array al sizes elems) = 0"
        using True de by simp
      show ?thesis unfolding ty re0 nb0 by simp
    next
      case nz: False
      from nonempty[OF nz] obtain data where
        reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data"
        and reps: "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow>
                     rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
        by blast
      from reg have rd: "mem_read mem p (?esz * sizes_count sizes) = Some data"
        unfolding data_region_ok_def by blast
      from mem_read_Some_block[OF rd] obtain blk off where p: "p = MP_Addr blk off" by blast
      let ?g = "\<lambda>idx w. reach_blocks env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data)"
      note O = W[unfolded val_owned.simps CoreType.case if_not_P[OF False] dp p option.case MPtr.case
                   if_not_P[OF nz] rd[unfolded p]]
      have nb: "blk \<notin> ?g idx w" if "fmlookup elems idx = Some w" for idx w
        by (rule O[THEN conjunct1, rule_format, OF that])
      have disj: "?g idx1 v1 \<inter> ?g idx2 v2 = {}"
        if "fmlookup elems idx1 = Some v1" "fmlookup elems idx2 = Some v2" "idx1 \<noteq> idx2" for idx1 v1 idx2 v2
        by (rule O[THEN conjunct2, THEN conjunct1, rule_format, OF that])
      have each: "finite (?g idx w) \<and> card (?g idx w) = ?c w" if lk: "fmlookup elems idx = Some w" for idx w
      proof -
        have o: "val_owned env enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data)"
          by (rule O[THEN conjunct2, THEN conjunct2, rule_format, OF lk])
        show ?thesis by (rule CV_Array.IH[OF fmran'I[OF lk] reps[OF lk] o])
      qed
      define U where "U = \<Union> {?g idx v | idx v. fmlookup elems idx = Some v}"
      define n where "n = (\<Sum>idx \<in> fset (fmdom elems). ?c (the (fmlookup elems idx)))"
      note C = card_elems[of elems ?g ?c, OF each disj, folded U_def n_def]
      have nbU: "blk \<notin> U" unfolding U_def using nb by blast
      have re: "reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs = insert blk U"
        unfolding U_def using False dp p rd by simp
      have nbn: "nblk env (CoreTy_Array elemTy dims) (CV_Array al sizes elems) = Suc n"
        unfolding n_def using False nz by simp
      have fU: "finite U" by (rule C[THEN conjunct1])
      have cU: "card U = n" by (rule C[THEN conjunct2])
      have "finite (insert blk U) \<and> card (insert blk U) = Suc n"
        using fU cU card_insert_disjoint[OF fU nbU] by simp
      then show ?thesis unfolding ty re nbn .
    qed
  qed
qed simp_all


section \<open>The number of blocks after an update\<close>

lemma sum_list_update_nat:
  fixes xs :: "nat list"
  shows "i < length xs \<Longrightarrow> sum_list (xs[i := y]) + xs ! i = sum_list xs + y"
proof (induction xs arbitrary: i)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases i)
    case 0
    then show ?thesis by simp
  next
    case (Suc k)
    with Cons.prems have "k < length xs" by simp
    from Cons.IH[OF this] show ?thesis unfolding Suc by simp
  qed
qed

(* The field f of a record value and of its type are at the same index. *)
lemma record_field_index:
  assumes "list_all2 (\<lambda>(n1, w) (n2, fty). n1 = n2 \<and> P w fty) fvs ftys"
    and "map_of fvs f = Some v1" and "map_of ftys f = Some fty"
  shows "\<exists>i. i < length fvs \<and> i < length ftys \<and> fvs ! i = (f, v1) \<and> ftys ! i = (f, fty)
             \<and> AList.update f w1 fvs = fvs[i := (f, w1)]"
  using assms
proof (induction fvs ftys rule: list_all2_induct)
  case Nil
  then show ?case by simp
next
  case (Cons x xs y ys)
  obtain n1 w where x: "x = (n1, w)" by (cases x)
  obtain n2 ft where y: "y = (n2, ft)" by (cases y)
  from Cons.hyps(1) have n: "n1 = n2" unfolding x y by simp
  show ?case
  proof (cases "n1 = f")
    case True
    from Cons.prems(1) have "w = v1" unfolding x True by simp
    moreover from Cons.prems(2) have "ft = fty" unfolding y n[symmetric] True by simp
    ultimately show ?thesis unfolding x y n[symmetric] True by (intro exI[of _ 0]) simp
  next
    case False
    from Cons.prems(1) have m1: "map_of xs f = Some v1" unfolding x using False by simp
    from Cons.prems(2) have m2: "map_of ys f = Some fty" unfolding y n[symmetric] using False by simp
    from Cons.IH[OF m1 m2] obtain i where i: "i < length xs" "i < length ys" "xs ! i = (f, v1)"
      "ys ! i = (f, fty)" "AList.update f w1 xs = xs[i := (f, w1)]" by blast
    show ?thesis unfolding x y using i False by (intro exI[of _ "Suc i"]) simp
  qed
qed

(* One step of a path. *)
lemma nblk_step:
  assumes vt: "value_has_type env v ty" and tp: "type_at_path env ty [s] = Some ty1"
    and sg: "step_get v s = Some v1" and sp: "step_put v s w1 = Some w"
  shows "nblk env ty w + nblk env ty1 v1 = nblk env ty v + nblk env ty1 w1"
proof (cases s)
  case (LVPath_RecordProj f)
  from sg obtain fvs where v: "v = CV_Record fvs" unfolding LVPath_RecordProj by (cases v) auto
  from tp obtain ftys where ty: "ty = CoreTy_Record ftys" unfolding LVPath_RecordProj by (cases ty) auto
  from tp have fty: "map_of ftys f = Some ty1" unfolding LVPath_RecordProj ty by (auto split: option.splits)
  from sg have fv: "map_of fvs f = Some v1" unfolding LVPath_RecordProj v by simp
  from sp have w: "w = CV_Record (AList.update f w1 fvs)" unfolding LVPath_RecordProj v using fv by simp
  have typed: "list_all2 (\<lambda>(n1, w) (n2, fty). n1 = n2 \<and> value_has_type env w fty) fvs ftys"
    using vt[unfolded ty v] by simp
  from record_field_index[OF typed fv fty, of w1] obtain i where i: "i < length fvs" "i < length ftys"
    and fi: "fvs ! i = (f, v1)" and ti: "ftys ! i = (f, ty1)"
    and up: "AList.update f w1 fvs = fvs[i := (f, w1)]" by blast
  let ?h = "\<lambda>((n1, v), (n2, fty)). nblk env fty v"
  have z: "zip (fvs[i := (f, w1)]) ftys = (zip fvs ftys)[i := ((f, w1), (f, ty1))]"
    using zip_update[of fvs i "(f, w1)" ftys "(f, ty1)"] ti i by (simp add: list_update_id[of ftys i, unfolded ti])
  have iz: "i < length (map ?h (zip fvs ftys))" using i by simp
  have "sum_list ((map ?h (zip fvs ftys))[i := nblk env ty1 w1]) + (map ?h (zip fvs ftys)) ! i
        = sum_list (map ?h (zip fvs ftys)) + nblk env ty1 w1"
    by (rule sum_list_update_nat[OF iz])
  moreover have "(map ?h (zip fvs ftys)) ! i = nblk env ty1 v1" using i fi ti by simp
  moreover have "map ?h (zip (fvs[i := (f, w1)]) ftys) = (map ?h (zip fvs ftys))[i := nblk env ty1 w1]"
    unfolding z by (simp add: map_update)
  ultimately show ?thesis unfolding w v ty up by simp
next
  case (LVPath_VariantProj c)
  from sg obtain ctor payload where v: "v = CV_Variant ctor payload" unfolding LVPath_VariantProj by (cases v) auto
  from sg have c: "ctor = c" and v1: "v1 = payload" unfolding LVPath_VariantProj v by (auto split: if_splits)
  from tp obtain dt args where ty: "ty = CoreTy_Datatype dt args" unfolding LVPath_VariantProj by (cases ty) auto
  from tp obtain tyvars payloadTy where lk: "fmlookup (TE_DataCtors env) c = Some (dt, tyvars, payloadTy)"
    and ty1: "ty1 = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
    unfolding LVPath_VariantProj ty by (auto split: option.splits if_splits)
  from sp have w: "w = CV_Variant ctor w1" unfolding LVPath_VariantProj v using c by simp
  show ?thesis unfolding w v ty ty1 v1 c using lk by simp
next
  case (LVPath_ArrayProj idx)
  from sg obtain al sizes elems where v: "v = CV_Array al sizes elems" unfolding LVPath_ArrayProj by (cases v) auto
  from tp obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" unfolding LVPath_ArrayProj by (cases ty) auto
  from tp have ty1: "ty1 = elemTy" unfolding LVPath_ArrayProj ty by simp
  from sg have lk: "fmlookup elems idx = Some v1" unfolding LVPath_ArrayProj v by simp
  from sp have w: "w = CV_Array al sizes (fmupd idx w1 elems)" unfolding LVPath_ArrayProj v using lk by simp
  let ?D = "fset (fmdom elems)"
  have iD: "idx \<in> ?D" using lk by (auto intro: fmdomI)
  have dom: "fset (fmdom (fmupd idx w1 elems)) = ?D" using iD by auto
  let ?c = "nblk env elemTy"
  have a: "(\<Sum>i \<in> ?D. ?c (the (fmlookup (fmupd idx w1 elems) i)))
           = ?c w1 + (\<Sum>i \<in> ?D - {idx}. ?c (the (fmlookup elems i)))"
  proof -
    have "(\<Sum>i \<in> ?D. ?c (the (fmlookup (fmupd idx w1 elems) i)))
          = ?c (the (fmlookup (fmupd idx w1 elems) idx)) + (\<Sum>i \<in> ?D - {idx}. ?c (the (fmlookup (fmupd idx w1 elems) i)))"
      by (rule sum.remove[OF finite_fset iD])
    moreover have "(\<Sum>i \<in> ?D - {idx}. ?c (the (fmlookup (fmupd idx w1 elems) i)))
                   = (\<Sum>i \<in> ?D - {idx}. ?c (the (fmlookup elems i)))"
      by (rule sum.cong[OF refl]) auto
    ultimately show ?thesis by simp
  qed
  have b: "(\<Sum>i \<in> ?D. ?c (the (fmlookup elems i))) = ?c v1 + (\<Sum>i \<in> ?D - {idx}. ?c (the (fmlookup elems i)))"
    using sum.remove[OF finite_fset iD, of "\<lambda>i. ?c (the (fmlookup elems i))"] lk by simp
  show ?thesis unfolding w v ty ty1 using a b dom by simp
next
  case (LVPath_ArrayCast dims')
  from sg obtain al sizes elems where v: "v = CV_Array al sizes elems" unfolding LVPath_ArrayCast by (cases v) auto
  from sg have v1: "v1 = CV_Array (allocatable_dims dims') sizes elems"
    unfolding LVPath_ArrayCast v by (auto split: if_splits)
  from tp obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" unfolding LVPath_ArrayCast by (cases ty) auto
  from tp have ty1: "ty1 = CoreTy_Array elemTy dims'" unfolding LVPath_ArrayCast ty by (auto split: if_splits)
  from sp obtain al' elems' where w1: "w1 = CV_Array al' sizes elems'" and w: "w = CV_Array al sizes elems'"
    unfolding LVPath_ArrayCast v by (auto split: if_splits CoreValue.splits)
  show ?thesis unfolding w v ty ty1 v1 w1 by simp
qed

(* Core's update of v at the path, where the value vo was, with v'. *)
theorem nblk_update:
  assumes "value_has_type env v ty" and "type_at_path env ty path = Some ty'"
    and "get_value_at_path v path = Inr vo" and "update_value_at_path v path v' = Inr w"
  shows "nblk env ty w + nblk env ty' vo = nblk env ty v + nblk env ty' v'"
  using assms
proof (induction path arbitrary: ty v w)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from Cons.prems(2) obtain ty1 where t1: "type_at_path env ty [s] = Some ty1"
    and t2: "type_at_path env ty1 rest = Some ty'"
    by (auto simp: type_at_path_Cons1[of env ty s rest] split: option.splits)
  from Cons.prems(4)[unfolded update_value_at_path_Cons] obtain v1 w1 where sg: "step_get v s = Some v1"
    and u1: "update_value_at_path v1 rest v' = Inr w1" and sp: "step_put v s w1 = Some w" by blast
  from Cons.prems(3)[unfolded get_value_at_path_Cons] sg have g1: "get_value_at_path v1 rest = Inr vo" by auto
  have gs: "get_value_at_path v [s] = Inr v1" unfolding get_value_at_path_Cons using sg by simp
  have vt1: "value_has_type env v1 ty1" by (rule get_value_at_path_type[OF Cons.prems(1) t1 gs])
  note IH = Cons.IH[OF vt1 t2 g1 u1]
  note S = nblk_step[OF Cons.prems(1) t1 sg sp]
  from IH S show ?case by simp
qed

end
