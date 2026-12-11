theory SimLeafLoc
  imports SimLeaves SimCallView
begin

(* ========================================================================== *)
(* A location with casts, and the leaf that stands for it                     *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* The path of a location (the target of a ref argument, a target of a
   frame) may end in array casts: norm_path p = strip_casts p @ cs. The node
   at strip_casts p is of a complete type; leaves_update (SimLeaves.thy)
   takes it as the leaf. This theory says where the location is, seen from
   that node (casts_shape):

   - at the node itself, at an array type of the same category;
   - at a descriptor (a view) whose data pointer is the place of the node,
     a fixed array;
   - the node is an allocatable array T[*] and the location is the fixed
     array of its data, or a view of it;
   - or the array has no elements, and nothing is where it seems.

   And the Core side: an update through casts keeps the sizes and the flag
   (casts_update), and the updates of the locations of one cell are, for a
   node at a path k without casts, updates at leaves below it
   (rupds_root). *)

context codegen_sim
begin

section \<open>Core: an update through casts\<close>

lemma casts_update:
  "\<forall>x \<in> set cs. is_cast x \<Longrightarrow> cs \<noteq> [] \<Longrightarrow> update_value_at_path vS cs u = Inr u0
   \<Longrightarrow> \<exists>al sizes elems al' elems'. vS = CV_Array al sizes elems \<and> u = CV_Array al' sizes elems'
                                  \<and> u0 = CV_Array al sizes elems'"
proof (induction cs arbitrary: vS u0)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  from Cons.prems(1) obtain dims where c: "c = LVPath_ArrayCast dims" by (auto simp: is_cast_iff)
  from Cons.prems(3)[unfolded c] obtain al sizes elems where vS: "vS = CV_Array al sizes elems" by (cases vS) auto
  from Cons.prems(3)[unfolded c vS] obtain al1 elems1 where
    up: "update_value_at_path (CV_Array (allocatable_dims dims) sizes elems) cs u = Inr (CV_Array al1 sizes elems1)"
    and u0: "u0 = CV_Array al sizes elems1"
    by (auto split: if_splits sum.splits CoreValue.splits)
  show ?case
  proof (cases "cs = []")
    case True
    with up have "u = CV_Array al1 sizes elems1" by simp
    with vS u0 show ?thesis by blast
  next
    case False
    have "\<forall>x \<in> set cs. is_cast x" using Cons.prems(1) by simp
    from Cons.IH[OF this False up] obtain al' elems' where "u = CV_Array al' sizes elems'" and "elems1 = elems'"
      by auto
    with vS u0 show ?thesis by blast
  qed
qed


section \<open>Core: the updates of one cell\<close>

(* Every update of a list of updates at paths that are apart has a leaf
   value in the value before the first of them. *)
lemma rupds_leaf_val:
  "rupds v us = Some w \<Longrightarrow> paths_apart us
   \<Longrightarrow> \<forall>pu \<in> set us. \<exists>vS. get_value_at_path v (strip_casts (fst pu)) = Inr vS
   \<Longrightarrow> \<forall>pu \<in> set us. \<exists>u0. leaf_val v (fst pu) (snd pu) u0"
proof (induction us arbitrary: v)
  case Nil
  then show ?case by simp
next
  case (Cons pu us)
  from Cons.prems(1) obtain v1 where upd: "update_value_at_path v (fst pu) (snd pu) = Inr v1"
    and r: "rupds v1 us = Some w" by (auto split: sum.splits)
  from Cons.prems(2) have ap: "\<forall>qu \<in> set us. \<not> path_prefix (strip_casts (fst pu)) (strip_casts (fst qu))
                                         \<and> \<not> path_prefix (strip_casts (fst qu)) (strip_casts (fst pu))"
    and pa: "paths_apart us" by simp_all
  have g1: "get_value_at_path v1 (strip_casts (fst qu)) = Inr vS"
    if qu: "qu \<in> set us" and g: "get_value_at_path v (strip_casts (fst qu)) = Inr vS" for qu vS
    by (rule update_get_other[OF upd _ _ g]) (use ap qu in simp_all)
  have ex1: "\<forall>qu \<in> set us. \<exists>vS. get_value_at_path v1 (strip_casts (fst qu)) = Inr vS"
  proof
    fix qu assume qu: "qu \<in> set us"
    from Cons.prems(3) qu obtain vS where "get_value_at_path v (strip_casts (fst qu)) = Inr vS" by auto
    from g1[OF qu this] show "\<exists>vS. get_value_at_path v1 (strip_casts (fst qu)) = Inr vS" by blast
  qed
  note I = Cons.IH[OF r pa ex1]
  show ?case
  proof
    fix qu assume "qu \<in> set (pu # us)"
    then consider "qu = pu" | "qu \<in> set us" by auto
    then show "\<exists>u0. leaf_val v (fst qu) (snd qu) u0"
    proof cases
      case 1
      from update_leaf_val[OF upd] show ?thesis unfolding 1 by blast
    next
      case 2
      from I[rule_format, OF 2] obtain u0 where lv1: "leaf_val v1 (fst qu) (snd qu) u0" by blast
      from Cons.prems(3) 2 obtain vS where g: "get_value_at_path v (strip_casts (fst qu)) = Inr vS" by auto
      note g1' = g1[OF 2 g]
      from lv1[unfolded leaf_val_def] obtain cs vS1 where n: "norm_path (fst qu) = strip_casts (fst qu) @ cs"
        and gg: "get_value_at_path v1 (strip_casts (fst qu)) = Inr vS1"
        and u: "update_value_at_path vS1 cs (snd qu) = Inr u0" by blast
      have "vS1 = vS" using gg g1' by simp
      with n g u show ?thesis unfolding leaf_val_def by blast
    qed
  qed
qed

lemma paths_apart_map:
  "distinct ns \<Longrightarrow> \<forall>n \<in> set ns. \<forall>l \<in> set ns. n \<noteq> l \<longrightarrow>
                     \<not> path_prefix (strip_casts (fst (pu n))) (strip_casts (fst (pu l)))
   \<Longrightarrow> paths_apart (map pu ns)"
proof (induction ns)
  case Nil
  show ?case by simp
next
  case (Cons n ns)
  have "paths_apart (map pu ns)" by (rule Cons.IH) (use Cons.prems in auto)
  moreover have "\<forall>qu \<in> set (map pu ns). \<not> path_prefix (strip_casts (fst (pu n))) (strip_casts (fst qu))
                                         \<and> \<not> path_prefix (strip_casts (fst qu)) (strip_casts (fst (pu n)))"
  proof
    fix qu assume "qu \<in> set (map pu ns)"
    then obtain l where l: "l \<in> set ns" and qu: "qu = pu l" by auto
    from Cons.prems(1) l have ne: "n \<noteq> l" by auto
    from Cons.prems(2)[rule_format, of n l] Cons.prems(2)[rule_format, of l n] ne l
    show "\<not> path_prefix (strip_casts (fst (pu n))) (strip_casts (fst qu))
          \<and> \<not> path_prefix (strip_casts (fst qu)) (strip_casts (fst (pu n)))" unfolding qu by auto
  qed
  ultimately show ?case by simp
qed

(* The updates of one cell, seen from the node at a path k without casts:
   the updates that are below k are updates at leaves below the node, the
   others are apart from it. An update that puts back the value that was
   there (lfo n = None) has no leaf. *)
lemma rupds_root:
  fixes pu :: "nat \<Rightarrow> LValuePath list \<times> CoreValue" and lfo :: "nat \<Rightarrow> MLeaf option"
  assumes nck: "no_cast k"
  shows "rupds v (map pu ns) = Some w \<Longrightarrow> paths_apart (map pu ns) \<Longrightarrow> get_value_at_path v k = Inr vR
    \<Longrightarrow> \<forall>n \<in> set ns. \<not> path_prefix k (strip_casts (fst (pu n))) \<longrightarrow> \<not> path_prefix (strip_casts (fst (pu n))) k
    \<Longrightarrow> \<forall>n \<in> set ns. path_prefix k (strip_casts (fst (pu n))) \<longrightarrow>
          (\<forall>lf. lfo n = Some lf \<longrightarrow> ML_Path lf = drop (length k) (strip_casts (fst (pu n)))
                                   \<and> leaf_val v (fst (pu n)) (snd (pu n)) (ML_New lf))
        \<and> (lfo n = None \<longrightarrow> (\<exists>vS. get_value_at_path v (strip_casts (fst (pu n))) = Inr vS
                                  \<and> leaf_val v (fst (pu n)) (snd (pu n)) vS))
    \<Longrightarrow> \<exists>wR. get_value_at_path w k = Inr wR
           \<and> upds vR (map (the \<circ> lfo) (filter (\<lambda>n. path_prefix k (strip_casts (fst (pu n))) \<and> lfo n \<noteq> None) ns))
               = Some wR"
proof (induction ns arbitrary: v vR)
  case Nil
  then show ?case by simp
next
  case (Cons n ns)
  let ?p = "fst (pu n)" and ?u = "snd (pu n)"
  let ?below = "\<lambda>n. path_prefix k (strip_casts (fst (pu n)))"
  have nk: "\<forall>s \<in> set k. \<not> is_cast s" using nck by (simp add: no_cast_def not_is_cast_iff)
  have sk: "strip_casts k = k" by (rule no_cast_strip[OF nck])
  from Cons.prems(1) obtain v1 where upd: "update_value_at_path v ?p ?u = Inr v1"
    and r: "rupds v1 (map pu ns) = Some w" by (auto split: sum.splits)
  from Cons.prems(2) have ap: "\<forall>l \<in> set ns. \<not> path_prefix (strip_casts ?p) (strip_casts (fst (pu l)))
                                         \<and> \<not> path_prefix (strip_casts (fst (pu l))) (strip_casts ?p)"
    and pa: "paths_apart (map pu ns)" by simp_all
  from update_leaf_val[OF upd] obtain u0 where lv0: "leaf_val v ?p ?u u0"
    and us0: "update_value_at_path v (strip_casts ?p) u0 = Inr v1" by blast
  have apk: "\<forall>l \<in> set ns. \<not> ?below l \<longrightarrow> \<not> path_prefix (strip_casts (fst (pu l))) k" using Cons.prems(4) by simp
  \<comment> \<open>what is said of the later updates holds in the value after this one\<close>
  have L1: "\<forall>l \<in> set ns. ?below l \<longrightarrow>
          (\<forall>lf. lfo l = Some lf \<longrightarrow> ML_Path lf = drop (length k) (strip_casts (fst (pu l)))
                                   \<and> leaf_val v1 (fst (pu l)) (snd (pu l)) (ML_New lf))
        \<and> (lfo l = None \<longrightarrow> (\<exists>vS. get_value_at_path v1 (strip_casts (fst (pu l))) = Inr vS
                                  \<and> leaf_val v1 (fst (pu l)) (snd (pu l)) vS))"
  proof (intro ballI impI conjI allI)
    fix l lf assume l: "l \<in> set ns" and b: "?below l" and s: "lfo l = Some lf"
    from Cons.prems(5)[rule_format, of l] l b s
    have a: "ML_Path lf = drop (length k) (strip_casts (fst (pu l)))"
      and lv: "leaf_val v (fst (pu l)) (snd (pu l)) (ML_New lf)" by simp_all
    show "ML_Path lf = drop (length k) (strip_casts (fst (pu l)))" by (rule a)
    show "leaf_val v1 (fst (pu l)) (snd (pu l)) (ML_New lf)"
      by (rule leaf_val_other[OF lv upd]) (use ap l in simp_all)
  next
    fix l assume l: "l \<in> set ns" and b: "?below l" and s: "lfo l = None"
    from Cons.prems(5)[rule_format, of l] l b s obtain vS where
      g: "get_value_at_path v (strip_casts (fst (pu l))) = Inr vS"
      and lv: "leaf_val v (fst (pu l)) (snd (pu l)) vS" by auto
    have g1: "get_value_at_path v1 (strip_casts (fst (pu l))) = Inr vS"
      by (rule update_get_other[OF upd _ _ g]) (use ap l in simp_all)
    have "leaf_val v1 (fst (pu l)) (snd (pu l)) vS" by (rule leaf_val_other[OF lv upd]) (use ap l in simp_all)
    with g1 show "\<exists>vS. get_value_at_path v1 (strip_casts (fst (pu l))) = Inr vS
                      \<and> leaf_val v1 (fst (pu l)) (snd (pu l)) vS" by blast
  qed
  show ?case
  proof (cases "?below n")
    case False
    from Cons.prems(4) False have n1: "\<not> path_prefix (strip_casts ?p) k" by simp
    have g1: "get_value_at_path v1 k = Inr vR"
      by (rule update_get_other[OF upd _ _ Cons.prems(3)]) (use n1 False sk in simp_all)
    from Cons.IH[OF r pa g1 apk L1] False show ?thesis by simp
  next
    case True
    define rr where "rr = drop (length k) (strip_casts ?p)"
    have e: "strip_casts ?p = k @ rr"
      using True unfolding path_prefix_def rr_def by (metis append_take_drop_id)
    from update_value_at_path_appendD[OF us0[unfolded e]] obtain vp wp where
      gk: "get_value_at_path v k = Inr vp" and ur: "update_value_at_path vp rr u0 = Inr wp"
      and uk: "update_value_at_path v k wp = Inr v1" by blast
    have vp: "vp = vR" using gk Cons.prems(3) by simp
    have g1: "get_value_at_path v1 k = Inr wp" by (rule update_get_same[OF uk nk])
    show ?thesis
    proof (cases "lfo n")
      case (Some lf)
      from Cons.prems(5)[rule_format, of n] True Some
      have pl: "ML_Path lf = rr" and lv: "leaf_val v ?p ?u (ML_New lf)" unfolding rr_def by simp_all
      have nw: "ML_New lf = u0" by (rule leaf_val_unique[OF lv0 lv])
      from Cons.IH[OF r pa g1 apk L1] obtain wR where gw: "get_value_at_path w k = Inr wR"
        and up: "upds wp (map (the \<circ> lfo) (filter (\<lambda>n. ?below n \<and> lfo n \<noteq> None) ns)) = Some wR" by blast
      have "upds vR (map (the \<circ> lfo) (filter (\<lambda>n. ?below n \<and> lfo n \<noteq> None) (n # ns))) = Some wR"
        using True Some pl nw ur[unfolded vp] up by simp
      with gw show ?thesis by blast
    next
      case None
      from Cons.prems(5)[rule_format, of n] True None obtain vS where
        g: "get_value_at_path v (strip_casts ?p) = Inr vS" and lv: "leaf_val v ?p ?u vS" by auto
      have "vS = u0" by (rule leaf_val_unique[OF lv0 lv])
      with update_self[OF g] us0 have "v1 = v" by simp
      then have g1': "get_value_at_path v1 k = Inr vR" using Cons.prems(3) by simp
      from Cons.IH[OF r pa g1' apk L1] None show ?thesis by simp
    qed
  qed
qed


section \<open>A walk of casts\<close>

(* Where a walk of casts from an array with elements is, in terms of the
   place D of the elements: at D when the type is a fixed array type, and
   else at a descriptor whose data pointer is D. *)
definition cast_at :: "MMem \<Rightarrow> MPtr \<Rightarrow> CoreDimension list \<Rightarrow> MPtr \<Rightarrow> bool" where
  "cast_at mem D dims q \<longleftrightarrow>
     (if dims_all_fixed dims then q = D
      else (\<exists>bs. mem_read mem q (desc_size (enc_ptr_size enc) (length dims)) = Some bs \<and> desc_ptr enc bs = Some D))"

lemma casts_place:
  "\<forall>s \<in> set cs. is_cast s \<Longrightarrow> place_of G genv enc mem (CoreTy_Array e dimsS) qS cs q
   \<Longrightarrow> get_value_at_path (CV_Array al sizes elems) cs = Inr v1
   \<Longrightarrow> type_at_path genv (CoreTy_Array e dimsS) cs = Some ty
   \<Longrightarrow> sizes_match_dims sizes dimsS \<Longrightarrow> sizes_count sizes \<noteq> 0 \<Longrightarrow> cast_at mem D dimsS qS
   \<Longrightarrow> \<exists>dims al'. ty = CoreTy_Array e dims \<and> v1 = CV_Array al' sizes elems \<and> sizes_match_dims sizes dims
                  \<and> cast_at mem D dims q"
proof (induction cs arbitrary: dimsS qS al)
  case Nil
  then show ?case by auto
next
  case (Cons c cs)
  from Cons.prems(1) obtain dims' where c: "c = LVPath_ArrayCast dims'" by (auto simp: is_cast_iff)
  from Cons.prems(2) obtain q1 ty1 where sp: "step_place G genv enc mem (CoreTy_Array e dimsS) qS c q1"
    and t1: "type_at_path genv (CoreTy_Array e dimsS) [c] = Some ty1"
    and po: "place_of G genv enc mem ty1 q1 cs q" by auto
  from t1[unfolded c] have ty1: "ty1 = CoreTy_Array e dims'" by (auto split: if_splits)
  from Cons.prems(3)[unfolded c] have m': "sizes_match_dims sizes dims'"
    and g: "get_value_at_path (CV_Array (allocatable_dims dims') sizes elems) cs = Inr v1"
    by (auto split: if_splits)
  have tp: "type_at_path genv (CoreTy_Array e dims') cs = Some ty"
    using Cons.prems(4) unfolding type_at_path_Cons1_Some[OF t1] ty1 .
  note m = Cons.prems(5) and nz = Cons.prems(6) and ca = Cons.prems(7)
  have len: "length dims' = length dimsS"
    using RepVal.sizes_match_dims_length[OF m] RepVal.sizes_match_dims_length[OF m'] by simp
  note sp' = sp[unfolded c step_place_cast]
  have ca': "cast_at mem D dims' q1"
  proof (cases "dims_all_fixed dims' = dims_all_fixed dimsS")
    case True
    with sp' have "q1 = qS" by simp
    then show ?thesis using ca True len unfolding cast_at_def by simp
  next
    case False
    show ?thesis
    proof (cases "dims_all_fixed dimsS")
      case fS: True
      then have nf': "\<not> dims_all_fixed dims'" using False by simp
      have cnt: "dims_count dimsS \<noteq> 0" using nz sizes_match_dims_fixed[OF m fS] by simp
      from sp' False fS have "view_desc genv enc mem e dimsS (length dims') qS q1" by simp
      then obtain bs where rd: "mem_read mem q1 (desc_size (enc_ptr_size enc) (length dims')) = Some bs"
        and tk: "take (enc_ptr_size enc) bs = encode_ptr enc qS" unfolding view_desc_def using cnt by auto
      have "qS = D" using ca fS unfolding cast_at_def by simp
      with desc_ptr_of_take[OF venc tk] rd nf' show ?thesis unfolding cast_at_def by auto
    next
      case nfS: False
      then have f': "dims_all_fixed dims'" using False by simp
      have cnt: "dims_count dims' \<noteq> 0" using nz sizes_match_dims_fixed[OF m' f'] by simp
      from sp' False nfS cnt obtain bs where
        rd: "mem_read mem qS (desc_size (enc_ptr_size enc) (length dimsS)) = Some bs"
        and tk: "take (enc_ptr_size enc) bs = encode_ptr enc q1" by auto
      from ca nfS obtain bs0 where rd0: "mem_read mem qS (desc_size (enc_ptr_size enc) (length dimsS)) = Some bs0"
        and dp: "desc_ptr enc bs0 = Some D" unfolding cast_at_def by auto
      have "bs0 = bs" using rd rd0 by simp
      with desc_ptr_of_take[OF venc tk] dp have "q1 = D" by simp
      then show ?thesis using f' unfolding cast_at_def by simp
    qed
  qed
  have cs': "\<forall>s \<in> set cs. is_cast s" using Cons.prems(1) by simp
  from Cons.IH[OF cs' po[unfolded ty1] g tp m' nz ca'] show ?case .
qed


section \<open>A location, seen from the node at its path without casts\<close>

(* The node S (type tyS, place qS, value vS, bytes bsS) is of a complete
   type; the location is at the end of a walk of casts cs from it, of type
   ty at q, with the value va and the bytes bs. *)
lemma casts_shape:
  assumes own: "own_at mem tyS qS vS bsS" and ct: "is_complete_type tyS"
    and cs: "\<forall>s \<in> set cs. is_cast s" and ne: "cs \<noteq> []"
    and po: "place_of G genv enc mem tyS qS cs q" and tp: "type_at_path genv tyS cs = Some ty"
    and gv: "get_value_at_path vS cs = Inr va" and rd: "mem_read mem q (gsz genv enc ty) = Some bs"
  shows "\<exists>e dimsS dims al sizes elems al'. tyS = CoreTy_Array e dimsS \<and> ty = CoreTy_Array e dims
            \<and> vS = CV_Array al sizes elems \<and> va = CV_Array al' sizes elems
            \<and> sizes_match_dims sizes dimsS \<and> sizes_match_dims sizes dims
            \<and> ((q = qS \<and> dims_all_fixed dims = dims_all_fixed dimsS \<and> allocatable_dims dims = allocatable_dims dimsS
                  \<and> (dims_all_fixed dims \<longrightarrow> sizes_count sizes \<noteq> 0))
               \<or> (sizes_count sizes \<noteq> 0 \<and> dims_all_fixed dimsS \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims
                    \<and> desc_ptr enc bs = Some qS)
               \<or> (sizes_count sizes \<noteq> 0 \<and> \<not> dims_all_fixed dimsS \<and> \<not> allocatable_dims dims
                    \<and> (\<exists>blk od. desc_ptr enc bsS = Some (MP_Addr blk od)
                          \<and> (if dims_all_fixed dims then q = MP_Addr blk od
                              else desc_ptr enc bs = Some (MP_Addr blk od))))
               \<or> (sizes_count sizes = 0 \<and> \<not> allocatable_dims dims \<and> elems = fmempty))"
proof -
  note o = own_atD[OF own]
  from casts_type[OF cs ne tp] obtain e dimsS dims where tyS: "tyS = CoreTy_Array e dimsS"
    and ty: "ty = CoreTy_Array e dims" and wk: "array_dims_well_kinded dims" by blast
  from casts_array[OF cs ne gv] obtain al sizes elems al' where vS: "vS = CV_Array al sizes elems"
    and va: "va = CV_Array al' sizes elems" by blast
  note repS = o(2)[unfolded tyS vS] and rdS = o(1)[unfolded tyS]
  from repS have mS: "sizes_match_dims sizes dimsS" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    by (auto elim: rep_val_Array_E)
  from place_of_sound[OF venc o(2) o(1) po gv] tp rd have rep: "rep_val genv enc hmap mem ty va bs" by auto
  from rep[unfolded ty va] have mT: "sizes_match_dims sizes dims" by (auto elim: rep_val_Array_E)
  have K: "(q = qS \<and> dims_all_fixed dims = dims_all_fixed dimsS \<and> allocatable_dims dims = allocatable_dims dimsS
                  \<and> (dims_all_fixed dims \<longrightarrow> sizes_count sizes \<noteq> 0))
               \<or> (sizes_count sizes \<noteq> 0 \<and> dims_all_fixed dimsS \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims
                    \<and> desc_ptr enc bs = Some qS)
               \<or> (sizes_count sizes \<noteq> 0 \<and> \<not> dims_all_fixed dimsS \<and> \<not> allocatable_dims dims
                    \<and> (\<exists>blk od. desc_ptr enc bsS = Some (MP_Addr blk od)
                          \<and> (if dims_all_fixed dims then q = MP_Addr blk od
                              else desc_ptr enc bs = Some (MP_Addr blk od))))
               \<or> (sizes_count sizes = 0 \<and> \<not> allocatable_dims dims \<and> elems = fmempty)"
  proof (cases "allocatable_dims dims")
    case alc: True
    from alloc_casts_same[OF o(1) o(2) po cs tp[unfolded ty] alc gv] obtain dimsk where q: "q = qS"
      and k: "tyS = CoreTy_Array e dimsk" and ak: "allocatable_dims dimsk" by blast
    have "dimsk = dimsS" using k tyS by simp
    with ak have aS: "allocatable_dims dimsS" by simp
    from pu_alloc_not_fixed[OF alc] pu_alloc_not_fixed[OF aS] q alc aS show ?thesis by simp
  next
    case nal: False
    show ?thesis
    proof (cases "sizes_count sizes = 0")
      case True
      have "elems = fmempty" by (rule fmap_ext) (simp add: no_elems_of_count_0[OF dom True])
      with True nal show ?thesis by simp
    next
      case nz: False
      show ?thesis
      proof (cases "dims_all_fixed dimsS")
        case fS: True
        have ca: "cast_at mem qS dimsS qS" unfolding cast_at_def using fS by simp
        from casts_place[OF cs po[unfolded tyS] gv[unfolded vS] tp[unfolded tyS] mS nz ca] ty
        have cq: "cast_at mem qS dims q" by auto
        show ?thesis
        proof (cases "dims_all_fixed dims")
          case True
          with cq have "q = qS" unfolding cast_at_def by simp
          with True fS nz dims_all_fixed_not_allocatable[OF True] dims_all_fixed_not_allocatable[OF fS]
          show ?thesis by simp
        next
          case False
          from cq False obtain bs' where rd': "mem_read mem q (desc_size (enc_ptr_size enc) (length dims)) = Some bs'"
            and dp: "desc_ptr enc bs' = Some qS" unfolding cast_at_def by auto
          have "bs' = bs" using rd' rd[unfolded ty] False by simp
          with dp nz fS False nal show ?thesis by simp
        qed
      next
        case nfS: False
        have "\<exists>blk od data. desc_ptr enc bsS = Some (MP_Addr blk od)
           \<and> take (enc_ptr_size enc) bsS = encode_ptr enc (MP_Addr blk od)
           \<and> decode_ptr enc (take (enc_ptr_size enc) bsS) = Some (MP_Addr blk od)
           \<and> data_region_ok mem (allocatable_dims dimsS) (MP_Addr blk od) (gsz genv enc e * sizes_count sizes) data
           \<and> mem_read mem (MP_Addr blk od) (gsz genv enc e * sizes_count sizes) = Some data
           \<and> desc_sizes enc (length dimsS) bsS = Some sizes"
          by (rule desc_parts[OF repS nfS nz])
        then obtain blk od where dpS: "desc_ptr enc bsS = Some (MP_Addr blk od)" by blast
        have ca: "cast_at mem (MP_Addr blk od) dimsS qS" unfolding cast_at_def using nfS rdS dpS by simp
        from casts_place[OF cs po[unfolded tyS] gv[unfolded vS] tp[unfolded tyS] mS nz ca] ty
        have cq: "cast_at mem (MP_Addr blk od) dims q" by auto
        have "if dims_all_fixed dims then q = MP_Addr blk od else desc_ptr enc bs = Some (MP_Addr blk od)"
        proof (cases "dims_all_fixed dims")
          case True
          with cq show ?thesis unfolding cast_at_def by simp
        next
          case False
          from cq False obtain bs' where rd': "mem_read mem q (desc_size (enc_ptr_size enc) (length dims)) = Some bs'"
            and dp: "desc_ptr enc bs' = Some (MP_Addr blk od)" unfolding cast_at_def by auto
          have "bs' = bs" using rd' rd[unfolded ty] False by simp
          with dp False show ?thesis by simp
        qed
        with nz nfS nal dpS show ?thesis by blast
      qed
    qed
  qed
  show ?thesis
    by (rule exI[of _ e], rule exI[of _ dimsS], rule exI[of _ dims], rule exI[of _ al],
        rule exI[of _ sizes], rule exI[of _ elems], rule exI[of _ al'])
       (intro conjI tyS ty vS va mS mT K)
qed


section \<open>A descriptor whose data have been replaced\<close>

(* The descriptor of an array T[*] or of a view has the bytes it had; the
   fixed array of its data is represented in the new memory by new
   elements, in a block that is as long as it was. Then the descriptor
   represents the array with the new elements. *)
lemma desc_leaf:
  assumes fk: "frame_kept RR DX mem mem'"
    and own: "own_at mem (CoreTy_Array e dims) qS (CV_Array al sizes elems) bsS" and nfx: "\<not> dims_all_fixed dims"
    and nz: "sizes_count sizes \<noteq> 0"
    and dp: "desc_ptr enc bsS = Some (MP_Addr blk od)"
    and fxN: "dims_all_fixed dimsN" and mN: "sizes_match_dims sizes dimsN"
    and new: "leaf_new mem' (CoreTy_Array e dimsN) (MP_Addr blk od) (CV_Array al2 sizes elems') X"
    and rdS: "mem_read mem' qS (gsz genv enc (CoreTy_Array e dims)) = Some bsS"
    and blkD: "blk \<notin> DX" and blkX: "blk \<notin> X"
  shows "leaf_new mem' (CoreTy_Array e dims) qS (CV_Array al sizes elems') (insert blk X)"
proof -
  let ?ty = "CoreTy_Array e dims" and ?tyN = "CoreTy_Array e dimsN" and ?esz = "gsz genv enc e"
  note o = own_atD[OF own]
  have "\<exists>blk od data. desc_ptr enc bsS = Some (MP_Addr blk od)
           \<and> take (enc_ptr_size enc) bsS = encode_ptr enc (MP_Addr blk od)
           \<and> decode_ptr enc (take (enc_ptr_size enc) bsS) = Some (MP_Addr blk od)
           \<and> data_region_ok mem (allocatable_dims dims) (MP_Addr blk od) (?esz * sizes_count sizes) data
           \<and> mem_read mem (MP_Addr blk od) (?esz * sizes_count sizes) = Some data
           \<and> desc_sizes enc (length dims) bsS = Some sizes"
    by (rule desc_parts[OF o(2) nfx nz])
  then obtain blk2 od2 data where dp2: "desc_ptr enc bsS = Some (MP_Addr blk2 od2)"
    and tk2: "take (enc_ptr_size enc) bsS = encode_ptr enc (MP_Addr blk2 od2)"
    and dec2: "decode_ptr enc (take (enc_ptr_size enc) bsS) = Some (MP_Addr blk2 od2)"
    and dro2: "data_region_ok mem (allocatable_dims dims) (MP_Addr blk2 od2) (?esz * sizes_count sizes) data"
    and rdd2: "mem_read mem (MP_Addr blk2 od2) (?esz * sizes_count sizes) = Some data"
    and dsz: "desc_sizes enc (length dims) bsS = Some sizes" by (elim exE conjE)
  have e2: "blk2 = blk" "od2 = od" using dp dp2 by simp_all
  note tk = tk2[unfolded e2] and dec = dec2[unfolded e2] and dro = dro2[unfolded e2] and rdd = rdd2[unfolded e2]
  have szN: "sizes = dims_sizes dimsN" by (rule sizes_match_dims_fixed[OF mN fxN])
  have gN: "gsz genv enc ?tyN = ?esz * sizes_count sizes" using fxN szN by simp
  from new[unfolded leaf_new_def] obtain data'' where
    rdN: "mem_read mem' (MP_Addr blk od) (gsz genv enc ?tyN) = Some data''"
    and repN: "rep_val genv enc hmap mem' ?tyN (CV_Array al2 sizes elems') data''"
    and owN: "val_owned genv enc mem' ?tyN (CV_Array al2 sizes elems') data''"
    and reN: "reach_blocks genv enc mem' ?tyN (CV_Array al2 sizes elems') data'' \<subseteq> X" by blast
  have rdN2: "mem_read mem' (MP_Addr blk od) (?esz * sizes_count sizes) = Some data''" using rdN unfolding gN .
  have dro': "data_region_ok mem' (allocatable_dims dims) (MP_Addr blk od) (?esz * sizes_count sizes) data''"
    unfolding data_region_ok_def
  proof (intro conjI impI)
    show "mem_read mem' (MP_Addr blk od) (?esz * sizes_count sizes) = Some data''" by (rule rdN2)
    assume alc: "allocatable_dims dims"
    from dro[unfolded data_region_ok_def] alc have od0: "od = 0" and lkb: "fmlookup (MM_Blocks mem) blk = Some data"
      by auto
    from frame_kept_live[OF fk lkb blkD] obtain dn where lkn: "fmlookup (MM_Blocks mem') blk = Some dn"
      and ln: "length dn = length data" by blast
    have "length data = ?esz * sizes_count sizes" using mem_read_len[OF rdd] by simp
    with rdN2[unfolded od0] lkn ln have "data'' = dn" by (simp add: mem_read_def)
    with lkn od0 show "\<exists>blk'. MP_Addr blk od = MP_Addr blk' 0 \<and> fmlookup (MM_Blocks mem') blk' = Some data''" by simp
  qed
  have Dall: "sizes_match_dims sizes dims \<and> sizes_valid sizes \<and> sizes_count sizes < u64_max
              \<and> ?esz * sizes_count sizes < u64_max \<and> length bsS = desc_size (enc_ptr_size enc) (length dims)
              \<and> desc_dims_ok enc sizes bsS"
    using o(2) nfx by simp
  have dom': "fmdom elems' = fset_of_list (all_indices sizes)" by (rule rep_val_FixedArray_E(2)[OF repN fxN])
  have elsN: "\<forall>idx v. fmlookup elems' idx = Some v \<longrightarrow>
                rep_val genv enc hmap mem' e v (slice (elem_offset ?esz sizes idx) ?esz data'')"
    using rep_val_FixedArray_E(4)[OF repN fxN] by blast
  have R: "rep_val genv enc hmap mem' ?ty (CV_Array al sizes elems') bsS"
  proof (rule rep_val_Desc_I[OF nfx _ _ _ _ _ _ _ tk])
    show "sizes_match_dims sizes dims" "sizes_valid sizes" "sizes_count sizes < u64_max"
      "?esz * sizes_count sizes < u64_max" "length bsS = desc_size (enc_ptr_size enc) (length dims)"
      "desc_dims_ok enc sizes bsS" using Dall by blast+
    show "fmdom elems' = fset_of_list (all_indices sizes)" by (rule dom')
    show "sizes_count sizes = 0 \<Longrightarrow> MP_Addr blk od = MP_Null" using nz by simp
    show "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem' (allocatable_dims dims) (MP_Addr blk od)
                                      (?esz * sizes_count sizes) data
                              \<and> (\<forall>idx v. fmlookup elems' idx = Some v \<longrightarrow>
                                   rep_val genv enc hmap mem' e v
                                     (slice (elem_offset ?esz sizes idx) ?esz data))"
      using dro' elsN by blast
  qed
  have reach': "reach_blocks genv enc mem' ?ty (CV_Array al sizes elems') bsS
                = insert blk (reach_blocks genv enc mem' ?tyN (CV_Array al2 sizes elems') data'')"
    by (rule reach_desc_fixed[OF nfx fxN dec rdN2])
  have nb: "blk \<notin> reach_blocks genv enc mem' ?tyN (CV_Array al2 sizes elems') data''" using reN blkX by blast
  have O: "val_owned genv enc mem' ?ty (CV_Array al sizes elems') bsS"
    unfolding owned_desc_fixed[OF nfx fxN dec rdN2 nz, of al elems' al2] using nb owN by simp
  show ?thesis unfolding leaf_new_def using rdS R O reach' reN by blast
qed


section \<open>The node at a path without casts\<close>

(* The place of a path without casts is unique. *)
lemma place_of_nocast_unique:
  "rep_val genv enc hmap mem ty v bs \<Longrightarrow> mem_read mem q0 (gsz genv enc ty) = Some bs
   \<Longrightarrow> place_of G genv enc mem ty q0 k q \<Longrightarrow> place_of G' genv enc mem ty q0 k q'
   \<Longrightarrow> no_cast k \<Longrightarrow> get_value_at_path v k = Inr x \<Longrightarrow> q' = q"
proof (induction k arbitrary: ty q0 v bs)
  case Nil
  then show ?case by simp
next
  case (Cons s r)
  from Cons.prems(5) have ncs: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" and ncr: "no_cast r" by (simp_all add: no_cast_Cons)
  from Cons.prems(3) obtain q1 ty1 where sp: "step_place G genv enc mem ty q0 s q1"
    and t1: "type_at_path genv ty [s] = Some ty1" and por: "place_of G genv enc mem ty1 q1 r q" by auto
  from Cons.prems(4) obtain q1' ty1' where sp': "step_place G' genv enc mem ty q0 s q1'"
    and t1': "type_at_path genv ty [s] = Some ty1'" and por': "place_of G' genv enc mem ty1' q1' r q'" by auto
  have te: "ty1' = ty1" using t1 t1' by simp
  have nca: "\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims')" using ncs by blast
  from sp[unfolded step_place_other[OF nca]] obtain bs1 tyc bsc l where
    rd1: "mem_read mem q0 (gsz genv enc ty) = Some bs1"
    and ps: "path_step genv enc mem ty bs1 s = Some (tyc, bsc, l)" and q1: "q1 = loc_ptr q0 l" by blast
  from sp'[unfolded step_place_other[OF nca]] obtain bs2 tyc2 bsc2 l2 where
    rd2: "mem_read mem q0 (gsz genv enc ty) = Some bs2"
    and ps2: "path_step genv enc mem ty bs2 s = Some (tyc2, bsc2, l2)" and q2: "q1' = loc_ptr q0 l2" by blast
  have "bs1 = bs" "bs2 = bs" using rd1 rd2 Cons.prems(2) by simp_all
  with ps ps2 have "l2 = l" by simp
  then have qe: "q1' = q1" using q1 q2 by simp
  from Cons.prems(6)[unfolded get_value_at_path_Cons] obtain v1 where sg: "step_get v s = Some v1"
    and g: "get_value_at_path v1 r = Inr x" by blast
  from step_place_sound[OF venc Cons.prems(1) Cons.prems(2) sp t1 sg] obtain bsn where
    rdn: "mem_read mem q1 (gsz genv enc ty1) = Some bsn" and repn: "rep_val genv enc hmap mem ty1 v1 bsn" by blast
  show ?case by (rule Cons.IH[OF repn rdn por por'[unfolded te qe] ncr g])
qed

(* A path below a path without casts, seen from the node there. *)
lemma place_of_below:
  assumes rep: "rep_val genv enc hmap mem ty0 v bsc" and rdc: "mem_read mem q0 (gsz genv enc ty0) = Some bsc"
    and nck: "no_cast k" and pk: "place_of G genv enc mem ty0 q0 k qK"
    and tk: "type_at_path genv ty0 k = Some tyK" and gk: "get_value_at_path v k = Inr vK"
    and pp: "place_of G genv enc mem ty0 q0 (k @ r) qS" and tr: "type_at_path genv ty0 (k @ r) = Some tyS"
    and gr: "get_value_at_path v (k @ r) = Inr vS"
  shows "place_of G genv enc mem tyK qK r qS" and "type_at_path genv tyK r = Some tyS"
    and "get_value_at_path vK r = Inr vS"
proof -
  from place_of_appendD[OF pp] obtain q1 ty1 where p1: "place_of G genv enc mem ty0 q0 k q1"
    and t1: "type_at_path genv ty0 k = Some ty1" and p2: "place_of G genv enc mem ty1 q1 r qS" by blast
  have te: "ty1 = tyK" using t1 tk by simp
  have qe: "q1 = qK" by (rule place_of_nocast_unique[OF rep rdc pk p1 nck gk])
  show "place_of G genv enc mem tyK qK r qS" using p2 unfolding te qe .
  show "type_at_path genv tyK r = Some tyS" using tr by (simp add: PlaceOf.type_at_path_append tk)
  from get_value_at_path_appendD[OF gr] gk show "get_value_at_path vK r = Inr vS" by auto
qed

lemma no_cast_strip_casts: "no_cast (strip_casts p)"
  unfolding no_cast_def
proof (intro ballI allI notI)
  fix s dims assume a: "s \<in> set (strip_casts p)" and b: "s = LVPath_ArrayCast dims"
  from strip_casts_no_cast[OF a] b show False by (simp add: is_cast_iff)
qed

(* A location in a node of a complete type: the node at its path without
   casts is of a complete type and owns what it reaches, and the location is
   at the end of a walk of casts from it. *)
lemma loc_subnode:
  assumes own: "own_at mem ty0 q0 v bsc" and ct: "is_complete_type ty0"
    and po: "place_of G genv enc mem ty0 q0 p q" and tp: "type_at_path genv ty0 p = Some ty"
    and gv: "get_value_at_path v p = Inr va"
  shows "\<exists>cs qS tyS vS bsS. norm_path p = strip_casts p @ cs \<and> (\<forall>s \<in> set cs. is_cast s)
           \<and> place_of G genv enc mem ty0 q0 (strip_casts p) qS \<and> type_at_path genv ty0 (strip_casts p) = Some tyS
           \<and> get_value_at_path v (strip_casts p) = Inr vS \<and> own_at mem tyS qS vS bsS \<and> is_complete_type tyS
           \<and> place_of G genv enc mem tyS qS cs q \<and> type_at_path genv tyS cs = Some ty
           \<and> get_value_at_path vS cs = Inr va
           \<and> reach_blocks genv enc mem tyS vS bsS \<subseteq> reach_blocks genv enc mem ty0 v bsc
           \<and> (\<forall>b off. qS = MP_Addr b off \<longrightarrow> gsz genv enc tyS = 0 \<or> b \<in> reach_blocks genv enc mem ty0 v bsc
                 \<or> (\<exists>off0. q0 = MP_Addr b off0 \<and> off0 \<le> off \<and> off + gsz genv enc tyS \<le> off0 + gsz genv enc ty0))"
proof -
  note o = own_atD[OF own]
  from norm_path_split[of p] obtain cs where n: "norm_path p = strip_casts p @ cs" and cs: "\<forall>s \<in> set cs. is_cast s"
    by blast
  have pn: "place_of G genv enc mem ty0 q0 (strip_casts p @ cs) q"
    using place_of_norm[OF o(2) o(1) po gv] unfolding n .
  from place_of_appendD[OF pn] obtain qS tyS where p1: "place_of G genv enc mem ty0 q0 (strip_casts p) qS"
    and t1: "type_at_path genv ty0 (strip_casts p) = Some tyS" and p2: "place_of G genv enc mem tyS qS cs q" by blast
  have tn: "type_at_path genv ty0 (strip_casts p @ cs) = Some ty" using type_at_norm_path[OF tp] unfolding n .
  have t2: "type_at_path genv tyS cs = Some ty" using tn by (simp add: PlaceOf.type_at_path_append t1)
  have gn: "get_value_at_path v (strip_casts p @ cs) = Inr va" using get_at_norm_path[OF gv] unfolding n .
  from get_value_at_path_appendD[OF gn] obtain vS where g1: "get_value_at_path v (strip_casts p) = Inr vS"
    and g2: "get_value_at_path vS cs = Inr va" by blast
  have ctS: "is_complete_type tyS" by (rule nocast_complete[OF no_cast_strip_casts ct t1])
  from place_of_sound[OF venc o(2) o(1) p1 g1] t1 obtain bs1 where "mem_read mem qS (gsz genv enc tyS) = Some bs1"
    by auto
  from mem_read_Some_block[OF this] obtain b off where qS: "qS = MP_Addr b off" by blast
  note nd = node_solid[OF solid_complete[OF ct] own]
  from node_leaf[OF nd p1[unfolded qS] t1 ctS g1] obtain bsS where
    ownS: "own_at mem tyS (MP_Addr b off) vS bsS"
    and sub: "reach_blocks genv enc mem tyS vS bsS \<subseteq> reach_blocks genv enc mem ty0 v bsc"
    and ins: "gsz genv enc tyS = 0 \<or> b \<in> reach_blocks genv enc mem ty0 v bsc
               \<or> (\<exists>off0. q0 = MP_Addr b off0 \<and> off0 \<le> off \<and> off + gsz genv enc tyS \<le> off0 + gsz genv enc ty0)"
    by blast
  have ins': "\<forall>b' off'. qS = MP_Addr b' off' \<longrightarrow> gsz genv enc tyS = 0 \<or> b' \<in> reach_blocks genv enc mem ty0 v bsc
                 \<or> (\<exists>off0. q0 = MP_Addr b' off0 \<and> off0 \<le> off' \<and> off' + gsz genv enc tyS \<le> off0 + gsz genv enc ty0)"
    using ins unfolding qS by simp
  show ?thesis
    by (rule exI[of _ cs], rule exI[of _ qS], rule exI[of _ tyS], rule exI[of _ vS], rule exI[of _ bsS])
       (intro conjI n cs p1 t1 g1 ownS[folded qS] ctS p2 t2 g2 sub ins')
qed


section \<open>The pieces of arrays\<close>

lemma uniform_alloc_all:
  "dims_uniform dims \<Longrightarrow> allocatable_dims dims \<Longrightarrow> list_all (\<lambda>d. d = CoreDim_Allocatable) dims"
proof (induction dims rule: dims_uniform.induct)
  case (3 d1 d2 ds)
  then show ?case by (cases d1; cases d2) (auto simp: allocatable_dims_def)
qed (auto simp: allocatable_dims_def)

lemma alloc_dims_complete:
  assumes "array_dims_well_kinded dims" and "allocatable_dims dims"
  shows "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims"
proof -
  from assms have "list_all (\<lambda>d. d = CoreDim_Allocatable) dims"
    unfolding array_dims_well_kinded_def by (intro uniform_alloc_all) simp_all
  then show ?thesis by (auto simp: list_all_iff)
qed

(* An array without elements, of a type that is not allocatable, has a piece
   that reaches nothing. *)
lemma piece_reach_no_elems:
  assumes na: "\<not> allocatable_dims dims"
  shows "piece_reach genv enc mx (CoreTy_Array e dims) (CV_Array al sizes fmempty) bs = {}"
proof (cases "dims_all_fixed dims")
  case True
  then show ?thesis unfolding piece_reach_def by simp
next
  case False
  have "\<not> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" using pu_no_unknown_fixed[OF _ na] False by blast
  then have inc: "\<not> is_complete_type (CoreTy_Array e dims)" by simp
  show ?thesis unfolding piece_reach_def using False inc
    by (auto simp: desc_ptr_def split: option.splits MPtr.splits simp del: is_complete_type.simps)
qed

(* Casts do not make a type allocatable. *)
lemma casts_alloc:
  "\<forall>s \<in> set cs. is_cast s \<Longrightarrow> type_at_path genv (CoreTy_Array e dims) cs = Some ty'
   \<Longrightarrow> \<exists>dims'. ty' = CoreTy_Array e dims' \<and> (allocatable_dims dims' \<longrightarrow> allocatable_dims dims)"
proof (induction cs arbitrary: dims)
  case Nil
  then show ?case by auto
next
  case (Cons c cs)
  from Cons.prems(1) obtain d1 where c: "c = LVPath_ArrayCast d1" by (auto simp: is_cast_iff)
  from Cons.prems(2)[unfolded c] have al: "allocatable_dims d1 \<longrightarrow> allocatable_dims dims"
    and t: "type_at_path genv (CoreTy_Array e d1) cs = Some ty'" by (auto split: if_splits)
  have "\<forall>s \<in> set cs. is_cast s" using Cons.prems(1) by simp
  from Cons.IH[OF this t] obtain dims' where "ty' = CoreTy_Array e dims'"
    and "allocatable_dims dims' \<longrightarrow> allocatable_dims d1" by blast
  with al show ?case by blast
qed

lemma path_prefix_comparable:
  assumes "path_prefix x z" and "path_prefix y z"
  shows "path_prefix x y \<or> path_prefix y x"
proof (cases "length x \<le> length y")
  case True
  have "take (length x) y = take (length x) (take (length y) z)" using assms(2) unfolding path_prefix_def by simp
  also have "\<dots> = take (length x) z" using True by (simp add: min_def)
  finally show ?thesis using assms(1) unfolding path_prefix_def by simp
next
  case False
  have "take (length y) x = take (length y) (take (length x) z)" using assms(1) unfolding path_prefix_def by simp
  also have "\<dots> = take (length y) z" using False by (simp add: min_def)
  finally show ?thesis using assms(2) unfolding path_prefix_def by simp
qed

lemma desc_sizes_rep:
  assumes rep: "rep_val genv enc hmap mx (CoreTy_Array e dims) (CV_Array al sizes elems) bs"
    and nf: "\<not> dims_all_fixed dims"
  shows "desc_sizes enc (length dims) bs = Some sizes"
proof -
  have D: "sizes_match_dims sizes dims \<and> sizes_valid sizes \<and> desc_dims_ok enc sizes bs" using rep nf by simp
  have "length sizes = length dims" using RepVal.sizes_match_dims_length D by blast
  with desc_sizes_of_dims_ok[OF venc] D show ?thesis by metis
qed



section \<open>The leaf of a location with casts\<close>

(* The node S is of a complete type, in mem; a location is at the end of a
   walk of casts cs from it, at q, of type ty, with the value va and the
   bytes bs. In mem' the value u is represented at q (as results_rep says
   of a ref argument), and u0 is what the casts make of it as an update of
   the node. Then either the array has no elements and the update changes
   nothing; or the node is represented in mem' by u0, and reaches what the
   piece of u reaches, and for an array T[*] seen through a view the block
   of its data (B), which is as it was. *)
lemma casts_leaf:
  assumes fk: "frame_kept RR DX mem mem'" and wf: "mem_wf mem"
    and own: "own_at mem tyS qS vS bsS" and ct: "is_complete_type tyS"
    and cs: "\<forall>s \<in> set cs. is_cast s"
    and po: "place_of G genv enc mem tyS qS cs q" and tp: "type_at_path genv tyS cs = Some ty"
    and gv: "get_value_at_path vS cs = Inr va" and rd: "mem_read mem q (gsz genv enc ty) = Some bs"
    and rd': "mem_read mem' q (gsz genv enc ty) = Some bs'" and rep': "rep_val genv enc hmap mem' ty u bs'"
    and ow': "val_owned genv enc mem' ty u bs'" and inc: "\<not> is_complete_type ty \<longrightarrow> bs' = bs"
    and nx: "piece_reach genv enc mem' ty u bs' \<subseteq> DX \<union> {MM_Next mem ..}"
    and up: "update_value_at_path vS cs u = Inr u0"
    and cl: "\<forall>b k. dirty RR b k \<longrightarrow> in_range qS (gsz genv enc tyS) b k
                \<longrightarrow> in_range (fst (piece_range genv enc ty q bs)) (snd (piece_range genv enc ty q bs)) b k"
    and bS: "\<forall>b off. qS = MP_Addr b off \<longrightarrow> \<not> inplace tyS \<longrightarrow> b \<notin> DX"
    and pin: "\<not> ptr_in DX (fst (piece_range genv enc ty q bs))"
  shows "(u0 = vS \<and> snd (piece_range genv enc ty q bs) = 0 \<and> piece_reach genv enc mem ty va bs = {}
            \<and> piece_reach genv enc mem' ty u bs' = {})
       \<or> (\<exists>B. leaf_new mem' tyS qS u0 (B \<union> piece_reach genv enc mem' ty u bs')
            \<and> B \<union> piece_reach genv enc mem ty va bs \<subseteq> reach_blocks genv enc mem tyS vS bsS
            \<and> B \<inter> DX = {}
            \<and> (B = {} \<longrightarrow> (inplace tyS \<or> (\<exists>e dims. ty = CoreTy_Array e dims \<and> allocatable_dims dims))
                 \<and> (snd (piece_range genv enc ty q bs) = 0 \<or> piece_range genv enc ty q bs = (qS, gsz genv enc tyS)))
            \<and> (B \<noteq> {} \<longrightarrow> \<not> inplace tyS \<and> mem_read mem' qS (gsz genv enc tyS) = Some bsS
                 \<and> (\<exists>blk od. B = {blk} \<and> fst (piece_range genv enc ty q bs) = MP_Addr blk od)))"
proof -
  note o = own_atD[OF own]
  let ?pr = "piece_range genv enc ty q bs"
  let ?X' = "piece_reach genv enc mem' ty u bs'"
  let ?X = "piece_reach genv enc mem ty va bs"
  let ?RS = "reach_blocks genv enc mem tyS vS bsS"
  let ?Good = "\<lambda>B. leaf_new mem' tyS qS u0 (B \<union> ?X') \<and> B \<union> ?X \<subseteq> ?RS \<and> B \<inter> DX = {}
            \<and> (B = {} \<longrightarrow> (inplace tyS \<or> (\<exists>e dims. ty = CoreTy_Array e dims \<and> allocatable_dims dims))
                 \<and> (snd ?pr = 0 \<or> ?pr = (qS, gsz genv enc tyS)))
            \<and> (B \<noteq> {} \<longrightarrow> \<not> inplace tyS \<and> mem_read mem' qS (gsz genv enc tyS) = Some bsS
                 \<and> (\<exists>blk od. B = {blk} \<and> fst ?pr = MP_Addr blk od))"
  from mem_read_Some_block[OF o(1)] obtain bq oq where qSe: "qS = MP_Addr bq oq" by blast
  show ?thesis
  proof (cases "cs = []")
    case True
    from po tp gv up True have eq: "q = qS" "ty = tyS" "va = vS" "u0 = u" by simp_all
    have be: "bs = bsS" using rd o(1) unfolding eq by simp
    have ln: "leaf_new mem' tyS qS u0 ?X'"
      unfolding leaf_new_def eq piece_reach_def using ct rd'[unfolded eq] rep'[unfolded eq] ow'[unfolded eq] by auto
    have sub: "?X \<subseteq> ?RS" unfolding eq be piece_reach_def using ct by simp
    have k1: "inplace tyS \<or> (\<exists>e dims. ty = CoreTy_Array e dims \<and> allocatable_dims dims)"
    proof (cases "inplace tyS")
      case False
      then obtain e dims where t: "tyS = CoreTy_Array e dims" and nf: "\<not> dims_all_fixed dims"
        unfolding inplace_def by blast
      from ct[unfolded t] have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by simp
      with pu_no_unknown_fixed[OF this] nf have "allocatable_dims dims" by blast
      with t eq(2) show ?thesis by blast
    qed simp
    have k2: "snd ?pr = 0 \<or> ?pr = (qS, gsz genv enc tyS)" unfolding eq piece_range_def using ct by simp
    have G: "?Good {}" using ln sub k1 k2 by simp
    show ?thesis by (rule disjI2, rule exI[of _ "{}"]) (rule G)
  next
    case ne: False
    have "\<exists>e dimsS dims al sizes elems al'. tyS = CoreTy_Array e dimsS \<and> ty = CoreTy_Array e dims
            \<and> vS = CV_Array al sizes elems \<and> va = CV_Array al' sizes elems
            \<and> sizes_match_dims sizes dimsS \<and> sizes_match_dims sizes dims
            \<and> ((q = qS \<and> dims_all_fixed dims = dims_all_fixed dimsS \<and> allocatable_dims dims = allocatable_dims dimsS
                  \<and> (dims_all_fixed dims \<longrightarrow> sizes_count sizes \<noteq> 0))
               \<or> (sizes_count sizes \<noteq> 0 \<and> dims_all_fixed dimsS \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims
                    \<and> desc_ptr enc bs = Some qS)
               \<or> (sizes_count sizes \<noteq> 0 \<and> \<not> dims_all_fixed dimsS \<and> \<not> allocatable_dims dims
                    \<and> (\<exists>blk od. desc_ptr enc bsS = Some (MP_Addr blk od)
                          \<and> (if dims_all_fixed dims then q = MP_Addr blk od
                              else desc_ptr enc bs = Some (MP_Addr blk od))))
               \<or> (sizes_count sizes = 0 \<and> \<not> allocatable_dims dims \<and> elems = fmempty))"
      by (rule casts_shape[OF own ct cs ne po tp gv rd])
    then obtain e dimsS dims al sizes elems al' where
      tyS: "tyS = CoreTy_Array e dimsS" and ty: "ty = CoreTy_Array e dims"
      and vS: "vS = CV_Array al sizes elems" and va: "va = CV_Array al' sizes elems"
      and mS: "sizes_match_dims sizes dimsS" and mT: "sizes_match_dims sizes dims"
      and K: "(q = qS \<and> dims_all_fixed dims = dims_all_fixed dimsS \<and> allocatable_dims dims = allocatable_dims dimsS
                  \<and> (dims_all_fixed dims \<longrightarrow> sizes_count sizes \<noteq> 0))
               \<or> (sizes_count sizes \<noteq> 0 \<and> dims_all_fixed dimsS \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims
                    \<and> desc_ptr enc bs = Some qS)
               \<or> (sizes_count sizes \<noteq> 0 \<and> \<not> dims_all_fixed dimsS \<and> \<not> allocatable_dims dims
                    \<and> (\<exists>blk od. desc_ptr enc bsS = Some (MP_Addr blk od)
                          \<and> (if dims_all_fixed dims then q = MP_Addr blk od
                              else desc_ptr enc bs = Some (MP_Addr blk od))))
               \<or> (sizes_count sizes = 0 \<and> \<not> allocatable_dims dims \<and> elems = fmempty)"
      by (elim exE conjE)
    from casts_type[OF cs ne tp] have wk: "array_dims_well_kinded dims" unfolding tyS ty by auto
    from casts_update[OF cs ne up] vS obtain al2 elems' where u: "u = CV_Array al2 sizes elems'"
      and u0: "u0 = CV_Array al sizes elems'" by auto
    have cte: "is_complete_type e" using ct unfolding tyS by simp
    note repS = o(2)[unfolded tyS vS]
    from place_of_sound[OF venc o(2) o(1) po gv] tp rd have rep: "rep_val genv enc hmap mem ty va bs" by auto
    have dom': "fmdom elems' = fset_of_list (all_indices sizes)" using rep'[unfolded ty u] by (auto elim: rep_val_Array_E)
    have fxc: "is_complete_type ty" if "dims_all_fixed dims"
      unfolding ty using cte pu_fixed_no_unknown[OF that] by simp
    have vinc: "\<not> is_complete_type ty" if "\<not> dims_all_fixed dims" and "\<not> allocatable_dims dims"
      unfolding ty using pu_no_unknown_fixed[of dims] that by auto
    have gfix: "gsz genv enc ty = gsz genv enc e * sizes_count sizes" if "dims_all_fixed dims"
      unfolding ty using that sizes_match_dims_fixed[OF mT that] by simp
    have gfixS: "gsz genv enc tyS = gsz genv enc e * sizes_count sizes" if "dims_all_fixed dimsS"
      unfolding tyS using that sizes_match_dims_fixed[OF mS that] by simp
    have fe: "flag_eq u0 u" unfolding flag_eq_def u u0 by blast
    have feS: "flag_eq va vS" unfolding flag_eq_def va vS by blast
    from K consider
        (same) "q = qS" "dims_all_fixed dims = dims_all_fixed dimsS" "allocatable_dims dims = allocatable_dims dimsS"
               "dims_all_fixed dims \<longrightarrow> sizes_count sizes \<noteq> 0"
      | (view) "sizes_count sizes \<noteq> 0" "dims_all_fixed dimsS" "\<not> dims_all_fixed dims" "\<not> allocatable_dims dims"
               "desc_ptr enc bs = Some qS"
      | (data) blk od where "sizes_count sizes \<noteq> 0" "\<not> dims_all_fixed dimsS" "\<not> allocatable_dims dims"
               "desc_ptr enc bsS = Some (MP_Addr blk od)"
               "if dims_all_fixed dims then q = MP_Addr blk od else desc_ptr enc bs = Some (MP_Addr blk od)"
      | (empty) "sizes_count sizes = 0" "\<not> allocatable_dims dims" "elems = fmempty"
      by (elim disjE conjE exE) blast+
    then show ?thesis
    proof cases
      case same
      note qe = same(1)
      show ?thesis
      proof (cases "dims_all_fixed dims")
        case fx: True
        then have fS: "dims_all_fixed dimsS" using same(2) by simp
        have de: "dims = dimsS"
          by (rule pu_fixed_dims_eq[OF fx fS])
             (use sizes_match_dims_fixed[OF mT fx] sizes_match_dims_fixed[OF mS fS] in simp)
        have tye: "ty = tyS" unfolding ty tyS de ..
        have be: "bs = bsS" using rd o(1) unfolding qe tye by simp
        note c = fxc[OF fx]
        note c' = c[unfolded tye]
        have ln: "leaf_new mem' tyS qS u0 ?X'"
          unfolding leaf_new_def piece_reach_def tye if_P[OF c'] flag_eq_rep[OF fe]
          using rd'[unfolded qe tye] rep'[unfolded tye] ow'[unfolded tye] by auto
        have sub: "?X \<subseteq> ?RS" unfolding piece_reach_def tye if_P[OF c'] be flag_eq_rep(2)[OF feS] by simp
        have k1: "inplace tyS" unfolding inplace_def tyS using fS by simp
        have nem: "\<not> empty_array ty" unfolding ty using fx same(4) sizes_match_dims_fixed[OF mT fx] by simp
        have k2: "?pr = (qS, gsz genv enc tyS)" unfolding piece_range_def using c nem qe tye by simp
        have G: "?Good {}" using ln sub k1 k2 by simp
        show ?thesis by (rule disjI2, rule exI[of _ "{}"]) (rule G)
      next
        case nf: False
        then have nfS: "\<not> dims_all_fixed dimsS" using same(2) by simp
        from ct[unfolded tyS] have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dimsS" by simp
        with pu_no_unknown_fixed[OF this] nfS have alS: "allocatable_dims dimsS" by blast
        then have alc: "allocatable_dims dims" using same(3) by simp
        have c: "is_complete_type ty" unfolding ty using cte alloc_dims_complete[OF wk alc] by simp
        have ge: "gsz genv enc ty = gsz genv enc tyS"
          unfolding ty tyS using nf nfS RepVal.sizes_match_dims_length[OF mT] RepVal.sizes_match_dims_length[OF mS]
          by simp
        have be: "bs = bsS" using rd o(1) unfolding qe ge by simp
        have "rep_val genv enc hmap mem' (CoreTy_Array e dimsS) (CV_Array al sizes elems') bs'
              \<and> gsz genv enc (CoreTy_Array e dimsS) = gsz genv enc (CoreTy_Array e dims)
              \<and> reach_blocks genv enc mem' (CoreTy_Array e dimsS) (CV_Array al sizes elems') bs'
                = reach_blocks genv enc mem' (CoreTy_Array e dims) (CV_Array al2 sizes elems') bs'"
          by (rule step_place_sound_cast_same[OF venc rep'[unfolded ty u] mS]) (use nf nfS alc in simp_all)
        then have repn: "rep_val genv enc hmap mem' tyS u0 bs'"
          and ren: "reach_blocks genv enc mem' tyS u0 bs' = reach_blocks genv enc mem' ty u bs'"
          unfolding tyS ty u u0 by blast+
        have own: "val_owned genv enc mem' tyS u0 bs'" using ow' unfolding tyS ty u u0 using nf nfS by simp
        have ln: "leaf_new mem' tyS qS u0 ?X'"
          unfolding leaf_new_def piece_reach_def if_P[OF c] using rd'[unfolded qe ge] repn own ren by auto
        have "reach_blocks genv enc mem ty va bsS = ?RS" unfolding ty tyS va vS using nf nfS by simp
        then have sub: "?X \<subseteq> ?RS" unfolding piece_reach_def if_P[OF c] be by simp
        have k1: "\<exists>e dims. ty = CoreTy_Array e dims \<and> allocatable_dims dims" using ty alc by blast
        have nem: "\<not> empty_array ty" unfolding ty using nf by simp
        have k2: "?pr = (qS, gsz genv enc tyS)" unfolding piece_range_def using c nem qe ge by simp
        have G: "?Good {}" using ln sub k1 k2 by simp
        show ?thesis by (rule disjI2, rule exI[of _ "{}"]) (rule G)
      qed
    next
      case view
      note nz = view(1) and fS = view(2) and nf = view(3) and na = view(4) and dp = view(5)
      note ic = vinc[OF nf na]
      have be: "bs' = bs" using inc ic by simp
      have "\<exists>blk od data. desc_ptr enc bs = Some (MP_Addr blk od)
              \<and> own_at mem' (CoreTy_Array e dimsS) (MP_Addr blk od) (CV_Array al sizes elems') data
              \<and> reach_blocks genv enc mem' (CoreTy_Array e dims) (CV_Array al2 sizes elems') bs
                  = insert blk (reach_blocks genv enc mem' (CoreTy_Array e dimsS) (CV_Array al sizes elems') data)"
        by (rule own_at_desc_data[OF rd'[unfolded ty be] rep'[unfolded ty u be] ow'[unfolded ty u be] nf nz fS mS])
      then obtain blk od data where dpb: "desc_ptr enc bs = Some (MP_Addr blk od)"
        and ownN: "own_at mem' (CoreTy_Array e dimsS) (MP_Addr blk od) (CV_Array al sizes elems') data"
        and reN: "reach_blocks genv enc mem' (CoreTy_Array e dims) (CV_Array al2 sizes elems') bs
                  = insert blk (reach_blocks genv enc mem' (CoreTy_Array e dimsS) (CV_Array al sizes elems') data)"
        by (elim exE conjE)
      have qS: "qS = MP_Addr blk od" using dp dpb by simp
      note oN = own_atD[OF ownN]
      have nb: "blk \<notin> reach_blocks genv enc mem' (CoreTy_Array e dimsS) (CV_Array al sizes elems') data"
        by (rule oN(4)[OF refl])
      have X': "?X' = reach_blocks genv enc mem' (CoreTy_Array e dimsS) (CV_Array al sizes elems') data"
        unfolding piece_reach_def if_not_P[OF ic] be using reN[folded ty u] dpb nb by simp
      have ln: "leaf_new mem' tyS qS u0 ?X'"
        unfolding leaf_new_def X' unfolding tyS u0 qS using oN(1,2,3) by auto
      have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)" using dpb unfolding desc_ptr_def .
      have rdN: "mem_read mem (MP_Addr blk od) (gsz genv enc e * sizes_count sizes) = Some bsS"
        using o(1) unfolding qS gfixS[OF fS] .
      have re: "reach_blocks genv enc mem ty va bs = insert blk ?RS"
        unfolding ty va tyS vS by (rule reach_desc_fixed[OF nf fS dec rdN])
      have sub: "?X \<subseteq> ?RS" unfolding piece_reach_def if_not_P[OF ic] re using dpb by auto
      have k1: "inplace tyS" unfolding inplace_def tyS using fS by simp
      have k2: "?pr = (qS, gsz genv enc tyS)"
        unfolding ty gfixS[OF fS] by (rule wr_range_desc[OF ic[unfolded ty] dp desc_sizes_rep[OF rep[unfolded ty va] nf]])
      have G: "?Good {}" using ln sub k1 k2 by simp
      show ?thesis by (rule disjI2, rule exI[of _ "{}"]) (rule G)
    next
      case (data blk od)
      note nz = data(1) and nfS = data(2) and na = data(3) and dpS = data(4) and iff = data(5)
      have ninp: "\<not> inplace tyS" unfolding inplace_def tyS using nfS by simp
      have decS: "decode_ptr enc (take (enc_ptr_size enc) bsS) = Some (MP_Addr blk od)" using dpS unfolding desc_ptr_def .
      have blkS: "blk \<in> ?RS" unfolding tyS vS using nfS decS by simp
      have bne: "bq \<noteq> blk" using o(4)[OF qSe] blkS by blast
      have "\<exists>blk od data. desc_ptr enc bsS = Some (MP_Addr blk od)
           \<and> take (enc_ptr_size enc) bsS = encode_ptr enc (MP_Addr blk od)
           \<and> decode_ptr enc (take (enc_ptr_size enc) bsS) = Some (MP_Addr blk od)
           \<and> data_region_ok mem (allocatable_dims dimsS) (MP_Addr blk od) (gsz genv enc e * sizes_count sizes) data
           \<and> mem_read mem (MP_Addr blk od) (gsz genv enc e * sizes_count sizes) = Some data
           \<and> desc_sizes enc (length dimsS) bsS = Some sizes"
        by (rule desc_parts[OF repS nfS nz])
      then obtain blk2 od2 dataS where dp2: "desc_ptr enc bsS = Some (MP_Addr blk2 od2)"
        and rdd2: "mem_read mem (MP_Addr blk2 od2) (gsz genv enc e * sizes_count sizes) = Some dataS" by (elim exE conjE)
      have e2: "blk2 = blk" "od2 = od" using dpS dp2 by simp_all
      note rdd = rdd2[unfolded e2]
      \<comment> \<open>the fixed array of the data, in the new memory\<close>
      have "\<exists>dimsN al3. dims_all_fixed dimsN \<and> sizes_match_dims sizes dimsN
              \<and> leaf_new mem' (CoreTy_Array e dimsN) (MP_Addr blk od) (CV_Array al3 sizes elems') ?X'
              \<and> fst ?pr = MP_Addr blk od
              \<and> ?X \<subseteq> reach_blocks genv enc mem (CoreTy_Array e dimsN) (CV_Array al sizes elems) dataS"
      proof (cases "dims_all_fixed dims")
        case fx: True
        with iff have qe: "q = MP_Addr blk od" by simp
        note c = fxc[OF fx]
        have ln: "leaf_new mem' (CoreTy_Array e dims) (MP_Addr blk od) (CV_Array al2 sizes elems') ?X'"
          unfolding leaf_new_def piece_reach_def if_P[OF c]
          using rd'[unfolded qe ty] rep'[unfolded ty u] ow'[unfolded ty u] unfolding ty u by auto
        have nem: "\<not> empty_array ty" unfolding ty using fx nz sizes_match_dims_fixed[OF mT fx] by simp
        have pr: "fst ?pr = MP_Addr blk od" unfolding piece_range_def using c nem qe by simp
        have be: "bs = dataS" using rd rdd unfolding qe gfix[OF fx] by simp
        have "?X = reach_blocks genv enc mem (CoreTy_Array e dims) (CV_Array al sizes elems) dataS"
          unfolding piece_reach_def if_P[OF c] be unfolding ty va using fx by simp
        with fx mT ln pr show ?thesis by blast
      next
        case nf: False
        with iff have dpb: "desc_ptr enc bs = Some (MP_Addr blk od)" by simp
        note ic = vinc[OF nf na]
        have be: "bs' = bs" using inc ic by simp
        define dimsN where "dimsN = map CoreDim_Fixed sizes"
        have fxN: "dims_all_fixed dimsN" and mN: "sizes_match_dims sizes dimsN"
          unfolding dimsN_def by (rule pu_fixed_of_sizes, rule pu_match_of_sizes)
        have "\<exists>blk od data. desc_ptr enc bs = Some (MP_Addr blk od)
              \<and> own_at mem' (CoreTy_Array e dimsN) (MP_Addr blk od) (CV_Array al sizes elems') data
              \<and> reach_blocks genv enc mem' (CoreTy_Array e dims) (CV_Array al2 sizes elems') bs
                  = insert blk (reach_blocks genv enc mem' (CoreTy_Array e dimsN) (CV_Array al sizes elems') data)"
          by (rule own_at_desc_data[OF rd'[unfolded ty be] rep'[unfolded ty u be] ow'[unfolded ty u be] nf nz fxN mN])
        then obtain blk3 od3 data where dp3: "desc_ptr enc bs = Some (MP_Addr blk3 od3)"
          and ownN: "own_at mem' (CoreTy_Array e dimsN) (MP_Addr blk3 od3) (CV_Array al sizes elems') data"
          and reN: "reach_blocks genv enc mem' (CoreTy_Array e dims) (CV_Array al2 sizes elems') bs
                  = insert blk3 (reach_blocks genv enc mem' (CoreTy_Array e dimsN) (CV_Array al sizes elems') data)"
          by (elim exE conjE)
        have e3: "blk3 = blk" "od3 = od" using dpb dp3 by simp_all
        note oN = own_atD[OF ownN[unfolded e3]]
        have nb: "blk \<notin> reach_blocks genv enc mem' (CoreTy_Array e dimsN) (CV_Array al sizes elems') data"
          by (rule oN(4)[OF refl])
        have X': "?X' = reach_blocks genv enc mem' (CoreTy_Array e dimsN) (CV_Array al sizes elems') data"
          unfolding piece_reach_def if_not_P[OF ic] be using reN[unfolded e3, folded ty u] dpb nb by simp
        have ln: "leaf_new mem' (CoreTy_Array e dimsN) (MP_Addr blk od) (CV_Array al sizes elems') ?X'"
          unfolding leaf_new_def X' using oN(1,2,3) by auto
        have pr: "fst ?pr = MP_Addr blk od"
          unfolding ty wr_range_desc[OF ic[unfolded ty] dpb desc_sizes_rep[OF rep[unfolded ty va] nf]] by simp
        have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)" using dpb unfolding desc_ptr_def .
        have re: "reach_blocks genv enc mem ty va bs
              = insert blk (reach_blocks genv enc mem (CoreTy_Array e dimsN) (CV_Array al sizes elems) dataS)"
          unfolding ty va by (rule reach_desc_fixed[OF nf fxN dec rdd])
        have "?X \<subseteq> reach_blocks genv enc mem (CoreTy_Array e dimsN) (CV_Array al sizes elems) dataS"
          unfolding piece_reach_def if_not_P[OF ic] re using dpb by auto
        with fxN mN ln pr show ?thesis by blast
      qed
      then obtain dimsN al3 where fxN: "dims_all_fixed dimsN" and mN: "sizes_match_dims sizes dimsN"
        and new: "leaf_new mem' (CoreTy_Array e dimsN) (MP_Addr blk od) (CV_Array al3 sizes elems') ?X'"
        and prq: "fst ?pr = MP_Addr blk od"
        and old: "?X \<subseteq> reach_blocks genv enc mem (CoreTy_Array e dimsN) (CV_Array al sizes elems) dataS"
        by (elim exE conjE)
      \<comment> \<open>the descriptor is as it was\<close>
      have bD: "bq \<notin> DX" by (rule bS[rule_format, OF qSe ninp])
      have rdS': "mem_read mem' qS (gsz genv enc tyS) = Some bsS" unfolding qSe
      proof (rule fk_read_clean[OF fk o(1)[unfolded qSe] bD], intro allI impI notI)
        fix k assume k: "oq \<le> k \<and> k < oq + gsz genv enc tyS" and dk: "dirty RR bq k"
        have "in_range qS (gsz genv enc tyS) bq k" unfolding qSe using k by simp
        from cl[rule_format, OF dk this] prq bne show False by simp
      qed
      have blkD: "blk \<notin> DX" using pin prq by simp
      from mem_read_Some_block[OF rdd] obtain dd where "fmlookup (MM_Blocks mem) blk = Some dd" by auto
      with wf have live: "blk < MM_Next mem" unfolding mem_wf_def by (metis fmdom'I)
      have blkX: "blk \<notin> ?X'" using nx blkD live by auto
      have ln: "leaf_new mem' tyS qS u0 (insert blk ?X')"
        unfolding tyS u0
        by (rule desc_leaf[OF fk own[unfolded tyS vS] nfS nz dpS fxN mN new rdS'[unfolded tyS] blkD blkX])
      have reS: "?RS = insert blk (reach_blocks genv enc mem (CoreTy_Array e dimsN) (CV_Array al sizes elems) dataS)"
        unfolding tyS vS by (rule reach_desc_fixed[OF nfS fxN decS rdd])
      from old have sub: "insert blk ?X \<subseteq> ?RS" unfolding reS by blast
      have G: "?Good {blk}" using ln sub blkD ninp rdS' prq by simp
      show ?thesis by (rule disjI2, rule exI[of _ "{blk}"]) (rule G)
    next
      case empty
      note z = empty(1) and na = empty(2) and el = empty(3)
      have el': "elems' = fmempty" by (rule fmap_ext) (simp add: no_elems_of_count_0[OF dom' z])
      have a: "u0 = vS" unfolding u0 vS el el' ..
      have b: "snd ?pr = 0"
      proof (cases "dims_all_fixed dims")
        case fx: True
        have "empty_array ty" unfolding ty using fx z sizes_match_dims_fixed[OF mT fx] by simp
        with fxc[OF fx] show ?thesis unfolding piece_range_def by simp
      next
        case nf: False
        note ic = vinc[OF nf na]
        show ?thesis unfolding piece_range_def ty using ic[unfolded ty] desc_sizes_rep[OF rep[unfolded ty va] nf] z
          by (simp split: option.splits del: is_complete_type.simps)
      qed
      have c: "?X = {}" unfolding ty va el by (rule piece_reach_no_elems[OF na])
      have d: "?X' = {}" unfolding ty u el' by (rule piece_reach_no_elems[OF na])
      from a b c d show ?thesis by blast
    qed
  qed
qed



section \<open>The piece of a location with casts, after the node has changed\<close>

(* The node K is of a complete type, in mem; a location (a target of a
   frame) is at the end of a walk of casts cs from it, at q, of type ty. In
   mem' the node is represented by wK. If the location is a view, its
   descriptor has the bytes that it had; and if the node is an array T[*]
   that the location sees through a type that is not allocatable, the
   descriptor of the node has the bytes that it had. Then the piece of the
   location has the range that it had, and reaches no more than the node
   does in mem' (apart from the block B of the data of a T[*] node, which
   is not of the piece). *)
lemma casts_piece:
  assumes own: "own_at mem tyK qK vK bsK" and ct: "is_complete_type tyK"
    and cs: "\<forall>s \<in> set cs. is_cast s"
    and po: "place_of G genv enc mem tyK qK cs q" and tp: "type_at_path genv tyK cs = Some ty"
    and gv: "get_value_at_path vK cs = Inr va" and rd: "mem_read mem q (gsz genv enc ty) = Some bs"
    and new: "leaf_new mem' tyK qK wK Y" and gw: "get_value_at_path wK cs = Inr wa"
    and rd': "mem_read mem' q (gsz genv enc ty) = Some bs'" and inc: "\<not> is_complete_type ty \<longrightarrow> bs' = bs"
    and dk: "\<not> inplace tyK \<longrightarrow> (\<forall>e dims. ty = CoreTy_Array e dims \<longrightarrow> \<not> allocatable_dims dims)
               \<longrightarrow> mem_read mem' qK (gsz genv enc tyK) = Some bsK"
  shows "piece_range genv enc ty q bs' = piece_range genv enc ty q bs
       \<and> (\<exists>B. piece_reach genv enc mem' ty wa bs' \<subseteq> Y - B
            \<and> piece_reach genv enc mem ty va bs = reach_blocks genv enc mem tyK vK bsK - B)"
proof -
  note o = own_atD[OF own]
  let ?RK = "reach_blocks genv enc mem tyK vK bsK"
  let ?X' = "piece_reach genv enc mem' ty wa bs'"
  let ?X = "piece_reach genv enc mem ty va bs"
  from new[unfolded leaf_new_def] obtain bsK' where rdK': "mem_read mem' qK (gsz genv enc tyK) = Some bsK'"
    and repK': "rep_val genv enc hmap mem' tyK wK bsK'" and owK': "val_owned genv enc mem' tyK wK bsK'"
    and reK': "reach_blocks genv enc mem' tyK wK bsK' \<subseteq> Y" by blast
  from mem_read_Some_block[OF o(1)] obtain bq oq where qKe: "qK = MP_Addr bq oq" by blast
  show ?thesis
  proof (cases "cs = []")
    case True
    from po tp gv gw True have eq: "q = qK" "ty = tyK" "va = vK" "wa = wK" by simp_all
    have b1: "bs = bsK" and b2: "bs' = bsK'" using rd rd' o(1) rdK' unfolding eq by simp_all
    have "piece_range genv enc ty q bs' = piece_range genv enc ty q bs" unfolding eq piece_range_def using ct by simp
    moreover have "?X' \<subseteq> Y - {}" unfolding eq b2 piece_reach_def using ct reK' by simp
    moreover have "?X = ?RK - {}" unfolding eq b1 piece_reach_def using ct by simp
    ultimately show ?thesis by blast
  next
    case ne: False
    have "\<exists>e dimsK dims al sizes elems al'. tyK = CoreTy_Array e dimsK \<and> ty = CoreTy_Array e dims
            \<and> vK = CV_Array al sizes elems \<and> va = CV_Array al' sizes elems
            \<and> sizes_match_dims sizes dimsK \<and> sizes_match_dims sizes dims
            \<and> ((q = qK \<and> dims_all_fixed dims = dims_all_fixed dimsK \<and> allocatable_dims dims = allocatable_dims dimsK
                  \<and> (dims_all_fixed dims \<longrightarrow> sizes_count sizes \<noteq> 0))
               \<or> (sizes_count sizes \<noteq> 0 \<and> dims_all_fixed dimsK \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims
                    \<and> desc_ptr enc bs = Some qK)
               \<or> (sizes_count sizes \<noteq> 0 \<and> \<not> dims_all_fixed dimsK \<and> \<not> allocatable_dims dims
                    \<and> (\<exists>blk od. desc_ptr enc bsK = Some (MP_Addr blk od)
                          \<and> (if dims_all_fixed dims then q = MP_Addr blk od
                              else desc_ptr enc bs = Some (MP_Addr blk od))))
               \<or> (sizes_count sizes = 0 \<and> \<not> allocatable_dims dims \<and> elems = fmempty))"
      by (rule casts_shape[OF own ct cs ne po tp gv rd])
    then obtain e dimsK dims al sizes elems al' where
      tyK: "tyK = CoreTy_Array e dimsK" and ty: "ty = CoreTy_Array e dims"
      and vK: "vK = CV_Array al sizes elems" and va: "va = CV_Array al' sizes elems"
      and mK: "sizes_match_dims sizes dimsK" and mT: "sizes_match_dims sizes dims"
      and K: "(q = qK \<and> dims_all_fixed dims = dims_all_fixed dimsK \<and> allocatable_dims dims = allocatable_dims dimsK
                  \<and> (dims_all_fixed dims \<longrightarrow> sizes_count sizes \<noteq> 0))
               \<or> (sizes_count sizes \<noteq> 0 \<and> dims_all_fixed dimsK \<and> \<not> dims_all_fixed dims \<and> \<not> allocatable_dims dims
                    \<and> desc_ptr enc bs = Some qK)
               \<or> (sizes_count sizes \<noteq> 0 \<and> \<not> dims_all_fixed dimsK \<and> \<not> allocatable_dims dims
                    \<and> (\<exists>blk od. desc_ptr enc bsK = Some (MP_Addr blk od)
                          \<and> (if dims_all_fixed dims then q = MP_Addr blk od
                              else desc_ptr enc bs = Some (MP_Addr blk od))))
               \<or> (sizes_count sizes = 0 \<and> \<not> allocatable_dims dims \<and> elems = fmempty)"
      by (elim exE conjE)
    from casts_type[OF cs ne tp] have wk: "array_dims_well_kinded dims" unfolding tyK ty by auto
    from casts_array[OF cs ne gw] obtain aw sizesW elemsW aw' where wK: "wK = CV_Array aw sizesW elemsW"
      and wa: "wa = CV_Array aw' sizesW elemsW" by blast
    have cte: "is_complete_type e" using ct unfolding tyK by simp
    note repK = o(2)[unfolded tyK vK]
    from place_of_sound[OF venc o(2) o(1) po gv] tp rd have rep: "rep_val genv enc hmap mem ty va bs" by auto
    from repK'[unfolded tyK wK] have mW: "sizes_match_dims sizesW dimsK"
      and domW: "fmdom elemsW = fset_of_list (all_indices sizesW)" by (auto elim: rep_val_Array_E)
    have fxc: "is_complete_type ty" if "dims_all_fixed dims"
      unfolding ty using cte pu_fixed_no_unknown[OF that] by simp
    have vinc: "\<not> is_complete_type ty" if "\<not> dims_all_fixed dims" and "\<not> allocatable_dims dims"
      unfolding ty using pu_no_unknown_fixed[of dims] that by auto
    have gfix: "gsz genv enc ty = gsz genv enc e * sizes_count sizes" if "dims_all_fixed dims"
      unfolding ty using that sizes_match_dims_fixed[OF mT that] by simp
    have gfixK: "gsz genv enc tyK = gsz genv enc e * sizes_count sizes" if "dims_all_fixed dimsK"
      unfolding tyK using that sizes_match_dims_fixed[OF mK that] by simp
    have feK: "flag_eq va vK" unfolding flag_eq_def va vK by blast
    have feW: "flag_eq wa wK" unfolding flag_eq_def wa wK by blast
    \<comment> \<open>the sizes of the node are the sizes that it had\<close>
    have szW: "sizesW = sizes" if "dims_all_fixed dimsK \<or> bsK' = bsK"
    proof (cases "dims_all_fixed dimsK")
      case True
      from sizes_match_dims_fixed[OF mW True] sizes_match_dims_fixed[OF mK True] show ?thesis by simp
    next
      case False
      with that have be: "bsK' = bsK" by simp
      from desc_sizes_rep[OF repK'[unfolded tyK wK be] False] desc_sizes_rep[OF repK False] show ?thesis by simp
    qed
    have ninp: "\<not> inplace tyK" if "\<not> dims_all_fixed dimsK" unfolding inplace_def tyK using that by simp
    have kept: "bsK' = bsK" if "\<not> dims_all_fixed dimsK" and "\<not> allocatable_dims dims"
    proof -
      have "\<forall>e' dims'. ty = CoreTy_Array e' dims' \<longrightarrow> \<not> allocatable_dims dims'" unfolding ty using that(2) by simp
      from dk[rule_format, OF ninp[OF that(1)] this[rule_format]] rdK' show ?thesis by simp
    qed
    from K consider
        (same) "q = qK" "dims_all_fixed dims = dims_all_fixed dimsK" "allocatable_dims dims = allocatable_dims dimsK"
               "dims_all_fixed dims \<longrightarrow> sizes_count sizes \<noteq> 0"
      | (view) "sizes_count sizes \<noteq> 0" "dims_all_fixed dimsK" "\<not> dims_all_fixed dims" "\<not> allocatable_dims dims"
               "desc_ptr enc bs = Some qK"
      | (data) blk od where "sizes_count sizes \<noteq> 0" "\<not> dims_all_fixed dimsK" "\<not> allocatable_dims dims"
               "desc_ptr enc bsK = Some (MP_Addr blk od)"
               "if dims_all_fixed dims then q = MP_Addr blk od else desc_ptr enc bs = Some (MP_Addr blk od)"
      | (empty) "sizes_count sizes = 0" "\<not> allocatable_dims dims" "elems = fmempty"
      by (elim disjE conjE exE) blast+
    then show ?thesis
    proof cases
      case same
      note qe = same(1)
      have c: "is_complete_type ty"
      proof (cases "dims_all_fixed dims")
        case True
        then show ?thesis by (rule fxc)
      next
        case nf: False
        then have nfK: "\<not> dims_all_fixed dimsK" using same(2) by simp
        from ct[unfolded tyK] have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dimsK" by simp
        with pu_no_unknown_fixed[OF this] nfK have "allocatable_dims dimsK" by blast
        then have alc: "allocatable_dims dims" using same(3) by simp
        show ?thesis unfolding ty using cte alloc_dims_complete[OF wk alc] by simp
      qed
      have ge: "gsz genv enc ty = gsz genv enc tyK"
      proof (cases "dims_all_fixed dims")
        case True
        then have "dims_all_fixed dimsK" using same(2) by simp
        from gfix[OF True] gfixK[OF this] show ?thesis by simp
      next
        case False
        then have "\<not> dims_all_fixed dimsK" using same(2) by simp
        with False show ?thesis
          unfolding ty tyK using RepVal.sizes_match_dims_length[OF mT] RepVal.sizes_match_dims_length[OF mK] by simp
      qed
      have b1: "bs = bsK" and b2: "bs' = bsK'" using rd rd' o(1) rdK' unfolding qe ge by simp_all
      have r1: "reach_blocks genv enc mem' ty wa bsK' = reach_blocks genv enc mem' tyK wK bsK'"
        unfolding ty tyK wa wK using same(2) by simp
      have r0: "reach_blocks genv enc mem ty va bsK = ?RK" unfolding ty tyK va vK using same(2) by simp
      have "piece_range genv enc ty q bs' = piece_range genv enc ty q bs" unfolding piece_range_def using c by simp
      moreover have "?X' \<subseteq> Y - {}" unfolding b2 piece_reach_def if_P[OF c] r1 using reK' by simp
      moreover have "?X = ?RK - {}" unfolding b1 piece_reach_def if_P[OF c] r0 by simp
      ultimately show ?thesis by blast
    next
      case view
      note nz = view(1) and fK = view(2) and nf = view(3) and na = view(4) and dp = view(5)
      note ic = vinc[OF nf na]
      have be: "bs' = bs" using inc ic by simp
      note sw = szW[OF disjI1[OF fK]]
      have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr bq oq)" using dp unfolding desc_ptr_def qKe .
      have rdN': "mem_read mem' (MP_Addr bq oq) (gsz genv enc e * sizes_count sizes) = Some bsK'"
        using rdK' unfolding qKe gfixK[OF fK] .
      have rdN: "mem_read mem (MP_Addr bq oq) (gsz genv enc e * sizes_count sizes) = Some bsK"
        using o(1) unfolding qKe gfixK[OF fK] .
      have re': "reach_blocks genv enc mem' ty wa bs = insert bq (reach_blocks genv enc mem' tyK wK bsK')"
        unfolding ty wa tyK wK sw by (rule reach_desc_fixed[OF nf fK dec rdN'])
      have re: "reach_blocks genv enc mem ty va bs = insert bq ?RK"
        unfolding ty va tyK vK by (rule reach_desc_fixed[OF nf fK dec rdN])
      have nb: "bq \<notin> ?RK" by (rule o(4)[OF qKe])
      have "piece_range genv enc ty q bs' = piece_range genv enc ty q bs" unfolding be ..
      moreover have "?X' \<subseteq> Y - {}" unfolding be piece_reach_def if_not_P[OF ic] re' using reK' dp[unfolded qKe] by auto
      moreover have "?X = ?RK - {}" unfolding piece_reach_def if_not_P[OF ic] re using nb dp[unfolded qKe] by auto
      ultimately show ?thesis by blast
    next
      case (data blk od)
      note nz = data(1) and nfK = data(2) and na = data(3) and dpK = data(4) and iff = data(5)
      note kb = kept[OF nfK na]
      note sw = szW[OF disjI2[OF kb]]
      define dimsF where "dimsF = (if dims_all_fixed dims then dims else map CoreDim_Fixed sizes)"
      have fxF: "dims_all_fixed dimsF" unfolding dimsF_def using pu_fixed_of_sizes by simp
      have mF: "sizes_match_dims sizes dimsF" unfolding dimsF_def using mT pu_match_of_sizes by simp
      have gF: "gsz genv enc (CoreTy_Array e dimsF) = gsz genv enc e * sizes_count sizes"
        using fxF sizes_match_dims_fixed[OF mF fxF] by simp
      have "\<exists>blk od data. desc_ptr enc bsK = Some (MP_Addr blk od)
              \<and> own_at mem (CoreTy_Array e dimsF) (MP_Addr blk od) (CV_Array al' sizes elems) data
              \<and> reach_blocks genv enc mem (CoreTy_Array e dimsK) (CV_Array al sizes elems) bsK
                  = insert blk (reach_blocks genv enc mem (CoreTy_Array e dimsF) (CV_Array al' sizes elems) data)"
        by (rule own_at_desc_data[OF o(1)[unfolded tyK] repK o(3)[unfolded tyK vK] nfK nz fxF mF])
      then obtain blk1 od1 dataD where dp1: "desc_ptr enc bsK = Some (MP_Addr blk1 od1)"
        and ownD0: "own_at mem (CoreTy_Array e dimsF) (MP_Addr blk1 od1) (CV_Array al' sizes elems) dataD"
        and reD0: "reach_blocks genv enc mem (CoreTy_Array e dimsK) (CV_Array al sizes elems) bsK
                  = insert blk1 (reach_blocks genv enc mem (CoreTy_Array e dimsF) (CV_Array al' sizes elems) dataD)"
        by (elim exE conjE)
      have e1: "blk1 = blk" "od1 = od" using dpK dp1 by simp_all
      note ownD = ownD0[unfolded e1] and reD = reD0[unfolded e1, folded tyK vK]
      note oD = own_atD[OF ownD]
      let ?RD = "reach_blocks genv enc mem (CoreTy_Array e dimsF) (CV_Array al' sizes elems) dataD"
      have nbD: "blk \<notin> ?RD" by (rule oD(4)[OF refl])
      have "\<exists>blk od data. desc_ptr enc bsK = Some (MP_Addr blk od)
              \<and> own_at mem' (CoreTy_Array e dimsF) (MP_Addr blk od) (CV_Array aw' sizes elemsW) data
              \<and> reach_blocks genv enc mem' (CoreTy_Array e dimsK) (CV_Array aw sizes elemsW) bsK
                  = insert blk (reach_blocks genv enc mem' (CoreTy_Array e dimsF) (CV_Array aw' sizes elemsW) data)"
        by (rule own_at_desc_data[OF rdK'[unfolded tyK kb] repK'[unfolded tyK wK kb sw] owK'[unfolded tyK wK kb sw]
              nfK nz fxF mF])
      then obtain blk2 od2 dataW where dp2: "desc_ptr enc bsK = Some (MP_Addr blk2 od2)"
        and ownW0: "own_at mem' (CoreTy_Array e dimsF) (MP_Addr blk2 od2) (CV_Array aw' sizes elemsW) dataW"
        and reW0: "reach_blocks genv enc mem' (CoreTy_Array e dimsK) (CV_Array aw sizes elemsW) bsK
                  = insert blk2 (reach_blocks genv enc mem' (CoreTy_Array e dimsF) (CV_Array aw' sizes elemsW) dataW)"
        by (elim exE conjE)
      have e2: "blk2 = blk" "od2 = od" using dpK dp2 by simp_all
      note ownW = ownW0[unfolded e2] and reW = reW0[unfolded e2]
      note oW = own_atD[OF ownW]
      let ?RW = "reach_blocks genv enc mem' (CoreTy_Array e dimsF) (CV_Array aw' sizes elemsW) dataW"
      have nbW: "blk \<notin> ?RW" by (rule oW(4)[OF refl])
      have RWY: "?RW \<subseteq> Y - {blk}" using reK'[unfolded tyK wK kb sw reW] nbW by blast
      have RDK: "?RD = ?RK - {blk}" unfolding reD using nbD by blast
      show ?thesis
      proof (cases "dims_all_fixed dims")
        case fx: True
        with iff have qe: "q = MP_Addr blk od" by simp
        have dF: "dimsF = dims" unfolding dimsF_def using fx by simp
        note c = fxc[OF fx]
        have b1: "bs = dataD" using rd oD(1) unfolding qe ty dF by simp
        have b2: "bs' = dataW" using rd' oW(1) unfolding qe ty dF by simp
        have x': "?X' = ?RW" unfolding piece_reach_def if_P[OF c] b2 unfolding ty wa sw dF ..
        have x: "?X = ?RD" unfolding piece_reach_def if_P[OF c] b1 unfolding ty va dF ..
        have pr: "piece_range genv enc ty q bs' = piece_range genv enc ty q bs" unfolding piece_range_def using c by simp
        have "?X' \<subseteq> Y - {blk} \<and> ?X = ?RK - {blk}" unfolding x' x using RWY RDK by (intro conjI)
        with pr show ?thesis by blast
      next
        case nf: False
        with iff have dpb: "desc_ptr enc bs = Some (MP_Addr blk od)" by simp
        note ic = vinc[OF nf na]
        have be: "bs' = bs" using inc ic by simp
        have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)" using dpb unfolding desc_ptr_def .
        have re': "reach_blocks genv enc mem' ty wa bs = insert blk ?RW"
          unfolding ty wa sw by (rule reach_desc_fixed[OF nf fxF dec oW(1)[unfolded gF]])
        have re: "reach_blocks genv enc mem ty va bs = insert blk ?RD"
          unfolding ty va by (rule reach_desc_fixed[OF nf fxF dec oD(1)[unfolded gF]])
        have x': "?X' = ?RW" unfolding be piece_reach_def if_not_P[OF ic] re' using dpb nbW by simp
        have x: "?X = ?RD" unfolding piece_reach_def if_not_P[OF ic] re using dpb nbD by simp
        have pr: "piece_range genv enc ty q bs' = piece_range genv enc ty q bs" unfolding be ..
        have "?X' \<subseteq> Y - {blk} \<and> ?X = ?RK - {blk}" unfolding x' x using RWY RDK by (intro conjI)
        with pr show ?thesis by blast
      qed
    next
      case empty
      note z = empty(1) and na = empty(2) and el = empty(3)
      have rK: "?RK = {}"
      proof (cases "dims_all_fixed dimsK")
        case True
        then show ?thesis unfolding tyK vK el by simp
      next
        case False
        from repK False obtain p where tk: "take (enc_ptr_size enc) bsK = encode_ptr enc p"
          and pz: "sizes_count sizes = 0 \<longrightarrow> p = MP_Null" by (auto elim: rep_val_Desc_E)
        from pz z have pn: "p = MP_Null" by simp
        have "decode_ptr enc (take (enc_ptr_size enc) bsK) = Some MP_Null"
          unfolding tk pn by (rule decode_ptr_encode_ptr[OF venc])
        with False show ?thesis unfolding tyK vK by simp
      qed
      have sw: "sizesW = sizes"
      proof (cases "dims_all_fixed dimsK")
        case True
        then show ?thesis by (rule szW[OF disjI1])
      next
        case False
        show ?thesis by (rule szW[OF disjI2[OF kept[OF False na]]])
      qed
      have elW: "elemsW = fmempty" by (rule fmap_ext) (simp add: no_elems_of_count_0[OF domW[unfolded sw] z])
      have x: "?X = {}" unfolding ty va el by (rule piece_reach_no_elems[OF na])
      have x': "?X' = {}" unfolding ty wa elW by (rule piece_reach_no_elems[OF na])
      have "piece_range genv enc ty q bs' = piece_range genv enc ty q bs"
      proof (cases "dims_all_fixed dims")
        case True
        from fxc[OF True] show ?thesis unfolding piece_range_def by simp
      next
        case False
        from inc vinc[OF False na] show ?thesis by simp
      qed
      moreover have "?X' \<subseteq> Y - {} \<and> ?X = ?RK - {}" unfolding x x' rK by simp
      ultimately show ?thesis by blast
    qed
  qed
qed


end

end
