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
    and cs: "\<forall>s \<in> set cs. is_cast s"
    and po: "place_of G genv enc mem tyS qS cs q" and tp: "type_at_path genv tyS cs = Some ty"
    and gv: "get_value_at_path vS cs = Inr va" and rd: "mem_read mem q (gsz genv enc ty) = Some bs"
  shows "(cs = [] \<and> ty = tyS \<and> q = qS \<and> va = vS)
       \<or> (\<exists>e dimsS dims al sizes elems al'. cs \<noteq> [] \<and> tyS = CoreTy_Array e dimsS \<and> ty = CoreTy_Array e dims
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
               \<or> (sizes_count sizes = 0 \<and> \<not> allocatable_dims dims \<and> elems = fmempty)))"
proof (cases "cs = []")
  case True
  with po tp gv show ?thesis by simp
next
  case ne: False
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
    by (rule disjI2, rule exI[of _ e], rule exI[of _ dimsS], rule exI[of _ dims], rule exI[of _ al],
        rule exI[of _ sizes], rule exI[of _ elems], rule exI[of _ al'])
       (intro conjI ne tyS ty vS va mS mT K)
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

end

end
