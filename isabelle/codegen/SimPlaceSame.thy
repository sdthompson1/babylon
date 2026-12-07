theory SimPlaceSame
  imports SimPlaceSwap
begin

(* ========================================================================== *)
(* Two paths that differ only in casts lead to one place                      *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* Two paths of one complete type in one value are the same up to array
   casts, or neither is a prefix of the other (genv_same_type_paths). This
   theory is about the first case: places of the two paths, found by two
   walks from the place of the value, are the same place, unless the type
   has no bytes.

   The two paths have the same steps that are not casts. In their normal
   forms (CorePathNorm.thy) the casts are at the end, so the two walks pass
   the same steps and end at twin places (twin_walk), and from there each
   goes through casts only. A walk through casts of an array with elements
   keeps one pointer, here called the anchor: the place of the array when
   its type is fixed, the data pointer of its descriptor otherwise. A cast
   to a fixed type ends at the anchor, and twin places have one anchor. A
   walk through casts that ends at an allocatable type started at one and
   never left the descriptor. *)

context codegen_sim
begin

section \<open>The types along a walk through casts\<close>

lemma casts_type:
  assumes "\<forall>s \<in> set cs. is_cast s" and "type_at_path genv (CoreTy_Array elemTy dims) cs = Some ty'"
  shows "\<exists>dims'. ty' = CoreTy_Array elemTy dims' \<and> (allocatable_dims dims' \<longrightarrow> allocatable_dims dims)"
  using assms
proof (induction cs arbitrary: dims)
  case Nil
  then show ?case by auto
next
  case (Cons c r)
  from Cons.prems(1) obtain d1 where c: "c = LVPath_ArrayCast d1" by (auto simp: is_cast_iff)
  from Cons.prems(1) have rc: "\<forall>s \<in> set r. is_cast s" by simp
  from Cons.prems(2)[unfolded c] have al: "allocatable_dims d1 \<longrightarrow> allocatable_dims dims"
    and tr: "type_at_path genv (CoreTy_Array elemTy d1) r = Some ty'" by (auto split: if_splits)
  from Cons.IH[OF rc tr] al show ?case by blast
qed

(* The sizes of the value match the dimensions of every type on the way. *)
lemma casts_match:
  assumes "\<forall>s \<in> set cs. is_cast s" and "get_value_at_path (CV_Array al sizes elems) cs = Inr x"
    and "type_at_path genv (CoreTy_Array elemTy dims) cs = Some (CoreTy_Array elemTy' dims')"
    and "sizes_match_dims sizes dims"
  shows "sizes_match_dims sizes dims'"
  using assms
proof (induction cs arbitrary: dims al)
  case Nil
  then show ?case by simp
next
  case (Cons c r)
  from Cons.prems(1) obtain d1 where c: "c = LVPath_ArrayCast d1" by (auto simp: is_cast_iff)
  from Cons.prems(1) have rc: "\<forall>s \<in> set r. is_cast s" by simp
  from Cons.prems(3)[unfolded c] have tr: "type_at_path genv (CoreTy_Array elemTy d1) r = Some (CoreTy_Array elemTy' dims')"
    by (auto split: if_splits)
  from Cons.prems(2)[unfolded c get_value_at_path_Cons] obtain v1 where
    sg: "step_get (CV_Array al sizes elems) (LVPath_ArrayCast d1) = Some v1"
    and g: "get_value_at_path v1 r = Inr x" by blast
  from sg have m1: "sizes_match_dims sizes d1" and v1: "v1 = CV_Array (allocatable_dims d1) sizes elems"
    by (auto split: if_splits)
  show ?case by (rule Cons.IH[OF rc g[unfolded v1] tr m1])
qed

(* A walk through casts that ends at an allocatable type stays where it
   started: every type on the way is allocatable. *)
lemma casts_alloc_place:
  assumes "\<forall>s \<in> set cs. is_cast s"
    and "type_at_path genv (CoreTy_Array elemTy dims) cs = Some (CoreTy_Array elemTy' dims')"
    and "allocatable_dims dims'"
    and "place_of G genv enc mem0 (CoreTy_Array elemTy dims) q cs q'"
  shows "q' = q"
  using assms
proof (induction cs arbitrary: dims q)
  case Nil
  then show ?case by simp
next
  case (Cons c r)
  from Cons.prems(1) obtain d1 where c: "c = LVPath_ArrayCast d1" by (auto simp: is_cast_iff)
  from Cons.prems(1) have rc: "\<forall>s \<in> set r. is_cast s" by simp
  from Cons.prems(2)[unfolded c] have al: "allocatable_dims d1 \<longrightarrow> allocatable_dims dims"
    and tr: "type_at_path genv (CoreTy_Array elemTy d1) r = Some (CoreTy_Array elemTy' dims')"
    by (auto split: if_splits)
  from casts_type[OF rc tr] Cons.prems(3) have a1: "allocatable_dims d1" by auto
  with al have a0: "allocatable_dims dims" by simp
  have nf1: "\<not> dims_all_fixed d1" using dims_all_fixed_not_allocatable a1 by blast
  have nf0: "\<not> dims_all_fixed dims" using dims_all_fixed_not_allocatable a0 by blast
  from Cons.prems(4)[unfolded c] obtain q1 ty1 where
    sp: "step_place G genv enc mem0 (CoreTy_Array elemTy dims) q (LVPath_ArrayCast d1) q1"
    and t1: "type_at_path genv (CoreTy_Array elemTy dims) [LVPath_ArrayCast d1] = Some ty1"
    and po: "place_of G genv enc mem0 ty1 q1 r q'" by auto
  from t1 have ty1: "ty1 = CoreTy_Array elemTy d1" by (auto split: if_splits)
  from sp[unfolded step_place_cast] nf0 nf1 have q1: "q1 = q" by simp
  from Cons.IH[OF rc tr Cons.prems(3) po[unfolded ty1]] q1 show ?case by simp
qed


section \<open>The anchor of an array with elements\<close>

(* The place of the elements, seen from a place q of the array at a type
   with the dimensions dims: q itself for a fixed type, the data pointer of
   the descriptor at q otherwise. *)
definition anchor :: "MMem \<Rightarrow> CoreDimension list \<Rightarrow> MPtr \<Rightarrow> MPtr \<Rightarrow> bool" where
  "anchor mem0 dims q pA \<longleftrightarrow>
     (if dims_all_fixed dims then q = pA
      else \<exists>bs. mem_read mem0 q (desc_size (enc_ptr_size enc) (length dims)) = Some bs
              \<and> desc_ptr enc bs = Some pA)"

(* A cast keeps the anchor of an array that has elements. *)
lemma anchor_cast:
  assumes an: "anchor mem0 dims q pA"
    and sp: "step_place G genv enc mem0 (CoreTy_Array elemTy dims) q (LVPath_ArrayCast d1) q1"
    and m0: "sizes_match_dims sizes dims" and m1: "sizes_match_dims sizes d1"
    and nz: "sizes_count sizes \<noteq> 0"
  shows "anchor mem0 d1 q1 pA"
proof -
  let ?P = "enc_ptr_size enc"
  note ca = sp[unfolded step_place_cast]
  have len: "length d1 = length dims"
    using sizes_match_dims_length[OF m0] sizes_match_dims_length[OF m1] by simp
  have c0: "dims_count dims \<noteq> 0" if "dims_all_fixed dims"
  proof -
    have "sizes_count (dims_sizes dims) \<noteq> 0" using nz unfolding sizes_match_dims_fixed[OF m0 that] .
    then show ?thesis by simp
  qed
  have c1: "dims_count d1 \<noteq> 0" if "dims_all_fixed d1"
  proof -
    have "sizes_count (dims_sizes d1) \<noteq> 0" using nz unfolding sizes_match_dims_fixed[OF m1 that] .
    then show ?thesis by simp
  qed
  show ?thesis
  proof (cases "dims_all_fixed d1 = dims_all_fixed dims")
    case True
    with ca have "q1 = q" by simp
    then show ?thesis using an True len unfolding anchor_def by simp
  next
    case ns: False
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case fx: True
      with ns have nfx1: "\<not> dims_all_fixed d1" by simp
      from ca ns fx have "view_desc genv enc mem0 elemTy dims (length d1) q q1" by simp
      then obtain bs where rd: "mem_read mem0 q1 (desc_size ?P (length d1)) = Some bs"
        and tk: "take ?P bs = encode_ptr enc (if dims_count dims = 0 then MP_Null else q)"
        unfolding view_desc_def by blast
      from tk c0[OF fx] have tk': "take ?P bs = encode_ptr enc q" by simp
      have e: "q = pA" using an fx unfolding anchor_def by simp
      have "desc_ptr enc bs = Some pA" using desc_ptr_of_take[OF venc tk'] e by simp
      with rd nfx1 show ?thesis unfolding anchor_def by simp
    next
      case nfx: False
      with ns have fx1: "dims_all_fixed d1" by simp
      from ca ns nfx c1[OF fx1] obtain bs where
        rd: "mem_read mem0 q (desc_size ?P (length dims)) = Some bs"
        and tk: "take ?P bs = encode_ptr enc q1" by auto
      from an nfx obtain bs0 where rd0: "mem_read mem0 q (desc_size ?P (length dims)) = Some bs0"
        and dp: "desc_ptr enc bs0 = Some pA" unfolding anchor_def by auto
      from rd rd0 have "bs0 = bs" by simp
      with dp desc_ptr_of_take[OF venc tk] have "q1 = pA" by simp
      then show ?thesis unfolding anchor_def using fx1 by simp
    qed
  qed
qed

lemma casts_anchor:
  assumes "\<forall>s \<in> set cs. is_cast s" and "anchor mem0 dims q pA"
    and "place_of G genv enc mem0 (CoreTy_Array elemTy dims) q cs q'"
    and "get_value_at_path (CV_Array al sizes elems) cs = Inr x"
    and "type_at_path genv (CoreTy_Array elemTy dims) cs = Some (CoreTy_Array elemTy' dims')"
    and "sizes_match_dims sizes dims" and "sizes_count sizes \<noteq> 0"
  shows "anchor mem0 dims' q' pA"
  using assms
proof (induction cs arbitrary: dims q al)
  case Nil
  then show ?case by simp
next
  case (Cons c r)
  from Cons.prems(1) obtain d1 where c: "c = LVPath_ArrayCast d1" by (auto simp: is_cast_iff)
  from Cons.prems(1) have rc: "\<forall>s \<in> set r. is_cast s" by simp
  from Cons.prems(3)[unfolded c] obtain q1 ty1 where
    sp: "step_place G genv enc mem0 (CoreTy_Array elemTy dims) q (LVPath_ArrayCast d1) q1"
    and t1: "type_at_path genv (CoreTy_Array elemTy dims) [LVPath_ArrayCast d1] = Some ty1"
    and po: "place_of G genv enc mem0 ty1 q1 r q'" by auto
  from t1 have ty1: "ty1 = CoreTy_Array elemTy d1" by (auto split: if_splits)
  from Cons.prems(5)[unfolded c] have tr: "type_at_path genv (CoreTy_Array elemTy d1) r = Some (CoreTy_Array elemTy' dims')"
    by (auto split: if_splits)
  from Cons.prems(4)[unfolded c get_value_at_path_Cons] obtain v1 where
    sg: "step_get (CV_Array al sizes elems) (LVPath_ArrayCast d1) = Some v1"
    and g: "get_value_at_path v1 r = Inr x" by blast
  from sg have m1: "sizes_match_dims sizes d1" and v1: "v1 = CV_Array (allocatable_dims d1) sizes elems"
    by (auto split: if_splits)
  have an1: "anchor mem0 d1 q1 pA" by (rule anchor_cast[OF Cons.prems(2) sp Cons.prems(6) m1 Cons.prems(7)])
  show ?case by (rule Cons.IH[OF rc an1 po[unfolded ty1] g[unfolded v1] tr m1 Cons.prems(7)])
qed


section \<open>Two walks through casts from twin places\<close>

(* A complete array type that is not allocatable is fixed. *)
lemma complete_fixed:
  assumes ct: "is_complete_type (CoreTy_Array elemTy dims)" and na: "\<not> allocatable_dims dims"
  shows "dims_all_fixed dims"
proof -
  have nu: "\<forall>d0 \<in> set dims. d0 \<noteq> CoreDim_Unknown" using ct by (auto simp: list_all_iff)
  have nal: "\<forall>d0 \<in> set dims. d0 \<noteq> CoreDim_Allocatable" using na by (auto simp: allocatable_dims_def list_ex_iff)
  have "dim_category d0 = DimCat_Fixed" if "d0 \<in> set dims" for d0 using nu nal that by (cases d0) auto
  then show ?thesis by (auto simp: dims_all_fixed_def list_all_iff)
qed

theorem casts_same_place:
  assumes tw: "twin mem0 ty qa qb"
    and rda: "mem_read mem0 qa (gsz genv enc ty) = Some bsa" and repa: "rep_val genv enc hmap mem0 ty v bsa"
    and rdb: "mem_read mem0 qb (gsz genv enc ty) = Some bsb" and repb: "rep_val genv enc hmap mem0 ty v bsb"
    and c1: "\<forall>s \<in> set cs1. is_cast s" and c2: "\<forall>s \<in> set cs2. is_cast s"
    and po1: "place_of G1 genv enc mem0 ty qa cs1 qa'" and po2: "place_of G2 genv enc mem0 ty qb cs2 qb'"
    and tp1: "type_at_path genv ty cs1 = Some ty'" and tp2: "type_at_path genv ty cs2 = Some ty'"
    and g1: "get_value_at_path v cs1 = Inr va" and g2: "get_value_at_path v cs2 = Inr vb"
    and ct: "is_complete_type ty'"
  shows "qa' = qb' \<or> gsz genv enc ty' = 0"
proof (cases "\<exists>elemTy dims. ty = CoreTy_Array elemTy dims")
  case False
  \<comment> \<open>not an array: no cast, and twin places are one place\<close>
  have e1: "cs1 = []"
  proof (cases cs1)
    case (Cons c r)
    with c1 obtain d1 where "c = LVPath_ArrayCast d1" by (auto simp: is_cast_iff)
    with tp1 Cons False show ?thesis by (cases ty) auto
  qed simp
  have e2: "cs2 = []"
  proof (cases cs2)
    case (Cons c r)
    with c2 obtain d1 where "c = LVPath_ArrayCast d1" by (auto simp: is_cast_iff)
    with tp2 Cons False show ?thesis by (cases ty) auto
  qed simp
  have "qa = qb" using twin_arrayD[OF tw] False by blast
  with po1 po2 e1 e2 show ?thesis by simp
next
  case True
  then obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" by blast
  from repa[unfolded ty] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) simp_all
  note repA = repa[unfolded ty v] and repB = repb[unfolded ty v]
  let ?P = "enc_ptr_size enc"
  from casts_type[OF c1 tp1[unfolded ty]] obtain dims' where ty': "ty' = CoreTy_Array elemTy dims'"
    and al1: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims" by blast
  note t1 = tp1[unfolded ty ty'] and t2 = tp2[unfolded ty ty']
  have m0: "sizes_match_dims sizes dims"
  proof (cases "dims_all_fixed dims")
    case fx: True
    have "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF repA fx])
    then show ?thesis using sizes_match_dims_fixed_I[OF fx] by simp
  next
    case nfx: False
    from rep_val_Desc_E[OF repA nfx] obtain p where
      D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
         "sizes_valid sizes" "sizes_count sizes < u64_max" "gsz genv enc elemTy * sizes_count sizes < u64_max"
         "length bsa = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bsa"
         "take (enc_ptr_size enc) bsa = encode_ptr enc p"
      and "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
      and "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem0 (allocatable_dims dims) p
                       (gsz genv enc elemTy * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val genv enc hmap mem0 elemTy v (slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) data))"
      by blast
    show ?thesis by (rule D(1))
  qed
  show ?thesis
  proof (cases "allocatable_dims dims'")
    case a': True
    \<comment> \<open>an allocatable type: neither walk left its start, and the two starts are one place\<close>
    from al1 a' have a0: "allocatable_dims dims" by simp
    have e1: "qa' = qa" by (rule casts_alloc_place[OF c1 t1 a' po1[unfolded ty]])
    have e2: "qb' = qb" by (rule casts_alloc_place[OF c2 t2 a' po2[unfolded ty]])
    from tw[unfolded ty] have "qa = qb"
    proof (cases rule: twin_arrayE)
      case same
      then show ?thesis .
    next
      case zero
      with a0 show ?thesis by simp
    next
      case (view bsa' bsb' p)
      with a0 show ?thesis by simp
    qed
    with e1 e2 show ?thesis by simp
  next
    case na': False
    have fx': "dims_all_fixed dims'" by (rule complete_fixed[OF ct[unfolded ty'] na'])
    have m': "sizes_match_dims sizes dims'" by (rule casts_match[OF c1 g1[unfolded v] t1 m0])
    have cnt: "dims_count dims' = sizes_count sizes"
    proof -
      have "sizes_count sizes = sizes_count (dims_sizes dims')"
        using sizes_match_dims_fixed[OF m' fx'] by simp
      then show ?thesis by simp
    qed
    show ?thesis
    proof (cases "sizes_count sizes = 0")
      case True
      have "gsz genv enc ty' = 0" unfolding ty' using fx' cnt True by simp
      then show ?thesis by simp
    next
      case nz: False
      \<comment> \<open>an array with elements: the two starts have one anchor, and both walks end at it\<close>
      have "\<exists>pA. anchor mem0 dims qa pA \<and> anchor mem0 dims qb pA"
      proof (cases "dims_all_fixed dims")
        case fx: True
        have c0: "dims_count dims \<noteq> 0"
        proof -
          have "sizes_count (dims_sizes dims) \<noteq> 0" using nz unfolding sizes_match_dims_fixed[OF m0 fx] .
          then show ?thesis by simp
        qed
        from tw[unfolded ty] have "qa = qb"
        proof (cases rule: twin_arrayE)
          case same
          then show ?thesis .
        next
          case zero
          with c0 show ?thesis by simp
        next
          case (view bsa' bsb' p)
          with fx show ?thesis by simp
        qed
        then show ?thesis using fx unfolding anchor_def by simp
      next
        case nfx: False
        have gs: "gsz genv enc (CoreTy_Array elemTy dims) = desc_size ?P (length dims)" using nfx by simp
        from rep_val_Desc_E[OF repA nfx] obtain pa where
          Da: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
             "sizes_valid sizes" "sizes_count sizes < u64_max" "gsz genv enc elemTy * sizes_count sizes < u64_max"
             "length bsa = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bsa"
             "take (enc_ptr_size enc) bsa = encode_ptr enc pa"
          and "sizes_count sizes = 0 \<Longrightarrow> pa = MP_Null"
          and "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem0 (allocatable_dims dims) pa
                       (gsz genv enc elemTy * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val genv enc hmap mem0 elemTy v (slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) data))"
          by blast
        from rep_val_Desc_E[OF repB nfx] obtain pb where
          Db: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
             "sizes_valid sizes" "sizes_count sizes < u64_max" "gsz genv enc elemTy * sizes_count sizes < u64_max"
             "length bsb = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bsb"
             "take (enc_ptr_size enc) bsb = encode_ptr enc pb"
          and "sizes_count sizes = 0 \<Longrightarrow> pb = MP_Null"
          and "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem0 (allocatable_dims dims) pb
                       (gsz genv enc elemTy * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val genv enc hmap mem0 elemTy v (slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) data))"
          by blast
        note dpa = desc_ptr_of_take[OF venc Da(8)] and dpb = desc_ptr_of_take[OF venc Db(8)]
        note ra = rda[unfolded ty gs] and rb = rdb[unfolded ty gs]
        from tw[unfolded ty] have "pb = pa"
        proof (cases rule: twin_arrayE)
          case same
          with rda rdb have "bsb = bsa" by simp
          with dpa dpb show ?thesis by simp
        next
          case zero
          with nfx show ?thesis by simp
        next
          case (view bsa' bsb' p)
          have "bsa' = bsa" using view(3) rda[unfolded ty] by simp
          moreover have "bsb' = bsb" using view(4) rdb[unfolded ty] by simp
          ultimately show ?thesis using view(5,6) dpa dpb by simp
        qed
        with dpb have dpb': "desc_ptr enc bsb = Some pa" by simp
        have "anchor mem0 dims qa pa" unfolding anchor_def using nfx ra dpa by simp
        moreover have "anchor mem0 dims qb pa" unfolding anchor_def using nfx rb dpb' by simp
        ultimately show ?thesis by blast
      qed
      then obtain pA where ana: "anchor mem0 dims qa pA" and anb: "anchor mem0 dims qb pA" by blast
      have "anchor mem0 dims' qa' pA"
        by (rule casts_anchor[OF c1 ana po1[unfolded ty] g1[unfolded v] t1 m0 nz])
      moreover have "anchor mem0 dims' qb' pA"
        by (rule casts_anchor[OF c2 anb po2[unfolded ty] g2[unfolded v] t2 m0 nz])
      ultimately have "qa' = qb'" using fx' unfolding anchor_def by simp
      then show ?thesis by simp
    qed
  qed
qed


section \<open>Two paths with the same steps\<close>

(* Places of two paths from one place of a value, when the paths differ in
   casts only and lead to one complete type: one place, or no bytes. *)
theorem same_place:
  assumes rdc: "mem_read mem0 qc (gsz genv enc tyc) = Some bsc" and repc: "rep_val genv enc hmap mem0 tyc vc bsc"
    and po1: "place_of G1 genv enc mem0 tyc qc p1 qa" and po2: "place_of G2 genv enc mem0 tyc qc p2 qb"
    and tp1: "type_at_path genv tyc p1 = Some ty'" and tp2: "type_at_path genv tyc p2 = Some ty'"
    and g1: "get_value_at_path vc p1 = Inr va" and g2: "get_value_at_path vc p2 = Inr vb"
    and se: "strip_casts p1 = strip_casts p2" and ct: "is_complete_type ty'"
  shows "qa = qb \<or> gsz genv enc ty' = 0"
proof -
  let ?s = "strip_casts p1"
  from norm_path_split[of p1] obtain cs1 where n1: "norm_path p1 = ?s @ cs1"
    and c1: "\<forall>s \<in> set cs1. is_cast s" by blast
  from norm_path_split[of p2] obtain cs2 where n2: "norm_path p2 = ?s @ cs2"
    and c2: "\<forall>s \<in> set cs2. is_cast s" unfolding se by blast
  note pn1 = place_of_norm[OF repc rdc po1 g1, unfolded n1]
    and pn2 = place_of_norm[OF repc rdc po2 g2, unfolded n2]
  note tn1 = type_at_norm_path[OF tp1, unfolded n1] and tn2 = type_at_norm_path[OF tp2, unfolded n2]
  note gn1 = get_at_norm_path[OF g1, unfolded n1] and gn2 = get_at_norm_path[OF g2, unfolded n2]
  from place_of_appendD[OF pn1] obtain qs1 ts where a1: "place_of G1 genv enc mem0 tyc qc ?s qs1"
    and ts: "type_at_path genv tyc ?s = Some ts" and b1: "place_of G1 genv enc mem0 ts qs1 cs1 qa" by blast
  from place_of_appendD[OF pn2] obtain qs2 ts2 where a2: "place_of G2 genv enc mem0 tyc qc ?s qs2"
    and ts2: "type_at_path genv tyc ?s = Some ts2" and b2': "place_of G2 genv enc mem0 ts2 qs2 cs2 qb" by blast
  from ts ts2 have "ts2 = ts" by simp
  note b2 = b2'[unfolded this]
  from type_at_path_appendD[OF tn1] ts have tc1: "type_at_path genv ts cs1 = Some ty'" by auto
  from type_at_path_appendD[OF tn2] ts have tc2: "type_at_path genv ts cs2 = Some ty'" by auto
  from get_value_at_path_appendD[OF gn1] obtain vs where gs: "get_value_at_path vc ?s = Inr vs"
    and gc1: "get_value_at_path vs cs1 = Inr va" by blast
  from get_value_at_path_appendD[OF gn2] gs have gc2: "get_value_at_path vs cs2 = Inr vb" by auto
  from place_of_sound[OF venc repc rdc a1 gs] ts obtain bsa where
    rda: "mem_read mem0 qs1 (gsz genv enc ts) = Some bsa" and repa: "rep_val genv enc hmap mem0 ts vs bsa" by auto
  from place_of_sound[OF venc repc rdc a2 gs] ts obtain bsb where
    rdb: "mem_read mem0 qs2 (gsz genv enc ts) = Some bsb" and repb: "rep_val genv enc hmap mem0 ts vs bsb" by auto
  have tw: "twin mem0 ts qs1 qs2" by (rule twin_walk[OF twin_refl rdc repc rdc repc a1 a2 gs ts])
  show ?thesis by (rule casts_same_place[OF tw rda repa rdb repb c1 c2 b1 b2 tc1 tc2 gc1 gc2 ct])
qed

(* The values at two such paths are the same value: they are the same up
   to the flag of an array value, which their one type decides. *)
lemma same_path_value:
  assumes vt: "value_has_type genv vc tyc"
    and tp1: "type_at_path genv tyc p1 = Some ty'" and tp2: "type_at_path genv tyc p2 = Some ty'"
    and g1: "get_value_at_path vc p1 = Inr va" and g2: "get_value_at_path vc p2 = Inr vb"
    and se: "strip_casts p1 = strip_casts p2"
  shows "va = vb"
proof -
  let ?s = "strip_casts p1"
  from norm_path_split[of p1] obtain cs1 where n1: "norm_path p1 = ?s @ cs1"
    and c1: "\<forall>s \<in> set cs1. is_cast s" by blast
  from norm_path_split[of p2] obtain cs2 where n2: "norm_path p2 = ?s @ cs2"
    and c2: "\<forall>s \<in> set cs2. is_cast s" unfolding se by blast
  note gn1 = get_at_norm_path[OF g1, unfolded n1] and gn2 = get_at_norm_path[OF g2, unfolded n2]
  from get_value_at_path_appendD[OF gn1] obtain vs where gs: "get_value_at_path vc ?s = Inr vs"
    and gc1: "get_value_at_path vs cs1 = Inr va" by blast
  from get_value_at_path_appendD[OF gn2] gs have gc2: "get_value_at_path vs cs2 = Inr vb" by auto
  \<comment> \<open>a walk through casts changes the flag only\<close>
  have fl: "x = y \<or> (\<exists>al al' sz el. x = CV_Array al sz el \<and> y = CV_Array al' sz el)"
    if "\<forall>s \<in> set cs. is_cast s" and "get_value_at_path x cs = Inr y" for cs x y
    using that
  proof (induction cs arbitrary: x)
    case Nil
    then show ?case by simp
  next
    case (Cons c r)
    from Cons.prems(1) obtain d1 where c: "c = LVPath_ArrayCast d1" by (auto simp: is_cast_iff)
    from Cons.prems(1) have rc: "\<forall>s \<in> set r. is_cast s" by simp
    from Cons.prems(2)[unfolded c get_value_at_path_Cons] obtain v1 where
      sg: "step_get x (LVPath_ArrayCast d1) = Some v1" and g: "get_value_at_path v1 r = Inr y" by blast
    from sg obtain al sz el where x: "x = CV_Array al sz el" by (cases x) auto
    from sg[unfolded x] have v1: "v1 = CV_Array (allocatable_dims d1) sz el" by (auto split: if_splits)
    from Cons.IH[OF rc g] show ?case unfolding x v1 by auto
  qed
  have ta: "value_has_type genv va ty'" by (rule get_value_at_path_type[OF vt tp1 g1])
  have tb: "value_has_type genv vb ty'" by (rule get_value_at_path_type[OF vt tp2 g2])
  from fl[OF c1 gc1] fl[OF c2 gc2]
  have "va = vb \<or> (\<exists>al al' sz el. va = CV_Array al sz el \<and> vb = CV_Array al' sz el)" by auto
  then show ?thesis
  proof (elim disjE exE conjE)
    assume "va = vb"
    then show ?thesis .
  next
    fix al al' sz el
    assume a: "va = CV_Array al sz el" and b: "vb = CV_Array al' sz el"
    from ta[unfolded a] obtain elemTy dims where t: "ty' = CoreTy_Array elemTy dims" by (cases ty') auto
    have "al = allocatable_dims dims" by (rule value_has_type_array_flag[OF ta[unfolded a t]])
    moreover have "al' = allocatable_dims dims" by (rule value_has_type_array_flag[OF tb[unfolded b t]])
    ultimately show ?thesis unfolding a b by simp
  qed
qed

end

end
