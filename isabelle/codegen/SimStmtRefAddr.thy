theory SimStmtRefAddr
  imports SimTermStep
begin

(* ========================================================================== *)
(* Stage 6b: the address of the lvalue of a reference that is not lazy        *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* `ref x = lv`, when the reference is not lazy, evaluates the address of
   lv once (lower_addr) and keeps it in a pointer variable. The lvalue
   claim (lvalue_sim) says that the address is A place of the lvalue's path
   in its cell; this is not enough for the declaration, for three reasons:
   place_of is a relation (at a cast to a descriptor type it accepts any
   descriptor of the array), so the claim does not link the address with
   the pointer that the base variable holds; the claim is about the state
   after the statements, and the pointer variable has to denote the place
   in every state that the frame's writes lead to; and interp_lvalue fails
   on an lvalue whose base is a global.

   So the address is described here from the base variable, by induction
   along the lvalue: it is reached from THE pointer q0 of the base
   variable (the value of its address expression rep_addr) by the path
   `rest` that the lvalue spells, and it is reached in the same way in
   every memory that agrees on the blocks that the statements allocated
   (the index temporaries and the descriptors of casts) and in which q0 is
   anchored (SimClaims.thy): a step into a record, a variant or a fixed
   array is an offset, a step from a descriptor reads the descriptor, and
   a cast to a descriptor type gives a descriptor in a new block.

   `anchored` alone does not carry this through two kinds of type, so the
   all-states clause has one more premise and one more conclusion,
   data_anchored (below). *)

context codegen_sim
begin

section \<open>Helpers: types\<close>

(* In a complete type, the type one step down that is not an array cast is
   complete (a cast to T[] is what makes an incomplete type). *)
lemma ra_step_complete:
  assumes "is_complete_type ty" and "type_at_path genv ty [s] = Some ty1"
    and "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
  shows "is_complete_type ty1"
proof (cases s)
  case (LVPath_RecordProj f)
  with assms(2) obtain ftys where ty: "ty = CoreTy_Record ftys" and lk: "map_of ftys f = Some ty1"
    by (cases ty) (auto split: option.splits)
  from lk have "ty1 \<in> snd ` set ftys" by (force dest: map_of_SomeD)
  with assms(1) ty show ?thesis by (auto simp: list_all_iff)
next
  case (LVPath_VariantProj c)
  with assms(2) obtain dt args dt2 tyvars payloadTy where ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors genv) c = Some (dt2, tyvars, payloadTy)"
    and ty1: "ty1 = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
    by (cases ty) (auto split: option.splits if_splits)
  from assms(1) ty have "list_all is_complete_type args" by simp
  from tyenv_payload_instance_complete[OF genv_wf lk this] ty1 show ?thesis by simp
next
  case (LVPath_ArrayProj idx)
  with assms(2) obtain dims where "ty = CoreTy_Array ty1 dims" by (cases ty) auto
  with assms(1) show ?thesis by simp
next
  case (LVPath_ArrayCast dims)
  with assms(3) show ?thesis by simp
qed

(* Dimensions that are all fixed have no unknown one; well-kinded
   dimensions that are neither all fixed nor allocatable are unknown. *)
lemma dims_fixed_no_unknown: "dims_all_fixed dims \<Longrightarrow> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims"
  by (auto simp: dims_all_fixed_def list_all_iff)

lemma dims_not_fixed_unknown:
  assumes wk: "array_dims_well_kinded dims" and nfx: "\<not> dims_all_fixed dims" and na: "\<not> allocatable_dims dims"
  shows "\<not> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims"
proof -
  from wk have ne: "dims \<noteq> []" and un: "dims_uniform dims" by (simp_all add: array_dims_well_kinded_def)
  from dims_uniform_cases[OF un] nfx have nf: "list_all (\<lambda>d. dim_category d \<noteq> DimCat_Fixed) dims" by simp
  from ne obtain d0 where d0: "d0 \<in> set dims" by (cases dims) auto
  from nf d0 have c: "dim_category d0 \<noteq> DimCat_Fixed" by (simp add: list_all_iff)
  from na d0 have a: "d0 \<noteq> CoreDim_Allocatable" by (auto simp: allocatable_dims_def list_ex_iff)
  from c a have "d0 = CoreDim_Unknown" by (cases d0) simp_all
  with d0 show ?thesis by (auto simp: list_all_iff)
qed

(* The completeness of an array type whose element type is complete and
   which has no allocatable dimension. *)
lemma array_complete_iff:
  assumes "array_dims_well_kinded dims" and "\<not> allocatable_dims dims" and "is_complete_type ety"
  shows "is_complete_type (CoreTy_Array ety dims) \<longleftrightarrow> dims_all_fixed dims"
  using assms dims_fixed_no_unknown[of dims] dims_not_fixed_unknown[of dims] by auto

lemma no_alloc_dim:
  "\<not> has_alloc_dim (CoreTy_Array ety dims) \<Longrightarrow> \<not> allocatable_dims dims"
  by (auto simp: has_alloc_dim_def allocatable_dims_def list_ex_iff)


section \<open>Helpers: anchored places\<close>

(* What `anchored` does not say. A place of incomplete type is the place
   of a descriptor of an array of a complete element type (and not, say,
   of a record with a field of type T[]), and the data pointer of the
   descriptor, when it is not null, points into a live block: an array of
   elements of size 0 has a data pointer and no data bytes, and its
   elements are places all the same. *)
definition data_anchored :: "MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> bool" where
  "data_anchored mem ty q \<longleftrightarrow>
     is_complete_type ty
     \<or> (\<exists>ety dims. ty = CoreTy_Array ety dims \<and> is_complete_type ety
          \<and> (\<forall>bs p. mem_read mem q (gsz genv enc ty) = Some bs \<longrightarrow> desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null
                \<longrightarrow> mem_read mem p 0 \<noteq> None))"

lemma data_anchored_complete: "is_complete_type ty \<Longrightarrow> data_anchored mem ty q"
  unfolding data_anchored_def by simp

lemma data_anchored_elem: "data_anchored mem (CoreTy_Array ety dims) q \<Longrightarrow> is_complete_type ety"
  unfolding data_anchored_def by auto

lemma data_anchored_live:
  assumes "data_anchored mem ty q" and "\<not> is_complete_type ty"
    and "mem_read mem q (gsz genv enc ty) = Some bs" and "desc_ptr enc bs = Some p" and "p \<noteq> MP_Null"
  shows "mem_read mem p 0 \<noteq> None"
  using assms unfolding data_anchored_def by blast

(* Anchoring with a larger footprint, relative to a memory that agrees on
   the smaller one. *)
lemma anchored_shift:
  assumes a: "anchored F1 mem1 mem3 ty q" and sub: "F1 \<subseteq> F2" and ag: "mem_agree F1 mem1 mem2"
  shows "anchored F2 mem2 mem3 ty q"
proof -
  from a have pin: "ptr_in F1 q" unfolding anchored_def by simp
  have rd: "mem_read mem2 q n = mem_read mem1 q n" for n by (rule mem_read_agree_in[OF ag pin])
  note pin2 = ptr_in_mono[OF pin sub]
  show ?thesis
  proof (cases "is_complete_type ty")
    case True
    with a pin2 show ?thesis unfolding anchored_def by simp
  next
    case False
    with a obtain bs where r1: "mem_read mem1 q (gsz genv enc ty) = Some bs"
      and r3: "mem_read mem3 q (gsz genv enc ty) = Some bs"
      and dr: "snd (wr_range ty q bs) = 0
               \<or> (ptr_in F1 (fst (wr_range ty q bs))
                   \<and> mem_read mem3 (fst (wr_range ty q bs)) (snd (wr_range ty q bs)) \<noteq> None)"
      unfolding anchored_def by auto
    from dr have dr': "snd (wr_range ty q bs) = 0
               \<or> (ptr_in F2 (fst (wr_range ty q bs))
                   \<and> mem_read mem3 (fst (wr_range ty q bs)) (snd (wr_range ty q bs)) \<noteq> None)"
      using ptr_in_mono[OF _ sub] by blast
    have r2: "mem_read mem2 q (gsz genv enc ty) = Some bs" unfolding rd by (rule r1)
    show ?thesis unfolding anchored_def using False pin2 r2 r3 dr' by auto
  qed
qed

lemma anchored_completeI:
  assumes "ptr_in F q" and "is_complete_type ty" and "mem_read mem q (gsz genv enc ty) \<noteq> None"
  shows "anchored F mem0 mem ty q"
  using assms unfolding anchored_def by simp

lemma anchored_completeD:
  assumes "anchored F mem0 mem ty q" and "is_complete_type ty"
  shows "ptr_in F q" and "mem_read mem q (gsz genv enc ty) \<noteq> None"
  using assms unfolding anchored_def by simp_all

lemma anchored_descI:
  assumes "ptr_in F q" and "\<not> is_complete_type ty"
    and "mem_read mem0 q (gsz genv enc ty) = Some bs" and "mem_read mem q (gsz genv enc ty) = Some bs"
    and "snd (wr_range ty q bs) = 0
         \<or> (ptr_in F (fst (wr_range ty q bs))
             \<and> mem_read mem (fst (wr_range ty q bs)) (snd (wr_range ty q bs)) \<noteq> None)"
  shows "anchored F mem0 mem ty q"
  using assms unfolding anchored_def by auto

lemma anchored_descE:
  assumes "anchored F mem0 mem ty q" and "\<not> is_complete_type ty"
  obtains bs where "ptr_in F q"
    and "mem_read mem0 q (gsz genv enc ty) = Some bs" and "mem_read mem q (gsz genv enc ty) = Some bs"
    and "snd (wr_range ty q bs) = 0
         \<or> (ptr_in F (fst (wr_range ty q bs))
             \<and> mem_read mem (fst (wr_range ty q bs)) (snd (wr_range ty q bs)) \<noteq> None)"
  using assms unfolding anchored_def by auto

(* The data range of a descriptor. *)
lemma wr_range_desc:
  assumes "\<not> is_complete_type (CoreTy_Array ety dims)"
    and "desc_ptr enc bs = Some p" and "desc_sizes enc (length dims) bs = Some sizes"
  shows "wr_range (CoreTy_Array ety dims) q bs = (p, gsz genv enc ety * sizes_count sizes)"
  using assms(1) by (simp add: wr_range_def assms(2,3) del: is_complete_type.simps)


section \<open>One step, in every memory\<close>

(* A step that is an offset does not look at the bytes. *)
lemma path_step_here:
  assumes ps: "path_step genv enc mem T1 bs s = Some (ty', bs', l)"
    and nocast: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
    and fx: "\<forall>ety dims. T1 = CoreTy_Array ety dims \<longrightarrow> dims_all_fixed dims"
  shows "\<exists>off. l = PL_Here off
            \<and> (\<forall>mem2 bs2. \<exists>bs2'. path_step genv enc mem2 T1 bs2 s = Some (ty', bs2', PL_Here off))"
  using assms by (cases T1; cases s) (auto split: option.splits if_splits)

(* A step into a record, a variant or an array with fixed dimensions, from
   an anchored place: the same place in the other memory, anchored. *)
lemma anchor_step_here:
  assumes stp: "step_place G genv enc mem T1 q1 s q"
    and tps: "type_at_path genv T1 [s] = Some T2"
    and rd: "mem_read mem q1 (gsz genv enc T1) = Some bs" and rep: "rep_val genv enc hmap mem T1 v1 bs"
    and sg: "step_get v1 s = Some v"
    and nocast: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
    and fx: "\<forall>ety dims. T1 = CoreTy_Array ety dims \<longrightarrow> dims_all_fixed dims"
    and anc: "anchored G mem mem3 T1 q1" and da: "data_anchored mem3 T1 q1"
  shows "step_place G genv enc mem3 T1 q1 s q \<and> anchored G mem mem3 T2 q \<and> data_anchored mem3 T2 q"
proof -
  have comp: "is_complete_type T1"
  proof (rule ccontr)
    assume nc: "\<not> is_complete_type T1"
    with da obtain ety dims where T1: "T1 = CoreTy_Array ety dims" and ec: "is_complete_type ety"
      unfolding data_anchored_def by blast
    from fx T1 have "dims_all_fixed dims" by blast
    then have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by (rule dims_fixed_no_unknown)
    with ec nc T1 show False by simp
  qed
  have nc': "\<not> (\<exists>elemTy dims dims'. T1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims')"
    using nocast by blast
  from stp[unfolded step_place_other[OF nc']] obtain bs1 ty' bs' l where
    pin1: "ptr_in G q1" and pin: "ptr_in G q"
    and rd1: "mem_read mem q1 (gsz genv enc T1) = Some bs1"
    and ps: "path_step genv enc mem T1 bs1 s = Some (ty', bs', l)" and q: "q = loc_ptr q1 l"
    by blast
  from rd rd1 have bs1: "bs1 = bs" by simp
  from path_step_here[OF ps nocast fx] obtain off where l: "l = PL_Here off"
    and any: "\<And>mem2 bs2. \<exists>bs2'. path_step genv enc mem2 T1 bs2 s = Some (ty', bs2', PL_Here off)"
    by blast
  have ty': "ty' = T2" using path_step_type[OF ps, of "[]"] tps by simp
  from path_step_Here[OF venc rep ps[unfolded bs1 l] sg] have le: "off + gsz genv enc T2 \<le> length bs"
    unfolding ty' by simp
  from anchored_completeD(2)[OF anc comp] obtain bs3 where
    rd3: "mem_read mem3 q1 (gsz genv enc T1) = Some bs3" by blast
  from any[of mem3 bs3] obtain bs3' where
    ps3: "path_step genv enc mem3 T1 bs3 s = Some (ty', bs3', PL_Here off)" by blast
  have stp3: "step_place G genv enc mem3 T1 q1 s q"
    unfolding step_place_other[OF nc'] using pin1 pin rd3 ps3 q l by auto
  have c2: "is_complete_type T2" by (rule ra_step_complete[OF comp tps nocast])
  have le': "off + gsz genv enc T2 \<le> gsz genv enc T1" using le mem_read_length[OF rd] by simp
  have "mem_read mem3 (ptr_off q1 off) (gsz genv enc T2) = Some (slice off (gsz genv enc T2) bs3)"
    by (rule mem_read_sub[OF rd3 le'])
  then have r3: "mem_read mem3 q (gsz genv enc T2) \<noteq> None" unfolding q l by simp
  have anc2: "anchored G mem mem3 T2 q" by (rule anchored_completeI[OF pin c2 r3])
  have da2: "data_anchored mem3 T2 q" by (rule data_anchored_complete[OF c2])
  show ?thesis using stp3 anc2 da2 by blast
qed

(* A step from a descriptor to an element: the descriptor has the same
   bytes in the other memory, and the element is inside the data, which
   can be read there. *)
lemma anchor_step_desc:
  assumes stp: "step_place G genv enc mem (CoreTy_Array ety dims) q1 (LVPath_ArrayProj idx) q"
    and nfx: "\<not> dims_all_fixed dims" and inc: "\<not> is_complete_type (CoreTy_Array ety dims)"
    and anc: "anchored G mem mem3 (CoreTy_Array ety dims) q1"
    and da: "data_anchored mem3 (CoreTy_Array ety dims) q1"
  shows "step_place G genv enc mem3 (CoreTy_Array ety dims) q1 (LVPath_ArrayProj idx) q
         \<and> anchored G mem mem3 ety q \<and> data_anchored mem3 ety q"
proof -
  let ?T = "CoreTy_Array ety dims" and ?esz = "gsz genv enc ety"
  have nc: "\<not> (\<exists>elemTy dims0 dims'. ?T = CoreTy_Array elemTy dims0 \<and> LVPath_ArrayProj idx = LVPath_ArrayCast dims')"
    by simp
  from stp[unfolded step_place_other[OF nc]] obtain bs1 ty' bs' l where
    pin1: "ptr_in G q1" and pin: "ptr_in G q"
    and rd1: "mem_read mem q1 (gsz genv enc ?T) = Some bs1"
    and ps: "path_step genv enc mem ?T bs1 (LVPath_ArrayProj idx) = Some (ty', bs', l)"
    and q: "q = loc_ptr q1 l"
    by blast
  from ps nfx obtain p sizes where dp: "desc_ptr enc bs1 = Some p"
    and ds: "desc_sizes enc (length dims) bs1 = Some sizes"
    and ib: "index_in_bounds sizes idx"
    and rde: "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz = Some bs'"
    and l: "l = PL_Mem (ptr_off p (elem_offset ?esz sizes idx))"
    by (auto split: option.splits if_splits)
  let ?eo = "elem_offset ?esz sizes idx"
  have qe: "q = ptr_off p ?eo" unfolding q l by simp
  from anc inc obtain bs where r1: "mem_read mem q1 (gsz genv enc ?T) = Some bs"
    and r3: "mem_read mem3 q1 (gsz genv enc ?T) = Some bs"
    and dr: "snd (wr_range ?T q1 bs) = 0
             \<or> (ptr_in G (fst (wr_range ?T q1 bs))
                 \<and> mem_read mem3 (fst (wr_range ?T q1 bs)) (snd (wr_range ?T q1 bs)) \<noteq> None)"
    by (rule anchored_descE)
  from r1 rd1 have bs: "bs = bs1" by simp
  have wr: "wr_range ?T q1 bs1 = (p, ?esz * sizes_count sizes)" by (rule wr_range_desc[OF inc dp ds])
  have ec: "is_complete_type ety" by (rule data_anchored_elem[OF da])
  have pnn: "p \<noteq> MP_Null" using rde by (cases p) (simp_all add: mem_read_def)
  have r3e: "mem_read mem3 (ptr_off p ?eo) ?esz \<noteq> None"
  proof (cases "mem_read mem3 p (?esz * sizes_count sizes)")
    case (Some data)
    have "mem_read mem3 (ptr_off p ?eo) ?esz = Some (slice ?eo ?esz data)"
      by (rule mem_read_sub[OF Some elem_offset_bound[OF ib]])
    then show ?thesis by simp
  next
    case None
    with dr[unfolded bs wr] have z: "?esz * sizes_count sizes = 0" by simp
    from elem_offset_bound[OF ib, of ?esz] z have z1: "?eo = 0" and z2: "?esz = 0" by simp_all
    from data_anchored_live[OF da inc r3[unfolded bs] dp pnn] show ?thesis unfolding z1 z2 by simp
  qed
  then obtain bs3' where r3e': "mem_read mem3 (ptr_off p ?eo) ?esz = Some bs3'" by blast
  have ps3: "path_step genv enc mem3 ?T bs1 (LVPath_ArrayProj idx) = Some (ety, bs3', PL_Mem (ptr_off p ?eo))"
    using nfx dp ds ib r3e' by simp
  have stp3: "step_place G genv enc mem3 ?T q1 (LVPath_ArrayProj idx) q"
    unfolding step_place_other[OF nc] using pin1 pin r3[unfolded bs] ps3 qe by auto
  have anc2: "anchored G mem mem3 ety q" by (rule anchored_completeI[OF pin ec r3e[folded qe]])
  have da2: "data_anchored mem3 ety q" by (rule data_anchored_complete[OF ec])
  show ?thesis using stp3 anc2 da2 by blast
qed

(* An array cast. Between dimensions of the same category the place is the
   same; a cast to a descriptor type gives a descriptor on which the two
   memories agree (it is in a new block), whose data is the fixed array; a
   cast from a descriptor type gives the data pointer, or the place of the
   descriptor when there are no elements. *)
lemma anchor_step_cast:
  assumes stp: "step_place G genv enc mem (CoreTy_Array ety dims) q1 (LVPath_ArrayCast dims') q"
    and rd: "mem_read mem q1 (gsz genv enc (CoreTy_Array ety dims)) = Some bs"
    and rep: "rep_val genv enc hmap mem (CoreTy_Array ety dims) v1 bs"
    and sg: "step_get v1 (LVPath_ArrayCast dims') = Some v"
    and wk: "array_dims_well_kinded dims" and wk': "array_dims_well_kinded dims'"
    and na: "\<not> allocatable_dims dims" and na': "\<not> allocatable_dims dims'"
    and anc: "anchored G mem mem3 (CoreTy_Array ety dims) q1"
    and da: "data_anchored mem3 (CoreTy_Array ety dims) q1"
    and new: "dims_all_fixed dims \<Longrightarrow> \<not> dims_all_fixed dims' \<Longrightarrow> \<forall>n. mem_read mem3 q n = mem_read mem q n"
  shows "step_place G genv enc mem3 (CoreTy_Array ety dims) q1 (LVPath_ArrayCast dims') q
         \<and> anchored G mem mem3 (CoreTy_Array ety dims') q \<and> data_anchored mem3 (CoreTy_Array ety dims') q"
proof -
  let ?T1 = "CoreTy_Array ety dims" and ?T2 = "CoreTy_Array ety dims'"
  let ?ps = "enc_ptr_size enc" and ?esz = "gsz genv enc ety"
  from sg obtain al sizes elems where v1: "v1 = CV_Array al sizes elems"
    and md': "sizes_match_dims sizes dims'"
    by (cases v1) (auto split: if_splits)
  note repA = rep[unfolded v1]
  have md: "sizes_match_dims sizes dims" by (rule rep_val_Array_E[OF repA]) simp
  have len: "length dims' = length dims"
    using sizes_match_dims_length[OF md] sizes_match_dims_length[OF md'] by simp
  from stp[unfolded step_place_cast] have pin1: "ptr_in G q1" and pin: "ptr_in G q"
    and body: "if dims_all_fixed dims' = dims_all_fixed dims then q = q1
               else if dims_all_fixed dims then view_desc genv enc mem ety dims (length dims') q1 q
               else if dims_count dims' = 0 then q = q1
               else (\<exists>bsd. mem_read mem q1 (desc_size ?ps (length dims)) = Some bsd
                        \<and> take ?ps bsd = encode_ptr enc q)"
    by simp_all
  have ec: "is_complete_type ety" by (rule data_anchored_elem[OF da])
  note c1 = array_complete_iff[OF wk na ec] and c2 = array_complete_iff[OF wk' na' ec]
  show ?thesis
  proof (cases "dims_all_fixed dims' = dims_all_fixed dims")
    case True
    \<comment> \<open>the same category: the same place, the same size, the same data range\<close>
    from body True have qq: "q = q1" by simp
    have stp3: "step_place G genv enc mem3 ?T1 q1 (LVPath_ArrayCast dims') q"
      unfolding step_place_cast using True pin1 pin qq by simp
    have gs: "gsz genv enc ?T2 = gsz genv enc ?T1"
    proof (cases "dims_all_fixed dims")
      case fx: True
      with True have fx': "dims_all_fixed dims'" by simp
      have "dims_sizes dims' = dims_sizes dims"
        using sizes_match_dims_fixed[OF md fx] sizes_match_dims_fixed[OF md' fx'] by simp
      then have "sizes_count (dims_sizes dims') = sizes_count (dims_sizes dims)" by simp
      then have "dims_count dims' = dims_count dims" by simp
      then show ?thesis using fx fx' by simp
    next
      case False
      with True have "\<not> dims_all_fixed dims'" by simp
      then show ?thesis using False len by simp
    qed
    have cc: "is_complete_type ?T2 = is_complete_type ?T1" unfolding c1 c2 using True by simp
    have wr: "wr_range ?T2 q1 b = wr_range ?T1 q1 b" for b
      unfolding wr_range_def gs cc using len by simp
    have anc2: "anchored G mem mem3 ?T2 q"
      using anc unfolding anchored_def qq gs cc wr by simp
    have da2: "data_anchored mem3 ?T2 q"
    proof (cases "is_complete_type ?T1")
      case True
      then show ?thesis using cc data_anchored_complete by simp
    next
      case False
      have "mem_read mem3 p 0 \<noteq> None"
        if "mem_read mem3 q (gsz genv enc ?T2) = Some b" and "desc_ptr enc b = Some p" and "p \<noteq> MP_Null" for b p
        by (rule data_anchored_live[OF da False that(1)[unfolded qq gs] that(2,3)])
      then show ?thesis unfolding data_anchored_def using ec by blast
    qed
    show ?thesis using stp3 anc2 da2 by blast
  next
    case cat: False
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case fx: True
      \<comment> \<open>fixed to descriptor: the descriptor is the same in the two memories; its data is the array\<close>
      with cat have nfx': "\<not> dims_all_fixed dims'" by simp
      from body cat fx have vd: "view_desc genv enc mem ety dims (length dims') q1 q" by simp
      note same = new[OF fx nfx', rule_format]
      from vd obtain bsd where rdd: "mem_read mem q (desc_size ?ps (length dims')) = Some bsd"
        and tk: "take ?ps bsd = encode_ptr enc (if dims_count dims = 0 then MP_Null else q1)"
        and ddo: "desc_dims_ok enc (dims_sizes dims) bsd" and sv: "sizes_valid (dims_sizes dims)"
        unfolding view_desc_def by blast
      have vd3: "view_desc genv enc mem3 ety dims (length dims') q1 q"
        using vd unfolding view_desc_def same by simp
      have stp3: "step_place G genv enc mem3 ?T1 q1 (LVPath_ArrayCast dims') q"
        unfolding step_place_cast using cat fx pin1 pin vd3 by simp
      have gs2: "gsz genv enc ?T2 = desc_size ?ps (length dims')" using nfx' by simp
      have gs1: "gsz genv enc ?T1 = ?esz * dims_count dims" using fx by simp
      have i2: "\<not> is_complete_type ?T2" unfolding c2 by (rule nfx')
      have cT1: "is_complete_type ?T1" unfolding c1 by (rule fx)
      let ?p = "if dims_count dims = 0 then MP_Null else q1"
      have dp: "desc_ptr enc bsd = Some ?p" by (rule desc_ptr_of_take[OF venc tk])
      have dsz: "desc_sizes enc (length dims') bsd = Some (dims_sizes dims)"
        using desc_sizes_of_dims_ok[OF venc sv ddo] len by simp
      have wr: "wr_range ?T2 q bsd = (?p, ?esz * dims_count dims)"
        using wr_range_desc[OF i2 dp dsz] by simp
      note r31 = anchored_completeD(2)[OF anc cT1]
      have rdd2: "mem_read mem q (gsz genv enc ?T2) = Some bsd" unfolding gs2 by (rule rdd)
      have rdd3: "mem_read mem3 q (gsz genv enc ?T2) = Some bsd" unfolding same by (rule rdd2)
      have rng: "snd (wr_range ?T2 q bsd) = 0
                 \<or> (ptr_in G (fst (wr_range ?T2 q bsd))
                     \<and> mem_read mem3 (fst (wr_range ?T2 q bsd)) (snd (wr_range ?T2 q bsd)) \<noteq> None)"
        unfolding wr using pin1 r31[unfolded gs1] by (cases "dims_count dims = 0") simp_all
      have anc2: "anchored G mem mem3 ?T2 q" by (rule anchored_descI[OF pin i2 rdd2 rdd3 rng])
      have live: "mem_read mem3 p 0 \<noteq> None"
        if a: "mem_read mem3 q (gsz genv enc ?T2) = Some b" and b: "desc_ptr enc b = Some p"
          and c: "p \<noteq> MP_Null" for b p
      proof -
        from a rdd3 have "b = bsd" by simp
        with b dp c have p: "p = q1" by (auto split: if_splits)
        from r31 obtain b1 where "mem_read mem3 q1 (gsz genv enc ?T1) = Some b1" by blast
        from mem_read_sub[OF this, of 0 0] show ?thesis unfolding p by simp
      qed
      have da2: "data_anchored mem3 ?T2 q" unfolding data_anchored_def using ec live by blast
      show ?thesis using stp3 anc2 da2 by blast
    next
      case nfx: False
      \<comment> \<open>descriptor to fixed: the data pointer, or the descriptor's place when there are no elements\<close>
      with cat have fx': "dims_all_fixed dims'" by simp
      have i1: "\<not> is_complete_type ?T1" unfolding c1 by (rule nfx)
      have cT2: "is_complete_type ?T2" unfolding c2 by (rule fx')
      have gs1: "gsz genv enc ?T1 = desc_size ?ps (length dims)" using nfx by simp
      have gs2: "gsz genv enc ?T2 = ?esz * dims_count dims'" using fx' by simp
      from anc i1 obtain b0 where r1: "mem_read mem q1 (gsz genv enc ?T1) = Some b0"
        and r3: "mem_read mem3 q1 (gsz genv enc ?T1) = Some b0"
        and dr: "snd (wr_range ?T1 q1 b0) = 0
                 \<or> (ptr_in G (fst (wr_range ?T1 q1 b0))
                     \<and> mem_read mem3 (fst (wr_range ?T1 q1 b0)) (snd (wr_range ?T1 q1 b0)) \<noteq> None)"
        by (rule anchored_descE)
      from r1 rd have b0: "b0 = bs" by simp
      have da2: "data_anchored mem3 ?T2 q" by (rule data_anchored_complete[OF cT2])
      show ?thesis
      proof (cases "dims_count dims' = 0")
        case True
        from body cat nfx True have qq: "q = q1" by simp
        have stp3: "step_place G genv enc mem3 ?T1 q1 (LVPath_ArrayCast dims') q"
          unfolding step_place_cast using cat nfx True pin1 pin qq by simp
        from mem_read_sub[OF r3, of 0 0] have "mem_read mem3 q1 0 \<noteq> None" by simp
        then have "mem_read mem3 q (gsz genv enc ?T2) \<noteq> None" unfolding qq gs2 True by simp
        then have anc2: "anchored G mem mem3 ?T2 q" by (rule anchored_completeI[OF pin cT2])
        show ?thesis using stp3 anc2 da2 by blast
      next
        case nz: False
        from body cat nfx nz obtain bsd where
          rdd: "mem_read mem q1 (desc_size ?ps (length dims)) = Some bsd"
          and tk0: "take ?ps bsd = encode_ptr enc q" by auto
        from rdd rd[unfolded gs1] have bsd: "bsd = bs" by simp
        note tk = tk0[unfolded bsd]
        have stp3: "step_place G genv enc mem3 ?T1 q1 (LVPath_ArrayCast dims') q"
          unfolding step_place_cast using cat nfx nz pin1 pin r3[unfolded gs1 b0] tk by auto
        have szs: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF md' fx'])
        have dp: "desc_ptr enc bs = Some q" by (rule desc_ptr_of_take[OF venc tk])
        have dsz: "desc_sizes enc (length dims) bs = Some sizes"
        proof (rule rep_val_Desc_E[OF repA nfx])
          assume "sizes_valid sizes" and "desc_dims_ok enc sizes bs"
          from desc_sizes_of_dims_ok[OF venc this] show ?thesis
            using sizes_match_dims_length[OF md] by simp
        qed
        have wr: "wr_range ?T1 q1 bs = (q, ?esz * dims_count dims')"
          using wr_range_desc[OF i1 dp dsz] unfolding szs by simp
        have qnn: "q \<noteq> MP_Null" using pin by (cases q) simp_all
        have r3q: "mem_read mem3 q (gsz genv enc ?T2) \<noteq> None"
        proof (cases "mem_read mem3 q (?esz * dims_count dims')")
          case None
          with dr[unfolded b0 wr] have z: "?esz * dims_count dims' = 0" by simp
          from data_anchored_live[OF da i1 r3[unfolded b0] dp qnn] show ?thesis unfolding gs2 z .
        next
          case (Some a)
          then show ?thesis unfolding gs2 by simp
        qed
        have anc2: "anchored G mem mem3 ?T2 q" by (rule anchored_completeI[OF pin cT2 r3q])
        show ?thesis using stp3 anc2 da2 by blast
      qed
    qed
  qed
qed


section \<open>The descriptor of a cast is in a new block\<close>

(* step_cast (SimPlaceCast.thy), saying also where the descriptor of a cast
   from a fixed to a descriptor type is. *)
lemma step_cast_new:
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
    and "dims_all_fixed dims \<longrightarrow> \<not> dims_all_fixed dims' \<longrightarrow> ptr_in (new_blocks ms ms') q"
proof (cases "dims_all_fixed dims \<and> \<not> dims_all_fixed dims'")
  case False
  show thesis
  proof (rule step_cast[OF assms])
    fix ms' q
    assume a: "runs ctx ms S ms' MO_Normal" "mext ms ms'" "names_ok ms' s'"
      "eval_expr enc ms' p' = Some (MV_Ptr q)"
      "stable (F \<union> new_blocks ms ms') ms' p'"
      "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
           (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') q"
      "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
         = Some (ity st (CoreTy_Array elemTy dims'))"
    show thesis by (rule that[OF a]) (use False in blast)
  qed
next
  case True
  then have fx: "dims_all_fixed dims" and nfx: "\<not> dims_all_fixed dims'" by simp_all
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
  from sg obtain al sizes elems where v1: "v1 = CV_Array al sizes elems"
    and md': "sizes_match_dims sizes dims'"
    by (cases v1) (auto split: if_splits)
  from va[unfolded ity] obtain b off bs where q1: "q1 = MP_Addr b off" and bG: "b \<in> G"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ?aty v1 bs"
    by (rule val_atE)
  have md: "sizes_match_dims sizes dims" by (rule rep_val_Array_E[OF rep[unfolded v1]]) simp
  have len: "length dims' = length dims"
    using sizes_match_dims_length[OF md] sizes_match_dims_length[OF md'] by simp
  have pinG: "ptr_in G q1" unfolding q1 using bG by simp
  from cp fx nfx have bd: "build_desc cg dims (CoreTy_Array elemTy dims') p s = Inr ((S, p'), s')"
    by (simp add: cast_place_def)
  note fd = fixed_dims_sizes[OF wkd fx]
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
    using sz[unfolded szok_def size_fits_def] fx by simp
  have fit: "gsz genv enc ?ety * dims_count dims < u64_max" using gsz_fits[OF sz] fx by simp
  have vd: "view_desc genv enc (MS_Mem ms') ?ety dims (length dims') q1 ?q"
    unfolding view_desc_def using rd' tk ddo[unfolded fd(1)] fd(2) cnt fit by blast
  have inq0: "ptr_in (new_blocks ms ms') ?q" using nx by (simp add: new_blocks_def)
  have inq: "ptr_in (G \<union> new_blocks ms ms') ?q" by (rule ptr_in_mono[OF inq0]) simp
  have in1: "ptr_in (G \<union> new_blocks ms ms') q1" by (rule ptr_in_mono[OF pinG]) simp
  have stp: "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
              (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') ?q"
    unfolding ity step_place_cast using fx nfx in1 inq vd by simp
  show thesis by (rule that[OF run ext nm' ep' stb stp ty]) (use inq0 in simp)
qed


section \<open>The claim, as a predicate\<close>

(* What ref_addr concludes. k is the fuel at which the lvalue evaluates. *)
definition ref_res :: "CGEnv \<Rightarrow> CGState \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> nat \<Rightarrow> CoreTerm
                        \<Rightarrow> string \<Rightarrow> MStmt list \<Rightarrow> MExpr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "ref_res cg s' fm st ms k lv y S a ty v \<longleftrightarrow>
    (\<exists>ms' q rep a0 q0 sty0 v0 rest.
      runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
      \<and> eval_expr enc ms' a = Some (MV_Ptr q) \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
      \<and> fmlookup (CG_Vars cg) y = Some rep \<and> rep_addr rep = Some a0
      \<and> eval_expr enc ms a0 = Some (MV_Ptr q0)
      \<and> core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0
      \<and> (\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0)
      \<and> val_at (FM_Foot fm) ms q0 (ity st sty0) v0
      \<and> get_value_at_path v0 rest = Inr v
      \<and> type_at_path genv (ity st sty0) rest = Some (ity st ty)
      \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') (ity st sty0) q0 rest q
      \<and> (\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest))
      \<and> (\<forall>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<longrightarrow>
            anchored (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) q0 \<longrightarrow>
            data_anchored mem3 (ity st sty0) q0 \<longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> anchored (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) q
            \<and> data_anchored mem3 (ity st ty) q))"

lemma ref_resI:
  assumes "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' a = Some (MV_Ptr q)" and "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and "fmlookup (CG_Vars cg) y = Some rep" and "rep_addr rep = Some a0"
    and "eval_expr enc ms a0 = Some (MV_Ptr q0)"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and "\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0"
    and "val_at (FM_Foot fm) ms q0 (ity st sty0) v0"
    and "get_value_at_path v0 rest = Inr v"
    and "type_at_path genv (ity st sty0) rest = Some (ity st ty)"
    and "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') (ity st sty0) q0 rest q"
    and "\<And>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<Longrightarrow>
            \<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest"
    and "\<And>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<Longrightarrow>
            anchored (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) q0 \<Longrightarrow>
            data_anchored mem3 (ity st sty0) q0 \<Longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> anchored (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) q
            \<and> data_anchored mem3 (ity st ty) q"
  shows "ref_res cg s' fm st ms k lv y S a ty v"
  unfolding ref_res_def
  by (rule exI[of _ ms'], rule exI[of _ q], rule exI[of _ rep], rule exI[of _ a0], rule exI[of _ q0],
      rule exI[of _ sty0], rule exI[of _ v0], rule exI[of _ rest], intro conjI)
     (rule assms | (intro allI impI, (rule assms; assumption)))+

lemma ref_resE:
  assumes "ref_res cg s' fm st ms k lv y S a ty v"
  obtains ms' q rep a0 q0 sty0 v0 rest where
        "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' a = Some (MV_Ptr q)" and "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and "fmlookup (CG_Vars cg) y = Some rep" and "rep_addr rep = Some a0"
    and "eval_expr enc ms a0 = Some (MV_Ptr q0)"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and "\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0"
    and "val_at (FM_Foot fm) ms q0 (ity st sty0) v0"
    and "get_value_at_path v0 rest = Inr v"
    and "type_at_path genv (ity st sty0) rest = Some (ity st ty)"
    and "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') (ity st sty0) q0 rest q"
    and "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest)"
    and "\<forall>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<longrightarrow>
            anchored (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) q0 \<longrightarrow>
            data_anchored mem3 (ity st sty0) q0 \<longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> anchored (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) q
            \<and> data_anchored mem3 (ity st ty) q"
  using assms[unfolded ref_res_def]
  by (elim exE conjE) (rule that; (assumption | (rule exI, assumption)))


section \<open>One more step of the lvalue\<close>

(* The bookkeeping that the four step cases share. The lvalue lv is one
   step (pstep) after the lvalue t; the statements of the step (S2: those
   of the index terms or of a cast, or none) run after those of t and
   give the address a, which is a place of the step from the address of t,
   in the state after them and in every memory that agrees on the new
   blocks and in which the address of t is anchored. *)
lemma ref_res_step:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and R1: "ref_res cg s1 fm st ms k t y S1 p ty1 v1"
    and sg: "step_get v1 pstep = Some v"
    and lvp: "\<And>w adr path. interp_lvalue d (Suc k) w st lv = Inr (adr, path) \<Longrightarrow>
                \<exists>path1. interp_lvalue d k w st t = Inr (adr, path1) \<and> path = path1 @ [pstep]"
    and step: "\<And>ms1 q1. runs ctx ms S1 ms1 MO_Normal \<Longrightarrow> mext ms ms1 \<Longrightarrow> names_ok ms1 s1
                \<Longrightarrow> eval_expr enc ms1 p = Some (MV_Ptr q1)
                \<Longrightarrow> stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p
                \<Longrightarrow> val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st ty1) v1
                \<Longrightarrow> \<exists>ms2 q. runs ctx ms1 S2 ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
                      \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
                      \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
                      \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st ty1) q1 pstep q
                      \<and> type_at_path genv (ity st ty1) [pstep] = Some (ity st ty)
                      \<and> (\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                            anchored (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty1) q1 \<longrightarrow>
                            data_anchored mem3 (ity st ty1) q1 \<longrightarrow>
                            step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc mem3 (ity st ty1) q1 pstep q
                            \<and> anchored (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty) q
                            \<and> data_anchored mem3 (ity st ty) q)"
  shows "ref_res cg s' fm st ms (Suc k) lv y (S1 @ S2) a ty v"
proof -
  let ?F = "FM_Foot fm"
  from R1 obtain ms1 q1 rep a0 q0 sty0 v0 rest where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and evp1: "eval_expr enc ms1 p = Some (MV_Ptr q1)" and stb1: "stable (?F \<union> new_blocks ms ms1) ms1 p"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and ra: "rep_addr rep = Some a0"
    and ev0: "eval_expr enc ms a0 = Some (MV_Ptr q0)"
    and ty0: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and evy: "\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0"
    and va0: "val_at ?F ms q0 (ity st sty0) v0"
    and gv1: "get_value_at_path v0 rest = Inr v1"
    and tp1: "type_at_path genv (ity st sty0) rest = Some (ity st ty1)"
    and pl1: "place_of (?F \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) (ity st sty0) q0 rest q1"
    and lvc1: "\<forall>w adr path. interp_lvalue d k w st t = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest)"
    and all1: "\<forall>mem3. mem_agree (new_blocks ms ms1) (MS_Mem ms1) mem3 \<longrightarrow>
            anchored ?F (MS_Mem ms) mem3 (ity st sty0) q0 \<longrightarrow>
            data_anchored mem3 (ity st sty0) q0 \<longrightarrow>
            place_of (?F \<union> new_blocks ms ms1) genv enc mem3 (ity st sty0) q0 rest q1
            \<and> anchored (?F \<union> new_blocks ms ms1) (MS_Mem ms1) mem3 (ity st ty1) q1
            \<and> data_anchored mem3 (ity st ty1) q1"
    by (rule ref_resE)
  \<comment> \<open>the value of t is at its address\<close>
  have kp1: "keeps ?F ms ms1" by (rule mext_keeps[OF ext1 fr_foot_below[OF fr]])
  have va0': "val_at (?F \<union> new_blocks ms ms1) ms1 q0 (ity st sty0) v0"
    by (rule val_at_mono[OF val_at_keeps[OF va0 kp1]]) simp
  from place_of_val_at[OF va0' pl1 gv1] obtain tyx where
    tx: "type_at_path genv (ity st sty0) rest = Some tyx"
    and vax: "val_at (?F \<union> new_blocks ms ms1) ms1 q1 tyx v1" by blast
  from tx tp1 have "tyx = ity st ty1" by simp
  with vax have va1: "val_at (?F \<union> new_blocks ms ms1) ms1 q1 (ity st ty1) v1" by simp
  \<comment> \<open>the step\<close>
  from step[OF run1 ext1 nm1 evp1 stb1 va1] obtain ms2 q where
    run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and eva: "eval_expr enc ms2 a = Some (MV_Ptr q)"
    and stba: "stable (?F \<union> new_blocks ms ms2) ms2 a"
    and stp: "step_place (?F \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st ty1) q1 pstep q"
    and tps: "type_at_path genv (ity st ty1) [pstep] = Some (ity st ty)"
    and alls: "\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                  anchored (?F \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty1) q1 \<longrightarrow>
                  data_anchored mem3 (ity st ty1) q1 \<longrightarrow>
                  step_place (?F \<union> new_blocks ms ms2) genv enc mem3 (ity st ty1) q1 pstep q
                  \<and> anchored (?F \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty) q
                  \<and> data_anchored mem3 (ity st ty) q"
    by (elim exE conjE)
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have run: "runs ctx ms (S1 @ S2) ms2 MO_Normal" by (rule runs_append[OF run1 run2])
  have gv: "get_value_at_path v0 (rest @ [pstep]) = Inr v"
    unfolding get_value_at_path_snoc using gv1 sg by blast
  have pl1': "place_of (?F \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st sty0) q0 rest q1"
    by (rule place_of_later[OF fr ext1 ext2 pl1])
  note ps = place_of_step[OF pl1' tp1 stp tps]
  show ?thesis
  proof (rule ref_resI[OF run ext nm2 eva stba lk ra ev0 ty0 evy va0 gv ps(2) ps(1)])
    fix w adr path assume lv: "interp_lvalue d (Suc k) w st lv = Inr (adr, path)"
    from lvp[OF lv] obtain path1 where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
      and path: "path = path1 @ [pstep]" by blast
    from lvc1[rule_format, OF lv1] obtain p0 where "var_loc st y = Some (CL_Cell adr p0)"
      and "path1 = p0 @ rest" by blast
    then show "\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest @ [pstep]"
      unfolding path by simp
  next
    fix mem3
    assume ag: "mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3"
      and anc0: "anchored ?F (MS_Mem ms) mem3 (ity st sty0) q0"
      and da0: "data_anchored mem3 (ity st sty0) q0"
    let ?F1 = "?F \<union> new_blocks ms ms1" and ?F2 = "?F \<union> new_blocks ms ms2"
    note kp = later_keeps[OF fr ext1 ext2]
    have sub: "?F1 \<subseteq> ?F2" by (rule later_sub1[OF ext1 ext2])
    have ag12: "mem_agree (new_blocks ms ms1) (MS_Mem ms1) (MS_Mem ms2)"
      by (rule mem_agree_mono[OF keeps_agree[OF kp]]) simp
    have nsub: "new_blocks ms ms1 \<subseteq> new_blocks ms ms2"
      using new_blocks_foot_Un(2)[OF ext1 ext2] by blast
    have ag1: "mem_agree (new_blocks ms ms1) (MS_Mem ms1) mem3"
      by (rule mem_agree_trans[OF ag12 mem_agree_mono[OF ag nsub]])
    from all1[rule_format, OF ag1 anc0 da0] have
      pl3: "place_of ?F1 genv enc mem3 (ity st sty0) q0 rest q1"
      and anc1: "anchored ?F1 (MS_Mem ms1) mem3 (ity st ty1) q1"
      and da1: "data_anchored mem3 (ity st ty1) q1" by simp_all
    have anc1': "anchored ?F2 (MS_Mem ms2) mem3 (ity st ty1) q1"
      by (rule anchored_shift[OF anc1 sub keeps_agree[OF kp]])
    from alls[rule_format, OF ag anc1' da1] have
      stp3: "step_place ?F2 genv enc mem3 (ity st ty1) q1 pstep q"
      and anc: "anchored ?F2 (MS_Mem ms2) mem3 (ity st ty) q"
      and da: "data_anchored mem3 (ity st ty) q" by simp_all
    have pl: "place_of ?F2 genv enc mem3 (ity st sty0) q0 (rest @ [pstep]) q"
      unfolding place_of_snoc using place_of_mono[OF pl3 sub] tp1 stp3 tps by blast
    show "place_of ?F2 genv enc mem3 (ity st sty0) q0 (rest @ [pstep]) q
          \<and> anchored ?F2 (MS_Mem ms2) mem3 (ity st ty) q \<and> data_anchored mem3 (ity st ty) q"
      using pl anc da by blast
  qed
qed


section \<open>The cases\<close>

(* A variable that is not lazy: its address expression, in the state as it
   is; the path is empty. *)
lemma ref_res_Var:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and low: "lower_addr cg (CoreTm_Var x) s = Inr ((S, a), s')"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty"
    and ev: "interp_term d k st (CoreTm_Var x) = Inr v"
    and nl: "\<not> needs_lazy cg (CoreTm_Var x)"
  shows "ref_res cg s' fm st ms k (CoreTm_Var x) x S a ty v"
proof -
  from low obtain rep where lk: "fmlookup (CG_Vars cg) x = Some rep"
    and ad: "addr_rep cg rep s = Inr ((S, a), s')"
    by (auto simp: lower_addr.simps lookup_var_Inr elim!: cg_bind_InrE)
  from nl lk have nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll" by auto
  then obtain a0 where ra0: "rep_addr rep = Some a0" by (cases rep) auto
  from ad nlz ra0 have S: "S = []" and a: "a = a0" and s': "s' = s"
    unfolding addr_rep_def by (cases rep; simp add: cg_return_def)+
  from var_eval[OF fr lk ty ev] obtain r ty0 path v0 where
    ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and gv: "get_value_at_path v0 path = Inr v"
    and tp: "type_at_path genv ty0 path = Some (ity st ty)"
    by blast
  from va have rF: "fst r \<in> FM_Foot fm" unfolding val_at_def region_ptr_def by simp
  from rep_at_addr[OF ra ra0 rF] obtain q where evq: "eval_expr enc ms a0 = Some (MV_Ptr q)"
    and stb: "stable (FM_Foot fm) ms a0"
    and pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
    by blast
  from place_of_val_at[OF va pl gv] obtain tyx where tx: "type_at_path genv ty0 path = Some tyx"
    and vx: "val_at (FM_Foot fm) ms q tyx v" by blast
  from tx tp have "tyx = ity st ty" by simp
  with vx have vq: "val_at (FM_Foot fm) ms q (ity st ty) v" by simp
  have nb: "new_blocks ms ms = {}" by (simp add: new_blocks_def)
  show ?thesis
  proof (rule ref_resI[where ms' = ms and q = q and rep = rep and ?a0.0 = a0 and ?q0.0 = q
                         and ?sty0.0 = ty and ?v0.0 = v and rest = "[]"])
    show "runs ctx ms S ms MO_Normal" unfolding S by simp
    show "mext ms ms" by simp
    show "names_ok ms s'" unfolding s' by (rule nm)
    show "eval_expr enc ms a = Some (MV_Ptr q)" unfolding a by (rule evq)
    show "stable (FM_Foot fm \<union> new_blocks ms ms) ms a" unfolding a nb using stb by simp
    show "fmlookup (CG_Vars cg) x = Some rep" by (rule lk)
    show "rep_addr rep = Some a0" by (rule ra0)
    show "eval_expr enc ms a0 = Some (MV_Ptr q)" by (rule evq)
    show "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty" by (rule ty)
    show "\<exists>j. interp_term d j st (CoreTm_Var x) = Inr v" using ev by blast
    show "val_at (FM_Foot fm) ms q (ity st ty) v" by (rule vq)
    show "get_value_at_path v [] = Inr v" by simp
    show "type_at_path genv (ity st ty) [] = Some (ity st ty)" by simp
    show "place_of (FM_Foot fm \<union> new_blocks ms ms) genv enc (MS_Mem ms) (ity st ty) q [] q" by simp
  next
    fix w adr path' assume "interp_lvalue d k w st (CoreTm_Var x) = Inr (adr, path')"
    from frame_rel_lvalue_Var(1)[OF fr this]
    show "\<exists>p0. var_loc st x = Some (CL_Cell adr p0) \<and> path' = p0 @ []" by simp
  next
    fix mem3
    assume "anchored (FM_Foot fm) (MS_Mem ms) mem3 (ity st ty) q" and "data_anchored mem3 (ity st ty) q"
    then show "place_of (FM_Foot fm \<union> new_blocks ms ms) genv enc mem3 (ity st ty) q [] q
               \<and> anchored (FM_Foot fm \<union> new_blocks ms ms) (MS_Mem ms) mem3 (ity st ty) q
               \<and> data_anchored mem3 (ity st ty) q"
      unfolding nb by simp
  qed
qed

lemma ref_res_RecordProj:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_res cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_RecordProj t f) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_RecordProj t f) = Some ty"
    and sz: "term_szok cg st (CoreTm_RecordProj t f)"
    and ev: "interp_term d (Suc k) st (CoreTm_RecordProj t f) = Inr v"
  shows "ref_res cg s' fm st ms (Suc k) (CoreTm_RecordProj t f) y S a ty v"
  sorry

lemma ref_res_VariantProj:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_res cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_VariantProj t c) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_VariantProj t c) = Some ty"
    and sz: "term_szok cg st (CoreTm_VariantProj t c)"
    and ev: "interp_term d (Suc k) st (CoreTm_VariantProj t c) = Inr v"
  shows "ref_res cg s' fm st ms (Suc k) (CoreTm_VariantProj t c) y S a ty v"
  sorry

lemma ref_res_ArrayProj:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and TS: "terms_sim k idxs"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_res cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_ArrayProj t idxs) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_ArrayProj t idxs) = Some ty"
    and sz: "term_szok cg st (CoreTm_ArrayProj t idxs)"
    and ev: "interp_term d (Suc k) st (CoreTm_ArrayProj t idxs) = Inr v"
    and nl: "\<not> needs_lazy cg (CoreTm_ArrayProj t idxs)"
  shows "ref_res cg s' fm st ms (Suc k) (CoreTm_ArrayProj t idxs) y S a ty v"
  sorry

lemma ref_res_Cast:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_res cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_Cast cty t) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Cast cty t) = Some ty'"
    and sz: "term_szok cg st (CoreTm_Cast cty t)"
    and ev: "interp_term d (Suc k) st (CoreTm_Cast cty t) = Inr v"
    and arr: "is_array_type cty"
    and nc: "\<not> casts_alloc cg (CoreTm_Cast cty t)"
  shows "ref_res cg s' fm st ms (Suc k) (CoreTm_Cast cty t) y S a ty' v"
  sorry


section \<open>The address of the lvalue\<close>

lemma ref_addr_res:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
  shows "\<forall>j \<le> k. \<forall>tms. terms_sim j tms \<Longrightarrow> lower_addr cg lv s = Inr ((S, a), s')
         \<Longrightarrow> names_ok ms s \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost lv = Some ty
         \<Longrightarrow> term_szok cg st lv \<Longrightarrow> interp_term d k st lv = Inr v
         \<Longrightarrow> lvalue_base_name lv = Some y \<Longrightarrow> \<not> needs_lazy cg lv \<Longrightarrow> \<not> casts_alloc cg lv
         \<Longrightarrow> ref_res cg s' fm st ms k lv y S a ty v"
proof (induction k arbitrary: lv s S a s' ty v)
  case 0
  then show ?case by simp
next
  case (Suc k)
  note TS = Suc.prems(1) and low = Suc.prems(2) and nm = Suc.prems(3) and ty = Suc.prems(4)
    and sz = Suc.prems(5) and ev = Suc.prems(6) and base = Suc.prems(7) and nl = Suc.prems(8)
    and nc = Suc.prems(9)
  have TS': "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" using TS by simp
  have TSk: "terms_sim k tms" for tms using TS by simp
  show ?case
  proof (cases lv)
    case (CoreTm_Var x)
    with base have y: "y = x" by simp
    show ?thesis unfolding CoreTm_Var y
      by (rule ref_res_Var[OF fr nm low[unfolded CoreTm_Var] ty[unfolded CoreTm_Var]
                              ev[unfolded CoreTm_Var] nl[unfolded CoreTm_Var]])
  next
    case (CoreTm_RecordProj t f)
    have b1: "lvalue_base_name t = Some y" and nl1: "\<not> needs_lazy cg t" and nc1: "\<not> casts_alloc cg t"
      using base nl nc unfolding CoreTm_RecordProj by simp_all
    show ?thesis unfolding CoreTm_RecordProj
    proof (rule ref_res_RecordProj[OF fr _ low[unfolded CoreTm_RecordProj] nm ty[unfolded CoreTm_RecordProj]
                                      sz[unfolded CoreTm_RecordProj] ev[unfolded CoreTm_RecordProj]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_res cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1 nl1 nc1])
    qed
  next
    case (CoreTm_VariantProj t c)
    have b1: "lvalue_base_name t = Some y" and nl1: "\<not> needs_lazy cg t" and nc1: "\<not> casts_alloc cg t"
      using base nl nc unfolding CoreTm_VariantProj by simp_all
    show ?thesis unfolding CoreTm_VariantProj
    proof (rule ref_res_VariantProj[OF fr _ low[unfolded CoreTm_VariantProj] nm ty[unfolded CoreTm_VariantProj]
                                       sz[unfolded CoreTm_VariantProj] ev[unfolded CoreTm_VariantProj]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_res cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1 nl1 nc1])
    qed
  next
    case (CoreTm_ArrayProj t idxs)
    have b1: "lvalue_base_name t = Some y" and nl1: "\<not> needs_lazy cg t" and nc1: "\<not> casts_alloc cg t"
      using base nl nc unfolding CoreTm_ArrayProj by simp_all
    show ?thesis unfolding CoreTm_ArrayProj
    proof (rule ref_res_ArrayProj[OF fr TSk _ low[unfolded CoreTm_ArrayProj] nm ty[unfolded CoreTm_ArrayProj]
                                     sz[unfolded CoreTm_ArrayProj] ev[unfolded CoreTm_ArrayProj]
                                     nl[unfolded CoreTm_ArrayProj]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_res cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1 nl1 nc1])
    qed
  next
    case (CoreTm_Cast cty t)
    have arr: "is_array_type cty" using base unfolding CoreTm_Cast by (simp split: if_splits)
    have b1: "lvalue_base_name t = Some y" and nl1: "\<not> needs_lazy cg t" and nc1: "\<not> casts_alloc cg t"
      using base nl nc arr unfolding CoreTm_Cast by simp_all
    show ?thesis unfolding CoreTm_Cast
    proof (rule ref_res_Cast[OF fr _ low[unfolded CoreTm_Cast] nm ty[unfolded CoreTm_Cast]
                                sz[unfolded CoreTm_Cast] ev[unfolded CoreTm_Cast] arr nc[unfolded CoreTm_Cast]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_res cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1 nl1 nc1])
    qed
  qed (use base in simp_all)
qed

(* The statement. Its all-states clause has the premise and the conclusion
   data_anchored in addition to anchored: see agent-notes and the comment
   of data_anchored. For a base variable of complete type the premise
   holds (data_anchored_complete). *)
lemma ref_addr:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes TS: "\<And>j tms. j \<le> k \<Longrightarrow> terms_sim j tms"
    and low: "lower_addr cg lv s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost lv = Some ty" and sz: "term_szok cg st lv"
    and ev: "interp_term d k st lv = Inr v"
    and base: "lvalue_base_name lv = Some y"
    and nl: "\<not> needs_lazy cg lv" and nc: "\<not> casts_alloc cg lv"
  shows "\<exists>ms' q rep a0 q0 sty0 v0 rest.
      runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
      \<and> eval_expr enc ms' a = Some (MV_Ptr q) \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
      \<and> fmlookup (CG_Vars cg) y = Some rep \<and> rep_addr rep = Some a0
      \<and> eval_expr enc ms a0 = Some (MV_Ptr q0)
      \<and> core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0
      \<and> (\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0)
      \<and> val_at (FM_Foot fm) ms q0 (ity st sty0) v0
      \<and> get_value_at_path v0 rest = Inr v
      \<and> type_at_path genv (ity st sty0) rest = Some (ity st ty)
      \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') (ity st sty0) q0 rest q
      \<and> (\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest))
      \<and> (\<forall>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<longrightarrow>
            anchored (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) q0 \<longrightarrow>
            data_anchored mem3 (ity st sty0) q0 \<longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> anchored (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) q
            \<and> data_anchored mem3 (ity st ty) q)"
proof -
  have TS0: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" using TS by blast
  show ?thesis using ref_addr_res[OF fr TS0 low nm ty sz ev base nl nc, unfolded ref_res_def] .
qed

end

end
