theory RepValUnalloc
  imports RepValPath "../interpreter/CoreInterpLemmas"
begin

(* ========================================================================== *)
(* A value that is not allocated reaches no heap block                        *)
(* (minic/DESIGN.md, sections 4 and 12)                                       *)
(* ========================================================================== *)

(* Core makes an allocated value in a value position a RuntimeError (the
   place/value rules, CoreInterp.thy), and typing requires a complete type
   there. The generated code copies the bytes of such a value. This theory
   has the fact that makes the copy harmless: the bytes of a value of
   complete type that is not allocated contain no pointer into the heap, so
   the copy shares no block with the original. *)


section \<open>Complete payloads\<close>

(* is_complete_type does not look into the payloads of a datatype: it asks
   only that the type arguments be complete. So "complete" says that a type
   has no incomplete array anywhere inside only if the declared payload types
   are complete too. The elaborator rejects a datatype with an incomplete
   array in a payload, but Core's typing (tyenv_well_formed) does not, so
   this is a condition on the type environment of its own. *)
definition payloads_complete :: "CoreTyEnv \<Rightarrow> bool" where
  "payloads_complete env =
    (\<forall>ctor dt tyvars payloadTy. fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)
       \<longrightarrow> is_complete_type payloadTy)"

(* A complete type under a substitution by complete types is complete. *)
lemma is_complete_type_subst:
  assumes "is_complete_type ty" and "\<And>v t. fmlookup subst v = Some t \<Longrightarrow> is_complete_type t"
  shows "is_complete_type (apply_subst subst ty)"
proof (rule apply_subst_preserves_complete[OF assms(1)])
  show "\<forall>t \<in> fmran' subst. is_complete_type t"
  proof
    fix t assume "t \<in> fmran' subst"
    then obtain v where "fmlookup subst v = Some t" by (auto simp: fmran'_def)
    thus "is_complete_type t" by (rule assms(2))
  qed
qed


section \<open>The flag of an array value\<close>

(* rep_val and reach_blocks do not read the allocatable flag of an array
   value (the type decides); an array cast changes nothing else. *)
lemma rep_val_Array_flag:
  "rep_val env enc hmap mem ty (CV_Array al sizes elems) bs = rep_val env enc hmap mem ty (CV_Array al' sizes elems) bs"
  by simp

lemma reach_blocks_Array_flag:
  "reach_blocks env enc mem ty (CV_Array al sizes elems) bs = reach_blocks env enc mem ty (CV_Array al' sizes elems) bs"
  by simp

(* Retyping an array at dimensions of the same category does not change
   what it reaches. *)
lemma reach_blocks_Array_retype:
  assumes "dims_all_fixed dims' = dims_all_fixed dims"
  shows "reach_blocks env enc mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs
         = reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
  using assms by simp


section \<open>Scalars and zero bytes\<close>

lemma reach_blocks_scalar:
  assumes "scalar_ty ty = Some cty" and "rep_val env enc hmap mem ty v bs"
  shows "reach_blocks env enc mem ty v bs = {}"
proof (cases ty)
  case CoreTy_Bool
  with assms(2) obtain b where "v = CV_Bool b" by (auto simp: rep_val_Bool_iff)
  thus ?thesis by simp
next
  case (CoreTy_FiniteInt s b)
  with assms(2) obtain i where "v = CV_FiniteInt s b i" by (auto simp: rep_val_FiniteInt_iff)
  thus ?thesis by simp
next
  case (CoreTy_Extern n l)
  with assms(2) obtain h where "v = CV_Extern n l h" by (auto simp: rep_val_Extern_iff)
  thus ?thesis by simp
qed (use assms(1) in simp_all)

(* A slice of equal bytes is equal bytes, whatever the bounds. *)
lemma slice_replicate_any: "slice off k (replicate n x) = replicate (min k (n - off)) x"
  by (simp add: slice_def)

(* Bytes that are all zero hold only null pointers. (A default value is
   represented by zero bytes: default_value_rep_zero.) *)
lemma reach_blocks_zero:
  assumes "valid_encoding enc" and "rep_val env enc hmap mem ty v (replicate n (MB_Byte 0))"
  shows "reach_blocks env enc mem ty v (replicate n (MB_Byte 0)) = {}"
  using assms(2)
proof (induction v arbitrary: ty n)
  case (CV_Record fvs)
  let ?bs = "replicate n (MB_Byte 0)"
  from rep_val_Record_E[OF CV_Record.prems] obtain ftys where
    ty: "ty = CoreTy_Record ftys" and dist: "distinct (map fst ftys)"
    and len: "length ?bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, w) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty w
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) ?bs)) fvs ftys"
    by blast
  let ?f = "\<lambda>((n1, w), (n2, fty)). reach_blocks env enc mem fty w
              (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) ?bs)"
  have "\<And>x. x \<in> set (zip fvs ftys) \<Longrightarrow> ?f x = {}"
  proof -
    fix x assume x: "x \<in> set (zip fvs ftys)"
    obtain n1 w n2 fty where xe: "x = ((n1, w), (n2, fty))" by (cases x) auto
    have in_fvs: "(n1, w) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
    let ?sl = "slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) ?bs"
    have r: "rep_val env enc hmap mem fty w ?sl"
      using flds[unfolded list_all2_iff] x[unfolded xe] by auto
    have sl: "?sl = replicate (min (gsz env enc fty) (n - field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2)) (MB_Byte 0)"
      by (rule slice_replicate_any)
    have "reach_blocks env enc mem fty w ?sl = {}"
      unfolding sl by (rule CV_Record.IH[OF in_fvs snds_pair r[unfolded sl]])
    thus "?f x = {}" unfolding xe by simp
  qed
  hence "\<Union> (set (map ?f (zip fvs ftys))) = {}" by auto
  thus ?case unfolding ty reach_blocks.simps(1) CoreType.case .
next
  case (CV_Variant ctor payload)
  let ?bs = "replicate n (MB_Byte 0)"
  from rep_val_Variant_E[OF CV_Variant.prems] obtain dt args tyvars payloadTy where
    ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors env) ctor = Some (dt, tyvars, payloadTy)"
    and lens: "length tyvars = length args" and ctor_in: "ctor \<in> set (dt_ctors env dt)"
    and len: "length ?bs = gsz env enc (CoreTy_Datatype dt args)"
    and tag: "take (tag_size env dt) ?bs = encode_val enc (MV_Int Unsigned (tag_bits env dt) (int (ctor_tag env dt ctor)))"
    and r: "rep_val env enc hmap mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size env dt) (gsz env enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) ?bs)"
    by blast
  let ?pty = "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
  have sl: "slice (tag_size env dt) (gsz env enc ?pty) ?bs
            = replicate (min (gsz env enc ?pty) (n - tag_size env dt)) (MB_Byte 0)"
    by (rule slice_replicate_any)
  have "reach_blocks env enc mem ?pty payload (slice (tag_size env dt) (gsz env enc ?pty) ?bs) = {}"
    unfolding sl by (rule CV_Variant.IH[OF r[unfolded sl]])
  thus ?case unfolding ty reach_blocks_Variant_payload[OF lk] .
next
  case (CV_Array al sizes elems)
  let ?bs = "replicate n (MB_Byte 0)"
  from rep_val_Array_E[OF CV_Array.prems] obtain elemTy dims where
    ty: "ty = CoreTy_Array elemTy dims"
    and match: "sizes_match_dims sizes dims" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    by blast
  note R = CV_Array.prems[unfolded ty]
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    have "\<And>idx w. fmlookup elems idx = Some w \<Longrightarrow>
            reach_blocks env enc mem elemTy w (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) ?bs) = {}"
    proof -
      fix idx w assume lk: "fmlookup elems idx = Some w"
      let ?sl = "slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) ?bs"
      have r: "rep_val env enc hmap mem elemTy w ?sl"
        by (rule rep_val_FixedArray_E(4)[OF R True lk])
      have sl: "?sl = replicate (min (gsz env enc elemTy) (n - elem_offset (gsz env enc elemTy) sizes idx)) (MB_Byte 0)"
        by (rule slice_replicate_any)
      show "reach_blocks env enc mem elemTy w ?sl = {}"
        unfolding sl by (rule CV_Array.IH[OF fmran'I[OF lk] r[unfolded sl]])
    qed
    thus ?thesis unfolding ty using True by auto
  next
    case False
    \<comment> \<open>The data pointer of the descriptor is the first bytes, all zero: null.\<close>
    from R False have "\<exists>p. take (enc_ptr_size enc) ?bs = encode_ptr enc p" by auto
    then obtain p where p: "take (enc_ptr_size enc) ?bs = encode_ptr enc p" by blast
    have "length (take (enc_ptr_size enc) ?bs) = enc_ptr_size enc" unfolding p by simp
    hence "min (enc_ptr_size enc) n = enc_ptr_size enc" by simp
    hence tk: "take (enc_ptr_size enc) ?bs = encode_ptr enc MP_Null" by simp
    have "decode_ptr enc (take (enc_ptr_size enc) ?bs) = Some MP_Null"
      unfolding tk by (rule decode_ptr_encode_ptr[OF assms(1)])
    thus ?thesis unfolding ty using False by simp
  qed
qed simp_all


section \<open>Values that are not allocated\<close>

(* The step from "not allocated" to "reaches no block". The value has its
   type (value_has_type fixes the allocatable flag of every array in it from
   the type, which is what is_allocated reads), the type is complete, and
   the payloads of the datatypes are complete. An allocatable array that is
   not allocated has a dimension of size zero, hence no elements, hence a
   null data pointer (the descriptor clause of rep_val). *)
theorem unallocated_reach_empty:
  assumes "valid_encoding enc" and "payloads_complete env"
    and "rep_val env enc hmap mem ty v bs" and "value_has_type env v ty"
    and "is_complete_type ty"
    and "\<not> is_allocated extAlloc v"
  shows "reach_blocks env enc mem ty v bs = {}"
  using assms(3-6)
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  from rep_val_Record_E[OF CV_Record.prems(1)] obtain ftys where
    ty: "ty = CoreTy_Record ftys" and dist: "distinct (map fst ftys)"
    and len: "length bs = gsz env enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, w) (n2, fty). n1 = n2 \<and>
           rep_val env enc hmap mem fty w
             (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)) fvs ftys"
    by blast
  have typed: "list_all2 (\<lambda>(n1, w) (n2, fty). n1 = n2 \<and> value_has_type env w fty) fvs ftys"
    using CV_Record.prems(2)[unfolded ty] by simp
  have compl: "list_all is_complete_type (map snd ftys)"
    using CV_Record.prems(3)[unfolded ty] by simp
  have nalloc: "\<And>fld. fld \<in> set fvs \<Longrightarrow> \<not> is_allocated extAlloc (snd fld)"
    using CV_Record.prems(4) by (auto simp: list_ex_iff)
  let ?f = "\<lambda>((n1, w), (n2, fty)). reach_blocks env enc mem fty w
              (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)"
  have "\<And>x. x \<in> set (zip fvs ftys) \<Longrightarrow> ?f x = {}"
  proof -
    fix x assume x: "x \<in> set (zip fvs ftys)"
    obtain n1 w n2 fty where xe: "x = ((n1, w), (n2, fty))" by (cases x) auto
    have in_fvs: "(n1, w) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
    have in_ftys: "(n2, fty) \<in> set ftys" using x xe by (auto dest: set_zip_rightD)
    let ?sl = "slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs"
    have r: "rep_val env enc hmap mem fty w ?sl"
      using flds[unfolded list_all2_iff] x[unfolded xe] by auto
    have t: "value_has_type env w fty"
      using typed[unfolded list_all2_iff] x[unfolded xe] by auto
    have c: "is_complete_type fty" using compl in_ftys by (auto simp: list_all_iff)
    have na: "\<not> is_allocated extAlloc w" using nalloc[OF in_fvs] by simp
    have "reach_blocks env enc mem fty w ?sl = {}"
      by (rule CV_Record.IH[OF in_fvs snds_pair r t c na])
    thus "?f x = {}" unfolding xe by simp
  qed
  hence "\<Union> (set (map ?f (zip fvs ftys))) = {}" by auto
  thus ?case unfolding ty reach_blocks.simps(1) CoreType.case .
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
  let ?pty = "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
  have t: "value_has_type env payload ?pty"
    using CV_Variant.prems(2)[unfolded ty] by (simp add: lk)
  \<comment> \<open>The payload type is complete: the declared one is, and so are the arguments.\<close>
  have pc: "is_complete_type payloadTy"
    using assms(2) lk unfolding payloads_complete_def by blast
  have ac: "list_all is_complete_type args" using CV_Variant.prems(3)[unfolded ty] by simp
  have c: "is_complete_type ?pty"
  proof (rule is_complete_type_subst[OF pc])
    fix a t assume "fmlookup (fmap_of_list (zip tyvars args)) a = Some t"
    hence "(a, t) \<in> set (zip tyvars args)" by (simp add: fmlookup_of_list map_of_SomeD)
    hence "t \<in> set args" by (rule set_zip_rightD)
    thus "is_complete_type t" using ac by (simp add: list_all_iff)
  qed
  have na: "\<not> is_allocated extAlloc payload" using CV_Variant.prems(4) by simp
  show ?case unfolding ty reach_blocks_Variant_payload[OF lk]
    by (rule CV_Variant.IH[OF r t c na])
next
  case (CV_Array al sizes elems)
  from rep_val_Array_E[OF CV_Array.prems(1)] obtain elemTy dims where
    ty: "ty = CoreTy_Array elemTy dims"
    and match: "sizes_match_dims sizes dims" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    by blast
  note R = CV_Array.prems(1)[unfolded ty]
  note T = CV_Array.prems(2)[unfolded ty]
  \<comment> \<open>Typing fixes the flag, which is what is_allocated reads.\<close>
  have al: "al = allocatable_dims dims" by (rule value_has_type_array_flag[OF T])
  have et: "\<And>idx w. fmlookup elems idx = Some w \<Longrightarrow> value_has_type env w elemTy"
    using T by simp
  have nounk: "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" and ec: "is_complete_type elemTy"
    using CV_Array.prems(3)[unfolded ty] by simp_all
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    \<comment> \<open>Fixed dimensions: the flag is False, so no element is allocated.\<close>
    have "\<not> allocatable_dims dims"
      using True by (auto simp: allocatable_dims_def dims_all_fixed_def list_all_iff list_ex_iff)
    hence "\<not> al" unfolding al .
    hence nex: "\<not> list_ex (\<lambda>idx. case fmlookup elems idx of Some w \<Rightarrow> is_allocated extAlloc w | None \<Rightarrow> False)
                    (all_indices sizes)"
      using CV_Array.prems(4) by simp
    have "\<And>idx w. fmlookup elems idx = Some w \<Longrightarrow>
            reach_blocks env enc mem elemTy w (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs) = {}"
    proof -
      fix idx w assume lk: "fmlookup elems idx = Some w"
      have "idx |\<in>| fmdom elems" using lk by (rule fmdomI)
      hence "idx \<in> set (all_indices sizes)" unfolding dom by (simp add: fset_of_list_elem)
      with nex lk have na: "\<not> is_allocated extAlloc w" by (auto simp: list_ex_iff)
      have r: "rep_val env enc hmap mem elemTy w
                 (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs)"
        by (rule rep_val_FixedArray_E(4)[OF R True lk])
      show "reach_blocks env enc mem elemTy w
              (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs) = {}"
        by (rule CV_Array.IH[OF fmran'I[OF lk] r et[OF lk] ec na])
    qed
    thus ?thesis unfolding ty using True by auto
  next
    case False
    from rep_val_Desc_E[OF R False] obtain p where
      D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
         "sizes_valid sizes" "sizes_count sizes < u64_max" "gsz env enc elemTy * sizes_count sizes < u64_max"
         "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
         "take (enc_ptr_size enc) bs = encode_ptr enc p"
      and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
      and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                         (gsz env enc elemTy * sizes_count sizes) data
                         \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                              rep_val env enc hmap mem elemTy v
                                (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) data))"
      by blast
    \<comment> \<open>A dimension that is not fixed and not unknown is allocatable: the flag is True.\<close>
    from False obtain d where d: "d \<in> set dims" "dim_category d \<noteq> DimCat_Fixed"
      by (auto simp: dims_all_fixed_def list_all_iff)
    from nounk d(1) have "d \<noteq> CoreDim_Unknown" by (auto simp: list_all_iff)
    with d(2) have "d = CoreDim_Allocatable" by (cases d) auto
    with d(1) have "allocatable_dims dims" by (auto simp: allocatable_dims_def list_ex_iff)
    hence "al" unfolding al .
    \<comment> \<open>Not allocated: a dimension has size zero, so there is no element and the data pointer is null.\<close>
    hence "\<not> list_all (\<lambda>s. s \<noteq> 0) sizes" using CV_Array.prems(4) by simp
    hence z: "0 \<in> set sizes" by (auto simp: list_all_iff)
    have "nat 0 \<in> nat ` set sizes" using z by (rule imageI)
    hence cnt: "sizes_count sizes = 0" by (simp add: sizes_count_def prod_list_zero_iff)
    have pn: "p = MP_Null" by (rule empty[OF cnt])
    have "decode_ptr enc (take (enc_ptr_size enc) bs) = Some MP_Null"
      unfolding D(8) pn by (rule decode_ptr_encode_ptr[OF assms(1)])
    thus ?thesis unfolding ty using False by simp
  qed
qed simp_all

end
