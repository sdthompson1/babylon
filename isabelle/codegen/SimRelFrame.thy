theory SimRelFrame
  imports SimRel
begin

(* ========================================================================== *)
(* The simulation proof: the interface of the per-frame relation              *)
(* (minic/DESIGN.md, section 12.3)                                            *)
(* ========================================================================== *)

(* The second half of the interface of frame_rel (SimRel.thy has the
   relation and the lemmas about results and sizes): the relation in a
   later MiniC state, the variables, the state of a Let, and what type
   soundness gives. The cases of the simulation are proved from these
   lemmas and not by unfolding frame_rel. *)

section \<open>The frame of ownership and of a cell\<close>

(* The two conjuncts of val_owned for a list of components and for the
   elements of an array depend on the components' functions only. *)
lemma owned_list_cong:
  assumes "\<And>x. x \<in> set zs \<Longrightarrow> f' x = f x" and "\<And>x. x \<in> set zs \<Longrightarrow> g' x = g x"
  shows "((\<forall>i j. i < length zs \<longrightarrow> j < length zs \<longrightarrow> i \<noteq> j \<longrightarrow> f' (zs ! i) \<inter> f' (zs ! j) = {}) \<and> (\<forall>x \<in> set zs. g' x))
       = ((\<forall>i j. i < length zs \<longrightarrow> j < length zs \<longrightarrow> i \<noteq> j \<longrightarrow> f (zs ! i) \<inter> f (zs ! j) = {}) \<and> (\<forall>x \<in> set zs. g x))"
proof -
  have "f' (zs ! i) = f (zs ! i)" if "i < length zs" for i using assms(1) that by simp
  thus ?thesis using assms(2) by simp
qed

(* val_owned depends on the memory only through the reachable blocks (as
   rep_val and reach_blocks do: rep_val_frame, reach_blocks_agree). *)
lemma val_owned_agree:
  assumes "blocks_agree mem mem' (reach_blocks env enc mem ty v bs)"
  shows "val_owned env enc mem' ty v bs = val_owned env enc mem ty v bs"
  using assms
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  show ?case
  proof (cases ty)
    case (CoreTy_Record ftys)
    have sub: "reach_blocks env enc mem fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs)
               \<subseteq> reach_blocks env enc mem ty (CV_Record fvs) bs"
      if "((n1, v), (n2, fty)) \<in> set (zip fvs ftys)" for n1 v n2 fty
      unfolding CoreTy_Record by (rule reach_blocks_Record_fld[OF that])
    have fr: "fld_reach env enc mem' ftys bs x = fld_reach env enc mem ftys bs x" if x: "x \<in> set (zip fvs ftys)" for x
    proof -
      obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (cases x) auto
      show ?thesis unfolding xe fld_reach_def prod.case
        by (rule reach_blocks_agree[OF blocks_agree_subset[OF CV_Record.prems sub[OF x[unfolded xe]]]])
    qed
    have vo: "(case x of ((n1, v), (n2, fty)) \<Rightarrow>
                 val_owned env enc mem' fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs))
            = (case x of ((n1, v), (n2, fty)) \<Rightarrow>
                 val_owned env enc mem fty v (slice (field_offset env (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz env enc fty) bs))"
      if x: "x \<in> set (zip fvs ftys)" for x
    proof -
      obtain n1 v n2 fty where xe: "x = ((n1, v), (n2, fty))" by (cases x) auto
      have in_fvs: "(n1, v) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
      show ?thesis unfolding xe prod.case
        by (rule CV_Record.IH[OF in_fvs snds_pair blocks_agree_subset[OF CV_Record.prems sub[OF x[unfolded xe]]]])
    qed
    show ?thesis unfolding CoreTy_Record val_owned.simps(1) CoreType.case
      by (rule owned_list_cong[OF fr vo])
  qed simp_all
next
  case (CV_Variant ctor payload)
  show ?case
  proof (cases ty)
    case (CoreTy_Datatype dt args)
    show ?thesis
    proof (cases "fmlookup (TE_DataCtors env) ctor")
      case None
      then show ?thesis unfolding CoreTy_Datatype by simp
    next
      case (Some x)
      then obtain dt2 tyvars payloadTy where lk: "fmlookup (TE_DataCtors env) ctor = Some (dt2, tyvars, payloadTy)"
        by (cases x) auto
      show ?thesis unfolding CoreTy_Datatype
        using CV_Variant.IH[of "apply_subst (fmap_of_list (zip tyvars args)) payloadTy"]
              CV_Variant.prems unfolding CoreTy_Datatype by (simp add: lk)
    qed
  qed simp_all
next
  case (CV_Array al sizes elems)
  show ?case
  proof (cases ty)
    case (CoreTy_Array elemTy dims)
    let ?esz = "gsz env enc elemTy"
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case True
      have sub: "reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
                 \<subseteq> reach_blocks env enc mem ty (CV_Array al sizes elems) bs"
        if "fmlookup elems idx = Some v" for idx v
        unfolding CoreTy_Array by (rule reach_blocks_FixedArray_elem[OF True that])
      have rb: "reach_blocks env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
                = reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
        if "fmlookup elems idx = Some v" for idx v
        by (rule reach_blocks_agree[OF blocks_agree_subset[OF CV_Array.prems sub[OF that]]])
      have vo: "val_owned env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)
                = val_owned env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
        if "fmlookup elems idx = Some v" for idx v
        by (rule CV_Array.IH[OF fmran'I[OF that] blocks_agree_subset[OF CV_Array.prems sub[OF that]]])
      show ?thesis unfolding CoreTy_Array using True by (simp add: rb vo)
    next
      case False
      show ?thesis
      proof (cases "decode_ptr enc (take (enc_ptr_size enc) bs)")
        case None
        then show ?thesis unfolding CoreTy_Array using False by simp
      next
        case dec: (Some p)
        show ?thesis
        proof (cases p)
          case MP_Null
          then show ?thesis unfolding CoreTy_Array using False dec by simp
        next
          case (MP_Addr blk off)
          have blk_in: "blk \<in> reach_blocks env enc mem ty (CV_Array al sizes elems) bs"
            unfolding CoreTy_Array using False dec MP_Addr by simp
          have rd: "mem_read mem' (MP_Addr blk off) n = mem_read mem (MP_Addr blk off) n" for n
            by (rule blocks_agree_read[OF CV_Array.prems blk_in])
          show ?thesis
          proof (cases "mem_read mem (MP_Addr blk off) (?esz * sizes_count sizes)")
            case None
            then show ?thesis unfolding CoreTy_Array using False dec MP_Addr rd by simp
          next
            case (Some data)
            have sub: "reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                       \<subseteq> reach_blocks env enc mem ty (CV_Array al sizes elems) bs"
              if "fmlookup elems idx = Some v" for idx v
              unfolding CoreTy_Array using False dec MP_Addr Some that by auto
            have rb: "reach_blocks env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                      = reach_blocks env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
              if "fmlookup elems idx = Some v" for idx v
              by (rule reach_blocks_agree[OF blocks_agree_subset[OF CV_Array.prems sub[OF that]]])
            have vo: "val_owned env enc mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)
                      = val_owned env enc mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
              if "fmlookup elems idx = Some v" for idx v
              by (rule CV_Array.IH[OF fmran'I[OF that] blocks_agree_subset[OF CV_Array.prems sub[OF that]]])
            show ?thesis unfolding CoreTy_Array using False dec MP_Addr Some rd by (simp add: rb vo)
          qed
        qed
      qed
    qed
  qed simp_all
qed simp_all

(* A cell whose region and reachable blocks are in a set of blocks on which
   two memories agree is the same cell in both. *)
lemma cell_frame:
  assumes agree: "mem_agree F mem mem'" and r: "fst r \<in> F" and reach: "cell_reach env enc mem ty v r \<subseteq> F"
  shows cell_reach_frame: "cell_reach env enc mem' ty v r = cell_reach env enc mem ty v r"
    and cell_owned_frame: "cell_owned env enc mem' ty v r = cell_owned env enc mem ty v r"
    and cell_rep_frame: "valid_encoding enc \<Longrightarrow> cell_rep env enc hmap mem ty v r \<Longrightarrow> cell_rep env enc hmap mem' ty v r"
proof -
  have rb: "region_bytes env enc mem' ty r = region_bytes env enc mem ty r"
    unfolding region_bytes_def region_ptr_def by (rule mem_read_agree[OF agree r])
  have ag: "blocks_agree mem mem' (reach_blocks env enc mem ty v bs)"
    if "region_bytes env enc mem ty r = Some bs" for bs
  proof -
    from reach that have "reach_blocks env enc mem ty v bs \<subseteq> F" by (simp add: cell_reach_def)
    with agree show ?thesis unfolding blocks_agree_def mem_agree_def by blast
  qed
  show "cell_reach env enc mem' ty v r = cell_reach env enc mem ty v r"
  proof (cases "region_bytes env enc mem ty r")
    case None
    thus ?thesis unfolding cell_reach_def rb by simp
  next
    case (Some bs)
    thus ?thesis unfolding cell_reach_def rb using reach_blocks_agree[OF ag[OF Some]] by simp
  qed
  show "cell_owned env enc mem' ty v r = cell_owned env enc mem ty v r"
  proof (cases "region_bytes env enc mem ty r")
    case None
    thus ?thesis unfolding cell_owned_def rb by simp
  next
    case (Some bs)
    thus ?thesis unfolding cell_owned_def rb
      using reach_blocks_agree[OF ag[OF Some]] val_owned_agree[OF ag[OF Some]] by simp
  qed
  show "cell_rep env enc hmap mem' ty v r" if venc: "valid_encoding enc" and cr: "cell_rep env enc hmap mem ty v r"
  proof -
    from cr obtain bs where b: "region_bytes env enc mem ty r = Some bs" and rp: "rep_val env enc hmap mem ty v bs"
      unfolding cell_rep_def by blast
    from rep_val_frame[OF venc rp ag[OF b]] b show ?thesis unfolding cell_rep_def rb by blast
  qed
qed


context codegen_sim
begin

section \<open>Helpers: the parts of the relation in another state or footprint\<close>

(* foot_ok, clause by clause. *)
lemma foot_okD:
  assumes "foot_ok fm st ms"
  shows foot_ok_below: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and foot_ok_cell: "\<And>a. a < length (IS_Store st) \<Longrightarrow> FM_Alias fm a = None \<Longrightarrow> fst (FM_Regions fm ! a) \<in> FM_Foot fm"
    and foot_ok_cell_reach: "\<And>a. a < length (IS_Store st) \<Longrightarrow> FM_Alias fm a = None \<Longrightarrow>
          cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm"
    and foot_ok_global: "\<And>g v ty. fmlookup (IS_Globals st) g = Some v \<Longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty
          \<Longrightarrow> fst (FM_GRegion fm g) \<in> FM_Foot fm"
    and foot_ok_global_reach: "\<And>g v ty. fmlookup (IS_Globals st) g = Some v \<Longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty
          \<Longrightarrow> cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
  using assms unfolding foot_ok_def by blast+

(* A representation denotes the same location in another state and under
   another frame map when the variables are kept and what it reads through
   the footprint (the pointer and index variables, the place of the path)
   carries over. The two instances: a later state that keeps the footprint
   (rep_at_keeps), and a larger footprint (rep_at_foot_mono). *)
lemma rep_at_transfer:
  fixes ms ms' :: "'w MState"
  assumes vh: "\<And>n cty mv. var_holds (FM_Foot fm) ms n cty mv \<Longrightarrow> var_holds (FM_Foot fm') ms' n cty mv"
    and po: "\<And>ty q0 path q. place_of (FM_Foot fm) genv enc (MS_Mem ms) ty q0 path q
                \<Longrightarrow> place_of (FM_Foot fm') genv enc (MS_Mem ms') ty q0 path q"
    and vl: "vars_le ms ms'"
  shows "rep_at fm tyargs ms rep loc \<Longrightarrow> rep_at fm' tyargs ms' rep loc"
    and "ll_at fm tyargs ms ll loc \<Longrightarrow> ll_at fm' tyargs ms' ll loc"
proof (induction rep and ll arbitrary: loc and loc)
  case (VR_Scalar n cty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from VR_Scalar.prems obtain b where p: "path = []" and sc: "scalar_ty ty = Some cty"
    and lk: "MiniCSemantics.lookup_var ms n = Some (MVar_Scalar cty b)" and r: "r = (b, 0)"
    unfolding loc by auto
  have lk': "MiniCSemantics.lookup_var ms' n = Some (MVar_Scalar cty b)"
    using vl lk unfolding vars_le_def by blast
  show ?case unfolding loc using p sc lk' r by simp
next
  case (VR_Buf n)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from VR_Buf.prems obtain b where p: "path = []"
    and lk: "MiniCSemantics.lookup_var ms n = Some (MVar_Buf b)" and r: "r = (b, 0)"
    unfolding loc by auto
  have lk': "MiniCSemantics.lookup_var ms' n = Some (MVar_Buf b)"
    using vl lk unfolding vars_le_def by blast
  show ?case unfolding loc using p lk' r by simp
next
  case (VR_Ptr n)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from VR_Ptr.prems obtain q where h: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)"
    and pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty (region_ptr r) path q"
    unfolding loc by auto
  show ?case unfolding loc using vh[OF h] po[OF pl] by auto
next
  case (VR_Lazy ll)
  from VR_Lazy.prems have "ll_at fm tyargs ms ll loc" by simp
  from VR_Lazy.IH[OF this] show ?case by simp
next
  case (LL_Base rep sty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from LL_Base.prems have nl: "\<forall>ll. rep \<noteq> VR_Lazy ll" and ra: "rep_at fm tyargs ms rep (r, ty, path)"
    and nk: "node_ok tyargs sty ty path"
    unfolding loc by simp_all
  show ?case unfolding loc using nl LL_Base.IH[OF ra] nk by simp
next
  case (LL_Field ll f sty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from LL_Field.prems obtain path1 where p: "path = path1 @ [LVPath_RecordProj f]"
    and la: "ll_at fm tyargs ms ll (r, ty, path1)" and nk: "node_ok tyargs sty ty path"
    unfolding loc by auto
  show ?case unfolding loc using p LL_Field.IH[OF la] nk by auto
next
  case (LL_Payload ll c sty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from LL_Payload.prems obtain path1 where p: "path = path1 @ [LVPath_VariantProj c]"
    and la: "ll_at fm tyargs ms ll (r, ty, path1)" and nk: "node_ok tyargs sty ty path"
    unfolding loc by auto
  show ?case unfolding loc using p LL_Payload.IH[OF la] nk by auto
next
  case (LL_Index ll vs sty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from LL_Index.prems obtain path1 idx where p: "path = path1 @ [LVPath_ArrayProj idx]"
    and la: "ll_at fm tyargs ms ll (r, ty, path1)"
    and ix: "list_all2 (\<lambda>x i. var_holds (FM_Foot fm) ms x CTy_U64 (MV_U64 i)) vs idx"
    and nk: "node_ok tyargs sty ty path" and bt: "\<exists>dims. ll_type ll = CoreTy_Array sty dims"
    unfolding loc by auto
  have ix': "list_all2 (\<lambda>x i. var_holds (FM_Foot fm') ms' x CTy_U64 (MV_U64 i)) vs idx"
    by (rule list_all2_mono[OF ix]) (rule vh)
  show ?case unfolding loc using p LL_Index.IH[OF la] ix' nk bt by auto
next
  case (LL_Cast ll sty)
  obtain r ty path where loc: "loc = (r, ty, path)" by (rule prod_cases3)
  from LL_Cast.prems obtain path1 ety dims where p: "path = path1 @ [LVPath_ArrayCast dims]"
    and sty: "sty = CoreTy_Array ety dims"
    and la: "ll_at fm tyargs ms ll (r, ty, path1)" and nk: "node_ok tyargs sty ty path"
    and bt: "\<exists>dimsF. ll_type ll = CoreTy_Array ety dimsF"
    unfolding loc by auto
  show ?case unfolding loc using p sty LL_Cast.IH[OF la] nk bt by auto
qed

(* A representation in a later state that keeps the footprint. *)
lemma rep_at_keeps:
  assumes ra: "rep_at fm tyargs ms rep loc" and k: "keeps (FM_Foot fm) ms ms'"
  shows "rep_at fm tyargs ms' rep loc"
proof (rule rep_at_transfer(1)[OF _ _ _ ra])
  show "var_holds (FM_Foot fm) ms' n cty mv" if "var_holds (FM_Foot fm) ms n cty mv" for n cty mv
    by (rule var_holds_keeps[OF that k])
  show "place_of (FM_Foot fm) genv enc (MS_Mem ms') ty q0 path q"
    if "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty q0 path q" for ty q0 path q
    by (rule place_of_agree[OF keeps_agree[OF k] that])
  show "vars_le ms ms'" using k unfolding keeps_def by blast
qed

(* A representation under a larger footprint. *)
lemma rep_at_foot_mono:
  "FM_Foot fm \<subseteq> FM_Foot fm' \<Longrightarrow>
   (\<forall>loc. rep_at fm tyargs ms rep loc \<longrightarrow> rep_at fm' tyargs ms rep loc)
   \<and> (\<forall>loc. ll_at fm tyargs ms ll loc \<longrightarrow> ll_at fm' tyargs ms ll loc)"
proof -
  assume sub: "FM_Foot fm \<subseteq> FM_Foot fm'"
  have vh: "var_holds (FM_Foot fm') ms n cty mv" if "var_holds (FM_Foot fm) ms n cty mv" for n cty mv
    by (rule var_holds_mono[OF that sub])
  have po: "place_of (FM_Foot fm') genv enc (MS_Mem ms) ty q0 path q"
    if "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty q0 path q" for ty q0 path q
    by (rule place_of_mono[OF that sub])
  have 1: "rep_at fm' tyargs ms rep loc" if "rep_at fm tyargs ms rep loc" for loc
    by (rule rep_at_transfer(1)[OF vh po vars_le_refl that])
  have 2: "ll_at fm' tyargs ms ll loc" if "ll_at fm tyargs ms ll loc" for loc
    by (rule rep_at_transfer(2)[OF vh po vars_le_refl that])
  from 1 2 show ?thesis by blast
qed

lemma cell_loc_foot [simp]: "cell_loc (fm \<lparr> FM_Foot := F \<rparr>) a path = cell_loc fm a path"
  by (simp add: cell_loc_def split: option.splits)

lemma loc_root_foot [simp]: "loc_root (fm \<lparr> FM_Foot := F \<rparr>) loc = loc_root fm loc"
  by (cases loc) simp_all

(* The parts of heap_ok and of mut_owned. *)
lemma heap_okD:
  assumes "heap_ok fm st ms"
  shows heap_ok_below: "FM_Heap fm \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and heap_ok_bound: "\<And>a. a < length (IS_Store st) \<Longrightarrow> FM_Bound fm ! a \<le> MM_Next (MS_Mem ms)"
    and heap_ok_cell: "\<And>a. a < length (IS_Store st) \<Longrightarrow> FM_Alias fm a = None \<Longrightarrow>
          cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
          \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a}"
    and heap_ok_global: "\<And>g v ty. fmlookup (IS_Globals st) g = Some v \<Longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty
          \<Longrightarrow> fst (FM_GRegion fm g) < FM_Base fm"
    and heap_ok_global_reach: "\<And>g v ty. fmlookup (IS_Globals st) g = Some v \<Longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty
          \<Longrightarrow> cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g) \<subseteq> {..<FM_Base fm}"
  using assms unfolding heap_ok_def by blast+

lemma mut_ownedD:
  assumes "mut_owned fm st ms" and "a \<in> FM_Mut fm"
  shows mut_len: "a < length (IS_Store st)" and mut_plain: "FM_Alias fm a = None"
    and mut_complete: "is_complete_type (FM_Typing fm ! a)"
    and mut_cell_owned: "cell_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
    and mut_heap: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<subseteq> FM_Heap fm"
  using assms unfolding mut_owned_def by blast+


section \<open>Interface: the relation in a later state\<close>

(* The relation reads the MiniC state only in its footprint. *)
lemma frame_rel_keeps:
  assumes fr: "frame_rel cg fm st ms" and k: "keeps (FM_Foot fm) ms ms'"
    and w: "MS_World ms' = MS_World ms" and wf: "mem_wf (MS_Mem ms')"
    and nx: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')"
    and gl: "MS_Globals ms' = MS_Globals ms"
  shows "frame_rel cg fm st ms'"
proof -
  note ag = keeps_agree[OF k]
  note foot = fr_foot[OF fr]
  note cin = foot_ok_cell[OF foot] and creach = foot_ok_cell_reach[OF foot]
  note gin = foot_ok_global[OF foot] and greach = foot_ok_global_reach[OF foot]
  (* A cell is the same cell in the later memory. *)
  have creach': "cell_reach genv enc (MS_Mem ms') (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
                 = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
    if "a < length (IS_Store st)" and "FM_Alias fm a = None" for a
    by (rule cell_reach_frame[OF ag cin[OF that] creach[OF that]])
  have cowned': "cell_owned genv enc (MS_Mem ms') (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
                 = cell_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
    if "a < length (IS_Store st)" and "FM_Alias fm a = None" for a
    by (rule cell_owned_frame[OF ag cin[OF that] creach[OF that]])
  have greach': "cell_reach genv enc (MS_Mem ms') ty v (FM_GRegion fm g)
                 = cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g)"
    if "fmlookup (IS_Globals st) g = Some v" and "fmlookup (TE_GlobalVars genv) g = Some ty" for g v ty
    by (rule cell_reach_frame[OF ag gin[OF that] greach[OF that]])
  (* The store and the globals. *)
  note sr = fr_cells[OF fr]
  have store': "cells_rep fm st ms'"
    unfolding cells_rep_def
  proof (intro conjI allI impI)
    show "length (FM_Regions fm) = length (IS_Store st)" and "length (FM_Typing fm) = length (IS_Store st)"
      and "length (FM_Bound fm) = length (IS_Store st)"
      using sr unfolding cells_rep_def by blast+
  next
    fix i assume i: "i < length (IS_Store st)" and al: "FM_Alias fm i = None"
    note cr = cells_rep_cell[OF sr i al]
    show "cell_rep genv enc hmap (MS_Mem ms') (FM_Typing fm ! i) (IS_Store st ! i) (FM_Regions fm ! i)"
      by (rule cell_rep_frame[OF ag cin[OF i al] creach[OF i al] venc cr])
  qed
  have globals': "globals_rep genv enc hmap (MS_Mem ms') (IS_Globals st) (FM_GRegion fm)"
    unfolding globals_rep_def
  proof (intro allI impI)
    fix g v assume lk: "fmlookup (IS_Globals st) g = Some v"
    from fr_globals[OF fr] lk obtain ty where ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and cr: "cell_rep genv enc hmap (MS_Mem ms) ty v (FM_GRegion fm g)"
      unfolding globals_rep_def by blast
    have "cell_rep genv enc hmap (MS_Mem ms') ty v (FM_GRegion fm g)"
      by (rule cell_rep_frame[OF ag gin[OF lk ty] greach[OF lk ty] venc cr])
    with ty show "\<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty
                      \<and> cell_rep genv enc hmap (MS_Mem ms') ty v (FM_GRegion fm g)" by blast
  qed
  (* The footprint. *)
  have foot': "foot_ok fm st ms'"
    unfolding foot_ok_def
  proof (intro conjI allI impI)
    show "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms')}" using foot_ok_below[OF foot] nx by auto
  next
    fix a assume a: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    show "fst (FM_Regions fm ! a) \<in> FM_Foot fm" by (rule cin[OF a al])
    show "cell_reach genv enc (MS_Mem ms') (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fm"
      unfolding creach'[OF a al] by (rule creach[OF a al])
  next
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" "fmlookup (TE_GlobalVars genv) g = Some ty"
    show "fst (FM_GRegion fm g) \<in> FM_Foot fm" by (rule gin[OF g])
    show "cell_reach genv enc (MS_Mem ms') ty v (FM_GRegion fm g) \<subseteq> FM_Foot fm"
      unfolding greach'[OF g] by (rule greach[OF g])
  qed
  (* Ownership. *)
  note mo = fr_owned[OF fr]
  have mlen: "a < length (IS_Store st)" and mal: "FM_Alias fm a = None" if "a \<in> FM_Mut fm" for a
    using mo that unfolding mut_owned_def by blast+
  have owned': "mut_owned fm st ms'"
    using mo unfolding mut_owned_def by (simp add: creach'[OF mlen mal] cowned'[OF mlen mal])
  (* The heap blocks and the bounds. *)
  note hp = fr_heap[OF fr]
  have heap': "heap_ok fm st ms'"
    unfolding heap_ok_def
  proof (intro conjI allI impI)
    show "FM_Heap fm \<subseteq> {..<MM_Next (MS_Mem ms')}" using heap_ok_below[OF hp] nx by auto
  next
    fix a assume a: "a < length (IS_Store st)"
    show "FM_Bound fm ! a \<le> MM_Next (MS_Mem ms')" using heap_ok_bound[OF hp a] nx by simp
  next
    fix a assume a: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
    show "cell_reach genv enc (MS_Mem ms') (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
          \<subseteq> FM_Heap fm \<union> {..<FM_Bound fm ! a}"
      unfolding creach'[OF a al] by (rule heap_ok_cell[OF hp a al])
  next
    fix g v ty assume g: "fmlookup (IS_Globals st) g = Some v" "fmlookup (TE_GlobalVars genv) g = Some ty"
    show "fst (FM_GRegion fm g) < FM_Base fm" by (rule heap_ok_global[OF hp g])
    show "cell_reach genv enc (MS_Mem ms') ty v (FM_GRegion fm g) \<subseteq> {..<FM_Base fm}"
      unfolding greach'[OF g] by (rule heap_ok_global_reach[OF hp g])
  qed
  (* The variables and the size parameters. *)
  have vars': "vars_rel cg fm st ms'"
    unfolding vars_rel_def
  proof (intro allI impI)
    fix x rep assume lk: "fmlookup (CG_Vars cg) x = Some rep"
    from fr_vars[OF fr] lk
    have A: "\<exists>loc. var_loc st x = Some loc \<and> rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)"
      and B: "\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep"
      unfolding vars_rel_def by blast+
    from A obtain loc where vl: "var_loc st x = Some loc"
      and ra: "rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)" by blast
    show "(\<exists>loc. var_loc st x = Some loc \<and> rep_at fm (IS_TyArgs st) ms' rep (loc_root fm loc))
          \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep)"
      using vl rep_at_keeps[OF ra k] B by blast
  qed
  have sizes': "sizes_rel cg fm st ms'"
    unfolding sizes_rel_def
  proof (intro allI impI)
    fix T assume T: "T |\<in>| TE_TypeVars (CG_TyEnv cg)"
    from fr_sizes[OF fr] T
    have h: "var_holds (FM_Foot fm) ms (size_param T) CTy_U64 (MV_U64 (int (asz st T)))"
      and b: "asz st T \<le> fun_bound P m (FM_Fun fm) T"
      unfolding sizes_rel_def by blast+
    show "var_holds (FM_Foot fm) ms' (size_param T) CTy_U64 (MV_U64 (int (asz st T)))
          \<and> asz st T \<le> fun_bound P m (FM_Fun fm) T"
      using var_holds_keeps[OF h k] b by blast
  qed
  have world': "IS_World st = MS_World ms'" using fr_world[OF fr] w by simp
  show ?thesis
    unfolding frame_rel_def
    using fr_wf[OF fr] fr_tables[OF fr] fr_notghost_fun[OF fr] fr_matches[OF fr] fr_mode[OF fr]
      fr_tyargs_complete[OF fr] fr_tyargs_math_free[OF fr] world' wf store' globals' foot' owned'
      vars' sizes' fr_ret[OF fr] heap' fr_alias[OF fr] fr_funs[OF fr] gvars_ok_cong[OF fr_gvars[OF fr] gl refl]
      fr_heap_foot[OF fr]
    by - (intro conjI; assumption)
qed

(* It does not read the stack list. *)
lemma frame_rel_stack [simp]: "frame_rel cg fm st (ms \<lparr> MS_Stack := stk \<rparr>) = frame_rel cg fm st ms"
proof
  assume fr: "frame_rel cg fm st (ms \<lparr> MS_Stack := stk \<rparr>)"
  show "frame_rel cg fm st ms"
    by (rule frame_rel_keeps[OF fr]) (use fr_mem_wf[OF fr] in simp_all)
next
  assume fr: "frame_rel cg fm st ms"
  show "frame_rel cg fm st (ms \<lparr> MS_Stack := stk \<rparr>)"
    by (rule frame_rel_keeps[OF fr]) (use fr_mem_wf[OF fr] in simp_all)
qed

lemma fr_foot_below: "frame_rel cg fm st ms \<Longrightarrow> FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}"
  using fr_foot unfolding foot_ok_def by blast

(* So it survives the statements of a term, also those of a nested scope
   that writes a temporary of the enclosing term (mextw). *)
lemma frame_rel_mextw:
  assumes fr: "frame_rel cg fm st ms" and mx: "mextw n ms ms'" and sub: "FM_Foot fm \<subseteq> {..<n}"
  shows "frame_rel cg fm st ms'"
  by (rule frame_rel_keeps[OF fr mextw_keeps[OF mx sub] mextw_world[OF mx]
        mextw_wf[OF mx fr_mem_wf[OF fr]] mextw_next[OF mx] mextw_globals[OF mx]])

lemma frame_rel_mext:
  assumes "frame_rel cg fm st ms" and "mext ms ms'"
  shows "frame_rel cg fm st ms'"
  by (rule frame_rel_mextw[OF assms fr_foot_below[OF assms(1)]])

(* The footprint may grow, by blocks that exist. *)
lemma frame_rel_foot:
  assumes fr: "frame_rel cg fm st ms" and sub: "FM_Foot fm \<subseteq> F" and below: "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
  shows "frame_rel cg (fm \<lparr> FM_Foot := F \<rparr>) st ms"
proof -
  let ?fm = "fm \<lparr> FM_Foot := F \<rparr>"
  note foot = fr_foot[OF fr]
  have sub': "FM_Foot fm \<subseteq> FM_Foot ?fm" using sub by simp
  have foot': "foot_ok ?fm st ms"
  proof -
    have c1: "fst (FM_Regions fm ! a) \<in> F"
      and c2: "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<subseteq> F"
      if "a < length (IS_Store st)" and "FM_Alias fm a = None" for a
      using foot_ok_cell[OF foot that] foot_ok_cell_reach[OF foot that] sub by blast+
    have g1: "fst (FM_GRegion fm g) \<in> F"
      and g2: "cell_reach genv enc (MS_Mem ms) ty v (FM_GRegion fm g) \<subseteq> F"
      if "fmlookup (IS_Globals st) g = Some v" and "fmlookup (TE_GlobalVars genv) g = Some ty" for g v ty
      using foot_ok_global[OF foot that] foot_ok_global_reach[OF foot that] sub by blast+
    show ?thesis unfolding foot_ok_def using below c1 c2 g1 g2 by simp
  qed
  have owned': "mut_owned ?fm st ms"
    using fr_owned[OF fr] unfolding mut_owned_def by simp
  have vars': "vars_rel cg ?fm st ms"
    unfolding vars_rel_def
  proof (intro allI impI)
    fix x rep assume lk: "fmlookup (CG_Vars cg) x = Some rep"
    from fr_vars[OF fr] lk
    have A: "\<exists>loc. var_loc st x = Some loc \<and> rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)"
      and B: "\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep"
      unfolding vars_rel_def by blast+
    from A obtain loc where vl: "var_loc st x = Some loc"
      and ra: "rep_at fm (IS_TyArgs st) ms rep (loc_root fm loc)" by blast
    have ra': "rep_at ?fm (IS_TyArgs st) ms rep (loc_root ?fm loc)"
      unfolding loc_root_foot using rep_at_foot_mono[OF sub'] ra by blast
    show "(\<exists>loc. var_loc st x = Some loc \<and> rep_at ?fm (IS_TyArgs st) ms rep (loc_root ?fm loc))
          \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv cg) x = Some sty \<longrightarrow> rep_kind_ok sty rep)"
      using vl ra' B by blast
  qed
  have sizes': "sizes_rel cg ?fm st ms"
    unfolding sizes_rel_def
  proof (intro allI impI)
    fix T assume T: "T |\<in>| TE_TypeVars (CG_TyEnv cg)"
    from fr_sizes[OF fr] T
    have h: "var_holds (FM_Foot fm) ms (size_param T) CTy_U64 (MV_U64 (int (asz st T)))"
      and b: "asz st T \<le> fun_bound P m (FM_Fun fm) T"
      unfolding sizes_rel_def by blast+
    show "var_holds (FM_Foot ?fm) ms (size_param T) CTy_U64 (MV_U64 (int (asz st T)))
          \<and> asz st T \<le> fun_bound P m (FM_Fun ?fm) T"
      using var_holds_mono[OF h sub] b by simp
  qed
  have matches': "state_matches_env st (CG_TyEnv cg) (FM_Typing ?fm)" using fr_matches[OF fr] by simp
  have store': "cells_rep ?fm st ms"
    using fr_cells[OF fr] unfolding cells_rep_def by simp
  have heap': "heap_ok ?fm st ms"
    using fr_heap[OF fr] unfolding heap_ok_def by simp
  have alias': "alias_ok ?fm st"
    using fr_alias[OF fr] unfolding alias_ok_def by simp
  have globals': "globals_rep genv enc hmap (MS_Mem ms) (IS_Globals st) (FM_GRegion ?fm)"
    using fr_globals[OF fr] by simp
  have gvars': "gvars_ok ?fm ms" by (rule gvars_ok_cong[OF fr_gvars[OF fr]]) simp_all
  have hf': "FM_Heap ?fm \<subseteq> FM_Foot ?fm" using fr_heap_foot[OF fr] sub by auto
  show ?thesis
    unfolding frame_rel_def
    using fr_wf[OF fr] fr_tables[OF fr] fr_notghost_fun[OF fr] matches' fr_mode[OF fr]
      fr_tyargs_complete[OF fr] fr_tyargs_math_free[OF fr] fr_world[OF fr] fr_mem_wf[OF fr]
      store' globals' foot' owned' vars' sizes' fr_ret[OF fr] heap' alias' fr_funs[OF fr] gvars' hf'
    by - (intro conjI; assumption)
qed


end

end
