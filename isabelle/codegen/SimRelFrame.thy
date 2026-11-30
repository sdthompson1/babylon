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

section \<open>Interface: the relation in a later state\<close>

lemma frame_rel_stack [simp]: "frame_rel cg fm st (ms \<lparr> MS_Stack := stk \<rparr>) = frame_rel cg fm st ms"
  sorry

(* The relation reads the MiniC state only in its footprint. *)
lemma frame_rel_keeps:
  assumes "frame_rel cg fm st ms" and "keeps (FM_Foot fm) ms ms'"
    and "MS_World ms' = MS_World ms" and "mem_wf (MS_Mem ms')"
    and "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')"
  shows "frame_rel cg fm st ms'"
  sorry

(* So it survives the statements of a term, also those of a nested scope
   that writes a temporary of the enclosing term (mextw). *)
lemma frame_rel_mextw:
  assumes "frame_rel cg fm st ms" and "mextw n ms ms'" and "FM_Foot fm \<subseteq> {..<n}"
  shows "frame_rel cg fm st ms'"
  sorry

lemma frame_rel_mext:
  assumes "frame_rel cg fm st ms" and "mext ms ms'"
  shows "frame_rel cg fm st ms'"
  sorry

lemma fr_foot_below: "frame_rel cg fm st ms \<Longrightarrow> FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}"
  using fr_foot unfolding foot_ok_def by blast

(* The footprint may grow, by blocks that exist. *)
lemma frame_rel_foot:
  assumes "frame_rel cg fm st ms" and "FM_Foot fm \<subseteq> F" and "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
  shows "frame_rel cg (fm \<lparr> FM_Foot := F \<rparr>) st ms"
  sorry

lemma rep_at_foot_mono:
  "FM_Foot fm \<subseteq> FM_Foot fm' \<Longrightarrow>
   (\<forall>loc. rep_at fm tyargs ms rep loc \<longrightarrow> rep_at fm' tyargs ms rep loc)
   \<and> (\<forall>loc. ll_at fm tyargs ms ll loc \<longrightarrow> ll_at fm' tyargs ms ll loc)"
  sorry


end

end
