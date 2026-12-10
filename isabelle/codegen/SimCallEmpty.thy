theory SimCallEmpty
  imports SimCallArgWalk
begin

(* ========================================================================== *)
(* Stage 6c: where a place of no bytes is (minic/DESIGN.md, section 12)       *)
(*                                                                            *)
(* A place of an empty fixed array type has no bytes, and its piece has no    *)
(* range (wr_range), so the geometry of pieces says nothing of where it is.   *)
(* What the entry of a callee needs of such a place is its block: it must be  *)
(* in no block that the callee may change in any way. This theory has the     *)
(* three facts that give it:                                                  *)
(*  - no pointer variable of a frame points into a block that the frame may   *)
(*    free (from the stability clause of the invariant: a state in which the  *)
(*    block is freed is one that the frame clause allows);                    *)
(*  - where a walk ends that ends at an empty array type or at a descriptor   *)
(*    type: in a new block, or at the place of the path without its last      *)
(*    casts;                                                                  *)
(*  - the place of a component is in no block that a component of the same    *)
(*    node reaches.                                                           *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>No pointer variable points into a block that the frame may free\<close>

lemma mem_read_live:
  assumes "mem_read mem q n = Some bs"
  shows "\<exists>b off dt. q = MP_Addr b off \<and> fmlookup (MM_Blocks mem) b = Some dt"
  using assms unfolding mem_read_def by (auto split: MPtr.splits option.splits if_splits)

(* An anchored place is in a live block of the later memory, at every type. *)
lemma anchored_live:
  assumes an: "anchored F mem0 mem ty q"
  shows "\<exists>b off dt. q = MP_Addr b off \<and> fmlookup (MM_Blocks mem) b = Some dt"
proof -
  have "\<exists>bs. mem_read mem q (gsz genv enc ty) = Some bs"
  proof (cases "is_complete_type ty")
    case True
    from anchored_completeD(2)[OF an True] show ?thesis by blast
  next
    case False
    show ?thesis
    proof (cases "array_of_complete ty")
      case True
      show ?thesis by (rule anchored_descE[OF an False True]) blast
    next
      case nac: False
      show ?thesis by (rule anchored_frozenE[OF an False nac]) (erule frozenE, blast)
    qed
  qed
  then obtain bs where "mem_read mem q (gsz genv enc ty) = Some bs" by blast
  then show ?thesis by (rule mem_read_live)
qed

(* The frame clause allows a block of X to be freed. *)
lemma ext_frame_drop:
  fixes ms :: "'w MState"
  assumes bX: "b \<in> X"
  shows "ext_frame R X ms (ms \<lparr> MS_Mem := (MS_Mem ms) \<lparr> MM_Blocks := fmdrop b (MM_Blocks (MS_Mem ms)) \<rparr> \<rparr>)"
  unfolding ext_frame_def frame_kept_def vars_le_def mem_wf_def MiniCSemantics.lookup_var_def
  using bX by (auto split: option.splits)

(* A pointer that is anchored in every state that the frame clause allows is
   in no block that the frame may change in any way: the state in which the
   block is freed is such a state. *)
lemma stable_ptr_out:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes sta: "aux_stable cg fm st ms"
    and anc: "\<forall>ms' :: 'w MState. ptrs_rel cg fm st ms ms' \<longrightarrow> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty q"
  shows "\<not> ptr_in (frame_X fm st ms) q"
proof
  assume "ptr_in (frame_X fm st ms) q"
  then obtain b off where q: "q = MP_Addr b off" and bX: "b \<in> frame_X fm st ms" by (rule ptr_in_AddrE)
  let ?ms' = "ms \<lparr> MS_Mem := (MS_Mem ms) \<lparr> MM_Blocks := fmdrop b (MM_Blocks (MS_Mem ms)) \<rparr> \<rparr>"
  have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ?ms'"
    by (rule ext_frame_drop[OF bX])
  from sta[unfolded aux_stable_def, rule_format, OF ef] have ar: "aux_rel cg fm st ms ?ms'" .
  from anc[rule_format, OF ar_ptrs[OF ar]] have "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ?ms') ty q" .
  from anchored_live[OF this] q show False by auto
qed

(* So no pointer variable of the frame, and no pointer variable at the base
   of a lazy reference, points into a block of frame_X. (Clause 8 says this
   of a pointer at an incomplete type and of a pointer to a read-only
   location; this is the same at every type, from clause 5.) *)
lemma ptr_var_out:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes si: "stmt_inv cg fm st ms" and lk: "fmlookup (CG_Vars cg) x = Some (VR_Ptr n)"
    and vl: "var_loc st x = Some loc" and root: "loc_root fm loc = (r, ty0, path)"
    and tp: "type_at_path genv ty0 path = Some ty"
    and vh: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)"
  shows "\<not> ptr_in (frame_X fm st ms) q"
proof (rule stable_ptr_out[OF si_aux[OF si], where ty = ty], intro allI impI)
  fix ms' :: "'w MState" assume pr: "ptrs_rel cg fm st ms ms'"
  from pr_ptr[OF pr lk vl root tp] obtain q' where vh': "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q')"
    and an: "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty q'" by blast
  from var_holds_fun[OF vh vh'] have "q' = q" by simp
  with an show "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty q" by simp
qed

lemma lazy_base_out:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes si: "stmt_inv cg fm st ms" and lk: "fmlookup (CG_Vars cg) x = Some (VR_Lazy ll)"
    and lb: "ll_base ll = VR_Ptr n"
    and vh: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)"
  shows "\<not> ptr_in (frame_X fm st ms) q"
proof (rule stable_ptr_out[OF si_aux[OF si], where ty = "ity st (ll_base_ty ll)"], intro allI impI)
  fix ms' :: "'w MState" assume pr: "ptrs_rel cg fm st ms ms'"
  from pr_lazy[OF pr lk lb] obtain q' where vh': "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q')"
    and an: "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') (ity st (ll_base_ty ll)) q'" by blast
  from var_holds_fun[OF vh vh'] have "q' = q" by simp
  with an show "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') (ity st (ll_base_ty ll)) q" by simp
qed


section \<open>Where a walk ends that ends with casts\<close>

(* A walk that ends at an empty fixed array type or at a descriptor type. Its
   last casts keep the place, unless one of them makes a descriptor of a
   fixed array, which is in a new block: a cast between two fixed types and
   a cast between two descriptor types keep the place by definition, and a
   cast of a descriptor to a fixed type with no elements is taken by the
   place of the descriptor (step_place). A fixed type from which a cast leads
   to an empty fixed type is empty (the sizes of the value are those of
   both). So the walk ends in a new block, or at the place of the path
   without its last casts. *)
lemma cast_end:
  assumes rd0: "mem_read mem q0 (gsz genv enc tyb) = Some bs0" and rep0: "rep_val genv enc hmap mem tyb vb bs0"
  shows "place_ofT T G genv enc mem tyb q0 rest q \<Longrightarrow> type_at_path genv tyb rest = Some ty
         \<Longrightarrow> get_value_at_path vb rest = Inr v
         \<Longrightarrow> empty_array ty \<or> (\<exists>ety dims. ty = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)
         \<Longrightarrow> ptr_in T q
            \<or> (\<exists>c cs. rest = c @ cs \<and> (\<forall>s \<in> set cs. is_cast s)
                 \<and> place_ofT T G genv enc mem tyb q0 c q \<and> (c = [] \<or> \<not> is_cast (last c)))"
proof (induction rest arbitrary: q ty v rule: rev_induct)
  case Nil
  have "[] = ([] :: LValuePath list) @ [] \<and> (\<forall>s \<in> set ([] :: LValuePath list). is_cast s)
        \<and> place_ofT T G genv enc mem tyb q0 [] q
        \<and> (([] :: LValuePath list) = [] \<or> \<not> is_cast (last ([] :: LValuePath list)))"
    using Nil.prems(1) by simp
  then show ?case by blast
next
  case (snoc s xs)
  note pl = snoc.prems(1) and tp = snoc.prems(2) and gv = snoc.prems(3) and kd = snoc.prems(4)
  show ?case
  proof (cases "is_cast s")
    case False
    have "xs @ [s] = (xs @ [s]) @ [] \<and> (\<forall>x \<in> set ([] :: LValuePath list). is_cast x)
          \<and> place_ofT T G genv enc mem tyb q0 (xs @ [s]) q
          \<and> (xs @ [s] = [] \<or> \<not> is_cast (last (xs @ [s])))"
      using pl False by simp
    then show ?thesis by blast
  next
    case True
    then obtain dims' where s: "s = LVPath_ArrayCast dims'" by (auto simp: is_cast_iff)
    from pl[unfolded place_ofT_snoc] obtain q1 ty1 ty2 where pl1: "place_ofT T G genv enc mem tyb q0 xs q1"
      and tp1: "type_at_path genv tyb xs = Some ty1"
      and stp: "step_place G genv enc mem ty1 q1 s q" and vw: "view_step ty1 s \<longrightarrow> ptr_in T q"
      and tps: "type_at_path genv ty1 [s] = Some ty2" by blast
    have t2: "ty2 = ty" using tp tp1 tps by (simp add: PlaceOf.type_at_path_append)
    from gv[unfolded get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path vb xs = Inr v1"
      and sg: "step_get v1 s = Some v" by blast
    from tps[unfolded s] obtain ety dims where ty1: "ty1 = CoreTy_Array ety dims"
      and ty2: "ty2 = CoreTy_Array ety dims'"
      by (cases ty1) (auto split: if_splits)
    show ?thesis
    proof (cases "ptr_in T q")
      case True
      then show ?thesis by blast
    next
      case nT: False
      with vw have nvs: "\<not> view_step ty1 s" by blast
      have fx': "dims_count dims' = 0" if "dims_all_fixed dims'"
        using kd that unfolding t2[symmetric] ty2 by auto
      have A: "q = q1 \<and> (empty_array ty1 \<or> (\<exists>ety dims. ty1 = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims))"
      proof (cases "dims_all_fixed dims")
        case fx: True
        have fxd': "dims_all_fixed dims'" using nvs fx unfolding ty1 s by simp
        from stp[unfolded ty1 s step_place_cast] fx fxd' have qq: "q = q1" by simp
        from place_of_sound[OF venc rep0 rd0 place_ofT_place_of[OF pl1] gv1] tp1 obtain bs1 where
          rep1: "rep_val genv enc hmap mem ty1 v1 bs1" by auto
        from sg[unfolded s] obtain al sizes elems where v1: "v1 = CV_Array al sizes elems" by (cases v1) auto
        from sg[unfolded s v1] have m': "sizes_match_dims sizes dims'" by (auto split: if_splits)
        have s1: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF m' fxd'])
        have s2: "sizes = dims_sizes dims" by (rule rep_val_FixedArray_E(1)[OF rep1[unfolded ty1 v1] fx])
        have "dims_count dims = sizes_count sizes" unfolding s2 by simp
        also have "\<dots> = dims_count dims'" unfolding s1 by simp
        finally have "dims_count dims = 0" using fx'[OF fxd'] by simp
        with qq fx show ?thesis unfolding ty1 by simp
      next
        case nf: False
        have qq: "q = q1"
        proof (cases "dims_all_fixed dims'")
          case True
          from stp[unfolded ty1 s step_place_cast] nf True fx'[OF True] show ?thesis by simp
        next
          case False
          from stp[unfolded ty1 s step_place_cast] nf False show ?thesis by simp
        qed
        with nf show ?thesis unfolding ty1 by simp
      qed
      then have qq: "q = q1"
        and kd1: "empty_array ty1 \<or> (\<exists>ety dims. ty1 = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)" by blast+
      from snoc.IH[OF pl1 tp1 gv1 kd1] nT[unfolded qq]
      obtain c cs where xs: "xs = c @ cs" and cs: "\<forall>s \<in> set cs. is_cast s"
        and plc: "place_ofT T G genv enc mem tyb q0 c q1" and lc: "c = [] \<or> \<not> is_cast (last c)" by blast
      have "xs @ [s] = c @ (cs @ [s]) \<and> (\<forall>x \<in> set (cs @ [s]). is_cast x)
            \<and> place_ofT T G genv enc mem tyb q0 c q \<and> (c = [] \<or> \<not> is_cast (last c))"
        using xs cs True plc lc qq by simp
      then show ?thesis by blast
    qed
  qed
qed


section \<open>The place of a component and the blocks below its node\<close>

(* A step that reads a descriptor leads to a node that does not reach the
   descriptor's data block: an element does not (ownership), and a cast to a
   fixed type gives the array of the elements. *)
lemma read_step_data:
  assumes nd: "gnode mem (CoreTy_Array elemTy dims) q0 v bs" and nf: "\<not> dims_all_fixed dims"
    and sp: "step_place G genv enc mem (CoreTy_Array elemTy dims) q0 s q1"
    and t1: "type_at_path genv (CoreTy_Array elemTy dims) [s] = Some ty1"
    and sg: "step_get v s = Some v1"
    and rs: "\<not> is_cast s \<or> (\<exists>dims'. s = LVPath_ArrayCast dims' \<and> dims_all_fixed dims')"
    and n1: "gnode mem ty1 q1 v1 bs1"
    and dp: "desc_ptr enc bs = Some (MP_Addr blk off)"
  shows "blk \<notin> wr_reach mem ty1 v1 bs1"
proof -
  let ?T = "CoreTy_Array elemTy dims"
  note rd = gnodeD(1)[OF nd] and rep = gnodeD(2)[OF nd] and own = gnodeD(3)[OF nd]
  note rd1 = gnodeD(1)[OF n1]
  have ce: "is_complete_type elemTy" using gnodeD(4)[OF nd] by auto
  show ?thesis
  proof (cases "is_cast s")
    case nc: False
    from step_pathD[OF nd sp t1 sg nc rd1] obtain l where
      st: "path_step genv enc mem ?T bs s = Some (ty1, bs1, l)" and q1: "q1 = loc_ptr q0 l" by blast
    show ?thesis
    proof (cases l)
      case (PL_Here o1)
      from here_step(5)[OF nd st[unfolded PL_Here] sg nc] nf show ?thesis by blast
    next
      case (PL_Mem p')
      from desc_elem_step[OF rep own st[unfolded PL_Mem] sg]
      obtain elemTy' dims0 idx al sizes elems blk0 off0 data where
        ty: "?T = CoreTy_Array elemTy' dims0" and s: "s = LVPath_ArrayProj idx" and nf0: "\<not> dims_all_fixed dims0"
        and v: "v = CV_Array al sizes elems" and lk: "fmlookup elems idx = Some v1"
        and inb: "index_in_bounds sizes idx" and ty1: "ty1 = elemTy'"
        and dp0: "desc_ptr enc bs = Some (MP_Addr blk0 off0)" and ds: "desc_sizes enc (length dims0) bs = Some sizes"
        and p': "p' = MP_Addr blk0 (off0 + elem_offset (gsz genv enc elemTy') sizes idx)"
        and rdd: "mem_read mem (MP_Addr blk0 off0) (gsz genv enc elemTy' * sizes_count sizes) = Some data"
        and bse: "bs1 = slice (elem_offset (gsz genv enc elemTy') sizes idx) (gsz genv enc elemTy') data"
        and c4: "blk0 \<notin> reach_blocks genv enc mem elemTy' v1 bs1"
        and c5: "\<forall>idx2 v2. fmlookup elems idx2 = Some v2 \<longrightarrow> idx2 \<noteq> idx \<longrightarrow>
                reach_blocks genv enc mem elemTy' v1 bs1
                \<inter> reach_blocks genv enc mem elemTy' v2
                    (slice (elem_offset (gsz genv enc elemTy') sizes idx2) (gsz genv enc elemTy') data) = {}"
        by (elim exE conjE)
      from ty have ee: "elemTy' = elemTy" by simp
      from dp dp0 have "blk0 = blk" by simp
      with c4 show ?thesis unfolding ty1 ee wr_reach_def using ce by simp
    qed
  next
    case True
    with rs obtain dims' where s: "s = LVPath_ArrayCast dims'" and fx': "dims_all_fixed dims'" by blast
    from t1[unfolded s] have ty1: "ty1 = CoreTy_Array elemTy dims'" by (auto split: if_splits)
    let ?T' = "CoreTy_Array elemTy dims'"
    let ?esz = "gsz genv enc elemTy"
    have cty': "is_complete_type ?T'" using ce dims_fixed_no_unknown[OF fx'] by simp
    from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
    from sg[unfolded s v] have match: "sizes_match_dims sizes dims'"
      and v1: "v1 = CV_Array (allocatable_dims dims') sizes elems" by (auto split: if_splits)
    note rep' = rep[unfolded v]
    have dom: "fmdom elems = fset_of_list (all_indices sizes)" by (rule rep_val_Desc_E[OF rep' nf])
    have sz: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF match fx'])
    have cnt: "sizes_count sizes = dims_count dims'" unfolding sz by simp
    note spc = sp[unfolded s step_place_cast]
    have diff: "dims_all_fixed dims' \<noteq> dims_all_fixed dims" using fx' nf by simp
    show ?thesis
    proof (cases "dims_count dims' = 0")
      case z: True
      have em: "empty_array ?T'" using fx' z by simp
      from empty_array_rep(2)[OF gnodeD(2)[OF n1, unfolded ty1] em, of mem]
      show ?thesis unfolding ty1 wr_reach_def using cty' by simp
    next
      case nz: False
      from spc diff nf nz obtain bsd where
        rdd0: "mem_read mem q0 (desc_size (enc_ptr_size enc) (length dims)) = Some bsd"
        and tk: "take (enc_ptr_size enc) bsd = encode_ptr enc q1" by auto
      have gs: "gsz genv enc ?T = desc_size (enc_ptr_size enc) (length dims)" using nf by simp
      have be: "bsd = bs" using rdd0 rd[unfolded gs] by simp
      have "desc_ptr enc bs = Some q1" using desc_ptr_of_take[OF venc tk] be by simp
      with dp have q1e: "q1 = MP_Addr blk off" by simp
      have gs': "gsz genv enc ?T' = ?esz * sizes_count sizes" using fx' cnt by simp
      have rdd: "mem_read mem (MP_Addr blk off) (?esz * sizes_count sizes) = Some bs1"
        using rd1 unfolding ty1 q1e gs' .
      have dec: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk off)"
        using dp unfolding desc_ptr_def .
      show ?thesis
      proof
        assume "blk \<in> wr_reach mem ty1 v1 bs1"
        then have "blk \<in> reach_blocks genv enc mem ?T' (CV_Array (allocatable_dims dims') sizes elems) bs1"
          unfolding ty1 v1 wr_reach_def using cty' by simp
        then obtain idx ve where lk: "fmlookup elems idx = Some ve"
          and bin: "blk \<in> reach_blocks genv enc mem elemTy ve (slice (elem_offset ?esz sizes idx) ?esz bs1)"
          using fx' by (auto split: option.splits)
        have c0: "sizes_count sizes \<noteq> 0" using no_elems_of_count_0[OF dom, of idx] lk by auto
        from own[unfolded v] nf dec c0 rdd lk
        have "blk \<notin> reach_blocks genv enc mem elemTy ve (slice (elem_offset ?esz sizes idx) ?esz bs1)" by simp
        with bin show False by simp
      qed
    qed
  qed
qed

(* The place of a component of a node (a step that is no cast) is in the
   block of the node's range or in a block that the node reaches: so it is
   in no block of a set that the node's piece is apart from. And it is in no
   block that a component of the node reaches, itself included: a component
   inside the bytes of the node is in the node's block, which the node does
   not reach; an element of a descriptor is in the data block, which no
   element reaches. *)
lemma child_block:
  assumes nd: "gnode mem tyk qk vk bsk"
    and sp: "step_place G genv enc mem tyk qk s q" and t1: "type_at_path genv tyk [s] = Some ty1"
    and sg: "step_get vk s = Some v1" and nc: "\<not> is_cast s"
  shows "\<not> ptr_in Z (fst (wr_range tyk qk bsk)) \<Longrightarrow> wr_reach mem tyk vk bsk \<inter> Z = {} \<Longrightarrow> \<not> ptr_in Z q"
    and "step_place G2 genv enc mem tyk qk s2 qb \<Longrightarrow> type_at_path genv tyk [s2] = Some ty2
         \<Longrightarrow> step_get vk s2 = Some vb \<Longrightarrow> gnode mem ty2 qb vb bsb \<Longrightarrow> \<not> is_cast s2
         \<Longrightarrow> \<not> ptr_in (wr_reach mem ty2 vb bsb) q"
proof -
  from gnode_step[OF nd sp t1 sg] obtain bs1 where n1: "gnode mem ty1 q v1 bs1" by blast
  from step_pathD[OF nd sp t1 sg nc gnodeD(1)[OF n1]] obtain l where
    ps: "path_step genv enc mem tyk bsk s = Some (ty1, bs1, l)" and ql: "q = loc_ptr qk l" by blast
  \<comment> \<open>an element of a descriptor\<close>
  have memE: "\<exists>elemTy dims al sizes elems blk off ofs.
                tyk = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> vk = CV_Array al sizes elems
                \<and> desc_ptr enc bsk = Some (MP_Addr blk off) \<and> desc_sizes enc (length dims) bsk = Some sizes
                \<and> p' = MP_Addr blk ofs" if lm: "l = PL_Mem p'" for p'
  proof -
    from desc_elem_step[OF gnodeD(2)[OF nd] gnodeD(3)[OF nd] ps[unfolded lm] sg]
    obtain elemTy dims idx al sizes elems blk off data where
      e1: "tyk = CoreTy_Array elemTy dims" and e2: "s = LVPath_ArrayProj idx" and e3: "\<not> dims_all_fixed dims"
      and e4: "vk = CV_Array al sizes elems" and e5: "fmlookup elems idx = Some v1" and e6: "index_in_bounds sizes idx"
      and e7: "ty1 = elemTy" and e8: "desc_ptr enc bsk = Some (MP_Addr blk off)"
      and e9: "desc_sizes enc (length dims) bsk = Some sizes"
      and e10: "p' = MP_Addr blk (off + elem_offset (gsz genv enc elemTy) sizes idx)"
      and e11: "mem_read mem (MP_Addr blk off) (gsz genv enc elemTy * sizes_count sizes) = Some data"
      and e12: "bs1 = slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) data"
      and e13: "blk \<notin> reach_blocks genv enc mem elemTy v1 bs1"
      and e14: "\<forall>idx2 v2. fmlookup elems idx2 = Some v2 \<longrightarrow> idx2 \<noteq> idx \<longrightarrow>
                 reach_blocks genv enc mem elemTy v1 bs1
                 \<inter> reach_blocks genv enc mem elemTy v2
                     (slice (elem_offset (gsz genv enc elemTy) sizes idx2) (gsz genv enc elemTy) data) = {}"
      by (elim exE conjE)
    show ?thesis using e1 e3 e4 e8 e9 e10 by blast
  qed
  show "\<not> ptr_in Z q" if a1: "\<not> ptr_in Z (fst (wr_range tyk qk bsk))" and a2: "wr_reach mem tyk vk bsk \<inter> Z = {}"
  proof (cases l)
    case (PL_Here o1)
    note H = here_step[OF nd ps[unfolded PL_Here] sg nc]
    have "wr_range tyk qk bsk = (qk, gsz genv enc tyk)" by (rule wr_range_complete[OF H(1) H(3)])
    with a1 show ?thesis unfolding ql PL_Here by simp
  next
    case (PL_Mem p')
    from memE[OF PL_Mem] obtain elemTy dims al sizes elems blk off ofs where
      ty: "tyk = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims" and vk: "vk = CV_Array al sizes elems"
      and dp: "desc_ptr enc bsk = Some (MP_Addr blk off)" and ds: "desc_sizes enc (length dims) bsk = Some sizes"
      and p': "p' = MP_Addr blk ofs" by blast
    have "blk \<notin> Z"
    proof (cases "is_complete_type tyk")
      case True
      have "blk \<in> reach_blocks genv enc mem tyk vk bsk" unfolding ty vk by (rule desc_data_reached[OF nf dp])
      then have "blk \<in> wr_reach mem tyk vk bsk" using True by (simp add: wr_reach_def)
      with a2 show ?thesis by blast
    next
      case False
      have inc: "\<not> is_complete_type (CoreTy_Array elemTy dims)" using False unfolding ty .
      have "wr_range tyk qk bsk = (MP_Addr blk off, gsz genv enc elemTy * sizes_count sizes)"
        unfolding wr_range_def ty if_not_P[OF inc] by (simp add: dp ds)
      with a1 show ?thesis by simp
    qed
    then show ?thesis unfolding ql PL_Mem p' by simp
  qed
  show "\<not> ptr_in (wr_reach mem ty2 vb bsb) q"
    if sp2: "step_place G2 genv enc mem tyk qk s2 qb" and t2: "type_at_path genv tyk [s2] = Some ty2"
      and sg2: "step_get vk s2 = Some vb" and n2: "gnode mem ty2 qb vb bsb" and nc2: "\<not> is_cast s2"
  proof (cases l)
    case (PL_Here o1)
    note H = here_step[OF nd ps[unfolded PL_Here] sg nc]
    from gnode_step[OF nd sp2 t2 sg2] obtain bs2 where n2': "gnode mem ty2 qb vb bs2"
      and sub: "wr_reach mem ty2 vb bs2 \<subseteq> wr_reach mem tyk vk bsk" by blast
    have be: "bs2 = bsb" using gnodeD(1)[OF n2'] gnodeD(1)[OF n2] by simp
    have sub': "wr_reach mem ty2 vb bsb \<subseteq> reach_blocks genv enc mem tyk vk bsk"
      using sub H(1) unfolding be by (simp add: wr_reach_def)
    note nr = gnodeD(5)[OF nd H(1)]
    show ?thesis unfolding ql PL_Here using nr sub' by (cases qk) auto
  next
    case (PL_Mem p')
    from memE[OF PL_Mem] obtain elemTy dims al sizes elems blk off ofs where
      ty: "tyk = CoreTy_Array elemTy dims" and nf: "\<not> dims_all_fixed dims" and vk: "vk = CV_Array al sizes elems"
      and dp: "desc_ptr enc bsk = Some (MP_Addr blk off)" and ds: "desc_sizes enc (length dims) bsk = Some sizes"
      and p': "p' = MP_Addr blk ofs" by blast
    have rs: "\<not> is_cast s2 \<or> (\<exists>dims'. s2 = LVPath_ArrayCast dims' \<and> dims_all_fixed dims')" using nc2 by simp
    from read_step_data[OF nd[unfolded ty] nf sp2[unfolded ty] t2[unfolded ty] sg2 rs n2 dp]
    show ?thesis unfolding ql PL_Mem p' by simp
  qed
qed


section \<open>A component of a location, at the place of the path without casts\<close>

(* A path that ends with a step that is no cast has no cast in its normal
   form. *)
lemma norm_path_snoc: "\<not> is_cast s \<Longrightarrow> norm_path (p @ [s]) = strip_casts p @ [s]"
  by (induction p) (simp_all add: strip_casts_filter)

(* A path without casts has one place. *)
lemma cf_place_unique:
  assumes rd: "mem_read mem q0 (gsz genv enc ty) = Some bs" and rep: "rep_val genv enc hmap mem ty v bs"
    and nc: "no_cast path" and gv: "get_value_at_path v path = Inr v1"
    and p1: "place_of G genv enc mem ty q0 path q" and p2: "place_of G' genv enc mem ty q0 path q'"
  shows "q' = q"
  using place_path_loc[OF rd rep nc gv p1] place_path_loc[OF rd rep nc gv p2] by auto

(* A component of a location in a mutable cell: a step that is no cast, from
   any place of the location, leads to the one place of the path without
   casts. *)
lemma loc_child:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and mut: "a \<in> FM_Mut fm"
    and po: "place_of G genv enc (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr v"
    and rd: "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs"
    and ps: "path_step genv enc (MS_Mem ms) ty bs s = Some (ty1, bs1, l)" and sg: "step_get v s = Some v1"
    and nc: "\<not> is_cast s"
  shows "place_of UNIV genv enc (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a))
           (strip_casts p @ [s]) (loc_ptr q l)"
    and "type_at_path genv (FM_Typing fm ! a) (strip_casts p @ [s]) = Some ty1"
    and "get_value_at_path (IS_Store st ! a) (strip_casts p @ [s]) = Inr v1"
    and "gnode (MS_Mem ms) ty1 (loc_ptr q l) v1 bs1"
    and "wr_reach (MS_Mem ms) ty1 v1 bs1 \<subseteq> wr_reach (MS_Mem ms) ty v bs"
proof -
  let ?T = "FM_Typing fm ! a" and ?rp = "region_ptr (FM_Regions fm ! a)" and ?v0 = "IS_Store st ! a"
  let ?M = "MS_Mem ms"
  from gnode_cell[OF fr mut] obtain bsc where n0: "gnode ?M ?T ?rp ?v0 bsc" by blast
  note rdc = gnodeD(1)[OF n0] and repc = gnodeD(2)[OF n0]
  from gnode_walk[OF n0 po gv] tp obtain bs0 where nd0: "gnode ?M ty q v bs0" by auto
  have "bs0 = bs" using gnodeD(1)[OF nd0] rd by simp
  note nd = nd0[unfolded this]
  have t1: "type_at_path genv ty [s] = Some ty1" using path_step_type[OF ps, of "[]"] by simp
  obtain bq oq where q: "q = MP_Addr bq oq" using rd by (cases q) (auto simp: mem_read_def)
  have pin: "ptr_in UNIV (loc_ptr q l)"
  proof (cases l)
    case (PL_Here o1)
    then show ?thesis unfolding q by simp
  next
    case (PL_Mem p')
    from path_step_Mem_read[OF ps[unfolded PL_Mem]] show ?thesis
      unfolding PL_Mem by (cases p') (auto simp: mem_read_def)
  qed
  have notcast: "\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims')"
    using nc by auto
  have sp: "step_place UNIV genv enc ?M ty q s (loc_ptr q l)"
    unfolding step_place_other[OF notcast] using rd ps pin q by auto
  from gnode_step[OF nd sp t1 sg] obtain bs1x where n1: "gnode ?M ty1 (loc_ptr q l) v1 bs1x"
    and w1: "wr_reach ?M ty1 v1 bs1x \<subseteq> wr_reach ?M ty v bs" by blast
  from step_pathD[OF nd sp t1 sg nc gnodeD(1)[OF n1]] ps have "bs1x = bs1" by auto
  note n1' = n1[unfolded this] and w1' = w1[unfolded this]
  have po1: "place_of UNIV genv enc ?M ?T ?rp (p @ [s]) (loc_ptr q l)"
    unfolding place_of_snoc using place_of_mono[OF po subset_UNIV] tp sp t1 by blast
  have "get_value_at_path v [s] = Inr v1" unfolding get_value_at_path_Cons using sg by simp
  from get_value_at_path_appendI[OF gv this] have gv1: "get_value_at_path ?v0 (p @ [s]) = Inr v1" .
  have tp1: "type_at_path genv ?T (p @ [s]) = Some ty1" by (simp add: type_at_path_append tp t1)
  note N = norm_path_snoc[OF nc, of p]
  show "place_of UNIV genv enc ?M ?T ?rp (strip_casts p @ [s]) (loc_ptr q l)"
    using place_of_norm[OF repc rdc po1 gv1] unfolding N .
  show "type_at_path genv ?T (strip_casts p @ [s]) = Some ty1" using type_at_norm_path[OF tp1] unfolding N .
  show "get_value_at_path ?v0 (strip_casts p @ [s]) = Inr v1" using get_at_norm_path[OF gv1] unfolding N .
  show "gnode ?M ty1 (loc_ptr q l) v1 bs1" by (rule n1')
  show "wr_reach ?M ty1 v1 bs1 \<subseteq> wr_reach ?M ty v bs" by (rule w1')
qed

end

end
