theory SimAnchor
  imports SimClaims
begin

(* ========================================================================== *)
(* Anchored and frozen places: in other memories, and one step further        *)
(* (minic/DESIGN.md, section 12.4)                                            *)
(* ========================================================================== *)

(* `anchored` and `frozen` (SimClaims.thy) say of a place that a walk from it
   is possible in a later memory. This theory has what is proved of the two
   notions without the relation:

    - the transfer lemmas: a larger footprint (_mono), a memory that agrees
      on the footprint (_agree), relative to another memory in which the
      place is anchored as well (_rebase), and both at once for the walk
      of a `ref` declaration (_shift);
    - a frozen place does not depend on the value (frozen_value), and it is
      anchored (frozen_anchored);
    - one step from an anchored place of a complete type or of a type T[]
      with T complete (anchor_step_here, anchor_step_desc,
      anchor_step_cast), and one step of any kind from a frozen place
      (frozen_step);
    - walk_anch, the alternative of the two that the walk of ref_addr
      (SimStmtRefAddr.thy) carries along an lvalue, with its three steps. *)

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


section \<open>Frozen places\<close>

lemma frozen_ptr_in: "frozen F mem0 mem ty v q \<Longrightarrow> ptr_in F q"
  unfolding frozen_def by blast

(* The byte ranges of a frozen place are in blocks of the footprint. *)
lemma frozen_blocks:
  assumes rb: "reach_blocks genv enc mem0 ty v bs \<subseteq> F" and pin: "ptr_in F q"
    and rin: "(MP_Addr b off, n) \<in> insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs)"
  shows "b \<in> F"
proof -
  from rin have "q = MP_Addr b off \<or> (MP_Addr b off, n) \<in> reach_ranges genv enc mem0 ty v bs" by auto
  then show ?thesis
  proof
    assume "q = MP_Addr b off"
    with pin show ?thesis by simp
  next
    assume "(MP_Addr b off, n) \<in> reach_ranges genv enc mem0 ty v bs"
    then have "b \<in> reach_blocks genv enc mem0 ty v bs" unfolding reach_ranges_blocks by blast
    with rb show ?thesis by blast
  qed
qed

lemma frozen_mono:
  assumes fz: "frozen F mem0 mem ty v q" and sub: "F \<subseteq> F'"
  shows "frozen F' mem0 mem ty v q"
proof -
  from fz obtain bs where pin: "ptr_in F q" and rd: "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and rd': "mem_read mem q (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem0 ty v bs" and rep': "rep_val genv enc hmap mem ty v bs"
    and rb: "reach_blocks genv enc mem0 ty v bs \<subseteq> F"
    and rg: "ranges_agree mem0 mem (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs))"
    and rr: "reach_ranges genv enc mem ty v bs = reach_ranges genv enc mem0 ty v bs"
    and rbe: "reach_blocks genv enc mem ty v bs = reach_blocks genv enc mem0 ty v bs"
    by (rule frozenE)
  have rb': "reach_blocks genv enc mem0 ty v bs \<subseteq> F'" using rb sub by blast
  show ?thesis by (rule frozenI[OF ptr_in_mono[OF pin sub] rd rep rb' rg])
qed

lemma frozen_agree:
  assumes fz: "frozen F mem0 mem ty v q" and ag: "mem_agree F mem mem'"
  shows "frozen F mem0 mem' ty v q"
proof -
  from fz obtain bs where pin: "ptr_in F q" and rd: "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and rd': "mem_read mem q (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem0 ty v bs" and rep': "rep_val genv enc hmap mem ty v bs"
    and rb: "reach_blocks genv enc mem0 ty v bs \<subseteq> F"
    and rg: "ranges_agree mem0 mem (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs))"
    and rr: "reach_ranges genv enc mem ty v bs = reach_ranges genv enc mem0 ty v bs"
    and rbe: "reach_blocks genv enc mem ty v bs = reach_blocks genv enc mem0 ty v bs"
    by (rule frozenE)
  have rg': "ranges_agree mem0 mem' (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs))"
    by (rule ranges_agree_after[OF rg ag]) (erule frozen_blocks[OF rb pin])
  show ?thesis by (rule frozenI[OF pin rd rep rb rg'])
qed

(* With a larger footprint, relative to a memory that agrees on the smaller
   one. *)
lemma frozen_shift:
  assumes fz: "frozen F1 mem1 mem3 ty v q" and sub: "F1 \<subseteq> F2" and ag: "mem_agree F1 mem1 mem2"
  shows "frozen F2 mem2 mem3 ty v q"
proof -
  from fz obtain bs where pin: "ptr_in F1 q" and rd: "mem_read mem1 q (gsz genv enc ty) = Some bs"
    and rd3: "mem_read mem3 q (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem1 ty v bs" and rep3: "rep_val genv enc hmap mem3 ty v bs"
    and rb: "reach_blocks genv enc mem1 ty v bs \<subseteq> F1"
    and rg: "ranges_agree mem1 mem3 (insert (q, gsz genv enc ty) (reach_ranges genv enc mem1 ty v bs))"
    and rr: "reach_ranges genv enc mem3 ty v bs = reach_ranges genv enc mem1 ty v bs"
    and rbe: "reach_blocks genv enc mem3 ty v bs = reach_blocks genv enc mem1 ty v bs"
    by (rule frozenE)
  have inF: "\<And>b off n. (MP_Addr b off, n) \<in> insert (q, gsz genv enc ty) (reach_ranges genv enc mem1 ty v bs)
               \<Longrightarrow> b \<in> F1"
    by (erule frozen_blocks[OF rb pin])
  have rd2: "mem_read mem2 q (gsz genv enc ty) = Some bs" unfolding mem_read_agree_in[OF ag pin] by (rule rd)
  have ag12: "ranges_agree mem1 mem2 (reach_ranges genv enc mem1 ty v bs)"
    by (rule mem_agree_ranges[OF ag]) (rule inF, erule insertI2)
  note Fr = rep_val_ranges_frame[OF venc rep ag12]
  have rb2: "reach_blocks genv enc mem2 ty v bs \<subseteq> F2" unfolding Fr(3) using rb sub by blast
  have rg2: "ranges_agree mem2 mem3 (insert (q, gsz genv enc ty) (reach_ranges genv enc mem2 ty v bs))"
    unfolding Fr(2) by (rule ranges_agree_before[OF rg ag]) (erule inF)
  show ?thesis by (rule frozenI[OF ptr_in_mono[OF pin sub] rd2 Fr(1) rb2 rg2])
qed

(* The value is any value that the bytes represent: the ranges are
   determined by the bytes (reach_ranges_bytes). *)
lemma frozen_value:
  assumes fz: "frozen F mem0 mem ty v q" and rd: "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and rep': "rep_val genv enc hmap mem0 ty v' bs"
  shows "frozen F mem0 mem ty v' q"
proof -
  from fz obtain bs0 where pin: "ptr_in F q" and rd0: "mem_read mem0 q (gsz genv enc ty) = Some bs0"
    and rd1: "mem_read mem q (gsz genv enc ty) = Some bs0"
    and rep0: "rep_val genv enc hmap mem0 ty v bs0" and rep1: "rep_val genv enc hmap mem ty v bs0"
    and rb0: "reach_blocks genv enc mem0 ty v bs0 \<subseteq> F"
    and rg0: "ranges_agree mem0 mem (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs0))"
    and rr: "reach_ranges genv enc mem ty v bs0 = reach_ranges genv enc mem0 ty v bs0"
    and rbe: "reach_blocks genv enc mem ty v bs0 = reach_blocks genv enc mem0 ty v bs0"
    by (rule frozenE)
  from rd rd0 have bb: "bs0 = bs" by simp
  have e: "reach_ranges genv enc mem0 ty v bs = reach_ranges genv enc mem0 ty v' bs"
    by (rule reach_ranges_bytes[OF venc genv_tags rep0[unfolded bb] rep'])
  have eb: "reach_blocks genv enc mem0 ty v' bs = reach_blocks genv enc mem0 ty v bs"
    unfolding reach_ranges_blocks e ..
  have rb': "reach_blocks genv enc mem0 ty v' bs \<subseteq> F" unfolding eb by (rule rb0[unfolded bb])
  show ?thesis by (rule frozenI[OF pin rd rep' rb' rg0[unfolded bb e]])
qed

(* Relative to another memory in which the place is frozen as well. The two
   agreements are with mem0, and ranges_agree says nothing of a block that
   is dead in its first memory: so this needs that the ranges are in live
   blocks of mem0 (reach_ranges_live). *)
lemma frozen_rebase:
  assumes f1: "frozen F mem0 mem1 ty v1 q" and f2: "frozen F mem0 mem2 ty v2 q"
  shows "frozen F mem1 mem2 ty v1 q"
proof -
  from f1 obtain bs where pin: "ptr_in F q" and rd0: "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and rd1: "mem_read mem1 q (gsz genv enc ty) = Some bs"
    and rep0: "rep_val genv enc hmap mem0 ty v1 bs" and rep1: "rep_val genv enc hmap mem1 ty v1 bs"
    and rb0: "reach_blocks genv enc mem0 ty v1 bs \<subseteq> F"
    and rg1: "ranges_agree mem0 mem1 (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v1 bs))"
    and rr1: "reach_ranges genv enc mem1 ty v1 bs = reach_ranges genv enc mem0 ty v1 bs"
    and rbe1: "reach_blocks genv enc mem1 ty v1 bs = reach_blocks genv enc mem0 ty v1 bs"
    by (rule frozenE)
  have f2': "frozen F mem0 mem2 ty v1 q" by (rule frozen_value[OF f2 rd0 rep0])
  from f2' obtain bs2 where pin2: "ptr_in F q" and rd0': "mem_read mem0 q (gsz genv enc ty) = Some bs2"
    and rd2: "mem_read mem2 q (gsz genv enc ty) = Some bs2"
    and rep0': "rep_val genv enc hmap mem0 ty v1 bs2" and rep2: "rep_val genv enc hmap mem2 ty v1 bs2"
    and rb0': "reach_blocks genv enc mem0 ty v1 bs2 \<subseteq> F"
    and rg2: "ranges_agree mem0 mem2 (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v1 bs2))"
    and rr2: "reach_ranges genv enc mem2 ty v1 bs2 = reach_ranges genv enc mem0 ty v1 bs2"
    and rbe2: "reach_blocks genv enc mem2 ty v1 bs2 = reach_blocks genv enc mem0 ty v1 bs2"
    by (rule frozenE)
  from rd0 rd0' have bb: "bs2 = bs" by simp
  have live: "fmlookup (MM_Blocks mem0) b \<noteq> None"
    if rin: "(MP_Addr b off, n) \<in> insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v1 bs)" for b off n
  proof -
    from rin have "q = MP_Addr b off \<or> (MP_Addr b off, n) \<in> reach_ranges genv enc mem0 ty v1 bs" by auto
    then show ?thesis
    proof
      assume "q = MP_Addr b off"
      with rd0 show ?thesis by (auto simp: mem_read_def split: option.splits)
    next
      assume "(MP_Addr b off, n) \<in> reach_ranges genv enc mem0 ty v1 bs"
      then show ?thesis by (rule reach_ranges_live[OF venc rep0])
    qed
  qed
  have rg: "ranges_agree mem1 mem2 (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v1 bs))"
    by (rule ranges_agree_via[OF rg1 rg2[unfolded bb]]) (rule live)
  show ?thesis by (rule frozenI[OF pin rd1 rep1 rb0[folded rbe1] rg[folded rr1]])
qed

(* One step from a frozen place: the same place in the later memory, and
   frozen. The descriptor that a cast of a fixed array to a descriptor type
   makes is in a new block, on which the two memories agree. *)
lemma frozen_step:
  assumes stp: "step_place G genv enc mem T1 q1 s q" and tps: "type_at_path genv T1 [s] = Some T2"
    and sg: "step_get v1 s = Some v2"
    and fz: "frozen G mem mem3 T1 v1 q1"
    and new: "(\<exists>elemTy dims dims'. T1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
                 \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims')
              \<longrightarrow> ranges_agree mem mem3 {(q, gsz genv enc T2)}"
  shows "step_place G genv enc mem3 T1 q1 s q" and "frozen G mem mem3 T2 v2 q"
proof -
  from fz obtain bs where pin1: "ptr_in G q1" and rd: "mem_read mem q1 (gsz genv enc T1) = Some bs"
    and rd3: "mem_read mem3 q1 (gsz genv enc T1) = Some bs"
    and rep: "rep_val genv enc hmap mem T1 v1 bs" and rep3: "rep_val genv enc hmap mem3 T1 v1 bs"
    and rb: "reach_blocks genv enc mem T1 v1 bs \<subseteq> G"
    and ag: "ranges_agree mem mem3 (insert (q1, gsz genv enc T1) (reach_ranges genv enc mem T1 v1 bs))"
    and rr: "reach_ranges genv enc mem3 T1 v1 bs = reach_ranges genv enc mem T1 v1 bs"
    and rbe: "reach_blocks genv enc mem3 T1 v1 bs = reach_blocks genv enc mem T1 v1 bs"
    by (rule frozenE)
  from step_place_sound[OF venc rep rd stp tps sg] obtain bs2 where
    rd2: "mem_read mem q (gsz genv enc T2) = Some bs2" and rep2: "rep_val genv enc hmap mem T2 v2 bs2"
    and rb2: "reach_blocks genv enc mem T2 v2 bs2 \<subseteq> reach_blocks genv enc mem T1 v1 bs \<union> G" by blast
  note C = step_place_ranges[OF venc rep rd stp tps sg rd2]
  from step_place_ptr_in[OF stp] have pin: "ptr_in G q" by blast
  have own: "ranges_agree mem mem3 {(q, gsz genv enc T2)}"
  proof (cases "\<exists>elemTy dims dims'. T1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
                 \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims'")
    case True
    then show ?thesis using new by blast
  next
    case False
    show ?thesis by (rule ranges_agree_covered[OF ag C(2)[OF False]])
  qed
  have ag2: "ranges_agree mem mem3 (insert (q, gsz genv enc T2) (reach_ranges genv enc mem T2 v2 bs2))"
  proof -
    have "ranges_agree mem mem3 ({(q, gsz genv enc T2)} \<union> reach_ranges genv enc mem T2 v2 bs2)"
      by (rule ranges_agree_Un[OF own ranges_agree_covered[OF ag C(1)]])
    then show ?thesis by simp
  qed
  have rb2': "reach_blocks genv enc mem T2 v2 bs2 \<subseteq> G" using rb2 rb by blast
  show "frozen G mem mem3 T2 v2 q" unfolding frozen_def using pin rd2 rep2 rb2' ag2 by blast
  from pin obtain b off where qa: "q = MP_Addr b off" by (rule ptr_in_AddrE)
  have rd23: "mem_read mem3 q (gsz genv enc T2) = Some bs2"
    unfolding qa by (rule ranges_agree_read[OF own _ rd2[unfolded qa]]) (simp add: qa)
  show "step_place G genv enc mem3 T1 q1 s q"
  proof (cases "\<exists>elemTy dims dims'. T1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'")
    case True
    then obtain elemTy dims dims' where ty: "T1 = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayCast dims'"
      by blast
    from tps[unfolded ty s] have T2: "T2 = CoreTy_Array elemTy dims'" by (auto split: if_splits)
    note sp = stp[unfolded ty s step_place_cast]
    let ?P = "enc_ptr_size enc"
    have body: "if dims_all_fixed dims' = dims_all_fixed dims then q = q1
            else if dims_all_fixed dims then view_desc genv enc mem3 elemTy dims (length dims') q1 q
            else if dims_count dims' = 0 then q = q1
            else (\<exists>bsd. mem_read mem3 q1 (desc_size ?P (length dims)) = Some bsd
                     \<and> take ?P bsd = encode_ptr enc q)"
    proof (cases "dims_all_fixed dims' = dims_all_fixed dims")
      case True
      with sp show ?thesis by simp
    next
      case diff: False
      show ?thesis
      proof (cases "dims_all_fixed dims")
        case fx: True
        then have nfx: "\<not> dims_all_fixed dims'" using diff by simp
        from sp diff fx have vd: "view_desc genv enc mem elemTy dims (length dims') q1 q" by simp
        have g2: "gsz genv enc T2 = desc_size ?P (length dims')" unfolding T2 using nfx by simp
        have e: "mem_read mem3 q (desc_size ?P (length dims')) = mem_read mem q (desc_size ?P (length dims'))"
          using rd2 rd23 unfolding g2 by simp
        have "view_desc genv enc mem3 elemTy dims (length dims') q1 q"
          using vd unfolding view_desc_def e .
        then show ?thesis using diff fx by simp
      next
        case nfx: False
        have g1: "gsz genv enc T1 = desc_size ?P (length dims)" unfolding ty using nfx by simp
        have e: "mem_read mem3 q1 (desc_size ?P (length dims)) = mem_read mem q1 (desc_size ?P (length dims))"
          using rd rd3 unfolding g1 by simp
        from sp diff nfx have "if dims_count dims' = 0 then q = q1
            else (\<exists>bsd. mem_read mem q1 (desc_size ?P (length dims)) = Some bsd
                     \<and> take ?P bsd = encode_ptr enc q)" by simp
        then show ?thesis using diff nfx unfolding e by simp
      qed
    qed
    show ?thesis unfolding ty s step_place_cast using pin1 pin body by blast
  next
    case False
    from stp[unfolded step_place_other[OF False]] obtain bs1 ty' bsx l where
      rd1: "mem_read mem q1 (gsz genv enc T1) = Some bs1"
      and ps: "path_step genv enc mem T1 bs1 s = Some (ty', bsx, l)" and q: "q = loc_ptr q1 l" by blast
    from rd rd1 have b1: "bs1 = bs" by simp
    have ty': "ty' = T2" using path_step_type[OF ps, of "[]"] tps by simp
    have "\<exists>bs1'. path_step genv enc mem3 T1 bs s = Some (T2, bs1', l)"
    proof (rule path_step_other_mem[OF ps[unfolded b1 ty']])
      fix p assume "l = PL_Mem p"
      then have "q = p" using q by simp
      then show "\<exists>bs1'. mem_read mem3 p (gsz genv enc T2) = Some bs1'" using rd23 by blast
    qed
    then show ?thesis unfolding step_place_other[OF False] using pin1 pin rd3 q by blast
  qed
qed

section \<open>Anchored places in other memories\<close>

(* A frozen place is anchored, at every type. *)
lemma frozen_anchored:
  assumes fz: "frozen F mem0 mem ty v q"
  shows "anchored F mem0 mem ty q"
proof (cases "is_complete_type ty \<or> array_of_complete ty")
  case False
  then show ?thesis using anchored_frozenI[OF fz] by blast
next
  case True
  note ok = True[unfolded array_of_complete_def]
  from fz obtain bs where pin: "ptr_in F q" and r0: "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and r1: "mem_read mem q (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem0 ty v bs" and rep1: "rep_val genv enc hmap mem ty v bs"
    and rb: "reach_blocks genv enc mem0 ty v bs \<subseteq> F"
    and ag: "ranges_agree mem0 mem (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs))"
    and rr: "reach_ranges genv enc mem ty v bs = reach_ranges genv enc mem0 ty v bs"
    and rbe: "reach_blocks genv enc mem ty v bs = reach_blocks genv enc mem0 ty v bs"
    by (rule frozenE)
  show ?thesis
  proof (cases "is_complete_type ty")
    case True
    show ?thesis by (rule anchored_completeI[OF pin True]) (simp add: r1)
  next
    case inc: False
    with ok obtain ety dims where T: "ty = CoreTy_Array ety dims" and ec: "is_complete_type ety" by blast
    have nfx: "\<not> dims_all_fixed dims"
    proof
      assume "dims_all_fixed dims"
      then have "list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by (rule dims_fixed_no_unknown)
      with ec inc T show False by simp
    qed
    from rep[unfolded T] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
    let ?esz = "gsz genv enc ety"
    from rep_val_Desc_E[OF rep[unfolded T v] nfx] obtain p0 where
      D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
         "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
         "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
         "take (enc_ptr_size enc) bs = encode_ptr enc p0"
      and empty: "sizes_count sizes = 0 \<Longrightarrow> p0 = MP_Null"
      and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem0 (allocatable_dims dims) p0
                         (?esz * sizes_count sizes) data
                         \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                              rep_val genv enc hmap mem0 ety v (slice (elem_offset ?esz sizes idx) ?esz data))"
      by blast
    have dp: "desc_ptr enc bs = Some p0" by (rule desc_ptr_of_take[OF venc D(8)])
    have ds: "desc_sizes enc (length dims) bs = Some sizes"
      using desc_sizes_of_dims_ok[OF venc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
    have wr: "wr_range ty q bs = (p0, ?esz * sizes_count sizes)"
      unfolding T by (rule wr_range_desc[OF inc[unfolded T] dp ds])
    show ?thesis
    proof (rule anchored_descI[OF pin inc T ec r0 r1])
      fix p assume dpp: "desc_ptr enc bs = Some p" and pn: "p \<noteq> MP_Null"
      from dpp dp have pp: "p = p0" by simp
      have nz: "sizes_count sizes \<noteq> 0" using empty pn pp by blast
      from nonempty[OF nz] obtain data where
        reg: "data_region_ok mem0 (allocatable_dims dims) p0 (?esz * sizes_count sizes) data" by blast
      then have rdd: "mem_read mem0 p0 (?esz * sizes_count sizes) = Some data" by (simp add: data_region_ok_def)
      then obtain blk off where pa: "p0 = MP_Addr blk off" by (cases p0) (auto simp: mem_read_def)
      have rin: "(MP_Addr blk off, ?esz * sizes_count sizes) \<in> reach_ranges genv enc mem0 ty v bs"
        unfolding T v by (rule reach_ranges_Desc[OF venc nfx D(8)[unfolded pa]])
      have rm: "mem_read mem (MP_Addr blk off) (?esz * sizes_count sizes) = Some data"
        by (rule ranges_agree_read[OF ag _ rdd[unfolded pa]]) (use rin in simp)
      have bF: "blk \<in> F" using reach_blocks_Desc[OF venc nfx D(8)[unfolded pa]] rb unfolding T v by blast
      show "ptr_in F p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None"
        unfolding wr pp pa using rm bF by simp
    qed
  qed
qed

(* Anchoring: in a larger footprint; in a memory that agrees on the
   footprint; relative to another memory in which the pointer is anchored
   as well; and with a larger footprint, relative to a memory that agrees
   on the smaller one. *)
lemma anchored_mono:
  assumes a: "anchored F mem0 mem ty q" and sub: "F \<subseteq> F'"
  shows "anchored F' mem0 mem ty q"
proof (cases "is_complete_type ty")
  case True
  show ?thesis
    by (rule anchored_completeI[OF ptr_in_mono[OF anchored_completeD(1)[OF a True] sub] True
                                   anchored_completeD(2)[OF a True]])
next
  case False
  show ?thesis
  proof (cases "array_of_complete ty")
    case ac: True
    from a False ac obtain elemTy dims bs where t: "ty = CoreTy_Array elemTy dims" and c: "is_complete_type elemTy"
      and pin: "ptr_in F q"
      and r0: "mem_read mem0 q (gsz genv enc ty) = Some bs" and r1: "mem_read mem q (gsz genv enc ty) = Some bs"
      and dp0: "\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                  ptr_in F p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None"
      by (rule anchored_descE)
    note dp = dp0[rule_format]
    show ?thesis
    proof (rule anchored_descI[OF ptr_in_mono[OF pin sub] False t c r0 r1])
      fix p assume "desc_ptr enc bs = Some p" and "p \<noteq> MP_Null"
      from dp[OF this] show "ptr_in F' p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None"
        using ptr_in_mono[OF _ sub] by blast
    qed
  next
    case nac: False
    from a False nac obtain v where fz: "frozen F mem0 mem ty v q" by (rule anchored_frozenE)
    show ?thesis by (rule anchored_frozenI[OF frozen_mono[OF fz sub] False nac])
  qed
qed

lemma anchored_agree:
  assumes an: "anchored F mem0 mem ty q" and ag: "mem_agree F mem mem'"
  shows "anchored F mem0 mem' ty q"
proof -
  have q: "ptr_in F q" by (rule anchored_ptr_in[OF an])
  have rd: "mem_read mem' p n = mem_read mem p n" if "ptr_in F p" for p n
    by (rule mem_read_agree_in[OF ag that])
  show ?thesis
  proof (cases "is_complete_type ty")
    case True
    have "mem_read mem' q (gsz genv enc ty) \<noteq> None" unfolding rd[OF q] by (rule anchored_completeD(2)[OF an True])
    then show ?thesis by (rule anchored_completeI[OF q True])
  next
    case False
    show ?thesis
    proof (cases "array_of_complete ty")
      case ac: True
      from an False ac obtain elemTy dims bs where t: "ty = CoreTy_Array elemTy dims" and c: "is_complete_type elemTy"
        and pin: "ptr_in F q"
        and r0: "mem_read mem0 q (gsz genv enc ty) = Some bs" and r1: "mem_read mem q (gsz genv enc ty) = Some bs"
        and dp0: "\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                    ptr_in F p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None"
        by (rule anchored_descE)
      note dp = dp0[rule_format]
      have r1': "mem_read mem' q (gsz genv enc ty) = Some bs" unfolding rd[OF q] by (rule r1)
      show ?thesis
      proof (rule anchored_descI[OF q False t c r0 r1'])
        fix p assume "desc_ptr enc bs = Some p" and "p \<noteq> MP_Null"
        from dp[OF this] show "ptr_in F p \<and> mem_read mem' p (snd (wr_range ty q bs)) \<noteq> None"
          using rd by simp
      qed
    next
      case nac: False
      from an False nac obtain v where fz: "frozen F mem0 mem ty v q" by (rule anchored_frozenE)
      show ?thesis by (rule anchored_frozenI[OF frozen_agree[OF fz ag] False nac])
    qed
  qed
qed

lemma anchored_rebase:
  assumes a1: "anchored F mem0 mem1 ty q" and a2: "anchored F mem0 mem2 ty q"
  shows "anchored F mem1 mem2 ty q"
proof (cases "is_complete_type ty")
  case True
  show ?thesis by (rule anchored_completeI[OF anchored_ptr_in[OF a2] True anchored_completeD(2)[OF a2 True]])
next
  case False
  show ?thesis
  proof (cases "array_of_complete ty")
    case ac: True
    from a1 False ac obtain elemTy dims bs where t: "ty = CoreTy_Array elemTy dims" and c: "is_complete_type elemTy"
      and pin: "ptr_in F q"
      and b0: "mem_read mem0 q (gsz genv enc ty) = Some bs" and b1: "mem_read mem1 q (gsz genv enc ty) = Some bs"
      and dp10: "\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                  ptr_in F p \<and> mem_read mem1 p (snd (wr_range ty q bs)) \<noteq> None"
      by (rule anchored_descE)
    note dp1 = dp10[rule_format]
    from a2 False ac obtain elemTy2 dims2 bs2 where t2: "ty = CoreTy_Array elemTy2 dims2"
      and c2: "is_complete_type elemTy2" and pin2: "ptr_in F q"
      and b0': "mem_read mem0 q (gsz genv enc ty) = Some bs2" and b2: "mem_read mem2 q (gsz genv enc ty) = Some bs2"
      and dp20: "\<forall>p. desc_ptr enc bs2 = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                  ptr_in F p \<and> mem_read mem2 p (snd (wr_range ty q bs2)) \<noteq> None"
      by (rule anchored_descE)
    note dp2 = dp20[rule_format]
    from b0 b0' have e: "bs2 = bs" by simp
    show ?thesis
      by (rule anchored_descI[OF pin False t c b1 b2[unfolded e]]) (rule dp2[unfolded e]; assumption)
  next
    case nac: False
    from a1 False nac obtain v1 where f1: "frozen F mem0 mem1 ty v1 q" by (rule anchored_frozenE)
    from a2 False nac obtain v2 where f2: "frozen F mem0 mem2 ty v2 q" by (rule anchored_frozenE)
    show ?thesis by (rule anchored_frozenI[OF frozen_rebase[OF f1 f2] False nac])
  qed
qed

lemma anchored_shift:
  assumes a: "anchored F1 mem1 mem3 ty q" and sub: "F1 \<subseteq> F2" and ag: "mem_agree F1 mem1 mem2"
  shows "anchored F2 mem2 mem3 ty q"
proof -
  have pin: "ptr_in F1 q" by (rule anchored_ptr_in[OF a])
  have rd: "mem_read mem2 q n = mem_read mem1 q n" for n by (rule mem_read_agree_in[OF ag pin])
  note pin2 = ptr_in_mono[OF pin sub]
  show ?thesis
  proof (cases "is_complete_type ty")
    case True
    show ?thesis by (rule anchored_completeI[OF pin2 True anchored_completeD(2)[OF a True]])
  next
    case False
    show ?thesis
    proof (cases "array_of_complete ty")
      case ac: True
      from a False ac obtain ety dims bs where T: "ty = CoreTy_Array ety dims" and ec: "is_complete_type ety"
        and pin': "ptr_in F1 q"
        and r1: "mem_read mem1 q (gsz genv enc ty) = Some bs"
        and r3: "mem_read mem3 q (gsz genv enc ty) = Some bs"
        and dr0: "\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                    ptr_in F1 p \<and> mem_read mem3 p (snd (wr_range ty q bs)) \<noteq> None"
        by (rule anchored_descE)
      note dr = dr0[rule_format]
      have r2: "mem_read mem2 q (gsz genv enc ty) = Some bs" unfolding rd by (rule r1)
      show ?thesis
      proof (rule anchored_descI[OF pin2 False T ec r2 r3])
        fix p assume "desc_ptr enc bs = Some p" and "p \<noteq> MP_Null"
        from dr[OF this] show "ptr_in F2 p \<and> mem_read mem3 p (snd (wr_range ty q bs)) \<noteq> None"
          using ptr_in_mono[OF _ sub] by blast
      qed
    next
      case nac: False
      from a False nac obtain v where fz: "frozen F1 mem1 mem3 ty v q" by (rule anchored_frozenE)
      show ?thesis by (rule anchored_frozenI[OF frozen_shift[OF fz sub ag] False nac])
    qed
  qed
qed


section \<open>The data of a view\<close>

(* A part of what `anchored` says in its first two cases, in the form that
   the steps below use: a place of incomplete type is the place of a
   descriptor of an array of a complete element type (and not, say, of a
   record with a field of type T[]), and the data pointer of the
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

lemma data_anchored_type: "data_anchored mem ty q \<Longrightarrow> is_complete_type ty \<or> array_of_complete ty"
  unfolding data_anchored_def array_of_complete_def by blast

(* Anchoring gives it, in the first two cases. *)
lemma anchored_data:
  assumes a: "anchored F mem0 mem ty q" and ok: "is_complete_type ty \<or> array_of_complete ty"
  shows "data_anchored mem ty q"
proof (cases "is_complete_type ty")
  case True
  then show ?thesis by (rule data_anchored_complete)
next
  case False
  with ok have ac: "array_of_complete ty" by simp
  from a False ac obtain ety dims bs where T: "ty = CoreTy_Array ety dims" and ec: "is_complete_type ety"
    and pin: "ptr_in F q"
    and r0: "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and r1: "mem_read mem q (gsz genv enc ty) = Some bs"
    and dr0: "\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                ptr_in F p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None"
    by (rule anchored_descE)
  note dr = dr0[rule_format]
  have "mem_read mem p 0 \<noteq> None"
    if rb: "mem_read mem q (gsz genv enc ty) = Some b" and dp: "desc_ptr enc b = Some p" and nn: "p \<noteq> MP_Null"
    for b p
  proof -
    from rb r1 have b: "b = bs" by simp
    from dr[OF dp[unfolded b] nn] obtain data where "mem_read mem p (snd (wr_range ty q bs)) = Some data"
      by blast
    from mem_read_sub[OF this, of 0 0] show ?thesis by simp
  qed
  then show ?thesis unfolding data_anchored_def using T ec by blast
qed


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
  have ec: "is_complete_type ety" by (rule data_anchored_elem[OF da])
  from anc inc array_of_completeI[OF ec] obtain ety0 dims0 bs where T0: "?T = CoreTy_Array ety0 dims0"
    and ec0: "is_complete_type ety0"
    and pin0: "ptr_in G q1"
    and r1: "mem_read mem q1 (gsz genv enc ?T) = Some bs"
    and r3: "mem_read mem3 q1 (gsz genv enc ?T) = Some bs"
    and dr0: "\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                ptr_in G p \<and> mem_read mem3 p (snd (wr_range ?T q1 bs)) \<noteq> None"
    by (rule anchored_descE)
  note dr = dr0[rule_format]
  from r1 rd1 have bs: "bs = bs1" by simp
  have wr: "wr_range ?T q1 bs1 = (p, ?esz * sizes_count sizes)" by (rule wr_range_desc[OF inc dp ds])
  have pnn: "p \<noteq> MP_Null" using rde by (cases p) (simp_all add: mem_read_def)
  have r3e: "mem_read mem3 (ptr_off p ?eo) ?esz \<noteq> None"
  proof -
    from dr[unfolded bs, OF dp pnn] have "mem_read mem3 p (?esz * sizes_count sizes) \<noteq> None"
      unfolding wr by simp
    then obtain data where Some: "mem_read mem3 p (?esz * sizes_count sizes) = Some data" by blast
    have "mem_read mem3 (ptr_off p ?eo) ?esz = Some (slice ?eo ?esz data)"
      by (rule mem_read_sub[OF Some elem_offset_bound[OF ib]])
    then show ?thesis by simp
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
    have ee: "empty_array ?T2 = empty_array ?T1"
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
      with True show ?thesis by simp
    qed
    have wr: "wr_range ?T2 q1 b = wr_range ?T1 q1 b" for b
      unfolding wr_range_def gs cc ee CoreType.case len ..
    have anc2: "anchored G mem mem3 ?T2 q"
    proof (cases "is_complete_type ?T1")
      case cT1: True
      then have cT2: "is_complete_type ?T2" using cc by simp
      have "mem_read mem3 q (gsz genv enc ?T2) \<noteq> None"
        unfolding qq gs by (rule anchored_completeD(2)[OF anc cT1])
      then show ?thesis by (rule anchored_completeI[OF pin cT2])
    next
      case i1: False
      then have i2: "\<not> is_complete_type ?T2" using cc by simp
      from anc i1 array_of_completeI[OF ec] obtain ety0 dims0 b0 where T0: "?T1 = CoreTy_Array ety0 dims0" and ec0: "is_complete_type ety0"
        and pin0: "ptr_in G q1"
        and r1: "mem_read mem q1 (gsz genv enc ?T1) = Some b0"
        and r3: "mem_read mem3 q1 (gsz genv enc ?T1) = Some b0"
        and dr0: "\<forall>p. desc_ptr enc b0 = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                    ptr_in G p \<and> mem_read mem3 p (snd (wr_range ?T1 q1 b0)) \<noteq> None"
        by (rule anchored_descE)
      note dr = dr0[rule_format]
      show ?thesis
        by (rule anchored_descI[OF pin i2 refl ec r1[folded gs qq] r3[folded gs qq]])
           (unfold qq wr, rule dr; assumption)
    qed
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
      have anc2: "anchored G mem mem3 ?T2 q"
      proof (rule anchored_descI[OF pin i2 refl ec rdd2 rdd3])
        fix p assume dpp: "desc_ptr enc bsd = Some p" and pn: "p \<noteq> MP_Null"
        from dpp dp pn have p: "p = q1" and nz: "dims_count dims \<noteq> 0" by (auto split: if_splits)
        from r31[unfolded gs1] show "ptr_in G p \<and> mem_read mem3 p (snd (wr_range ?T2 q bsd)) \<noteq> None"
          unfolding wr p using pin1 nz by simp
      qed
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
      from anc i1 array_of_completeI[OF ec] obtain ety0 dims0 b0 where T0: "?T1 = CoreTy_Array ety0 dims0" and ec0: "is_complete_type ety0"
        and pin0: "ptr_in G q1"
        and r1: "mem_read mem q1 (gsz genv enc ?T1) = Some b0"
        and r3: "mem_read mem3 q1 (gsz genv enc ?T1) = Some b0"
        and dr0: "\<forall>p. desc_ptr enc b0 = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                    ptr_in G p \<and> mem_read mem3 p (snd (wr_range ?T1 q1 b0)) \<noteq> None"
        by (rule anchored_descE)
      note dr = dr0[rule_format]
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
          using dr[unfolded b0, OF dp qnn] unfolding wr gs2 by simp
        have anc2: "anchored G mem mem3 ?T2 q" by (rule anchored_completeI[OF pin cT2 r3q])
        show ?thesis using stp3 anc2 da2 by blast
      qed
    qed
  qed
qed



section \<open>The walk from a place that is anchored or frozen\<close>

(* What the walk of ref_addr carries along an lvalue, in every later
   memory: the place is anchored at a type of the first two cases (with
   data_anchored), or it is frozen with the value that the walk has at
   that point. A walk that starts in a mutable cell stays in the first
   alternative, and one that starts at a frozen place stays in the second;
   the lemmas need not know which. *)
definition walk_anch :: "nat set \<Rightarrow> MMem \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MPtr \<Rightarrow> bool" where
  "walk_anch F mem0 mem ty v q \<longleftrightarrow>
     (anchored F mem0 mem ty q \<and> data_anchored mem ty q) \<or> frozen F mem0 mem ty v q"

(* At the base: an anchored place, with the value that is there. *)
lemma anchored_walk:
  assumes anc: "anchored F mem0 mem ty q" and rd: "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem0 ty v bs"
  shows "walk_anch F mem0 mem ty v q"
proof (cases "is_complete_type ty \<or> array_of_complete ty")
  case True
  then show ?thesis unfolding walk_anch_def using anc anchored_data[OF anc] by blast
next
  case False
  then have nc: "\<not> is_complete_type ty" and nac: "\<not> array_of_complete ty" by simp_all
  from anc nc nac obtain v' where fz: "frozen F mem0 mem ty v' q" by (rule anchored_frozenE)
  show ?thesis unfolding walk_anch_def using frozen_value[OF fz rd rep] by blast
qed

(* At the end. *)
lemma walk_anchored: "walk_anch F mem0 mem ty v q \<Longrightarrow> anchored F mem0 mem ty q"
  unfolding walk_anch_def using frozen_anchored by blast

lemma walk_anch_shift:
  assumes wa: "walk_anch F1 mem1 mem3 ty v q" and sub: "F1 \<subseteq> F2" and ag: "mem_agree F1 mem1 mem2"
  shows "walk_anch F2 mem2 mem3 ty v q"
  using wa anchored_shift[OF _ sub ag] frozen_shift[OF _ sub ag] unfolding walk_anch_def by blast

(* The steps. In each, the first alternative is the anchor_step lemma and
   the second is frozen_step. *)
lemma walk_step_here:
  assumes stp: "step_place G genv enc mem T1 q1 s q"
    and tps: "type_at_path genv T1 [s] = Some T2"
    and rd: "mem_read mem q1 (gsz genv enc T1) = Some bs" and rep: "rep_val genv enc hmap mem T1 v1 bs"
    and sg: "step_get v1 s = Some v"
    and nocast: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
    and fx: "\<forall>ety dims. T1 = CoreTy_Array ety dims \<longrightarrow> dims_all_fixed dims"
    and wa: "walk_anch G mem mem3 T1 v1 q1"
  shows "step_place G genv enc mem3 T1 q1 s q \<and> walk_anch G mem mem3 T2 v q"
proof -
  from wa have "(anchored G mem mem3 T1 q1 \<and> data_anchored mem3 T1 q1) \<or> frozen G mem mem3 T1 v1 q1"
    unfolding walk_anch_def .
  then show ?thesis
  proof
    assume "anchored G mem mem3 T1 q1 \<and> data_anchored mem3 T1 q1"
    then have anc: "anchored G mem mem3 T1 q1" and da: "data_anchored mem3 T1 q1" by simp_all
    from anchor_step_here[OF stp tps rd rep sg nocast fx anc da] show ?thesis
      unfolding walk_anch_def by blast
  next
    assume fz: "frozen G mem mem3 T1 v1 q1"
    have nn: "(\<exists>elemTy dims dims'. T1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
                 \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims')
              \<longrightarrow> ranges_agree mem mem3 {(q, gsz genv enc T2)}"
      using nocast by blast
    from frozen_step[OF stp tps sg fz nn] show ?thesis unfolding walk_anch_def by blast
  qed
qed

lemma walk_step_desc:
  assumes stp: "step_place G genv enc mem (CoreTy_Array ety dims) q1 (LVPath_ArrayProj idx) q"
    and tps: "type_at_path genv (CoreTy_Array ety dims) [LVPath_ArrayProj idx] = Some ety"
    and sg: "step_get v1 (LVPath_ArrayProj idx) = Some v"
    and nfx: "\<not> dims_all_fixed dims" and inc: "\<not> is_complete_type (CoreTy_Array ety dims)"
    and wa: "walk_anch G mem mem3 (CoreTy_Array ety dims) v1 q1"
  shows "step_place G genv enc mem3 (CoreTy_Array ety dims) q1 (LVPath_ArrayProj idx) q
         \<and> walk_anch G mem mem3 ety v q"
proof -
  let ?T = "CoreTy_Array ety dims"
  from wa have "(anchored G mem mem3 ?T q1 \<and> data_anchored mem3 ?T q1) \<or> frozen G mem mem3 ?T v1 q1"
    unfolding walk_anch_def .
  then show ?thesis
  proof
    assume "anchored G mem mem3 ?T q1 \<and> data_anchored mem3 ?T q1"
    then have anc: "anchored G mem mem3 ?T q1" and da: "data_anchored mem3 ?T q1" by simp_all
    from anchor_step_desc[OF stp nfx inc anc da] show ?thesis unfolding walk_anch_def by blast
  next
    assume fz: "frozen G mem mem3 ?T v1 q1"
    have nn: "(\<exists>elemTy dims0 dims'. ?T = CoreTy_Array elemTy dims0 \<and> LVPath_ArrayProj idx = LVPath_ArrayCast dims'
                 \<and> dims_all_fixed dims0 \<and> \<not> dims_all_fixed dims')
              \<longrightarrow> ranges_agree mem mem3 {(q, gsz genv enc ety)}"
      by simp
    from frozen_step[OF stp tps sg fz nn] show ?thesis unfolding walk_anch_def by blast
  qed
qed

(* The descriptor that a cast of a fixed array to a descriptor type makes
   is in a set of blocks on which the two memories agree (the new blocks). *)
lemma walk_step_cast:
  assumes stp: "step_place G genv enc mem (CoreTy_Array ety dims) q1 (LVPath_ArrayCast dims') q"
    and tps: "type_at_path genv (CoreTy_Array ety dims) [LVPath_ArrayCast dims'] = Some (CoreTy_Array ety dims')"
    and rd: "mem_read mem q1 (gsz genv enc (CoreTy_Array ety dims)) = Some bs"
    and rep: "rep_val genv enc hmap mem (CoreTy_Array ety dims) v1 bs"
    and sg: "step_get v1 (LVPath_ArrayCast dims') = Some v"
    and wk: "array_dims_well_kinded dims" and wk': "array_dims_well_kinded dims'"
    and na: "\<not> allocatable_dims dims" and na': "\<not> allocatable_dims dims'"
    and wa: "walk_anch G mem mem3 (CoreTy_Array ety dims) v1 q1"
    and new: "dims_all_fixed dims \<longrightarrow> \<not> dims_all_fixed dims' \<longrightarrow> (\<exists>S. ptr_in S q \<and> mem_agree S mem mem3)"
  shows "step_place G genv enc mem3 (CoreTy_Array ety dims) q1 (LVPath_ArrayCast dims') q
         \<and> walk_anch G mem mem3 (CoreTy_Array ety dims') v q"
proof -
  let ?T1 = "CoreTy_Array ety dims" and ?T2 = "CoreTy_Array ety dims'"
  from wa have "(anchored G mem mem3 ?T1 q1 \<and> data_anchored mem3 ?T1 q1) \<or> frozen G mem mem3 ?T1 v1 q1"
    unfolding walk_anch_def .
  then show ?thesis
  proof
    assume "anchored G mem mem3 ?T1 q1 \<and> data_anchored mem3 ?T1 q1"
    then have anc: "anchored G mem mem3 ?T1 q1" and da: "data_anchored mem3 ?T1 q1" by simp_all
    have new1: "\<forall>n. mem_read mem3 q n = mem_read mem q n"
      if "dims_all_fixed dims" and "\<not> dims_all_fixed dims'"
    proof
      fix n
      from new that obtain S where pin: "ptr_in S q" and ag: "mem_agree S mem mem3" by blast
      show "mem_read mem3 q n = mem_read mem q n" by (rule mem_read_agree_in[OF ag pin])
    qed
    from anchor_step_cast[OF stp rd rep sg wk wk' na na' anc da new1] show ?thesis
      unfolding walk_anch_def by blast
  next
    assume fz: "frozen G mem mem3 ?T1 v1 q1"
    have nn: "(\<exists>elemTy dims0 dims0'. ?T1 = CoreTy_Array elemTy dims0 \<and> LVPath_ArrayCast dims' = LVPath_ArrayCast dims0'
                 \<and> dims_all_fixed dims0 \<and> \<not> dims_all_fixed dims0')
              \<longrightarrow> ranges_agree mem mem3 {(q, gsz genv enc ?T2)}"
    proof
      assume "\<exists>elemTy dims0 dims0'. ?T1 = CoreTy_Array elemTy dims0 \<and> LVPath_ArrayCast dims' = LVPath_ArrayCast dims0'
                 \<and> dims_all_fixed dims0 \<and> \<not> dims_all_fixed dims0'"
      then have "dims_all_fixed dims" and "\<not> dims_all_fixed dims'" by simp_all
      with new obtain S where pin: "ptr_in S q" and ag: "mem_agree S mem mem3" by blast
      show "ranges_agree mem mem3 {(q, gsz genv enc ?T2)}"
        by (rule mem_agree_ranges[OF ag]) (use pin in auto)
    qed
    from frozen_step[OF stp tps sg fz nn] show ?thesis unfolding walk_anch_def by blast
  qed
qed

(* Along a whole path. A cast from a fixed to a descriptor type on the way
   makes a descriptor that is outside the frozen value (in a block that the
   walk allocated), so the two memories have to agree on each such
   descriptor; every other place of the walk is inside the bytes and the
   ranges of the frozen value. *)
lemma frozen_place_of:
  assumes fz: "frozen G mem mem' ty v q0"
  shows "place_of G genv enc mem ty q0 path q \<Longrightarrow> get_value_at_path v path = Inr v'
         \<Longrightarrow> type_at_path genv ty path = Some ty'
         \<Longrightarrow> \<forall>pre s post q1 T1 T2. path = pre @ s # post \<longrightarrow> place_of G genv enc mem ty q0 (pre @ [s]) q1
                 \<longrightarrow> type_at_path genv ty pre = Some T1 \<longrightarrow> type_at_path genv T1 [s] = Some T2
                 \<longrightarrow> (\<exists>elemTy dims dims'. T1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
                         \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims')
                 \<longrightarrow> ranges_agree mem mem' {(q1, gsz genv enc T2)}
         \<Longrightarrow> place_of G genv enc mem' ty q0 path q \<and> frozen G mem mem' ty' v' q"
proof (induction path arbitrary: q v' ty' rule: rev_induct)
  case Nil
  then show ?case using fz by simp
next
  case (snoc x xs)
  note pl = snoc.prems(1) and gv = snoc.prems(2) and tp = snoc.prems(3) and new = snoc.prems(4)
  from pl[unfolded place_of_snoc] obtain q1 ty1 ty2 where pl1: "place_of G genv enc mem ty q0 xs q1"
    and tp1: "type_at_path genv ty xs = Some ty1"
    and stp: "step_place G genv enc mem ty1 q1 x q" and tps: "type_at_path genv ty1 [x] = Some ty2"
    by blast
  from gv[unfolded get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path v xs = Inr v1"
    and sg: "step_get v1 x = Some v'" by blast
  have t2: "ty' = ty2" using tp tp1 tps by (simp add: PlaceOf.type_at_path_append)
  have new1: "\<forall>pre s post q1 T1 T2. xs = pre @ s # post \<longrightarrow> place_of G genv enc mem ty q0 (pre @ [s]) q1
                 \<longrightarrow> type_at_path genv ty pre = Some T1 \<longrightarrow> type_at_path genv T1 [s] = Some T2
                 \<longrightarrow> (\<exists>elemTy dims dims'. T1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
                         \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims')
                 \<longrightarrow> ranges_agree mem mem' {(q1, gsz genv enc T2)}"
  proof (intro allI impI)
    fix pre s post qa T1 T2
    assume e: "xs = pre @ s # post" and a: "place_of G genv enc mem ty q0 (pre @ [s]) qa"
      and b: "type_at_path genv ty pre = Some T1" and c: "type_at_path genv T1 [s] = Some T2"
      and dd: "\<exists>elemTy dims dims'. T1 = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
                 \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims'"
    have e': "xs @ [x] = pre @ s # (post @ [x])" unfolding e by simp
    show "ranges_agree mem mem' {(qa, gsz genv enc T2)}" by (rule new[rule_format, OF e' a b c dd])
  qed
  from snoc.IH[OF pl1 gv1 tp1 new1] have pl1': "place_of G genv enc mem' ty q0 xs q1"
    and fz1: "frozen G mem mem' ty1 v1 q1" by simp_all
  have nn: "(\<exists>elemTy dims dims'. ty1 = CoreTy_Array elemTy dims \<and> x = LVPath_ArrayCast dims'
                 \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims')
            \<longrightarrow> ranges_agree mem mem' {(q, gsz genv enc ty2)}"
  proof
    assume dd: "\<exists>elemTy dims dims'. ty1 = CoreTy_Array elemTy dims \<and> x = LVPath_ArrayCast dims'
                 \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims'"
    have e': "xs @ [x] = xs @ x # []" by simp
    show "ranges_agree mem mem' {(q, gsz genv enc ty2)}" by (rule new[rule_format, OF e' pl tp1 tps dd])
  qed
  note S = frozen_step[OF stp tps sg fz1 nn]
  have "place_of G genv enc mem' ty q0 (xs @ [x]) q"
    unfolding place_of_snoc using pl1' tp1 S(1) tps by blast
  with S(2) show ?case unfolding t2 by simp
qed

end

end
