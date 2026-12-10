theory SimRefApart
  imports SimRefWalk SimStmtBindRef SimStmtPlace
begin

(* ========================================================================== *)
(* Stage 6c: the pointer of a new reference is apart from the write set       *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* The declaration `ref x = lv` has to establish the clause ptrs_apart of
   the statement invariant for the pointer variable of x (SimClaims.thy,
   clause 8). The pointer is the address of lv: a walk from the pointer q0
   of the base variable of lv (lvalue_walk, SimRefWalk.thy).

    - The base is read-only (a const local, a global). Then q0 is protected
      (the base's own clause when it is a pointer variable; the sharing
      clause of its cell or global when it is a buffer or a scalar), and a
      part of a protected value is protected: its bytes and the ranges that
      it reads are inside those of the whole (step_place_ranges). The one
      exception is the descriptor that a cast of a fixed array makes: it is
      in a block that the statements of the declaration allocated
      (place_ofT), which is newer than everything in the write set.
    - The base can be written. Then only a pointer at an incomplete type
      has to be apart (the descriptor of a view). The type of a mutable
      cell is complete, and so is the type at every path of it up to array
      casts; so the walk ends with casts, and either one of them is a cast
      of a fixed array (the descriptor is new), or all of them are casts
      between descriptor types and the pointer is that of the base variable,
      itself a view (its own clause). A cast of an array with an allocatable
      dimension, whose descriptor is inside the cell, does not occur: the
      generator refuses such a declaration (casts_alloc).

   For a lazy reference the clause is about the pointer variable at the
   root of its tree, which is that of the base variable (freeze_lazy_base). *)


section \<open>Helpers\<close>

lemma dims_nf_na_unknown:
  assumes "\<not> dims_all_fixed dims" and "\<not> allocatable_dims dims"
  shows "\<not> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims"
proof -
  from assms(1) obtain d0 where d0: "d0 \<in> set dims" and c: "dim_category d0 \<noteq> DimCat_Fixed"
    by (auto simp: dims_all_fixed_def list_all_iff)
  from assms(2) d0 have a: "d0 \<noteq> CoreDim_Allocatable" by (auto simp: allocatable_dims_def list_ex_iff)
  from c a have "d0 = CoreDim_Unknown" by (cases d0) simp_all
  with d0 show ?thesis by (auto simp: list_all_iff)
qed

(* A range that is apart from a write set: disjoint from its ranges, and in
   none of its blocks. *)
definition rg_apart :: "(MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> MPtr \<times> nat \<Rightarrow> bool" where
  "rg_apart R X rg' \<longleftrightarrow>
     (\<forall>rg \<in> R. ptr_regions_disjoint rg' rg) \<and> (\<forall>b off. fst rg' = MP_Addr b off \<longrightarrow> b \<notin> X)"

(* What lies inside ranges that are apart is apart. *)
lemma rg_apart_covered:
  assumes cov: "covered Rs C" and ap: "\<forall>rg' \<in> C. rg_apart R X rg'"
  shows "\<forall>rg' \<in> Rs. rg_apart R X rg'"
proof
  fix rg' assume rin: "rg' \<in> Rs"
  obtain p n where rg': "rg' = (p, n)" by (cases rg')
  show "rg_apart R X rg'"
  proof (cases p)
    case MP_Null
    then show ?thesis unfolding rg' rg_apart_def ptr_regions_disjoint_def by simp
  next
    case (MP_Addr b off)
    from cov[unfolded covered_def] rin[unfolded rg' MP_Addr] obtain off0 n0 where
      c: "(MP_Addr b off0, n0) \<in> C" and l1: "off0 \<le> off" and l2: "off + n \<le> off0 + n0" by fastforce
    from ap c have A: "rg_apart R X (MP_Addr b off0, n0)" by blast
    show ?thesis
      unfolding rg' MP_Addr rg_apart_def
    proof (intro conjI ballI allI impI)
      fix rg assume "rg \<in> R"
      with A have "ptr_regions_disjoint (MP_Addr b off0, n0) rg" unfolding rg_apart_def by blast
      then show "ptr_regions_disjoint (MP_Addr b off, n) rg"
        using l1 l2 unfolding ptr_regions_disjoint_def by (auto split: MPtr.splits)
    next
      fix b' off' assume "fst (MP_Addr b off, n) = MP_Addr b' off'"
      then have "b' = b" by simp
      with A show "b' \<notin> X" unfolding rg_apart_def by simp
    qed
  qed
qed

(* The root of the tree that freeze_lvalue builds is that of the base
   variable: the root of its tree when it is lazy, and the variable's own
   representation, with its static type, otherwise. *)
lemma freeze_base_rep:
  "freeze_lvalue cg lv s = Inr ((S, ll), s') \<Longrightarrow> lvalue_base_name lv = Some y
   \<Longrightarrow> \<exists>rep sty. fmlookup (CG_Vars cg) y = Some rep
                 \<and> core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty
                 \<and> (\<forall>lly. rep = VR_Lazy lly \<longrightarrow> ll_base ll = ll_base lly \<and> ll_base_ty ll = ll_base_ty lly)
                 \<and> ((\<forall>lly. rep \<noteq> VR_Lazy lly) \<longrightarrow> ll_base ll = rep \<and> ll_base_ty ll = sty)"
proof (induction lv arbitrary: s S ll s' rule: lvalue_base_name.induct)
  case (1 x)
  from "1.prems"(2) have y: "y = x" by simp
  from "1.prems"(1) obtain ty rep where ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty"
    and lk: "fmlookup (CG_Vars cg) x = Some rep"
    and r: "(case rep of VR_Lazy ll0 \<Rightarrow> ([], ll0) | _ \<Rightarrow> ([], LL_Base rep ty)) = (S, ll)"
    by (auto simp: freeze_lvalue.simps ty_of_Inr lookup_var_Inr cg_return_def elim!: cg_bind_InrE
             split: VarRep.splits)
  from r have "(\<forall>lly. rep = VR_Lazy lly \<longrightarrow> ll_base ll = ll_base lly \<and> ll_base_ty ll = ll_base_ty lly)
               \<and> ((\<forall>lly. rep \<noteq> VR_Lazy lly) \<longrightarrow> ll_base ll = rep \<and> ll_base_ty ll = ty)"
    by (cases rep) auto
  with ty lk show ?case unfolding y by blast
next
  case (2 t f)
  from "2.prems"(1) have "\<exists>s1 S1 ll1 s1'. freeze_lvalue cg t s1 = Inr ((S1, ll1), s1')
                            \<and> ll_base ll = ll_base ll1 \<and> ll_base_ty ll = ll_base_ty ll1"
    by (auto simp: freeze_lvalue.simps cg_return_def elim!: cg_bind_InrE split: prod.splits; blast)
  then obtain s1 S1 ll1 s1' where f1: "freeze_lvalue cg t s1 = Inr ((S1, ll1), s1')"
    and e: "ll_base ll = ll_base ll1" "ll_base_ty ll = ll_base_ty ll1" by blast
  from "2.IH"[OF f1] "2.prems"(2) show ?case unfolding e by simp
next
  case (3 t c)
  from "3.prems"(1) have "\<exists>s1 S1 ll1 s1'. freeze_lvalue cg t s1 = Inr ((S1, ll1), s1')
                            \<and> ll_base ll = ll_base ll1 \<and> ll_base_ty ll = ll_base_ty ll1"
    by (auto simp: freeze_lvalue.simps cg_return_def elim!: cg_bind_InrE split: prod.splits; blast)
  then obtain s1 S1 ll1 s1' where f1: "freeze_lvalue cg t s1 = Inr ((S1, ll1), s1')"
    and e: "ll_base ll = ll_base ll1" "ll_base_ty ll = ll_base_ty ll1" by blast
  from "3.IH"[OF f1] "3.prems"(2) show ?case unfolding e by simp
next
  case (4 t idxs)
  from "4.prems"(1) have "\<exists>s1 S1 ll1 s1'. freeze_lvalue cg t s1 = Inr ((S1, ll1), s1')
                            \<and> ll_base ll = ll_base ll1 \<and> ll_base_ty ll = ll_base_ty ll1"
    by (auto simp: freeze_lvalue.simps cg_return_def elim!: cg_bind_InrE split: prod.splits; blast)
  then obtain s1 S1 ll1 s1' where f1: "freeze_lvalue cg t s1 = Inr ((S1, ll1), s1')"
    and e: "ll_base ll = ll_base ll1" "ll_base_ty ll = ll_base_ty ll1" by blast
  from "4.IH"[OF f1] "4.prems"(2) show ?case unfolding e by simp
next
  case (5 ty t)
  from "5.prems"(2) have arr: "is_array_type ty" and base1: "lvalue_base_name t = Some y"
    by (auto split: if_splits)
  from "5.prems"(1) arr have "\<exists>s1 S1 ll1 s1'. freeze_lvalue cg t s1 = Inr ((S1, ll1), s1')
                            \<and> ll_base ll = ll_base ll1 \<and> ll_base_ty ll = ll_base_ty ll1"
    by (auto simp: freeze_lvalue.simps cg_return_def elim!: cg_bind_InrE split: prod.splits; blast)
  then obtain s1 S1 ll1 s1' where f1: "freeze_lvalue cg t s1 = Inr ((S1, ll1), s1')"
    and e: "ll_base ll = ll_base ll1" "ll_base_ty ll = ll_base_ty ll1" by blast
  from "5.IH"[OF arr f1 base1] show ?case unfolding e .
qed simp_all


context codegen_sim
begin

section \<open>The types along a path of a mutable cell\<close>

(* A type that a path of a mutable cell can lead to. *)
definition okty :: "CoreType \<Rightarrow> bool" where
  "okty ty \<longleftrightarrow> is_complete_type ty \<or> array_of_complete ty"

lemma okty_step:
  assumes ok: "okty ty" and tp: "type_at_path genv ty [s] = Some ty1"
  shows "okty ty1"
proof (cases "\<exists>dims'. s = LVPath_ArrayCast dims'")
  case True
  then obtain dims' where s: "s = LVPath_ArrayCast dims'" by blast
  from tp[unfolded s] obtain ety dims where ty: "ty = CoreTy_Array ety dims" and ty1: "ty1 = CoreTy_Array ety dims'"
    by (cases ty) (auto split: if_splits)
  from ok have "is_complete_type ety" unfolding okty_def ty by auto
  then show ?thesis unfolding okty_def ty1 by simp
next
  case False
  then have ns: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" by blast
  show ?thesis
  proof (cases "is_complete_type ty")
    case True
    show ?thesis unfolding okty_def using type_at_step_complete[OF True tp ns] by simp
  next
    case nc: False
    with ok obtain ety dims where ty: "ty = CoreTy_Array ety dims" and ce: "is_complete_type ety"
      unfolding okty_def array_of_complete_def by blast
    from tp[unfolded ty] ns have "ty1 = ety" by (cases s) (auto split: if_splits)
    with ce show ?thesis unfolding okty_def by simp
  qed
qed

lemma okty_path:
  "okty ty \<Longrightarrow> type_at_path genv ty path = Some ty' \<Longrightarrow> okty ty'"
proof (induction path arbitrary: ty)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from Cons.prems(2) obtain ty1 where t1: "type_at_path genv ty [s] = Some ty1"
    and t2: "type_at_path genv ty1 rest = Some ty'"
    by (simp add: type_at_path_Cons1[of genv ty s rest] split: option.splits)
  show ?case by (rule Cons.IH[OF okty_step[OF Cons.prems(1) t1] t2])
qed

(* A walk that ends at an incomplete type, with no cast of an allocatable
   array: its last place is the descriptor of a view that the walk made, or
   it is the first place, at an incomplete type of the same size (the walk
   is casts between descriptor types). *)
lemma view_end:
  assumes ok: "okty tyb"
    and rd0: "mem_read mem q0 (gsz genv enc tyb) = Some bs0" and rep0: "rep_val genv enc hmap mem tyb vb bs0"
  shows "place_ofT T G genv enc mem tyb q0 rest q \<Longrightarrow> type_at_path genv tyb rest = Some ty
         \<Longrightarrow> get_value_at_path vb rest = Inr v \<Longrightarrow> \<not> is_complete_type ty \<Longrightarrow> no_alloc_cast genv tyb rest
         \<Longrightarrow> ptr_in T q \<or> (q = q0 \<and> \<not> is_complete_type tyb \<and> gsz genv enc ty = gsz genv enc tyb)"
proof (induction rest arbitrary: q ty v rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc s xs)
  note pl = snoc.prems(1) and tp = snoc.prems(2) and gv = snoc.prems(3) and nc = snoc.prems(4)
    and nac = snoc.prems(5)
  from pl[unfolded place_ofT_snoc] obtain q1 ty1 ty2 where pl1: "place_ofT T G genv enc mem tyb q0 xs q1"
    and tp1: "type_at_path genv tyb xs = Some ty1"
    and stp: "step_place G genv enc mem ty1 q1 s q" and vw: "view_step ty1 s \<longrightarrow> ptr_in T q"
    and tps: "type_at_path genv ty1 [s] = Some ty2" by blast
  have t2: "ty2 = ty" using tp tp1 tps by (simp add: PlaceOf.type_at_path_append)
  from gv[unfolded get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path vb xs = Inr v1"
    and sg: "step_get v1 s = Some v" by blast
  note N = nac[unfolded no_alloc_cast_snoc]
  have ok1: "okty ty1" by (rule okty_path[OF ok tp1])
  show ?case
  proof (cases "\<exists>dims'. s = LVPath_ArrayCast dims'")
    case False
    then have ns: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" by blast
    have "is_complete_type ty"
    proof (cases "is_complete_type ty1")
      case True
      show ?thesis using type_at_step_complete[OF True tps ns] t2 by simp
    next
      case False
      with ok1 obtain ety dims where ty1: "ty1 = CoreTy_Array ety dims" and ce: "is_complete_type ety"
        unfolding okty_def array_of_complete_def by blast
      from tps[unfolded ty1] ns have "ty2 = ety" by (cases s) (auto split: if_splits)
      with ce t2 show ?thesis by simp
    qed
    with nc show ?thesis by simp
  next
    case True
    then obtain dims' where s: "s = LVPath_ArrayCast dims'" by blast
    from tps[unfolded s] obtain ety dims where ty1: "ty1 = CoreTy_Array ety dims"
      and ty2: "ty2 = CoreTy_Array ety dims'"
      by (cases ty1) (auto split: if_splits)
    from ok1 have ce: "is_complete_type ety" unfolding okty_def ty1 by auto
    from nc[folded t2] ce have un': "\<not> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims'" unfolding ty2 by simp
    then have nf': "\<not> dims_all_fixed dims'" using dims_fixed_no_unknown by blast
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case True
      then have "view_step ty1 s" unfolding ty1 s using nf' by simp
      with vw show ?thesis by simp
    next
      case nf: False
      from stp[unfolded ty1 s step_place_cast] nf nf' have qq: "q = q1" by simp
      from N s tp1[unfolded ty1] have na: "\<not> allocatable_dims dims" by blast
      have nc1: "\<not> is_complete_type ty1" unfolding ty1 using dims_nf_na_unknown[OF nf na] by simp
      from place_of_sound[OF venc rep0 rd0 place_ofT_place_of[OF pl1] gv1] tp1 obtain bs1 where
        rep1: "rep_val genv enc hmap mem ty1 v1 bs1" by auto
      from sg[unfolded s] obtain al sizes elems where v1: "v1 = CV_Array al sizes elems" by (cases v1) auto
      from sg[unfolded s v1] have m': "sizes_match_dims sizes dims'" by (auto split: if_splits)
      have m: "sizes_match_dims sizes dims" by (rule rep_val_Desc_E[OF rep1[unfolded ty1 v1] nf])
      have len: "length dims' = length dims"
        using RepVal.sizes_match_dims_length[OF m] RepVal.sizes_match_dims_length[OF m'] by simp
      have g: "gsz genv enc ty = gsz genv enc ty1" unfolding t2[symmetric] ty2 ty1 using nf nf' len by simp
      from snoc.IH[OF pl1 tp1 gv1 nc1 N[THEN conjunct1]] show ?thesis unfolding qq g by blast
    qed
  qed
qed


section \<open>A part of a protected value is protected\<close>

(* The place q holds the value v at the type ty, and its bytes and the
   ranges that the representation reads are apart from the write set
   (prot_in, said of a place). As in prot_in, nothing is asked of where a
   place of no bytes of an empty fixed array type lies among the ranges of
   the write set; its block is in none of the write set's blocks. *)
definition prot_at :: "(MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MPtr \<Rightarrow> bool" where
  "prot_at R X mem ty v q \<longleftrightarrow>
     (\<exists>bs. mem_read mem q (gsz genv enc ty) = Some bs \<and> rep_val genv enc hmap mem ty v bs
         \<and> (placeless ty \<or> (\<forall>rg \<in> R. ptr_regions_disjoint (q, gsz genv enc ty) rg))
         \<and> \<not> ptr_in X q
         \<and> (\<forall>rg' \<in> reach_ranges genv enc mem ty v bs. rg_apart R X rg'))"

lemma prot_at_in:
  assumes "prot_at R X mem ty v (MP_Addr b off)"
  shows "prot_in R X mem ty v (b, off)"
proof -
  from assms obtain bs where rd: "mem_read mem (MP_Addr b off) (gsz genv enc ty) = Some bs"
    and own: "placeless ty \<or> (\<forall>rg \<in> R. ptr_regions_disjoint (MP_Addr b off, gsz genv enc ty) rg)"
    and nx: "\<not> ptr_in X (MP_Addr b off)"
    and ap: "\<forall>rg' \<in> reach_ranges genv enc mem ty v bs. rg_apart R X rg'"
    unfolding prot_at_def by blast
  have rp: "region_ptr (b, off) = MP_Addr b off" by (simp add: region_ptr_def)
  have rbytes: "region_bytes genv enc mem ty (b, off) = Some bs" unfolding region_bytes_def rp by (rule rd)
  have cr: "cell_ranges mem ty v (b, off) = reach_ranges genv enc mem ty v bs"
    unfolding cell_ranges_def rbytes by simp
  have crb: "cell_reach genv enc mem ty v (b, off) = reach_blocks genv enc mem ty v bs"
    unfolding cell_reach_def rbytes by simp
  show ?thesis
    unfolding prot_in_def cr crb rp
  proof (intro conjI ballI)
    fix rg assume "rg \<in> R"
    then show "placeless ty \<or> ptr_regions_disjoint (MP_Addr b off, gsz genv enc ty) rg" using own by blast
  next
    fix rg rg' assume "rg \<in> R" and "rg' \<in> reach_ranges genv enc mem ty v bs"
    then show "ptr_regions_disjoint rg' rg" using ap unfolding rg_apart_def by blast
  next
    show "fst (b, off) \<notin> X" using nx by simp
    show "reach_blocks genv enc mem ty v bs \<inter> X = {}"
    proof (rule ccontr)
      assume "reach_blocks genv enc mem ty v bs \<inter> X \<noteq> {}"
      then obtain b' where b': "b' \<in> reach_blocks genv enc mem ty v bs" and bx: "b' \<in> X" by blast
      from b'[unfolded reach_ranges_blocks] obtain off' n' where
        m: "(MP_Addr b' off', n') \<in> reach_ranges genv enc mem ty v bs" by blast
      from ap m have "rg_apart R X (MP_Addr b' off', n')" by blast
      with bx show False unfolding rg_apart_def by simp
    qed
  qed
qed

(* The other way; the value may be another one that the bytes represent
   (the ranges are determined by the bytes). *)
lemma prot_in_at:
  assumes pi: "prot_in R X mem ty v (b, off)"
    and rd: "mem_read mem (MP_Addr b off) (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem ty v bs" and rep': "rep_val genv enc hmap mem ty v' bs"
  shows "prot_at R X mem ty v' (MP_Addr b off)"
proof -
  have rp: "region_ptr (b, off) = MP_Addr b off" by (simp add: region_ptr_def)
  have rbytes: "region_bytes genv enc mem ty (b, off) = Some bs" unfolding region_bytes_def rp by (rule rd)
  have cr: "cell_ranges mem ty v (b, off) = reach_ranges genv enc mem ty v bs"
    unfolding cell_ranges_def rbytes by simp
  have crb: "cell_reach genv enc mem ty v (b, off) = reach_blocks genv enc mem ty v bs"
    unfolding cell_reach_def rbytes by simp
  have rr: "reach_ranges genv enc mem ty v' bs = reach_ranges genv enc mem ty v bs"
    by (rule reach_ranges_bytes[OF venc genv_tags rep' rep])
  note P = pi[unfolded prot_in_def cr crb rp]
  have o1: "placeless ty \<or> (\<forall>rg \<in> R. ptr_regions_disjoint (MP_Addr b off, gsz genv enc ty) rg)"
    using P by blast
  have o2: "\<not> ptr_in X (MP_Addr b off)" using P by simp
  have ap: "\<forall>rg' \<in> reach_ranges genv enc mem ty v' bs. rg_apart R X rg'"
  proof
    fix rg' assume "rg' \<in> reach_ranges genv enc mem ty v' bs"
    then have m: "rg' \<in> reach_ranges genv enc mem ty v bs" unfolding rr .
    show "rg_apart R X rg'"
      unfolding rg_apart_def
    proof (intro conjI ballI allI impI)
      fix rg assume "rg \<in> R"
      then show "ptr_regions_disjoint rg' rg" using P m by blast
    next
      fix b' off' assume f: "fst rg' = MP_Addr b' off'"
      then have "(MP_Addr b' off', snd rg') \<in> reach_ranges genv enc mem ty v bs"
        using m by (metis prod.collapse)
      then have "b' \<in> reach_blocks genv enc mem ty v bs" unfolding reach_ranges_blocks by blast
      with P show "b' \<notin> X" by blast
    qed
  qed
  show ?thesis unfolding prot_at_def using rd rep' o1 o2 ap by blast
qed

(* One step. T is the set of blocks in which the walk made its descriptors;
   it is apart from the write set. From a place of an empty fixed array type
   the only step is a cast: to an empty fixed array type again, at the same
   place, or to a descriptor type, whose descriptor is new; either way the
   value has no elements and its representation reads nothing. *)
lemma prot_at_step:
  assumes pa: "prot_at R X mem ty v q1"
    and stp: "step_place G genv enc mem ty q1 s q" and tps: "type_at_path genv ty [s] = Some ty'"
    and sg: "step_get v s = Some v'"
    and vw: "view_step ty s \<longrightarrow> ptr_in T q"
    and TR: "\<And>b off n. (MP_Addr b off, n) \<in> R \<Longrightarrow> b \<notin> T" and TX: "T \<inter> X = {}"
  shows "prot_at R X mem ty' v' q"
proof -
  from pa obtain bs where rd: "mem_read mem q1 (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem ty v bs"
    and own1: "placeless ty \<or> (\<forall>rg \<in> R. ptr_regions_disjoint (q1, gsz genv enc ty) rg)"
    and nx1: "\<not> ptr_in X q1"
    and apr: "\<forall>rg' \<in> reach_ranges genv enc mem ty v bs. rg_apart R X rg'"
    unfolding prot_at_def by blast
  from step_place_sound[OF venc rep rd stp tps sg] obtain bs' where
    rd': "mem_read mem q (gsz genv enc ty') = Some bs'" and rep': "rep_val genv enc hmap mem ty' v' bs'" by blast
  note C = step_place_ranges[OF venc rep rd stp tps sg rd']
  \<comment> \<open>a new descriptor is apart\<close>
  have newA: "rg_apart R X (q, n)" if "ptr_in T q" for n
  proof -
    from that obtain b off where q: "q = MP_Addr b off" and bT: "b \<in> T" by (rule ptr_in_AddrE)
    show ?thesis
      unfolding rg_apart_def q
    proof (intro conjI ballI allI impI)
      fix rg assume rg: "rg \<in> R"
      show "ptr_regions_disjoint (MP_Addr b off, n) rg"
      proof (cases "fst rg")
        case MP_Null
        then show ?thesis unfolding ptr_regions_disjoint_def by simp
      next
        case (MP_Addr b2 o2)
        then have "(MP_Addr b2 o2, snd rg) \<in> R" using rg by (metis prod.collapse)
        from TR[OF this] bT have "b \<noteq> b2" by blast
        then show ?thesis unfolding ptr_regions_disjoint_def MP_Addr by simp
      qed
    next
      fix b' off' assume "fst (MP_Addr b off, n) = MP_Addr b' off'"
      then show "b' \<notin> X" using bT TX by auto
    qed
  qed
  show ?thesis
  proof (cases "placeless ty")
    case npl: False
    with own1 have "\<forall>rg \<in> R. ptr_regions_disjoint (q1, gsz genv enc ty) rg" by blast
    with nx1 have ownA: "rg_apart R X (q1, gsz genv enc ty)" unfolding rg_apart_def by (cases q1) auto
    have ap: "\<forall>rg' \<in> insert (q1, gsz genv enc ty) (reach_ranges genv enc mem ty v bs). rg_apart R X rg'"
      using ownA apr by blast
    have a1: "\<forall>rg' \<in> reach_ranges genv enc mem ty' v' bs'. rg_apart R X rg'"
      by (rule rg_apart_covered[OF C(1) ap])
    have a2: "rg_apart R X (q, gsz genv enc ty')"
    proof (cases "view_step ty s")
      case True
      with vw have "ptr_in T q" by simp
      then show ?thesis by (rule newA)
    next
      case False
      have "\<forall>rg' \<in> {(q, gsz genv enc ty')}. rg_apart R X rg'"
        by (rule rg_apart_covered[OF C(2)[OF False[unfolded view_step_def]] ap])
      then show ?thesis by simp
    qed
    have b1: "\<forall>rg \<in> R. ptr_regions_disjoint (q, gsz genv enc ty') rg" using a2 unfolding rg_apart_def by blast
    have b2: "\<not> ptr_in X q" using a2 unfolding rg_apart_def by (cases q) auto
    show ?thesis unfolding prot_at_def using rd' rep' a1 b1 b2 by blast
  next
    case pl: True
    note cT = placelessD(1)[OF pl] and em = placelessD(2)[OF pl]
    from em obtain ety dims where ty: "ty = CoreTy_Array ety dims" and fx: "dims_all_fixed dims"
      and z: "dims_count dims = 0" unfolding empty_array_def by blast
    from empty_array_rep(5)[OF rep em] obtain al sizes where v: "v = CV_Array al sizes fmempty"
      and cnt: "sizes_count sizes = 0" by blast
    from sg[unfolded v] obtain dims' where s: "s = LVPath_ArrayCast dims'" by (cases s) simp_all
    from sg[unfolded v s] have m': "sizes_match_dims sizes dims'"
      and v': "v' = CV_Array (allocatable_dims dims') sizes fmempty" by (auto split: if_splits)
    from tps[unfolded ty s] have ty': "ty' = CoreTy_Array ety dims'" by (auto split: if_splits)
    have cE: "is_complete_type ety" using cT unfolding ty by simp
    show ?thesis
    proof (cases "dims_all_fixed dims'")
      case fx': True
      have sz: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF m' fx'])
      have "dims_count dims' = sizes_count sizes" unfolding sz by simp
      with cnt have z': "dims_count dims' = 0" by simp
      have em': "empty_array ty'" unfolding ty' using fx' z' by simp
      have pl': "placeless ty'" unfolding placeless_def using em' cE dims_fixed_no_unknown[OF fx'] unfolding ty' by simp
      from stp[unfolded ty s step_place_cast] fx fx' have qq: "q = q1" by simp
      have rr0: "reach_ranges genv enc mem ty' v' bs' = {}" by (rule empty_array_ranges[OF rep' em'])
      show ?thesis unfolding prot_at_def using rd' rep' pl' nx1[folded qq] rr0 by blast
    next
      case nf': False
      have "view_step ty s" unfolding ty s using fx nf' by simp
      with vw have qT: "ptr_in T q" by simp
      note A = newA[OF qT, of "gsz genv enc ty'"]
      have b1: "\<forall>rg \<in> R. ptr_regions_disjoint (q, gsz genv enc ty') rg" using A unfolding rg_apart_def by blast
      have b2: "\<not> ptr_in X q" using A unfolding rg_apart_def by (cases q) auto
      \<comment> \<open>the descriptor of an array with no elements has the null pointer\<close>
      have "\<exists>p. take (enc_ptr_size enc) bs' = encode_ptr enc p \<and> p = MP_Null"
      proof (rule rep_val_Desc_E[OF rep'[unfolded ty' v'] nf'])
        fix p assume tk: "take (enc_ptr_size enc) bs' = encode_ptr enc p"
          and nl: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
        from nl[OF cnt] tk show ?thesis by blast
      qed
      then have tk: "take (enc_ptr_size enc) bs' = encode_ptr enc MP_Null" by blast
      have dp: "desc_ptr enc bs' = Some MP_Null" by (rule desc_ptr_of_take[OF venc tk])
      have "reach_blocks genv enc mem ty' v' bs' = {}" unfolding ty' v' using nf' dp by (simp add: desc_ptr_def)
      then have rr0: "reach_ranges genv enc mem ty' v' bs' = {}" by (rule reach_ranges_empty)
      show ?thesis unfolding prot_at_def using rd' rep' b1 b2 rr0 by blast
    qed
  qed
qed

(* Along a walk. *)
lemma prot_at_walk:
  assumes TR: "\<And>b off n. (MP_Addr b off, n) \<in> R \<Longrightarrow> b \<notin> T" and TX: "T \<inter> X = {}"
  shows "place_ofT T G genv enc mem ty q0 path q \<Longrightarrow> prot_at R X mem ty v q0
         \<Longrightarrow> get_value_at_path v path = Inr v' \<Longrightarrow> type_at_path genv ty path = Some ty'
         \<Longrightarrow> prot_at R X mem ty' v' q"
proof (induction path arbitrary: ty q0 v)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from Cons.prems(1) obtain q1 ty1 where stp: "step_place G genv enc mem ty q0 s q1"
    and vw: "view_step ty s \<longrightarrow> ptr_in T q1"
    and t1: "type_at_path genv ty [s] = Some ty1"
    and pl: "place_ofT T G genv enc mem ty1 q1 rest q" by auto
  from Cons.prems(3)[unfolded get_value_at_path_Cons] obtain v1 where sg: "step_get v s = Some v1"
    and gv: "get_value_at_path v1 rest = Inr v'" by blast
  have t2: "type_at_path genv ty1 rest = Some ty'"
    using Cons.prems(4)[unfolded type_at_path_Cons1_Some[OF t1]] .
  have p1: "prot_at R X mem ty1 v1 q1"
    by (rule prot_at_step[OF Cons.prems(2) stp t1 sg vw TR TX])
  show ?case by (rule Cons.IH[OF pl p1 gv t2])
qed

(* A protected place is apart, whatever the flag and the type. *)
lemma prot_at_apart:
  fixes ms :: "'w MState"
  assumes va: "val_at F ms q ty v" and pa: "prot_at R X (MS_Mem ms) ty v q"
  shows "ptr_apart F R X ms ro ty q"
proof -
  from va have "ptr_in F q" unfolding val_at_def by blast
  then obtain b off where q: "q = MP_Addr b off" and bF: "b \<in> F" by (rule ptr_in_AddrE)
  note pi = prot_at_in[OF pa[unfolded q]]
  note P = pi[unfolded prot_in_def]
  have c1: "\<exists>b off v. q = MP_Addr b off \<and> val_at F ms q ty v \<and> prot_in R X (MS_Mem ms) ty v (b, off)"
    using q va pi by blast
  have c2: "\<forall>rg \<in> R. ptr_regions_disjoint (q, gsz genv enc ty) rg" if "\<not> is_complete_type ty"
    using P that placelessD(1)[of ty] unfolding q region_ptr_def by auto
  have c3: "\<not> ptr_in X q" using P unfolding q by simp
  show ?thesis unfolding ptr_apart_def using c1 c2 c3 by blast
qed

(* And a pointer that is apart as a read-only one is protected, for every
   value that its bytes represent. *)
lemma apart_prot_at:
  fixes ms :: "'w MState"
  assumes ap: "ptr_apart F R X ms True ty q" and va: "val_at F' ms q ty v'"
  shows "prot_at R X (MS_Mem ms) ty v' q"
proof -
  from ap obtain b off v where q: "q = MP_Addr b off" and va0: "val_at F ms q ty v"
    and pi: "prot_in R X (MS_Mem ms) ty v (b, off)" unfolding ptr_apart_def by blast
  from va0 obtain bs where rd: "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ty v bs" unfolding val_at_def by blast
  from va obtain bs' where rd': "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs'"
    and rep': "rep_val genv enc hmap (MS_Mem ms) ty v' bs'" unfolding val_at_def by blast
  from rd rd' have bb: "bs' = bs" by simp
  show ?thesis unfolding q by (rule prot_in_at[OF pi rd[unfolded q] rep rep'[unfolded bb]])
qed


section \<open>The base\<close>

(* The root of a read-only location is protected: it is a const cell with
   bytes of its own, or a global (the sharing clause). *)
lemma ro_root_prot:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and vl: "var_loc st y = Some loc" and ro: "ro_loc fm loc" and root: "loc_root fm loc = (r, ty0, p0)"
  shows "\<exists>v0. val_at (FM_Foot fm) ms (region_ptr r) ty0 v0 \<and> prot_ok fm st ms ty0 v0 r"
proof -
  let ?N = "length (IS_Store st)"
  note sh = si_share[OF si, unfolded share_ok_def]
  have cellc: "\<exists>v0. val_at (FM_Foot fm) ms (region_ptr (FM_Regions fm ! c)) (FM_Typing fm ! c) v0
                  \<and> prot_ok fm st ms (FM_Typing fm ! c) v0 (FM_Regions fm ! c)"
    if c: "c < ?N" and cn: "FM_Alias fm c = None" and cm: "c \<notin> FM_Mut fm" for c
    using frame_rel_cell[OF fr c cn] sh[THEN conjunct1, rule_format, OF c cm cn] by blast
  have glob: "\<exists>v0. val_at (FM_Foot fm) ms (region_ptr (FM_GRegion fm g)) gty v0
                 \<and> prot_ok fm st ms gty v0 (FM_GRegion fm g)"
    if gl: "fmlookup (IS_Globals st) g = Some v" and gt: "fmlookup (TE_GlobalVars genv) g = Some gty" for g v gty
    using frame_rel_global[OF fr gl gt] sh[THEN conjunct2, rule_format, OF gl gt] by blast
  show ?thesis
  proof (cases loc)
    case (CL_Global g)
    from vl obtain v where gv: "fmlookup (IS_Globals st) g = Some v"
      unfolding CL_Global var_loc_def by (auto split: option.splits)
    have "fmlookup (TE_GlobalVars (CG_TyEnv cg)) g \<noteq> None"
      using fr_matches[OF fr] gv unfolding state_matches_env_def no_extra_global_vars_def by auto
    then obtain gty where gty': "fmlookup (TE_GlobalVars (CG_TyEnv cg)) g = Some gty" by blast
    have gty: "fmlookup (TE_GlobalVars genv) g = Some gty"
      using gty' unfolding same_tablesD(5)[OF fr_tables[OF fr]] .
    from root have r: "r = FM_GRegion fm g" and ty0: "ty0 = gty" unfolding CL_Global by (simp_all add: gty)
    show ?thesis unfolding r ty0 by (rule glob[OF gv gty])
  next
    case (CL_Cell c pth)
    have cN: "c < ?N" by (rule var_loc_cell_bound[OF fr_matches[OF fr] vl[unfolded CL_Cell]])
    from ro have cm: "c \<notin> FM_Mut fm" unfolding CL_Cell by simp
    show ?thesis
    proof (cases "FM_Alias fm c")
      case None
      from root have "r = FM_Regions fm ! c" and "ty0 = FM_Typing fm ! c"
        unfolding CL_Cell by (simp_all add: cell_loc_def None)
      then show ?thesis using cellc[OF cN None cm] by simp
    next
      case (Some al)
      obtain rc tyc pc where al: "al = (rc, tyc, pc)" by (cases al)
      from root have e: "r = rc" "ty0 = tyc" unfolding CL_Cell by (simp_all add: cell_loc_def Some al)
      note A = fr_alias[OF fr, unfolded alias_ok_def, rule_format, OF cN Some[unfolded al]]
      from A[THEN conjunct2] obtain vb where
        g2: "(\<exists>c' < c. FM_Alias fm c' = None \<and> c' \<notin> FM_Mut fm \<and> rc = FM_Regions fm ! c'
                          \<and> tyc = FM_Typing fm ! c' \<and> vb = IS_Store st ! c')
             \<or> (\<exists>g. fmlookup (IS_Globals st) g = Some vb \<and> fmlookup (TE_GlobalVars genv) g = Some tyc
                    \<and> rc = FM_GRegion fm g)"
        by blast
      from g2 show ?thesis
        unfolding e
      proof (elim disjE exE conjE)
        fix c' assume c': "c' < c" and cn: "FM_Alias fm c' = None" and cm': "c' \<notin> FM_Mut fm"
          and rc: "rc = FM_Regions fm ! c'" and tyc: "tyc = FM_Typing fm ! c'"
        have c'N: "c' < ?N" using c' cN by simp
        show "\<exists>v0. val_at (FM_Foot fm) ms (region_ptr rc) tyc v0 \<and> prot_ok fm st ms tyc v0 rc"
          unfolding rc tyc by (rule cellc[OF c'N cn cm'])
      next
        fix g assume gl: "fmlookup (IS_Globals st) g = Some vb"
          and gt: "fmlookup (TE_GlobalVars genv) g = Some tyc" and rc: "rc = FM_GRegion fm g"
        show "\<exists>v0. val_at (FM_Foot fm) ms (region_ptr rc) tyc v0 \<and> prot_ok fm st ms tyc v0 rc"
          unfolding rc by (rule glob[OF gl gt])
      qed
    qed
  qed
qed

(* The pointer of a base variable (not a lazy one) at a read-only location
   is protected. *)
lemma base_ptr_apart_ro:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll"
    and vl: "var_loc st y = Some loc" and ro: "ro_loc fm loc" and root: "loc_root fm loc = (r, ty0, pb)"
    and wb: "walk_base fm st ms rep r ty0 pb q0 tyb vb"
  shows "ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms True tyb q0"
proof -
  from walk_baseD(1)[OF wb] obtain a0 where ra: "rep_addr rep = Some a0"
    and ev0: "eval_expr enc ms a0 = Some (MV_Ptr q0)" by blast
  note rat = walk_baseD(2)[OF wb] and tpb = walk_baseD(4)[OF wb]
  have buf: ?thesis if p0: "pb = []" and q0: "q0 = region_ptr r"
  proof -
    from tpb p0 have tb: "tyb = ty0" by simp
    from ro_root_prot[OF fr si vl ro root] obtain v0 where va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
      and po: "prot_ok fm st ms ty0 v0 r" by blast
    obtain b off where r: "r = (b, off)" by (cases r)
    have rp: "region_ptr r = MP_Addr b off" unfolding r region_ptr_def by simp
    note pi = po[unfolded prot_ok_in r]
    from va obtain bs where rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc ty0) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms) ty0 v0 bs" unfolding val_at_def by blast
    have pa: "prot_at (frame_R fm st ms) (frame_X fm st ms) (MS_Mem ms) ty0 v0 (MP_Addr b off)"
      by (rule prot_in_at[OF pi rd[unfolded rp] rep rep])
    show ?thesis unfolding tb q0 rp by (rule prot_at_apart[OF va[unfolded rp] pa])
  qed
  show ?thesis
  proof (cases rep)
    case (VR_Ptr n)
    from ra have a0: "a0 = ME_Var n" unfolding VR_Ptr by simp
    from rat[unfolded VR_Ptr] obtain q where vh: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)" by auto
    from var_holds_eval(1)[OF vh] ev0 have q: "q = q0" unfolding a0 by simp
    have rt: "ro_loc fm loc = True" using ro by simp
    from pa_ptr[OF si_apart[OF si] lk[unfolded VR_Ptr] vl root tpb vh[unfolded q]] show ?thesis unfolding rt .
  next
    case (VR_Buf n)
    from rat[unfolded VR_Buf] obtain b where p0: "pb = []"
      and lkb: "MiniCSemantics.lookup_var ms n = Some (MVar_Buf b)" and r: "r = (b, 0)" by auto
    from ra have a0: "a0 = ME_AddrOf n" unfolding VR_Buf by simp
    from ev0 lkb have q0: "q0 = region_ptr r" unfolding a0 r region_ptr_def by simp
    show ?thesis by (rule buf[OF p0 q0])
  next
    case (VR_Scalar n c)
    from rat[unfolded VR_Scalar] obtain b where p0: "pb = []"
      and lkb: "MiniCSemantics.lookup_var ms n = Some (MVar_Scalar c b)" and r: "r = (b, 0)" by auto
    from ra have a0: "a0 = ME_AddrOf n" unfolding VR_Scalar by simp
    from ev0 lkb have q0: "q0 = region_ptr r" unfolding a0 r region_ptr_def by simp
    show ?thesis by (rule buf[OF p0 q0])
  next
    case (VR_Lazy ll)
    with nlz show ?thesis by simp
  qed
qed


section \<open>The pointer of a reference\<close>

(* The address of an lvalue with a protected base, after the statements of
   the address (ms1) and after more statements that only allocate (ms2: the
   declaration of the pointer variable). *)
lemma ref_ptr_apart_ro:
  fixes st :: "'w InterpState" and ms ms1 ms2 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and bap: "ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms True tyb q0"
    and vab: "val_at (FM_Foot fm) ms q0 tyb vb"
    and ext1: "mext ms ms1"
    and pl: "place_ofT (new_blocks ms ms1) (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) tyb q0 rest q"
    and gv: "get_value_at_path vb rest = Inr v" and tp: "type_at_path genv tyb rest = Some ty"
    and ext2: "mext ms1 ms2"
  shows "ptr_apart (FM_Foot fm \<union> new_blocks ms ms2) (frame_R fm st ms) (frame_X fm st ms) ms2 ro ty q"
proof -
  let ?R = "frame_R fm st ms" and ?X = "frame_X fm st ms"
  let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1" and ?F2 = "FM_Foot fm \<union> new_blocks ms ms2"
  note wf = fr_mem_wf[OF fr]
  have fb: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}" by (rule fr_foot_below[OF fr])
  have ef1: "ext_frame (?R \<union> {}) ?X ms ms1" by (rule ext_frame_mono[OF mext_ext_frame[OF ext1 wf]]) simp_all
  have pin0: "ptr_in (FM_Foot fm) q0" using vab unfolding val_at_def by blast
  have bap1: "ptr_apart ?F1 ?R ?X ms1 True tyb q0"
    by (rule ptr_apart_later[OF bap pin0 ef1 _ fb wr_le_refl]) simp_all
  have kp1: "keeps (FM_Foot fm) ms ms1" by (rule mext_keeps[OF ext1 fb])
  have vab1: "val_at ?F1 ms1 q0 tyb vb" by (rule val_at_mono[OF val_at_keeps[OF vab kp1]]) simp
  have pa0: "prot_at ?R ?X (MS_Mem ms1) tyb vb q0" by (rule apart_prot_at[OF bap1 vab1])
  have TR: "b \<notin> new_blocks ms ms1" if "(MP_Addr b off, n) \<in> ?R" for b off n
    using frame_R_foot[OF fr si that] fb by (auto simp: new_blocks_def)
  have TX: "new_blocks ms ms1 \<inter> ?X = {}" using frame_X_foot[OF fr si] fb by (auto simp: new_blocks_def)
  have pa1: "prot_at ?R ?X (MS_Mem ms1) ty v q" by (rule prot_at_walk[OF TR TX pl pa0 gv tp])
  obtain ty' where t': "type_at_path genv tyb rest = Some ty'" and vq': "val_at ?F1 ms1 q ty' v"
    by (rule place_of_val_at[OF vab1 place_ofT_place_of[OF pl] gv])
  from t' tp have "ty' = ty" by simp
  with vq' have vq: "val_at ?F1 ms1 q ty v" by simp
  have ap1: "ptr_apart ?F1 ?R ?X ms1 ro ty q" by (rule prot_at_apart[OF vq pa1])
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have ef2: "ext_frame (?R \<union> {}) ?X ms1 ms2"
    by (rule ext_frame_mono[OF mext_ext_frame[OF ext2 fr_mem_wf[OF fr1]]]) simp_all
  have pinq: "ptr_in ?F1 q" using vq unfolding val_at_def by blast
  show ?thesis
    by (rule ptr_apart_later[OF ap1 pinq ef2 _ foot_new_below[OF fr ext1] wr_le_refl later_sub1[OF ext1 ext2]])
       simp
qed

(* The address of an lvalue whose base can be written, at an incomplete
   type: the descriptor of a view. Nothing is asked at a complete type. *)
lemma ref_ptr_apart_rw:
  fixes st :: "'w InterpState" and ms ms1 ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll"
    and vl: "var_loc st y = Some loc" and nro: "\<not> ro_loc fm loc" and root: "loc_root fm loc = (r, ty0, pb)"
    and wb: "walk_base fm st ms rep r ty0 pb q0 tyb vb"
    and ext1: "mext ms ms1"
    and pl: "place_ofT (new_blocks ms ms1) G genv enc (MS_Mem ms1) tyb q0 rest q"
    and gv: "get_value_at_path vb rest = Inr v" and tp: "type_at_path genv tyb rest = Some ty"
    and nac: "no_alloc_cast genv tyb rest"
  shows "ptr_apart F' (frame_R fm st ms) (frame_X fm st ms) ms' False ty q"
proof -
  let ?R = "frame_R fm st ms" and ?X = "frame_X fm st ms"
  have main: "(\<forall>rg \<in> ?R. ptr_regions_disjoint (q, gsz genv enc ty) rg) \<and> \<not> ptr_in ?X q"
    if nc: "\<not> is_complete_type ty"
  proof -
    from nro obtain a p where loc: "loc = CL_Cell a p" and am: "a \<in> FM_Mut fm" by (cases loc) simp_all
    note mo = fr_owned[OF fr]
    have al: "FM_Alias fm a = None" by (rule mut_plain[OF mo am])
    have cty: "is_complete_type (FM_Typing fm ! a)" by (rule mut_complete[OF mo am])
    from root have ty0: "ty0 = FM_Typing fm ! a" unfolding loc by (simp add: cell_loc_def al)
    note tpb = walk_baseD(4)[OF wb] and vab = walk_baseD(5)[OF wb] and rat = walk_baseD(2)[OF wb]
    have ok0: "okty ty0" unfolding okty_def ty0 using cty by simp
    have okb: "okty tyb" by (rule okty_path[OF ok0 tpb])
    have fb: "FM_Foot fm \<subseteq> {..<MM_Next (MS_Mem ms)}" by (rule fr_foot_below[OF fr])
    have kp1: "keeps (FM_Foot fm) ms ms1" by (rule mext_keeps[OF ext1 fb])
    from val_at_keeps[OF vab kp1] obtain bs0 where rd0: "mem_read (MS_Mem ms1) q0 (gsz genv enc tyb) = Some bs0"
      and rep0: "rep_val genv enc hmap (MS_Mem ms1) tyb vb bs0" unfolding val_at_def by blast
    from view_end[OF okb rd0 rep0 pl tp gv nc nac]
    have "ptr_in (new_blocks ms ms1) q
          \<or> (q = q0 \<and> \<not> is_complete_type tyb \<and> gsz genv enc ty = gsz genv enc tyb)" .
    then show ?thesis
    proof (elim disjE conjE)
      assume "ptr_in (new_blocks ms ms1) q"
      then obtain b off where q: "q = MP_Addr b off" and bn: "b \<in> new_blocks ms ms1" by (rule ptr_in_AddrE)
      have bN: "MM_Next (MS_Mem ms) \<le> b" using bn by (simp add: new_blocks_def)
      show ?thesis
      proof (intro conjI ballI)
        fix rg assume rg: "rg \<in> ?R"
        show "ptr_regions_disjoint (q, gsz genv enc ty) rg"
        proof (cases "fst rg")
          case MP_Null
          then show ?thesis unfolding ptr_regions_disjoint_def q by simp
        next
          case (MP_Addr b2 o2)
          then have "(MP_Addr b2 o2, snd rg) \<in> ?R" using rg by (metis prod.collapse)
          from frame_R_foot[OF fr si this] fb have "b2 < MM_Next (MS_Mem ms)" by blast
          with bN show ?thesis unfolding ptr_regions_disjoint_def q MP_Addr by simp
        qed
      next
        show "\<not> ptr_in ?X q" unfolding q using frame_X_foot[OF fr si] fb bN by auto
      qed
    next
      assume qq: "q = q0" and ncb: "\<not> is_complete_type tyb" and g: "gsz genv enc ty = gsz genv enc tyb"
      from walk_baseD(1)[OF wb] obtain a0 where ra: "rep_addr rep = Some a0"
        and ev0: "eval_expr enc ms a0 = Some (MV_Ptr q0)" by blast
      have nonil: False if "pb = []" using that tpb ty0 cty ncb by simp
      show ?thesis
      proof (cases rep)
        case (VR_Ptr n)
        from ra have a0: "a0 = ME_Var n" unfolding VR_Ptr by simp
        from rat[unfolded VR_Ptr] obtain q' where vh: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q')"
          by auto
        from var_holds_eval(1)[OF vh] ev0 have q': "q' = q0" unfolding a0 by simp
        note P = pa_ptr[OF si_apart[OF si] lk[unfolded VR_Ptr] vl root tpb vh[unfolded q'], unfolded ptr_apart_def]
        from P ncb show ?thesis unfolding qq g by blast
      next
        case (VR_Buf n)
        from rat[unfolded VR_Buf] have "pb = []" by auto
        from nonil[OF this] show ?thesis ..
      next
        case (VR_Scalar n c)
        from rat[unfolded VR_Scalar] have "pb = []" by auto
        from nonil[OF this] show ?thesis ..
      next
        case (VR_Lazy ll)
        with nlz show ?thesis by simp
      qed
    qed
  qed
  show ?thesis unfolding ptr_apart_def using main by simp
qed

(* The pointer variable at the root of the tree of a new lazy reference. *)
lemma freeze_lazy_base:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes low: "freeze_lvalue cg lv s = Inr ((S, ll), s')" and base: "lvalue_base_name lv = Some y"
    and fr: "frame_rel cg fm st ms" and b: "ll_base ll = VR_Ptr n"
  shows "lazy_base_of cg fm st y ll n"
proof -
  from freeze_base_rep[OF low base] obtain rep sty where lk: "fmlookup (CG_Vars cg) y = Some rep"
    and tyy: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty"
    and lz: "\<forall>lly. rep = VR_Lazy lly \<longrightarrow> ll_base ll = ll_base lly \<and> ll_base_ty ll = ll_base_ty lly"
    and nl: "(\<forall>lly. rep \<noteq> VR_Lazy lly) \<longrightarrow> ll_base ll = rep \<and> ll_base_ty ll = sty"
    by blast
  show ?thesis
  proof (cases "\<exists>lly. rep = VR_Lazy lly")
    case True
    then obtain lly where rep: "rep = VR_Lazy lly" by blast
    from lz rep b have "ll_base lly = VR_Ptr n" and "ll_base_ty lly = ll_base_ty ll" by simp_all
    with lk rep show ?thesis unfolding lazy_base_of_def by blast
  next
    case False
    with nl b have rep: "rep = VR_Ptr n" and st: "ll_base_ty ll = sty" by simp_all
    from frame_rel_var[OF fr lk var_typed[OF tyy]] obtain loc r ty0 path v0 where
      vl: "var_loc st y = Some loc" and root: "loc_root fm loc = (r, ty0, path)"
      and "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
      and "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
      and "loc_value st loc = get_value_at_path v0 path"
      and tp: "type_at_path genv ty0 path = Some (ity st sty)" and "rep_kind_ok sty rep"
      by blast
    show ?thesis unfolding lazy_base_of_def st using lk[unfolded rep] vl root tp by blast
  qed
qed

end

end
