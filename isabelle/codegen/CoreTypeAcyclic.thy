theory CoreTypeAcyclic
  imports CorePathFacts PlaceOf DatatypeAcyclic
begin

(* ========================================================================== *)
(* A type does not contain itself                                             *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* When the datatypes of the environment are acyclic (datatypes_acyclic,
   which the sizeable check gives), no path that takes a step into a
   component leads from a type back to the same type: type_at_path env t
   ext = Some t only for a path of array casts (no_type_cycle).

   So two paths that are valid in one value and end at the same type are the
   same path up to casts, or neither is a prefix of the other up to casts
   (same_type_paths). This is what makes a swap of two lvalues of one type
   a swap of two places that are the same or apart.

   The proof needs no height of types. It is by induction on a size of
   types that ignores dimensions (tsize). On a cycle through t there is no
   type smaller than t: such a type would be on a cycle of its own (the
   same steps, started there). A step into a field or an element makes the
   type smaller, so the first step of the cycle that is not a cast is a
   step into the payload of a constructor, and t is a datatype E applied
   to arguments. From there on every type of the cycle is "covered": each
   datatype that occurs in it with a rank not below the rank of E is
   inside a part that is smaller than t (at the start, inside an argument
   of t). A step keeps this, as long as the type is not itself smaller
   than t: the payload of a constructor of a datatype mentions only
   datatypes of lower rank (dt_rank_ok), apart from the arguments. But t
   is not covered: its head E has the rank of E, and t is not smaller than
   itself. *)


section \<open>A size of types that ignores dimensions\<close>

fun tsize :: "CoreType \<Rightarrow> nat" where
  "tsize (CoreTy_Record flds) = Suc (sum_list (map (\<lambda>fld. tsize (snd fld)) flds))"
| "tsize (CoreTy_Array elemTy dims) = Suc (tsize elemTy)"
| "tsize (CoreTy_Datatype dt args) = Suc (sum_list (map tsize args))"
| "tsize _ = 0"

lemma tsize_fld: "fld \<in> set flds \<Longrightarrow> tsize (snd fld) < tsize (CoreTy_Record flds)"
  using member_le_sum_list[of "tsize (snd fld)" "map (\<lambda>fld. tsize (snd fld)) flds"] by auto

lemma tsize_field: "map_of flds f = Some fty \<Longrightarrow> tsize fty < tsize (CoreTy_Record flds)"
  using tsize_fld[of "(f, fty)" flds] map_of_SomeD[of flds f fty] by simp

lemma tsize_arg: "a \<in> set args \<Longrightarrow> tsize a < tsize (CoreTy_Datatype dt args)"
  using member_le_sum_list[of "tsize a" "map tsize args"] by auto


section \<open>One step of a path, on types\<close>

lemma type_at_step_cases:
  assumes "type_at_path env t [s] = Some u"
  obtains (field) flds f where "t = CoreTy_Record flds" "s = LVPath_RecordProj f" "map_of flds f = Some u"
   | (variant) dt args c tyvars payload where "t = CoreTy_Datatype dt args" "s = LVPath_VariantProj c"
        "fmlookup (TE_DataCtors env) c = Some (dt, tyvars, payload)"
        "u = apply_subst (fmap_of_list (zip tyvars args)) payload"
   | (elem) dims idx where "t = CoreTy_Array u dims" "s = LVPath_ArrayProj idx"
   | (cast) e dims dims' where "t = CoreTy_Array e dims" "s = LVPath_ArrayCast dims'" "u = CoreTy_Array e dims'"
proof (cases t)
  case (CoreTy_Record flds)
  with assms obtain f where "s = LVPath_RecordProj f" "map_of flds f = Some u"
    by (cases s) (auto split: option.splits)
  with CoreTy_Record show ?thesis by (rule field)
next
  case (CoreTy_Datatype dt args)
  with assms obtain c tyvars payload where "s = LVPath_VariantProj c"
    "fmlookup (TE_DataCtors env) c = Some (dt, tyvars, payload)"
    "u = apply_subst (fmap_of_list (zip tyvars args)) payload"
    by (cases s) (auto split: option.splits if_splits)
  with CoreTy_Datatype show ?thesis by (rule variant)
next
  case (CoreTy_Array e dims)
  show ?thesis
  proof (cases s)
    case (LVPath_ArrayProj idx)
    with assms CoreTy_Array have "u = e" by simp
    with CoreTy_Array LVPath_ArrayProj show ?thesis using elem by simp
  next
    case (LVPath_ArrayCast dims')
    with assms CoreTy_Array have "u = CoreTy_Array e dims'" by (simp split: if_splits)
    with CoreTy_Array LVPath_ArrayCast show ?thesis using cast by simp
  qed (use assms CoreTy_Array in simp_all)
qed (use assms in simp_all)

lemma type_at_path_ConsD:
  assumes "type_at_path env t (s # rest) = Some u"
  shows "\<exists>u1. type_at_path env t [s] = Some u1 \<and> type_at_path env u1 rest = Some u"
  using assms PlaceOf.type_at_path_append[of env t "[s]" rest] by (auto split: option.splits)

lemma type_at_path_appendI:
  "type_at_path env t p1 = Some u \<Longrightarrow> type_at_path env u p2 = Some w \<Longrightarrow> type_at_path env t (p1 @ p2) = Some w"
  by (simp add: PlaceOf.type_at_path_append)

lemma type_at_path_appendD:
  "type_at_path env t (p1 @ p2) = Some w
   \<Longrightarrow> \<exists>u. type_at_path env t p1 = Some u \<and> type_at_path env u p2 = Some w"
  by (auto simp: PlaceOf.type_at_path_append split: option.splits)

lemma strip_casts_append: "strip_casts (p1 @ p2) = strip_casts p1 @ strip_casts p2"
  by (simp add: strip_casts_def)

(* A step that is not a cast makes the type smaller, unless it is a step
   into a payload. A cast keeps the size. *)
lemma tsize_step:
  assumes "type_at_path env t [s] = Some u"
  shows "(\<exists>c. s = LVPath_VariantProj c) \<or> tsize u < tsize t
         \<or> ((\<exists>dims. s = LVPath_ArrayCast dims) \<and> tsize u = tsize t)"
  using assms
proof (cases rule: type_at_step_cases)
  case (field flds f)
  from tsize_field[OF field(3)] show ?thesis unfolding field(1) by blast
next
  case (variant dt args c tyvars payload)
  then show ?thesis by blast
next
  case (elem dims idx)
  show ?thesis unfolding elem(1) by simp
next
  case (cast e dims dims')
  show ?thesis unfolding cast by simp
qed

(* Types that are the same up to the dimensions of an array. *)
definition tyeq :: "CoreType \<Rightarrow> CoreType \<Rightarrow> bool" where
  "tyeq t u \<longleftrightarrow> t = u \<or> (\<exists>e d d'. t = CoreTy_Array e d \<and> u = CoreTy_Array e d')"

lemma tyeq_refl [simp]: "tyeq t t"
  by (simp add: tyeq_def)

lemma tyeq_sym: "tyeq t u \<Longrightarrow> tyeq u t"
  unfolding tyeq_def by auto

lemma tyeq_trans: "tyeq t u \<Longrightarrow> tyeq u w \<Longrightarrow> tyeq t w"
  unfolding tyeq_def by auto

lemma tyeq_tsize: "tyeq t u \<Longrightarrow> tsize t = tsize u"
  unfolding tyeq_def by auto

lemma tyeq_cast:
  assumes "type_at_path env t [LVPath_ArrayCast dims] = Some u"
  shows "tyeq t u"
  using assms by (cases rule: type_at_step_cases) (auto simp: tyeq_def)

(* A step that is not a cast, from two types that are the same up to
   dimensions, leads to one type. *)
lemma tyeq_step:
  assumes te: "tyeq t t'" and nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
    and a: "type_at_path env t [s] = Some u" and b: "type_at_path env t' [s] = Some u'"
  shows "u = u'"
proof (cases "t = t'")
  case True
  with a b show ?thesis by simp
next
  case False
  with te obtain e d d' where t: "t = CoreTy_Array e d" and t': "t' = CoreTy_Array e d'"
    unfolding tyeq_def by blast
  from a nc have "u = e" unfolding t by (cases s) (simp_all split: if_splits)
  moreover from b nc have "u' = e" unfolding t' by (cases s) (simp_all split: if_splits)
  ultimately show ?thesis by simp
qed

(* The types at two paths that are the same up to casts are the same up to
   dimensions. *)
lemma tyeq_paths:
  "tyeq t t' \<Longrightarrow> type_at_path env t p = Some u \<Longrightarrow> type_at_path env t' p' = Some u'
   \<Longrightarrow> strip_casts p = strip_casts p' \<Longrightarrow> tyeq u u'"
proof (induction "length p + length p'" arbitrary: t t' p p' rule: less_induct)
  case less
  note te = less.prems(1) and a = less.prems(2) and b = less.prems(3) and se = less.prems(4)
  show ?case
  proof (cases "\<exists>dims r. p = LVPath_ArrayCast dims # r")
    case True
    then obtain dims r where p: "p = LVPath_ArrayCast dims # r" by blast
    from type_at_path_ConsD[OF a[unfolded p]] obtain t1 where
      s1: "type_at_path env t [LVPath_ArrayCast dims] = Some t1" and r1: "type_at_path env t1 r = Some u" by blast
    have te1: "tyeq t1 t'" by (rule tyeq_trans[OF tyeq_sym[OF tyeq_cast[OF s1]] te])
    show ?thesis
      by (rule less.hyps[OF _ te1 r1 b]) (use se in \<open>simp_all add: p strip_casts_Cons_cast\<close>)
  next
    case npc: False
    show ?thesis
    proof (cases "\<exists>dims r. p' = LVPath_ArrayCast dims # r")
      case True
      then obtain dims r where p': "p' = LVPath_ArrayCast dims # r" by blast
      from type_at_path_ConsD[OF b[unfolded p']] obtain t1 where
        s1: "type_at_path env t' [LVPath_ArrayCast dims] = Some t1" and r1: "type_at_path env t1 r = Some u'"
        by blast
      have te1: "tyeq t t1" by (rule tyeq_trans[OF te tyeq_cast[OF s1]])
      show ?thesis
        by (rule less.hyps[OF _ te1 a r1]) (use se in \<open>simp_all add: p' strip_casts_Cons_cast\<close>)
    next
      case npc': False
      show ?thesis
      proof (cases p)
        case Nil
        with se npc' have "p' = []"
          by (cases p') (auto simp: strip_casts_def split: LValuePath.splits)
        with Nil a b te show ?thesis by simp
      next
        case (Cons s r)
        with npc have nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" by simp
        from se[unfolded Cons strip_casts_Cons_other[OF nc]] obtain s' r' where p': "p' = s' # r'"
          by (cases p') (simp_all add: strip_casts_def)
        with npc' have nc': "\<forall>dims. s' \<noteq> LVPath_ArrayCast dims" by simp
        from se have ss: "s' = s" and sr: "strip_casts r = strip_casts r'"
          unfolding Cons p' strip_casts_Cons_other[OF nc] strip_casts_Cons_other[OF nc'] by simp_all
        from type_at_path_ConsD[OF a[unfolded Cons]] obtain t1 where
          s1: "type_at_path env t [s] = Some t1" and r1: "type_at_path env t1 r = Some u" by blast
        from type_at_path_ConsD[OF b[unfolded p' ss]] obtain t1' where
          s1': "type_at_path env t' [s] = Some t1'" and r1': "type_at_path env t1' r' = Some u'" by blast
        have "t1 = t1'" by (rule tyeq_step[OF te nc s1 s1'])
        then have te1: "tyeq t1 t1'" by simp
        show ?thesis
          by (rule less.hyps[OF _ te1 r1 r1' sr]) (simp add: Cons p')
      qed
    qed
  qed
qed

(* The type after leading casts. *)
lemma tyeq_casts:
  "\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims \<Longrightarrow> type_at_path env t cs = Some u \<Longrightarrow> tyeq t u"
proof -
  assume cs: "\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims" and tp: "type_at_path env t cs = Some u"
  have se: "strip_casts cs = strip_casts []" using strip_casts_leading[OF cs, of "[]"] by simp
  have "tyeq u t" by (rule tyeq_paths[OF tyeq_refl tp _ se]) simp
  then show "tyeq t u" by (rule tyeq_sym)
qed


section \<open>Covered types\<close>

(* Every datatype that occurs in the type with a rank of k or more is inside
   a part of the type that is smaller than n. *)
fun covered :: "(string \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> CoreType \<Rightarrow> bool" where
  "covered r k n (CoreTy_Datatype dt args) =
     (tsize (CoreTy_Datatype dt args) < n \<or> (r dt < k \<and> (\<forall>a \<in> set args. covered r k n a)))"
| "covered r k n (CoreTy_Record flds) =
     (tsize (CoreTy_Record flds) < n \<or> (\<forall>fld \<in> set flds. covered r k n (snd fld)))"
| "covered r k n (CoreTy_Array elemTy dims) =
     (tsize (CoreTy_Array elemTy dims) < n \<or> covered r k n elemTy)"
| "covered r k n _ = True"

lemma covered_small: "tsize u < n \<Longrightarrow> covered r k n u"
  by (cases u) simp_all

(* A type whose datatypes all have a rank below k, with covered types put
   for its variables, is covered. *)
lemma covered_subst:
  assumes th: "\<And>x t. fmlookup th x = Some t \<Longrightarrow> covered r k n t"
  shows "\<forall>dn \<in> set (type_datatype_list ty). r dn < k \<Longrightarrow> covered r k n (apply_subst th ty)"
proof (induction ty)
  case (CoreTy_Datatype dt args)
  have "covered r k n (apply_subst th a)" if a: "a \<in> set args" for a
    by (rule CoreTy_Datatype.IH[OF a]) (use CoreTy_Datatype.prems a in auto)
  moreover have "r dt < k" using CoreTy_Datatype.prems by simp
  ultimately show ?case by simp
next
  case (CoreTy_Record flds)
  have IH: "covered r k n (apply_subst th (snd fld))" if f: "fld \<in> set flds" for fld
    by (rule record_fld_IH2[where R = "\<lambda>b. \<forall>dn \<in> set (type_datatype_list b). r dn < k", OF CoreTy_Record.IH f])
       (use CoreTy_Record.prems f in auto)
  show ?case using IH by (auto simp: case_prod_beta)
next
  case (CoreTy_Array elemTy dims)
  then show ?case by simp
next
  case (CoreTy_Var x)
  show ?case using th[of x] by (cases "fmlookup th x") simp_all
qed simp_all


section \<open>No cycle\<close>

context
  fixes env :: CoreTyEnv and r :: "string \<Rightarrow> nat"
  assumes rank: "dt_rank_ok env r"
    and ctors: "\<And>c dt tyvars payload. fmlookup (TE_DataCtors env) c = Some (dt, tyvars, payload)
                  \<Longrightarrow> c \<in> set (dt_ctors env dt)"
begin

(* The datatypes of a payload have a rank below the rank of the datatype. *)
lemma payload_rank:
  assumes lk: "fmlookup (TE_DataCtors env) c = Some (dt, tyvars, payload)"
    and dn: "dn \<in> set (type_datatype_list payload)"
  shows "r dn < r dt"
proof -
  note mem = ctors[OF lk]
  then have ne: "fmlookup (TE_DataCtorsByType env) dt \<noteq> None"
    by (cases "fmlookup (TE_DataCtorsByType env) dt") (simp_all add: dt_ctors_def)
  have "dn \<in> set (ctor_payload_dts env c)" using lk dn by (simp add: ctor_payload_dts_def)
  with mem have "dn \<in> set (dt_payload_dts env dt)" by (auto simp: dt_payload_dts_def)
  with rank ne show ?thesis unfolding dt_rank_ok_def by blast
qed

(* A step keeps a type covered, if the type is not smaller than n. *)
lemma covered_step:
  assumes cov: "covered r k n u" and big: "\<not> tsize u < n" and st: "type_at_path env u [s] = Some u'"
  shows "covered r k n u'"
  using st
proof (cases rule: type_at_step_cases)
  case (field flds f)
  from map_of_SomeD[OF field(3)] have "(f, u') \<in> set flds" .
  with cov big field(1) show ?thesis by fastforce
next
  case (variant dt args c tyvars payload)
  from cov big variant(1) have rk: "r dt < k" and args: "\<forall>a \<in> set args. covered r k n a" by auto
  have th: "covered r k n t" if "fmlookup (fmap_of_list (zip tyvars args)) x = Some t" for x t
  proof -
    from that have "map_of (zip tyvars args) x = Some t" by (simp add: fmlookup_of_list)
    from map_of_SomeD[OF this] have "t \<in> set args" by (rule set_zip_rightD)
    with args show ?thesis by blast
  qed
  have low: "\<forall>dn \<in> set (type_datatype_list payload). r dn < k"
    using payload_rank[OF variant(3)] rk by fastforce
  show ?thesis unfolding variant(4) by (rule covered_subst[OF th low])
next
  case (elem dims idx)
  with cov big show ?thesis by auto
next
  case (cast e dims dims')
  with cov big show ?thesis by auto
qed

theorem no_type_cycle:
  "type_at_path env t ext = Some t \<Longrightarrow> strip_casts ext = []"
proof (induction "tsize t" arbitrary: t ext rule: less_induct)
  case less
  note cyc = less.prems
  (* No type on a cycle through t is smaller than t. *)
  have small: False
    if a: "type_at_path env t e0 = Some u" and b: "type_at_path env u e = Some t"
      and ne: "strip_casts e0 \<noteq> [] \<or> strip_casts e \<noteq> []" and sm: "tsize u < tsize t" for u e0 e
  proof -
    have "type_at_path env u (e @ e0) = Some u" by (rule type_at_path_appendI[OF b a])
    from less.hyps[OF sm this] ne show False by (simp add: strip_casts_append)
  qed
  show ?case
  proof (rule ccontr)
    assume ns: "strip_casts ext \<noteq> []"
    from path_leading_casts[of ext] obtain cs rr where ext: "ext = cs @ rr"
      and cs: "\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims"
      and rr: "rr = [] \<or> (\<exists>s r'. rr = s # r' \<and> (\<forall>dims. s \<noteq> LVPath_ArrayCast dims))"
      by (elim exE conjE)
    have scs: "strip_casts cs = []" using strip_casts_leading[OF cs, of "[]"] by (simp add: strip_casts_def)
    from ns rr obtain s r' where rr': "rr = s # r'" and nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
      unfolding ext strip_casts_append scs by (auto simp: strip_casts_def)
    from type_at_path_appendD[OF cyc[unfolded ext]] obtain uc where
      c1: "type_at_path env t cs = Some uc" and c2: "type_at_path env uc rr = Some t" by blast
    note tc = tyeq_casts[OF cs c1]
    from type_at_path_ConsD[OF c2[unfolded rr']] obtain u1 where
      s1: "type_at_path env uc [s] = Some u1" and r1: "type_at_path env u1 r' = Some t" by blast
    have p1: "type_at_path env t (cs @ [s]) = Some u1" by (rule type_at_path_appendI[OF c1 s1])
    have ne1: "strip_casts (cs @ [s]) \<noteq> []" using nc by (simp add: strip_casts_append strip_casts_Cons_other)
    from tsize_step[OF s1] nc consider (v) c where "s = LVPath_VariantProj c" | (lt) "tsize u1 < tsize uc"
      by blast
    then show False
    proof cases
      case lt
      then have "tsize u1 < tsize t" using tyeq_tsize[OF tc] by simp
      from small[OF p1 r1 disjI1[OF ne1] this] show False .
    next
      case (v c)
      (* The step is into a payload: uc is a datatype, so there was no cast, and t is uc. *)
      from s1[unfolded v] obtain dt args tyvars payload where uc: "uc = CoreTy_Datatype dt args"
        and lk: "fmlookup (TE_DataCtors env) c = Some (dt, tyvars, payload)"
        and u1: "u1 = apply_subst (fmap_of_list (zip tyvars args)) payload"
        by (cases rule: type_at_step_cases) auto
      have t: "t = CoreTy_Datatype dt args" using tc unfolding uc tyeq_def by auto
      let ?n = "tsize t" and ?k = "r dt"
      have th: "covered r ?k ?n x" if "fmlookup (fmap_of_list (zip tyvars args)) y = Some x" for x y
      proof -
        from that have "map_of (zip tyvars args) y = Some x" by (simp add: fmlookup_of_list)
        from map_of_SomeD[OF this] have "x \<in> set args" by (rule set_zip_rightD)
        then have "tsize x < ?n" unfolding t by (rule tsize_arg)
        then show ?thesis by (rule covered_small)
      qed
      have low: "\<forall>dn \<in> set (type_datatype_list payload). r dn < ?k" using payload_rank[OF lk] by blast
      have cov1: "covered r ?k ?n u1" unfolding u1 by (rule covered_subst[OF th low])
      (* The rest of the cycle: every type on it is covered. *)
      have walk: "covered r ?k ?n u \<Longrightarrow> type_at_path env t e0 = Some u \<Longrightarrow> strip_casts e0 \<noteq> []
                  \<Longrightarrow> type_at_path env u e = Some t \<Longrightarrow> False" for u e0 e
      proof (induction e arbitrary: u e0)
        case Nil
        then have "u = t" by simp
        with Nil.prems(1) show False unfolding t by simp
      next
        case (Cons s2 e')
        show False
        proof (cases "tsize u < ?n")
          case True
          from small[OF Cons.prems(2) Cons.prems(4) disjI1[OF Cons.prems(3)] True] show False .
        next
          case False
          from type_at_path_ConsD[OF Cons.prems(4)] obtain u' where
            st: "type_at_path env u [s2] = Some u'" and re: "type_at_path env u' e' = Some t" by blast
          have cov': "covered r ?k ?n u'" by (rule covered_step[OF Cons.prems(1) False st])
          have p': "type_at_path env t (e0 @ [s2]) = Some u'" by (rule type_at_path_appendI[OF Cons.prems(2) st])
          have ne': "strip_casts (e0 @ [s2]) \<noteq> []" using Cons.prems(3) by (simp add: strip_casts_append)
          show False by (rule Cons.IH[OF cov' p' ne' re])
        qed
      qed
      show False by (rule walk[OF cov1 p1 ne1 r1])
    qed
  qed
qed

(* Two paths from one type to one type are the same up to casts, or neither
   is a prefix of the other up to casts. *)
lemma strip_casts_split:
  "strip_casts p = a @ b \<Longrightarrow> \<exists>pa pb. p = pa @ pb \<and> strip_casts pa = a \<and> strip_casts pb = b"
proof (induction p arbitrary: a)
  case Nil
  then show ?case by (simp add: strip_casts_def)
next
  case (Cons s p)
  show ?case
  proof (cases "\<exists>dims. s = LVPath_ArrayCast dims")
    case True
    then obtain dims where s: "s = LVPath_ArrayCast dims" by blast
    from Cons.prems have "strip_casts p = a @ b" unfolding s strip_casts_Cons_cast .
    from Cons.IH[OF this] obtain pa pb where "p = pa @ pb" "strip_casts pa = a" "strip_casts pb = b" by blast
    then have "s # p = (s # pa) @ pb \<and> strip_casts (s # pa) = a \<and> strip_casts pb = b"
      unfolding s by (simp add: strip_casts_Cons_cast)
    then show ?thesis by blast
  next
    case False
    then have nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" by simp
    note e = Cons.prems[unfolded strip_casts_Cons_other[OF nc]]
    show ?thesis
    proof (cases a)
      case Nil
      have x1: "strip_casts (s # p) = b" using e Nil strip_casts_Cons_other[OF nc, of p] by simp
      have x2: "strip_casts [] = a" using Nil by (simp add: strip_casts_def)
      have "s # p = [] @ (s # p) \<and> strip_casts [] = a \<and> strip_casts (s # p) = b" using x1 x2 by simp
      then show ?thesis by blast
    next
      case (Cons x a')
      with e have x: "x = s" and "strip_casts p = a' @ b" by simp_all
      from Cons.IH[OF this(2)] obtain pa pb where "p = pa @ pb" "strip_casts pa = a'" "strip_casts pb = b"
        by blast
      then have "s # p = (s # pa) @ pb \<and> strip_casts (s # pa) = a \<and> strip_casts pb = b"
        using Cons x by (simp add: strip_casts_Cons_other[OF nc])
      then show ?thesis by blast
    qed
  qed
qed

lemma no_strict_prefix:
  assumes a: "type_at_path env t p1 = Some u" and b: "type_at_path env t p2 = Some u"
    and pre: "path_prefix (strip_casts p1) (strip_casts p2)"
  shows "strip_casts p1 = strip_casts p2"
proof -
  from pre obtain x where sp: "strip_casts p2 = strip_casts p1 @ x" unfolding path_prefix_append_iff by blast
  from strip_casts_split[OF sp] obtain pa pb where p2: "p2 = pa @ pb" and sa: "strip_casts pa = strip_casts p1"
    and sb: "strip_casts pb = x" by blast
  from type_at_path_appendD[OF b[unfolded p2]] obtain ua where
    a2: "type_at_path env t pa = Some ua" and b2: "type_at_path env ua pb = Some u" by blast
  have te: "tyeq u ua" by (rule tyeq_paths[OF tyeq_refl a a2 sa[symmetric]])
  have "x = []"
  proof (rule ccontr)
    assume nx: "x \<noteq> []"
    from path_leading_casts[of pb] obtain cs rr where pb: "pb = cs @ rr"
      and cs: "\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims"
      and rr: "rr = [] \<or> (\<exists>s r'. rr = s # r' \<and> (\<forall>dims. s \<noteq> LVPath_ArrayCast dims))"
      by (elim exE conjE)
    have "strip_casts pb = strip_casts rr" unfolding pb by (rule strip_casts_leading[OF cs])
    with nx sb rr obtain s r' where rr': "rr = s # r'" and nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
      by (auto simp: strip_casts_def)
    from type_at_path_appendD[OF b2[unfolded pb]] obtain uc where
      c1: "type_at_path env ua cs = Some uc" and c2: "type_at_path env uc rr = Some u" by blast
    have te2: "tyeq u uc" by (rule tyeq_trans[OF te tyeq_casts[OF cs c1]])
    from type_at_path_ConsD[OF c2[unfolded rr']] obtain u1 where
      s1: "type_at_path env uc [s] = Some u1" and r1: "type_at_path env u1 r' = Some u" by blast
    (* the same step can be taken from u *)
    have s1u: "type_at_path env u [s] = Some u1"
    proof (cases "u = uc")
      case True
      with s1 show ?thesis by simp
    next
      case False
      with te2 obtain e d d' where u: "u = CoreTy_Array e d" and uc: "uc = CoreTy_Array e d'"
        unfolding tyeq_def by blast
      from s1 nc show ?thesis unfolding u uc by (cases s) (simp_all split: if_splits)
    qed
    have "type_at_path env u (s # r') = Some u" using s1u r1 by (simp add: type_at_path_Cons1_Some)
    from no_type_cycle[OF this] nc show False by (simp add: strip_casts_Cons_other)
  qed
  with sp show ?thesis by simp
qed

theorem same_type_paths:
  assumes "type_at_path env t p1 = Some u" and "type_at_path env t p2 = Some u"
  shows "strip_casts p1 = strip_casts p2
         \<or> (\<not> path_prefix (strip_casts p1) (strip_casts p2) \<and> \<not> path_prefix (strip_casts p2) (strip_casts p1))"
  using no_strict_prefix[OF assms] no_strict_prefix[OF assms(2) assms(1)] by auto

end

end
