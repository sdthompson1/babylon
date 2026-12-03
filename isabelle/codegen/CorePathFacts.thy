theory CorePathFacts
  imports RepValUpdate
begin

(* ========================================================================== *)
(* Core facts about paths that the simulation of statements needs             *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* These are about the interpreter alone (get_value_at_path,
   update_value_at_path, interp_lvalue, lvalues_alias of CoreInterp.thy):
   what an update at one path does to the value at another, and where a
   writable lvalue resolves to. *)


section \<open>An update, seen from a prefix and from elsewhere\<close>

(* strip_casts and path_prefix, one step at a time. *)
lemma strip_casts_Cons_cast: "strip_casts (LVPath_ArrayCast dims # r) = strip_casts r"
  by (simp add: strip_casts_def)

lemma strip_casts_Cons_other:
  "\<forall>dims. s \<noteq> LVPath_ArrayCast dims \<Longrightarrow> strip_casts (s # r) = s # strip_casts r"
  by (cases s) (simp_all add: strip_casts_def)

lemma path_prefix_append_iff: "path_prefix p q \<longleftrightarrow> (\<exists>r. q = p @ r)"
proof
  assume "path_prefix p q"
  hence "q = p @ drop (length p) q"
    unfolding path_prefix_def by (metis append_take_drop_id)
  thus "\<exists>r. q = p @ r" ..
next
  assume "\<exists>r. q = p @ r"
  thus "path_prefix p q" by (auto simp: path_prefix_def)
qed

(* A step that is not a cast, put and then got back. *)
lemma step_get_put_same:
  assumes "step_put v s w1 = Some w" and "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
  shows "step_get w s = Some w1"
  using assms by (cases v; cases s) (auto simp: AList.update_conv' split: if_splits)

(* An array with one element replaced, seen along another path: the path
   has only casts; or it sees the same as before (an error included); or it
   goes through the replaced element. The leading casts of the path depend
   on the flag and the sizes alone, which are the same on both sides. *)
lemma array_put_other:
  assumes "fmlookup el idx = Some v1"
  shows "strip_casts p2 = []
     \<or> get_value_at_path (CV_Array al sz (fmupd idx w1 el)) p2 = get_value_at_path (CV_Array al sz el) p2
     \<or> (\<exists>r2. strip_casts p2 = LVPath_ArrayProj idx # strip_casts r2
            \<and> get_value_at_path (CV_Array al sz (fmupd idx w1 el)) p2 = get_value_at_path w1 r2
            \<and> get_value_at_path (CV_Array al sz el) p2 = get_value_at_path v1 r2)"
proof (induction p2 arbitrary: al)
  case Nil
  show ?case by (simp add: strip_casts_def)
next
  case (Cons s r)
  show ?case
  proof (cases s)
    case (LVPath_ArrayProj idx')
    show ?thesis
    proof (cases "idx' = idx")
      case True
      have "strip_casts (s # r) = LVPath_ArrayProj idx # strip_casts r"
        using LVPath_ArrayProj True by (simp add: strip_casts_def)
      moreover have "get_value_at_path (CV_Array al sz (fmupd idx w1 el)) (s # r) = get_value_at_path w1 r"
        using LVPath_ArrayProj True by simp
      moreover have "get_value_at_path (CV_Array al sz el) (s # r) = get_value_at_path v1 r"
        using LVPath_ArrayProj True assms by simp
      ultimately show ?thesis by blast
    next
      case False
      have "get_value_at_path (CV_Array al sz (fmupd idx w1 el)) (s # r)
            = get_value_at_path (CV_Array al sz el) (s # r)"
        using LVPath_ArrayProj False by simp
      thus ?thesis by blast
    qed
  next
    case (LVPath_ArrayCast dims)
    show ?thesis
    proof (cases "(allocatable_dims dims \<longrightarrow> al) \<and> sizes_match_dims sz dims")
      case True
      have st: "strip_casts (s # r) = strip_casts r"
        using LVPath_ArrayCast by (simp add: strip_casts_def)
      have gw: "get_value_at_path (CV_Array al sz (fmupd idx w1 el)) (s # r)
                = get_value_at_path (CV_Array (allocatable_dims dims) sz (fmupd idx w1 el)) r"
        using LVPath_ArrayCast True by auto
      have gv: "get_value_at_path (CV_Array al sz el) (s # r)
                = get_value_at_path (CV_Array (allocatable_dims dims) sz el) r"
        using LVPath_ArrayCast True by auto
      show ?thesis unfolding st gw gv by (rule Cons.IH)
    next
      case False
      have "get_value_at_path (CV_Array al sz (fmupd idx w1 el)) (s # r)
            = get_value_at_path (CV_Array al sz el) (s # r)"
        using LVPath_ArrayCast False by auto
      thus ?thesis by blast
    qed
  qed simp_all
qed

(* The same for any value with one component replaced (step s, not a cast). *)
lemma step_put_other:
  assumes "step_get v s = Some v1" and "step_put v s w1 = Some w"
    and "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
  shows "strip_casts p2 = []
     \<or> get_value_at_path w p2 = get_value_at_path v p2
     \<or> (\<exists>r2. strip_casts p2 = s # strip_casts r2
            \<and> get_value_at_path w p2 = get_value_at_path w1 r2
            \<and> get_value_at_path v p2 = get_value_at_path v1 r2)"
proof -
  from assms consider
    (rec) flds f where "v = CV_Record flds" and "s = LVPath_RecordProj f"
      and "map_of flds f = Some v1" and "w = CV_Record (AList.update f w1 flds)"
  | (var) c where "v = CV_Variant c v1" and "s = LVPath_VariantProj c" and "w = CV_Variant c w1"
  | (arr) al sz el idx where "v = CV_Array al sz el" and "s = LVPath_ArrayProj idx"
      and "fmlookup el idx = Some v1" and "w = CV_Array al sz (fmupd idx w1 el)"
    by (cases v; cases s) (auto split: if_splits)
  then show ?thesis
  proof cases
    case rec
    show ?thesis
    proof (cases p2)
      case Nil
      thus ?thesis by (simp add: strip_casts_def)
    next
      case (Cons s' r)
      show ?thesis
      proof (cases "s' = s")
        case True
        have "strip_casts p2 = s # strip_casts r"
          using Cons True rec by (simp add: strip_casts_def)
        moreover have "get_value_at_path w p2 = get_value_at_path w1 r"
          using Cons True rec by (simp add: AList.update_conv')
        moreover have "get_value_at_path v p2 = get_value_at_path v1 r"
          using Cons True rec by simp
        ultimately show ?thesis by blast
      next
        case False
        have "get_value_at_path w p2 = get_value_at_path v p2"
          using Cons False rec by (cases s') (simp_all add: AList.update_conv')
        thus ?thesis by blast
      qed
    qed
  next
    case var
    show ?thesis
    proof (cases p2)
      case Nil
      thus ?thesis by (simp add: strip_casts_def)
    next
      case (Cons s' r)
      show ?thesis
      proof (cases "s' = s")
        case True
        have "strip_casts p2 = s # strip_casts r"
          using Cons True var by (simp add: strip_casts_def)
        moreover have "get_value_at_path w p2 = get_value_at_path w1 r"
          using Cons True var by simp
        moreover have "get_value_at_path v p2 = get_value_at_path v1 r"
          using Cons True var by simp
        ultimately show ?thesis by blast
      next
        case False
        have "get_value_at_path w p2 = get_value_at_path v p2"
          using Cons False var by (cases s') simp_all
        thus ?thesis by blast
      qed
    qed
  next
    case arr
    show ?thesis unfolding arr by (rule array_put_other[OF arr(3)])
  qed
qed


(* An array cast step reads the flag of an array value and sets it, so the
   value found again at a prefix of an updated path can differ from the one
   that was put there in its flag (when the rest of the path is casts
   only): flag_eq. And what another path sees after an update is the same
   when it saw a value before (the errors are not compared). *)
definition flag_eq :: "CoreValue \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "flag_eq x y \<longleftrightarrow> x = y \<or> (\<exists>al al' sz el. x = CV_Array al sz el \<and> y = CV_Array al' sz el)"

lemma flag_eq_refl [simp]: "flag_eq x x"
  by (simp add: flag_eq_def)

lemma step_put_array_flag:
  "step_put (CV_Array f sz el) st x = Some (CV_Array f' sz' el') \<Longrightarrow> f' = f"
  by (cases st) (auto split: if_splits CoreValue.splits)

lemma update_array_flag:
  assumes "update_value_at_path (CV_Array f sz el) (st # r) x = Inr (CV_Array f' sz' el')"
  shows "f' = f"
proof -
  from assms[unfolded update_value_at_path_Cons] obtain w2 where
    "step_put (CV_Array f sz el) st w2 = Some (CV_Array f' sz' el')" by blast
  then show ?thesis by (rule step_put_array_flag)
qed

lemma update_get_prefix:
  "update_value_at_path v (p @ rest) x = Inr w
   \<Longrightarrow> \<exists>vp wp wp'. get_value_at_path v p = Inr vp \<and> update_value_at_path vp rest x = Inr wp
                   \<and> get_value_at_path w p = Inr wp' \<and> flag_eq wp' wp"
proof (induction p arbitrary: v w)
  case Nil
  then show ?case by auto
next
  case (Cons s p)
  from Cons.prems[unfolded append_Cons update_value_at_path_Cons] obtain v1 w1 where
    sg: "step_get v s = Some v1" and u: "update_value_at_path v1 (p @ rest) x = Inr w1"
    and sp: "step_put v s w1 = Some w" by blast
  from Cons.IH[OF u] obtain vp wp wp' where g1: "get_value_at_path v1 p = Inr vp"
    and u1: "update_value_at_path vp rest x = Inr wp" and g2: "get_value_at_path w1 p = Inr wp'"
    and fe: "flag_eq wp' wp" by blast
  have gv: "get_value_at_path v (s # p) = Inr vp" unfolding get_value_at_path_Cons using sg g1 by blast
  have "\<exists>wp''. get_value_at_path w (s # p) = Inr wp'' \<and> flag_eq wp'' wp"
  proof (cases "\<exists>dims. s = LVPath_ArrayCast dims")
    case False
    then have "step_get w s = Some w1" using step_get_put_same[OF sp] by blast
    then have "get_value_at_path w (s # p) = Inr wp'" unfolding get_value_at_path_Cons using g2 by blast
    with fe show ?thesis by blast
  next
    case True
    then obtain dims where s: "s = LVPath_ArrayCast dims" by blast
    from sg[unfolded s] obtain al sz el where v: "v = CV_Array al sz el" by (cases v) auto
    from sg[unfolded s v] have cond: "(allocatable_dims dims \<longrightarrow> al) \<and> sizes_match_dims sz dims"
      and v1: "v1 = CV_Array (allocatable_dims dims) sz el" by (auto split: if_splits)
    from sp[unfolded s v] obtain al1 el' where w1: "w1 = CV_Array al1 sz el'" and w: "w = CV_Array al sz el'"
      using cond by (auto split: CoreValue.splits if_splits)
    have sgw: "step_get w s = Some (CV_Array (allocatable_dims dims) sz el')" unfolding s w using cond by simp
    show ?thesis
    proof (cases "p @ rest")
      case Nil
      then have p: "p = []" and rest: "rest = []" by simp_all
      from g1 u1 have "wp = w1" using u unfolding p rest by simp
      then have "flag_eq (CV_Array (allocatable_dims dims) sz el') wp" unfolding w1 flag_eq_def by blast
      moreover have "get_value_at_path w (s # p) = Inr (CV_Array (allocatable_dims dims) sz el')"
        unfolding p get_value_at_path_Cons using sgw by simp
      ultimately show ?thesis by blast
    next
      case (Cons st r)
      from u[unfolded Cons v1 w1] have "al1 = allocatable_dims dims" by (rule update_array_flag)
      then have "step_get w s = Some w1" using sgw w1 by simp
      then have "get_value_at_path w (s # p) = Inr wp'" unfolding get_value_at_path_Cons using g2 by blast
      with fe show ?thesis by blast
    qed
  qed
  with gv u1 show ?case by blast
qed

(* A path as its leading casts and the rest. *)
lemma path_leading_casts:
  "\<exists>cs r. p = cs @ r \<and> (\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims)
          \<and> (r = [] \<or> (\<exists>t r'. r = t # r' \<and> (\<forall>dims. t \<noteq> LVPath_ArrayCast dims)))"
proof (induction p)
  case Nil
  show ?case by simp
next
  case (Cons a p)
  show ?case
  proof (cases "\<exists>dims. a = LVPath_ArrayCast dims")
    case False
    have e1: "a # p = [] @ (a # p)" by simp
    have e2: "\<forall>s \<in> set []. \<exists>dims. s = LVPath_ArrayCast dims" by simp
    have e3: "a # p = [] \<or> (\<exists>t r'. a # p = t # r' \<and> (\<forall>dims. t \<noteq> LVPath_ArrayCast dims))" using False by simp
    show ?thesis using e1 e2 e3 by (intro exI[of _ "[]"] exI[of _ "a # p"] conjI)
  next
    case True
    from Cons.IH obtain cs r where p: "p = cs @ r" and c: "\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims"
      and r: "r = [] \<or> (\<exists>t r'. r = t # r' \<and> (\<forall>dims. t \<noteq> LVPath_ArrayCast dims))"
      by (elim exE conjE)
    have e1: "a # p = (a # cs) @ r" using p by simp
    have e2: "\<forall>s \<in> set (a # cs). \<exists>dims. s = LVPath_ArrayCast dims" using True c by simp
    show ?thesis using e1 e2 r by (intro exI[of _ "a # cs"] exI[of _ r] conjI)
  qed
qed

lemma strip_casts_leading:
  "\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims \<Longrightarrow> strip_casts (cs @ r) = strip_casts r"
  by (induction cs) (auto simp: strip_casts_Cons_cast)

(* The leading casts of a path read the flag and the sizes of an array,
   not its elements. *)
lemma get_leading_casts:
  "\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims
   \<Longrightarrow> get_value_at_path (CV_Array al sz el) (cs @ r) = Inr u
   \<Longrightarrow> \<exists>f. get_value_at_path (CV_Array f sz el) r = Inr u
          \<and> (\<forall>el' u'. get_value_at_path (CV_Array f sz el') r = Inr u'
                \<longrightarrow> get_value_at_path (CV_Array al sz el') (cs @ r) = Inr u')"
proof (induction cs arbitrary: al)
  case Nil
  then show ?case by auto
next
  case (Cons c cs)
  from Cons.prems(1) obtain dims where c: "c = LVPath_ArrayCast dims" by auto
  from Cons.prems(2)[unfolded append_Cons get_value_at_path_Cons c] obtain v1 where
    sg: "step_get (CV_Array al sz el) (LVPath_ArrayCast dims) = Some v1"
    and g: "get_value_at_path v1 (cs @ r) = Inr u" by blast
  from sg have cond: "(allocatable_dims dims \<longrightarrow> al) \<and> sizes_match_dims sz dims"
    and v1: "v1 = CV_Array (allocatable_dims dims) sz el" by (auto split: if_splits)
  from Cons.prems(1) have cs: "\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims" by simp
  from Cons.IH[OF cs g[unfolded v1]] obtain f where
    gf: "get_value_at_path (CV_Array f sz el) r = Inr u"
    and bk: "\<forall>el' u'. get_value_at_path (CV_Array f sz el') r = Inr u'
                \<longrightarrow> get_value_at_path (CV_Array (allocatable_dims dims) sz el') (cs @ r) = Inr u'" by blast
  have "get_value_at_path (CV_Array al sz el') ((c # cs) @ r) = Inr u'"
    if "get_value_at_path (CV_Array f sz el') r = Inr u'" for el' u'
    unfolding append_Cons get_value_at_path_Cons c using cond bk that by simp
  with gf show ?case by blast
qed

(* A step that is not a cast does not read the flag. *)
lemma get_flag_step:
  "\<forall>dims. t \<noteq> LVPath_ArrayCast dims
   \<Longrightarrow> get_value_at_path (CV_Array f sz el) (t # r) = get_value_at_path (CV_Array f' sz el) (t # r)"
  by (cases t) simp_all

lemma update_get_other:
  "update_value_at_path v p1 x = Inr w
   \<Longrightarrow> \<not> path_prefix (strip_casts p1) (strip_casts p2)
   \<Longrightarrow> \<not> path_prefix (strip_casts p2) (strip_casts p1)
   \<Longrightarrow> get_value_at_path v p2 = Inr u
   \<Longrightarrow> get_value_at_path w p2 = Inr u"
proof (induction p1 arbitrary: v w p2)
  case Nil
  then show ?case by (simp add: strip_casts_def path_prefix_def)
next
  case (Cons s r1)
  from Cons.prems(1)[unfolded update_value_at_path_Cons] obtain v1 w1 where
    g: "step_get v s = Some v1" and u1: "update_value_at_path v1 r1 x = Inr w1"
    and pt: "step_put v s w1 = Some w" by blast
  show ?case
  proof (cases "\<exists>dims. s = LVPath_ArrayCast dims")
    case False
    then have nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" by blast
    have sp1: "strip_casts (s # r1) = s # strip_casts r1" by (rule strip_casts_Cons_other[OF nc])
    from step_put_other[OF g pt nc, of p2] consider
      (a) "strip_casts p2 = []"
    | (b) "get_value_at_path w p2 = get_value_at_path v p2"
    | (c) r2 where "strip_casts p2 = s # strip_casts r2"
        and "get_value_at_path w p2 = get_value_at_path w1 r2"
        and "get_value_at_path v p2 = get_value_at_path v1 r2"
      by blast
    then show ?thesis
    proof cases
      case a
      with Cons.prems(3) show ?thesis by (simp add: path_prefix_def)
    next
      case b
      with Cons.prems(4) show ?thesis by simp
    next
      case c
      from Cons.prems(2) have n1: "\<not> path_prefix (strip_casts r1) (strip_casts r2)"
        unfolding sp1 c(1) by (simp add: path_prefix_def)
      from Cons.prems(3) have n2: "\<not> path_prefix (strip_casts r2) (strip_casts r1)"
        unfolding sp1 c(1) by (simp add: path_prefix_def)
      from Cons.prems(4) c(3) have "get_value_at_path v1 r2 = Inr u" by simp
      from Cons.IH[OF u1 n1 n2 this] c(2) show ?thesis by simp
    qed
  next
    case True
    then obtain dims where s: "s = LVPath_ArrayCast dims" by blast
    from g[unfolded s] obtain al sz el where v: "v = CV_Array al sz el" by (cases v) auto
    from g[unfolded s v] have cond: "(allocatable_dims dims \<longrightarrow> al) \<and> sizes_match_dims sz dims"
      and v1: "v1 = CV_Array (allocatable_dims dims) sz el" by (auto split: if_splits)
    from pt[unfolded s v] obtain al1 el' where w1: "w1 = CV_Array al1 sz el'" and w: "w = CV_Array al sz el'"
      using cond by (auto split: CoreValue.splits if_splits)
    have sp1: "strip_casts (s # r1) = strip_casts r1" unfolding s by (rule strip_casts_Cons_cast)
    from path_leading_casts[of p2] obtain cs r where p2: "p2 = cs @ r"
      and c: "\<forall>s \<in> set cs. \<exists>dims. s = LVPath_ArrayCast dims"
      and r: "r = [] \<or> (\<exists>t r'. r = t # r' \<and> (\<forall>dims. t \<noteq> LVPath_ArrayCast dims))" by (elim exE conjE)
    have st2: "strip_casts p2 = strip_casts r" unfolding p2 by (rule strip_casts_leading[OF c])
    from Cons.prems(3) have "strip_casts r \<noteq> []" unfolding st2 by (auto simp: path_prefix_def)
    with r obtain t r' where rt: "r = t # r'" and nt: "\<forall>dims. t \<noteq> LVPath_ArrayCast dims"
      by (auto simp: strip_casts_def)
    from get_leading_casts[OF c Cons.prems(4)[unfolded v p2]] obtain f where
      gf: "get_value_at_path (CV_Array f sz el) r = Inr u"
      and bk: "\<forall>el' u'. get_value_at_path (CV_Array f sz el') r = Inr u'
                  \<longrightarrow> get_value_at_path (CV_Array al sz el') (cs @ r) = Inr u'" by blast
    have "get_value_at_path v1 r = Inr u" unfolding v1 rt
      using gf[unfolded rt] get_flag_step[OF nt, where f = "allocatable_dims dims" and f' = f and sz = sz and el = el and r = r']
      by simp
    from Cons.IH[OF u1 Cons.prems(2)[unfolded sp1 st2] Cons.prems(3)[unfolded sp1 st2] this]
    have "get_value_at_path (CV_Array al1 sz el') r = Inr u" unfolding w1 .
    then have "get_value_at_path (CV_Array f sz el') r = Inr u" unfolding rt
      using get_flag_step[OF nt, where f = f and f' = al1 and sz = sz and el = el' and r = r'] by simp
    with bk show ?thesis unfolding w p2 by blast
  qed
qed

(* A location that does not alias another does not alias it when its path
   is extended. *)
lemma lvalues_alias_extend:
  assumes "\<not> lvalues_alias (a, p) (a, p2)"
  shows "\<not> path_prefix (strip_casts (p @ rest)) (strip_casts p2)"
    and "\<not> path_prefix (strip_casts p2) (strip_casts (p @ rest))"
proof -
  from assms have n1: "\<not> path_prefix (strip_casts p) (strip_casts p2)"
    and n2: "\<not> path_prefix (strip_casts p2) (strip_casts p)"
    by (simp_all add: lvalues_alias_def)
  have ap: "strip_casts (p @ rest) = strip_casts p @ strip_casts rest"
    by (simp add: strip_casts_def)
  show "\<not> path_prefix (strip_casts (p @ rest)) (strip_casts p2)"
  proof
    assume "path_prefix (strip_casts (p @ rest)) (strip_casts p2)"
    then obtain r where "strip_casts p2 = strip_casts p @ (strip_casts rest @ r)"
      unfolding ap path_prefix_append_iff by auto
    hence "path_prefix (strip_casts p) (strip_casts p2)"
      unfolding path_prefix_append_iff by blast
    with n1 show False ..
  qed
  show "\<not> path_prefix (strip_casts p2) (strip_casts (p @ rest))"
  proof
    assume "path_prefix (strip_casts p2) (strip_casts (p @ rest))"
    then obtain r where e: "strip_casts p @ strip_casts rest = strip_casts p2 @ r"
      unfolding ap path_prefix_append_iff by auto
    from e[unfolded append_eq_append_conv2] obtain us where
      "strip_casts p = strip_casts p2 @ us \<or> strip_casts p @ us = strip_casts p2"
      by blast
    hence "path_prefix (strip_casts p2) (strip_casts p) \<or> path_prefix (strip_casts p) (strip_casts p2)"
      unfolding path_prefix_append_iff by metis
    with n1 n2 show False by blast
  qed
qed


section \<open>Where a writable lvalue resolves to\<close>

(* In writable mode interp_lvalue resolves to the cell of a local that is
   not const, with the path that the term spells; or to the cell of a
   reference, with the path of the reference followed by what the term
   spells. *)
lemma interp_lvalue_writable_base:
  assumes "interp_lvalue d fuel True st tm = Inr (a, path)"
  shows "(\<exists>x. fmlookup (IS_Locals st) x = Some a \<and> x |\<notin>| IS_ConstLocals st)
         \<or> (\<exists>x p rest. fmlookup (IS_Refs st) x = Some (a, p) \<and> path = p @ rest)"
  using assms
proof (induction fuel arbitrary: tm path)
  case 0
  thus ?case by simp
next
  case (Suc k)
  (* a projection or cast step: the path of the inner lvalue, one step longer *)
  have ext: ?case if lv: "interp_lvalue d k True st t = Inr (a, p1)" and path: "path = p1 @ [s]"
    for t p1 s
    using Suc.IH[OF lv]
  proof
    assume "\<exists>x. fmlookup (IS_Locals st) x = Some a \<and> x |\<notin>| IS_ConstLocals st"
    thus ?thesis by blast
  next
    assume "\<exists>x p rest. fmlookup (IS_Refs st) x = Some (a, p) \<and> p1 = p @ rest"
    then obtain x p rest where "fmlookup (IS_Refs st) x = Some (a, p)" and "p1 = p @ rest"
      by blast
    hence "fmlookup (IS_Refs st) x = Some (a, p) \<and> path = p @ (rest @ [s])"
      using path by simp
    thus ?thesis by blast
  qed
  show ?case
  proof (cases tm)
    case (CoreTm_Var x)
    show ?thesis
    proof (cases "fmlookup (IS_Locals st) x")
      case (Some adr)
      with Suc.prems CoreTm_Var have "adr = a" and "x |\<notin>| IS_ConstLocals st"
        by (auto split: if_splits)
      with Some show ?thesis by blast
    next
      case None
      with Suc.prems CoreTm_Var have "fmlookup (IS_Refs st) x = Some (a, path)"
        by (auto split: if_splits option.splits)
      hence "fmlookup (IS_Refs st) x = Some (a, path) \<and> path = path @ []" by simp
      thus ?thesis by blast
    qed
  next
    case (CoreTm_RecordProj t f)
    with Suc.prems obtain p1 where "interp_lvalue d k True st t = Inr (a, p1)"
      and "path = p1 @ [LVPath_RecordProj f]"
      by (auto split: sum.splits)
    thus ?thesis by (rule ext)
  next
    case (CoreTm_VariantProj t c)
    with Suc.prems obtain p1 where "interp_lvalue d k True st t = Inr (a, p1)"
      and "path = p1 @ [LVPath_VariantProj c]"
      by (auto split: sum.splits)
    thus ?thesis by (rule ext)
  next
    case (CoreTm_ArrayProj t idxs)
    with Suc.prems obtain p1 idx where "interp_lvalue d k True st t = Inr (a, p1)"
      and "path = p1 @ [LVPath_ArrayProj idx]"
      by (auto split: sum.splits)
    thus ?thesis by (rule ext)
  next
    case (CoreTm_Cast ty t)
    with Suc.prems obtain p1 dims where "interp_lvalue d k True st t = Inr (a, p1)"
      and "path = p1 @ [LVPath_ArrayCast dims]"
      by (auto split: sum.splits CoreType.splits)
    thus ?thesis by (rule ext)
  qed (use Suc.prems in simp_all)
qed

end
