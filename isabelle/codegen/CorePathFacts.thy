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


(* The value at a prefix of the updated path is the old value there,
   updated at the rest of the path. *)
lemma update_get_prefix:
  assumes "no_cast p" and "update_value_at_path v (p @ rest) x = Inr w"
  shows "\<exists>vp wp. get_value_at_path v p = Inr vp \<and> update_value_at_path vp rest x = Inr wp
                \<and> get_value_at_path w p = Inr wp"
  using assms
proof (induction p arbitrary: v w)
  case Nil
  thus ?case by simp
next
  case (Cons s p)
  from Cons.prems(1) have nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" and ncp: "no_cast p"
    by (simp_all add: no_cast_Cons)
  from Cons.prems(2) have "update_value_at_path v (s # (p @ rest)) x = Inr w" by simp
  from this[unfolded update_value_at_path_Cons] obtain v1 w1 where
    g: "step_get v s = Some v1" and u: "update_value_at_path v1 (p @ rest) x = Inr w1"
    and pt: "step_put v s w1 = Some w"
    by blast
  from Cons.IH[OF ncp u] obtain vp wp where gv: "get_value_at_path v1 p = Inr vp"
    and up: "update_value_at_path vp rest x = Inr wp" and gw: "get_value_at_path w1 p = Inr wp"
    by blast
  have "get_value_at_path v (s # p) = Inr vp"
    unfolding get_value_at_path_Cons using g gv by blast
  moreover have "get_value_at_path w (s # p) = Inr wp"
    unfolding get_value_at_path_Cons using step_get_put_same[OF pt nc] gw by blast
  ultimately show ?case using up by blast
qed

(* The value at a path that does not alias the updated one (neither is a
   prefix of the other, array casts apart: lvalues_alias) is unchanged. *)
lemma update_get_other:
  assumes "no_cast p1" and "update_value_at_path v p1 x = Inr w"
    and "\<not> path_prefix (strip_casts p1) (strip_casts p2)"
    and "\<not> path_prefix (strip_casts p2) (strip_casts p1)"
  shows "get_value_at_path w p2 = get_value_at_path v p2"
  using assms
proof (induction p1 arbitrary: v w p2)
  case Nil
  thus ?case by (simp add: strip_casts_def path_prefix_def)
next
  case (Cons s r1)
  from Cons.prems(1) have nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" and ncr: "no_cast r1"
    by (simp_all add: no_cast_Cons)
  from Cons.prems(2)[unfolded update_value_at_path_Cons] obtain v1 w1 where
    g: "step_get v s = Some v1" and u: "update_value_at_path v1 r1 x = Inr w1"
    and pt: "step_put v s w1 = Some w"
    by blast
  have sp1: "strip_casts (s # r1) = s # strip_casts r1"
    by (rule strip_casts_Cons_other[OF nc])
  from step_put_other[OF g pt nc, of p2] consider
    (a) "strip_casts p2 = []"
  | (b) "get_value_at_path w p2 = get_value_at_path v p2"
  | (c) r2 where "strip_casts p2 = s # strip_casts r2"
      and "get_value_at_path w p2 = get_value_at_path w1 r2"
      and "get_value_at_path v p2 = get_value_at_path v1 r2"
    by blast
  then show ?case
  proof cases
    case a
    with Cons.prems(4) show ?thesis by (simp add: path_prefix_def)
  next
    case b
    thus ?thesis .
  next
    case c
    from Cons.prems(3) have n1: "\<not> path_prefix (strip_casts r1) (strip_casts r2)"
      unfolding sp1 c(1) by (simp add: path_prefix_def)
    from Cons.prems(4) have n2: "\<not> path_prefix (strip_casts r2) (strip_casts r1)"
      unfolding sp1 c(1) by (simp add: path_prefix_def)
    from Cons.IH[OF ncr u n1 n2] c(2,3) show ?thesis by simp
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
