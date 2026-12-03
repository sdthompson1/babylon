theory CorePathNorm
  imports CorePathFacts PlaceOf
begin

(* ========================================================================== *)
(* Paths without the casts that do nothing                                    *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* An array cast in an lvalue path changes the dimensions of the array type
   and the flag of the array value. When a step that is not a cast follows
   it (an index), the cast has no effect on the type, on the value or on the
   updated value: the index reads the elements only. norm_path removes
   every cast that is followed, later in the path, by a step that is not a
   cast. What is left is the path without its casts (strip_casts), and then
   the casts at its end.

   Two paths that are apart (neither is a prefix of the other, casts aside)
   are then literally a common prefix without casts, two different steps
   that are not casts, and two rests. The exchange of two leaves
   (SimPlaceSwap.thy) is proved for paths of that form.

   These are facts about the interpreter alone (type_at_path,
   get_value_at_path, update_value_at_path of CoreInterp.thy). *)


section \<open>Steps that are not casts\<close>

fun is_cast :: "LValuePath \<Rightarrow> bool" where
  "is_cast (LVPath_ArrayCast _) = True"
| "is_cast _ = False"

lemma is_cast_iff: "is_cast s \<longleftrightarrow> (\<exists>dims. s = LVPath_ArrayCast dims)"
  by (cases s) simp_all

lemma not_is_cast_iff: "\<not> is_cast s \<longleftrightarrow> (\<forall>dims. s \<noteq> LVPath_ArrayCast dims)"
  by (cases s) simp_all

lemma strip_casts_filter: "strip_casts p = filter (\<lambda>s. \<not> is_cast s) p"
proof -
  have "(\<lambda>s. case s of LVPath_ArrayCast _ \<Rightarrow> False | _ \<Rightarrow> True) = (\<lambda>s. \<not> is_cast s)"
    by (rule ext) (simp split: LValuePath.splits)
  then show ?thesis by (simp add: strip_casts_def)
qed

lemma strip_casts_no_cast: "s \<in> set (strip_casts p) \<Longrightarrow> \<not> is_cast s"
  by (simp add: strip_casts_filter)

lemma strip_casts_Cons_if: "strip_casts (s # r) = (if is_cast s then strip_casts r else s # strip_casts r)"
  by (simp add: strip_casts_filter)

(* A step of a value after another step has been replaced. *)
lemma step_get_put_other:
  assumes "step_put v s1 x = Some w" and "s1 \<noteq> s2" and "\<not> is_cast s1" and "\<not> is_cast s2"
  shows "step_get w s2 = step_get v s2"
  using assms by (cases v; cases s1; cases s2) (auto split: if_splits simp: update_conv')


section \<open>An update through a prefix\<close>

lemma get_value_at_path_appendD:
  "get_value_at_path v (k @ r) = Inr x \<Longrightarrow> \<exists>vp. get_value_at_path v k = Inr vp \<and> get_value_at_path vp r = Inr x"
proof (induction k arbitrary: v)
  case Nil
  then show ?case by simp
next
  case (Cons s k)
  from Cons.prems[simplified, unfolded get_value_at_path_Cons] obtain v1 where
    sg: "step_get v s = Some v1" and g: "get_value_at_path v1 (k @ r) = Inr x" by blast
  from Cons.IH[OF g] sg show ?case unfolding get_value_at_path_Cons by blast
qed

lemma get_value_at_path_appendI:
  "get_value_at_path v k = Inr vp \<Longrightarrow> get_value_at_path vp r = Inr x \<Longrightarrow> get_value_at_path v (k @ r) = Inr x"
proof (induction k arbitrary: v)
  case Nil
  then show ?case by simp
next
  case (Cons s k)
  from Cons.prems(1)[unfolded get_value_at_path_Cons] obtain v1 where
    sg: "step_get v s = Some v1" and g: "get_value_at_path v1 k = Inr vp" by blast
  have "get_value_at_path v (s # (k @ r)) = Inr x"
    unfolding get_value_at_path_Cons using sg Cons.IH[OF g Cons.prems(2)] by blast
  then show ?case by simp
qed

(* An update below a prefix is an update of the value at the prefix. *)
lemma update_value_at_path_appendD:
  "update_value_at_path v (k @ r) x = Inr w
   \<Longrightarrow> \<exists>vp wp. get_value_at_path v k = Inr vp \<and> update_value_at_path vp r x = Inr wp
              \<and> update_value_at_path v k wp = Inr w"
proof (induction k arbitrary: v w)
  case Nil
  then show ?case by simp
next
  case (Cons s k)
  from Cons.prems[simplified, unfolded update_value_at_path_Cons] obtain v1 w1 where
    sg: "step_get v s = Some v1" and u: "update_value_at_path v1 (k @ r) x = Inr w1"
    and sp: "step_put v s w1 = Some w" by blast
  from Cons.IH[OF u] obtain vp wp where g: "get_value_at_path v1 k = Inr vp"
    and ur: "update_value_at_path vp r x = Inr wp" and uk: "update_value_at_path v1 k wp = Inr w1" by blast
  have "get_value_at_path v (s # k) = Inr vp" unfolding get_value_at_path_Cons using sg g by blast
  moreover have "update_value_at_path v (s # k) wp = Inr w" unfolding update_value_at_path_Cons using sg uk sp by blast
  ultimately show ?case using ur by blast
qed

(* The value at a prefix after an update below it is the updated value
   there, flag included (update_get_prefix has it up to the flag, which is
   all that is true when the update is at the prefix itself). *)
lemma update_get_prefix_exact:
  "update_value_at_path v (p @ rest) x = Inr w \<Longrightarrow> rest \<noteq> []
   \<Longrightarrow> \<exists>vp wp. get_value_at_path v p = Inr vp \<and> update_value_at_path vp rest x = Inr wp
                \<and> get_value_at_path w p = Inr wp"
proof (induction p arbitrary: v w)
  case Nil
  then show ?case by simp
next
  case (Cons s p)
  from Cons.prems(1)[simplified, unfolded update_value_at_path_Cons] obtain v1 w1 where
    sg: "step_get v s = Some v1" and u: "update_value_at_path v1 (p @ rest) x = Inr w1"
    and sp: "step_put v s w1 = Some w" by blast
  from Cons.IH[OF u Cons.prems(2)] obtain vp wp where g: "get_value_at_path v1 p = Inr vp"
    and ur: "update_value_at_path vp rest x = Inr wp" and gw: "get_value_at_path w1 p = Inr wp" by blast
  have sgw: "step_get w s = Some w1"
  proof (cases "is_cast s")
    case False
    show ?thesis by (rule step_get_put_same[OF sp False[unfolded not_is_cast_iff]])
  next
    case True
    then obtain dc where s: "s = LVPath_ArrayCast dc" by (auto simp: is_cast_iff)
    from sg[unfolded s] obtain al sz el where v: "v = CV_Array al sz el" by (cases v) auto
    from sg[unfolded s v] have cond: "(allocatable_dims dc \<longrightarrow> al) \<and> sizes_match_dims sz dc"
      and v1: "v1 = CV_Array (allocatable_dims dc) sz el" by (auto split: if_splits)
    from Cons.prems(2) obtain st r' where pr: "p @ rest = st # r'" by (cases "p @ rest") auto
    from sp[unfolded s v] obtain al1 el1 where w1: "w1 = CV_Array al1 sz el1" and w: "w = CV_Array al sz el1"
      by (auto split: CoreValue.splits if_splits)
    have "al1 = allocatable_dims dc" by (rule update_array_flag[OF u[unfolded v1 w1 pr]])
    then show ?thesis unfolding s w w1 using cond by simp
  qed
  have "get_value_at_path v (s # p) = Inr vp" unfolding get_value_at_path_Cons using sg g by blast
  moreover have "get_value_at_path w (s # p) = Inr wp" unfolding get_value_at_path_Cons using sgw gw by blast
  ultimately show ?case using ur by blast
qed

(* Through a prefix without casts: the value at the prefix after an update
   there is the value that was put, and a second update there replaces the
   first. *)
lemma update_get_same:
  "update_value_at_path v k y = Inr u \<Longrightarrow> \<forall>s \<in> set k. \<not> is_cast s \<Longrightarrow> get_value_at_path u k = Inr y"
proof (induction k arbitrary: v u)
  case Nil
  then show ?case by simp
next
  case (Cons s k)
  from Cons.prems(1)[unfolded update_value_at_path_Cons] obtain v1 w1 where
    sg: "step_get v s = Some v1" and uk: "update_value_at_path v1 k y = Inr w1"
    and sp: "step_put v s w1 = Some u" by blast
  from Cons.prems(2) have nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" and nk: "\<forall>s \<in> set k. \<not> is_cast s"
    by (simp_all add: not_is_cast_iff)
  have "step_get u s = Some w1" by (rule step_get_put_same[OF sp nc])
  with Cons.IH[OF uk nk] show ?case unfolding get_value_at_path_Cons by blast
qed

lemma step_put_put_same:
  assumes "step_put v s y = Some u" and "\<not> is_cast s"
  shows "step_put u s z = step_put v s z"
  using assms by (cases v; cases s) (auto split: if_splits simp: update_conv')

lemma update_update_same:
  "update_value_at_path v k y = Inr u \<Longrightarrow> \<forall>s \<in> set k. \<not> is_cast s
   \<Longrightarrow> update_value_at_path v k z = Inr t \<Longrightarrow> update_value_at_path u k z = Inr t"
proof (induction k arbitrary: v u t)
  case Nil
  then show ?case by simp
next
  case (Cons s k)
  from Cons.prems(1)[unfolded update_value_at_path_Cons] obtain v1 w1 where
    sg: "step_get v s = Some v1" and uk: "update_value_at_path v1 k y = Inr w1"
    and sp: "step_put v s w1 = Some u" by blast
  from Cons.prems(3)[unfolded update_value_at_path_Cons] sg obtain t1 where
    uz: "update_value_at_path v1 k z = Inr t1" and spz: "step_put v s t1 = Some t" by auto
  from Cons.prems(2) have nc: "\<not> is_cast s" and nk: "\<forall>s \<in> set k. \<not> is_cast s" by simp_all
  have g: "step_get u s = Some w1" by (rule step_get_put_same[OF sp nc[unfolded not_is_cast_iff]])
  have "step_put u s t1 = Some t" unfolding step_put_put_same[OF sp nc] by (rule spz)
  with g Cons.IH[OF uk nk uz] show ?case unfolding update_value_at_path_Cons by blast
qed

lemma update_update_same_rev:
  "update_value_at_path v k y = Inr u \<Longrightarrow> \<forall>s \<in> set k. \<not> is_cast s
   \<Longrightarrow> update_value_at_path u k z = Inr t \<Longrightarrow> update_value_at_path v k z = Inr t"
proof (induction k arbitrary: v u t)
  case Nil
  then show ?case by simp
next
  case (Cons s k)
  from Cons.prems(1)[unfolded update_value_at_path_Cons] obtain v1 w1 where
    sg: "step_get v s = Some v1" and uk: "update_value_at_path v1 k y = Inr w1"
    and sp: "step_put v s w1 = Some u" by blast
  from Cons.prems(2) have nc: "\<not> is_cast s" and nk: "\<forall>s \<in> set k. \<not> is_cast s" by simp_all
  have g: "step_get u s = Some w1" by (rule step_get_put_same[OF sp nc[unfolded not_is_cast_iff]])
  from Cons.prems(3)[unfolded update_value_at_path_Cons] g obtain t1 where
    uz: "update_value_at_path w1 k z = Inr t1" and spz: "step_put u s t1 = Some t" by auto
  have "step_put v s t1 = Some t" using spz unfolding step_put_put_same[OF sp nc] .
  with sg Cons.IH[OF uk nk uz] show ?case unfolding update_value_at_path_Cons by blast
qed


section \<open>The normal form\<close>

fun norm_path :: "LValuePath list \<Rightarrow> LValuePath list" where
  "norm_path [] = []"
| "norm_path (s # r) = (if is_cast s \<and> strip_casts r \<noteq> [] then norm_path r else s # norm_path r)"

(* It is the path without casts, and then casts. *)
lemma norm_path_split: "\<exists>cs. norm_path p = strip_casts p @ cs \<and> (\<forall>s \<in> set cs. is_cast s)"
proof (induction p)
  case Nil
  show ?case by (simp add: strip_casts_def)
next
  case (Cons s r)
  from Cons.IH obtain cs where n: "norm_path r = strip_casts r @ cs" and c: "\<forall>s \<in> set cs. is_cast s" by blast
  show ?case
  proof (cases "is_cast s")
    case False
    then show ?thesis using n c by (simp add: strip_casts_Cons_if)
  next
    case True
    show ?thesis
    proof (cases "strip_casts r = []")
      case e: True
      have "norm_path (s # r) = strip_casts (s # r) @ (s # cs)" using True e n by (simp add: strip_casts_Cons_if)
      moreover have "\<forall>t \<in> set (s # cs). is_cast t" using True c by simp
      ultimately show ?thesis by blast
    next
      case False
      then show ?thesis using True n c by (simp add: strip_casts_Cons_if)
    qed
  qed
qed

lemma norm_path_head:
  "strip_casts p \<noteq> [] \<Longrightarrow> \<exists>t r'. norm_path p = t # r' \<and> \<not> is_cast t"
proof -
  assume ne: "strip_casts p \<noteq> []"
  from norm_path_split[of p] obtain cs where n: "norm_path p = strip_casts p @ cs" by blast
  from ne obtain t r0 where s: "strip_casts p = t # r0" by (cases "strip_casts p") auto
  have "t \<in> set (strip_casts p)" unfolding s by simp
  then have "\<not> is_cast t" by (rule strip_casts_no_cast)
  with n s show ?thesis by simp
qed


section \<open>A cast before a step that is not a cast\<close>

lemma type_drop_cast:
  "type_at_path env ty (LVPath_ArrayCast dc # t # r) = Some u \<Longrightarrow> \<not> is_cast t \<Longrightarrow> type_at_path env ty (t # r) = Some u"
  by (cases ty; cases t) (auto split: if_splits)

lemma get_drop_cast:
  assumes g: "get_value_at_path v (LVPath_ArrayCast dc # t # r) = Inr x" and nc: "\<not> is_cast t"
  shows "get_value_at_path v (t # r) = Inr x"
proof -
  from g[unfolded get_value_at_path_Cons[of v "LVPath_ArrayCast dc"]] obtain v1 where
    sg: "step_get v (LVPath_ArrayCast dc) = Some v1" and g1: "get_value_at_path v1 (t # r) = Inr x" by blast
  from sg obtain al sz el where v: "v = CV_Array al sz el" by (cases v) auto
  from sg[unfolded v] have v1: "v1 = CV_Array (allocatable_dims dc) sz el" by (auto split: if_splits)
  show ?thesis using g1 unfolding v v1 get_flag_step[OF nc[unfolded not_is_cast_iff], of al sz el r "allocatable_dims dc"] .
qed

lemma update_drop_cast:
  assumes u: "update_value_at_path v (LVPath_ArrayCast dc # t # r) x = Inr w" and nc: "\<not> is_cast t"
  shows "update_value_at_path v (t # r) x = Inr w"
proof -
  from u[unfolded update_value_at_path_Cons[of v "LVPath_ArrayCast dc"]] obtain v1 w1 where
    sg: "step_get v (LVPath_ArrayCast dc) = Some v1" and u1: "update_value_at_path v1 (t # r) x = Inr w1"
    and sp: "step_put v (LVPath_ArrayCast dc) w1 = Some w" by blast
  from sg obtain al sz el where v: "v = CV_Array al sz el" by (cases v) auto
  from sg[unfolded v] have v1: "v1 = CV_Array (allocatable_dims dc) sz el" by (auto split: if_splits)
  from u1[unfolded update_value_at_path_Cons] obtain v2 w2 where
    sg2: "step_get v1 t = Some v2" and u2: "update_value_at_path v2 r x = Inr w2"
    and sp2: "step_put v1 t w2 = Some w1" by blast
  from sg2 nc obtain idx where t: "t = LVPath_ArrayProj idx" unfolding v1 by (cases t) auto
  from sg2 have lk: "fmlookup el idx = Some v2" unfolding v1 t by simp
  from sp2 lk have w1: "w1 = CV_Array (allocatable_dims dc) sz (fmupd idx w2 el)" unfolding v1 t by simp
  from sp have w: "w = CV_Array al sz (fmupd idx w2 el)" unfolding v w1 by (auto split: if_splits)
  have "step_get v t = Some v2" unfolding v t using lk by simp
  moreover have "step_put v t w2 = Some w" unfolding v t w using lk by simp
  ultimately show ?thesis unfolding update_value_at_path_Cons using u2 by blast
qed


section \<open>The type, the value and the update at the normal form\<close>

lemma type_at_norm_path:
  "type_at_path env ty p = Some u \<Longrightarrow> type_at_path env ty (norm_path p) = Some u"
proof (induction p arbitrary: ty)
  case Nil
  then show ?case by simp
next
  case (Cons s r)
  from Cons.prems obtain ty1 where t1: "type_at_path env ty [s] = Some ty1" and tr: "type_at_path env ty1 r = Some u"
    by (auto simp: type_at_path_Cons1[of env ty s r] split: option.splits)
  have a: "type_at_path env ty (s # norm_path r) = Some u"
    unfolding type_at_path_Cons1_Some[OF t1] by (rule Cons.IH[OF tr])
  show ?case
  proof (cases "is_cast s \<and> strip_casts r \<noteq> []")
    case False
    then show ?thesis using a by auto
  next
    case True
    then obtain dc where s: "s = LVPath_ArrayCast dc" by (auto simp: is_cast_iff)
    from norm_path_head[of r] True obtain t r' where n: "norm_path r = t # r'" and nc: "\<not> is_cast t" by blast
    have "type_at_path env ty (t # r') = Some u" by (rule type_drop_cast[OF a[unfolded s n] nc])
    then show ?thesis using True n by simp
  qed
qed

lemma get_at_norm_path:
  "get_value_at_path v p = Inr x \<Longrightarrow> get_value_at_path v (norm_path p) = Inr x"
proof (induction p arbitrary: v)
  case Nil
  then show ?case by simp
next
  case (Cons s r)
  from Cons.prems[unfolded get_value_at_path_Cons] obtain v1 where
    sg: "step_get v s = Some v1" and g: "get_value_at_path v1 r = Inr x" by blast
  have a: "get_value_at_path v (s # norm_path r) = Inr x"
    unfolding get_value_at_path_Cons using sg Cons.IH[OF g] by blast
  show ?case
  proof (cases "is_cast s \<and> strip_casts r \<noteq> []")
    case False
    then show ?thesis using a by auto
  next
    case True
    then obtain dc where s: "s = LVPath_ArrayCast dc" by (auto simp: is_cast_iff)
    from norm_path_head[of r] True obtain t r' where n: "norm_path r = t # r'" and nc: "\<not> is_cast t" by blast
    have "get_value_at_path v (t # r') = Inr x" by (rule get_drop_cast[OF a[unfolded s n] nc])
    then show ?thesis using True n by simp
  qed
qed

lemma update_at_norm_path:
  "update_value_at_path v p x = Inr w \<Longrightarrow> update_value_at_path v (norm_path p) x = Inr w"
proof (induction p arbitrary: v w)
  case Nil
  then show ?case by simp
next
  case (Cons s r)
  from Cons.prems[unfolded update_value_at_path_Cons] obtain v1 w1 where
    sg: "step_get v s = Some v1" and u: "update_value_at_path v1 r x = Inr w1"
    and sp: "step_put v s w1 = Some w" by blast
  have a: "update_value_at_path v (s # norm_path r) x = Inr w"
    unfolding update_value_at_path_Cons using sg Cons.IH[OF u] sp by blast
  show ?case
  proof (cases "is_cast s \<and> strip_casts r \<noteq> []")
    case False
    then show ?thesis using a by auto
  next
    case True
    then obtain dc where s: "s = LVPath_ArrayCast dc" by (auto simp: is_cast_iff)
    from norm_path_head[of r] True obtain t r' where n: "norm_path r = t # r'" and nc: "\<not> is_cast t" by blast
    have "update_value_at_path v (t # r') x = Inr w" by (rule update_drop_cast[OF a[unfolded s n] nc])
    then show ?thesis using True n by simp
  qed
qed


section \<open>Two paths that are apart\<close>

lemma apart_split:
  "\<not> path_prefix a b \<Longrightarrow> \<not> path_prefix b a \<Longrightarrow> \<exists>k x xs y ys. a = k @ x # xs \<and> b = k @ y # ys \<and> x \<noteq> y"
proof (induction a arbitrary: b)
  case Nil
  then show ?case by (simp add: path_prefix_def)
next
  case (Cons x a)
  from Cons.prems(2) obtain y b' where b: "b = y # b'" by (cases b) (auto simp: path_prefix_def)
  show ?case
  proof (cases "x = y")
    case False
    have "x # a = [] @ x # a \<and> b = [] @ y # b' \<and> x \<noteq> y" using b False by simp
    then show ?thesis by blast
  next
    case True
    from Cons.prems have "\<not> path_prefix a b'" and "\<not> path_prefix b' a"
      unfolding b True path_prefix_append_iff by auto
    from Cons.IH[OF this] obtain k x' xs y' ys where "a = k @ x' # xs" "b' = k @ y' # ys" "x' \<noteq> y'" by blast
    then have "x # a = (x # k) @ x' # xs \<and> b = (x # k) @ y' # ys \<and> x' \<noteq> y'" using b True by simp
    then show ?thesis by blast
  qed
qed

(* The normal forms of two paths that are apart: a common prefix without
   casts, two different steps that are not casts, and the rests. *)
lemma norm_paths_apart:
  assumes "\<not> path_prefix (strip_casts p1) (strip_casts p2)" and "\<not> path_prefix (strip_casts p2) (strip_casts p1)"
  shows "\<exists>k s1 r1 s2 r2. norm_path p1 = k @ s1 # r1 \<and> norm_path p2 = k @ s2 # r2 \<and> s1 \<noteq> s2
           \<and> \<not> is_cast s1 \<and> \<not> is_cast s2 \<and> (\<forall>s \<in> set k. \<not> is_cast s)"
proof -
  from apart_split[OF assms] obtain k s1 x1 s2 x2 where
    a: "strip_casts p1 = k @ s1 # x1" and b: "strip_casts p2 = k @ s2 # x2" and ne: "s1 \<noteq> s2" by blast
  from norm_path_split[of p1] obtain c1 where n1: "norm_path p1 = strip_casts p1 @ c1" by blast
  from norm_path_split[of p2] obtain c2 where n2: "norm_path p2 = strip_casts p2 @ c2" by blast
  have in1: "\<And>s. s \<in> set (k @ s1 # x1) \<Longrightarrow> \<not> is_cast s" using strip_casts_no_cast[of _ p1] unfolding a .
  have in2: "\<And>s. s \<in> set (k @ s2 # x2) \<Longrightarrow> \<not> is_cast s" using strip_casts_no_cast[of _ p2] unfolding b .
  have "norm_path p1 = k @ s1 # (x1 @ c1)" unfolding n1 a by simp
  moreover have "norm_path p2 = k @ s2 # (x2 @ c2)" unfolding n2 b by simp
  moreover have "\<not> is_cast s1" by (rule in1) simp
  moreover have "\<not> is_cast s2" by (rule in2) simp
  moreover have "\<forall>s \<in> set k. \<not> is_cast s" using in1 by simp
  ultimately show ?thesis using ne by blast
qed

end
