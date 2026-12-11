theory SimLeaves
  imports SimPlaceSwap RepValLive
begin

(* ========================================================================== *)
(* Several parts of a value replaced at once                                  *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* An extern function writes through all its ref arguments before the caller
   sees the memory again, and several of them may be parts of one cell.
   place_update_node (SimPlaceUpdate.thy) carries one changed leaf up to its
   node, between two memories that differ in one byte range. Here a node has
   any number of leaves below it, at paths that are apart, and the two
   memories are related by frame_kept: outside the ranges R and the blocks X
   the old memory is kept. Each leaf is represented in the new memory by its
   new value, which owns what it reaches. Then the node is represented in the
   new memory by the value that Core's updates give, one after the other, and
   owns what it reaches: what it reached without the old leaves, and what the
   new leaves reach.

   The proof builds the node in the new memory from all its components at
   once (record_all, fixed_array_all, RepValTwo.thy), by induction on the
   paths: no memory between the two is needed, so a new leaf may reach a
   block that the old value of another leaf reached. *)


section \<open>Leaves, and Core's updates at them\<close>

(* A leaf below a node: the path from the node, without casts; the type and
   the place of the value there; the new value; a set of blocks that the old
   value reached; and a set of blocks that holds what the new value
   reaches. *)
record MLeaf =
  ML_Path :: "LValuePath list"
  ML_Ty :: CoreType
  ML_Ptr :: MPtr
  ML_New :: CoreValue
  ML_Old :: "nat set"
  ML_Reach :: "nat set"

(* Core's updates at the leaves, in the order of the list. *)
fun upds :: "CoreValue \<Rightarrow> MLeaf list \<Rightarrow> CoreValue option" where
  "upds v [] = Some v"
| "upds v (lf # ls) = (case update_value_at_path v (ML_Path lf) (ML_New lf) of
                          Inr v' \<Rightarrow> upds v' ls
                        | Inl _ \<Rightarrow> None)"

(* The leaves below the component at the step s, seen from it. *)
definition sub_leaves :: "LValuePath \<Rightarrow> MLeaf list \<Rightarrow> MLeaf list" where
  "sub_leaves s ls = map (\<lambda>lf. lf \<lparr> ML_Path := tl (ML_Path lf) \<rparr>)
                         (filter (\<lambda>lf. ML_Path lf \<noteq> [] \<and> hd (ML_Path lf) = s) ls)"

(* No leaf is the node itself, and no path starts with a cast. *)
definition heads_ok :: "MLeaf list \<Rightarrow> bool" where
  "heads_ok ls \<longleftrightarrow> (\<forall>lf \<in> set ls. ML_Path lf \<noteq> [] \<and> \<not> is_cast (hd (ML_Path lf)))"

(* The leaves are apart: no path is a prefix of another, and what two new
   values reach is disjoint. *)
definition leaves_apart :: "MLeaf list \<Rightarrow> bool" where
  "leaves_apart ls \<longleftrightarrow>
     distinct ls
     \<and> (\<forall>l1 \<in> set ls. \<forall>l2 \<in> set ls. l1 \<noteq> l2 \<longrightarrow>
           \<not> path_prefix (ML_Path l1) (ML_Path l2) \<and> ML_Reach l1 \<inter> ML_Reach l2 = {})"

lemma sub_leaves_Nil [simp]: "sub_leaves s [] = []"
  by (simp add: sub_leaves_def)

lemma sub_leaves_set:
  "lf' \<in> set (sub_leaves s ls) \<longleftrightarrow>
     (\<exists>lf \<in> set ls. ML_Path lf \<noteq> [] \<and> hd (ML_Path lf) = s \<and> lf' = lf \<lparr> ML_Path := tl (ML_Path lf) \<rparr>)"
  unfolding sub_leaves_def by auto

lemma sub_leaves_fields:
  assumes "lf' \<in> set (sub_leaves s ls)"
  obtains lf where "lf \<in> set ls" and "ML_Path lf = s # ML_Path lf'" and "ML_Ty lf' = ML_Ty lf"
    and "ML_Ptr lf' = ML_Ptr lf" and "ML_New lf' = ML_New lf" and "ML_Old lf' = ML_Old lf"
    and "ML_Reach lf' = ML_Reach lf"
proof -
  from assms obtain lf where a: "lf \<in> set ls" and ne: "ML_Path lf \<noteq> []" and h: "hd (ML_Path lf) = s"
    and e: "lf' = lf \<lparr> ML_Path := tl (ML_Path lf) \<rparr>" unfolding sub_leaves_set by blast
  have "ML_Path lf = s # ML_Path lf'" using ne h unfolding e by (cases "ML_Path lf") simp_all
  then show thesis using a e by (intro that[of lf]) simp_all
qed

lemma sub_leaves_mem:
  assumes "lf \<in> set ls" and "ML_Path lf = s # rest"
  shows "lf \<lparr> ML_Path := rest \<rparr> \<in> set (sub_leaves s ls)"
  unfolding sub_leaves_set using assms by (intro bexI[of _ lf]) simp_all

lemma path_prefix_Cons_same: "path_prefix (s # p) (s # q) = path_prefix p q"
  by (simp add: path_prefix_def)

lemma sub_leaves_apart:
  assumes "leaves_apart ls"
  shows "leaves_apart (sub_leaves s ls)"
  unfolding leaves_apart_def
proof (intro conjI ballI impI)
  from assms have d: "distinct ls" unfolding leaves_apart_def by blast
  let ?F = "filter (\<lambda>lf. ML_Path lf \<noteq> [] \<and> hd (ML_Path lf) = s) ls"
  have "inj_on (\<lambda>lf. lf \<lparr> ML_Path := tl (ML_Path lf) \<rparr>) (set ?F)"
  proof (rule inj_onI)
    fix x y :: MLeaf assume x: "x \<in> set ?F" and y: "y \<in> set ?F"
      and e: "x \<lparr> ML_Path := tl (ML_Path x) \<rparr> = y \<lparr> ML_Path := tl (ML_Path y) \<rparr>"
    from x have nx: "ML_Path x \<noteq> []" and hx: "hd (ML_Path x) = s" by simp_all
    from y have ny: "ML_Path y \<noteq> []" and hy: "hd (ML_Path y) = s" by simp_all
    have px: "ML_Path x = s # tl (ML_Path x)" by (metis list.collapse nx hx)
    have py: "ML_Path y = s # tl (ML_Path y)" by (metis list.collapse ny hy)
    from e have t: "tl (ML_Path x) = tl (ML_Path y)" by (cases x; cases y) simp
    have "ML_Path x = ML_Path y" using px py t by simp
    with e show "x = y" by (cases x; cases y) simp
  qed
  then show "distinct (sub_leaves s ls)" unfolding sub_leaves_def using d by (simp add: distinct_map)
next
  fix l1 l2 assume a1: "l1 \<in> set (sub_leaves s ls)" and a2: "l2 \<in> set (sub_leaves s ls)" and ne: "l1 \<noteq> l2"
  from a1[unfolded sub_leaves_set] obtain f1 where f1: "f1 \<in> set ls" and n1: "ML_Path f1 \<noteq> []"
    and h1: "hd (ML_Path f1) = s" and e1: "l1 = f1 \<lparr> ML_Path := tl (ML_Path f1) \<rparr>" by blast
  from a2[unfolded sub_leaves_set] obtain f2 where f2: "f2 \<in> set ls" and n2: "ML_Path f2 \<noteq> []"
    and h2: "hd (ML_Path f2) = s" and e2: "l2 = f2 \<lparr> ML_Path := tl (ML_Path f2) \<rparr>" by blast
  have p1: "ML_Path f1 = s # ML_Path l1" using n1 h1 unfolding e1 by (cases "ML_Path f1") simp_all
  have p2: "ML_Path f2 = s # ML_Path l2" using n2 h2 unfolding e2 by (cases "ML_Path f2") simp_all
  have r1: "ML_Reach l1 = ML_Reach f1" unfolding e1 by simp
  have r2: "ML_Reach l2 = ML_Reach f2" unfolding e2 by simp
  have nf: "f1 \<noteq> f2"
  proof
    assume "f1 = f2"
    then have "l1 = l2" unfolding e1 e2 by simp
    with ne show False by simp
  qed
  from assms[unfolded leaves_apart_def] f1 f2 nf
  have np: "\<not> path_prefix (ML_Path f1) (ML_Path f2)" and dj: "ML_Reach f1 \<inter> ML_Reach f2 = {}" by blast+
  show "\<not> path_prefix (ML_Path l1) (ML_Path l2)" using np unfolding p1 p2 path_prefix_Cons_same .
  show "ML_Reach l1 \<inter> ML_Reach l2 = {}" using dj r1 r2 by simp
qed

(* A leaf at the node itself is the only leaf. *)
lemma leaves_apart_root:
  assumes ap: "leaves_apart ls" and lf: "lf \<in> set ls" and p: "ML_Path lf = []"
  shows "ls = [lf]"
proof -
  have "l2 = lf" if "l2 \<in> set ls" for l2
  proof (rule ccontr)
    assume "l2 \<noteq> lf"
    then have ne: "lf \<noteq> l2" by (rule not_sym)
    note A = ap[unfolded leaves_apart_def, THEN conjunct2, rule_format, OF lf that ne]
    from conjunct1[OF A] show False unfolding p by (simp add: path_prefix_def)
  qed
  then have s: "set ls = {lf}" using lf by blast
  from ap have d: "distinct ls" unfolding leaves_apart_def by blast
  have "length ls = 1" using distinct_card[OF d] s by simp
  then obtain y where "ls = [y]" by (cases ls) auto
  with s show ?thesis by simp
qed

lemma step_get_put_same:
  assumes "step_put v s x = Some w" and "\<not> is_cast s"
  shows "step_get w s = Some x"
  using assms by (cases v; cases s) (auto split: if_splits simp: update_conv')

(* A step that is not a cast keeps the form of the value. *)
lemma step_put_shape:
  assumes "step_put v s x = Some w" and "\<not> is_cast s"
  shows "(\<forall>fvs. v = CV_Record fvs \<longrightarrow> (\<exists>fvs'. w = CV_Record fvs' \<and> map fst fvs' = map fst fvs))
       \<and> (\<forall>c pl. v = CV_Variant c pl \<longrightarrow> (\<exists>pl'. w = CV_Variant c pl'))
       \<and> (\<forall>al sz el. v = CV_Array al sz el \<longrightarrow> (\<exists>el'. w = CV_Array al sz el' \<and> fmdom el' = fmdom el))"
proof (cases s)
  case (LVPath_RecordProj f)
  from assms(1) obtain flds where v: "v = CV_Record flds" and mo: "map_of flds f \<noteq> None"
    and w: "w = CV_Record (AList.update f x flds)"
    unfolding LVPath_RecordProj by (cases v) (auto split: if_splits)
  from mo have "f \<in> set (map fst flds)" by (simp add: map_of_eq_None_iff)
  then have "map fst (AList.update f x flds) = map fst flds" by (simp add: update_keys)
  then show ?thesis unfolding v w by simp
next
  case (LVPath_VariantProj c)
  from assms(1) show ?thesis unfolding LVPath_VariantProj by (cases v) (auto split: if_splits)
next
  case (LVPath_ArrayProj idx)
  from assms(1) obtain al sz el where v: "v = CV_Array al sz el" and lk: "fmlookup el idx \<noteq> None"
    and w: "w = CV_Array al sz (fmupd idx x el)"
    unfolding LVPath_ArrayProj by (cases v) (auto split: if_splits)
  from lk obtain y where "fmlookup el idx = Some y" by auto
  then have "idx |\<in>| fmdom el" by (rule fmdomI)
  then have "fmdom (fmupd idx x el) = fmdom el" by auto
  then show ?thesis unfolding v w by simp
next
  case (LVPath_ArrayCast dims)
  with assms(2) show ?thesis by simp
qed

lemma upds_shape:
  assumes "upds v ls = Some w" and "heads_ok ls"
  shows "(\<forall>fvs. v = CV_Record fvs \<longrightarrow> (\<exists>fvs'. w = CV_Record fvs' \<and> map fst fvs' = map fst fvs))
       \<and> (\<forall>c pl. v = CV_Variant c pl \<longrightarrow> (\<exists>pl'. w = CV_Variant c pl'))
       \<and> (\<forall>al sz el. v = CV_Array al sz el \<longrightarrow> (\<exists>el'. w = CV_Array al sz el' \<and> fmdom el' = fmdom el))"
  using assms
proof (induction ls arbitrary: v)
  case Nil
  then show ?case by simp
next
  case (Cons lf ls)
  from Cons.prems(2) obtain s1 rest where p: "ML_Path lf = s1 # rest" and nc1: "\<not> is_cast s1" and hk: "heads_ok ls"
    unfolding heads_ok_def by (cases "ML_Path lf") auto
  from Cons.prems(1) obtain v1 where u: "update_value_at_path v (s1 # rest) (ML_New lf) = Inr v1"
    and r: "upds v1 ls = Some w" by (auto simp: p split: sum.splits)
  from u[unfolded update_value_at_path_Cons] obtain va wa where sp: "step_put v s1 wa = Some v1" by blast
  note S = step_put_shape[OF sp nc1]
  note I = Cons.IH[OF r hk]
  show ?case
  proof (intro conjI allI impI)
    fix fvs assume "v = CV_Record fvs"
    with S obtain f1 where "v1 = CV_Record f1" and "map fst f1 = map fst fvs" by blast
    with I show "\<exists>fvs'. w = CV_Record fvs' \<and> map fst fvs' = map fst fvs" by auto
  next
    fix c pl assume "v = CV_Variant c pl"
    with S obtain p1 where "v1 = CV_Variant c p1" by blast
    with I show "\<exists>pl'. w = CV_Variant c pl'" by auto
  next
    fix al sz el assume "v = CV_Array al sz el"
    with S obtain e1 where "v1 = CV_Array al sz e1" and "fmdom e1 = fmdom el" by blast
    with I show "\<exists>el'. w = CV_Array al sz el' \<and> fmdom el' = fmdom el" by auto
  qed
qed

(* The component at a step after the updates: the updates below it. *)
lemma upds_step:
  assumes "upds v ls = Some w" and "heads_ok ls" and "\<not> is_cast s" and "step_get v s = Some vc"
  shows "\<exists>wc. upds vc (sub_leaves s ls) = Some wc \<and> step_get w s = Some wc"
  using assms
proof (induction ls arbitrary: v vc)
  case Nil
  then show ?case by simp
next
  case (Cons lf ls)
  from Cons.prems(2) obtain s1 rest where p: "ML_Path lf = s1 # rest" and nc1: "\<not> is_cast s1" and hk: "heads_ok ls"
    unfolding heads_ok_def by (cases "ML_Path lf") auto
  from Cons.prems(1) obtain v1 where u: "update_value_at_path v (s1 # rest) (ML_New lf) = Inr v1"
    and r: "upds v1 ls = Some w" by (auto simp: p split: sum.splits)
  from u[unfolded update_value_at_path_Cons] obtain va wa where sg: "step_get v s1 = Some va"
    and ua: "update_value_at_path va rest (ML_New lf) = Inr wa" and sp: "step_put v s1 wa = Some v1" by blast
  show ?case
  proof (cases "s1 = s")
    case True
    have vc: "va = vc" using sg Cons.prems(4) True by simp
    have g1: "step_get v1 s = Some wa" using step_get_put_same[OF sp nc1] True by simp
    from Cons.IH[OF r hk Cons.prems(3) g1] obtain wc where a: "upds wa (sub_leaves s ls) = Some wc"
      and b: "step_get w s = Some wc" by blast
    have "sub_leaves s (lf # ls) = lf \<lparr> ML_Path := rest \<rparr> # sub_leaves s ls"
      unfolding sub_leaves_def using p True by simp
    then have "upds vc (sub_leaves s (lf # ls)) = Some wc" using ua a vc by simp
    with b show ?thesis by blast
  next
    case False
    have g1: "step_get v1 s = Some vc" using step_get_put_other[OF sp False nc1 Cons.prems(3)] Cons.prems(4) by simp
    from Cons.IH[OF r hk Cons.prems(3) g1] obtain wc where a: "upds vc (sub_leaves s ls) = Some wc"
      and b: "step_get w s = Some wc" by blast
    have "sub_leaves s (lf # ls) = sub_leaves s ls" unfolding sub_leaves_def using p False by simp
    with a b show ?thesis by simp
  qed
qed

(* The paths below a component are shorter. *)
lemma sub_leaves_less:
  assumes "heads_ok ls" and "ls \<noteq> []"
  shows "sum_list (map (\<lambda>lf. length (ML_Path lf)) (sub_leaves s ls)) < sum_list (map (\<lambda>lf. length (ML_Path lf)) ls)"
proof -
  have le: "sum_list (map (\<lambda>lf. length (ML_Path lf)) (sub_leaves s ls)) + length (sub_leaves s ls)
            \<le> sum_list (map (\<lambda>lf. length (ML_Path lf)) ls)" if "heads_ok ls" for ls
    using that
  proof (induction ls)
    case Nil
    then show ?case by simp
  next
    case (Cons lf ls)
    from Cons.prems have ne: "ML_Path lf \<noteq> []" and hk: "heads_ok ls" unfolding heads_ok_def by simp_all
    from ne have l: "length (ML_Path lf) = Suc (length (tl (ML_Path lf)))" by (cases "ML_Path lf") simp_all
    show ?case using Cons.IH[OF hk] l unfolding sub_leaves_def by simp
  qed
  from assms obtain lf ls' where ls: "ls = lf # ls'" by (cases ls) auto
  from assms(1) have "ML_Path lf \<noteq> []" unfolding ls heads_ok_def by simp
  then have pos: "0 < sum_list (map (\<lambda>lf. length (ML_Path lf)) ls)" unfolding ls by simp
  show ?thesis
  proof (cases "sub_leaves s ls = []")
    case True
    then show ?thesis using pos by simp
  next
    case False
    then have "0 < length (sub_leaves s ls)" by simp
    with le[OF assms(1)] show ?thesis by linarith
  qed
qed


(* The measure of the induction: the lengths of the paths. *)
abbreviation msz :: "MLeaf list \<Rightarrow> nat" where
  "msz ls \<equiv> sum_list (map (\<lambda>lf. length (ML_Path lf)) ls)"


section \<open>The two memories\<close>

(* A byte that a range of R covers; and a byte in the range of n bytes at
   q. *)
definition dirty :: "(MPtr \<times> nat) set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "dirty RR b k \<longleftrightarrow> (\<exists>ofs n. (MP_Addr b ofs, n) \<in> RR \<and> ofs \<le> k \<and> k < ofs + n)"

definition in_range :: "MPtr \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "in_range q n b k \<longleftrightarrow> (\<exists>ofs. q = MP_Addr b ofs \<and> ofs \<le> k \<and> k < ofs + n)"

lemma in_range_Addr [simp]: "in_range (MP_Addr b' ofs) n b k \<longleftrightarrow> b' = b \<and> ofs \<le> k \<and> k < ofs + n"
  unfolding in_range_def by auto

lemma in_range_off:
  assumes "in_range (ptr_off q oc) n b k" and "oc + n \<le> N"
  shows "in_range q N b k"
  using assms unfolding in_range_def by (cases q) auto

(* A type whose components are in its own bytes: not a descriptor. *)
definition inplace :: "CoreType \<Rightarrow> bool" where
  "inplace ty \<longleftrightarrow> (\<forall>elemTy dims. ty = CoreTy_Array elemTy dims \<longrightarrow> dims_all_fixed dims)"

lemma path_step_inplace:
  assumes "path_step env enc mem ty bs s = Some (ty1, bs1, l)" and "inplace ty"
  shows "\<exists>oc. l = PL_Here oc"
  using assms unfolding inplace_def by (cases ty; cases s) (auto split: option.splits if_splits)

context codegen_sim
begin

(* The value u of type ty is represented at q in the memory mx, owns what it
   reaches, and reaches only blocks of X. *)
definition leaf_new :: "MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> nat set \<Rightarrow> bool" where
  "leaf_new mx ty q u X \<longleftrightarrow>
     (\<exists>bs. mem_read mx q (gsz genv enc ty) = Some bs \<and> rep_val genv enc hmap mx ty u bs
         \<and> val_owned genv enc mx ty u bs \<and> reach_blocks genv enc mx ty u bs \<subseteq> X)"

lemma leaf_new_mono: "leaf_new mx ty q u X \<Longrightarrow> X \<subseteq> Y \<Longrightarrow> leaf_new mx ty q u Y"
  unfolding leaf_new_def by blast

lemma nocast_complete:
  assumes "no_cast p" and "is_complete_type ty" and "type_at_path genv ty p = Some ty'"
  shows "is_complete_type ty'"
proof (cases "p = []")
  case True
  with assms show ?thesis by simp
next
  case False
  show ?thesis
    by (rule nocast_path_complete[OF False _ assms(3)]) (use assms(1,2) in \<open>auto simp: no_cast_def not_is_cast_iff\<close>)
qed

(* The memories mem (before) and mem' (after): outside the ranges RR and the
   blocks DX, mem' is mem. G is the footprint of the places. *)
context
  fixes mem mem' :: MMem and RR :: "(MPtr \<times> nat) set" and DX :: "nat set" and G :: "nat set"
  assumes fk: "frame_kept RR DX mem mem'"
begin

lemma fk_read:
  assumes rd: "mem_read mem (MP_Addr b ofs) n = Some bs" and bD: "b \<notin> DX"
  shows "\<exists>bs''. mem_read mem' (MP_Addr b ofs) n = Some bs'' \<and> length bs'' = n
            \<and> (\<forall>k < n. \<not> dirty RR b (ofs + k) \<longrightarrow> bs'' ! k = bs ! k)"
proof -
  from mem_read_Some_block[OF rd] obtain data where l: "fmlookup (MM_Blocks mem) b = Some data"
    and le: "ofs + n \<le> length data" and bs: "bs = slice ofs n data" by auto
  from frame_kept_live[OF fk l bD] obtain data' where l': "fmlookup (MM_Blocks mem') b = Some data'"
    and len: "length data' = length data"
    and eq: "\<forall>k < length data. (\<forall>ofs n. (MP_Addr b ofs, n) \<in> RR \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                \<longrightarrow> data' ! k = data ! k" by blast
  have rd': "mem_read mem' (MP_Addr b ofs) n = Some (take n (drop ofs data'))"
    using l' len le by (simp add: mem_read_def)
  have "take n (drop ofs data') ! k = bs ! k" if k: "k < n" and nd: "\<not> dirty RR b (ofs + k)" for k
  proof -
    have a: "\<forall>ofs' n'. (MP_Addr b ofs', n') \<in> RR \<longrightarrow> \<not> (ofs' \<le> ofs + k \<and> ofs + k < ofs' + n')"
      using nd unfolding dirty_def by blast
    have "data' ! (ofs + k) = data ! (ofs + k)" by (rule eq[rule_format]) (use a k le in auto)
    then show ?thesis unfolding bs slice_def using k le len by simp
  qed
  moreover have "length (take n (drop ofs data')) = n" using le len by simp
  ultimately show ?thesis using rd' by blast
qed

lemma fk_read_clean:
  assumes rd: "mem_read mem (MP_Addr b ofs) n = Some bs" and bD: "b \<notin> DX"
    and cl: "\<forall>k. ofs \<le> k \<and> k < ofs + n \<longrightarrow> \<not> dirty RR b k"
  shows "mem_read mem' (MP_Addr b ofs) n = Some bs"
proof -
  from fk_read[OF rd bD] obtain bs'' where rd': "mem_read mem' (MP_Addr b ofs) n = Some bs''"
    and len: "length bs'' = n" and eq: "\<forall>k < n. \<not> dirty RR b (ofs + k) \<longrightarrow> bs'' ! k = bs ! k" by blast
  have "bs'' = bs"
  proof (rule nth_equalityI)
    show "length bs'' = length bs" using len mem_read_len[OF rd] by simp
    fix k assume "k < length bs''"
    then have k: "k < n" using len by simp
    show "bs'' ! k = bs ! k" by (rule eq[rule_format, OF k]) (use cl k in simp)
  qed
  with rd' show ?thesis by simp
qed

lemma fk_blocks_agree:
  assumes live: "\<forall>b \<in> S. fmlookup (MM_Blocks mem) b \<noteq> None" and dj: "S \<inter> DX = {}"
    and cl: "\<forall>b \<in> S. \<forall>k. \<not> dirty RR b k"
  shows "blocks_agree mem mem' S"
  unfolding blocks_agree_def
proof
  fix b assume b: "b \<in> S"
  from live b obtain data where l: "fmlookup (MM_Blocks mem) b = Some data" by auto
  have bD: "b \<notin> DX" using b dj by blast
  from frame_kept_live[OF fk l bD] obtain data' where l': "fmlookup (MM_Blocks mem') b = Some data'"
    and len: "length data' = length data"
    and eq: "\<forall>k < length data. (\<forall>ofs n. (MP_Addr b ofs, n) \<in> RR \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                \<longrightarrow> data' ! k = data ! k" by blast
  have "data' = data"
  proof (rule nth_equalityI[OF len])
    fix k assume "k < length data'"
    then have k: "k < length data" using len by simp
    have a: "\<forall>ofs n. (MP_Addr b ofs, n) \<in> RR \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n)"
      using cl[rule_format, OF b, of k] unfolding dirty_def by blast
    show "data' ! k = data ! k" by (rule eq[rule_format, OF k]) (use a in blast)
  qed
  with l l' show "fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks mem) b" by simp
qed


section \<open>A node and the leaves below it\<close>

(* What is asked of a leaf below the node of type ty at q with the value v:
   its path has no cast and leads to its place and type; the blocks of
   ML_Old were reached by the value there; and the new value is represented
   at the place in the new memory. *)
definition leaf_ok :: "CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> MLeaf \<Rightarrow> bool" where
  "leaf_ok ty q v lf \<longleftrightarrow>
     no_cast (ML_Path lf)
     \<and> place_of G genv enc mem ty q (ML_Path lf) (ML_Ptr lf)
     \<and> type_at_path genv ty (ML_Path lf) = Some (ML_Ty lf)
     \<and> (\<exists>vL bsL. get_value_at_path v (ML_Path lf) = Inr vL
           \<and> mem_read mem (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) = Some bsL
           \<and> ML_Old lf \<subseteq> reach_blocks genv enc mem (ML_Ty lf) vL bsL)
     \<and> leaf_new mem' (ML_Ty lf) (ML_Ptr lf) (ML_New lf) (ML_Reach lf)"

(* What the node reaches apart from the old leaves. *)
definition old_rest :: "CoreType \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> MLeaf list \<Rightarrow> nat set" where
  "old_rest ty v bs ls = reach_blocks genv enc mem ty v bs - \<Union> (ML_Old ` set ls)"

(* The node against the change of the memory: a byte of a range of RR that is
   in the bytes of the node, or in a block that it still reaches, is in the
   bytes of a leaf; no block of DX is the node's own or still reached; and
   what the new leaves reach is apart from what the node still reaches. *)
definition node_frame :: "CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> MLeaf list \<Rightarrow> bool" where
  "node_frame ty q v bs ls \<longleftrightarrow>
     (\<forall>b k. dirty RR b k \<longrightarrow> in_range q (gsz genv enc ty) b k \<or> b \<in> old_rest ty v bs ls
          \<longrightarrow> (\<exists>lf \<in> set ls. in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b k))
     \<and> DX \<inter> old_rest ty v bs ls = {}
     \<and> (\<forall>b ofs. q = MP_Addr b ofs \<longrightarrow> b \<notin> DX)
     \<and> (\<forall>lf \<in> set ls. ML_Reach lf \<inter> old_rest ty v bs ls = {})"

lemma node_frameD:
  assumes "node_frame ty q v bs ls"
  shows "\<And>b k. dirty RR b k \<Longrightarrow> in_range q (gsz genv enc ty) b k \<or> b \<in> old_rest ty v bs ls
          \<Longrightarrow> \<exists>lf \<in> set ls. in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b k"
    and "DX \<inter> old_rest ty v bs ls = {}"
    and "\<And>b ofs. q = MP_Addr b ofs \<Longrightarrow> b \<notin> DX"
    and "\<And>lf. lf \<in> set ls \<Longrightarrow> ML_Reach lf \<inter> old_rest ty v bs ls = {}"
  using assms unfolding node_frame_def by blast+

(* The bytes of the node can be read in the new memory. *)
lemma node_read:
  assumes own: "own_at mem ty q v bs" and nf: "node_frame ty q v bs ls"
  shows "\<exists>b ofs bs''. q = MP_Addr b ofs \<and> mem_read mem' q (gsz genv enc ty) = Some bs''
           \<and> length bs'' = gsz genv enc ty
           \<and> (\<forall>k < gsz genv enc ty. \<not> dirty RR b (ofs + k) \<longrightarrow> bs'' ! k = bs ! k)"
proof -
  note o = own_atD[OF own]
  from mem_read_Some_block[OF o(1)] obtain b ofs where q: "q = MP_Addr b ofs" by blast
  have bD: "b \<notin> DX" by (rule node_frameD(3)[OF nf q])
  from fk_read[OF o(1)[unfolded q] bD] show ?thesis unfolding q by blast
qed

(* A node with no leaf below it is as it was. *)
lemma kept_node:
  assumes own: "own_at mem ty q v bs" and nf: "node_frame ty q v bs []"
  shows "leaf_new mem' ty q v (reach_blocks genv enc mem ty v bs)"
proof -
  note o = own_atD[OF own]
  let ?R = "reach_blocks genv enc mem ty v bs"
  have orr: "old_rest ty v bs [] = ?R" unfolding old_rest_def by simp
  from mem_read_Some_block[OF o(1)] obtain b ofs where q: "q = MP_Addr b ofs" by blast
  have bD: "b \<notin> DX" by (rule node_frameD(3)[OF nf q])
  have rd': "mem_read mem' q (gsz genv enc ty) = Some bs" unfolding q
  proof (rule fk_read_clean[OF o(1)[unfolded q] bD], intro allI impI notI)
    fix k assume k: "ofs \<le> k \<and> k < ofs + gsz genv enc ty" and dk: "dirty RR b k"
    from node_frameD(1)[OF nf dk] k show False unfolding q by simp
  qed
  have ag: "blocks_agree mem mem' ?R"
  proof (rule fk_blocks_agree)
    show "\<forall>b \<in> ?R. fmlookup (MM_Blocks mem) b \<noteq> None" using rep_val_reach_live[OF venc o(2)] by blast
    show "?R \<inter> DX = {}" using node_frameD(2)[OF nf] unfolding orr by blast
    show "\<forall>b \<in> ?R. \<forall>k. \<not> dirty RR b k"
    proof (intro ballI allI notI)
      fix b1 k assume "b1 \<in> ?R" and dk: "dirty RR b1 k"
      then have "b1 \<in> old_rest ty v bs []" unfolding orr by simp
      from node_frameD(1)[OF nf dk disjI2[OF this]] show False by simp
    qed
  qed
  have "rep_val genv enc hmap mem' ty v bs" by (rule rep_val_frame[OF venc o(2) ag])
  moreover have "val_owned genv enc mem' ty v bs" using RepValUpdate.val_owned_agree[OF ag] o(3) by simp
  moreover have "reach_blocks genv enc mem' ty v bs = ?R" by (rule reach_blocks_agree[OF ag])
  ultimately show ?thesis unfolding leaf_new_def using rd' by auto
qed

(* Where a leaf below a node is: what its old value reached is reached by
   the node, and its bytes are in the bytes of the node or in a block that
   the node reaches. *)
lemma leaf_inside:
  assumes own: "own_at mem ty q v bs" and ct: "is_complete_type ty" and lo: "leaf_ok ty q v lf"
  shows "ML_Old lf \<subseteq> reach_blocks genv enc mem ty v bs"
    and "in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b k
         \<Longrightarrow> in_range q (gsz genv enc ty) b k \<or> b \<in> reach_blocks genv enc mem ty v bs"
proof -
  from lo[unfolded leaf_ok_def] obtain vL bsL where ncp: "no_cast (ML_Path lf)"
    and po: "place_of G genv enc mem ty q (ML_Path lf) (ML_Ptr lf)"
    and tp: "type_at_path genv ty (ML_Path lf) = Some (ML_Ty lf)"
    and go: "get_value_at_path v (ML_Path lf) = Inr vL"
    and rdL: "mem_read mem (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) = Some bsL"
    and old: "ML_Old lf \<subseteq> reach_blocks genv enc mem (ML_Ty lf) vL bsL" by blast
  from mem_read_Some_block[OF rdL] obtain bL offL where qL: "ML_Ptr lf = MP_Addr bL offL" by blast
  have ctL: "is_complete_type (ML_Ty lf)" by (rule nocast_complete[OF ncp ct tp])
  note nd = node_solid[OF solid_complete[OF ct] own]
  from node_leaf[OF nd po[unfolded qL] tp ctL go] obtain bso where
    rdo: "mem_read mem (MP_Addr bL offL) (gsz genv enc (ML_Ty lf)) = Some bso"
    and sub: "reach_blocks genv enc mem (ML_Ty lf) vL bso \<subseteq> reach_blocks genv enc mem ty v bs"
    and ins: "gsz genv enc (ML_Ty lf) = 0 \<or> bL \<in> reach_blocks genv enc mem ty v bs
               \<or> (\<exists>off0. q = MP_Addr bL off0 \<and> off0 \<le> offL \<and> offL + gsz genv enc (ML_Ty lf) \<le> off0 + gsz genv enc ty)"
    by blast
  have be: "bso = bsL" using rdo rdL unfolding qL by simp
  show "ML_Old lf \<subseteq> reach_blocks genv enc mem ty v bs" using old sub unfolding be by blast
  assume "in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b k"
  then have bb: "bL = b" and k1: "offL \<le> k" and k2: "k < offL + gsz genv enc (ML_Ty lf)" unfolding qL by simp_all
  from ins k1 k2 show "in_range q (gsz genv enc ty) b k \<or> b \<in> reach_blocks genv enc mem ty v bs"
    unfolding bb by auto
qed

(* The first step of a leaf below a node that is not a descriptor: a
   component in the bytes of the node, below which the leaf is. *)
lemma leaf_step:
  assumes own: "own_at mem ty q v bs" and ip: "inplace ty"
    and lo: "leaf_ok ty q v lf" and p: "ML_Path lf = s # rest"
  shows "\<exists>tyc bsc oc vc. path_step genv enc mem ty bs s = Some (tyc, bsc, PL_Here oc) \<and> step_get v s = Some vc
           \<and> \<not> is_cast s \<and> leaf_ok tyc (ptr_off q oc) vc (lf \<lparr> ML_Path := rest \<rparr>)"
proof -
  note o = own_atD[OF own]
  from lo[unfolded leaf_ok_def p] obtain vL bsL where ncp: "no_cast (s # rest)"
    and po: "place_of G genv enc mem ty q (s # rest) (ML_Ptr lf)"
    and tp: "type_at_path genv ty (s # rest) = Some (ML_Ty lf)"
    and go: "get_value_at_path v (s # rest) = Inr vL"
    and rdL: "mem_read mem (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) = Some bsL"
    and old: "ML_Old lf \<subseteq> reach_blocks genv enc mem (ML_Ty lf) vL bsL"
    and new: "leaf_new mem' (ML_Ty lf) (ML_Ptr lf) (ML_New lf) (ML_Reach lf)" by blast
  from ncp have ncs: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" and ncr: "no_cast rest" by (simp_all add: no_cast_Cons)
  have nc: "\<not> is_cast s" using ncs by (simp add: not_is_cast_iff)
  from po obtain q1 ty1 where sp: "step_place G genv enc mem ty q s q1"
    and t1: "type_at_path genv ty [s] = Some ty1" and por: "place_of G genv enc mem ty1 q1 rest (ML_Ptr lf)" by auto
  have "\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims')" using ncs by blast
  from sp[unfolded step_place_other[OF this]] obtain bs1 tyc bsc l where
    rd1: "mem_read mem q (gsz genv enc ty) = Some bs1"
    and ps0: "path_step genv enc mem ty bs1 s = Some (tyc, bsc, l)" and q1: "q1 = loc_ptr q l" by blast
  have b1: "bs1 = bs" using rd1 o(1) by simp
  from path_step_inplace[OF ps0 ip] obtain oc where l: "l = PL_Here oc" by blast
  note ps = ps0[unfolded b1 l]
  from go[unfolded get_value_at_path_Cons] obtain vc where sg: "step_get v s = Some vc"
    and gor: "get_value_at_path vc rest = Inr vL" by blast
  have tye: "ty1 = tyc" using t1 path_step_type[OF ps, of "[]"] by simp
  have tpr: "type_at_path genv tyc rest = Some (ML_Ty lf)" using tp path_step_type[OF ps, of rest] by simp
  have "leaf_ok tyc (ptr_off q oc) vc (lf \<lparr> ML_Path := rest \<rparr>)"
    unfolding leaf_ok_def using ncr por[unfolded tye q1 l] tpr gor rdL old new by auto
  with ps sg nc show ?thesis by blast
qed


section \<open>A component of a node, and the leaves below it\<close>

(* A leaf below another component: what its old value reached, and its
   bytes, are apart from the component at s. *)
lemma sibling_apart:
  assumes own: "own_at mem ty q v bs" and ct: "is_complete_type ty" and ip: "inplace ty"
    and ps: "path_step genv enc mem ty bs s = Some (tyc, bsc, PL_Here oc)" and sg: "step_get v s = Some vc"
    and nc: "\<not> is_cast s"
    and lo: "leaf_ok ty q v lf" and p: "ML_Path lf = s' # rest" and ne: "s' \<noteq> s"
  shows "ML_Old lf \<inter> reach_blocks genv enc mem tyc vc bsc = {}"
    and "in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b k
         \<Longrightarrow> \<not> (in_range (ptr_off q oc) (gsz genv enc tyc) b k \<or> b \<in> reach_blocks genv enc mem tyc vc bsc)"
proof -
  note o = own_atD[OF own]
  from mem_read_Some_block[OF o(1)] obtain bq oq where q: "q = MP_Addr bq oq" by blast
  from leaf_step[OF own ip lo p] obtain ty2 bs2 o2 v2 where
    ps2: "path_step genv enc mem ty bs s' = Some (ty2, bs2, PL_Here o2)" and sg2: "step_get v s' = Some v2"
    and nc2: "\<not> is_cast s'" and lo2: "leaf_ok ty2 (ptr_off q o2) v2 (lf \<lparr> ML_Path := rest \<rparr>)" by blast
  have ncs: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" and ncs2: "\<forall>dims. s' \<noteq> LVPath_ArrayCast dims"
    using nc nc2 by (simp_all add: not_is_cast_iff)
  have own2: "own_at mem ty2 (ptr_off q o2) v2 bs2" by (rule own_at_step[OF own ps2 sg2])
  have t2: "type_at_path genv ty [s'] = Some ty2" using path_step_type[OF ps2, of "[]"] by simp
  have ct2: "is_complete_type ty2" by (rule type_at_step_complete[OF ct t2 ncs2])
  note LI = leaf_inside[OF own2 ct2 lo2]
  note TP = two_parts_apart[OF o(2) o(3) ps sg ps2 sg2 ne[symmetric] ncs ncs2]
  have r1: "reach_blocks genv enc mem tyc vc bsc \<subseteq> reach_blocks genv enc mem ty v bs"
    by (rule path_step_reach[OF venc o(2) ps sg])
  have r2: "reach_blocks genv enc mem ty2 v2 bs2 \<subseteq> reach_blocks genv enc mem ty v bs"
    by (rule path_step_reach[OF venc o(2) ps2 sg2])
  have bqn: "bq \<notin> reach_blocks genv enc mem ty v bs" by (rule o(4)[OF q])
  from LI(1) have "ML_Old lf \<subseteq> reach_blocks genv enc mem ty2 v2 bs2" by simp
  with TP(2) show "ML_Old lf \<inter> reach_blocks genv enc mem tyc vc bsc = {}" by blast
  assume ir: "in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b k"
  from LI(2)[of b k] ir
  have d: "in_range (ptr_off q o2) (gsz genv enc ty2) b k \<or> b \<in> reach_blocks genv enc mem ty2 v2 bs2" by simp
  show "\<not> (in_range (ptr_off q oc) (gsz genv enc tyc) b k \<or> b \<in> reach_blocks genv enc mem tyc vc bsc)"
  proof
    assume a: "in_range (ptr_off q oc) (gsz genv enc tyc) b k \<or> b \<in> reach_blocks genv enc mem tyc vc bsc"
    from d show False
    proof
      assume i2: "in_range (ptr_off q o2) (gsz genv enc ty2) b k"
      then have bb: "b = bq" and k2: "oq + o2 \<le> k \<and> k < oq + o2 + gsz genv enc ty2" unfolding q by auto
      from a show False
      proof
        assume "in_range (ptr_off q oc) (gsz genv enc tyc) b k"
        then have "oq + oc \<le> k \<and> k < oq + oc + gsz genv enc tyc" unfolding q by auto
        with k2 TP(1) show False by linarith
      next
        assume "b \<in> reach_blocks genv enc mem tyc vc bsc"
        with r1 bqn bb show False by blast
      qed
    next
      assume b2: "b \<in> reach_blocks genv enc mem ty2 v2 bs2"
      from a show False
      proof
        assume "in_range (ptr_off q oc) (gsz genv enc tyc) b k"
        then have "b = bq" unfolding q by auto
        with b2 r2 bqn show False by blast
      next
        assume "b \<in> reach_blocks genv enc mem tyc vc bsc"
        with b2 TP(2) show False by blast
      qed
    qed
  qed
qed

(* The component at an in-place step, with the leaves below it: it is a
   node, and the frame condition holds of it. *)
lemma child_frame:
  assumes own: "own_at mem ty q v bs" and ct: "is_complete_type ty" and ip: "inplace ty"
    and lo: "\<forall>lf \<in> set ls. leaf_ok ty q v lf" and ho: "heads_ok ls"
    and nf: "node_frame ty q v bs ls"
    and ps: "path_step genv enc mem ty bs s = Some (tyc, bsc, PL_Here oc)" and sg: "step_get v s = Some vc"
    and nc: "\<not> is_cast s"
  shows "own_at mem tyc (ptr_off q oc) vc bsc" and "is_complete_type tyc"
    and "\<forall>lf \<in> set (sub_leaves s ls). leaf_ok tyc (ptr_off q oc) vc lf"
    and "old_rest tyc vc bsc (sub_leaves s ls) \<subseteq> old_rest ty v bs ls"
    and "node_frame tyc (ptr_off q oc) vc bsc (sub_leaves s ls)"
    and "oc + gsz genv enc tyc \<le> gsz genv enc ty"
proof -
  note o = own_atD[OF own]
  from mem_read_Some_block[OF o(1)] obtain bq oq where q: "q = MP_Addr bq oq" by blast
  have ncs: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims" using nc by (simp add: not_is_cast_iff)
  show ownc: "own_at mem tyc (ptr_off q oc) vc bsc" by (rule own_at_step[OF own ps sg])
  have t1: "type_at_path genv ty [s] = Some tyc" using path_step_type[OF ps, of "[]"] by simp
  show ctc: "is_complete_type tyc" by (rule type_at_step_complete[OF ct t1 ncs])
  have len: "length bs = gsz genv enc ty" by (rule rep_val_length[OF venc o(2)])
  from path_step_Here[OF venc o(2) ps sg] len
  show le: "oc + gsz genv enc tyc \<le> gsz genv enc ty" by simp
  have r1: "reach_blocks genv enc mem tyc vc bsc \<subseteq> reach_blocks genv enc mem ty v bs"
    by (rule path_step_reach[OF venc o(2) ps sg])
  \<comment> \<open>a leaf of the list: below this component, or below another\<close>
  have split: "(\<exists>rest. ML_Path lf = s # rest \<and> lf \<lparr> ML_Path := rest \<rparr> \<in> set (sub_leaves s ls))
               \<or> (\<exists>s' rest. ML_Path lf = s' # rest \<and> s' \<noteq> s)" if lf: "lf \<in> set ls" for lf
  proof -
    from ho lf obtain s' rest where p: "ML_Path lf = s' # rest" unfolding heads_ok_def by (cases "ML_Path lf") auto
    show ?thesis
    proof (cases "s' = s")
      case True
      from sub_leaves_mem[OF lf p[unfolded True]] p True show ?thesis by blast
    next
      case False
      with p show ?thesis by blast
    qed
  qed
  show loc: "\<forall>lf \<in> set (sub_leaves s ls). leaf_ok tyc (ptr_off q oc) vc lf"
  proof
    fix lf' assume "lf' \<in> set (sub_leaves s ls)"
    then obtain lf where lf: "lf \<in> set ls" and n: "ML_Path lf \<noteq> []" and h: "hd (ML_Path lf) = s"
      and e: "lf' = lf \<lparr> ML_Path := tl (ML_Path lf) \<rparr>" unfolding sub_leaves_set by blast
    have p: "ML_Path lf = s # tl (ML_Path lf)" by (metis list.collapse n h)
    from leaf_step[OF own ip lo[rule_format, OF lf] p] ps sg
    show "leaf_ok tyc (ptr_off q oc) vc lf'" unfolding e by auto
  qed
  show sub: "old_rest tyc vc bsc (sub_leaves s ls) \<subseteq> old_rest ty v bs ls"
  proof
    fix x assume x: "x \<in> old_rest tyc vc bsc (sub_leaves s ls)"
    then have xr: "x \<in> reach_blocks genv enc mem tyc vc bsc"
      and xn: "\<forall>lf' \<in> set (sub_leaves s ls). x \<notin> ML_Old lf'" unfolding old_rest_def by auto
    have "x \<notin> ML_Old lf" if lf: "lf \<in> set ls" for lf
      using split[OF lf]
    proof (elim disjE exE conjE)
      fix rest assume "lf \<lparr> ML_Path := rest \<rparr> \<in> set (sub_leaves s ls)"
      from xn[rule_format, OF this] show ?thesis by simp
    next
      fix s' rest assume p: "ML_Path lf = s' # rest" and ne: "s' \<noteq> s"
      from sibling_apart(1)[OF own ct ip ps sg nc lo[rule_format, OF lf] p ne] xr show ?thesis by blast
    qed
    with xr r1 show "x \<in> old_rest ty v bs ls" unfolding old_rest_def by auto
  qed
  show "node_frame tyc (ptr_off q oc) vc bsc (sub_leaves s ls)"
    unfolding node_frame_def
  proof (intro conjI allI impI ballI)
    fix b k assume dk: "dirty RR b k"
      and a: "in_range (ptr_off q oc) (gsz genv enc tyc) b k \<or> b \<in> old_rest tyc vc bsc (sub_leaves s ls)"
    have a1: "in_range q (gsz genv enc ty) b k \<or> b \<in> old_rest ty v bs ls"
      using a in_range_off[OF _ le] sub by blast
    from node_frameD(1)[OF nf dk a1] obtain lf where lf: "lf \<in> set ls"
      and ir: "in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b k" by blast
    have a2: "in_range (ptr_off q oc) (gsz genv enc tyc) b k \<or> b \<in> reach_blocks genv enc mem tyc vc bsc"
      using a unfolding old_rest_def by blast
    from split[OF lf] show "\<exists>lf \<in> set (sub_leaves s ls). in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b k"
    proof (elim disjE exE conjE)
      fix rest assume m: "lf \<lparr> ML_Path := rest \<rparr> \<in> set (sub_leaves s ls)"
      show ?thesis by (rule bexI[OF _ m]) (use ir in simp)
    next
      fix s' rest assume p: "ML_Path lf = s' # rest" and ne: "s' \<noteq> s"
      from sibling_apart(2)[OF own ct ip ps sg nc lo[rule_format, OF lf] p ne ir] a2 show ?thesis by blast
    qed
  next
    show "DX \<inter> old_rest tyc vc bsc (sub_leaves s ls) = {}" using node_frameD(2)[OF nf] sub by blast
  next
    fix b ofs assume "ptr_off q oc = MP_Addr b ofs"
    then have "b = bq" unfolding q by simp
    with node_frameD(3)[OF nf q] show "b \<notin> DX" by simp
  next
    fix lf' assume "lf' \<in> set (sub_leaves s ls)"
    then obtain lf where lf: "lf \<in> set ls" and e: "lf' = lf \<lparr> ML_Path := tl (ML_Path lf) \<rparr>"
      unfolding sub_leaves_set by blast
    from node_frameD(4)[OF nf lf] sub show "ML_Reach lf' \<inter> old_rest tyc vc bsc (sub_leaves s ls) = {}"
      unfolding e by auto
  qed
qed

(* The blocks of a component after the change: what it still reaches, and
   what the new leaves below it reach. *)
definition child_blocks :: "CoreType \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> MLeaf list \<Rightarrow> nat set" where
  "child_blocks tyc vc bsc ls = old_rest tyc vc bsc ls \<union> \<Union> (ML_Reach ` set ls)"

lemma child_blocks_sub:
  assumes "old_rest tyc vc bsc (sub_leaves s ls) \<subseteq> old_rest ty v bs ls"
  shows "child_blocks tyc vc bsc (sub_leaves s ls) \<subseteq> child_blocks ty v bs ls"
proof -
  have "\<Union> (ML_Reach ` set (sub_leaves s ls)) \<subseteq> \<Union> (ML_Reach ` set ls)"
  proof
    fix x assume "x \<in> \<Union> (ML_Reach ` set (sub_leaves s ls))"
    then obtain lf' where m: "lf' \<in> set (sub_leaves s ls)" and x: "x \<in> ML_Reach lf'" by blast
    from m obtain lf where lf: "lf \<in> set ls" and e: "lf' = lf \<lparr> ML_Path := tl (ML_Path lf) \<rparr>"
      unfolding sub_leaves_set by blast
    from x have "x \<in> ML_Reach lf" unfolding e by simp
    with lf show "x \<in> \<Union> (ML_Reach ` set ls)" by blast
  qed
  with assms show ?thesis unfolding child_blocks_def by blast
qed

(* The blocks of two components are disjoint. *)
lemma children_disj:
  assumes own: "own_at mem ty q v bs" and ct: "is_complete_type ty" and ip: "inplace ty"
    and lo: "\<forall>lf \<in> set ls. leaf_ok ty q v lf" and ho: "heads_ok ls"
    and nf: "node_frame ty q v bs ls" and ap: "leaves_apart ls"
    and ps1: "path_step genv enc mem ty bs s1 = Some (ty1, bs1, PL_Here o1)" and sg1: "step_get v s1 = Some v1"
    and nc1: "\<not> is_cast s1"
    and ps2: "path_step genv enc mem ty bs s2 = Some (ty2, bs2, PL_Here o2)" and sg2: "step_get v s2 = Some v2"
    and nc2: "\<not> is_cast s2" and ne: "s1 \<noteq> s2"
  shows "child_blocks ty1 v1 bs1 (sub_leaves s1 ls) \<inter> child_blocks ty2 v2 bs2 (sub_leaves s2 ls) = {}"
proof -
  note o = own_atD[OF own]
  have ncs1: "\<forall>dims. s1 \<noteq> LVPath_ArrayCast dims" and ncs2: "\<forall>dims. s2 \<noteq> LVPath_ArrayCast dims"
    using nc1 nc2 by (simp_all add: not_is_cast_iff)
  note TP = two_parts_apart[OF o(2) o(3) ps1 sg1 ps2 sg2 ne ncs1 ncs2]
  note C1 = child_frame[OF own ct ip lo ho nf ps1 sg1 nc1] and C2 = child_frame[OF own ct ip lo ho nf ps2 sg2 nc2]
  have oo: "old_rest ty1 v1 bs1 (sub_leaves s1 ls) \<inter> old_rest ty2 v2 bs2 (sub_leaves s2 ls) = {}"
    using TP(2) unfolding old_rest_def by blast
  have rr: "ML_Reach l1 \<inter> ML_Reach l2 = {}"
    if m1: "l1 \<in> set (sub_leaves s1 ls)" and m2: "l2 \<in> set (sub_leaves s2 ls)" for l1 l2
  proof -
    from m1 obtain f1 where f1: "f1 \<in> set ls" and h1: "hd (ML_Path f1) = s1"
      and e1: "l1 = f1 \<lparr> ML_Path := tl (ML_Path f1) \<rparr>" unfolding sub_leaves_set by blast
    from m2 obtain f2 where f2: "f2 \<in> set ls" and h2: "hd (ML_Path f2) = s2"
      and e2: "l2 = f2 \<lparr> ML_Path := tl (ML_Path f2) \<rparr>" unfolding sub_leaves_set by blast
    have nf12: "f1 \<noteq> f2"
    proof
      assume "f1 = f2"
      with h1 h2 ne show False by simp
    qed
    from ap[unfolded leaves_apart_def, THEN conjunct2, rule_format, OF f1 f2 nf12]
    show ?thesis unfolding e1 e2 by simp
  qed
  have or1: "old_rest ty1 v1 bs1 (sub_leaves s1 ls) \<inter> ML_Reach l2 = {}" if m2: "l2 \<in> set (sub_leaves s2 ls)" for l2
  proof -
    from m2 obtain f2 where f2: "f2 \<in> set ls" and e2: "l2 = f2 \<lparr> ML_Path := tl (ML_Path f2) \<rparr>"
      unfolding sub_leaves_set by blast
    from node_frameD(4)[OF nf f2] C1(4) show ?thesis unfolding e2 by auto
  qed
  have or2: "old_rest ty2 v2 bs2 (sub_leaves s2 ls) \<inter> ML_Reach l1 = {}" if m1: "l1 \<in> set (sub_leaves s1 ls)" for l1
  proof -
    from m1 obtain f1 where f1: "f1 \<in> set ls" and e1: "l1 = f1 \<lparr> ML_Path := tl (ML_Path f1) \<rparr>"
      unfolding sub_leaves_set by blast
    from node_frameD(4)[OF nf f1] C2(4) show ?thesis unfolding e1 by auto
  qed
  show ?thesis
  proof (rule ccontr)
    assume "child_blocks ty1 v1 bs1 (sub_leaves s1 ls) \<inter> child_blocks ty2 v2 bs2 (sub_leaves s2 ls) \<noteq> {}"
    then obtain x where x1: "x \<in> child_blocks ty1 v1 bs1 (sub_leaves s1 ls)"
      and x2: "x \<in> child_blocks ty2 v2 bs2 (sub_leaves s2 ls)" by blast
    from x1[unfolded child_blocks_def] show False
    proof
      assume a: "x \<in> old_rest ty1 v1 bs1 (sub_leaves s1 ls)"
      from x2[unfolded child_blocks_def] show False
      proof
        assume "x \<in> old_rest ty2 v2 bs2 (sub_leaves s2 ls)"
        with a oo show False by blast
      next
        assume "x \<in> \<Union> (ML_Reach ` set (sub_leaves s2 ls))"
        then obtain l2 where m2: "l2 \<in> set (sub_leaves s2 ls)" and "x \<in> ML_Reach l2" by blast
        with or1[OF m2] a show False by blast
      qed
    next
      assume "x \<in> \<Union> (ML_Reach ` set (sub_leaves s1 ls))"
      then obtain l1 where m1: "l1 \<in> set (sub_leaves s1 ls)" and xl: "x \<in> ML_Reach l1" by blast
      from x2[unfolded child_blocks_def] show False
      proof
        assume "x \<in> old_rest ty2 v2 bs2 (sub_leaves s2 ls)"
        with or2[OF m1] xl show False by blast
      next
        assume "x \<in> \<Union> (ML_Reach ` set (sub_leaves s2 ls))"
        then obtain l2 where m2: "l2 \<in> set (sub_leaves s2 ls)" and "x \<in> ML_Reach l2" by blast
        with rr[OF m1 m2] xl show False by blast
      qed
    qed
  qed
qed


section \<open>The claim, and a component by the induction hypothesis\<close>

(* The claim for one node and the leaves below it. *)
definition LU :: "CoreType \<Rightarrow> MPtr \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> MLeaf list \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "LU ty q v bs ls w \<longleftrightarrow>
     (own_at mem ty q v bs \<longrightarrow> is_complete_type ty \<longrightarrow> (\<forall>lf \<in> set ls. leaf_ok ty q v lf) \<longrightarrow> leaves_apart ls
      \<longrightarrow> upds v ls = Some w \<longrightarrow> node_frame ty q v bs ls
      \<longrightarrow> leaf_new mem' ty q w (child_blocks ty v bs ls))"

lemma LU_D:
  assumes "LU ty q v bs ls w" and "own_at mem ty q v bs" and "is_complete_type ty"
    and "\<forall>lf \<in> set ls. leaf_ok ty q v lf" and "leaves_apart ls" and "upds v ls = Some w"
    and "node_frame ty q v bs ls"
  shows "leaf_new mem' ty q w (child_blocks ty v bs ls)"
  using assms unfolding LU_def by simp

(* A component at an in-place step, in the bytes that the node has in the
   new memory. *)
lemma child_new:
  assumes IH: "\<forall>tyc qc vc bsc ls' wc. msz ls' < msz ls \<longrightarrow> LU tyc qc vc bsc ls' wc"
    and own: "own_at mem ty q v bs" and ct: "is_complete_type ty" and ip: "inplace ty"
    and lo: "\<forall>lf \<in> set ls. leaf_ok ty q v lf" and ho: "heads_ok ls"
    and nf: "node_frame ty q v bs ls" and ap: "leaves_apart ls" and up: "upds v ls = Some w" and ne: "ls \<noteq> []"
    and ps: "path_step genv enc mem ty bs s = Some (tyc, bsc, PL_Here oc)" and sg: "step_get v s = Some vc"
    and nc: "\<not> is_cast s"
    and rd'': "mem_read mem' q (gsz genv enc ty) = Some bs''"
  shows "\<exists>wc. step_get w s = Some wc
         \<and> rep_val genv enc hmap mem' tyc wc (slice oc (gsz genv enc tyc) bs'')
         \<and> val_owned genv enc mem' tyc wc (slice oc (gsz genv enc tyc) bs'')
         \<and> reach_blocks genv enc mem' tyc wc (slice oc (gsz genv enc tyc) bs'')
             \<subseteq> child_blocks tyc vc bsc (sub_leaves s ls)"
proof -
  from upds_step[OF up ho nc sg] obtain wc where upc: "upds vc (sub_leaves s ls) = Some wc"
    and gw: "step_get w s = Some wc" by blast
  note C = child_frame[OF own ct ip lo ho nf ps sg nc]
  have less: "msz (sub_leaves s ls) < msz ls" by (rule sub_leaves_less[OF ho ne])
  have "leaf_new mem' tyc (ptr_off q oc) wc (child_blocks tyc vc bsc (sub_leaves s ls))"
    by (rule LU_D[OF IH[rule_format, OF less] C(1) C(2) C(3) sub_leaves_apart[OF ap] upc C(5)])
  then obtain bsx where rdx: "mem_read mem' (ptr_off q oc) (gsz genv enc tyc) = Some bsx"
    and rep: "rep_val genv enc hmap mem' tyc wc bsx" and ow: "val_owned genv enc mem' tyc wc bsx"
    and re: "reach_blocks genv enc mem' tyc wc bsx \<subseteq> child_blocks tyc vc bsc (sub_leaves s ls)"
    unfolding leaf_new_def by blast
  have "mem_read mem' (ptr_off q oc) (gsz genv enc tyc) = Some (slice oc (gsz genv enc tyc) bs'')"
    by (rule mem_read_sub[OF rd'' C(6)])
  with rdx have "bsx = slice oc (gsz genv enc tyc) bs''" by simp
  with gw rep ow re show ?thesis by blast
qed


section \<open>The cases\<close>

(* A record: every field by child_new, and the record from its fields. *)
lemma LU_record:
  assumes IH: "\<forall>tyc qc vc bsc ls' wc. msz ls' < msz ls \<longrightarrow> LU tyc qc vc bsc ls' wc"
    and own: "own_at mem ty q (CV_Record fvs) bs" and ct: "is_complete_type ty"
    and lo: "\<forall>lf \<in> set ls. leaf_ok ty q (CV_Record fvs) lf" and ho: "heads_ok ls"
    and nf: "node_frame ty q (CV_Record fvs) bs ls" and ap: "leaves_apart ls"
    and up: "upds (CV_Record fvs) ls = Some w" and ne: "ls \<noteq> []"
  shows "leaf_new mem' ty q w (child_blocks ty (CV_Record fvs) bs ls)"
proof -
  note o = own_atD[OF own]
  from rep_val_Record_E[OF o(2)] obtain ftys where ty: "ty = CoreTy_Record ftys" and dist: "distinct (map fst ftys)"
    and lenbs: "length bs = gsz genv enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val genv enc hmap mem fty v
             (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs)) fvs ftys"
    by blast
  let ?fo = "field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys"
  have ip: "inplace ty" unfolding ty inplace_def by simp
  have lens: "length fvs = length ftys" using flds by (rule list_all2_lengthD)
  have names: "fst (fvs ! i) = fst (ftys ! i)" if "i < length ftys" for i
    using list_all2_nthD[OF flds, of i] that lens by (cases "fvs ! i"; cases "ftys ! i") auto
  have nm: "map fst fvs = map fst ftys" by (rule nth_equalityI) (use lens names in simp_all)
  from upds_shape[OF up ho] obtain fvs' where w: "w = CV_Record fvs'" and nm': "map fst fvs' = map fst fvs" by blast
  have len': "length fvs' = length ftys" using arg_cong[OF nm', of length] lens by simp
  have dist': "distinct (map fst fvs')" using dist nm nm' by simp
  from node_read[OF own nf] obtain bs'' where rd'': "mem_read mem' q (gsz genv enc ty) = Some bs''"
    and l'': "length bs'' = gsz genv enc ty" by blast
  define A where "A k = child_blocks (snd (ftys ! k)) (snd (fvs ! k))
                          (slice (?fo (fst (ftys ! k))) (gsz genv enc (snd (ftys ! k))) bs)
                          (sub_leaves (LVPath_RecordProj (fst (ftys ! k))) ls)" for k
  note CF = child_frame[OF own ct ip lo ho nf]
  note CN = child_new[OF IH own ct ip lo ho nf ap up ne]
  note CD = children_disj[OF own ct ip lo ho nf ap]
  have fld: "path_step genv enc mem ty bs (LVPath_RecordProj (fst (ftys ! k)))
               = Some (snd (ftys ! k), slice (?fo (fst (ftys ! k))) (gsz genv enc (snd (ftys ! k))) bs,
                       PL_Here (?fo (fst (ftys ! k))))
             \<and> step_get (CV_Record fvs) (LVPath_RecordProj (fst (ftys ! k))) = Some (snd (fvs ! k))"
    if k: "k < length ftys" for k
  proof -
    have "(fst (ftys ! k), snd (ftys ! k)) \<in> set ftys" using nth_mem[OF k] by simp
    then have m1: "map_of ftys (fst (ftys ! k)) = Some (snd (ftys ! k))" using dist by simp
    have "fvs ! k \<in> set fvs" using k lens by simp
    then have "(fst (ftys ! k), snd (fvs ! k)) \<in> set fvs" using names[OF k] by (metis prod.collapse)
    then have m2: "map_of fvs (fst (ftys ! k)) = Some (snd (fvs ! k))" using dist nm by simp
    show ?thesis unfolding ty using m1 m2 by simp
  qed
  have el: "\<exists>n v fty. fvs' ! k = (n, v) \<and> ftys ! k = (n, fty)
               \<and> rep_val genv enc hmap mem' fty v (slice (?fo n) (gsz genv enc fty) bs'')
               \<and> val_owned genv enc mem' fty v (slice (?fo n) (gsz genv enc fty) bs'')
               \<and> reach_blocks genv enc mem' fty v (slice (?fo n) (gsz genv enc fty) bs'') \<subseteq> A k"
    if k: "k < length ftys" for k
  proof -
    let ?n = "fst (ftys ! k)" and ?fty = "snd (ftys ! k)"
    note F = fld[OF k]
    have nc: "\<not> is_cast (LVPath_RecordProj ?n)" by simp
    from CN[OF conjunct1[OF F] conjunct2[OF F] nc rd''] obtain wc where
      gw: "step_get w (LVPath_RecordProj ?n) = Some wc"
      and rep: "rep_val genv enc hmap mem' ?fty wc (slice (?fo ?n) (gsz genv enc ?fty) bs'')"
      and ow: "val_owned genv enc mem' ?fty wc (slice (?fo ?n) (gsz genv enc ?fty) bs'')"
      and re: "reach_blocks genv enc mem' ?fty wc (slice (?fo ?n) (gsz genv enc ?fty) bs'') \<subseteq> A k"
      unfolding A_def by blast
    from gw have mo: "map_of fvs' ?n = Some wc" unfolding w by simp
    have k': "k < length fvs'" using k len' by simp
    have fk': "fst (fvs' ! k) = ?n" using arg_cong[OF nm', of "\<lambda>l. l ! k"] k k' lens names[OF k] by simp
    have "fvs' ! k = (?n, wc)" using map_of_nth_distinct[OF dist' k' mo[folded fk']] fk' by simp
    moreover have "ftys ! k = (?n, ?fty)" by simp
    ultimately show ?thesis using rep ow re by blast
  qed
  have disj: "A a \<inter> A b = {}" if a: "a < length ftys" and b: "b < length ftys" and ab: "a \<noteq> b" for a b
  proof -
    have "map fst ftys ! a \<noteq> map fst ftys ! b" using nth_eq_iff_index_eq[OF dist, of a b] a b ab by simp
    then have neq: "LVPath_RecordProj (fst (ftys ! a)) \<noteq> LVPath_RecordProj (fst (ftys ! b))" using a b by simp
    note Fa = fld[OF a] and Fb = fld[OF b]
    show ?thesis unfolding A_def
      by (rule CD[OF conjunct1[OF Fa] conjunct2[OF Fa] _ conjunct1[OF Fb] conjunct2[OF Fb] _ neq]) simp_all
  qed
  have lb: "length bs'' = gsz genv enc (CoreTy_Record ftys)" using l'' ty by simp
  have R: "rep_val genv enc hmap mem' (CoreTy_Record ftys) (CV_Record fvs') bs''"
    by (rule record_all(1)[where A = A, OF dist len' lb]) ((rule el; assumption), (rule disj; assumption))
  have O: "val_owned genv enc mem' (CoreTy_Record ftys) (CV_Record fvs') bs''"
    by (rule record_all(2)[where A = A, OF dist len' lb]) ((rule el; assumption), (rule disj; assumption))
  have X0: "reach_blocks genv enc mem' (CoreTy_Record ftys) (CV_Record fvs') bs'' \<subseteq> (\<Union>k < length ftys. A k)"
    by (rule record_all(3)[where A = A, OF dist len' lb]) ((rule el; assumption), (rule disj; assumption))
  have Ak: "A k \<subseteq> child_blocks ty (CV_Record fvs) bs ls" if k: "k < length ftys" for k
  proof -
    note F = fld[OF k]
    have nc: "\<not> is_cast (LVPath_RecordProj (fst (ftys ! k)))" by simp
    show ?thesis unfolding A_def by (rule child_blocks_sub[OF CF(4)[OF conjunct1[OF F] conjunct2[OF F] nc]])
  qed
  have X: "reach_blocks genv enc mem' (CoreTy_Record ftys) (CV_Record fvs') bs'' \<subseteq> child_blocks ty (CV_Record fvs) bs ls"
    using X0 Ak by blast
  show ?thesis unfolding leaf_new_def w using rd'' R O X unfolding ty by blast
qed

(* A fixed array: every element by child_new, and the array from its
   elements. *)
lemma LU_fixed:
  assumes IH: "\<forall>tyc qc vc bsc ls' wc. msz ls' < msz ls \<longrightarrow> LU tyc qc vc bsc ls' wc"
    and own: "own_at mem (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) bs" and fx: "dims_all_fixed dims"
    and ct: "is_complete_type (CoreTy_Array elemTy dims)"
    and lo: "\<forall>lf \<in> set ls. leaf_ok (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) lf" and ho: "heads_ok ls"
    and nf: "node_frame (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) bs ls" and ap: "leaves_apart ls"
    and up: "upds (CV_Array al sizes elems) ls = Some w" and ne: "ls \<noteq> []"
  shows "leaf_new mem' (CoreTy_Array elemTy dims) q w
           (child_blocks (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs ls)"
proof -
  let ?ty = "CoreTy_Array elemTy dims" and ?v = "CV_Array al sizes elems" and ?esz = "gsz genv enc elemTy"
  let ?eo = "\<lambda>idx. elem_offset ?esz sizes idx"
  note o = own_atD[OF own]
  note E = rep_val_FixedArray_E[OF o(2) fx]
  have ip: "inplace ?ty" unfolding inplace_def using fx by simp
  have match: "sizes_match_dims sizes dims" using o(2) by simp
  from upds_shape[OF up ho] obtain elems' where w: "w = CV_Array al sizes elems'" and dom': "fmdom elems' = fmdom elems"
    by blast
  from node_read[OF own nf] obtain bs'' where rd'': "mem_read mem' q (gsz genv enc ?ty) = Some bs''"
    and l'': "length bs'' = gsz genv enc ?ty" by blast
  have lb: "length bs'' = ?esz * sizes_count sizes" using l'' E(3) rep_val_length[OF venc o(2)] by simp
  have domE: "fmdom elems' = fset_of_list (all_indices sizes)" using dom' E(2) by simp
  define A where "A idx = child_blocks elemTy (the (fmlookup elems idx)) (slice (?eo idx) ?esz bs)
                            (sub_leaves (LVPath_ArrayProj idx) ls)" for idx
  note CF = child_frame[OF own ct ip lo ho nf]
  note CN = child_new[OF IH own ct ip lo ho nf ap up ne]
  note CD = children_disj[OF own ct ip lo ho nf ap]
  have st: "path_step genv enc mem ?ty bs (LVPath_ArrayProj idx) = Some (elemTy, slice (?eo idx) ?esz bs, PL_Here (?eo idx))"
    if "fmlookup elems idx = Some vk" for idx vk by (rule fixed_elem_step[OF o(2) fx that])
  have old: "\<exists>vk. fmlookup elems idx = Some vk" if "fmlookup elems' idx = Some v'" for idx v'
  proof -
    from that have "idx |\<in>| fmdom elems'" by (rule fmdomI)
    then have "idx |\<in>| fmdom elems" unfolding dom' .
    then show ?thesis by (auto simp: fmlookup_dom_iff)
  qed
  have el: "rep_val genv enc hmap mem' elemTy v' (slice (?eo idx) ?esz bs'')
          \<and> val_owned genv enc mem' elemTy v' (slice (?eo idx) ?esz bs'')
          \<and> reach_blocks genv enc mem' elemTy v' (slice (?eo idx) ?esz bs'') \<subseteq> A idx"
    if lk': "fmlookup elems' idx = Some v'" for idx v'
  proof -
    from old[OF lk'] obtain vk where lk: "fmlookup elems idx = Some vk" by blast
    have sg: "step_get ?v (LVPath_ArrayProj idx) = Some vk" using lk by simp
    have nc: "\<not> is_cast (LVPath_ArrayProj idx)" by simp
    from CN[OF st[OF lk] sg nc rd''] obtain wc where gw: "step_get w (LVPath_ArrayProj idx) = Some wc"
      and rep: "rep_val genv enc hmap mem' elemTy wc (slice (?eo idx) ?esz bs'')"
      and ow: "val_owned genv enc mem' elemTy wc (slice (?eo idx) ?esz bs'')"
      and re: "reach_blocks genv enc mem' elemTy wc (slice (?eo idx) ?esz bs'')
               \<subseteq> child_blocks elemTy vk (slice (?eo idx) ?esz bs) (sub_leaves (LVPath_ArrayProj idx) ls)" by blast
    from gw lk' have we: "wc = v'" unfolding w by simp
    show ?thesis unfolding A_def using rep ow re lk unfolding we by simp
  qed
  have disj: "A i \<inter> A j = {}"
    if li: "fmlookup elems' i = Some u" and lj: "fmlookup elems' j = Some x" and ij: "i \<noteq> j" for i j u x
  proof -
    from old[OF li] obtain vi where ki: "fmlookup elems i = Some vi" by blast
    from old[OF lj] obtain vj where kj: "fmlookup elems j = Some vj" by blast
    have sgi: "step_get ?v (LVPath_ArrayProj i) = Some vi" using ki by simp
    have sgj: "step_get ?v (LVPath_ArrayProj j) = Some vj" using kj by simp
    have neq: "LVPath_ArrayProj i \<noteq> LVPath_ArrayProj j" using ij by simp
    show ?thesis unfolding A_def using ki kj
      by (simp del: Int_Un_eq) (rule CD[OF st[OF ki] sgi _ st[OF kj] sgj _ neq], simp_all)
  qed
  have R: "rep_val genv enc hmap mem' ?ty (CV_Array al sizes elems') bs''"
    by (rule fixed_array_all(1)[where A = A, OF fx match domE lb]) ((rule el; assumption), (rule disj; assumption))
  have O: "val_owned genv enc mem' ?ty (CV_Array al sizes elems') bs''"
    by (rule fixed_array_all(2)[where A = A, OF fx match domE lb]) ((rule el; assumption), (rule disj; assumption))
  have X0: "reach_blocks genv enc mem' ?ty (CV_Array al sizes elems') bs''
            \<subseteq> (\<Union>idx \<in> {i. fmlookup elems' i \<noteq> None}. A idx)"
    by (rule fixed_array_all(3)[where A = A, OF fx match domE lb]) ((rule el; assumption), (rule disj; assumption))
  have Ak: "A idx \<subseteq> child_blocks ?ty ?v bs ls" if "fmlookup elems' idx \<noteq> None" for idx
  proof -
    from that obtain v' where "fmlookup elems' idx = Some v'" by auto
    from old[OF this] obtain vk where lk: "fmlookup elems idx = Some vk" by blast
    have sg: "step_get ?v (LVPath_ArrayProj idx) = Some vk" using lk by simp
    have nc: "\<not> is_cast (LVPath_ArrayProj idx)" by simp
    from child_blocks_sub[OF CF(4)[OF st[OF lk] sg nc]] show ?thesis unfolding A_def using lk by simp
  qed
  have X: "reach_blocks genv enc mem' ?ty (CV_Array al sizes elems') bs'' \<subseteq> child_blocks ?ty ?v bs ls"
    using X0 Ak by blast
  show ?thesis unfolding leaf_new_def w using rd'' R O X by blast
qed

(* A variant: the tag is as it was, and the payload by child_new. *)
lemma LU_variant:
  assumes IH: "\<forall>tyc qc vc bsc ls' wc. msz ls' < msz ls \<longrightarrow> LU tyc qc vc bsc ls' wc"
    and own: "own_at mem ty q (CV_Variant c pl) bs" and ct: "is_complete_type ty"
    and lo: "\<forall>lf \<in> set ls. leaf_ok ty q (CV_Variant c pl) lf" and ho: "heads_ok ls"
    and nf: "node_frame ty q (CV_Variant c pl) bs ls" and ap: "leaves_apart ls"
    and up: "upds (CV_Variant c pl) ls = Some w" and ne: "ls \<noteq> []"
  shows "leaf_new mem' ty q w (child_blocks ty (CV_Variant c pl) bs ls)"
proof -
  note o = own_atD[OF own]
  from rep_val_Variant_E[OF o(2)] obtain dt args tyvars payloadTy where ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors genv) c = Some (dt, tyvars, payloadTy)"
    and lt: "length tyvars = length args" and cin: "c \<in> set (dt_ctors genv dt)"
    and lenbs: "length bs = gsz genv enc (CoreTy_Datatype dt args)"
    and tag: "take (tag_size genv dt) bs = encode_val enc (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c)))"
    and prep: "rep_val genv enc hmap mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) pl
           (slice (tag_size genv dt) (gsz genv enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    by blast
  let ?pty = "apply_subst (fmap_of_list (zip tyvars args)) payloadTy" and ?ts = "tag_size genv dt"
  let ?s = "LVPath_VariantProj c"
  let ?bsc = "slice ?ts (gsz genv enc ?pty) bs"
  have ip: "inplace ty" unfolding ty inplace_def by simp
  have ps: "path_step genv enc mem ty bs ?s = Some (?pty, ?bsc, PL_Here ?ts)" unfolding ty by (simp add: lk)
  have sg: "step_get (CV_Variant c pl) ?s = Some pl" by simp
  have nc: "\<not> is_cast ?s" by simp
  from upds_shape[OF up ho] obtain pl' where w: "w = CV_Variant c pl'" by blast
  from node_read[OF own nf] obtain b ofs bs'' where q: "q = MP_Addr b ofs"
    and rd'': "mem_read mem' q (gsz genv enc ty) = Some bs''" and l'': "length bs'' = gsz genv enc ty"
    and same: "\<forall>k < gsz genv enc ty. \<not> dirty RR b (ofs + k) \<longrightarrow> bs'' ! k = bs ! k" by blast
  note C = child_frame[OF own ct ip lo ho nf ps sg nc]
  from child_new[OF IH own ct ip lo ho nf ap up ne ps sg nc rd''] obtain wc where gw: "step_get w ?s = Some wc"
    and rep: "rep_val genv enc hmap mem' ?pty wc (slice ?ts (gsz genv enc ?pty) bs'')"
    and ow: "val_owned genv enc mem' ?pty wc (slice ?ts (gsz genv enc ?pty) bs'')"
    and re: "reach_blocks genv enc mem' ?pty wc (slice ?ts (gsz genv enc ?pty) bs'')
             \<subseteq> child_blocks ?pty pl ?bsc (sub_leaves ?s ls)" by blast
  have pe: "pl' = wc" using gw unfolding w by simp
  have r1: "reach_blocks genv enc mem ?pty pl ?bsc \<subseteq> reach_blocks genv enc mem ty (CV_Variant c pl) bs"
    by (rule path_step_reach[OF venc o(2) ps sg])
  have bn: "b \<notin> reach_blocks genv enc mem ty (CV_Variant c pl) bs" by (rule o(4)[OF q])
  \<comment> \<open>the tag is in the bytes of no leaf\<close>
  have clean: "\<not> dirty RR b (ofs + k)" if k: "k < ?ts" for k
  proof
    assume dk: "dirty RR b (ofs + k)"
    have "in_range q (gsz genv enc ty) b (ofs + k)" unfolding q using k C(6) by simp
    from node_frameD(1)[OF nf dk disjI1[OF this]] obtain lf where lf: "lf \<in> set ls"
      and ir: "in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b (ofs + k)" by blast
    from ho lf obtain s' rest where p: "ML_Path lf = s' # rest" unfolding heads_ok_def by (cases "ML_Path lf") auto
    from leaf_step[OF own ip lo[rule_format, OF lf] p] obtain tyx bsx ox vx where
      psx: "path_step genv enc mem ty bs s' = Some (tyx, bsx, PL_Here ox)"
      and sgx: "step_get (CV_Variant c pl) s' = Some vx"
      and lox: "leaf_ok tyx (ptr_off q ox) vx (lf \<lparr> ML_Path := rest \<rparr>)" by blast
    from sgx have se: "s' = ?s" by (cases s') (auto split: if_splits)
    have "Some (tyx, bsx, PL_Here ox) = Some (?pty, ?bsc, PL_Here ?ts)" by (rule trans[OF psx[unfolded se, symmetric] ps])
    then have e1: "tyx = ?pty" and e3: "ox = ?ts" by simp_all
    from sgx sg have e4: "vx = pl" unfolding se by simp
    from leaf_inside(2)[OF C(1) C(2) lox[unfolded e1 e3 e4], of b "ofs + k"] ir
    have "in_range (ptr_off q ?ts) (gsz genv enc ?pty) b (ofs + k) \<or> b \<in> reach_blocks genv enc mem ?pty pl ?bsc"
      by simp
    then show False
    proof
      assume "in_range (ptr_off q ?ts) (gsz genv enc ?pty) b (ofs + k)"
      then show False unfolding q using k by simp
    next
      assume "b \<in> reach_blocks genv enc mem ?pty pl ?bsc"
      with r1 bn show False by blast
    qed
  qed
  have tsle: "?ts \<le> gsz genv enc ty" using C(6) by simp
  have tk: "take ?ts bs'' = take ?ts bs"
  proof (rule nth_equalityI)
    show "length (take ?ts bs'') = length (take ?ts bs)" using l'' lenbs ty by simp
    fix k assume "k < length (take ?ts bs'')"
    then have k: "k < ?ts" by simp
    then have k2: "k < gsz genv enc ty" using tsle by simp
    show "take ?ts bs'' ! k = take ?ts bs ! k" using same[rule_format, OF k2 clean[OF k]] k by simp
  qed
  have lb: "length bs'' = gsz genv enc (CoreTy_Datatype dt args)" using l'' ty by simp
  have R: "rep_val genv enc hmap mem' (CoreTy_Datatype dt args) (CV_Variant c wc) bs''"
    using lk lt cin lb tk tag rep by simp
  have O: "val_owned genv enc mem' (CoreTy_Datatype dt args) (CV_Variant c wc) bs''" using lk ow by simp
  have X1: "reach_blocks genv enc mem' (CoreTy_Datatype dt args) (CV_Variant c wc) bs''
            = reach_blocks genv enc mem' ?pty wc (slice ?ts (gsz genv enc ?pty) bs'')" using lk by simp
  have X: "reach_blocks genv enc mem' (CoreTy_Datatype dt args) (CV_Variant c wc) bs''
           \<subseteq> child_blocks ty (CV_Variant c pl) bs ls"
    unfolding X1 using re child_blocks_sub[OF C(4)] by blast
  show ?thesis unfolding leaf_new_def w pe using rd'' R O X unfolding ty by blast
qed


(* A descriptor of a complete type (T[*]): the descriptor is as it was, and
   the fixed array of its data is a node with the same leaves. *)
lemma LU_desc:
  assumes IH: "\<forall>tyc qc vc bsc ls' wc. msz ls' < msz ls \<longrightarrow> LU tyc qc vc bsc ls' wc"
    and own: "own_at mem (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) bs" and nfx: "\<not> dims_all_fixed dims"
    and ct: "is_complete_type (CoreTy_Array elemTy dims)"
    and lo: "\<forall>lf \<in> set ls. leaf_ok (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) lf" and ho: "heads_ok ls"
    and nf: "node_frame (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) bs ls" and ap: "leaves_apart ls"
    and up: "upds (CV_Array al sizes elems) ls = Some w" and ne: "ls \<noteq> []"
  shows "leaf_new mem' (CoreTy_Array elemTy dims) q w
           (child_blocks (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs ls)"
    and "mem_read mem' q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs"
proof -
  let ?ty = "CoreTy_Array elemTy dims" and ?v = "CV_Array al sizes elems" and ?esz = "gsz genv enc elemTy"
  note o = own_atD[OF own]
  from mem_read_Some_block[OF o(1)] obtain bq oq where q: "q = MP_Addr bq oq" by blast
  have bqn: "bq \<notin> reach_blocks genv enc mem ?ty ?v bs" by (rule o(4)[OF q])
  have dom: "fmdom elems = fset_of_list (all_indices sizes)" using o(2) by simp
  \<comment> \<open>every leaf is below an element\<close>
  have heads: "\<exists>idx rest vc. ML_Path lf = LVPath_ArrayProj idx # rest \<and> fmlookup elems idx = Some vc"
    if lf: "lf \<in> set ls" for lf
  proof -
    from ho lf obtain s rest where p: "ML_Path lf = s # rest" and nc: "\<not> is_cast s"
      unfolding heads_ok_def by (cases "ML_Path lf") auto
    from lo[rule_format, OF lf, unfolded leaf_ok_def p] obtain vL where "get_value_at_path ?v (s # rest) = Inr vL"
      by blast
    from this[unfolded get_value_at_path_Cons] obtain vc where sg: "step_get ?v s = Some vc" by blast
    from sg nc obtain idx where "s = LVPath_ArrayProj idx" by (cases s) auto
    with sg p show ?thesis by auto
  qed
  from ne obtain lf0 where lf0: "lf0 \<in> set ls" by (cases ls) auto
  from heads[OF lf0] obtain idx0 vc0 where l0: "fmlookup elems idx0 = Some vc0" by blast
  have nz: "sizes_count sizes \<noteq> 0"
  proof
    assume "sizes_count sizes = 0"
    from no_elems_of_count_0[OF dom this, of idx0] l0 show False by simp
  qed
  define dimsN where "dimsN = map CoreDim_Fixed sizes"
  have fxN: "dims_all_fixed dimsN" and mN: "sizes_match_dims sizes dimsN"
    unfolding dimsN_def by (rule pu_fixed_of_sizes, rule pu_match_of_sizes)
  let ?tyN = "CoreTy_Array elemTy dimsN"
  from own_at_desc_data[OF o(1) o(2) o(3) nfx nz fxN mN, of al] obtain blk od data where
    dp: "desc_ptr enc bs = Some (MP_Addr blk od)" and ownN: "own_at mem ?tyN (MP_Addr blk od) ?v data"
    and re: "reach_blocks genv enc mem ?ty ?v bs = insert blk (reach_blocks genv enc mem ?tyN ?v data)" by blast
  note oN = own_atD[OF ownN]
  have "\<exists>blk od data. desc_ptr enc bs = Some (MP_Addr blk od)
           \<and> take (enc_ptr_size enc) bs = encode_ptr enc (MP_Addr blk od)
           \<and> decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk od)
           \<and> data_region_ok mem (allocatable_dims dims) (MP_Addr blk od) (?esz * sizes_count sizes) data
           \<and> mem_read mem (MP_Addr blk od) (?esz * sizes_count sizes) = Some data
           \<and> desc_sizes enc (length dims) bs = Some sizes"
    by (rule desc_parts[OF o(2) nfx nz])
  then obtain blk2 od2 data2 where dp2: "desc_ptr enc bs = Some (MP_Addr blk2 od2)"
    and tk2: "take (enc_ptr_size enc) bs = encode_ptr enc (MP_Addr blk2 od2)"
    and dec2: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some (MP_Addr blk2 od2)"
    and dro2: "data_region_ok mem (allocatable_dims dims) (MP_Addr blk2 od2) (?esz * sizes_count sizes) data2"
    and rdd2: "mem_read mem (MP_Addr blk2 od2) (?esz * sizes_count sizes) = Some data2"
    and dsz: "desc_sizes enc (length dims) bs = Some sizes" by (elim exE conjE)
  have e2: "blk2 = blk" "od2 = od" using dp dp2 by simp_all
  note tk = tk2[unfolded e2] and dec = dec2[unfolded e2] and dro = dro2[unfolded e2] and rdd = rdd2[unfolded e2]
  have szN: "sizes = dims_sizes dimsN" by (rule sizes_match_dims_fixed[OF mN fxN])
  have gN: "gsz genv enc ?tyN = ?esz * sizes_count sizes" using fxN szN by simp
  have d2: "data2 = data" using rdd oN(1) unfolding gN by simp
  have ctN: "is_complete_type ?tyN" using ct pu_fixed_no_unknown[OF fxN] by simp
  have blkN: "blk \<notin> reach_blocks genv enc mem ?tyN ?v data" by (rule oN(4)[OF refl])
  \<comment> \<open>the leaves, seen from the data\<close>
  have loN: "\<forall>lf \<in> set ls. leaf_ok ?tyN (MP_Addr blk od) ?v lf"
  proof
    fix lf assume lf: "lf \<in> set ls"
    from heads[OF lf] obtain idx rest vc where p: "ML_Path lf = LVPath_ArrayProj idx # rest"
      and lk: "fmlookup elems idx = Some vc" by blast
    let ?s = "LVPath_ArrayProj idx" and ?eo = "elem_offset ?esz sizes idx"
    from lo[rule_format, OF lf, unfolded leaf_ok_def p] obtain vL bsL where ncp: "no_cast (?s # rest)"
      and po: "place_of G genv enc mem ?ty q (?s # rest) (ML_Ptr lf)"
      and tp: "type_at_path genv ?ty (?s # rest) = Some (ML_Ty lf)"
      and go: "get_value_at_path ?v (?s # rest) = Inr vL"
      and rdL: "mem_read mem (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) = Some bsL"
      and old: "ML_Old lf \<subseteq> reach_blocks genv enc mem (ML_Ty lf) vL bsL"
      and new: "leaf_new mem' (ML_Ty lf) (ML_Ptr lf) (ML_New lf) (ML_Reach lf)" by blast
    from po obtain q1 ty1 where sp: "step_place G genv enc mem ?ty q ?s q1"
      and t1: "type_at_path genv ?ty [?s] = Some ty1" and por: "place_of G genv enc mem ty1 q1 rest (ML_Ptr lf)" by auto
    have t1e: "ty1 = elemTy" using t1 by simp
    have g1: "ptr_in G q1" using step_place_ptr_in[OF sp] by simp
    have nca: "\<not> (\<exists>e ds ds'. ?ty = CoreTy_Array e ds \<and> ?s = LVPath_ArrayCast ds')" by simp
    from sp[unfolded step_place_other[OF nca]] obtain bs1 ty' bs' l where
      rd1: "mem_read mem q (gsz genv enc ?ty) = Some bs1"
      and ps: "path_step genv enc mem ?ty bs1 ?s = Some (ty', bs', l)" and q1e: "q1 = loc_ptr q l" by blast
    have b1: "bs1 = bs" using rd1 o(1) by simp
    from ps[unfolded b1] nfx dp dsz have l: "l = PL_Mem (ptr_off (MP_Addr blk od) ?eo)"
      by (auto split: option.splits if_splits)
    have q1: "q1 = ptr_off (MP_Addr blk od) ?eo" unfolding q1e l by simp
    have gb: "ptr_in G (MP_Addr blk od)" using g1 unfolding q1 by simp
    have psN: "path_step genv enc mem ?tyN data ?s = Some (elemTy, slice ?eo ?esz data, PL_Here ?eo)"
      by (rule fixed_elem_step[OF oN(2) fxN lk])
    have ncaN: "\<not> (\<exists>e ds ds'. ?tyN = CoreTy_Array e ds \<and> ?s = LVPath_ArrayCast ds')" by simp
    have spN: "step_place G genv enc mem ?tyN (MP_Addr blk od) ?s q1"
      unfolding step_place_other[OF ncaN] using gb g1 oN(1) psN q1 by auto
    have t1N: "type_at_path genv ?tyN [?s] = Some elemTy" by simp
    have poN: "place_of G genv enc mem ?tyN (MP_Addr blk od) (?s # rest) (ML_Ptr lf)"
      using spN t1N por[unfolded t1e] by auto
    have tpN: "type_at_path genv ?tyN (?s # rest) = Some (ML_Ty lf)" using tp by simp
    show "leaf_ok ?tyN (MP_Addr blk od) ?v lf"
      unfolding leaf_ok_def p using ncp poN tpN go rdL old new by blast
  qed
  have orN: "old_rest ?tyN ?v data ls \<subseteq> old_rest ?ty ?v bs ls" unfolding old_rest_def re by blast
  have blk_or: "blk \<in> old_rest ?ty ?v bs ls"
  proof -
    have "blk \<notin> ML_Old lf" if lf: "lf \<in> set ls" for lf
      using leaf_inside(1)[OF ownN ctN loN[rule_format, OF lf]] blkN by blast
    then show ?thesis unfolding old_rest_def re by auto
  qed
  have nfN: "node_frame ?tyN (MP_Addr blk od) ?v data ls"
    unfolding node_frame_def
  proof (intro conjI allI impI ballI)
    fix b k assume dk: "dirty RR b k"
      and a: "in_range (MP_Addr blk od) (gsz genv enc ?tyN) b k \<or> b \<in> old_rest ?tyN ?v data ls"
    have "b \<in> old_rest ?ty ?v bs ls" using a blk_or orN by auto
    from node_frameD(1)[OF nf dk disjI2[OF this]]
    show "\<exists>lf \<in> set ls. in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) b k" .
  next
    show "DX \<inter> old_rest ?tyN ?v data ls = {}" using node_frameD(2)[OF nf] orN by blast
  next
    fix b ofs assume "MP_Addr blk od = MP_Addr b ofs"
    then have "b = blk" by simp
    with node_frameD(2)[OF nf] blk_or show "b \<notin> DX" by blast
  next
    fix lf assume "lf \<in> set ls"
    from node_frameD(4)[OF nf this] orN show "ML_Reach lf \<inter> old_rest ?tyN ?v data ls = {}" by blast
  qed
  have LN: "leaf_new mem' ?tyN (MP_Addr blk od) w (child_blocks ?tyN ?v data ls)"
    by (rule LU_fixed[OF IH ownN fxN ctN loN ho nfN ap up ne])
  then obtain data'' where rdN: "mem_read mem' (MP_Addr blk od) (gsz genv enc ?tyN) = Some data''"
    and repN: "rep_val genv enc hmap mem' ?tyN w data''" and owN: "val_owned genv enc mem' ?tyN w data''"
    and reN: "reach_blocks genv enc mem' ?tyN w data'' \<subseteq> child_blocks ?tyN ?v data ls"
    unfolding leaf_new_def by blast
  from upds_shape[OF up ho] obtain elems' where w: "w = CV_Array al sizes elems'" and dom': "fmdom elems' = fmdom elems"
    by blast
  \<comment> \<open>the descriptor is as it was\<close>
  have rd': "mem_read mem' q (gsz genv enc ?ty) = Some bs" unfolding q
  proof (rule fk_read_clean[OF o(1)[unfolded q] node_frameD(3)[OF nf q]], intro allI impI notI)
    fix k assume k: "oq \<le> k \<and> k < oq + gsz genv enc ?ty" and dk: "dirty RR bq k"
    have "in_range q (gsz genv enc ?ty) bq k" unfolding q using k by simp
    from node_frameD(1)[OF nf dk disjI1[OF this]] obtain lf where lf: "lf \<in> set ls"
      and ir: "in_range (ML_Ptr lf) (gsz genv enc (ML_Ty lf)) bq k" by blast
    from leaf_inside(2)[OF ownN ctN loN[rule_format, OF lf] ir]
    have "bq = blk \<or> bq \<in> reach_blocks genv enc mem ?tyN ?v data" by auto
    with bqn show False unfolding re by blast
  qed
  \<comment> \<open>the block of the data\<close>
  have blkD: "blk \<notin> DX" using node_frameD(2)[OF nf] blk_or by blast
  have rdN2: "mem_read mem' (MP_Addr blk od) (?esz * sizes_count sizes) = Some data''" using rdN unfolding gN .
  have dro': "data_region_ok mem' (allocatable_dims dims) (MP_Addr blk od) (?esz * sizes_count sizes) data''"
    unfolding data_region_ok_def
  proof (intro conjI impI)
    show "mem_read mem' (MP_Addr blk od) (?esz * sizes_count sizes) = Some data''" by (rule rdN2)
    assume alc: "allocatable_dims dims"
    from dro[unfolded data_region_ok_def d2] alc have od0: "od = 0" and lkb: "fmlookup (MM_Blocks mem) blk = Some data"
      by auto
    from frame_kept_live[OF fk lkb blkD] obtain dn where lkn: "fmlookup (MM_Blocks mem') blk = Some dn"
      and ln: "length dn = length data" by blast
    have "length data = ?esz * sizes_count sizes" using mem_read_len[OF oN(1)] gN by simp
    with rdN2[unfolded od0] lkn ln have "data'' = dn" by (simp add: mem_read_def)
    with lkn od0 show "\<exists>blk'. MP_Addr blk od = MP_Addr blk' 0 \<and> fmlookup (MM_Blocks mem') blk' = Some data''" by simp
  qed
  \<comment> \<open>the descriptor of the new value\<close>
  have Dall: "sizes_match_dims sizes dims \<and> sizes_valid sizes \<and> sizes_count sizes < u64_max
              \<and> ?esz * sizes_count sizes < u64_max \<and> length bs = desc_size (enc_ptr_size enc) (length dims)
              \<and> desc_dims_ok enc sizes bs"
    using o(2) nfx by simp
  have elsN: "\<forall>idx v. fmlookup elems' idx = Some v \<longrightarrow>
                rep_val genv enc hmap mem' elemTy v (slice (elem_offset ?esz sizes idx) ?esz data'')"
    using rep_val_FixedArray_E(4)[OF repN[unfolded w] fxN] by blast
  have R: "rep_val genv enc hmap mem' ?ty w bs" unfolding w
  proof (rule rep_val_Desc_I[OF nfx _ _ _ _ _ _ _ tk])
    show "sizes_match_dims sizes dims" "sizes_valid sizes" "sizes_count sizes < u64_max"
      "?esz * sizes_count sizes < u64_max" "length bs = desc_size (enc_ptr_size enc) (length dims)"
      "desc_dims_ok enc sizes bs" using Dall by blast+
    show "fmdom elems' = fset_of_list (all_indices sizes)" using dom' dom by simp
    show "sizes_count sizes = 0 \<Longrightarrow> MP_Addr blk od = MP_Null" using nz by simp
    show "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem' (allocatable_dims dims) (MP_Addr blk od)
                                      (?esz * sizes_count sizes) data
                              \<and> (\<forall>idx v. fmlookup elems' idx = Some v \<longrightarrow>
                                   rep_val genv enc hmap mem' elemTy v
                                     (slice (elem_offset ?esz sizes idx) ?esz data))"
      using dro' elsN by blast
  qed
  have reach': "reach_blocks genv enc mem' ?ty (CV_Array al sizes elems') bs
                = insert blk (reach_blocks genv enc mem' ?tyN (CV_Array al sizes elems') data'')"
    by (rule reach_desc_fixed[OF nfx fxN dec rdN2])
  have X: "reach_blocks genv enc mem' ?ty (CV_Array al sizes elems') bs \<subseteq> child_blocks ?ty ?v bs ls"
    unfolding reach' using reN[unfolded w] blk_or orN unfolding child_blocks_def by blast
  have nb: "blk \<notin> reach_blocks genv enc mem' ?tyN (CV_Array al sizes elems') data''"
  proof
    assume "blk \<in> reach_blocks genv enc mem' ?tyN (CV_Array al sizes elems') data''"
    with reN[unfolded w] have "blk \<in> old_rest ?tyN ?v data ls \<or> (\<exists>lf \<in> set ls. blk \<in> ML_Reach lf)"
      unfolding child_blocks_def by blast
    then show False
    proof
      assume "blk \<in> old_rest ?tyN ?v data ls"
      with blkN show False unfolding old_rest_def by blast
    next
      assume "\<exists>lf \<in> set ls. blk \<in> ML_Reach lf"
      then obtain lf where lf: "lf \<in> set ls" and b: "blk \<in> ML_Reach lf" by blast
      from node_frameD(4)[OF nf lf] blk_or b show False by blast
    qed
  qed
  have O: "val_owned genv enc mem' ?ty (CV_Array al sizes elems') bs"
    unfolding owned_desc_fixed[OF nfx fxN dec rdN2 nz, of al elems' al] using nb owN[unfolded w] by simp
  show "leaf_new mem' ?ty q w (child_blocks ?ty ?v bs ls)" unfolding leaf_new_def using rd' R O X unfolding w by blast
  show "mem_read mem' q (gsz genv enc ?ty) = Some bs" by (rule rd')
qed


section \<open>The theorem\<close>

lemma leaves_update_measure: "\<forall>ty q v bs ls w. msz ls = n \<longrightarrow> LU ty q v bs ls w"
proof (induction n rule: less_induct)
  case (less n)
  show ?case
  proof (intro allI impI)
  fix ty q v bs ls w assume n: "msz ls = n"
  have IH: "\<forall>tyc qc vc bsc ls' wc. msz ls' < msz ls \<longrightarrow> LU tyc qc vc bsc ls' wc"
    using less.IH unfolding n by blast
  have main: "leaf_new mem' ty q w (child_blocks ty v bs ls)"
    if own: "own_at mem ty q v bs" and ct: "is_complete_type ty"
      and lo: "\<forall>lf \<in> set ls. leaf_ok ty q v lf" and ap: "leaves_apart ls"
      and up: "upds v ls = Some w" and nf: "node_frame ty q v bs ls"
  proof -
    show ?thesis
    proof (cases "ls = []")
      case True
      have we: "w = v" using up True by simp
      have "child_blocks ty v bs [] = reach_blocks genv enc mem ty v bs" unfolding child_blocks_def old_rest_def by simp
      with kept_node[OF own nf[unfolded True]] show ?thesis unfolding we True by simp
    next
      case ne: False
      show ?thesis
      proof (cases "\<exists>lf \<in> set ls. ML_Path lf = []")
        case True
        then obtain lf where lf: "lf \<in> set ls" and p: "ML_Path lf = []" by blast
        have ls: "ls = [lf]" by (rule leaves_apart_root[OF ap lf p])
        from lo[rule_format, OF lf, unfolded leaf_ok_def p] have qe: "ML_Ptr lf = q" and te: "ML_Ty lf = ty"
          and new: "leaf_new mem' (ML_Ty lf) (ML_Ptr lf) (ML_New lf) (ML_Reach lf)" by auto
        have we: "w = ML_New lf" using up unfolding ls by (simp add: p)
        have "ML_Reach lf \<subseteq> child_blocks ty v bs ls" unfolding child_blocks_def ls by auto
        from leaf_new_mono[OF new this] show ?thesis unfolding qe te we .
      next
        case False
        have ho: "heads_ok ls" unfolding heads_ok_def
        proof (intro ballI conjI)
          fix lf assume lf: "lf \<in> set ls"
          show n: "ML_Path lf \<noteq> []" using False lf by blast
          from lo[rule_format, OF lf] have "no_cast (ML_Path lf)" unfolding leaf_ok_def by blast
          with n show "\<not> is_cast (hd (ML_Path lf))" by (cases "ML_Path lf") (auto simp: no_cast_Cons not_is_cast_iff)
        qed
        note o = own_atD[OF own]
        from ne obtain lf0 where lf0: "lf0 \<in> set ls" by (cases ls) auto
        from ho lf0 obtain s0 rest0 where p0: "ML_Path lf0 = s0 # rest0" unfolding heads_ok_def
          by (cases "ML_Path lf0") auto
        from lo[rule_format, OF lf0, unfolded leaf_ok_def p0] obtain vL where
          "get_value_at_path v (s0 # rest0) = Inr vL" by blast
        from this[unfolded get_value_at_path_Cons] obtain vc0 where sg0: "step_get v s0 = Some vc0" by blast
        show ?thesis
        proof (cases v)
          case (CV_Record fvs)
          show ?thesis unfolding CV_Record
            by (rule LU_record[OF IH own[unfolded CV_Record] ct lo[unfolded CV_Record] ho nf[unfolded CV_Record] ap
                  up[unfolded CV_Record] ne])
        next
          case (CV_Variant c pl)
          show ?thesis unfolding CV_Variant
            by (rule LU_variant[OF IH own[unfolded CV_Variant] ct lo[unfolded CV_Variant] ho nf[unfolded CV_Variant] ap
                  up[unfolded CV_Variant] ne])
        next
          case (CV_Array al sizes elems)
          from rep_val_Array_E[OF o(2)[unfolded CV_Array]] obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims"
            by blast
          show ?thesis
          proof (cases "dims_all_fixed dims")
            case True
            show ?thesis unfolding CV_Array ty
              by (rule LU_fixed[OF IH own[unfolded CV_Array ty] True ct[unfolded ty] lo[unfolded CV_Array ty] ho
                    nf[unfolded CV_Array ty] ap up[unfolded CV_Array] ne])
          next
            case False
            show ?thesis unfolding CV_Array ty
              by (rule LU_desc(1)[OF IH own[unfolded CV_Array ty] False ct[unfolded ty] lo[unfolded CV_Array ty] ho
                    nf[unfolded CV_Array ty] ap up[unfolded CV_Array] ne])
          qed
        qed (use sg0 in simp_all)
      qed
    qed
  qed
  show "LU ty q v bs ls w" unfolding LU_def by (intro impI) (rule main)
  qed
qed

theorem leaves_update_LU: "LU ty q v bs ls w"
  using leaves_update_measure[of "msz ls"] by blast

(* Several leaves below a node, replaced at once. The node, of a complete
   type, is represented in mem and owns what it reaches. Below it are leaves
   at paths without casts, no path a prefix of another; in mem' each is
   represented by its new value, which owns what it reaches, inside its set
   ML_Reach; the sets of two leaves are disjoint and apart from what the
   node reaches otherwise. The memory mem' is mem outside the ranges RR and
   the blocks DX (frame_kept), and of these only the bytes of the leaves and
   blocks that the old leaves reached concern the node (node_frame). Then in
   mem' the node is represented by the value that Core's updates give, owns
   what it reaches, and reaches what it reached apart from the old leaves,
   and what the new leaves reach. *)
theorem leaves_update:
  assumes "own_at mem ty q v bs" and "is_complete_type ty" and "\<forall>lf \<in> set ls. leaf_ok ty q v lf"
    and "leaves_apart ls" and "upds v ls = Some w" and "node_frame ty q v bs ls"
  shows "leaf_new mem' ty q w (old_rest ty v bs ls \<union> \<Union> (ML_Reach ` set ls))"
  using LU_D[OF leaves_update_LU assms] unfolding child_blocks_def .

(* A descriptor of a complete type (T[*]) below which every leaf is below an
   element has the bytes that it had. *)
lemma desc_kept:
  assumes own: "own_at mem (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) bs" and nfx: "\<not> dims_all_fixed dims"
    and ct: "is_complete_type (CoreTy_Array elemTy dims)"
    and lo: "\<forall>lf \<in> set ls. leaf_ok (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) lf" and ho: "heads_ok ls"
    and nf: "node_frame (CoreTy_Array elemTy dims) q (CV_Array al sizes elems) bs ls" and ap: "leaves_apart ls"
    and up: "upds (CV_Array al sizes elems) ls = Some w"
  shows "mem_read mem' q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs"
proof (cases "ls = []")
  case True
  note o = own_atD[OF own]
  from mem_read_Some_block[OF o(1)] obtain bq oq where q: "q = MP_Addr bq oq" by blast
  show ?thesis unfolding q
  proof (rule fk_read_clean[OF o(1)[unfolded q] node_frameD(3)[OF nf q]], intro allI impI notI)
    fix k assume k: "oq \<le> k \<and> k < oq + gsz genv enc (CoreTy_Array elemTy dims)" and dk: "dirty RR bq k"
    have "in_range q (gsz genv enc (CoreTy_Array elemTy dims)) bq k" unfolding q using k by simp
    from node_frameD(1)[OF nf dk disjI1[OF this]] True show False by simp
  qed
next
  case False
  have IH: "\<forall>tyc qc vc bsc ls' wc. msz ls' < msz ls \<longrightarrow> LU tyc qc vc bsc ls' wc"
    by (simp add: leaves_update_LU)
  show ?thesis by (rule LU_desc(2)[OF IH own nfx ct lo ho nf ap up False])
qed

end

end


section \<open>Core's updates of the ref arguments, as updates at leaves\<close>

(* apply_ref_updates updates the store at locations whose paths may have
   casts, one after the other. For one cell these are updates of its value
   (rupds); and when the paths are apart, they are updates at leaves (upds):
   the path of a leaf is the path without its casts, and its new value is
   what the casts at the end of the normal form make of the update
   (leaf_val: they restore the flag of the array that was there). *)
fun rupds :: "CoreValue \<Rightarrow> (LValuePath list \<times> CoreValue) list \<Rightarrow> CoreValue option" where
  "rupds v [] = Some v"
| "rupds v (pu # us) = (case update_value_at_path v (fst pu) (snd pu) of
                          Inr v' \<Rightarrow> rupds v' us
                        | Inl _ \<Rightarrow> None)"

lemma apply_ref_updates_cell:
  "apply_ref_updates s locs us = Inr s' \<Longrightarrow> c < length (IS_Store s)
   \<Longrightarrow> rupds (IS_Store s ! c) (map (\<lambda>lu. (snd (fst lu), snd lu)) (filter (\<lambda>lu. fst (fst lu) = c) (zip locs us)))
       = Some (IS_Store s' ! c)"
proof (induction locs arbitrary: s us)
  case Nil
  then show ?case by (cases us) simp_all
next
  case (Cons l locs)
  obtain addr path where l: "l = (addr, path)" by (cases l)
  from Cons.prems(1) obtain u us' where us: "us = u # us'" unfolding l by (cases us) simp_all
  from Cons.prems(1)[unfolded l us] obtain w where
    upd: "update_value_at_path (IS_Store s ! addr) path u = Inr w"
    and rec: "apply_ref_updates (s \<lparr> IS_Store := (IS_Store s)[addr := w] \<rparr>) locs us' = Inr s'"
    by (auto simp: Let_def split: sum.splits)
  let ?s1 = "s \<lparr> IS_Store := (IS_Store s)[addr := w] \<rparr>"
  have c1: "c < length (IS_Store ?s1)" using Cons.prems(2) by simp
  note I = Cons.IH[OF rec c1]
  show ?case
  proof (cases "addr = c")
    case True
    have "IS_Store ?s1 ! c = w" using True Cons.prems(2) by simp
    with I upd True show ?thesis unfolding l us by simp
  next
    case False
    have "IS_Store ?s1 ! c = IS_Store s ! c" using False by simp
    with I False show ?thesis unfolding l us by simp
  qed
qed

definition leaf_val :: "CoreValue \<Rightarrow> LValuePath list \<Rightarrow> CoreValue \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "leaf_val v p u u0 \<longleftrightarrow>
     (\<exists>cs vS. norm_path p = strip_casts p @ cs \<and> get_value_at_path v (strip_casts p) = Inr vS
            \<and> update_value_at_path vS cs u = Inr u0)"

lemma leaf_val_unique: "leaf_val v p u u0 \<Longrightarrow> leaf_val v p u u1 \<Longrightarrow> u1 = u0"
  unfolding leaf_val_def by auto

(* An update at a path is the update at the path without casts, with the
   value of the leaf. *)
lemma update_leaf_val:
  assumes "update_value_at_path v p u = Inr w"
  shows "\<exists>u0. leaf_val v p u u0 \<and> update_value_at_path v (strip_casts p) u0 = Inr w"
proof -
  from norm_path_split[of p] obtain cs where n: "norm_path p = strip_casts p @ cs" by blast
  from update_value_at_path_appendD[OF update_at_norm_path[OF assms, unfolded n]] obtain vp wp where
    "get_value_at_path v (strip_casts p) = Inr vp" and "update_value_at_path vp cs u = Inr wp"
    and "update_value_at_path v (strip_casts p) wp = Inr w" by blast
  then show ?thesis unfolding leaf_val_def using n by blast
qed

lemma strip_casts_idem [simp]: "strip_casts (strip_casts p) = strip_casts p"
  by (simp add: strip_casts_filter)

(* The value of a leaf is not changed by an update at a path that is apart
   from it. *)
lemma leaf_val_other:
  assumes lv: "leaf_val v p u u0" and upd: "update_value_at_path v p1 x = Inr v1"
    and n1: "\<not> path_prefix (strip_casts p1) (strip_casts p)" and n2: "\<not> path_prefix (strip_casts p) (strip_casts p1)"
  shows "leaf_val v1 p u u0"
proof -
  from lv[unfolded leaf_val_def] obtain cs vS where n: "norm_path p = strip_casts p @ cs"
    and g: "get_value_at_path v (strip_casts p) = Inr vS" and u: "update_value_at_path vS cs u = Inr u0" by blast
  have "get_value_at_path v1 (strip_casts p) = Inr vS" by (rule update_get_other[OF upd _ _ g]) (use n1 n2 in simp_all)
  with n u show ?thesis unfolding leaf_val_def by blast
qed

(* The paths of a list of updates are apart. *)
fun paths_apart :: "(LValuePath list \<times> CoreValue) list \<Rightarrow> bool" where
  "paths_apart [] = True"
| "paths_apart (pu # us) = ((\<forall>qu \<in> set us. \<not> path_prefix (strip_casts (fst pu)) (strip_casts (fst qu))
                                         \<and> \<not> path_prefix (strip_casts (fst qu)) (strip_casts (fst pu)))
                            \<and> paths_apart us)"

(* Updates at paths that are apart are updates at the leaves. *)
lemma rupds_upds:
  "rupds v us = Some w \<Longrightarrow> paths_apart us
   \<Longrightarrow> list_all2 (\<lambda>pu lf. ML_Path lf = strip_casts (fst pu) \<and> leaf_val v (fst pu) (snd pu) (ML_New lf)) us ls
   \<Longrightarrow> upds v ls = Some w"
proof (induction us arbitrary: v ls)
  case Nil
  then show ?case by simp
next
  case (Cons pu us)
  from Cons.prems(3) obtain lf ls' where ls: "ls = lf # ls'" and pl: "ML_Path lf = strip_casts (fst pu)"
    and lv: "leaf_val v (fst pu) (snd pu) (ML_New lf)"
    and rest: "list_all2 (\<lambda>pu lf. ML_Path lf = strip_casts (fst pu) \<and> leaf_val v (fst pu) (snd pu) (ML_New lf)) us ls'"
    by (auto simp: list_all2_Cons1)
  from Cons.prems(1) obtain v1 where upd: "update_value_at_path v (fst pu) (snd pu) = Inr v1"
    and r: "rupds v1 us = Some w" by (auto split: sum.splits)
  from update_leaf_val[OF upd] obtain u0 where lv0: "leaf_val v (fst pu) (snd pu) u0"
    and u0: "update_value_at_path v (strip_casts (fst pu)) u0 = Inr v1" by blast
  have e: "ML_New lf = u0" by (rule leaf_val_unique[OF lv0 lv])
  from Cons.prems(2) have ap: "\<forall>qu \<in> set us. \<not> path_prefix (strip_casts (fst pu)) (strip_casts (fst qu))
                                         \<and> \<not> path_prefix (strip_casts (fst qu)) (strip_casts (fst pu))"
    and pa: "paths_apart us" by simp_all
  have rest1: "list_all2 (\<lambda>pu lf. ML_Path lf = strip_casts (fst pu) \<and> leaf_val v1 (fst pu) (snd pu) (ML_New lf)) us ls'"
  proof (rule list.rel_mono_strong[OF rest])
    fix qu lf' assume qu: "qu \<in> set us" and "lf' \<in> set ls'" and a: "ML_Path lf' = strip_casts (fst qu) \<and> leaf_val v (fst qu) (snd qu) (ML_New lf')"
    from ap qu have n1: "\<not> path_prefix (strip_casts (fst pu)) (strip_casts (fst qu))"
      and n2: "\<not> path_prefix (strip_casts (fst qu)) (strip_casts (fst pu))" by blast+
    from leaf_val_other[OF conjunct2[OF a] upd n1 n2] a
    show "ML_Path lf' = strip_casts (fst qu) \<and> leaf_val v1 (fst qu) (snd qu) (ML_New lf')" by blast
  qed
  from Cons.IH[OF r pa rest1] have "upds v1 ls' = Some w" .
  then show ?case unfolding ls using u0 pl e by simp
qed

end
