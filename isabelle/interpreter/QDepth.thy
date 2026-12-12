theory QDepth
  imports "../core/CoreValue"
begin

(* The depth argument of the Core interpreter: a well-founded tree that
   branches over the values. A Quantifier or an Obtain at depth `QSup df`
   evaluates its instance at the value v at depth `df v`. *)
datatype QDepth = QZero | QSup "CoreValue \<Rightarrow> QDepth"


(* ========================================================================== *)
(* The child relation *)
(* ========================================================================== *)

(* `df v` is a child of `QSup df`. The interpreter terminates by this relation,
   and an induction over the depth is an induction over it. *)
definition qdepth_child :: "(QDepth \<times> QDepth) set" where
  "qdepth_child = {(d', d). \<exists>df v. d = QSup df \<and> d' = df v}"

lemma qdepth_child_QSup [simp]: "(df v, QSup df) \<in> qdepth_child"
  unfolding qdepth_child_def by blast

lemma qdepth_child_QZero [simp]: "(d', QZero) \<notin> qdepth_child"
  unfolding qdepth_child_def by simp

lemma qdepth_childE:
  assumes "(d', d) \<in> qdepth_child"
  obtains df v where "d = QSup df" "d' = df v"
  using assms unfolding qdepth_child_def by blast

lemma wf_qdepth_child: "wf qdepth_child"
proof (rule wfUNIVI)
  fix P :: "QDepth \<Rightarrow> bool" and x
  assume H: "\<forall>x. (\<forall>y. (y, x) \<in> qdepth_child \<longrightarrow> P y) \<longrightarrow> P x"
  show "P x"
  proof (induction x)
    case QZero show ?case by (rule H[rule_format]) (simp add: qdepth_child_def)
  next
    case (QSup f) show ?case by (rule H[rule_format]) (auto simp: qdepth_child_def QSup)
  qed
qed

(* Induction over the depth, with the claim for every child as the hypothesis. *)
lemma qdepth_child_induct [case_names child]:
  assumes "\<And>d. (\<And>d'. (d', d) \<in> qdepth_child \<Longrightarrow> P d') \<Longrightarrow> P d"
  shows "P d"
  using wf_qdepth_child by (rule wf_induct_rule) (rule assms)


(* ========================================================================== *)
(* The order for monotonicity *)
(* ========================================================================== *)

(* The pointwise order: QZero is below everything, and QSup f \<le> QSup g iff
   f v \<le> g v for every v. An outcome at a depth is the outcome at every greater
   depth (interp_depth_mono).
   The `<` of this order is NOT the child relation, and a child need not be
   below its parent (child_not_below_parent): do not use `<` on depths. *)
instantiation QDepth :: order
begin

primrec less_eq_QDepth :: "QDepth \<Rightarrow> QDepth \<Rightarrow> bool" where
  "less_eq_QDepth QZero d' = True"
| "less_eq_QDepth (QSup f) d' =
    (case d' of QZero \<Rightarrow> False | QSup g \<Rightarrow> (\<forall>v. less_eq_QDepth (f v) (g v)))"

definition less_QDepth :: "QDepth \<Rightarrow> QDepth \<Rightarrow> bool" where
  "less_QDepth d d' = (d \<le> d' \<and> \<not> d' \<le> d)"

instance
proof
  fix x y z :: QDepth
  show "(x < y) = (x \<le> y \<and> \<not> y \<le> x)" by (rule less_QDepth_def)
  show "x \<le> x" by (induction x) auto
  show "x \<le> y \<Longrightarrow> y \<le> z \<Longrightarrow> x \<le> z"
  proof (induction x arbitrary: y z)
    case QZero show ?case by simp
  next
    case (QSup f)
    from QSup.prems(1) obtain g where y: "y = QSup g" and fg: "\<forall>v. f v \<le> g v"
      by (cases y) auto
    from QSup.prems(2) y obtain h where z: "z = QSup h" and gh: "\<forall>v. g v \<le> h v"
      by (cases z) auto
    have "f v \<le> h v" for v by (rule QSup.IH[OF rangeI fg[rule_format] gh[rule_format]])
    thus ?case unfolding z by simp
  qed
  show "x \<le> y \<Longrightarrow> y \<le> x \<Longrightarrow> x = y"
  proof (induction x arbitrary: y)
    case QZero then show ?case by (cases y) auto
  next
    case (QSup f)
    from QSup.prems(1) obtain g where y: "y = QSup g" and fg: "\<forall>v. f v \<le> g v"
      by (cases y) auto
    from QSup.prems(2) y have gf: "\<forall>v. g v \<le> f v" by auto
    have "f v = g v" for v by (rule QSup.IH[OF rangeI fg[rule_format] gf[rule_format]])
    hence "f = g" by (intro ext)
    thus ?case using y by simp
  qed
qed

end

lemma QSup_le_QSup [simp]: "QSup f \<le> QSup g \<longleftrightarrow> (\<forall>v. f v \<le> g v)"
  by simp

lemma QSup_le_QZero [simp]: "\<not> QSup f \<le> QZero"
  by simp

declare less_eq_QDepth.simps(2) [simp del]

lemma QSup_le_iff: "QSup f \<le> d' \<longleftrightarrow> (\<exists>g. d' = QSup g \<and> (\<forall>v. f v \<le> g v))"
  by (cases d') auto

(* Any two depths have an upper bound: the pointwise join. (The order is not
   linear, so this takes the place of max.) *)
primrec qsup :: "QDepth \<Rightarrow> QDepth \<Rightarrow> QDepth" where
  "qsup QZero d' = d'"
| "qsup (QSup f) d' =
    (case d' of QZero \<Rightarrow> QSup f | QSup g \<Rightarrow> QSup (\<lambda>v. qsup (f v) (g v)))"

lemma qsup_ge1: "d \<le> qsup d d'"
  by (induction d arbitrary: d') (auto split: QDepth.splits)

lemma qsup_ge2: "d' \<le> qsup d d'"
  by (induction d arbitrary: d') (auto split: QDepth.splits)

(* A child need not be below its parent in the pointwise order. *)
lemma child_not_below_parent:
  "\<exists>df v. \<not> df v \<le> QSup df"
proof -
  define df :: "CoreValue \<Rightarrow> QDepth" where
    "df = (\<lambda>v. if v = CV_Bool True then QSup (\<lambda>_. QSup (\<lambda>_. QZero)) else QZero)"
  have "\<not> df (CV_Bool True) \<le> QSup df"
    by (simp add: df_def) (rule exI[of _ "CV_Bool False"], simp)
  thus ?thesis by blast
qed

end
