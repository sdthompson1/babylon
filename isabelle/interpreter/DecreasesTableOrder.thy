theory DecreasesTableOrder
  imports CoreInterpLemmas DecreasesOrder
begin

(* A well-founded order on the table of decreases-entries (IS_Decreases), in
   which every evaluation that a call of a function with a decreases-term makes
   (other than those of its arguments) happens at a smaller table:
    - the decreases-term is evaluated with the function's entry at DE_Bottom
      (table_lt_Bottom);
    - the contract and the body are evaluated with the entry at the value of
      the decreases-term, which has passed call_decreases (table_lt_call).
   This is the outer induction of the termination theorem (CoreTermination.thy).

   Nothing is assumed of the entries of the larger table: the order asks only
   that the smaller value has passed decreases_value_error. *)


(* ========================================================================== *)
(* The order on entries *)
(* ========================================================================== *)

(* An entry is `DecreasesEntry option` (None: the function has no active call).
   DE_Bottom is below everything else; a checked value is below None and below
   every value that it is decreases_lt of. *)
definition entry_lt :: "(DecreasesEntry option \<times> DecreasesEntry option) set" where
  "entry_lt = {(e', e).
      (e' = Some DE_Bottom \<and> e \<noteq> Some DE_Bottom)
    \<or> (\<exists>v. e' = Some (DE_Value v) \<and> decreases_value_error v = None
            \<and> (e = None \<or> (\<exists>u. e = Some (DE_Value u) \<and> decreases_lt v u)))}"

lemma wf_entry_lt: "wf entry_lt"
proof -
  let ?R = "{(v, u). decreases_lt v u \<and> decreases_value_error v = None}"
  let ?f = "\<lambda>e. case e of None \<Rightarrow> (2::nat, undefined)
                        | Some (DE_Value v) \<Rightarrow> (1, v)
                        | Some DE_Bottom \<Rightarrow> (0, undefined)"
  have "entry_lt \<subseteq> inv_image (less_than <*lex*> ?R) ?f"
    by (auto simp: entry_lt_def inv_image_def split: option.splits DecreasesEntry.splits)
  moreover have "wf (inv_image (less_than <*lex*> ?R) ?f)"
    using decreases_lt_wf by (intro wf_inv_image wf_lex_prod) auto
  ultimately show ?thesis by (rule wf_subset[rotated])
qed


(* ========================================================================== *)
(* The order on tables *)
(* ========================================================================== *)

(* The order on tables: the entry of one name of the (finite) set goes down, and
   the others stay. *)
definition table_lt ::
    "string fset \<Rightarrow> ((string, DecreasesEntry) fmap \<times> (string, DecreasesEntry) fmap) set" where
  "table_lt names = {(M', M). \<exists>f e'. f |\<in>| names \<and> M' = fmupd f e' M
                                   \<and> (Some e', fmlookup M f) \<in> entry_lt}"

lemma lex_nth:
  assumes "length xs = length ys" "i < length xs" "take i xs = take i ys" "(xs ! i, ys ! i) \<in> r"
  shows "(xs, ys) \<in> lex r"
proof -
  have "xs = take i xs @ xs ! i # drop (Suc i) xs" using assms(2) by (simp add: id_take_nth_drop)
  moreover have "ys = take i xs @ ys ! i # drop (Suc i) ys"
    using assms(1,2,3) by (simp add: id_take_nth_drop)
  ultimately show ?thesis using assms(1,4) unfolding lex_conv by blast
qed

lemma wf_table_lt: "wf (table_lt names)"
proof -
  have "\<exists>ns. set ns = fset names" by (rule finite_list) (rule finite_fset)
  then obtain ns where ns: "set ns = fset names" ..
  let ?g = "\<lambda>M :: (string, DecreasesEntry) fmap. map (fmlookup M) ns"
  have "table_lt names \<subseteq> inv_image (lex entry_lt) ?g"
  proof
    fix p assume "p \<in> table_lt names"
    then obtain M' M f e' where p: "p = (M', M)" and f: "f |\<in>| names"
      and M': "M' = fmupd f e' M" and lt: "(Some e', fmlookup M f) \<in> entry_lt"
      unfolding table_lt_def by blast
    from f have ex: "\<exists>i. i < length ns \<and> ns ! i = f" by (simp add: ns[symmetric] in_set_conv_nth)
    define i where "i = (LEAST i. i < length ns \<and> ns ! i = f)"
    have i: "i < length ns" "ns ! i = f" using LeastI_ex[OF ex] by (simp_all add: i_def)
    have first: "ns ! j \<noteq> f" if "j < i" for j
      using not_less_Least[of j "\<lambda>i. i < length ns \<and> ns ! i = f"] that i(1) by (auto simp: i_def)
    have "take i (?g M') = take i (?g M)"
    proof (rule nth_equalityI)
      show "length (take i (?g M')) = length (take i (?g M))" by simp
    next
      fix j assume "j < length (take i (?g M'))"
      then have j: "j < i" by simp
      with first[OF j] i(1) show "take i (?g M') ! j = take i (?g M) ! j" by (simp add: M')
    qed
    moreover have "(?g M' ! i, ?g M ! i) \<in> entry_lt" using i lt by (simp add: M')
    ultimately have "(?g M', ?g M) \<in> lex entry_lt"
      using i(1) by (intro lex_nth[where i = i]) auto
    then show "p \<in> inv_image (lex entry_lt) ?g" by (simp add: p)
  qed
  moreover have "wf (inv_image (lex entry_lt) ?g)" by (intro wf_inv_image wf_lex wf_entry_lt)
  ultimately show ?thesis by (rule wf_subset[rotated])
qed

(* ========================================================================== *)
(* A call descends *)
(* ========================================================================== *)

(* The table in which the decreases-term of fn is evaluated. *)
lemma table_lt_Bottom:
  assumes "fn |\<in>| names" and "fmlookup M fn \<noteq> Some DE_Bottom"
  shows "(fmupd fn DE_Bottom M, M) \<in> table_lt names"
  using assms unfolding table_lt_def entry_lt_def by blast

(* The table with the entry of fn at a checked value that is below the old
   entry. *)
lemma table_lt_Value:
  assumes "fn |\<in>| names" and "fmlookup M fn \<noteq> Some DE_Bottom"
    and "decreases_value_error v = None"
    and "decreases_error (fmlookup M fn) (Some v) = None"
  shows "(fmupd fn (DE_Value v) M, M) \<in> table_lt names"
proof -
  have "(Some (DE_Value v), fmlookup M fn) \<in> entry_lt"
  proof (cases "fmlookup M fn")
    case None
    with assms(3) show ?thesis by (simp add: entry_lt_def)
  next
    case (Some e)
    with assms(2) obtain u where u: "e = DE_Value u" by (cases e) auto
    with assms(4) Some have "decreases_lt v u" by (simp split: if_splits)
    with assms(3) Some u show ?thesis by (simp add: entry_lt_def)
  qed
  with assms(1) show ?thesis unfolding table_lt_def by blast
qed

(* The table in which the contract and the body of fn are evaluated, after a
   successful decreases check. *)
lemma table_lt_call:
  assumes "fn |\<in>| names"
    and "call_decreases ev fn (Some tm) st = Inr m"
  shows "\<exists>v. m = Some v
           \<and> IS_Decreases (update_decreases_entry fn m st) = fmupd fn (DE_Value v) (IS_Decreases st)
           \<and> (fmupd fn (DE_Value v) (IS_Decreases st), IS_Decreases st) \<in> table_lt names"
proof -
  from call_decreases_InrD[OF assms(2)] obtain v where m: "m = Some v"
    and nb: "fmlookup (IS_Decreases st) fn \<noteq> Some DE_Bottom"
    and chk: "decreases_value_error v = None"
    and lt: "decreases_error (fmlookup (IS_Decreases st) fn) (Some v) = None"
    by auto
  from table_lt_Value[OF assms(1) nb chk lt] m show ?thesis by simp
qed

end
