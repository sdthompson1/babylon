theory DecreasesOrder
  imports CoreInterp
begin

(* The ordering on decreases-values (decreases_lt, CoreInterp.thy) is
   well-founded on the values that pass decreases_value_error. Nothing is
   assumed about the types of the values: the ordering compares two values only
   if they have the same shape (same_shape), and a value that passes the check
   has every integer bounded below.

   This is what a termination argument needs of the decreases-terms of loops
   and functions: there is no infinite sequence of values, each one checked and
   below the one before. *)


(* ========================================================================== *)
(* Flattening a decreases-value *)
(* ========================================================================== *)

(* The leaves of a decreases-value, in order, each as a natural number: a bool
   as 0 or 1, a mathematical integer as itself, and a finite integer shifted
   up by 2^63 (every finite integer that fits its type is at least -2^63). On
   checked values of the same shape, decreases_lt is the lexicographic order
   on these lists. *)
function decr_flat :: "CoreValue \<Rightarrow> nat list"
and decr_flats :: "(string \<times> CoreValue) list \<Rightarrow> nat list" where
  "decr_flat (CV_Bool b) = [if b then 1 else 0]"
| "decr_flat (CV_FiniteInt _ _ i) = [nat (i + 2^63)]"
| "decr_flat (CV_Int i) = [nat i]"
| "decr_flat (CV_Record flds) = decr_flats flds"
| "decr_flat (CV_Variant _ _) = []"
| "decr_flat (CV_Array _ _ _) = []"
| "decr_flat (CV_Real _) = []"
| "decr_flat (CV_Extern _ _ _) = []"
| "decr_flats [] = []"
| "decr_flats ((_, v) # flds) = decr_flat v @ decr_flats flds"
  by pat_completeness auto

termination decr_flat
  by (relation "measure (case_sum (\<lambda>v. Suc (size v)) (\<lambda>flds. size (CV_Record flds)))") auto

lemma int_fits_lower: "int_fits s b i \<Longrightarrow> - (2^63) \<le> i"
  by (cases s; cases b) auto

(* Values of the same shape have equally many leaves. *)
lemma decr_flat_length:
  "same_shape v u \<Longrightarrow> length (decr_flat v) = length (decr_flat u)"
  "same_shapes f1 f2 \<Longrightarrow> length (decr_flats f1) = length (decr_flats f2)"
proof (induction v and f1 arbitrary: u and f2 rule: decr_flat_decr_flats.induct)
  case (4 flds)
  from "4.prems" obtain g2 where u: "u = CV_Record g2" and sh: "same_shapes flds g2"
    by (cases u) auto
  from "4.IH"[OF sh] show ?case unfolding u by simp
next
  case (9)
  then show ?case by (cases f2) auto
next
  case (10 n v flds)
  from "10.prems" obtain m w flds' where f2: "f2 = (m, w) # flds'" by (cases f2) auto
  from "10.prems" f2 have sh: "same_shape v w" "same_shapes flds flds'" by auto
  from "10.IH"(1)[OF sh(1)] "10.IH"(2)[OF sh(2)] show ?case unfolding f2 by simp
qed (case_tac [!] u, simp_all)

(* Between checked values of the same shape, the lexicographic comparison of
   the interpreter is the lexicographic order on the lists of leaves. *)
lemma decr_flat_lex:
  "same_shape v u \<Longrightarrow> decreases_lex v u
     \<Longrightarrow> decreases_value_error v = None \<Longrightarrow> decreases_value_error u = None
     \<Longrightarrow> (decr_flat v, decr_flat u) \<in> lex less_than"
  "same_shapes f1 f2 \<Longrightarrow> decreases_fields_lex f1 f2
     \<Longrightarrow> decreases_fields_error f1 = None \<Longrightarrow> decreases_fields_error f2 = None
     \<Longrightarrow> (decr_flats f1, decr_flats f2) \<in> lex less_than"
proof (induction v and f1 arbitrary: u and f2 rule: decr_flat_decr_flats.induct)
  case (2 s b i)
  from "2.prems"(1) obtain s' b' j where u: "u = CV_FiniteInt s' b' j" by (cases u) auto
  from "2.prems" u have lt: "i < j" and fi: "int_fits s b i" and fj: "int_fits s' b' j"
    by (auto split: if_splits)
  from int_fits_lower[OF fi] int_fits_lower[OF fj] lt show ?case unfolding u by simp
next
  case (4 flds)
  from "4.prems" obtain g2 where u: "u = CV_Record g2" and sh: "same_shapes flds g2"
    and lt: "decreases_fields_lex flds g2"
    and ok: "decreases_fields_error flds = None" "decreases_fields_error g2 = None"
    by (cases u) auto
  from "4.IH"[OF sh lt ok] show ?case unfolding u by simp
next
  case (9)
  then show ?case by (cases f2) auto
next
  case (10 n a flds)
  from "10.prems"(1) obtain m b flds' where f2: "f2 = (m, b) # flds'" by (cases f2) auto
  from "10.prems" f2 have sh: "same_shape a b" "same_shapes flds flds'"
    and ok: "decreases_value_error a = None" "decreases_value_error b = None"
            "decreases_fields_error flds = None" "decreases_fields_error flds' = None"
    and lt: "decreases_lex a b \<or> (a = b \<and> decreases_fields_lex flds flds')"
    by (auto split: option.splits)
  from lt show ?case
  proof
    assume "decreases_lex a b"
    from "10.IH"(1)[OF sh(1) this ok(1,2)] decr_flat_length(2)[OF sh(2), symmetric]
    have "(decr_flat a @ decr_flats flds, decr_flat b @ decr_flats flds') \<in> lex less_than"
      by (rule lex_append_rightI)
    then show ?thesis unfolding f2 by simp
  next
    assume eq: "a = b \<and> decreases_fields_lex flds flds'"
    from "10.IH"(2)[OF sh(2) conjunct2[OF eq] ok(3,4)] eq
    show ?thesis unfolding f2 by (simp add: lex_append_leftI)
  qed
qed (case_tac [!] u, auto split: if_splits)


(* ========================================================================== *)
(* Well-foundedness *)
(* ========================================================================== *)

(* First with both values checked. *)
lemma decreases_lt_wf_both:
  "wf {(v, u). decreases_lt v u \<and> decreases_value_error v = None
                \<and> decreases_value_error u = None}"
  by (rule wf_subset[OF wf_inv_image[OF wf_lex[OF wf_less_than], where f = decr_flat]])
     (auto simp: inv_image_def decreases_lt_def decr_flat_lex(1))

(* The ordering is well-founded on the values that pass decreases_value_error.
   Only the smaller value has to have passed the check: in a descending
   sequence every value but the first is a smaller one. That is the form in
   which a loop or a call meets the ordering: the value it compares with an
   older one has just been checked. *)
theorem decreases_lt_wf:
  "wf {(v, u). decreases_lt v u \<and> decreases_value_error v = None}"
proof -
  let ?R = "{(v, u). decreases_lt v u \<and> decreases_value_error v = None}"
  let ?R2 = "{(v, u). decreases_lt v u \<and> decreases_value_error v = None
                       \<and> decreases_value_error u = None}"
  have "\<nexists>f. \<forall>i. (f (Suc i), f i) \<in> ?R"
  proof
    assume "\<exists>f. \<forall>i. (f (Suc i), f i) \<in> ?R"
    then obtain f where f: "\<forall>i. decreases_lt (f (Suc i)) (f i)
                              \<and> decreases_value_error (f (Suc i)) = None"
      by auto
    \<comment> \<open>Without its first element, the sequence descends in the relation that
        asks both values to be checked.\<close>
    from f have "\<forall>i. (f (Suc (Suc i)), f (Suc i)) \<in> ?R2" by auto
    then have "\<exists>g. \<forall>i. (g (Suc i), g i) \<in> ?R2"
      by (rule exI[of _ "\<lambda>i. f (Suc i)"])
    with decreases_lt_wf_both show False
      unfolding wf_iff_no_infinite_down_chain by blast
  qed
  then show ?thesis unfolding wf_iff_no_infinite_down_chain .
qed

end
