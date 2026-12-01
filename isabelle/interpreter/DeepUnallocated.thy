theory DeepUnallocated
  imports TypeSoundnessHelpers3 "../util/ListExtras"
begin

(* ========================================================================== *)
(* Values with no allocated part                                              *)
(* ========================================================================== *)

(* The interpreter gives RuntimeError when a value in a value position is
   allocated (value_position in CoreInterp.thy).

   "Not allocated" (is_allocated) does not pass from a value to its parts by
   itself. An array that is not allocated may hold an allocated element at an
   index outside its sizes (is_allocated looks only at the indices within the
   sizes), and an array projection would return that element. A well-typed
   array has no such element (fmap_matches_sizes). Rather than carry the types
   of all intermediate values through an induction, we use a stronger property
   that is preserved with no typing assumption at all: deep_unallocated says
   that no part of the value is allocated, looking at every entry of every
   element map. On a well-typed value the two properties are the same
   (deep_unallocated_not_allocated and value_has_type_deep_unallocated).

   The property is used for the values of constant terms
   (elaborator/ConstFoldCorrect.thy) and for the values of terms that are not
   lvalues (NonLvalueUnallocated.thy). *)

function deep_unallocated :: "(string \<Rightarrow> CoreAllocLevel \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "deep_unallocated extAlloc (CV_Bool _) = True"
| "deep_unallocated extAlloc (CV_FiniteInt _ _ _) = True"
| "deep_unallocated extAlloc (CV_Int _) = True"
| "deep_unallocated extAlloc (CV_Real _) = True"
| "deep_unallocated extAlloc (CV_Record fieldValues) =
    list_all (\<lambda>fld. deep_unallocated extAlloc (snd fld)) fieldValues"
| "deep_unallocated extAlloc (CV_Variant ctor payload) = deep_unallocated extAlloc payload"
| "deep_unallocated extAlloc (CV_Array allocatable sizes valuesMap) =
    (\<not> (allocatable \<and> list_all (\<lambda>s. s \<noteq> 0) sizes) \<and>
     (\<forall>idx v. fmlookup valuesMap idx = Some v \<longrightarrow> deep_unallocated extAlloc v))"
| "deep_unallocated extAlloc (CV_Extern n l k) = (\<not> is_allocated extAlloc (CV_Extern n l k))"
  by pat_completeness auto

termination deep_unallocated
proof (relation "measure (\<lambda>(extAlloc, val). size val)", goal_cases)
  case 1
  show ?case by simp
next
  case (2 extAlloc fieldValues fld)
  hence "(fst fld, snd fld) \<in> set fieldValues" by simp
  hence "size (snd fld) < size (CV_Record fieldValues)" by (rule size_record_field)
  thus ?case by simp
next
  case (3 extAlloc ctor payload)
  show ?case by simp
next
  case (4 extAlloc allocatable sizes valuesMap idx v)
  hence "size v < size (CV_Array allocatable sizes valuesMap)" by (rule size_array_lookup)
  thus ?case by simp
qed

lemma deep_unallocated_not_allocated:
  "deep_unallocated extAlloc v \<Longrightarrow> \<not> is_allocated extAlloc v"
proof (induction extAlloc v rule: deep_unallocated.induct)
  case (5 extAlloc fieldValues)
  then show ?case by (auto simp: list_all_iff list_ex_iff)
next
  case (7 extAlloc allocatable sizes valuesMap)
  then show ?case by (auto simp: list_ex_iff split: option.splits)
qed simp_all

lemma all_indices_zero_size:
  "0 \<in> set sizes \<Longrightarrow> all_indices sizes = []"
  by (induction sizes) (auto simp: Let_def)

lemma value_has_type_deep_unallocated:
  assumes "value_has_type env v ty" and "\<not> is_allocated extAlloc v"
  shows "deep_unallocated extAlloc v"
  using assms
proof (induction extAlloc v arbitrary: ty rule: deep_unallocated.induct)
  case (5 extAlloc fieldValues)
  from "5.prems"(1) obtain fieldTypes where
    all2: "list_all2 (\<lambda>(name1, fldVal) (name2, fldTy). name1 = name2 \<and> value_has_type env fldVal fldTy)
             fieldValues fieldTypes"
    by (auto split: CoreType.splits)
  have "\<And>fld. fld \<in> set fieldValues \<Longrightarrow> deep_unallocated extAlloc (snd fld)"
  proof -
    fix fld assume mem: "fld \<in> set fieldValues"
    then obtain i where i: "i < length fieldValues" "fieldValues ! i = fld"
      by (auto simp: in_set_conv_nth)
    from list_all2_nthD[OF all2 i(1)] i(2)
    have "value_has_type env (snd fld) (snd (fieldTypes ! i))"
      by (cases fld; cases "fieldTypes ! i") auto
    moreover from "5.prems"(2) mem have "\<not> is_allocated extAlloc (snd fld)"
      by (auto simp: list_ex_iff)
    ultimately show "deep_unallocated extAlloc (snd fld)"
      using "5.IH"[OF mem] by blast
  qed
  then show ?case by (simp add: list_all_iff)
next
  case (6 extAlloc ctor payload)
  from "6.prems"(1) obtain pty where "value_has_type env payload pty"
    by (auto split: CoreType.splits option.splits)
  with "6.IH" "6.prems"(2) show ?case by simp
next
  case (7 extAlloc allocatable sizes valuesMap)
  from "7.prems"(1) obtain elemTy dims where
    elems: "\<forall>idx val. fmlookup valuesMap idx = Some val \<longrightarrow> value_has_type env val elemTy" and
    fms: "fmap_matches_sizes sizes valuesMap"
    by (auto split: CoreType.splits)
  from fms have dom: "fmdom valuesMap = fset_of_list (all_indices sizes)"
    by (simp add: fmap_matches_sizes_def)
  have in_sizes: "\<And>idx val. fmlookup valuesMap idx = Some val \<Longrightarrow> idx \<in> set (all_indices sizes)"
  proof -
    fix idx val assume "fmlookup valuesMap idx = Some val"
    hence "idx |\<in>| fmdom valuesMap" by (rule fmdomI)
    with dom show "idx \<in> set (all_indices sizes)" by (simp add: fset_of_list_elem)
  qed
  show ?case
  proof (cases allocatable)
    case True
    with "7.prems"(2) have "\<not> list_all (\<lambda>s. s \<noteq> 0) sizes" by simp
    hence "0 \<in> set sizes" by (auto simp: list_all_iff)
    hence "all_indices sizes = []" by (rule all_indices_zero_size)
    with in_sizes have "\<And>idx val. fmlookup valuesMap idx = Some val \<Longrightarrow> False" by fastforce
    with True \<open>\<not> list_all (\<lambda>s. s \<noteq> 0) sizes\<close> show ?thesis by auto
  next
    case False
    have "\<And>idx val. fmlookup valuesMap idx = Some val \<Longrightarrow> deep_unallocated extAlloc val"
    proof -
      fix idx val assume lk: "fmlookup valuesMap idx = Some val"
      from "7.prems"(2) False in_sizes[OF lk] lk have "\<not> is_allocated extAlloc val"
        by (auto simp: list_ex_iff)
      with "7.IH"[OF lk] elems lk show "deep_unallocated extAlloc val" by blast
    qed
    with False show ?thesis by auto
  qed
qed simp_all

(* Preservation by the helpers that eval_const shares with the interpreter. *)

lemma make_1d_array_deep_unallocated:
  assumes "\<And>v. v \<in> set vs \<Longrightarrow> deep_unallocated extAlloc v"
  shows "deep_unallocated extAlloc (make_1d_array vs)"
proof -
  have "\<And>idx v. fmlookup (fmap_of_list (zip (map (\<lambda>i. [int i]) [0..<length vs]) vs)) idx = Some v
          \<Longrightarrow> v \<in> set vs"
    by (auto simp: fmlookup_of_list dest!: map_of_SomeD set_zip_rightD)
  with assms show ?thesis by auto
qed

lemma cast_value_deep_unallocated:
  assumes "cast_value ty v = Inr v'" and "deep_unallocated extAlloc v"
  shows "deep_unallocated extAlloc v'"
  using assms
  by (cases "(ty, v)" rule: cast_value.cases) (auto split: if_splits)

lemma generic_finite_int_binop_deep_unallocated:
  "generic_finite_int_binop f a b = Inr r \<Longrightarrow> deep_unallocated extAlloc r"
  by (cases "(f, a, b)" rule: generic_finite_int_binop.cases) (auto simp: Let_def split: if_splits)

lemma generic_finite_int_cmp_binop_deep_unallocated:
  "generic_finite_int_cmp_binop f a b = Inr r \<Longrightarrow> deep_unallocated extAlloc r"
  by (cases "(f, a, b)" rule: generic_finite_int_cmp_binop.cases) (auto split: if_splits)

lemma generic_integer_binop_deep_unallocated:
  "generic_integer_binop f a b = Inr r \<Longrightarrow> deep_unallocated extAlloc r"
  by (cases a; cases b)
     (auto simp: Let_def split: if_splits
           dest: generic_finite_int_binop_deep_unallocated[where extAlloc = extAlloc])

lemma generic_numeric_binop_deep_unallocated:
  "generic_numeric_binop fi fr a b = Inr r \<Longrightarrow> deep_unallocated extAlloc r"
  by (cases a; cases b)
     (auto simp: Let_def split: if_splits
           dest: generic_integer_binop_deep_unallocated[where extAlloc = extAlloc])

lemma generic_numeric_cmp_binop_deep_unallocated:
  "generic_numeric_cmp_binop fi fr a b = Inr r \<Longrightarrow> deep_unallocated extAlloc r"
  by (cases a; cases b)
     (auto simp: Let_def split: if_splits
           dest: generic_finite_int_cmp_binop_deep_unallocated[where extAlloc = extAlloc])

lemma generic_bool_binop_deep_unallocated:
  "generic_bool_binop f a b = Inr r \<Longrightarrow> deep_unallocated extAlloc r"
  by (cases "(f, a, b)" rule: generic_bool_binop.cases) auto

lemma eval_binop_deep_unallocated:
  "eval_binop op a b = Inr r \<Longrightarrow> deep_unallocated extAlloc r"
  by (cases op)
     (auto split: if_splits sum.splits
           dest: generic_finite_int_binop_deep_unallocated[where extAlloc = extAlloc]
                 generic_integer_binop_deep_unallocated[where extAlloc = extAlloc]
                 generic_numeric_binop_deep_unallocated[where extAlloc = extAlloc]
                 generic_numeric_cmp_binop_deep_unallocated[where extAlloc = extAlloc]
                 generic_bool_binop_deep_unallocated[where extAlloc = extAlloc])

lemma eval_unop_deep_unallocated:
  "eval_unop op a = Inr r \<Longrightarrow> deep_unallocated extAlloc r"
  by (cases op) (auto split: CoreValue.splits if_splits)

lemma short_circuit_deep_unallocated:
  "short_circuit op a = Some r \<Longrightarrow> deep_unallocated extAlloc r"
  by (auto elim!: short_circuit.elims split: if_splits)

lemma array_size_to_value_deep_unallocated:
  "deep_unallocated extAlloc (array_size_to_value sizes)"
  by (cases sizes rule: array_size_to_value.cases)
     (auto simp: list_all_iff dest!: set_zip_rightD)

end
