theory FirstCtorCycle
  imports FirstCtorAcyclic "../graph/DependencyRel"
begin

(* The executable check of first_ctor_acyclic (FirstCtorAcyclic.thy):
   first_ctor_cycle returns None if the first-constructor relation of the two
   constructor tables is acyclic, and otherwise the datatypes of a cycle. It
   uses the generic dependency analysis of graph/Dependency.thy, as
   merge_all_substs and datatype_cycle (codegen/DatatypeAcyclic.thy) do.

   The linker runs it (link_first_ctor_ok, LinkModules.thy). *)


(* ========================================================================== *)
(* The check *)
(* ========================================================================== *)

(* The datatypes of the tables: the keys of the by-type table. *)
definition first_ctor_items :: "(string, string list) fmap \<Rightarrow> string list" where
  "first_ctor_items byType = sorted_list_of_fset (fmdom byType)"

(* The edges from a datatype: the datatypes of the tables that the payload of
   its first constructor mentions. *)
definition first_ctor_dep_list ::
    "(string, string \<times> string list \<times> CoreType) fmap \<Rightarrow> (string, string list) fmap
     \<Rightarrow> string \<Rightarrow> string list" where
  "first_ctor_dep_list ctors byType d =
    (case fmlookup byType d of
       Some (c # cs) \<Rightarrow>
         (case fmlookup ctors c of
            Some (dt, tyvars, payloadTy) \<Rightarrow>
              filter (\<lambda>d'. d' |\<in>| fmdom byType) (remdups (type_datatype_list payloadTy))
          | None \<Rightarrow> [])
     | _ \<Rightarrow> [])"

(* None if there is no cycle, otherwise the datatypes of one: a strongly
   connected component of more than one datatype, or a datatype that depends on
   itself. *)
definition first_ctor_cycle ::
    "(string, string \<times> string list \<times> CoreType) fmap \<Rightarrow> (string, string list) fmap
     \<Rightarrow> string list option" where
  "first_ctor_cycle ctors byType =
    (case analyze_dependencies_generic (first_ctor_items byType) id
            (first_ctor_dep_list ctors byType) of
       Inl _ \<Rightarrow> Some []
     | Inr sccs \<Rightarrow>
         (case find (\<lambda>scc. length scc \<noteq> 1) sccs of
            Some scc \<Rightarrow> Some scc
          | None \<Rightarrow>
              (case find (\<lambda>d. d \<in> set (first_ctor_dep_list ctors byType d))
                         (first_ctor_items byType) of
                 Some d \<Rightarrow> Some [d]
               | None \<Rightarrow> None)))"


(* ========================================================================== *)
(* The check is exact *)
(* ========================================================================== *)

lemma set_first_ctor_items: "set (first_ctor_items byType) = fset (fmdom byType)"
  unfolding first_ctor_items_def by simp

lemma distinct_first_ctor_items: "distinct (first_ctor_items byType)"
  unfolding first_ctor_items_def by (simp add: sorted_list_of_fset.rep_eq)

lemma first_ctor_dep_list_iff:
  "d' \<in> set (first_ctor_dep_list ctors byType d)
   \<longleftrightarrow> (d', d) \<in> first_ctor_deps ctors byType \<and> d' |\<in>| fmdom byType"
proof (cases "fmlookup byType d")
  case None
  then show ?thesis unfolding first_ctor_dep_list_def first_ctor_deps_def by simp
next
  case (Some l)
  show ?thesis
  proof (cases l)
    case Nil
    with Some show ?thesis unfolding first_ctor_dep_list_def first_ctor_deps_def by simp
  next
    case (Cons c cs)
    show ?thesis
    proof (cases "fmlookup ctors c")
      case None
      with Some Cons show ?thesis unfolding first_ctor_dep_list_def first_ctor_deps_def by simp
    next
      case (Some entry)
      obtain dt tyvars payloadTy where "entry = (dt, tyvars, payloadTy)" by (cases entry) auto
      with Some \<open>fmlookup byType d = Some l\<close> Cons show ?thesis
        unfolding first_ctor_dep_list_def first_ctor_deps_def by simp
    qed
  qed
qed

(* The analysis does not fail: the items are distinct, and the edges go to
   items. *)
lemma first_ctor_analysis_succeeds:
  "\<exists>sccs. analyze_dependencies_generic (first_ctor_items byType) id
            (first_ctor_dep_list ctors byType) = Inr sccs"
proof (rule analyze_dependencies_generic_Inr_if)
  show "distinct (map id (first_ctor_items byType))"
    by (simp add: distinct_first_ctor_items)
  show "\<forall>item \<in> set (first_ctor_items byType).
          set (first_ctor_dep_list ctors byType item) \<subseteq> set (map id (first_ctor_items byType))"
    by (auto simp: first_ctor_dep_list_iff set_first_ctor_items)
qed

(* The relation of the analysis is the converse of first_ctor_deps, restricted
   to the datatypes of the tables. *)
lemma dep_rel_first_ctor:
  "dep_rel (first_ctor_items byType) id (first_ctor_dep_list ctors byType)
   = {(d, d'). (d', d) \<in> first_ctor_deps ctors byType \<and> d' |\<in>| fmdom byType}"
proof -
  have "\<And>d d'. (d', d) \<in> first_ctor_deps ctors byType \<Longrightarrow> d |\<in>| fmdom byType"
    unfolding first_ctor_deps_def by (auto intro: fmdomI)
  thus ?thesis
    unfolding dep_rel_def by (auto simp: first_ctor_dep_list_iff set_first_ctor_items)
qed

(* The restriction loses no cycle: every edge of first_ctor_deps ends at a
   datatype of the tables, so a cycle lies within them. *)
lemma acyclic_first_ctor_restrict:
  "acyclic {(d', d). (d', d) \<in> first_ctor_deps ctors byType \<and> d' |\<in>| fmdom byType}
   \<longleftrightarrow> acyclic (first_ctor_deps ctors byType)"
  (is "acyclic ?R' \<longleftrightarrow> acyclic ?R")
proof
  assume "acyclic ?R"
  moreover have "?R' \<subseteq> ?R" by auto
  ultimately show "acyclic ?R'" by (rule acyclic_subset)
next
  assume acyc: "acyclic ?R'"
  have tgt: "\<And>a b. (a, b) \<in> ?R \<Longrightarrow> b |\<in>| fmdom byType"
    unfolding first_ctor_deps_def by (auto intro: fmdomI)
  have tgt_tr: "\<And>a b. (a, b) \<in> ?R\<^sup>+ \<Longrightarrow> b |\<in>| fmdom byType"
    by (erule trancl.cases) (auto dest: tgt)
  have lift: "(a, b) \<in> ?R\<^sup>+ \<Longrightarrow> a |\<in>| fmdom byType \<Longrightarrow> (a, b) \<in> ?R'\<^sup>+" for a b
  proof (induction rule: trancl.induct)
    case (r_into_trancl a b)
    then show ?case by auto
  next
    case (trancl_into_trancl a b c)
    have "b |\<in>| fmdom byType" using tgt_tr[OF trancl_into_trancl.hyps(1)] .
    with trancl_into_trancl.hyps(2) have "(b, c) \<in> ?R'" by simp
    with trancl_into_trancl.IH[OF trancl_into_trancl.prems] show ?case
      by (rule trancl.trancl_into_trancl)
  qed
  show "acyclic ?R"
  proof (rule acyclicI, intro allI notI)
    fix z assume z: "(z, z) \<in> ?R\<^sup>+"
    from lift[OF z tgt_tr[OF z]] acyc show False by (simp add: acyclic_def)
  qed
qed

lemma acyclic_dep_rel_first_ctor:
  "acyclic (dep_rel (first_ctor_items byType) id (first_ctor_dep_list ctors byType))
   \<longleftrightarrow> first_ctor_acyclic ctors byType"
proof -
  have "dep_rel (first_ctor_items byType) id (first_ctor_dep_list ctors byType)
        = {(d', d). (d', d) \<in> first_ctor_deps ctors byType \<and> d' |\<in>| fmdom byType}\<inverse>"
    unfolding dep_rel_first_ctor by auto
  thus ?thesis
    unfolding first_ctor_acyclic_def by (simp add: acyclic_first_ctor_restrict)
qed

(* The check finds no cycle exactly when there is none. *)
theorem first_ctor_cycle_None_iff:
  "first_ctor_cycle ctors byType = None \<longleftrightarrow> first_ctor_acyclic ctors byType"
proof -
  obtain sccs where
    res: "analyze_dependencies_generic (first_ctor_items byType) id
            (first_ctor_dep_list ctors byType) = Inr sccs"
    using first_ctor_analysis_succeeds by blast
  have "first_ctor_cycle ctors byType = None
        \<longleftrightarrow> (\<forall>scc \<in> set sccs. length scc = 1)
          \<and> (\<forall>d \<in> set (first_ctor_items byType).
                id d \<notin> set (first_ctor_dep_list ctors byType d))"
  proof -
    have a: "find (\<lambda>scc. length scc \<noteq> 1) sccs = None \<longleftrightarrow> (\<forall>scc \<in> set sccs. length scc = 1)"
      by (auto simp: find_None_iff)
    have b: "find (\<lambda>d. d \<in> set (first_ctor_dep_list ctors byType d)) (first_ctor_items byType) = None
             \<longleftrightarrow> (\<forall>d \<in> set (first_ctor_items byType).
                    id d \<notin> set (first_ctor_dep_list ctors byType d))"
      by (auto simp: find_None_iff)
    show ?thesis
      unfolding first_ctor_cycle_def res a[symmetric] b[symmetric]
      by (simp split: option.splits)
  qed
  also have "\<dots> \<longleftrightarrow> first_ctor_acyclic ctors byType"
    unfolding analyze_dependencies_acyclic_iff[OF res] by (rule acyclic_dep_rel_first_ctor)
  finally show ?thesis .
qed

(* The same for an environment. This is not a [code] equation of
   tyenv_first_ctor_acyclic: the exported module of that constant
   (FirstCtorAcyclic) would then import this one, which imports it. The
   executable forms are those of the constants that use the condition
   (link_first_ctor_ok, LinkModules.thy; realization_cyclic, ElabDecl.thy). *)
lemma tyenv_first_ctor_acyclic_iff_no_cycle:
  "tyenv_first_ctor_acyclic env
   \<longleftrightarrow> first_ctor_cycle (TE_DataCtors env) (TE_DataCtorsByType env) = None"
  unfolding tyenv_first_ctor_acyclic_def by (simp add: first_ctor_cycle_None_iff)

end
