theory PlaceWalk
  imports PlaceOf
begin

(* ========================================================================== *)
(* Walks that say where the descriptors of casts are                          *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* place_of is a relation: at a cast of a fixed array to a descriptor type
   it accepts any place at which the memory holds a descriptor of the array
   (view_desc). That is right for reading (the value at the place is the
   value of the path, wherever the descriptor is), and it is not enough to
   say that a place stays a place while something else is written: the
   descriptor that the generated code built is in a block of its own, and
   the relation does not say so.

   place_ofT T is place_of with that one fact added: the descriptor of every
   cast from a fixed to a descriptor type on the walk (a view step) is in a
   block of T. Every other step is determined by the place before it and by
   the bytes there. *)

definition view_step :: "CoreType \<Rightarrow> LValuePath \<Rightarrow> bool" where
  "view_step ty s \<longleftrightarrow>
     (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'
                          \<and> dims_all_fixed dims \<and> \<not> dims_all_fixed dims')"

lemma view_step_cast [simp]:
  "view_step (CoreTy_Array elemTy dims) (LVPath_ArrayCast dims') = (dims_all_fixed dims \<and> \<not> dims_all_fixed dims')"
  unfolding view_step_def by simp

lemma view_step_RecordProj [simp]: "\<not> view_step ty (LVPath_RecordProj f)"
  unfolding view_step_def by simp

lemma view_step_VariantProj [simp]: "\<not> view_step ty (LVPath_VariantProj c)"
  unfolding view_step_def by simp

lemma view_step_ArrayProj [simp]: "\<not> view_step ty (LVPath_ArrayProj idx)"
  unfolding view_step_def by simp

fun place_ofT :: "nat set \<Rightarrow> nat set \<Rightarrow> CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> LValuePath list
                  \<Rightarrow> MPtr \<Rightarrow> bool" where
  "place_ofT T G env enc mem ty q0 [] q = (q = q0)"
| "place_ofT T G env enc mem ty q0 (s # rest) q =
     (\<exists>q1 ty1. step_place G env enc mem ty q0 s q1 \<and> (view_step ty s \<longrightarrow> ptr_in T q1)
              \<and> type_at_path env ty [s] = Some ty1
              \<and> place_ofT T G env enc mem ty1 q1 rest q)"

lemma place_ofT_place_of:
  "place_ofT T G env enc mem ty q0 path q \<Longrightarrow> place_of G env enc mem ty q0 path q"
proof (induction path arbitrary: ty q0)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from Cons.prems obtain q1 ty1 where sp: "step_place G env enc mem ty q0 s q1"
    and t1: "type_at_path env ty [s] = Some ty1"
    and po: "place_ofT T G env enc mem ty1 q1 rest q" by auto
  from sp t1 Cons.IH[OF po] show ?case by auto
qed

(* With every block allowed, it is place_of. *)
lemma place_of_place_ofT_UNIV:
  "place_of G env enc mem ty q0 path q \<Longrightarrow> place_ofT UNIV G env enc mem ty q0 path q"
proof (induction path arbitrary: ty q0)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from Cons.prems obtain q1 ty1 where sp: "step_place G env enc mem ty q0 s q1"
    and t1: "type_at_path env ty [s] = Some ty1"
    and po: "place_of G env enc mem ty1 q1 rest q" by auto
  from step_place_ptr_in[OF sp] have "ptr_in UNIV q1" by (cases q1) simp_all
  with sp t1 Cons.IH[OF po] show ?case by auto
qed

lemma place_ofT_mono:
  "place_ofT T G env enc mem ty q0 path q \<Longrightarrow> T \<subseteq> T' \<Longrightarrow> G \<subseteq> G'
   \<Longrightarrow> place_ofT T' G' env enc mem ty q0 path q"
proof (induction path arbitrary: ty q0)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from Cons.prems(1) obtain q1 ty1 where sp: "step_place G env enc mem ty q0 s q1"
    and vs: "view_step ty s \<longrightarrow> ptr_in T q1"
    and t1: "type_at_path env ty [s] = Some ty1"
    and po: "place_ofT T G env enc mem ty1 q1 rest q" by auto
  have vs': "view_step ty s \<longrightarrow> ptr_in T' q1" using vs ptr_in_mono[OF _ Cons.prems(2)] by blast
  from step_place_mono[OF sp Cons.prems(3)] vs' t1 Cons.IH[OF po Cons.prems(2) Cons.prems(3)]
  show ?case by auto
qed

lemma place_ofT_type:
  "place_ofT T G env enc mem ty q0 path q \<Longrightarrow> \<exists>ty'. type_at_path env ty path = Some ty'"
  by (rule place_of_type[OF place_ofT_place_of])

(* The walk of a path that is put together from two. *)
lemma place_ofT_append:
  "place_ofT T G env enc mem ty q0 (p1 @ p2) q \<longleftrightarrow>
   (\<exists>q1 ty1. place_ofT T G env enc mem ty q0 p1 q1 \<and> type_at_path env ty p1 = Some ty1
            \<and> place_ofT T G env enc mem ty1 q1 p2 q)"
proof (induction p1 arbitrary: ty q0)
  case Nil
  show ?case by simp
next
  case (Cons a p1)
  show ?case (is "?L = ?R")
  proof
    assume ?L
    then obtain qa tya where sa: "step_place G env enc mem ty q0 a qa"
      and va: "view_step ty a \<longrightarrow> ptr_in T qa"
      and ta: "type_at_path env ty [a] = Some tya"
      and po: "place_ofT T G env enc mem tya qa (p1 @ p2) q" by auto
    from po[unfolded Cons.IH] obtain q1 ty1 where
      w1: "place_ofT T G env enc mem tya qa p1 q1" and t1: "type_at_path env tya p1 = Some ty1"
      and w2: "place_ofT T G env enc mem ty1 q1 p2 q" by blast
    have "place_ofT T G env enc mem ty q0 (a # p1) q1" using sa va ta w1 by auto
    moreover have "type_at_path env ty (a # p1) = Some ty1"
      unfolding type_at_path_Cons1_Some[OF ta] by (rule t1)
    ultimately show ?R using w2 by blast
  next
    assume ?R
    then obtain q1 ty1 where w: "place_ofT T G env enc mem ty q0 (a # p1) q1"
      and t: "type_at_path env ty (a # p1) = Some ty1"
      and w2: "place_ofT T G env enc mem ty1 q1 p2 q" by blast
    from w obtain qa tya where sa: "step_place G env enc mem ty q0 a qa"
      and va: "view_step ty a \<longrightarrow> ptr_in T qa"
      and ta: "type_at_path env ty [a] = Some tya"
      and po: "place_ofT T G env enc mem tya qa p1 q1" by auto
    have t1: "type_at_path env tya p1 = Some ty1"
      using t[unfolded type_at_path_Cons1_Some[OF ta]] .
    have "place_ofT T G env enc mem tya qa (p1 @ p2) q"
      unfolding Cons.IH using po t1 w2 by blast
    then show ?L using sa va ta by auto
  qed
qed

lemma place_ofT_single:
  "place_ofT T G env enc mem ty q0 [s] q \<longleftrightarrow>
   step_place G env enc mem ty q0 s q \<and> (view_step ty s \<longrightarrow> ptr_in T q)
   \<and> (\<exists>ty1. type_at_path env ty [s] = Some ty1)"
  by auto

(* One more step at the end. *)
lemma place_ofT_snoc:
  "place_ofT T G env enc mem ty q0 (path @ [s]) q \<longleftrightarrow>
   (\<exists>q1 ty1 ty2. place_ofT T G env enc mem ty q0 path q1 \<and> type_at_path env ty path = Some ty1
                \<and> step_place G env enc mem ty1 q1 s q \<and> (view_step ty1 s \<longrightarrow> ptr_in T q)
                \<and> type_at_path env ty1 [s] = Some ty2)"
  unfolding place_ofT_append place_ofT_single by blast

(* A walk reads the memory only in the blocks of its footprint. *)
lemma place_ofT_agree:
  assumes "mem_agree G mem mem'" and "place_ofT T G env enc mem ty q0 path q"
  shows "place_ofT T G env enc mem' ty q0 path q"
  using assms(2)
proof (induction path arbitrary: ty q0)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  from Cons.prems obtain q1 ty1 where sp: "step_place G env enc mem ty q0 s q1"
    and vs: "view_step ty s \<longrightarrow> ptr_in T q1"
    and t1: "type_at_path env ty [s] = Some ty1"
    and po: "place_ofT T G env enc mem ty1 q1 rest q" by auto
  from step_place_agree[OF assms(1) sp] vs t1 Cons.IH[OF po] show ?case by auto
qed

(* The last pointer is in the footprint (place_of_ptr_in). *)
lemma place_ofT_ptr_in:
  "place_ofT T G env enc mem ty q0 path q \<Longrightarrow> path \<noteq> [] \<Longrightarrow> ptr_in G q \<and> ptr_in G q0"
  by (rule place_of_ptr_in[OF place_ofT_place_of])


section \<open>Paths without a cast of an allocatable array\<close>

(* No cast step of the path is taken at an array type with an allocatable
   dimension. (The place of such a cast is the descriptor of the array
   itself, which lies inside the value; the generator refuses a `ref`
   declaration whose lvalue has one, casts_alloc.) *)
definition no_alloc_cast :: "CoreTyEnv \<Rightarrow> CoreType \<Rightarrow> LValuePath list \<Rightarrow> bool" where
  "no_alloc_cast env ty path \<longleftrightarrow>
     (\<forall>pre dims' post ety dims. path = pre @ LVPath_ArrayCast dims' # post \<longrightarrow>
        type_at_path env ty pre = Some (CoreTy_Array ety dims) \<longrightarrow> \<not> allocatable_dims dims)"

lemma no_alloc_cast_Nil [simp]: "no_alloc_cast env ty []"
  unfolding no_alloc_cast_def by simp

lemma no_alloc_cast_snoc:
  "no_alloc_cast env ty (path @ [s]) \<longleftrightarrow>
     no_alloc_cast env ty path
     \<and> (\<forall>dims' ety dims. s = LVPath_ArrayCast dims' \<longrightarrow> type_at_path env ty path = Some (CoreTy_Array ety dims)
           \<longrightarrow> \<not> allocatable_dims dims)"
  (is "?L \<longleftrightarrow> ?A \<and> ?B")
proof
  assume L: ?L
  have A: ?A
    unfolding no_alloc_cast_def
  proof (intro allI impI)
    fix pre dims' post ety dims
    assume e: "path = pre @ LVPath_ArrayCast dims' # post"
      and t: "type_at_path env ty pre = Some (CoreTy_Array ety dims)"
    have e': "path @ [s] = pre @ LVPath_ArrayCast dims' # (post @ [s])" unfolding e by simp
    show "\<not> allocatable_dims dims" by (rule L[unfolded no_alloc_cast_def, rule_format, OF e' t])
  qed
  have B: ?B
  proof (intro allI impI)
    fix dims' ety dims
    assume s: "s = LVPath_ArrayCast dims'" and t: "type_at_path env ty path = Some (CoreTy_Array ety dims)"
    have e': "path @ [s] = path @ LVPath_ArrayCast dims' # []" unfolding s by simp
    show "\<not> allocatable_dims dims" by (rule L[unfolded no_alloc_cast_def, rule_format, OF e' t])
  qed
  from A B show "?A \<and> ?B" ..
next
  assume AB: "?A \<and> ?B"
  show ?L
    unfolding no_alloc_cast_def
  proof (intro allI impI)
    fix pre dims' post ety dims
    assume e: "path @ [s] = pre @ LVPath_ArrayCast dims' # post"
      and t: "type_at_path env ty pre = Some (CoreTy_Array ety dims)"
    show "\<not> allocatable_dims dims"
    proof (cases post rule: rev_cases)
      case Nil
      with e have "path = pre" and "s = LVPath_ArrayCast dims'" by simp_all
      with AB t show ?thesis by blast
    next
      case (snoc post' x)
      with e have "path = pre @ LVPath_ArrayCast dims' # post'" by simp
      with AB t show ?thesis unfolding no_alloc_cast_def by blast
    qed
  qed
qed

end
