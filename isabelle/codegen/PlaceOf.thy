theory PlaceOf
  imports StateRep "../minic/MiniCExec"
begin

(* ========================================================================== *)
(* The place of a path                                                        *)
(* (minic/DESIGN.md, sections 4 and 12.3)                                     *)
(* ========================================================================== *)

(* Stage 4's path_loc (RepValPath.thy) gives the location of an lvalue path
   inside the bytes of a cell, as an offset or as a pointer into the heap. It
   has no location for an array cast that changes the category of the array
   (fixed to descriptor, or descriptor to fixed), because the generated code
   does not compute one from the bytes of the cell: for a cast from a fixed
   type to a descriptor type it builds a descriptor in a temporary, and for
   a cast from a descriptor type to a fixed type it loads the data pointer
   (cast_place and build_desc, CodeGenTerm.thy).

   The simulation needs one notion that covers every path that a Core run
   can produce, because such casts occur in the middle of lvalues that are
   read, written and passed by reference: in `f(ref x)` with `x: i32[3]`
   and a parameter of type `i32[]`, the callee's reference has the path
   [LVPath_ArrayCast [CoreDim_Unknown]], and its pointer variable holds the
   address of a descriptor in the caller's frame.

   place_of G env enc mem ty q0 path q says that q is a place of the path,
   for a value of type ty whose bytes are at q0:

    - a step that path_step knows is taken as path_step takes it, from the
      bytes that are in memory at the place of the prefix;
    - a cast from a fixed type to a descriptor type is taken by ANY pointer
      at which the memory holds a descriptor of the array at the place of
      the prefix (view_desc). So place_of is a relation and not a function:
      the descriptor is a temporary, and two evaluations of the same lvalue
      build two of them;
    - a cast from a descriptor type to a fixed type is taken by the data
      pointer of the descriptor, or, if the fixed type has no elements (the
      data pointer is then null), by the place of the descriptor itself.

   The set G is a footprint: every pointer on the way, the first and the
   last included, is in a block of G. It is what makes the relation stable:
   place_of reads the memory only in blocks of G (place_of_agree).

   For a path without a cast that changes the category the place is
   loc_ptr of path_loc (place_of_path_loc), so path_update_sound applies to
   a write at it. *)


section \<open>Pointers in a footprint\<close>

definition ptr_in :: "nat set \<Rightarrow> MPtr \<Rightarrow> bool" where
  "ptr_in G p = (case p of MP_Null \<Rightarrow> False | MP_Addr b off \<Rightarrow> b \<in> G)"

lemma ptr_in_Addr [simp]: "ptr_in G (MP_Addr b off) = (b \<in> G)"
  by (simp add: ptr_in_def)

lemma ptr_in_Null [simp]: "\<not> ptr_in G MP_Null"
  by (simp add: ptr_in_def)

lemma ptr_in_mono: "ptr_in G p \<Longrightarrow> G \<subseteq> G' \<Longrightarrow> ptr_in G' p"
  by (cases p) auto

lemma ptr_in_off [simp]: "ptr_in G (ptr_off p off) = ptr_in G p"
  by (cases p) simp_all

lemma ptr_in_AddrE: "ptr_in G p \<Longrightarrow> (\<And>b off. p = MP_Addr b off \<Longrightarrow> b \<in> G \<Longrightarrow> thesis) \<Longrightarrow> thesis"
  by (cases p) auto


section \<open>One step\<close>

(* The memory holds at q a descriptor, with n dimensions, of the fixed array
   with dimensions dimsF whose bytes are at q1: the data pointer is q1, or
   null if the array has no elements (the descriptor clause of rep_val), and
   the sizes are the fixed dimensions. The three bounds are those of the
   descriptor clause of rep_val; the generator's build_desc has them from
   the size check of the fixed type. *)
definition view_desc :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreDimension list \<Rightarrow> nat
                         \<Rightarrow> MPtr \<Rightarrow> MPtr \<Rightarrow> bool" where
  "view_desc env enc mem elemTy dimsF n q1 q \<longleftrightarrow>
     (\<exists>bs. mem_read mem q (desc_size (enc_ptr_size enc) n) = Some bs
         \<and> take (enc_ptr_size enc) bs = encode_ptr enc (if dims_count dimsF = 0 then MP_Null else q1)
         \<and> desc_dims_ok enc (dims_sizes dimsF) bs
         \<and> sizes_valid (dims_sizes dimsF) \<and> dims_count dimsF < u64_max
         \<and> gsz env enc elemTy * dims_count dimsF < u64_max)"

(* One step of a path, from the place q1 of a value of type ty to a place q
   of the component. *)
definition step_place :: "nat set \<Rightarrow> CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> LValuePath
                          \<Rightarrow> MPtr \<Rightarrow> bool" where
  "step_place G env enc mem ty q1 s q \<longleftrightarrow>
     ptr_in G q1 \<and> ptr_in G q
     \<and> (case (ty, s) of
          (CoreTy_Array elemTy dims, LVPath_ArrayCast dims') \<Rightarrow>
            if dims_all_fixed dims' = dims_all_fixed dims then q = q1
            else if dims_all_fixed dims then view_desc env enc mem elemTy dims (length dims') q1 q
            else if dims_count dims' = 0 then q = q1
            else (\<exists>bs. mem_read mem q1 (desc_size (enc_ptr_size enc) (length dims)) = Some bs
                     \<and> take (enc_ptr_size enc) bs = encode_ptr enc q)
        | _ \<Rightarrow> (\<exists>bs1 ty' bs' l. mem_read mem q1 (gsz env enc ty) = Some bs1
                 \<and> path_step env enc mem ty bs1 s = Some (ty', bs', l) \<and> q = loc_ptr q1 l))"


(* The two forms of step_place: an array cast, and every other step (which
   is taken as path_step takes it). *)
lemma step_place_cast:
  "step_place G env enc mem (CoreTy_Array elemTy dims) q1 (LVPath_ArrayCast dims') q \<longleftrightarrow>
     ptr_in G q1 \<and> ptr_in G q
     \<and> (if dims_all_fixed dims' = dims_all_fixed dims then q = q1
        else if dims_all_fixed dims then view_desc env enc mem elemTy dims (length dims') q1 q
        else if dims_count dims' = 0 then q = q1
        else (\<exists>bs. mem_read mem q1 (desc_size (enc_ptr_size enc) (length dims)) = Some bs
                 \<and> take (enc_ptr_size enc) bs = encode_ptr enc q))"
  by (simp add: step_place_def)

lemma step_place_other:
  assumes "\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims')"
  shows "step_place G env enc mem ty q1 s q \<longleftrightarrow>
     ptr_in G q1 \<and> ptr_in G q
     \<and> (\<exists>bs1 ty' bs' l. mem_read mem q1 (gsz env enc ty) = Some bs1
                 \<and> path_step env enc mem ty bs1 s = Some (ty', bs', l) \<and> q = loc_ptr q1 l)"
  using assms by (cases ty; cases s) (simp_all add: step_place_def)

lemma step_place_ptr_in:
  "step_place G env enc mem ty q1 s q \<Longrightarrow> ptr_in G q1 \<and> ptr_in G q"
  unfolding step_place_def by blast

lemma step_place_mono:
  "step_place G env enc mem ty q1 s q \<Longrightarrow> G \<subseteq> G' \<Longrightarrow> step_place G' env enc mem ty q1 s q"
  unfolding step_place_def using ptr_in_mono[of G q1 G'] ptr_in_mono[of G q G'] by blast


section \<open>Paths\<close>

fun place_of :: "nat set \<Rightarrow> CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> LValuePath list
                 \<Rightarrow> MPtr \<Rightarrow> bool" where
  "place_of G env enc mem ty q0 [] q = (q = q0)"
| "place_of G env enc mem ty q0 (s # rest) q =
     (\<exists>q1 ty1. step_place G env enc mem ty q0 s q1 \<and> type_at_path env ty [s] = Some ty1
              \<and> place_of G env enc mem ty1 q1 rest q)"


section \<open>Types along a path\<close>

lemma type_at_path_Cons1:
  "type_at_path env ty (s # rest)
   = (case type_at_path env ty [s] of None \<Rightarrow> None | Some ty1 \<Rightarrow> type_at_path env ty1 rest)"
  by (cases ty; cases s) (auto split: option.splits)

(* The form of type_at_path_Cons1 that rewrites (the equation itself loops
   for rest = []). *)
lemma type_at_path_Cons1_Some:
  "type_at_path env ty [s] = Some ty1 \<Longrightarrow> type_at_path env ty (s # rest) = type_at_path env ty1 rest"
  by (simp add: type_at_path_Cons1[of env ty s rest])

lemma type_at_path_append:
  "type_at_path env ty (p1 @ p2)
   = (case type_at_path env ty p1 of None \<Rightarrow> None | Some ty1 \<Rightarrow> type_at_path env ty1 p2)"
proof (induction p1 arbitrary: ty)
  case Nil
  show ?case by simp
next
  case (Cons s p1)
  show ?case
  proof (cases "type_at_path env ty [s]")
    case None
    thus ?thesis
      by (simp add: type_at_path_Cons1[of env ty s "p1 @ p2"] type_at_path_Cons1[of env ty s p1])
  next
    case (Some ty1)
    show ?thesis unfolding append_Cons type_at_path_Cons1_Some[OF Some] by (rule Cons.IH)
  qed
qed

lemma place_of_type:
  "place_of G env enc mem ty q0 path q \<Longrightarrow> \<exists>ty'. type_at_path env ty path = Some ty'"
proof (induction path arbitrary: ty q0)
  case Nil
  show ?case by simp
next
  case (Cons s rest)
  from Cons.prems obtain q1 ty1 where t1: "type_at_path env ty [s] = Some ty1"
    and po: "place_of G env enc mem ty1 q1 rest q" by auto
  from Cons.IH[OF po] obtain ty' where "type_at_path env ty1 rest = Some ty'" by blast
  thus ?case unfolding type_at_path_Cons1_Some[OF t1] by blast
qed


section \<open>Structure\<close>

(* The path of an lvalue grows at its end (interp_lvalue appends a step for
   every projection and cast), and so does the address that lower_addr
   computes. *)
lemma place_of_snoc:
  "place_of G env enc mem ty q0 (path @ [s]) q \<longleftrightarrow>
   (\<exists>q1 ty1 ty2. place_of G env enc mem ty q0 path q1 \<and> type_at_path env ty path = Some ty1
                \<and> step_place G env enc mem ty1 q1 s q \<and> type_at_path env ty1 [s] = Some ty2)"
proof (induction path arbitrary: ty q0)
  case Nil
  show ?case by auto
next
  case (Cons a path)
  show ?case (is "?L = ?R")
  proof
    assume ?L
    then obtain qa tya where sa: "step_place G env enc mem ty q0 a qa"
      and ta: "type_at_path env ty [a] = Some tya"
      and po: "place_of G env enc mem tya qa (path @ [s]) q" by auto
    from po[unfolded Cons.IH] obtain q1 ty1 ty2 where
      p1: "place_of G env enc mem tya qa path q1" and t1: "type_at_path env tya path = Some ty1"
      and sp: "step_place G env enc mem ty1 q1 s q" and t2: "type_at_path env ty1 [s] = Some ty2"
      by blast
    have "place_of G env enc mem ty q0 (a # path) q1" using sa ta p1 by auto
    moreover have "type_at_path env ty (a # path) = Some ty1"
      unfolding type_at_path_Cons1_Some[OF ta] by (rule t1)
    ultimately show ?R using sp t2 by blast
  next
    assume ?R
    then obtain q1 ty1 ty2 where p: "place_of G env enc mem ty q0 (a # path) q1"
      and t: "type_at_path env ty (a # path) = Some ty1"
      and sp: "step_place G env enc mem ty1 q1 s q" and t2: "type_at_path env ty1 [s] = Some ty2"
      by blast
    from p obtain qa tya where sa: "step_place G env enc mem ty q0 a qa"
      and ta: "type_at_path env ty [a] = Some tya"
      and po: "place_of G env enc mem tya qa path q1" by auto
    have t1: "type_at_path env tya path = Some ty1"
      using t[unfolded type_at_path_Cons1_Some[OF ta]] .
    have "place_of G env enc mem tya qa (path @ [s]) q"
      unfolding Cons.IH using po t1 sp t2 by blast
    thus ?L using sa ta by auto
  qed
qed

lemma place_of_mono:
  "place_of G env enc mem ty q0 path q \<Longrightarrow> G \<subseteq> G' \<Longrightarrow> place_of G' env enc mem ty q0 path q"
proof (induction path arbitrary: ty q0)
  case Nil
  thus ?case by simp
next
  case (Cons s rest)
  from Cons.prems(1) obtain q1 ty1 where sp: "step_place G env enc mem ty q0 s q1"
    and t1: "type_at_path env ty [s] = Some ty1"
    and po: "place_of G env enc mem ty1 q1 rest q" by auto
  from step_place_mono[OF sp Cons.prems(2)] t1 Cons.IH[OF po Cons.prems(2)] show ?case by auto
qed

(* The last pointer is in the footprint (for the empty path it is q0, about
   which place_of says nothing). *)
lemma place_of_ptr_in:
  "place_of G env enc mem ty q0 path q \<Longrightarrow> path \<noteq> [] \<Longrightarrow> ptr_in G q \<and> ptr_in G q0"
proof (induction path arbitrary: ty q0)
  case Nil
  thus ?case by simp
next
  case (Cons s rest)
  from Cons.prems(1) obtain q1 ty1 where sp: "step_place G env enc mem ty q0 s q1"
    and po: "place_of G env enc mem ty1 q1 rest q" by auto
  from step_place_ptr_in[OF sp] have in0: "ptr_in G q0" and in1: "ptr_in G q1" by blast+
  show ?case
  proof (cases "rest = []")
    case True
    with po in0 in1 show ?thesis by simp
  next
    case False
    from Cons.IH[OF po False] in0 show ?thesis by blast
  qed
qed


section \<open>The frame\<close>

lemma mem_read_agree_in:
  assumes "mem_agree G mem mem'" and "ptr_in G q"
  shows "mem_read mem' q n = mem_read mem q n"
proof (cases q)
  case MP_Null
  thus ?thesis by (simp add: mem_read_def)
next
  case (MP_Addr b off)
  with assms(2) have "b \<in> G" by simp
  thus ?thesis unfolding MP_Addr by (rule mem_read_agree[OF assms(1)])
qed

lemma view_desc_agree:
  assumes "mem_agree G mem mem'" and "ptr_in G q"
  shows "view_desc env enc mem' elemTy dimsF n q1 q = view_desc env enc mem elemTy dimsF n q1 q"
  by (simp only: view_desc_def mem_read_agree_in[OF assms])

(* path_step reads the memory only for the element of a descriptor, at the
   location it returns. *)
lemma path_step_agree:
  assumes "mem_agree G mem mem'" and "path_step env enc mem ty bs s = Some (ty1, bs1, l)"
    and "\<And>p. l = PL_Mem p \<Longrightarrow> ptr_in G p"
  shows "path_step env enc mem' ty bs s = Some (ty1, bs1, l)"
proof (cases "\<exists>elemTy dims idx. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayProj idx \<and> \<not> dims_all_fixed dims")
  case False
  hence "path_step env enc mem' ty bs s = path_step env enc mem ty bs s"
    by (cases ty; cases s) simp_all
  with assms(2) show ?thesis by simp
next
  case True
  then obtain elemTy dims idx where ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayProj idx"
    and nf: "\<not> dims_all_fixed dims" by blast
  let ?esz = "gsz env enc elemTy"
  note ps = assms(2)[unfolded ty s]
  obtain p where dp: "desc_ptr enc bs = Some p"
    using ps nf by (cases "desc_ptr enc bs") simp_all
  obtain sizes where ds: "desc_sizes enc (length dims) bs = Some sizes"
    using ps nf dp by (cases "desc_sizes enc (length dims) bs") simp_all
  have inb: "index_in_bounds sizes idx"
    using ps nf dp ds by (simp split: if_splits)
  obtain bsx where rdx: "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz = Some bsx"
    using ps nf dp ds inb by (cases "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz") simp_all
  from ps nf dp ds inb rdx have ty1: "ty1 = elemTy" and bsx: "bsx = bs1"
    and l: "l = PL_Mem (ptr_off p (elem_offset ?esz sizes idx))" by auto
  note rd = rdx[unfolded bsx]
  have "ptr_in G (ptr_off p (elem_offset ?esz sizes idx))" by (rule assms(3)[OF l])
  from mem_read_agree_in[OF assms(1) this] rd
  have "mem_read mem' (ptr_off p (elem_offset ?esz sizes idx)) ?esz = Some bs1" by simp
  thus ?thesis unfolding ty s ty1 l using nf dp ds inb by simp
qed

(* place_of reads the memory only in the blocks of its footprint. *)
lemma step_place_agree:
  assumes "mem_agree G mem mem'" and "step_place G env enc mem ty q1 s q"
  shows "step_place G env enc mem' ty q1 s q"
proof (cases "\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'")
  case True
  then obtain elemTy dims dims' where ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayCast dims'"
    by blast
  from step_place_ptr_in[OF assms(2)] have in1: "ptr_in G q1" and in2: "ptr_in G q" by blast+
  show ?thesis using assms(2)[unfolded ty s step_place_cast] unfolding ty s step_place_cast
    by (simp add: view_desc_agree[OF assms(1) in2] mem_read_agree_in[OF assms(1) in1])
next
  case False
  from step_place_ptr_in[OF assms(2)] have in1: "ptr_in G q1" and in2: "ptr_in G q" by blast+
  from assms(2)[unfolded step_place_other[OF False]] obtain bs1 ty' bs' l where
    rd: "mem_read mem q1 (gsz env enc ty) = Some bs1"
    and st: "path_step env enc mem ty bs1 s = Some (ty', bs', l)" and q: "q = loc_ptr q1 l" by blast
  have st': "path_step env enc mem' ty bs1 s = Some (ty', bs', l)"
    by (rule path_step_agree[OF assms(1) st]) (use in2 q in simp)
  have rd': "mem_read mem' q1 (gsz env enc ty) = Some bs1"
    using rd mem_read_agree_in[OF assms(1) in1] by simp
  show ?thesis unfolding step_place_other[OF False] using in1 in2 q st' rd' by blast
qed

lemma place_of_agree:
  assumes "mem_agree G mem mem'" and "place_of G env enc mem ty q0 path q"
  shows "place_of G env enc mem' ty q0 path q"
  using assms(2)
proof (induction path arbitrary: ty q0)
  case Nil
  thus ?case by simp
next
  case (Cons s rest)
  from Cons.prems obtain q1 ty1 where sp: "step_place G env enc mem ty q0 s q1"
    and t1: "type_at_path env ty [s] = Some ty1"
    and po: "place_of G env enc mem ty1 q1 rest q" by auto
  from step_place_agree[OF assms(1) sp] t1 Cons.IH[OF po] show ?case by auto
qed


section \<open>Soundness: the bytes at a place represent the value at the path\<close>

(* The snoc form of get_value_at_path_Cons. *)
lemma get_value_at_path_snoc:
  "get_value_at_path v (path @ [s]) = Inr v' \<longleftrightarrow>
   (\<exists>v1. get_value_at_path v path = Inr v1 \<and> step_get v1 s = Some v')"
proof (induction path arbitrary: v)
  case Nil
  show ?case using get_value_at_path_Cons[of v s "[]" v'] by simp
next
  case (Cons a path)
  show ?case unfolding append_Cons get_value_at_path_Cons Cons.IH by blast
qed

(* The two clauses of rep_val for an array, as introduction rules. *)
lemma rep_val_FixedArray_I:
  assumes "dims_all_fixed dims" and "sizes_match_dims sizes dims"
    and "fmdom elems = fset_of_list (all_indices sizes)"
    and "length bs = gsz env enc elemTy * sizes_count sizes"
    and "\<And>idx v. fmlookup elems idx = Some v \<Longrightarrow>
           rep_val env enc hmap mem elemTy v (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) bs)"
  shows "rep_val env enc hmap mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
  using assms by simp

lemma rep_val_Desc_I:
  assumes "\<not> dims_all_fixed dims" and "sizes_match_dims sizes dims"
    and "fmdom elems = fset_of_list (all_indices sizes)"
    and "sizes_valid sizes" and "sizes_count sizes < u64_max"
    and "gsz env enc elemTy * sizes_count sizes < u64_max"
    and "length bs = desc_size (enc_ptr_size enc) (length dims)"
    and "desc_dims_ok enc sizes bs"
    and "take (enc_ptr_size enc) bs = encode_ptr enc p"
    and "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
    and "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                                      (gsz env enc elemTy * sizes_count sizes) data
                              \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                                   rep_val env enc hmap mem elemTy v
                                     (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) data))"
  shows "rep_val env enc hmap mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
proof (cases "sizes_count sizes = 0")
  case z: True
  from assms(10)[OF z] assms(1-9) z show ?thesis
    unfolding rep_val.simps CoreType.case by simp
next
  case nz: False
  from assms(11)[OF nz] obtain data where
    "data_region_ok mem (allocatable_dims dims) p (gsz env enc elemTy * sizes_count sizes) data"
    and "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
           rep_val env enc hmap mem elemTy v
             (slice (elem_offset (gsz env enc elemTy) sizes idx) (gsz env enc elemTy) data)"
    by blast
  with assms(1-9) nz show ?thesis
    unfolding rep_val.simps CoreType.case by simp blast
qed

(* A fixed type has no allocatable dimension. *)
lemma dims_all_fixed_not_allocatable: "dims_all_fixed dims \<Longrightarrow> \<not> allocatable_dims dims"
  by (induction dims) (auto simp: dims_all_fixed_def allocatable_dims_def)

(* An array with no elements has no element values. *)
lemma no_elems_of_count_0:
  assumes "fmdom elems = fset_of_list (all_indices sizes)" and "sizes_count sizes = 0"
  shows "fmlookup elems idx = None"
proof (rule ccontr)
  assume "fmlookup elems idx \<noteq> None"
  then obtain v where "fmlookup elems idx = Some v" by auto
  hence "idx |\<in>| fmdom elems" by (rule fmdomI)
  hence "idx \<in> set (all_indices sizes)" unfolding assms(1) by (simp add: fset_of_list_elem)
  hence "index_in_bounds sizes idx" by (simp add: in_all_indices_iff)
  from RepValPath.index_in_bounds_count_pos[OF this] assms(2) show False by simp
qed

(* The bytes of the component of a path_step are in memory at its location. *)
lemma path_step_read:
  assumes "valid_encoding enc" and "rep_val env enc hmap mem ty v bs"
    and "mem_read mem q0 (gsz env enc ty) = Some bs"
    and "path_step env enc mem ty bs s = Some (ty1, bs1, l1)" and "step_get v s = Some v1"
  shows "mem_read mem (loc_ptr q0 l1) (gsz env enc ty1) = Some bs1"
proof (cases l1)
  case (PL_Here off)
  from path_step_Here[OF assms(1,2) assms(4)[unfolded PL_Here] assms(5)]
  have b: "bs1 = slice off (gsz env enc ty1) bs" and i: "off + gsz env enc ty1 \<le> length bs" by auto
  have len: "length bs = gsz env enc ty" by (rule rep_val_length[OF assms(1,2)])
  show ?thesis unfolding PL_Here b loc_ptr.simps
    by (rule mem_read_sub[OF assms(3)]) (use i len in simp)
next
  case (PL_Mem p)
  show ?thesis unfolding PL_Mem loc_ptr.simps
    by (rule path_step_Mem_read[OF assms(4)[unfolded PL_Mem]])
qed

(* A cast that keeps the category: the same bytes at the same place. *)
lemma step_place_sound_cast_same:
  assumes enc: "valid_encoding enc"
    and rep: "rep_val env enc hmap mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and match: "sizes_match_dims sizes dims'"
    and cat: "dims_all_fixed dims' = dims_all_fixed dims"
    and alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
  shows "rep_val env enc hmap mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs
         \<and> gsz env enc (CoreTy_Array elemTy dims') = gsz env enc (CoreTy_Array elemTy dims)
         \<and> reach_blocks env enc mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs
           = reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
proof (intro conjI)
  show rep': "rep_val env enc hmap mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs"
    by (rule rep_val_Array_weaken[OF rep match cat alloc])
  show "gsz env enc (CoreTy_Array elemTy dims') = gsz env enc (CoreTy_Array elemTy dims)"
    by (rule trans[OF rep_val_length[OF enc rep', symmetric] rep_val_length[OF enc rep]])
  show "reach_blocks env enc mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs
        = reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    using cat by simp
qed

(* A cast from a fixed type to a descriptor type: the descriptor of the view
   represents the array, with the array's own bytes as its data. The data
   are not owned (a fixed type has no allocatable dimension, so neither has
   the type of the cast), and the block they are in is in the footprint. *)
lemma step_place_sound_cast_view:
  assumes enc: "valid_encoding enc"
    and rep: "rep_val env enc hmap mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and rd: "mem_read mem q1 (gsz env enc (CoreTy_Array elemTy dims)) = Some bs"
    and fx: "dims_all_fixed dims" and nfx: "\<not> dims_all_fixed dims'"
    and match: "sizes_match_dims sizes dims'"
    and alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
    and view: "view_desc env enc mem elemTy dims (length dims') q1 q"
    and in1: "ptr_in G q1"
  shows "\<exists>bs'. mem_read mem q (gsz env enc (CoreTy_Array elemTy dims')) = Some bs'
           \<and> rep_val env enc hmap mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs'
           \<and> reach_blocks env enc mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs'
             \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs \<union> G"
proof -
  let ?esz = "gsz env enc elemTy" and ?P = "enc_ptr_size enc"
  note E = rep_val_FixedArray_E[OF rep fx]
  have cnt: "sizes_count sizes = dims_count dims" unfolding E(1) by simp
  define p where "p = (if dims_count dims = 0 then MP_Null else q1)"
  from view[unfolded view_desc_def] obtain bsd where
    rdd: "mem_read mem q (desc_size ?P (length dims')) = Some bsd"
    and tk: "take ?P bsd = encode_ptr enc p"
    and dok: "desc_dims_ok enc (dims_sizes dims) bsd"
    and sv: "sizes_valid (dims_sizes dims)" and c1: "dims_count dims < u64_max"
    and c2: "?esz * dims_count dims < u64_max"
    unfolding p_def by blast
  have sv': "sizes_valid sizes" unfolding E(1) by (rule sv)
  have dok': "desc_dims_ok enc sizes bsd" unfolding E(1) by (rule dok)
  have c1': "sizes_count sizes < u64_max" unfolding cnt by (rule c1)
  have c2': "?esz * sizes_count sizes < u64_max" unfolding cnt by (rule c2)
  have rd': "mem_read mem q1 (?esz * sizes_count sizes) = Some bs" using rd fx cnt by simp
  have len: "length bsd = desc_size ?P (length dims')" by (rule mem_read_length[OF rdd])
  have nal: "\<not> allocatable_dims dims'" using alloc dims_all_fixed_not_allocatable[OF fx] by blast
  have rep': "rep_val env enc hmap mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bsd"
  proof (rule rep_val_Desc_I[OF nfx match E(2) sv' c1' c2' len dok' tk])
    assume "sizes_count sizes = 0"
    thus "p = MP_Null" unfolding p_def using cnt by simp
  next
    assume nz: "sizes_count sizes \<noteq> 0"
    hence pq: "p = q1" unfolding p_def using cnt by simp
    have "data_region_ok mem (allocatable_dims dims') p (?esz * sizes_count sizes) bs"
      unfolding pq using rd' nal by (simp add: data_region_ok_def)
    moreover have "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
        rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz bs)"
      using E(4) by blast
    ultimately show "\<exists>data. data_region_ok mem (allocatable_dims dims') p (?esz * sizes_count sizes) data
        \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
             rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
      by blast
  qed
  have gs: "gsz env enc (CoreTy_Array elemTy dims') = desc_size ?P (length dims')" using nfx by simp
  have reach: "reach_blocks env enc mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bsd
               \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs \<union> G"
  proof (cases "dims_count dims = 0")
    case True
    hence pn: "p = MP_Null" by (simp add: p_def)
    have "decode_ptr enc (take ?P bsd) = Some MP_Null"
      unfolding tk pn by (rule decode_ptr_encode_ptr[OF enc])
    thus ?thesis using nfx by simp
  next
    case False
    hence pq: "p = q1" by (simp add: p_def)
    from in1 obtain b off where q1: "q1 = MP_Addr b off" and bG: "b \<in> G" by (rule ptr_in_AddrE)
    have dp: "decode_ptr enc (take ?P bsd) = Some (MP_Addr b off)"
      unfolding tk pq q1 by (rule decode_ptr_encode_ptr[OF enc])
    show ?thesis using nfx fx dp rd'[unfolded q1] bG by auto
  qed
  from rdd rep' reach show ?thesis unfolding gs by blast
qed

(* A cast from a descriptor type to a fixed type: the data region of the
   descriptor represents the array; with no elements, so do zero bytes at
   any readable address. *)
lemma step_place_sound_cast_data:
  assumes enc: "valid_encoding enc"
    and rep: "rep_val env enc hmap mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
    and rd: "mem_read mem q1 (gsz env enc (CoreTy_Array elemTy dims)) = Some bs"
    and nfx: "\<not> dims_all_fixed dims" and fx: "dims_all_fixed dims'"
    and match: "sizes_match_dims sizes dims'"
    and place: "if dims_count dims' = 0 then q = q1
                else (\<exists>bsd. mem_read mem q1 (desc_size (enc_ptr_size enc) (length dims)) = Some bsd
                         \<and> take (enc_ptr_size enc) bsd = encode_ptr enc q)"
  shows "\<exists>bs'. mem_read mem q (gsz env enc (CoreTy_Array elemTy dims')) = Some bs'
           \<and> rep_val env enc hmap mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs'
           \<and> reach_blocks env enc mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) bs'
             \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
proof -
  let ?esz = "gsz env enc elemTy" and ?P = "enc_ptr_size enc"
  have sz: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF match fx])
  have cnt: "sizes_count sizes = dims_count dims'" unfolding sz by simp
  have gs': "gsz env enc (CoreTy_Array elemTy dims') = ?esz * sizes_count sizes" using fx cnt by simp
  have gs: "gsz env enc (CoreTy_Array elemTy dims) = desc_size ?P (length dims)" using nfx by simp
  from rep_val_Desc_E[OF rep nfx] obtain p where
    D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
       "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
       "length bs = desc_size ?P (length dims)" "desc_dims_ok enc sizes bs"
       "take ?P bs = encode_ptr enc p"
    and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
    and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                       (?esz * sizes_count sizes) data
                       \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                            rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
    by blast
  show ?thesis
  proof (cases "sizes_count sizes = 0")
    case True
    have q: "q = q1" using place True cnt by simp
    have rd0: "mem_read mem q (gsz env enc (CoreTy_Array elemTy dims')) = Some []"
      unfolding q gs' True using mem_read_sub[OF rd, of 0 0] by (simp add: slice_def)
    have noel: "\<And>idx. fmlookup elems idx = None" by (rule no_elems_of_count_0[OF D(2) True])
    have rep': "rep_val env enc hmap mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) []"
      by (rule rep_val_FixedArray_I[OF fx match D(2)]) (simp_all add: True noel)
    have "reach_blocks env enc mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) [] = {}"
      using fx noel by simp
    with rd0 rep' show ?thesis by blast
  next
    case nz: False
    from place nz cnt obtain bsd where
      rdd: "mem_read mem q1 (desc_size ?P (length dims)) = Some bsd"
      and tk: "take ?P bsd = encode_ptr enc q" by auto
    have bsd: "bsd = bs" using rdd rd unfolding gs by simp
    have "encode_ptr enc q = encode_ptr enc p" using tk D(8) unfolding bsd by simp
    hence pq: "p = q"
      using decode_ptr_encode_ptr[OF enc, of p] decode_ptr_encode_ptr[OF enc, of q] by simp
    from nonempty[OF nz] obtain data where
      reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data"
      and el: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                 rep_val env enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
      by blast
    have rdq: "mem_read mem q (?esz * sizes_count sizes) = Some data"
      using reg unfolding pq by (simp add: data_region_ok_def)
    have rep': "rep_val env enc hmap mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) data"
      by (rule rep_val_FixedArray_I[OF fx match D(2) mem_read_length[OF rdq]]) (use el in blast)
    from rdq obtain b off where qa: "q = MP_Addr b off" by (cases q) (auto simp: mem_read_def)
    have dp: "decode_ptr enc (take ?P bs) = Some (MP_Addr b off)"
      unfolding D(8) pq qa by (rule decode_ptr_encode_ptr[OF enc])
    have reach: "reach_blocks env enc mem (CoreTy_Array elemTy dims') (CV_Array al' sizes elems) data
                 \<subseteq> reach_blocks env enc mem (CoreTy_Array elemTy dims) (CV_Array al sizes elems) bs"
      using fx nfx dp rdq[unfolded qa] by auto
    from rdq rep' reach show ?thesis unfolding gs' by blast
  qed
qed

(* One step. The blocks that the component reaches are among those of the
   whole value, except that the view of a fixed array (a cast to a
   descriptor type) reaches the block of the array itself, which is in the
   footprint. *)
lemma step_place_sound:
  assumes "valid_encoding enc"
    and "rep_val env enc hmap mem ty v bs" and "mem_read mem q1 (gsz env enc ty) = Some bs"
    and "step_place G env enc mem ty q1 s q" and "type_at_path env ty [s] = Some ty'"
    and "step_get v s = Some v'"
  shows "\<exists>bs'. mem_read mem q (gsz env enc ty') = Some bs' \<and> rep_val env enc hmap mem ty' v' bs'
               \<and> reach_blocks env enc mem ty' v' bs' \<subseteq> reach_blocks env enc mem ty v bs \<union> G"
proof (cases "\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'")
  case True
  then obtain elemTy dims dims' where ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayCast dims'"
    by blast
  from assms(6)[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems"
    by (cases v) auto
  from assms(6)[unfolded s v] have match: "sizes_match_dims sizes dims'"
    and v': "v' = CV_Array (allocatable_dims dims') sizes elems"
    by (auto split: if_splits)
  from assms(5)[unfolded ty s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
    and ty': "ty' = CoreTy_Array elemTy dims'"
    by (auto split: if_splits)
  note sp = assms(4)[unfolded ty s step_place_cast]
  from sp have in1: "ptr_in G q1" by blast
  note rep = assms(2)[unfolded ty v] and rd = assms(3)[unfolded ty]
  show ?thesis
  proof (cases "dims_all_fixed dims' = dims_all_fixed dims")
    case same: True
    with sp have q: "q = q1" by simp
    note S = step_place_sound_cast_same[OF assms(1) rep match same alloc, of "allocatable_dims dims'"]
    have "mem_read mem q (gsz env enc ty') = Some bs"
      unfolding q ty' conjunct1[OF conjunct2[OF S]] by (rule rd)
    moreover have "rep_val env enc hmap mem ty' v' bs" unfolding ty' v' by (rule conjunct1[OF S])
    moreover have "reach_blocks env enc mem ty' v' bs = reach_blocks env enc mem ty v bs"
      unfolding ty' v' ty v by (rule conjunct2[OF conjunct2[OF S]])
    ultimately show ?thesis by blast
  next
    case diff: False
    show ?thesis
    proof (cases "dims_all_fixed dims")
      case fx: True
      have nfx: "\<not> dims_all_fixed dims'" using diff fx by simp
      from sp diff fx have view: "view_desc env enc mem elemTy dims (length dims') q1 q" by simp
      from step_place_sound_cast_view[OF assms(1) rep rd fx nfx match alloc view in1, of "allocatable_dims dims'"]
      show ?thesis unfolding ty' v' ty v .
    next
      case nfx: False
      have fx: "dims_all_fixed dims'" using diff nfx by simp
      from sp diff nfx have place:
        "if dims_count dims' = 0 then q = q1
         else (\<exists>bsd. mem_read mem q1 (desc_size (enc_ptr_size enc) (length dims)) = Some bsd
                  \<and> take (enc_ptr_size enc) bsd = encode_ptr enc q)" by simp
      from step_place_sound_cast_data[OF assms(1) rep rd nfx fx match place, of "allocatable_dims dims'"]
      show ?thesis unfolding ty' v' ty v by blast
    qed
  qed
next
  case False
  from assms(4)[unfolded step_place_other[OF False]] obtain bs1 ty1 bs' l where
    rd1: "mem_read mem q1 (gsz env enc ty) = Some bs1"
    and st0: "path_step env enc mem ty bs1 s = Some (ty1, bs', l)" and q: "q = loc_ptr q1 l" by blast
  have bs1: "bs1 = bs" using rd1 assms(3) by simp
  note st = st0[unfolded bs1]
  have ty1: "ty1 = ty'" using path_step_type[OF st, of "[]"] assms(5) by simp
  note st' = st[unfolded ty1]
  have "mem_read mem q (gsz env enc ty') = Some bs'"
    unfolding q by (rule path_step_read[OF assms(1,2,3) st' assms(6)])
  moreover have "rep_val env enc hmap mem ty' v' bs'"
    by (rule path_step_rep[OF assms(1,2) st' assms(6)])
  moreover have "reach_blocks env enc mem ty' v' bs' \<subseteq> reach_blocks env enc mem ty v bs"
    by (rule path_step_reach[OF assms(1,2) st' assms(6)])
  ultimately show ?thesis by blast
qed

theorem place_of_sound:
  assumes "valid_encoding enc"
    and "rep_val env enc hmap mem ty v bs" and "mem_read mem q0 (gsz env enc ty) = Some bs"
    and "place_of G env enc mem ty q0 path q"
    and "get_value_at_path v path = Inr v'"
  shows "\<exists>ty' bs'. type_at_path env ty path = Some ty'
                   \<and> mem_read mem q (gsz env enc ty') = Some bs' \<and> rep_val env enc hmap mem ty' v' bs'
                   \<and> reach_blocks env enc mem ty' v' bs' \<subseteq> reach_blocks env enc mem ty v bs \<union> G"
  using assms(2-5)
proof (induction path arbitrary: ty q0 v bs)
  case Nil
  from Nil.prems(3,4) have e: "q = q0" "v' = v" by simp_all
  show ?case unfolding e using Nil.prems(1,2) by simp
next
  case (Cons s rest)
  from Cons.prems(3) obtain q1 ty1 where sp: "step_place G env enc mem ty q0 s q1"
    and t1: "type_at_path env ty [s] = Some ty1"
    and po: "place_of G env enc mem ty1 q1 rest q" by auto
  from Cons.prems(4) obtain v1 where sg: "step_get v s = Some v1"
    and g: "get_value_at_path v1 rest = Inr v'"
    by (auto simp: get_value_at_path_Cons)
  from step_place_sound[OF assms(1) Cons.prems(1,2) sp t1 sg] obtain bs1 where
    rd1: "mem_read mem q1 (gsz env enc ty1) = Some bs1" and rep1: "rep_val env enc hmap mem ty1 v1 bs1"
    and reach1: "reach_blocks env enc mem ty1 v1 bs1 \<subseteq> reach_blocks env enc mem ty v bs \<union> G"
    by blast
  from Cons.IH[OF rep1 rd1 po g] obtain ty' bs' where
    tp: "type_at_path env ty1 rest = Some ty'"
    and rd': "mem_read mem q (gsz env enc ty') = Some bs'" and rep': "rep_val env enc hmap mem ty' v' bs'"
    and reach': "reach_blocks env enc mem ty' v' bs' \<subseteq> reach_blocks env enc mem ty1 v1 bs1 \<union> G"
    by blast
  have "type_at_path env ty (s # rest) = Some ty'"
    unfolding type_at_path_Cons1_Some[OF t1] by (rule tp)
  moreover have "reach_blocks env enc mem ty' v' bs' \<subseteq> reach_blocks env enc mem ty v bs \<union> G"
    using reach' reach1 by blast
  ultimately show ?case using rd' rep' by blast
qed


section \<open>Agreement with path_loc\<close>

(* A step that path_step knows is taken by step_place as path_step takes
   it, and conversely. *)
lemma step_place_path_step:
  assumes "step_place G env enc mem ty q0 s q1" and "mem_read mem q0 (gsz env enc ty) = Some bs"
    and "path_step env enc mem ty bs s = Some (ty1, bs1, l1)"
  shows "q1 = loc_ptr q0 l1"
proof (cases "\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'")
  case True
  then obtain elemTy dims dims' where ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayCast dims'"
    by blast
  from assms(3)[unfolded ty s] have cat: "dims_all_fixed dims' = dims_all_fixed dims"
    and l1: "l1 = PL_Here 0" by (auto split: if_splits)
  from assms(1)[unfolded ty s step_place_cast] cat show ?thesis unfolding l1 by simp
next
  case False
  from assms(1)[unfolded step_place_other[OF False]] obtain bsa tya bsb l where
    rd: "mem_read mem q0 (gsz env enc ty) = Some bsa"
    and st: "path_step env enc mem ty bsa s = Some (tya, bsb, l)" and q: "q1 = loc_ptr q0 l" by blast
  from rd assms(2) have "bsa = bs" by simp
  with st assms(3) have "l = l1" by simp
  with q show ?thesis by simp
qed

lemma path_step_step_place:
  assumes "mem_read mem q0 (gsz env enc ty) = Some bs"
    and "path_step env enc mem ty bs s = Some (ty1, bs1, l1)"
    and "ptr_in G q0" and "ptr_in G (loc_ptr q0 l1)"
  shows "step_place G env enc mem ty q0 s (loc_ptr q0 l1)"
proof (cases "\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims'")
  case True
  then obtain elemTy dims dims' where ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayCast dims'"
    by blast
  from assms(2)[unfolded ty s] have cat: "dims_all_fixed dims' = dims_all_fixed dims"
    and l1: "l1 = PL_Here 0" by (auto split: if_splits)
  show ?thesis unfolding ty s step_place_cast l1 using assms(3) cat by simp
next
  case False
  show ?thesis unfolding step_place_other[OF False] using assms by blast
qed

(* Where stage 4's path_loc has a location, a place of the path is that
   location: such a path has no cast that changes the category, and then
   place_of is a function. So path_update_sound describes a write at the
   place. *)
theorem place_of_path_loc:
  assumes "valid_encoding enc"
    and "rep_val env enc hmap mem ty v bs" and "mem_read mem q0 (gsz env enc ty) = Some bs"
    and "place_of G env enc mem ty q0 path q"
    and "get_value_at_path v path = Inr v'"
    and "path_loc env enc mem ty bs path = Some (ty', bs', l)"
  shows "q = loc_ptr q0 l"
  using assms(2-6)
proof (induction path arbitrary: ty q0 v bs l)
  case Nil
  from Nil.prems(3,5) show ?case by auto
next
  case (Cons s rest)
  from Cons.prems(3) obtain q1 tya where sp: "step_place G env enc mem ty q0 s q1"
    and ta: "type_at_path env ty [s] = Some tya"
    and po: "place_of G env enc mem tya q1 rest q" by auto
  from Cons.prems(4) obtain v1 where sg: "step_get v s = Some v1"
    and g: "get_value_at_path v1 rest = Inr v'"
    by (auto simp: get_value_at_path_Cons)
  from path_loc_ConsD[OF Cons.prems(5)] obtain ty1 bs1 l1 l' where
    st: "path_step env enc mem ty bs s = Some (ty1, bs1, l1)"
    and pl: "path_loc env enc mem ty1 bs1 rest = Some (ty', bs', l')" and l: "l = loc_compose l1 l'"
    by blast
  have tya: "tya = ty1" using path_step_type[OF st, of "[]"] ta by simp
  have q1: "q1 = loc_ptr q0 l1" by (rule step_place_path_step[OF sp Cons.prems(2) st])
  have rep1: "rep_val env enc hmap mem ty1 v1 bs1"
    by (rule path_step_rep[OF assms(1) Cons.prems(1) st sg])
  have rd1: "mem_read mem q1 (gsz env enc ty1) = Some bs1"
    unfolding q1 by (rule path_step_read[OF assms(1) Cons.prems(1,2) st sg])
  from Cons.IH[OF rep1 rd1 po[unfolded tya] g pl] have "q = loc_ptr q1 l'" .
  thus ?case by (simp add: l q1 loc_ptr_compose)
qed

(* Conversely the location that path_loc gives is a place, in any footprint
   that has the block of the value and the blocks it reaches. *)
theorem path_loc_place_of:
  assumes "valid_encoding enc"
    and "rep_val env enc hmap mem ty v bs" and "mem_read mem q0 (gsz env enc ty) = Some bs"
    and "get_value_at_path v path = Inr v'"
    and "path_loc env enc mem ty bs path = Some (ty', bs', l)"
    and "ptr_in G q0" and "reach_blocks env enc mem ty v bs \<subseteq> G"
  shows "place_of G env enc mem ty q0 path (loc_ptr q0 l)"
  using assms(2-7)
proof (induction path arbitrary: ty q0 v bs l)
  case Nil
  from Nil.prems(4) show ?case by auto
next
  case (Cons s rest)
  from Cons.prems(3) obtain v1 where sg: "step_get v s = Some v1"
    and g: "get_value_at_path v1 rest = Inr v'"
    by (auto simp: get_value_at_path_Cons)
  from path_loc_ConsD[OF Cons.prems(4)] obtain ty1 bs1 l1 l' where
    st: "path_step env enc mem ty bs s = Some (ty1, bs1, l1)"
    and pl: "path_loc env enc mem ty1 bs1 rest = Some (ty', bs', l')" and l: "l = loc_compose l1 l'"
    by blast
  note rep1 = path_step_rep[OF assms(1) Cons.prems(1) st sg]
  note rd1 = path_step_read[OF assms(1) Cons.prems(1,2) st sg]
  have reach1: "reach_blocks env enc mem ty1 v1 bs1 \<subseteq> G"
    using path_step_reach[OF assms(1) Cons.prems(1) st sg] Cons.prems(6) by blast
  have in1: "ptr_in G (loc_ptr q0 l1)"
  proof (cases l1)
    case (PL_Here off)
    thus ?thesis using Cons.prems(5) by simp
  next
    case (PL_Mem p)
    from path_step_Mem_reach[OF assms(1) Cons.prems(1) st[unfolded PL_Mem] sg] Cons.prems(6)
    show ?thesis unfolding PL_Mem by auto
  qed
  have sp: "step_place G env enc mem ty q0 s (loc_ptr q0 l1)"
    by (rule path_step_step_place[OF Cons.prems(2) st Cons.prems(5) in1])
  have t1: "type_at_path env ty [s] = Some ty1" using path_step_type[OF st, of "[]"] by simp
  from Cons.IH[OF rep1 rd1 g pl in1 reach1]
  have "place_of G env enc mem ty1 (loc_ptr q0 l1) rest (loc_ptr (loc_ptr q0 l1) l')" .
  with sp t1 show ?case unfolding l loc_ptr_compose by auto
qed

end
