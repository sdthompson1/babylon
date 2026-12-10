theory SimCallWalk
  imports SimCallGeom PlaceWalk
begin

(* ========================================================================== *)
(* Stage 6c: a walk in a memory that has kept its descriptors                 *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* The place of a target of a callee has to be a place of the target's path
   in every memory that the callee's writes lead to. A walk reads little:

    - a step into a record, a variant or a fixed array is an offset. It
      needs the bytes of the value to be readable, in whatever state;
    - a step to an element of a descriptor, and a cast of a descriptor to a
      fixed type, read the descriptor: its bytes have to be the same, and
      the data it points to has to be readable;
    - a cast of a fixed array to a descriptor type goes to a descriptor that
      the generated code built, in a block of its own (place_ofT): the
      memory has to agree there.

   walk_kept says that this is all. Its hypotheses about the other memory
   are: it agrees on the blocks T of the view descriptors; the first place
   is readable; and every descriptor that the walk meets otherwise than by
   a cast (the first place, a field, an element) and reads later on is
   kept (desc_kept). Readability of everything else follows: a component
   is inside the bytes of its value, an element inside the data of its
   descriptor.

   A descriptor is read later on if the rest of the path has a step that
   is no cast, or a cast to a fixed type (reads_on). A path that ends in
   casts between descriptor types reads nothing more: the target of a ref
   parameter of type T[*] that is the whole of an allocatable array is the
   descriptor itself, which the callee may write. *)

definition reads_on :: "LValuePath list \<Rightarrow> bool" where
  "reads_on path \<longleftrightarrow>
     (\<exists>x \<in> set path. \<not> is_cast x \<or> (\<exists>dims'. x = LVPath_ArrayCast dims' \<and> dims_all_fixed dims'))"

lemma reads_on_Nil [simp]: "\<not> reads_on []"
  by (simp add: reads_on_def)

lemma reads_on_Cons:
  "reads_on (s # rest) \<longleftrightarrow>
     \<not> is_cast s \<or> (\<exists>dims'. s = LVPath_ArrayCast dims' \<and> dims_all_fixed dims') \<or> reads_on rest"
  by (auto simp: reads_on_def)

lemma path_step_Here_any:
  assumes "path_step env enc mem ty bs s = Some (ty1, bs1, PL_Here o1)" and "\<not> is_cast s"
  shows "\<exists>bs3'. path_step env enc mem3 ty bs3 s = Some (ty1, bs3', PL_Here o1)"
  using assms by (cases ty; cases s) (auto split: option.splits if_splits prod.splits)

context codegen_sim
begin

section \<open>A descriptor that is kept\<close>

(* The place q of the type ty, if ty is a descriptor type: the other memory
   has the same descriptor there, and the data that it points to can be
   read. (Nothing is said at a type that is no descriptor type.) *)
definition desc_kept :: "MMem \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> bool" where
  "desc_kept mem mem3 ty q \<longleftrightarrow>
     (\<forall>elemTy dims. ty = CoreTy_Array elemTy dims \<longrightarrow> \<not> dims_all_fixed dims \<longrightarrow>
        (\<exists>bs. mem_read mem q (gsz genv enc ty) = Some bs \<and> mem_read mem3 q (gsz genv enc ty) = Some bs
            \<and> (\<forall>p sizes. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                  desc_sizes enc (length dims) bs = Some sizes \<longrightarrow>
                  mem_read mem3 p (gsz genv enc elemTy * sizes_count sizes) \<noteq> None)))"

lemma desc_kept_fixed:
  "(\<And>elemTy dims. ty = CoreTy_Array elemTy dims \<Longrightarrow> dims_all_fixed dims) \<Longrightarrow> desc_kept mem mem3 ty q"
  unfolding desc_kept_def by blast

lemma desc_keptI:
  assumes "mem_read mem q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs"
    and "mem_read mem3 q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs"
    and "\<And>p sizes. desc_ptr enc bs = Some p \<Longrightarrow> p \<noteq> MP_Null \<Longrightarrow> desc_sizes enc (length dims) bs = Some sizes
           \<Longrightarrow> mem_read mem3 p (gsz genv enc elemTy * sizes_count sizes) \<noteq> None"
  shows "desc_kept mem mem3 (CoreTy_Array elemTy dims) q"
  unfolding desc_kept_def
proof (intro allI impI)
  fix e ds assume e: "CoreTy_Array elemTy dims = CoreTy_Array e ds"
  then have ee: "e = elemTy" "ds = dims" by simp_all
  show "\<exists>bs. mem_read mem q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs
          \<and> mem_read mem3 q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs
          \<and> (\<forall>p sizes. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                desc_sizes enc (length ds) bs = Some sizes \<longrightarrow>
                mem_read mem3 p (gsz genv enc e * sizes_count sizes) \<noteq> None)"
    unfolding ee using assms by blast
qed

lemma desc_keptD:
  assumes dk: "desc_kept mem mem3 (CoreTy_Array elemTy dims) q" and nf: "\<not> dims_all_fixed dims"
    and rd: "mem_read mem q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs"
  shows "mem_read mem3 q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs"
    and "\<And>p sizes. desc_ptr enc bs = Some p \<Longrightarrow> p \<noteq> MP_Null \<Longrightarrow> desc_sizes enc (length dims) bs = Some sizes
           \<Longrightarrow> mem_read mem3 p (gsz genv enc elemTy * sizes_count sizes) \<noteq> None"
proof -
  from dk[unfolded desc_kept_def, rule_format, OF refl nf] obtain bs' where
    a: "mem_read mem q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs'"
    and b: "mem_read mem3 q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs'"
    and c: "\<forall>p sizes. desc_ptr enc bs' = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                desc_sizes enc (length dims) bs' = Some sizes \<longrightarrow>
                mem_read mem3 p (gsz genv enc elemTy * sizes_count sizes) \<noteq> None"
    by blast
  from a rd have e: "bs' = bs" by simp
  show "mem_read mem3 q (gsz genv enc (CoreTy_Array elemTy dims)) = Some bs" using b e by simp
  show "mem_read mem3 p (gsz genv enc elemTy * sizes_count sizes) \<noteq> None"
    if "desc_ptr enc bs = Some p" and "p \<noteq> MP_Null" and "desc_sizes enc (length dims) bs = Some sizes" for p sizes
    using c[unfolded e, rule_format, OF that] .
qed


section \<open>One step\<close>

(* One step of a walk from a node, in the other memory: the step is taken
   in the same way, the new place can be read, and if the step is a cast
   and the rest of the path reads on, the new place is kept as a
   descriptor. (After a step that is no cast the new place is a field or an
   element: whether a descriptor there is kept is a hypothesis of
   walk_kept.) *)
lemma walk_kept_step:
  assumes ag: "mem_agree T mem mem3"
    and nd: "gnode mem ty q0 v bs"
    and sp: "step_place G genv enc mem ty q0 s q1" and vs: "view_step ty s \<longrightarrow> ptr_in T q1"
    and t1: "type_at_path genv ty [s] = Some ty1" and sg: "step_get v s = Some v1"
    and r0: "mem_read mem3 q0 (gsz genv enc ty) \<noteq> None"
    and d0: "reads_on (s # rest) \<longrightarrow> desc_kept mem mem3 ty q0"
  shows "step_place G genv enc mem3 ty q0 s q1"
    and "mem_read mem3 q1 (gsz genv enc ty1) \<noteq> None"
    and "is_cast s \<Longrightarrow> reads_on rest \<Longrightarrow> desc_kept mem mem3 ty1 q1"
proof -
  note rd = gnodeD(1)[OF nd] and rep = gnodeD(2)[OF nd] and own = gnodeD(3)[OF nd]
  from gnode_step[OF nd sp t1 sg] obtain bs1 where n1: "gnode mem ty1 q1 v1 bs1" by blast
  note rd1 = gnodeD(1)[OF n1]
  from step_place_ptr_in[OF sp] have in0: "ptr_in G q0" and in1: "ptr_in G q1" by blast+
  from r0 obtain bs3 where rd3: "mem_read mem3 q0 (gsz genv enc ty) = Some bs3" by blast
  have main: "step_place G genv enc mem3 ty q0 s q1 \<and> mem_read mem3 q1 (gsz genv enc ty1) \<noteq> None
              \<and> (is_cast s \<longrightarrow> reads_on rest \<longrightarrow> desc_kept mem mem3 ty1 q1)"
  proof (cases "is_cast s")
    case nc: False
    have F: "\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims')" using nc by auto
    from step_pathD[OF nd sp t1 sg nc rd1] obtain l where
      st: "path_step genv enc mem ty bs s = Some (ty1, bs1, l)" and q1: "q1 = loc_ptr q0 l" by blast
    show ?thesis
    proof (cases l)
      case (PL_Here o1)
      note H = here_step[OF nd st[unfolded PL_Here] sg nc]
      from path_step_Here_any[OF st[unfolded PL_Here] nc, of mem3 bs3] obtain bs3' where
        st3: "path_step genv enc mem3 ty bs3 s = Some (ty1, bs3', PL_Here o1)" by blast
      have sp3: "step_place G genv enc mem3 ty q0 s q1"
        unfolding step_place_other[OF F] using in0 in1 rd3 st3 q1 PL_Here by blast
      have "mem_read mem3 (ptr_off q0 o1) (gsz genv enc ty1) = Some (slice o1 (gsz genv enc ty1) bs3)"
        by (rule mem_read_sub[OF rd3 H(4)])
      then have r1: "mem_read mem3 q1 (gsz genv enc ty1) \<noteq> None" unfolding q1 PL_Here by simp
      show ?thesis using sp3 r1 nc by blast
    next
      case (PL_Mem p')
      from desc_elem_step[OF rep own st[unfolded PL_Mem] sg]
      obtain elemTy dims idx al sizes elems blk off data where
        ty: "ty = CoreTy_Array elemTy dims" and s: "s = LVPath_ArrayProj idx" and nf: "\<not> dims_all_fixed dims"
        and v: "v = CV_Array al sizes elems" and lk: "fmlookup elems idx = Some v1"
        and inb: "index_in_bounds sizes idx" and ty1: "ty1 = elemTy"
        and dp: "desc_ptr enc bs = Some (MP_Addr blk off)" and ds: "desc_sizes enc (length dims) bs = Some sizes"
        and p': "p' = MP_Addr blk (off + elem_offset (gsz genv enc elemTy) sizes idx)"
        and rdd: "mem_read mem (MP_Addr blk off) (gsz genv enc elemTy * sizes_count sizes) = Some data"
        and bse: "bs1 = slice (elem_offset (gsz genv enc elemTy) sizes idx) (gsz genv enc elemTy) data"
        and c4: "blk \<notin> reach_blocks genv enc mem elemTy v1 bs1"
        and c5: "\<forall>idx2 v2. fmlookup elems idx2 = Some v2 \<longrightarrow> idx2 \<noteq> idx \<longrightarrow>
                reach_blocks genv enc mem elemTy v1 bs1
                \<inter> reach_blocks genv enc mem elemTy v2
                    (slice (elem_offset (gsz genv enc elemTy) sizes idx2) (gsz genv enc elemTy) data) = {}"
        by (elim exE conjE)
      let ?esz = "gsz genv enc elemTy"
      have d0': "desc_kept mem mem3 ty q0" using d0 nc by (simp add: reads_on_Cons)
      note K = desc_keptD[OF d0'[unfolded ty] nf rd[unfolded ty]]
      have rb3: "mem_read mem3 q0 (gsz genv enc ty) = Some bs" unfolding ty by (rule K(1))
      have "mem_read mem3 (MP_Addr blk off) (?esz * sizes_count sizes) \<noteq> None"
        by (rule K(2)[OF dp _ ds]) simp
      then obtain data3 where rdd3: "mem_read mem3 (MP_Addr blk off) (?esz * sizes_count sizes) = Some data3" by blast
      from mem_read_sub[OF rdd3 elem_offset_bound[OF inb]]
      have re3: "mem_read mem3 (MP_Addr blk (off + elem_offset ?esz sizes idx)) ?esz
                 = Some (slice (elem_offset ?esz sizes idx) ?esz data3)" by simp
      have st3: "path_step genv enc mem3 ty bs s
                 = Some (ty1, slice (elem_offset ?esz sizes idx) ?esz data3, PL_Mem p')"
        unfolding ty s ty1 p' using nf dp ds inb re3 by simp
      have sp3: "step_place G genv enc mem3 ty q0 s q1"
        unfolding step_place_other[OF F] using in0 in1 rb3 st3 q1 PL_Mem by blast
      have r1: "mem_read mem3 q1 (gsz genv enc ty1) \<noteq> None" unfolding q1 PL_Mem ty1 p' using re3 by simp
      show ?thesis using sp3 r1 nc by blast
    qed
  next
    case True
    then obtain dims' where s: "s = LVPath_ArrayCast dims'" unfolding is_cast_iff by blast
    from t1[unfolded s] obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" by (cases ty) auto
    from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
    from sg[unfolded s v] have match: "sizes_match_dims sizes dims'"
      and v1: "v1 = CV_Array (allocatable_dims dims') sizes elems"
      by (auto split: if_splits)
    from t1[unfolded ty s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
      and ty1: "ty1 = CoreTy_Array elemTy dims'"
      by (auto split: if_splits)
    note spc = sp[unfolded ty s step_place_cast]
    note rep1 = rep[unfolded ty v] and rdT = rd[unfolded ty]
    note rd1' = rd1[unfolded ty1]
    let ?esz = "gsz genv enc elemTy" and ?P = "enc_ptr_size enc"
    let ?T = "CoreTy_Array elemTy dims" and ?T' = "CoreTy_Array elemTy dims'"
    have md: "sizes_match_dims sizes dims" by (rule rep_val_Array_E[OF rep1]) simp
    have len: "length dims' = length dims"
      using sizes_match_dims_length[OF md] sizes_match_dims_length[OF match] by simp
    show ?thesis
    proof (cases "dims_all_fixed dims' = dims_all_fixed dims")
      case same: True
      with spc have q: "q1 = q0" by simp
      note S = step_place_sound_cast_same[OF venc rep1 match same alloc, of "allocatable_dims dims'"]
      have gs: "gsz genv enc ?T' = gsz genv enc ?T" by (rule conjunct1[OF conjunct2[OF S]])
      have sp3: "step_place G genv enc mem3 ty q0 s q1"
        unfolding ty s step_place_cast using in0 in1 same q by simp
      have r1: "mem_read mem3 q1 (gsz genv enc ty1) \<noteq> None" unfolding q ty1 gs using r0 unfolding ty .
      have dk: "reads_on rest \<longrightarrow> desc_kept mem mem3 ty1 q1"
      proof (intro impI, cases "dims_all_fixed dims'")
        case True
        show "desc_kept mem mem3 ty1 q1" unfolding ty1 by (rule desc_kept_fixed) (simp add: True)
      next
        case nf': False
        assume ro: "reads_on rest"
        have d0': "desc_kept mem mem3 ty q0" using d0 ro by (simp add: reads_on_Cons)
        from nf' same have nf: "\<not> dims_all_fixed dims" by simp
        note K = desc_keptD[OF d0'[unfolded ty] nf rdT]
        have a: "mem_read mem q0 (gsz genv enc ?T') = Some bs" unfolding gs by (rule rdT)
        have b: "mem_read mem3 q0 (gsz genv enc ?T') = Some bs" unfolding gs by (rule K(1))
        show "desc_kept mem mem3 ty1 q1" unfolding ty1 q
        proof (rule desc_keptI[OF a b])
          fix p sz assume "desc_ptr enc bs = Some p" and "p \<noteq> MP_Null"
            and "desc_sizes enc (length dims') bs = Some sz"
          then show "mem_read mem3 p (?esz * sizes_count sz) \<noteq> None" using K(2)[of p sz] len by simp
        qed
      qed
      show ?thesis using sp3 r1 dk by blast
    next
      case diff: False
      show ?thesis
      proof (cases "dims_all_fixed dims")
        case fx: True
        with diff have nf': "\<not> dims_all_fixed dims'" by simp
        from spc diff fx have vd: "view_desc genv enc mem elemTy dims (length dims') q0 q1" by simp
        have pT: "ptr_in T q1" using vs unfolding ty s using fx nf' by simp
        have vd3: "view_desc genv enc mem3 elemTy dims (length dims') q0 q1"
          unfolding view_desc_agree[OF ag pT] by (rule vd)
        have sp3: "step_place G genv enc mem3 ty q0 s q1"
          unfolding ty s step_place_cast using in0 in1 diff fx vd3 by simp
        have rd13: "mem_read mem3 q1 (gsz genv enc ?T') = Some bs1"
          unfolding mem_read_agree_in[OF ag pT] by (rule rd1')
        have r1: "mem_read mem3 q1 (gsz genv enc ty1) \<noteq> None" unfolding ty1 using rd13 by simp
        have dk: "desc_kept mem mem3 ty1 q1" unfolding ty1
        proof (rule desc_keptI[OF rd1' rd13])
          fix p sz assume dp: "desc_ptr enc bs1 = Some p" and pn: "p \<noteq> MP_Null"
            and dsz: "desc_sizes enc (length dims') bs1 = Some sz"
          from vd[unfolded view_desc_def] obtain bsv where
            rv: "mem_read mem q1 (desc_size ?P (length dims')) = Some bsv"
            and tk: "take ?P bsv = encode_ptr enc (if dims_count dims = 0 then MP_Null else q0)"
            and ddo: "desc_dims_ok enc (dims_sizes dims) bsv" and sv: "sizes_valid (dims_sizes dims)"
            by blast
          have gz: "gsz genv enc ?T' = desc_size ?P (length dims')" using nf' by simp
          have be: "bsv = bs1" using rv rd1' unfolding gz by simp
          from desc_ptr_of_take[OF venc tk] dp be
          have pe: "p = (if dims_count dims = 0 then MP_Null else q0)" by simp
          with pn have p0: "p = q0" by (simp split: if_splits)
          from desc_sizes_of_dims_ok[OF venc sv ddo]
          have "desc_sizes enc (length dims') bs1 = Some (dims_sizes dims)" unfolding be using len by simp
          with dsz have sze: "sz = dims_sizes dims" by simp
          have "gsz genv enc ?T = ?esz * sizes_count sz" unfolding sze using fx by simp
          with r0[unfolded ty] show "mem_read mem3 p (?esz * sizes_count sz) \<noteq> None" unfolding p0 by simp
        qed
        show ?thesis using sp3 r1 dk by blast
      next
        case nf: False
        with diff have fx': "dims_all_fixed dims'" by simp
        have d0': "desc_kept mem mem3 ty q0" using d0 s fx' by (simp add: reads_on_Cons)
        note K = desc_keptD[OF d0'[unfolded ty] nf rdT]
        have gz': "gsz genv enc ?T' = ?esz * dims_count dims'" using fx' by simp
        have dk: "desc_kept mem mem3 ty1 q1" unfolding ty1 by (rule desc_kept_fixed) (simp add: fx')
        show ?thesis
        proof (cases "dims_count dims' = 0")
          case z: True
          from spc diff nf z have q: "q1 = q0" by simp
          have sp3: "step_place G genv enc mem3 ty q0 s q1"
            unfolding ty s step_place_cast using in0 in1 diff nf z q by simp
          from mem_read_sub[OF rd3, of 0 0] have "mem_read mem3 q0 0 \<noteq> None" by simp
          then have r1: "mem_read mem3 q1 (gsz genv enc ty1) \<noteq> None" unfolding q ty1 gz' z by simp
          show ?thesis using sp3 r1 dk by blast
        next
          case nz: False
          from spc diff nf nz obtain bsd where
            rdd: "mem_read mem q0 (desc_size ?P (length dims)) = Some bsd"
            and tk: "take ?P bsd = encode_ptr enc q1" by auto
          have gz: "gsz genv enc ?T = desc_size ?P (length dims)" using nf by simp
          have be: "bsd = bs" using rdd rdT unfolding gz by simp
          have rb3: "mem_read mem3 q0 (desc_size ?P (length dims)) = Some bsd"
            using K(1) unfolding gz be .
          have sp3: "step_place G genv enc mem3 ty q0 s q1"
            unfolding ty s step_place_cast using in0 in1 diff nf nz rb3 tk by auto
          have dp: "desc_ptr enc bs = Some q1" using desc_ptr_of_take[OF venc tk] be by simp
          have qn: "q1 \<noteq> MP_Null" using in1 by auto
          have ds: "desc_sizes enc (length dims) bs = Some sizes" by (rule desc_sizes_rep[OF rep1 nf])
          have se: "sizes = dims_sizes dims'" by (rule sizes_match_dims_fixed[OF match fx'])
          from K(2)[OF dp qn ds] have "mem_read mem3 q1 (?esz * sizes_count sizes) \<noteq> None" .
          then have r1: "mem_read mem3 q1 (gsz genv enc ty1) \<noteq> None" unfolding ty1 gz' se by simp
          show ?thesis using sp3 r1 dk by blast
        qed
      qed
    qed
  qed
  show "step_place G genv enc mem3 ty q0 s q1" using main by blast
  show "mem_read mem3 q1 (gsz genv enc ty1) \<noteq> None" using main by blast
  show "desc_kept mem mem3 ty1 q1" if "is_cast s" and "reads_on rest" using main that by blast
qed


section \<open>The walk\<close>

(* A walk from a node, in a memory that agrees on the blocks of the view
   descriptors, in which the first place can be read and, if the path reads
   on, is kept as a descriptor, and in which every place of the walk that
   is reached by a step that is no cast, and from which the path reads on,
   is kept as a descriptor: the walk can be taken there too, and its last
   place can be read. *)
lemma walk_kept:
  assumes ag: "mem_agree T mem mem3"
  shows "gnode mem ty q0 v bs \<Longrightarrow> place_ofT T G genv enc mem ty q0 path q
    \<Longrightarrow> get_value_at_path v path = Inr v'
    \<Longrightarrow> mem_read mem3 q0 (gsz genv enc ty) \<noteq> None
    \<Longrightarrow> (reads_on path \<longrightarrow> desc_kept mem mem3 ty q0)
    \<Longrightarrow> (\<forall>c s r qc tyc. path = c @ s # r \<longrightarrow> reads_on (s # r) \<longrightarrow> c \<noteq> [] \<longrightarrow> \<not> is_cast (last c)
            \<longrightarrow> place_ofT T G genv enc mem ty q0 c qc \<longrightarrow> type_at_path genv ty c = Some tyc
            \<longrightarrow> desc_kept mem mem3 tyc qc)
    \<Longrightarrow> place_ofT T G genv enc mem3 ty q0 path q
        \<and> (\<exists>ty'. type_at_path genv ty path = Some ty' \<and> mem_read mem3 q (gsz genv enc ty') \<noteq> None)"
proof (induction path arbitrary: ty q0 v bs)
  case Nil
  from Nil.prems(2) have e: "q = q0" by simp
  show ?case unfolding e using Nil.prems(4) by simp
next
  case (Cons s rest)
  note nd = Cons.prems(1) and r0 = Cons.prems(4) and d0 = Cons.prems(5) and kd = Cons.prems(6)
  from Cons.prems(2) obtain q1 ty1 where sp: "step_place G genv enc mem ty q0 s q1"
    and vs: "view_step ty s \<longrightarrow> ptr_in T q1"
    and t1: "type_at_path genv ty [s] = Some ty1"
    and w1: "place_ofT T G genv enc mem ty1 q1 rest q" by auto
  from Cons.prems(3) obtain v1 where sg: "step_get v s = Some v1"
    and g1: "get_value_at_path v1 rest = Inr v'"
    by (auto simp: get_value_at_path_Cons)
  from gnode_step[OF nd sp t1 sg] obtain bs1 where n1: "gnode mem ty1 q1 v1 bs1" by blast
  note K = walk_kept_step[OF ag nd sp vs t1 sg r0 d0]
  have w01: "place_ofT T G genv enc mem ty q0 [s] q1" using sp vs t1 by simp
  \<comment> \<open>the place after the step is kept as a descriptor, if the path reads on\<close>
  have d1: "reads_on rest \<longrightarrow> desc_kept mem mem3 ty1 q1"
  proof (intro impI)
    assume ro: "reads_on rest"
    show "desc_kept mem mem3 ty1 q1"
    proof (cases "is_cast s")
      case True
      then show ?thesis using ro by (rule K(3))
    next
      case False
      from ro obtain s' r' where rest: "rest = s' # r'" by (cases rest) auto
      have "s # rest = [s] @ s' # r'" unfolding rest by simp
      from kd[rule_format, OF this ro[unfolded rest] _ _ w01 t1] False show ?thesis by simp
    qed
  qed
  \<comment> \<open>the hypothesis about the places further on\<close>
  have kd1: "\<forall>c s' r qc tyc. rest = c @ s' # r \<longrightarrow> reads_on (s' # r) \<longrightarrow> c \<noteq> [] \<longrightarrow> \<not> is_cast (last c)
               \<longrightarrow> place_ofT T G genv enc mem ty1 q1 c qc \<longrightarrow> type_at_path genv ty1 c = Some tyc
               \<longrightarrow> desc_kept mem mem3 tyc qc"
  proof (intro allI impI)
    fix c s' r qc tyc
    assume rest: "rest = c @ s' # r" and ro: "reads_on (s' # r)" and cne: "c \<noteq> []"
      and nc: "\<not> is_cast (last c)"
      and wc: "place_ofT T G genv enc mem ty1 q1 c qc" and tc: "type_at_path genv ty1 c = Some tyc"
    have p: "s # rest = (s # c) @ s' # r" unfolding rest by simp
    have ne: "s # c \<noteq> []" by simp
    have nl: "\<not> is_cast (last (s # c))" using nc cne by simp
    have w: "place_ofT T G genv enc mem ty q0 (s # c) qc" using sp vs t1 wc by auto
    have t: "type_at_path genv ty (s # c) = Some tyc" unfolding type_at_path_Cons1_Some[OF t1] by (rule tc)
    show "desc_kept mem mem3 tyc qc" by (rule kd[rule_format, OF p ro ne nl w t])
  qed
  from Cons.IH[OF n1 w1 g1 K(2) d1 kd1] obtain ty' where
    w3: "place_ofT T G genv enc mem3 ty1 q1 rest q"
    and tp: "type_at_path genv ty1 rest = Some ty'"
    and r': "mem_read mem3 q (gsz genv enc ty') \<noteq> None" by blast
  have "place_ofT T G genv enc mem3 ty q0 (s # rest) q" using K(1) vs t1 w3 by auto
  moreover have "type_at_path genv ty (s # rest) = Some ty'"
    unfolding type_at_path_Cons1_Some[OF t1] by (rule tp)
  ultimately show ?case using r' by blast
qed


section \<open>Below a descriptor\<close>

(* A step that reads a descriptor (to an element, or a cast to a fixed
   type): the range of the place it leads to, if it has one, is in a block
   that the descriptor reaches, the block of its data. *)
lemma read_step_below:
  assumes nd: "gnode mem (CoreTy_Array elemTy dims) q0 v bs" and nf: "\<not> dims_all_fixed dims"
    and sp: "step_place G genv enc mem (CoreTy_Array elemTy dims) q0 s q1"
    and t1: "type_at_path genv (CoreTy_Array elemTy dims) [s] = Some ty1"
    and sg: "step_get v s = Some v1"
    and rs: "\<not> is_cast s \<or> (\<exists>dims'. s = LVPath_ArrayCast dims' \<and> dims_all_fixed dims')"
    and n1: "gnode mem ty1 q1 v1 bs1"
    and wa: "fst (wr_range ty1 q1 bs1) = MP_Addr b off"
  shows "b \<in> reach_blocks genv enc mem (CoreTy_Array elemTy dims) v bs"
proof -
  let ?T = "CoreTy_Array elemTy dims"
  note rd = gnodeD(1)[OF nd] and rep = gnodeD(2)[OF nd] and own = gnodeD(3)[OF nd]
  note rd1 = gnodeD(1)[OF n1]
  have ce: "is_complete_type elemTy" using gnodeD(4)[OF nd] by auto
  show ?thesis
  proof (cases "is_cast s")
    case nc: False
    from step_pathD[OF nd sp t1 sg nc rd1] obtain l where
      st: "path_step genv enc mem ?T bs s = Some (ty1, bs1, l)" and q1: "q1 = loc_ptr q0 l" by blast
    show ?thesis
    proof (cases l)
      case (PL_Here o1)
      from here_step(5)[OF nd st[unfolded PL_Here] sg nc] nf show ?thesis by blast
    next
      case (PL_Mem p')
      from desc_elem_step[OF rep own st[unfolded PL_Mem] sg]
      obtain elemTy' dims0 idx al sizes elems blk off0 data where
        ty: "?T = CoreTy_Array elemTy' dims0" and s: "s = LVPath_ArrayProj idx" and nf0: "\<not> dims_all_fixed dims0"
        and v: "v = CV_Array al sizes elems" and lk: "fmlookup elems idx = Some v1"
        and inb: "index_in_bounds sizes idx" and ty1: "ty1 = elemTy'"
        and dp: "desc_ptr enc bs = Some (MP_Addr blk off0)" and ds: "desc_sizes enc (length dims0) bs = Some sizes"
        and p': "p' = MP_Addr blk (off0 + elem_offset (gsz genv enc elemTy') sizes idx)"
        and rdd: "mem_read mem (MP_Addr blk off0) (gsz genv enc elemTy' * sizes_count sizes) = Some data"
        and bse: "bs1 = slice (elem_offset (gsz genv enc elemTy') sizes idx) (gsz genv enc elemTy') data"
        and c4: "blk \<notin> reach_blocks genv enc mem elemTy' v1 bs1"
        and c5: "\<forall>idx2 v2. fmlookup elems idx2 = Some v2 \<longrightarrow> idx2 \<noteq> idx \<longrightarrow>
                reach_blocks genv enc mem elemTy' v1 bs1
                \<inter> reach_blocks genv enc mem elemTy' v2
                    (slice (elem_offset (gsz genv enc elemTy') sizes idx2) (gsz genv enc elemTy') data) = {}"
        by (elim exE conjE)
      from ty have ee: "elemTy' = elemTy" by simp
      have q1e: "q1 = p'" unfolding q1 PL_Mem by simp
      have "q1 = MP_Addr b off"
      proof (cases "empty_array elemTy")
        case True
        from wa show ?thesis unfolding ty1 ee wr_range_empty[OF ce True] by simp
      next
        case False
        from wa show ?thesis unfolding ty1 ee wr_range_complete[OF ce False] by simp
      qed
      with q1e p' have "b = blk" by simp
      moreover have "blk \<in> reach_blocks genv enc mem ?T v bs" by (rule desc_ptr_reach[OF rep nf dp])
      ultimately show ?thesis by simp
    qed
  next
    case True
    with rs obtain dims' where s: "s = LVPath_ArrayCast dims'" and fx': "dims_all_fixed dims'" by blast
    from t1[unfolded s] have ty1: "ty1 = CoreTy_Array elemTy dims'" by (auto split: if_splits)
    let ?T' = "CoreTy_Array elemTy dims'"
    have cty': "is_complete_type ?T'" using ce dims_fixed_no_unknown[OF fx'] by simp
    note spc = sp[unfolded s step_place_cast]
    have diff: "dims_all_fixed dims' \<noteq> dims_all_fixed dims" using fx' nf by simp
    show ?thesis
    proof (cases "dims_count dims' = 0")
      case z: True
      have em: "empty_array ?T'" using fx' z by simp
      from wa show ?thesis unfolding ty1 wr_range_empty[OF cty' em] by simp
    next
      case nz: False
      from spc diff nf nz obtain bsd where
        rdd: "mem_read mem q0 (desc_size (enc_ptr_size enc) (length dims)) = Some bsd"
        and tk: "take (enc_ptr_size enc) bsd = encode_ptr enc q1" by auto
      have gs: "gsz genv enc ?T = desc_size (enc_ptr_size enc) (length dims)" using nf by simp
      have be: "bsd = bs" using rdd rd[unfolded gs] by simp
      have nem: "\<not> empty_array ?T'" using nz by simp
      from wa have q1e: "q1 = MP_Addr b off" unfolding ty1 wr_range_complete[OF cty' nem] by simp
      have dp: "desc_ptr enc bs = Some (MP_Addr b off)" using desc_ptr_of_take[OF venc tk] be q1e by simp
      show ?thesis by (rule desc_ptr_reach[OF rep nf dp])
    qed
  qed
qed

(* A walk from a descriptor that reads it: the piece at its end is in
   blocks that the descriptor reaches. (gnode_walk says "inside the range
   of the descriptor or in a block that it reaches"; once the descriptor
   has been read, the walk is in its data.) So the piece of a location
   below an allocatable array in a mutable cell is in other blocks than
   the array's descriptor, which is in no block that it reaches
   (gnodeD(5)). *)
lemma below_desc:
  "gnode mem (CoreTy_Array elemTy dims) q0 v bs \<Longrightarrow> \<not> dims_all_fixed dims
   \<Longrightarrow> place_of G genv enc mem (CoreTy_Array elemTy dims) q0 path q \<Longrightarrow> get_value_at_path v path = Inr v'
   \<Longrightarrow> reads_on path
   \<Longrightarrow> \<exists>ty' bs'. type_at_path genv (CoreTy_Array elemTy dims) path = Some ty' \<and> gnode mem ty' q v' bs'
          \<and> wr_reach mem ty' v' bs' \<subseteq> reach_blocks genv enc mem (CoreTy_Array elemTy dims) v bs
          \<and> (\<forall>b off. fst (wr_range ty' q bs') = MP_Addr b off
                \<longrightarrow> b \<in> reach_blocks genv enc mem (CoreTy_Array elemTy dims) v bs)"
proof (induction path arbitrary: dims q0 v bs)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  let ?T = "CoreTy_Array elemTy dims"
  note nd = Cons.prems(1) and nf = Cons.prems(2)
  from Cons.prems(3) obtain q1 ty1 where sp: "step_place G genv enc mem ?T q0 s q1"
    and t1: "type_at_path genv ?T [s] = Some ty1"
    and po: "place_of G genv enc mem ty1 q1 rest q" by auto
  from Cons.prems(4) obtain v1 where sg: "step_get v s = Some v1"
    and g1: "get_value_at_path v1 rest = Inr v'"
    by (auto simp: get_value_at_path_Cons)
  from gnode_step[OF nd sp t1 sg] obtain bs1 where n1: "gnode mem ty1 q1 v1 bs1"
    and w1: "wr_reach mem ty1 v1 bs1 \<subseteq> wr_reach mem ?T v bs" by blast
  have wsub: "wr_reach mem ?T v bs \<subseteq> reach_blocks genv enc mem ?T v bs" by (rule wr_reach_sub)
  show ?case
  proof (cases "\<not> is_cast s \<or> (\<exists>dims'. s = LVPath_ArrayCast dims' \<and> dims_all_fixed dims')")
    case rs: True
    from gnode_walk[OF n1 po g1] obtain ty' bs' where tp: "type_at_path genv ty1 rest = Some ty'"
      and n': "gnode mem ty' q v' bs'" and w': "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty1 v1 bs1"
      and i': "inside (wr_range ty' q bs') (wr_range ty1 q1 bs1) (wr_reach mem ty1 v1 bs1)" by blast
    have t: "type_at_path genv ?T (s # rest) = Some ty'"
      unfolding type_at_path_Cons1_Some[OF t1] by (rule tp)
    have W: "wr_reach mem ty' v' bs' \<subseteq> reach_blocks genv enc mem ?T v bs" using w' w1 wsub by blast
    have R: "\<forall>b off. fst (wr_range ty' q bs') = MP_Addr b off \<longrightarrow> b \<in> reach_blocks genv enc mem ?T v bs"
    proof (intro allI impI)
      fix b off assume a: "fst (wr_range ty' q bs') = MP_Addr b off"
      from i'[unfolded inside_def, rule_format, OF a]
      have "b \<in> wr_reach mem ty1 v1 bs1
            \<or> (\<exists>off1. fst (wr_range ty1 q1 bs1) = MP_Addr b off1 \<and> off1 \<le> off
                  \<and> off + snd (wr_range ty' q bs') \<le> off1 + snd (wr_range ty1 q1 bs1))" .
      then show "b \<in> reach_blocks genv enc mem ?T v bs"
      proof
        assume "b \<in> wr_reach mem ty1 v1 bs1"
        then show ?thesis using w1 wsub by blast
      next
        assume "\<exists>off1. fst (wr_range ty1 q1 bs1) = MP_Addr b off1 \<and> off1 \<le> off
                  \<and> off + snd (wr_range ty' q bs') \<le> off1 + snd (wr_range ty1 q1 bs1)"
        then obtain off1 where "fst (wr_range ty1 q1 bs1) = MP_Addr b off1" by blast
        then show ?thesis by (rule read_step_below[OF nd nf sp t1 sg rs n1])
      qed
    qed
    show ?thesis using t n' W R by blast
  next
    case False
    then obtain dims' where s: "s = LVPath_ArrayCast dims'" and nf': "\<not> dims_all_fixed dims'"
      unfolding is_cast_iff by blast
    have ro: "reads_on rest" using Cons.prems(5) False unfolding reads_on_Cons by blast
    from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
    from sg[unfolded s v] have match: "sizes_match_dims sizes dims'"
      and v1: "v1 = CV_Array (allocatable_dims dims') sizes elems"
      by (auto split: if_splits)
    from t1[unfolded s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
      and ty1: "ty1 = CoreTy_Array elemTy dims'"
      by (auto split: if_splits)
    let ?T' = "CoreTy_Array elemTy dims'"
    have same: "dims_all_fixed dims' = dims_all_fixed dims" using nf nf' by simp
    from sp[unfolded s step_place_cast] same have q: "q1 = q0" by simp
    note rep1 = gnodeD(2)[OF nd, unfolded v]
    note S = step_place_sound_cast_same[OF venc rep1 match same alloc, of "allocatable_dims dims'"]
    have gs: "gsz genv enc ?T' = gsz genv enc ?T" by (rule conjunct1[OF conjunct2[OF S]])
    have rr: "reach_blocks genv enc mem ?T' (CV_Array (allocatable_dims dims') sizes elems) bs
              = reach_blocks genv enc mem ?T (CV_Array al sizes elems) bs"
      by (rule conjunct2[OF conjunct2[OF S]])
    have be: "bs1 = bs" using gnodeD(1)[OF n1, unfolded ty1 q gs] gnodeD(1)[OF nd] by simp
    from Cons.IH[OF n1[unfolded ty1] nf' po[unfolded ty1] g1 ro] obtain ty' bs' where
      tp: "type_at_path genv ?T' rest = Some ty'" and n': "gnode mem ty' q v' bs'"
      and W: "wr_reach mem ty' v' bs' \<subseteq> reach_blocks genv enc mem ?T' v1 bs1"
      and R: "\<forall>b off. fst (wr_range ty' q bs') = MP_Addr b off
                \<longrightarrow> b \<in> reach_blocks genv enc mem ?T' v1 bs1" by blast
    have req: "reach_blocks genv enc mem ?T' v1 bs1 = reach_blocks genv enc mem ?T v bs"
      unfolding v1 be v by (rule rr)
    have t: "type_at_path genv ?T (s # rest) = Some ty'"
      unfolding type_at_path_Cons1_Some[OF t1] ty1 by (rule tp)
    show ?thesis using t n' W R unfolding req by blast
  qed
qed

end

end
