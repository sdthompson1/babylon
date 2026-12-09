theory SimCallView
  imports SimCallEnterInv
begin

(* ========================================================================== *)
(* Stage 6c: the callee's final state, seen in the caller's shape             *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>The pieces of a frame, from ownership\<close>

(* The pieces of any frame are apart: its own mutable cells by ownership
   (mut_owned), its targets by the geometry of locations in mutable cells,
   and a cell of its own and a target because they are in two mutable cells.
   (pieces_ok_targets, SimCallGeom.thy, is the case with no own cell.) *)
lemma pieces_ok_geom:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and tg: "targets_ok fm st"
    and lp: "\<And>a p q. (a, p, q) \<in> FM_Wr fm \<Longrightarrow> lv_place G fm ms a p q"
  shows "pieces_ok fm st ms"
proof -
  note mo = fr_owned[OF fr]
  let ?C = "\<lambda>a. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
  let ?r = "\<lambda>a. FM_Regions fm ! a" and ?g = "\<lambda>a. gsz genv enc (FM_Typing fm ! a)"
  have mut: "a \<in> FM_Mut fm" and tb: "a < FM_StoreBase fm" if "(a, p, q) \<in> FM_Wr fm" for a p q
    using tg[unfolded targets_ok_def, THEN conjunct1, rule_format, OF that] by simp_all
  \<comment> \<open>a piece lies in a mutable cell: its blocks in the cell's, its range in them or in the cell's bytes\<close>
  define inc where "inc a rg X \<longleftrightarrow> a \<in> FM_Mut fm \<and> X \<subseteq> ?C a \<and> \<not> ptr_in X (fst rg)
       \<and> (\<forall>b off. fst rg = MP_Addr b off \<longrightarrow>
             b \<in> ?C a \<or> (b = fst (?r a) \<and> snd (?r a) \<le> off \<and> off + snd rg \<le> snd (?r a) + ?g a))"
    for a :: nat and rg :: "MPtr \<times> nat" and X :: "nat set"
  have incC: "inc a rg X" if a: "a \<in> fm_own fm st" and pc: "piece fm st ms (WT_Cell a) = Some (rg, X)" for a rg X
  proof -
    note am = fm_ownD(3)[OF a]
    from pc have rg: "rg = cell_range fm a" and X: "X = ?C a" by (simp_all add: piece_def)
    from mo am have co: "cell_owned genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (?r a)"
      unfolding mut_owned_def by blast
    have nr: "fst (?r a) \<notin> ?C a" using co unfolding cell_owned_def cell_reach_def by (auto split: option.splits)
    show ?thesis unfolding inc_def rg X cell_range_def using am nr by (auto simp: region_ptr_def)
  qed
  have incT: "inc a rg X" if t: "(a, p, q) \<in> FM_Wr fm" and pc: "piece fm st ms (WT_Target a p q) = Some (rg, X)"
    for a p q rg X
    unfolding inc_def using mut[OF t] loc_piece_in_cell[OF fr mut[OF t] lp[OF t] pc] by blast
  have tagE: "\<exists>a. inc a rg X \<and> ((t = WT_Cell a \<and> a \<in> fm_own fm st)
                                 \<or> (\<exists>p q. t = WT_Target a p q \<and> (a, p, q) \<in> FM_Wr fm))"
    if t: "t \<in> wr_tags fm st" and pc: "piece fm st ms t = Some (rg, X)" for t rg X
  proof (cases t)
    case (WT_Cell a)
    with t have a: "a \<in> fm_own fm st" by simp
    from incC[OF a pc[unfolded WT_Cell]] a WT_Cell show ?thesis by blast
  next
    case (WT_Target a p q)
    with t have w: "(a, p, q) \<in> FM_Wr fm" by (auto simp: wr_tags_def)
    from incT[OF w pc[unfolded WT_Target]] w WT_Target show ?thesis by blast
  qed
  \<comment> \<open>pieces in two mutable cells\<close>
  have apart: "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {} \<and> \<not> ptr_in X2 (fst rg1)"
    if i1: "inc a1 rg1 X1" and i2: "inc a2 rg2 X2" and ne: "a1 \<noteq> a2" for a1 a2 rg1 rg2 X1 X2
  proof -
    from i1 have m1: "a1 \<in> FM_Mut fm" and s1: "X1 \<subseteq> ?C a1"
      and g1: "\<forall>b off. fst rg1 = MP_Addr b off \<longrightarrow>
             b \<in> ?C a1 \<or> (b = fst (?r a1) \<and> snd (?r a1) \<le> off \<and> off + snd rg1 \<le> snd (?r a1) + ?g a1)"
      unfolding inc_def by blast+
    from i2 have m2: "a2 \<in> FM_Mut fm" and s2: "X2 \<subseteq> ?C a2"
      and g2: "\<forall>b off. fst rg2 = MP_Addr b off \<longrightarrow>
             b \<in> ?C a2 \<or> (b = fst (?r a2) \<and> snd (?r a2) \<le> off \<and> off + snd rg2 \<le> snd (?r a2) + ?g a2)"
      unfolding inc_def by blast+
    note P = mo[unfolded mut_owned_def, THEN conjunct2, rule_format]
    from P[OF m1 m2 ne] have rd: "regions_disjoint (?r a1) (?g a1) (?r a2) (?g a2)"
      and cc: "?C a1 \<inter> ?C a2 = {}" and r1c2: "fst (?r a1) \<notin> ?C a2" by blast+
    from P[OF m2 m1 ne[symmetric]] have r2c1: "fst (?r a2) \<notin> ?C a1" by blast
    have x: "X1 \<inter> X2 = {}" using s1 s2 cc by blast
    have np: "\<not> ptr_in X2 (fst rg1)"
    proof
      assume "ptr_in X2 (fst rg1)"
      then obtain b off where e: "fst rg1 = MP_Addr b off" and bX: "b \<in> X2" by (rule ptr_in_AddrE)
      from g1[rule_format, OF e] have "b \<in> ?C a1 \<or> b = fst (?r a1)" by blast
      with bX s2 cc r1c2 show False by blast
    qed
    have dj: "ptr_regions_disjoint rg1 rg2"
    proof (cases "fst rg1")
      case MP_Null
      then show ?thesis by (simp add: ptr_regions_disjoint_def)
    next
      case (MP_Addr b1 o1)
      note e1 = this
      show ?thesis
      proof (cases "fst rg2")
        case MP_Null
        then show ?thesis by (simp add: ptr_regions_disjoint_def e1)
      next
        case (MP_Addr b2 o2)
        from g1[rule_format, OF e1] g2[rule_format, OF MP_Addr] rd cc r1c2 r2c1
        show ?thesis unfolding ptr_regions_disjoint_def e1 MP_Addr regions_disjoint_def by auto
      qed
    qed
    show ?thesis using dj x np by blast
  qed
  \<comment> \<open>two pieces\<close>
  have two: "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {} \<and> \<not> ptr_in X2 (fst rg1)"
    if t1: "t1 \<in> wr_tags fm st" and t2: "t2 \<in> wr_tags fm st" and ne: "t1 \<noteq> t2"
      and pc1: "piece fm st ms t1 = Some (rg1, X1)" and pc2: "piece fm st ms t2 = Some (rg2, X2)"
    for t1 t2 rg1 rg2 X1 X2
  proof -
    from tagE[OF t1 pc1] obtain a1 where i1: "inc a1 rg1 X1"
      and k1: "(t1 = WT_Cell a1 \<and> a1 \<in> fm_own fm st) \<or> (\<exists>p q. t1 = WT_Target a1 p q \<and> (a1, p, q) \<in> FM_Wr fm)"
      by blast
    from tagE[OF t2 pc2] obtain a2 where i2: "inc a2 rg2 X2"
      and k2: "(t2 = WT_Cell a2 \<and> a2 \<in> fm_own fm st) \<or> (\<exists>p q. t2 = WT_Target a2 p q \<and> (a2, p, q) \<in> FM_Wr fm)"
      by blast
    show ?thesis
    proof (cases "a1 = a2")
      case False
      show ?thesis by (rule apart[OF i1 i2 False])
    next
      case True
      from k1 show ?thesis
      proof (elim disjE conjE exE)
        assume c1: "t1 = WT_Cell a1" and o1: "a1 \<in> fm_own fm st"
        from k2 show ?thesis
        proof (elim disjE conjE exE)
          assume "t2 = WT_Cell a2"
          with c1 True ne show ?thesis by simp
        next
          fix p q assume "t2 = WT_Target a2 p q" and w: "(a2, p, q) \<in> FM_Wr fm"
          from tb[OF w] fm_ownD(1)[OF o1] True show ?thesis by simp
        qed
      next
        fix p1 q1 assume e1: "t1 = WT_Target a1 p1 q1" and w1: "(a1, p1, q1) \<in> FM_Wr fm"
        from k2 show ?thesis
        proof (elim disjE conjE exE)
          assume "t2 = WT_Cell a2" and o2: "a2 \<in> fm_own fm st"
          from tb[OF w1] fm_ownD(1)[OF o2] True show ?thesis by simp
        next
          fix p2 q2 assume e2: "t2 = WT_Target a2 p2 q2" and w2: "(a2, p2, q2) \<in> FM_Wr fm"
          have ne': "(p1, q1) \<noteq> (p2, q2)" using ne e1 e2 True by auto
          have na: "\<not> lvalues_alias (a1, p1) (a1, p2)"
            by (rule tg[unfolded targets_ok_def, THEN conjunct2, rule_format, OF w1 w2[folded True] ne'])
          note L = loc_pieces_apart[OF fr mut[OF w1] lp[OF w1] lp[OF w2[folded True]] na pc1[unfolded e1]
                     pc2[unfolded e2, folded True]]
          show ?thesis using L by blast
        qed
      qed
    qed
  qed
  show ?thesis
  proof (rule se_pieces_okI)
    fix t rg X assume t: "t \<in> wr_tags fm st" and pc: "piece fm st ms t = Some (rg, X)"
    from tagE[OF t pc] obtain a where i: "inc a rg X" by blast
    then have am: "a \<in> FM_Mut fm" and sub: "X \<subseteq> ?C a" and self: "\<not> ptr_in X (fst rg)" unfolding inc_def by blast+
    have h: "X \<subseteq> FM_Heap fm" using sub mut_heap[OF mo am] by blast
    have "\<not> ptr_in (frame_X fm st ms) (fst rg)"
    proof
      assume "ptr_in (frame_X fm st ms) (fst rg)"
      then obtain b off where e: "fst rg = MP_Addr b off" and bX: "b \<in> frame_X fm st ms" by (rule ptr_in_AddrE)
      from bX obtain t' rg' X' where t': "t' \<in> wr_tags fm st" and pc': "piece fm st ms t' = Some (rg', X')"
        and bX': "b \<in> X'" by (rule frame_X_E)
      have pin: "ptr_in X' (fst rg)" unfolding e using bX' by simp
      show False
      proof (cases "t' = t")
        case True
        then have "X' = X" using pc pc' by simp
        with pin self show False by simp
      next
        case False
        from two[OF t t' not_sym[OF False] pc pc'] pin show False by blast
      qed
    qed
    with h show "X \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st ms) (fst rg)" by blast
  next
    fix t1 t2 rg1 X1 rg2 X2
    assume t1: "t1 \<in> wr_tags fm st" and t2: "t2 \<in> wr_tags fm st" and ne: "t1 \<noteq> t2"
      and pc1: "piece fm st ms t1 = Some (rg1, X1)" and pc2: "piece fm st ms t2 = Some (rg2, X2)"
    from two[OF t1 t2 ne pc1 pc2] show "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}" by blast
  qed
qed

(* A frame clause with another stack list under it. *)
lemma ext_frame_restack:
  fixes ms ms' :: "'w MState"
  assumes ef: "ext_frame R X ms ms'"
  shows "\<exists>new. MS_Stack ms' = new @ MS_Stack ms
           \<and> ext_frame R X (ms \<lparr> MS_Stack := stk \<rparr>) (ms' \<lparr> MS_Stack := new @ stk \<rparr>)"
proof -
  from ef_stack[OF ef] obtain new where a: "MS_Stack ms' = new @ MS_Stack ms" and dn: "distinct new"
    and nw: "\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None"
    by blast
  note E = ef[unfolded ext_frame_def]
  have "ext_frame R X (ms \<lparr> MS_Stack := stk \<rparr>) (ms' \<lparr> MS_Stack := new @ stk \<rparr>)"
    unfolding ext_frame_def
  proof (intro conjI)
    show "MS_Globals (ms' \<lparr> MS_Stack := new @ stk \<rparr>) = MS_Globals (ms \<lparr> MS_Stack := stk \<rparr>)" using E by simp
    have lv: "MiniCSemantics.lookup_var (x \<lparr> MS_Stack := s \<rparr>) = MiniCSemantics.lookup_var x"
      for x :: "'w MState" and s
      by (rule ext) (simp add: MiniCSemantics.lookup_var_def)
    show "vars_le (ms \<lparr> MS_Stack := stk \<rparr>) (ms' \<lparr> MS_Stack := new @ stk \<rparr>)"
      using E unfolding vars_le_def lv by blast
    show "MM_Next (MS_Mem (ms \<lparr> MS_Stack := stk \<rparr>)) \<le> MM_Next (MS_Mem (ms' \<lparr> MS_Stack := new @ stk \<rparr>))"
      using E by simp
    show "frame_kept R X (MS_Mem (ms \<lparr> MS_Stack := stk \<rparr>)) (MS_Mem (ms' \<lparr> MS_Stack := new @ stk \<rparr>))"
      using E by simp
    show "\<exists>new'. MS_Stack (ms' \<lparr> MS_Stack := new @ stk \<rparr>) = new' @ MS_Stack (ms \<lparr> MS_Stack := stk \<rparr>) \<and> distinct new'
            \<and> (\<forall>b \<in> set new'. MM_Next (MS_Mem (ms \<lparr> MS_Stack := stk \<rparr>)) \<le> b
                  \<and> b < MM_Next (MS_Mem (ms' \<lparr> MS_Stack := new @ stk \<rparr>))
                  \<and> fmlookup (MM_Blocks (MS_Mem (ms' \<lparr> MS_Stack := new @ stk \<rparr>))) b \<noteq> None)"
      by (rule exI[of _ new]) (use dn nw in simp)
    show "mem_wf (MS_Mem (ms \<lparr> MS_Stack := stk \<rparr>)) \<longrightarrow> mem_wf (MS_Mem (ms' \<lparr> MS_Stack := new @ stk \<rparr>))"
      using E by simp
  qed
  with a show ?thesis by blast
qed


section \<open>A reached block is the data block of a descriptor\<close>

(* The value v of type ty, with the bytes bs, has at a path without casts an
   array that is held through a descriptor, and the data of that descriptor
   is in the block b. *)
definition desc_at :: "MMem \<Rightarrow> nat \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> LValuePath list \<Rightarrow> bool" where
  "desc_at mem b ty v bs path \<longleftrightarrow>
     no_cast path
     \<and> (\<exists>vd elemTy dims bsd l off.
           get_value_at_path v path = Inr vd
         \<and> path_loc genv enc mem ty bs path = Some (CoreTy_Array elemTy dims, bsd, l)
         \<and> \<not> dims_all_fixed dims \<and> desc_ptr enc bsd = Some (MP_Addr b off))"

lemma desc_at_step:
  assumes d: "desc_at mem b ty1 v1 bs1 path" and nc: "\<forall>dims. s \<noteq> LVPath_ArrayCast dims"
    and sg: "step_get v s = Some v1" and ps: "path_step genv enc mem ty bs s = Some (ty1, bs1, l1)"
  shows "desc_at mem b ty v bs (s # path)"
proof -
  from d obtain vd elemTy dims bsd l off where n: "no_cast path"
    and gv: "get_value_at_path v1 path = Inr vd"
    and pl: "path_loc genv enc mem ty1 bs1 path = Some (CoreTy_Array elemTy dims, bsd, l)"
    and nf: "\<not> dims_all_fixed dims" and dp: "desc_ptr enc bsd = Some (MP_Addr b off)"
    unfolding desc_at_def by blast
  have n': "no_cast (s # path)" using n nc by (simp add: no_cast_Cons)
  have gv': "get_value_at_path v (s # path) = Inr vd" unfolding get_value_at_path_Cons using sg gv by blast
  have pl': "path_loc genv enc mem ty bs (s # path) = Some (CoreTy_Array elemTy dims, bsd, loc_compose l1 l)"
    unfolding path_loc_Cons using ps pl by blast
  show ?thesis unfolding desc_at_def using n' gv' pl' nf dp by blast
qed

(* Every block that a represented value reaches is such a block: the
   definition of reach_blocks, read along a path. (The other direction is
   path_loc_reach, RepValPath.thy.) *)
lemma reach_desc_path:
  "rep_val genv enc hmap mem ty v bs \<Longrightarrow> b \<in> reach_blocks genv enc mem ty v bs
   \<Longrightarrow> \<exists>path. desc_at mem b ty v bs path"
proof (induction v arbitrary: ty bs)
  case (CV_Record fvs)
  from rep_val_Record_E[OF CV_Record.prems(1)] obtain ftys where ty: "ty = CoreTy_Record ftys"
    and dist: "distinct (map fst ftys)" and len: "length bs = gsz genv enc (CoreTy_Record ftys)"
    and flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val genv enc hmap mem fty v
             (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs)) fvs ftys"
    by blast
  let ?fr = "\<lambda>((n1 :: string, v), (n2, fty)). reach_blocks genv enc mem fty v
               (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs)"
  from CV_Record.prems(2) have "b \<in> \<Union> (?fr ` set (zip fvs ftys))"
    unfolding ty by simp
  then obtain x where x: "x \<in> set (zip fvs ftys)" and pin: "b \<in> ?fr x" by blast
  obtain n1 w n2 fty where xe: "x = ((n1, w), (n2, fty))" by (cases x) auto
  have in_fvs: "(n1, w) \<in> set fvs" using x xe by (auto dest: set_zip_leftD)
  from x[unfolded xe] obtain i where i: "i < length fvs" "i < length ftys"
    and fi: "fvs ! i = (n1, w)" and ti: "ftys ! i = (n2, fty)"
    by (auto simp: set_zip)
  from list_all2_nthD[OF flds i(1)] fi ti have nn: "n1 = n2" and r: "rep_val genv enc hmap mem fty w
      (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs)" by simp_all
  from pin have pin': "b \<in> reach_blocks genv enc mem fty w
      (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs)"
    unfolding xe by simp
  from CV_Record.IH[OF in_fvs snds_pair r pin'] obtain path where
    d: "desc_at mem b fty w (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs) path"
    by blast
  \<comment> \<open>the names of the fields are those of the type, so they are distinct\<close>
  have names: "map fst fvs = map fst ftys"
  proof (rule nth_equalityI)
    show "length (map fst fvs) = length (map fst ftys)" using list_all2_lengthD[OF flds] by simp
    fix j assume "j < length (map fst fvs)"
    then have j: "j < length fvs" by simp
    from list_all2_nthD[OF flds j] have "fst (fvs ! j) = fst (ftys ! j)" by (auto split: prod.splits)
    then show "map fst fvs ! j = map fst ftys ! j" using j list_all2_lengthD[OF flds] by simp
  qed
  have distv: "distinct (map fst fvs)" unfolding names by (rule dist)
  have mv: "map_of fvs n2 = Some w" using map_of_is_SomeI[OF distv in_fvs] nn by simp
  have "(n2, fty) \<in> set ftys" using ti i(2) by (metis nth_mem)
  from map_of_is_SomeI[OF dist this] have mt: "map_of ftys n2 = Some fty" .
  have sg: "step_get (CV_Record fvs) (LVPath_RecordProj n2) = Some w" using mv by simp
  have ps: "path_step genv enc mem (CoreTy_Record ftys) bs (LVPath_RecordProj n2)
            = Some (fty, slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs,
                    PL_Here (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2))"
    using mt by simp
  have "desc_at mem b ty (CV_Record fvs) bs (LVPath_RecordProj n2 # path)"
    unfolding ty by (rule desc_at_step[OF d _ sg ps]) simp
  then show ?case by blast
next
  case (CV_Variant ctor payload)
  from rep_val_Variant_E[OF CV_Variant.prems(1)] obtain dt args tyvars payloadTy where
    ty: "ty = CoreTy_Datatype dt args"
    and lk: "fmlookup (TE_DataCtors genv) ctor = Some (dt, tyvars, payloadTy)"
    and lt: "length tyvars = length args" and cin: "ctor \<in> set (dt_ctors genv dt)"
    and len: "length bs = gsz genv enc (CoreTy_Datatype dt args)"
    and tag: "take (tag_size genv dt) bs = encode_val enc (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt ctor)))"
    and r: "rep_val genv enc hmap mem (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
           (slice (tag_size genv dt) (gsz genv enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs)"
    by blast
  note pin = CV_Variant.prems(2)[unfolded ty reach_blocks_Variant_payload[OF lk]]
  from CV_Variant.IH[OF r pin] obtain path where
    d: "desc_at mem b (apply_subst (fmap_of_list (zip tyvars args)) payloadTy) payload
          (slice (tag_size genv dt) (gsz genv enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs) path"
    by blast
  have sg: "step_get (CV_Variant ctor payload) (LVPath_VariantProj ctor) = Some payload" by simp
  have ps: "path_step genv enc mem (CoreTy_Datatype dt args) bs (LVPath_VariantProj ctor)
            = Some (apply_subst (fmap_of_list (zip tyvars args)) payloadTy,
                    slice (tag_size genv dt) (gsz genv enc (apply_subst (fmap_of_list (zip tyvars args)) payloadTy)) bs,
                    PL_Here (tag_size genv dt))"
    using lk by simp
  have "desc_at mem b ty (CV_Variant ctor payload) bs (LVPath_VariantProj ctor # path)"
    unfolding ty by (rule desc_at_step[OF d _ sg ps]) simp
  then show ?case by blast
next
  case (CV_Array al sizes elems)
  from rep_val_Array_E[OF CV_Array.prems(1)] obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims"
    and smd: "sizes_match_dims sizes dims" and dom: "fmdom elems = fset_of_list (all_indices sizes)"
    by blast
  note rep = CV_Array.prems(1)[unfolded ty] and pin = CV_Array.prems(2)[unfolded ty]
  let ?esz = "gsz genv enc elemTy"
  have IH: "\<And>idx w bs. fmlookup elems idx = Some w \<Longrightarrow> rep_val genv enc hmap mem elemTy w bs
              \<Longrightarrow> b \<in> reach_blocks genv enc mem elemTy w bs \<Longrightarrow> \<exists>path. desc_at mem b elemTy w bs path"
    by (rule CV_Array.IH[OF fmran'I])
  have inb: "index_in_bounds sizes idx" if "fmlookup elems idx = Some w" for idx w
    using that dom by (metis fmdomI fset_of_list_elem in_all_indices_iff)
  show ?case
  proof (cases "dims_all_fixed dims")
    case True
    note E = rep_val_FixedArray_E[OF rep True]
    from pin have "\<exists>idx w. fmlookup elems idx = Some w
          \<and> b \<in> reach_blocks genv enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)"
      using True by auto
    then obtain idx w where lk: "fmlookup elems idx = Some w"
      and pw: "b \<in> reach_blocks genv enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs)"
      by blast
    from IH[OF lk E(4)[OF lk] pw] obtain path where
      d: "desc_at mem b elemTy w (slice (elem_offset ?esz sizes idx) ?esz bs) path" by blast
    have sg: "step_get (CV_Array al sizes elems) (LVPath_ArrayProj idx) = Some w" using lk by simp
    have ps: "path_step genv enc mem (CoreTy_Array elemTy dims) bs (LVPath_ArrayProj idx)
              = Some (elemTy, slice (elem_offset ?esz sizes idx) ?esz bs, PL_Here (elem_offset ?esz sizes idx))"
      using True inb[OF lk] unfolding E(1) by simp
    have "desc_at mem b ty (CV_Array al sizes elems) bs (LVPath_ArrayProj idx # path)"
      unfolding ty by (rule desc_at_step[OF d _ sg ps]) simp
    then show ?thesis by blast
  next
    case nfx: False
    from rep_val_Desc_E[OF rep nfx] obtain p where
      D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
         "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
         "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
         "take (enc_ptr_size enc) bs = encode_ptr enc p"
      and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
      and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                         (?esz * sizes_count sizes) data
                         \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                              rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
      by blast
    have dp: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some p"
      unfolding D(8) by (rule decode_ptr_encode_ptr[OF venc])
    have ptr: "desc_ptr enc bs = Some p" by (rule desc_ptr_of_take[OF venc D(8)])
    have szs: "desc_sizes enc (length dims) bs = Some sizes"
      using desc_sizes_of_dims_ok[OF venc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
    show ?thesis
    proof (cases "sizes_count sizes = 0")
      case True
      have dn: "decode_ptr enc (take (enc_ptr_size enc) bs) = Some MP_Null" using dp empty[OF True] by simp
      from pin show ?thesis using nfx dn by simp
    next
      case nz: False
      from nonempty[OF nz] obtain data where
        reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data"
        and els: "\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                    rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data)"
        by blast
      have rd: "mem_read mem p (?esz * sizes_count sizes) = Some data" using reg by (simp add: data_region_ok_def)
      from rd obtain blk off0 where pa: "p = MP_Addr blk off0" by (cases p) (auto simp: mem_read_def)
      from pin have "b = blk
          \<or> (\<exists>idx w. fmlookup elems idx = Some w
               \<and> b \<in> reach_blocks genv enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data))"
        using nfx dp[unfolded pa] rd[unfolded pa] by auto
      then show ?thesis
      proof
        assume bb: "b = blk"
        have "desc_at mem b ty (CV_Array al sizes elems) bs []"
          unfolding desc_at_def ty using nfx ptr pa bb by simp
        then show ?thesis by blast
      next
        assume "\<exists>idx w. fmlookup elems idx = Some w
               \<and> b \<in> reach_blocks genv enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data)"
        then obtain idx w where lk: "fmlookup elems idx = Some w"
          and pw: "b \<in> reach_blocks genv enc mem elemTy w (slice (elem_offset ?esz sizes idx) ?esz data)"
          by blast
        from IH[OF lk els[rule_format, OF lk] pw] obtain path where
          d: "desc_at mem b elemTy w (slice (elem_offset ?esz sizes idx) ?esz data) path" by blast
        have sg: "step_get (CV_Array al sizes elems) (LVPath_ArrayProj idx) = Some w" using lk by simp
        have rde: "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz
                   = Some (slice (elem_offset ?esz sizes idx) ?esz data)"
          by (rule mem_read_sub[OF rd elem_offset_bound[OF inb[OF lk]]])
        have ps: "path_step genv enc mem (CoreTy_Array elemTy dims) bs (LVPath_ArrayProj idx)
                  = Some (elemTy, slice (elem_offset ?esz sizes idx) ?esz data,
                          PL_Mem (ptr_off p (elem_offset ?esz sizes idx)))"
          using nfx ptr szs inb[OF lk] rde by simp
        have "desc_at mem b ty (CV_Array al sizes elems) bs (LVPath_ArrayProj idx # path)"
          unfolding ty by (rule desc_at_step[OF d _ sg ps]) simp
        then show ?thesis by blast
      qed
    qed
  qed
qed simp_all

section \<open>The walk to a descriptor: general lemmas\<close>

lemma desc_at_NilD:
  "desc_at mem b ty v bs [] \<Longrightarrow> \<exists>elemTy dims off. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> desc_ptr enc bs = Some (MP_Addr b off)"
  unfolding desc_at_def by auto

lemma desc_at_ConsD:
  assumes "desc_at mem b ty v bs (s # path)"
  shows "\<exists>ty1 v1 bs1 l1. \<not> is_cast s \<and> step_get v s = Some v1
            \<and> path_step genv enc mem ty bs s = Some (ty1, bs1, l1) \<and> desc_at mem b ty1 v1 bs1 path"
proof -
  from assms obtain vd elemTy dims bsd l off where n: "no_cast (s # path)"
    and gv: "get_value_at_path v (s # path) = Inr vd"
    and pl: "path_loc genv enc mem ty bs (s # path) = Some (CoreTy_Array elemTy dims, bsd, l)"
    and nf: "\<not> dims_all_fixed dims" and dp: "desc_ptr enc bsd = Some (MP_Addr b off)"
    unfolding desc_at_def by blast
  from n have nc: "\<not> is_cast s" and n': "no_cast path" by (simp_all add: no_cast_Cons is_cast_iff)
  from gv obtain v1 where sg: "step_get v s = Some v1" and gv1: "get_value_at_path v1 path = Inr vd"
    unfolding get_value_at_path_Cons by blast
  from path_loc_ConsD[OF pl] obtain ty1 bs1 l1 l' where ps: "path_step genv enc mem ty bs s = Some (ty1, bs1, l1)"
    and pl1: "path_loc genv enc mem ty1 bs1 path = Some (CoreTy_Array elemTy dims, bsd, l')" by blast
  have "desc_at mem b ty1 v1 bs1 path" unfolding desc_at_def using n' gv1 pl1 nf dp by blast
  with nc sg ps show ?thesis by blast
qed

(* The block of a descriptor at a path is reached. *)
lemma desc_at_reach:
  assumes da: "desc_at mem b ty v bs path" and rep: "rep_val genv enc hmap mem ty v bs"
  shows "b \<in> reach_blocks genv enc mem ty v bs"
proof -
  from da obtain vd elemTy dims bsd l off where gv: "get_value_at_path v path = Inr vd"
    and pl: "path_loc genv enc mem ty bs path = Some (CoreTy_Array elemTy dims, bsd, l)"
    and nf: "\<not> dims_all_fixed dims" and dp: "desc_ptr enc bsd = Some (MP_Addr b off)"
    unfolding desc_at_def by blast
  have repd: "rep_val genv enc hmap mem (CoreTy_Array elemTy dims) vd bsd" by (rule path_loc_rep[OF venc rep pl gv])
  then obtain al sizes elems where vd: "vd = CV_Array al sizes elems" by (cases vd) simp_all
  have "b \<in> reach_blocks genv enc mem (CoreTy_Array elemTy dims) vd bsd"
    unfolding vd by (rule desc_data_reached[OF nf dp])
  with path_loc_reach[OF venc rep pl gv] show ?thesis by blast
qed

(* A path that ends with a step that is no cast has no cast in its normal
   form. *)
lemma norm_path_snoc: "\<not> is_cast s \<Longrightarrow> norm_path (p @ [s]) = strip_casts p @ [s]"
  by (induction p) (simp_all add: strip_casts_filter)

(* Casts change neither the elements of an array nor its sizes. *)
lemma casts_step_get:
  "\<forall>x \<in> set cs. is_cast x \<Longrightarrow> get_value_at_path vk cs = Inr v \<Longrightarrow> \<not> is_cast s \<Longrightarrow> step_get v s = step_get vk s"
proof (induction cs arbitrary: vk)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  from Cons.prems(2) obtain v1 where s1: "step_get vk c = Some v1" and g1: "get_value_at_path v1 cs = Inr v"
    unfolding get_value_at_path_Cons by blast
  from Cons.prems(1) obtain dims where c: "c = LVPath_ArrayCast dims" by (auto simp: is_cast_iff)
  have e: "step_get v1 s = step_get vk s"
    using s1 Cons.prems(3) unfolding c by (cases vk; cases s) (auto split: if_splits)
  have "\<forall>x \<in> set cs. is_cast x" using Cons.prems(1) by simp
  from Cons.IH[OF this g1 Cons.prems(3)] e show ?case by simp
qed

lemma casts_array:
  "\<forall>x \<in> set cs. is_cast x \<Longrightarrow> cs \<noteq> [] \<Longrightarrow> get_value_at_path vk cs = Inr v
   \<Longrightarrow> \<exists>al sizes elems al'. vk = CV_Array al sizes elems \<and> v = CV_Array al' sizes elems"
proof (induction cs arbitrary: vk)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  from Cons.prems(3) obtain v1 where s1: "step_get vk c = Some v1" and g1: "get_value_at_path v1 cs = Inr v"
    unfolding get_value_at_path_Cons by blast
  from Cons.prems(1) obtain dims where c: "c = LVPath_ArrayCast dims" by (auto simp: is_cast_iff)
  from s1 obtain al sizes elems where vk: "vk = CV_Array al sizes elems"
    and v1: "v1 = CV_Array (allocatable_dims dims) sizes elems"
    unfolding c by (cases vk) (auto split: if_splits)
  show ?case
  proof (cases "cs = []")
    case True
    with g1 have "v = v1" by simp
    then show ?thesis using vk v1 by blast
  next
    case False
    have "\<forall>x \<in> set cs. is_cast x" using Cons.prems(1) by simp
    from Cons.IH[OF this False g1] v1 vk show ?thesis by auto
  qed
qed

(* One step, at the entry and at the exit of a callee. The node has the type
   ty in both memories; the bytes that say where its components are (the tag
   of a variant, a descriptor) are the same. Then a step that the later value
   and memory take is a step of the earlier ones, to the same place. *)
lemma step_sync:
  assumes rep: "rep_val genv enc hmap mem ty v bs" and rep': "rep_val genv enc hmap mem' ty v' bs'"
    and tag: "\<forall>dt args. ty = CoreTy_Datatype dt args \<longrightarrow> take (tag_size genv dt) bs' = take (tag_size genv dt) bs"
    and desc: "\<forall>elemTy dims. ty = CoreTy_Array elemTy dims \<longrightarrow> \<not> dims_all_fixed dims \<longrightarrow> bs' = bs"
    and ps: "path_step genv enc mem' ty bs' s = Some (ty1, bs1', l1)" and sg: "step_get v' s = Some v1'"
    and nc: "\<not> is_cast s"
  shows "\<exists>v1 bs1. step_get v s = Some v1 \<and> path_step genv enc mem ty bs s = Some (ty1, bs1, l1)"
proof (cases ty)
  case (CoreTy_Record ftys)
  from ps obtain f where s: "s = LVPath_RecordProj f" unfolding CoreTy_Record by (cases s) simp_all
  from ps obtain fty where mt: "map_of ftys f = Some fty" and ty1: "ty1 = fty"
    and l1: "l1 = PL_Here (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys f)"
    unfolding CoreTy_Record s by (auto split: option.splits)
  from rep obtain fvs where v: "v = CV_Record fvs" unfolding CoreTy_Record by (cases v) simp_all
  from rep[unfolded v CoreTy_Record]
  have flds: "list_all2 (\<lambda>(n1, v) (n2, fty). n1 = n2 \<and>
           rep_val genv enc hmap mem fty v
             (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs)) fvs ftys"
    by simp
  have names: "map fst fvs = map fst ftys" using flds by (induction fvs ftys rule: list_all2_induct) auto
  have "f \<in> set (map fst ftys)" using map_of_SomeD[OF mt] by force
  then have "map_of fvs f \<noteq> None" unfolding names[symmetric] by (simp add: map_of_eq_None_iff)
  then obtain w where "map_of fvs f = Some w" by auto
  then show ?thesis unfolding v s CoreTy_Record using mt ty1 l1 by simp
next
  case (CoreTy_Datatype dt args)
  from ps obtain c where s: "s = LVPath_VariantProj c" unfolding CoreTy_Datatype by (cases s) simp_all
  from sg obtain payload' where v': "v' = CV_Variant c payload'" unfolding s by (cases v') (auto split: if_splits)
  from rep obtain ctor payload where v: "v = CV_Variant ctor payload" unfolding CoreTy_Datatype by (cases v) simp_all
  from rep_val_Variant_E[OF rep[unfolded v]] obtain dt0 args0 tyvars payloadTy where
    ty0: "ty = CoreTy_Datatype dt0 args0"
    and lk0: "fmlookup (TE_DataCtors genv) ctor = Some (dt0, tyvars, payloadTy)"
    and lt0: "length tyvars = length args0" and cin0: "ctor \<in> set (dt_ctors genv dt0)"
    and len0: "length bs = gsz genv enc (CoreTy_Datatype dt0 args0)"
    and tag0: "take (tag_size genv dt0) bs = encode_val enc (MV_Int Unsigned (tag_bits genv dt0) (int (ctor_tag genv dt0 ctor)))"
    and r0: "rep_val genv enc hmap mem (apply_subst (fmap_of_list (zip tyvars args0)) payloadTy) payload
           (slice (tag_size genv dt0) (gsz genv enc (apply_subst (fmap_of_list (zip tyvars args0)) payloadTy)) bs)"
    by blast
  from rep_val_Variant_E[OF rep'[unfolded v']] obtain dt1 args1 tyvars' payloadTy' where
    ty1': "ty = CoreTy_Datatype dt1 args1"
    and lk1: "fmlookup (TE_DataCtors genv) c = Some (dt1, tyvars', payloadTy')"
    and lt1: "length tyvars' = length args1" and cin1: "c \<in> set (dt_ctors genv dt1)"
    and len1: "length bs' = gsz genv enc (CoreTy_Datatype dt1 args1)"
    and tag1: "take (tag_size genv dt1) bs' = encode_val enc (MV_Int Unsigned (tag_bits genv dt1) (int (ctor_tag genv dt1 c)))"
    and r1: "rep_val genv enc hmap mem' (apply_subst (fmap_of_list (zip tyvars' args1)) payloadTy') payload'
           (slice (tag_size genv dt1) (gsz genv enc (apply_subst (fmap_of_list (zip tyvars' args1)) payloadTy')) bs')"
    by blast
  from ty0 ty1' CoreTy_Datatype have d0: "dt0 = dt" and d1: "dt1 = dt" by simp_all
  note cin = cin0[unfolded d0] and cin' = cin1[unfolded d1]
  have vt: "val_has_ty (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt ctor))) (CTy_Int Unsigned (tag_bits genv dt))"
    using ctor_tag_fits[OF cin genv_tags] by simp
  have vt': "val_has_ty (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c))) (CTy_Int Unsigned (tag_bits genv dt))"
    using ctor_tag_fits[OF cin' genv_tags] by simp
  have te: "take (tag_size genv dt) bs' = take (tag_size genv dt) bs" using tag CoreTy_Datatype by blast
  have ee: "encode_val enc (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt ctor)))
            = encode_val enc (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c)))"
    by (rule trans[OF tag0[unfolded d0, symmetric] trans[OF te[symmetric] tag1[unfolded d1]]])
  have "Some (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt ctor)))
        = Some (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c)))"
    unfolding decode_val_encode_val[OF venc vt, symmetric] decode_val_encode_val[OF venc vt', symmetric] ee ..
  then have "ctor_tag genv dt ctor = ctor_tag genv dt c" by simp
  then have cc: "ctor = c" using ctor_tag_inj[OF cin cin'] by simp
  from ps lk1 show ?thesis unfolding v s CoreTy_Datatype cc by (auto split: option.splits if_splits)
next
  case (CoreTy_Array elemTy dims)
  from ps nc obtain idx where s: "s = LVPath_ArrayProj idx" unfolding CoreTy_Array by (cases s) simp_all
  from rep obtain al sizes elems where v: "v = CV_Array al sizes elems" unfolding CoreTy_Array by (cases v) simp_all
  note repA = rep[unfolded v CoreTy_Array]
  let ?esz = "gsz genv enc elemTy"
  show ?thesis
  proof (cases "dims_all_fixed dims")
    case True
    note E = rep_val_FixedArray_E[OF repA True]
    from ps have ib: "index_in_bounds (dims_sizes dims) idx" and ty1: "ty1 = elemTy"
      and l1: "l1 = PL_Here (elem_offset ?esz (dims_sizes dims) idx)"
      unfolding CoreTy_Array s using True by (auto split: if_splits)
    have "idx |\<in>| fmdom elems" unfolding E(2) E(1) using ib by (simp add: fset_of_list_elem in_all_indices_iff)
    then obtain w where lk: "fmlookup elems idx = Some w" by (rule fmdomE)
    show ?thesis unfolding v s CoreTy_Array using True ib ty1 l1 lk by simp
  next
    case False
    have be: "bs' = bs" using desc CoreTy_Array False by blast
    from rep_val_Desc_E[OF repA False] obtain p where
      D: "sizes_match_dims sizes dims" "fmdom elems = fset_of_list (all_indices sizes)"
         "sizes_valid sizes" "sizes_count sizes < u64_max" "?esz * sizes_count sizes < u64_max"
         "length bs = desc_size (enc_ptr_size enc) (length dims)" "desc_dims_ok enc sizes bs"
         "take (enc_ptr_size enc) bs = encode_ptr enc p"
      and empty: "sizes_count sizes = 0 \<Longrightarrow> p = MP_Null"
      and nonempty: "sizes_count sizes \<noteq> 0 \<Longrightarrow> \<exists>data. data_region_ok mem (allocatable_dims dims) p
                         (?esz * sizes_count sizes) data
                         \<and> (\<forall>idx v. fmlookup elems idx = Some v \<longrightarrow>
                              rep_val genv enc hmap mem elemTy v (slice (elem_offset ?esz sizes idx) ?esz data))"
      by blast
    have ptr: "desc_ptr enc bs = Some p" by (rule desc_ptr_of_take[OF venc D(8)])
    have szs: "desc_sizes enc (length dims) bs = Some sizes"
      using desc_sizes_of_dims_ok[OF venc D(3) D(7)] sizes_match_dims_length[OF D(1)] by simp
    from ps[unfolded CoreTy_Array s be] False ptr szs have ib: "index_in_bounds sizes idx" and ty1: "ty1 = elemTy"
      and l1: "l1 = PL_Mem (ptr_off p (elem_offset ?esz sizes idx))"
      by (auto split: if_splits option.splits)
    have nz: "sizes_count sizes \<noteq> 0" using index_in_bounds_count_pos[OF ib] by simp
    from nonempty[OF nz] obtain data where
      reg: "data_region_ok mem (allocatable_dims dims) p (?esz * sizes_count sizes) data" by blast
    have rd: "mem_read mem p (?esz * sizes_count sizes) = Some data" using reg by (simp add: data_region_ok_def)
    have rde: "mem_read mem (ptr_off p (elem_offset ?esz sizes idx)) ?esz
               = Some (slice (elem_offset ?esz sizes idx) ?esz data)"
      by (rule mem_read_sub[OF rd elem_offset_bound[OF ib]])
    have "idx |\<in>| fmdom elems" unfolding D(2) using ib by (simp add: fset_of_list_elem in_all_indices_iff)
    then obtain w where lk: "fmlookup elems idx = Some w" by (rule fmdomE)
    show ?thesis unfolding v s CoreTy_Array using False ptr szs ib rde lk ty1 l1 by simp
  qed
qed (use ps in simp_all)

(* A path without casts has one place. *)
lemma cf_place_unique:
  assumes rd: "mem_read mem q0 (gsz genv enc ty) = Some bs" and rep: "rep_val genv enc hmap mem ty v bs"
    and nc: "no_cast path" and gv: "get_value_at_path v path = Inr v1"
    and p1: "place_of G genv enc mem ty q0 path q" and p2: "place_of G' genv enc mem ty q0 path q'"
  shows "q' = q"
  using place_path_loc[OF rd rep nc gv p1] place_path_loc[OF rd rep nc gv p2] by auto

(* A component of a location in a mutable cell: a step that is no cast, from
   any place of the location, leads to the one place of the path without
   casts. *)
lemma loc_child:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and mut: "a \<in> FM_Mut fm"
    and po: "place_of G genv enc (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr v"
    and rd: "mem_read (MS_Mem ms) q (gsz genv enc ty) = Some bs"
    and ps: "path_step genv enc (MS_Mem ms) ty bs s = Some (ty1, bs1, l)" and sg: "step_get v s = Some v1"
    and nc: "\<not> is_cast s"
  shows "place_of UNIV genv enc (MS_Mem ms) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a))
           (strip_casts p @ [s]) (loc_ptr q l)"
    and "type_at_path genv (FM_Typing fm ! a) (strip_casts p @ [s]) = Some ty1"
    and "get_value_at_path (IS_Store st ! a) (strip_casts p @ [s]) = Inr v1"
    and "gnode (MS_Mem ms) ty1 (loc_ptr q l) v1 bs1"
    and "wr_reach (MS_Mem ms) ty1 v1 bs1 \<subseteq> wr_reach (MS_Mem ms) ty v bs"
proof -
  let ?T = "FM_Typing fm ! a" and ?rp = "region_ptr (FM_Regions fm ! a)" and ?v0 = "IS_Store st ! a"
  let ?M = "MS_Mem ms"
  from gnode_cell[OF fr mut] obtain bsc where n0: "gnode ?M ?T ?rp ?v0 bsc" by blast
  note rdc = gnodeD(1)[OF n0] and repc = gnodeD(2)[OF n0]
  from gnode_walk[OF n0 po gv] tp obtain bs0 where nd0: "gnode ?M ty q v bs0" by auto
  have "bs0 = bs" using gnodeD(1)[OF nd0] rd by simp
  note nd = nd0[unfolded this]
  have t1: "type_at_path genv ty [s] = Some ty1" using path_step_type[OF ps, of "[]"] by simp
  obtain bq oq where q: "q = MP_Addr bq oq" using rd by (cases q) (auto simp: mem_read_def)
  have pin: "ptr_in UNIV (loc_ptr q l)"
  proof (cases l)
    case (PL_Here o1)
    then show ?thesis unfolding q by simp
  next
    case (PL_Mem p')
    from path_step_Mem_read[OF ps[unfolded PL_Mem]] show ?thesis
      unfolding PL_Mem by (cases p') (auto simp: mem_read_def)
  qed
  have notcast: "\<not> (\<exists>elemTy dims dims'. ty = CoreTy_Array elemTy dims \<and> s = LVPath_ArrayCast dims')"
    using nc by auto
  have sp: "step_place UNIV genv enc ?M ty q s (loc_ptr q l)"
    unfolding step_place_other[OF notcast] using rd ps pin q by auto
  from gnode_step[OF nd sp t1 sg] obtain bs1x where n1: "gnode ?M ty1 (loc_ptr q l) v1 bs1x"
    and w1: "wr_reach ?M ty1 v1 bs1x \<subseteq> wr_reach ?M ty v bs" by blast
  from step_pathD[OF nd sp t1 sg nc gnodeD(1)[OF n1]] ps have "bs1x = bs1" by auto
  note n1' = n1[unfolded this] and w1' = w1[unfolded this]
  have po1: "place_of UNIV genv enc ?M ?T ?rp (p @ [s]) (loc_ptr q l)"
    unfolding place_of_snoc using place_of_mono[OF po subset_UNIV] tp sp t1 by blast
  have "get_value_at_path v [s] = Inr v1" unfolding get_value_at_path_Cons using sg by simp
  from get_value_at_path_appendI[OF gv this] have gv1: "get_value_at_path ?v0 (p @ [s]) = Inr v1" .
  have tp1: "type_at_path genv ?T (p @ [s]) = Some ty1" by (simp add: type_at_path_append tp t1)
  note N = norm_path_snoc[OF nc, of p]
  show "place_of UNIV genv enc ?M ?T ?rp (strip_casts p @ [s]) (loc_ptr q l)"
    using place_of_norm[OF repc rdc po1 gv1] unfolding N .
  show "type_at_path genv ?T (strip_casts p @ [s]) = Some ty1" using type_at_norm_path[OF tp1] unfolding N .
  show "get_value_at_path ?v0 (strip_casts p @ [s]) = Inr v1" using get_at_norm_path[OF gv1] unfolding N .
  show "gnode ?M ty1 (loc_ptr q l) v1 bs1" by (rule n1')
  show "wr_reach ?M ty1 v1 bs1 \<subseteq> wr_reach ?M ty v bs" by (rule w1')
qed

(* The type after casts: an array type with the same element type, whose
   dimensions the last cast gives (type_at_path checks their kind). *)
lemma casts_type:
  "\<forall>x \<in> set cs. is_cast x \<Longrightarrow> cs \<noteq> [] \<Longrightarrow> type_at_path genv tyk cs = Some tyt
   \<Longrightarrow> \<exists>e dimsk dimst. tyk = CoreTy_Array e dimsk \<and> tyt = CoreTy_Array e dimst \<and> array_dims_well_kinded dimst"
proof (induction cs arbitrary: tyk)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  from Cons.prems(1) obtain dims' where c: "c = LVPath_ArrayCast dims'" by (auto simp: is_cast_iff)
  from Cons.prems(3) obtain e dimsk where tyk: "tyk = CoreTy_Array e dimsk" and wk: "array_dims_well_kinded dims'"
    and rest: "type_at_path genv (CoreTy_Array e dims') cs = Some tyt"
    unfolding c by (cases tyk) (auto split: if_splits)
  show ?case
  proof (cases "cs = []")
    case True
    with rest have "tyt = CoreTy_Array e dims'" by simp
    then show ?thesis using tyk wk by blast
  next
    case False
    have "\<forall>x \<in> set cs. is_cast x" using Cons.prems(1) by simp
    from Cons.IH[OF this False rest] tyk show ?thesis by auto
  qed
qed

(* A walk of casts between descriptor types stays at the descriptor. *)
lemma desc_casts_same:
  assumes rd0: "mem_read mem qk (gsz genv enc (CoreTy_Array ety dimsk)) = Some bsk"
    and rep0: "rep_val genv enc hmap mem (CoreTy_Array ety dimsk) vk bsk" and nfk: "\<not> dims_all_fixed dimsk"
  shows "place_of G genv enc mem (CoreTy_Array ety dimsk) qk cs q1 \<Longrightarrow> \<forall>s \<in> set cs. is_cast s \<Longrightarrow> \<not> reads_on cs
         \<Longrightarrow> get_value_at_path vk cs = Inr v1
         \<Longrightarrow> q1 = qk \<and> (\<exists>dims. type_at_path genv (CoreTy_Array ety dimsk) cs = Some (CoreTy_Array ety dims)
                              \<and> \<not> dims_all_fixed dims \<and> length dims = length dimsk)"
proof (induction cs arbitrary: q1 v1 rule: rev_induct)
  case Nil
  then show ?case using nfk by simp
next
  case (snoc s xs)
  let ?tyk = "CoreTy_Array ety dimsk"
  from snoc.prems(2) obtain dimsL where s: "s = LVPath_ArrayCast dimsL" by (auto simp: is_cast_iff)
  from snoc.prems(1)[unfolded place_of_snoc] obtain q' ty' ty2 where pl': "place_of G genv enc mem ?tyk qk xs q'"
    and tp': "type_at_path genv ?tyk xs = Some ty'"
    and stp: "step_place G genv enc mem ty' q' s q1" and tps: "type_at_path genv ty' [s] = Some ty2" by blast
  from snoc.prems(4)[unfolded get_value_at_path_snoc] obtain v' where gv': "get_value_at_path vk xs = Inr v'"
    and sg: "step_get v' s = Some v1" by blast
  have casts: "\<forall>s \<in> set xs. is_cast s" using snoc.prems(2) by simp
  have nr: "\<not> reads_on xs" using snoc.prems(3) unfolding reads_on_def by auto
  have nfL: "\<not> dims_all_fixed dimsL" using snoc.prems(3) unfolding reads_on_def s by auto
  from snoc.IH[OF pl' casts nr gv'] tp' obtain dimsP where qe: "q' = qk" and ty': "ty' = CoreTy_Array ety dimsP"
    and nfP: "\<not> dims_all_fixed dimsP" and lenP: "length dimsP = length dimsk" by auto
  from tps[unfolded s ty'] have t2: "ty2 = CoreTy_Array ety dimsL" by (auto split: if_splits)
  from stp[unfolded ty' s step_place_cast] nfP nfL have q1: "q1 = q'" by simp
  from place_of_sound[OF venc rep0 rd0 pl' gv'] tp' obtain bs1 where
    rep1: "rep_val genv enc hmap mem ty' v' bs1" by auto
  from sg[unfolded s] obtain al' sizes elems where v': "v' = CV_Array al' sizes elems" by (cases v') auto
  from sg[unfolded s v'] have m': "sizes_match_dims sizes dimsL" by (auto split: if_splits)
  have m: "sizes_match_dims sizes dimsP" by (rule rep_val_Desc_E[OF rep1[unfolded ty' v'] nfP])
  have len: "length dimsL = length dimsP"
    using RepVal.sizes_match_dims_length[OF m] RepVal.sizes_match_dims_length[OF m'] by simp
  have "type_at_path genv ?tyk (xs @ [s]) = Some (CoreTy_Array ety dimsL)"
    using tp' tps t2 by (simp add: PlaceOf.type_at_path_append)
  then show ?case using q1 qe nfL len lenP by simp
qed

lemma path_prefix_snoc:
  assumes a: "path_prefix p (k @ [s])" and b: "\<not> path_prefix p k"
  shows "p = k @ [s]"
proof -
  have "\<not> length p \<le> length k"
  proof
    assume "length p \<le> length k"
    then have "take (length p) (k @ [s]) = take (length p) k" by simp
    with a b show False unfolding path_prefix_def by simp
  qed
  then have "take (length p) (k @ [s]) = k @ [s]" by simp
  with a show ?thesis unfolding path_prefix_def by simp
qed

lemma path_prefix_appendD: "path_prefix (x @ y) k \<Longrightarrow> path_prefix x k"
  unfolding path_prefix_def
proof -
  assume a: "take (length (x @ y)) k = x @ y"
  have "take (length x) k = take (length x) (take (length (x @ y)) k)" by (simp add: min_def)
  also have "\<dots> = x" unfolding a by simp
  finally show "take (length x) k = x" .
qed

lemma path_prefix_appendI: "path_prefix x r1 \<Longrightarrow> path_prefix x (r1 @ r2)"
  unfolding path_prefix_def
proof -
  assume a: "take (length x) r1 = x"
  have "length x \<le> length r1" using arg_cong[OF a, of length] by simp
  then show "take (length x) (r1 @ r2) = x" using a by simp
qed

lemma path_prefix_append_same: "path_prefix (k @ r) k \<Longrightarrow> r = []"
  unfolding path_prefix_def using arg_cong[of "take (length (k @ r)) k" "k @ r" length] by simp

end


(* When the body of the callee has returned, its relation and invariant hold
   for the callee's frame map fm', the Core state post and the MiniC state
   msb. call_leave (SimCallLeave.thy) wants the caller's relation and
   invariant for the same memory: the state msv (msb with the caller's
   variables), the Core state str that the call returns, and a frame map fmv
   of the caller: the cells of fm' that the caller has, the caller's bases,
   return region, targets and kept paths, and the caller's footprint with
   the blocks that the callee added. This theory derives them, with the
   frame clause from the state msE of the call and the bound on the write
   set.

   The setting is the entry of the callee (the locale call_entry,
   SimCallEnterInv.thy) with what the statement-list claim gives for the body
   (stmt_post in its Return branch), the state msE (the state ms1 of the call
   with the return buffer as the callee left it) and the three definitions. *)

locale call_exit = call_entry m cnames mainName prog enc P hmap d ctx cg fm fm0 fmn st stn ms1 ms0 f cf info
    tys args vs rvals svals avals rrs ifargs subst R W K F1 T k
  for m and cnames and mainName and prog and enc and P and hmap and d and ctx :: "'w MContext"
    and cg and fm and fm0 and fmn and st and stn and ms1 and ms0 and f and cf and info and tys and args and vs
    and rvals and svals and avals and rrs and ifargs and subst and R and W and K and F1 and T and k +
  fixes cg' cg'' :: CGEnv and fm' fmv :: FrameMap and post str :: "'w InterpState"
    and msb msE msv :: "'w MState"
  assumes efb: "ext_frame (frame_R fmn stn ms0 \<union> ret_range cg' fmn stn) (frame_X fmn stn ms0) ms0 msb"
    and fkb: "fm_kept fmn fm' (length (IS_Store stn))"
    and hpb: "FM_Heap fm' \<subseteq> FM_Heap fmn \<union> new_blocks ms0 msb"
    and lnb: "length (IS_Store stn) \<le> length (IS_Store post)"
    and frb: "frame_rel cg'' fm' post msb" and sib: "stmt_inv cg'' fm' post msb"
    and wlb: "wr_le ms0 (frame_R fm' post msb) (frame_X fm' post msb) (frame_R fmn stn ms0) (frame_X fmn stn ms0)"
    and spb: "static_parts_eq stn post"
    and gE: "MS_Globals msE = MS_Globals ms1" and lE: "MS_Locals msE = MS_Locals ms1"
    and sE: "MS_Stack msE = MS_Stack ms1" and wE: "MS_World msE = MS_World ms1"
    and nxE: "MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1)" and wfE: "mem_wf (MS_Mem msE)"
    and sameE: "\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and bufE: "\<forall>r. R = Some r \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) (fst r) = fmlookup (MM_Blocks (MS_Mem msb)) (fst r)"
    and msv: "msv = msb \<lparr> MS_Locals := MS_Locals ms1 \<rparr>"
    and str: "str = restore_scope st post"
    and fmv: "fmv = (fm_cut fm' (length (IS_Store st))) \<lparr> FM_Fun := FM_Fun fm, FM_Base := FM_Base fm,
                       FM_StoreBase := FM_StoreBase fm, FM_Ret := FM_Ret fm, FM_Wr := FM_Wr fm,
                       FM_Keep := FM_Keep fm,
                       FM_Foot := FM_Foot fm \<union> (FM_Foot fm' \<inter> {MM_Next (MS_Mem ms1)..}) \<rparr>"
begin

section \<open>The fields\<close>

lemma cv_fmv:
  shows "FM_Fun fmv = FM_Fun fm" and "FM_Base fmv = FM_Base fm" and "FM_StoreBase fmv = FM_StoreBase fm"
    and "FM_Ret fmv = FM_Ret fm" and "FM_Wr fmv = FM_Wr fm" and "FM_Keep fmv = FM_Keep fm"
    and "FM_Foot fmv = FM_Foot fm \<union> (FM_Foot fm' \<inter> {MM_Next (MS_Mem ms1)..})"
    and "FM_GRegion fmv = FM_GRegion fm'" and "FM_Heap fmv = FM_Heap fm'" and "FM_Alias fmv = FM_Alias fm'"
    and "FM_Mut fmv = FM_Mut fm' \<inter> {..<length (IS_Store st)}"
    and "FM_Typing fmv = take (length (IS_Store st)) (FM_Typing fm')"
    and "FM_Regions fmv = take (length (IS_Store st)) (FM_Regions fm')"
    and "FM_Bound fmv = take (length (IS_Store st)) (FM_Bound fm')"
  unfolding fmv by simp_all

(* The callee's exit frame map has the callee's fields. *)
lemma cv_fm':
  shows "FM_Fun fm' = f" and "FM_Base fm' = MM_Next (MS_Mem ms1)" and "FM_StoreBase fm' = length (IS_Store st)"
    and "FM_Ret fm' = R" and "FM_GRegion fm' = FM_GRegion fm" and "FM_Wr fm' = W" and "FM_Keep fm' = K"
    and "FM_Foot fmn \<subseteq> FM_Foot fm'"
  using fmk_fun[OF fkb] fmk_base[OF fkb] fmk_store_base[OF fkb] fmk_ret[OF fkb] fmk_gregion[OF fkb]
        fmk_wr[OF fkb] fmk_keep[OF fkb] fmk_foot[OF fkb]
  by (simp_all add: ce_fields)

lemma cv_n: "length (IS_Store st) \<le> length (IS_Store post)"
  using ce_len lnb by simp

(* The cells of the caller: the same type, region, bound, alias and
   mutability in the callee's exit frame map as in the caller's. *)
lemma cv_cell:
  assumes a: "a < length (IS_Store st)"
  shows "FM_Typing fm' ! a = FM_Typing fm ! a" and "FM_Regions fm' ! a = FM_Regions fm ! a"
    and "FM_Bound fm' ! a = FM_Bound fm ! a" and "FM_Alias fm' a = FM_Alias fm a"
    and "a \<in> FM_Mut fm' \<longleftrightarrow> a \<in> FM_Mut fm"
proof -
  have an: "a < length (IS_Store stn)" using a ce_len by simp
  have a0: "a < length (IS_Store (cleared st info tys))" using a by (simp add: cleared_def)
  note O = pg_old[OF pinv a0, unfolded fm0]
  show "FM_Typing fm' ! a = FM_Typing fm ! a" using fmk_typing[OF fkb an] O by simp
  show "FM_Regions fm' ! a = FM_Regions fm ! a" using fmk_regions[OF fkb an] O by simp
  show "FM_Bound fm' ! a = FM_Bound fm ! a" using fmk_bound[OF fkb an] O by simp
  show "FM_Alias fm' a = FM_Alias fm a" using fmk_alias[OF fkb an] O by simp
  show "a \<in> FM_Mut fm' \<longleftrightarrow> a \<in> FM_Mut fm" using fmk_mut[OF fkb an] by (simp add: ce_fields(1))
qed

lemma cv_lens:
  shows "length (FM_Typing fm') = length (IS_Store post)" and "length (FM_Regions fm') = length (IS_Store post)"
    and "length (FM_Bound fm') = length (IS_Store post)"
  using fr_cells[OF frb] unfolding cells_rep_def by blast+

lemma cv_cellv:
  assumes a: "a < length (IS_Store st)"
  shows "FM_Typing fmv ! a = FM_Typing fm ! a" and "FM_Regions fmv ! a = FM_Regions fm ! a"
    and "FM_Bound fmv ! a = FM_Bound fm ! a" and "FM_Alias fmv a = FM_Alias fm a"
    and "a \<in> FM_Mut fmv \<longleftrightarrow> a \<in> FM_Mut fm"
  using a cv_cell[OF a] by (simp_all add: cv_fmv)

lemma cv_str:
  shows "IS_Locals str = IS_Locals st" and "IS_Refs str = IS_Refs st"
    and "IS_ConstLocals str = IS_ConstLocals st" and "IS_TyArgs str = IS_TyArgs st"
    and "IS_Ghost str = IS_Ghost st" and "IS_Globals str = IS_Globals post" and "IS_World str = IS_World post"
    and "IS_Functions str = IS_Functions post"
    and "length (IS_Store str) = length (IS_Store st)"
  unfolding str using cv_n by simp_all

lemma cv_store: "a < length (IS_Store st) \<Longrightarrow> IS_Store str ! a = IS_Store post ! a"
  unfolding str by simp

lemma cv_globals: "IS_Globals post = IS_Globals st"
  using static_parts_eqD(1)[OF spb] ce_globals by simp

lemma cv_funs: "IS_Functions post = IS_Functions st"
  using static_parts_eqD(2)[OF spb] fold_process_one_arg_preserves_globals_funs[OF fold]
  by (simp add: cleared_def)

lemma cv_var_loc: "var_loc str x = var_loc st x"
  unfolding var_loc_def cv_str cv_globals ..

lemma cv_cell_loc: "a < length (IS_Store st) \<Longrightarrow> cell_loc fmv a path = cell_loc fm a path"
  unfolding cell_loc_def by (simp add: cv_cellv split: option.splits)

lemma cv_cell_range: "a < length (IS_Store st) \<Longrightarrow> cell_range fmv a = cell_range fm a"
  unfolding cell_range_def by (simp add: cv_cellv)

lemma cv_loc_root:
  assumes "var_loc st x = Some loc"
  shows "loc_root fmv loc = loc_root fm loc"
proof (cases loc)
  case (CL_Cell a p)
  have "a < length (IS_Store st)" by (rule var_loc_cell_bound[OF fr_matches[OF fr] assms[unfolded CL_Cell]])
  then show ?thesis unfolding CL_Cell by (simp add: cv_cell_loc)
next
  case (CL_Global g)
  show ?thesis unfolding CL_Global by (simp add: cv_fmv cv_fm')
qed

lemma cv_next: "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms0)" "MM_Next (MS_Mem ms0) \<le> MM_Next (MS_Mem msb)"
  using ce_next ef_next[OF efb] by simp_all

lemma cv_foot: "FM_Foot fm \<subseteq> FM_Foot fmv"
  by (simp add: cv_fmv)


section \<open>The caller's invariant in the state of the call, and its frame clause\<close>

lemma cv_RRb: "\<forall>p n b off. (p, n) \<in> ret_range cg' fmn stn \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
  unfolding ret_range_def ce_fields(6) by (auto simp: region_ptr_def split: option.splits)

lemmas cv_ci = ce_caller_inv[OF gE lE sE wE nxE wfE sameE]

lemma cv_frE: "frame_rel cg fm st msE" by (rule cv_ci(1))
lemma cv_siE: "stmt_inv cg fm st msE" by (rule cv_ci(2))
lemma cv_RE: "frame_R fm st msE = frame_R fm st ms1" by (rule cv_ci(3))
lemma cv_XE: "frame_X fm st msE = frame_X fm st ms1" by (rule cv_ci(4))

(* The callee's final state with the caller's variables and stack list is a
   state that the caller's frame clause allows from msE. *)
lemma cv_up:
  "ext_frame (frame_R fm st msE) (frame_X fm st msE) msE
     (msb \<lparr> MS_Locals := MS_Locals ms1, MS_Stack := MS_Stack msE \<rparr>)"
  unfolding cv_RE cv_XE by (rule ce_ext_up[OF efb cv_RRb sameE bufE nxE gE lE])

lemma cv_msv_stack: "msv \<lparr> MS_Stack := MS_Stack msE \<rparr> = msb \<lparr> MS_Locals := MS_Locals ms1, MS_Stack := MS_Stack msE \<rparr>"
  unfolding msv by simp

lemma cv_up': "ext_frame (frame_R fm st msE \<union> ret_range cg fm st) (frame_X fm st msE) msE
                 (msv \<lparr> MS_Stack := MS_Stack msE \<rparr>)"
  unfolding cv_msv_stack by (rule ext_frame_mono[OF cv_up]) simp_all

(* So what the caller's variables say holds there. *)
lemma cv_aux: "aux_rel cg fm st msE msv"
  using aux_stableD(1)[OF cv_siE cv_up'] by simp

(* The frame clause from the state of the call, with the stack list empty,
   to the view: the stack list of the view is the callee's. *)
lemma cv_ext: "ext_frame (frame_R fm st msE) (frame_X fm st msE) (msE \<lparr> MS_Stack := [] \<rparr>) msv"
  unfolding ext_frame_def
proof (intro conjI)
  let ?N1 = "MM_Next (MS_Mem ms1)"
  note U = cv_up[unfolded ext_frame_def]
  show g: "MS_Globals msv = MS_Globals (msE \<lparr> MS_Stack := [] \<rparr>)"
    using ef_globals[OF efb] bp_globals[OF bp] gE by (simp add: msv)
  show "vars_le (msE \<lparr> MS_Stack := [] \<rparr>) msv"
    unfolding vars_le_def MiniCSemantics.lookup_var_def using g lE by (auto simp: msv split: option.splits)
  show "MM_Next (MS_Mem (msE \<lparr> MS_Stack := [] \<rparr>)) \<le> MM_Next (MS_Mem msv)"
    using cv_next nxE by (simp add: msv)
  show "frame_kept (frame_R fm st msE) (frame_X fm st msE) (MS_Mem (msE \<lparr> MS_Stack := [] \<rparr>)) (MS_Mem msv)"
    using U by (simp add: msv)
  show "mem_wf (MS_Mem (msE \<lparr> MS_Stack := [] \<rparr>)) \<longrightarrow> mem_wf (MS_Mem msv)"
    using ef_wf[OF efb ce_wf0] by (simp add: msv)
  \<comment> \<open>the stack list: the parameters' blocks, and what the body left on it\<close>
  from ef_stack[OF efb] obtain new where stkb: "MS_Stack msb = new @ MS_Stack ms0" and dn: "distinct new"
    and nw: "\<forall>b \<in> set new. MM_Next (MS_Mem ms0) \<le> b \<and> b < MM_Next (MS_Mem msb)
                \<and> fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None"
    by blast
  have stk0: "MS_Stack ms0 = rev [?N1 ..< ?N1 + length (fun_params cf info)]" using bp_stack[OF bp] by simp
  have nx0: "MM_Next (MS_Mem ms0) = ?N1 + length (fun_params cf info)" by (rule ce_next)
  have live0: "fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None" if b: "b \<in> set (MS_Stack ms0)" for b
  proof -
    from b obtain i where i: "i < length (fun_params cf info)" and be: "b = ?N1 + i"
      unfolding stk0 by (auto simp: nat_le_iff_add)
    from bp_new[OF bp i] have l0: "fmlookup (MM_Blocks (MS_Mem ms0)) b = Some (encode_val enc ((rvals @ svals @ avals) ! i))"
      unfolding be by simp
    have "b \<notin> FM_Foot fm" using fr_foot_below[OF fr] be by auto
    then have bX: "b \<notin> frame_X fmn stn ms0" using ce_X_old by blast
    from frame_kept_live[OF ef_kept[OF efb] l0 bX] show ?thesis by auto
  qed
  have d: "distinct (MS_Stack msb)" unfolding stkb using dn nw by (auto simp: stk0 nx0)
  have all: "\<forall>b \<in> set (MS_Stack msb). ?N1 \<le> b \<and> b < MM_Next (MS_Mem msb)
                \<and> fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None"
  proof
    fix b assume "b \<in> set (MS_Stack msb)"
    then have "b \<in> set new \<or> b \<in> set (MS_Stack ms0)" unfolding stkb by auto
    then show "?N1 \<le> b \<and> b < MM_Next (MS_Mem msb) \<and> fmlookup (MM_Blocks (MS_Mem msb)) b \<noteq> None"
    proof
      assume "b \<in> set new"
      with nw nx0 show ?thesis by auto
    next
      assume b0: "b \<in> set (MS_Stack ms0)"
      then have "?N1 \<le> b \<and> b < MM_Next (MS_Mem ms0)" unfolding stk0 nx0 by auto
      with live0[OF b0] cv_next(2) show ?thesis by auto
    qed
  qed
  show "\<exists>new. MS_Stack msv = new @ MS_Stack (msE \<lparr> MS_Stack := [] \<rparr>) \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem (msE \<lparr> MS_Stack := [] \<rparr>)) \<le> b \<and> b < MM_Next (MS_Mem msv)
                \<and> fmlookup (MM_Blocks (MS_Mem msv)) b \<noteq> None)"
    using d all by (intro exI[of _ "MS_Stack msb"]) (simp add: msv nxE)
qed


section \<open>The frame map\<close>

lemma cv_kept: "fm_kept fm fmv (length (IS_Store st))"
  unfolding fm_kept_def using cv_cellv by (simp add: cv_fmv cv_fm')

lemma cv_heap: "FM_Heap fmv \<subseteq> FM_Heap fm \<union> new_blocks msE msv"
proof -
  have "new_blocks ms0 msb \<subseteq> new_blocks msE msv" using cv_next by (auto simp: new_blocks_def nxE msv)
  with hpb show ?thesis by (auto simp: cv_fmv ce_fields(7))
qed


section \<open>What is protected has not changed\<close>

lemma cv_mem: "MS_Mem msv = MS_Mem msb" by (simp add: msv)

lemma cv_static:
  shows "IS_Globals post = IS_Globals st" and "IS_Functions post = IS_Functions st"
    and "IS_DataCtorsByType post = IS_DataCtorsByType st"
  using spb[unfolded static_parts_eq_def] fold_process_one_arg_preserves_globals_funs[OF fold]
  by (simp_all add: cleared_def)

(* A value that the caller's sharing clause protects in the state of the
   call: the view has the same bytes at its place and at every range that
   its representation reads. *)
lemma cv_frozen:
  assumes po: "prot_ok fm st msE ty v r" and va: "val_at (FM_Foot fm) msE (region_ptr r) ty v"
  shows "frozen (FM_Foot fm) (MS_Mem msE) (MS_Mem msv) ty v (region_ptr r)"
proof -
  have "frozen (FM_Foot fm) (MS_Mem msE) (MS_Mem (msv \<lparr> MS_Stack := MS_Stack msE \<rparr>)) ty v (region_ptr r)"
  proof (rule prot_frozen[OF po va cv_up'])
    fix p n b off assume "(p, n) \<in> ret_range cg fm st" and "p = MP_Addr b off"
    then show "b \<notin> FM_Foot fm" by (rule ret_range_out[OF si_ret[OF cv_siE]])
  qed
  then show ?thesis by simp
qed

(* So a value that the bytes at the place represent in the view reaches what
   the protected value reached, through the same ranges (the ranges are
   determined by the bytes). *)
lemma cv_same:
  assumes po: "prot_ok fm st msE ty v r" and va: "val_at (FM_Foot fm) msE (region_ptr r) ty v"
    and cr: "cell_rep genv enc hmap (MS_Mem msv) ty v' r"
  shows "cell_reach genv enc (MS_Mem msv) ty v' r = cell_reach genv enc (MS_Mem msE) ty v r"
    and "cell_ranges (MS_Mem msv) ty v' r = cell_ranges (MS_Mem msE) ty v r"
proof -
  from cv_frozen[OF po va] obtain bs where
        pin: "ptr_in (FM_Foot fm) (region_ptr r)"
    and rd0: "mem_read (MS_Mem msE) (region_ptr r) (gsz genv enc ty) = Some bs"
    and rd1: "mem_read (MS_Mem msv) (region_ptr r) (gsz genv enc ty) = Some bs"
    and rep0: "rep_val genv enc hmap (MS_Mem msE) ty v bs" and rep1: "rep_val genv enc hmap (MS_Mem msv) ty v bs"
    and rb: "reach_blocks genv enc (MS_Mem msE) ty v bs \<subseteq> FM_Foot fm"
    and ag: "ranges_agree (MS_Mem msE) (MS_Mem msv)
               (insert (region_ptr r, gsz genv enc ty) (reach_ranges genv enc (MS_Mem msE) ty v bs))"
    and rr: "reach_ranges genv enc (MS_Mem msv) ty v bs = reach_ranges genv enc (MS_Mem msE) ty v bs"
    and rbe: "reach_blocks genv enc (MS_Mem msv) ty v bs = reach_blocks genv enc (MS_Mem msE) ty v bs"
    by (rule frozenE)
  from cr obtain bs' where rb': "region_bytes genv enc (MS_Mem msv) ty r = Some bs'"
    and rep': "rep_val genv enc hmap (MS_Mem msv) ty v' bs'" unfolding cell_rep_def by blast
  have bb: "bs' = bs" using rb' rd1 unfolding region_bytes_def by simp
  have r1: "reach_ranges genv enc (MS_Mem msv) ty v' bs = reach_ranges genv enc (MS_Mem msv) ty v bs"
    by (rule reach_ranges_bytes[OF venc genv_tags rep'[unfolded bb] rep1])
  have rbv: "region_bytes genv enc (MS_Mem msv) ty r = Some bs" unfolding region_bytes_def by (rule rd1)
  have rbE: "region_bytes genv enc (MS_Mem msE) ty r = Some bs" unfolding region_bytes_def by (rule rd0)
  show "cell_ranges (MS_Mem msv) ty v' r = cell_ranges (MS_Mem msE) ty v r"
    unfolding cell_ranges_def rbv rbE using r1 rr by simp
  have "reach_blocks genv enc (MS_Mem msv) ty v' bs = reach_blocks genv enc (MS_Mem msv) ty v bs"
    unfolding reach_ranges_blocks r1 ..
  then show "cell_reach genv enc (MS_Mem msv) ty v' r = cell_reach genv enc (MS_Mem msE) ty v r"
    unfolding cell_reach_def rbv rbE using rbe by simp
qed

(* A cell of the caller, in the callee's final memory. *)
lemma cv_cell_rep:
  assumes a: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
  shows "cell_rep genv enc hmap (MS_Mem msv) (FM_Typing fm ! a) (IS_Store post ! a) (FM_Regions fm ! a)"
proof -
  have ap: "a < length (IS_Store post)" using a cv_n by simp
  have al': "FM_Alias fm' a = None" using cv_cell(4)[OF a] al by simp
  show ?thesis using cells_rep_cell[OF fr_cells[OF frb] ap al'] unfolding cv_cell[OF a] cv_mem .
qed

(* A const cell that has bytes of its own. *)
lemma cv_const:
  assumes c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fm" and al: "FM_Alias fm c = None"
  shows "cell_reach genv enc (MS_Mem msv) (FM_Typing fm ! c) (IS_Store post ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem msE) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    and "cell_ranges (MS_Mem msv) (FM_Typing fm ! c) (IS_Store post ! c) (FM_Regions fm ! c)
         = cell_ranges (MS_Mem msE) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
proof -
  have po: "prot_ok fm st msE (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using si_share[OF cv_siE] c nm al unfolding share_ok_def by blast
  note va = frame_rel_cell[OF cv_frE c al]
  note cr = cv_cell_rep[OF c al]
  show "cell_reach genv enc (MS_Mem msv) (FM_Typing fm ! c) (IS_Store post ! c) (FM_Regions fm ! c)
         = cell_reach genv enc (MS_Mem msE) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    by (rule cv_same(1)[OF po va cr])
  show "cell_ranges (MS_Mem msv) (FM_Typing fm ! c) (IS_Store post ! c) (FM_Regions fm ! c)
         = cell_ranges (MS_Mem msE) (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    by (rule cv_same(2)[OF po va cr])
qed

(* A global. *)
lemma cv_global_rep:
  assumes g: "fmlookup (IS_Globals st) g = Some v" and gt: "fmlookup (TE_GlobalVars genv) g = Some ty"
  shows "cell_rep genv enc hmap (MS_Mem msv) ty v (FM_GRegion fm g)"
  using fr_globals[OF frb] g gt unfolding globals_rep_def cv_globals cv_fm'(5) cv_mem by fastforce

lemma cv_global:
  assumes g: "fmlookup (IS_Globals st) g = Some v" and gt: "fmlookup (TE_GlobalVars genv) g = Some ty"
  shows "cell_reach genv enc (MS_Mem msv) ty v (FM_GRegion fm g)
         = cell_reach genv enc (MS_Mem msE) ty v (FM_GRegion fm g)"
    and "cell_ranges (MS_Mem msv) ty v (FM_GRegion fm g) = cell_ranges (MS_Mem msE) ty v (FM_GRegion fm g)"
proof -
  have po: "prot_ok fm st msE ty v (FM_GRegion fm g)"
    using si_share[OF cv_siE] g gt unfolding share_ok_def by blast
  note va = frame_rel_global[OF cv_frE g gt]
  note cr = cv_global_rep[OF g gt]
  show "cell_reach genv enc (MS_Mem msv) ty v (FM_GRegion fm g)
         = cell_reach genv enc (MS_Mem msE) ty v (FM_GRegion fm g)"
    by (rule cv_same(1)[OF po va cr])
  show "cell_ranges (MS_Mem msv) ty v (FM_GRegion fm g) = cell_ranges (MS_Mem msE) ty v (FM_GRegion fm g)"
    by (rule cv_same(2)[OF po va cr])
qed


section \<open>The relation\<close>

lemma cv_cells_rep: "cells_rep fmv str msv"
  unfolding cells_rep_def
proof (intro conjI allI impI)
  show "length (FM_Regions fmv) = length (IS_Store str)" and "length (FM_Typing fmv) = length (IS_Store str)"
    and "length (FM_Bound fmv) = length (IS_Store str)"
    using cv_lens cv_n by (simp_all add: cv_fmv cv_str)
next
  fix a assume a0: "a < length (IS_Store str)" and al0: "FM_Alias fmv a = None"
  from a0 have a: "a < length (IS_Store st)" by (simp add: cv_str)
  from al0 have al: "FM_Alias fm a = None" by (simp add: cv_cellv[OF a])
  show "cell_rep genv enc hmap (MS_Mem msv) (FM_Typing fmv ! a) (IS_Store str ! a) (FM_Regions fmv ! a)"
    unfolding cv_cellv[OF a] cv_store[OF a] by (rule cv_cell_rep[OF a al])
qed

lemma cv_globals_rep: "globals_rep genv enc hmap (MS_Mem msv) (IS_Globals str) (FM_GRegion fmv)"
  using fr_globals[OF frb] by (simp add: cv_mem cv_str cv_fmv)

lemma cv_heap_foot: "FM_Heap fm' \<subseteq> FM_Foot fmv"
proof
  fix b assume b: "b \<in> FM_Heap fm'"
  with hpb have "b \<in> FM_Heap fm \<or> b \<in> new_blocks ms0 msb" by (auto simp: ce_fields(7))
  then show "b \<in> FM_Foot fmv"
  proof
    assume "b \<in> FM_Heap fm"
    with fr_heap_foot[OF fr] show ?thesis by (auto simp: cv_fmv)
  next
    assume "b \<in> new_blocks ms0 msb"
    then have "MM_Next (MS_Mem ms1) \<le> b" using cv_next(1) by (simp add: new_blocks_def)
    with b fr_heap_foot[OF frb] show ?thesis by (auto simp: cv_fmv)
  qed
qed

(* What a cell of the caller reaches in the view is in the view's footprint:
   heap blocks for a mutable cell, what it reached at the call for a const
   cell. *)
lemma cv_reach_foot:
  assumes a: "a < length (IS_Store st)" and al: "FM_Alias fm a = None"
  shows "cell_reach genv enc (MS_Mem msv) (FM_Typing fm ! a) (IS_Store post ! a) (FM_Regions fm ! a) \<subseteq> FM_Foot fmv"
proof (cases "a \<in> FM_Mut fm")
  case False
  show ?thesis unfolding cv_const(1)[OF a False al]
    using foot_ok_cell_reach[OF fr_foot[OF cv_frE] a al] cv_foot by blast
next
  case True
  have am: "a \<in> FM_Mut fm'" using True cv_cell(5)[OF a] by simp
  from fr_owned[OF frb] am
  have "cell_reach genv enc (MS_Mem msb) (FM_Typing fm' ! a) (IS_Store post ! a) (FM_Regions fm' ! a) \<subseteq> FM_Heap fm'"
    unfolding mut_owned_def by blast
  then have "cell_reach genv enc (MS_Mem msv) (FM_Typing fm ! a) (IS_Store post ! a) (FM_Regions fm ! a) \<subseteq> FM_Heap fm'"
    unfolding cv_cell[OF a] cv_mem .
  with cv_heap_foot show ?thesis by blast
qed

lemma cv_foot_ok: "foot_ok fmv str msv"
  unfolding foot_ok_def
proof (intro conjI allI impI)
  show "FM_Foot fmv \<subseteq> {..<MM_Next (MS_Mem msv)}"
    using fr_foot_below[OF fr] fr_foot_below[OF frb] cv_next by (auto simp: cv_fmv cv_mem)
next
  fix a assume a0: "a < length (IS_Store str)" and al0: "FM_Alias fmv a = None"
  from a0 have a: "a < length (IS_Store st)" by (simp add: cv_str)
  from al0 have al: "FM_Alias fm a = None" by (simp add: cv_cellv[OF a])
  show "fst (FM_Regions fmv ! a) \<in> FM_Foot fmv"
    unfolding cv_cellv(2)[OF a] using foot_ok_cell[OF fr_foot[OF fr] a al] cv_foot by blast
  show "cell_reach genv enc (MS_Mem msv) (FM_Typing fmv ! a) (IS_Store str ! a) (FM_Regions fmv ! a) \<subseteq> FM_Foot fmv"
    unfolding cv_cellv[OF a] cv_store[OF a] by (rule cv_reach_foot[OF a al])
next
  fix g v ty assume g0: "fmlookup (IS_Globals str) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
  from g0 have g: "fmlookup (IS_Globals st) g = Some v" by (simp add: cv_str cv_globals)
  show "fst (FM_GRegion fmv g) \<in> FM_Foot fmv"
    using foot_ok_global[OF fr_foot[OF fr] g ty] by (simp add: cv_fmv cv_fm')
  have "cell_reach genv enc (MS_Mem msv) ty v (FM_GRegion fm g) \<subseteq> FM_Foot fmv"
    unfolding cv_global(1)[OF g ty] using foot_ok_global_reach[OF fr_foot[OF cv_frE] g ty] cv_foot by blast
  then show "cell_reach genv enc (MS_Mem msv) ty v (FM_GRegion fmv g) \<subseteq> FM_Foot fmv"
    by (simp add: cv_fmv(8) cv_fm'(5))
qed

lemma cv_heap_ok: "heap_ok fmv str msv"
  unfolding heap_ok_def
proof (intro conjI allI impI)
  show "FM_Heap fmv \<subseteq> {..<MM_Next (MS_Mem msv)}"
    using heap_ok_below[OF fr_heap[OF frb]] by (simp add: cv_fmv cv_mem)
next
  fix a assume a0: "a < length (IS_Store str)"
  from a0 have a: "a < length (IS_Store st)" by (simp add: cv_str)
  have ap: "a < length (IS_Store post)" using a cv_n by simp
  show "FM_Bound fmv ! a \<le> MM_Next (MS_Mem msv)"
    using heap_ok_bound[OF fr_heap[OF frb] ap] a by (simp add: cv_fmv cv_mem)
next
  fix a assume a0: "a < length (IS_Store str)" and al0: "FM_Alias fmv a = None"
  from a0 have a: "a < length (IS_Store st)" by (simp add: cv_str)
  have ap: "a < length (IS_Store post)" using a cv_n by simp
  from al0 have al': "FM_Alias fm' a = None" by (simp add: cv_fmv)
  show "cell_reach genv enc (MS_Mem msv) (FM_Typing fmv ! a) (IS_Store str ! a) (FM_Regions fmv ! a)
        \<subseteq> FM_Heap fmv \<union> {..<FM_Bound fmv ! a}"
    using heap_ok_cell[OF fr_heap[OF frb] ap al'] a by (simp add: cv_fmv cv_mem cv_store[OF a])
next
  fix g v ty assume g0: "fmlookup (IS_Globals str) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
  from g0 have g: "fmlookup (IS_Globals st) g = Some v" by (simp add: cv_str cv_globals)
  show "fst (FM_GRegion fmv g) < FM_Base fmv"
    using heap_ok_global[OF fr_heap[OF fr] g ty] by (simp add: cv_fmv cv_fm')
  have "cell_reach genv enc (MS_Mem msv) ty v (FM_GRegion fm g) \<subseteq> {..<FM_Base fm}"
    unfolding cv_global(1)[OF g ty] by (rule heap_ok_global_reach[OF fr_heap[OF cv_frE] g ty])
  then show "cell_reach genv enc (MS_Mem msv) ty v (FM_GRegion fmv g) \<subseteq> {..<FM_Base fmv}"
    by (simp add: cv_fmv cv_fm'(5))
qed

lemma cv_mut_owned: "mut_owned fmv str msv"
proof -
  note mo = fr_owned[OF frb]
  {
  fix a assume "a \<in> FM_Mut fmv"
  then have a: "a < length (IS_Store st)" and am: "a \<in> FM_Mut fm'" by (simp_all add: cv_fmv)
  note al = mut_plain[OF mo am]
  from mo am
  have X: "is_complete_type (FM_Typing fm' ! a)
           \<and> cell_owned genv enc (MS_Mem msb) (FM_Typing fm' ! a) (IS_Store post ! a) (FM_Regions fm' ! a)
           \<and> cell_reach genv enc (MS_Mem msb) (FM_Typing fm' ! a) (IS_Store post ! a) (FM_Regions fm' ! a) \<subseteq> FM_Heap fm'
           \<and> (\<forall>g v. fmlookup (IS_Globals post) g = Some v \<longrightarrow>
                fst (FM_Regions fm' ! a) \<noteq> fst (FM_GRegion fm' g)
                \<and> fst (FM_GRegion fm' g)
                    \<notin> cell_reach genv enc (MS_Mem msb) (FM_Typing fm' ! a) (IS_Store post ! a) (FM_Regions fm' ! a))"
    unfolding mut_owned_def by blast
  have "a < length (IS_Store str)
        \<and> FM_Alias fmv a = None \<and> is_complete_type (FM_Typing fmv ! a)
        \<and> cell_owned genv enc (MS_Mem msv) (FM_Typing fmv ! a) (IS_Store str ! a) (FM_Regions fmv ! a)
        \<and> cell_reach genv enc (MS_Mem msv) (FM_Typing fmv ! a) (IS_Store str ! a) (FM_Regions fmv ! a) \<subseteq> FM_Heap fmv
        \<and> (\<forall>g v. fmlookup (IS_Globals str) g = Some v \<longrightarrow>
              fst (FM_Regions fmv ! a) \<noteq> fst (FM_GRegion fmv g)
              \<and> fst (FM_GRegion fmv g)
                  \<notin> cell_reach genv enc (MS_Mem msv) (FM_Typing fmv ! a) (IS_Store str ! a) (FM_Regions fmv ! a))"
    using X a al by (simp add: cv_fmv cv_str cv_store[OF a] cv_mem)
  } note A = this
  {
  fix a a' assume "a \<in> FM_Mut fmv" and "a' \<in> FM_Mut fmv" and ne: "a \<noteq> a'"
  then have a: "a < length (IS_Store st)" and am: "a \<in> FM_Mut fm'"
    and a': "a' < length (IS_Store st)" and am': "a' \<in> FM_Mut fm'"
    by (simp_all add: cv_fmv)
  have "regions_disjoint (FM_Regions fmv ! a) (gsz genv enc (FM_Typing fmv ! a))
                         (FM_Regions fmv ! a') (gsz genv enc (FM_Typing fmv ! a'))
        \<and> cell_reach genv enc (MS_Mem msv) (FM_Typing fmv ! a) (IS_Store str ! a) (FM_Regions fmv ! a)
          \<inter> cell_reach genv enc (MS_Mem msv) (FM_Typing fmv ! a') (IS_Store str ! a') (FM_Regions fmv ! a') = {}
        \<and> fst (FM_Regions fmv ! a)
            \<notin> cell_reach genv enc (MS_Mem msv) (FM_Typing fmv ! a') (IS_Store str ! a') (FM_Regions fmv ! a')"
    using mo[unfolded mut_owned_def, THEN conjunct2, rule_format, OF am am' ne] a a'
    by (simp add: cv_fmv cv_store[OF a] cv_store[OF a'] cv_mem)
  } note B = this
  show ?thesis unfolding mut_owned_def using A B by blast
qed

lemma cv_alias_ok: "alias_ok fmv str"
  unfolding alias_ok_def
proof (intro allI impI)
  fix a r ty p assume a0: "a < length (IS_Store str)" and al0: "FM_Alias fmv a = Some (r, ty, p)"
  from a0 have a: "a < length (IS_Store st)" by (simp add: cv_str)
  have ap: "a < length (IS_Store post)" using a cv_n by simp
  from al0 have al: "FM_Alias fm' a = Some (r, ty, p)" by (simp add: cv_fmv)
  from fr_alias[OF frb, unfolded alias_ok_def, rule_format, OF ap al]
  obtain v0 where T: "type_at_path genv ty p = Some (FM_Typing fm' ! a)"
    and V: "get_value_at_path v0 p = Inr (IS_Store post ! a)"
    and D: "(\<exists>c < a. FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                    \<and> r = FM_Regions fm' ! c \<and> ty = FM_Typing fm' ! c \<and> v0 = IS_Store post ! c)
            \<or> (\<exists>g. fmlookup (IS_Globals post) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                   \<and> r = FM_GRegion fm' g)"
    by (elim exE conjE)
  have D': "(\<exists>c < a. FM_Alias fmv c = None \<and> c \<notin> FM_Mut fmv
                    \<and> r = FM_Regions fmv ! c \<and> ty = FM_Typing fmv ! c \<and> v0 = IS_Store str ! c)
            \<or> (\<exists>g. fmlookup (IS_Globals str) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                   \<and> r = FM_GRegion fmv g)"
    using D
  proof
    assume "\<exists>c < a. FM_Alias fm' c = None \<and> c \<notin> FM_Mut fm'
                    \<and> r = FM_Regions fm' ! c \<and> ty = FM_Typing fm' ! c \<and> v0 = IS_Store post ! c"
    then obtain c where c: "c < a" and C: "FM_Alias fm' c = None" "c \<notin> FM_Mut fm'"
      "r = FM_Regions fm' ! c" "ty = FM_Typing fm' ! c" "v0 = IS_Store post ! c" by blast
    from c a have cn: "c < length (IS_Store st)" by simp
    have "FM_Alias fmv c = None \<and> c \<notin> FM_Mut fmv
          \<and> r = FM_Regions fmv ! c \<and> ty = FM_Typing fmv ! c \<and> v0 = IS_Store str ! c"
      using C cn by (simp add: cv_fmv cv_store[OF cn])
    with c show ?thesis by blast
  next
    assume "\<exists>g. fmlookup (IS_Globals post) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                \<and> r = FM_GRegion fm' g"
    then show ?thesis by (simp add: cv_str cv_fmv)
  qed
  have e: "FM_Typing fmv ! a = FM_Typing fm' ! a" using a by (simp add: cv_fmv)
  show "type_at_path genv ty p = Some (FM_Typing fmv ! a)
        \<and> (\<exists>v0. get_value_at_path v0 p = Inr (IS_Store str ! a)
             \<and> ((\<exists>c < a. FM_Alias fmv c = None \<and> c \<notin> FM_Mut fmv
                         \<and> r = FM_Regions fmv ! c \<and> ty = FM_Typing fmv ! c \<and> v0 = IS_Store str ! c)
                \<or> (\<exists>g. fmlookup (IS_Globals str) g = Some v0 \<and> fmlookup (TE_GlobalVars genv) g = Some ty
                       \<and> r = FM_GRegion fmv g)))"
    using T V D' unfolding e cv_store[OF a] by blast
qed

(* The store typing of the caller comes back. *)
lemma cv_typing: "FM_Typing fmv = FM_Typing fm"
proof (rule nth_equalityI)
  show "length (FM_Typing fmv) = length (FM_Typing fm)"
    using cv_lens(1) cv_n cells_rep_typing[OF fr_cells[OF fr]] by (simp add: cv_fmv)
next
  fix i assume "i < length (FM_Typing fmv)"
  then have "i < length (IS_Store st)" by (simp add: cv_fmv)
  then show "FM_Typing fmv ! i = FM_Typing fm ! i" by (rule cv_cellv(1))
qed

lemma cv_matches: "state_matches_env str (CG_TyEnv cg) (FM_Typing fmv)"
proof -
  have "take (length (IS_Store st)) (FM_Typing fm') = FM_Typing fm" using cv_typing by (simp add: cv_fmv)
  then have "FM_Typing fm' = FM_Typing fm @ drop (length (IS_Store st)) (FM_Typing fm')"
    by (metis append_take_drop_id)
  then have ext: "storeTyping_extends (FM_Typing fm) (FM_Typing fm')"
    unfolding storeTyping_extends_def by blast
  have dc: "TE_DataCtors (CG_TyEnv cg) = TE_DataCtors (CG_TyEnv cg'')"
    using same_tablesD(2)[OF fr_tables[OF fr]] same_tablesD(2)[OF fr_tables[OF frb]] by simp
  have dt: "TE_Datatypes (CG_TyEnv cg) = TE_Datatypes (CG_TyEnv cg'')"
    using same_tablesD(1)[OF fr_tables[OF fr]] same_tablesD(1)[OF fr_tables[OF frb]] by simp
  show ?thesis
    unfolding cv_typing str
    by (rule restore_scope_sound[OF fr_matches[OF fr] fr_matches[OF frb] ext cv_static dc dt])
qed

lemma cv_vars: "vars_rel cg fmv str msv"
  by (rule se_vars_rel_transfer[OF ar_vars[OF cv_aux] cv_var_loc cv_str(4) cv_foot cv_loc_root])

lemma cv_sizes: "sizes_rel cg fmv str msv"
  by (rule se_sizes_rel_transfer[OF ar_sizes[OF cv_aux] cv_str(4) cv_foot cv_fmv(1)])

theorem cv_frame_rel: "frame_rel cg fmv str msv"
proof -
  have world: "IS_World str = MS_World msv" using fr_world[OF frb] by (simp add: cv_str msv)
  have mode: "IS_Ghost str = NotGhost" using fr_mode[OF fr] by (simp add: cv_str)
  have tc: "typesubst_complete (IS_TyArgs str)" using fr_tyargs_complete[OF fr] by (simp add: cv_str)
  have tm: "\<forall>ty \<in> fmran' (IS_TyArgs str). math_free ty" using fr_tyargs_math_free[OF fr] by (simp add: cv_str)
  have funs: "funs_rel str" by (rule funs_rel_cong[OF fr_funs[OF fr]]) (simp add: cv_str cv_funs)
  have gv: "gvars_ok fmv msv"
    by (rule gvars_ok_cong[OF fr_gvars[OF fr]])
       (simp_all add: msv ef_globals[OF efb] bp_globals[OF bp] cv_fmv cv_fm')
  have hf: "FM_Heap fmv \<subseteq> FM_Foot fmv" using cv_heap_foot by (simp add: cv_fmv(9))
  have wf: "mem_wf (MS_Mem msv)" using fr_mem_wf[OF frb] by (simp add: cv_mem)
  show ?thesis
    unfolding frame_rel_def
    using fr_wf[OF fr] fr_tables[OF fr] fr_notghost_fun[OF fr] cv_matches mode tc tm world wf
      cv_cells_rep cv_globals_rep cv_foot_ok cv_mut_owned cv_vars cv_sizes fr_ret[OF fr] cv_heap_ok
      cv_alias_ok funs gv hf
    by - (intro conjI; assumption)
qed


section \<open>The invariant: the clauses that read the frame map and the store\<close>

lemma cv_mut: "FM_Mut fmv = FM_Mut fm"
proof (rule set_eqI)
  fix a show "a \<in> FM_Mut fmv \<longleftrightarrow> a \<in> FM_Mut fm"
  proof (cases "a < length (IS_Store st)")
    case True
    then show ?thesis by (rule cv_cellv(5))
  next
    case False
    then show ?thesis using ce_mut_lt[of a] by (auto simp: cv_fmv(11))
  qed
qed

lemma cv_own: "fm_own fmv str = fm_own fm st"
  unfolding fm_own_def cv_mut cv_fmv(3) cv_str(9) ..

lemma cv_tags: "wr_tags fmv str = wr_tags fm st"
  unfolding wr_tags_def cv_own cv_fmv(5) ..

lemma cv_env_wr: "env_wr fmv str"
  using si_env[OF si] unfolding env_wr_def cv_own cv_str cv_fmv(5) cv_mut .

(* A kept path of the callee is a valid path when the callee returns: the
   caller's targets and kept paths are among them. *)
lemma cv_keep_post:
  assumes "(a, p) \<in> K"
  shows "\<exists>v. get_value_at_path (IS_Store post ! a) p = Inr v"
  by (rule keep_okD(2)[OF si_keep[OF sib] assms[folded cv_fm'(7)]])

lemma cv_targets_ok: "targets_ok fmv str"
proof (rule se_targets_okI)
  fix a p q assume t: "(a, p, q) \<in> FM_Wr fmv"
  then have t0: "(a, p, q) \<in> FM_Wr fm" by (simp add: cv_fmv(5))
  note tgs = si_targets[OF si]
  have a: "a < length (IS_Store st)" by (rule target_facts(2)[OF fr si t0])
  from se_tg_path[OF tgs t0] obtain ty where tp: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
    and ok: "is_complete_type ty
             \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
    by blast
  have "(a, p) \<in> K" unfolding K using t0 by blast
  from cv_keep_post[OF this] obtain v' where gv: "get_value_at_path (IS_Store post ! a) p = Inr v'" by blast
  show "a < FM_StoreBase fmv \<and> a \<in> FM_Mut fmv \<and> ptr_in {..<FM_Base fmv} q
        \<and> (\<exists>ty v. type_at_path genv (FM_Typing fmv ! a) p = Some ty
              \<and> (is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy))
              \<and> get_value_at_path (IS_Store str ! a) p = Inr v)"
    unfolding cv_fmv(2,3) cv_mut cv_cellv(1)[OF a] cv_store[OF a]
    using se_tg_base[OF tgs t0] se_tg_mut[OF tgs t0] se_tg_ptr[OF tgs t0] tp ok gv by blast
next
  fix a p q p' q' assume "(a, p, q) \<in> FM_Wr fmv" and "(a, p', q') \<in> FM_Wr fmv" and "(p, q) \<noteq> (p', q')"
  then show "\<not> lvalues_alias (a, p) (a, p')"
    using se_tg_alias[OF si_targets[OF si]] unfolding cv_fmv(5) by blast
qed

lemma cv_keep: "keep_ok fmv str"
  unfolding keep_ok_def
proof (rule ballI)
  fix x assume xk: "x \<in> FM_Keep fmv"
  obtain a p where x: "x = (a, p)" by (cases x)
  from xk have k0: "(a, p) \<in> FM_Keep fm" by (simp add: cv_fmv(6) x)
  note KD = keep_okD[OF si_keep[OF si] k0]
  have a: "a < length (IS_Store st)" using KD(1) si_store_base[OF si] by simp
  have "(a, p) \<in> K" unfolding K using k0 by blast
  from cv_keep_post[OF this] have v: "\<exists>v. get_value_at_path (IS_Store str ! a) p = Inr v" unfolding cv_store[OF a] .
  have w: "\<forall>pt q. (a, pt, q) \<in> FM_Wr fm \<longrightarrow> (\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt)"
    using KD(3) by blast
  show "case x of (a, p) \<Rightarrow>
          a < FM_StoreBase fmv \<and> (\<exists>v. get_value_at_path (IS_Store str ! a) p = Inr v)
          \<and> (\<forall>pt q. (a, pt, q) \<in> FM_Wr fmv \<longrightarrow> (\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt))"
    unfolding x prod.case cv_fmv(3,5) using KD(1) v w by blast
qed

lemma cv_ret_range: "ret_range cg fmv str = ret_range cg fm st"
  by (rule ret_range_cong) (simp_all add: cv_fmv cv_str)

(* The caller's own return buffer is as it was: it is in no block that the
   callee may change. *)
lemma cv_ret_buf: "ret_buf_ok cg fmv str msv"
proof (rule ret_buf_okI)
  show "\<forall>r. FM_Ret fmv = Some r \<longrightarrow> fst r < FM_Base fmv \<and> fst r \<notin> FM_Foot fmv"
    using ret_buf_ok_out[OF si_ret[OF si]] si_base[OF si] by (auto simp: cv_fmv)
next
  assume rk: "CG_Ret cg = RK_Buf"
  let ?n = "gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg)))"
  from ret_buf_okD[OF si_ret[OF si] rk] obtain r where r: "FM_Ret fm = Some r" and b: "fst r < FM_Base fm"
    and nh: "fst r \<notin> FM_Heap fm" and nf: "fst r \<notin> FM_Foot fm"
    and pr: "ptr_range_ok (MS_Mem ms1) (region_ptr r) ?n" by blast
  have b1: "fst r < MM_Next (MS_Mem ms1)" using b si_base[OF si] by simp
  have nh': "fst r \<notin> FM_Heap fm'" using hpb nh b1 cv_next(1) by (auto simp: ce_fields(7) new_blocks_def)
  have nfv: "fst r \<notin> FM_Foot fmv" using nf b1 by (auto simp: cv_fmv)
  from pr obtain data where l1: "fmlookup (MM_Blocks (MS_Mem ms1)) (fst r) = Some data"
    and ln: "snd r + ?n \<le> length data"
    by (auto simp: ptr_range_ok_def region_ptr_def split: option.splits)
  have l0: "fmlookup (MM_Blocks (MS_Mem ms0)) (fst r) = Some data" using bp_old[OF bp, of "fst r"] b1 l1 by simp
  have bX: "fst r \<notin> frame_X fmn stn ms0" using ce_X_old nf by blast
  from frame_kept_live[OF ef_kept[OF efb] l0 bX] obtain data' where
    l': "fmlookup (MM_Blocks (MS_Mem msb)) (fst r) = Some data'" and len: "length data' = length data" by blast
  have pr': "ptr_range_ok (MS_Mem msv) (region_ptr r) ?n"
    using l' len ln by (simp add: ptr_range_ok_def region_ptr_def cv_mem)
  show "\<exists>r. FM_Ret fmv = Some r \<and> fst r < FM_Base fmv \<and> fst r \<notin> FM_Heap fmv \<and> fst r \<notin> FM_Foot fmv
          \<and> ptr_range_ok (MS_Mem msv) (region_ptr r) (gsz genv enc (ity str (TE_ReturnType (CG_TyEnv cg))))"
    using r b nh' nfv pr' by (intro exI[of _ r]) (simp add: cv_fmv cv_str)
qed


section \<open>A node of a mutable cell, at the entry and at the exit of the callee\<close>

(* A mutable cell of the caller, in the three frame maps. *)
lemma cv_mut0:
  assumes "a \<in> FM_Mut fm"
  shows "a \<in> FM_Mut fmn" and "a < length (IS_Store st)"
    and "FM_Typing fmn ! a = FM_Typing fm ! a" and "FM_Regions fmn ! a = FM_Regions fm ! a"
    and "IS_Store stn ! a = IS_Store st ! a"
    and "a \<in> FM_Mut fm'" and "FM_Typing fm' ! a = FM_Typing fm ! a" and "FM_Regions fm' ! a = FM_Regions fm ! a"
proof -
  show a: "a < length (IS_Store st)" by (rule ce_mut_lt[OF assms])
  show "a \<in> FM_Mut fmn" using assms by (simp add: ce_fields(1))
  show "FM_Typing fmn ! a = FM_Typing fm ! a" "FM_Regions fmn ! a = FM_Regions fm ! a"
       "IS_Store stn ! a = IS_Store st ! a" by (rule ce_old[OF a])+
  show "a \<in> FM_Mut fm'" using cv_cell(5)[OF a] assms by simp
  show "FM_Typing fm' ! a = FM_Typing fm ! a" "FM_Regions fm' ! a = FM_Regions fm ! a" by (rule cv_cell[OF a])+
qed

(* The location (a, kp), with a path without casts, of a mutable cell of the
   caller has the same place q when the callee is entered (memory of ms0,
   value v, bytes bs) and when its body has returned (memory of msb, value v',
   bytes bs'). *)
definition cnode :: "nat \<Rightarrow> LValuePath list \<Rightarrow> MPtr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MByte list
                     \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> bool" where
  "cnode a kp q ty v bs v' bs' \<longleftrightarrow>
     a \<in> FM_Mut fm \<and> no_cast kp \<and> type_at_path genv (FM_Typing fm ! a) kp = Some ty
     \<and> place_of UNIV genv enc (MS_Mem ms0) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) kp q
     \<and> get_value_at_path (IS_Store st ! a) kp = Inr v
     \<and> mem_read (MS_Mem ms0) q (gsz genv enc ty) = Some bs
     \<and> place_of UNIV genv enc (MS_Mem msb) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) kp q
     \<and> get_value_at_path (IS_Store post ! a) kp = Inr v'
     \<and> mem_read (MS_Mem msb) q (gsz genv enc ty) = Some bs'"

lemma cnodeD:
  assumes "cnode a kp q ty v bs v' bs'"
  shows "a \<in> FM_Mut fm" and "no_cast kp" and "type_at_path genv (FM_Typing fm ! a) kp = Some ty"
    and "place_of UNIV genv enc (MS_Mem ms0) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) kp q"
    and "get_value_at_path (IS_Store st ! a) kp = Inr v"
    and "mem_read (MS_Mem ms0) q (gsz genv enc ty) = Some bs"
    and "place_of UNIV genv enc (MS_Mem msb) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) kp q"
    and "get_value_at_path (IS_Store post ! a) kp = Inr v'"
    and "mem_read (MS_Mem msb) q (gsz genv enc ty) = Some bs'"
  using assms unfolding cnode_def by blast+

(* The cell itself, in the two memories. *)
lemma cv_cell_nodes:
  assumes m: "a \<in> FM_Mut fm"
  shows "\<exists>bsc. gnode (MS_Mem ms0) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store st ! a) bsc
            \<and> cell_reach genv enc (MS_Mem ms0) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
                = reach_blocks genv enc (MS_Mem ms0) (FM_Typing fm ! a) (IS_Store st ! a) bsc"
    and "\<exists>bsc'. gnode (MS_Mem msb) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store post ! a) bsc'
            \<and> cell_reach genv enc (MS_Mem msb) (FM_Typing fm ! a) (IS_Store post ! a) (FM_Regions fm ! a)
                = reach_blocks genv enc (MS_Mem msb) (FM_Typing fm ! a) (IS_Store post ! a) bsc'"
  using gnode_cell[OF frn cv_mut0(1)[OF m]] gnode_cell[OF frb cv_mut0(6)[OF m]]
  unfolding cv_mut0(3,4,5,7,8)[OF m] by blast+

lemma cnode_nodes:
  assumes cn: "cnode a kp q ty v bs v' bs'"
  shows "gnode (MS_Mem ms0) ty q v bs" and "gnode (MS_Mem msb) ty q v' bs'" and "is_complete_type ty"
    and "piece fmn stn ms0 (WT_Target a kp q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms0) ty v bs)"
    and "lv_place UNIV fmn ms0 a kp q"
proof -
  note C = cnodeD[OF cn]
  note M = cv_mut0[OF C(1)]
  from cv_cell_nodes(1)[OF C(1)] obtain bsc where
    n0: "gnode (MS_Mem ms0) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store st ! a) bsc" by blast
  from gnode_walk[OF n0 C(4) C(5)] C(3) obtain bsx where nx: "gnode (MS_Mem ms0) ty q v bsx" by auto
  have "bsx = bs" using gnodeD(1)[OF nx] C(6) by simp
  with nx show g0: "gnode (MS_Mem ms0) ty q v bs" by simp
  from cv_cell_nodes(2)[OF C(1)] obtain bsc' where
    n0': "gnode (MS_Mem msb) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store post ! a) bsc'" by blast
  from gnode_walk[OF n0' C(7) C(8)] C(3) obtain bsx' where nx': "gnode (MS_Mem msb) ty q v' bsx'" by auto
  have "bsx' = bs'" using gnodeD(1)[OF nx'] C(9) by simp
  with nx' show "gnode (MS_Mem msb) ty q v' bs'" by simp
  show "is_complete_type ty" by (rule type_at_path_complete[OF mut_complete[OF fr_owned[OF fr] C(1)] C(3) C(2)])
  show lp: "lv_place UNIV fmn ms0 a kp q"
    using C(4) by (simp add: lv_place_plain[OF mut_plain[OF fr_owned[OF frn] M(1)]] M(3) M(4))
  from loc_piece[OF frn M(1) lp C(3)[folded M(3)] C(5)[folded M(5)]] obtain bsy where
    ny: "gnode (MS_Mem ms0) ty q v bsy"
    and pc: "piece fmn stn ms0 (WT_Target a kp q) = Some (wr_range ty q bsy, wr_reach (MS_Mem ms0) ty v bsy)" by blast
  have "bsy = bs" using gnodeD(1)[OF ny] C(6) by simp
  with pc show "piece fmn stn ms0 (WT_Target a kp q) = Some (wr_range ty q bs, wr_reach (MS_Mem ms0) ty v bs)" by simp
qed

(* The first n bytes of a node are what they were, when every target of the
   callee that aliases the node is apart from them. (A target that does not
   alias it, or is in another cell, is apart from the whole node.) *)
lemma cv_node_kept:
  assumes cn: "cnode a kp q ty v bs v' bs'" and ne: "\<not> empty_array ty" and n: "n \<le> gsz genv enc ty"
    and tg: "\<forall>pt qt rg X. (a, pt, qt) \<in> W \<longrightarrow> piece fmn stn ms0 (WT_Target a pt qt) = Some (rg, X)
               \<longrightarrow> lvalues_alias (a, kp) (a, pt) \<longrightarrow> ptr_regions_disjoint (q, n) rg \<and> \<not> ptr_in X q"
  shows "take n bs' = take n bs"
proof -
  note C = cnodeD[OF cn] and N = cnode_nodes[OF cn]
  note M = cv_mut0[OF C(1)]
  from C(6) obtain b off where q: "q = MP_Addr b off" by (cases q) (auto simp: mem_read_def)
  have wr: "wr_range ty q bs = (q, gsz genv enc ty)" by (rule wr_range_complete[OF N(3) ne])
  note pc = N(4)[unfolded wr]
  have each: "ptr_regions_disjoint (q, n) rg \<and> \<not> ptr_in X q"
    if t: "(a2, p2, q2) \<in> W" and pc2: "piece fmn stn ms0 (WT_Target a2 p2 q2) = Some (rg, X)" for a2 p2 q2 rg X
  proof -
    note T = ce_target[OF t]
    have lp2: "lv_place UNIV fmn ms0 a2 p2 q2"
      using ce_lv_place[OF t] unfolding lv_place_def by (rule place_of_mono) simp
    have m2: "a2 \<in> FM_Mut fmn" using T(3) by (simp add: ce_fields(1))
    show ?thesis
    proof (cases "a2 \<noteq> a \<or> \<not> lvalues_alias (a, kp) (a, p2)")
      case True
      have big: "ptr_regions_disjoint (q, gsz genv enc ty) rg \<and> \<not> ptr_in X q"
      proof (cases "a2 = a")
        case False
        from cells_pieces_apart[OF frn M(1) m2 False[symmetric] N(5) lp2 pc pc2] show ?thesis by simp
      next
        case a2: True
        with True have na: "\<not> lvalues_alias (a, kp) (a, p2)" by simp
        from loc_pieces_apart[OF frn M(1) N(5) lp2[unfolded a2] na pc pc2[unfolded a2]] show ?thesis by simp
      qed
      with n show ?thesis unfolding q by (cases "fst rg") (auto simp: ptr_regions_disjoint_def)
    next
      case False
      then show ?thesis using tg t pc2 by blast
    qed
  qed
  have dj: "\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (MP_Addr b off, n) rg"
  proof
    fix rg assume "rg \<in> frame_R fmn stn ms0"
    then obtain t X where t: "t \<in> wr_tags fmn stn" and pt: "piece fmn stn ms0 t = Some (rg, X)" by (rule frame_R_E)
    from t obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and tw: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
    from each[OF tw pt[unfolded te]] show "ptr_regions_disjoint (MP_Addr b off, n) rg" unfolding q by simp
  qed
  have nX: "b \<notin> frame_X fmn stn ms0"
  proof
    assume "b \<in> frame_X fmn stn ms0"
    then obtain t rg X where t: "t \<in> wr_tags fmn stn" and pt: "piece fmn stn ms0 t = Some (rg, X)" and bX: "b \<in> X"
      by (rule frame_X_E)
    from t obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and tw: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
    from each[OF tw pt[unfolded te]] bX show False unfolding q by simp
  qed
  have bF: "b \<in> FM_Foot fmn"
  proof -
    have an: "a < length (IS_Store stn)" using M(2) ce_len by simp
    note pl = mut_plain[OF fr_owned[OF frn] M(1)]
    from loc_piece_in_cell(2)[OF frn M(1) N(5) pc, rule_format, of b off]
    have "b \<in> cell_reach genv enc (MS_Mem ms0) (FM_Typing fmn ! a) (IS_Store stn ! a) (FM_Regions fmn ! a)
          \<or> b = fst (FM_Regions fmn ! a)" unfolding q by auto
    with foot_ok_cell[OF fr_foot[OF frn] an pl] foot_ok_cell_reach[OF fr_foot[OF frn] an pl] show ?thesis by blast
  qed
  have nb: "\<forall>r. R = Some r \<longrightarrow> fst r \<noteq> b"
    using bF unfolding ce_fields(8) using rbuf rnone F1b by (cases "ret_kind (FI_ReturnType info) = RK_Buf") auto
  have rd0: "mem_read (MS_Mem ms0) (MP_Addr b off) n = Some (take n bs)"
    using mem_read_sub[OF C(6), of 0 n] n unfolding q by (simp add: slice_0)
  have rd1: "mem_read (MS_Mem msb) (MP_Addr b off) n = Some (take n bs')"
    using mem_read_sub[OF C(9), of 0 n] n unfolding q by (simp add: slice_0)
  from ce_range_kept[OF efb cv_RRb dj nX nb rd0] rd1 show ?thesis by simp
qed

(* A target of the callee strictly below a node: its piece is inside one
   component of the node, so it is apart from the bytes of the node before
   its components (the tag of a variant; the whole of a descriptor). *)
lemma cv_below_apart:
  assumes cn: "cnode a kp q ty v bs v' bs'" and t: "(a, pt, qt) \<in> W"
    and pc: "piece fmn stn ms0 (WT_Target a pt qt) = Some (rg, X)"
    and below: "strip_casts pt = kp @ s # w"
    and st: "\<forall>ty1 bs1 o1. path_step genv enc (MS_Mem ms0) ty bs s = Some (ty1, bs1, PL_Here o1) \<longrightarrow> n \<le> o1"
  shows "ptr_regions_disjoint (q, n) rg \<and> \<not> ptr_in X q"
proof -
  note C = cnodeD[OF cn] and N = cnode_nodes[OF cn]
  note M = cv_mut0[OF C(1)]
  let ?T = "FM_Typing fm ! a" and ?rp = "region_ptr (FM_Regions fm ! a)" and ?v0 = "IS_Store st ! a"
  let ?M = "MS_Mem ms0"
  from cv_cell_nodes(1)[OF C(1)] obtain bsc where n0: "gnode ?M ?T ?rp ?v0 bsc" by blast
  note rdc = gnodeD(1)[OF n0] and repc = gnodeD(2)[OF n0]
  from pc obtain tyt vt bst where tpt0: "type_at_path genv (FM_Typing fmn ! a) pt = Some tyt"
    and gvt0: "get_value_at_path (IS_Store stn ! a) pt = Inr vt"
    and rdt: "mem_read ?M qt (gsz genv enc tyt) = Some bst" and rge: "rg = wr_range tyt qt bst"
    and Xe: "X = wr_reach ?M tyt vt bst" by (rule piece_targetE)
  note tpt = tpt0[unfolded M(3)] and gvt = gvt0[unfolded M(5)]
  from ce_lv_place[OF t] have pot: "place_of (FM_Foot fmn) genv enc ?M ?T ?rp pt qt"
    by (simp add: lv_place_plain[OF mut_plain[OF fr_owned[OF frn] M(1)]] M(3) M(4))
  from norm_path_split[of pt] obtain cs where np: "norm_path pt = kp @ (s # w @ cs)"
    unfolding below by auto
  note P = place_of_norm[OF repc rdc pot gvt, unfolded np]
  note Tn = type_at_norm_path[OF tpt, unfolded np] and Vn = get_at_norm_path[OF gvt, unfolded np]
  from place_of_appendD[OF P] obtain qk tyk where pk: "place_of (FM_Foot fmn) genv enc ?M ?T ?rp kp qk"
    and tk: "type_at_path genv ?T kp = Some tyk"
    and pr: "place_of (FM_Foot fmn) genv enc ?M tyk qk (s # w @ cs) qt" by blast
  have tke: "tyk = ty" using tk C(3) by simp
  have qke: "qk = q" by (rule cf_place_unique[OF rdc repc C(2) C(5) C(4) pk])
  from get_value_at_path_appendD[OF Vn] C(5) have gr: "get_value_at_path v (s # w @ cs) = Inr vt" by auto
  from pr[unfolded tke qke] obtain qa tya where spa: "step_place (FM_Foot fmn) genv enc ?M ty q s qa"
    and ta: "type_at_path genv ty [s] = Some tya"
    and pa: "place_of (FM_Foot fmn) genv enc ?M tya qa (w @ cs) qt" by auto
  from gr obtain va where sga: "step_get v s = Some va" and ga: "get_value_at_path va (w @ cs) = Inr vt"
    unfolding get_value_at_path_Cons by blast
  have "s \<in> set (strip_casts pt)" unfolding below by simp
  then have ncs: "\<not> is_cast s" by (rule strip_casts_no_cast)
  from gnode_step[OF N(1) spa ta sga] obtain bsa where na: "gnode ?M tya qa va bsa"
    and wa: "wr_reach ?M tya va bsa \<subseteq> wr_reach ?M ty v bs" by blast
  from gnode_walk[OF na pa ga] obtain ty' bs'' where a1: "type_at_path genv tya (w @ cs) = Some ty'"
    and a2: "gnode ?M ty' qt vt bs''" and a3: "wr_reach ?M ty' vt bs'' \<subseteq> wr_reach ?M tya va bsa"
    and a4: "inside (wr_range ty' qt bs'') (wr_range tya qa bsa) (wr_reach ?M tya va bsa)" by blast
  have "type_at_path genv ?T (kp @ s # w @ cs) = Some ty'"
    by (simp add: type_at_path_append C(3) type_at_path_Cons1_Some[OF ta] a1)
  with Tn have te: "ty' = tyt" by simp
  have be: "bs'' = bst" using gnodeD(1)[OF a2] rdt unfolding te by simp
  note I = a4[unfolded te be] and Wt = a3[unfolded te be]
  from C(6) obtain b off where q: "q = MP_Addr b off" by (cases q) (auto simp: mem_read_def)
  have wrN: "wr_reach ?M ty v bs = reach_blocks genv enc ?M ty v bs" using N(3) by (simp add: wr_reach_def)
  have bn: "b \<notin> reach_blocks genv enc ?M ty v bs" by (rule gnodeD(5)[OF N(1) N(3) q])
  have Xs: "X \<subseteq> reach_blocks genv enc ?M ty v bs" unfolding Xe using Wt wa wrN by blast
  have nX: "\<not> ptr_in X q" unfolding q using bn Xs by auto
  have dj: "ptr_regions_disjoint (q, n) rg"
  proof (cases "fst rg")
    case MP_Null
    then show ?thesis by (simp add: ptr_regions_disjoint_def q)
  next
    case (MP_Addr b2 o2)
    from I[unfolded inside_def, rule_format, OF MP_Addr[unfolded rge]]
    have "b2 \<in> wr_reach ?M tya va bsa
          \<or> (\<exists>off1. fst (wr_range tya qa bsa) = MP_Addr b2 off1 \<and> off1 \<le> o2
                \<and> o2 + snd (wr_range tyt qt bst) \<le> off1 + snd (wr_range tya qa bsa))" .
    then show ?thesis
    proof
      assume "b2 \<in> wr_reach ?M tya va bsa"
      with wa wrN bn have "b2 \<noteq> b" by blast
      then show ?thesis using MP_Addr by (simp add: ptr_regions_disjoint_def q)
    next
      assume "\<exists>off1. fst (wr_range tya qa bsa) = MP_Addr b2 off1 \<and> off1 \<le> o2
                \<and> o2 + snd (wr_range tyt qt bst) \<le> off1 + snd (wr_range tya qa bsa)"
      then obtain off1 where f: "fst (wr_range tya qa bsa) = MP_Addr b2 off1" and l1: "off1 \<le> o2" by blast
      from step_pathD[OF N(1) spa ta sga ncs gnodeD(1)[OF na]] obtain l where
        psl: "path_step genv enc ?M ty bs s = Some (tya, bsa, l)" and qa: "qa = loc_ptr q l" by blast
      have nc1: "no_cast [s]" using ncs by (simp add: no_cast_Cons not_is_cast_iff)
      have ca: "is_complete_type tya" by (rule type_at_path_complete[OF N(3) ta nc1])
      from f have qae: "qa = MP_Addr b2 off1" using ca by (auto simp: wr_range_def split: if_splits)
      show ?thesis
      proof (cases l)
        case (PL_Here o1)
        from st[rule_format, OF psl[unfolded PL_Here]] have "n \<le> o1" .
        with qa[unfolded PL_Here q] qae l1 have "b2 = b \<and> off + n \<le> o2" by simp
        then show ?thesis using MP_Addr by (simp add: ptr_regions_disjoint_def q)
      next
        case (PL_Mem p')
        from path_step_Mem_reach[OF venc gnodeD(2)[OF N(1)] psl[unfolded PL_Mem] sga] obtain blk o' where
          "p' = MP_Addr blk o'" and "blk \<in> reach_blocks genv enc ?M ty v bs" by blast
        with qa[unfolded PL_Mem] qae bn have "b2 \<noteq> b" by auto
        then show ?thesis using MP_Addr by (simp add: ptr_regions_disjoint_def q)
      qed
    qed
  qed
  show ?thesis using dj nX by simp
qed


(* A target of the callee that is the node seen through casts, at a type
   that is not an allocatable array: a view, or a fixed array, of the data.
   Its piece is the data and what the elements reach, apart from the
   descriptor. *)
lemma cv_at_apart:
  assumes cn: "cnode a kp q (CoreTy_Array ety dims) v bs v' bs'" and nf: "\<not> dims_all_fixed dims"
    and t: "(a, pt, qt) \<in> W" and pc: "piece fmn stn ms0 (WT_Target a pt qt) = Some (rg, X)"
    and at: "strip_casts pt = kp"
    and tpt: "type_at_path genv (FM_Typing fm ! a) pt = Some tyt"
    and kind: "\<not> is_complete_type tyt \<or> (\<exists>e dimst. tyt = CoreTy_Array e dimst \<and> dims_all_fixed dimst)"
  shows "ptr_regions_disjoint (q, gsz genv enc (CoreTy_Array ety dims)) rg \<and> \<not> ptr_in X q"
proof -
  let ?ty = "CoreTy_Array ety dims"
  note C = cnodeD[OF cn] and N = cnode_nodes[OF cn]
  note M = cv_mut0[OF C(1)]
  let ?T = "FM_Typing fm ! a" and ?rp = "region_ptr (FM_Regions fm ! a)" and ?v0 = "IS_Store st ! a"
  let ?M = "MS_Mem ms0"
  from cv_cell_nodes(1)[OF C(1)] obtain bsc where n0: "gnode ?M ?T ?rp ?v0 bsc" by blast
  note rdc = gnodeD(1)[OF n0] and repc = gnodeD(2)[OF n0]
  from pc obtain tyt0 vt bst where tpt0: "type_at_path genv (FM_Typing fmn ! a) pt = Some tyt0"
    and gvt0: "get_value_at_path (IS_Store stn ! a) pt = Inr vt"
    and rdt0: "mem_read ?M qt (gsz genv enc tyt0) = Some bst" and rge0: "rg = wr_range tyt0 qt bst"
    and Xe0: "X = wr_reach ?M tyt0 vt bst" by (rule piece_targetE)
  have te0: "tyt0 = tyt" using tpt0[unfolded M(3)] tpt by simp
  note gvt = gvt0[unfolded M(5)] and rdt = rdt0[unfolded te0] and rge = rge0[unfolded te0] and Xe = Xe0[unfolded te0]
  from ce_lv_place[OF t] have pot: "place_of (FM_Foot fmn) genv enc ?M ?T ?rp pt qt"
    by (simp add: lv_place_plain[OF mut_plain[OF fr_owned[OF frn] M(1)]] M(3) M(4))
  from norm_path_split[of pt] obtain cs where np: "norm_path pt = kp @ cs" and csc: "\<forall>x \<in> set cs. is_cast x"
    unfolding at by auto
  note P = place_of_norm[OF repc rdc pot gvt, unfolded np]
  note Tn = type_at_norm_path[OF tpt, unfolded np] and Vn = get_at_norm_path[OF gvt, unfolded np]
  from place_of_appendD[OF P] obtain qk tyk where pk: "place_of (FM_Foot fmn) genv enc ?M ?T ?rp kp qk"
    and tk: "type_at_path genv ?T kp = Some tyk"
    and pr0: "place_of (FM_Foot fmn) genv enc ?M tyk qk cs qt" by blast
  have tke: "tyk = ?ty" using tk C(3) by simp
  have qke: "qk = q" by (rule cf_place_unique[OF rdc repc C(2) C(5) C(4) pk])
  note pr = pr0[unfolded tke qke]
  from get_value_at_path_appendD[OF Vn] C(5) have gr: "get_value_at_path v cs = Inr vt" by auto
  have tcs: "type_at_path genv ?ty cs = Some tyt" using Tn by (simp add: type_at_path_append C(3))
  from C(6) obtain b off where q: "q = MP_Addr b off" by (cases q) (auto simp: mem_read_def)
  have bn: "b \<notin> reach_blocks genv enc ?M ?ty v bs" by (rule gnodeD(5)[OF N(1) N(3) q])
  have both: "X \<subseteq> reach_blocks genv enc ?M ?ty v bs
              \<and> (\<forall>b2 o2. fst rg = MP_Addr b2 o2 \<longrightarrow> b2 \<in> reach_blocks genv enc ?M ?ty v bs)"
  proof (cases "reads_on cs")
    case True
    from below_desc[OF N(1) nf pr gr True] obtain ty' bs'' where a1: "type_at_path genv ?ty cs = Some ty'"
      and a2: "gnode ?M ty' qt vt bs''"
      and a3: "wr_reach ?M ty' vt bs'' \<subseteq> reach_blocks genv enc ?M ?ty v bs"
      and a4: "\<forall>b off. fst (wr_range ty' qt bs'') = MP_Addr b off \<longrightarrow> b \<in> reach_blocks genv enc ?M ?ty v bs"
      by blast
    have te: "ty' = tyt" using a1 tcs by simp
    have be: "bs'' = bst" using gnodeD(1)[OF a2] rdt unfolding te by simp
    show ?thesis unfolding Xe rge using a3 a4 unfolding te be by blast
  next
    case False
    from desc_casts_same[OF C(6) gnodeD(2)[OF N(1)] nf pr csc False gr] tcs obtain dims1 where qe: "qt = q"
      and t1: "tyt = CoreTy_Array ety dims1" and nf1: "\<not> dims_all_fixed dims1" and len1: "length dims1 = length dims"
      by auto
    from kind nf1 have inc: "\<not> is_complete_type tyt" unfolding t1 by auto
    have ge: "gsz genv enc tyt = gsz genv enc ?ty" unfolding t1 using nf nf1 len1 by simp
    have be: "bst = bs" using rdt C(6) unfolding qe ge by simp
    from gnode_walk[OF N(1) pr gr] tcs obtain bs'' where a2: "gnode ?M tyt qt vt bs''"
      and a3: "wr_reach ?M tyt vt bs'' \<subseteq> wr_reach ?M ?ty v bs" by auto
    have b2: "bs'' = bs" using gnodeD(1)[OF a2] rdt be by simp
    have wrN: "wr_reach ?M ?ty v bs = reach_blocks genv enc ?M ?ty v bs" using N(3) by (simp add: wr_reach_def)
    from gnodeD(2)[OF N(1)] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) simp_all
    have "b2 \<in> reach_blocks genv enc ?M ?ty v bs" if "fst rg = MP_Addr b2 o2" for b2 o2
    proof -
      from that have "desc_ptr enc bs = Some (MP_Addr b2 o2)"
        unfolding rge be t1 wr_range_def using inc[unfolded t1] by (auto split: option.splits)
      from desc_data_reached[OF nf this] show ?thesis unfolding v .
    qed
    then show ?thesis unfolding Xe be using a3[unfolded b2 wrN] by blast
  qed
  have nX: "\<not> ptr_in X q" unfolding q using bn both by auto
  have "ptr_regions_disjoint (q, gsz genv enc ?ty) rg"
  proof (cases "fst rg")
    case MP_Null
    then show ?thesis by (simp add: ptr_regions_disjoint_def q)
  next
    case (MP_Addr b2 o2)
    with both bn have "b2 \<noteq> b" by blast
    then show ?thesis using MP_Addr by (simp add: ptr_regions_disjoint_def q)
  qed
  with nX show ?thesis by simp
qed

(* A component of a location in a mutable cell of the caller, in the two
   memories (loc_child with the caller's types and regions). *)
lemma cv_child0:
  assumes m: "a \<in> FM_Mut fm"
    and po: "place_of G genv enc (MS_Mem ms0) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
    and gv: "get_value_at_path (IS_Store st ! a) p = Inr v"
    and rd: "mem_read (MS_Mem ms0) q (gsz genv enc ty) = Some bs"
    and ps: "path_step genv enc (MS_Mem ms0) ty bs s = Some (ty1, bs1, l)" and sg: "step_get v s = Some v1"
    and nc: "\<not> is_cast s"
  shows "place_of UNIV genv enc (MS_Mem ms0) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a))
           (strip_casts p @ [s]) (loc_ptr q l)"
    and "type_at_path genv (FM_Typing fm ! a) (strip_casts p @ [s]) = Some ty1"
    and "get_value_at_path (IS_Store st ! a) (strip_casts p @ [s]) = Inr v1"
    and "gnode (MS_Mem ms0) ty1 (loc_ptr q l) v1 bs1"
    and "wr_reach (MS_Mem ms0) ty1 v1 bs1 \<subseteq> wr_reach (MS_Mem ms0) ty v bs"
  using loc_child[OF frn cv_mut0(1)[OF m] po[folded cv_mut0(3)[OF m] cv_mut0(4)[OF m]] tp[folded cv_mut0(3)[OF m]]
                  gv[folded cv_mut0(5)[OF m]] rd ps sg nc]
  unfolding cv_mut0(3,4,5)[OF m] by blast+

lemma cv_child':
  assumes m: "a \<in> FM_Mut fm"
    and po: "place_of G genv enc (MS_Mem msb) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    and tp: "type_at_path genv (FM_Typing fm ! a) p = Some ty"
    and gv: "get_value_at_path (IS_Store post ! a) p = Inr v"
    and rd: "mem_read (MS_Mem msb) q (gsz genv enc ty) = Some bs"
    and ps: "path_step genv enc (MS_Mem msb) ty bs s = Some (ty1, bs1, l)" and sg: "step_get v s = Some v1"
    and nc: "\<not> is_cast s"
  shows "place_of UNIV genv enc (MS_Mem msb) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a))
           (strip_casts p @ [s]) (loc_ptr q l)"
    and "type_at_path genv (FM_Typing fm ! a) (strip_casts p @ [s]) = Some ty1"
    and "get_value_at_path (IS_Store post ! a) (strip_casts p @ [s]) = Inr v1"
    and "gnode (MS_Mem msb) ty1 (loc_ptr q l) v1 bs1"
    and "wr_reach (MS_Mem msb) ty1 v1 bs1 \<subseteq> wr_reach (MS_Mem msb) ty v bs"
  using loc_child[OF frb cv_mut0(6)[OF m] po[folded cv_mut0(7)[OF m] cv_mut0(8)[OF m]] tp[folded cv_mut0(7)[OF m]]
                  gv rd ps sg nc]
  unfolding cv_mut0(7,8)[OF m] by blast+

(* What a target of the callee reaches when the body has returned is in the
   caller's write set of the call, or new. *)
lemma cv_callee_X:
  assumes t: "(a, pt, qt) \<in> W" and pc: "piece fm' post msb (WT_Target a pt qt) = Some (rg, X)"
  shows "X \<subseteq> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..}"
proof -
  have "WT_Target a pt qt \<in> wr_tags fm' post" using t by (simp add: cv_fm'(6))
  from frame_X_I[OF this pc] wlb[unfolded wr_le_def]
  have "X \<subseteq> frame_X fmn stn ms0 \<union> {MM_Next (MS_Mem ms0)..}" by blast
  with ce_X_sub cv_next(1) show ?thesis by auto
qed

(* The target of the callee at exit. *)
lemma cv_target':
  assumes t: "(a, pt, qt) \<in> W"
  shows "a \<in> FM_Mut fm"
    and "place_of (FM_Foot fm') genv enc (MS_Mem msb) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) pt qt"
    and "\<exists>tyt vt bst. type_at_path genv (FM_Typing fm ! a) pt = Some tyt
            \<and> get_value_at_path (IS_Store post ! a) pt = Inr vt
            \<and> mem_read (MS_Mem msb) qt (gsz genv enc tyt) = Some bst
            \<and> rep_val genv enc hmap (MS_Mem msb) tyt vt bst
            \<and> piece fm' post msb (WT_Target a pt qt) = Some (wr_range tyt qt bst, wr_reach (MS_Mem msb) tyt vt bst)"
proof -
  show m: "a \<in> FM_Mut fm" by (rule ce_target(3)[OF t])
  have t': "(a, pt, qt) \<in> FM_Wr fm'" using t by (simp add: cv_fm'(6))
  note TF = target_facts[OF frb sib t']
  show "place_of (FM_Foot fm') genv enc (MS_Mem msb) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) pt qt"
    using TF(7) unfolding cv_mut0(7,8)[OF m] .
  show "\<exists>tyt vt bst. type_at_path genv (FM_Typing fm ! a) pt = Some tyt
            \<and> get_value_at_path (IS_Store post ! a) pt = Inr vt
            \<and> mem_read (MS_Mem msb) qt (gsz genv enc tyt) = Some bst
            \<and> rep_val genv enc hmap (MS_Mem msb) tyt vt bst
            \<and> piece fm' post msb (WT_Target a pt qt) = Some (wr_range tyt qt bst, wr_reach (MS_Mem msb) tyt vt bst)"
    using TF(8) unfolding cv_mut0(7)[OF m] by blast
qed

(* A component, at the exit, of the node that a target of the callee is
   (up to casts): what it reaches is reached by the target. *)
lemma cv_under_target:
  assumes t: "(a, pt, qt) \<in> W" and nc: "\<not> is_cast s"
    and po: "place_of G genv enc (MS_Mem msb) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a))
               (strip_casts pt @ [s]) q1"
    and tp: "type_at_path genv (FM_Typing fm ! a) (strip_casts pt @ [s]) = Some ty1"
    and gv: "get_value_at_path (IS_Store post ! a) (strip_casts pt @ [s]) = Inr v1"
    and rd: "mem_read (MS_Mem msb) q1 (gsz genv enc ty1) = Some bs1"
  shows "reach_blocks genv enc (MS_Mem msb) ty1 v1 bs1 \<subseteq> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..}"
proof -
  note T = cv_target'[OF t]
  let ?T = "FM_Typing fm ! a" and ?rp = "region_ptr (FM_Regions fm ! a)" and ?v0 = "IS_Store post ! a"
  let ?M = "MS_Mem msb"
  from T(3) obtain tyt vt bst where tpt: "type_at_path genv ?T pt = Some tyt"
    and gvt: "get_value_at_path ?v0 pt = Inr vt"
    and rdt: "mem_read ?M qt (gsz genv enc tyt) = Some bst" and rept: "rep_val genv enc hmap ?M tyt vt bst"
    and pct: "piece fm' post msb (WT_Target a pt qt) = Some (wr_range tyt qt bst, wr_reach ?M tyt vt bst)"
    by blast
  from norm_path_split[of pt] obtain cs where np: "norm_path pt = strip_casts pt @ cs"
    and csc: "\<forall>x \<in> set cs. is_cast x" by blast
  from get_value_at_path_appendD[OF get_at_norm_path[OF gvt, unfolded np]] obtain vk where
    gk: "get_value_at_path ?v0 (strip_casts pt) = Inr vk" and gc: "get_value_at_path vk cs = Inr vt" by blast
  from get_value_at_path_appendD[OF gv] gk have g1: "get_value_at_path vk [s] = Inr v1" by auto
  then have "step_get vk s = Some v1" unfolding get_value_at_path_Cons by simp
  with casts_step_get[OF csc gc nc] have sg: "step_get vt s = Some v1" by simp
  then have gt1: "get_value_at_path vt [s] = Inr v1" unfolding get_value_at_path_Cons by simp
  have nc1: "no_cast [s]" using nc by (simp add: no_cast_Cons not_is_cast_iff)
  from path_loc_defined[OF venc rept gt1 nc1] obtain ty' bs' l where
    pl: "path_loc genv enc ?M tyt bst [s] = Some (ty', bs', l)" by blast
  from path_loc_ConsD[OF pl] obtain tyx bsx l1 lx where ps0: "path_step genv enc ?M tyt bst s = Some (tyx, bsx, l1)"
    and "path_loc genv enc ?M tyx bsx [] = Some (ty', bs', lx)" by blast
  then have ps: "path_step genv enc ?M tyt bst s = Some (ty', bs', l1)" by simp
  note LC = cv_child'[OF T(1) T(2) tpt gvt rdt ps sg nc]
  have te: "ty' = ty1" using LC(2) tp by simp
  from cv_cell_nodes(2)[OF T(1)] obtain bsc' where n0': "gnode ?M ?T ?rp ?v0 bsc'" by blast
  have nck: "no_cast (strip_casts pt @ [s])"
    unfolding no_cast_def using nc strip_casts_no_cast[of _ pt] by (auto simp: is_cast_iff)
  have qe: "loc_ptr qt l1 = q1" by (rule cf_place_unique[OF gnodeD(1)[OF n0'] gnodeD(2)[OF n0'] nck gv po LC(1)])
  have be: "bs' = bs1" using gnodeD(1)[OF LC(4)] rd unfolding qe te by simp
  have c1: "is_complete_type ty1"
    by (rule type_at_path_complete[OF mut_complete[OF fr_owned[OF fr] T(1)] tp nck])
  have "reach_blocks genv enc ?M ty1 v1 bs1 \<subseteq> wr_reach ?M tyt vt bst"
    using LC(5)[unfolded te be] c1 by (simp add: wr_reach_def)
  with cv_callee_X[OF t pct] show ?thesis by blast
qed

(* A target of the callee that aliases a node with no target at or above it
   is strictly below the node. *)
lemma cv_alias_below:
  assumes cn: "cnode a kp q ty v bs v' bs'"
    and nt: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> \<not> path_prefix (strip_casts pt) kp"
    and t: "(a, pt, qt) \<in> W" and al: "lvalues_alias (a, kp) (a, pt)"
  shows "\<exists>s2 w. strip_casts pt = kp @ s2 # w"
proof -
  from nt t have np: "\<not> path_prefix (strip_casts pt) kp" by blast
  from al np have "path_prefix kp (strip_casts pt)"
    unfolding lvalues_alias_def by (simp add: no_cast_strip[OF cnodeD(2)[OF cn]])
  then obtain r where e: "strip_casts pt = kp @ r" unfolding path_prefix_def by (metis append_take_drop_id)
  with np have "r \<noteq> []" unfolding path_prefix_def by auto
  then show ?thesis using e by (cases r) auto
qed

(* The tag of a variant, and a descriptor, with no target at or above. *)
lemma cv_tag_kept:
  assumes cn: "cnode a kp q (CoreTy_Datatype dt targs) v bs v' bs'"
    and nt: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> \<not> path_prefix (strip_casts pt) kp"
  shows "take (tag_size genv dt) bs' = take (tag_size genv dt) bs"
proof (rule cv_node_kept[OF cn], goal_cases)
  case 1
  show ?case unfolding empty_array_def by simp
next
  case 2
  show ?case by (rule tag_size_le_type_size)
next
  case 3
  show ?case
  proof (intro allI impI)
    fix pt qt rg X assume t: "(a, pt, qt) \<in> W" and pc: "piece fmn stn ms0 (WT_Target a pt qt) = Some (rg, X)"
      and al: "lvalues_alias (a, kp) (a, pt)"
    from cv_alias_below[OF cn nt t al] obtain s2 w where b: "strip_casts pt = kp @ s2 # w" by blast
    show "ptr_regions_disjoint (q, tag_size genv dt) rg \<and> \<not> ptr_in X q"
    proof (rule cv_below_apart[OF cn t pc b], intro allI impI)
      fix ty1 bs1 o1
      assume "path_step genv enc (MS_Mem ms0) (CoreTy_Datatype dt targs) bs s2 = Some (ty1, bs1, PL_Here o1)"
      then show "tag_size genv dt \<le> o1" by (cases s2) (auto split: option.splits if_splits)
    qed
  qed
qed

lemma cv_desc_kept:
  assumes cn: "cnode a kp q (CoreTy_Array ety dims) v bs v' bs'" and nf: "\<not> dims_all_fixed dims"
    and nt: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> \<not> path_prefix (strip_casts pt) kp"
  shows "bs' = bs"
proof -
  let ?ty = "CoreTy_Array ety dims"
  have "take (gsz genv enc ?ty) bs' = take (gsz genv enc ?ty) bs"
  proof (rule cv_node_kept[OF cn], goal_cases)
    case 1
    show ?case using nf by simp
  next
    case 2
    show ?case by simp
  next
    case 3
    show ?case
    proof (intro allI impI)
      fix pt qt rg X assume t: "(a, pt, qt) \<in> W" and pc: "piece fmn stn ms0 (WT_Target a pt qt) = Some (rg, X)"
        and al: "lvalues_alias (a, kp) (a, pt)"
      from cv_alias_below[OF cn nt t al] obtain s2 w where b: "strip_casts pt = kp @ s2 # w" by blast
      have "s2 \<in> set (strip_casts pt)" unfolding b by simp
      then have nc2: "\<not> is_cast s2" by (rule strip_casts_no_cast)
      show "ptr_regions_disjoint (q, gsz genv enc ?ty) rg \<and> \<not> ptr_in X q"
      proof (rule cv_below_apart[OF cn t pc b], intro allI impI)
        fix ty1 bs1 o1
        assume "path_step genv enc (MS_Mem ms0) ?ty bs s2 = Some (ty1, bs1, PL_Here o1)"
        then show "gsz genv enc ?ty \<le> o1" using nf nc2 by (cases s2) (auto split: option.splits if_splits)
      qed
    qed
  qed
  with mem_read_length[OF cnodeD(6)[OF cn]] mem_read_length[OF cnodeD(9)[OF cn]] show ?thesis by simp
qed

(* A target of the callee that is the node, up to casts. A block that the
   node reaches at the exit is reached by the target, except the data block
   of the node itself when the target is a view or a fixed array of its
   data: then the callee cannot write the descriptor, and the block is the
   one of the entry. *)
lemma cv_at_target:
  assumes cn: "cnode a kp q ty v bs v' bs'" and t: "(a, pt, qt) \<in> W" and at: "strip_casts pt = kp"
    and da: "desc_at (MS_Mem msb) b ty v' bs' rho"
  shows "b \<in> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..} \<or> b \<in> reach_blocks genv enc (MS_Mem ms0) ty v bs"
proof (cases rho)
  case (Cons s r)
  note C = cnodeD[OF cn] and N = cnode_nodes[OF cn]
  from desc_at_ConsD[OF da[unfolded Cons]] obtain ty1 v1' bs1' l1 where nc: "\<not> is_cast s"
    and sg: "step_get v' s = Some v1'" and ps: "path_step genv enc (MS_Mem msb) ty bs' s = Some (ty1, bs1', l1)"
    and da1: "desc_at (MS_Mem msb) b ty1 v1' bs1' r" by blast
  note LC = cv_child'[OF C(1) C(7) C(3) C(8) C(9) ps sg nc, unfolded no_cast_strip[OF C(2)]]
  have sub: "reach_blocks genv enc (MS_Mem msb) ty1 v1' bs1' \<subseteq> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..}"
    by (rule cv_under_target[OF t nc, unfolded at, OF LC(1) LC(2) LC(3) gnodeD(1)[OF LC(4)]])
  have "b \<in> reach_blocks genv enc (MS_Mem msb) ty1 v1' bs1'" by (rule desc_at_reach[OF da1 gnodeD(2)[OF LC(4)]])
  with sub show ?thesis by blast
next
  case Nil
  from desc_at_NilD[OF da[unfolded Nil]] obtain ety dims off where ty: "ty = CoreTy_Array ety dims"
    and nf: "\<not> dims_all_fixed dims" and dp: "desc_ptr enc bs' = Some (MP_Addr b off)" by blast
  note C = cnodeD[OF cn] and N = cnode_nodes[OF cn]
  note T = cv_target'[OF t]
  let ?T = "FM_Typing fm ! a" and ?rp = "region_ptr (FM_Regions fm ! a)" and ?v0 = "IS_Store post ! a"
  let ?M = "MS_Mem msb"
  from T(3) obtain tyt vt bst where tpt: "type_at_path genv ?T pt = Some tyt"
    and gvt: "get_value_at_path ?v0 pt = Inr vt"
    and rdt: "mem_read ?M qt (gsz genv enc tyt) = Some bst" and rept: "rep_val genv enc hmap ?M tyt vt bst"
    and pct: "piece fm' post msb (WT_Target a pt qt) = Some (wr_range tyt qt bst, wr_reach ?M tyt vt bst)"
    by blast
  from cv_cell_nodes(2)[OF C(1)] obtain bsc' where n0': "gnode ?M ?T ?rp ?v0 bsc'" by blast
  note rdc = gnodeD(1)[OF n0'] and repc = gnodeD(2)[OF n0']
  from norm_path_split[of pt] obtain cs where np: "norm_path pt = kp @ cs" and csc: "\<forall>x \<in> set cs. is_cast x"
    unfolding at by auto
  note P = place_of_norm[OF repc rdc T(2) gvt, unfolded np]
  note Tn = type_at_norm_path[OF tpt, unfolded np] and Vn = get_at_norm_path[OF gvt, unfolded np]
  from place_of_appendD[OF P] obtain qk tyk where pk: "place_of (FM_Foot fm') genv enc ?M ?T ?rp kp qk"
    and tk: "type_at_path genv ?T kp = Some tyk"
    and pr0: "place_of (FM_Foot fm') genv enc ?M tyk qk cs qt" by blast
  have tke: "tyk = ty" using tk C(3) by simp
  have qke: "qk = q" by (rule cf_place_unique[OF rdc repc C(2) C(8) C(7) pk])
  note pr = pr0[unfolded tke qke]
  from get_value_at_path_appendD[OF Vn] C(8) have gr: "get_value_at_path v' cs = Inr vt" by auto
  have tcs: "type_at_path genv ty cs = Some tyt" using Tn by (simp add: type_at_path_append C(3))
  from gnodeD(2)[OF N(2)] obtain al' sizes' elems' where v': "v' = CV_Array al' sizes' elems'"
    unfolding ty by (cases v') simp_all
  \<comment> \<open>when the target is at the place of the node, with the same bytes, it reaches the block\<close>
  have same: ?thesis if qe: "qt = q" and ge: "gsz genv enc tyt = gsz genv enc ty" and cT: "is_complete_type tyt"
    and arr: "\<exists>e dimst alt. tyt = CoreTy_Array e dimst \<and> \<not> dims_all_fixed dimst \<and> vt = CV_Array alt sizes' elems'"
  proof -
    have be: "bst = bs'" using rdt C(9) unfolding qe ge by simp
    from arr obtain e dimst alt where tyt: "tyt = CoreTy_Array e dimst" and nft: "\<not> dims_all_fixed dimst"
      and vt: "vt = CV_Array alt sizes' elems'" by blast
    have "b \<in> reach_blocks genv enc ?M tyt vt bst" unfolding tyt vt be by (rule desc_data_reached[OF nft dp])
    then have "b \<in> wr_reach ?M tyt vt bst" using cT by (simp add: wr_reach_def)
    with cv_callee_X[OF t pct] show ?thesis by blast
  qed
  show ?thesis
  proof (cases "cs = []")
    case True
    from pr tcs gr have "qt = q" "tyt = ty" "vt = v'" unfolding True by simp_all
    then show ?thesis using same N(3) ty nf v' by blast
  next
    case False
    from casts_type[OF csc False tcs] ty obtain dimst where tyt: "tyt = CoreTy_Array ety dimst"
      and wk: "array_dims_well_kinded dimst" by auto
    from casts_array[OF csc False gr] v' obtain alt where vt: "vt = CV_Array alt sizes' elems'" by auto
    have ce: "is_complete_type ety" using N(3) unfolding ty by simp
    show ?thesis
    proof (cases "allocatable_dims dimst")
      case True
      from alloc_casts_same[OF C(9) gnodeD(2)[OF N(2)] pr csc tcs[unfolded tyt] True gr]
      have qe: "qt = q" and ge: "gsz genv enc tyt = gsz genv enc ty" unfolding tyt by simp_all
      have cT: "is_complete_type tyt" unfolding tyt using view_dims(2)[OF wk _ ce] True by blast
      have nft: "\<not> dims_all_fixed dimst" using True dims_all_fixed_not_allocatable by blast
      show ?thesis using same[OF qe ge cT] tyt nft vt by blast
    next
      case na: False
      have kind: "\<not> is_complete_type tyt \<or> (\<exists>e dimst. tyt = CoreTy_Array e dimst \<and> dims_all_fixed dimst)"
        using complete_dims_allocatable[OF wk, of ety] na unfolding tyt by blast
      have nt: "ptr_regions_disjoint (q, gsz genv enc ty) rg \<and> \<not> ptr_in X q"
        if t2: "(a, p2, q2) \<in> W" and pc2: "piece fmn stn ms0 (WT_Target a p2 q2) = Some (rg, X)"
          and al: "lvalues_alias (a, kp) (a, p2)" for p2 q2 rg X
      proof -
        have "(p2, q2) = (pt, qt)"
        proof (rule ccontr)
          assume "(p2, q2) \<noteq> (pt, qt)"
          then have "(pt, qt) \<noteq> (p2, q2)" by auto
          from ce_targets_ok[unfolded targets_ok_def, THEN conjunct2, rule_format, OF _ _ this, of a]
               t t2 have "\<not> lvalues_alias (a, pt) (a, p2)" by (simp add: ce_fields(2))
          with al show False by (simp add: lvalues_alias_def at no_cast_strip[OF C(2)])
        qed
        then have e: "p2 = pt" "q2 = qt" by simp_all
        show ?thesis using cv_at_apart[OF cn[unfolded ty] nf t pc2[unfolded e] at tpt kind] unfolding ty .
      qed
      have ne: "\<not> empty_array ty" unfolding ty using nf by simp
      have "take (gsz genv enc ty) bs' = take (gsz genv enc ty) bs"
        by (rule cv_node_kept[OF cn ne le_refl]) (use nt in blast)
      with mem_read_length[OF C(6)] mem_read_length[OF C(9)] have be: "bs' = bs" by simp
      from gnodeD(2)[OF N(1)] obtain al sizes elems where v: "v = CV_Array al sizes elems"
        unfolding ty by (cases v) simp_all
      have "b \<in> reach_blocks genv enc (MS_Mem ms0) ty v bs"
        unfolding ty v by (rule desc_data_reached[OF nf dp[unfolded be]])
      then show ?thesis by blast
    qed
  qed
qed

(* One step from a node with no target at or above it: the same step in the
   memory of the entry, to the same place. *)
lemma cv_step:
  assumes cn: "cnode a kp q ty v bs v' bs'"
    and nt: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> \<not> path_prefix (strip_casts pt) kp"
    and ps: "path_step genv enc (MS_Mem msb) ty bs' s = Some (ty1, bs1', l1)" and sg: "step_get v' s = Some v1'"
    and nc: "\<not> is_cast s"
  shows "\<exists>v1 bs1. cnode a (kp @ [s]) (loc_ptr q l1) ty1 v1 bs1 v1' bs1'
            \<and> reach_blocks genv enc (MS_Mem ms0) ty1 v1 bs1 \<subseteq> reach_blocks genv enc (MS_Mem ms0) ty v bs"
proof -
  note C = cnodeD[OF cn] and N = cnode_nodes[OF cn]
  have tag: "\<forall>dt targs. ty = CoreTy_Datatype dt targs \<longrightarrow> take (tag_size genv dt) bs' = take (tag_size genv dt) bs"
    using cv_tag_kept[OF _ nt] cn by blast
  have desc: "\<forall>elemTy dims. ty = CoreTy_Array elemTy dims \<longrightarrow> \<not> dims_all_fixed dims \<longrightarrow> bs' = bs"
    using cv_desc_kept[OF _ _ nt] cn by blast
  from step_sync[OF gnodeD(2)[OF N(1)] gnodeD(2)[OF N(2)] tag desc ps sg nc] obtain v1 bs1 where
    sg0: "step_get v s = Some v1" and ps0: "path_step genv enc (MS_Mem ms0) ty bs s = Some (ty1, bs1, l1)" by blast
  note L0 = cv_child0[OF C(1) C(4) C(3) C(5) C(6) ps0 sg0 nc, unfolded no_cast_strip[OF C(2)]]
  note L1 = cv_child'[OF C(1) C(7) C(3) C(8) C(9) ps sg nc, unfolded no_cast_strip[OF C(2)]]
  have nck: "no_cast (kp @ [s])" using C(2) nc by (simp add: no_cast_append no_cast_Cons not_is_cast_iff)
  have "cnode a (kp @ [s]) (loc_ptr q l1) ty1 v1 bs1 v1' bs1'"
    unfolding cnode_def using C(1) nck L0(2) L0(1) L0(3) gnodeD(1)[OF L0(4)] L1(1) L1(3) gnodeD(1)[OF L1(4)]
    by blast
  moreover have "reach_blocks genv enc (MS_Mem ms0) ty1 v1 bs1 \<subseteq> reach_blocks genv enc (MS_Mem ms0) ty v bs"
    by (rule path_step_reach[OF venc gnodeD(2)[OF N(1)] ps0 sg0])
  ultimately show ?thesis by blast
qed

(* A walk without casts that the exit takes from a node, no target of the
   callee at or above the nodes before its end: the entry takes it too, to
   the same place. *)
lemma cv_sync:
  "cnode a kp q ty v bs v' bs'
   \<Longrightarrow> path_loc genv enc (MS_Mem msb) ty bs' rho = Some (ty2, bs2', l) \<Longrightarrow> get_value_at_path v' rho = Inr v2'
   \<Longrightarrow> no_cast rho
   \<Longrightarrow> \<forall>r1 r2 pt qt. rho = r1 @ r2 \<longrightarrow> r2 \<noteq> [] \<longrightarrow> (a, pt, qt) \<in> W \<longrightarrow> \<not> path_prefix (strip_casts pt) (kp @ r1)
   \<Longrightarrow> \<exists>v2 bs2. cnode a (kp @ rho) (loc_ptr q l) ty2 v2 bs2 v2' bs2'"
proof (induction rho arbitrary: kp q ty v bs v' bs' l)
  case Nil
  from Nil.prems(2,3) have e: "ty2 = ty" "bs2' = bs'" "l = PL_Here 0" "v2' = v'" by simp_all
  have "cnode a (kp @ []) (loc_ptr q (PL_Here 0)) ty v bs v' bs'" using Nil.prems(1) by simp
  then show ?case unfolding e by blast
next
  case (Cons s r)
  from path_loc_ConsD[OF Cons.prems(2)] obtain ty1 bs1' l1 l' where
    ps: "path_step genv enc (MS_Mem msb) ty bs' s = Some (ty1, bs1', l1)"
    and pl1: "path_loc genv enc (MS_Mem msb) ty1 bs1' r = Some (ty2, bs2', l')" and le: "l = loc_compose l1 l'"
    by blast
  from Cons.prems(3) obtain v1' where sg: "step_get v' s = Some v1'" and gv1: "get_value_at_path v1' r = Inr v2'"
    unfolding get_value_at_path_Cons by blast
  from Cons.prems(4) have nc: "\<not> is_cast s" and ncr: "no_cast r" by (simp_all add: no_cast_Cons is_cast_iff)
  have nt: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> \<not> path_prefix (strip_casts pt) kp"
    using Cons.prems(5)[rule_format, of "[]" "s # r"] by simp
  from cv_step[OF Cons.prems(1) nt ps sg nc] obtain v1 bs1 where
    c1: "cnode a (kp @ [s]) (loc_ptr q l1) ty1 v1 bs1 v1' bs1'" by blast
  have nt': "\<forall>r1 r2 pt qt. r = r1 @ r2 \<longrightarrow> r2 \<noteq> [] \<longrightarrow> (a, pt, qt) \<in> W
               \<longrightarrow> \<not> path_prefix (strip_casts pt) ((kp @ [s]) @ r1)"
  proof (intro allI impI)
    fix r1 r2 pt qt assume e: "r = r1 @ r2" and ne: "r2 \<noteq> []" and t: "(a, pt, qt) \<in> W"
    from Cons.prems(5)[rule_format, of "s # r1" r2 pt qt] e ne t
    show "\<not> path_prefix (strip_casts pt) ((kp @ [s]) @ r1)" by simp
  qed
  from Cons.IH[OF c1 pl1 gv1 ncr nt'] obtain v2 bs2 where
    c2: "cnode a ((kp @ [s]) @ r) (loc_ptr (loc_ptr q l1) l') ty2 v2 bs2 v2' bs2'" by blast
  show ?case using c2 unfolding le loc_ptr_compose by auto
qed

(* The block of a descriptor below a node that no target of the callee is
   strictly above: reached by a target of the callee at the exit, or reached
   by the node at the entry. *)
lemma cv_desc:
  "cnode a kp q ty v bs v' bs'
   \<Longrightarrow> \<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> path_prefix (strip_casts pt) kp \<longrightarrow> strip_casts pt = kp
   \<Longrightarrow> desc_at (MS_Mem msb) b ty v' bs' rho
   \<Longrightarrow> b \<in> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..} \<or> b \<in> reach_blocks genv enc (MS_Mem ms0) ty v bs"
proof (induction rho arbitrary: kp q ty v bs v' bs')
  case Nil
  note cn = Nil.prems(1)
  show ?case
  proof (cases "\<exists>pt qt. (a, pt, qt) \<in> W \<and> strip_casts pt = kp")
    case True
    then obtain pt qt where t: "(a, pt, qt) \<in> W" and at: "strip_casts pt = kp" by blast
    show ?thesis by (rule cv_at_target[OF cn t at Nil.prems(3)])
  next
    case False
    with Nil.prems(2) have nt: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> \<not> path_prefix (strip_casts pt) kp" by blast
    from desc_at_NilD[OF Nil.prems(3)] obtain ety dims off where ty: "ty = CoreTy_Array ety dims"
      and nf: "\<not> dims_all_fixed dims" and dp: "desc_ptr enc bs' = Some (MP_Addr b off)" by blast
    have be: "bs' = bs" by (rule cv_desc_kept[OF cn[unfolded ty] nf nt])
    from gnodeD(2)[OF cnode_nodes(1)[OF cn]] obtain al sizes elems where v: "v = CV_Array al sizes elems"
      unfolding ty by (cases v) simp_all
    have "b \<in> reach_blocks genv enc (MS_Mem ms0) ty v bs"
      unfolding ty v by (rule desc_data_reached[OF nf dp[unfolded be]])
    then show ?thesis by blast
  qed
next
  case (Cons s r)
  note cn = Cons.prems(1)
  show ?case
  proof (cases "\<exists>pt qt. (a, pt, qt) \<in> W \<and> strip_casts pt = kp")
    case True
    then obtain pt qt where t: "(a, pt, qt) \<in> W" and at: "strip_casts pt = kp" by blast
    show ?thesis by (rule cv_at_target[OF cn t at Cons.prems(3)])
  next
    case False
    with Cons.prems(2) have nt: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> \<not> path_prefix (strip_casts pt) kp" by blast
    from desc_at_ConsD[OF Cons.prems(3)] obtain ty1 v1' bs1' l1 where nc: "\<not> is_cast s"
      and sg: "step_get v' s = Some v1'" and ps: "path_step genv enc (MS_Mem msb) ty bs' s = Some (ty1, bs1', l1)"
      and da1: "desc_at (MS_Mem msb) b ty1 v1' bs1' r" by blast
    from cv_step[OF cn nt ps sg nc] obtain v1 bs1 where
      c1: "cnode a (kp @ [s]) (loc_ptr q l1) ty1 v1 bs1 v1' bs1'"
      and r1: "reach_blocks genv enc (MS_Mem ms0) ty1 v1 bs1 \<subseteq> reach_blocks genv enc (MS_Mem ms0) ty v bs" by blast
    have nt1: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> path_prefix (strip_casts pt) (kp @ [s]) \<longrightarrow> strip_casts pt = kp @ [s]"
      using nt path_prefix_snoc by blast
    from Cons.IH[OF c1 nt1 da1] r1 show ?thesis by blast
  qed
qed


section \<open>The write set has not grown\<close>

(* The range of a piece of the caller is what it was: a cell's is its
   region, a target's is its place or, at a view type, the data of a
   descriptor that the callee did not write (the caller's aux_stable). *)
lemma cv_range:
  assumes t: "t \<in> wr_tags fm st" and pc: "piece fmv str msv t = Some (rg, X)"
  shows "rg \<in> frame_R fm st msE"
proof (cases t)
  case (WT_Cell a)
  with t have own: "a \<in> fm_own fm st" by simp
  have a: "a < length (IS_Store st)" by (rule fm_ownD(2)[OF own])
  from pc have rg: "rg = cell_range fm a" unfolding WT_Cell by (simp add: piece_def cv_cell_range[OF a])
  have "piece fm st msE (WT_Cell a)
          = Some (cell_range fm a, cell_reach genv enc (MS_Mem msE) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a))"
    by (simp add: piece_def)
  from frame_R_I[OF t[unfolded WT_Cell] this] show ?thesis unfolding rg .
next
  case (WT_Target a p q)
  with t have t0: "(a, p, q) \<in> FM_Wr fm" by (auto simp: wr_tags_def)
  have a: "a < length (IS_Store st)" by (rule target_facts(2)[OF fr si t0])
  from pc[unfolded WT_Target] obtain ty v' bs' where tp': "type_at_path genv (FM_Typing fmv ! a) p = Some ty"
    and rd': "mem_read (MS_Mem msv) q (gsz genv enc ty) = Some bs'" and rg: "rg = wr_range ty q bs'"
    by (rule piece_targetE)
  note tp = tp'[unfolded cv_cellv(1)[OF a]]
  from target_facts(8)[OF cv_frE cv_siE t0] tp obtain v bs where
    rd: "mem_read (MS_Mem msE) q (gsz genv enc ty) = Some bs"
    and pE: "piece fm st msE (WT_Target a p q) = Some (wr_range ty q bs, wr_reach (MS_Mem msE) ty v bs)"
    by auto
  have "wr_range ty q bs' = wr_range ty q bs"
  proof (cases "is_complete_type ty")
    case True
    then show ?thesis by (simp add: wr_range_def)
  next
    case False
    from ar_read[OF cv_aux t0 tp False] rd rd' have "bs' = bs" by simp
    then show ?thesis by simp
  qed
  with frame_R_I[OF t[unfolded WT_Target] pE] show ?thesis unfolding rg by simp
qed

(* F3. What a piece of the caller reaches when the callee has returned: what
   the caller's pieces reached at the call, and new blocks. A reached block
   is the data block of a descriptor at a path without casts of the cell
   (reach_desc_path). The walk to it from the piece is the walk of the
   entry until it meets a target of the callee (cv_step); from there on the
   block is reached by that target at the exit (cv_at_target), which is in
   the callee's write set of the entry or new (the callee's wr_le), and the
   callee's write set is inside the caller's (ce_X_sub). If it meets none,
   the descriptor is unchanged and the block was reached at the entry.

   A piece that is a target of the caller has a path with casts; the node at
   the path without them is reached from the cell (cv_sync: no target of the
   callee is strictly above it), and the piece is that node (an allocatable
   array at the same place) or its components are components of the node. *)
lemma cv_reach:
  assumes t: "t \<in> wr_tags fm st" and pc: "piece fmv str msv t = Some (rg, X)"
  shows "X \<subseteq> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..}"
proof (cases t)
  case (WT_Cell a)
  with t have own: "a \<in> fm_own fm st" by simp
  note O = fm_ownD[OF own]
  let ?T = "FM_Typing fm ! a" and ?rp = "region_ptr (FM_Regions fm ! a)" and ?v0 = "IS_Store st ! a"
  let ?v0' = "IS_Store post ! a"
  from pc have X: "X = cell_reach genv enc (MS_Mem msb) ?T ?v0' (FM_Regions fm ! a)"
    unfolding WT_Cell by (simp add: piece_def cv_cellv[OF O(2)] cv_store[OF O(2)] cv_mem)
  from cv_cell_nodes(1)[OF O(3)] obtain bsc where n0: "gnode (MS_Mem ms0) ?T ?rp ?v0 bsc"
    and cr0: "cell_reach genv enc (MS_Mem ms0) ?T ?v0 (FM_Regions fm ! a)
              = reach_blocks genv enc (MS_Mem ms0) ?T ?v0 bsc" by blast
  from cv_cell_nodes(2)[OF O(3)] obtain bsc' where n0': "gnode (MS_Mem msb) ?T ?rp ?v0' bsc'"
    and cr0': "cell_reach genv enc (MS_Mem msb) ?T ?v0' (FM_Regions fm ! a)
               = reach_blocks genv enc (MS_Mem msb) ?T ?v0' bsc'" by blast
  have cn: "cnode a [] ?rp ?T ?v0 bsc ?v0' bsc'"
    unfolding cnode_def using O(3) gnodeD(1)[OF n0] gnodeD(1)[OF n0'] by simp
  have X1: "reach_blocks genv enc (MS_Mem ms0) ?T ?v0 bsc \<subseteq> frame_X fm st ms1"
  proof -
    have "piece fm st ms1 (WT_Cell a)
          = Some (cell_range fmn a, cell_reach genv enc (MS_Mem ms0) ?T ?v0 (FM_Regions fm ! a))"
      unfolding ce_piece_old[OF t[unfolded WT_Cell], symmetric] by (simp add: piece_def cv_mut0(3,4,5)[OF O(3)])
    from frame_X_I[OF t[unfolded WT_Cell] this] show ?thesis unfolding cr0 .
  qed
  have nt: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> path_prefix (strip_casts pt) [] \<longrightarrow> strip_casts pt = []"
    by (simp add: path_prefix_def)
  show ?thesis
  proof
    fix b assume "b \<in> X"
    then have "b \<in> reach_blocks genv enc (MS_Mem msb) ?T ?v0' bsc'" unfolding X cr0' .
    from reach_desc_path[OF gnodeD(2)[OF n0'] this] obtain rho where
      da: "desc_at (MS_Mem msb) b ?T ?v0' bsc' rho" by blast
    from cv_desc[OF cn nt da] X1 show "b \<in> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..}" by blast
  qed
next
  case (WT_Target a p q)
  with t have t0: "(a, p, q) \<in> FM_Wr fm" by simp
  note TF = target_facts[OF fr si t0]
  note M = cv_mut0[OF TF(3)]
  let ?T = "FM_Typing fm ! a" and ?rp = "region_ptr (FM_Regions fm ! a)" and ?v0 = "IS_Store st ! a"
  let ?v0' = "IS_Store post ! a" and ?M0 = "MS_Mem ms0" and ?M' = "MS_Mem msb" and ?k = "strip_casts p"
  \<comment> \<open>the piece in the view\<close>
  from pc[unfolded WT_Target] obtain ty v' bs' where tpv: "type_at_path genv (FM_Typing fmv ! a) p = Some ty"
    and gvv: "get_value_at_path (IS_Store str ! a) p = Inr v'"
    and rdv: "mem_read (MS_Mem msv) q (gsz genv enc ty) = Some bs'" and Xe: "X = wr_reach (MS_Mem msv) ty v' bs'"
    by (rule piece_targetE)
  note tp = tpv[unfolded cv_cellv(1)[OF TF(2)]] and gv' = gvv[unfolded cv_store[OF TF(2)]]
    and rd' = rdv[unfolded cv_mem]
  have po': "place_of (FM_Foot fm) genv enc ?M' ?T ?rp p q" using ar_place[OF cv_aux t0] by (simp add: cv_mem)
  \<comment> \<open>the piece at the entry\<close>
  from TF(8) tp obtain v where gv: "get_value_at_path ?v0 p = Inr v" by auto
  have lp1: "lv_place F1 fm ms1 a p q" unfolding lv_place_plain[OF TF(4)] by (rule place_of_mono[OF TF(7) F1])
  note lp0 = ce_lv_place_old[OF lp1 TF(2)]
  have po0: "place_of (FM_Foot fmn) genv enc ?M0 ?T ?rp p q"
    using lp0 by (simp add: lv_place_plain[OF mut_plain[OF fr_owned[OF frn] M(1)]] M(3) M(4))
  from loc_piece[OF frn M(1) lp0 tp[folded M(3)] gv[folded M(5)]] obtain bs where nd0: "gnode ?M0 ty q v bs"
    and pc0: "piece fmn stn ms0 (WT_Target a p q) = Some (wr_range ty q bs, wr_reach ?M0 ty v bs)" by blast
  have X1: "wr_reach ?M0 ty v bs \<subseteq> frame_X fm st ms1"
    by (rule frame_X_I[OF t[unfolded WT_Target] pc0[unfolded ce_piece_old[OF t[unfolded WT_Target]]]])
  \<comment> \<open>the cell\<close>
  from cv_cell_nodes(1)[OF TF(3)] obtain bsc where n0: "gnode ?M0 ?T ?rp ?v0 bsc" by blast
  from cv_cell_nodes(2)[OF TF(3)] obtain bsc' where n0': "gnode ?M' ?T ?rp ?v0' bsc'" by blast
  note rdc = gnodeD(1)[OF n0] and repc = gnodeD(2)[OF n0] and rdc' = gnodeD(1)[OF n0'] and repc' = gnodeD(2)[OF n0']
  have cn0: "cnode a [] ?rp ?T ?v0 bsc ?v0' bsc'" unfolding cnode_def using TF(3) rdc rdc' by simp
  from gnode_walk[OF n0' po' gv'] tp obtain bsx where ndx: "gnode ?M' ty q v' bsx" by auto
  have "bsx = bs'" using gnodeD(1)[OF ndx] rd' by simp
  note nd' = ndx[unfolded this]
  \<comment> \<open>the node at the path without casts\<close>
  from norm_path_split[of p] obtain cs where np: "norm_path p = ?k @ cs" and csc: "\<forall>x \<in> set cs. is_cast x" by blast
  have nck: "no_cast ?k" unfolding no_cast_def using strip_casts_no_cast[of _ p] by (auto simp: is_cast_iff)
  note P' = place_of_norm[OF repc' rdc' po' gv', unfolded np]
  note Tn = type_at_norm_path[OF tp, unfolded np]
  from place_of_appendD[OF P'] obtain qk' tyk where pk': "place_of (FM_Foot fm) genv enc ?M' ?T ?rp ?k qk'"
    and tk: "type_at_path genv ?T ?k = Some tyk" and pr': "place_of (FM_Foot fm) genv enc ?M' tyk qk' cs q" by blast
  have tcs: "type_at_path genv tyk cs = Some ty" using Tn by (simp add: type_at_path_append tk)
  from get_value_at_path_appendD[OF get_at_norm_path[OF gv', unfolded np]] obtain vk' where
    gk': "get_value_at_path ?v0' ?k = Inr vk'" and gc': "get_value_at_path vk' cs = Inr v'" by blast
  from get_value_at_path_appendD[OF get_at_norm_path[OF gv, unfolded np]] obtain vk0 where
    gk0: "get_value_at_path ?v0 ?k = Inr vk0" and gc0: "get_value_at_path vk0 cs = Inr v" by blast
  \<comment> \<open>no target of the callee is strictly above it: a target of the callee extends a target of the caller\<close>
  have above: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> path_prefix (strip_casts pt) ?k \<longrightarrow> strip_casts pt = ?k"
  proof (intro allI impI)
    fix pt qt assume tw: "(a, pt, qt) \<in> W" and pf: "path_prefix (strip_casts pt) ?k"
    from ce_target(5)[OF tw] TF(1) fm_ownD(1)[of a fm st] obtain p0 q0 rest where
      t1: "(a, p0, q0) \<in> FM_Wr fm" and pt: "pt = p0 @ rest" by fastforce
    have "(p0, q0) = (p, q)"
    proof (rule ccontr)
      assume ne: "(p0, q0) \<noteq> (p, q)"
      from si_targets[OF si, unfolded targets_ok_def, THEN conjunct2, rule_format, OF t1 t0 ne]
      have "\<not> path_prefix (strip_casts p0) ?k" unfolding lvalues_alias_def by simp
      moreover have "path_prefix (strip_casts p0) ?k"
        by (rule path_prefix_appendD[OF pf[unfolded pt strip_casts_append]])
      ultimately show False by blast
    qed
    then have e: "strip_casts pt = ?k @ strip_casts rest" unfolding pt by (simp add: strip_casts_append)
    from path_prefix_append_same[OF pf[unfolded e]] show "strip_casts pt = ?k" unfolding e by simp
  qed
  \<comment> \<open>the walk from the cell to it is the walk of the entry\<close>
  from path_loc_defined[OF venc repc' gk' nck] obtain tyk2 bsk' lk where
    plk: "path_loc genv enc ?M' ?T bsc' ?k = Some (tyk2, bsk', lk)" by blast
  have ntk: "\<forall>r1 r2 pt qt. ?k = r1 @ r2 \<longrightarrow> r2 \<noteq> [] \<longrightarrow> (a, pt, qt) \<in> W
               \<longrightarrow> \<not> path_prefix (strip_casts pt) ([] @ r1)"
  proof (intro allI impI notI)
    fix r1 r2 pt qt assume e: "?k = r1 @ r2" and ne: "r2 \<noteq> []" and tw: "(a, pt, qt) \<in> W"
      and pf: "path_prefix (strip_casts pt) ([] @ r1)"
    from pf have pf1: "path_prefix (strip_casts pt) r1" by simp
    have "path_prefix (strip_casts pt) ?k" unfolding e by (rule path_prefix_appendI[OF pf1])
    with above tw have "strip_casts pt = r1 @ r2" unfolding e by blast
    from path_prefix_append_same[OF pf1[unfolded this]] ne show False by simp
  qed
  from cv_sync[OF cn0 plk gk' nck ntk] obtain vk bsk where
    cnk0: "cnode a ([] @ ?k) (loc_ptr ?rp lk) tyk2 vk bsk vk' bsk'" by blast
  define qk where "qk = loc_ptr ?rp lk"
  have cnk1: "cnode a ?k qk tyk2 vk bsk vk' bsk'" using cnk0 unfolding qk_def by simp
  have "tyk2 = tyk" using cnodeD(3)[OF cnk1] tk by simp
  note cnk = cnk1[unfolded this]
  note CK = cnodeD[OF cnk] and NK = cnode_nodes[OF cnk]
  have vke: "vk = vk0" using CK(5) gk0 by simp
  have qke: "qk' = qk" by (rule cf_place_unique[OF rdc' repc' nck gk' CK(7) pk'])
  note prk = pr'[unfolded qke]
  show ?thesis
  proof
    fix b assume bX: "b \<in> X"
    then have br: "b \<in> reach_blocks genv enc ?M' ty v' bs'" unfolding Xe cv_mem wr_reach_def by (auto split: if_splits)
    from reach_desc_path[OF gnodeD(2)[OF nd'] br] obtain rho where da: "desc_at ?M' b ty v' bs' rho" by blast
    show "b \<in> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..}"
    proof (cases rho)
      case Nil
      \<comment> \<open>the piece is a descriptor and the block its data: an allocatable array, at the place of the node\<close>
      from desc_at_NilD[OF da[unfolded Nil]] obtain ety dims off where ty: "ty = CoreTy_Array ety dims"
        and nf: "\<not> dims_all_fixed dims" and dp: "desc_ptr enc bs' = Some (MP_Addr b off)" by blast
      have cT: "is_complete_type ty"
      proof (rule ccontr)
        assume "\<not> is_complete_type ty"
        with bX dp show False unfolding Xe cv_mem wr_reach_def by simp
      qed
      have same: "q = qk \<and> gsz genv enc tyk = gsz genv enc ty
                  \<and> (\<exists>dimsk. tyk = CoreTy_Array ety dimsk \<and> \<not> dims_all_fixed dimsk)"
      proof (cases "cs = []")
        case True
        from prk tcs show ?thesis unfolding True ty using nf by simp
      next
        case False
        from casts_type[OF csc False tcs] ty have wk: "array_dims_well_kinded dims" by auto
        have al: "allocatable_dims dims" by (rule complete_dims_allocatable[OF wk cT[unfolded ty] nf])
        from alloc_casts_same[OF CK(9) gnodeD(2)[OF NK(2)] prk csc tcs[unfolded ty] al gc']
        show ?thesis unfolding ty using dims_all_fixed_not_allocatable by auto
      qed
      then obtain dimsk where qe: "q = qk" and ge: "gsz genv enc tyk = gsz genv enc ty"
        and tyk: "tyk = CoreTy_Array ety dimsk" and nfk: "\<not> dims_all_fixed dimsk" by blast
      have be': "bsk' = bs'" using CK(9) rd' unfolding qe ge by simp
      have be: "bsk = bs" using CK(6) gnodeD(1)[OF nd0] unfolding qe ge by simp
      have da_k: "desc_at ?M' b tyk vk' bsk' []" unfolding desc_at_def tyk be' using nfk dp by simp
      from cv_desc[OF cnk above da_k]
      show ?thesis
      proof
        assume "b \<in> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..}"
        then show ?thesis .
      next
        assume b0: "b \<in> reach_blocks genv enc ?M0 tyk vk bsk"
        have "reach_blocks genv enc ?M0 tyk vk bsk = reach_blocks genv enc ?M0 ty v bs"
        proof (cases "cs = []")
          case True
          from gc0 tcs have "v = vk0" "ty = tyk" unfolding True by simp_all
          then show ?thesis unfolding be vke by simp
        next
          case False
          from casts_array[OF csc False gc0] obtain al sizes elems al' where "vk0 = CV_Array al sizes elems"
            and "v = CV_Array al' sizes elems" by blast
          then show ?thesis unfolding be vke tyk ty using nf nfk by simp
        qed
        moreover have "wr_reach ?M0 ty v bs = reach_blocks genv enc ?M0 ty v bs" using cT by (simp add: wr_reach_def)
        ultimately show ?thesis using b0 X1 by blast
      qed
    next
      case (Cons s r)
      from desc_at_ConsD[OF da[unfolded Cons]] obtain ty1 v1' bs1' l1 where nc: "\<not> is_cast s"
        and sg: "step_get v' s = Some v1'" and ps: "path_step genv enc ?M' ty bs' s = Some (ty1, bs1', l1)"
        and da1: "desc_at ?M' b ty1 v1' bs1' r" by blast
      note L' = cv_child'[OF TF(3) po' tp gv' rd' ps sg nc]
      have nc1: "no_cast [s]" using nc by (simp add: no_cast_Cons not_is_cast_iff)
      have nck1: "no_cast (?k @ [s])" using nck nc1 by (simp add: no_cast_append)
      show ?thesis
      proof (cases "\<exists>pt qt. (a, pt, qt) \<in> W \<and> strip_casts pt = ?k")
        case True
        then obtain pt qt where tw: "(a, pt, qt) \<in> W" and at: "strip_casts pt = ?k" by blast
        have "reach_blocks genv enc ?M' ty1 v1' bs1' \<subseteq> frame_X fm st ms1 \<union> {MM_Next (MS_Mem ms1)..}"
          by (rule cv_under_target[OF tw nc, unfolded at, OF L'(1) L'(2) L'(3) gnodeD(1)[OF L'(4)]])
        with desc_at_reach[OF da1 gnodeD(2)[OF L'(4)]] show ?thesis by blast
      next
        case False
        with above have ntk': "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> \<not> path_prefix (strip_casts pt) ?k" by blast
        \<comment> \<open>the component, from the node\<close>
        have sgk: "step_get vk' s = Some v1'" using casts_step_get[OF csc gc' nc] sg by simp
        then have "get_value_at_path vk' [s] = Inr v1'" unfolding get_value_at_path_Cons by simp
        from path_loc_defined[OF venc gnodeD(2)[OF NK(2)] this nc1] obtain tyx bsx' lx0 where
          plx: "path_loc genv enc ?M' tyk bsk' [s] = Some (tyx, bsx', lx0)" by blast
        from path_loc_ConsD[OF plx] obtain tyy bsy lx ly where
          psk0: "path_step genv enc ?M' tyk bsk' s = Some (tyy, bsy, lx)"
          and "path_loc genv enc ?M' tyy bsy [] = Some (tyx, bsx', ly)" by blast
        then have psk: "path_step genv enc ?M' tyk bsk' s = Some (tyx, bsx', lx)" by simp
        from cv_step[OF cnk ntk' psk sgk nc] obtain v1 bs1 where
          c1x: "cnode a (?k @ [s]) (loc_ptr qk lx) tyx v1 bs1 v1' bsx'" by blast
        note C1x = cnodeD[OF c1x]
        have tye: "tyx = ty1" using C1x(3) L'(2) by simp
        have qe1: "loc_ptr q l1 = loc_ptr qk lx" by (rule cf_place_unique[OF rdc' repc' nck1 C1x(8) C1x(7) L'(1)])
        have be1: "bsx' = bs1'" using C1x(9) gnodeD(1)[OF L'(4)] unfolding tye qe1 by simp
        note c1 = c1x[unfolded tye be1]
        note C1 = cnodeD[OF c1] and N1 = cnode_nodes[OF c1]
        \<comment> \<open>at the entry it is a component of the piece\<close>
        from get_value_at_path_appendD[OF C1(5)] gk0 have "get_value_at_path vk0 [s] = Inr v1" by auto
        then have "step_get vk0 s = Some v1" unfolding get_value_at_path_Cons by simp
        with casts_step_get[OF csc gc0 nc] have sg0: "step_get v s = Some v1" by simp
        then have "get_value_at_path v [s] = Inr v1" unfolding get_value_at_path_Cons by simp
        from path_loc_defined[OF venc gnodeD(2)[OF nd0] this nc1] obtain tye0 bse le0 where
          ple: "path_loc genv enc ?M0 ty bs [s] = Some (tye0, bse, le0)" by blast
        from path_loc_ConsD[OF ple] obtain tyz bsz le lz where
          ps00: "path_step genv enc ?M0 ty bs s = Some (tyz, bsz, le)"
          and "path_loc genv enc ?M0 tyz bsz [] = Some (tye0, bse, lz)" by blast
        then have ps0: "path_step genv enc ?M0 ty bs s = Some (tye0, bse, le)" by simp
        note L0 = cv_child0[OF TF(3) po0 tp gv gnodeD(1)[OF nd0] ps0 sg0 nc]
        have tye0: "tye0 = ty1" using L0(2) C1(3) by simp
        have qe0: "loc_ptr q le = loc_ptr qk lx" by (rule cf_place_unique[OF rdc repc nck1 C1(5) C1(4) L0(1)])
        have be0: "bse = bs1" using gnodeD(1)[OF L0(4)] C1(6) unfolding tye0 qe0 by simp
        have "wr_reach ?M0 ty1 v1 bs1 = reach_blocks genv enc ?M0 ty1 v1 bs1" using N1(3) by (simp add: wr_reach_def)
        with L0(5)[unfolded tye0 be0] X1 have r1: "reach_blocks genv enc ?M0 ty1 v1 bs1 \<subseteq> frame_X fm st ms1" by blast
        have above1: "\<forall>pt qt. (a, pt, qt) \<in> W \<longrightarrow> path_prefix (strip_casts pt) (?k @ [s])
                        \<longrightarrow> strip_casts pt = ?k @ [s]"
          using ntk' path_prefix_snoc by blast
        from cv_desc[OF c1 above1 da1] r1 show ?thesis by blast
      qed
    qed
  qed
qed

theorem cv_wr_le: "wr_le msE (frame_R fmv str msv) (frame_X fmv str msv) (frame_R fm st msE) (frame_X fm st msE)"
  unfolding wr_le_def
proof (intro conjI subsetI ballI)
  fix b assume "b \<in> frame_X fmv str msv"
  then obtain t rg X where t: "t \<in> wr_tags fmv str" and pc: "piece fmv str msv t = Some (rg, X)" and bX: "b \<in> X"
    by (rule frame_X_E)
  from cv_reach[OF t[unfolded cv_tags] pc] bX show "b \<in> frame_X fm st msE \<union> {MM_Next (MS_Mem msE)..}"
    unfolding cv_XE nxE by blast
next
  fix rg assume "rg \<in> frame_R fmv str msv"
  then obtain t X where t: "t \<in> wr_tags fmv str" and pc: "piece fmv str msv t = Some (rg, X)" by (rule frame_R_E)
  from cv_range[OF t[unfolded cv_tags] pc]
  show "rg \<in> frame_R fm st msE \<or> ptr_in {MM_Next (MS_Mem msE)..} (fst rg)" by blast
qed


section \<open>The invariant: the clauses that read the write set\<close>

(* What was protected at the call is protected in the view: the write set has
   grown by new blocks only, and the protected value is in old blocks. *)
lemma cv_prot:
  assumes po: "prot_ok fm st msE ty v r" and va: "val_at (FM_Foot fm) msE (region_ptr r) ty v"
    and rg: "cell_ranges (MS_Mem msv) ty v' r = cell_ranges (MS_Mem msE) ty v r"
    and rc: "cell_reach genv enc (MS_Mem msv) ty v' r = cell_reach genv enc (MS_Mem msE) ty v r"
  shows "prot_ok fmv str msv ty v' r"
proof -
  let ?N1 = "MM_Next (MS_Mem ms1)"
  from va obtain bs where pin: "ptr_in (FM_Foot fm) (region_ptr r)"
    and rd: "mem_read (MS_Mem msE) (region_ptr r) (gsz genv enc ty) = Some bs"
    and rb: "reach_blocks genv enc (MS_Mem msE) ty v bs \<subseteq> FM_Foot fm" unfolding val_at_def by blast
  have fb: "FM_Foot fm \<subseteq> {..<?N1}" by (rule fr_foot_below[OF fr])
  have rF: "fst r < ?N1" using pin fb by (auto simp: region_ptr_def)
  have rbytes: "region_bytes genv enc (MS_Mem msE) ty r = Some bs" unfolding region_bytes_def by (rule rd)
  have cre: "cell_reach genv enc (MS_Mem msE) ty v r = reach_blocks genv enc (MS_Mem msE) ty v bs"
    unfolding cell_reach_def rbytes by simp
  have cra: "cell_ranges (MS_Mem msE) ty v r = reach_ranges genv enc (MS_Mem msE) ty v bs"
    unfolding cell_ranges_def rbytes by simp
  have crF: "cell_reach genv enc (MS_Mem msE) ty v r \<subseteq> {..<?N1}" unfolding cre using rb fb by blast
  have rgF: "b < ?N1" if "(MP_Addr b off, n) \<in> cell_ranges (MS_Mem msE) ty v r" for b off n
  proof -
    from that have "b \<in> reach_blocks genv enc (MS_Mem msE) ty v bs" unfolding cra reach_ranges_blocks by blast
    with rb fb show ?thesis by blast
  qed
  note P = po[unfolded prot_ok_def]
  note WL = cv_wr_le[unfolded wr_le_def nxE]
  have new: "ptr_regions_disjoint rg' rgw"
    if nw: "ptr_in {?N1..} (fst rgw)" and old: "\<And>b off. fst rg' = MP_Addr b off \<Longrightarrow> b < ?N1" for rg' rgw
  proof (cases "fst rg'")
    case MP_Null
    then show ?thesis by (simp add: ptr_regions_disjoint_def)
  next
    case (MP_Addr b' off')
    from nw obtain b off where e: "fst rgw = MP_Addr b off" and bn: "b \<in> {?N1..}" by (rule ptr_in_AddrE)
    from old[OF MP_Addr] bn show ?thesis unfolding ptr_regions_disjoint_def MP_Addr e by simp
  qed
  show ?thesis
    unfolding prot_ok_def rg rc
  proof (intro conjI ballI)
    fix rgw assume w: "rgw \<in> frame_R fmv str msv"
    from WL w have "rgw \<in> frame_R fm st msE \<or> ptr_in {?N1..} (fst rgw)" by blast
    then show "ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rgw"
    proof
      assume "rgw \<in> frame_R fm st msE"
      with P show ?thesis by blast
    next
      assume nw: "ptr_in {?N1..} (fst rgw)"
      show ?thesis by (rule new[OF nw]) (use rF in \<open>simp add: region_ptr_def\<close>)
    qed
  next
    fix rgw rg' assume w: "rgw \<in> frame_R fmv str msv" and r': "rg' \<in> cell_ranges (MS_Mem msE) ty v r"
    from WL w have "rgw \<in> frame_R fm st msE \<or> ptr_in {?N1..} (fst rgw)" by blast
    then show "ptr_regions_disjoint rg' rgw"
    proof
      assume "rgw \<in> frame_R fm st msE"
      with P r' show ?thesis by blast
    next
      assume nw: "ptr_in {?N1..} (fst rgw)"
      show ?thesis
      proof (rule new[OF nw])
        fix b off assume "fst rg' = MP_Addr b off"
        then have "(MP_Addr b off, snd rg') \<in> cell_ranges (MS_Mem msE) ty v r" using r' by (metis prod.collapse)
        then show "b < ?N1" by (rule rgF)
      qed
    qed
  next
    show "fst r \<notin> frame_X fmv str msv" using WL P rF by auto
    have Xsub: "frame_X fmv str msv \<subseteq> frame_X fm st msE \<union> {?N1..}" using WL by blast
    have "b \<notin> frame_X fmv str msv" if b: "b \<in> cell_reach genv enc (MS_Mem msE) ty v r" for b
    proof -
      from b crF have "b < ?N1" by blast
      moreover from b P have "b \<notin> frame_X fm st msE" by blast
      ultimately show ?thesis using Xsub by auto
    qed
    then show "cell_reach genv enc (MS_Mem msE) ty v r \<inter> frame_X fmv str msv = {}" by blast
  qed
qed

lemma cv_share: "share_ok fmv str msv"
  unfolding share_ok_def
proof (intro conjI allI impI)
  fix c assume c0: "c < length (IS_Store str)" and nm0: "c \<notin> FM_Mut fmv" and al0: "FM_Alias fmv c = None"
  from c0 have c: "c < length (IS_Store st)" by (simp add: cv_str)
  from nm0 have nm: "c \<notin> FM_Mut fm" by (simp add: cv_mut)
  from al0 have al: "FM_Alias fm c = None" by (simp add: cv_cellv(4)[OF c])
  have po: "prot_ok fm st msE (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using si_share[OF cv_siE] c nm al unfolding share_ok_def by blast
  note va = frame_rel_cell[OF cv_frE c al]
  show "prot_ok fmv str msv (FM_Typing fmv ! c) (IS_Store str ! c) (FM_Regions fmv ! c)"
    unfolding cv_cellv(1,2)[OF c] cv_store[OF c]
    by (rule cv_prot[OF po va cv_const(2)[OF c nm al] cv_const(1)[OF c nm al]])
next
  fix g v ty assume g0: "fmlookup (IS_Globals str) g = Some v" and ty: "fmlookup (TE_GlobalVars genv) g = Some ty"
  from g0 have g: "fmlookup (IS_Globals st) g = Some v" by (simp add: cv_str cv_globals)
  have po: "prot_ok fm st msE ty v (FM_GRegion fm g)"
    using si_share[OF cv_siE] g ty unfolding share_ok_def by blast
  note va = frame_rel_global[OF cv_frE g ty]
  have "prot_ok fmv str msv ty v (FM_GRegion fm g)"
    by (rule cv_prot[OF po va cv_global(2)[OF g ty] cv_global(1)[OF g ty]])
  then show "prot_ok fmv str msv ty v (FM_GRegion fmv g)" by (simp add: cv_fmv(8) cv_fm'(5))
qed

lemma cv_pieces: "pieces_ok fmv str msv"
proof (rule pieces_ok_geom[where G = "FM_Foot fm", OF cv_frame_rel cv_targets_ok])
  fix a p q assume "(a, p, q) \<in> FM_Wr fmv"
  then have t: "(a, p, q) \<in> FM_Wr fm" by (simp add: cv_fmv(5))
  have a: "a < length (IS_Store st)" by (rule target_facts(2)[OF fr si t])
  have al: "FM_Alias fmv a = None" using target_facts(4)[OF fr si t] cv_cellv(4)[OF a] by simp
  have "place_of (FM_Foot fm) genv enc (MS_Mem msv) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
    by (rule ar_place[OF cv_aux t])
  then show "lv_place (FM_Foot fm) fmv msv a p q" unfolding lv_place_plain[OF al] cv_cellv(1,2)[OF a] .
qed

(* What the caller's variables say stays true: a state that the write set of
   the view allows from the view is one that the caller's write set at the
   call allows from the state of the call. *)
lemma cv_aux_stable: "aux_stable cg fmv str msv"
  unfolding aux_stable_def cv_ret_range
proof (intro allI impI)
  fix ms3 assume e: "ext_frame (frame_R fmv str msv \<union> ret_range cg fm st) (frame_X fmv str msv) msv ms3"
  let ?R = "frame_R fm st msE \<union> ret_range cg fm st" and ?X = "frame_X fm st msE"
  let ?mv = "msv \<lparr> MS_Stack := MS_Stack msE \<rparr>"
  from ext_frame_restack[OF e, of "MS_Stack msE"] obtain new where
    e': "ext_frame (frame_R fmv str msv \<union> ret_range cg fm st) (frame_X fmv str msv) ?mv
           (ms3 \<lparr> MS_Stack := new @ MS_Stack msE \<rparr>)" by blast
  let ?m3 = "ms3 \<lparr> MS_Stack := new @ MS_Stack msE \<rparr>"
  have wl': "wr_le msE (frame_R fmv str msv \<union> ret_range cg fm st) (frame_X fmv str msv) ?R ?X"
    by (rule wr_le_Un[OF cv_wr_le])
  have stk: "\<forall>b \<in> set (MS_Stack ?mv). b \<notin> frame_X fmv str msv"
  proof
    fix b assume "b \<in> set (MS_Stack ?mv)"
    then have b: "b \<in> set (MS_Stack msE)" by simp
    from si_stack[OF cv_siE] b have lt: "b < MM_Next (MS_Mem msE)" and nh: "b \<notin> FM_Heap fm" by blast+
    from cv_wr_le[unfolded wr_le_def] frame_X_heap[OF cv_siE] lt nh show "b \<notin> frame_X fmv str msv" by auto
  qed
  have e3: "ext_frame ?R ?X msE ?m3" by (rule ext_frame_trans[OF cv_up' e' wl' stk wfE])
  have ar: "aux_rel cg fm st msE ms3" using aux_stableD(1)[OF cv_siE e3] by simp
  show "aux_rel cg fmv str msv ms3"
  proof (rule aux_relI)
    show "vars_rel cg fmv str ms3"
      by (rule se_vars_rel_transfer[OF ar_vars[OF ar] cv_var_loc cv_str(4) cv_foot cv_loc_root])
    show "sizes_rel cg fmv str ms3"
      by (rule se_sizes_rel_transfer[OF ar_sizes[OF ar] cv_str(4) cv_foot cv_fmv(1)])
    show "ptrs_rel cg fmv str msv ms3"
    proof (rule ptrs_rel_transfer[OF ptrs_rel_rebase[OF ar_ptrs[OF cv_aux] ar_ptrs[OF ar]] cv_foot])
      fix x rep a loc assume lk: "fmlookup (CG_Vars cg) x = Some rep" and vl: "var_loc str x = Some loc"
      have vl0: "var_loc st x = Some loc" using vl unfolding cv_var_loc .
      show "fmlookup (CG_Vars cg) x = Some rep \<and> var_loc st x = Some loc
            \<and> loc_root fm loc = loc_root fmv loc"
        using lk vl0 cv_loc_root[OF vl0] by simp
    qed (simp_all add: cv_str)
    show "\<exists>r. FM_Ret fmv = Some r \<and> var_holds (FM_Foot fmv) ms3 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      if "CG_Ret cg = RK_Buf"
      unfolding cv_fmv(4)
      using ar_ret[OF ar that] var_holds_mono[OF _ cv_foot] by blast
  next
    fix a p q assume "(a, p, q) \<in> FM_Wr fmv"
    then have t: "(a, p, q) \<in> FM_Wr fm" by (simp add: cv_fmv(5))
    have a: "a < length (IS_Store st)" by (rule target_facts(2)[OF fr si t])
    have "place_of (FM_Foot fmv) genv enc (MS_Mem ms3) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q"
      by (rule place_of_mono[OF ar_place[OF ar t] cv_foot])
    then show "place_of (FM_Foot fmv) genv enc (MS_Mem ms3) (FM_Typing fmv ! a) (region_ptr (FM_Regions fmv ! a)) p q"
      unfolding cv_cellv(1,2)[OF a] .
  next
    fix a p q ty assume "(a, p, q) \<in> FM_Wr fmv" and ty0: "type_at_path genv (FM_Typing fmv ! a) p = Some ty"
      and ic: "\<not> is_complete_type ty"
    then have t: "(a, p, q) \<in> FM_Wr fm" by (simp add: cv_fmv(5))
    have a: "a < length (IS_Store st)" by (rule target_facts(2)[OF fr si t])
    note ty = ty0[unfolded cv_cellv(1)[OF a]]
    show "mem_read (MS_Mem ms3) q (gsz genv enc ty) = mem_read (MS_Mem msv) q (gsz genv enc ty)"
      using ar_read[OF ar t ty ic] ar_read[OF cv_aux t ty ic] by simp
  qed
qed

lemma cv_ro:
  assumes "var_loc st x = Some loc"
  shows "ro_loc fmv loc = ro_loc fm loc"
  by (cases loc) (simp_all add: cv_mut)

(* The pointers of the caller's variables: they hold what they held, and the
   write set of the view is inside that of the call up to new blocks. *)
lemma cv_apart: "ptrs_apart cg fmv str msv"
proof -
  let ?mv = "msv \<lparr> MS_Stack := MS_Stack msE \<rparr>"
  have ax: "aux_rel cg fm st msE ?mv" using cv_aux by simp
  have wl: "wr_le msE (frame_R fmv str ?mv) (frame_X fmv str ?mv) (frame_R fm st msE) (frame_X fm st msE)"
    using cv_wr_le by simp
  have "ptrs_apart cg fmv str ?mv"
  proof (rule ptrs_apart_step[where N = "{}" and RR = "ret_range cg fm st", OF si_apart[OF cv_siE] ar_ptrs[OF ax]
            cv_up' _ fr_foot_below[OF cv_frE] wl cv_foot cv_str(4)])
    fix p n b off assume "(p, n) \<in> ret_range cg fm st" and "p = MP_Addr b off"
    then show "b \<notin> FM_Foot fm" by (rule ret_range_out[OF si_ret[OF cv_siE]])
  next
    fix x rep loc assume lk: "fmlookup (CG_Vars cg) x = Some rep" and vl: "var_loc str x = Some loc"
    have vl0: "var_loc st x = Some loc" using vl unfolding cv_var_loc .
    show "fmlookup (CG_Vars cg) x = Some rep \<and> var_loc st x = Some loc
          \<and> loc_root fm loc = loc_root fmv loc \<and> ro_loc fm loc = ro_loc fmv loc"
      using lk vl0 cv_loc_root[OF vl0] cv_ro[OF vl0] by simp
  qed simp_all
  then show ?thesis by simp
qed

theorem cv_stmt_inv: "stmt_inv cg fmv str msv"
proof -
  have base: "FM_Base fmv \<le> MM_Next (MS_Mem msv)" using si_base[OF si] cv_next by (simp add: cv_fmv cv_mem)
  have sb: "FM_StoreBase fmv \<le> length (IS_Store str)" using si_store_base[OF si] by (simp add: cv_fmv cv_str)
  have stack: "\<forall>b \<in> set (MS_Stack msv). b < MM_Next (MS_Mem msv) \<and> b \<notin> FM_Heap fmv"
    using si_stack[OF sib] by (simp add: msv cv_fmv)
  show ?thesis
    unfolding stmt_inv_def
    using cv_env_wr cv_targets_ok cv_pieces cv_share cv_aux_stable cv_ret_buf base sb stack cv_keep cv_apart
    by (intro conjI)
qed


section \<open>The view\<close>

theorem call_view:
  shows "frame_rel cg fmv str msv" and "stmt_inv cg fmv str msv"
    and "ext_frame (frame_R fm st msE) (frame_X fm st msE) (msE \<lparr> MS_Stack := [] \<rparr>) msv"
    and "fm_kept fm fmv (length (IS_Store st))"
    and "FM_Heap fmv \<subseteq> FM_Heap fm \<union> new_blocks msE msv"
    and "wr_le msE (frame_R fmv str msv) (frame_X fmv str msv) (frame_R fm st msE) (frame_X fm st msE)"
  by (rule cv_frame_rel, rule cv_stmt_inv, rule cv_ext, rule cv_kept, rule cv_heap, rule cv_wr_le)

end

end
