theory SimStmtRefAddr
  imports SimTermStep SimAnchor
begin

(* ========================================================================== *)
(* Stage 6b: the address of the lvalue of a reference that is not lazy        *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* `ref x = lv`, when the reference is not lazy, evaluates the address of
   lv once (lower_addr) and keeps it in a pointer variable. The lvalue
   claim (lvalue_sim) says that the address is A place of the lvalue's path
   in its cell; this is not enough for the declaration, for three reasons:
   place_of is a relation (at a cast to a descriptor type it accepts any
   descriptor of the array), so the claim does not link the address with
   the pointer that the base variable holds; the claim is about the state
   after the statements, and the pointer variable has to denote the place
   in every state that the frame's writes lead to; and interp_lvalue fails
   on an lvalue whose base is a global.

   So the address is described here from the base variable, by induction
   along the lvalue: it is reached from THE pointer q0 of the base
   variable (the value of its address expression rep_addr) by the path
   `rest` that the lvalue spells, and it is reached in the same way in
   every memory that agrees on the blocks that the statements allocated
   (the index temporaries and the descriptors of casts) and in which q0 is
   anchored (SimClaims.thy): a step into a record, a variant or a fixed
   array is an offset, a step from a descriptor reads the descriptor, and
   a cast to a descriptor type gives a descriptor in a new block. From a
   place of an incomplete type that is not T[] with T complete (a
   read-only value with descriptors inside it), every step reads bytes
   that are frozen.

   Inside the induction the all-states clause carries walk_anch
   (SimAnchor.thy) in place of anchored: the place is anchored at a type
   of the first two cases, with data_anchored, or it is frozen with the
   value that the walk has there. An anchored place gives it for the value
   at the place (anchored_walk), it gives anchored at the end
   (walk_anchored), and the statement of ref_addr mentions anchored
   only. *)

context codegen_sim
begin

section \<open>The descriptor of a cast is in a new block\<close>

(* step_cast (SimPlaceCast.thy), saying also where the descriptor of a cast
   from a fixed to a descriptor type is. *)
lemma step_cast_new:
  assumes "frame_rel cg fm st ms" and "names_ok ms s"
    and "cast_place cg (CoreTy_Array elemTy dims) (CoreTy_Array elemTy dims') p s = Inr ((S, p'), s')"
    and "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims)" and "szok st (CoreTy_Array elemTy dims)"
    and "is_well_kinded (CG_TyEnv cg) (CoreTy_Array elemTy dims')" and "szok st (CoreTy_Array elemTy dims')"
    and "eval_expr enc ms p = Some (MV_Ptr q1)" and "stable F ms p"
    and "FM_Foot fm \<subseteq> F" and "G \<subseteq> F" and "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
    and "val_at G ms q1 (ity st (CoreTy_Array elemTy dims)) v1"
    and "step_get v1 (LVPath_ArrayCast dims') = Some v'"
    and "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
  obtains ms' q where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' p' = Some (MV_Ptr q)"
    and "stable (F \<union> new_blocks ms ms') ms' p'"
    and "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
           (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') q"
    and "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
         = Some (ity st (CoreTy_Array elemTy dims'))"
    and "dims_all_fixed dims \<longrightarrow> \<not> dims_all_fixed dims' \<longrightarrow> ptr_in (new_blocks ms ms') q"
proof (cases "dims_all_fixed dims \<and> \<not> dims_all_fixed dims'")
  case False
  show thesis
  proof (rule step_cast[OF assms])
    fix ms' q
    assume a: "runs ctx ms S ms' MO_Normal" "mext ms ms'" "names_ok ms' s'"
      "eval_expr enc ms' p' = Some (MV_Ptr q)"
      "stable (F \<union> new_blocks ms ms') ms' p'"
      "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
           (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') q"
      "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
         = Some (ity st (CoreTy_Array elemTy dims'))"
    show thesis by (rule that[OF a]) (use False in blast)
  qed
next
  case True
  then have fx: "dims_all_fixed dims" and nfx: "\<not> dims_all_fixed dims'" by simp_all
  note fr = assms(1) and nm = assms(2) and cp = assms(3) and wk = assms(4) and sz = assms(5)
    and wk' = assms(6) and sz' = assms(7) and ep = assms(8) and sp = assms(9)
    and FF = assms(10) and GF = assms(11) and below = assms(12) and va = assms(13) and sg = assms(14)
    and alloc = assms(15)
  let ?ety = "ity st elemTy"
  let ?aty = "CoreTy_Array ?ety dims"
  let ?ps = "enc_ptr_size enc"
  have ity: "ity st (CoreTy_Array elemTy dims) = ?aty" by simp
  have wkd: "array_dims_well_kinded dims" and wkd': "array_dims_well_kinded dims'"
    using wk wk' by simp_all
  have ty: "type_at_path genv (ity st (CoreTy_Array elemTy dims)) [LVPath_ArrayCast dims']
            = Some (ity st (CoreTy_Array elemTy dims'))"
    using wkd' alloc by simp
  from sg obtain al sizes elems where v1: "v1 = CV_Array al sizes elems"
    and md': "sizes_match_dims sizes dims'"
    by (cases v1) (auto split: if_splits)
  from va[unfolded ity] obtain b off bs where q1: "q1 = MP_Addr b off" and bG: "b \<in> G"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ?aty v1 bs"
    by (rule val_atE)
  have md: "sizes_match_dims sizes dims" by (rule rep_val_Array_E[OF rep[unfolded v1]]) simp
  have len: "length dims' = length dims"
    using sizes_match_dims_length[OF md] sizes_match_dims_length[OF md'] by simp
  have pinG: "ptr_in G q1" unfolding q1 using bG by simp
  from cp fx nfx have bd: "build_desc cg dims (CoreTy_Array elemTy dims') p s = Inr ((S, p'), s')"
    by (simp add: cast_place_def)
  note fd = fixed_dims_sizes[OF wkd fx]
  from build_desc_run[OF fr nm bd wk' sz' nfx len fd(3) ep] obtain ms' bs' where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and ep': "eval_expr enc ms' p' = Some (MV_Ptr (MP_Addr (MM_Next (MS_Mem ms)) 0))"
    and stb: "\<And>F. stable F ms' p'"
    and nx: "MM_Next (MS_Mem ms) < MM_Next (MS_Mem ms')"
    and rd': "mem_read (MS_Mem ms') (MP_Addr (MM_Next (MS_Mem ms)) 0) (desc_size ?ps (length dims')) = Some bs'"
    and tk: "take ?ps bs' = encode_ptr enc (if dims_count dims = 0 then MP_Null else q1)"
    and ddo: "desc_dims_ok enc (map (\<lambda>d. int (dim_size d)) dims) bs'"
    by blast
  let ?q = "MP_Addr (MM_Next (MS_Mem ms)) 0"
  have cnt: "dims_count dims < u64_max"
    using sz[unfolded szok_def size_fits_def] fx by simp
  have fit: "gsz genv enc ?ety * dims_count dims < u64_max" using gsz_fits[OF sz] fx by simp
  have vd: "view_desc genv enc (MS_Mem ms') ?ety dims (length dims') q1 ?q"
    unfolding view_desc_def using rd' tk ddo[unfolded fd(1)] fd(2) cnt fit by blast
  have inq0: "ptr_in (new_blocks ms ms') ?q" using nx by (simp add: new_blocks_def)
  have inq: "ptr_in (G \<union> new_blocks ms ms') ?q" by (rule ptr_in_mono[OF inq0]) simp
  have in1: "ptr_in (G \<union> new_blocks ms ms') q1" by (rule ptr_in_mono[OF pinG]) simp
  have stp: "step_place (G \<union> new_blocks ms ms') genv enc (MS_Mem ms')
              (ity st (CoreTy_Array elemTy dims)) q1 (LVPath_ArrayCast dims') ?q"
    unfolding ity step_place_cast using fx nfx in1 inq vd by simp
  show thesis by (rule that[OF run ext nm' ep' stb stp ty]) (use inq0 in simp)
qed


section \<open>The claim, as a predicate\<close>

(* What ref_addr concludes. k is the fuel at which the lvalue evaluates. *)
definition ref_res :: "CGEnv \<Rightarrow> CGState \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> nat \<Rightarrow> CoreTerm
                        \<Rightarrow> string \<Rightarrow> MStmt list \<Rightarrow> MExpr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "ref_res cg s' fm st ms k lv y S a ty v \<longleftrightarrow>
    (\<exists>ms' q rep a0 q0 sty0 v0 rest.
      runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
      \<and> eval_expr enc ms' a = Some (MV_Ptr q) \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
      \<and> fmlookup (CG_Vars cg) y = Some rep \<and> rep_addr rep = Some a0
      \<and> eval_expr enc ms a0 = Some (MV_Ptr q0)
      \<and> core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0
      \<and> (\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0)
      \<and> val_at (FM_Foot fm) ms q0 (ity st sty0) v0
      \<and> get_value_at_path v0 rest = Inr v
      \<and> type_at_path genv (ity st sty0) rest = Some (ity st ty)
      \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') (ity st sty0) q0 rest q
      \<and> (\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest))
      \<and> (\<forall>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<longrightarrow>
            walk_anch (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) v0 q0 \<longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) v q))"

lemma ref_resI:
  assumes "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' a = Some (MV_Ptr q)" and "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and "fmlookup (CG_Vars cg) y = Some rep" and "rep_addr rep = Some a0"
    and "eval_expr enc ms a0 = Some (MV_Ptr q0)"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and "\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0"
    and "val_at (FM_Foot fm) ms q0 (ity st sty0) v0"
    and "get_value_at_path v0 rest = Inr v"
    and "type_at_path genv (ity st sty0) rest = Some (ity st ty)"
    and "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') (ity st sty0) q0 rest q"
    and "\<And>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<Longrightarrow>
            \<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest"
    and "\<And>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<Longrightarrow>
            walk_anch (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) v0 q0 \<Longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) v q"
  shows "ref_res cg s' fm st ms k lv y S a ty v"
  unfolding ref_res_def
  by (rule exI[of _ ms'], rule exI[of _ q], rule exI[of _ rep], rule exI[of _ a0], rule exI[of _ q0],
      rule exI[of _ sty0], rule exI[of _ v0], rule exI[of _ rest], intro conjI)
     (rule assms | (intro allI impI, (rule assms; assumption)))+

lemma ref_resE:
  assumes "ref_res cg s' fm st ms k lv y S a ty v"
  obtains ms' q rep a0 q0 sty0 v0 rest where
        "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' a = Some (MV_Ptr q)" and "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and "fmlookup (CG_Vars cg) y = Some rep" and "rep_addr rep = Some a0"
    and "eval_expr enc ms a0 = Some (MV_Ptr q0)"
    and "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and "\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0"
    and "val_at (FM_Foot fm) ms q0 (ity st sty0) v0"
    and "get_value_at_path v0 rest = Inr v"
    and "type_at_path genv (ity st sty0) rest = Some (ity st ty)"
    and "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') (ity st sty0) q0 rest q"
    and "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest)"
    and "\<forall>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<longrightarrow>
            walk_anch (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) v0 q0 \<longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) v q"
  using assms[unfolded ref_res_def]
  by (elim exE conjE) (rule that; (assumption | (rule exI, assumption)))


section \<open>One more step of the lvalue\<close>

(* The bookkeeping that the four step cases share. The lvalue lv is one
   step (pstep) after the lvalue t; the statements of the step (S2: those
   of the index terms or of a cast, or none) run after those of t and
   give the address a, which is a place of the step from the address of t,
   in the state after them and in every memory that agrees on the new
   blocks and in which the address of t is anchored. *)
lemma ref_res_step:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and R1: "ref_res cg s1 fm st ms k t y S1 p ty1 v1"
    and sg: "step_get v1 pstep = Some v"
    and lvp: "\<And>w adr path. interp_lvalue d (Suc k) w st lv = Inr (adr, path) \<Longrightarrow>
                \<exists>path1. interp_lvalue d k w st t = Inr (adr, path1) \<and> path = path1 @ [pstep]"
    and step: "\<And>ms1 q1. runs ctx ms S1 ms1 MO_Normal \<Longrightarrow> mext ms ms1 \<Longrightarrow> names_ok ms1 s1
                \<Longrightarrow> eval_expr enc ms1 p = Some (MV_Ptr q1)
                \<Longrightarrow> stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p
                \<Longrightarrow> val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st ty1) v1
                \<Longrightarrow> \<exists>ms2 q. runs ctx ms1 S2 ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
                      \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
                      \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
                      \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st ty1) q1 pstep q
                      \<and> type_at_path genv (ity st ty1) [pstep] = Some (ity st ty)
                      \<and> (\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                            walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty1) v1 q1 \<longrightarrow>
                            step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc mem3 (ity st ty1) q1 pstep q
                            \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty) v q)"
  shows "ref_res cg s' fm st ms (Suc k) lv y (S1 @ S2) a ty v"
proof -
  let ?F = "FM_Foot fm"
  from R1 obtain ms1 q1 rep a0 q0 sty0 v0 rest where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and evp1: "eval_expr enc ms1 p = Some (MV_Ptr q1)" and stb1: "stable (?F \<union> new_blocks ms ms1) ms1 p"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and ra: "rep_addr rep = Some a0"
    and ev0: "eval_expr enc ms a0 = Some (MV_Ptr q0)"
    and ty0: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and evy: "\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0"
    and va0: "val_at ?F ms q0 (ity st sty0) v0"
    and gv1: "get_value_at_path v0 rest = Inr v1"
    and tp1: "type_at_path genv (ity st sty0) rest = Some (ity st ty1)"
    and pl1: "place_of (?F \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) (ity st sty0) q0 rest q1"
    and lvc1: "\<forall>w adr path. interp_lvalue d k w st t = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest)"
    and all1: "\<forall>mem3. mem_agree (new_blocks ms ms1) (MS_Mem ms1) mem3 \<longrightarrow>
            walk_anch ?F (MS_Mem ms) mem3 (ity st sty0) v0 q0 \<longrightarrow>
            place_of (?F \<union> new_blocks ms ms1) genv enc mem3 (ity st sty0) q0 rest q1
            \<and> walk_anch (?F \<union> new_blocks ms ms1) (MS_Mem ms1) mem3 (ity st ty1) v1 q1"
    by (rule ref_resE)
  \<comment> \<open>the value of t is at its address\<close>
  have kp1: "keeps ?F ms ms1" by (rule mext_keeps[OF ext1 fr_foot_below[OF fr]])
  have va0': "val_at (?F \<union> new_blocks ms ms1) ms1 q0 (ity st sty0) v0"
    by (rule val_at_mono[OF val_at_keeps[OF va0 kp1]]) simp
  from place_of_val_at[OF va0' pl1 gv1] obtain tyx where
    tx: "type_at_path genv (ity st sty0) rest = Some tyx"
    and vax: "val_at (?F \<union> new_blocks ms ms1) ms1 q1 tyx v1" by blast
  from tx tp1 have "tyx = ity st ty1" by simp
  with vax have va1: "val_at (?F \<union> new_blocks ms ms1) ms1 q1 (ity st ty1) v1" by simp
  \<comment> \<open>the step\<close>
  from step[OF run1 ext1 nm1 evp1 stb1 va1] obtain ms2 q where
    run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and eva: "eval_expr enc ms2 a = Some (MV_Ptr q)"
    and stba: "stable (?F \<union> new_blocks ms ms2) ms2 a"
    and stp: "step_place (?F \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st ty1) q1 pstep q"
    and tps: "type_at_path genv (ity st ty1) [pstep] = Some (ity st ty)"
    and alls: "\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                  walk_anch (?F \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty1) v1 q1 \<longrightarrow>
                  step_place (?F \<union> new_blocks ms ms2) genv enc mem3 (ity st ty1) q1 pstep q
                  \<and> walk_anch (?F \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty) v q"
    by (elim exE conjE)
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have run: "runs ctx ms (S1 @ S2) ms2 MO_Normal" by (rule runs_append[OF run1 run2])
  have gv: "get_value_at_path v0 (rest @ [pstep]) = Inr v"
    unfolding get_value_at_path_snoc using gv1 sg by blast
  have pl1': "place_of (?F \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st sty0) q0 rest q1"
    by (rule place_of_later[OF fr ext1 ext2 pl1])
  note ps = place_of_step[OF pl1' tp1 stp tps]
  show ?thesis
  proof (rule ref_resI[OF run ext nm2 eva stba lk ra ev0 ty0 evy va0 gv ps(2) ps(1)])
    fix w adr path assume lv: "interp_lvalue d (Suc k) w st lv = Inr (adr, path)"
    from lvp[OF lv] obtain path1 where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
      and path: "path = path1 @ [pstep]" by blast
    from lvc1[rule_format, OF lv1] obtain p0 where "var_loc st y = Some (CL_Cell adr p0)"
      and "path1 = p0 @ rest" by blast
    then show "\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest @ [pstep]"
      unfolding path by simp
  next
    fix mem3
    assume ag: "mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3"
      and wa0: "walk_anch ?F (MS_Mem ms) mem3 (ity st sty0) v0 q0"
    let ?F1 = "?F \<union> new_blocks ms ms1" and ?F2 = "?F \<union> new_blocks ms ms2"
    note kp = later_keeps[OF fr ext1 ext2]
    have sub: "?F1 \<subseteq> ?F2" by (rule later_sub1[OF ext1 ext2])
    have ag12: "mem_agree (new_blocks ms ms1) (MS_Mem ms1) (MS_Mem ms2)"
      by (rule mem_agree_mono[OF keeps_agree[OF kp]]) simp
    have nsub: "new_blocks ms ms1 \<subseteq> new_blocks ms ms2"
      using new_blocks_foot_Un(2)[OF ext1 ext2] by blast
    have ag1: "mem_agree (new_blocks ms ms1) (MS_Mem ms1) mem3"
      by (rule mem_agree_trans[OF ag12 mem_agree_mono[OF ag nsub]])
    from all1[rule_format, OF ag1 wa0] have
      pl3: "place_of ?F1 genv enc mem3 (ity st sty0) q0 rest q1"
      and wa1: "walk_anch ?F1 (MS_Mem ms1) mem3 (ity st ty1) v1 q1" by simp_all
    have wa1': "walk_anch ?F2 (MS_Mem ms2) mem3 (ity st ty1) v1 q1"
      by (rule walk_anch_shift[OF wa1 sub keeps_agree[OF kp]])
    from alls[rule_format, OF ag wa1'] have
      stp3: "step_place ?F2 genv enc mem3 (ity st ty1) q1 pstep q"
      and wa: "walk_anch ?F2 (MS_Mem ms2) mem3 (ity st ty) v q" by simp_all
    have pl: "place_of ?F2 genv enc mem3 (ity st sty0) q0 (rest @ [pstep]) q"
      unfolding place_of_snoc using place_of_mono[OF pl3 sub] tp1 stp3 tps by blast
    show "place_of ?F2 genv enc mem3 (ity st sty0) q0 (rest @ [pstep]) q
          \<and> walk_anch ?F2 (MS_Mem ms2) mem3 (ity st ty) v q"
      using pl wa by blast
  qed
qed


section \<open>The cases\<close>

(* A variable that is not lazy: its address expression, in the state as it
   is; the path is empty. *)
lemma ref_res_Var:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and low: "lower_addr cg (CoreTm_Var x) s = Inr ((S, a), s')"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty"
    and ev: "interp_term d k st (CoreTm_Var x) = Inr v"
    and nl: "\<not> needs_lazy cg (CoreTm_Var x)"
  shows "ref_res cg s' fm st ms k (CoreTm_Var x) x S a ty v"
proof -
  from low obtain rep where lk: "fmlookup (CG_Vars cg) x = Some rep"
    and ad: "addr_rep cg rep s = Inr ((S, a), s')"
    by (auto simp: lower_addr.simps lookup_var_Inr elim!: cg_bind_InrE)
  from nl lk have nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll" by auto
  then obtain a0 where ra0: "rep_addr rep = Some a0" by (cases rep) auto
  from ad nlz ra0 have S: "S = []" and a: "a = a0" and s': "s' = s"
    unfolding addr_rep_def by (cases rep; simp add: cg_return_def)+
  from var_eval[OF fr lk ty ev] obtain r ty0 path v0 where
    ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and gv: "get_value_at_path v0 path = Inr v"
    and tp: "type_at_path genv ty0 path = Some (ity st ty)"
    by blast
  from va have rF: "fst r \<in> FM_Foot fm" unfolding val_at_def region_ptr_def by simp
  from rep_at_addr[OF ra ra0 rF] obtain q where evq: "eval_expr enc ms a0 = Some (MV_Ptr q)"
    and stb: "stable (FM_Foot fm) ms a0"
    and pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
    by blast
  from place_of_val_at[OF va pl gv] obtain tyx where tx: "type_at_path genv ty0 path = Some tyx"
    and vx: "val_at (FM_Foot fm) ms q tyx v" by blast
  from tx tp have "tyx = ity st ty" by simp
  with vx have vq: "val_at (FM_Foot fm) ms q (ity st ty) v" by simp
  have nb: "new_blocks ms ms = {}" by (simp add: new_blocks_def)
  show ?thesis
  proof (rule ref_resI[where ms' = ms and q = q and rep = rep and ?a0.0 = a0 and ?q0.0 = q
                         and ?sty0.0 = ty and ?v0.0 = v and rest = "[]"])
    show "runs ctx ms S ms MO_Normal" unfolding S by simp
    show "mext ms ms" by simp
    show "names_ok ms s'" unfolding s' by (rule nm)
    show "eval_expr enc ms a = Some (MV_Ptr q)" unfolding a by (rule evq)
    show "stable (FM_Foot fm \<union> new_blocks ms ms) ms a" unfolding a nb using stb by simp
    show "fmlookup (CG_Vars cg) x = Some rep" by (rule lk)
    show "rep_addr rep = Some a0" by (rule ra0)
    show "eval_expr enc ms a0 = Some (MV_Ptr q)" by (rule evq)
    show "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty" by (rule ty)
    show "\<exists>j. interp_term d j st (CoreTm_Var x) = Inr v" using ev by blast
    show "val_at (FM_Foot fm) ms q (ity st ty) v" by (rule vq)
    show "get_value_at_path v [] = Inr v" by simp
    show "type_at_path genv (ity st ty) [] = Some (ity st ty)" by simp
    show "place_of (FM_Foot fm \<union> new_blocks ms ms) genv enc (MS_Mem ms) (ity st ty) q [] q" by simp
  next
    fix w adr path' assume "interp_lvalue d k w st (CoreTm_Var x) = Inr (adr, path')"
    from frame_rel_lvalue_Var(1)[OF fr this]
    show "\<exists>p0. var_loc st x = Some (CL_Cell adr p0) \<and> path' = p0 @ []" by simp
  next
    fix mem3
    assume "walk_anch (FM_Foot fm) (MS_Mem ms) mem3 (ity st ty) v q"
    then show "place_of (FM_Foot fm \<union> new_blocks ms ms) genv enc mem3 (ity st ty) q [] q
               \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms) (MS_Mem ms) mem3 (ity st ty) v q"
      unfolding nb by simp
  qed
qed

lemma ref_res_RecordProj:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_res cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_RecordProj t f) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_RecordProj t f) = Some ty"
    and sz: "term_szok cg st (CoreTm_RecordProj t f)"
    and ev: "interp_term d (Suc k) st (CoreTm_RecordProj t f) = Inr v"
  shows "ref_res cg s' fm st ms (Suc k) (CoreTm_RecordProj t f) y S a ty v"
proof -
  from record_proj_typed[OF ty] obtain flds where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Record flds)" and mo: "map_of flds f = Some ty"
    by blast
  from low ty1 obtain p where low1: "lower_addr cg t s = Inr ((S, p), s')"
    and a: "a = CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from ev obtain vflds where ev1: "interp_term d k st t = Inr (CV_Record vflds)" and mv: "map_of vflds f = Some v"
    by (auto split: sum.splits CoreValue.splits option.splits)
  have sg: "step_get (CV_Record vflds) (LVPath_RecordProj f) = Some v" using mv by simp
  note sz1 = term_all_RecordProj[OF sz]
  note R1 = IH[OF low1 nm ty1 sz1 ev1]
  have "ref_res cg s' fm st ms (Suc k) (CoreTm_RecordProj t f) y (S @ []) a ty v"
  proof (rule ref_res_step[OF fr R1 sg])
    fix w adr path assume "interp_lvalue d (Suc k) w st (CoreTm_RecordProj t f) = Inr (adr, path)"
    then show "\<exists>path1. interp_lvalue d k w st t = Inr (adr, path1) \<and> path = path1 @ [LVPath_RecordProj f]"
      by (auto split: sum.splits)
  next
    fix ms1 :: "'w MState" and q1
    assume ext1: "mext ms ms1" and nm1: "names_ok ms1 s'"
      and evp: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
      and stb: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
      and va: "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st (CoreTy_Record flds)) (CV_Record vflds)"
    let ?F = "FM_Foot fm \<union> new_blocks ms ms1" and ?T1 = "ity st (CoreTy_Record flds)"
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
    from field_place[OF fr1 ty1 sz1 mo evp stb _ subset_refl va sg] obtain q where
      eva: "eval_expr enc ms1 a = Some (MV_Ptr q)" and stb': "stable ?F ms1 a"
      and stp: "step_place ?F genv enc (MS_Mem ms1) ?T1 q1 (LVPath_RecordProj f) q"
      and tp: "type_at_path genv ?T1 [LVPath_RecordProj f] = Some (ity st ty)"
      unfolding a by blast
    from va obtain bs where rd: "mem_read (MS_Mem ms1) q1 (gsz genv enc ?T1) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms1) ?T1 (CV_Record vflds) bs"
      unfolding val_at_def by blast
    have fx: "\<forall>ety dims. ?T1 = CoreTy_Array ety dims \<longrightarrow> dims_all_fixed dims" by simp
    have alls: "\<forall>mem3. mem_agree (new_blocks ms ms1) (MS_Mem ms1) mem3 \<longrightarrow>
                  walk_anch ?F (MS_Mem ms1) mem3 ?T1 (CV_Record vflds) q1 \<longrightarrow>
                  step_place ?F genv enc mem3 ?T1 q1 (LVPath_RecordProj f) q
                  \<and> walk_anch ?F (MS_Mem ms1) mem3 (ity st ty) v q"
    proof (intro allI impI)
      fix mem3 assume wa: "walk_anch ?F (MS_Mem ms1) mem3 ?T1 (CV_Record vflds) q1"
      show "step_place ?F genv enc mem3 ?T1 q1 (LVPath_RecordProj f) q
            \<and> walk_anch ?F (MS_Mem ms1) mem3 (ity st ty) v q"
        by (rule walk_step_here[OF stp tp rd rep sg _ fx wa]) simp
    qed
    have run0: "runs ctx ms1 [] ms1 MO_Normal" by simp
    have ext0: "mext ms1 ms1" by simp
    show "\<exists>ms2 q. runs ctx ms1 [] ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) ?T1 q1 (LVPath_RecordProj f) q
            \<and> type_at_path genv ?T1 [LVPath_RecordProj f] = Some (ity st ty)
            \<and> (\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                  walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 ?T1 (CV_Record vflds) q1 \<longrightarrow>
                  step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc mem3 ?T1 q1 (LVPath_RecordProj f) q
                  \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty) v q)"
      by (intro exI conjI) (rule run0 ext0 nm1 eva stb' stp tp alls)+
  qed
  then show ?thesis by simp
qed

lemma ref_res_VariantProj:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_res cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_VariantProj t c) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_VariantProj t c) = Some ty"
    and sz: "term_szok cg st (CoreTm_VariantProj t c)"
    and ev: "interp_term d (Suc k) st (CoreTm_VariantProj t c) = Inr v"
  shows "ref_res cg s' fm st ms (Suc k) (CoreTm_VariantProj t c) y S a ty v"
proof -
  from variant_proj_typed_len[OF ty] obtain dtName args tyvars payloadTy where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Datatype dtName args)"
    and ct: "fmlookup (TE_DataCtors (CG_TyEnv cg)) c = Some (dtName, tyvars, payloadTy)"
    and len: "length args = length tyvars"
    and tyeq: "ty = apply_subst (fmap_of_list (zip tyvars args)) payloadTy"
    by blast
  from low ty1 obtain p where low1: "lower_addr cg t s = Inr ((S, p), s')"
    and a: "a = CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from ev have ev1: "interp_term d k st t = Inr (CV_Variant c v)"
    by (auto split: sum.splits CoreValue.splits if_splits)
  have sg: "step_get (CV_Variant c v) (LVPath_VariantProj c) = Some v" by simp
  note sz1 = term_all_VariantProj[OF sz]
  note R1 = IH[OF low1 nm ty1 sz1 ev1]
  have "ref_res cg s' fm st ms (Suc k) (CoreTm_VariantProj t c) y (S @ []) a ty v"
  proof (rule ref_res_step[OF fr R1 sg])
    fix w adr path assume "interp_lvalue d (Suc k) w st (CoreTm_VariantProj t c) = Inr (adr, path)"
    then show "\<exists>path1. interp_lvalue d k w st t = Inr (adr, path1) \<and> path = path1 @ [LVPath_VariantProj c]"
      by (auto split: sum.splits)
  next
    fix ms1 :: "'w MState" and q1
    assume ext1: "mext ms ms1" and nm1: "names_ok ms1 s'"
      and evp: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
      and stb: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
      and va: "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st (CoreTy_Datatype dtName args)) (CV_Variant c v)"
    let ?F = "FM_Foot fm \<union> new_blocks ms ms1" and ?T1 = "ity st (CoreTy_Datatype dtName args)"
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
    from payload_place[OF fr1 ct len tyeq evp stb _ subset_refl va sg] obtain q where
      eva: "eval_expr enc ms1 a = Some (MV_Ptr q)" and stb': "stable ?F ms1 a"
      and stp: "step_place ?F genv enc (MS_Mem ms1) ?T1 q1 (LVPath_VariantProj c) q"
      and tp: "type_at_path genv ?T1 [LVPath_VariantProj c] = Some (ity st ty)"
      unfolding a by blast
    from va obtain bs where rd: "mem_read (MS_Mem ms1) q1 (gsz genv enc ?T1) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms1) ?T1 (CV_Variant c v) bs"
      unfolding val_at_def by blast
    have fx: "\<forall>ety dims. ?T1 = CoreTy_Array ety dims \<longrightarrow> dims_all_fixed dims" by simp
    have alls: "\<forall>mem3. mem_agree (new_blocks ms ms1) (MS_Mem ms1) mem3 \<longrightarrow>
                  walk_anch ?F (MS_Mem ms1) mem3 ?T1 (CV_Variant c v) q1 \<longrightarrow>
                  step_place ?F genv enc mem3 ?T1 q1 (LVPath_VariantProj c) q
                  \<and> walk_anch ?F (MS_Mem ms1) mem3 (ity st ty) v q"
    proof (intro allI impI)
      fix mem3 assume wa: "walk_anch ?F (MS_Mem ms1) mem3 ?T1 (CV_Variant c v) q1"
      show "step_place ?F genv enc mem3 ?T1 q1 (LVPath_VariantProj c) q
            \<and> walk_anch ?F (MS_Mem ms1) mem3 (ity st ty) v q"
        by (rule walk_step_here[OF stp tp rd rep sg _ fx wa]) simp
    qed
    have run0: "runs ctx ms1 [] ms1 MO_Normal" by simp
    have ext0: "mext ms1 ms1" by simp
    show "\<exists>ms2 q. runs ctx ms1 [] ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) ?T1 q1 (LVPath_VariantProj c) q
            \<and> type_at_path genv ?T1 [LVPath_VariantProj c] = Some (ity st ty)
            \<and> (\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                  walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 ?T1 (CV_Variant c v) q1 \<longrightarrow>
                  step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc mem3 ?T1 q1 (LVPath_VariantProj c) q
                  \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty) v q)"
      by (intro exI conjI) (rule run0 ext0 nm1 eva stb' stp tp alls)+
  qed
  then show ?thesis by simp
qed

lemma ref_res_ArrayProj:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and TS: "terms_sim k idxs"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_res cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_ArrayProj t idxs) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_ArrayProj t idxs) = Some ty"
    and sz: "term_szok cg st (CoreTm_ArrayProj t idxs)"
    and ev: "interp_term d (Suc k) st (CoreTm_ArrayProj t idxs) = Inr v"
    and nl: "\<not> needs_lazy cg (CoreTm_ArrayProj t idxs)"
  shows "ref_res cg s' fm st ms (Suc k) (CoreTm_ArrayProj t idxs) y S a ty v"
proof -
  from array_proj_typed[OF ty] obtain dims where
    ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Array ty dims)"
    and ityp: "\<forall>i \<in> set idxs. core_term_type (CG_TyEnv cg) NotGhost i = Some (CoreTy_FiniteInt Unsigned IntBits_64)"
    by blast
  let ?A = "CoreTy_Array ty dims"
  from low ty1 obtain S1 p s1 rs where low1: "lower_addr cg t s = Inr ((S1, p), s1)"
    and low2: "cg_mapM (lower_term cg) idxs s1 = Inr (rs, s')"
    and S: "S = S1 @ concat (map fst rs)"
    and a: "a = elem_addr (CG_TyEnv cg) ty dims p (map snd rs)"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from ev obtain al sizes elems ivs idx where ev1: "interp_term d k st t = Inr (CV_Array al sizes elems)"
    and ev2: "interp_term_list d k st idxs = Inr ivs" and iv: "interpret_index_vals ivs = Inr idx"
    and lk: "fmlookup elems idx = Some v"
    by (rule interp_ArrayProj_InrE)
  let ?V = "CV_Array al sizes elems"
  have sg: "step_get ?V (LVPath_ArrayProj idx) = Some v" using lk by simp
  note szs = term_all_ArrayProj[OF sz]
  note sz1 = conjunct1[OF szs]
  note R1 = IH[OF low1 nm ty1 sz1 ev1]
  have nha: "\<not> has_alloc_dim ?A" using nl ty1 by simp
  have nad: "\<not> allocatable_dims dims" by (rule no_alloc_dim[OF nha])
  have wk1: "is_well_kinded (CG_TyEnv cg) ?A" by (rule fr_type_wk[OF fr ty1])
  have wkd: "array_dims_well_kinded dims" using wk1 by simp
  have ityA: "ity st ?A = CoreTy_Array (ity st ty) dims" by simp
  show ?thesis unfolding S
  proof (rule ref_res_step[OF fr R1 sg])
    fix w adr path assume lv: "interp_lvalue d (Suc k) w st (CoreTm_ArrayProj t idxs) = Inr (adr, path)"
    from lv obtain path1 ivs' idx' where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
      and ev2': "interp_term_list d k st idxs = Inr ivs'" and iv': "interpret_index_vals ivs' = Inr idx'"
      and path: "path = path1 @ [LVPath_ArrayProj idx']"
      by (rule interp_lvalue_ArrayProj_InrE)
    from ev2 ev2' iv iv' have "idx' = idx" by simp
    with lv1 path show "\<exists>path1. interp_lvalue d k w st t = Inr (adr, path1) \<and> path = path1 @ [LVPath_ArrayProj idx]"
      by blast
  next
    fix ms1 :: "'w MState" and q1
    assume ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
      and evp: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
      and stb: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
      and va: "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st ?A) ?V"
    from index_run[OF TS low2 fr ext1 nm1 ityp conjunct2[OF szs] ev2 iv] obtain ms2 where
      run2: "runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
      and es: "list_all2 (\<lambda>e i. eval_expr enc ms2 e = Some (MV_U64 i) \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 e)
                 (map snd rs) idx"
      by blast
    let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
    have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
    have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr ext])
    note pt = ptr_later[OF fr ext1 ext2 stb evp]
    have va2: "val_at ?F ms2 q1 (ity st ?A) ?V"
      by (rule val_at_mono[OF val_at_keeps[OF va later_keeps[OF fr ext1 ext2]] later_sub1[OF ext1 ext2]])
    from elem_place[OF fr2 ty1 sz1 pt(2) pt(1) _ subset_refl va2 es sg term_szok_type[OF sz ty]] obtain q where
      eva: "eval_expr enc ms2 a = Some (MV_Ptr q)" and stb': "stable ?F ms2 a"
      and stp: "step_place ?F genv enc (MS_Mem ms2) (ity st ?A) q1 (LVPath_ArrayProj idx) q"
      and tp: "type_at_path genv (ity st ?A) [LVPath_ArrayProj idx] = Some (ity st ty)"
      unfolding a by blast
    from va2 obtain bs where rd: "mem_read (MS_Mem ms2) q1 (gsz genv enc (ity st ?A)) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms2) (ity st ?A) ?V bs"
      unfolding val_at_def by blast
    have alls: "\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                  walk_anch ?F (MS_Mem ms2) mem3 (ity st ?A) ?V q1 \<longrightarrow>
                  step_place ?F genv enc mem3 (ity st ?A) q1 (LVPath_ArrayProj idx) q
                  \<and> walk_anch ?F (MS_Mem ms2) mem3 (ity st ty) v q"
    proof (intro allI impI)
      fix mem3 assume wa: "walk_anch ?F (MS_Mem ms2) mem3 (ity st ?A) ?V q1"
      show "step_place ?F genv enc mem3 (ity st ?A) q1 (LVPath_ArrayProj idx) q
            \<and> walk_anch ?F (MS_Mem ms2) mem3 (ity st ty) v q"
      proof (cases "dims_all_fixed dims")
        case True
        have fx: "\<forall>ety dims0. ity st ?A = CoreTy_Array ety dims0 \<longrightarrow> dims_all_fixed dims0" using True by simp
        show ?thesis by (rule walk_step_here[OF stp tp rd rep sg _ fx wa]) simp
      next
        case False
        have inc: "\<not> is_complete_type (CoreTy_Array (ity st ty) dims)"
          using dims_not_fixed_unknown[OF wkd False nad] by simp
        from walk_step_desc[OF stp[unfolded ityA] tp[unfolded ityA] sg False inc wa[unfolded ityA]]
        show ?thesis unfolding ityA .
      qed
    qed
    show "\<exists>ms2 q. runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st ?A) q1 (LVPath_ArrayProj idx) q
            \<and> type_at_path genv (ity st ?A) [LVPath_ArrayProj idx] = Some (ity st ty)
            \<and> (\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                  walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ?A) ?V q1 \<longrightarrow>
                  step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc mem3 (ity st ?A) q1 (LVPath_ArrayProj idx) q
                  \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ty) v q)"
      by (intro exI conjI) (rule run2 ext2 nm2 eva stb' stp tp alls)+
  qed
qed

lemma ref_res_Cast:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_res cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_Cast cty t) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Cast cty t) = Some ty'"
    and sz: "term_szok cg st (CoreTm_Cast cty t)"
    and ev: "interp_term d (Suc k) st (CoreTm_Cast cty t) = Inr v"
    and arr: "is_array_type cty"
    and nc: "\<not> casts_alloc cg (CoreTm_Cast cty t)"
  shows "ref_res cg s' fm st ms (Suc k) (CoreTm_Cast cty t) y S a ty' v"
proof -
  from cast_typed[OF ty] obtain fromTy where tyeq: "ty' = cty"
    and ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some fromTy"
    by blast
  from array_cast_typed[OF ty ty1 arr] obtain ety dims dims' where
    f: "fromTy = CoreTy_Array ety dims" and c: "cty = CoreTy_Array ety dims'" and tyeq2: "ty' = cty"
    and co: "cast_ok (CG_TyEnv cg) (CoreTy_Array ety dims) (CoreTy_Array ety dims')"
    by blast
  let ?T1 = "CoreTy_Array ety dims" and ?T2 = "CoreTy_Array ety dims'"
  let ?stp = "LVPath_ArrayCast dims'"
  note ty1' = ty1[unfolded f]
  from low arr ty1 obtain S1 p s1 S2 where low1: "lower_addr cg t s = Inr ((S1, p), s1)"
    and cp: "cast_place cg fromTy cty p s1 = Inr ((S2, a), s')" and S: "S = S1 @ S2"
    by (auto simp: lower_addr.simps ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
  from interp_cast_array[OF ev arr] obtain v1 where ev1: "interp_term d k st t = Inr v1"
    and cv: "cast_value cty v1 = Inr v" by blast
  have sg: "step_get v1 ?stp = Some v" by (rule cast_value_step_get[OF cv[unfolded c]])
  note sz1 = term_all_Cast[OF sz]
  note R1 = IH[OF low1 nm ty1' sz1 ev1]
  have wk1: "is_well_kinded (CG_TyEnv cg) ?T1" by (rule fr_type_wk[OF fr ty1'])
  have wk2: "is_well_kinded (CG_TyEnv cg) ?T2" by (rule fr_type_wk[OF fr ty, unfolded tyeq c])
  have so1: "szok st ?T1" by (rule term_szok_type[OF sz1 ty1'])
  have so2: "szok st ?T2" by (rule term_szok_type[OF sz ty, unfolded tyeq c])
  have wkd: "array_dims_well_kinded dims" and wkd': "array_dims_well_kinded dims'" using wk1 wk2 by simp_all
  have nha: "\<not> has_alloc_dim ?T1" using nc ty1' by simp
  have na: "\<not> allocatable_dims dims" by (rule no_alloc_dim[OF nha])
  have na': "\<not> allocatable_dims dims'" using cast_ok_alloc_dims[OF co] na by blast
  have ity1: "ity st ?T1 = CoreTy_Array (ity st ety) dims"
    and ity2: "ity st ?T2 = CoreTy_Array (ity st ety) dims'" by simp_all
  show ?thesis unfolding S tyeq c
  proof (rule ref_res_step[OF fr R1 sg])
    fix w adr path assume lv: "interp_lvalue d (Suc k) w st (CoreTm_Cast (CoreTy_Array ety dims') t) = Inr (adr, path)"
    then show "\<exists>path1. interp_lvalue d k w st t = Inr (adr, path1) \<and> path = path1 @ [?stp]"
      by (auto split: sum.splits)
  next
    fix ms1 :: "'w MState" and q1
    assume ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
      and evp: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
      and stb: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
      and va: "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st ?T1) v1"
    let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1"
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
    have foot: "FM_Foot fm \<subseteq> ?F1" by simp
    have below: "?F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}" by (rule foot_new_below[OF fr ext1])
    from step_cast_new[OF fr1 nm1 cp[unfolded f c] wk1 so1 wk2 so2 evp stb foot subset_refl below
                          va sg cast_ok_alloc_dims[OF co]]
    obtain ms2 q where run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2"
      and nm2: "names_ok ms2 s'"
      and eva: "eval_expr enc ms2 a = Some (MV_Ptr q)"
      and stb0: "stable (?F1 \<union> new_blocks ms1 ms2) ms2 a"
      and stp0: "step_place (?F1 \<union> new_blocks ms1 ms2) genv enc (MS_Mem ms2) (ity st ?T1) q1 ?stp q"
      and tp: "type_at_path genv (ity st ?T1) [?stp] = Some (ity st ?T2)"
      and newq: "dims_all_fixed dims \<longrightarrow> \<not> dims_all_fixed dims' \<longrightarrow> ptr_in (new_blocks ms1 ms2) q"
      by blast
    note Feq = new_blocks_foot_Un(1)[OF ext1 ext2, of fm]
    let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
    have stb': "stable ?F ms2 a" by (rule stb0[unfolded Feq])
    have stp: "step_place ?F genv enc (MS_Mem ms2) (ity st ?T1) q1 ?stp q" by (rule stp0[unfolded Feq])
    have va2: "val_at ?F ms2 q1 (ity st ?T1) v1"
      by (rule val_at_mono[OF val_at_keeps[OF va later_keeps[OF fr ext1 ext2]] later_sub1[OF ext1 ext2]])
    from va2 obtain bs where rd: "mem_read (MS_Mem ms2) q1 (gsz genv enc (ity st ?T1)) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms2) (ity st ?T1) v1 bs"
      unfolding val_at_def by blast
    have nsub: "new_blocks ms1 ms2 \<subseteq> new_blocks ms ms2"
      using mext_next[OF ext1] by (auto simp: new_blocks_def)
    have alls: "\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                  walk_anch ?F (MS_Mem ms2) mem3 (ity st ?T1) v1 q1 \<longrightarrow>
                  step_place ?F genv enc mem3 (ity st ?T1) q1 ?stp q
                  \<and> walk_anch ?F (MS_Mem ms2) mem3 (ity st ?T2) v q"
    proof (intro allI impI)
      fix mem3 assume ag: "mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3"
        and wa: "walk_anch ?F (MS_Mem ms2) mem3 (ity st ?T1) v1 q1"
      have new: "dims_all_fixed dims \<longrightarrow> \<not> dims_all_fixed dims'
                 \<longrightarrow> (\<exists>S. ptr_in S q \<and> mem_agree S (MS_Mem ms2) mem3)"
      proof (intro impI)
        assume "dims_all_fixed dims" and "\<not> dims_all_fixed dims'"
        with newq have "ptr_in (new_blocks ms1 ms2) q" by blast
        then have pin: "ptr_in (new_blocks ms ms2) q" by (rule ptr_in_mono[OF _ nsub])
        from pin ag show "\<exists>S. ptr_in S q \<and> mem_agree S (MS_Mem ms2) mem3" by blast
      qed
      from walk_step_cast[OF stp[unfolded ity1] tp[unfolded ity1 ity2] rd[unfolded ity1] rep[unfolded ity1] sg
                             wkd wkd' na na' wa[unfolded ity1] new]
      show "step_place ?F genv enc mem3 (ity st ?T1) q1 ?stp q
            \<and> walk_anch ?F (MS_Mem ms2) mem3 (ity st ?T2) v q"
        unfolding ity1 ity2 .
    qed
    show "\<exists>ms2 q. runs ctx ms1 S2 ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st ?T1) q1 ?stp q
            \<and> type_at_path genv (ity st ?T1) [?stp] = Some (ity st ?T2)
            \<and> (\<forall>mem3. mem_agree (new_blocks ms ms2) (MS_Mem ms2) mem3 \<longrightarrow>
                  walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ?T1) v1 q1 \<longrightarrow>
                  step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc mem3 (ity st ?T1) q1 ?stp q
                  \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms2) (MS_Mem ms2) mem3 (ity st ?T2) v q)"
      by (intro exI conjI) (rule run2 ext2 nm2 eva stb' stp tp alls)+
  qed
qed


section \<open>The address of the lvalue\<close>

lemma ref_addr_res:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
  shows "\<forall>j \<le> k. \<forall>tms. terms_sim j tms \<Longrightarrow> lower_addr cg lv s = Inr ((S, a), s')
         \<Longrightarrow> names_ok ms s \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost lv = Some ty
         \<Longrightarrow> term_szok cg st lv \<Longrightarrow> interp_term d k st lv = Inr v
         \<Longrightarrow> lvalue_base_name lv = Some y \<Longrightarrow> \<not> needs_lazy cg lv \<Longrightarrow> \<not> casts_alloc cg lv
         \<Longrightarrow> ref_res cg s' fm st ms k lv y S a ty v"
proof (induction k arbitrary: lv s S a s' ty v)
  case 0
  then show ?case by simp
next
  case (Suc k)
  note TS = Suc.prems(1) and low = Suc.prems(2) and nm = Suc.prems(3) and ty = Suc.prems(4)
    and sz = Suc.prems(5) and ev = Suc.prems(6) and base = Suc.prems(7) and nl = Suc.prems(8)
    and nc = Suc.prems(9)
  have TS': "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" using TS by simp
  have TSk: "terms_sim k tms" for tms using TS by simp
  show ?case
  proof (cases lv)
    case (CoreTm_Var x)
    with base have y: "y = x" by simp
    show ?thesis unfolding CoreTm_Var y
      by (rule ref_res_Var[OF fr nm low[unfolded CoreTm_Var] ty[unfolded CoreTm_Var]
                              ev[unfolded CoreTm_Var] nl[unfolded CoreTm_Var]])
  next
    case (CoreTm_RecordProj t f)
    have b1: "lvalue_base_name t = Some y" and nl1: "\<not> needs_lazy cg t" and nc1: "\<not> casts_alloc cg t"
      using base nl nc unfolding CoreTm_RecordProj by simp_all
    show ?thesis unfolding CoreTm_RecordProj
    proof (rule ref_res_RecordProj[OF fr _ low[unfolded CoreTm_RecordProj] nm ty[unfolded CoreTm_RecordProj]
                                      sz[unfolded CoreTm_RecordProj] ev[unfolded CoreTm_RecordProj]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_res cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1 nl1 nc1])
    qed
  next
    case (CoreTm_VariantProj t c)
    have b1: "lvalue_base_name t = Some y" and nl1: "\<not> needs_lazy cg t" and nc1: "\<not> casts_alloc cg t"
      using base nl nc unfolding CoreTm_VariantProj by simp_all
    show ?thesis unfolding CoreTm_VariantProj
    proof (rule ref_res_VariantProj[OF fr _ low[unfolded CoreTm_VariantProj] nm ty[unfolded CoreTm_VariantProj]
                                       sz[unfolded CoreTm_VariantProj] ev[unfolded CoreTm_VariantProj]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_res cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1 nl1 nc1])
    qed
  next
    case (CoreTm_ArrayProj t idxs)
    have b1: "lvalue_base_name t = Some y" and nl1: "\<not> needs_lazy cg t" and nc1: "\<not> casts_alloc cg t"
      using base nl nc unfolding CoreTm_ArrayProj by simp_all
    show ?thesis unfolding CoreTm_ArrayProj
    proof (rule ref_res_ArrayProj[OF fr TSk _ low[unfolded CoreTm_ArrayProj] nm ty[unfolded CoreTm_ArrayProj]
                                     sz[unfolded CoreTm_ArrayProj] ev[unfolded CoreTm_ArrayProj]
                                     nl[unfolded CoreTm_ArrayProj]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_res cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1 nl1 nc1])
    qed
  next
    case (CoreTm_Cast cty t)
    have arr: "is_array_type cty" using base unfolding CoreTm_Cast by (simp split: if_splits)
    have b1: "lvalue_base_name t = Some y" and nl1: "\<not> needs_lazy cg t" and nc1: "\<not> casts_alloc cg t"
      using base nl nc arr unfolding CoreTm_Cast by simp_all
    show ?thesis unfolding CoreTm_Cast
    proof (rule ref_res_Cast[OF fr _ low[unfolded CoreTm_Cast] nm ty[unfolded CoreTm_Cast]
                                sz[unfolded CoreTm_Cast] ev[unfolded CoreTm_Cast] arr nc[unfolded CoreTm_Cast]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_res cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1 nl1 nc1])
    qed
  qed (use base in simp_all)
qed

(* The statement. (Inside the induction the all-states clause carries
   walk_anch; an anchored base gives it for the value v0 that is at the
   base, and it gives anchored at the end.) *)
lemma ref_addr:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes TS0: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
    and low: "lower_addr cg lv s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost lv = Some ty" and sz: "term_szok cg st lv"
    and ev: "interp_term d k st lv = Inr v"
    and base: "lvalue_base_name lv = Some y"
    and nl: "\<not> needs_lazy cg lv" and nc: "\<not> casts_alloc cg lv"
  shows "\<exists>ms' q rep a0 q0 sty0 v0 rest.
      runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
      \<and> eval_expr enc ms' a = Some (MV_Ptr q) \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
      \<and> fmlookup (CG_Vars cg) y = Some rep \<and> rep_addr rep = Some a0
      \<and> eval_expr enc ms a0 = Some (MV_Ptr q0)
      \<and> core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0
      \<and> (\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0)
      \<and> val_at (FM_Foot fm) ms q0 (ity st sty0) v0
      \<and> get_value_at_path v0 rest = Inr v
      \<and> type_at_path genv (ity st sty0) rest = Some (ity st ty)
      \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') (ity st sty0) q0 rest q
      \<and> (\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest))
      \<and> (\<forall>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<longrightarrow>
            anchored (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) q0 \<longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> anchored (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) q)"
proof -
  from ref_addr_res[OF fr TS0 low nm ty sz ev base nl nc] obtain ms' q rep a0 q0 sty0 v0 rest where
    c1: "runs ctx ms S ms' MO_Normal" and c2: "mext ms ms'" and c3: "names_ok ms' s'"
    and c4: "eval_expr enc ms' a = Some (MV_Ptr q)" and c5: "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and c6: "fmlookup (CG_Vars cg) y = Some rep" and c7: "rep_addr rep = Some a0"
    and c8: "eval_expr enc ms a0 = Some (MV_Ptr q0)"
    and c9: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and c10: "\<exists>j. interp_term d j st (CoreTm_Var y) = Inr v0"
    and c11: "val_at (FM_Foot fm) ms q0 (ity st sty0) v0"
    and c12: "get_value_at_path v0 rest = Inr v"
    and c13: "type_at_path genv (ity st sty0) rest = Some (ity st ty)"
    and c14: "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') (ity st sty0) q0 rest q"
    and c15: "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest)"
    and c16: "\<forall>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<longrightarrow>
            walk_anch (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) v0 q0 \<longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> walk_anch (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) v q"
    by (rule ref_resE)
  have c17: "\<forall>mem3. mem_agree (new_blocks ms ms') (MS_Mem ms') mem3 \<longrightarrow>
            anchored (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) q0 \<longrightarrow>
            place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
            \<and> anchored (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) q"
  proof (intro allI impI)
    fix mem3 assume ag: "mem_agree (new_blocks ms ms') (MS_Mem ms') mem3"
      and anc: "anchored (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) q0"
    from c11 obtain bs0 where rd0: "mem_read (MS_Mem ms) q0 (gsz genv enc (ity st sty0)) = Some bs0"
      and rep0: "rep_val genv enc hmap (MS_Mem ms) (ity st sty0) v0 bs0"
      unfolding val_at_def by blast
    from c16[rule_format, OF ag anchored_walk[OF anc rd0 rep0]]
    show "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc mem3 (ity st sty0) q0 rest q
          \<and> anchored (FM_Foot fm \<union> new_blocks ms ms') (MS_Mem ms') mem3 (ity st ty) q"
      using walk_anchored by blast
  qed
  from c10 obtain j where c10': "interp_term d j st (CoreTm_Var y) = Inr v0" by blast
  show ?thesis
    by (intro exI conjI) (rule c1 c2 c3 c4 c5 c6 c7 c8 c9 c10' c11 c12 c13 c14 c15 c17)+
qed

end

end
