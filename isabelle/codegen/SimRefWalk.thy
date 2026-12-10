theory SimRefWalk
  imports SimStmtRefAddr PlaceWalk
begin

(* ========================================================================== *)
(* Stage 6c: the address of an lvalue, as a walk from its base                *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* ref_addr (SimStmtRefAddr.thy) describes the address of an lvalue from the
   pointer of its base variable, for the lvalue of a reference that is not
   lazy: no index into an allocatable array, no cast of one, no lazy base.
   Its last clause says that the address stays a place in every memory in
   which the base variable is anchored, which is what a pointer variable
   needs and is false of an lvalue that goes through the descriptor of an
   allocatable array (the frame may write the descriptor).

   An argument of a call is any lvalue, and what a call needs is different:
   where the walk to the address goes. This theory describes the address of
   every lvalue in that way, with no clause about other memories:

    - the base. The base variable's representation, or for a lazy reference
      the representation at the root of its tree (rep_base), is not lazy and
      has an address expression (rep_addr); that expression evaluates, in
      the state before the lvalue's statements, to a pointer q0, which is a
      place of the path pb of that representation's location;
    - the walk. The address is reached from q0 by the rest of the path
      (for a lazy base variable: the steps of its tree, then the steps of
      the lvalue), and the descriptor of every cast from a fixed to a
      descriptor type on the way is in a block that the lvalue's statements
      allocated (place_ofT, PlaceWalk.thy).

   Whether the walk can be taken again in another memory is then a question
   about the memory (which descriptors it has kept), asked where the
   answer is known: at the entry of a callee. *)

lemma cell_loc_append:
  "cell_loc fm a p = (r, ty, pp) \<Longrightarrow> cell_loc fm a (p @ p') = (r, ty, pp @ p')"
  by (auto simp: cell_loc_def split: option.splits)

(* A run from a state has one result. *)
lemma runs_det:
  assumes "runs ctx ms S ms1 out1" and "runs ctx ms S ms2 out2"
  shows "ms1 = ms2" and "out1 = out2"
proof -
  from assms obtain f1 f2 where e1: "exec_stmts f1 ctx ms S = Inr (ms1, out1)"
    and e2: "exec_stmts f2 ctx ms S = Inr (ms2, out2)" unfolding runs_def by blast
  from exec_stmts_Inr_mono[OF e1, of "max f1 f2"] exec_stmts_Inr_mono[OF e2, of "max f1 f2"]
  show "ms1 = ms2" and "out1 = out2" by simp_all
qed

(* The number of steps from the root of the tree of a lazy reference to its
   node: the path of the node is the path of the root with that many steps
   more, in every state. *)
fun ll_steps :: "LazyLv \<Rightarrow> nat" where
  "ll_steps (LL_Base _ _) = 0"
| "ll_steps (LL_Field ll _ _) = Suc (ll_steps ll)"
| "ll_steps (LL_Payload ll _ _) = Suc (ll_steps ll)"
| "ll_steps (LL_Index ll _ _) = Suc (ll_steps ll)"
| "ll_steps (LL_Cast ll _) = Suc (ll_steps ll)"

context codegen_sim
begin

section \<open>The base and the walk\<close>

(* The base: a representation that is not lazy, at the location (r, ty0, pb);
   its address expression gives the pointer q0, a place of pb, and the value
   vb is there at the type tyb. *)
definition walk_base :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> VarRep \<Rightarrow> Region \<Rightarrow> CoreType
                         \<Rightarrow> LValuePath list \<Rightarrow> MPtr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "walk_base fm st ms rep0 r ty0 pb q0 tyb vb \<longleftrightarrow>
     (\<exists>a0. rep_addr rep0 = Some a0 \<and> eval_expr enc ms a0 = Some (MV_Ptr q0) \<and> stable (FM_Foot fm) ms a0)
     \<and> rep_at fm (IS_TyArgs st) ms rep0 (r, ty0, pb)
     \<and> place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) pb q0
     \<and> type_at_path genv ty0 pb = Some tyb
     \<and> val_at (FM_Foot fm) ms q0 tyb vb"

lemma walk_baseD:
  assumes "walk_base fm st ms rep0 r ty0 pb q0 tyb vb"
  shows "\<exists>a0. rep_addr rep0 = Some a0 \<and> eval_expr enc ms a0 = Some (MV_Ptr q0) \<and> stable (FM_Foot fm) ms a0"
    and "rep_at fm (IS_TyArgs st) ms rep0 (r, ty0, pb)"
    and "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) pb q0"
    and "type_at_path genv ty0 pb = Some tyb"
    and "val_at (FM_Foot fm) ms q0 tyb vb"
  using assms unfolding walk_base_def by blast+

(* The walk: the statements S run from ms; afterwards the expression a is
   stable and evaluates to a pointer that is reached from q0 by the path
   rest, with the descriptors of its view steps in new blocks; the value at
   the path is v and the type there gty. *)
definition base_walk :: "CGState \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> MPtr \<Rightarrow> CoreType \<Rightarrow> CoreValue
                         \<Rightarrow> MStmt list \<Rightarrow> MExpr \<Rightarrow> LValuePath list \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "base_walk s' fm st ms q0 tyb vb S a rest gty v \<longleftrightarrow>
     (\<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
        \<and> eval_expr enc ms' a = Some (MV_Ptr q) \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
        \<and> get_value_at_path vb rest = Inr v \<and> type_at_path genv tyb rest = Some gty
        \<and> place_ofT (new_blocks ms ms') (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') tyb q0 rest q)"

lemma base_walkI:
  assumes "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' a = Some (MV_Ptr q)" and "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and "get_value_at_path vb rest = Inr v" and "type_at_path genv tyb rest = Some gty"
    and "place_ofT (new_blocks ms ms') (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') tyb q0 rest q"
  shows "base_walk s' fm st ms q0 tyb vb S a rest gty v"
  unfolding base_walk_def using assms by blast

lemma base_walkE:
  assumes "base_walk s' fm st ms q0 tyb vb S a rest gty v"
  obtains ms' q where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "eval_expr enc ms' a = Some (MV_Ptr q)" and "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and "get_value_at_path vb rest = Inr v" and "type_at_path genv tyb rest = Some gty"
    and "place_ofT (new_blocks ms ms') (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') tyb q0 rest q"
  using assms unfolding base_walk_def by blast

(* One more step. The statements of the step (S2) run after those of the
   walk so far and give the address a, which is a place of the step from
   the address before; if the step is a view step, the new place is in a
   block that S2 allocated. *)
lemma base_walk_step:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and va0: "val_at (FM_Foot fm) ms q0 tyb vb"
    and W1: "base_walk s1 fm st ms q0 tyb vb S1 p rest1 gty1 v1"
    and sg: "step_get v1 pstep = Some v"
    and step: "\<And>ms1 q1. runs ctx ms S1 ms1 MO_Normal \<Longrightarrow> mext ms ms1 \<Longrightarrow> names_ok ms1 s1
                \<Longrightarrow> eval_expr enc ms1 p = Some (MV_Ptr q1)
                \<Longrightarrow> stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p
                \<Longrightarrow> val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 gty1 v1
                \<Longrightarrow> \<exists>ms2 q. runs ctx ms1 S2 ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
                      \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
                      \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
                      \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) gty1 q1 pstep q
                      \<and> type_at_path genv gty1 [pstep] = Some gty
                      \<and> (view_step gty1 pstep \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
  shows "base_walk s' fm st ms q0 tyb vb (S1 @ S2) a (rest1 @ [pstep]) gty v"
proof -
  let ?F = "FM_Foot fm"
  from W1 obtain ms1 q1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and evp1: "eval_expr enc ms1 p = Some (MV_Ptr q1)" and stb1: "stable (?F \<union> new_blocks ms ms1) ms1 p"
    and gv1: "get_value_at_path vb rest1 = Inr v1"
    and tp1: "type_at_path genv tyb rest1 = Some gty1"
    and pl1: "place_ofT (new_blocks ms ms1) (?F \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) tyb q0 rest1 q1"
    by (rule base_walkE)
  \<comment> \<open>the value so far is at its address\<close>
  have kp1: "keeps ?F ms ms1" by (rule mext_keeps[OF ext1 fr_foot_below[OF fr]])
  have va0': "val_at (?F \<union> new_blocks ms ms1) ms1 q0 tyb vb"
    by (rule val_at_mono[OF val_at_keeps[OF va0 kp1]]) simp
  from place_of_val_at[OF va0' place_ofT_place_of[OF pl1] gv1] obtain tyx where
    tx: "type_at_path genv tyb rest1 = Some tyx"
    and vax: "val_at (?F \<union> new_blocks ms ms1) ms1 q1 tyx v1" by blast
  from tx tp1 have "tyx = gty1" by simp
  with vax have va1: "val_at (?F \<union> new_blocks ms ms1) ms1 q1 gty1 v1" by simp
  \<comment> \<open>the step\<close>
  from step[OF run1 ext1 nm1 evp1 stb1 va1] obtain ms2 q where
    run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and eva: "eval_expr enc ms2 a = Some (MV_Ptr q)"
    and stba: "stable (?F \<union> new_blocks ms ms2) ms2 a"
    and stp: "step_place (?F \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) gty1 q1 pstep q"
    and tps: "type_at_path genv gty1 [pstep] = Some gty"
    and newq: "view_step gty1 pstep \<longrightarrow> ptr_in (new_blocks ms1 ms2) q"
    by (elim exE conjE)
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have run: "runs ctx ms (S1 @ S2) ms2 MO_Normal" by (rule runs_append[OF run1 run2])
  have gv: "get_value_at_path vb (rest1 @ [pstep]) = Inr v"
    unfolding get_value_at_path_snoc using gv1 sg by blast
  have nsub1: "new_blocks ms ms1 \<subseteq> new_blocks ms ms2" and nsub2: "new_blocks ms1 ms2 \<subseteq> new_blocks ms ms2"
    using new_blocks_foot_Un(2)[OF ext1 ext2] by blast+
  have pl1': "place_ofT (new_blocks ms ms2) (?F \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) tyb q0 rest1 q1"
    by (rule place_ofT_mono[OF place_ofT_agree[OF keeps_agree[OF later_keeps[OF fr ext1 ext2]] pl1]
                               nsub1 later_sub1[OF ext1 ext2]])
  have vs: "view_step gty1 pstep \<longrightarrow> ptr_in (new_blocks ms ms2) q"
    using newq ptr_in_mono[OF _ nsub2] by blast
  have pl: "place_ofT (new_blocks ms ms2) (?F \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) tyb q0
              (rest1 @ [pstep]) q"
    unfolding place_ofT_snoc using pl1' tp1 stp tps vs by blast
  have tp: "type_at_path genv tyb (rest1 @ [pstep]) = Some gty"
    unfolding PlaceOf.type_at_path_append tp1 using tps by simp
  show ?thesis by (rule base_walkI[OF run ext nm2 eva stba gv tp pl])
qed


section \<open>The tree of a lazy reference\<close>

(* A node of a lazy reference: the type of its path is the instance of its
   static type, which is well kinded and fits. (lazy_base, SimTermVar.thy,
   without the place.) *)
lemma lazy_node:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and vt: "value_has_type genv v0 ty0"
    and la: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)"
    and gv: "get_value_at_path v0 path1 = Inr v1"
  shows "type_at_path genv ty0 path1 = Some (ity st (ll_type ll))"
    and "is_well_kinded (CG_TyEnv cg) (ll_type ll)" and "szok st (ll_type ll)"
proof -
  note nk = ll_at_node[OF la]
  show tp: "type_at_path genv ty0 path1 = Some (ity st (ll_type ll))"
    using nk unfolding node_ok_def by simp
  show "szok st (ll_type ll)" using nk unfolding node_ok_def szok_def asz_def by simp
  have "value_has_type genv v1 (ity st (ll_type ll))" by (rule get_value_at_path_type[OF vt tp gv])
  then show "is_well_kinded (CG_TyEnv cg) (ll_type ll)" by (rule fr_wk_inst[OF fr])
qed

(* The address of a lazy reference (lazy_addr_sim, SimTermVar.thy), as a walk
   from the representation at the root of the tree. *)
lemma lazy_walk:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
  shows "(rep :: VarRep) = rep"
    and "ll_wf ll \<Longrightarrow> lazy_addr cg ll s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
         \<Longrightarrow> ll_at fm (IS_TyArgs st) ms ll (r, ty0, path) \<Longrightarrow> get_value_at_path v0 path = Inr v
         \<Longrightarrow> \<exists>pb pv q0 tyb vb. path = pb @ pv
               \<and> walk_base fm st ms (ll_base ll) r ty0 pb q0 tyb vb
               \<and> get_value_at_path v0 pb = Inr vb
               \<and> base_walk s' fm st ms q0 tyb vb S a pv (ity st (ll_type ll)) v
               \<and> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
proof (induction rep and ll arbitrary: and s S a s' path v)
  case (LL_Base rep sty)
  from LL_Base.prems(4) have ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and nk: "node_ok (IS_TyArgs st) sty ty0 path" by simp_all
  from LL_Base.prems(2) have ad: "rep_addr rep = Some a" and S: "S = []" and s': "s' = s"
    by (auto split: option.splits)
  from va have rF: "fst r \<in> FM_Foot fm" unfolding val_at_def region_ptr_def by simp
  from rep_at_addr[OF ra ad rF] obtain q where ev: "eval_expr enc ms a = Some (MV_Ptr q)"
    and stb: "stable (FM_Foot fm) ms a"
    and pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
    by blast
  have tp: "type_at_path genv ty0 path = Some (ity st sty)" using nk unfolding node_ok_def by simp
  from place_of_val_at[OF va pl LL_Base.prems(5)] obtain tyx where
    tx: "type_at_path genv ty0 path = Some tyx" and vx: "val_at (FM_Foot fm) ms q tyx v" by blast
  from tx tp have "tyx = ity st sty" by simp
  with vx have vq: "val_at (FM_Foot fm) ms q (ity st sty) v" by simp
  have wb: "walk_base fm st ms (ll_base (LL_Base rep sty)) r ty0 path q (ity st sty) v"
    unfolding walk_base_def using ad ev stb ra pl tp vq by auto
  have nb: "new_blocks ms ms = {}" by (simp add: new_blocks_def)
  have bw: "base_walk s' fm st ms q (ity st sty) v S a [] (ity st (ll_type (LL_Base rep sty))) v"
  proof (rule base_walkI[where ms' = ms and q = q])
    show "runs ctx ms S ms MO_Normal" unfolding S by simp
    show "mext ms ms" by simp
    show "names_ok ms s'" unfolding s' by (rule LL_Base.prems(3))
    show "eval_expr enc ms a = Some (MV_Ptr q)" by (rule ev)
    show "stable (FM_Foot fm \<union> new_blocks ms ms) ms a" unfolding nb using stb by simp
    show "get_value_at_path v [] = Inr v" by simp
    show "type_at_path genv (ity st sty) [] = Some (ity st (ll_type (LL_Base rep sty)))" by simp
    show "place_ofT (new_blocks ms ms) (FM_Foot fm \<union> new_blocks ms ms) genv enc (MS_Mem ms) (ity st sty) q [] q"
      by simp
  qed
  have pe: "path = path @ []" by simp
  have tb: "ity st sty = ity st (ll_base_ty (LL_Base rep sty))" by simp
  have ln: "length ([] :: LValuePath list) = ll_steps (LL_Base rep sty)" by simp
  show ?case using pe wb LL_Base.prems(5) bw tb ln by blast
next
  case (LL_Field ll f sty)
  note wf = LL_Field.prems(1) and low = LL_Field.prems(2) and nm = LL_Field.prems(3)
    and la = LL_Field.prems(4) and gv = LL_Field.prems(5)
  from la obtain path1 where path: "path = path1 @ [LVPath_RecordProj f]"
    and la1: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)"
    and nk: "node_ok (IS_TyArgs st) sty ty0 path" by auto
  from wf have wf1: "ll_wf ll" by simp
  from low obtain p flds where low1: "lazy_addr cg ll s = Inr ((S, p), s')"
    and lt: "ll_type ll = CoreTy_Record flds"
    and a: "a = CodeGenEnv.ptr_add p (field_off (CG_TyEnv cg) flds f)"
    by (auto elim!: cg_bind_InrE split: prod.splits CoreType.splits)
  from gv[unfolded path get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path v0 path1 = Inr v1"
    and sg: "step_get v1 (LVPath_RecordProj f) = Some v" by blast
  from LL_Field.IH[OF wf1 low1 nm la1 gv1] obtain pb pv1 q0 tyb vb where
    p1: "path1 = pb @ pv1" and wb: "walk_base fm st ms (ll_base ll) r ty0 pb q0 tyb vb"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and W1: "base_walk s' fm st ms q0 tyb vb S p pv1 (ity st (ll_type ll)) v1"
    and tb: "tyb = ity st (ll_base_ty ll)" and ln: "length pv1 = ll_steps ll"
    by blast
  note b = lazy_node[OF fr vt la1 gv1, unfolded lt]
  have "type_at_path genv ty0 (path1 @ [LVPath_RecordProj f]) = Some (ity st sty)"
    using nk unfolding node_ok_def path by simp
  then have tps: "type_at_path genv (ity st (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (ity st sty)"
    unfolding PlaceOf.type_at_path_append b(1) by simp
  then obtain fty where mo: "map_of flds f = Some fty"
    by (auto simp: map_of_map split: option.splits)
  have "base_walk s' fm st ms q0 tyb vb (S @ []) a (pv1 @ [LVPath_RecordProj f]) (ity st sty) v"
  proof (rule base_walk_step[OF fr walk_baseD(5)[OF wb] W1[unfolded lt] sg])
    fix ms1 :: "'w MState" and q1
    assume ext: "mext ms ms1" and nm1: "names_ok ms1 s'"
      and ev1: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
      and stb1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
      and va1: "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st (CoreTy_Record flds)) v1"
    let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext])
    from step_field[OF fr1 b(2) b(3) ev1 stb1 Un_upper1 subset_refl va1 mo] obtain q where
      ev': "eval_expr enc ms1 a = Some (MV_Ptr q)" and stb': "stable ?F ms1 a"
      and stp: "step_place ?F genv enc (MS_Mem ms1) (ity st (CoreTy_Record flds)) q1 (LVPath_RecordProj f) q"
      unfolding a by blast
    have run0: "runs ctx ms1 [] ms1 MO_Normal" by simp
    have ext0: "mext ms1 ms1" by simp
    have nv: "view_step (ity st (CoreTy_Record flds)) (LVPath_RecordProj f) \<longrightarrow> ptr_in (new_blocks ms1 ms1) q"
      by simp
    show "\<exists>ms2 q. runs ctx ms1 [] ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2)
                 (ity st (CoreTy_Record flds)) q1 (LVPath_RecordProj f) q
            \<and> type_at_path genv (ity st (CoreTy_Record flds)) [LVPath_RecordProj f] = Some (ity st sty)
            \<and> (view_step (ity st (CoreTy_Record flds)) (LVPath_RecordProj f) \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
      by (intro exI conjI) (rule run0 ext0 nm1 ev' stb' stp tps nv)+
  qed
  then have W: "base_walk s' fm st ms q0 tyb vb S a (pv1 @ [LVPath_RecordProj f])
                  (ity st (ll_type (LL_Field ll f sty))) v" by simp
  have pe: "path = pb @ (pv1 @ [LVPath_RecordProj f])" unfolding path p1 by simp
  have wb': "walk_base fm st ms (ll_base (LL_Field ll f sty)) r ty0 pb q0 tyb vb" using wb by simp
  have tb': "tyb = ity st (ll_base_ty (LL_Field ll f sty))" using tb by simp
  have ln': "length (pv1 @ [LVPath_RecordProj f]) = ll_steps (LL_Field ll f sty)" using ln by simp
  show ?case using pe wb' gvb W tb' ln' by blast
next
  case (LL_Payload ll c sty)
  note wf = LL_Payload.prems(1) and low = LL_Payload.prems(2) and nm = LL_Payload.prems(3)
    and la = LL_Payload.prems(4) and gv = LL_Payload.prems(5)
  from la obtain path1 where path: "path = path1 @ [LVPath_VariantProj c]"
    and la1: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)"
    and nk: "node_ok (IS_TyArgs st) sty ty0 path" by auto
  from wf have wf1: "ll_wf ll" by simp
  from low obtain p dtName targs where low1: "lazy_addr cg ll s = Inr ((S, p), s')"
    and lt: "ll_type ll = CoreTy_Datatype dtName targs"
    and a: "a = CodeGenEnv.ptr_add p (tag_off (CG_TyEnv cg) dtName)"
    by (auto elim!: cg_bind_InrE split: prod.splits CoreType.splits)
  from gv[unfolded path get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path v0 path1 = Inr v1"
    and sg: "step_get v1 (LVPath_VariantProj c) = Some v" by blast
  from LL_Payload.IH[OF wf1 low1 nm la1 gv1] obtain pb pv1 q0 tyb vb where
    p1: "path1 = pb @ pv1" and wb: "walk_base fm st ms (ll_base ll) r ty0 pb q0 tyb vb"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and W1: "base_walk s' fm st ms q0 tyb vb S p pv1 (ity st (ll_type ll)) v1"
    and tb: "tyb = ity st (ll_base_ty ll)" and ln: "length pv1 = ll_steps ll"
    by blast
  note b = lazy_node[OF fr vt la1 gv1, unfolded lt]
  have "type_at_path genv ty0 (path1 @ [LVPath_VariantProj c]) = Some (ity st sty)"
    using nk unfolding node_ok_def path by simp
  then have tps: "type_at_path genv (ity st (CoreTy_Datatype dtName targs)) [LVPath_VariantProj c] = Some (ity st sty)"
    unfolding PlaceOf.type_at_path_append b(1) by simp
  have "base_walk s' fm st ms q0 tyb vb (S @ []) a (pv1 @ [LVPath_VariantProj c]) (ity st sty) v"
  proof (rule base_walk_step[OF fr walk_baseD(5)[OF wb] W1[unfolded lt] sg])
    fix ms1 :: "'w MState" and q1
    assume ext: "mext ms ms1" and nm1: "names_ok ms1 s'"
      and ev1: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
      and stb1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
      and va1: "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st (CoreTy_Datatype dtName targs)) v1"
    let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext])
    from step_payload[OF fr1 ev1 stb1 Un_upper1 subset_refl va1 sg] obtain q where
      ev': "eval_expr enc ms1 a = Some (MV_Ptr q)" and stb': "stable ?F ms1 a"
      and stp: "step_place ?F genv enc (MS_Mem ms1) (ity st (CoreTy_Datatype dtName targs)) q1 (LVPath_VariantProj c) q"
      unfolding a by blast
    have run0: "runs ctx ms1 [] ms1 MO_Normal" by simp
    have ext0: "mext ms1 ms1" by simp
    have nv: "view_step (ity st (CoreTy_Datatype dtName targs)) (LVPath_VariantProj c)
              \<longrightarrow> ptr_in (new_blocks ms1 ms1) q" by simp
    show "\<exists>ms2 q. runs ctx ms1 [] ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2)
                 (ity st (CoreTy_Datatype dtName targs)) q1 (LVPath_VariantProj c) q
            \<and> type_at_path genv (ity st (CoreTy_Datatype dtName targs)) [LVPath_VariantProj c] = Some (ity st sty)
            \<and> (view_step (ity st (CoreTy_Datatype dtName targs)) (LVPath_VariantProj c)
                 \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
      by (intro exI conjI) (rule run0 ext0 nm1 ev' stb' stp tps nv)+
  qed
  then have W: "base_walk s' fm st ms q0 tyb vb S a (pv1 @ [LVPath_VariantProj c])
                  (ity st (ll_type (LL_Payload ll c sty))) v" by simp
  have pe: "path = pb @ (pv1 @ [LVPath_VariantProj c])" unfolding path p1 by simp
  have wb': "walk_base fm st ms (ll_base (LL_Payload ll c sty)) r ty0 pb q0 tyb vb" using wb by simp
  have tb': "tyb = ity st (ll_base_ty (LL_Payload ll c sty))" using tb by simp
  have ln': "length (pv1 @ [LVPath_VariantProj c]) = ll_steps (LL_Payload ll c sty)" using ln by simp
  show ?case using pe wb' gvb W tb' ln' by blast
next
  case (LL_Index ll vs sty)
  note wf = LL_Index.prems(1) and low = LL_Index.prems(2) and nm = LL_Index.prems(3)
    and la = LL_Index.prems(4) and gv = LL_Index.prems(5)
  from la obtain path1 idx where path: "path = path1 @ [LVPath_ArrayProj idx]"
    and la1: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)"
    and ix: "list_all2 (\<lambda>x i. var_holds (FM_Foot fm) ms x CTy_U64 (MV_U64 i)) vs idx"
    and nk: "node_ok (IS_TyArgs st) sty ty0 path" by auto
  from wf obtain dims where wf1: "ll_wf ll" and lt: "ll_type ll = CoreTy_Array sty dims" by auto
  from low lt obtain p where low1: "lazy_addr cg ll s = Inr ((S, p), s')"
    and a: "a = elem_addr (CG_TyEnv cg) sty dims p (map ME_Var vs)"
    by (auto elim!: cg_bind_InrE split: prod.splits)
  from gv[unfolded path get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path v0 path1 = Inr v1"
    and sg: "step_get v1 (LVPath_ArrayProj idx) = Some v" by blast
  from LL_Index.IH[OF wf1 low1 nm la1 gv1] obtain pb pv1 q0 tyb vb where
    p1: "path1 = pb @ pv1" and wb: "walk_base fm st ms (ll_base ll) r ty0 pb q0 tyb vb"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and W1: "base_walk s' fm st ms q0 tyb vb S p pv1 (ity st (ll_type ll)) v1"
    and tb: "tyb = ity st (ll_base_ty ll)" and ln: "length pv1 = ll_steps ll"
    by blast
  note b = lazy_node[OF fr vt la1 gv1, unfolded lt]
  have sze: "szok st sty" using nk unfolding node_ok_def szok_def asz_def by simp
  have "base_walk s' fm st ms q0 tyb vb (S @ []) a (pv1 @ [LVPath_ArrayProj idx]) (ity st sty) v"
  proof (rule base_walk_step[OF fr walk_baseD(5)[OF wb] W1[unfolded lt] sg])
    fix ms1 :: "'w MState" and q1
    assume ext: "mext ms ms1" and nm1: "names_ok ms1 s'"
      and ev1: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
      and stb1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
      and va1: "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st (CoreTy_Array sty dims)) v1"
    let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext])
    note es = lazy_index_vars[OF fr ext ix]
    from step_index[OF fr1 b(2) b(3) ev1 stb1 Un_upper1 subset_refl va1 es sg sze] obtain q where
      ev': "eval_expr enc ms1 a = Some (MV_Ptr q)" and stb': "stable ?F ms1 a"
      and stp: "step_place ?F genv enc (MS_Mem ms1) (ity st (CoreTy_Array sty dims)) q1 (LVPath_ArrayProj idx) q"
      and tps: "type_at_path genv (ity st (CoreTy_Array sty dims)) [LVPath_ArrayProj idx] = Some (ity st sty)"
      unfolding a by blast
    have run0: "runs ctx ms1 [] ms1 MO_Normal" by simp
    have ext0: "mext ms1 ms1" by simp
    have nv: "view_step (ity st (CoreTy_Array sty dims)) (LVPath_ArrayProj idx) \<longrightarrow> ptr_in (new_blocks ms1 ms1) q"
      by simp
    show "\<exists>ms2 q. runs ctx ms1 [] ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2)
                 (ity st (CoreTy_Array sty dims)) q1 (LVPath_ArrayProj idx) q
            \<and> type_at_path genv (ity st (CoreTy_Array sty dims)) [LVPath_ArrayProj idx] = Some (ity st sty)
            \<and> (view_step (ity st (CoreTy_Array sty dims)) (LVPath_ArrayProj idx) \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
      by (intro exI conjI) (rule run0 ext0 nm1 ev' stb' stp tps nv)+
  qed
  then have W: "base_walk s' fm st ms q0 tyb vb S a (pv1 @ [LVPath_ArrayProj idx])
                  (ity st (ll_type (LL_Index ll vs sty))) v" by simp
  have pe: "path = pb @ (pv1 @ [LVPath_ArrayProj idx])" unfolding path p1 by simp
  have wb': "walk_base fm st ms (ll_base (LL_Index ll vs sty)) r ty0 pb q0 tyb vb" using wb by simp
  have tb': "tyb = ity st (ll_base_ty (LL_Index ll vs sty))" using tb by simp
  have ln': "length (pv1 @ [LVPath_ArrayProj idx]) = ll_steps (LL_Index ll vs sty)" using ln by simp
  show ?case using pe wb' gvb W tb' ln' by blast
next
  case (LL_Cast ll sty)
  note wf = LL_Cast.prems(1) and low = LL_Cast.prems(2) and nm = LL_Cast.prems(3)
    and la = LL_Cast.prems(4) and gv = LL_Cast.prems(5)
  from la obtain path1 ety dims where path: "path = path1 @ [LVPath_ArrayCast dims]"
    and sty: "sty = CoreTy_Array ety dims"
    and la1: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path1)"
    and nk: "node_ok (IS_TyArgs st) sty ty0 path" by auto
  from wf sty obtain dimsF where wf1: "ll_wf ll" and lt: "ll_type ll = CoreTy_Array ety dimsF" by auto
  from low obtain S1 p s1 S2 where low1: "lazy_addr cg ll s = Inr ((S1, p), s1)"
    and cp: "cast_place cg (ll_type ll) sty p s1 = Inr ((S2, a), s')" and S: "S = S1 @ S2"
    by (auto elim!: cg_bind_InrE split: prod.splits)
  from gv[unfolded path get_value_at_path_snoc] obtain v1 where gv1: "get_value_at_path v0 path1 = Inr v1"
    and sg: "step_get v1 (LVPath_ArrayCast dims) = Some v" by blast
  from LL_Cast.IH[OF wf1 low1 nm la1 gv1] obtain pb pv1 q0 tyb vb where
    p1: "path1 = pb @ pv1" and wb: "walk_base fm st ms (ll_base ll) r ty0 pb q0 tyb vb"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and W1: "base_walk s1 fm st ms q0 tyb vb S1 p pv1 (ity st (ll_type ll)) v1"
    and tb: "tyb = ity st (ll_base_ty ll)" and ln: "length pv1 = ll_steps ll"
    by blast
  note b = lazy_node[OF fr vt la1 gv1, unfolded lt]
  have tpn: "type_at_path genv ty0 path = Some (ity st sty)" using nk unfolding node_ok_def by simp
  have vtv: "value_has_type genv v (ity st sty)" by (rule get_value_at_path_type[OF vt tpn gv])
  have wk': "is_well_kinded (CG_TyEnv cg) (CoreTy_Array ety dims)"
    using fr_wk_inst[OF fr vtv] unfolding sty .
  have sz': "szok st (CoreTy_Array ety dims)"
    using nk unfolding node_ok_def szok_def asz_def sty by simp
  \<comment> \<open>the cast does not make the array allocatable: the value at the base is typed\<close>
  have vt1: "value_has_type genv v1 (CoreTy_Array (ity st ety) dimsF)"
    using get_value_at_path_type[OF vt b(1) gv1] by simp
  have al: "allocatable_dims dims \<longrightarrow> allocatable_dims dimsF"
  proof (cases v1)
    case (CV_Array al sizes elems)
    from vt1[unfolded CV_Array] have "al = allocatable_dims dimsF" by (rule value_has_type_array_flag)
    with sg[unfolded CV_Array] show ?thesis by (auto split: if_splits)
  qed (use sg in simp_all)
  have W: "base_walk s' fm st ms q0 tyb vb (S1 @ S2) a (pv1 @ [LVPath_ArrayCast dims]) (ity st sty) v"
  proof (rule base_walk_step[OF fr walk_baseD(5)[OF wb] W1[unfolded lt] sg])
    fix ms1 :: "'w MState" and q1
    assume ext: "mext ms ms1" and nm1: "names_ok ms1 s1"
      and ev1: "eval_expr enc ms1 p = Some (MV_Ptr q1)"
      and stb1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 p"
      and va1: "val_at (FM_Foot fm \<union> new_blocks ms ms1) ms1 q1 (ity st (CoreTy_Array ety dimsF)) v1"
    let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
    have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext])
    from step_cast_new[OF fr1 nm1 cp[unfolded lt sty] b(2) b(3) wk' sz' ev1 stb1 Un_upper1 subset_refl
                          foot_new_below[OF fr ext] va1 sg al]
    obtain ms2 q where run2: "runs ctx ms1 S2 ms2 MO_Normal" and ext2: "mext ms1 ms2"
      and nm2: "names_ok ms2 s'"
      and ev2: "eval_expr enc ms2 a = Some (MV_Ptr q)"
      and stb2: "stable (?F \<union> new_blocks ms1 ms2) ms2 a"
      and stp: "step_place (?F \<union> new_blocks ms1 ms2) genv enc (MS_Mem ms2)
                  (ity st (CoreTy_Array ety dimsF)) q1 (LVPath_ArrayCast dims) q"
      and tp': "type_at_path genv (ity st (CoreTy_Array ety dimsF)) [LVPath_ArrayCast dims]
                = Some (ity st (CoreTy_Array ety dims))"
      and newq: "dims_all_fixed dimsF \<longrightarrow> \<not> dims_all_fixed dims \<longrightarrow> ptr_in (new_blocks ms1 ms2) q"
      by blast
    note Feq = new_blocks_foot_Un(1)[OF ext ext2, of fm]
    have vw: "view_step (ity st (CoreTy_Array ety dimsF)) (LVPath_ArrayCast dims) \<longrightarrow> ptr_in (new_blocks ms1 ms2) q"
      using newq by simp
    show "\<exists>ms2 q. runs ctx ms1 S2 ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2)
                 (ity st (CoreTy_Array ety dimsF)) q1 (LVPath_ArrayCast dims) q
            \<and> type_at_path genv (ity st (CoreTy_Array ety dimsF)) [LVPath_ArrayCast dims] = Some (ity st sty)
            \<and> (view_step (ity st (CoreTy_Array ety dimsF)) (LVPath_ArrayCast dims) \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
      by (intro exI conjI) (rule run2 ext2 nm2 ev2 stb2[unfolded Feq] stp[unfolded Feq] tp'[folded sty] vw)+
  qed
  then have W': "base_walk s' fm st ms q0 tyb vb S a (pv1 @ [LVPath_ArrayCast dims])
                   (ity st (ll_type (LL_Cast ll sty))) v" unfolding S by simp
  have pe: "path = pb @ (pv1 @ [LVPath_ArrayCast dims])" unfolding path p1 by simp
  have wb': "walk_base fm st ms (ll_base (LL_Cast ll sty)) r ty0 pb q0 tyb vb" using wb by simp
  have tb': "tyb = ity st (ll_base_ty (LL_Cast ll sty))" using tb by simp
  have ln': "length (pv1 @ [LVPath_ArrayCast dims]) = ll_steps (LL_Cast ll sty)" using ln by simp
  show ?case using pe wb' gvb W' tb' ln' by blast
qed simp_all


section \<open>The claim, as a predicate\<close>

(* The lvalue lv, whose base variable is y: the base variable has the
   representation rep and is at the location loc, whose root is the region
   r of a value v0 of type ty0; the base of the walk is the representation
   rep_base rep, at the path pb of the root; the variable itself is at
   pb @ pv (pv is empty unless the variable is a lazy reference), and the
   lvalue adds the steps lr. The address is reached from the base by
   pv @ lr. When Core resolves the lvalue, it is to a cell whose location
   has the root (r, ty0), at the path pb @ pv @ lr (ref_walk_loc). *)
definition ref_walk :: "CGEnv \<Rightarrow> CGState \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> nat \<Rightarrow> CoreTerm
                        \<Rightarrow> string \<Rightarrow> MStmt list \<Rightarrow> MExpr \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "ref_walk cg s' fm st ms k lv y S a ty v \<longleftrightarrow>
    (\<exists>rep loc r ty0 v0 pb pv lr q0 tyb vb.
       fmlookup (CG_Vars cg) y = Some rep \<and> var_loc st y = Some loc
     \<and> loc_root fm loc = (r, ty0, pb @ pv)
     \<and> val_at (FM_Foot fm) ms (region_ptr r) ty0 v0 \<and> value_has_type genv v0 ty0
     \<and> loc_value st loc = get_value_at_path v0 (pb @ pv)
     \<and> get_value_at_path v0 pb = Inr vb
     \<and> walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb
     \<and> base_walk s' fm st ms q0 tyb vb S a (pv @ lr) (ity st ty) v
     \<and> (\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ lr))
     \<and> ((\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg lv \<longrightarrow> no_alloc_cast genv tyb lr))
     \<and> (\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll))"

lemma ref_walkI:
  assumes "fmlookup (CG_Vars cg) y = Some rep" and "var_loc st y = Some loc"
    and "loc_root fm loc = (r, ty0, pb @ pv)"
    and "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and "value_has_type genv v0 ty0"
    and "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and "get_value_at_path v0 pb = Inr vb"
    and "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
    and "base_walk s' fm st ms q0 tyb vb S a (pv @ lr) (ity st ty) v"
    and "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ lr)"
    and "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg lv \<longrightarrow> no_alloc_cast genv tyb lr)"
    and "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
  shows "ref_walk cg s' fm st ms k lv y S a ty v"
  unfolding ref_walk_def
  apply (rule exI[of _ rep], rule exI[of _ loc], rule exI[of _ r], rule exI[of _ ty0], rule exI[of _ v0])
  apply (rule exI[of _ pb], rule exI[of _ pv], rule exI[of _ lr], rule exI[of _ q0], rule exI[of _ tyb])
  apply (rule exI[of _ vb])
  by (intro conjI) (rule assms)+

lemma ref_walkE:
  assumes "ref_walk cg s' fm st ms k lv y S a ty v"
  obtains rep loc r ty0 v0 pb pv lr q0 tyb vb where
        "fmlookup (CG_Vars cg) y = Some rep" and "var_loc st y = Some loc"
    and "loc_root fm loc = (r, ty0, pb @ pv)"
    and "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and "value_has_type genv v0 ty0"
    and "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and "get_value_at_path v0 pb = Inr vb"
    and "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
    and "base_walk s' fm st ms q0 tyb vb S a (pv @ lr) (ity st ty) v"
    and "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ lr)"
    and "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg lv \<longrightarrow> no_alloc_cast genv tyb lr)"
    and "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
proof -
  from assms[unfolded ref_walk_def] obtain rep loc r ty0 v0 pb pv lr q0 tyb vb where
    a: "fmlookup (CG_Vars cg) y = Some rep" "var_loc st y = Some loc"
       "loc_root fm loc = (r, ty0, pb @ pv)"
       "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" "value_has_type genv v0 ty0"
       "loc_value st loc = get_value_at_path v0 (pb @ pv)"
       "get_value_at_path v0 pb = Inr vb"
       "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
       "base_walk s' fm st ms q0 tyb vb S a (pv @ lr) (ity st ty) v"
       "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ lr)"
       "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg lv \<longrightarrow> no_alloc_cast genv tyb lr)"
       "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
    by (elim exE conjE)
  show thesis by (rule that[OF a])
qed

(* One more step of the lvalue (ref_res_step, SimStmtRefAddr.thy). *)
lemma ref_walk_step:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and R1: "ref_walk cg s1 fm st ms k t y S1 p ty1 v1"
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
                      \<and> (view_step (ity st ty1) pstep \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
    and nac: "\<not> casts_alloc cg lv \<Longrightarrow>
                \<not> casts_alloc cg t
                \<and> (\<forall>dims' ety dims. pstep = LVPath_ArrayCast dims' \<longrightarrow> ity st ty1 = CoreTy_Array ety dims
                       \<longrightarrow> \<not> allocatable_dims dims)"
  shows "ref_walk cg s' fm st ms (Suc k) lv y (S1 @ S2) a ty v"
proof -
  from R1 obtain rep loc r ty0 v0 pb pv lr q0 tyb vb where
    lk: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (r, ty0, pb @ pv)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and lval: "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and wb: "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
    and W1: "base_walk s1 fm st ms q0 tyb vb S1 p (pv @ lr) (ity st ty1) v1"
    and lvc1: "\<forall>w adr path. interp_lvalue d k w st t = Inr (adr, path) \<longrightarrow>
                  (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ lr)"
    and nl1: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg t \<longrightarrow> no_alloc_cast genv tyb lr)"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
    by (rule ref_walkE)
  from W1 have tp1: "type_at_path genv tyb (pv @ lr) = Some (ity st ty1)" by (rule base_walkE)
  have nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg lv \<longrightarrow> no_alloc_cast genv tyb (lr @ [pstep]))"
  proof (intro impI conjI)
    assume nz: "\<forall>ll. rep \<noteq> VR_Lazy ll"
    with nl1 show pv: "pv = []" by blast
    assume nc: "\<not> casts_alloc cg lv"
    note N = nac[OF nc]
    from nl1 nz N have n1: "no_alloc_cast genv tyb lr" by blast
    show "no_alloc_cast genv tyb (lr @ [pstep])"
      unfolding no_alloc_cast_snoc using n1 N tp1[unfolded pv] by auto
  qed
  have W: "base_walk s' fm st ms q0 tyb vb (S1 @ S2) a ((pv @ lr) @ [pstep]) (ity st ty) v"
    by (rule base_walk_step[OF fr walk_baseD(5)[OF wb] W1 sg]) (rule step; assumption)
  have lvc: "\<forall>w adr path. interp_lvalue d (Suc k) w st lv = Inr (adr, path) \<longrightarrow>
               (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ lr @ [pstep])"
  proof (intro allI impI)
    fix w adr path assume lv: "interp_lvalue d (Suc k) w st lv = Inr (adr, path)"
    from lvp[OF lv] obtain path1 where lv1: "interp_lvalue d k w st t = Inr (adr, path1)"
      and path: "path = path1 @ [pstep]" by blast
    from lvc1[rule_format, OF lv1] obtain p0 where "var_loc st y = Some (CL_Cell adr p0)"
      and "path1 = p0 @ lr" by blast
    then show "\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ lr @ [pstep]"
      unfolding path by simp
  qed
  show ?thesis by (rule ref_walkI[OF lk vl root va vt lval gvb wb W[unfolded append_assoc] lvc nl lzt])
qed


section \<open>The cases\<close>

(* A variable: its address through its representation. For a lazy reference
   it is the walk of its tree. *)
lemma ref_walk_Var:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and low: "lower_addr cg (CoreTm_Var x) s = Inr ((S, a), s')"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var x) = Some ty"
    and ev: "interp_term d k st (CoreTm_Var x) = Inr v"
  shows "ref_walk cg s' fm st ms k (CoreTm_Var x) x S a ty v"
proof -
  from low obtain rep where lk: "fmlookup (CG_Vars cg) x = Some rep"
    and ad: "addr_rep cg rep s = Inr ((S, a), s')"
    by (auto simp: lower_addr.simps lookup_var_Inr elim!: cg_bind_InrE)
  from ev obtain k' where fuel: "k = Suc k'" by (cases k) simp_all
  from ev[unfolded fuel interp_term_Var_loc] obtain loc where vl: "var_loc st x = Some loc"
    and lv: "loc_value st loc = Inr v" by (auto split: option.splits)
  from frame_rel_var[OF fr lk var_typed[OF ty]] obtain loc' r ty0 path v0' where
    vl': "var_loc st x = Some loc'" and root': "loc_root fm loc' = (r, ty0, path)"
    and ra: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, path)"
    and va': "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0'"
    and lval': "loc_value st loc' = get_value_at_path v0' path"
    and tp: "type_at_path genv ty0 path = Some (ity st ty)"
    and rk: "rep_kind_ok ty rep"
    by blast
  from vl vl' have loc: "loc' = loc" by simp
  note root = root'[unfolded loc]
  from var_root_typed[OF fr vl root] obtain v0 where va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0"
    and lval: "loc_value st loc = get_value_at_path v0 path" and vt: "value_has_type genv v0 ty0"
    by blast
  have gv: "get_value_at_path v0 path = Inr v" using lv lval by simp
  have lvc: "\<forall>w adr path'. interp_lvalue d k w st (CoreTm_Var x) = Inr (adr, path') \<longrightarrow>
               (\<exists>p0. var_loc st x = Some (CL_Cell adr p0) \<and> path' = p0 @ [])"
  proof (intro allI impI)
    fix w adr path' assume "interp_lvalue d k w st (CoreTm_Var x) = Inr (adr, path')"
    from frame_rel_lvalue_Var(1)[OF fr this]
    show "\<exists>p0. var_loc st x = Some (CL_Cell adr p0) \<and> path' = p0 @ []" by simp
  qed
  show ?thesis
  proof (cases "\<exists>ll. rep = VR_Lazy ll")
    case True
    then obtain ll where rep: "rep = VR_Lazy ll" by blast
    from ad have la: "lazy_addr cg ll s = Inr ((S, a), s')" unfolding rep addr_rep_def by simp
    from ra have at: "ll_at fm (IS_TyArgs st) ms ll (r, ty0, path)" unfolding rep by simp
    from rk have lt: "ll_type ll = ty" unfolding rep by simp
    from lazy_walk(2)[OF fr va vt ll_at_wf[OF at] la nm at gv] obtain pb pv q0 tyb vb where
      path: "path = pb @ pv" and wb: "walk_base fm st ms (ll_base ll) r ty0 pb q0 tyb vb"
      and gvb: "get_value_at_path v0 pb = Inr vb"
      and W: "base_walk s' fm st ms q0 tyb vb S a pv (ity st (ll_type ll)) v"
      and tb: "tyb = ity st (ll_base_ty ll)" and ln: "length pv = ll_steps ll"
      by blast
    have lzt: "\<forall>ll'. rep = VR_Lazy ll' \<longrightarrow> tyb = ity st (ll_base_ty ll') \<and> length pv = ll_steps ll'" using rep tb ln by simp
    have wb': "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb" unfolding rep using wb by simp
    have W': "base_walk s' fm st ms q0 tyb vb S a (pv @ []) (ity st ty) v" using W unfolding lt by simp
    have nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow>
                pv = [] \<and> (\<not> casts_alloc cg (CoreTm_Var x) \<longrightarrow> no_alloc_cast genv tyb [])"
      using rep by simp
    show ?thesis
      by (rule ref_walkI[OF lk vl root[unfolded path] va vt lval[unfolded path] gvb wb' W' lvc nl lzt])
  next
    case False
    then have nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll" by blast
    then obtain a0 where ra0: "rep_addr rep = Some a0" by (cases rep) auto
    from ad nlz ra0 have S: "S = []" and a: "a = a0" and s': "s' = s"
      unfolding addr_rep_def by (cases rep; simp add: cg_return_def)+
    from va have rF: "fst r \<in> FM_Foot fm" unfolding val_at_def region_ptr_def by simp
    from rep_at_addr[OF ra ra0 rF] obtain q where evq: "eval_expr enc ms a0 = Some (MV_Ptr q)"
      and stb: "stable (FM_Foot fm) ms a0"
      and pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms) ty0 (region_ptr r) path q"
      by blast
    from place_of_val_at[OF va pl gv] obtain tyx where tx: "type_at_path genv ty0 path = Some tyx"
      and vx: "val_at (FM_Foot fm) ms q tyx v" by blast
    from tx tp have "tyx = ity st ty" by simp
    with vx have vq: "val_at (FM_Foot fm) ms q (ity st ty) v" by simp
    have wb: "walk_base fm st ms (rep_base rep) r ty0 path q (ity st ty) v"
      unfolding walk_base_def rep_base_not_lazy[OF nlz] using ra0 evq stb ra pl tp vq by auto
    have nb: "new_blocks ms ms = {}" by (simp add: new_blocks_def)
    have W: "base_walk s' fm st ms q (ity st ty) v S a ([] @ []) (ity st ty) v"
    proof (rule base_walkI[where ms' = ms and q = q])
      show "runs ctx ms S ms MO_Normal" unfolding S by simp
      show "mext ms ms" by simp
      show "names_ok ms s'" unfolding s' by (rule nm)
      show "eval_expr enc ms a = Some (MV_Ptr q)" unfolding a by (rule evq)
      show "stable (FM_Foot fm \<union> new_blocks ms ms) ms a" unfolding a nb using stb by simp
      show "get_value_at_path v ([] @ []) = Inr v" by simp
      show "type_at_path genv (ity st ty) ([] @ []) = Some (ity st ty)" by simp
      show "place_ofT (new_blocks ms ms) (FM_Foot fm \<union> new_blocks ms ms) genv enc (MS_Mem ms) (ity st ty) q
              ([] @ []) q" by simp
    qed
    have root0: "loc_root fm loc = (r, ty0, path @ [])" using root by simp
    have lval0: "loc_value st loc = get_value_at_path v0 (path @ [])" using lval by simp
    have nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow>
                ([] :: LValuePath list) = [] \<and> (\<not> casts_alloc cg (CoreTm_Var x) \<longrightarrow> no_alloc_cast genv (ity st ty) [])"
      by simp
    have lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> ity st ty = ity st (ll_base_ty ll) \<and> length ([] :: LValuePath list) = ll_steps ll"
      using nlz by simp
    show ?thesis by (rule ref_walkI[OF lk vl root0 va vt lval0 gv wb W lvc nl lzt])
  qed
qed

lemma ref_walk_RecordProj:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_walk cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_RecordProj t f) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_RecordProj t f) = Some ty"
    and sz: "term_szok cg st (CoreTm_RecordProj t f)"
    and ev: "interp_term d (Suc k) st (CoreTm_RecordProj t f) = Inr v"
  shows "ref_walk cg s' fm st ms (Suc k) (CoreTm_RecordProj t f) y S a ty v"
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
  have "ref_walk cg s' fm st ms (Suc k) (CoreTm_RecordProj t f) y (S @ []) a ty v"
  proof (rule ref_walk_step[OF fr R1 sg])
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
    have run0: "runs ctx ms1 [] ms1 MO_Normal" by simp
    have ext0: "mext ms1 ms1" by simp
    have nv: "view_step ?T1 (LVPath_RecordProj f) \<longrightarrow> ptr_in (new_blocks ms1 ms1) q" by simp
    show "\<exists>ms2 q. runs ctx ms1 [] ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) ?T1 q1 (LVPath_RecordProj f) q
            \<and> type_at_path genv ?T1 [LVPath_RecordProj f] = Some (ity st ty)
            \<and> (view_step ?T1 (LVPath_RecordProj f) \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
      by (intro exI conjI) (rule run0 ext0 nm1 eva stb' stp tp nv)+
  qed simp
  then show ?thesis by simp
qed

lemma ref_walk_VariantProj:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_walk cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_VariantProj t c) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_VariantProj t c) = Some ty"
    and sz: "term_szok cg st (CoreTm_VariantProj t c)"
    and ev: "interp_term d (Suc k) st (CoreTm_VariantProj t c) = Inr v"
  shows "ref_walk cg s' fm st ms (Suc k) (CoreTm_VariantProj t c) y S a ty v"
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
  have "ref_walk cg s' fm st ms (Suc k) (CoreTm_VariantProj t c) y (S @ []) a ty v"
  proof (rule ref_walk_step[OF fr R1 sg])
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
    have run0: "runs ctx ms1 [] ms1 MO_Normal" by simp
    have ext0: "mext ms1 ms1" by simp
    have nv: "view_step ?T1 (LVPath_VariantProj c) \<longrightarrow> ptr_in (new_blocks ms1 ms1) q" by simp
    show "\<exists>ms2 q. runs ctx ms1 [] ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) ?T1 q1 (LVPath_VariantProj c) q
            \<and> type_at_path genv ?T1 [LVPath_VariantProj c] = Some (ity st ty)
            \<and> (view_step ?T1 (LVPath_VariantProj c) \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
      by (intro exI conjI) (rule run0 ext0 nm1 eva stb' stp tp nv)+
  qed simp
  then show ?thesis by simp
qed

lemma ref_walk_ArrayProj:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and TS: "terms_sim k idxs"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_walk cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_ArrayProj t idxs) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_ArrayProj t idxs) = Some ty"
    and sz: "term_szok cg st (CoreTm_ArrayProj t idxs)"
    and ev: "interp_term d (Suc k) st (CoreTm_ArrayProj t idxs) = Inr v"
  shows "ref_walk cg s' fm st ms (Suc k) (CoreTm_ArrayProj t idxs) y S a ty v"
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
  show ?thesis unfolding S
  proof (rule ref_walk_step[OF fr R1 sg])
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
    have nv: "view_step (ity st ?A) (LVPath_ArrayProj idx) \<longrightarrow> ptr_in (new_blocks ms1 ms2) q" by simp
    show "\<exists>ms2 q. runs ctx ms1 (concat (map fst rs)) ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st ?A) q1 (LVPath_ArrayProj idx) q
            \<and> type_at_path genv (ity st ?A) [LVPath_ArrayProj idx] = Some (ity st ty)
            \<and> (view_step (ity st ?A) (LVPath_ArrayProj idx) \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
      by (intro exI conjI) (rule run2 ext2 nm2 eva stb' stp tp nv)+
  qed simp
qed

lemma ref_walk_Cast:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and IH: "\<And>s S a s' ty v. lower_addr cg t s = Inr ((S, a), s') \<Longrightarrow> names_ok ms s
               \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost t = Some ty \<Longrightarrow> term_szok cg st t
               \<Longrightarrow> interp_term d k st t = Inr v \<Longrightarrow> ref_walk cg s' fm st ms k t y S a ty v"
    and low: "lower_addr cg (CoreTm_Cast cty t) s = Inr ((S, a), s')" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Cast cty t) = Some ty'"
    and sz: "term_szok cg st (CoreTm_Cast cty t)"
    and ev: "interp_term d (Suc k) st (CoreTm_Cast cty t) = Inr v"
    and arr: "is_array_type cty"
  shows "ref_walk cg s' fm st ms (Suc k) (CoreTm_Cast cty t) y S a ty' v"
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
  show ?thesis unfolding S tyeq c
  proof (rule ref_walk_step[OF fr R1 sg])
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
    have vw: "view_step (ity st ?T1) ?stp \<longrightarrow> ptr_in (new_blocks ms1 ms2) q" using newq by simp
    show "\<exists>ms2 q. runs ctx ms1 S2 ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
            \<and> eval_expr enc ms2 a = Some (MV_Ptr q)
            \<and> stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 a
            \<and> step_place (FM_Foot fm \<union> new_blocks ms ms2) genv enc (MS_Mem ms2) (ity st ?T1) q1 ?stp q
            \<and> type_at_path genv (ity st ?T1) [?stp] = Some (ity st ?T2)
            \<and> (view_step (ity st ?T1) ?stp \<longrightarrow> ptr_in (new_blocks ms1 ms2) q)"
      by (intro exI conjI) (rule run2 ext2 nm2 eva stb' stp tp vw)+
  next
    assume nc: "\<not> casts_alloc cg (CoreTm_Cast (CoreTy_Array ety dims') t)"
    have nha: "\<not> has_alloc_dim ?T1" using nc ty1' by simp
    have na: "\<not> allocatable_dims dims" by (rule no_alloc_dim[OF nha])
    show "\<not> casts_alloc cg t
          \<and> (\<forall>dims'a ety' dims0. ?stp = LVPath_ArrayCast dims'a \<longrightarrow> ity st ?T1 = CoreTy_Array ety' dims0
                 \<longrightarrow> \<not> allocatable_dims dims0)"
      using nc na by simp
  qed
qed


section \<open>The address of an lvalue\<close>

lemma ref_walk_res:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
  shows "\<forall>j \<le> k. \<forall>tms. terms_sim j tms \<Longrightarrow> lower_addr cg lv s = Inr ((S, a), s')
         \<Longrightarrow> names_ok ms s \<Longrightarrow> core_term_type (CG_TyEnv cg) NotGhost lv = Some ty
         \<Longrightarrow> term_szok cg st lv \<Longrightarrow> interp_term d k st lv = Inr v
         \<Longrightarrow> lvalue_base_name lv = Some y
         \<Longrightarrow> ref_walk cg s' fm st ms k lv y S a ty v"
proof (induction k arbitrary: lv s S a s' ty v)
  case 0
  then show ?case by simp
next
  case (Suc k)
  note TS = Suc.prems(1) and low = Suc.prems(2) and nm = Suc.prems(3) and ty = Suc.prems(4)
    and sz = Suc.prems(5) and ev = Suc.prems(6) and base = Suc.prems(7)
  have TS': "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" using TS by simp
  have TSk: "terms_sim k tms" for tms using TS by simp
  show ?case
  proof (cases lv)
    case (CoreTm_Var x)
    with base have y: "y = x" by simp
    show ?thesis unfolding CoreTm_Var y
      by (rule ref_walk_Var[OF fr nm low[unfolded CoreTm_Var] ty[unfolded CoreTm_Var] ev[unfolded CoreTm_Var]])
  next
    case (CoreTm_RecordProj t f)
    have b1: "lvalue_base_name t = Some y" using base unfolding CoreTm_RecordProj by simp
    show ?thesis unfolding CoreTm_RecordProj
    proof (rule ref_walk_RecordProj[OF fr _ low[unfolded CoreTm_RecordProj] nm ty[unfolded CoreTm_RecordProj]
                                       sz[unfolded CoreTm_RecordProj] ev[unfolded CoreTm_RecordProj]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_walk cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1])
    qed
  next
    case (CoreTm_VariantProj t c)
    have b1: "lvalue_base_name t = Some y" using base unfolding CoreTm_VariantProj by simp
    show ?thesis unfolding CoreTm_VariantProj
    proof (rule ref_walk_VariantProj[OF fr _ low[unfolded CoreTm_VariantProj] nm ty[unfolded CoreTm_VariantProj]
                                        sz[unfolded CoreTm_VariantProj] ev[unfolded CoreTm_VariantProj]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_walk cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1])
    qed
  next
    case (CoreTm_ArrayProj t idxs)
    have b1: "lvalue_base_name t = Some y" using base unfolding CoreTm_ArrayProj by simp
    show ?thesis unfolding CoreTm_ArrayProj
    proof (rule ref_walk_ArrayProj[OF fr TSk _ low[unfolded CoreTm_ArrayProj] nm ty[unfolded CoreTm_ArrayProj]
                                      sz[unfolded CoreTm_ArrayProj] ev[unfolded CoreTm_ArrayProj]])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_walk cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1])
    qed
  next
    case (CoreTm_Cast cty t)
    have arr: "is_array_type cty" using base unfolding CoreTm_Cast by (simp split: if_splits)
    have b1: "lvalue_base_name t = Some y" using base arr unfolding CoreTm_Cast by simp
    show ?thesis unfolding CoreTm_Cast
    proof (rule ref_walk_Cast[OF fr _ low[unfolded CoreTm_Cast] nm ty[unfolded CoreTm_Cast]
                                 sz[unfolded CoreTm_Cast] ev[unfolded CoreTm_Cast] arr])
      fix s S a s' ty v
      assume "lower_addr cg t s = Inr ((S, a), s')" and "names_ok ms s"
        and "core_term_type (CG_TyEnv cg) NotGhost t = Some ty" and "term_szok cg st t"
        and "interp_term d k st t = Inr v"
      then show "ref_walk cg s' fm st ms k t y S a ty v" by (rule Suc.IH[OF TS' _ _ _ _ _ b1])
    qed
  qed (use base in simp_all)
qed

(* The statement, for every lvalue. The location that Core resolves the
   lvalue to (in either mode; an lvalue whose base is a global does not
   resolve) has the root of the base variable, at the base's path followed
   by the path of the walk. *)
theorem lvalue_walk:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes TS0: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
    and low: "lower_addr cg lv s = Inr ((S, a), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost lv = Some ty" and sz: "term_szok cg st lv"
    and ev: "interp_term d k st lv = Inr v"
    and base: "lvalue_base_name lv = Some y"
  shows "\<exists>ms' q rep loc r ty0 v0 pb pv rest q0 tyb vb.
      runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
      \<and> eval_expr enc ms' a = Some (MV_Ptr q) \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
      \<and> fmlookup (CG_Vars cg) y = Some rep \<and> var_loc st y = Some loc
      \<and> loc_root fm loc = (r, ty0, pb @ pv)
      \<and> val_at (FM_Foot fm) ms (region_ptr r) ty0 v0 \<and> value_has_type genv v0 ty0
      \<and> loc_value st loc = get_value_at_path v0 (pb @ pv)
      \<and> get_value_at_path v0 pb = Inr vb
      \<and> walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb
      \<and> get_value_at_path vb rest = Inr v \<and> type_at_path genv tyb rest = Some (ity st ty)
      \<and> place_ofT (new_blocks ms ms') (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') tyb q0 rest q
      \<and> (\<exists>lr. rest = pv @ lr)
      \<and> (\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
            cell_loc fm adr path = (r, ty0, pb @ rest))
      \<and> ((\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg lv \<longrightarrow> no_alloc_cast genv tyb rest))
      \<and> (\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll)"
proof -
  from ref_walk_res[OF fr TS0 low nm ty sz ev base] obtain rep loc r ty0 v0 pb pv lr q0 tyb vb where
    lk: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (r, ty0, pb @ pv)"
    and va: "val_at (FM_Foot fm) ms (region_ptr r) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and lval: "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and wb: "walk_base fm st ms (rep_base rep) r ty0 pb q0 tyb vb"
    and W: "base_walk s' fm st ms q0 tyb vb S a (pv @ lr) (ity st ty) v"
    and lvc: "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
                (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ lr)"
    and nl0: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg lv \<longrightarrow> no_alloc_cast genv tyb lr)"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
    by (rule ref_walkE)
  have nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg lv \<longrightarrow> no_alloc_cast genv tyb (pv @ lr))"
    using nl0 by auto
  from W obtain ms' q where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and eva: "eval_expr enc ms' a = Some (MV_Ptr q)" and stb: "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and gv: "get_value_at_path vb (pv @ lr) = Inr v"
    and tp: "type_at_path genv tyb (pv @ lr) = Some (ity st ty)"
    and pl: "place_ofT (new_blocks ms ms') (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms') tyb q0 (pv @ lr) q"
    by (rule base_walkE)
  have cl: "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
              cell_loc fm adr path = (r, ty0, pb @ pv @ lr)"
  proof (intro allI impI)
    fix w adr path assume "interp_lvalue d k w st lv = Inr (adr, path)"
    from lvc[rule_format, OF this] obtain p0 where vl0: "var_loc st y = Some (CL_Cell adr p0)"
      and path: "path = p0 @ lr" by blast
    from vl vl0 have "loc = CL_Cell adr p0" by simp
    with root have "cell_loc fm adr p0 = (r, ty0, pb @ pv)" by simp
    from cell_loc_append[OF this, of lr] show "cell_loc fm adr path = (r, ty0, pb @ pv @ lr)"
      unfolding path by simp
  qed
  have lr: "\<exists>lr'. pv @ lr = pv @ lr'" by blast
  show ?thesis
    apply (rule exI[of _ ms'], rule exI[of _ q], rule exI[of _ rep], rule exI[of _ loc], rule exI[of _ r])
    apply (rule exI[of _ ty0], rule exI[of _ v0], rule exI[of _ pb], rule exI[of _ pv], rule exI[of _ "pv @ lr"])
    apply (rule exI[of _ q0], rule exI[of _ tyb], rule exI[of _ vb])
    by (intro conjI) (rule run ext nm' eva stb lk vl root va vt lval gvb wb gv tp pl lr cl nl lzt)+
qed

end

end
