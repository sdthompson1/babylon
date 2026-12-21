theory SimStmtRef
  imports SimStmtAssign SimStmtDecl SimStmtRefAddr SimStmtRefFreeze SimStmtBindRef SimRefApart
begin

(* ========================================================================== *)
(* The simulation of statements: the declaration of a ref                     *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* `ref x = lv`. There are two things that Core can do and two that the
   generated code can do, and they are chosen independently.

   Core looks at the base variable y of lv. If y can be written (a local
   that is not const, or a reference), x is bound to the address and the
   path that lv resolves to (bind_ref): no cell is made. If y is read-only
   (a const local, or a global), x is bound to a new const cell that holds
   a copy of the value of lv (bind_const_local).

   The generator looks at the shape of lv. If the place of lv can move
   while x is live (needs_lazy: it indexes an array with an allocatable
   dimension, or its base is itself lazy), x is a lazy reference: the
   indices are evaluated into fresh variables and the address is computed
   at every use (freeze_lvalue, VR_Lazy). Otherwise the address is computed
   once and kept in a pointer variable (lower_addr, VR_Ptr).

   In all four combinations the representation of x denotes the location
   of lv: the root of the location of y, with the path of y followed by
   what lv spells after y. This is what ref_addr and ref_freeze give, in
   every state that the frame clause allows (the package ref_pkg below).
   For a writable base that location is the one Core binds x to
   (frame_bind_ref); for a read-only base the new cell is recorded in the
   frame map as an alias of it (frame_bind_alias). *)


section \<open>Helpers\<close>

(* The test that the type checker makes on the lvalue and the test that the
   interpreter makes on the state agree. *)
lemma ref_base_writable:
  fixes st :: "'w InterpState"
  assumes sme: "state_matches_env st env T" and lv: "is_lvalue tm" and base: "lvalue_base_name tm = Some y"
  shows "is_writable_lvalue env tm
         \<longleftrightarrow> y |\<notin>| IS_ConstLocals st
             \<and> (fmlookup (IS_Locals st) y \<noteq> None \<or> fmlookup (IS_Refs st) y \<noteq> None)"
proof -
  from lv base have wl_iff: "is_writable_lvalue env tm = tyenv_var_writable env y"
    by (induction tm) (auto simp: is_lvalue_def split: if_splits)
  from sme have cn: "IS_ConstLocals st = TE_ConstLocals env"
    unfolding state_matches_env_def const_locals_match_def by simp
  show ?thesis
  proof
    assume "is_writable_lvalue env tm"
    with wl_iff have inl: "fmlookup (TE_LocalVars env) y \<noteq> None" and nc: "y |\<notin>| TE_ConstLocals env"
      unfolding tyenv_var_writable_def by simp_all
    from sme inl nc have "fmlookup (IS_Locals st) y \<noteq> None \<or> fmlookup (IS_Refs st) y \<noteq> None"
      unfolding state_matches_env_def
      using local_vars_exist_in_state_implies_non_consts_in_locals_or_refs
        non_consts_in_locals_or_refs_def by blast
    with nc cn show "y |\<notin>| IS_ConstLocals st
                     \<and> (fmlookup (IS_Locals st) y \<noteq> None \<or> fmlookup (IS_Refs st) y \<noteq> None)"
      by simp
  next
    assume h: "y |\<notin>| IS_ConstLocals st
               \<and> (fmlookup (IS_Locals st) y \<noteq> None \<or> fmlookup (IS_Refs st) y \<noteq> None)"
    have inl: "fmlookup (TE_LocalVars env) y \<noteq> None"
    proof (rule ccontr)
      assume "\<not> fmlookup (TE_LocalVars env) y \<noteq> None"
      then have "fmlookup (TE_LocalVars env) y = None" by simp
      with sme have "fmlookup (IS_Locals st) y = None \<and> fmlookup (IS_Refs st) y = None"
        unfolding state_matches_env_def no_extra_local_vars_def by blast
      with h show False by simp
    qed
    from h cn have "y |\<notin>| TE_ConstLocals env" by auto
    with inl have "tyenv_var_writable env y" unfolding tyenv_var_writable_def by simp
    with wl_iff show "is_writable_lvalue env tm" by simp
  qed
qed

(* The place of a path that is two paths one after the other. *)
lemma place_of_append:
  assumes "place_of G env enc mem ty q0 p1 q1" and "type_at_path env ty p1 = Some ty1"
    and "place_of G env enc mem ty1 q1 p2 q"
  shows "place_of G env enc mem ty q0 (p1 @ p2) q"
  using assms
proof (induction p1 arbitrary: ty q0)
  case Nil
  then show ?case by simp
next
  case (Cons s p1)
  from Cons.prems(1) obtain qa tya where stp: "step_place G env enc mem ty q0 s qa"
    and t1: "type_at_path env ty [s] = Some tya" and po: "place_of G env enc mem tya qa p1 q1"
    by auto
  from Cons.prems(2) have t2: "type_at_path env tya p1 = Some ty1"
    unfolding type_at_path_Cons1_Some[OF t1] .
  from Cons.IH[OF po t2 Cons.prems(3)] have "place_of G env enc mem tya qa (p1 @ p2) q" .
  with stp t1 show ?case by auto
qed


context codegen_sim
begin

(* The pointer q0 of a base variable that has an address, in a state ms3
   that the frame clause allows: it is anchored there, and it is still a
   place of the variable's location. *)
lemma ref_base_anchored:
  fixes st :: "'w InterpState" and ms ms3 :: "'w MState"
  assumes lk: "fmlookup (CG_Vars cg) y = Some rep" and ra: "rep_addr rep = Some a0"
    and ev0: "eval_expr enc ms a0 = Some (MV_Ptr q0)"
    and vl: "var_loc st y = Some loc" and root: "loc_root fm loc = (r, ty0, p0)"
    and tp0: "type_at_path genv ty0 p0 = Some tyb"
    and rat: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, p0)"
    and rat3: "rep_at fm (IS_TyArgs st) ms3 rep (r, ty0, p0)"
    and pr: "ptrs_rel cg fm st ms ms3"
  shows "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms3) tyb q0"
    and "place_of (FM_Foot fm) genv enc (MS_Mem ms3) ty0 (region_ptr r) p0 q0"
proof -
  have "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms3) tyb q0
        \<and> place_of (FM_Foot fm) genv enc (MS_Mem ms3) ty0 (region_ptr r) p0 q0"
  proof (cases rep)
    case (VR_Ptr n)
    from ra have a0: "a0 = ME_Var n" unfolding VR_Ptr by simp
    from pr_ptr[OF pr lk[unfolded VR_Ptr] vl root tp0] obtain q where
      v0: "var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)"
      and v3: "var_holds (FM_Foot fm) ms3 n CTy_CharPtr (MV_Ptr q)"
      and an: "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms3) tyb q" by blast
    from var_holds_eval(1)[OF v0] ev0 have q: "q = q0" unfolding a0 by simp
    from rat3[unfolded VR_Ptr] obtain q3 where
      v3': "var_holds (FM_Foot fm) ms3 n CTy_CharPtr (MV_Ptr q3)"
      and pl: "place_of (FM_Foot fm) genv enc (MS_Mem ms3) ty0 (region_ptr r) p0 q3" by auto
    from var_holds_fun[OF v3 v3'] have "q3 = q" by simp
    with an pl q show ?thesis by simp
  next
    case (VR_Buf n)
    from rat[unfolded VR_Buf] obtain b where p0: "p0 = []"
      and lkb: "MiniCSemantics.lookup_var ms n = Some (MVar_Buf b)" and r: "r = (b, 0)" by auto
    from ra have a0: "a0 = ME_AddrOf n" unfolding VR_Buf by simp
    from ev0 lkb have q0: "q0 = region_ptr r" unfolding a0 r region_ptr_def by simp
    from tp0 p0 have tb: "tyb = ty0" by simp
    have np: "\<And>k. rep \<noteq> VR_Ptr k" unfolding VR_Buf by simp
    have an: "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms3) ty0 (region_ptr r)"
      by (rule pr_buf[OF pr lk ra np vl root])
    show ?thesis unfolding q0 tb p0 using an by simp
  next
    case (VR_Scalar n c)
    from rat[unfolded VR_Scalar] obtain b where p0: "p0 = []"
      and lkb: "MiniCSemantics.lookup_var ms n = Some (MVar_Scalar c b)" and r: "r = (b, 0)" by auto
    from ra have a0: "a0 = ME_AddrOf n" unfolding VR_Scalar by simp
    from ev0 lkb have q0: "q0 = region_ptr r" unfolding a0 r region_ptr_def by simp
    from tp0 p0 have tb: "tyb = ty0" by simp
    have np: "\<And>k. rep \<noteq> VR_Ptr k" unfolding VR_Scalar by simp
    have an: "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms3) ty0 (region_ptr r)"
      by (rule pr_buf[OF pr lk ra np vl root])
    show ?thesis unfolding q0 tb p0 using an by simp
  next
    case (VR_Lazy ll)
    with ra show ?thesis by simp
  qed
  then show "anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms3) tyb q0"
    and "place_of (FM_Foot fm) genv enc (MS_Mem ms3) ty0 (region_ptr r) p0 q0" by simp_all
qed


section \<open>What the statements of the declaration establish\<close>

(* After the statements (the state ms'), the representation rep that the
   generator chose for x denotes the location of the lvalue: the root (r,
   ty0, p0) of the location of the base variable y, with the path `rest`
   that lv spells after y; the value there is the value v of lv, at the
   type of lv; an address and a path that interp_lvalue resolves lv to are
   the cell of y and its path followed by `rest`. And the representation
   denotes that location in every state ms3 that has the variables of ms',
   agrees with it on the blocks that the statements allocated, and in
   which the auxiliary part of the relation holds for the old environment
   (which is every state that the frame clause allows, bref_later); a
   pointer variable holds the same pointer there, anchored. The last two
   conjuncts are what the clause ptrs_apart of the invariant asks of the
   new variable: the pointer variable at the root of the tree of a lazy
   reference is that of y, and the pointer of a reference that is not lazy
   is apart from the write set (SimRefApart.thy). *)
definition ref_pkg :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> nat \<Rightarrow> CoreTerm
                        \<Rightarrow> string \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> VarRep \<Rightarrow> bool" where
  "ref_pkg cg fm st ms ms' k lv y ty v rep \<longleftrightarrow>
     (\<exists>loc r ty0 p0 v0 rest.
        var_loc st y = Some loc \<and> loc_root fm loc = (r, ty0, p0)
        \<and> loc_value st loc = Inr v0 \<and> get_value_at_path v0 rest = Inr v
        \<and> type_at_path genv ty0 (p0 @ rest) = Some (ity st ty)
        \<and> (\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
              (\<exists>p1. var_loc st y = Some (CL_Cell adr p1) \<and> path = p1 @ rest))
        \<and> (\<forall>(fm' :: FrameMap) (ms3 :: 'w MState).
              FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms' \<longrightarrow> vars_le ms' ms3 \<longrightarrow>
              mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3) \<longrightarrow> aux_rel cg fm st ms ms3 \<longrightarrow>
              rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0 @ rest)
              \<and> (\<forall>n. rep = VR_Ptr n \<longrightarrow>
                   (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                      \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                      \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) (ity st ty) q)))
        \<and> (\<forall>ll n. rep = VR_Lazy ll \<longrightarrow> ll_base ll = VR_Ptr n \<longrightarrow> lazy_base_of cg fm st y ll n)
        \<and> (\<forall>n q. rep = VR_Ptr n \<longrightarrow>
              var_holds (FM_Foot fm \<union> new_blocks ms ms') ms' n CTy_CharPtr (MV_Ptr q) \<longrightarrow>
              ptr_apart (FM_Foot fm \<union> new_blocks ms ms') (frame_R fm st ms) (frame_X fm st ms) ms'
                        (ro_loc fm loc) (ity st ty) q))"

(* The value of a variable, from an evaluation at some fuel. *)
lemma var_value_loc:
  fixes st :: "'w InterpState"
  assumes "interp_term d j st (CoreTm_Var y) = Inr v0" and "var_loc st y = Some loc"
  shows "loc_value st loc = Inr v0"
proof (cases j)
  case 0
  with assms(1) show ?thesis by simp
next
  case (Suc j')
  from assms(1)[unfolded Suc interp_term_Var_loc] assms(2) show ?thesis by simp
qed

(* A lazy reference. *)
lemma ref_pkg_lazy:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
    and low: "freeze_lvalue cg lv s = Inr ((S, ll), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost lv = Some ty" and sz: "term_szok cg st lv"
    and ev: "interp_term d k st lv = Inr v"
    and base: "lvalue_base_name lv = Some y"
  shows "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s' \<and> ll_type ll = ty
              \<and> ref_pkg cg fm st ms ms' k lv y ty v (VR_Lazy ll)"
proof -
  from ref_freeze[OF TS low fr nm ty sz ev base] obtain ms' rep loc r ty0 p0 sty0 v0 rest j where
    run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (r, ty0, p0)"
    and tyy: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and evy: "interp_term d j st (CoreTm_Var y) = Inr v0"
    and gv: "get_value_at_path v0 rest = Inr v"
    and tp: "type_at_path genv ty0 (p0 @ rest) = Some (ity st ty)"
    and lt: "ll_type ll = ty"
    and lvc: "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
                (\<exists>p1. var_loc st y = Some (CL_Cell adr p1) \<and> path = p1 @ rest)"
    and all: "\<forall>(fm' :: FrameMap) (ms3 :: 'w MState). FM_Foot fm \<union> new_blocks ms ms' \<subseteq> FM_Foot fm' \<longrightarrow> vars_le ms' ms3 \<longrightarrow>
                mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3) \<longrightarrow>
                rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0) \<longrightarrow>
                ll_at fm' (IS_TyArgs st) ms3 ll (r, ty0, p0 @ rest)"
    by (elim exE conjE)
  have lv0: "loc_value st loc = Inr v0" by (rule var_value_loc[OF evy vl])
  have stab: "\<forall>(fm' :: FrameMap) (ms3 :: 'w MState).
              FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms' \<longrightarrow> vars_le ms' ms3 \<longrightarrow>
              mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3) \<longrightarrow> aux_rel cg fm st ms ms3 \<longrightarrow>
              rep_at fm' (IS_TyArgs st) ms3 (VR_Lazy ll) (r, ty0, p0 @ rest)
              \<and> (\<forall>n. VR_Lazy ll = VR_Ptr n \<longrightarrow>
                   (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                      \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                      \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) (ity st ty) q))"
  proof (intro allI impI)
    fix fm' :: FrameMap and ms3 :: "'w MState"
    assume F': "FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms'" and vle: "vars_le ms' ms3"
      and ag: "mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)" and ar: "aux_rel cg fm st ms ms3"
    from ar_vars[OF ar, unfolded vars_rel_def, rule_format, OF lk, THEN conjunct1] vl root
    have ra3: "rep_at fm (IS_TyArgs st) ms3 rep (r, ty0, p0)" by auto
    have Fsub: "FM_Foot fm \<subseteq> FM_Foot fm'" unfolding F' by simp
    from rep_at_foot_mono[OF Fsub, THEN conjunct1, rule_format, OF ra3]
    have ra3': "rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0)" .
    have sub: "FM_Foot fm \<union> new_blocks ms ms' \<subseteq> FM_Foot fm'" unfolding F' by simp
    from all[rule_format, OF sub vle ag ra3'] have "ll_at fm' (IS_TyArgs st) ms3 ll (r, ty0, p0 @ rest)" .
    then show "rep_at fm' (IS_TyArgs st) ms3 (VR_Lazy ll) (r, ty0, p0 @ rest)
               \<and> (\<forall>n. VR_Lazy ll = VR_Ptr n \<longrightarrow>
                   (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                      \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                      \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) (ity st ty) q))"
      by simp
  qed
  have lzb: "\<forall>ll' n. VR_Lazy ll = VR_Lazy ll' \<longrightarrow> ll_base ll' = VR_Ptr n \<longrightarrow> lazy_base_of cg fm st y ll' n"
    using freeze_lazy_base[OF low base fr] by simp
  have pap: "\<forall>n q. VR_Lazy ll = VR_Ptr n \<longrightarrow>
              var_holds (FM_Foot fm \<union> new_blocks ms ms') ms' n CTy_CharPtr (MV_Ptr q) \<longrightarrow>
              ptr_apart (FM_Foot fm \<union> new_blocks ms ms') (frame_R fm st ms) (frame_X fm st ms) ms'
                        (ro_loc fm loc) (ity st ty) q"
    by simp
  have pk: "ref_pkg cg fm st ms ms' k lv y ty v (VR_Lazy ll)"
    unfolding ref_pkg_def by (intro exI conjI) (rule vl root lv0 gv tp lvc stab lzb pap)+
  show ?thesis using run ext nm' lt pk by blast
qed

(* A reference that is a pointer: the address of the lvalue, kept in a new
   pointer variable. *)
lemma ref_pkg_ptr:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes TS: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms"
    and low: "lower_addr cg lv s = Inr ((Sa, a), s1)"
    and ln: "local_name (CG_Fun cg) x s1 = Inr (n, s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost lv = Some ty" and sz: "term_szok cg st lv"
    and ev: "interp_term d k st lv = Inr v"
    and base: "lvalue_base_name lv = Some y"
    and nl: "\<not> needs_lazy cg lv" and nc: "\<not> casts_alloc cg lv"
    and si: "stmt_inv cg fm st ms"
  shows "\<exists>ms'. runs ctx ms (Sa @ [MS_DeclScalar n CTy_CharPtr, MS_Assign n a]) ms' MO_Normal
              \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> ref_pkg cg fm st ms ms' k lv y ty v (VR_Ptr n)"
proof -
  from ref_addr[OF TS low fr nm ty sz ev base nl nc] obtain ms1 q rep a0 q0 sty0 v0 rest j where
    run1: "runs ctx ms Sa ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and eva: "eval_expr enc ms1 a = Some (MV_Ptr q)"
    and stb: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 a"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and ra: "rep_addr rep = Some a0"
    and ev0: "eval_expr enc ms a0 = Some (MV_Ptr q0)"
    and tyy: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Var y) = Some sty0"
    and evy: "interp_term d j st (CoreTm_Var y) = Inr v0"
    and va0: "val_at (FM_Foot fm) ms q0 (ity st sty0) v0"
    and gv: "get_value_at_path v0 rest = Inr v"
    and tpr: "type_at_path genv (ity st sty0) rest = Some (ity st ty)"
    and pl: "place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc (MS_Mem ms1) (ity st sty0) q0 rest q"
    and lvc: "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
                (\<exists>p0. var_loc st y = Some (CL_Cell adr p0) \<and> path = p0 @ rest)"
    and all: "\<forall>mem3. mem_agree (new_blocks ms ms1) (MS_Mem ms1) mem3 \<longrightarrow>
                anchored (FM_Foot fm) (MS_Mem ms) mem3 (ity st sty0) q0 \<longrightarrow>
                place_of (FM_Foot fm \<union> new_blocks ms ms1) genv enc mem3 (ity st sty0) q0 rest q
                \<and> anchored (FM_Foot fm \<union> new_blocks ms ms1) (MS_Mem ms1) mem3 (ity st ty) q"
    by (elim exE conjE)
  from frame_rel_var[OF fr lk var_typed[OF tyy]] obtain loc r ty0 p0 vr where
    vl: "var_loc st y = Some loc" and root: "loc_root fm loc = (r, ty0, p0)"
    and rat: "rep_at fm (IS_TyArgs st) ms rep (r, ty0, p0)"
    and var0: "val_at (FM_Foot fm) ms (region_ptr r) ty0 vr"
    and lvr: "loc_value st loc = get_value_at_path vr p0"
    and tp0: "type_at_path genv ty0 p0 = Some (ity st sty0)" and rk: "rep_kind_ok sty0 rep"
    by blast
  have lv0: "loc_value st loc = Inr v0" by (rule var_value_loc[OF evy vl])
  have tp: "type_at_path genv ty0 (p0 @ rest) = Some (ity st ty)"
    using tpr tp0 by (simp add: type_at_path_append)
  \<comment> \<open>the pointer variable\<close>
  note lnf = local_name_Inr[OF ln]
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have fresh: "MiniCSemantics.lookup_var ms1 n = None" by (rule names_ok_fresh[OF nm1 lnf(1)])
  have ht: "val_has_ty (MV_Ptr q) CTy_CharPtr" by simp
  let ?b = "MM_Next (MS_Mem ms1)"
  from runs_decl_assign_enc[OF fresh fr_mem_wf[OF fr1] eva ht]
  obtain ms2 where run2: "runs ctx ms1 [MS_DeclScalar n CTy_CharPtr, MS_Assign n a] ms2 MO_Normal"
    and ext2: "mext ms1 ms2" and nx: "MM_Next (MS_Mem ms2) = Suc ?b"
    and lkn: "MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar CTy_CharPtr ?b)"
    and oth: "\<And>z. z \<noteq> n \<Longrightarrow> MiniCSemantics.lookup_var ms2 z = MiniCSemantics.lookup_var ms1 z"
    and ld: "mem_load enc (MS_Mem ms2) CTy_CharPtr (MP_Addr ?b 0) = Some (MV_Ptr q)"
    by blast
  have nm2: "names_ok ms2 s'" by (rule names_ok_new_var[OF nm1 lnf(2) oth])
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have run: "runs ctx ms (Sa @ [MS_DeclScalar n CTy_CharPtr, MS_Assign n a]) ms2 MO_Normal"
    by (rule runs_append[OF run1 run2])
  have bnew: "?b \<in> new_blocks ms ms2" using mext_next[OF ext1] nx by (simp add: new_blocks_def)
  have vh2: "var_holds (new_blocks ms ms2) ms2 n CTy_CharPtr (MV_Ptr q)"
    unfolding var_holds_def using lkn bnew ld by blast
  let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1" and ?F2 = "FM_Foot fm \<union> new_blocks ms ms2"
  have sub12: "?F1 \<subseteq> ?F2" by (rule later_sub1[OF ext1 ext2])
  note kp12 = later_keeps[OF fr ext1 ext2]
  have nsub: "new_blocks ms ms1 \<subseteq> new_blocks ms ms2"
    using new_blocks_foot_Un(2)[OF ext1 ext2] by blast
  have ag12: "mem_agree (new_blocks ms ms1) (MS_Mem ms1) (MS_Mem ms2)"
    by (rule mem_agree_mono[OF keeps_agree[OF kp12]]) simp
  have stab: "\<forall>(fm' :: FrameMap) (ms3 :: 'w MState).
              FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms2 \<longrightarrow> vars_le ms2 ms3 \<longrightarrow>
              mem_agree (new_blocks ms ms2) (MS_Mem ms2) (MS_Mem ms3) \<longrightarrow> aux_rel cg fm st ms ms3 \<longrightarrow>
              rep_at fm' (IS_TyArgs st) ms3 (VR_Ptr n) (r, ty0, p0 @ rest)
              \<and> (\<forall>n'. VR_Ptr n = VR_Ptr n' \<longrightarrow>
                   (\<exists>q. var_holds (FM_Foot fm') ms2 n' CTy_CharPtr (MV_Ptr q)
                      \<and> var_holds (FM_Foot fm') ms3 n' CTy_CharPtr (MV_Ptr q)
                      \<and> anchored (FM_Foot fm') (MS_Mem ms2) (MS_Mem ms3) (ity st ty) q))"
  proof (intro allI impI)
    fix fm' :: FrameMap and ms3 :: "'w MState"
    assume F': "FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms2" and vle: "vars_le ms2 ms3"
      and ag: "mem_agree (new_blocks ms ms2) (MS_Mem ms2) (MS_Mem ms3)" and ar: "aux_rel cg fm st ms ms3"
    from ar_vars[OF ar, unfolded vars_rel_def, rule_format, OF lk, THEN conjunct1] vl root
    have ra3: "rep_at fm (IS_TyArgs st) ms3 rep (r, ty0, p0)" by auto
    note B = ref_base_anchored[OF lk ra ev0 vl root tp0 rat ra3 ar_ptrs[OF ar]]
    have ag1: "mem_agree (new_blocks ms ms1) (MS_Mem ms1) (MS_Mem ms3)"
      by (rule mem_agree_trans[OF ag12 mem_agree_mono[OF ag nsub]])
    from all[rule_format, OF ag1 B(1)] have
      pl3: "place_of ?F1 genv enc (MS_Mem ms3) (ity st sty0) q0 rest q"
      and an3: "anchored ?F1 (MS_Mem ms1) (MS_Mem ms3) (ity st ty) q" by simp_all
    have pl03: "place_of ?F2 genv enc (MS_Mem ms3) ty0 (region_ptr r) (p0 @ rest) q"
      by (rule place_of_append[OF place_of_mono[OF B(2)] tp0 place_of_mono[OF pl3 sub12]]) simp
    have an2: "anchored ?F2 (MS_Mem ms2) (MS_Mem ms3) (ity st ty) q"
      by (rule anchored_shift[OF an3 sub12 keeps_agree[OF kp12]])
    have kp: "keeps (new_blocks ms ms2) ms2 ms3" unfolding keeps_def using vle ag by simp
    have vh3: "var_holds (new_blocks ms ms2) ms3 n CTy_CharPtr (MV_Ptr q)"
      by (rule var_holds_keeps[OF vh2 kp])
    have nbF: "new_blocks ms ms2 \<subseteq> FM_Foot fm'" unfolding F' by simp
    note v2 = var_holds_mono[OF vh2 nbF] and v3 = var_holds_mono[OF vh3 nbF]
    have pl03': "place_of (FM_Foot fm') genv enc (MS_Mem ms3) ty0 (region_ptr r) (p0 @ rest) q"
      unfolding F' by (rule pl03)
    have an2': "anchored (FM_Foot fm') (MS_Mem ms2) (MS_Mem ms3) (ity st ty) q"
      unfolding F' by (rule an2)
    have c1: "rep_at fm' (IS_TyArgs st) ms3 (VR_Ptr n) (r, ty0, p0 @ rest)"
      using v3 pl03' by auto
    have c2: "\<exists>qq. var_holds (FM_Foot fm') ms2 n CTy_CharPtr (MV_Ptr qq)
                 \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr qq)
                 \<and> anchored (FM_Foot fm') (MS_Mem ms2) (MS_Mem ms3) (ity st ty) qq"
      using v2 v3 an2' by blast
    show "rep_at fm' (IS_TyArgs st) ms3 (VR_Ptr n) (r, ty0, p0 @ rest)
          \<and> (\<forall>n'. VR_Ptr n = VR_Ptr n' \<longrightarrow>
               (\<exists>q. var_holds (FM_Foot fm') ms2 n' CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fm') ms3 n' CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fm') (MS_Mem ms2) (MS_Mem ms3) (ity st ty) q))"
      using c1 c2 by simp
  qed
  have lzb: "\<forall>ll n'. VR_Ptr n = VR_Lazy ll \<longrightarrow> ll_base ll = VR_Ptr n' \<longrightarrow> lazy_base_of cg fm st y ll n'"
    by simp
  \<comment> \<open>the pointer is apart from the write set: the walk to the address\<close>
  have pap: "\<forall>n' q'. VR_Ptr n = VR_Ptr n' \<longrightarrow>
              var_holds ?F2 ms2 n' CTy_CharPtr (MV_Ptr q') \<longrightarrow>
              ptr_apart ?F2 (frame_R fm st ms) (frame_X fm st ms) ms2 (ro_loc fm loc) (ity st ty) q'"
  proof (intro allI impI)
    fix n' q' assume e: "VR_Ptr n = VR_Ptr n'" and vh: "var_holds ?F2 ms2 n' CTy_CharPtr (MV_Ptr q')"
    from e have nn: "n' = n" by simp
    from var_holds_fun[OF vh2 vh[unfolded nn]] have qq: "q' = q" by simp
    from lvalue_walk[OF TS low fr nm ty sz ev base]
    obtain ms1' qw repw locw rw ty0w v0w pb pv restw q0w tyb vb lr where
      runw: "runs ctx ms Sa ms1' MO_Normal" and extw: "mext ms ms1'" and nmw: "names_ok ms1' s1"
      and evw: "eval_expr enc ms1' a = Some (MV_Ptr qw)"
      and stbw: "stable (FM_Foot fm \<union> new_blocks ms ms1') ms1' a"
      and lkw: "fmlookup (CG_Vars cg) y = Some repw" and vlw: "var_loc st y = Some locw"
      and rootw: "loc_root fm locw = (rw, ty0w, pb @ pv)"
      and vaw: "val_at (FM_Foot fm) ms (region_ptr rw) ty0w v0w" and vtw: "value_has_type genv v0w ty0w"
      and lvalw: "loc_value st locw = get_value_at_path v0w (pb @ pv)"
      and gvbw: "get_value_at_path v0w pb = Inr vb"
      and wbw: "walk_base fm st ms (rep_base repw) rw ty0w pb q0w tyb vb"
      and gvw: "get_value_at_path vb restw = Inr v" and tpw: "type_at_path genv tyb restw = Some (ity st ty)"
      and plw: "place_ofT (new_blocks ms ms1') (FM_Foot fm \<union> new_blocks ms ms1') genv enc (MS_Mem ms1') tyb q0w
                  restw qw"
      and lrw: "restw = pv @ lr"
      and clw: "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
                  cell_loc fm adr path = (rw, ty0w, pb @ restw)"
      and nlw: "(\<forall>ll. repw \<noteq> VR_Lazy ll) \<longrightarrow> pv = [] \<and> (\<not> casts_alloc cg lv \<longrightarrow> no_alloc_cast genv tyb restw)"
      and lztw: "\<forall>ll. repw = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
      by (elim exE conjE)
    have m1: "ms1' = ms1" by (rule runs_det(1)[OF runw run1])
    from evw[unfolded m1] eva have qw: "qw = q" by simp
    from lkw lk have rw': "repw = rep" by simp
    from vlw vl have lw: "locw = loc" by simp
    have nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll" using ra by auto
    from nlw[unfolded rw'] nlz nc have pv: "pv = []" and nac: "no_alloc_cast genv tyb restw" by blast+
    note rootb = rootw[unfolded lw pv append_Nil2]
    note wb = wbw[unfolded rw' rep_base_not_lazy[OF nlz]]
    note plq = plw[unfolded m1 qw]
    have "ptr_apart ?F2 (frame_R fm st ms) (frame_X fm st ms) ms2 (ro_loc fm loc) (ity st ty) q"
    proof (cases "ro_loc fm loc")
      case True
      note bap = base_ptr_apart_ro[OF fr si lk nlz vl True rootb wb]
      show ?thesis
        by (rule ref_ptr_apart_ro[OF fr si bap walk_baseD(5)[OF wb] ext1 plq gvw tpw ext2])
    next
      case False
      have "ptr_apart ?F2 (frame_R fm st ms) (frame_X fm st ms) ms2 False (ity st ty) q"
        by (rule ref_ptr_apart_rw[OF fr si lk nlz vl False rootb wb ext1 plq gvw tpw nac])
      then show ?thesis using False by simp
    qed
    then show "ptr_apart ?F2 (frame_R fm st ms) (frame_X fm st ms) ms2 (ro_loc fm loc) (ity st ty) q'"
      unfolding qq .
  qed
  have pk: "ref_pkg cg fm st ms ms2 k lv y ty v (VR_Ptr n)"
    unfolding ref_pkg_def by (intro exI conjI) (rule vl root lv0 gv tp lvc stab lzb pap)+
  show ?thesis using run ext nm2 pk by blast
qed


section \<open>The case\<close>

lemma stmt_sim_VarDecl_Ref:
  assumes T: "\<And>j tm. j \<le> k \<Longrightarrow> term_sim j tm"
    and TS: "\<And>j tms. j \<le> k \<Longrightarrow> terms_sim j tms"
    and PL: "\<And>j tm. j \<le> k \<Longrightarrow> place_sim j tm"
    and LV: "\<And>j tm. j \<le> k \<Longrightarrow> lvalue_sim j tm"
  shows "stmt_sim (Suc k) (CoreStmt_VarDecl g x Ref ty lv)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l: "lower_stmt cg (CoreStmt_VarDecl g x Ref ty lv) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and ct0: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_VarDecl g x Ref ty lv) = Some env'"
    and gf: "core_statement_ghost_free (CoreStmt_VarDecl g x Ref ty lv)"
    and sz: "stmt_szok cg st (CoreStmt_VarDecl g x Ref ty lv)"
    and ex0: "interp_statement d (Suc k) st (CoreStmt_VarDecl g x Ref ty lv) = Inr res"
  let ?env = "CG_TyEnv cg"
  from gf have g: "g = NotGhost" by simp
  note ct = ct0[unfolded g] and ex = ex0[unfolded g]
  from ct have wk: "is_well_kinded ?env ty" and isl: "is_lvalue lv"
    and tt: "core_term_type ?env NotGhost lv = Some ty"
    and env': "env' = ?env \<lparr> TE_LocalVars := fmupd x ty (TE_LocalVars ?env),
                              TE_GhostLocals := fminus (TE_GhostLocals ?env) {|x|},
                              TE_ConstLocals := (if is_writable_lvalue ?env lv
                                                 then fminus (TE_ConstLocals ?env) {|x|}
                                                 else finsert x (TE_ConstLocals ?env)) \<rparr>"
    by (auto split: if_splits)
  from isl obtain y where base: "lvalue_base_name lv = Some y"
    unfolding is_lvalue_def by (cases "lvalue_base_name lv") auto
  note wr_iff = ref_base_writable[OF fr_matches[OF fr] isl base]
  have TS0: "\<forall>j \<le> k. \<forall>tms. terms_sim j tms" using TS by blast
  note szs = stmt_szok_VarDecl[OF sz]
  \<comment> \<open>Core evaluates the lvalue as a term in both of its branches\<close>
  from ex base obtain v where ev: "interp_term d k st lv = Inr v"
    by (auto split: if_splits sum.splits simp del: bind_const_local.simps bind_ref.simps)
  \<comment> \<open>the statements, and the representation of x\<close>
  note kk = env_after_InrE[OF l[unfolded g lower_stmt.simps] ct]
  have "\<exists>ms' rep. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
           \<and> cg' = cg_bind_var cg env' x rep \<and> rep_kind_ok ty rep
           \<and> (\<forall>a. rep_addr rep = Some a \<longrightarrow> (\<exists>n. rep = VR_Ptr n))
           \<and> ref_pkg cg fm st ms ms' k lv y ty v rep"
  proof (cases "needs_lazy cg lv")
    case True
    from kk True obtain ll where low: "freeze_lvalue cg lv s = Inr ((S, ll), s')"
      and cg': "cg' = cg_bind_var cg env' x (VR_Lazy ll)"
      by (auto simp: cg_return_def split: prod.splits elim!: cg_bind_InrE)
    from ref_pkg_lazy[OF TS0 low fr nm tt szs(2) ev base] obtain ms' where
      run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
      and lt: "ll_type ll = ty" and pk: "ref_pkg cg fm st ms ms' k lv y ty v (VR_Lazy ll)"
      by blast
    have kind: "rep_kind_ok ty (VR_Lazy ll)" using lt by simp
    have nb: "\<forall>a. rep_addr (VR_Lazy ll) = Some a \<longrightarrow> (\<exists>n. VR_Lazy ll = VR_Ptr n)" by simp
    show ?thesis by (intro exI conjI) (rule run ext nm' cg' kind nb pk)+
  next
    case False
    from kk False obtain Sa a s1 n where nc: "\<not> casts_alloc cg lv"
      and low: "lower_addr cg lv s = Inr ((Sa, a), s1)"
      and ln: "local_name (CG_Fun cg) x s1 = Inr (n, s')"
      and S: "S = Sa @ [MS_DeclScalar n CTy_CharPtr, MS_Assign n a]"
      and cg': "cg' = cg_bind_var cg env' x (VR_Ptr n)"
      by (auto simp: cg_return_def cg_fail_def split: prod.splits if_splits elim!: cg_bind_InrE)
    from ref_pkg_ptr[OF TS0 low ln fr nm tt szs(2) ev base False nc si] obtain ms' where
      run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'" and nm': "names_ok ms' s'"
      and pk: "ref_pkg cg fm st ms ms' k lv y ty v (VR_Ptr n)"
      unfolding S by blast
    have kind: "rep_kind_ok ty (VR_Ptr n)" by simp
    have nb: "\<forall>a. rep_addr (VR_Ptr n) = Some a \<longrightarrow> (\<exists>n'. VR_Ptr n = VR_Ptr n')" by simp
    show ?thesis by (intro exI conjI) (rule run ext nm' cg' kind nb pk)+
  qed
  then obtain ms' rep where run: "runs ctx ms S ms' MO_Normal" and ext: "mext ms ms'"
    and nm': "names_ok ms' s'" and cg': "cg' = cg_bind_var cg env' x rep"
    and kind: "rep_kind_ok ty rep"
    and nb0: "\<forall>a. rep_addr rep = Some a \<longrightarrow> (\<exists>n. rep = VR_Ptr n)"
    and pk: "ref_pkg cg fm st ms ms' k lv y ty v rep"
    by (elim exE conjE)
  note nb = nb0[rule_format]
  from pk[unfolded ref_pkg_def] obtain loc r ty0 p0 v0 rest where
    vl: "var_loc st y = Some loc" and root: "loc_root fm loc = (r, ty0, p0)"
    and lv0: "loc_value st loc = Inr v0" and gv: "get_value_at_path v0 rest = Inr v"
    and tp: "type_at_path genv ty0 (p0 @ rest) = Some (ity st ty)"
    and lvc: "\<forall>w adr path. interp_lvalue d k w st lv = Inr (adr, path) \<longrightarrow>
                (\<exists>p1. var_loc st y = Some (CL_Cell adr p1) \<and> path = p1 @ rest)"
    and stab0: "\<forall>(fm' :: FrameMap) (ms3 :: 'w MState).
              FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms' \<longrightarrow> vars_le ms' ms3 \<longrightarrow>
              mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3) \<longrightarrow> aux_rel cg fm st ms ms3 \<longrightarrow>
              rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0 @ rest)
              \<and> (\<forall>n. rep = VR_Ptr n \<longrightarrow>
                   (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                      \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                      \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) (ity st ty) q))"
    and lzb0: "\<forall>ll n. rep = VR_Lazy ll \<longrightarrow> ll_base ll = VR_Ptr n \<longrightarrow> lazy_base_of cg fm st y ll n"
    and pap0: "\<forall>n q. rep = VR_Ptr n \<longrightarrow>
              var_holds (FM_Foot fm \<union> new_blocks ms ms') ms' n CTy_CharPtr (MV_Ptr q) \<longrightarrow>
              ptr_apart (FM_Foot fm \<union> new_blocks ms ms') (frame_R fm st ms) (frame_X fm st ms) ms'
                        (ro_loc fm loc) (ity st ty) q"
    by (elim exE conjE)
  have lzb: "lazy_base_of cg fm st y ll n" if "rep = VR_Lazy ll" and "ll_base ll = VR_Ptr n" for ll n
    using lzb0 that by blast
  \<comment> \<open>the environment after the declaration\<close>
  have cgE: "CG_TyEnv cg' = env'" unfolding cg' cg_bind_var_def by simp
  have cgV: "CG_Vars cg' = fmupd x rep (CG_Vars cg)" unfolding cg' cg_bind_var_def by simp
  have wf': "tyenv_well_formed (CG_TyEnv cg')"
    unfolding cgE by (rule core_statement_type_preserves_well_formed[OF ct fr_wf[OF fr]])
  have tables': "same_tables (CG_TyEnv cg')"
    unfolding cgE env' using fr_tables[OF fr] by (simp add: same_tables_def)
  have notghost': "TE_FunctionGhost (CG_TyEnv cg') = NotGhost"
    unfolding cgE env' using fr_notghost_fun[OF fr] by simp
  have ret': "CG_Ret cg' = CG_Ret cg" unfolding cg' cg_bind_var_def by simp
  have rty': "TE_ReturnType (CG_TyEnv cg') = TE_ReturnType ?env" unfolding cgE env' by simp
  have tvs: "TE_TypeVars (CG_TyEnv cg') = TE_TypeVars ?env" unfolding cgE env' by simp
  have lkx: "tyenv_lookup_var (CG_TyEnv cg') x = Some ty"
    unfolding cgE env' by (simp add: tyenv_lookup_var_def)
  have lko: "tyenv_lookup_var (CG_TyEnv cg') z = tyenv_lookup_var ?env z" if "z \<noteq> x" for z
    unfolding cgE env' using that by (simp add: tyenv_lookup_var_def split: option.splits)
  have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'"
    by (rule ext_frame_mono[OF mext_ext_frame[OF ext fr_mem_wf[OF fr]]]) simp_all
  have tabs: "\<And>T path. type_at_path genv T path = type_at_path ?env T path"
    by (rule type_at_path_cong_env[OF same_tablesD(2)[OF fr_tables[OF fr]]])
  show "stmt_post cg' s' fm st ms S res"
  proof (cases "is_writable_lvalue ?env lv")
    case True
    \<comment> \<open>a writable base: Core binds x to the address and the path of the lvalue\<close>
    from True wr_iff have ync: "y |\<notin>| IS_ConstLocals st"
      and yin: "fmlookup (IS_Locals st) y \<noteq> None \<or> fmlookup (IS_Refs st) y \<noteq> None" by simp_all
    from ex base ync yin obtain ap where lvI0: "interp_lvalue d k True st lv = Inr ap"
      and res0: "res = Continue (bind_ref x ap st)"
      by (auto split: if_splits sum.splits simp del: bind_ref.simps)
    obtain adr path where ap: "ap = (adr, path)" by (cases ap)
    note lvI = lvI0[unfolded ap] and res = res0[unfolded ap]
    from lvc[rule_format, OF lvI] obtain p1 where vlc: "var_loc st y = Some (CL_Cell adr p1)"
      and path: "path = p1 @ rest" by blast
    from vl vlc have loc: "loc = CL_Cell adr p1" by simp
    from root[unfolded loc] have cl1: "cell_loc fm adr p1 = (r, ty0, p0)" by simp
    have cl: "cell_loc fm adr path = (r, ty0, p0 @ rest)"
      using cl1 unfolding path cell_loc_def by (auto split: option.splits)
    note lt = fr_lvalue_typed(1,2)[OF fr tt lvI]
    let ?envW = "?env \<lparr> TE_LocalVars := fmupd x ty (TE_LocalVars ?env),
                         TE_ConstLocals := fminus (TE_ConstLocals ?env) {|x|} \<rparr>"
    have smeW: "state_matches_env (bind_ref x (adr, path) st) ?envW (FM_Typing fm)"
      by (rule state_matches_env_add_ref[OF fr_matches[OF fr] lt(1) lt(2)[unfolded tabs] _ refl]) simp
    have matches': "state_matches_env (bind_ref x (adr, path) st) (CG_TyEnv cg') (FM_Typing fm)"
      unfolding cgE by (rule state_matches_env_transfer[OF smeW]) (simp_all add: env' True)
    define fm' where "fm' = fm \<lparr> FM_Foot := FM_Foot fm \<union> new_blocks ms ms' \<rparr>"
    have stab: "rep_at fm' (IS_TyArgs st) ms3 rep (cell_loc fm adr path)
                \<and> (\<forall>n r' ty0' p' ty'. rep = VR_Ptr n \<longrightarrow> cell_loc fm adr path = (r', ty0', p') \<longrightarrow>
                      type_at_path genv ty0' p' = Some ty' \<longrightarrow>
                      (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                         \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                         \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) ty' q))"
      if h: "vars_le ms' ms3" "mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)"
            "aux_rel cg fm st ms ms3" for ms3 :: "'w MState"
    proof -
      have F': "FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms'" by (simp add: fm'_def)
      note s = stab0[rule_format, OF F' h]
      show ?thesis unfolding cl using s tp by auto
    qed
    have adrM: "adr \<in> FM_Mut fm"
      using lvalue_writable(1)[OF fr si lvI] fm_ownD(3)[of adr fm st] targets_okD(2)[OF si_targets[OF si]]
      by blast
    have nro: "ro_loc fm loc = False" unfolding loc using adrM by simp
    have F': "FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms'" by (simp add: fm'_def)
    have vlb: "\<exists>locb. var_loc st y = Some locb \<and> \<not> ro_loc fm locb" if "rep = VR_Lazy ll" for ll
      using vl nro by simp
    have newp: "ptr_apart (FM_Foot fm') (frame_R fm st ms) (frame_X fm st ms) ms' False ty' q"
      if "rep = VR_Ptr n" and "cell_loc fm adr path = (r', ty0', p')" and "type_at_path genv ty0' p' = Some ty'"
        and "var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)" for n q r' ty0' p' ty'
    proof -
      from that(2) cl have "ty0' = ty0" and "p' = p0 @ rest" by simp_all
      with that(3) tp have t: "ty' = ity st ty" by simp
      show ?thesis unfolding t F' using pap0[rule_format, OF that(1) that(4)[unfolded F']] nro by simp
    qed
    note br = frame_bind_ref[OF fr si ext cgV wf' tables' notghost' ret' rty' tvs lkx lko matches'
                                lvalue_writable(1)[OF fr si lvI] kind nb fm'_def stab lzb vlb newp]
    have hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'" by (simp add: fm'_def)
    have len: "length (IS_Store st) \<le> length (IS_Store (bind_ref x (adr, path) st))" by simp
    have ls: "leak_step fm st ms fm' (bind_ref x (adr, path) st) ms'"
      by (rule leak_step_grow_same[OF fr ext br(4)]) (simp_all add: fm'_def)
    show ?thesis
      unfolding res by (rule stmt_post_ContinueI[OF run nm' ef br(4) hp len br(1) br(2) br(3) ls])
  next
    case False
    \<comment> \<open>a read-only base: Core binds x to a new const cell that holds a copy\<close>
    from False wr_iff have ro: "y |\<in>| IS_ConstLocals st
        \<or> (fmlookup (IS_Locals st) y = None \<and> fmlookup (IS_Refs st) y = None)" by auto
    from ex base ro ev have res: "res = Continue (bind_const_local x v st)"
      by (auto split: if_splits sum.splits simp del: bind_const_local.simps)
    have rom: "c \<notin> FM_Mut fm" if lc: "loc = CL_Cell c pth" for c pth
    proof -
      from vl lc have vlc: "var_loc st y = Some (CL_Cell c pth)" by simp
      note E = si_env[OF si, unfolded env_wr_def]
      show ?thesis
      proof (cases "fmlookup (IS_Locals st) y")
        case (Some a)
        with vlc have ac: "a = c" by (simp add: var_loc_def)
        from ro Some have yc: "y |\<in>| IS_ConstLocals st" by simp
        from E[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF Some yc] ac
        show ?thesis by simp
      next
        case None
        show ?thesis
        proof (cases "fmlookup (IS_Refs st) y")
          case (Some ap)
          from E[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format, OF Some] ro Some
          show ?thesis by simp
        next
          case N2: None
          with None vlc show ?thesis by (simp add: var_loc_def split: option.splits)
        qed
      qed
    qed
    have vt: "value_has_type ?env v (ity st ty)" by (rule fr_term_typed(2)[OF fr tt ev])
    let ?envC = "?env \<lparr> TE_LocalVars := fmupd x ty (TE_LocalVars ?env),
                         TE_ConstLocals := finsert x (TE_ConstLocals ?env) \<rparr>"
    have alloc: "(st \<lparr> IS_Store := IS_Store st @ [v] \<rparr>, length (IS_Store st)) = alloc_store st v"
      by (simp add: Let_def)
    have smeC: "state_matches_env (bind_const_local x v st) ?envC (FM_Typing fm @ [ity st ty])"
      by (rule state_matches_env_add_const_local[OF fr_matches[OF fr] vt alloc _ refl])
         (simp add: Let_def)
    have matches': "state_matches_env (bind_const_local x v st) (CG_TyEnv cg') (FM_Typing fm @ [ity st ty])"
      unfolding cgE by (rule state_matches_env_transfer[OF smeC]) (simp_all add: env' False)
    define fm' where "fm' = (fm_push fm (ity st ty) r (MM_Next (MS_Mem ms')))
                               \<lparr> FM_Alias := (FM_Alias fm)(length (IS_Store st) := Some (r, ty0, p0 @ rest)),
                                 FM_Foot := FM_Foot fm \<union> new_blocks ms ms' \<rparr>"
    have stab: "rep_at fm' (IS_TyArgs st) ms3 rep (r, ty0, p0 @ rest)
                \<and> (\<forall>n ty'. rep = VR_Ptr n \<longrightarrow> type_at_path genv ty0 (p0 @ rest) = Some ty' \<longrightarrow>
                      (\<exists>q. var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)
                         \<and> var_holds (FM_Foot fm') ms3 n CTy_CharPtr (MV_Ptr q)
                         \<and> anchored (FM_Foot fm') (MS_Mem ms') (MS_Mem ms3) ty' q))"
      if h: "vars_le ms' ms3" "mem_agree (new_blocks ms ms') (MS_Mem ms') (MS_Mem ms3)"
            "aux_rel cg fm st ms ms3" for ms3 :: "'w MState"
    proof -
      have F': "FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms'" by (simp add: fm'_def fm_push_def)
      note s = stab0[rule_format, OF F' h]
      show ?thesis using s tp by auto
    qed
    have ror: "ro_loc fm loc = True"
    proof (cases loc)
      case (CL_Cell c pth)
      with rom[OF CL_Cell] show ?thesis by simp
    next
      case (CL_Global g)
      then show ?thesis by simp
    qed
    have F': "FM_Foot fm' = FM_Foot fm \<union> new_blocks ms ms'" by (simp add: fm'_def fm_push_def)
    have newp: "ptr_apart (FM_Foot fm') (frame_R fm st ms) (frame_X fm st ms) ms' True ty' q"
      if "rep = VR_Ptr n" and "type_at_path genv ty0 (p0 @ rest) = Some ty'"
        and "var_holds (FM_Foot fm') ms' n CTy_CharPtr (MV_Ptr q)" for n q ty'
    proof -
      from that(2) tp have t: "ty' = ity st ty" by simp
      show ?thesis unfolding t F' using pap0[rule_format, OF that(1) that(3)[unfolded F']] ror by simp
    qed
    note ba = frame_bind_alias[OF fr si ext cgV wf' tables' notghost' ret' rty' tvs lkx lko matches'
                                  vl root rom lv0 gv tp kind nb fm'_def stab lzb newp]
    have hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'" by (simp add: fm'_def fm_push_def)
    have len: "length (IS_Store st) \<le> length (IS_Store (bind_const_local x v st))"
      by (simp add: Let_def)
    have ls: "leak_step fm st ms fm' (bind_const_local x v st) ms'"
      by (rule leak_step_grow_same[OF fr ext ba(4)]) (simp_all add: fm'_def fm_push_def Let_def nth_append)
    show ?thesis
      unfolding res by (rule stmt_post_ContinueI[OF run nm' ef ba(4) hp len ba(1) ba(2) ba(3) ls])
  qed
qed

end

end
