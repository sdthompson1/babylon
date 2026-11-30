theory SimTermLet
  imports SimTermStore
begin

(* ========================================================================== *)
(* The simulation of terms: Let, calls, Default, Sizeof *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Helpers\<close>

(* A result reads the Core state only through the instantiation of the
   type variables. *)
lemma res_ok_tyargs:
  fixes st st' :: "'w InterpState"
  assumes "IS_TyArgs st' = IS_TyArgs st"
  shows "res_ok F st' ms e ty v = res_ok F st ms e ty v"
  unfolding res_ok_def place_ok_def assms ..

lemma tyargs_bind_const: "IS_TyArgs (bind_const_local x v st) = IS_TyArgs st"
  by (simp add: Let_def)

(* runs_decl_assign at the encoding of the locale. *)
lemma runs_decl_assign_enc:
  assumes "MiniCSemantics.lookup_var ms x = None" and "mem_wf (MS_Mem ms)"
    and "eval_expr enc ms e = Some mv" and "val_has_ty mv cty"
  obtains ms' where "runs ctx ms [MS_DeclScalar x cty, MS_Assign x e] ms' MO_Normal"
    and "mext ms ms'" and "MM_Next (MS_Mem ms') = Suc (MM_Next (MS_Mem ms))"
    and "MiniCSemantics.lookup_var ms' x = Some (MVar_Scalar cty (MM_Next (MS_Mem ms)))"
    and "\<And>y. y \<noteq> x \<Longrightarrow> MiniCSemantics.lookup_var ms' y = MiniCSemantics.lookup_var ms y"
    and "mem_load enc (MS_Mem ms') cty (MP_Addr (MM_Next (MS_Mem ms)) 0) = Some mv"
proof -
  from runs_decl_assign[OF assms(1,2) venc[folded ctx_enc] assms(3)[folded ctx_enc] assms(4)]
  obtain ms' where a: "runs ctx ms [MS_DeclScalar x cty, MS_Assign x e] ms' MO_Normal"
    and b: "mext ms ms'" and c: "MM_Next (MS_Mem ms') = Suc (MM_Next (MS_Mem ms))"
    and d: "MiniCSemantics.lookup_var ms' x = Some (MVar_Scalar cty (MM_Next (MS_Mem ms)))"
    and e: "\<And>y. y \<noteq> x \<Longrightarrow> MiniCSemantics.lookup_var ms' y = MiniCSemantics.lookup_var ms y"
    and f: "mem_read (MS_Mem ms') (MP_Addr (MM_Next (MS_Mem ms)) 0) (ty_width (MC_Enc ctx) cty)
            = Some (encode_val (MC_Enc ctx) mv)"
    and g: "mem_load (MC_Enc ctx) (MS_Mem ms') cty (MP_Addr (MM_Next (MS_Mem ms)) 0) = Some mv"
    by blast
  show thesis by (rule that[OF a b c d e g[unfolded ctx_enc]])
qed

(* The names after the declaration of a new variable. *)
lemma names_ok_new_var:
  assumes "names_ok ms s" and "CS_Used s' = finsert n (CS_Used s)"
    and "\<And>y. y \<noteq> n \<Longrightarrow> MiniCSemantics.lookup_var ms' y = MiniCSemantics.lookup_var ms y"
  shows "names_ok ms' s'"
  unfolding names_ok_def
proof (intro allI impI)
  fix y assume y: "MiniCSemantics.lookup_var ms' y \<noteq> None"
  show "y |\<in>| CS_Used s'"
  proof (cases "y = n")
    case True
    then show ?thesis using assms(2) by simp
  next
    case False
    with y assms(3) have "MiniCSemantics.lookup_var ms y \<noteq> None" by simp
    with assms(1) have "y |\<in>| CS_Used s" unfolding names_ok_def by blast
    then show ?thesis using assms(2) by simp
  qed
qed


section \<open>Let\<close>

(* The variable of a Let is a new MiniC variable that holds the value of
   the right-hand side, for a scalar type, and its place otherwise. Core's
   new const cell gets the block of the variable, or the region of that
   place, and the body runs under the relation of frame_rel_bind_const. *)
lemma term_sim_Let:
  assumes IH1: "term_sim k t1" and IH2: "term_sim k t2"
  shows "term_sim (Suc k) (CoreTm_Let x t1 t2)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_Let x t1 t2) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Let x t1 t2) = Some ty"
    and sz: "term_szok cg st (CoreTm_Let x t1 t2)"
    and ev: "interp_term d (Suc k) st (CoreTm_Let x t1 t2) = Inr v"
  let ?env = "CG_TyEnv cg"
  let ?decl = "\<lambda>ty1 n e1. (case scalar_ty ty1 of
                 None \<Rightarrow> ([MS_DeclScalar n CTy_CharPtr, MS_Assign n e1], VR_Ptr n)
               | Some cty \<Rightarrow> ([MS_DeclScalar n cty, MS_Assign n e1], VR_Scalar n cty))"
  from low obtain ty1 S1 e1 s1 n s2 where
    ty1: "core_term_type ?env NotGhost t1 = Some ty1"
    and low1: "lower_term cg t1 s = Inr ((S1, e1), s1)"
    and ln: "local_name (CG_Fun cg) x s1 = Inr (n, s2)"
    and rest: "(case ?decl ty1 n e1 of (decl, rep) \<Rightarrow>
                 do { (S2, e2) \<leftarrow> lower_term (cg_bind_var cg (let_env ?env x ty1) x rep) t2;
                      cg_return (S1 @ decl @ S2, e2) }) s2 = Inr ((S, e), s')"
    by (auto simp: lower_term.simps ty_of_Inr Let_def elim!: cg_bind_InrE)
  obtain decl rep where dr: "?decl ty1 n e1 = (decl, rep)" by (cases "?decl ty1 n e1")
  from rest obtain S2 e2 where
    low2: "lower_term (cg_bind_var cg (let_env ?env x ty1) x rep) t2 s2 = Inr ((S2, e2), s')"
    and S: "S = S1 @ decl @ S2" and e: "e = e2"
    unfolding dr by (auto simp: cg_return_def elim!: cg_bind_InrE)
  let ?cg' = "cg_bind_var cg (let_env ?env x ty1) x rep"
  have env': "CG_TyEnv ?cg' = let_env ?env x ty1" by (simp add: cg_bind_var_def)
  from let_typed[OF ty] ty1 have ty2: "core_term_type (let_env ?env x ty1) NotGhost t2 = Some ty" by auto
  have ty2': "core_term_type (CG_TyEnv ?cg') NotGhost t2 = Some ty" unfolding env' by (rule ty2)
  note szs = term_all_Let[OF sz ty1]
  from ev obtain v1 where ev1: "interp_term d k st t1 = Inr v1"
    and vp: "value_position (bind_const_local x v1 st) (interp_term d k (bind_const_local x v1 st) t2) = Inr v"
    by (auto split: sum.splits simp del: bind_const_local.simps)
  let ?st1 = "bind_const_local x v1 st"
  note ev2 = value_position_InrD[OF vp]
  \<comment> \<open>the right-hand side\<close>
  from term_simD[OF IH1 low1 fr nm ty1 conjunct1[OF szs] ev1] obtain ms1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 ty1 v1"
    by blast
  let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  note lnf = local_name_Inr[OF ln]
  have fresh: "MiniCSemantics.lookup_var ms1 n = None" by (rule names_ok_fresh[OF nm1 lnf(1)])
  have vt1: "value_has_type ?env v1 (ity st ty1)" by (rule fr_term_typed(2)[OF fr ty1 ev1])
  have vt1g: "value_has_type genv v1 (ity st ty1)" by (rule fr_term_typed(1)[OF fr ty1 ev1])
  let ?b = "MM_Next (MS_Mem ms1)"
  \<comment> \<open>the declaration, and the relation for the body\<close>
  have "\<exists>ms2 r. runs ctx ms1 decl ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s2
          \<and> frame_rel ?cg' (fm \<lparr> FM_Typing := FM_Typing fm @ [ity st ty1], FM_Regions := FM_Regions fm @ [r],
                                 FM_Foot := FM_Foot fm \<union> new_blocks ms ms2 \<rparr>) ?st1 ms2"
  proof (cases "scalar_ty ty1")
    case (Some cty)
    then have decl: "decl = [MS_DeclScalar n cty, MS_Assign n e1]" and rep: "rep = VR_Scalar n cty"
      using dr by simp_all
    from res_ok_scalarD[OF r1 Some] obtain mv1 where sv1: "scalar_val hmap v1 = Some mv1"
      and ht1: "val_has_ty mv1 cty" and e1v: "eval_expr enc ms1 e1 = Some mv1"
      and "stable ?F1 ms1 e1" by blast
    from runs_decl_assign_enc[OF fresh fr_mem_wf[OF fr1] e1v ht1]
    obtain ms2 where run: "runs ctx ms1 [MS_DeclScalar n cty, MS_Assign n e1] ms2 MO_Normal"
      and ext: "mext ms1 ms2" and nx: "MM_Next (MS_Mem ms2) = Suc ?b"
      and lk: "MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar cty ?b)"
      and oth: "\<And>y. y \<noteq> n \<Longrightarrow> MiniCSemantics.lookup_var ms2 y = MiniCSemantics.lookup_var ms1 y"
      and ld: "mem_load enc (MS_Mem ms2) cty (MP_Addr ?b 0) = Some mv1"
      by blast
    have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr1 ext])
    have ext02: "mext ms ms2" by (rule mext_trans[OF ext1 ext])
    let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
    have Fb: "?F \<subseteq> {..<MM_Next (MS_Mem ms2)}" by (rule foot_new_below[OF fr ext02])
    have bF: "?b \<in> ?F" using mext_next[OF ext1] nx by (simp add: new_blocks_def)
    have ity1: "ity st ty1 = ty1" by (rule scalar_ty_ity[OF Some])
    have va: "val_at ?F ms2 (region_ptr (?b, 0)) (ity st ty1) v1"
      unfolding region_ptr_def fst_conv snd_conv ity1
      by (rule var_holds_val_at[OF lk ld Some sv1 vt1g[unfolded ity1] bF])
    have ra: "rep_at (fm \<lparr> FM_Foot := ?F \<rparr>) (IS_TyArgs st) ms2 rep ((?b, 0), ity st ty1, [])"
      unfolding rep ity1 using lk Some by simp
    have rk: "rep_kind_ok ty1 rep" unfolding rep using Some by simp
    have fr': "frame_rel ?cg' (fm \<lparr> FM_Typing := FM_Typing fm @ [ity st ty1], FM_Regions := FM_Regions fm @ [(?b, 0)],
                                    FM_Foot := ?F \<rparr>) ?st1 ms2"
      by (rule frame_rel_bind_const[OF fr2 ty1 vt1 _ Fb va ra rk]) simp
    have nm2: "names_ok ms2 s2" by (rule names_ok_new_var[OF nm1 lnf(2) oth])
    show ?thesis unfolding decl using run ext nm2 fr' by blast
  next
    case None
    then have decl: "decl = [MS_DeclScalar n CTy_CharPtr, MS_Assign n e1]" and rep: "rep = VR_Ptr n"
      using dr by simp_all
    from res_ok_placeD[OF r1 None] obtain q where e1v: "eval_expr enc ms1 e1 = Some (MV_Ptr q)"
      and va1: "val_at ?F1 ms1 q (ity st ty1) v1" and "stable ?F1 ms1 e1"
      by (rule place_okE)
    from va1 obtain blk off bs where q: "q = MP_Addr blk off" and "blk \<in> ?F1"
      and "mem_read (MS_Mem ms1) q (gsz genv enc (ity st ty1)) = Some bs"
      and "rep_val genv enc hmap (MS_Mem ms1) (ity st ty1) v1 bs"
      and "reach_blocks genv enc (MS_Mem ms1) (ity st ty1) v1 bs \<subseteq> ?F1"
      by (rule val_atE)
    have ht: "val_has_ty (MV_Ptr q) CTy_CharPtr" by simp
    from runs_decl_assign_enc[OF fresh fr_mem_wf[OF fr1] e1v ht]
    obtain ms2 where run: "runs ctx ms1 [MS_DeclScalar n CTy_CharPtr, MS_Assign n e1] ms2 MO_Normal"
      and ext: "mext ms1 ms2" and nx: "MM_Next (MS_Mem ms2) = Suc ?b"
      and lk: "MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar CTy_CharPtr ?b)"
      and oth: "\<And>y. y \<noteq> n \<Longrightarrow> MiniCSemantics.lookup_var ms2 y = MiniCSemantics.lookup_var ms1 y"
      and ld: "mem_load enc (MS_Mem ms2) CTy_CharPtr (MP_Addr ?b 0) = Some (MV_Ptr q)"
      by blast
    have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr1 ext])
    have ext02: "mext ms ms2" by (rule mext_trans[OF ext1 ext])
    let ?F = "FM_Foot fm \<union> new_blocks ms ms2"
    have Fb: "?F \<subseteq> {..<MM_Next (MS_Mem ms2)}" by (rule foot_new_below[OF fr ext02])
    have bF: "?b \<in> ?F" using mext_next[OF ext1] nx by (simp add: new_blocks_def)
    have kp: "keeps ?F1 ms1 ms2" by (rule later_keeps[OF fr ext1 ext])
    have va: "val_at ?F ms2 (region_ptr (blk, off)) (ity st ty1) v1"
      unfolding region_ptr_def fst_conv snd_conv q[symmetric]
      by (rule val_at_mono[OF val_at_keeps[OF va1 kp] later_sub1[OF ext1 ext]])
    have vh: "var_holds ?F ms2 n CTy_CharPtr (MV_Ptr q)"
      unfolding var_holds_def using lk bF ld by blast
    have ra: "rep_at (fm \<lparr> FM_Foot := ?F \<rparr>) (IS_TyArgs st) ms2 rep ((blk, off), ity st ty1, [])"
      unfolding rep using vh by (simp add: region_ptr_def q)
    have rk: "rep_kind_ok ty1 rep" unfolding rep by simp
    have fr': "frame_rel ?cg' (fm \<lparr> FM_Typing := FM_Typing fm @ [ity st ty1], FM_Regions := FM_Regions fm @ [(blk, off)],
                                    FM_Foot := ?F \<rparr>) ?st1 ms2"
      by (rule frame_rel_bind_const[OF fr2 ty1 vt1 _ Fb va ra rk]) simp
    have nm2: "names_ok ms2 s2" by (rule names_ok_new_var[OF nm1 lnf(2) oth])
    show ?thesis unfolding decl using run ext nm2 fr' by blast
  qed
  then obtain ms2 r where rund: "runs ctx ms1 decl ms2 MO_Normal" and ext12: "mext ms1 ms2"
    and nm2: "names_ok ms2 s2"
    and fr': "frame_rel ?cg' (fm \<lparr> FM_Typing := FM_Typing fm @ [ity st ty1], FM_Regions := FM_Regions fm @ [r],
                                   FM_Foot := FM_Foot fm \<union> new_blocks ms ms2 \<rparr>) ?st1 ms2"
    by blast
  let ?fm' = "fm \<lparr> FM_Typing := FM_Typing fm @ [ity st ty1], FM_Regions := FM_Regions fm @ [r],
                   FM_Foot := FM_Foot fm \<union> new_blocks ms ms2 \<rparr>"
  \<comment> \<open>the body\<close>
  have sz2: "term_szok ?cg' ?st1 t2" unfolding env' szok_bind_const by (rule conjunct2[OF szs])
  from term_simD[OF IH2 low2 fr' nm2 ty2' sz2 ev2] obtain ms3 where
    run2: "runs ctx ms2 S2 ms3 MO_Normal" and ext23: "mext ms2 ms3" and nm3: "names_ok ms3 s'"
    and r2: "res_ok (FM_Foot ?fm' \<union> new_blocks ms2 ms3) ?st1 ms3 e2 ty v"
    by blast
  have ext02: "mext ms ms2" by (rule mext_trans[OF ext1 ext12])
  have ext03: "mext ms ms3" by (rule mext_trans[OF ext02 ext23])
  have Feq: "FM_Foot ?fm' \<union> new_blocks ms2 ms3 = FM_Foot fm \<union> new_blocks ms ms3"
    using new_blocks_Un[OF mext_next[OF ext02] mext_next[OF ext23]] by auto
  have r: "res_ok (FM_Foot fm \<union> new_blocks ms ms3) st ms3 e ty v"
    using res_ok_tyargs[OF tyargs_bind_const, THEN iffD1, OF r2] unfolding e Feq .
  have run: "runs ctx ms S ms3 MO_Normal"
    unfolding S by (rule runs_append[OF run1 runs_append[OF rund run2]])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    using run ext03 nm3 r by blast
qed


section \<open>Default\<close>

(* The zero literal of an integer type, a zeroed pointer variable for an
   extern handle, a zeroed buffer for an aggregate (default_value_rep_zero,
   RepValDefault.thy). *)
lemma term_sim_own_Default: "term_sim_own fuel (CoreTm_Default ty)"
  sorry


section \<open>Sizeof\<close>

(* The sizes of a fixed array are literals; those of a descriptor are loaded
   or copied from it. One dimension gives a u64 value, several a record of
   them in a buffer. *)
lemma term_sim_own_Sizeof:
  assumes IH: "term_sim k t"
  shows "term_sim_own (Suc k) (CoreTm_Sizeof t)"
  sorry

end

end
