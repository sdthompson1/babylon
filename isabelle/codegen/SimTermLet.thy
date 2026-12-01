theory SimTermLet
  imports SimTermStore SimPlaceCast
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

(* A block filled from its start. *)
lemma buf_fill:
  assumes blk: "fmlookup (MM_Blocks mem) b = Some data" and le: "length new \<le> length data"
  obtains m' where "mem_write mem (MP_Addr b 0) new = Some m'"
    and "mem_read m' (MP_Addr b 0) (length new) = Some new"
proof -
  let ?n = "length new" and ?p = "MP_Addr b 0"
  have rng: "ptr_range_ok mem ?p ?n" unfolding ptr_range_ok_def using blk le by simp
  from ptr_range_ok_write[OF rng refl] obtain m' where wr: "mem_write mem ?p new = Some m'" by blast
  from ptr_range_ok_read[OF rng] obtain bs0 where rd0: "mem_read mem ?p ?n = Some bs0" by blast
  have l0: "length bs0 = ?n" by (rule mem_read_length[OF rd0])
  have "mem_read m' ?p ?n = Some (splice 0 new bs0)"
    by (rule mem_read_after_write_sub[OF rd0, of 0 new]) (simp_all add: wr)
  then have rd': "mem_read m' ?p ?n = Some new" using splice_all[of new bs0] l0 by simp
  show thesis by (rule that[OF wr rd'])
qed

(* Zeroing a temporary, for a value that all-zero bytes represent (a
   default value: default_value_rep_zero). Afterwards the temporary is a
   result for the value, and the place is the block of the temporary
   alone: zero bytes hold only null pointers (reach_blocks_zero). *)
lemma zero_temp:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes tv: "temp_var st ms ty tmp b"
    and sz: "eval_size enc ms ne = Some (gsz genv enc (ity st ty))"
    and rep: "\<And>mem. rep_val genv enc hmap mem (ity st ty) v (replicate (gsz genv enc (ity st ty)) (MB_Byte 0))"
  obtains m' where "runs1 ctx ms (MS_Zero (ME_AddrOf tmp) ne) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and "\<And>n. n \<le> b \<Longrightarrow> mextw n ms (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "eval_expr enc (ms \<lparr> MS_Mem := m' \<rparr>) (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr b 0))"
    and "val_at {b} (ms \<lparr> MS_Mem := m' \<rparr>) (MP_Addr b 0) (ity st ty) v"
    and "res_ok {b} st (ms \<lparr> MS_Mem := m' \<rparr>) (temp_result ty tmp) ty v"
proof -
  let ?gty = "ity st ty" and ?n = "gsz genv enc (ity st ty)" and ?p = "MP_Addr b 0"
  let ?z = "replicate ?n (MB_Byte 0)"
  from tv obtain data where
    lk: "MiniCSemantics.lookup_var ms tmp
           = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
    and blk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data" and le: "?n \<le> length data"
    unfolding temp_var_def by blast
  have le': "length ?z \<le> length data" using le by simp
  from buf_fill[OF blk le'] obtain m' where wr: "mem_write (MS_Mem ms) ?p ?z = Some m'"
    and rd0: "mem_read m' ?p (length ?z) = Some ?z"
    by blast
  let ?ms' = "ms \<lparr> MS_Mem := m' \<rparr>"
  have rd': "mem_read (MS_Mem ?ms') ?p ?n = Some ?z" using rd0 by simp
  have lk': "MiniCSemantics.lookup_var ?ms' tmp
           = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
    using lk by simp
  have vb: "var_block (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b) = b"
    by (simp split: option.splits)
  have addr: "eval_expr enc ms (ME_AddrOf tmp) = Some (MV_Ptr ?p)" using lk vb by simp
  have addr': "eval_expr enc ?ms' (ME_AddrOf tmp) = Some (MV_Ptr ?p)" using lk' vb by simp
  have pp: "eval_ptr (MC_Enc ctx) ms (ME_AddrOf tmp) = Some ?p"
    unfolding ctx_enc eval_ptr_def addr by simp
  have sz': "eval_size (MC_Enc ctx) ms ne = Some ?n" unfolding ctx_enc by (rule sz)
  have run: "runs1 ctx ms (MS_Zero (ME_AddrOf tmp) ne) ?ms' MO_Normal"
    by (rule runs1_Zero[OF pp sz' wr])
  have ext: "mextw n ms ?ms'" if "n \<le> b" for n by (rule mextw_write[OF wr that])
  have va: "val_at {b} ?ms' ?p ?gty v"
    by (rule val_atI[OF _ rd' rep]) (simp_all add: reach_blocks_zero[OF venc rep])
  have stb: "stable G ?ms' (ME_AddrOf tmp)" for G by (rule stable_AddrOf[OF lk'])
  have res: "res_ok {b} st ?ms' (temp_result ty tmp) ty v"
  proof (cases "scalar_ty ty")
    case None
    show ?thesis unfolding temp_result_def None option.case
      by (rule res_ok_placeI[OF place_okI[OF addr' va stb] None])
  next
    case (Some cty)
    have sc': "scalar_ty ?gty = Some cty" unfolding scalar_ty_ity[OF Some] by (rule Some)
    from val_at_scalar_load[OF va sc'] obtain mv where sv: "scalar_val hmap v = Some mv"
      and ht: "val_has_ty mv cty" and ld: "mem_load enc (MS_Mem ?ms') cty ?p = Some mv"
      by blast
    have lks: "MiniCSemantics.lookup_var ?ms' tmp = Some (MVar_Scalar cty b)" using lk' Some by simp
    have vh: "var_holds {b} ?ms' tmp cty mv" unfolding var_holds_def using lks ld by simp
    show ?thesis unfolding temp_result_def Some option.case
      by (rule res_ok_scalarI[OF Some sv ht var_holds_eval[OF vh]])
  qed
  show thesis by (rule that[OF run ext addr' va res])
qed

(* The declaration of a temporary and its zeroing. *)
lemma default_temp:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and tf: "temp_for cg hint ty s = Inr ((tmp, decl), s')"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and sz: "\<forall>ms1 :: 'w MState. frame_rel cg fm st ms1
               \<longrightarrow> eval_size enc ms1 ne = Some (gsz genv enc (ity st ty))"
    and rep: "\<And>mem. rep_val genv enc hmap mem (ity st ty) v (replicate (gsz genv enc (ity st ty)) (MB_Byte 0))"
  shows "\<exists>ms'. runs ctx ms [decl, MS_Zero (ME_AddrOf tmp) ne] ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (temp_result ty tmp) ty v
              \<and> (\<exists>q. eval_expr enc ms' (ME_AddrOf tmp) = Some (MV_Ptr q)
                     \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v)"
proof -
  let ?b = "MM_Next (MS_Mem ms)"
  from temp_for_decl[OF fr nm tf wk szk] obtain ms1 where
    run1: "runs ctx ms [decl] ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s'"
    and nx1: "MM_Next (MS_Mem ms1) = Suc ?b" and tv: "temp_var st ms1 ty tmp ?b"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  from zero_temp[OF tv sz[rule_format, OF fr1] rep] obtain m' where
    run2: "runs1 ctx ms1 (MS_Zero (ME_AddrOf tmp) ne) (ms1 \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and mx: "\<And>n. n \<le> ?b \<Longrightarrow> mextw n ms1 (ms1 \<lparr> MS_Mem := m' \<rparr>)"
    and ev: "eval_expr enc (ms1 \<lparr> MS_Mem := m' \<rparr>) (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr ?b 0))"
    and va: "val_at {?b} (ms1 \<lparr> MS_Mem := m' \<rparr>) (MP_Addr ?b 0) (ity st ty) v"
    and res: "res_ok {?b} st (ms1 \<lparr> MS_Mem := m' \<rparr>) (temp_result ty tmp) ty v"
    by blast
  let ?ms2 = "ms1 \<lparr> MS_Mem := m' \<rparr>"
  have ext2: "mext ms ?ms2" by (rule mextw_trans'[OF ext1 mx[OF le_refl]])
  have nm2: "names_ok ?ms2 s'" by (rule names_ok_cong[OF nm1]) simp
  have run: "runs ctx ms [decl, MS_Zero (ME_AddrOf tmp) ne] ?ms2 MO_Normal"
    using runs_append[OF run1 runs_single[OF run2]] by simp
  have nx2: "Suc ?b \<le> MM_Next (MS_Mem ?ms2)" using mextw_next[OF mx[OF le_refl]] nx1 by simp
  have sub: "{?b} \<subseteq> new_blocks ms ?ms2" using nx2 by (auto simp: new_blocks_def)
  have sub': "{?b} \<subseteq> FM_Foot fm \<union> new_blocks ms ?ms2" using sub by blast
  show ?thesis using run ext2 nm2 res_ok_mono[OF res sub'] ev val_at_mono[OF va sub] by blast
qed

(* The default value of a type whose C type is an integer type. *)
lemma default_int:
  assumes "scalar_ty ty = Some (CTy_Int sg b)" and "default_value k st ty = Inr v"
  shows "scalar_val hmap v = Some (MV_Int sg b 0)"
  using assms by (cases k; cases ty) auto

(* The zero literal of an integer type, a zeroed pointer variable for an
   extern handle, a zeroed buffer for an aggregate (default_value_rep_zero,
   RepValDefault.thy). *)
lemma term_sim_own_Default: "term_sim_own fuel (CoreTm_Default ty)"
proof (rule term_sim_ownI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty' v
  assume low: "lower_term cg (CoreTm_Default ty) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and tyd: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Default ty) = Some ty'"
    and sz: "term_szok cg st (CoreTm_Default ty)"
    and ev: "interp_term d fuel st (CoreTm_Default ty) = Inr v"
  from default_typed[OF tyd] have eq: "ty' = ty" and wk: "is_well_kinded (CG_TyEnv cg) ty"
    and rt: "is_runtime_type (CG_TyEnv cg) ty" by simp_all
  from term_all_type[OF sz] tyd eq have szk: "szok st ty" by auto
  let ?gty = "ity st ty"
  \<comment> \<open>the value is the default value of the instantiated type, which zero bytes represent\<close>
  from ev obtain k where fuel: "fuel = Suc k" by (cases fuel) simp_all
  from ev[unfolded fuel] have vp: "value_position st (default_value k st ?gty) = Inr v" by simp
  note dv = value_position_InrD[OF vp]
  have vt: "value_has_type genv v ?gty" by (rule fr_term_typed(1)[OF fr tyd[unfolded eq] ev])
  have wkg: "is_well_kinded genv ?gty" by (rule value_has_type_well_kinded[OF vt genv_wf])
  have mf: "math_free ?gty"
  proof (rule math_free_subst[OF is_runtime_type_math_free[OF rt]])
    fix n t assume "fmlookup (IS_TyArgs st) n = Some t"
    then have "t \<in> fmran' (IS_TyArgs st)" by (rule fmran'I)
    then show "math_free t" using fr_tyargs_math_free[OF fr] by blast
  qed
  have tm: "tables_match st (CG_TyEnv cg)"
    using fr_matches[OF fr] unfolding state_matches_env_def by blast
  have dc: "IS_DataCtors st = TE_DataCtors genv" and dbt: "IS_DataCtorsByType st = TE_DataCtorsByType genv"
    using tm same_tablesD(2,3)[OF fr_tables[OF fr]] unfolding tables_match_def by simp_all
  have rep: "rep_val genv enc hmap mem ?gty v (replicate (gsz genv enc ?gty) (MB_Byte 0))" for mem
    by (rule default_value_rep_zero[where hmap = hmap, OF venc genv_acyclic genv_tables_ok genv_math_free
                                      hmap0 dc dbt wkg mf dv])
  have main: "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v
              \<and> (scalar_ty ty = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
  proof (cases "scalar_ty ty")
    case None
    \<comment> \<open>an aggregate: a zeroed buffer\<close>
    have low': "cg_bind (fresh_name (CG_Fun cg) ''def'')
                  (\<lambda>tmp. cg_return ([MS_DeclBuf tmp (buf_size (cg_size cg ty)),
                                     MS_Zero (ME_AddrOf tmp) (cg_size cg ty)], ME_AddrOf tmp)) s
                = Inr ((S, e), s')"
      using low by (simp add: None)
    from low' obtain tmp s1 where fn0: "fresh_name (CG_Fun cg) ''def'' s = Inr (tmp, s1)"
      and ret: "cg_return ([MS_DeclBuf tmp (buf_size (cg_size cg ty)),
                            MS_Zero (ME_AddrOf tmp) (cg_size cg ty)], ME_AddrOf tmp) s1 = Inr ((S, e), s')"
      by (rule cg_bind_InrE)
    from ret have S: "S = [MS_DeclBuf tmp (buf_size (cg_size cg ty)), MS_Zero (ME_AddrOf tmp) (cg_size cg ty)]"
      and e: "e = ME_AddrOf tmp" and s1: "s1 = s'"
      by simp_all
    note fn = fn0[unfolded s1]
    have tf: "temp_for cg ''def'' ty s = Inr ((tmp, MS_DeclBuf tmp (buf_size (cg_size cg ty))), s')"
      by (simp add: temp_for_def cg_bind_def cg_return_def fn None)
    have es: "\<forall>ms1 :: 'w MState. frame_rel cg fm st ms1
                \<longrightarrow> eval_size enc ms1 (cg_size cg ty) = Some (gsz genv enc ?gty)"
    proof (intro allI impI)
      fix ms1 :: "'w MState" assume fr1: "frame_rel cg fm st ms1"
      show "eval_size enc ms1 (cg_size cg ty) = Some (gsz genv enc ?gty)"
        unfolding eval_size_def eval_int_def eval_cg_size(1)[OF fr1 wk szk] by simp
    qed
    have tr: "temp_result ty tmp = ME_AddrOf tmp" unfolding temp_result_def None by simp
    from default_temp[OF fr nm tf wk szk es rep, unfolded tr]
    show ?thesis unfolding S e by blast
  next
    case (Some cty)
    show ?thesis
    proof (cases "\<exists>sg b. cty = CTy_Int sg b")
      case True
      \<comment> \<open>an integer type (or bool): the literal 0\<close>
      then obtain sg b where cty: "cty = CTy_Int sg b" by blast
      from low Some cty have S: "S = []" and e: "e = ME_Int sg b 0" and s': "s' = s"
        by (simp_all add: cg_return_def)
      have sv: "scalar_val hmap v = Some (MV_Int sg b 0)"
        by (rule default_int[OF Some[unfolded cty] dv[unfolded scalar_ty_ity[OF Some]]])
      have r: "res_ok (FM_Foot fm) st ms e ty v"
        unfolding e by (rule res_ok_scalarI[OF Some[unfolded cty] sv]) simp_all
      from term_res_nil[OF r nm] show ?thesis unfolding S s' using Some by auto
    next
      case False
      \<comment> \<open>an extern handle: a zeroed pointer variable\<close>
      with Some have cty: "cty = CTy_VoidPtr" by (cases ty) auto
      have low': "cg_bind (fresh_name (CG_Fun cg) ''null'')
                    (\<lambda>tmp. cg_return ([MS_DeclScalar tmp CTy_VoidPtr, MS_Zero (ME_AddrOf tmp) ME_PtrSize],
                                      ME_Var tmp)) s
                  = Inr ((S, e), s')"
        using low by (simp add: Some cty)
      from low' obtain tmp s1 where fn0: "fresh_name (CG_Fun cg) ''null'' s = Inr (tmp, s1)"
        and ret: "cg_return ([MS_DeclScalar tmp CTy_VoidPtr, MS_Zero (ME_AddrOf tmp) ME_PtrSize], ME_Var tmp) s1
                  = Inr ((S, e), s')"
        by (rule cg_bind_InrE)
      from ret have S: "S = [MS_DeclScalar tmp CTy_VoidPtr, MS_Zero (ME_AddrOf tmp) ME_PtrSize]"
        and e: "e = ME_Var tmp" and s1: "s1 = s'"
        by simp_all
      note fn = fn0[unfolded s1]
      have tf: "temp_for cg ''null'' ty s = Inr ((tmp, MS_DeclScalar tmp CTy_VoidPtr), s')"
        by (simp add: temp_for_def cg_bind_def cg_return_def fn Some cty)
      have w: "gsz genv enc ?gty = enc_ptr_size enc"
        unfolding scalar_ty_ity[OF Some] using scalar_ty_width[OF Some, of enc genv] cty by simp
      have es: "\<forall>ms1 :: 'w MState. frame_rel cg fm st ms1
                  \<longrightarrow> eval_size enc ms1 ME_PtrSize = Some (gsz genv enc ?gty)"
        unfolding w by (simp add: eval_size_def eval_int_def)
      have tr: "temp_result ty tmp = ME_Var tmp" unfolding temp_result_def Some by simp
      from default_temp[OF fr nm tf wk szk es rep, unfolded tr]
      show ?thesis unfolding S e using Some by auto
    qed
  qed
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty' v
              \<and> (scalar_ty ty' = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty') v))"
    unfolding eq by (rule main)
qed


end


section \<open>Sizeof: the type and the value of the sizes\<close>

(* A case distinction on a list with one element, as lower_term makes it on
   the dimensions. *)
lemma case_single:
  "(case xs of [x] \<Rightarrow> f x | _ \<Rightarrow> g) = (if length xs = 1 then f (hd xs) else g)"
  by (auto split: list.splits)

(* With several dimensions (or none), the sizes are a record of u64. *)
lemma sizeof_type_several:
  "length dims \<noteq> 1 \<Longrightarrow> sizeof_type dims
     = CoreTy_Record (zip (tuple_field_names (length dims)) (replicate (length dims) u64_type))"
  by (cases dims rule: sizeof_type.cases) simp_all

lemma array_size_several:
  "length sizes \<noteq> 1 \<Longrightarrow> array_size_to_value sizes
     = CV_Record (zip (tuple_field_names (length sizes)) (map (CV_FiniteInt Unsigned IntBits_64) sizes))"
  by (cases sizes rule: array_size_to_value.cases) simp_all

(* The type of the sizes has no type variable. *)
lemma subst_sizeof_type: "apply_subst \<sigma> (sizeof_type dims) = sizeof_type dims"
proof (cases "length dims = 1")
  case True
  then obtain d0 where "dims = [d0]" by (cases dims) auto
  then show ?thesis by (simp add: u64_type_def)
next
  case False
  show ?thesis unfolding sizeof_type_several[OF False]
    by (simp add: zip_map2[symmetric] u64_type_def)
qed

lemma sizeof_type_complete: "is_complete_type (sizeof_type dims)"
proof (cases "length dims = 1")
  case True
  then obtain d0 where "dims = [d0]" by (cases dims) auto
  then show ?thesis by (simp add: u64_type_def)
next
  case False
  show ?thesis unfolding sizeof_type_several[OF False]
    by (auto simp: list_all_iff u64_type_def dest!: set_zip_rightD)
qed

lemma array_size_not_allocated: "\<not> is_allocated ea (array_size_to_value sizes)"
proof (cases "length sizes = 1")
  case True
  then obtain x where "sizes = [x]" by (cases sizes) auto
  then show ?thesis by simp
next
  case False
  show ?thesis unfolding array_size_several[OF False]
    by (auto simp: list_ex_iff dest!: set_zip_rightD)
qed

(* The layout of a record of u64 fields. *)
lemma u64_fields_size:
  assumes "length names = k"
  shows "sum_list (map (\<lambda>fld. type_size env P' sz (snd fld)) (zip names (replicate k u64_type))) = 8 * k"
proof -
  have "map (\<lambda>fld. type_size env P' sz (snd fld)) (zip names (replicate k u64_type))
        = map (type_size env P' sz) (map snd (zip names (replicate k u64_type)))"
    by simp
  also have "\<dots> = replicate k 8" using assms by (simp add: map_snd_zip u64_type_def)
  finally show ?thesis by (simp add: sum_list_replicate)
qed

lemma u64_field_offset:
  assumes len: "length names = k" and dist: "distinct names" and i: "i < k"
  shows "field_offset env P' sz (zip names (replicate k u64_type)) (names ! i) = 8 * i"
proof -
  let ?flds = "zip names (replicate k u64_type)"
  have lf: "length ?flds = k" using len by simp
  have fi: "?flds ! i = (names ! i, u64_type)" using i len by simp
  have split: "?flds = take i ?flds @ (names ! i, u64_type) # drop (Suc i) ?flds"
    using id_take_nth_drop[of i ?flds] i lf fi by simp
  have tk: "take i ?flds = zip (take i names) (replicate i u64_type)"
    using i by (simp add: take_zip min_def)
  have notin: "names ! i \<notin> fst ` set (take i ?flds)"
  proof
    assume "names ! i \<in> fst ` set (take i ?flds)"
    then have "names ! i \<in> set (take i names)" unfolding tk by (auto dest: set_zip_leftD)
    then obtain j where j: "j < i" and e: "names ! j = names ! i"
      using i len by (auto simp: in_set_conv_nth)
    with dist i len show False by (simp add: nth_eq_iff_index_eq)
  qed
  have "field_offset env P' sz ?flds (names ! i)
        = sum_list (map (\<lambda>fld. type_size env P' sz (snd fld)) (take i ?flds))"
    by (rule field_offset_split[OF split notin])
  also have "\<dots> = 8 * i" unfolding tk by (rule u64_fields_size) (use i len in simp)
  finally show ?thesis .
qed

context codegen_sim
begin

lemma gsz_sizeof_several:
  assumes "length dims \<noteq> 1"
  shows "gsz genv enc (sizeof_type dims) = 8 * length dims"
  unfolding sizeof_type_several[OF assms] type_size_simps
  by (rule u64_fields_size) (simp add: tuple_field_names_def)

(* Bytes that hold the sizes, eight bytes each, represent the record of the
   sizes. *)
lemma sizes_record_rep:
  assumes len: "length bs = 8 * length sizes"
    and el: "\<And>k. k < length sizes \<Longrightarrow> slice (8 * k) 8 bs = encode_val enc (MV_U64 (sizes ! k))"
    and sv: "sizes_valid sizes"
  shows "rep_val genv enc hmap mem
           (CoreTy_Record (zip (tuple_field_names (length sizes)) (replicate (length sizes) u64_type)))
           (CV_Record (zip (tuple_field_names (length sizes)) (map (CV_FiniteInt Unsigned IntBits_64) sizes))) bs"
proof (rule rep_val_Record_I)
  let ?n = "length sizes"
  let ?names = "tuple_field_names ?n"
  let ?ftys = "zip ?names (replicate ?n u64_type)"
  let ?fvs = "zip ?names (map (CV_FiniteInt Unsigned IntBits_64) sizes)"
  have ln: "length ?names = ?n" by (simp add: tuple_field_names_def)
  have dist: "distinct ?names" by (rule distinct_tuple_field_names)
  show "distinct (map fst ?ftys)" using ln dist by simp
  show "length bs = gsz genv enc (CoreTy_Record ?ftys)"
    unfolding len type_size_simps by (rule u64_fields_size[OF ln, symmetric])
  show "length ?fvs = length ?ftys" using ln by simp
  fix i assume "i < length ?ftys"
  then have i: "i < ?n" using ln by simp
  have fi: "?ftys ! i = (?names ! i, u64_type)" using i ln by simp
  have vi: "?fvs ! i = (?names ! i, CV_FiniteInt Unsigned IntBits_64 (sizes ! i))" using i ln by simp
  have off: "field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ?ftys (?names ! i) = 8 * i"
    by (rule u64_field_offset[OF ln dist i])
  have ht: "val_has_ty (MV_U64 (sizes ! i)) CTy_U64"
    using sv i unfolding sizes_valid_def list_all_length by simp
  have r: "rep_val genv enc hmap mem u64_type (CV_FiniteInt Unsigned IntBits_64 (sizes ! i))
             (slice (8 * i) (gsz genv enc u64_type) bs)"
    using ht by (simp add: u64_type_def el[OF i])
  show "fst (?fvs ! i) = fst (?ftys ! i)
        \<and> rep_val genv enc hmap mem (snd (?ftys ! i)) (snd (?fvs ! i))
            (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ?ftys (fst (?ftys ! i)))
                   (gsz genv enc (snd (?ftys ! i))) bs)"
    unfolding fi vi fst_conv snd_conv off using r by simp
qed

(* The buffer of the sizes as a result: when the buffer tmp (a block that
   the term's statements allocated) holds the sizes, its address is the
   place of the value of the Sizeof, and the place is the term's own. *)
lemma sizeof_buf_finish:
  fixes st :: "'w InterpState" and ms ms2 :: "'w MState"
  assumes run: "runs ctx ms S ms2 MO_Normal" and ext: "mext ms ms2" and nm2: "names_ok ms2 s'"
    and bnew: "b \<in> new_blocks ms ms2"
    and lk: "MiniCSemantics.lookup_var ms2 tmp = Some (MVar_Buf b)"
    and rd: "mem_read (MS_Mem ms2) (MP_Addr b 0) (8 * length sizes) = Some bs"
    and el: "\<And>k. k < length sizes \<Longrightarrow> slice (8 * k) 8 bs = encode_val enc (MV_U64 (sizes ! k))"
    and sv: "sizes_valid sizes" and lenS: "length sizes = length dims" and n1: "length dims \<noteq> 1"
    and vt: "value_has_type genv (array_size_to_value sizes) (sizeof_type dims)"
  shows "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (ME_AddrOf tmp)
                    (sizeof_type dims) (array_size_to_value sizes)
              \<and> (scalar_ty (sizeof_type dims) = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' (ME_AddrOf tmp) = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st (sizeof_type dims))
                             (array_size_to_value sizes)))"
proof -
  let ?ty = "sizeof_type dims" and ?v = "array_size_to_value sizes"
  have n1': "length sizes \<noteq> 1" using n1 lenS by simp
  have tyR: "?ty = CoreTy_Record (zip (tuple_field_names (length sizes)) (replicate (length sizes) u64_type))"
    unfolding sizeof_type_several[OF n1] lenS ..
  have len: "length bs = 8 * length sizes" by (rule mem_read_length[OF rd])
  have rep: "rep_val genv enc hmap (MS_Mem ms2) ?ty ?v bs"
    unfolding tyR array_size_several[OF n1'] by (rule sizes_record_rep[OF len el sv])
  have nr: "reach_blocks genv enc (MS_Mem ms2) ?ty ?v bs = {}"
    by (rule unallocated_reach_empty[OF venc payloads rep vt sizeof_type_complete array_size_not_allocated])
  have gs: "gsz genv enc ?ty = 8 * length sizes" unfolding gsz_sizeof_several[OF n1] lenS ..
  have va: "val_at (new_blocks ms ms2) ms2 (MP_Addr b 0) ?ty ?v"
    by (rule val_atI[OF _ rd[folded gs] rep]) (simp_all add: nr bnew)
  have ity: "ity st ?ty = ?ty" by (rule subst_sizeof_type)
  have addr: "eval_expr enc ms2 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr b 0))" using lk by simp
  have stb: "stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 (ME_AddrOf tmp)" by (rule stable_AddrOf[OF lk])
  have sc: "scalar_ty ?ty = None" unfolding tyR by simp
  have va': "val_at (new_blocks ms ms2) ms2 (MP_Addr b 0) (ity st ?ty) ?v" unfolding ity by (rule va)
  have po: "place_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 (ME_AddrOf tmp) ?ty ?v"
    by (rule place_okI[OF addr _ stb]) (rule val_at_mono[OF va'], simp)
  show ?thesis using run ext nm2 res_ok_placeI[OF po sc] addr va' by blast
qed


section \<open>Sizeof: the sizes in a descriptor and in a buffer\<close>

(* The address of the size of dimension k in a descriptor at q. *)
lemma desc_dim_addr:
  fixes ms :: "'w MState"
  assumes ep: "eval_expr enc ms p = Some (MV_Ptr q)" and sp: "stable F ms p" and pin: "ptr_in F q"
    and rd: "mem_read (MS_Mem ms) q (desc_size (enc_ptr_size enc) n) = Some bs"
    and fit: "desc_size (enc_ptr_size enc) n < u64_max" and k: "k < n"
  shows "eval_expr enc ms (CodeGenEnv.ptr_add p (dim_off k))
         = Some (MV_Ptr (ptr_off q (desc_dim_offset (enc_ptr_size enc) k)))"
    and "stable F ms (CodeGenEnv.ptr_add p (dim_off k))"
proof -
  let ?ps = "enc_ptr_size enc"
  let ?o = "desc_dim_offset ?ps k"
  have bnd: "?o + 8 \<le> desc_size ?ps n" by (rule desc_dim_offset_bound[OF k])
  have lt: "?ps + 8 * k < u64_max" using bnd fit by (simp add: desc_dim_offset_def)
  have e1: "eval_expr enc ms ME_PtrSize = Some (MV_U64 (int ?ps))" by simp
  have e2: "eval_expr enc ms (u64_lit (8 * k)) = Some (MV_U64 (int (8 * k)))"
    by (rule eval_u64_lit_Some) (use lt in simp)
  have eof: "eval_expr enc ms (dim_off k) = Some (MV_U64 (int ?o))"
    unfolding dim_off_def desc_dim_offset_def by (rule eval_e_add[OF e1 e2 lt])
  have sof: "stable F ms (dim_off k)" unfolding dim_off_def e_fold2_def by (simp add: stable_Binop)
  have le: "?o \<le> desc_size ?ps n" using bnd by simp
  show "eval_expr enc ms (CodeGenEnv.ptr_add p (dim_off k)) = Some (MV_Ptr (ptr_off q ?o))"
    by (rule eval_cg_ptr_add[OF ep eof rd le])
  show "stable F ms (CodeGenEnv.ptr_add p (dim_off k))"
    by (rule stable_ptr_add[OF sp sof ep pin])
qed

(* The size of dimension k, loaded from a descriptor at q. *)
lemma desc_dim_load:
  fixes ms :: "'w MState"
  assumes ep: "eval_expr enc ms p = Some (MV_Ptr q)" and sp: "stable F ms p" and pin: "ptr_in F q"
    and rd: "mem_read (MS_Mem ms) q (desc_size (enc_ptr_size enc) n) = Some bs"
    and fit: "desc_size (enc_ptr_size enc) n < u64_max"
    and ddo: "desc_dims_ok enc sizes bs" and sv: "sizes_valid sizes" and len: "length sizes = n"
    and k: "k < n"
  shows "eval_expr enc ms (ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k))) = Some (MV_U64 (sizes ! k))"
    and "stable F ms (ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k)))"
proof -
  let ?ps = "enc_ptr_size enc"
  let ?o = "desc_dim_offset ?ps k"
  note a = desc_dim_addr[OF ep sp pin rd fit k]
  have k': "k < length sizes" using k len by simp
  have bnd: "?o + 8 \<le> desc_size ?ps n" by (rule desc_dim_offset_bound[OF k])
  have rdk: "mem_read (MS_Mem ms) (ptr_off q ?o) 8 = Some (slice ?o 8 bs)"
    by (rule mem_read_sub[OF rd bnd])
  have fits: "val_has_ty (MV_U64 (sizes ! k)) CTy_U64"
    using sv k' unfolding sizes_valid_def list_all_length by simp
  have sl: "slice ?o 8 bs = encode_val enc (MV_U64 (sizes ! k))"
    using ddo k' unfolding desc_dims_ok_def by blast
  have "mem_load enc (MS_Mem ms) CTy_U64 (ptr_off q ?o) = decode_val enc CTy_U64 (slice ?o 8 bs)"
    unfolding mem_load_def using rdk by simp
  also have "\<dots> = Some (MV_U64 (sizes ! k))"
    unfolding sl by (rule decode_val_encode_val[OF venc fits])
  finally have ld: "mem_load enc (MS_Mem ms) CTy_U64 (ptr_off q ?o) = Some (MV_U64 (sizes ! k))" .
  show "eval_expr enc ms (ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k))) = Some (MV_U64 (sizes ! k))"
    using a(1) ld by simp
  show "stable F ms (ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off k)))"
    by (rule stable_Load[OF a(2) a(1)]) (simp add: pin)
qed

(* The declaration of the buffer of the sizes: one new block of 8 n bytes. *)
lemma sz_buf_decl:
  fixes ms :: "'w MState"
  assumes nm: "names_ok ms s" and fn: "fresh_name (CG_Fun cg) hint s = Inr (tmp, s')"
    and pos: "0 < n" and fit: "8 * n < u64_max"
  obtains ms1 where "runs ctx ms [MS_DeclBuf tmp (u64_lit (8 * n))] ms1 MO_Normal"
    and "mext ms ms1" and "names_ok ms1 s'"
    and "MM_Next (MS_Mem ms1) = Suc (MM_Next (MS_Mem ms))"
    and "MiniCSemantics.lookup_var ms1 tmp = Some (MVar_Buf (MM_Next (MS_Mem ms)))"
    and "fmlookup (MM_Blocks (MS_Mem ms1)) (MM_Next (MS_Mem ms)) = Some (replicate (8 * n) MB_Undef)"
proof -
  note f = fresh_name_Inr[OF fn]
  have fresh: "MiniCSemantics.lookup_var ms tmp = None" by (rule names_ok_fresh[OF nm f(1)])
  have ev: "eval_expr (MC_Enc ctx) ms (u64_lit (8 * n)) = Some (MV_U64 (int (8 * n)))"
    by (rule eval_u64_lit_Some[OF fit])
  have sz: "eval_size (MC_Enc ctx) ms (u64_lit (8 * n)) = Some (8 * n)"
    unfolding eval_size_def eval_int_def ev by simp
  have nz: "8 * n \<noteq> 0" using pos by simp
  let ?ms1 = "declare_var ms tmp MVar_Buf (8 * n)"
  have run: "runs ctx ms [MS_DeclBuf tmp (u64_lit (8 * n))] ?ms1 MO_Normal"
    by (rule runs_decl_buf(1)[OF fresh sz nz])
  show thesis
    by (rule that[OF run mext_declare[OF fresh] names_ok_declare[OF nm f(2)]])
       (simp_all add: lookup_var_declare)
qed

(* The stores of the sizes of a fixed array in the buffer tmp (block b):
   after the first i of them, the first i sizes are in place. Nothing but
   block b is written. *)
lemma sizes_stores_run:
  fixes ms :: "'w MState"
  assumes lk: "MiniCSemantics.lookup_var ms tmp = Some (MVar_Buf b)"
    and rd: "mem_read (MS_Mem ms) (MP_Addr b 0) (8 * length dims) = Some bs"
    and fit: "8 * length dims < u64_max"
    and dm: "\<forall>k < length dims. dim_size (dims ! k) < u64_max"
  shows "i \<le> length dims \<Longrightarrow>
    \<exists>ms' bs'. runs ctx ms (map (\<lambda>k. MS_Store CTy_U64 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (u64_lit (8 * k)))
                                             (u64_lit (dim_size (dims ! k)))) [0..<i]) ms' MO_Normal
       \<and> mextw b ms ms' \<and> MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms
       \<and> mem_read (MS_Mem ms') (MP_Addr b 0) (8 * length dims) = Some bs'
       \<and> (\<forall>k < i. slice (8 * k) 8 bs' = encode_val enc (MV_U64 (int (dim_size (dims ! k)))))"
proof (induction i)
  case 0
  show ?case using rd by (intro exI[of _ ms] exI[of _ bs]) simp
next
  case (Suc i)
  let ?D = "8 * length dims"
  let ?f = "\<lambda>k. MS_Store CTy_U64 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (u64_lit (8 * k))) (u64_lit (dim_size (dims ! k)))"
  let ?o = "8 * i"
  let ?v = "MV_U64 (int (dim_size (dims ! i)))"
  from Suc.prems have i: "i < length dims" by simp
  from Suc.IH i obtain ms1 bs1 where run1: "runs ctx ms (map ?f [0..<i]) ms1 MO_Normal"
    and ext1: "mextw b ms ms1" and lk1: "MiniCSemantics.lookup_var ms1 = MiniCSemantics.lookup_var ms"
    and rd1: "mem_read (MS_Mem ms1) (MP_Addr b 0) ?D = Some bs1"
    and dims1: "\<forall>k < i. slice (8 * k) 8 bs1 = encode_val enc (MV_U64 (int (dim_size (dims ! k))))"
    by auto
  have len1: "length bs1 = ?D" by (rule mem_read_length[OF rd1])
  have bnd: "?o + 8 \<le> ?D" using i by simp
  have lt: "8 * i < u64_max" using bnd fit by simp
  have ep: "eval_expr enc ms1 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr b 0))" using lk lk1 by simp
  have eof: "eval_expr enc ms1 (u64_lit (8 * i)) = Some (MV_U64 (int ?o))"
    by (rule eval_u64_lit_Some[OF lt])
  have le: "?o \<le> ?D" using bnd by simp
  have "eval_expr enc ms1 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (u64_lit (8 * i)))
        = Some (MV_Ptr (ptr_off (MP_Addr b 0) ?o))"
    by (rule eval_cg_ptr_add[OF ep eof rd1 le])
  hence ea: "eval_expr enc ms1 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (u64_lit (8 * i))) = Some (MV_Ptr (MP_Addr b ?o))"
    by simp
  have ev: "eval_expr enc ms1 (u64_lit (dim_size (dims ! i))) = Some ?v"
    by (rule eval_u64_lit_Some[OF dm[rule_format, OF i]])
  have ht: "val_has_ty ?v CTy_U64" using dm[rule_format, OF i] by (simp add: u64_max_def)
  have le8: "?o + ty_width enc CTy_U64 \<le> ?D" using bnd by simp
  from run_store_buf[OF ea ev ht rd1 le8] obtain m' where
    run2: "runs1 ctx ms1 (?f i) (ms1 \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and w: "mem_write (MS_Mem ms1) (MP_Addr b ?o) (encode_val enc ?v) = Some m'"
    and rd2: "mem_read m' (MP_Addr b 0) ?D = Some (splice ?o (encode_val enc ?v) bs1)"
    by blast
  let ?ms2 = "ms1 \<lparr> MS_Mem := m' \<rparr>" and ?bs2 = "splice ?o (encode_val enc ?v) bs1"
  have lenv: "length (encode_val enc ?v) = 8" using length_encode_val[OF venc ht] by simp
  have run: "runs ctx ms (map ?f [0..<Suc i]) ?ms2 MO_Normal"
    using runs_snoc[OF run1 run2] by simp
  have ext: "mextw b ms ?ms2" by (rule mextw_trans'[OF ext1 mextw_write[OF w le_refl]])
  have lk2: "MiniCSemantics.lookup_var ?ms2 = MiniCSemantics.lookup_var ms" using lk1 by simp
  have rd2': "mem_read (MS_Mem ?ms2) (MP_Addr b 0) ?D = Some ?bs2" using rd2 by simp
  have dims2: "\<forall>k < Suc i. slice (8 * k) 8 ?bs2 = encode_val enc (MV_U64 (int (dim_size (dims ! k))))"
  proof (intro allI impI)
    fix k assume k: "k < Suc i"
    show "slice (8 * k) 8 ?bs2 = encode_val enc (MV_U64 (int (dim_size (dims ! k))))"
    proof (cases "k = i")
      case True
      have "slice ?o (length (encode_val enc ?v)) ?bs2 = encode_val enc ?v"
        by (rule slice_splice_same) (use lenv len1 bnd in simp)
      thus ?thesis unfolding True lenv .
    next
      case False
      with k have ki: "k < i" by simp
      have "slice (8 * k) 8 ?bs2 = slice (8 * k) 8 bs1"
        by (rule slice_splice_before) (use ki len1 bnd in simp_all)
      thus ?thesis using dims1 ki by simp
    qed
  qed
  show ?case using run ext lk2 rd2' dims2 by blast
qed


section \<open>Sizeof\<close>

(* The sizes of a fixed array are literals; those of a descriptor are loaded
   or copied from it. One dimension gives a u64 value, several a record of
   them in a buffer. *)
lemma term_sim_own_Sizeof:
  assumes IH: "term_sim k t"
  shows "term_sim_own (Suc k) (CoreTm_Sizeof t)"
proof (rule term_sim_ownI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_Sizeof t) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Sizeof t) = Some ty"
    and sz: "term_szok cg st (CoreTm_Sizeof t)"
    and ev: "interp_term d (Suc k) st (CoreTm_Sizeof t) = Inr v"
  have "\<exists>ety dims. core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Array ety dims)
                   \<and> ty = sizeof_type dims"
    by (rule sizeof_typed[OF ty]) blast
  then obtain ety dims where ty1: "core_term_type (CG_TyEnv cg) NotGhost t = Some (CoreTy_Array ety dims)"
    and tyeq: "ty = sizeof_type dims" by blast
  let ?aty = "CoreTy_Array ety dims"
  let ?n = "length dims"
  let ?ps = "enc_ptr_size enc"
  note sz1 = term_all_Sizeof[OF sz]
  from term_all_type[OF sz] ty have szk: "szok st ty" by auto
  from term_all_type[OF sz1] ty1 have szk1: "szok st ?aty" by auto
  have wk1: "is_well_kinded (CG_TyEnv cg) ?aty" by (rule fr_type_wk[OF fr ty1])
  then have wkd: "array_dims_well_kinded dims" by simp
  then have ne: "dims \<noteq> []" unfolding array_dims_well_kinded_def by simp
  \<comment> \<open>the value: the sizes of the array\<close>
  from ev obtain al sizes elems where ev1: "interp_term d k st t = Inr (CV_Array al sizes elems)"
    and v: "v = array_size_to_value sizes"
    by (auto split: sum.splits CoreValue.splits)
  have vt1: "value_has_type genv (CV_Array al sizes elems) (CoreTy_Array (ity st ety) dims)"
    using fr_term_typed(1)[OF fr ty1 ev1] by simp
  then have smd: "sizes_match_dims sizes dims" and fms: "fmap_matches_sizes sizes elems" by simp_all
  have sv: "sizes_valid sizes" using fms unfolding fmap_matches_sizes_def by simp
  have lenS: "length sizes = ?n" by (rule sizes_match_dims_length[OF smd])
  have ityeq: "ity st ty = sizeof_type dims" unfolding tyeq by (rule subst_sizeof_type)
  have vt: "value_has_type genv (array_size_to_value sizes) (sizeof_type dims)"
    using fr_term_typed(1)[OF fr ty ev] unfolding v ityeq .
  have fit8: "8 * ?n < u64_max" if n1: "?n \<noteq> 1"
    using gsz_fits[OF szk] unfolding ityeq gsz_sizeof_several[OF n1] .
  have pos: "0 < ?n" using ne by simp
  have main: "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e (sizeof_type dims) (array_size_to_value sizes)
              \<and> (scalar_ty (sizeof_type dims) = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st (sizeof_type dims))
                             (array_size_to_value sizes)))"
  proof (cases "dims_all_fixed dims")
    case fx: True
    \<comment> \<open>a fixed array: the sizes are those of the type\<close>
    note fd = fixed_dims_sizes[OF wkd fx]
    have szs: "sizes = map (\<lambda>d. int (dim_size d)) dims"
      unfolding fd(1) by (rule sizes_match_dims_fixed[OF smd fx])
    show ?thesis
    proof (cases "?n = 1")
      case True
      then obtain d0 where d0: "dims = [d0]" by (cases dims) auto
      from low ty1 fx have S: "S = []" and e: "e = u64_lit (dim_size d0)" and s': "s' = s"
        unfolding d0 by (auto simp: ty_of_Inr elim!: cg_bind_InrE)
      have dm: "dim_size d0 < u64_max" using fd(3) unfolding d0 by simp
      have sc: "scalar_ty (sizeof_type dims) = Some CTy_U64" unfolding d0 by (simp add: u64_type_def)
      have vv: "array_size_to_value sizes = CV_FiniteInt Unsigned IntBits_64 (int (dim_size d0))"
        unfolding szs d0 by simp
      have ht: "val_has_ty (MV_U64 (int (dim_size d0))) CTy_U64" using dm by (simp add: u64_max_def)
      have r: "res_ok (FM_Foot fm) st ms e (sizeof_type dims) (array_size_to_value sizes)"
        unfolding e vv
        by (rule res_ok_scalarI[OF sc _ ht eval_u64_lit_Some[OF dm]]) simp_all
      from term_res_nil[OF r nm] show ?thesis unfolding S s' using sc by auto
    next
      case n1: False
      \<comment> \<open>several dimensions: a buffer, and one store for each size\<close>
      from low ty1 fx n1 obtain tmp where fn: "fresh_name (CG_Fun cg) ''sz'' s = Inr (tmp, s')"
        and S: "S = [MS_DeclBuf tmp (u64_lit (8 * ?n))]
                    @ map (\<lambda>k. MS_Store CTy_U64 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (u64_lit (8 * k)))
                                        (u64_lit (dim_size (dims ! k)))) [0..<?n]"
        and e: "e = ME_AddrOf tmp"
        by (auto simp: ty_of_Inr case_single elim!: cg_bind_InrE)
      let ?b = "MM_Next (MS_Mem ms)"
      from sz_buf_decl[OF nm fn pos fit8[OF n1]] obtain ms1 where
        run1: "runs ctx ms [MS_DeclBuf tmp (u64_lit (8 * ?n))] ms1 MO_Normal"
        and ext1: "mext ms ms1" and nm1: "names_ok ms1 s'"
        and nx1: "MM_Next (MS_Mem ms1) = Suc ?b"
        and lk1: "MiniCSemantics.lookup_var ms1 tmp = Some (MVar_Buf ?b)"
        and blk1: "fmlookup (MM_Blocks (MS_Mem ms1)) ?b = Some (replicate (8 * ?n) MB_Undef)"
        by blast
      from mem_read_block[OF blk1, of 0 "8 * ?n"] obtain bs0 where
        rd1: "mem_read (MS_Mem ms1) (MP_Addr ?b 0) (8 * ?n) = Some bs0" by simp
      from sizes_stores_run[OF lk1 rd1 fit8[OF n1] fd(3) le_refl] obtain ms2 bs2 where
        run2: "runs ctx ms1 (map (\<lambda>k. MS_Store CTy_U64 (CodeGenEnv.ptr_add (ME_AddrOf tmp) (u64_lit (8 * k)))
                                        (u64_lit (dim_size (dims ! k)))) [0..<?n]) ms2 MO_Normal"
        and ext2: "mextw ?b ms1 ms2"
        and lk2: "MiniCSemantics.lookup_var ms2 = MiniCSemantics.lookup_var ms1"
        and rd2: "mem_read (MS_Mem ms2) (MP_Addr ?b 0) (8 * ?n) = Some bs2"
        and el2: "\<forall>k < ?n. slice (8 * k) 8 bs2 = encode_val enc (MV_U64 (int (dim_size (dims ! k))))"
        by blast
      have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
      have ext: "mext ms ms2" by (rule mextw_trans'[OF ext1 ext2])
      have nm2: "names_ok ms2 s'" by (rule names_ok_cong[OF nm1 lk2])
      have bnew: "?b \<in> new_blocks ms ms2" using mextw_next[OF ext2] nx1 by (simp add: new_blocks_def)
      have lk2': "MiniCSemantics.lookup_var ms2 tmp = Some (MVar_Buf ?b)" unfolding lk2 by (rule lk1)
      have el: "slice (8 * k) 8 bs2 = encode_val enc (MV_U64 (sizes ! k))" if "k < length sizes" for k
        using el2 that unfolding szs by simp
      show ?thesis unfolding e
        by (rule sizeof_buf_finish[OF run ext nm2 bnew lk2' rd2[folded lenS] el sv lenS n1 vt])
    qed
  next
    case nfx: False
    \<comment> \<open>a descriptor: the sizes are read at the place of the operand\<close>
    from low ty1 nfx obtain S1 p s1 where low1: "lower_term cg t s = Inr ((S1, p), s1)"
      and rest: "(case dims of [d0] \<Rightarrow> cg_return (S1, ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off 0)))
                  | _ \<Rightarrow> cg_bind (fresh_name (CG_Fun cg) ''sz'')
                         (\<lambda>tmp. cg_return (S1 @ [MS_DeclBuf tmp (u64_lit (8 * ?n)),
                                                   MS_Copy (ME_AddrOf tmp) (CodeGenEnv.ptr_add p (dim_off 0))
                                                           (u64_lit (8 * ?n))],
                                           ME_AddrOf tmp))) s1 = Inr ((S, e), s')"
      by (auto simp: ty_of_Inr elim!: cg_bind_InrE split: prod.splits)
    from term_simD[OF IH low1 fr nm ty1 sz1 ev1] obtain ms1 where
      run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
      and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 p ?aty (CV_Array al sizes elems)"
      by blast
    let ?F = "FM_Foot fm \<union> new_blocks ms ms1"
    have sc1: "scalar_ty ?aty = None" by simp
    note po1 = res_ok_placeD[OF r1 sc1]
    have gs: "gsz genv enc (ity st ?aty) = desc_size ?ps ?n" using nfx by simp
    have dfit: "desc_size ?ps ?n < u64_max" using gsz_fits[OF szk1] unfolding gs .
    \<comment> \<open>the descriptor, in a state ms2 that keeps what the place depends on\<close>
    have desc: "\<exists>q bs. eval_expr enc ms2 p = Some (MV_Ptr q) \<and> stable ?F ms2 p \<and> ptr_in ?F q
                  \<and> mem_read (MS_Mem ms2) q (desc_size ?ps ?n) = Some bs \<and> desc_dims_ok enc sizes bs"
      if kp: "keeps ?F ms1 ms2" for ms2 :: "'w MState"
    proof -
      from place_ok_keeps[OF po1 kp] obtain q where ep: "eval_expr enc ms2 p = Some (MV_Ptr q)"
        and va: "val_at ?F ms2 q (ity st ?aty) (CV_Array al sizes elems)" and stp: "stable ?F ms2 p"
        by (rule place_okE)
      from va obtain bs where pin: "ptr_in ?F q"
        and rd: "mem_read (MS_Mem ms2) q (gsz genv enc (ity st ?aty)) = Some bs"
        and rep: "rep_val genv enc hmap (MS_Mem ms2) (ity st ?aty) (CV_Array al sizes elems) bs"
        unfolding val_at_def by blast
      have rep': "rep_val genv enc hmap (MS_Mem ms2) (CoreTy_Array (ity st ety) dims) (CV_Array al sizes elems) bs"
        using rep by simp
      have ddo: "desc_dims_ok enc sizes bs" by (rule rep_val_Desc_E[OF rep' nfx])
      show ?thesis using ep stp pin rd[unfolded gs] ddo by blast
    qed
    show ?thesis
    proof (cases "?n = 1")
      case True
      then obtain d0 where d0: "dims = [d0]" by (cases dims) auto
      from rest have S: "S = S1" and e: "e = ME_Load CTy_U64 (CodeGenEnv.ptr_add p (dim_off 0))"
        and s': "s' = s1"
        unfolding d0 by simp_all
      from desc[OF keeps_refl] obtain q bs where ep: "eval_expr enc ms1 p = Some (MV_Ptr q)"
        and stp: "stable ?F ms1 p" and pin: "ptr_in ?F q"
        and rd: "mem_read (MS_Mem ms1) q (desc_size ?ps ?n) = Some bs" and ddo: "desc_dims_ok enc sizes bs"
        by blast
      note ld = desc_dim_load[OF ep stp pin rd dfit ddo sv lenS pos]
      from lenS True obtain x where sx: "sizes = [x]" by (cases sizes) auto
      have sc: "scalar_ty (sizeof_type dims) = Some CTy_U64" unfolding d0 by (simp add: u64_type_def)
      have vv: "array_size_to_value sizes = CV_FiniteInt Unsigned IntBits_64 x" unfolding sx by simp
      have ht: "val_has_ty (MV_U64 x) CTy_U64" using sv unfolding sx sizes_valid_def by simp
      have ex: "eval_expr enc ms1 e = Some (MV_U64 x)" unfolding e using ld(1) unfolding sx by simp
      have r: "res_ok ?F st ms1 e (sizeof_type dims) (array_size_to_value sizes)"
        unfolding vv by (rule res_ok_scalarI[OF sc _ ht ex ld(2)[folded e]]) simp
      show ?thesis using run1[folded S] ext1 nm1[folded s'] r sc by auto
    next
      case n1: False
      \<comment> \<open>several dimensions: the sizes are copied from the descriptor into a buffer\<close>
      from rest n1 obtain tmp where fn: "fresh_name (CG_Fun cg) ''sz'' s1 = Inr (tmp, s')"
        and S: "S = S1 @ [MS_DeclBuf tmp (u64_lit (8 * ?n)),
                          MS_Copy (ME_AddrOf tmp) (CodeGenEnv.ptr_add p (dim_off 0)) (u64_lit (8 * ?n))]"
        and e: "e = ME_AddrOf tmp"
        by (auto simp: case_single elim!: cg_bind_InrE)
      let ?b = "MM_Next (MS_Mem ms1)"
      from sz_buf_decl[OF nm1 fn pos fit8[OF n1]] obtain ms2 where
        run2: "runs ctx ms1 [MS_DeclBuf tmp (u64_lit (8 * ?n))] ms2 MO_Normal"
        and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
        and nx2: "MM_Next (MS_Mem ms2) = Suc ?b"
        and lk2: "MiniCSemantics.lookup_var ms2 tmp = Some (MVar_Buf ?b)"
        and blk2: "fmlookup (MM_Blocks (MS_Mem ms2)) ?b = Some (replicate (8 * ?n) MB_Undef)"
        by blast
      from desc[OF later_keeps[OF fr ext1 ext2]] obtain q bs where ep: "eval_expr enc ms2 p = Some (MV_Ptr q)"
        and stp: "stable ?F ms2 p" and pin: "ptr_in ?F q"
        and rd: "mem_read (MS_Mem ms2) q (desc_size ?ps ?n) = Some bs" and ddo: "desc_dims_ok enc sizes bs"
        by blast
      \<comment> \<open>the copy\<close>
      let ?new = "slice ?ps (8 * ?n) bs"
      have ea: "eval_expr enc ms2 (CodeGenEnv.ptr_add p (dim_off 0)) = Some (MV_Ptr (ptr_off q ?ps))"
        using desc_dim_addr(1)[OF ep stp pin rd dfit pos] by (simp add: desc_dim_offset_def)
      have rds: "mem_read (MS_Mem ms2) (ptr_off q ?ps) (8 * ?n) = Some ?new"
        by (rule mem_read_sub[OF rd]) (simp add: desc_size_def)
      have lnew: "length ?new = 8 * ?n" by (rule mem_read_length[OF rds])
      have le: "length ?new \<le> length (replicate (8 * ?n) MB_Undef)" using lnew by simp
      from buf_fill[OF blk2 le] obtain m' where
        wr: "mem_write (MS_Mem ms2) (MP_Addr ?b 0) ?new = Some m'"
        and rd3: "mem_read m' (MP_Addr ?b 0) (length ?new) = Some ?new"
        by blast
      let ?ms3 = "ms2 \<lparr> MS_Mem := m' \<rparr>"
      have dp: "eval_ptr (MC_Enc ctx) ms2 (ME_AddrOf tmp) = Some (MP_Addr ?b 0)"
        unfolding ctx_enc eval_ptr_def using lk2 by simp
      have sp: "eval_ptr (MC_Enc ctx) ms2 (CodeGenEnv.ptr_add p (dim_off 0)) = Some (ptr_off q ?ps)"
        unfolding ctx_enc eval_ptr_def ea by simp
      have evn: "eval_expr (MC_Enc ctx) ms2 (u64_lit (8 * ?n)) = Some (MV_U64 (int (8 * ?n)))"
        by (rule eval_u64_lit_Some[OF fit8[OF n1]])
      have szc: "eval_size (MC_Enc ctx) ms2 (u64_lit (8 * ?n)) = Some (8 * ?n)"
        unfolding eval_size_def eval_int_def evn by simp
      have run3: "runs1 ctx ms2 (MS_Copy (ME_AddrOf tmp) (CodeGenEnv.ptr_add p (dim_off 0)) (u64_lit (8 * ?n)))
                    ?ms3 MO_Normal"
        by (rule runs1_Copy[OF dp sp szc rds wr])
      have run: "runs ctx ms S ?ms3 MO_Normal"
        unfolding S using runs_append[OF run1 runs_append[OF run2 runs_single[OF run3]]] by simp
      have ext: "mext ms ?ms3"
      proof -
        have a: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
        have b: "mextw (MM_Next (MS_Mem ms)) ms2 ?ms3" by (rule mextw_write[OF wr mext_next[OF ext1]])
        show ?thesis by (rule mextw_trans'[OF a b])
      qed
      have nm3: "names_ok ?ms3 s'" by (rule names_ok_cong[OF nm2]) simp
      have bnew: "?b \<in> new_blocks ms ?ms3"
        using mext_next[OF ext1] mextw_next[OF mextw_write[OF wr le_refl]] nx2 by (simp add: new_blocks_def)
      have lk3: "MiniCSemantics.lookup_var ?ms3 tmp = Some (MVar_Buf ?b)" using lk2 by simp
      have rd3': "mem_read (MS_Mem ?ms3) (MP_Addr ?b 0) (8 * length sizes) = Some ?new"
        using rd3 unfolding lnew lenS by simp
      have el: "slice (8 * k) 8 ?new = encode_val enc (MV_U64 (sizes ! k))" if kk: "k < length sizes" for k
      proof -
        have "slice (8 * k) 8 ?new = slice (?ps + 8 * k) 8 bs"
          by (rule slice_slice) (use kk lenS in simp)
        also have "\<dots> = encode_val enc (MV_U64 (sizes ! k))"
          using ddo kk unfolding desc_dims_ok_def desc_dim_offset_def by blast
        finally show ?thesis .
      qed
      show ?thesis unfolding e
        by (rule sizeof_buf_finish[OF run ext nm3 bnew lk3 rd3' el sv lenS n1 vt])
    qed
  qed
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v
              \<and> (scalar_ty ty = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    unfolding tyeq v by (rule main)
qed

end

end
