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
