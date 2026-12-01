theory SimTermMatch
  imports SimTermStore SimTermCtl
begin

(* ========================================================================== *)
(* The simulation of terms: Match *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Helpers: the result temporary\<close>

(* A temporary whose block holds bytes that represent a value and reach no
   other block is a result for the value (temp_result: the variable for a
   scalar type, its address for an aggregate). *)
lemma temp_val_res:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes tv: "temp_var st ms ty tmp b" and va: "val_at {b} ms (MP_Addr b 0) (ity st ty) v"
    and bF: "b \<in> F"
  shows "res_ok F st ms (temp_result ty tmp) ty v"
    and "eval_expr enc ms (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr b 0))"
proof -
  from tv have lk: "MiniCSemantics.lookup_var ms tmp
           = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
    unfolding temp_var_def by blast
  have vb: "var_block (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b) = b"
    by (simp split: option.splits)
  show addr: "eval_expr enc ms (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr b 0))" using lk vb by simp
  have sub: "{b} \<subseteq> F" using bF by simp
  show "res_ok F st ms (temp_result ty tmp) ty v"
  proof (cases "scalar_ty ty")
    case None
    show ?thesis unfolding temp_result_def None option.case
      by (rule res_ok_placeI[OF place_okI[OF addr val_at_mono[OF va sub] stable_AddrOf[OF lk]] None])
  next
    case (Some cty)
    have sc: "scalar_ty (ity st ty) = Some cty" unfolding scalar_ty_ity[OF Some] by (rule Some)
    from val_at_scalar_load[OF va sc] obtain mv where sv: "scalar_val hmap v = Some mv"
      and ht: "val_has_ty mv cty" and ld: "mem_load enc (MS_Mem ms) cty (MP_Addr b 0) = Some mv"
      by blast
    have lks: "MiniCSemantics.lookup_var ms tmp = Some (MVar_Scalar cty b)" using lk Some by simp
    show ?thesis unfolding temp_result_def Some option.case
      by (rule res_ok_var[OF lks bF ld Some sv ht])
  qed
qed

(* Leaving a scope whose statements wrote the temporary of the enclosing
   scope: the block of the temporary is older than the scope, so it keeps
   what the scope stored in it. *)
lemma scope_temp:
  fixes st :: "'w InterpState" and ms msj :: "'w MState"
  assumes run: "runs ctx (ms \<lparr> MS_Stack := [] \<rparr>) S msj MO_Normal"
    and ext: "mextw b (ms \<lparr> MS_Stack := [] \<rparr>) msj"
    and b: "b < MM_Next (MS_Mem ms)" and tv: "temp_var st ms ty tmp b"
    and va: "val_at {b} msj (MP_Addr b 0) gty v"
  shows "\<exists>ms'. runs_scope ctx ms S ms' MO_Normal \<and> mextw b ms ms'
           \<and> MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms
           \<and> temp_var st ms' ty tmp b \<and> val_at {b} ms' (MP_Addr b 0) gty v"
proof -
  have ble: "b \<le> MM_Next (MS_Mem ms)" using b by simp
  from runs_scope_mextw[OF run ext ble] obtain ms' where
    rs: "runs_scope ctx ms S ms' MO_Normal" and e: "mextw b ms ms'"
    and lv: "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
    and blk: "\<And>b'. b' < MM_Next (MS_Mem ms) \<Longrightarrow>
                fmlookup (MM_Blocks (MS_Mem ms')) b' = fmlookup (MM_Blocks (MS_Mem msj)) b'"
    by blast
  have tv': "temp_var st ms' ty tmp b" by (rule temp_var_mextw[OF tv e b])
  have ag: "mem_agree {b} (MS_Mem msj) (MS_Mem ms')" unfolding mem_agree_def using blk[OF b] by simp
  have va': "val_at {b} ms' (MP_Addr b 0) gty v" by (rule val_at_agree[OF va ag])
  show ?thesis using rs e lv tv' va' by blast
qed

(* An expression has the same value when only the stack list differs. *)
lemma eval_expr_stack:
  fixes ms :: "'w MState"
  assumes "eval_expr enc ms e = Some r"
  shows "eval_expr enc (ms \<lparr> MS_Stack := stk \<rparr>) e = Some r"
  by (rule eval_expr_le[OF _ _ assms]) (simp_all add: vars_le_def)


section \<open>Helpers: the tag and the conditions of the arms\<close>

(* What the tag expression of a match holds, by the static type of the
   scrutinee: the tag of the constructor for a datatype, the value for a
   bool or an integer. At any other type the arms can only be wildcards,
   and the tag is not looked at. *)
definition tag_val :: "CoreType \<Rightarrow> CoreValue \<Rightarrow> MVal \<Rightarrow> bool" where
  "tag_val scrutTy sv tv \<longleftrightarrow>
     (case scrutTy of
        CoreTy_Datatype dt _ \<Rightarrow>
          (\<exists>c pv. sv = CV_Variant c pv \<and> c \<in> set (dt_ctors genv dt)
                  \<and> tv = MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c)))
      | CoreTy_Bool \<Rightarrow> (\<exists>b. sv = CV_Bool b \<and> tv = MV_U8 (if b then 1 else 0))
      | CoreTy_FiniteInt sg bt \<Rightarrow> (\<exists>i. sv = CV_FiniteInt sg bt i \<and> tv = MV_Int sg bt i)
      | _ \<Rightarrow> True)"

(* The condition of an arm decides whether its pattern matches: a wildcard
   has no condition and matches; any other flat pattern is an equality
   test of the tag. (arm_cond fails on a pattern that is not flat.) *)
lemma arm_cond_decides:
  fixes st :: "'w InterpState" and ms ms' :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and ac: "arm_cond cg scrutTy tag pat s = Inr (c, s')"
    and pc: "pattern_compatible (CG_TyEnv cg) pat scrutTy"
    and tg: "tag_val scrutTy sv tv" and ev: "eval_expr enc ms' tag = Some tv"
  shows "case c of None \<Rightarrow> pattern_matches sv pat
                 | Some ce \<Rightarrow> eval_int enc ms' ce = Some (if pattern_matches sv pat then 1 else 0)"
proof (cases pat)
  case CorePat_Wildcard
  with ac show ?thesis by (simp add: arm_cond_def cg_return_def)
next
  case (CorePat_Bool b)
  with pc have sT: "scrutTy = CoreTy_Bool" by simp
  from tg[unfolded sT tag_val_def] obtain b0 where sv: "sv = CV_Bool b0"
    and tv: "tv = MV_U8 (if b0 then 1 else 0)" by auto
  from ac CorePat_Bool have c: "c = Some (ME_Binop CB_Eq tag (ME_Int Unsigned IntBits_8 (if b then 1 else 0)))"
    by (simp add: arm_cond_def cg_return_def)
  show ?thesis unfolding c option.case sv CorePat_Bool
    using ev by (simp add: eval_int_def tv MiniCSemantics.eval_binop_def eval_cmp_binop_def bool_val_def)
next
  case (CorePat_Int i)
  with pc obtain sg bt where sT: "scrutTy = CoreTy_FiniteInt sg bt"
    and rng: "int_in_range (int_range sg bt) i"
    by (cases scrutTy) auto
  from rng have fits: "int_fits sg bt i" by (simp add: int_fits.simps)
  from tg[unfolded sT tag_val_def] obtain i0 where sv: "sv = CV_FiniteInt sg bt i0"
    and tv: "tv = MV_Int sg bt i0" by auto
  from ac CorePat_Int have c: "c = Some (ME_Binop CB_Eq tag (ME_Int sg bt i))"
    by (simp add: arm_cond_def cg_return_def sT)
  show ?thesis unfolding c option.case sv CorePat_Int
    using ev fits by (simp add: eval_int_def tv MiniCSemantics.eval_binop_def eval_cmp_binop_def bool_val_def)
next
  case (CorePat_Variant cn p)
  from ac CorePat_Variant have p: "p = CorePat_Wildcard"
    by (auto simp: arm_cond_def internal_def cg_fail_def split: if_splits)
  from pc[unfolded CorePat_Variant] obtain dt tyvars pty targs where
    lk: "fmlookup (TE_DataCtors (CG_TyEnv cg)) cn = Some (dt, tyvars, pty)"
    and sT: "scrutTy = CoreTy_Datatype dt targs"
    by (cases scrutTy) (auto split: option.splits)
  note tabs = same_tablesD[OF fr_tables[OF fr]]
  have cn: "cn \<in> set (dt_ctors genv dt)" by (rule ctor_in_dt_ctors[OF genv_wf lk[unfolded tabs(2)]])
  from tg[unfolded sT tag_val_def] obtain c0 pv where sv: "sv = CV_Variant c0 pv"
    and c0: "c0 \<in> set (dt_ctors genv dt)"
    and tv: "tv = MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c0))" by auto
  have lit: "tag_lit (CG_TyEnv cg) dt cn = ME_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt cn))"
    unfolding tag_lit_def tag_bits_def ctor_tag_def dt_ctors_def tabs(3) ..
  from ac CorePat_Variant p have c: "c = Some (ME_Binop CB_Eq tag (tag_lit (CG_TyEnv cg) dt cn))"
    by (simp add: arm_cond_def cg_return_def sT)
  have fits: "int_fits Unsigned (tag_bits genv dt) (int (ctor_tag genv dt cn))"
    by (rule ctor_tag_fits[OF cn genv_tags])
  have inj: "(ctor_tag genv dt c0 = ctor_tag genv dt cn) = (c0 = cn)"
    using ctor_tag_inj[OF c0 cn] by auto
  show ?thesis unfolding c option.case sv CorePat_Variant p lit
    using ev fits inj
    by (simp add: eval_int_def tv MiniCSemantics.eval_binop_def eval_cmp_binop_def bool_val_def)
next
  case (CorePat_Record x)
  with ac show ?thesis by (simp add: arm_cond_def internal_def cg_fail_def)
qed

(* The tag variable: a fresh scalar variable that holds the value of an
   expression. *)
lemma tag_var_run:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and fn: "fresh_name (CG_Fun cg) hint s = Inr (t, s')"
    and ev: "eval_expr enc ms e = Some tv" and ht: "val_has_ty tv cty"
  shows "\<exists>ms'. runs ctx ms [MS_DeclScalar t cty, MS_Assign t e] ms' MO_Normal \<and> mext ms ms'
           \<and> names_ok ms' s' \<and> eval_expr enc ms' (ME_Var t) = Some tv"
proof -
  note fnf = fresh_name_Inr[OF fn]
  have fresh: "MiniCSemantics.lookup_var ms t = None" by (rule names_ok_fresh[OF nm fnf(1)])
  from tmp_decl_assign[OF fresh fr_mem_wf[OF fr] ev ht] obtain ms' where
    run: "runs ctx ms [MS_DeclScalar t cty, MS_Assign t e] ms' MO_Normal"
    and ext: "mext ms ms'"
    and lk: "MiniCSemantics.lookup_var ms' t = Some (MVar_Scalar cty (MM_Next (MS_Mem ms)))"
    and oth: "\<And>y. y \<noteq> t \<Longrightarrow> MiniCSemantics.lookup_var ms' y = MiniCSemantics.lookup_var ms y"
    and ld: "mem_load enc (MS_Mem ms') cty (MP_Addr (MM_Next (MS_Mem ms)) 0) = Some tv"
    by blast
  have nm': "names_ok ms' s'" by (rule tmp_names_ok[OF nm fnf(2) oth])
  have ev': "eval_expr enc ms' (ME_Var t) = Some tv" using lk ld by simp
  show ?thesis using run ext nm' ev' by blast
qed

(* The tag of a variant is loaded from the place of the variant. *)
lemma variant_tag_load:
  fixes ms :: "'w MState"
  assumes va: "val_at F ms q (CoreTy_Datatype dt targs) sv"
  shows "\<exists>c pv. sv = CV_Variant c pv \<and> c \<in> set (dt_ctors genv dt)
           \<and> mem_load enc (MS_Mem ms) (tag_ty genv dt) q
              = Some (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c)))"
proof -
  let ?dty = "CoreTy_Datatype dt targs" and ?n = "tag_size genv dt"
  from va obtain b off bs where q: "q = MP_Addr b off"
    and rd: "mem_read (MS_Mem ms) q (gsz genv enc ?dty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ?dty sv bs"
    by (rule val_atE)
  from rep obtain c pv where sv: "sv = CV_Variant c pv" by (cases sv) auto
  have "\<exists>dt' args. ?dty = CoreTy_Datatype dt' args \<and> c \<in> set (dt_ctors genv dt')
          \<and> take (tag_size genv dt') bs
             = encode_val enc (MV_Int Unsigned (tag_bits genv dt') (int (ctor_tag genv dt' c)))"
    by (rule rep_val_Variant_E[OF rep[unfolded sv]]) (intro exI conjI)
  then have cin: "c \<in> set (dt_ctors genv dt)"
    and tk: "take ?n bs = encode_val enc (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c)))"
    by auto
  let ?mv = "MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c))"
  have ht: "val_has_ty ?mv (tag_ty genv dt)"
    unfolding tag_ty_def using ctor_tag_fits[OF cin genv_tags] by simp
  have le: "0 + ?n \<le> gsz genv enc ?dty" using tag_size_le_type_size[of genv dt] by simp
  have w: "ty_width enc (tag_ty genv dt) = ?n" by (simp add: tag_ty_def tag_size_def)
  have "mem_read (MS_Mem ms) (ptr_off q 0) ?n = Some (slice 0 ?n bs)" by (rule mem_read_sub[OF rd le])
  then have rd': "mem_read (MS_Mem ms) q (ty_width enc (tag_ty genv dt)) = Some (take ?n bs)"
    unfolding w by (simp add: slice_0)
  have ld: "mem_load enc (MS_Mem ms) (tag_ty genv dt) q = Some ?mv"
    by (rule mem_load_of_read[OF rd']) (unfold tk, rule decode_val_encode_val[OF venc ht])
  show ?thesis using sv cin ld by blast
qed

(* match_tag: afterwards the tag expression holds the tag of the
   scrutinee. *)
lemma match_tag_run:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and mt: "match_tag cg scrutTy es s = Inr ((St, tag), s')"
    and r: "res_ok F st ms es scrutTy sv" and vt: "value_has_type genv sv (ity st scrutTy)"
  shows "\<exists>ms' tv. runs ctx ms St ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
            \<and> eval_expr enc ms' tag = Some tv \<and> tag_val scrutTy sv tv"
proof -
  \<comment> \<open>the types at which the tag is a variable\<close>
  have var: ?thesis
    if fn: "fresh_name (CG_Fun cg) ''tag'' s = Inr (t, s')"
      and St: "St = [MS_DeclScalar t cty, MS_Assign t e]" and tag: "tag = ME_Var t"
      and ev: "eval_expr enc ms e = Some tv" and ht: "val_has_ty tv cty" and tg: "tag_val scrutTy sv tv"
    for t cty e tv
    using tag_var_run[OF fr nm fn ev ht] tg unfolding St tag by blast
  \<comment> \<open>the types at which it is the scrutinee itself, and is not looked at\<close>
  have other: ?thesis
    if St: "St = []" and tag: "tag = es" and s': "s' = s" and tg: "\<And>tv. tag_val scrutTy sv tv"
  proof -
    have "\<exists>tv. eval_expr enc ms es = Some tv"
      using r unfolding res_ok_def place_ok_def by (auto split: option.splits)
    then obtain tv where ev: "eval_expr enc ms es = Some tv" by blast
    have "runs ctx ms [] ms MO_Normal" by (rule runs_Nil)
    then show ?thesis unfolding St tag s' using nm ev tg mextw_refl by blast
  qed
  show ?thesis
  proof (cases scrutTy)
    case CoreTy_Bool
    from mt obtain t where fn: "fresh_name (CG_Fun cg) ''tag'' s = Inr (t, s')"
      and St: "St = [MS_DeclScalar t CTy_U8, MS_Assign t es]" and tag: "tag = ME_Var t"
      unfolding CoreTy_Bool by (auto simp: match_tag_def cg_return_def elim!: cg_bind_InrE)
    have sc: "scalar_ty scrutTy = Some CTy_U8" unfolding CoreTy_Bool by simp
    from res_ok_scalarD[OF r sc] obtain mv where sv: "scalar_val hmap sv = Some mv"
      and ht: "val_has_ty mv CTy_U8" and ev: "eval_expr enc ms es = Some mv" by blast
    from vt have "value_has_type genv sv CoreTy_Bool" unfolding CoreTy_Bool by simp
    then obtain b where svb: "sv = CV_Bool b" using value_has_type_Bool by blast
    have tg: "tag_val scrutTy sv mv" unfolding tag_val_def CoreTy_Bool using sv svb by simp
    show ?thesis by (rule var[OF fn St tag ev ht tg])
  next
    case (CoreTy_FiniteInt sg bt)
    from mt obtain t where fn: "fresh_name (CG_Fun cg) ''tag'' s = Inr (t, s')"
      and St: "St = [MS_DeclScalar t (CTy_Int sg bt), MS_Assign t es]" and tag: "tag = ME_Var t"
      unfolding CoreTy_FiniteInt by (auto simp: match_tag_def cg_return_def elim!: cg_bind_InrE)
    have sc: "scalar_ty scrutTy = Some (CTy_Int sg bt)" unfolding CoreTy_FiniteInt by simp
    from res_ok_scalarD[OF r sc] obtain mv where sv: "scalar_val hmap sv = Some mv"
      and ht: "val_has_ty mv (CTy_Int sg bt)" and ev: "eval_expr enc ms es = Some mv" by blast
    from vt have "value_has_type genv sv (CoreTy_FiniteInt sg bt)" unfolding CoreTy_FiniteInt by simp
    then obtain i where svi: "sv = CV_FiniteInt sg bt i" using value_has_type_FiniteInt by blast
    have tg: "tag_val scrutTy sv mv" unfolding tag_val_def CoreTy_FiniteInt using sv svi by simp
    show ?thesis by (rule var[OF fn St tag ev ht tg])
  next
    case (CoreTy_Datatype dt targs)
    let ?cty = "tag_ty (CG_TyEnv cg) dt"
    from mt obtain t where fn: "fresh_name (CG_Fun cg) ''tag'' s = Inr (t, s')"
      and St: "St = [MS_DeclScalar t ?cty, MS_Assign t (ME_Load ?cty es)]" and tag: "tag = ME_Var t"
      unfolding CoreTy_Datatype by (auto simp: match_tag_def cg_return_def elim!: cg_bind_InrE)
    have cty: "?cty = tag_ty genv dt"
      unfolding tag_ty_def tag_bits_def dt_ctors_def same_tablesD(3)[OF fr_tables[OF fr]] ..
    have sc: "scalar_ty scrutTy = None" unfolding CoreTy_Datatype by simp
    from res_ok_placeD[OF r sc] obtain q where ev: "eval_expr enc ms es = Some (MV_Ptr q)"
      and va: "val_at F ms q (ity st scrutTy) sv"
      by (rule place_okE)
    have ity: "ity st scrutTy = CoreTy_Datatype dt (map (ity st) targs)" unfolding CoreTy_Datatype by simp
    from variant_tag_load[OF va[unfolded ity]] obtain c pv where svv: "sv = CV_Variant c pv"
      and cin: "c \<in> set (dt_ctors genv dt)"
      and ld: "mem_load enc (MS_Mem ms) (tag_ty genv dt) q
               = Some (MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c)))"
      by blast
    let ?mv = "MV_Int Unsigned (tag_bits genv dt) (int (ctor_tag genv dt c))"
    have ev': "eval_expr enc ms (ME_Load ?cty es) = Some ?mv" unfolding cty using ev ld by simp
    have "val_has_ty ?mv (tag_ty genv dt)"
      unfolding tag_ty_def using ctor_tag_fits[OF cin genv_tags] by simp
    then have ht: "val_has_ty ?mv ?cty" unfolding cty .
    have tg: "tag_val scrutTy sv ?mv" unfolding tag_val_def CoreTy_Datatype using svv cin by simp
    show ?thesis by (rule var[OF fn St tag ev' ht tg])
  qed (rule other; use mt in \<open>simp add: match_tag_def cg_return_def tag_val_def\<close>)+
qed


section \<open>Helpers: the chain of arms\<close>

(* The first arm of the chain runs when it has no condition or its condition
   holds. *)
lemma if_chain_run_hd:
  fixes ms ms' :: "'w MState"
  assumes rs: "runs_scope ctx ms S ms' out"
    and c: "case c of None \<Rightarrow> True | Some ce \<Rightarrow> eval_int enc ms ce = Some 1"
  shows "runs ctx ms (if_chain ((c, S) # rest)) ms' out"
proof (cases c)
  case None
  have "if_chain ((c, S) # rest) = [MS_Block S]" unfolding None by (cases rest) simp_all
  then show ?thesis using runs_single[OF runs1_Block[OF rs]] by simp
next
  case (Some ce)
  from c Some have ev: "eval_int (MC_Enc ctx) ms ce = Some 1" unfolding ctx_enc by simp
  show ?thesis
  proof (cases rest)
    case Nil
    then have "if_chain ((c, S) # rest) = [MS_Block S]" by simp
    then show ?thesis using runs_single[OF runs1_Block[OF rs]] by simp
  next
    case (Cons a rest')
    then have "if_chain ((c, S) # rest) = [MS_If ce S (if_chain rest)]" unfolding Some by simp
    moreover have "runs1 ctx ms (MS_If ce S (if_chain rest)) ms' out"
      by (rule runs1_If_true[OF ev _ rs]) simp
    ultimately show ?thesis using runs_single by simp
  qed
qed

(* When the condition of the first arm does not hold, the rest of the chain
   runs, in the scope of the else branch. *)
lemma if_chain_run_tl:
  fixes ms ms' :: "'w MState"
  assumes ev: "eval_int enc ms ce = Some 0" and ne: "rest \<noteq> []"
    and rs: "runs_scope ctx ms (if_chain rest) ms' out"
  shows "runs ctx ms (if_chain ((Some ce, S) # rest)) ms' out"
proof -
  from ne have "if_chain ((Some ce, S) # rest) = [MS_If ce S (if_chain rest)]" by (cases rest) simp_all
  moreover have "runs1 ctx ms (MS_If ce S (if_chain rest)) ms' out"
    by (rule runs1_If_false[OF ev[folded ctx_enc] rs])
  ultimately show ?thesis using runs_single by simp
qed

(* The arm that Core chooses: its statements run in a nested scope, as those
   of a term, and its result is stored in the temporary. The result is in a
   value position, so it is not allocated and has a complete type: the
   bytes in the temporary reach no block (value_position_reach), and the
   temporary does not depend on the blocks of the scope, which are freed. *)
lemma arm_scope:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes T: "term_sim k body"
    and low: "lower_term cg body s = Inr ((Sb, eb), sb)"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost body = Some resTy" and sz: "term_szok cg st body"
    and vp: "value_position st (interp_term d k st body) = Inr v"
    and cmp: "is_complete_type resTy"
    and tv: "temp_var st ms resTy res b" and b: "b < MM_Next (MS_Mem ms)" and bF: "b \<notin> FM_Foot fm"
  shows "\<exists>ms'. runs_scope ctx ms (Sb @ [temp_store cg resTy res eb]) ms' MO_Normal \<and> mextw b ms ms'
           \<and> MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms
           \<and> temp_var st ms' resTy res b \<and> val_at {b} ms' (MP_Addr b 0) (ity st resTy) v"
proof -
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  note ev = value_position_InrD[OF vp]
  have fr0: "frame_rel cg fm st ?ms0" using fr by simp
  have nm0: "names_ok ?ms0 s" by (rule names_ok_cong[OF nm]) simp
  from term_simD[OF T low fr0 nm0 ty sz ev] obtain ms1 where
    run1: "runs ctx ?ms0 Sb ms1 MO_Normal" and ext01: "mext ?ms0 ms1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ?ms0 ms1) st ms1 eb resTy v"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr0 ext01])
  have wk: "is_well_kinded (CG_TyEnv cg) resTy" by (rule fr_type_wk[OF fr ty])
  from term_all_type[OF sz] ty have szk: "szok st resTy" by auto
  have vt: "value_has_type genv v (ity st resTy)" by (rule fr_term_typed(1)[OF fr ty ev])
  have tv0: "temp_var st ?ms0 resTy res b" using tv by simp
  have b0: "b < MM_Next (MS_Mem ?ms0)" using b by simp
  have tv1: "temp_var st ms1 resTy res b" by (rule temp_var_mextw[OF tv0 ext01 b0])
  have bF1: "b \<notin> FM_Foot fm \<union> new_blocks ?ms0 ms1" using bF b by (simp add: new_blocks_def)
  have vp': "value_position st (Inr v) = Inr v" using vp unfolding ev .
  have nr: "\<And>mem bs. rep_val genv enc hmap mem (ity st resTy) v bs
              \<Longrightarrow> reach_blocks genv enc mem (ity st resTy) v bs = {}"
    by (rule value_position_reach(2)[OF fr vp' vt cmp])
  show ?thesis
  proof (rule runs_temp_store[OF fr1 wk szk tv1 r1 vt bF1])
    fix m'
    let ?ms2 = "ms1 \<lparr> MS_Mem := m' \<rparr>"
    assume run2: "runs1 ctx ms1 (temp_store cg resTy res eb) ?ms2 MO_Normal"
      and mx: "\<And>n. n \<le> b \<Longrightarrow> mextw n ms1 ?ms2"
      and own: "(\<And>mem bs. rep_val genv enc hmap mem (ity st resTy) v bs
                   \<Longrightarrow> reach_blocks genv enc mem (ity st resTy) v bs = {})
                \<Longrightarrow> val_at {b} ?ms2 (MP_Addr b 0) (ity st resTy) v"
    have e01: "mextw b ?ms0 ms1" by (rule mext_weaken[OF ext01]) (use b in simp)
    have e02: "mextw b ?ms0 ?ms2" by (rule mextw_mext_trans[OF e01 mx[OF le_refl]])
    have run: "runs ctx ?ms0 (Sb @ [temp_store cg resTy res eb]) ?ms2 MO_Normal"
      by (rule runs_snoc[OF run1 run2])
    show ?thesis by (rule scope_temp[OF run e02 b tv own[OF nr]])
  qed
qed

(* A list that cg_mapM made from a list that is not empty is not empty. *)
lemma cg_mapM_not_Nil: "cg_mapM f xs s = Inr (ys, s') \<Longrightarrow> xs \<noteq> [] \<Longrightarrow> ys \<noteq> []"
  by (cases xs) (auto elim!: cg_bind_InrE)

(* The chain of arms. The arms before the one that Core chooses have a
   condition that does not hold; each else branch is a scope around the
   rest of the chain. Afterwards the temporary (of block b, declared before
   the chain) holds the result, and nothing else that is older than the
   chain has changed. *)
lemma arms_run:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes cmp: "is_complete_type resTy" and tg: "tag_val scrutTy sv tv" and bF: "b \<notin> FM_Foot fm"
    and vp: "value_position st (interp_term d k st armTm) = Inr v"
  shows "cg_mapM (\<lambda>(pat, body). cg_bind (arm_cond cg scrutTy tag pat)
                    (\<lambda>c. cg_bind (lower_term cg body)
                      (\<lambda>(Sb, eb). cg_return (c, Sb @ [temp_store cg resTy res eb])))) arms s = Inr (armsL, s')
    \<Longrightarrow> (\<And>pat body. (pat, body) \<in> set arms \<Longrightarrow> term_sim k body)
    \<Longrightarrow> (\<And>pat body. (pat, body) \<in> set arms \<Longrightarrow>
            pattern_compatible (CG_TyEnv cg) pat scrutTy
            \<and> core_term_type (CG_TyEnv cg) NotGhost body = Some resTy \<and> term_szok cg st body)
    \<Longrightarrow> find_matching_arm sv arms = Inr armTm
    \<Longrightarrow> frame_rel cg fm st ms \<Longrightarrow> names_ok ms s
    \<Longrightarrow> temp_var st ms resTy res b \<Longrightarrow> b < MM_Next (MS_Mem ms)
    \<Longrightarrow> eval_expr enc ms tag = Some tv
    \<Longrightarrow> \<exists>ms'. runs ctx ms (if_chain armsL) ms' MO_Normal \<and> mextw b ms ms'
           \<and> MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms
           \<and> temp_var st ms' resTy res b \<and> val_at {b} ms' (MP_Addr b 0) (ity st resTy) v"
proof (induction arms arbitrary: s armsL ms)
  case Nil
  then show ?case by simp
next
  case (Cons pb rest)
  let ?arm = "\<lambda>(pat, body). cg_bind (arm_cond cg scrutTy tag pat)
                    (\<lambda>c. cg_bind (lower_term cg body)
                      (\<lambda>(Sb, eb). cg_return (c, Sb @ [temp_store cg resTy res eb])))"
  note fr = Cons.prems(5) and nm = Cons.prems(6) and tv = Cons.prems(7) and b = Cons.prems(8)
    and ev = Cons.prems(9)
  obtain pat body where pb: "pb = (pat, body)" by (cases pb)
  from Cons.prems(1) obtain y s1 restL where
    y: "?arm pb s = Inr (y, s1)" and rest: "cg_mapM ?arm rest s1 = Inr (restL, s')"
    and armsL: "armsL = y # restL"
    by (auto elim!: cg_bind_InrE)
  from y[unfolded pb] obtain c sa Sb eb where ac: "arm_cond cg scrutTy tag pat s = Inr (c, sa)"
    and low0: "lower_term cg body sa = Inr ((Sb, eb), s1)"
    and yeq: "y = (c, Sb @ [temp_store cg resTy res eb])"
    by (auto elim!: cg_bind_InrE split: prod.splits)
  have sa: "sa = s" by (rule arm_cond_state[OF ac])
  note low = low0[unfolded sa]
  have mem: "(pat, body) \<in> set (pb # rest)" unfolding pb by simp
  from Cons.prems(3)[OF mem] have pc: "pattern_compatible (CG_TyEnv cg) pat scrutTy"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost body = Some resTy" and sz: "term_szok cg st body"
    by blast+
  note dec = arm_cond_decides[OF fr ac pc tg ev]
  let ?S = "Sb @ [temp_store cg resTy res eb]"
  show ?case
  proof (cases "pattern_matches sv pat")
    case True
    with Cons.prems(4) have arm: "armTm = body" unfolding pb by simp
    from arm_scope[OF Cons.prems(2)[OF mem] low fr nm ty sz vp[unfolded arm] cmp tv b bF]
    obtain ms' where rs: "runs_scope ctx ms ?S ms' MO_Normal" and e: "mextw b ms ms'"
      and lv: "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
      and tv': "temp_var st ms' resTy res b" and va: "val_at {b} ms' (MP_Addr b 0) (ity st resTy) v"
      by blast
    have c: "case c of None \<Rightarrow> True | Some ce \<Rightarrow> eval_int enc ms ce = Some 1"
      using dec True by (simp split: option.splits)
    have "runs ctx ms (if_chain armsL) ms' MO_Normal"
      unfolding armsL yeq by (rule if_chain_run_hd[OF rs c])
    then show ?thesis using e lv tv' va by blast
  next
    case False
    with Cons.prems(4) have fm': "find_matching_arm sv rest = Inr armTm" unfolding pb by simp
    then have ne: "rest \<noteq> []" by auto
    have neL: "restL \<noteq> []" by (rule cg_mapM_not_Nil[OF rest ne])
    from dec False obtain ce where c: "c = Some ce" and ev0: "eval_int enc ms ce = Some 0"
      by (cases c) simp_all
    let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
    have fr0: "frame_rel cg fm st ?ms0" using fr by simp
    have nm0: "names_ok ?ms0 s1"
      by (rule names_ok_cong[OF names_ok_used_le[OF nm lower_used_le(1)[OF low]]]) simp
    have tv0: "temp_var st ?ms0 resTy res b" using tv by simp
    have b0: "b < MM_Next (MS_Mem ?ms0)" using b by simp
    have ev': "eval_expr enc ?ms0 tag = Some tv" by (rule eval_expr_stack[OF ev])
    have IHt: "\<And>pat body. (pat, body) \<in> set rest \<Longrightarrow> term_sim k body"
      using Cons.prems(2) by auto
    have IHc: "\<And>pat body. (pat, body) \<in> set rest \<Longrightarrow>
            pattern_compatible (CG_TyEnv cg) pat scrutTy
            \<and> core_term_type (CG_TyEnv cg) NotGhost body = Some resTy \<and> term_szok cg st body"
      using Cons.prems(3) by auto
    have "\<exists>ms'. runs ctx ?ms0 (if_chain restL) ms' MO_Normal \<and> mextw b ?ms0 ms'
           \<and> MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ?ms0
           \<and> temp_var st ms' resTy res b \<and> val_at {b} ms' (MP_Addr b 0) (ity st resTy) v"
      by (rule Cons.IH[OF rest _ _ fm' fr0 nm0 tv0 b0 ev']) (rule IHt, assumption, rule IHc, assumption)
    then obtain msj where
      runj: "runs ctx ?ms0 (if_chain restL) msj MO_Normal" and ej: "mextw b ?ms0 msj"
      and vaj: "val_at {b} msj (MP_Addr b 0) (ity st resTy) v"
      by blast
    from scope_temp[OF runj ej b tv vaj] obtain ms' where
      rs: "runs_scope ctx ms (if_chain restL) ms' MO_Normal" and e: "mextw b ms ms'"
      and lv: "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
      and tv': "temp_var st ms' resTy res b" and va: "val_at {b} ms' (MP_Addr b 0) (ity st resTy) v"
      by blast
    have "runs ctx ms (if_chain armsL) ms' MO_Normal"
      unfolding armsL yeq c by (rule if_chain_run_tl[OF ev0 neL rs])
    then show ?thesis using e lv tv' va by blast
  qed
qed


section \<open>Match\<close>

(* The scrutinee, its tag (match_tag), the result temporary (temp_for), and
   the chain of arms (arm_cond, if_chain): the arm that Core chooses
   (find_matching_arm) is the one whose statements run, in a nested scope,
   and its result is stored in the temporary (temp_store). *)
lemma term_sim_own_Match:
  assumes IH1: "term_sim k s" and IH2: "\<And>pat body. (pat, body) \<in> set arms \<Longrightarrow> term_sim k body"
  shows "term_sim_own (Suc k) (CoreTm_Match s arms)"
  sorry

end

end
