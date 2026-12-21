theory SimStmtDecl
  imports SimLeak SimStmtBind SimStmtLower SimTermLet
begin

(* ========================================================================== *)
(* The simulation of statements: the declaration of a var                     *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* `var x: ty = t`. Core evaluates t in a value position and binds x to a new
   mutable cell (bind_var_local). The generated code is the statements
   of t, the declaration of a MiniC variable for x (a scalar when ty is a
   scalar type, a buffer otherwise) and the store of the result into it.
   All of this writes only blocks that are new, so it is an extension in the
   sense of the term claims (mext); the new cell gets the block of the new
   variable as its region, holds a value that reaches no block (it was in a
   value position, at a complete type), and is added to the cells that the
   frame can write (frame_bind_mut). *)

context codegen_sim
begin

section \<open>The declaration of a local and the store of its first value\<close>

(* decl_local and init_local, run in a state in which the result e of a term
   is valid: the new variable is in a new block and holds the value. *)
lemma decl_init_run:
  fixes st :: "'w InterpState" and ms1 :: "'w MState"
  assumes fr1: "frame_rel cg fm st ms1" and nm1: "names_ok ms1 s1"
    and dl: "decl_local cg x ty s1 = Inr ((decl, rep), s2)"
    and il: "init_local cg rep ty e s2 = Inr (init, s')"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and r1: "res_ok F st ms1 e ty v1" and F: "F \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and vt: "value_has_type genv v1 (ity st ty)"
    and re: "\<And>mem bs. rep_val genv enc hmap mem (ity st ty) v1 bs
               \<Longrightarrow> reach_blocks genv enc mem (ity st ty) v1 bs = {}"
  shows "\<exists>ms2 n cty. runs ctx ms1 ([decl] @ init) ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
          \<and> MM_Next (MS_Mem ms1) < MM_Next (MS_Mem ms2)
          \<and> ((rep = VR_Scalar n cty \<and> scalar_ty ty = Some cty
                \<and> MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar cty (MM_Next (MS_Mem ms1))))
             \<or> (rep = VR_Buf n \<and> scalar_ty ty = None
                \<and> MiniCSemantics.lookup_var ms2 n = Some (MVar_Buf (MM_Next (MS_Mem ms1)))))
          \<and> val_at {MM_Next (MS_Mem ms1)} ms2 (MP_Addr (MM_Next (MS_Mem ms1)) 0) (ity st ty) v1"
proof -
  let ?b = "MM_Next (MS_Mem ms1)"
  from dl obtain n where ln: "local_name (CG_Fun cg) x s1 = Inr (n, s2)"
    and dr: "(decl, rep) = (case scalar_ty ty of
                              Some cty \<Rightarrow> (MS_DeclScalar n cty, VR_Scalar n cty)
                            | None \<Rightarrow> (MS_DeclBuf n (buf_size (cg_size cg ty)), VR_Buf n))"
    by (auto simp: decl_local_def elim!: cg_bind_InrE)
  note lnf = local_name_Inr[OF ln]
  have fresh: "MiniCSemantics.lookup_var ms1 n = None" by (rule names_ok_fresh[OF nm1 lnf(1)])
  have bF: "?b \<notin> F" using F by auto
  show ?thesis
  proof (cases "scalar_ty ty")
    case (Some cty)
    from dr Some have decl: "decl = MS_DeclScalar n cty" and rep: "rep = VR_Scalar n cty" by simp_all
    from il have init: "init = [MS_Assign n e]" and s': "s' = s2" unfolding rep init_local_def by simp_all
    from res_ok_scalarD[OF r1 Some] obtain mv1 where sv1: "scalar_val hmap v1 = Some mv1"
      and ht1: "val_has_ty mv1 cty" and e1v: "eval_expr enc ms1 e = Some mv1"
      by blast
    from runs_decl_assign_enc[OF fresh fr_mem_wf[OF fr1] e1v ht1]
    obtain ms2 where run: "runs ctx ms1 [MS_DeclScalar n cty, MS_Assign n e] ms2 MO_Normal"
      and ext: "mext ms1 ms2" and nx: "MM_Next (MS_Mem ms2) = Suc ?b"
      and lk: "MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar cty ?b)"
      and oth: "\<And>y. y \<noteq> n \<Longrightarrow> MiniCSemantics.lookup_var ms2 y = MiniCSemantics.lookup_var ms1 y"
      and ld: "mem_load enc (MS_Mem ms2) cty (MP_Addr ?b 0) = Some mv1"
      by blast
    have nm2: "names_ok ms2 s'" unfolding s' by (rule names_ok_new_var[OF nm1 lnf(2) oth])
    have ity1: "ity st ty = ty" by (rule scalar_ty_ity[OF Some])
    have va: "val_at {?b} ms2 (MP_Addr ?b 0) (ity st ty) v1"
      unfolding ity1 by (rule var_holds_val_at[OF lk ld Some sv1 vt[unfolded ity1]]) simp
    show ?thesis
      by (rule exI[of _ ms2], rule exI[of _ n], rule exI[of _ cty])
         (use run ext nm2 nx lk va rep Some in \<open>simp add: decl init\<close>)
  next
    case None
    from dr None have decl: "decl = MS_DeclBuf n (buf_size (cg_size cg ty))" and rep: "rep = VR_Buf n"
      by simp_all
    from il have init: "init = [MS_Copy (ME_AddrOf n) e (cg_size cg ty)]" and s': "s' = s2"
      unfolding rep init_local_def by simp_all
    note evs = eval_cg_size(1)[OF fr1 wk szk]
    from eval_buf_size[OF evs gsz_fits[OF szk]] obtain kb where
      szb: "eval_size enc ms1 (buf_size (cg_size cg ty)) = Some kb" and nz: "kb \<noteq> 0"
      and le: "gsz genv enc (ity st ty) \<le> kb"
      by blast
    let ?ms2 = "declare_var ms1 n MVar_Buf kb"
    have run2: "runs ctx ms1 [decl] ?ms2 MO_Normal"
      unfolding decl by (rule runs_decl_buf(1)[OF fresh szb[folded ctx_enc] nz])
    have ext2: "mext ms1 ?ms2" by (rule mext_declare[OF fresh])
    have nm2: "names_ok ?ms2 s2" by (rule names_ok_declare[OF nm1 lnf(2)])
    have nx2: "MM_Next (MS_Mem ?ms2) = Suc ?b" by simp
    have tv: "temp_var st ?ms2 ty n ?b"
      unfolding temp_var_def None option.case using le by (simp add: lookup_var_declare)
    have fr2: "frame_rel cg fm st ?ms2" by (rule frame_rel_mext[OF fr1 ext2])
    have r2: "res_ok F st ?ms2 e ty v1" by (rule res_ok_keeps[OF r1 mext_keeps[OF ext2 F]])
    show ?thesis
    proof (rule runs_temp_store[OF fr2 wk szk tv r2 vt bF])
      fix m'
      let ?ms3 = "?ms2 \<lparr> MS_Mem := m' \<rparr>"
      assume run3: "runs1 ctx ?ms2 (temp_store cg ty n e) ?ms3 MO_Normal"
        and mx: "\<And>n'. n' \<le> ?b \<Longrightarrow> mextw n' ?ms2 ?ms3"
        and va0: "(\<And>mem bs. rep_val genv enc hmap mem (ity st ty) v1 bs
                     \<Longrightarrow> reach_blocks genv enc mem (ity st ty) v1 bs = {})
                  \<Longrightarrow> val_at {?b} ?ms3 (MP_Addr ?b 0) (ity st ty) v1"
      have ts: "temp_store cg ty n e = MS_Copy (ME_AddrOf n) e (cg_size cg ty)"
        unfolding temp_store_def None by simp
      have run: "runs ctx ms1 ([decl] @ init) ?ms3 MO_Normal"
        unfolding init by (rule runs_append[OF run2 runs_single[OF run3[unfolded ts]]])
      have ext: "mext ms1 ?ms3" by (rule mextw_trans'[OF ext2 mx[OF order_refl]])
      have nm3: "names_ok ?ms3 s'" unfolding s' by (rule names_ok_cong[OF nm2]) simp
      have nx3: "?b < MM_Next (MS_Mem ?ms3)" using mextw_next[OF mx[OF order_refl]] nx2 by simp
      have lk: "MiniCSemantics.lookup_var ?ms3 n = Some (MVar_Buf ?b)" by (simp add: lookup_var_declare)
      have va: "val_at {?b} ?ms3 (MP_Addr ?b 0) (ity st ty) v1" by (rule va0) (rule re)
      show ?thesis
        by (rule exI[of _ ?ms3], rule exI[of _ n])
           (use run ext nm3 nx3 lk va rep None in blast)
    qed
  qed
qed


section \<open>The statement\<close>

lemma stmt_sim_VarDecl_Var:
  assumes IH: "term_sim k t"
  shows "stmt_sim (Suc k) (CoreStmt_VarDecl g x Var ty t)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l: "lower_stmt cg (CoreStmt_VarDecl g x Var ty t) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and ct0: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_VarDecl g x Var ty t) = Some env'"
    and gf: "core_statement_ghost_free (CoreStmt_VarDecl g x Var ty t)"
    and sz: "stmt_szok cg st (CoreStmt_VarDecl g x Var ty t)"
    and ex0: "interp_statement d (Suc k) st (CoreStmt_VarDecl g x Var ty t) = Inr res"
  let ?env = "CG_TyEnv cg"
  from gf have g: "g = NotGhost" by simp
  note ct = ct0[unfolded g] and ex = ex0[unfolded g]
  from ct have wk: "is_well_kinded ?env ty" and cty: "is_complete_type ty"
    and tt: "core_term_type ?env NotGhost t = Some ty"
    and env': "env' = ?env \<lparr> TE_LocalVars := fmupd x ty (TE_LocalVars ?env),
                              TE_GhostLocals := fminus (TE_GhostLocals ?env) {|x|},
                              TE_ConstLocals := fminus (TE_ConstLocals ?env) {|x|} \<rparr>"
    by (auto split: if_splits)
  note kk = env_after_InrE[OF l[unfolded g lower_stmt.simps] ct]
  from kk obtain St e s1 decl rep s2 init where low: "lower_term cg t s = Inr ((St, e), s1)"
    and dl: "decl_local cg x ty s1 = Inr ((decl, rep), s2)"
    and il: "init_local cg rep ty e s2 = Inr (init, s')"
    and S: "S = St @ [decl] @ init" and cg': "cg' = cg_bind_var cg env' x rep"
    by (auto split: prod.splits elim!: cg_bind_InrE)
  from ex obtain v1 md where vp: "value_position st (interp_term d k st t) = Inr v1"
    and res: "res = Continue (bind_var_local md x v1 st)"
    by (auto split: sum.splits simp del: bind_var_local.simps)
  note ev = value_position_InrD[OF vp]
  let ?st' = "bind_var_local md x v1 st"
  note szs = stmt_szok_VarDecl[OF sz]
  \<comment> \<open>the initialiser\<close>
  from term_simD[OF IH low fr nm tt szs(2) ev] obtain ms1 where
    run1: "runs ctx ms St ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e ty v1"
    by blast
  let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1"
  let ?b = "MM_Next (MS_Mem ms1)"
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have vt1g: "value_has_type genv v1 (ity st ty)" by (rule fr_term_typed(1)[OF fr tt ev])
  have vt1: "value_has_type ?env v1 (ity st ty)" by (rule fr_term_typed(2)[OF fr tt ev])
  have re: "reach_blocks genv enc mem (ity st ty) v1 bs = {}"
    if "rep_val genv enc hmap mem (ity st ty) v1 bs" for mem bs
    by (rule value_position_reach(2)[OF fr vp[unfolded ev] vt1g cty that])
  have F1b: "?F1 \<subseteq> {..<?b}" by (rule foot_new_below[OF fr ext1])
  \<comment> \<open>the declaration and the store into the new variable\<close>
  have "\<exists>ms2 n cty. runs ctx ms1 ([decl] @ init) ms2 MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
          \<and> ?b < MM_Next (MS_Mem ms2)
          \<and> ((rep = VR_Scalar n cty \<and> scalar_ty ty = Some cty
                \<and> MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar cty ?b))
             \<or> (rep = VR_Buf n \<and> scalar_ty ty = None
                \<and> MiniCSemantics.lookup_var ms2 n = Some (MVar_Buf ?b)))
          \<and> val_at {?b} ms2 (MP_Addr ?b 0) (ity st ty) v1"
    by (rule decl_init_run[OF fr1 nm1 dl il wk szs(1) r1 F1b vt1g]) (rule re)
  then obtain ms2 n cty where run2: "runs ctx ms1 ([decl] @ init) ms2 MO_Normal" and ext2: "mext ms1 ms2"
    and nm2: "names_ok ms2 s'" and nx2: "?b < MM_Next (MS_Mem ms2)"
    and rep: "(rep = VR_Scalar n cty \<and> scalar_ty ty = Some cty
                 \<and> MiniCSemantics.lookup_var ms2 n = Some (MVar_Scalar cty ?b))
              \<or> (rep = VR_Buf n \<and> scalar_ty ty = None
                 \<and> MiniCSemantics.lookup_var ms2 n = Some (MVar_Buf ?b))"
    and va: "val_at {?b} ms2 (MP_Addr ?b 0) (ity st ty) v1"
    by (elim exE conjE)
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
  have bnew: "?b \<in> new_blocks ms ms2" using mext_next[OF ext1] nx2 by (simp add: new_blocks_def)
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
  have lko: "tyenv_lookup_var (CG_TyEnv cg') y = tyenv_lookup_var ?env y" if "y \<noteq> x" for y
    unfolding cgE env' using that by (simp add: tyenv_lookup_var_def split: option.splits)
  let ?envX = "?env \<lparr> TE_LocalVars := fmupd x ty (TE_LocalVars ?env),
                       TE_ConstLocals := fminus (TE_ConstLocals ?env) {|x|} \<rparr>"
  have alloc: "(st \<lparr> IS_Store := IS_Store st @ [v1] \<rparr>, length (IS_Store st)) = alloc_store st v1"
    by (simp add: Let_def)
  have "state_matches_env (bind_mutable_local x v1 st) ?envX (FM_Typing fm @ [ity st ty])"
    by (rule state_matches_env_add_nonconst_local[OF fr_matches[OF fr] vt1 alloc _ refl])
       (simp add: Let_def)
  then have smeX: "state_matches_env ?st' ?envX (FM_Typing fm @ [ity st ty])"
    by (simp only: bind_var_local_eq state_matches_env_IS_Owned_irrelevant)
  have matches': "state_matches_env ?st' (CG_TyEnv cg') (FM_Typing fm @ [ity st ty])"
    unfolding cgE by (rule state_matches_env_transfer[OF smeX]) (simp_all add: env')
  \<comment> \<open>the relation and the invariant with the new cell\<close>
  define fm' where "fm' = (fm_push fm (ity st ty) (?b, 0) (MM_Next (MS_Mem ms2)))
                             \<lparr> FM_Foot := insert ?b (FM_Foot fm),
                               FM_Mut := insert (length (IS_Store st)) (FM_Mut fm) \<rparr>"
  note bm = frame_bind_mut[OF fr si ext cgV wf' tables' notghost' ret' rty' tvs lkx lko matches' cty rep
                              bnew va re fm'_def]
  have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms2"
    by (rule ext_frame_mono[OF mext_ext_frame[OF ext fr_mem_wf[OF fr]]]) simp_all
  have hp: "FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms2" using bm(5) by simp
  have len: "length (IS_Store st) \<le> length (IS_Store ?st')" by (simp add: bind_var_local_eq Let_def)
  \<comment> \<open>nothing is lost: the old cells are as they were, and the new cell is an owner\<close>
  have ls: "leak_step fm st ms fm' ?st' ms2"
  proof (rule leak_step_grow[OF fr mextw_keeps[OF ext fr_foot_below[OF fr]] mextw_new[OF ext] bm(4)])
    fix a assume "a < length (IS_Store st)"
    then show "IS_Store ?st' ! a = IS_Store st ! a"
      by (simp add: bind_var_local_eq Let_def nth_append del: bind_var_local.simps)
  next
    fix a assume a: "a \<in> FM_Mut fm'" and ge: "length (IS_Store st) \<le> a"
    have fmM: "FM_Mut fm' = insert (length (IS_Store st)) (FM_Mut fm)" unfolding fm'_def by simp
    have "a \<notin> FM_Mut fm" using ge mut_len[OF fr_owned[OF fr], of a] by auto
    with a have a_eq: "a = length (IS_Store st)" unfolding fmM by simp
    obtain state' where r': "res = Continue state'"
      and "fmlookup (IS_Locals state') x = Some (length (IS_Store st))"
      and ow: "length (IS_Store st) |\<in>| IS_Owned state'"
      by (rule interp_VarDecl_owner[OF ex fr_mode[OF fr]])
    have "state' = ?st'" using r'[unfolded res] by (simp del: bind_var_local.simps)
    with ow show "a |\<in>| IS_Owned ?st'" unfolding a_eq by (simp del: bind_var_local.simps)
  next
    fix a assume "a |\<in>| IS_Owned st"
    then show "a |\<in>| IS_Owned ?st'" by (simp add: bind_var_local_eq Let_def del: bind_var_local.simps)
  qed
  show "stmt_post cg' s' fm st ms S res"
    unfolding res by (rule stmt_post_ContinueI[OF run nm2 ef bm(4) hp len bm(1) bm(2) bm(3) ls])
qed

end

end
