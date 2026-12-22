theory SimStmtAssign
  imports SimLeak SimStmtStore SimStmtLower SimTermStore SimTermProj
begin

(* ========================================================================== *)
(* The simulation of statements: an assignment                                *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* `lv = t`. Core resolves lv to a cell and a path, evaluates t in a value
   position and updates the cell at the path. The generated code is the
   statements of t and then the store: an assignment to the MiniC scalar
   when lv is a variable held in one, and otherwise the statements of the
   address of lv followed by a store or a copy through it (lower_store).
   Neither the term nor the address computation changes the Core state, so
   the order of the two does not matter.

   The statements before the store write only new blocks (mext); the store
   itself writes the bytes of the value at the place of the path, which is
   inside the frame's write set, and everything else follows from
   frame_store, for every path that the lvalue can resolve to (array casts
   included). *)

context codegen_sim
begin

section \<open>Helpers\<close>

lemma mem_read_range_ok: "mem_read mem p n = Some bs \<Longrightarrow> ptr_range_ok mem p n"
  unfolding mem_read_def ptr_range_ok_def by (auto split: MPtr.splits option.splits if_splits)

lemma lv_place_mono: "lv_place G fm ms adr path q \<Longrightarrow> G \<subseteq> G' \<Longrightarrow> lv_place G' fm ms adr path q"
  unfolding lv_place_def by (rule place_of_mono)

(* The two forms of lower_store. *)
lemma lower_store_cases:
  assumes "lower_store cg lv ty e s = Inr (Ss, s')"
  shows "(\<exists>x n cty. lv = CoreTm_Var x \<and> fmlookup (CG_Vars cg) x = Some (VR_Scalar n cty)
                    \<and> Ss = [MS_Assign n e] \<and> s' = s)
         \<or> (\<exists>S1 a. lower_addr cg lv s = Inr ((S1, a), s') \<and> Ss = S1 @ [store_at cg ty a e])"
proof -
  have "(\<exists>x n cty. lv = CoreTm_Var x \<and> fmlookup (CG_Vars cg) x = Some (VR_Scalar n cty)
                    \<and> Ss = [MS_Assign n e] \<and> s' = s)
      \<or> cg_bind (lower_addr cg lv) (\<lambda>(S, a). cg_return (S @ [store_at cg ty a e])) s = Inr (Ss, s')"
    using assms unfolding lower_store_def
    by (cases lv) (auto simp: cg_return_def split: option.splits VarRep.splits simp del: lower_addr.simps)
  then show ?thesis
    by (auto simp: cg_return_def split: prod.splits elim!: cg_bind_InrE simp del: lower_addr.simps)
qed


section \<open>The store\<close>

(* The statements of lower_store, run after those of the right-hand side:
   they lead to a state (the one before the last statement, ms2) in which
   the location is at a place q, and the last statement writes there the
   bytes that represent the value in that state. *)
lemma assign_store:
  fixes st :: "'w InterpState" and ms1 :: "'w MState"
  assumes IHl: "lvalue_sim k lv"
    and ls: "lower_store cg lv ty e s1 = Inr (Ss, s')"
    and fr1: "frame_rel cg fm st ms1" and nm1: "names_ok ms1 s1"
    and tl: "core_term_type (CG_TyEnv cg) NotGhost lv = Some ty" and szl: "term_szok cg st lv"
    and lv: "interp_lvalue d k True st lv = Inr (adr, path)"
    and gv: "get_value_at_path (IS_Store st ! adr) path = Inr vold"
    and al: "FM_Alias fm adr = None"
    and F: "F \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and r1: "res_ok F st ms1 e ty v'" and vt: "value_has_type genv v' (ity st ty)"
  shows "\<exists>ms2 q bs' m'. runs ctx ms1 Ss (ms2 \<lparr> MS_Mem := m' \<rparr>) MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
           \<and> lv_place UNIV fm ms2 adr path q
           \<and> mem_write (MS_Mem ms2) q bs' = Some m'
           \<and> rep_val genv enc hmap (MS_Mem ms2) (ity st ty) v' bs'"
proof -
  let ?gty = "ity st ty" and ?env = "CG_TyEnv cg"
  note lt = fr_lvalue_typed[OF fr1 tl lv]
  have wk: "is_well_kinded ?env ty" by (rule core_term_type_well_kinded[OF tl fr_wf[OF fr1]])
  have szk: "szok st ty" by (rule term_szok_type[OF szl tl])
  \<comment> \<open>in a state ms2 in which the location is at q and the result is valid, the bytes can be written\<close>
  have wrt: "\<exists>bs' m'. length bs' = gsz genv enc ?gty
                \<and> rep_val genv enc hmap (MS_Mem ms2) ?gty v' bs'
                \<and> mem_write (MS_Mem ms2) q bs' = Some m'
                \<and> (case scalar_ty ty of
                      Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v' = Some mv \<and> eval_expr enc ms2 e = Some mv
                                        \<and> val_has_ty mv cty \<and> bs' = encode_val enc mv
                    | None \<Rightarrow> \<exists>p. eval_expr enc ms2 e = Some (MV_Ptr p) \<and> ptr_in F p
                                   \<and> mem_read (MS_Mem ms2) p (gsz genv enc ?gty) = Some bs')"
    if fr2: "frame_rel cg fm st ms2" and r2: "res_ok F st ms2 e ty v'"
      and lp: "lv_place UNIV fm ms2 adr path q" for ms2 :: "'w MState" and q
  proof -
    from res_ok_bytes_ex[OF r2 vt] obtain bs' where len: "length bs' = gsz genv enc ?gty"
      and rep: "rep_val genv enc hmap (MS_Mem ms2) ?gty v' bs'"
      and kk: "case scalar_ty ty of
                  Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v' = Some mv \<and> eval_expr enc ms2 e = Some mv
                                    \<and> val_has_ty mv cty \<and> bs' = encode_val enc mv
                | None \<Rightarrow> \<exists>p. eval_expr enc ms2 e = Some (MV_Ptr p) \<and> ptr_in F p
                               \<and> mem_read (MS_Mem ms2) p (gsz genv enc ?gty) = Some bs'"
      by (elim exE conjE)
    from lv_place_read[OF fr2 lt(1) al lp gv] obtain ty' bs0 where
      tp': "type_at_path genv (FM_Typing fm ! adr) path = Some ty'"
      and rd: "mem_read (MS_Mem ms2) q (gsz genv enc ty') = Some bs0"
      by blast
    from tp' lt(2) have ty': "ty' = ?gty" by simp
    have rng: "ptr_range_ok (MS_Mem ms2) q (gsz genv enc ?gty)"
      by (rule mem_read_range_ok[OF rd[unfolded ty']])
    from ptr_range_ok_write[OF rng len] obtain m' where wr: "mem_write (MS_Mem ms2) q bs' = Some m'" by blast
    show ?thesis using len rep wr kk by blast
  qed
  from lower_store_cases[OF ls] show ?thesis
  proof (elim disjE exE conjE)
    \<comment> \<open>a variable held in a MiniC scalar\<close>
    fix x n cty
    assume lvx: "lv = CoreTm_Var x" and lk: "fmlookup (CG_Vars cg) x = Some (VR_Scalar n cty)"
      and Ss: "Ss = [MS_Assign n e]" and s': "s' = s1"
    note vl = frame_rel_lvalue_Var[OF fr1 lv[unfolded lvx]]
    from fr_vars[OF fr1, unfolded vars_rel_def, rule_format, OF lk] vl(1)
    have ra: "rep_at fm (IS_TyArgs st) ms1 (VR_Scalar n cty) (loc_root fm (CL_Cell adr path))"
      and rk: "\<forall>sty. tyenv_lookup_var ?env x = Some sty \<longrightarrow> rep_kind_ok sty (VR_Scalar n cty)"
      by auto
    from ra obtain b where p0: "path = []"
      and lkn: "MiniCSemantics.lookup_var ms1 n = Some (MVar_Scalar cty b)"
      and reg: "FM_Regions fm ! adr = (b, 0)"
      by (auto simp: cell_loc_plain[OF al])
    have sc: "scalar_ty ty = Some cty" using rk var_typed[OF tl[unfolded lvx]] by simp
    let ?q = "MP_Addr b 0"
    have lp: "lv_place UNIV fm ms1 adr path ?q"
      unfolding lv_place_plain[OF al] p0 reg by (simp add: region_ptr_def)
    from wrt[OF fr1 r1 lp] obtain bs' m' mv where
      rep: "rep_val genv enc hmap (MS_Mem ms1) ?gty v' bs'"
      and wr: "mem_write (MS_Mem ms1) ?q bs' = Some m'"
      and ev: "eval_expr enc ms1 e = Some mv" and ht: "val_has_ty mv cty" and bs': "bs' = encode_val enc mv"
      unfolding sc by auto
    have st: "mem_store (MC_Enc ctx) (MS_Mem ms1) cty ?q mv = Some m'"
      unfolding ctx_enc mem_store_def using ht wr[unfolded bs'] by simp
    have run: "runs ctx ms1 Ss (ms1 \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
      unfolding Ss by (rule runs_single[OF runs1_Assign[OF ev[folded ctx_enc] assign_var_I[OF lkn st]]])
    have mx: "mext ms1 ms1" by simp
    show ?thesis using run mx nm1[folded s'] lp wr rep by blast
  next
    \<comment> \<open>through the address\<close>
    fix S1 a
    assume la: "lower_addr cg lv s1 = Inr ((S1, a), s')" and Ss: "Ss = S1 @ [store_at cg ty a e]"
    from lvalue_simD[OF IHl la fr1 nm1 tl szl lv gv] obtain ms2 q where
      run2: "runs ctx ms1 S1 ms2 MO_Normal" and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
      and eva: "eval_expr enc ms2 a = Some (MV_Ptr q)"
      and lp0: "lv_place (FM_Foot fm \<union> new_blocks ms1 ms2) fm ms2 adr path q"
      by blast
    have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr1 ext2])
    have r2: "res_ok F st ms2 e ty v'" by (rule res_ok_keeps[OF r1 mext_keeps[OF ext2 F]])
    have lp: "lv_place UNIV fm ms2 adr path q" by (rule lv_place_mono[OF lp0]) simp
    from wrt[OF fr2 r2 lp] obtain bs' m' where
      rep: "rep_val genv enc hmap (MS_Mem ms2) ?gty v' bs'"
      and wr: "mem_write (MS_Mem ms2) q bs' = Some m'"
      and kk: "case scalar_ty ty of
                  Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v' = Some mv \<and> eval_expr enc ms2 e = Some mv
                                    \<and> val_has_ty mv cty \<and> bs' = encode_val enc mv
                | None \<Rightarrow> \<exists>p. eval_expr enc ms2 e = Some (MV_Ptr p) \<and> ptr_in F p
                               \<and> mem_read (MS_Mem ms2) p (gsz genv enc ?gty) = Some bs'"
      by (elim exE conjE)
    have dp: "eval_ptr (MC_Enc ctx) ms2 a = Some q" unfolding ctx_enc eval_ptr_def eva by simp
    have run3: "runs1 ctx ms2 (store_at cg ty a e) (ms2 \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    proof (cases "scalar_ty ty")
      case None
      from kk[unfolded None] obtain p where ev: "eval_expr enc ms2 e = Some (MV_Ptr p)"
        and rd: "mem_read (MS_Mem ms2) p (gsz genv enc ?gty) = Some bs'" by auto
      have sp: "eval_ptr (MC_Enc ctx) ms2 e = Some p" unfolding ctx_enc eval_ptr_def ev by simp
      have sz: "eval_size (MC_Enc ctx) ms2 (cg_size cg ty) = Some (gsz genv enc ?gty)"
        unfolding ctx_enc eval_size_def eval_int_def eval_cg_size(1)[OF fr2 wk szk] by simp
      show ?thesis unfolding store_at_def None option.case
        by (rule runs1_Copy[OF dp sp sz rd wr])
    next
      case (Some cty)
      from kk[unfolded Some] obtain mv where ev: "eval_expr enc ms2 e = Some mv"
        and ht: "val_has_ty mv cty" and bs': "bs' = encode_val enc mv" by auto
      have st: "mem_store (MC_Enc ctx) (MS_Mem ms2) cty q mv = Some m'"
        unfolding ctx_enc mem_store_def using ht wr[unfolded bs'] by simp
      show ?thesis unfolding store_at_def Some option.case
        by (rule runs1_Store[OF dp ev[folded ctx_enc] st])
    qed
    have run: "runs ctx ms1 Ss (ms2 \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
      unfolding Ss by (rule runs_snoc[OF run2 run3])
    show ?thesis using run ext2 nm2 lp wr rep by blast
  qed
qed


section \<open>The case\<close>

lemma stmt_sim_Assign:
  assumes IHt: "term_sim k t" and IHl: "lvalue_sim k lv"
  shows "stmt_sim (Suc k) (CoreStmt_Assign g lv t)"
proof (rule stmt_simI)
  fix cg s S cg' s' fm and st :: "'w InterpState" and ms :: "'w MState" and env' res
  assume l: "lower_stmt cg (CoreStmt_Assign g lv t) s = Inr ((S, cg'), s')"
    and fr: "frame_rel cg fm st ms" and si: "stmt_inv cg fm st ms" and nm: "names_ok ms s"
    and ct0: "core_statement_type (CG_TyEnv cg) NotGhost (CoreStmt_Assign g lv t) = Some env'"
    and gf: "core_statement_ghost_free (CoreStmt_Assign g lv t)"
    and sz: "stmt_szok cg st (CoreStmt_Assign g lv t)"
    and ex0: "interp_statement d (Suc k) st (CoreStmt_Assign g lv t) = Inr res"
  let ?env = "CG_TyEnv cg"
  from gf have g: "g = NotGhost" by simp
  note ct = ct0[unfolded g] and ex = ex0[unfolded g]
  from ct obtain ty where tl: "core_term_type ?env NotGhost lv = Some ty"
    and cty: "is_complete_type ty" and tt: "core_term_type ?env NotGhost t = Some ty"
    by (auto split: if_splits option.splits)
  note kk = ty_of_bind_InrE[OF l[unfolded g lower_stmt.simps] tl]
  from kk obtain St e s1 Ss where low: "lower_term cg t s = Inr ((St, e), s1)"
    and ls: "lower_store cg lv ty e s1 = Inr (Ss, s')" and S: "S = St @ Ss" and cg': "cg' = cg"
    by (auto split: prod.splits elim!: cg_bind_InrE)
  from ex obtain adr path v' w where lv: "interp_lvalue d k True st lv = Inr (adr, path)"
    and vp: "value_position st (interp_term d k st t) = Inr v'"
    and upd: "update_value_at_path (IS_Store st ! adr) path v' = Inr w"
    and res: "res = Continue (st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>)"
    and ow: "overwrite_error st (get_value_at_path (IS_Store st ! adr) path) = None"
    by (auto split: sum.splits prod.splits simp: Let_def)
  let ?st' = "st \<lparr> IS_Store := (IS_Store st)[adr := w] \<rparr>"
  note ev = value_position_InrD[OF vp]
  note szs = stmt_szok_Assign[OF sz]
  note lt = fr_lvalue_typed[OF fr tl lv]
  note lw = lvalue_writable[OF fr si lv]
  from update_value_at_path_get[OF upd] obtain vold where
    gv: "get_value_at_path (IS_Store st ! adr) path = Inr vold" by blast
  \<comment> \<open>Core's rule L2: the value that the assignment replaces is not allocated\<close>
  have na: "\<not> is_allocated (IS_ExternAlloc st) vold"
    using ow fr_mode[OF fr] unfolding gv by (simp add: overwrite_error_None_iff)
  \<comment> \<open>the right-hand side\<close>
  from term_simD[OF IHt low fr nm tt szs(2) ev] obtain ms1 where
    run1: "runs ctx ms St ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e ty v'"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have vtg: "value_has_type genv v' (ity st ty)" by (rule fr_term_typed(1)[OF fr tt ev])
  have vte: "value_has_type ?env v' (ity st ty)" by (rule fr_term_typed(2)[OF fr tt ev])
  \<comment> \<open>the store\<close>
  have "\<exists>ms2 q bs' m'. runs ctx ms1 Ss (ms2 \<lparr> MS_Mem := m' \<rparr>) MO_Normal \<and> mext ms1 ms2 \<and> names_ok ms2 s'
           \<and> lv_place UNIV fm ms2 adr path q
           \<and> mem_write (MS_Mem ms2) q bs' = Some m'
           \<and> rep_val genv enc hmap (MS_Mem ms2) (ity st ty) v' bs'"
    by (rule assign_store[OF IHl ls fr1 nm1 tl szs(1) lv gv lw(4) foot_new_below[OF fr ext1] r1 vtg])
  then obtain ms2 q bs' m' where run2: "runs ctx ms1 Ss (ms2 \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and ext2: "mext ms1 ms2" and nm2: "names_ok ms2 s'"
    and lp: "lv_place UNIV fm ms2 adr path q"
    and wr: "mem_write (MS_Mem ms2) q bs' = Some m'"
    and rep': "rep_val genv enc hmap (MS_Mem ms2) (ity st ty) v' bs'"
    by (elim exE conjE)
  let ?ms3 = "ms2 \<lparr> MS_Mem := m' \<rparr>"
  have ext: "mext ms ms2" by (rule mext_trans[OF ext1 ext2])
  have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr ext])
  have si2: "stmt_inv cg fm st ms2" by (rule stmt_inv_mext[OF fr si ext])
  \<comment> \<open>the Core state after the update matches the environment\<close>
  have old: "value_has_type ?env (IS_Store st ! adr) (FM_Typing fm ! adr)"
    unfolding fr_value_has_type_genv[OF fr] by (rule cell_typed[OF fr lt(1)])
  have tpe: "type_at_path ?env (FM_Typing fm ! adr) path = Some (ity st ty)"
    using lt(2) unfolding fr_type_at_path_genv[OF fr] .
  have neww: "value_has_type ?env w (FM_Typing fm ! adr)"
    by (rule update_value_at_path_preserves_type[OF old upd tpe vte])
  have sm: "state_matches_env ?st' ?env (FM_Typing fm)"
    by (rule state_matches_env_update_store[OF fr_matches[OF fr] lt(1) neww refl])
  \<comment> \<open>the relation and the invariant after the store\<close>
  have re': "reach_blocks genv enc (MS_Mem ms2) (ity st ty) v' bs' = {}"
    by (rule value_position_reach(2)[OF fr vp[unfolded ev] vtg cty rep'])
  note fs = frame_store[OF fr2 si2 lt(1) lw(1) lp lt(2) fr_ity_complete[OF fr cty] upd rep' re' wr sm]
  note wm = frame_wr_mext[OF fr si ext]
  have ef1: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms2"
    by (rule ext_frame_mono[OF mext_ext_frame[OF ext fr_mem_wf[OF fr]]]) simp_all
  have wl0: "wr_le ms (frame_R fm st ms2) (frame_X fm st ms2) (frame_R fm st ms) (frame_X fm st ms)"
    unfolding wm by simp
  have ef2: "ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ?ms3"
    by (rule ext_frame_trans[OF ef1 fs(3) wl0 stack_not_frame_X[OF si2] fr_mem_wf[OF fr]])
  have ef: "ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ?ms3"
    by (rule ext_frame_mono[OF ef2]) simp_all
  have wl: "wr_le ms (frame_R fm ?st' ?ms3) (frame_X fm ?st' ?ms3) (frame_R fm st ms) (frame_X fm st ms)"
    by (rule wr_le_later[OF fs(4)[unfolded wm] mext_next[OF ext]])
  have run: "runs ctx ms S ?ms3 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
  have nm3: "names_ok ?ms3 s'" by (rule names_ok_cong[OF nm2]) simp
  have hp: "FM_Heap fm \<subseteq> FM_Heap fm \<union> new_blocks ms ?ms3" by simp
  have len: "length (IS_Store st) \<le> length (IS_Store ?st')" by simp
  \<comment> \<open>nothing is lost: the statements of the terms, then the store\<close>
  have ls: "leak_step fm st ms fm ?st' ?ms3"
    by (rule leak_step_trans[OF leak_step_mext[OF fr ext]
          leak_store[OF fr2 si2 lt(1) lw(1) lp lt(2) fr_ity_complete[OF fr cty] upd rep' re' wr sm gv na]
          fm_kept_refl order_refl]) simp
  show "stmt_post cg' s' fm st ms S res"
    unfolding res cg' by (rule stmt_post_ContinueI[OF run nm3 ef fm_kept_refl hp len fs(1) fs(2) wl ls])
qed

end

end
