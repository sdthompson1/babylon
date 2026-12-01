theory SimTermCall
  imports SimTermBase
begin

(* ========================================================================== *)
(* The simulation of terms: a call inside a term *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Helpers\<close>

(* A function that a term may call has no ref parameter: the typing of the
   call says that every parameter is by value. *)
lemma pure_call_typed_info:
  assumes "core_term_type env NotGhost (CoreTm_FunctionCall f tys args) = Some rty"
  obtains info where "fmlookup (TE_Functions env) f = Some info"
    and "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and "\<not> FI_Impure info"
proof -
  from assms obtain info where info: "fmlookup (TE_Functions env) f = Some info"
    by (auto split: option.splits)
  from assms info have "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)" and "\<not> FI_Impure info"
    by (auto simp: Let_def split: if_splits)
  with info show thesis by (rule that)
qed

(* No function of the module has a ghost parameter. *)
lemma fr_no_ghost_params:
  assumes "frame_rel cg fm st ms" and "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
  shows "no_ghost_params info"
proof -
  have "fmlookup (TE_Functions genv) f = Some info"
    using assms(2) same_tablesD(4)[OF fr_tables[OF assms(1)]] by simp
  with gf show ?thesis unfolding core_module_ghost_free_def by blast
qed

(* The declared return type, by its RetKind. *)
lemma ret_kind_ScalarD: "ret_kind ty = RK_Scalar cty \<Longrightarrow> scalar_ty ty = Some cty"
  by (auto simp: ret_kind_def split: option.splits if_splits)

lemma ret_kind_UnitD: "ret_kind ty = RK_Unit \<Longrightarrow> ty = CoreTy_Record []"
  by (auto simp: ret_kind_def split: option.splits if_splits)

(* The value of the unit type takes no bytes: it is at the start of any
   live block, and reaches nothing. *)
lemma val_at_unit:
  assumes "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data" and "b \<in> F"
  shows "val_at F ms (MP_Addr b 0) (CoreTy_Record []) (CV_Record [])"
proof (rule val_atI[where bs = "[]"])
  show "ptr_in F (MP_Addr b 0)" using assms(2) by simp
  show "mem_read (MS_Mem ms) (MP_Addr b 0) (gsz genv enc (CoreTy_Record [])) = Some []"
    using assms(1) by (simp add: mem_read_def)
  show "rep_val genv enc hmap (MS_Mem ms) (CoreTy_Record []) (CV_Record []) []" by simp
  show "reach_blocks genv enc (MS_Mem ms) (CoreTy_Record []) (CV_Record []) [] \<subseteq> F" by simp
qed


section \<open>A call inside a term\<close>

(* From the call claim at lower fuel. The function is pure, so Core hands
   back the state it was given (pure_call_state, SimCoreFacts.thy), the call
   has no ref argument, and its frame clause with the equal worlds is mext
   (ext_frame_mext). The result is the value, the return buffer (loaded if
   the static type is scalar), or a dummy place for the unit type. *)
lemma term_sim_own_FunctionCall:
  assumes IH: "call_sim k f tys args"
  shows "term_sim_own (Suc k) (CoreTm_FunctionCall f tys args)"
proof (rule term_sim_ownI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and rty v
  assume low: "lower_term cg (CoreTm_FunctionCall f tys args) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_FunctionCall f tys args) = Some rty"
    and sz: "term_szok cg st (CoreTm_FunctionCall f tys args)"
    and ev: "interp_term d (Suc k) st (CoreTm_FunctionCall f tys args) = Inr v"
  let ?env = "CG_TyEnv cg"
  \<comment> \<open>the typing of the call\<close>
  from pure_call_typed_info[OF ty] obtain info where
    info: "fmlookup (TE_Functions ?env) f = Some info"
    and vars: "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    by blast
  let ?subst = "fmap_of_list (zip (FI_TyArgs info) tys)"
  let ?irty = "apply_subst ?subst (FI_ReturnType info)"
  note ct = call_typed_pure[OF ty info fr_no_ghost_params[OF fr info]]
  have rty: "rty = ?irty" by (rule ct(2))
  have lens: "length args = length (FI_TmArgs info)" using ct(1) unfolding call_args_typed_def by simp
  have noref: "fst (snd (FI_TmArgs info ! i)) \<noteq> Ref" if i: "i < length args" for i
  proof -
    have "FI_TmArgs info ! i \<in> set (FI_TmArgs info)" using i lens by simp
    with vars show ?thesis by (auto simp: list_all_iff split_beta)
  qed
  have wr: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue ?env (args ! i)"
    using noref by blast
  \<comment> \<open>the sizes\<close>
  note szs = term_all_FunctionCall[OF sz]
  have szr: "szok st ?irty"
  proof -
    from term_all_type[OF sz] obtain ty' where
      "core_term_type ?env NotGhost (CoreTm_FunctionCall f tys args) = Some ty'" and "szok st ty'"
      by blast
    with ty rty show ?thesis by simp
  qed
  \<comment> \<open>Core: the call returns the state it was given\<close>
  from ev have pure: "is_pure_fun st f" by (simp split: if_splits del: is_pure_fun.simps)
  with ev obtain st' where call: "interp_function_call d k st f tys args = Inr (st', v)"
    by (auto split: sum.splits simp del: is_pure_fun.simps)
  have st': "st' = st" by (rule pure_call_state[OF pure fr_matches[OF fr] call])
  \<comment> \<open>the lowering\<close>
  let ?K = "\<lambda>(S, res).
        (case call_result_expr rty res of
           Some e \<Rightarrow> cg_return (S, e)
         | None \<Rightarrow> cg_bind (fresh_name (CG_Fun cg) ''unit'')
                     (\<lambda>tmp. cg_return (S @ [MS_DeclBuf tmp (u64_lit 1)], ME_AddrOf tmp)))"
  have unf: "lower_term cg (CoreTm_FunctionCall f tys args) s = cg_bind (lower_call cg f tys args) ?K s"
    unfolding lower_term.simps by (simp add: cg_bind_def ty_of_Some[OF ty])
  from low[unfolded unf] obtain r1 s1 where lc': "lower_call cg f tys args s = Inr (r1, s1)"
    and k1': "?K r1 s1 = Inr ((S, e), s')"
    by (rule cg_bind_InrE)
  obtain S1 res where r1: "r1 = (S1, res)" by (cases r1)
  have lc: "lower_call cg f tys args s = Inr ((S1, res), s1)" using lc' r1 by simp
  have k1: "(case call_result_expr rty res of
               Some e \<Rightarrow> cg_return (S1, e)
             | None \<Rightarrow> cg_bind (fresh_name (CG_Fun cg) ''unit'')
                         (\<lambda>tmp. cg_return (S1 @ [MS_DeclBuf tmp (u64_lit 1)], ME_AddrOf tmp))) s1
            = Inr ((S, e), s')"
    using k1' unfolding r1 by simp
  \<comment> \<open>the call claim\<close>
  obtain ms1 F' H' where run1: "runs ctx ms S1 ms1 MO_Normal" and nm1: "names_ok ms1 s1"
    and ef0: "\<forall>R X. (\<forall>i a path fuel'. i < length args \<longrightarrow> fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow>
                    interp_lvalue d fuel' True st (args ! i) = Inr (a, path) \<longrightarrow>
                    loc_covered fm st ms a path R X)
               \<longrightarrow> ext_frame R X ms ms1"
    and "FM_Foot fm \<subseteq> F'" and "F' \<subseteq> FM_Foot fm \<union> new_blocks ms ms1"
    and "H' \<subseteq> FM_Heap fm \<union> new_blocks ms ms1"
    and fr1: "frame_rel cg (fm \<lparr> FM_Foot := F', FM_Heap := H' \<rparr>) st' ms1"
    and cr: "call_res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms ms1 (FI_ReturnType info) ?irty res v"
    by (rule call_simD[OF IH lc fr nm info ct(1) wr conjunct1[OF szs] conjunct2[OF szs] szr call])
       (rule that; assumption)
  have ef: "ext_frame {} {} ms ms1" by (rule ef0[rule_format]) (use noref in blast)
  have w: "MS_World ms1 = MS_World ms"
    using fr_world[OF fr1] fr_world[OF fr] unfolding st' by simp
  have ext1: "mext ms ms1" by (rule ext_frame_mext[OF ef w])
  let ?F1 = "FM_Foot fm \<union> new_blocks ms ms1"
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e rty v
              \<and> (scalar_ty rty = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st rty) v))"
  proof (cases "ret_kind (FI_ReturnType info)")
    case (RK_Scalar cty)
    \<comment> \<open>a scalar declared type: the value; the static type is the declared one\<close>
    from cr RK_Scalar obtain e1 mv where res: "res = CR_Scalar e1" and st1: "stable ?F1 ms1 e1"
      and sv: "scalar_val hmap v = Some mv" and ht: "val_has_ty mv cty"
      and e1v: "eval_expr enc ms1 e1 = Some mv"
      unfolding call_res_ok_def by auto
    have sc0: "scalar_ty (FI_ReturnType info) = Some cty" by (rule ret_kind_ScalarD[OF RK_Scalar])
    have sc: "scalar_ty rty = Some cty" unfolding rty scalar_ty_ity[OF sc0] by (rule sc0)
    from k1 have Se: "S = S1" "e = e1" "s' = s1" unfolding res by (simp_all add: call_result_expr_def)
    have r: "res_ok ?F1 st ms1 e rty v" unfolding Se by (rule res_ok_scalarI[OF sc sv ht e1v st1])
    show ?thesis unfolding Se(1,3) using run1 ext1 nm1 r sc by (intro exI[of _ ms1]) simp
  next
    case RK_Buf
    \<comment> \<open>the return buffer, loaded if the instantiated type is scalar\<close>
    from cr RK_Buf obtain p q where res: "res = CR_Place p" and stp: "stable ?F1 ms1 p"
      and pv: "eval_expr enc ms1 p = Some (MV_Ptr q)"
      and va: "val_at (new_blocks ms ms1) ms1 q (ity st rty) v"
      unfolding call_res_ok_def rty by auto
    from k1 have Se: "S = S1" "e = load_at rty p" "s' = s1" unfolding res by (simp_all add: call_result_expr_def)
    have po: "place_ok ?F1 st ms1 p rty v"
      by (rule place_okI[OF pv val_at_mono[OF va] stp]) simp
    have r: "res_ok ?F1 st ms1 e rty v" unfolding Se by (rule place_ok_load_at[OF po])
    have own: "\<exists>q. eval_expr enc ms1 e = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms1) ms1 q (ity st rty) v"
      if "scalar_ty rty = None"
      unfolding Se load_at_def using that pv va by simp
    show ?thesis unfolding Se(1,3) using run1 ext1 nm1 r own by (intro exI[of _ ms1]) simp
  next
    case RK_Unit
    \<comment> \<open>the unit type: a dummy place, a new buffer of one byte\<close>
    from cr RK_Unit have res: "res = CR_Unit" and v: "v = CV_Record []"
      unfolding call_res_ok_def by simp_all
    have rtyU: "rty = CoreTy_Record []" unfolding rty ret_kind_UnitD[OF RK_Unit] by simp
    from k1 have "cg_bind (fresh_name (CG_Fun cg) ''unit'')
                    (\<lambda>tmp. cg_return (S1 @ [MS_DeclBuf tmp (u64_lit 1)], ME_AddrOf tmp)) s1
                  = Inr ((S, e), s')"
      unfolding res by (simp add: call_result_expr_def)
    then obtain tmp s2 where fn: "fresh_name (CG_Fun cg) ''unit'' s1 = Inr (tmp, s2)"
      and ret: "cg_return (S1 @ [MS_DeclBuf tmp (u64_lit 1)], ME_AddrOf tmp) s2 = Inr ((S, e), s')"
      by (rule cg_bind_InrE)
    from ret have Se: "S = S1 @ [MS_DeclBuf tmp (u64_lit 1)]" "e = ME_AddrOf tmp" "s' = s2" by simp_all
    note fnf = fresh_name_Inr[OF fn]
    have fresh: "MiniCSemantics.lookup_var ms1 tmp = None" by (rule names_ok_fresh[OF nm1 fnf(1)])
    let ?b = "MM_Next (MS_Mem ms1)"
    let ?ms2 = "declare_var ms1 tmp MVar_Buf 1"
    have esz: "eval_size (MC_Enc ctx) ms1 (u64_lit 1) = Some 1"
      by (simp add: eval_size_def eval_int_def int_fits_unsigned)
    have run2: "runs ctx ms1 [MS_DeclBuf tmp (u64_lit 1)] ?ms2 MO_Normal"
      by (rule runs_decl_buf(1)[OF fresh esz]) simp
    have ext2: "mext ms1 ?ms2" by (rule mext_declare[OF fresh])
    have run: "runs ctx ms S ?ms2 MO_Normal" unfolding Se by (rule runs_append[OF run1 run2])
    have ext: "mext ms ?ms2" by (rule mext_trans[OF ext1 ext2])
    have nm2: "names_ok ?ms2 s'" unfolding Se by (rule names_ok_declare[OF nm1 fnf(2)])
    have lk: "MiniCSemantics.lookup_var ?ms2 tmp = Some (MVar_Buf ?b)" by (simp add: lookup_var_declare)
    have ev2: "eval_expr enc ?ms2 e = Some (MV_Ptr (MP_Addr ?b 0))" unfolding Se by (simp add: lookup_var_declare)
    have bnew: "?b \<in> new_blocks ms ?ms2" using mext_next[OF ext1] by (simp add: new_blocks_def)
    have va: "val_at (new_blocks ms ?ms2) ?ms2 (MP_Addr ?b 0) (CoreTy_Record []) (CV_Record [])"
      by (rule val_at_unit[OF declare_var_block bnew])
    have va': "val_at (new_blocks ms ?ms2) ?ms2 (MP_Addr ?b 0) (ity st rty) v"
      unfolding rtyU v using va by simp
    let ?F = "FM_Foot fm \<union> new_blocks ms ?ms2"
    have po: "place_ok ?F st ?ms2 e rty v"
      by (rule place_okI[OF ev2 val_at_mono[OF va'] stable_AddrOf[OF lk, folded Se(2)]]) simp
    have r: "res_ok ?F st ?ms2 e rty v" by (rule res_ok_placeI[OF po]) (simp add: rtyU)
    show ?thesis using run ext nm2 r ev2 va' by (intro exI[of _ ?ms2]) simp
  qed
qed

end

end
