theory SimCallEnterRef
  imports SimCallLeave
begin

(* ========================================================================== *)
(* Stage 6c: the states that the body of a callee starts in, any parameters   *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* call_enter_pure (SimCallPure.thy) without the hypothesis that every
   parameter is by value, and for the relation only: bind_params of the
   values that the MS_Call passes against process_one_arg folded over the
   cleared state. The argument of a ref parameter resolved to a location
   (adr, path) of the caller's store, and the value passed is a place of it
   (arg_loc, SimCallCore.thy). The targets W and the kept paths K of the
   callee's frame map are parameters here: the relation does not read them.
   The statement invariant at entry is a separate lemma. *)

context codegen_sim
begin

lemma lv_place_fm_cong:
  fixes ms :: "'w MState"
  assumes "FM_Typing fm' = FM_Typing fm" and "FM_Regions fm' = FM_Regions fm" and "FM_Alias fm' = FM_Alias fm"
  shows "lv_place G fm' ms adr path q = lv_place G fm ms adr path q"
  unfolding lv_place_def cell_ty_def cell_ptr_def cell_pfx_def cell_loc_def assms ..

(* The cell of a by-value parameter i, as the entry makes it: the value is
   the argument's, the type the parameter's at the call's type arguments,
   and the region is where the bytes of the value are: the block of the
   parameter's own variable for a scalar parameter (a block that
   bind_params allocated, at or above N), and the place that was passed for
   any other. *)
definition param_cell :: "'w InterpState \<Rightarrow> 'w MState \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> FunInfo \<Rightarrow> TypeSubst
                          \<Rightarrow> CoreValue list \<Rightarrow> MVal list \<Rightarrow> nat \<Rightarrow> CoreValue \<Rightarrow> CoreType \<Rightarrow> Region \<Rightarrow> bool" where
  "param_cell st ms0 F0 N info subst vs avals i v ty r \<longleftrightarrow>
     v = vs ! i \<and> ty = ity st (apply_subst subst (fst (FI_TmArgs info ! i)))
     \<and> val_at F0 ms0 (region_ptr r) ty v
     \<and> (if is_scalar (fst (FI_TmArgs info ! i)) then N \<le> fst r else avals ! i = MV_Ptr (region_ptr r))"

(* param_arg_ok (SimCallPure.thy), saying which region it is. *)
lemma param_arg_region:
  fixes st :: "'w InterpState" and ms1 ms0 :: "'w MState"
  assumes ok: "arg_ok F1 st ms1 pty Var e ty v" and ev: "eval_expr enc ms1 e = Some av"
    and vt: "value_has_type genv v (ity st ty)"
    and sc: "is_scalar pty \<Longrightarrow> ty = pty"
    and vh: "var_holds F0 ms0 x (param_cty pty Var) av"
    and ag: "mem_agree F1 (MS_Mem ms1) (MS_Mem ms0)" and sub: "F1 \<subseteq> F0" and foot: "FM_Foot fm0 = F0"
    and newv: "\<forall>cty b. MiniCSemantics.lookup_var ms0 x = Some (MVar_Scalar cty b) \<longrightarrow> N \<le> b"
  shows "\<exists>r. val_at F0 ms0 (region_ptr r) (ity st ty) v
           \<and> rep_at fm0 tya ms0 (param_rep x pty Var) (r, ity st ty, [])
           \<and> cell_reach genv enc (MS_Mem ms0) (ity st ty) v r \<subseteq> F0
           \<and> (if is_scalar pty then N \<le> fst r else av = MV_Ptr (region_ptr r))"
proof (cases "scalar_ty pty")
  case None
  then have bp: "param_by_ptr pty Var" by (simp add: param_by_ptr_def)
  have ns: "\<not> is_scalar pty" using None by simp
  from ok bp have "place_ok F1 st ms1 e ty v" by (simp add: arg_ok_def)
  then obtain q where eq: "eval_expr enc ms1 e = Some (MV_Ptr q)" and va1: "val_at F1 ms1 q (ity st ty) v"
    by (rule place_okE)
  from ev eq have av: "av = MV_Ptr q" by simp
  have va0: "val_at F0 ms0 q (ity st ty) v" by (rule val_at_mono[OF val_at_agree[OF va1 ag] sub])
  from va0 obtain b off where q: "q = MP_Addr b off" by (rule val_atE)
  let ?r = "(b, off)"
  have rp: "region_ptr ?r = q" by (simp add: region_ptr_def q)
  have vh': "var_holds (FM_Foot fm0) ms0 x CTy_CharPtr (MV_Ptr q)"
    using vh bp unfolding foot av by (simp add: param_cty_def)
  have ra: "rep_at fm0 tya ms0 (param_rep x pty Var) (?r, ity st ty, [])"
    using vh' bp by (auto simp: param_rep_def rp)
  have va0r: "val_at F0 ms0 (region_ptr ?r) (ity st ty) v" unfolding rp by (rule va0)
  have rg: "if is_scalar pty then N \<le> fst ?r else av = MV_Ptr (region_ptr ?r)" using ns av rp by simp
  show ?thesis using va0r ra val_at_cell_reach[OF va0r] rg by (intro exI[of _ ?r]) simp
next
  case (Some cty)
  then have nbp: "\<not> param_by_ptr pty Var" by (simp add: param_by_ptr_def)
  have isc: "is_scalar pty" using Some by simp
  have ty: "ty = pty" using sc Some by simp
  have ity: "ity st ty = pty" unfolding ty by (rule scalar_ty_ity[OF Some])
  from ok nbp have "res_ok F1 st ms1 e pty v" by (simp add: arg_ok_def ty)
  then obtain mv where sv: "scalar_val hmap v = Some mv" and ht: "val_has_ty mv cty"
    and em: "eval_expr enc ms1 e = Some mv"
    by (rule res_ok_scalarD[OF _ Some])
  from ev em have av: "av = mv" by simp
  from vh nbp obtain b where lk: "MiniCSemantics.lookup_var ms0 x = Some (MVar_Scalar cty b)"
    and bF: "b \<in> F0" and ld: "mem_load enc (MS_Mem ms0) cty (MP_Addr b 0) = Some mv"
    unfolding var_holds_def av by (auto simp: param_cty_def Some)
  let ?r = "(b, 0 :: nat)"
  have rp: "region_ptr ?r = MP_Addr b 0" by (simp add: region_ptr_def)
  have vt': "value_has_type genv v pty" using vt unfolding ity .
  have va0: "val_at F0 ms0 (region_ptr ?r) (ity st ty) v"
    unfolding rp ity by (rule var_holds_val_at[OF lk ld Some sv vt' bF])
  have ra: "rep_at fm0 tya ms0 (param_rep x pty Var) (?r, ity st ty, [])"
    using lk nbp unfolding ity by (simp add: param_rep_def Some)
  have rg: "if is_scalar pty then N \<le> fst ?r else av = MV_Ptr (region_ptr ?r)"
    using isc newv[rule_format, OF lk] by simp
  show ?thesis using va0 ra val_at_cell_reach[OF va0] rg by (intro exI[of _ ?r]) simp
qed

lemma call_enter_rel:
  fixes st stn :: "'w InterpState" and ms1 ms0 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and chk: "check_fun_names (fset_of_list (module_fun_names m)) f cf info \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
              = Inr (u, st1)"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and cok: "callok st (f, tys)"
    and F1: "FM_Foot fm \<subseteq> F1" and F1b: "F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and bp: "bind_params enc (ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>) (fun_params cf info)
               (rvals @ svals @ avals) = Some ms0"
    and lr: "length rvals = length (ret_params info)" and ls: "length svals = length tys"
    and la: "length avals = length (FI_TmArgs info)"
    and sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and lvs: "length vs = length (FI_TmArgs info)"
    and args: "\<forall>i < length (FI_TmArgs info). \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                 \<and> arg_ok F1 st ms1 (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) e
                      (apply_subst subst (fst (FI_TmArgs info ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
    and refs: "\<forall>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow>
                 (\<exists>adr path q. rrs ! i = Inr (adr, path) \<and> avals ! i = MV_Ptr q
                    \<and> adr < length (IS_Store st)
                    \<and> type_at_path genv (FM_Typing fm ! adr) path
                        = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                    \<and> lv_place F1 fm ms1 adr path q)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and fm0: "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)},
                         FM_Base := MM_Next (MS_Mem ms1), FM_StoreBase := length (IS_Store st),
                         FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>"
  shows "\<exists>fmn. frame_rel (fun_cg m f cf info) fmn stn ms0 \<and> names_ok ms0 st1
           \<and> parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn
           \<and> pcells (param_cell st ms0 (FM_Foot fm0) (MM_Next (MS_Mem ms1)) info subst vs avals)
                 (cleared st info tys) ifargs (length (FI_TmArgs info)) fmn stn
           \<and> (\<forall>i < length (FI_TmArgs info). var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i)
                   (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))) (avals ! i))"
proof -
  let ?N1 = "MM_Next (MS_Mem ms1)"
  let ?msc = "ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>"
  let ?ps = "fun_params cf info"
  let ?vals = "rvals @ svals @ avals"
  let ?nr = "length (ret_params info)"
  let ?nt = "length (FI_TyArgs info)"
  let ?n = "length (FI_TmArgs info)"
  let ?tya = "callee_tyargs st info tys"
  let ?st0 = "cleared st info tys"
  let ?cgf = "fun_cg m f cf info"
  let ?NC = "param_cell st ms0 (FM_Foot fm0) (MM_Next (MS_Mem ms1)) info subst vs avals"
  define F0 where "F0 = F1 \<union> {?N1 ..< MM_Next (MS_Mem ms0)}"
  define fme where "fme = fm \<lparr> FM_Fun := f, FM_Foot := F0, FM_Base := ?N1,
                                FM_StoreBase := length (IS_Store st), FM_Ret := R, FM_Wr := {}, FM_Keep := {} \<rparr>"
  have fm0_def: "fm0 = fme \<lparr> FM_StoreBase := length (IS_Store st), FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>"
    unfolding fm0 fme_def F0_def by simp
  note cn = check_fun_names_Inr[OF chk]
  have dps: "distinct (map fst ?ps)" by (rule cn(4))
  have lps: "length ?ps = ?nr + ?nt + ?n" by (rule fun_params_length[OF len])
  have nx0: "MM_Next (MS_Mem ms0) = ?N1 + length ?ps" using bp_next[OF bp] by simp
  have old: "\<forall>b < ?N1. fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    using bp_old[OF bp] by simp
  have gl: "MS_Globals ms0 = MS_Globals ms1" using bp_globals[OF bp] by simp
  have wd: "MS_World ms0 = MS_World ms1" using bp_world[OF bp] by simp
  have wf0: "mem_wf (MS_Mem ms0)" by (rule bind_params_wf[OF bp]) (simp add: fr_mem_wf[OF fr])
  have nx: "?N1 \<le> MM_Next (MS_Mem ms0)" unfolding nx0 by simp
  have F0sub: "FM_Foot fm \<subseteq> F0" unfolding F0_def using F1 by blast
  have F1sub: "F1 \<subseteq> F0" unfolding F0_def by blast
  have F0b: "F0 \<subseteq> {..<MM_Next (MS_Mem ms0)}" unfolding F0_def using F1b nx by auto
  have ag: "mem_agree F1 (MS_Mem ms1) (MS_Mem ms0)" unfolding mem_agree_def using old F1b by auto
  have pin: "?N1 + i \<in> F0" if "i < length ?ps" for i unfolding F0_def nx0 using that by simp
  \<comment> \<open>the parameters hold the values passed\<close>
  have vh: "var_holds F0 ms0 (fst (?ps ! i)) (snd (?ps ! i)) (?vals ! i)" if "i < length ?ps" for i
    using bp_var_holds[OF bp dps that, of F0] pin[OF that] by simp
  have locals: "fmlookup (MS_Locals ms0) x = None" if "x \<notin> fst ` set ?ps" for x
    using bp_other[OF bp that] by simp
  \<comment> \<open>no parameter is named like a global, and every name bound is in use\<close>
  have used1: "fset (CS_Used st1) = fset fun_used \<union> set (map fst ?ps)" using cn(6) by simp
  have gdom: "fmdom (MS_Globals ms1) |\<subseteq>| fun_used" using fr_gvars[OF fr] unfolding gvars_ok_def by blast
  have nog: "\<forall>g. g |\<in>| fmdom (TE_GlobalVars genv) \<longrightarrow> fmlookup (MS_Locals ms0) g = None"
  proof (intro allI impI)
    fix g assume "g |\<in>| fmdom (TE_GlobalVars genv)"
    then obtain ty where "fmlookup (TE_GlobalVars genv) g = Some ty" by (auto simp: fmlookup_dom_iff)
    with fr_gvars[OF fr] have "fmlookup (MS_Globals ms1) g \<noteq> None" unfolding gvars_ok_def by fastforce
    then have "g |\<in>| fun_used" using gdom by (auto simp: fmlookup_dom_iff)
    then have "g \<notin> set (map fst ?ps)" using cn(5) by auto
    then show "fmlookup (MS_Locals ms0) g = None" using locals by simp
  qed
  have names: "names_ok ms0 st1"
    unfolding names_ok_def
  proof (intro allI impI)
    fix x assume lk: "MiniCSemantics.lookup_var ms0 x \<noteq> None"
    show "x |\<in>| CS_Used st1"
    proof (cases "x \<in> fst ` set ?ps")
      case True
      then show ?thesis using used1 by auto
    next
      case False
      with lk locals have "fmlookup (MS_Globals ms1) x \<noteq> None"
        by (simp add: MiniCSemantics.lookup_var_def gl)
      then have "x |\<in>| fun_used" using gdom by (auto simp: fmlookup_dom_iff)
      then show ?thesis using used1 by auto
    qed
  qed
  \<comment> \<open>the size parameters\<close>
  have sizes: "\<forall>i < length tys. var_holds F0 ms0 (size_param (FI_TyArgs info ! i)) CTy_U64
                                    (MV_U64 (int (gsz genv enc (ity st (tys ! i)))))"
  proof (intro allI impI)
    fix i assume i: "i < length tys"
    then have it: "i < ?nt" using tylen by simp
    have ip: "?nr + i < length ?ps" unfolding lps using it by simp
    have v: "?vals ! (?nr + i) = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
      using sv i lr ls by (simp add: nth_append)
    from vh[OF ip] show "var_holds F0 ms0 (size_param (FI_TyArgs info ! i)) CTy_U64
                                    (MV_U64 (int (gsz genv enc (ity st (tys ! i)))))"
      unfolding fun_params_size_nth[OF len it] v by simp
  qed
  \<comment> \<open>the cleared state\<close>
  have fre: "frame_rel (par_cg f cf info 0) fme ?st0 ms0"
    by (rule frame_rel_enter0[OF fr info len dist tylen tywk tycp tyrt cok gl wd nx old wf0 nog F0sub F0b sizes fme_def])
  have fr0: "frame_rel (par_cg f cf info 0) fm0 ?st0 ms0"
    unfolding fm0_def by (rule frame_rel_fields[OF fre])
  have fm0F: "FM_Foot fm0 = F0" and fm0H: "FM_Heap fm0 = FM_Heap fm"
    and fm0T: "FM_Typing fm0 = FM_Typing fm" and fm0Rg: "FM_Regions fm0 = FM_Regions fm"
    and fm0A: "FM_Alias fm0 = FM_Alias fm"
    unfolding fm0 F0_def by simp_all
  \<comment> \<open>the arguments of the by-value parameters\<close>
  have cty: "apply_subst ?tya (fst (FI_TmArgs info ! i)) = ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
    if i: "i < ?n" for i
    unfolding subst by (rule callee_ity[OF info tylen fun_sig_tyvars(1)[OF info i]])
  have vhi: "var_holds F0 ms0 (CF_Args cf ! i)
               (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))) (avals ! i)"
    if i: "i < ?n" for i
  proof -
    have ip: "?nr + ?nt + i < length ?ps" unfolding lps using i by simp
    have v: "?vals ! (?nr + ?nt + i) = avals ! i" using lr ls tylen by (simp add: nth_append)
    show ?thesis using vh[OF ip] unfolding fun_params_arg_nth[OF len i] v by simp
  qed
  have argv: "\<forall>i < ?n. fst (snd (FI_TmArgs info ! i)) = Var \<longrightarrow> (\<exists>v r. map Inr vs ! i = Inr v
                 \<and> value_has_type genv v (apply_subst ?tya (fst (FI_TmArgs info ! i)))
                 \<and> val_at (FM_Foot fm0) ms0 (region_ptr r) (apply_subst ?tya (fst (FI_TmArgs info ! i))) v
                 \<and> rep_at fm0 ?tya ms0 (param_rep (CF_Args cf ! i) (fst (FI_TmArgs info ! i)) Var)
                      (r, apply_subst ?tya (fst (FI_TmArgs info ! i)), [])
                 \<and> cell_reach genv enc (MS_Mem ms0) (apply_subst ?tya (fst (FI_TmArgs info ! i))) v r
                    \<subseteq> FM_Heap fm0 \<union> {..<MM_Next (MS_Mem ms0)}
                 \<and> ?NC i v (apply_subst ?tya (fst (FI_TmArgs info ! i))) r)"
  proof (intro allI impI)
    fix i assume i: "i < ?n" and vor: "fst (snd (FI_TmArgs info ! i)) = Var"
    let ?pty = "fst (FI_TmArgs info ! i)"
    let ?ty = "apply_subst subst ?pty"
    from args[rule_format, OF i] obtain e where
      vt: "value_has_type genv (vs ! i) (ity st ?ty)"
      and ok: "arg_ok F1 st ms1 ?pty Var e ?ty (vs ! i)"
      and ev: "eval_expr enc ms1 e = Some (avals ! i)"
      unfolding vor by blast
    have sc: "?ty = ?pty" if "is_scalar ?pty"
    proof -
      from that obtain c where "scalar_ty ?pty = Some c" by auto
      then show ?thesis by (rule scalar_ty_ity)
    qed
    have newv: "\<forall>cty b. MiniCSemantics.lookup_var ms0 (CF_Args cf ! i) = Some (MVar_Scalar cty b) \<longrightarrow> ?N1 \<le> b"
    proof -
      have ip: "?nr + ?nt + i < length ?ps" unfolding lps using i by simp
      have "MiniCSemantics.lookup_var ms0 (fst (?ps ! (?nr + ?nt + i)))
            = Some (MVar_Scalar (snd (?ps ! (?nr + ?nt + i))) (?N1 + (?nr + ?nt + i)))"
        using bp_local[OF bp dps ip] by (simp add: MiniCSemantics.lookup_var_def)
      then show ?thesis unfolding fun_params_arg_nth[OF len i] by simp
    qed
    from param_arg_region[OF ok ev vt sc vhi[OF i, unfolded vor] ag F1sub fm0F newv, where tya = ?tya] obtain r where
      va: "val_at F0 ms0 (region_ptr r) (ity st ?ty) (vs ! i)"
      and ra: "rep_at fm0 ?tya ms0 (param_rep (CF_Args cf ! i) ?pty Var) (r, ity st ?ty, [])"
      and cr: "cell_reach genv enc (MS_Mem ms0) (ity st ?ty) (vs ! i) r \<subseteq> F0"
      and rg: "if is_scalar ?pty then ?N1 \<le> fst r else avals ! i = MV_Ptr (region_ptr r)"
      by blast
    have nc: "?NC i (vs ! i) (ity st ?ty) r" unfolding param_cell_def fm0F using va rg by simp
    have vi: "map Inr vs ! i = Inr (vs ! i)" using i lvs by simp
    show "\<exists>v r. map Inr vs ! i = Inr v
                 \<and> value_has_type genv v (apply_subst ?tya ?pty)
                 \<and> val_at (FM_Foot fm0) ms0 (region_ptr r) (apply_subst ?tya ?pty) v
                 \<and> rep_at fm0 ?tya ms0 (param_rep (CF_Args cf ! i) ?pty Var) (r, apply_subst ?tya ?pty, [])
                 \<and> cell_reach genv enc (MS_Mem ms0) (apply_subst ?tya ?pty) v r
                    \<subseteq> FM_Heap fm0 \<union> {..<MM_Next (MS_Mem ms0)}
                 \<and> ?NC i v (apply_subst ?tya ?pty) r"
      unfolding cty[OF i] using vi vt va[folded fm0F] ra cr[folded fm0F] F0b[folded fm0F] nc
      by (intro exI[of _ "vs ! i"] exI[of _ r]) blast
  qed
  \<comment> \<open>the arguments of the ref parameters\<close>
  have argr: "\<forall>i < ?n. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>adr path q w. rrs ! i = Inr (adr, path)
                 \<and> map Inr vs ! i = Inr w \<and> adr < length (IS_Store ?st0)
                 \<and> type_at_path genv (FM_Typing fm0 ! adr) path = Some (apply_subst ?tya (fst (FI_TmArgs info ! i)))
                 \<and> var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i) CTy_CharPtr (MV_Ptr q)
                 \<and> lv_place (FM_Foot fm0) fm0 ms0 adr path q)"
  proof (intro allI impI)
    fix i assume i: "i < ?n" and vor: "fst (snd (FI_TmArgs info ! i)) = Ref"
    from refs[rule_format, OF i vor] obtain adr path q where rk: "rrs ! i = Inr (adr, path)"
      and av: "avals ! i = MV_Ptr q" and a: "adr < length (IS_Store st)"
      and tp: "type_at_path genv (FM_Typing fm ! adr) path
               = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))"
      and lp: "lv_place F1 fm ms1 adr path q"
      by blast
    have vi: "map Inr vs ! i = Inr (vs ! i)" using i lvs by simp
    have vhq: "var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i) CTy_CharPtr (MV_Ptr q)"
      using vhi[OF i] unfolding vor av fm0F by (simp add: param_cty_def param_by_ptr_def)
    have "lv_place F0 fm ms0 adr path q"
      using lp unfolding lv_place_def by (intro place_of_mono[OF place_of_agree[OF ag] F1sub])
    then have lp0: "lv_place (FM_Foot fm0) fm0 ms0 adr path q"
      unfolding fm0F lv_place_fm_cong[OF fm0T fm0Rg fm0A] .
    show "\<exists>adr path q w. rrs ! i = Inr (adr, path)
                 \<and> map Inr vs ! i = Inr w \<and> adr < length (IS_Store ?st0)
                 \<and> type_at_path genv (FM_Typing fm0 ! adr) path = Some (apply_subst ?tya (fst (FI_TmArgs info ! i)))
                 \<and> var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i) CTy_CharPtr (MV_Ptr q)
                 \<and> lv_place (FM_Foot fm0) fm0 ms0 adr path q"
      unfolding cty[OF i] fm0T using rk vi a tp vhq lp0
      by (intro exI[of _ adr] exI[of _ path] exI[of _ q] exI[of _ "vs ! i"]) simp
  qed
  have vor': "\<forall>i < ?n. fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))" by (rule ifv)
  have inv0: "parg_inv fm0 ?st0 ifargs rrs 0 fm0 ?st0" by (rule parg_inv_0) simp_all
  have fold0: "fold process_one_arg (drop 0 (zip ifargs (zip rrs (map Inr vs)))) (Inr ?st0) = Inr stn"
    using fold by simp
  have "\<exists>fmn. frame_rel (par_cg f cf info ?n) fmn stn ms0 \<and> parg_inv fm0 ?st0 ifargs rrs ?n fmn stn
           \<and> pcells ?NC ?st0 ifargs ?n fmn stn"
    by (rule frame_rel_pargs[where NC = ?NC, OF info len dist refl ifl ifn lrr _ vor' argv argr le_refl _ _ fr0 inv0 fold0 pcells_0])
       (simp_all add: lvs)
  then obtain fmn where frn0: "frame_rel (par_cg f cf info ?n) fmn stn ms0"
    and inv: "parg_inv fm0 ?st0 ifargs rrs ?n fmn stn"
    and pcs: "pcells ?NC ?st0 ifargs ?n fmn stn" by blast
  have frn: "frame_rel ?cgf fmn stn ms0" using frn0 unfolding par_cg_full[OF len] .
  have pv: "\<forall>i < ?n. var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i)
              (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))) (avals ! i)"
    unfolding fm0F using vhi by blast
  show ?thesis using frn names inv pcs pv by blast
qed

end

end
