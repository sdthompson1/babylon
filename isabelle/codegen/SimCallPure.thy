theory SimCallPure
  imports SimCallArgs
begin

(* ========================================================================== *)
(* Stage 6c: entering the frame of a function without ref parameters          *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* The MiniC state that the body starts in is bind_params of the values that
   the MS_Call passes: the return buffer (if the function returns through
   one), the sizes of the type arguments, the arguments. The Core state is
   process_one_arg folded over the cleared state. This theory puts
   SimCallBind, SimCallEnter and SimCallEntry together: the relation, the
   statement invariant and names_ok between the two, for a function all of
   whose parameters are by value. *)

context codegen_sim
begin

section \<open>The parameters of the generated function\<close>

definition ret_params :: "FunInfo \<Rightarrow> (string \<times> CTy) list" where
  "ret_params info = (case ret_kind (FI_ReturnType info) of RK_Buf \<Rightarrow> [(ret_param, CTy_CharPtr)] | _ \<Rightarrow> [])"

lemma ret_params_Buf [simp]:
  "ret_kind (FI_ReturnType info) = RK_Buf \<Longrightarrow> ret_params info = [(ret_param, CTy_CharPtr)]"
  by (simp add: ret_params_def)

lemma ret_params_other:
  "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<Longrightarrow> ret_params info = []"
  by (simp add: ret_params_def split: RetKind.splits)

lemma fun_params_alt:
  "fun_params cf info
   = ret_params info @ map (\<lambda>v. (size_param v, CTy_U64)) (FI_TyArgs info)
     @ map (\<lambda>(x, (ty, vor, _)). (x, param_cty ty vor)) (zip (CF_Args cf) (FI_TmArgs info))"
  by (simp add: fun_params_def ret_params_def)

lemma fun_params_nth:
  assumes len: "length (CF_Args cf) = length (FI_TmArgs info)"
  shows fun_params_length:
      "length (fun_params cf info) = length (ret_params info) + length (FI_TyArgs info) + length (FI_TmArgs info)"
    and fun_params_ret0:
      "ret_kind (FI_ReturnType info) = RK_Buf \<Longrightarrow> fun_params cf info ! 0 = (ret_param, CTy_CharPtr)"
    and fun_params_size_nth:
      "i < length (FI_TyArgs info) \<Longrightarrow>
       fun_params cf info ! (length (ret_params info) + i) = (size_param (FI_TyArgs info ! i), CTy_U64)"
    and fun_params_arg_nth:
      "j < length (FI_TmArgs info) \<Longrightarrow>
       fun_params cf info ! (length (ret_params info) + length (FI_TyArgs info) + j)
       = (CF_Args cf ! j, param_cty (fst (FI_TmArgs info ! j)) (fst (snd (FI_TmArgs info ! j))))"
proof -
  show "length (fun_params cf info) = length (ret_params info) + length (FI_TyArgs info) + length (FI_TmArgs info)"
    unfolding fun_params_alt using len by simp
  show "ret_kind (FI_ReturnType info) = RK_Buf \<Longrightarrow> fun_params cf info ! 0 = (ret_param, CTy_CharPtr)"
    unfolding fun_params_alt by simp
  show "i < length (FI_TyArgs info) \<Longrightarrow>
       fun_params cf info ! (length (ret_params info) + i) = (size_param (FI_TyArgs info ! i), CTy_U64)"
    unfolding fun_params_alt by (simp add: nth_append)
  show "j < length (FI_TmArgs info) \<Longrightarrow>
       fun_params cf info ! (length (ret_params info) + length (FI_TyArgs info) + j)
       = (CF_Args cf ! j, param_cty (fst (FI_TmArgs info ! j)) (fst (snd (FI_TmArgs info ! j))))"
    unfolding fun_params_alt using len by (simp add: nth_append split_beta)
qed

(* A parameter holds its argument, in its own block. *)
lemma bp_var_holds:
  fixes ms ms0 :: "'w MState"
  assumes bp: "bind_params enc ms ps vs = Some ms0" and dist: "distinct (map fst ps)"
    and i: "i < length ps" and F: "MM_Next (MS_Mem ms) + i \<in> F"
  shows "var_holds F ms0 (fst (ps ! i)) (snd (ps ! i)) (vs ! i)"
proof -
  let ?b = "MM_Next (MS_Mem ms) + i"
  have lk: "MiniCSemantics.lookup_var ms0 (fst (ps ! i)) = Some (MVar_Scalar (snd (ps ! i)) ?b)"
    using bp_local[OF bp dist i] by (simp add: MiniCSemantics.lookup_var_def)
  have ht: "val_has_ty (vs ! i) (snd (ps ! i))" by (rule bp_types[OF bp i])
  have blk: "fmlookup (MM_Blocks (MS_Mem ms0)) ?b = Some (encode_val enc (vs ! i))" by (rule bp_new[OF bp i])
  have rd: "mem_read (MS_Mem ms0) (MP_Addr ?b 0) (ty_width enc (snd (ps ! i))) = Some (encode_val enc (vs ! i))"
    using blk length_encode_val[OF venc ht] by (simp add: mem_read_def)
  have ld: "mem_load enc (MS_Mem ms0) (snd (ps ! i)) (MP_Addr ?b 0) = Some (vs ! i)"
    by (rule mem_load_of_read[OF rd decode_val_encode_val[OF venc ht]])
  show ?thesis unfolding var_holds_def using lk F ld by blast
qed


section \<open>One argument, seen from the callee\<close>

(* What a represented value reaches, as a cell. *)
lemma val_at_cell_reach:
  assumes "val_at F ms (region_ptr r) gty v"
  shows "cell_reach genv enc (MS_Mem ms) gty v r \<subseteq> F"
proof -
  from assms obtain b off bs where
    rd: "mem_read (MS_Mem ms) (region_ptr r) (gsz genv enc gty) = Some bs"
    and rb: "reach_blocks genv enc (MS_Mem ms) gty v bs \<subseteq> F"
    by (rule val_atE)
  show ?thesis unfolding cell_reach_def region_bytes_def rd using rb by simp
qed

(* The argument of a by-value parameter x of declared type pty, whose
   expression e was evaluated to av in the caller's state ms1 and which x
   holds in the callee's state ms0: there is a region where the bytes of the
   value are, which the representation of the parameter denotes. For a
   scalar parameter it is the block of x; for any other it is the place of
   the argument. *)
lemma param_arg_ok:
  fixes st :: "'w InterpState" and ms1 ms0 :: "'w MState"
  assumes ok: "arg_ok F1 st ms1 pty Var e ty v" and ev: "eval_expr enc ms1 e = Some av"
    and vt: "value_has_type genv v (ity st ty)"
    and sc: "is_scalar pty \<Longrightarrow> ty = pty"
    and vh: "var_holds F0 ms0 x (param_cty pty Var) av"
    and ag: "mem_agree F1 (MS_Mem ms1) (MS_Mem ms0)" and sub: "F1 \<subseteq> F0" and foot: "FM_Foot fm0 = F0"
  shows "\<exists>r. val_at F0 ms0 (region_ptr r) (ity st ty) v
           \<and> rep_at fm0 tya ms0 (param_rep x pty Var) (r, ity st ty, [])
           \<and> cell_reach genv enc (MS_Mem ms0) (ity st ty) v r \<subseteq> F0"
proof (cases "scalar_ty pty")
  case None
  then have bp: "param_by_ptr pty Var" by (simp add: param_by_ptr_def)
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
  show ?thesis using va0r ra val_at_cell_reach[OF va0r] by (intro exI[of _ ?r]) simp
next
  case (Some cty)
  then have nbp: "\<not> param_by_ptr pty Var" by (simp add: param_by_ptr_def)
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
  show ?thesis using va0 ra val_at_cell_reach[OF va0] by (intro exI[of _ ?r]) simp
qed


section \<open>Entering\<close>

(* The type of a parameter (or the return type) at the callee's type
   arguments is its instance at the call, at the caller's. *)
lemma callee_ity:
  assumes info: "fmlookup (TE_Functions genv) f = Some info"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tv: "type_tyvars ty \<subseteq> set (FI_TyArgs info)"
  shows "apply_subst (callee_tyargs st info tys) ty
         = ity st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) ty)"
  unfolding callee_tyargs_def
  by (rule apply_subst_compose_zip[OF tylen[symmetric] tv fun_tyargs_distinct[OF info]])

lemma fun_sig_tyvars:
  assumes info: "fmlookup (TE_Functions genv) f = Some info"
  shows "i < length (FI_TmArgs info) \<Longrightarrow> type_tyvars (fst (FI_TmArgs info ! i)) \<subseteq> set (FI_TyArgs info)"
    and "type_tyvars (FI_ReturnType info) \<subseteq> set (FI_TyArgs info)"
proof -
  note tv = fun_info_types_tyvars_subset[OF genv_wf genv_no_abstract info]
  show "i < length (FI_TmArgs info) \<Longrightarrow> type_tyvars (fst (FI_TmArgs info ! i)) \<subseteq> set (FI_TyArgs info)"
    using tv(1) by (metis image_eqI nth_mem)
  show "type_tyvars (FI_ReturnType info) \<subseteq> set (FI_TyArgs info)" by (rule tv(2))
qed

(* The states that the body of f starts in, for a call from a frame with
   the relation fr in the state ms1 at the MS_Call. The values passed are
   rvals (the address of the return buffer, or nothing), svals (the sizes of
   the type arguments) and avals (the arguments); F1 is the footprint that
   the arguments were evaluated to (the caller's, with the blocks that the
   call's statements allocated except the return buffer). R is the return
   region of the callee's frame map: the buffer if the function returns
   through one, nothing otherwise (so that ret_range is empty then).

   The callee's frame map has the footprint F1 with the blocks of the
   parameters, no target, no kept path, and the bases at the call. *)
lemma call_enter_pure:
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
    and allvar: "\<forall>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Var"
    and F1: "FM_Foot fm \<subseteq> F1" and F1b: "F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and bp: "bind_params enc (ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>) (fun_params cf info)
               (rvals @ svals @ avals) = Some ms0"
    and lr: "length rvals = length (ret_params info)" and ls: "length svals = length tys"
    and la: "length avals = length (FI_TmArgs info)"
    and sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and lvs: "length vs = length (FI_TmArgs info)"
    and args: "\<forall>i < length (FI_TmArgs info). \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                 \<and> arg_ok F1 st ms1 (fst (FI_TmArgs info ! i)) Var e
                      (apply_subst subst (fst (FI_TmArgs info ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length ifargs. fst (snd (ifargs ! i)) = Var"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
  shows "\<exists>fmn. frame_rel (fun_cg m f cf info) fmn stn ms0 \<and> stmt_inv (fun_cg m f cf info) fmn stn ms0
           \<and> names_ok ms0 st1
           \<and> FM_Wr fmn = {} \<and> (\<forall>a \<in> FM_Mut fmn. a < FM_StoreBase fmn) \<and> FM_Ret fmn = R
           \<and> FM_Foot fmn = F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)}
           \<and> FM_Heap fmn = FM_Heap fm \<and> FM_Base fmn = MM_Next (MS_Mem ms1)
           \<and> IS_TyArgs stn = callee_tyargs st info tys
           \<and> length (IS_Store stn) = length (IS_Store st) + length (FI_TmArgs info)
           \<and> FM_Fun fmn = f \<and> FM_StoreBase fmn = length (IS_Store st)"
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
  define F0 where "F0 = F1 \<union> {?N1 ..< MM_Next (MS_Mem ms0)}"
  define fm0 where "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F0, FM_Base := ?N1,
                                FM_StoreBase := length (IS_Store st), FM_Ret := R, FM_Wr := {}, FM_Keep := {} \<rparr>"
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
  have fr0: "frame_rel (par_cg f cf info 0) fm0 ?st0 ms0"
    by (rule frame_rel_enter0[OF fr info len dist tylen tywk tycp tyrt cok gl wd nx old wf0 nog F0sub F0b sizes fm0_def])
  have fm0F: "FM_Foot fm0 = F0" and fm0H: "FM_Heap fm0 = FM_Heap fm" and fm0W: "FM_Wr fm0 = {}"
    and fm0R: "FM_Ret fm0 = R" and fm0B: "FM_Base fm0 = ?N1" and fm0S: "FM_StoreBase fm0 = length (IS_Store st)"
    and fm0M: "FM_Mut fm0 = FM_Mut fm"
    unfolding fm0_def by simp_all
  \<comment> \<open>the arguments\<close>
  have arg: "\<forall>i < ?n. \<exists>v r. map Inr vs ! i = Inr v
                 \<and> value_has_type genv v (apply_subst ?tya (fst (FI_TmArgs info ! i)))
                 \<and> val_at (FM_Foot fm0) ms0 (region_ptr r) (apply_subst ?tya (fst (FI_TmArgs info ! i))) v
                 \<and> rep_at fm0 ?tya ms0 (param_rep (CF_Args cf ! i) (fst (FI_TmArgs info ! i)) Var)
                      (r, apply_subst ?tya (fst (FI_TmArgs info ! i)), [])
                 \<and> cell_reach genv enc (MS_Mem ms0) (apply_subst ?tya (fst (FI_TmArgs info ! i))) v r
                    \<subseteq> FM_Heap fm0 \<union> {..<MM_Next (MS_Mem ms0)}"
  proof (intro allI impI)
    fix i assume i: "i < ?n"
    let ?pty = "fst (FI_TmArgs info ! i)"
    let ?ty = "apply_subst subst ?pty"
    have cty: "apply_subst ?tya ?pty = ity st ?ty"
      unfolding subst by (rule callee_ity[OF info tylen fun_sig_tyvars(1)[OF info i]])
    from args[rule_format, OF i] obtain e where
      vt: "value_has_type genv (vs ! i) (ity st ?ty)"
      and ok: "arg_ok F1 st ms1 ?pty Var e ?ty (vs ! i)"
      and ev: "eval_expr enc ms1 e = Some (avals ! i)"
      by blast
    have ip: "?nr + ?nt + i < length ?ps" unfolding lps using i by simp
    have v: "?vals ! (?nr + ?nt + i) = avals ! i" using lr ls tylen by (simp add: nth_append)
    have vor: "fst (snd (FI_TmArgs info ! i)) = Var" using allvar i by blast
    have vhi: "var_holds F0 ms0 (CF_Args cf ! i) (param_cty ?pty Var) (avals ! i)"
      using vh[OF ip] unfolding fun_params_arg_nth[OF len i] v vor by simp
    have sc: "?ty = ?pty" if "is_scalar ?pty"
    proof -
      from that obtain c where "scalar_ty ?pty = Some c" by auto
      then show ?thesis by (rule scalar_ty_ity)
    qed
    from param_arg_ok[OF ok ev vt sc vhi ag F1sub fm0F, where tya = ?tya] obtain r where
      va: "val_at F0 ms0 (region_ptr r) (ity st ?ty) (vs ! i)"
      and ra: "rep_at fm0 ?tya ms0 (param_rep (CF_Args cf ! i) ?pty Var) (r, ity st ?ty, [])"
      and cr: "cell_reach genv enc (MS_Mem ms0) (ity st ?ty) (vs ! i) r \<subseteq> F0"
      by blast
    have vi: "map Inr vs ! i = Inr (vs ! i)" using i lvs by simp
    show "\<exists>v r. map Inr vs ! i = Inr v
                 \<and> value_has_type genv v (apply_subst ?tya ?pty)
                 \<and> val_at (FM_Foot fm0) ms0 (region_ptr r) (apply_subst ?tya ?pty) v
                 \<and> rep_at fm0 ?tya ms0 (param_rep (CF_Args cf ! i) ?pty Var) (r, apply_subst ?tya ?pty, [])
                 \<and> cell_reach genv enc (MS_Mem ms0) (apply_subst ?tya ?pty) v r
                    \<subseteq> FM_Heap fm0 \<union> {..<MM_Next (MS_Mem ms0)}"
      unfolding cty fm0F using vi vt va ra cr F0b by (intro exI[of _ "vs ! i"] exI[of _ r]) blast
  qed
  have allv: "\<forall>i < ?n. fst (snd (FI_TmArgs info ! i)) = Var \<and> fst (snd (ifargs ! i)) = Var"
    using allvar ifv ifl by simp
  have inv0: "par_inv fm0 ?st0 0 fm0 ?st0" by (rule par_inv_0) simp_all
  have fold0: "fold process_one_arg (drop 0 (zip ifargs (zip rrs (map Inr vs)))) (Inr ?st0) = Inr stn"
    using fold by simp
  have "\<exists>fmn. frame_rel (par_cg f cf info ?n) fmn stn ms0 \<and> par_inv fm0 ?st0 ?n fmn stn"
    by (rule frame_rel_params[OF info len dist refl ifl ifn lrr _ allv arg le_refl _ _ fr0 inv0 fold0])
       (simp_all add: lvs)
  then obtain fmn where frn0: "frame_rel (par_cg f cf info ?n) fmn stn ms0"
    and inv: "par_inv fm0 ?st0 ?n fmn stn" by blast
  have frn: "frame_rel ?cgf fmn stn ms0" using frn0 unfolding par_cg_full[OF len] .
  note pi = par_invD[OF inv]
  have tyn: "IS_TyArgs stn = ?tya" using pi(10) by simp
  \<comment> \<open>the statement invariant\<close>
  have mutb: "a < FM_StoreBase fmn" if "a \<in> FM_Mut fmn" for a
    using mut_len[OF fr_owned[OF fr], of a] that unfolding pi(3) pi(6) fm0M fm0S by simp
  have heapb: "FM_Heap fm \<subseteq> {..<?N1}" using fr_heap_foot[OF fr] fr_foot_below[OF fr] by blast
  have rty: "ity stn (TE_ReturnType (CG_TyEnv ?cgf)) = ity st (apply_subst subst (FI_ReturnType info))"
  proof -
    have "TE_ReturnType (CG_TyEnv ?cgf) = FI_ReturnType info"
      unfolding par_cg_full[OF len, symmetric] by (simp add: par_env_ret)
    then show ?thesis unfolding tyn subst using callee_ity[OF info tylen fun_sig_tyvars(2)[OF info]] by simp
  qed
  have cgret: "CG_Ret ?cgf = ret_kind (FI_ReturnType info)"
    unfolding par_cg_full[OF len, symmetric] by simp
  have si: "stmt_inv ?cgf fmn stn ms0"
  proof (rule stmt_inv_entry0[OF frn])
    show "FM_Wr fmn = {}" unfolding pi(8) fm0W ..
    show "\<And>a. a \<in> FM_Mut fmn \<Longrightarrow> a < FM_StoreBase fmn" by (rule mutb)
    show "IS_Refs stn = fmempty" by (rule pi(11))
    show "\<And>x a. fmlookup (IS_Locals stn) x = Some a \<Longrightarrow> x |\<in>| IS_ConstLocals stn \<and> FM_StoreBase fmn \<le> a"
      using pi(13) unfolding pi(6) fm0S by simp
    show "FM_Base fmn \<le> MM_Next (MS_Mem ms0)" unfolding pi(5) fm0B by (rule nx)
    show "FM_StoreBase fmn \<le> length (IS_Store stn)" unfolding pi(6) fm0S pi(12) by simp
    show "\<forall>b \<in> set (MS_Stack ms0). b < MM_Next (MS_Mem ms0) \<and> b \<notin> FM_Heap fmn"
      unfolding pi(4) fm0H using bp_stack[OF bp] heapb nx0 by auto
    show "\<forall>r. FM_Ret fmn = Some r \<longrightarrow> fst r < FM_Base fmn \<and> fst r \<notin> FM_Foot fmn"
    proof (intro allI impI)
      fix r assume "FM_Ret fmn = Some r"
      then have R: "R = Some r" unfolding pi(7) fm0R .
      with rnone have rk: "ret_kind (FI_ReturnType info) = RK_Buf" by auto
      from rbuf[rule_format, OF rk] R obtain b where r: "r = (b, 0)" and b: "b < ?N1" "b \<notin> F1" by auto
      show "fst r < FM_Base fmn \<and> fst r \<notin> FM_Foot fmn"
        unfolding pi(5) pi(2) fm0B fm0F F0_def r using b by simp
    qed
    show "\<exists>r. FM_Ret fmn = Some r \<and> fst r \<notin> FM_Heap fmn
               \<and> ptr_range_ok (MS_Mem ms0) (region_ptr r) (gsz genv enc (ity stn (TE_ReturnType (CG_TyEnv ?cgf))))
               \<and> var_holds (FM_Foot fmn) ms0 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      if "CG_Ret ?cgf = RK_Buf"
    proof -
      from that have rk: "ret_kind (FI_ReturnType info) = RK_Buf" unfolding cgret .
      from rbuf[rule_format, OF rk] obtain b where rv: "rvals = [MV_Ptr (MP_Addr b 0)]" and R: "R = Some (b, 0)"
        and b: "b < ?N1" "b \<notin> F1"
        and pr: "ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                   (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
        by blast
      have bh: "b \<notin> FM_Heap fm" using b(2) fr_heap_foot[OF fr] F1 by blast
      have pr0: "ptr_range_ok (MS_Mem ms0) (MP_Addr b 0)
                   (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
        using pr old[rule_format, OF b(1)] by (simp add: ptr_range_ok_def)
      have ip: "0 < length ?ps" unfolding lps using rk by simp
      have "var_holds F0 ms0 ret_param CTy_CharPtr (MV_Ptr (MP_Addr b 0))"
        using vh[OF ip] unfolding fun_params_ret0[OF len rk] rv by simp
      then show ?thesis
        unfolding pi(7) pi(4) pi(2) fm0R fm0H fm0F rty R using bh pr0 by (simp add: region_ptr_def)
    qed
    show "FM_Keep fmn = {}" unfolding pi(14) fm0_def by simp
    show "\<And>x ll. fmlookup (CG_Vars ?cgf) x \<noteq> Some (VR_Lazy ll)"
      unfolding par_cg_full[OF len, symmetric] by (rule par_cg_not_lazy)
  qed
  have foot: "FM_Foot fmn = F1 \<union> {?N1 ..< MM_Next (MS_Mem ms0)}" unfolding pi(2) fm0F F0_def ..
  have lenn: "length (IS_Store stn) = length (IS_Store st) + ?n" using pi(12) by simp
  have funn: "FM_Fun fmn = f" unfolding pi(1) fm0_def by simp
  show ?thesis
    using frn si names pi(8)[unfolded fm0W] mutb pi(7)[unfolded fm0R] foot pi(4)[unfolded fm0H]
      pi(5)[unfolded fm0B] tyn lenn funn pi(6)[unfolded fm0S]
    by (intro exI[of _ fmn]) blast
qed

end

end
