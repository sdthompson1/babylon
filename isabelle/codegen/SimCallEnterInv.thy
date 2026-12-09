theory SimCallEnterInv
  imports SimCallEnterRef
begin

(* ========================================================================== *)
(* Stage 6c: the statement invariant at the entry of a callee                 *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>A by-value argument that is passed by pointer\<close>

(* Core binds a by-value argument as a copy; the generated code passes the
   address of the argument's place, and the parameter becomes a const cell of
   the callee whose region is that place. The cell has to be apart from what
   the callee can write (share_ok), which is the targets of its ref
   parameters. What the caller knows of the place is one of two things:

    - the argument resolved, as an lvalue, to a location in a mutable cell,
      and the place is a place of that location: the aliasing check of the
      call keeps it apart from every ref argument;
    - the place is protected against the caller's whole write set (prot_ok,
      the notion of the sharing clause): it is storage that the argument's
      own statements allocated, or a part of a const cell of the caller or
      of a global. The callee's write set is inside the caller's. *)
definition arg_apart :: "nat \<Rightarrow> nat set \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreType \<Rightarrow> VarOrRef
                         \<Rightarrow> CoreTerm \<Rightarrow> MVal \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "arg_apart k F fm st ms pty vor a av ty v \<longleftrightarrow>
     (vor = Var \<longrightarrow> \<not> is_scalar pty \<longrightarrow>
        (\<exists>b off. av = MV_Ptr (MP_Addr b off)
           \<and> ((\<exists>adr path. interp_lvalue d k False st a = Inr (adr, path) \<and> adr \<in> FM_Mut fm
                  \<and> lv_place F fm ms adr path (MP_Addr b off))
              \<or> prot_ok fm st ms ty v (b, off))))"


section \<open>Entering\<close>

(* The relation, the statement invariant and names_ok for the states that
   the body of the callee starts in. The frame map of the callee is the
   caller's with the callee's bases, the return region R, the targets W (one
   per ref parameter: the location that the argument resolved to and the
   pointer passed) and the kept paths K (the caller's, and the caller's
   targets), and one const cell per by-value parameter (parg_inv). *)
lemma call_enter:
  fixes st stn :: "'w InterpState" and ms1 ms0 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms1" and si: "stmt_inv cg fm st ms1"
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
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and lvs: "length vs = length (FI_TmArgs info)" and alen: "length args = length (FI_TmArgs info)"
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
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and apart: "\<forall>i < length (FI_TmArgs info). arg_apart k F1 fm st ms1 (fst (FI_TmArgs info ! i))
                  (fst (snd (FI_TmArgs info ! i))) (args ! i) (avals ! i)
                  (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i)"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and fm0: "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)},
                         FM_Base := MM_Next (MS_Mem ms1), FM_StoreBase := length (IS_Store st),
                         FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>"
    and W: "W = {(a, p, q). \<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref
                     \<and> rrs ! i = Inr (a, p) \<and> avals ! i = MV_Ptr q}"
    and K: "K = FM_Keep fm \<union> {(a, p). \<exists>q. (a, p, q) \<in> FM_Wr fm}"
  shows "\<exists>fmn. frame_rel (fun_cg m f cf info) fmn stn ms0 \<and> stmt_inv (fun_cg m f cf info) fmn stn ms0
           \<and> names_ok ms0 st1
           \<and> parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
  sorry

end

end
