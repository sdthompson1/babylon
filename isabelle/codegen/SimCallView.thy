theory SimCallView
  imports SimCallEnterInv
begin

(* ========================================================================== *)
(* Stage 6c: the callee's final state, seen in the caller's shape             *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* When the body of the callee has returned, its relation and invariant hold
   for the callee's frame map fm', the Core state post and the MiniC state
   msb. call_leave (SimCallLeave.thy) wants the caller's relation and
   invariant for the same memory: the state msv (msb with the caller's
   variables), the Core state str that the call returns, and a frame map fmv
   of the caller: the cells of fm' that the caller has, the caller's bases,
   return region, targets and kept paths, and the caller's footprint with
   the blocks that the callee added. This theory derives them, with the
   frame clause from the state msE of the call and the bound on the write
   set. *)

context codegen_sim
begin

lemma call_view:
  fixes st stn post str :: "'w InterpState" and ms1 ms0 msb msE msv :: "'w MState"
  assumes fr: "frame_rel cg fm st ms1" and si: "stmt_inv cg fm st ms1"
    and frE: "frame_rel cg fm st msE" and siE: "stmt_inv cg fm st msE"
    and RE: "frame_R fm st msE = frame_R fm st ms1" and XE: "frame_X fm st msE = frame_X fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and tylen: "length tys = length (FI_TyArgs info)"
    and F1: "FM_Foot fm \<subseteq> F1" and F1b: "F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and bp: "bind_params enc (ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>) (fun_params cf info)
               (rvals @ svals @ avals) = Some ms0"
    and lr: "length rvals = length (ret_params info)" and ls: "length svals = length tys"
    and la: "length avals = length (FI_TmArgs info)"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and lvs: "length vs = length (FI_TmArgs info)" and alen: "length args = length (FI_TmArgs info)"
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
    and frn: "frame_rel (fun_cg m f cf info) fmn stn ms0" and sin: "stmt_inv (fun_cg m f cf info) fmn stn ms0"
    and pinv: "parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    and efb: "ext_frame (frame_R fmn stn ms0 \<union> ret_range cg' fmn stn) (frame_X fmn stn ms0) ms0 msb"
    and fkb: "fm_kept fmn fm' (length (IS_Store stn))"
    and hpb: "FM_Heap fm' \<subseteq> FM_Heap fmn \<union> new_blocks ms0 msb"
    and lnb: "length (IS_Store stn) \<le> length (IS_Store post)"
    and frb: "frame_rel cg'' fm' post msb" and sib: "stmt_inv cg'' fm' post msb"
    and wlb: "wr_le ms0 (frame_R fm' post msb) (frame_X fm' post msb) (frame_R fmn stn ms0) (frame_X fmn stn ms0)"
    and spb: "static_parts_eq stn post"
    and cgt: "TE_ReturnType (CG_TyEnv cg') = FI_ReturnType info"
    and gE: "MS_Globals msE = MS_Globals ms1" and lE: "MS_Locals msE = MS_Locals ms1"
    and sE: "MS_Stack msE = MS_Stack ms1" and wE: "MS_World msE = MS_World ms1"
    and nxE: "MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1)" and wfE: "mem_wf (MS_Mem msE)"
    and sameE: "\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and bufE: "\<forall>r. R = Some r \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) (fst r) = fmlookup (MM_Blocks (MS_Mem msb)) (fst r)"
    and msv: "msv = msb \<lparr> MS_Locals := MS_Locals ms1 \<rparr>"
    and str: "str = restore_scope st post"
    and fmv: "fmv = (fm_cut fm' (length (IS_Store st))) \<lparr> FM_Fun := FM_Fun fm, FM_Base := FM_Base fm,
                       FM_StoreBase := FM_StoreBase fm, FM_Ret := FM_Ret fm, FM_Wr := FM_Wr fm,
                       FM_Keep := FM_Keep fm,
                       FM_Foot := FM_Foot fm \<union> (FM_Foot fm' \<inter> {MM_Next (MS_Mem ms1)..}) \<rparr>"
  shows "frame_rel cg fmv str msv" and "stmt_inv cg fmv str msv"
    and "ext_frame (frame_R fm st msE) (frame_X fm st msE) (msE \<lparr> MS_Stack := [] \<rparr>) msv"
    and "fm_kept fm fmv (length (IS_Store st))"
    and "FM_Heap fmv \<subseteq> FM_Heap fm \<union> new_blocks msE msv"
    and "wr_le msE (frame_R fmv str msv) (frame_X fmv str msv) (frame_R fm st msE) (frame_X fm st msE)"
  sorry

end

end
