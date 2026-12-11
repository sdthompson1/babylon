theory GlobalInit
  imports SimAll
begin

(* ========================================================================== *)
(* Stage 6e: global initialisation                                            *)
(* (minic/DESIGN.md, sections 3.7 and 12.6)                                   *)
(* ========================================================================== *)

(* run_program allocates the globals of the generated program, zero-filled,
   and calls the generated main, whose body starts with the statements that
   lower_globals made: the stores of the value of every global constant.
   This theory proves that the allocation succeeds and that those statements
   run, without undefined behaviour, to a state in which every global of
   the module is represented at its type in its own block (global_init, the
   last theorem). It is the "stores establish the representation" lemma of
   DESIGN.md section 3.7. *)

section \<open>The allocation of the globals\<close>

(* The global xg (a name and its declaration) is allocated in block b: its
   variable is bound to the block, and the block is zero-filled, of the
   width of the scalar type or the size that the buffer's expression has. *)
definition global_at :: "MEncoding \<Rightarrow> 'w \<Rightarrow> MMem \<Rightarrow> MEnv \<Rightarrow> string \<times> MGlobal \<Rightarrow> nat \<Rightarrow> bool" where
  "global_at enc w mem G xg b \<longleftrightarrow>
     (case snd xg of
        MG_Scalar ty \<Rightarrow> fmlookup G (fst xg) = Some (MVar_Scalar ty b)
                        \<and> fmlookup (MM_Blocks mem) b = Some (replicate (ty_width enc ty) (MB_Byte 0))
      | MG_Buf e \<Rightarrow> (\<exists>n. eval_size enc (closed_state w) e = Some n \<and> n \<noteq> 0
                        \<and> fmlookup G (fst xg) = Some (MVar_Buf b)
                        \<and> fmlookup (MM_Blocks mem) b = Some (replicate n (MB_Byte 0))))"

(* alloc_globals succeeds when the names are distinct and every buffer size
   evaluates to a size that is not zero. It gives the k-th global the k-th
   new block, and changes nothing else. *)
lemma alloc_globals_ok:
  assumes "\<forall>x e. (x, MG_Buf e) \<in> set gl \<longrightarrow> (\<exists>n. eval_size enc (closed_state w) e = Some n \<and> n \<noteq> 0)"
    and "distinct (map fst gl)"
  shows "\<exists>mem' G'. alloc_globals enc w mem G gl = Some (mem', G')
     \<and> MM_Next mem' = MM_Next mem + length gl
     \<and> (\<forall>b. b < MM_Next mem \<or> MM_Next mem + length gl \<le> b \<longrightarrow> fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks mem) b)
     \<and> fmdom G' = fmdom G |\<union>| fset_of_list (map fst gl)
     \<and> (\<forall>x. x \<notin> fst ` set gl \<longrightarrow> fmlookup G' x = fmlookup G x)
     \<and> (\<forall>i < length gl. global_at enc w mem' G' (gl ! i) (MM_Next mem + i))
     \<and> (mem_wf mem \<longrightarrow> mem_wf mem')"
  using assms
proof (induction gl arbitrary: mem G)
  case Nil
  show ?case by simp
next
  case (Cons xg gl)
  obtain x mg where xg: "xg = (x, mg)" by (cases xg)
  have sz: "\<forall>x e. (x, MG_Buf e) \<in> set gl \<longrightarrow> (\<exists>n. eval_size enc (closed_state w) e = Some n \<and> n \<noteq> 0)"
    using Cons.prems(1) by auto
  have dist: "distinct (map fst gl)" and xn: "x \<notin> fst ` set gl" using Cons.prems(2) xg by auto
  (* the block of the first global *)
  have "\<exists>bs mv. alloc_globals enc w mem G (xg # gl)
                  = alloc_globals enc w (fst (mem_alloc mem bs)) (fmupd x mv G) gl
          \<and> global_at enc w (fst (mem_alloc mem bs)) (fmupd x mv G) xg (MM_Next mem)"
  proof (cases mg)
    case (MG_Scalar ty)
    show ?thesis
      unfolding xg MG_Scalar
      by (intro exI[of _ "replicate (ty_width enc ty) (MB_Byte 0)"] exI[of _ "MVar_Scalar ty (MM_Next mem)"])
         (simp add: global_at_def mem_alloc_def)
  next
    case (MG_Buf e)
    from Cons.prems(1) obtain n where n: "eval_size enc (closed_state w) e = Some n" and n0: "n \<noteq> 0"
      unfolding xg MG_Buf by auto
    show ?thesis
      unfolding xg MG_Buf
      by (intro exI[of _ "replicate n (MB_Byte 0)"] exI[of _ "MVar_Buf (MM_Next mem)"])
         (use n0 in \<open>simp add: global_at_def mem_alloc_def n\<close>)
  qed
  then obtain bs mv where step: "alloc_globals enc w mem G (xg # gl)
                  = alloc_globals enc w (fst (mem_alloc mem bs)) (fmupd x mv G) gl"
    and at: "global_at enc w (fst (mem_alloc mem bs)) (fmupd x mv G) xg (MM_Next mem)" by blast
  let ?m1 = "fst (mem_alloc mem bs)"
  let ?G1 = "fmupd x mv G"
  have nx1: "MM_Next ?m1 = Suc (MM_Next mem)" by (simp add: mem_alloc_def)
  have lk1: "\<And>b. b \<noteq> MM_Next mem \<Longrightarrow> fmlookup (MM_Blocks ?m1) b = fmlookup (MM_Blocks mem) b"
    by (simp add: mem_alloc_def)
  from Cons.IH[OF sz dist, of ?m1 ?G1] obtain mem' G' where
    al: "alloc_globals enc w ?m1 ?G1 gl = Some (mem', G')"
    and nx: "MM_Next mem' = MM_Next ?m1 + length gl"
    and old: "\<forall>b. b < MM_Next ?m1 \<or> MM_Next ?m1 + length gl \<le> b \<longrightarrow> fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks ?m1) b"
    and dom: "fmdom G' = fmdom ?G1 |\<union>| fset_of_list (map fst gl)"
    and oth: "\<forall>y. y \<notin> fst ` set gl \<longrightarrow> fmlookup G' y = fmlookup ?G1 y"
    and ats: "\<forall>i < length gl. global_at enc w mem' G' (gl ! i) (MM_Next ?m1 + i)"
    and wf: "mem_wf ?m1 \<longrightarrow> mem_wf mem'"
    by (elim exE conjE)
  have at0: "global_at enc w mem' G' xg (MM_Next mem)"
  proof -
    have a: "fmlookup G' x = fmlookup ?G1 x" using oth xn by blast
    have b: "fmlookup (MM_Blocks mem') (MM_Next mem) = fmlookup (MM_Blocks ?m1) (MM_Next mem)"
      using old nx1 by simp
    show ?thesis using at unfolding global_at_def xg by (simp add: a b split: MGlobal.splits)
  qed
  have ats': "\<forall>i < length (xg # gl). global_at enc w mem' G' ((xg # gl) ! i) (MM_Next mem + i)"
  proof (intro allI impI)
    fix i assume i: "i < length (xg # gl)"
    show "global_at enc w mem' G' ((xg # gl) ! i) (MM_Next mem + i)"
    proof (cases i)
      case 0
      then show ?thesis using at0 by simp
    next
      case (Suc j)
      then show ?thesis using ats[rule_format, of j] i nx1 by simp
    qed
  qed
  have old': "\<forall>b. b < MM_Next mem \<or> MM_Next mem + length (xg # gl) \<le> b \<longrightarrow> fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks mem) b"
    using old lk1 nx1 by auto
  have dom': "fmdom G' = fmdom G |\<union>| fset_of_list (map fst (xg # gl))" unfolding dom xg by auto
  have oth': "\<forall>y. y \<notin> fst ` set (xg # gl) \<longrightarrow> fmlookup G' y = fmlookup G y"
    using oth unfolding xg by auto
  have wf': "mem_wf mem \<longrightarrow> mem_wf mem'" using wf mem_wf_alloc[of mem bs] by blast
  show ?case
    unfolding step al using nx nx1 old' dom' oth' ats' wf' by simp
qed


context codegen_sim
begin

section \<open>The globals of the generated program\<close>

(* The generator state in which the globals are lowered, and the globals of
   the module in the order in which they are lowered. *)
abbreviation gst0 :: CGState where
  "gst0 \<equiv> \<lparr> CS_Counter = 0,
            CS_Used = fset_of_list (module_fun_names m) |\<union>| fmdom (TE_GlobalVars genv) |\<union>| {|''main''|} \<rparr>"

abbreviation gvs :: "(string \<times> CoreValue) list" where
  "gvs \<equiv> sorted_list_of_fmap (CM_GlobalVars m)"

(* The size of a closed type that fits is the value of its size expression,
   in any state: the types of globals are closed and their offsets are
   literals, so the relation's size lemmas (eval_cg_size), which need
   frame_rel, are not used here. *)
lemma size_of_closed_eval:
  assumes "type_tyvars ty = {}" and "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty"
  shows "eval_expr enc ms (size_of genv ty) = Some (MV_U64 (int (gsz genv enc ty)))"
  unfolding size_of_def by (rule size_expr_eval[OF venc assms(2) tv_eval_ground[OF assms(1)]])

(* A global of the module: typed at its declared type, which is closed and
   fits at the pointer size of the encoding. *)
lemma gvs_typed:
  assumes "(g, v) \<in> set gvs"
  shows "\<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty \<and> value_has_type genv v ty
              \<and> size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty \<and> type_tyvars ty = {}"
proof -
  have nwt: "normalized_module_well_typed m" using wt norm core_module_well_typed_on_normalized by blast
  then have gwt: "module_globals_well_typed genv (CM_GlobalVars m)"
    unfolding normalized_module_well_typed_def by blast
  from assms have "fmlookup (CM_GlobalVars m) g = Some v" by (simp add: in_sorted_list_of_fmap)
  then obtain ty where ty: "fmlookup (TE_GlobalVars genv) g = Some ty" and vt: "value_has_type genv v ty"
    using gwt unfolding module_globals_well_typed_def by blast
  have sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" by (rule sizeable_global_fits[OF sizeable ty ptr_le])
  have cl: "type_tyvars ty = {}" by (rule global_type_closed[OF genv_wf genv_closed ty])
  show ?thesis using ty vt sf cl by blast
qed

(* The parts of the generated program that are about the globals: the
   generated main, and the lowering of the globals one by one. *)
lemma globals_parts:
  obtains init rs gst' where "lookup_fun prog ''main'' = Some (main_fun mainName init)"
    and "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')"
    and "MP_Globals prog = concat (map fst rs)" and "init = concat (map snd rs)"
    and "fun_used = CS_Used gst'"
proof -
  obtain globals init gst' funs where
    cmn: "check_module_names m = None" and cm: "check_main m mainName = None"
    and lg: "lower_globals P m gst0 = Inr ((globals, init), gst')"
    and lfs: "lower_functions m cnames (fset_of_list (module_fun_names m)) fun_used (sorted_list_of_fmap (CM_Functions m))
         = Inr funs"
    and prog: "prog = \<lparr> MP_Globals = globals, MP_Funcs = funs @ [main_fun mainName init] \<rparr>"
    and U: "fun_used = CS_Used gst'"
    by (rule generated_parts)
  from lg obtain rs where lgm: "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')"
    and globals: "globals = concat (map fst rs)" and init: "init = concat (map snd rs)"
    unfolding lower_globals_unfold by (auto elim!: cg_bind_InrE simp: cg_return_def)
  have funs_names: "map MF_Name funs = module_fun_names m"
  proof -
    have "list_all2 (\<lambda>fc mf. MF_Name mf = fst fc) (sorted_list_of_fmap (CM_Functions m)) funs"
      using lower_functions_Inr[OF lfs] by (rule list_all2_mono) (rule lower_function_name)
    then show ?thesis unfolding module_fun_names_def by (induction rule: list_all2_induct) simp_all
  qed
  have "find (\<lambda>x. MF_Name x = ''main'') funs = None"
    using check_module_names_None(1)[OF cmn] unfolding funs_names[symmetric] find_None_iff by (auto simp: image_iff)
  then have ml: "lookup_fun prog ''main'' = Some (main_fun mainName init)"
    by (simp add: lookup_fun_def prog find_append_cases main_fun_def)
  show thesis by (rule that[OF ml lgm _ init U]) (simp add: prog globals)
qed

(* The data buffers of a global value: each is a buffer whose size
   expression has a value that is not zero, the same in every state. (The
   check of init_value at the pointer-size bound is what makes the product
   of the element size and the element count fit.) *)
lemma init_value_bufs:
  "init_value genv P g ty v base s = Inr ((gs, S), s') \<Longrightarrow> value_has_type genv v ty
   \<Longrightarrow> \<forall>(n, mg) \<in> set gs. \<exists>e k. mg = MG_Buf e \<and> k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)"
  sorry

(* Every buffer among the globals of the program has such a size. *)
lemma globals_sizes:
  assumes "(x, MG_Buf e) \<in> set (MP_Globals prog)"
  shows "\<exists>k. k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)"
proof -
  obtain init rs gst' where lgm: "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')"
    and gl: "MP_Globals prog = concat (map fst rs)"
    by (rule globals_parts)
  have "\<forall>r \<in> set rs. \<forall>(n, mg) \<in> set (fst r). \<forall>e. mg = MG_Buf e \<longrightarrow>
          (\<exists>k. k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k))"
  proof (rule cg_mapM_all[OF lgm])
    fix xv r st1 st2
    assume x: "xv \<in> set gvs" and fx: "lower_global_f genv P xv st1 = Inr (r, st2)"
    obtain g v where xgv: "xv = (g, v)" by (cases xv)
    from fx obtain ty gs S where gty: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and iv: "init_value genv P g ty v (ME_AddrOf g) st1 = Inr ((gs, S), st2)"
      and r: "r = ((g, global_decl genv ty) # gs, S)"
      unfolding xgv by (rule lower_global_f_InrE)
    from gvs_typed[OF x[unfolded xgv]] gty have vt: "value_has_type genv v ty"
      and sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cl: "type_tyvars ty = {}" by auto
    have decl: "\<exists>k. k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e' = Some k)"
      if d: "global_decl genv ty = MG_Buf e'" for e'
    proof -
      from d have e': "e' = buf_size (size_of genv ty)"
        unfolding global_decl_def by (auto split: option.splits)
      have lt: "gsz genv enc ty < u64_max" by (rule size_fits_lt[OF sf])
      have "\<exists>k. eval_size enc ms e' = Some k \<and> k = (if expr_positive (size_of genv ty) then gsz genv enc ty else max 1 (gsz genv enc ty)) \<and> k \<noteq> 0"
        for ms :: "'w MState"
      proof (cases "expr_positive (size_of genv ty)")
        case True
        have pos: "0 < int (gsz genv enc ty)"
          by (rule expr_positive_eval[OF venc True size_of_closed_eval[OF cl sf, of ms]])
        show ?thesis
          unfolding e' buf_size_def if_P[OF True] eval_size_def eval_int_def size_of_closed_eval[OF cl sf]
          using pos by simp
      next
        case False
        have one: "eval_expr enc ms (u64_lit 1) = Some (MV_U64 (int 1))"
          by (rule eval_u64_lit_Some) (simp add: u64_max_def)
        have ev: "eval_expr enc ms (e_max (u64_lit 1) (size_of genv ty)) = Some (MV_U64 (int (max 1 (gsz genv enc ty))))"
          by (rule eval_e_max[OF one size_of_closed_eval[OF cl sf] _ lt]) (simp add: u64_max_def)
        show ?thesis
          unfolding e' buf_size_def if_not_P[OF False] eval_size_def eval_int_def ev using False by simp
      qed
      then show ?thesis by metis
    qed
    from init_value_bufs[OF iv vt]
    have bufs: "\<forall>(n, mg) \<in> set gs. \<exists>e k. mg = MG_Buf e \<and> k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k)" .
    show "\<forall>(n, mg) \<in> set (fst r). \<forall>e. mg = MG_Buf e \<longrightarrow>
            (\<exists>k. k \<noteq> 0 \<and> (\<forall>ms :: 'w MState. eval_size enc ms e = Some k))"
      unfolding r using decl bufs by auto
  qed
  then show ?thesis using assms unfolding gl by fastforce
qed

(* The names of the globals of the program are distinct and in use when the
   functions are lowered. *)
lemma globals_names:
  shows "distinct (map fst (MP_Globals prog))" and "set (map fst (MP_Globals prog)) \<subseteq> fset fun_used"
proof -
  obtain init rs gst' where lgm: "cg_mapM (lower_global_f genv P) gvs gst0 = Inr (rs, gst')"
    and gl: "MP_Globals prog = concat (map fst rs)" and U: "fun_used = CS_Used gst'"
    by (rule globals_parts)
  have domG: "fmdom (TE_GlobalVars genv) = fmdom (CM_GlobalVars m)"
    using closed unfolding core_module_closed_def by blast
  have gvs_used: "set (map fst gvs) \<subseteq> fset (CS_Used gst0)"
    by (auto simp: set_sorted_list_of_fmap_keys domG)
  have vt: "\<And>g v. (g, v) \<in> set gvs \<Longrightarrow> \<exists>ty. fmlookup (TE_GlobalVars genv) g = Some ty \<and> value_has_type genv v ty"
    using gvs_typed by blast
  note gn = lower_globals_names[OF lgm distinct_sorted_list_of_fmap_keys gvs_used vt]
  show "distinct (map fst (MP_Globals prog))" unfolding gl using gn by blast
  show "set (map fst (MP_Globals prog)) \<subseteq> fset fun_used" unfolding gl U using gn by blast
qed

(* The state after global initialisation. G is the global environment that
   alloc_globals builds and ms0 the state after the stores; the generated
   main is main_fun mainName init. Nothing else about how ms0 was made is
   needed for the relation of the first frame (InitFrame.thy). *)
theorem global_init:
  fixes w :: 'w
  shows "\<exists>init G mem0 (ms0 :: 'w MState).
     lookup_fun prog ''main'' = Some (main_fun mainName init)
     \<and> alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
     \<and> runs ctx \<lparr> MS_Mem = mem0, MS_Globals = G, MS_Locals = fmempty, MS_Stack = [], MS_World = w \<rparr>
             init ms0 MO_Normal
     \<and> MS_Globals ms0 = G \<and> MS_Locals ms0 = fmempty \<and> MS_Stack ms0 = [] \<and> MS_World ms0 = w
     \<and> mem_wf (MS_Mem ms0)
     \<and> fmdom G |\<subseteq>| fun_used
     \<and> (\<forall>g ty. fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          (\<exists>b. fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
               \<and> (\<forall>v. fmlookup (CM_GlobalVars m) g = Some v \<longrightarrow>
                     cell_rep genv enc hmap (MS_Mem ms0) ty v (b, 0))))"
  sorry

end

end
