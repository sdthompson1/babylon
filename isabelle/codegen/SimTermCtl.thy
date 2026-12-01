theory SimTermCtl
  imports SimTermBase
begin

(* ========================================================================== *)
(* The simulation of terms: the short-circuit operators *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Helpers: a temporary that receives the result of a nested scope\<close>

(* The pattern of the short-circuit operators (and of every term whose
   statements branch): a scalar variable is declared, the branches run in
   nested scopes and assign their result to it, and the result of the term
   is the variable. The block of the variable is older than the scope, so
   the scope exit keeps it; the blocks that the branch allocated are dead
   after the exit, and the result does not depend on them. *)

(* runs_decl_assign at the encoding of the locale. *)
lemma tmp_decl_assign:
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
lemma tmp_names_ok:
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

(* What a variable holds depends on its block only. *)
lemma load_block_eq:
  assumes "fmlookup (MM_Blocks mem') b = fmlookup (MM_Blocks mem) b"
  shows "mem_load enc mem' cty (MP_Addr b off) = mem_load enc mem cty (MP_Addr b off)"
  by (rule mem_load_agree[where F = "{b}"]) (simp_all add: mem_agree_def assms)

(* An assignment to a scalar variable that holds a value writes the block of
   the variable and nothing else. *)
lemma runs_assign_held:
  assumes lk: "MiniCSemantics.lookup_var ms x = Some (MVar_Scalar cty b)"
    and ld: "mem_load enc (MS_Mem ms) cty (MP_Addr b 0) = Some mv0"
    and ev: "eval_expr enc ms e = Some mv" and ty: "val_has_ty mv cty"
  obtains ms' where "runs ctx ms [MS_Assign x e] ms' MO_Normal" and "mextw b ms ms'"
    and "mem_load enc (MS_Mem ms') cty (MP_Addr b 0) = Some mv"
proof -
  from mem_load_read[OF ld] obtain bs where
    rd: "mem_read (MS_Mem ms) (MP_Addr b 0) (ty_width enc cty) = Some bs" by blast
  from mem_store_of_read[OF venc rd ty] obtain m' where
    st: "mem_store enc (MS_Mem ms) cty (MP_Addr b 0) mv = Some m'" by blast
  let ?ms' = "ms \<lparr> MS_Mem := m' \<rparr>"
  have av: "assign_var enc ms x mv = Some ?ms'" by (rule assign_var_I[OF lk st])
  have r: "runs1 ctx ms (MS_Assign x e) ?ms' MO_Normal"
    by (rule runs1_Assign[OF ev[folded ctx_enc] av[folded ctx_enc]])
  have e: "mextw b ms ?ms'" by (rule mextw_store[OF st]) simp
  have l: "mem_load enc (MS_Mem ?ms') cty (MP_Addr b 0) = Some mv"
    using mem_load_mem_store[OF venc st] by simp
  show thesis by (rule that[OF runs_single[OF r] e l])
qed

(* A nested scope that ends by assigning its result to a variable x of the
   enclosing scope. The statements S before the assignment are those of a
   term (mext, from the state with the empty stack list); the whole scope
   writes the block b of x only, and after the exit x holds the result. *)
lemma runs_scope_assign:
  assumes run: "runs ctx (ms \<lparr> MS_Stack := [] \<rparr>) S ms1 MO_Normal"
    and ext: "mext (ms \<lparr> MS_Stack := [] \<rparr>) ms1"
    and lk: "MiniCSemantics.lookup_var ms x = Some (MVar_Scalar cty b)"
    and b: "b < MM_Next (MS_Mem ms)"
    and ld: "mem_load enc (MS_Mem ms) cty (MP_Addr b 0) = Some mv0" and wf: "mem_wf (MS_Mem ms)"
    and ev: "eval_expr enc ms1 e = Some mv" and ty: "val_has_ty mv cty"
  obtains ms' where "runs_scope ctx ms (S @ [MS_Assign x e]) ms' MO_Normal" and "mextw b ms ms'"
    and "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
    and "MS_Stack ms' = MS_Stack ms"
    and "mem_load enc (MS_Mem ms') cty (MP_Addr b 0) = Some mv"
proof -
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  have lk1: "MiniCSemantics.lookup_var ms1 x = Some (MVar_Scalar cty b)"
    by (rule mextw_var[OF ext]) (simp add: lk)
  have ld1: "mem_load enc (MS_Mem ms1) cty (MP_Addr b 0) = Some mv0"
    by (rule mem_load_mext[OF ext]) (simp_all add: wf ld)
  from runs_assign_held[OF lk1 ld1 ev ty] obtain ms2 where
    run2: "runs ctx ms1 [MS_Assign x e] ms2 MO_Normal" and e12: "mextw b ms1 ms2"
    and ld2: "mem_load enc (MS_Mem ms2) cty (MP_Addr b 0) = Some mv"
    by blast
  have e01: "mextw b ?ms0 ms1" by (rule mext_weaken[OF ext]) (use b in simp)
  have e02: "mextw b ?ms0 ms2" by (rule mextw_mext_trans[OF e01 e12])
  have run02: "runs ctx ?ms0 (S @ [MS_Assign x e]) ms2 MO_Normal" by (rule runs_append[OF run run2])
  have ble: "b \<le> MM_Next (MS_Mem ms)" using b by simp
  from runs_scope_mextw[OF run02 e02 ble] obtain ms' where
    rs: "runs_scope ctx ms (S @ [MS_Assign x e]) ms' MO_Normal" and e: "mextw b ms ms'"
    and lv: "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
    and stk: "MS_Stack ms' = MS_Stack ms"
    and nx: "MM_Next (MS_Mem ms') = MM_Next (MS_Mem ms2)"
    and blk: "\<And>b'. b' < MM_Next (MS_Mem ms) \<Longrightarrow>
                fmlookup (MM_Blocks (MS_Mem ms')) b' = fmlookup (MM_Blocks (MS_Mem ms2)) b'"
    by blast
  have ld': "mem_load enc (MS_Mem ms') cty (MP_Addr b 0) = Some mv"
    using load_block_eq[OF blk[OF b]] ld2 by simp
  show thesis by (rule that[OF rs e lv stk ld'])
qed

(* The empty scope (a branch with no statements) changes nothing that a
   later statement can see. *)
lemma runs_scope_Nil:
  obtains ms' where "runs_scope ctx ms [] ms' MO_Normal" and "mext ms ms'"
    and "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
    and "MS_Stack ms' = MS_Stack ms"
    and "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow>
           fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
proof -
  let ?ms0 = "ms \<lparr> MS_Stack := [] \<rparr>"
  have run: "runs ctx ?ms0 [] ?ms0 MO_Normal" by (rule runs_Nil)
  have ext: "mextw (MM_Next (MS_Mem ms)) ?ms0 ?ms0" by (rule mextw_refl)
  from runs_scope_mextw[OF run ext order_refl] obtain ms' where
    rs: "runs_scope ctx ms [] ms' MO_Normal" and e: "mext ms ms'"
    and lv: "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
    and stk: "MS_Stack ms' = MS_Stack ms"
    and nx: "MM_Next (MS_Mem ms') = MM_Next (MS_Mem ?ms0)"
    and blk: "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow>
                fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem ?ms0)) b"
    by blast
  have blk': "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow>
                fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
    using blk by simp
  show thesis by (rule that[OF rs e lv stk blk'])
qed

(* A scalar variable as the result of a term: it depends on the block of
   the variable only. *)
lemma res_ok_var:
  assumes lk: "MiniCSemantics.lookup_var ms x = Some (MVar_Scalar cty b)" and b: "b \<in> F"
    and ld: "mem_load enc (MS_Mem ms) cty (MP_Addr b 0) = Some mv"
    and sc: "scalar_ty ty = Some cty" and sv: "scalar_val hmap v = Some mv" and ht: "val_has_ty mv cty"
  shows "res_ok F st ms (ME_Var x) ty v"
proof -
  have vh: "var_holds F ms x cty mv" unfolding var_holds_def using lk b ld by blast
  show ?thesis by (rule res_ok_scalarI[OF sc sv ht var_holds_eval(1)[OF vh] var_holds_eval(2)[OF vh]])
qed

(* The conditional of a short-circuit operator: the test c holds the truth
   value t; And runs the body when t holds, Or and Implies when it does
   not. *)
lemma runs1_If_sc:
  assumes "eval_int (MC_Enc ctx) ms c = Some (if t then 1 else 0)"
    and "runs_scope ctx ms (if isAnd = t then body else []) ms' out"
  shows "runs1 ctx ms (if isAnd then MS_If c body [] else MS_If c [] body) ms' out"
proof -
  have "runs1 ctx ms (MS_If c (if isAnd then body else []) (if isAnd then [] else body)) ms' out"
    by (rule runs1_If[OF assms(1)]) (use assms(2) in \<open>cases t; cases isAnd; simp\<close>)
  then show ?thesis by (cases isAnd) simp_all
qed


section \<open>The short-circuit operators\<close>

(* And, Or and Implies: the statements of the right operand run in a nested
   scope, and only when the left operand does not decide the result. The
   temporary is declared before the scope and holds the result after it: the
   left operand's value (negated for Implies) when Core short-circuits, the
   right operand's value otherwise. *)
lemma term_sim_Binop_sc:
  assumes sc: "binop_of op = None" and IH1: "term_sim k t1" and IH2: "term_sim k t2"
  shows "term_sim (Suc k) (CoreTm_Binop op t1 t2)"
proof (rule term_simI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_Binop op t1 t2) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Binop op t1 t2) = Some ty"
    and sz: "term_szok cg st (CoreTm_Binop op t1 t2)"
    and ev: "interp_term d (Suc k) st (CoreTm_Binop op t1 t2) = Inr v"
  from low sc obtain S1 e1 s1 tmp s2 S2 e2 where low1: "lower_term cg t1 s = Inr ((S1, e1), s1)"
    and fn: "fresh_name (CG_Fun cg) ''sc'' s1 = Inr (tmp, s2)"
    and low2: "lower_term cg t2 s2 = Inr ((S2, e2), s')"
    and S: "S = S1 @ [MS_DeclScalar tmp CTy_U8]
                @ (if op = CoreBinop_And
                   then [MS_Assign tmp e1, MS_If (ME_Var tmp) (S2 @ [MS_Assign tmp e2]) []]
                   else if op = CoreBinop_Or
                   then [MS_Assign tmp e1, MS_If (ME_Var tmp) [] (S2 @ [MS_Assign tmp e2])]
                   else [MS_Assign tmp (ME_Unop CU_Not e1),
                         MS_If (ME_Var tmp) [] (S2 @ [MS_Assign tmp e2])])"
    and e: "e = ME_Var tmp"
    by (auto elim!: cg_bind_InrE split: prod.splits)
  let ?e0 = "if op = CoreBinop_Implies then ME_Unop CU_Not e1 else e1"
  let ?body = "S2 @ [MS_Assign tmp e2]"
  let ?ifs = "if op = CoreBinop_And then MS_If (ME_Var tmp) ?body [] else MS_If (ME_Var tmp) [] ?body"
  have S': "S = S1 @ [MS_DeclScalar tmp CTy_U8, MS_Assign tmp ?e0] @ [?ifs]"
    using S sc by (cases op) simp_all
  note wf = fr_wf[OF fr]
  \<comment> \<open>the types: all three are booleans\<close>
  from binop_typed[OF ty wf] obtain tyL where ty1L: "core_term_type (CG_TyEnv cg) NotGhost t1 = Some tyL"
    and ty2L: "core_term_type (CG_TyEnv cg) NotGhost t2 = Some tyL"
    and "(\<exists>s b. tyL = CoreTy_FiniteInt s b) \<or> tyL = CoreTy_Bool"
    and tyB: "binop_of op = None \<longrightarrow> tyL = CoreTy_Bool \<and> ty = CoreTy_Bool"
    and "\<And>cop. binop_of op = Some cop \<Longrightarrow> (is_cmp cop \<longrightarrow> ty = CoreTy_Bool) \<and> (\<not> is_cmp cop \<longrightarrow> ty = tyL \<and> (\<exists>s b. tyL = CoreTy_FiniteInt s b))"
    by blast
  from tyB sc have tyL: "tyL = CoreTy_Bool" and tyeq: "ty = CoreTy_Bool" by simp_all
  note ty1 = ty1L[unfolded tyL] and ty2 = ty2L[unfolded tyL]
  have scB: "scalar_ty CoreTy_Bool = Some CTy_U8" by simp
  note szs = term_all_Binop[OF sz]
  \<comment> \<open>the left operand\<close>
  from ev obtain v1 where vp1: "value_position st (interp_term d k st t1) = Inr v1"
    by (auto split: sum.splits)
  note ev1 = value_position_InrD[OF vp1]
  from term_simD[OF IH1 low1 fr nm ty1 conjunct1[OF szs] ev1] obtain ms1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 CoreTy_Bool v1"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  from res_ok_scalarD[OF r1 scB] obtain mv1 where sv1: "scalar_val hmap v1 = Some mv1"
    and ht1: "val_has_ty mv1 CTy_U8"
    and e1v: "eval_expr enc ms1 e1 = Some mv1"
    and st1: "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 e1"
    by blast
  have vt1: "value_has_type genv v1 (ity st CoreTy_Bool)" by (rule fr_term_typed(1)[OF fr ty1 ev1])
  from logical_lhs_typed[OF ty wf ty1 vt1 sc sv1] obtain b1 where v1: "v1 = CV_Bool b1"
    and m1: "mv1 = MV_U8 (if b1 then 1 else 0)"
    and init: "(if op = CoreBinop_Implies then MiniCSemantics.eval_unop CU_Not mv1 else Some mv1)
               = Some (MV_U8 (if sc_tmp op b1 then 1 else 0))"
    and short: "short_circuit op v1
                = (if (op = CoreBinop_And) = sc_tmp op b1 then None else Some (CV_Bool (sc_tmp op b1)))"
    by blast
  let ?t = "sc_tmp op b1"
  let ?mt = "MV_U8 (if ?t then 1 else 0)"
  have e0v: "eval_expr enc ms1 ?e0 = Some ?mt"
    by (cases "op = CoreBinop_Implies") (use init e1v in simp_all)
  \<comment> \<open>the temporary\<close>
  note fnf = fresh_name_Inr[OF fn]
  have fresh: "MiniCSemantics.lookup_var ms1 tmp = None" by (rule names_ok_fresh[OF nm1 fnf(1)])
  let ?b = "MM_Next (MS_Mem ms1)"
  from tmp_decl_assign[OF fresh fr_mem_wf[OF fr1] e0v bool_scalar_has_ty] obtain ms2 where
    rund: "runs ctx ms1 [MS_DeclScalar tmp CTy_U8, MS_Assign tmp ?e0] ms2 MO_Normal"
    and ext12: "mext ms1 ms2" and nx2: "MM_Next (MS_Mem ms2) = Suc ?b"
    and lk2: "MiniCSemantics.lookup_var ms2 tmp = Some (MVar_Scalar CTy_U8 ?b)"
    and oth: "\<And>y. y \<noteq> tmp \<Longrightarrow> MiniCSemantics.lookup_var ms2 y = MiniCSemantics.lookup_var ms1 y"
    and ld2: "mem_load enc (MS_Mem ms2) CTy_U8 (MP_Addr ?b 0) = Some ?mt"
    by blast
  have fr2: "frame_rel cg fm st ms2" by (rule frame_rel_mext[OF fr1 ext12])
  have nm2: "names_ok ms2 s2" by (rule tmp_names_ok[OF nm1 fnf(2) oth])
  have nm2': "names_ok ms2 s'" by (rule names_ok_used_le[OF nm2 lower_used_le(1)[OF low2]])
  have blt: "?b < MM_Next (MS_Mem ms2)" using nx2 by simp
  have test: "eval_int (MC_Enc ctx) ms2 (ME_Var tmp) = Some (if ?t then 1 else 0)"
    unfolding ctx_enc eval_int_def using lk2 ld2 by simp
  \<comment> \<open>the branch that the test selects\<close>
  have "\<exists>ms3 mv. runs_scope ctx ms2 (if (op = CoreBinop_And) = ?t then ?body else []) ms3 MO_Normal
          \<and> mextw ?b ms2 ms3
          \<and> MiniCSemantics.lookup_var ms3 = MiniCSemantics.lookup_var ms2
          \<and> mem_load enc (MS_Mem ms3) CTy_U8 (MP_Addr ?b 0) = Some mv
          \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv CTy_U8"
  proof (cases "(op = CoreBinop_And) = ?t")
    case True
    \<comment> \<open>Core evaluates the right operand, and its value is the result\<close>
    from short True have nshort: "short_circuit op v1 = None" by simp
    from ev vp1 nshort obtain v2 where vp2: "value_position st (interp_term d k st t2) = Inr v2"
      and evop: "CoreInterp.eval_binop op v1 v2 = Inr v"
      by (auto split: sum.splits)
    note ev2 = value_position_InrD[OF vp2]
    have vv: "v = v2" by (rule logical_binop_rhs(1)[OF sc nshort evop])
    let ?ms0 = "ms2 \<lparr> MS_Stack := [] \<rparr>"
    have fr0: "frame_rel cg fm st ?ms0" using fr2 by simp
    have nm0: "names_ok ?ms0 s2" by (rule names_ok_cong[OF nm2]) simp
    from term_simD[OF IH2 low2 fr0 nm0 ty2 conjunct2[OF szs] ev2] obtain ms3 where
      run2: "runs ctx ?ms0 S2 ms3 MO_Normal" and ext03: "mext ?ms0 ms3" and nm3: "names_ok ms3 s'"
      and r2: "res_ok (FM_Foot fm \<union> new_blocks ?ms0 ms3) st ms3 e2 CoreTy_Bool v2"
      by blast
    from res_ok_scalarD[OF r2 scB] obtain mv2 where sv2: "scalar_val hmap v2 = Some mv2"
      and ht2: "val_has_ty mv2 CTy_U8"
      and e2v: "eval_expr enc ms3 e2 = Some mv2"
      and st2: "stable (FM_Foot fm \<union> new_blocks ?ms0 ms3) ms3 e2"
      by blast
    from runs_scope_assign[OF run2 ext03 lk2 blt ld2 fr_mem_wf[OF fr2] e2v ht2] obtain ms4 where
      rs: "runs_scope ctx ms2 ?body ms4 MO_Normal" and e24: "mextw ?b ms2 ms4"
      and lv: "MiniCSemantics.lookup_var ms4 = MiniCSemantics.lookup_var ms2"
      and stk: "MS_Stack ms4 = MS_Stack ms2"
      and ld4: "mem_load enc (MS_Mem ms4) CTy_U8 (MP_Addr ?b 0) = Some mv2"
      by blast
    have sv: "scalar_val hmap v = Some mv2" unfolding vv by (rule sv2)
    show ?thesis unfolding if_P[OF True] using rs e24 lv ld4 sv ht2 by blast
  next
    case False
    \<comment> \<open>Core short-circuits, and the result is what the temporary holds\<close>
    from short False have "short_circuit op v1 = Some (CV_Bool ?t)" by simp
    with ev vp1 have vv: "v = CV_Bool ?t" by simp
    from runs_scope_Nil[of ms2] obtain ms3 where
      rs: "runs_scope ctx ms2 [] ms3 MO_Normal" and e23: "mext ms2 ms3"
      and lv: "MiniCSemantics.lookup_var ms3 = MiniCSemantics.lookup_var ms2"
      and stk: "MS_Stack ms3 = MS_Stack ms2"
      and blk: "\<And>b. b < MM_Next (MS_Mem ms2) \<Longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem ms3)) b = fmlookup (MM_Blocks (MS_Mem ms2)) b"
      by blast
    have e23': "mextw ?b ms2 ms3" by (rule mext_weaken[OF e23]) (use nx2 in simp)
    have ld3: "mem_load enc (MS_Mem ms3) CTy_U8 (MP_Addr ?b 0) = Some ?mt"
      using load_block_eq[OF blk[OF blt]] ld2 by simp
    have sv: "scalar_val hmap v = Some ?mt" unfolding vv by simp
    have ht: "val_has_ty ?mt CTy_U8" by (rule bool_scalar_has_ty)
    show ?thesis unfolding if_not_P[OF False] using rs e23' lv ld3 sv ht by blast
  qed
  then obtain ms3 mv where
    rs: "runs_scope ctx ms2 (if (op = CoreBinop_And) = ?t then ?body else []) ms3 MO_Normal"
    and e23: "mextw ?b ms2 ms3"
    and lv: "MiniCSemantics.lookup_var ms3 = MiniCSemantics.lookup_var ms2"
    and ld3: "mem_load enc (MS_Mem ms3) CTy_U8 (MP_Addr ?b 0) = Some mv"
    and sv: "scalar_val hmap v = Some mv" and ht: "val_has_ty mv CTy_U8"
    by (elim exE conjE)
  \<comment> \<open>the whole run\<close>
  have runif: "runs1 ctx ms2 ?ifs ms3 MO_Normal" by (rule runs1_If_sc[OF test rs])
  have run: "runs ctx ms S ms3 MO_Normal"
    unfolding S' by (rule runs_append[OF run1 runs_append[OF rund runs_single[OF runif]]])
  have ext13: "mext ms1 ms3" by (rule mextw_mext_trans[OF ext12 e23])
  have ext: "mext ms ms3" by (rule mext_trans[OF ext1 ext13])
  have nm3: "names_ok ms3 s'" by (rule names_ok_cong[OF nm2' lv])
  \<comment> \<open>the result is the temporary, whose block this term allocated\<close>
  have lk3: "MiniCSemantics.lookup_var ms3 tmp = Some (MVar_Scalar CTy_U8 ?b)" using lk2 lv by simp
  have bF: "?b \<in> FM_Foot fm \<union> new_blocks ms ms3"
    using mext_next[OF ext1] mextw_next[OF e23] nx2 by (simp add: new_blocks_def)
  have r: "res_ok (FM_Foot fm \<union> new_blocks ms ms3) st ms3 e ty v"
    unfolding e tyeq by (rule res_ok_var[OF lk3 bF ld3 scB sv ht])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    using run ext nm3 r by blast
qed

end

end
