theory SimCallBind
  imports SimCallFun
begin

(* ========================================================================== *)
(* Stage 6c: the MiniC state that a function starts in                        *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* call_fun starts the body of a function in the state that bind_params
   makes from the caller's state with no locals and an empty stack list:
   every parameter is a scalar variable in a block of its own, which holds
   the bytes of its argument. This theory says what that state is, without
   reference to the simulation: the blocks are the next ones, in the order
   of the parameters; everything older is as it was. *)

section \<open>bind_params\<close>

(* The state after the parameters are bound: the n-th parameter is in the
   block MM_Next + n. *)
lemma bind_params_Some:
  assumes "bind_params enc ms ps vs = Some ms0"
  shows bp_length: "length vs = length ps"
    and bp_types: "\<And>i. i < length ps \<Longrightarrow> val_has_ty (vs ! i) (snd (ps ! i))"
    and bp_globals: "MS_Globals ms0 = MS_Globals ms" and bp_world: "MS_World ms0 = MS_World ms"
    and bp_next: "MM_Next (MS_Mem ms0) = MM_Next (MS_Mem ms) + length ps"
    and bp_old: "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow>
                   fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
    and bp_new: "\<And>i. i < length ps \<Longrightarrow>
                   fmlookup (MM_Blocks (MS_Mem ms0)) (MM_Next (MS_Mem ms) + i) = Some (encode_val enc (vs ! i))"
    and bp_stack: "MS_Stack ms0 = rev [MM_Next (MS_Mem ms) ..< MM_Next (MS_Mem ms) + length ps] @ MS_Stack ms"
    and bp_other: "\<And>x. x \<notin> fst ` set ps \<Longrightarrow> fmlookup (MS_Locals ms0) x = fmlookup (MS_Locals ms) x"
    and bp_local: "\<And>i. distinct (map fst ps) \<Longrightarrow> i < length ps \<Longrightarrow>
                   fmlookup (MS_Locals ms0) (fst (ps ! i))
                   = Some (MVar_Scalar (snd (ps ! i)) (MM_Next (MS_Mem ms) + i))"
proof -
  have "length vs = length ps
      \<and> (\<forall>i < length ps. val_has_ty (vs ! i) (snd (ps ! i)))
      \<and> MS_Globals ms0 = MS_Globals ms \<and> MS_World ms0 = MS_World ms
      \<and> MM_Next (MS_Mem ms0) = MM_Next (MS_Mem ms) + length ps
      \<and> (\<forall>b < MM_Next (MS_Mem ms). fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem ms)) b)
      \<and> (\<forall>i < length ps. fmlookup (MM_Blocks (MS_Mem ms0)) (MM_Next (MS_Mem ms) + i) = Some (encode_val enc (vs ! i)))
      \<and> MS_Stack ms0 = rev [MM_Next (MS_Mem ms) ..< MM_Next (MS_Mem ms) + length ps] @ MS_Stack ms
      \<and> (\<forall>x. x \<notin> fst ` set ps \<longrightarrow> fmlookup (MS_Locals ms0) x = fmlookup (MS_Locals ms) x)
      \<and> (distinct (map fst ps) \<longrightarrow>
           (\<forall>i < length ps. fmlookup (MS_Locals ms0) (fst (ps ! i))
                              = Some (MVar_Scalar (snd (ps ! i)) (MM_Next (MS_Mem ms) + i))))"
    using assms
  proof (induction enc ms ps vs rule: bind_params.induct)
    case (1 enc st)
    then show ?case by simp
  next
    case (2 enc st x ty ps v vs)
    let ?b = "MM_Next (MS_Mem st)"
    let ?m' = "\<lparr> MM_Blocks = fmupd ?b (encode_val enc v) (MM_Blocks (MS_Mem st)), MM_Next = Suc ?b \<rparr>"
    let ?st1 = "st \<lparr> MS_Mem := ?m', MS_Locals := fmupd x (MVar_Scalar ty ?b) (MS_Locals st),
                      MS_Stack := ?b # MS_Stack st \<rparr>"
    from "2.prems" have vt: "val_has_ty v ty" by (simp split: if_splits)
    with "2.prems" have rest: "bind_params enc ?st1 ps vs = Some ms0" by (simp add: mem_alloc_def)
    have al: "mem_alloc (MS_Mem st) (encode_val enc v) = (?m', ?b)" by (simp add: mem_alloc_def)
    note IH0 = "2.IH"[OF vt al[symmetric] refl rest]
    from IH0 have len: "length vs = length ps"
      and tys: "\<forall>i < length ps. val_has_ty (vs ! i) (snd (ps ! i))"
      and gl: "MS_Globals ms0 = MS_Globals st" and wd: "MS_World ms0 = MS_World st"
      and nx: "MM_Next (MS_Mem ms0) = Suc ?b + length ps"
      and old: "\<forall>b < Suc ?b. fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks ?m') b"
      and new: "\<forall>i < length ps. fmlookup (MM_Blocks (MS_Mem ms0)) (Suc ?b + i) = Some (encode_val enc (vs ! i))"
      and stk: "MS_Stack ms0 = rev [Suc ?b ..< Suc ?b + length ps] @ ?b # MS_Stack st"
      and oth: "\<forall>y. y \<notin> fst ` set ps \<longrightarrow> fmlookup (MS_Locals ms0) y = fmlookup (fmupd x (MVar_Scalar ty ?b) (MS_Locals st)) y"
      and loc: "distinct (map fst ps) \<longrightarrow>
           (\<forall>i < length ps. fmlookup (MS_Locals ms0) (fst (ps ! i)) = Some (MVar_Scalar (snd (ps ! i)) (Suc ?b + i)))"
      by simp_all
    have c1: "length (v # vs) = length ((x, ty) # ps)" using len by simp
    have c2: "\<forall>i < length ((x, ty) # ps). val_has_ty ((v # vs) ! i) (snd (((x, ty) # ps) ! i))"
    proof (intro allI impI)
      fix i assume "i < length ((x, ty) # ps)"
      then show "val_has_ty ((v # vs) ! i) (snd (((x, ty) # ps) ! i))"
        using vt tys by (cases i) simp_all
    qed
    have c5: "MM_Next (MS_Mem ms0) = ?b + length ((x, ty) # ps)" using nx by simp
    have c6: "\<forall>b < ?b. fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem st)) b"
      using old by simp
    have c7: "\<forall>i < length ((x, ty) # ps).
                fmlookup (MM_Blocks (MS_Mem ms0)) (?b + i) = Some (encode_val enc ((v # vs) ! i))"
    proof (intro allI impI)
      fix i assume i: "i < length ((x, ty) # ps)"
      show "fmlookup (MM_Blocks (MS_Mem ms0)) (?b + i) = Some (encode_val enc ((v # vs) ! i))"
      proof (cases i)
        case 0
        then show ?thesis using old by simp
      next
        case (Suc j)
        then show ?thesis using new i by simp
      qed
    qed
    have c8: "MS_Stack ms0 = rev [?b ..< ?b + length ((x, ty) # ps)] @ MS_Stack st"
    proof -
      have "[?b ..< ?b + length ((x, ty) # ps)] = ?b # [Suc ?b ..< Suc ?b + length ps]"
        using upt_conv_Cons[of ?b "?b + length ((x, ty) # ps)"] by simp
      then show ?thesis using stk by simp
    qed
    have c9: "\<forall>y. y \<notin> fst ` set ((x, ty) # ps) \<longrightarrow> fmlookup (MS_Locals ms0) y = fmlookup (MS_Locals st) y"
      using oth by auto
    have c10: "distinct (map fst ((x, ty) # ps)) \<longrightarrow>
           (\<forall>i < length ((x, ty) # ps). fmlookup (MS_Locals ms0) (fst (((x, ty) # ps) ! i))
                              = Some (MVar_Scalar (snd (((x, ty) # ps) ! i)) (?b + i)))"
    proof (intro allI impI)
      fix i assume dist: "distinct (map fst ((x, ty) # ps))" and i: "i < length ((x, ty) # ps)"
      from dist have xn: "x \<notin> fst ` set ps" and dps: "distinct (map fst ps)" by simp_all
      show "fmlookup (MS_Locals ms0) (fst (((x, ty) # ps) ! i)) = Some (MVar_Scalar (snd (((x, ty) # ps) ! i)) (?b + i))"
      proof (cases i)
        case 0
        then show ?thesis using oth xn by simp
      next
        case (Suc j)
        then show ?thesis using loc dps i by simp
      qed
    qed
    show ?case using c1 c2 gl wd c5 c6 c7 c8 c9 c10 by (intro conjI) simp_all
  next
    case ("3_1" enc st v va)
    then show ?case by simp
  next
    case ("3_2" enc st v va)
    then show ?case by simp
  qed
  then show "length vs = length ps"
    and "\<And>i. i < length ps \<Longrightarrow> val_has_ty (vs ! i) (snd (ps ! i))"
    and "MS_Globals ms0 = MS_Globals ms" and "MS_World ms0 = MS_World ms"
    and "MM_Next (MS_Mem ms0) = MM_Next (MS_Mem ms) + length ps"
    and "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow>
                   fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
    and "\<And>i. i < length ps \<Longrightarrow>
                   fmlookup (MM_Blocks (MS_Mem ms0)) (MM_Next (MS_Mem ms) + i) = Some (encode_val enc (vs ! i))"
    and "MS_Stack ms0 = rev [MM_Next (MS_Mem ms) ..< MM_Next (MS_Mem ms) + length ps] @ MS_Stack ms"
    and "\<And>x. x \<notin> fst ` set ps \<Longrightarrow> fmlookup (MS_Locals ms0) x = fmlookup (MS_Locals ms) x"
    and "\<And>i. distinct (map fst ps) \<Longrightarrow> i < length ps \<Longrightarrow>
                   fmlookup (MS_Locals ms0) (fst (ps ! i))
                   = Some (MVar_Scalar (snd (ps ! i)) (MM_Next (MS_Mem ms) + i))"
    by blast+
qed

(* The parameters can be bound when every argument has its parameter's type. *)
lemma bind_params_exists:
  assumes "length vs = length ps" and "\<And>i. i < length ps \<Longrightarrow> val_has_ty (vs ! i) (snd (ps ! i))"
  shows "\<exists>ms0. bind_params enc ms ps vs = Some ms0"
  using assms
proof (induction enc ms ps vs rule: bind_params.induct)
  case (1 enc st)
  then show ?case by simp
next
  case (2 enc st x ty ps v vs)
  have vt: "val_has_ty v ty" using "2.prems"(2)[of 0] by simp
  let ?b = "MM_Next (MS_Mem st)"
  let ?m' = "\<lparr> MM_Blocks = fmupd ?b (encode_val enc v) (MM_Blocks (MS_Mem st)), MM_Next = Suc ?b \<rparr>"
  have al: "mem_alloc (MS_Mem st) (encode_val enc v) = (?m', ?b)" by (simp add: mem_alloc_def)
  have len: "length vs = length ps" using "2.prems"(1) by simp
  have tys: "val_has_ty (vs ! i) (snd (ps ! i))" if "i < length ps" for i
    using "2.prems"(2)[of "Suc i"] that by simp
  from "2.IH"[OF vt al[symmetric] refl len tys] show ?case using vt by (simp add: mem_alloc_def)
next
  case ("3_1" enc st v va)
  then show ?case by simp
next
  case ("3_2" enc st v va)
  then show ?case by simp
qed

(* The memory after the parameters are bound is well formed, and the state
   extends the one before in the sense of mem_agree on the old blocks. *)
lemma bind_params_wf:
  assumes bp: "bind_params enc ms ps vs = Some ms0" and wf: "mem_wf (MS_Mem ms)"
  shows "mem_wf (MS_Mem ms0)"
  unfolding mem_wf_def
proof (intro allI impI)
  fix b bs assume lk: "fmlookup (MM_Blocks (MS_Mem ms0)) b = Some bs"
  show "b < MM_Next (MS_Mem ms0)"
  proof (cases "b < MM_Next (MS_Mem ms)")
    case True
    then show ?thesis unfolding bp_next[OF bp] by simp
  next
    case False
    show ?thesis
    proof (rule ccontr)
      assume "\<not> b < MM_Next (MS_Mem ms0)"
      then have ge: "MM_Next (MS_Mem ms) + length ps \<le> b" unfolding bp_next[OF bp] by simp
      have "fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
        using bp ge
      proof (induction enc ms ps vs arbitrary: rule: bind_params.induct)
        case (1 enc st)
        then show ?case by simp
      next
        case (2 enc st x ty ps v vs)
        let ?b = "MM_Next (MS_Mem st)"
        let ?m' = "\<lparr> MM_Blocks = fmupd ?b (encode_val enc v) (MM_Blocks (MS_Mem st)), MM_Next = Suc ?b \<rparr>"
        let ?st1 = "st \<lparr> MS_Mem := ?m', MS_Locals := fmupd x (MVar_Scalar ty ?b) (MS_Locals st),
                          MS_Stack := ?b # MS_Stack st \<rparr>"
        from "2.prems"(1) have vt: "val_has_ty v ty" by (simp split: if_splits)
        with "2.prems"(1) have rest: "bind_params enc ?st1 ps vs = Some ms0" by (simp add: mem_alloc_def)
        have al: "mem_alloc (MS_Mem st) (encode_val enc v) = (?m', ?b)" by (simp add: mem_alloc_def)
        have ge': "MM_Next (MS_Mem ?st1) + length ps \<le> b" using "2.prems"(2) by simp
        from "2.IH"[OF vt al[symmetric] refl rest ge']
        show ?case using "2.prems"(2) by simp
      next
        case ("3_1" enc st v va)
        then show ?case by simp
      next
        case ("3_2" enc st v va)
        then show ?case by simp
      qed
      with lk have "fmlookup (MM_Blocks (MS_Mem ms)) b = Some bs" by simp
      with wf have "b < MM_Next (MS_Mem ms)" unfolding mem_wf_def by blast
      with False show False by simp
    qed
  qed
qed

(* Every parameter's variable is in a block of the new frame. *)
lemma bp_param_new:
  fixes ms ms0 :: "'w MState"
  assumes bp: "bind_params enc ms ps vs = Some ms0" and dist: "distinct (map fst ps)" and x: "x \<in> fst ` set ps"
  shows "\<exists>cty b. fmlookup (MS_Locals ms0) x = Some (MVar_Scalar cty b)
                 \<and> MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms0)"
proof -
  from x obtain i where i: "i < length ps" and xi: "x = fst (ps ! i)" by (auto simp: in_set_conv_nth)
  show ?thesis unfolding xi using bp_local[OF bp dist i] bp_next[OF bp] i by auto
qed

end
