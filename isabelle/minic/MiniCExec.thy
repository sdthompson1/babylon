theory MiniCExec
  imports MiniCFuelMono MiniCMemoryLemmas
begin

(* ========================================================================== *)
(* MiniC: the execution layer of the simulation proof                         *)
(* (minic/DESIGN.md, section 12.2)                                            *)
(* ========================================================================== *)

(* The simulation proof (stage 6) shows that the statements the code
   generator emits run without undefined behaviour and leave the state the
   Core interpreter predicts. This theory is the MiniC-only part of that:

    - fuel-free judgements for the four functions of the interpreter
      (runs1, runs, runs_scope, calls), with one rule per statement form.
      The simulation theorem is existential in the MiniC fuel, and the fuel
      of the two interpreters is unrelated, so every lemma of the proof is
      stated with these judgements and the fuel is hidden for good;
    - the well-formedness of a memory (mem_wf: a live block is below
      MM_Next, which is what makes a freshly allocated block fresh);
    - the two relations between an earlier and a later state that the
      claims of the simulation use: keeps F (the visible variables and the
      blocks in F are unchanged), and mextw n / mext (what the execution of
      the statements of a term does to a state), with their rules for
      declarations, writes and scopes;
    - frame lemmas: expression evaluation, mem_read and mem_load in a later
      state. *)


section \<open>Fuel-free judgements\<close>

lemma exec_stmt_Inr_mono:
  "exec_stmt f ctx st s = Inr r \<Longrightarrow> f \<le> f' \<Longrightarrow> exec_stmt f' ctx st s = Inr r"
  using exec_stmt_fuel_mono[of f ctx st s f'] by simp

lemma exec_scope_Inr_mono:
  "exec_scope f ctx st body = Inr r \<Longrightarrow> f \<le> f' \<Longrightarrow> exec_scope f' ctx st body = Inr r"
  using exec_scope_fuel_mono[of f ctx st body f'] by simp

(* One statement, a statement list in the current scope, a statement list
   in a scope of its own, and a call: "with some fuel, the interpreter gives
   this state and this outcome (return value)". *)
definition runs1 :: "'w MContext \<Rightarrow> 'w MState \<Rightarrow> MStmt \<Rightarrow> 'w MState \<Rightarrow> MOutcome \<Rightarrow> bool" where
  "runs1 ctx ms s ms' out \<longleftrightarrow> (\<exists>fuel. exec_stmt fuel ctx ms s = Inr (ms', out))"

definition runs :: "'w MContext \<Rightarrow> 'w MState \<Rightarrow> MStmt list \<Rightarrow> 'w MState \<Rightarrow> MOutcome \<Rightarrow> bool" where
  "runs ctx ms S ms' out \<longleftrightarrow> (\<exists>fuel. exec_stmts fuel ctx ms S = Inr (ms', out))"

definition runs_scope :: "'w MContext \<Rightarrow> 'w MState \<Rightarrow> MStmt list \<Rightarrow> 'w MState \<Rightarrow> MOutcome \<Rightarrow> bool" where
  "runs_scope ctx ms S ms' out \<longleftrightarrow> (\<exists>fuel. exec_scope fuel ctx ms S = Inr (ms', out))"

definition calls :: "'w MContext \<Rightarrow> 'w MState \<Rightarrow> string \<Rightarrow> MVal list \<Rightarrow> 'w MState \<Rightarrow> MVal option \<Rightarrow> bool" where
  "calls ctx ms f vals ms' ret \<longleftrightarrow> (\<exists>fuel. call_fun fuel ctx ms f vals = Inr (ms', ret))"


subsection \<open>Statement lists\<close>

lemma runs_Nil [simp, intro]: "runs ctx ms [] ms MO_Normal"
  unfolding runs_def by (rule exI[of _ "Suc 0"]) simp

lemma runs_Nil_iff: "runs ctx ms [] ms' out \<longleftrightarrow> ms' = ms \<and> out = MO_Normal"
proof
  assume "runs ctx ms [] ms' out"
  then obtain fuel where "exec_stmts fuel ctx ms [] = Inr (ms', out)" unfolding runs_def by blast
  then show "ms' = ms \<and> out = MO_Normal" by (cases fuel) auto
qed auto

lemma runs_Cons:
  assumes "runs1 ctx ms s ms1 MO_Normal" and "runs ctx ms1 ss ms2 out"
  shows "runs ctx ms (s # ss) ms2 out"
proof -
  from assms obtain f1 f2 where 1: "exec_stmt f1 ctx ms s = Inr (ms1, MO_Normal)"
    and 2: "exec_stmts f2 ctx ms1 ss = Inr (ms2, out)"
    unfolding runs1_def runs_def by blast
  have "exec_stmt (max f1 f2) ctx ms s = Inr (ms1, MO_Normal)"
    using exec_stmt_Inr_mono[OF 1] by simp
  moreover have "exec_stmts (max f1 f2) ctx ms1 ss = Inr (ms2, out)"
    using exec_stmts_Inr_mono[OF 2] by simp
  ultimately have "exec_stmts (Suc (max f1 f2)) ctx ms (s # ss) = Inr (ms2, out)" by simp
  then show ?thesis unfolding runs_def by blast
qed

(* A statement that breaks or returns ends the list. *)
lemma runs_Cons_abrupt:
  assumes "runs1 ctx ms s ms1 out" and "out \<noteq> MO_Normal"
  shows "runs ctx ms (s # ss) ms1 out"
proof -
  from assms(1) obtain f where "exec_stmt f ctx ms s = Inr (ms1, out)" unfolding runs1_def by blast
  with assms(2) have "exec_stmts (Suc f) ctx ms (s # ss) = Inr (ms1, out)" by (cases out) simp_all
  then show ?thesis unfolding runs_def by blast
qed

lemma runs_single: "runs1 ctx ms s ms' out \<Longrightarrow> runs ctx ms [s] ms' out"
  by (cases "out = MO_Normal") (auto intro: runs_Cons runs_Cons_abrupt)

lemma exec_stmts_append:
  assumes "exec_stmts f1 ctx ms S1 = Inr (ms1, MO_Normal)" and "exec_stmts f2 ctx ms1 S2 = Inr (ms2, out)"
  shows "exec_stmts (f1 + f2) ctx ms (S1 @ S2) = Inr (ms2, out)"
  using assms(1)
proof (induction S1 arbitrary: f1 ms)
  case Nil
  then obtain f where f1: "f1 = Suc f" and "ms1 = ms" by (cases f1) auto
  then show ?case using exec_stmts_Inr_mono[OF assms(2), of "f1 + f2"] by simp
next
  case (Cons s S1)
  from Cons.prems obtain f where f1: "f1 = Suc f" by (cases f1) auto
  from Cons.prems f1 obtain msa where s: "exec_stmt f ctx ms s = Inr (msa, MO_Normal)"
    and rest: "exec_stmts f ctx msa S1 = Inr (ms1, MO_Normal)"
    by (auto split: sum.splits prod.splits MOutcome.splits)
  have "exec_stmt (f + f2) ctx ms s = Inr (msa, MO_Normal)" using exec_stmt_Inr_mono[OF s] by simp
  moreover have "exec_stmts (f + f2) ctx msa (S1 @ S2) = Inr (ms2, out)" by (rule Cons.IH[OF rest])
  ultimately show ?case using f1 by simp
qed

lemma runs_append:
  assumes "runs ctx ms S1 ms1 MO_Normal" and "runs ctx ms1 S2 ms2 out"
  shows "runs ctx ms (S1 @ S2) ms2 out"
  using assms exec_stmts_append unfolding runs_def by blast

lemma runs_snoc:
  assumes "runs ctx ms S ms1 MO_Normal" and "runs1 ctx ms1 s ms2 out"
  shows "runs ctx ms (S @ [s]) ms2 out"
  using assms by (blast intro: runs_append runs_single)

lemma exec_stmts_append_abrupt:
  assumes "exec_stmts f1 ctx ms S1 = Inr (ms1, out)" and "out \<noteq> MO_Normal"
  shows "exec_stmts f1 ctx ms (S1 @ S2) = Inr (ms1, out)"
  using assms(1)
proof (induction S1 arbitrary: f1 ms)
  case Nil
  with assms(2) show ?case by (cases f1) auto
next
  case (Cons s S1)
  from Cons.prems obtain f where f1: "f1 = Suc f" by (cases f1) auto
  show ?case
  proof (cases "exec_stmt f ctx ms s")
    case (Inl err)
    with Cons.prems f1 show ?thesis by simp
  next
    case (Inr r)
    obtain msa outa where r: "r = (msa, outa)" by (cases r)
    show ?thesis
    proof (cases "outa = MO_Normal")
      case True
      with Cons.prems f1 Inr r have "exec_stmts f ctx msa S1 = Inr (ms1, out)" by simp
      from Cons.IH[OF this] show ?thesis using f1 Inr r True by simp
    next
      case False
      with Cons.prems f1 Inr r show ?thesis by (cases outa) auto
    qed
  qed
qed

lemma runs_append_abrupt:
  assumes "runs ctx ms S1 ms1 out" and "out \<noteq> MO_Normal"
  shows "runs ctx ms (S1 @ S2) ms1 out"
  using assms exec_stmts_append_abrupt unfolding runs_def by blast


subsection \<open>The simple statements\<close>

lemma runs1_DeclScalar:
  "runs1 ctx ms (MS_DeclScalar x ty) (declare_var ms x (MVar_Scalar ty) (ty_width (MC_Enc ctx) ty)) MO_Normal"
  unfolding runs1_def by (rule exI[of _ "Suc 0"]) simp

lemma runs1_DeclBuf:
  assumes "eval_size (MC_Enc ctx) ms e = Some n" and "n \<noteq> 0"
  shows "runs1 ctx ms (MS_DeclBuf x e) (declare_var ms x MVar_Buf n) MO_Normal"
  unfolding runs1_def using assms by (intro exI[of _ "Suc 0"]) simp

lemma runs1_Assign:
  assumes "eval_expr (MC_Enc ctx) ms e = Some v" and "assign_var (MC_Enc ctx) ms x v = Some ms'"
  shows "runs1 ctx ms (MS_Assign x e) ms' MO_Normal"
  unfolding runs1_def using assms by (intro exI[of _ "Suc 0"]) simp

lemma runs1_Store:
  assumes "eval_ptr (MC_Enc ctx) ms pe = Some p" and "eval_expr (MC_Enc ctx) ms e = Some v"
    and "mem_store (MC_Enc ctx) (MS_Mem ms) ty p v = Some m'"
  shows "runs1 ctx ms (MS_Store ty pe e) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
  unfolding runs1_def using assms by (intro exI[of _ "Suc 0"]) simp

lemma runs1_Copy:
  assumes "eval_ptr (MC_Enc ctx) ms de = Some dp" and "eval_ptr (MC_Enc ctx) ms se = Some sp"
    and "eval_size (MC_Enc ctx) ms ne = Some n" and "mem_read (MS_Mem ms) sp n = Some bs"
    and "mem_write (MS_Mem ms) dp bs = Some m'"
  shows "runs1 ctx ms (MS_Copy de se ne) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
  unfolding runs1_def using assms by (intro exI[of _ "Suc 0"]) simp

lemma runs1_Zero:
  assumes "eval_ptr (MC_Enc ctx) ms pe = Some p" and "eval_size (MC_Enc ctx) ms ne = Some n"
    and "mem_write (MS_Mem ms) p (replicate n (MB_Byte 0)) = Some m'"
  shows "runs1 ctx ms (MS_Zero pe ne) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
  unfolding runs1_def using assms by (intro exI[of _ "Suc 0"]) simp

lemma runs1_Uninit:
  assumes "eval_ptr (MC_Enc ctx) ms pe = Some p" and "eval_size (MC_Enc ctx) ms ne = Some n"
    and "mem_write (MS_Mem ms) p (replicate n MB_Undef) = Some m'"
  shows "runs1 ctx ms (MS_Uninit pe ne) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
  unfolding runs1_def using assms by (intro exI[of _ "Suc 0"]) simp

lemma runs1_Break: "runs1 ctx ms MS_Break ms MO_Break"
  unfolding runs1_def by (rule exI[of _ "Suc 0"]) simp

lemma runs1_Return_None: "runs1 ctx ms (MS_Return None) ms (MO_Return None)"
  unfolding runs1_def by (rule exI[of _ "Suc 0"]) simp

lemma runs1_Return_Some:
  assumes "eval_expr (MC_Enc ctx) ms e = Some v"
  shows "runs1 ctx ms (MS_Return (Some e)) ms (MO_Return (Some v))"
  unfolding runs1_def using assms by (intro exI[of _ "Suc 0"]) simp


subsection \<open>Scopes, conditionals, loops\<close>

lemma runs_scope_I:
  assumes "runs ctx (ms \<lparr> MS_Stack := [] \<rparr>) S ms' out" and "scope_exit ms ms' = Some ms''"
  shows "runs_scope ctx ms S ms'' out"
proof -
  from assms(1) obtain f where "exec_stmts f ctx (ms \<lparr> MS_Stack := [] \<rparr>) S = Inr (ms', out)"
    unfolding runs_def by blast
  with assms(2) have "exec_scope (Suc f) ctx ms S = Inr (ms'', out)" by simp
  then show ?thesis unfolding runs_scope_def by blast
qed

lemma runs1_Block:
  assumes "runs_scope ctx ms S ms' out"
  shows "runs1 ctx ms (MS_Block S) ms' out"
proof -
  from assms obtain f where "exec_scope f ctx ms S = Inr (ms', out)" unfolding runs_scope_def by blast
  then have "exec_stmt (Suc f) ctx ms (MS_Block S) = Inr (ms', out)" by simp
  then show ?thesis unfolding runs1_def by blast
qed

lemma runs1_If:
  assumes "eval_int (MC_Enc ctx) ms c = Some i"
    and "runs_scope ctx ms (if i \<noteq> 0 then t else e) ms' out"
  shows "runs1 ctx ms (MS_If c t e) ms' out"
proof -
  from assms(2) obtain f where "exec_scope f ctx ms (if i \<noteq> 0 then t else e) = Inr (ms', out)"
    unfolding runs_scope_def by blast
  with assms(1) have "exec_stmt (Suc f) ctx ms (MS_If c t e) = Inr (ms', out)" by (simp split: if_splits)
  then show ?thesis unfolding runs1_def by blast
qed

lemma runs1_If_true:
  assumes "eval_int (MC_Enc ctx) ms c = Some i" and "i \<noteq> 0" and "runs_scope ctx ms t ms' out"
  shows "runs1 ctx ms (MS_If c t e) ms' out"
  using assms by (intro runs1_If[where i = i]) simp_all

lemma runs1_If_false:
  assumes "eval_int (MC_Enc ctx) ms c = Some 0" and "runs_scope ctx ms e ms' out"
  shows "runs1 ctx ms (MS_If c t e) ms' out"
  using assms by (intro runs1_If[where i = 0]) simp_all

(* A loop, unfolded by one iteration of its body. *)
lemma runs1_Loop_continue:
  assumes "runs_scope ctx ms body ms1 MO_Normal" and "runs1 ctx ms1 (MS_Loop body) ms2 out"
  shows "runs1 ctx ms (MS_Loop body) ms2 out"
proof -
  from assms obtain f1 f2 where 1: "exec_scope f1 ctx ms body = Inr (ms1, MO_Normal)"
    and 2: "exec_stmt f2 ctx ms1 (MS_Loop body) = Inr (ms2, out)"
    unfolding runs_scope_def runs1_def by blast
  have "exec_scope (max f1 f2) ctx ms body = Inr (ms1, MO_Normal)"
    using exec_scope_Inr_mono[OF 1] by simp
  moreover have "exec_stmt (max f1 f2) ctx ms1 (MS_Loop body) = Inr (ms2, out)"
    using exec_stmt_Inr_mono[OF 2] by simp
  ultimately have "exec_stmt (Suc (max f1 f2)) ctx ms (MS_Loop body) = Inr (ms2, out)" by simp
  then show ?thesis unfolding runs1_def by blast
qed

lemma runs1_Loop_break:
  assumes "runs_scope ctx ms body ms1 MO_Break"
  shows "runs1 ctx ms (MS_Loop body) ms1 MO_Normal"
proof -
  from assms obtain f where "exec_scope f ctx ms body = Inr (ms1, MO_Break)" unfolding runs_scope_def by blast
  then have "exec_stmt (Suc f) ctx ms (MS_Loop body) = Inr (ms1, MO_Normal)" by simp
  then show ?thesis unfolding runs1_def by blast
qed

lemma runs1_Loop_return:
  assumes "runs_scope ctx ms body ms1 (MO_Return r)"
  shows "runs1 ctx ms (MS_Loop body) ms1 (MO_Return r)"
proof -
  from assms obtain f where "exec_scope f ctx ms body = Inr (ms1, MO_Return r)" unfolding runs_scope_def by blast
  then have "exec_stmt (Suc f) ctx ms (MS_Loop body) = Inr (ms1, MO_Return r)" by simp
  then show ?thesis unfolding runs1_def by blast
qed


subsection \<open>Calls\<close>

lemma runs1_Call_None:
  assumes "eval_exprs (MC_Enc ctx) ms args = Some vals" and "calls ctx ms f vals ms' ret"
  shows "runs1 ctx ms (MS_Call None f args) ms' MO_Normal"
proof -
  from assms(2) obtain fuel where "call_fun fuel ctx ms f vals = Inr (ms', ret)" unfolding calls_def by blast
  with assms(1) have "exec_stmt (Suc fuel) ctx ms (MS_Call None f args) = Inr (ms', MO_Normal)" by simp
  then show ?thesis unfolding runs1_def by blast
qed

lemma runs1_Call_Some:
  assumes "eval_exprs (MC_Enc ctx) ms args = Some vals" and "calls ctx ms f vals ms' (Some v)"
    and "assign_var (MC_Enc ctx) ms' x v = Some ms''"
  shows "runs1 ctx ms (MS_Call (Some x) f args) ms'' MO_Normal"
proof -
  from assms(2) obtain fuel where "call_fun fuel ctx ms f vals = Inr (ms', Some v)" unfolding calls_def by blast
  with assms(1,3) have "exec_stmt (Suc fuel) ctx ms (MS_Call (Some x) f args) = Inr (ms'', MO_Normal)" by simp
  then show ?thesis unfolding runs1_def by blast
qed

(* A call of an extern function is one application of its model. *)
lemma calls_extern:
  assumes "lookup_fun (MC_Prog ctx) f = Some fn" and "MF_Extern fn = Some cname"
    and "fmlookup (MC_Externs ctx) f = Some ext"
    and "ext (MS_World ms) (MS_Mem ms) vals = Some (w', m', ret)"
  shows "calls ctx ms f vals (ms \<lparr> MS_World := w', MS_Mem := m' \<rparr>) ret"
  unfolding calls_def using assms by (intro exI[of _ "Suc 0"]) simp

(* A call of a MiniC function: the parameters are bound in a fresh frame,
   the body runs, the outcome is checked against the return type and the
   frame is freed. *)
lemma calls_fun:
  assumes "lookup_fun (MC_Prog ctx) f = Some fn" and "MF_Extern fn = None"
    and "bind_params (MC_Enc ctx) (ms \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>) (MF_Params fn) vals = Some ms0"
    and "runs ctx ms0 (MF_Body fn) ms1 out"
    and "check_return (MF_Ret fn) out = Some ret"
    and "scope_exit ms ms1 = Some ms2"
  shows "calls ctx ms f vals ms2 ret"
proof -
  from assms(4) obtain fuel where "exec_stmts fuel ctx ms0 (MF_Body fn) = Inr (ms1, out)"
    unfolding runs_def by blast
  with assms(1,2,3,5,6) have "call_fun (Suc fuel) ctx ms f vals = Inr (ms2, ret)" by simp
  then show ?thesis unfolding calls_def by blast
qed


section \<open>Well-formed memories\<close>

(* Every live block is below MM_Next. mem_alloc puts the new block at
   MM_Next, so in a well-formed memory the new block is not live before,
   no pointer in the memory can point into it, and no existing block is
   overwritten. *)
definition mem_wf :: "MMem \<Rightarrow> bool" where
  "mem_wf m \<longleftrightarrow> (\<forall>b bs. fmlookup (MM_Blocks m) b = Some bs \<longrightarrow> b < MM_Next m)"

definition live_blocks :: "MMem \<Rightarrow> nat set" where
  "live_blocks m = {b. fmlookup (MM_Blocks m) b \<noteq> None}"

lemma mem_wf_live: "mem_wf m \<Longrightarrow> b \<in> live_blocks m \<Longrightarrow> b < MM_Next m"
  unfolding mem_wf_def live_blocks_def by auto

lemma mem_wf_fresh: "mem_wf m \<Longrightarrow> fmlookup (MM_Blocks m) (MM_Next m) = None"
  unfolding mem_wf_def by (cases "fmlookup (MM_Blocks m) (MM_Next m)") auto

lemma mem_wf_empty: "mem_wf empty_mem"
  by (simp add: mem_wf_def empty_mem_def)

lemma mem_wf_alloc: "mem_wf m \<Longrightarrow> mem_wf (fst (mem_alloc m bs))"
  unfolding mem_wf_def mem_alloc_def by (auto simp: less_Suc_eq split: if_splits)

lemma mem_wf_write: "mem_wf m \<Longrightarrow> mem_write m p new = Some m' \<Longrightarrow> mem_wf m'"
  unfolding mem_wf_def mem_write_def
  by (auto split: MPtr.splits option.splits if_splits)

lemma mem_wf_free: "mem_wf m \<Longrightarrow> mem_free m b = Some m' \<Longrightarrow> mem_wf m'"
  unfolding mem_wf_def mem_free_def by (auto split: if_splits)

lemma mem_wf_free_all: "mem_wf m \<Longrightarrow> mem_free_all m bs = Some m' \<Longrightarrow> mem_wf m'"
  by (induction bs arbitrary: m) (auto split: option.splits intro: mem_wf_free)

(* Freeing distinct live blocks succeeds, and removes exactly those blocks. *)
lemma mem_free_all_live:
  assumes "distinct bs" and "\<forall>b \<in> set bs. fmlookup (MM_Blocks m) b \<noteq> None"
  shows "\<exists>m'. mem_free_all m bs = Some m' \<and> MM_Next m' = MM_Next m
              \<and> (\<forall>b. fmlookup (MM_Blocks m') b = (if b \<in> set bs then None else fmlookup (MM_Blocks m) b))"
  using assms
proof (induction bs arbitrary: m)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  from Cons.prems have live: "b |\<in>| fmdom (MM_Blocks m)" by (auto intro: fmdomI)
  let ?m1 = "m \<lparr> MM_Blocks := fmdrop b (MM_Blocks m) \<rparr>"
  have f: "mem_free m b = Some ?m1" using live by (simp add: mem_free_def)
  have "\<forall>b' \<in> set bs. fmlookup (MM_Blocks ?m1) b' \<noteq> None" using Cons.prems by auto
  with Cons.IH[of ?m1] Cons.prems obtain m' where m': "mem_free_all ?m1 bs = Some m'"
    and nx: "MM_Next m' = MM_Next ?m1"
    and lk: "\<forall>b'. fmlookup (MM_Blocks m') b' = (if b' \<in> set bs then None else fmlookup (MM_Blocks ?m1) b')"
    by auto
  show ?case using f m' nx lk by auto
qed


section \<open>Later states\<close>

(* The visible variables do not depend on the memory, the stack list or the
   world. *)
lemma lookup_var_upd [simp]:
  "lookup_var (ms \<lparr> MS_Stack := s \<rparr>) = lookup_var ms"
  "lookup_var (ms \<lparr> MS_Mem := m \<rparr>) = lookup_var ms"
  "lookup_var (ms \<lparr> MS_World := w \<rparr>) = lookup_var ms"
  by (simp_all add: lookup_var_def fun_eq_iff split: option.splits)

lemma lookup_var_cong:
  "MS_Locals ms' = MS_Locals ms \<Longrightarrow> MS_Globals ms' = MS_Globals ms \<Longrightarrow> lookup_var ms' = lookup_var ms"
  by (simp add: lookup_var_def fun_eq_iff split: option.splits)

(* Every variable that is visible keeps its binding (a variable of an inner
   scope may have been added, but it does not hide an old one). *)
definition vars_le :: "'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "vars_le ms ms' \<longleftrightarrow> (\<forall>x v. lookup_var ms x = Some v \<longrightarrow> lookup_var ms' x = Some v)"

(* Two memories agree on a set of blocks: each is live in both with the
   same bytes, or dead in both. *)
definition mem_agree :: "nat set \<Rightarrow> MMem \<Rightarrow> MMem \<Rightarrow> bool" where
  "mem_agree F m m' \<longleftrightarrow> (\<forall>b \<in> F. fmlookup (MM_Blocks m') b = fmlookup (MM_Blocks m) b)"

(* Every live block stays live with the same bytes. *)
definition mem_le :: "MMem \<Rightarrow> MMem \<Rightarrow> bool" where
  "mem_le m m' \<longleftrightarrow> (\<forall>b bs. fmlookup (MM_Blocks m) b = Some bs \<longrightarrow> fmlookup (MM_Blocks m') b = Some bs)"

lemma vars_le_refl [simp]: "vars_le ms ms" by (simp add: vars_le_def)
lemma vars_le_trans: "vars_le a b \<Longrightarrow> vars_le b c \<Longrightarrow> vars_le a c" by (simp add: vars_le_def)

lemma mem_agree_refl [simp]: "mem_agree F m m" by (simp add: mem_agree_def)
lemma mem_agree_trans: "mem_agree F a b \<Longrightarrow> mem_agree F b c \<Longrightarrow> mem_agree F a c" by (simp add: mem_agree_def)
lemma mem_agree_mono: "mem_agree F a b \<Longrightarrow> G \<subseteq> F \<Longrightarrow> mem_agree G a b" by (auto simp: mem_agree_def)
lemma mem_agree_sym: "mem_agree F a b \<Longrightarrow> mem_agree F b a" by (simp add: mem_agree_def)
lemma mem_agree_Un: "mem_agree (F \<union> G) a b \<longleftrightarrow> mem_agree F a b \<and> mem_agree G a b" by (auto simp: mem_agree_def)

lemma mem_le_refl [simp]: "mem_le m m" by (simp add: mem_le_def)
lemma mem_le_trans: "mem_le a b \<Longrightarrow> mem_le b c \<Longrightarrow> mem_le a c" by (simp add: mem_le_def)

lemma mem_agree_live_le: "mem_agree (live_blocks m) m m' \<Longrightarrow> mem_le m m'"
  unfolding mem_agree_def mem_le_def live_blocks_def by auto

(* keeps F: the weak relation used for the stability of results. The
   visible variables keep their bindings and the blocks in F are
   unchanged; everything else may have changed. *)
definition keeps :: "nat set \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "keeps F ms ms' \<longleftrightarrow> vars_le ms ms' \<and> mem_agree F (MS_Mem ms) (MS_Mem ms')"

lemma keeps_refl [simp]: "keeps F ms ms" by (simp add: keeps_def)
lemma keeps_trans: "keeps F a b \<Longrightarrow> keeps F b c \<Longrightarrow> keeps F a c"
  unfolding keeps_def by (blast intro: vars_le_trans mem_agree_trans)
lemma keeps_mono: "keeps F a b \<Longrightarrow> G \<subseteq> F \<Longrightarrow> keeps G a b"
  unfolding keeps_def by (blast intro: mem_agree_mono)
lemma keeps_vars: "keeps F ms ms' \<Longrightarrow> lookup_var ms x = Some v \<Longrightarrow> lookup_var ms' x = Some v"
  unfolding keeps_def vars_le_def by blast
lemma keeps_lookup: "keeps F ms ms' \<Longrightarrow> b \<in> F \<Longrightarrow> fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
  unfolding keeps_def mem_agree_def by blast
lemma keeps_agree: "keeps F ms ms' \<Longrightarrow> mem_agree F (MS_Mem ms) (MS_Mem ms')"
  unfolding keeps_def by blast

(* A change of the stack list alone is invisible to keeps. *)
lemma keeps_stack [simp]:
  "keeps F (ms \<lparr> MS_Stack := s \<rparr>) ms' = keeps F ms ms'"
  "keeps F ms (ms' \<lparr> MS_Stack := s \<rparr>) = keeps F ms ms'"
  by (simp_all add: keeps_def vars_le_def)

(* The accounting of blocks. A block that is live in ms' and that either
   was not live in ms or was in R is on the stack list of ms' or in R'.
   With R the blocks that some owner reaches before and R' the blocks that
   some owner reaches after, it says that the step lost no block: every
   block that it allocated and did not free, and every block that was
   reached and is still live, is one that the current scope frees when it
   is left or one that is still reached. *)
definition acct :: "nat set \<Rightarrow> 'w MState \<Rightarrow> nat set \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "acct R ms R' ms' \<longleftrightarrow>
     (\<forall>b. fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None \<longrightarrow>
          (fmlookup (MM_Blocks (MS_Mem ms)) b \<noteq> None \<longrightarrow> b \<in> R) \<longrightarrow>
          b \<in> set (MS_Stack ms') \<or> b \<in> R')"

lemma acctI:
  assumes "\<And>b. fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None \<Longrightarrow>
              (fmlookup (MM_Blocks (MS_Mem ms)) b \<noteq> None \<Longrightarrow> b \<in> R) \<Longrightarrow>
              b \<in> set (MS_Stack ms') \<or> b \<in> R'"
  shows "acct R ms R' ms'"
  unfolding acct_def using assms by blast

lemma acctD:
  assumes "acct R ms R' ms'" and "fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None"
    and "fmlookup (MM_Blocks (MS_Mem ms)) b \<noteq> None \<Longrightarrow> b \<in> R"
  shows "b \<in> set (MS_Stack ms') \<or> b \<in> R'"
  using assms unfolding acct_def by blast

lemma acct_refl [simp]: "acct R ms R ms"
  unfolding acct_def by blast

(* Two steps, when the stack list did not lose a block in the second. *)
lemma acct_trans:
  assumes "acct R1 ms1 R2 ms2" and "acct R2 ms2 R3 ms3" and "set (MS_Stack ms2) \<subseteq> set (MS_Stack ms3)"
  shows "acct R1 ms1 R3 ms3"
  using assms unfolding acct_def by blast

lemma acct_mono: "acct R ms R' ms' \<Longrightarrow> R0 \<subseteq> R \<Longrightarrow> R' \<subseteq> R1 \<Longrightarrow> acct R0 ms R1 ms'"
  unfolding acct_def by blast

(* The accounting reads the states through their memories and the stack
   list of the second. *)
lemma acct_cong:
  assumes "acct R ms R' ms'" and "MS_Mem ms0 = MS_Mem ms" and "MS_Mem ms1 = MS_Mem ms'"
    and "MS_Stack ms1 = MS_Stack ms'"
  shows "acct R ms0 R' ms1"
  using assms unfolding acct_def by simp

lemma acct_stack_start [simp]: "acct R (ms \<lparr> MS_Stack := s \<rparr>) R' ms' = acct R ms R' ms'"
  unfolding acct_def by simp

(* A step that allocates and frees nothing that it does not account for
   itself: every block that is live after it and was not live before is on
   the stack list. Then whatever was reached before and is reached after
   is accounted for. *)
definition new_on_stack :: "'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "new_on_stack ms ms' \<longleftrightarrow>
     (\<forall>b. fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ms)) b = None
          \<longrightarrow> b \<in> set (MS_Stack ms'))"

lemma new_on_stack_acct: "new_on_stack ms ms' = acct {} ms {} ms'"
  unfolding new_on_stack_def acct_def by blast

lemma new_on_stack_acct_same: "new_on_stack ms ms' \<Longrightarrow> acct R ms R ms'"
  unfolding new_on_stack_def acct_def by blast

lemma new_on_stack_refl [simp]: "new_on_stack ms ms"
  unfolding new_on_stack_def by auto

(* mextwt t n: what the execution of generated statements does to a state
   when the only old blocks it writes are at or above n.
    - the globals and the world are unchanged;
    - every visible variable keeps its binding;
    - MM_Next only grows, the blocks below n are unchanged, and a block
      below the old MM_Next keeps its liveness and its length (it may have
      been written if it is at or above n, but not freed);
    - the stack list of the current scope grew by blocks that are new,
      live and distinct, so that the enclosing scope can free them;
    - a well-formed memory stays well formed;
    - if t holds: every block that is live now and was not live before is
      on the stack list (new_on_stack), so the statements left no block
      that the enclosing scope does not free.
   mextt is the case n = MM_Next: no old block was written. That is what
   the statements of a term do (the "extends" of DESIGN.md). mextwt with a
   smaller n is needed inside a term: the statements of a nested scope
   assign to a temporary that the enclosing term declared before the scope
   was entered.

   The last clause is under a condition because the statements of a term
   may call an extern function, whose model may leave a block behind unless
   it is known not to leak (extern_no_leak, codegen/ExternRep.thy). The
   simulation fixes t (the parameter `tight` of the locale codegen_sim,
   where mextw and mext are these relations at t = tight); every rule here
   holds for either value. *)
definition mextwt :: "bool \<Rightarrow> nat \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "mextwt t n ms ms' \<longleftrightarrow>
     MS_Globals ms' = MS_Globals ms \<and> MS_World ms' = MS_World ms
     \<and> vars_le ms ms'
     \<and> MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')
     \<and> (\<forall>b < n. fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b)
     \<and> (\<forall>b < MM_Next (MS_Mem ms).
          map_option length (fmlookup (MM_Blocks (MS_Mem ms')) b)
          = map_option length (fmlookup (MM_Blocks (MS_Mem ms)) b))
     \<and> (\<exists>new. MS_Stack ms' = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None))
     \<and> (mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ms'))
     \<and> (t \<longrightarrow> new_on_stack ms ms')"

abbreviation mextt :: "bool \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "mextt t ms ms' \<equiv> mextwt t (MM_Next (MS_Mem ms)) ms ms'"

lemma mextw_refl [simp]: "mextwt t n ms ms"
  unfolding mextwt_def by simp

lemma mextw_mono: "mextwt t n ms ms' \<Longrightarrow> n' \<le> n \<Longrightarrow> mextwt t n' ms ms'"
  unfolding mextwt_def by auto

(* The relation without the last clause is the relation at t = False, and
   the relation with it implies the one without. *)
lemma mextw_weaken: "mextwt t n ms ms' \<Longrightarrow> mextwt False n ms ms'"
  unfolding mextwt_def by simp

lemma mextw_tightI: "mextwt False n ms ms' \<Longrightarrow> (t \<Longrightarrow> new_on_stack ms ms') \<Longrightarrow> mextwt t n ms ms'"
  unfolding mextwt_def by simp

lemma mextw_new: "mextwt t n ms ms' \<Longrightarrow> t \<Longrightarrow> new_on_stack ms ms'"
  unfolding mextwt_def by simp

lemma mextwD:
  assumes "mextwt t n ms ms'"
  shows mextw_globals: "MS_Globals ms' = MS_Globals ms"
    and mextw_world: "MS_World ms' = MS_World ms"
    and mextw_vars: "vars_le ms ms'"
    and mextw_next: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')"
    and mextw_below: "\<And>b. b < n \<Longrightarrow> fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
    and mextw_length: "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow>
           map_option length (fmlookup (MM_Blocks (MS_Mem ms')) b)
           = map_option length (fmlookup (MM_Blocks (MS_Mem ms)) b)"
    and mextw_wf: "mem_wf (MS_Mem ms) \<Longrightarrow> mem_wf (MS_Mem ms')"
  using assms unfolding mextwt_def by auto

lemma mextw_stack:
  assumes "mextwt t n ms ms'"
  obtains new where "MS_Stack ms' = new @ MS_Stack ms" and "distinct new"
    and "\<And>b. b \<in> set new \<Longrightarrow> MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None"
  using assms unfolding mextwt_def by blast

lemma mextw_var: "mextwt t n ms ms' \<Longrightarrow> lookup_var ms x = Some v \<Longrightarrow> lookup_var ms' x = Some v"
  unfolding mextwt_def vars_le_def by blast

(* A live block below the old MM_Next is still live. *)
lemma mextw_live:
  assumes "mextwt t n ms ms'" and "b < MM_Next (MS_Mem ms)" and "fmlookup (MM_Blocks (MS_Mem ms)) b \<noteq> None"
  shows "fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None"
  using mextw_length[OF assms(1,2)] assms(3) by (cases "fmlookup (MM_Blocks (MS_Mem ms')) b") auto

lemma mextw_trans:
  assumes 1: "mextwt t n ms1 ms2" and 2: "mextwt t n' ms2 ms3"
  shows "mextwt t (min n n') ms1 ms3"
proof -
  obtain new1 where s1: "MS_Stack ms2 = new1 @ MS_Stack ms1" and d1: "distinct new1"
    and n1: "\<And>b. b \<in> set new1 \<Longrightarrow> MM_Next (MS_Mem ms1) \<le> b \<and> b < MM_Next (MS_Mem ms2)
                \<and> fmlookup (MM_Blocks (MS_Mem ms2)) b \<noteq> None"
    using mextw_stack[OF 1] by blast
  obtain new2 where s2: "MS_Stack ms3 = new2 @ MS_Stack ms2" and d2: "distinct new2"
    and n2: "\<And>b. b \<in> set new2 \<Longrightarrow> MM_Next (MS_Mem ms2) \<le> b \<and> b < MM_Next (MS_Mem ms3)
                \<and> fmlookup (MM_Blocks (MS_Mem ms3)) b \<noteq> None"
    using mextw_stack[OF 2] by blast
  have nx: "MM_Next (MS_Mem ms1) \<le> MM_Next (MS_Mem ms2)" "MM_Next (MS_Mem ms2) \<le> MM_Next (MS_Mem ms3)"
    using mextw_next[OF 1] mextw_next[OF 2] by simp_all
  have stack: "MS_Stack ms3 = (new2 @ new1) @ MS_Stack ms1" using s1 s2 by simp
  have dist: "distinct (new2 @ new1)"
    using d1 d2 n1 n2 by (fastforce simp: disjoint_iff)
  have new: "\<forall>b \<in> set (new2 @ new1). MM_Next (MS_Mem ms1) \<le> b \<and> b < MM_Next (MS_Mem ms3)
                \<and> fmlookup (MM_Blocks (MS_Mem ms3)) b \<noteq> None"
  proof
    fix b assume "b \<in> set (new2 @ new1)"
    then consider "b \<in> set new2" | "b \<in> set new1" by auto
    then show "MM_Next (MS_Mem ms1) \<le> b \<and> b < MM_Next (MS_Mem ms3)
                \<and> fmlookup (MM_Blocks (MS_Mem ms3)) b \<noteq> None"
    proof cases
      case 1
      with n2[of b] nx show ?thesis by simp
    next
      case 2
      with n1[of b] nx mextw_live[OF \<open>mextwt t n' ms2 ms3\<close>, of b] show ?thesis by simp
    qed
  qed
  have len: "\<forall>b < MM_Next (MS_Mem ms1).
          map_option length (fmlookup (MM_Blocks (MS_Mem ms3)) b)
          = map_option length (fmlookup (MM_Blocks (MS_Mem ms1)) b)"
    using mextw_length[OF 1] mextw_length[OF 2] nx by simp
  have below: "\<forall>b < min n n'. fmlookup (MM_Blocks (MS_Mem ms3)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    using mextw_below[OF 1] mextw_below[OF 2] by simp
  have tight: "t \<longrightarrow> new_on_stack ms1 ms3"
  proof
    assume t: t
    from mextw_new[OF 1 t] mextw_new[OF 2 t] show "new_on_stack ms1 ms3"
      unfolding new_on_stack_def using s2 by (metis Un_iff set_append)
  qed
  show ?thesis
    unfolding mextwt_def
    using mextw_globals[OF 1] mextw_globals[OF 2] mextw_world[OF 1] mextw_world[OF 2]
      vars_le_trans[OF mextw_vars[OF 1] mextw_vars[OF 2]] nx below len stack dist new
      mextw_wf[OF 1] mextw_wf[OF 2] tight
    by (intro conjI) (simp, simp, simp, simp, blast, blast, blast, blast, blast)
qed

(* Two steps that each write no block below n. *)
lemma mextw_trans':
  assumes "mextwt t n ms1 ms2" and "mextwt t n ms2 ms3"
  shows "mextwt t n ms1 ms3"
  using mextw_trans[OF assms] by simp

(* The strict relation is transitive. *)
lemma mext_trans:
  assumes "mextt t ms1 ms2" and "mextt t ms2 ms3"
  shows "mextt t ms1 ms3"
  using mextw_trans[OF assms] mextw_next[OF assms(1)] by (simp add: min_def)

(* A strict step after a step that wrote nothing below n. *)
lemma mextw_mext:
  assumes "mextwt t n ms1 ms2" and "mextt t ms2 ms3" and "n \<le> MM_Next (MS_Mem ms1)"
  shows "mextwt t n ms1 ms3"
  using mextw_trans[OF assms(1,2)] mextw_next[OF assms(1)] assms(3) by (simp add: min_def)

lemma mextw_keeps:
  assumes "mextwt t n ms ms'" and "F \<subseteq> {..<n}"
  shows "keeps F ms ms'"
  unfolding keeps_def mem_agree_def using mextw_vars[OF assms(1)] mextw_below[OF assms(1)] assms(2) by auto

(* In a well-formed memory the strict relation keeps every live block. *)
lemma mext_mem_le:
  assumes "mextt t ms ms'" and "mem_wf (MS_Mem ms)"
  shows "mem_le (MS_Mem ms) (MS_Mem ms')"
  unfolding mem_le_def
proof (intro allI impI)
  fix b bs assume lk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some bs"
  with assms(2) have "b < MM_Next (MS_Mem ms)" unfolding mem_wf_def by blast
  from mextw_below[OF assms(1) this] lk show "fmlookup (MM_Blocks (MS_Mem ms')) b = Some bs" by simp
qed

(* A change of the stack list of the start state: the grown part is the same. *)
lemma mextw_stack_reset:
  assumes "mextwt t n (ms \<lparr> MS_Stack := [] \<rparr>) ms'"
  shows "mextwt t n ms (ms' \<lparr> MS_Stack := MS_Stack ms' @ MS_Stack ms \<rparr>)"
  using assms unfolding mextwt_def vars_le_def new_on_stack_def by auto


subsection \<open>Declarations\<close>

lemma declare_var_simps [simp]:
  "MS_Mem (declare_var ms x mk k)
     = \<lparr> MM_Blocks = fmupd (MM_Next (MS_Mem ms)) (replicate k MB_Undef) (MM_Blocks (MS_Mem ms)),
         MM_Next = Suc (MM_Next (MS_Mem ms)) \<rparr>"
  "MS_Locals (declare_var ms x mk k) = fmupd x (mk (MM_Next (MS_Mem ms))) (MS_Locals ms)"
  "MS_Stack (declare_var ms x mk k) = MM_Next (MS_Mem ms) # MS_Stack ms"
  "MS_Globals (declare_var ms x mk k) = MS_Globals ms"
  "MS_World (declare_var ms x mk k) = MS_World ms"
  by (simp_all add: declare_var_def mem_alloc_def)

lemma lookup_var_declare:
  "lookup_var (declare_var ms x mk k) y = (if y = x then Some (mk (MM_Next (MS_Mem ms))) else lookup_var ms y)"
  by (simp add: lookup_var_def split: option.splits)

(* Declaring a variable whose name is not visible is a strict extension. *)
lemma mext_declare:
  assumes "lookup_var ms x = None"
  shows "mextt t ms (declare_var ms x mk k)"
  unfolding mextwt_def
proof (intro conjI)
  show "t \<longrightarrow> new_on_stack ms (declare_var ms x mk k)"
    unfolding new_on_stack_def by (auto split: if_splits)
  show "vars_le ms (declare_var ms x mk k)"
    using assms by (auto simp: vars_le_def lookup_var_declare)
  show "\<exists>new. MS_Stack (declare_var ms x mk k) = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem (declare_var ms x mk k))
                \<and> fmlookup (MM_Blocks (MS_Mem (declare_var ms x mk k))) b \<noteq> None)"
    by (rule exI[of _ "[MM_Next (MS_Mem ms)]"]) simp
  show "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem (declare_var ms x mk k))"
    by (auto simp: mem_wf_def less_Suc_eq split: if_splits)
qed simp_all

lemma mextw_declare:
  assumes "lookup_var ms x = None" and "n \<le> MM_Next (MS_Mem ms)"
  shows "mextwt t n ms (declare_var ms x mk k)"
  using mextw_mono[OF mext_declare[OF assms(1)] assms(2)] .

(* The new variable's block. *)
lemma declare_var_block:
  "fmlookup (MM_Blocks (MS_Mem (declare_var ms x mk k))) (MM_Next (MS_Mem ms)) = Some (replicate k MB_Undef)"
  by simp


subsection \<open>Writes\<close>

lemma mem_write_lookup:
  assumes "mem_write m (MP_Addr b off) new = Some m'"
  shows "fmlookup (MM_Blocks m') b' = (if b' = b then map_option (splice off new) (fmlookup (MM_Blocks m) b)
                                       else fmlookup (MM_Blocks m) b')"
  using assms by (auto simp: mem_write_def splice_def split: option.splits if_splits)

lemma mem_write_Some_Addr: "mem_write m p new = Some m' \<Longrightarrow> \<exists>b off. p = MP_Addr b off"
  by (cases p) (auto simp: mem_write_def)

(* A write to a block at or above n. *)
lemma mextw_write:
  assumes w: "mem_write (MS_Mem ms) (MP_Addr b off) new = Some m'" and nb: "n \<le> b"
  shows "mextwt t n ms (ms \<lparr> MS_Mem := m' \<rparr>)"
proof -
  have lk: "\<And>b'. fmlookup (MM_Blocks m') b' = (if b' = b then map_option (splice off new) (fmlookup (MM_Blocks (MS_Mem ms)) b)
                                       else fmlookup (MM_Blocks (MS_Mem ms)) b')"
    using mem_write_lookup[OF w] by simp
  have len: "\<And>b'. map_option length (fmlookup (MM_Blocks m') b') = map_option length (fmlookup (MM_Blocks (MS_Mem ms)) b')"
    using w by (auto simp: mem_write_def split: option.splits if_splits)
  have "new_on_stack ms (ms \<lparr> MS_Mem := m' \<rparr>)"
    unfolding new_on_stack_def using lk by (auto split: if_splits)
  then show ?thesis
    unfolding mextwt_def
    using mem_write_next[OF w] lk nb len mem_wf_write[OF _ w]
    by (auto simp: vars_le_def)
qed

lemma assign_var_Some:
  assumes "assign_var enc ms x v = Some ms'"
  obtains ty b m' where "lookup_var ms x = Some (MVar_Scalar ty b)"
    and "mem_store enc (MS_Mem ms) ty (MP_Addr b 0) v = Some m'" and "ms' = ms \<lparr> MS_Mem := m' \<rparr>"
  using assms unfolding assign_var_def by (auto split: option.splits MVar.splits)

lemma assign_var_I:
  assumes "lookup_var ms x = Some (MVar_Scalar ty b)"
    and "mem_store enc (MS_Mem ms) ty (MP_Addr b 0) v = Some m'"
  shows "assign_var enc ms x v = Some (ms \<lparr> MS_Mem := m' \<rparr>)"
  using assms unfolding assign_var_def by simp

lemma mem_store_write: "mem_store enc m ty p v = Some m' \<Longrightarrow> mem_write m p (encode_val enc v) = Some m'"
  by (auto simp: mem_store_def split: if_splits)

lemma mextw_store:
  assumes "mem_store enc (MS_Mem ms) ty (MP_Addr b off) v = Some m'" and "n \<le> b"
  shows "mextwt t n ms (ms \<lparr> MS_Mem := m' \<rparr>)"
  using mextw_write[OF mem_store_write[OF assms(1)] assms(2)] .

(* A write to one block keeps every other block. *)
lemma keeps_write:
  assumes "mem_write (MS_Mem ms) (MP_Addr b off) new = Some m'" and "b \<notin> F"
  shows "keeps F ms (ms \<lparr> MS_Mem := m' \<rparr>)"
  using mem_write_lookup[OF assms(1)] assms(2)
  by (auto simp: keeps_def mem_agree_def vars_le_def)


subsection \<open>Scopes\<close>

(* Leaving a scope whose body wrote nothing below n (n at most the MM_Next
   at entry): the exit succeeds, frees exactly the blocks the body declared,
   and the state after it is related to the state at entry in the same way,
   with the variables and the stack list of the entry state. *)
lemma mextw_scope_exit:
  assumes body: "mextwt t n (ms \<lparr> MS_Stack := [] \<rparr>) msj" and n: "n \<le> MM_Next (MS_Mem ms)"
  obtains ms' where "scope_exit ms msj = Some ms'" and "mextwt t n ms ms'"
    and "MS_Locals ms' = MS_Locals ms" and "MS_Stack ms' = MS_Stack ms"
    and "MM_Next (MS_Mem ms') = MM_Next (MS_Mem msj)"
    and "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow> fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem msj)) b"
proof -
  obtain new where st: "MS_Stack msj = new" and d: "distinct new"
    and nw: "\<And>b. b \<in> set new \<Longrightarrow> MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem msj)
                \<and> fmlookup (MM_Blocks (MS_Mem msj)) b \<noteq> None"
    using mextw_stack[OF body] by auto
  from mem_free_all_live[OF d, of "MS_Mem msj"] nw obtain m' where
    fr: "mem_free_all (MS_Mem msj) new = Some m'" and nx: "MM_Next m' = MM_Next (MS_Mem msj)"
    and lk: "\<And>b. fmlookup (MM_Blocks m') b = (if b \<in> set new then None else fmlookup (MM_Blocks (MS_Mem msj)) b)"
    by blast
  let ?ms' = "msj \<lparr> MS_Mem := m', MS_Locals := MS_Locals ms, MS_Stack := MS_Stack ms \<rparr>"
  have ex: "scope_exit ms msj = Some ?ms'" using fr st by (simp add: scope_exit_def)
  have old: "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow> fmlookup (MM_Blocks m') b = fmlookup (MM_Blocks (MS_Mem msj)) b"
    using lk nw by fastforce
  have g: "MS_Globals msj = MS_Globals ms" and w: "MS_World msj = MS_World ms"
    using mextw_globals[OF body] mextw_world[OF body] by simp_all
  have wf: "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf m'"
    using mextw_wf[OF body] mem_wf_free_all[OF _ fr] by auto
  have lv: "lookup_var ?ms' = lookup_var ms" by (rule lookup_var_cong) (simp_all add: g)
  note below = mextw_below[OF body, simplified]
  note len = mextw_length[OF body, simplified]
  note nxt = mextw_next[OF body, simplified]
  have "mextwt t n ms ?ms'"
    unfolding mextwt_def
  proof (intro conjI)
    show "t \<longrightarrow> new_on_stack ms ?ms'"
    proof
      assume t
      from mextw_new[OF body this] have nb: "new_on_stack (ms \<lparr> MS_Stack := [] \<rparr>) msj" .
      show "new_on_stack ms ?ms'"
        unfolding new_on_stack_def
      proof (intro allI impI)
        fix b assume l: "fmlookup (MM_Blocks (MS_Mem ?ms')) b \<noteq> None"
          and o: "fmlookup (MM_Blocks (MS_Mem ms)) b = None"
        from l lk[of b] have nn: "b \<notin> set new" and lj: "fmlookup (MM_Blocks (MS_Mem msj)) b \<noteq> None"
          by (auto split: if_splits)
        from nb[unfolded new_on_stack_def, rule_format, OF lj] o have "b \<in> set (MS_Stack msj)" by simp
        with nn st show "b \<in> set (MS_Stack ?ms')" by simp
      qed
    qed
    show "vars_le ms ?ms'" unfolding vars_le_def lv by simp
    show "\<forall>b<n. fmlookup (MM_Blocks (MS_Mem ?ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
    proof (intro allI impI)
      fix b assume b: "b < n"
      with n have "b < MM_Next (MS_Mem ms)" by simp
      from old[OF this] below[OF b] show "fmlookup (MM_Blocks (MS_Mem ?ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
        by simp
    qed
    show "\<forall>b<MM_Next (MS_Mem ms). map_option length (fmlookup (MM_Blocks (MS_Mem ?ms')) b)
            = map_option length (fmlookup (MM_Blocks (MS_Mem ms)) b)"
    proof (intro allI impI)
      fix b assume b: "b < MM_Next (MS_Mem ms)"
      from old[OF b] len[OF b] show "map_option length (fmlookup (MM_Blocks (MS_Mem ?ms')) b)
            = map_option length (fmlookup (MM_Blocks (MS_Mem ms)) b)" by simp
    qed
    show "\<exists>new. MS_Stack ?ms' = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ?ms')
                \<and> fmlookup (MM_Blocks (MS_Mem ?ms')) b \<noteq> None)"
      by (rule exI[of _ "[]"]) simp
    show "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ?ms')" using wf by simp
    show "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ?ms')" using nxt nx by simp
  qed (simp_all add: g w)
  with ex old nx show ?thesis by (intro that[of ?ms']) simp_all
qed


section \<open>Frame lemmas\<close>

subsection \<open>Memory\<close>

lemma mem_read_le: "mem_read m p n = Some bs \<Longrightarrow> mem_le m m' \<Longrightarrow> mem_read m' p n = Some bs"
  unfolding mem_read_def mem_le_def by (auto split: MPtr.splits option.splits if_splits)

lemma mem_load_le: "mem_load enc m ty p = Some v \<Longrightarrow> mem_le m m' \<Longrightarrow> mem_load enc m' ty p = Some v"
  unfolding mem_load_def by (auto split: option.splits dest: mem_read_le)

lemma ptr_add_le: "MiniCMemory.ptr_add m p i = Some p' \<Longrightarrow> mem_le m m' \<Longrightarrow> MiniCMemory.ptr_add m' p i = Some p'"
  unfolding MiniCMemory.ptr_add_def mem_le_def by (auto split: MPtr.splits option.splits if_splits)

lemma ptr_range_ok_le: "ptr_range_ok m p n \<Longrightarrow> mem_le m m' \<Longrightarrow> ptr_range_ok m' p n"
  unfolding ptr_range_ok_def mem_le_def by (auto split: MPtr.splits option.splits)

lemma mem_read_agree:
  "mem_agree F m m' \<Longrightarrow> b \<in> F \<Longrightarrow> mem_read m' (MP_Addr b off) n = mem_read m (MP_Addr b off) n"
  unfolding mem_read_def mem_agree_def by simp

lemma mem_load_agree:
  "mem_agree F m m' \<Longrightarrow> b \<in> F \<Longrightarrow> mem_load enc m' ty (MP_Addr b off) = mem_load enc m ty (MP_Addr b off)"
  unfolding mem_load_def by (simp add: mem_read_agree)

lemma ptr_add_agree:
  "mem_agree F m m' \<Longrightarrow> b \<in> F \<Longrightarrow> MiniCMemory.ptr_add m' (MP_Addr b off) i = MiniCMemory.ptr_add m (MP_Addr b off) i"
  unfolding MiniCMemory.ptr_add_def mem_agree_def by simp

lemma mem_read_live: "mem_read m (MP_Addr b off) n = Some bs \<Longrightarrow> b \<in> live_blocks m"
  unfolding mem_read_def live_blocks_def by (auto split: option.splits)


subsection \<open>Expressions\<close>

(* An expression that evaluates keeps its value when the visible variables
   keep their bindings and every live block keeps its bytes. *)
lemma eval_expr_le:
  assumes v: "vars_le ms ms'" and m: "mem_le (MS_Mem ms) (MS_Mem ms')"
  shows "eval_expr enc ms e = Some r \<Longrightarrow> eval_expr enc ms' e = Some r"
proof (induction e arbitrary: r)
  case (ME_Var x)
  then obtain ty b where lk: "lookup_var ms x = Some (MVar_Scalar ty b)"
    and ld: "mem_load enc (MS_Mem ms) ty (MP_Addr b 0) = Some r"
    by (auto split: option.splits MVar.splits)
  from v lk have "lookup_var ms' x = Some (MVar_Scalar ty b)" unfolding vars_le_def by blast
  with mem_load_le[OF ld m] show ?case by simp
next
  case (ME_AddrOf x)
  then obtain mv where lk: "lookup_var ms x = Some mv" and r: "r = MV_Ptr (MP_Addr (var_block mv) 0)"
    by (auto split: option.splits)
  from v lk have "lookup_var ms' x = Some mv" unfolding vars_le_def by blast
  with r show ?case by simp
next
  case (ME_Load ty e)
  then obtain p where e: "eval_expr enc ms e = Some (MV_Ptr p)"
    and ld: "mem_load enc (MS_Mem ms) ty p = Some r"
    by (auto split: option.splits MVal.splits)
  from ME_Load.IH[OF e] mem_load_le[OF ld m] show ?case by simp
next
  case (ME_Unop op e)
  then obtain a where e: "eval_expr enc ms e = Some a" and r: "eval_unop op a = Some r"
    by (auto split: option.splits)
  from ME_Unop.IH[OF e] r show ?case by simp
next
  case (ME_Binop op e1 e2)
  then obtain a b where e1: "eval_expr enc ms e1 = Some a" and e2: "eval_expr enc ms e2 = Some b"
    and r: "eval_binop op a b = Some r"
    by (auto split: option.splits)
  from ME_Binop.IH(1)[OF e1] ME_Binop.IH(2)[OF e2] r show ?case by simp
next
  case (ME_Cast ty e)
  then obtain a where e: "eval_expr enc ms e = Some a" and r: "eval_cast ty a = Some r"
    by (auto split: option.splits)
  from ME_Cast.IH[OF e] r show ?case by simp
next
  case (ME_PtrAdd e1 e2)
  then obtain p s b i p' where e1: "eval_expr enc ms e1 = Some (MV_Ptr p)"
    and e2: "eval_expr enc ms e2 = Some (MV_Int s b i)"
    and pa: "MiniCMemory.ptr_add (MS_Mem ms) p i = Some p'" and r: "r = MV_Ptr p'"
    by (auto split: option.splits MVal.splits)
  from ME_PtrAdd.IH(1)[OF e1] ME_PtrAdd.IH(2)[OF e2] ptr_add_le[OF pa m] r show ?case by simp
qed simp_all

lemma eval_exprs_le:
  assumes "vars_le ms ms'" and "mem_le (MS_Mem ms) (MS_Mem ms')"
  shows "eval_exprs enc ms es = Some rs \<Longrightarrow> eval_exprs enc ms' es = Some rs"
proof (induction es arbitrary: rs)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  then obtain r rs' where e: "eval_expr enc ms e = Some r" and es: "eval_exprs enc ms es = Some rs'"
    and rs: "rs = r # rs'"
    by (auto split: option.splits)
  from eval_expr_le[OF assms e] Cons.IH[OF es] rs show ?case by simp
qed

lemma eval_int_le:
  assumes "vars_le ms ms'" and "mem_le (MS_Mem ms) (MS_Mem ms')"
  shows "eval_int enc ms e = Some i \<Longrightarrow> eval_int enc ms' e = Some i"
  unfolding eval_int_def using eval_expr_le[OF assms, of enc e]
  by (auto split: option.splits MVal.splits)

lemma eval_size_le:
  assumes "vars_le ms ms'" and "mem_le (MS_Mem ms) (MS_Mem ms')"
  shows "eval_size enc ms e = Some n \<Longrightarrow> eval_size enc ms' e = Some n"
  unfolding eval_size_def using eval_int_le[OF assms, of enc e]
  by (auto split: option.splits if_splits)

lemma eval_ptr_le:
  assumes "vars_le ms ms'" and "mem_le (MS_Mem ms) (MS_Mem ms')"
  shows "eval_ptr enc ms e = Some p \<Longrightarrow> eval_ptr enc ms' e = Some p"
  unfolding eval_ptr_def using eval_expr_le[OF assms, of enc e]
  by (auto split: option.splits MVal.splits)

(* The same, for a strict extension of a state with a well-formed memory. *)
lemma eval_expr_mext:
  assumes "mextt t ms ms'" and "mem_wf (MS_Mem ms)" and "eval_expr enc ms e = Some r"
  shows "eval_expr enc ms' e = Some r"
  using eval_expr_le[OF mextw_vars[OF assms(1)] mext_mem_le[OF assms(1,2)] assms(3)] .

lemma eval_exprs_mext:
  assumes "mextt t ms ms'" and "mem_wf (MS_Mem ms)" and "eval_exprs enc ms es = Some rs"
  shows "eval_exprs enc ms' es = Some rs"
  using eval_exprs_le[OF mextw_vars[OF assms(1)] mext_mem_le[OF assms(1,2)] assms(3)] .

lemma eval_size_mext:
  assumes "mextt t ms ms'" and "mem_wf (MS_Mem ms)" and "eval_size enc ms e = Some n"
  shows "eval_size enc ms' e = Some n"
  using eval_size_le[OF mextw_vars[OF assms(1)] mext_mem_le[OF assms(1,2)] assms(3)] .

lemma eval_ptr_mext:
  assumes "mextt t ms ms'" and "mem_wf (MS_Mem ms)" and "eval_ptr enc ms e = Some p"
  shows "eval_ptr enc ms' e = Some p"
  using eval_ptr_le[OF mextw_vars[OF assms(1)] mext_mem_le[OF assms(1,2)] assms(3)] .

lemma mem_read_mext:
  assumes "mextt t ms ms'" and "mem_wf (MS_Mem ms)" and "mem_read (MS_Mem ms) p n = Some bs"
  shows "mem_read (MS_Mem ms') p n = Some bs"
  using mem_read_le[OF assms(3) mext_mem_le[OF assms(1,2)]] .

lemma mem_load_mext:
  assumes "mextt t ms ms'" and "mem_wf (MS_Mem ms)" and "mem_load enc (MS_Mem ms) ty p = Some v"
  shows "mem_load enc (MS_Mem ms') ty p = Some v"
  using mem_load_le[OF assms(3) mext_mem_le[OF assms(1,2)]] .


subsection \<open>Expression forms under keeps\<close>

(* The stability of a result is proved form by form: a variable read, an
   address, a load and a pointer addition evaluate to the same thing in a
   state that keeps the blocks they read. *)
lemma eval_Var_keeps:
  assumes "keeps F ms ms'" and "lookup_var ms x = Some (MVar_Scalar ty b)" and "b \<in> F"
  shows "eval_expr enc ms' (ME_Var x) = eval_expr enc ms (ME_Var x)"
  using keeps_vars[OF assms(1,2)] assms(2) mem_load_agree[OF keeps_agree[OF assms(1)] assms(3)] by simp

lemma eval_AddrOf_keeps:
  assumes "keeps F ms ms'" and "lookup_var ms x = Some mv"
  shows "eval_expr enc ms' (ME_AddrOf x) = eval_expr enc ms (ME_AddrOf x)"
  using keeps_vars[OF assms(1,2)] assms(2) by simp

lemma eval_Load_keeps:
  assumes "keeps F ms ms'" and "eval_expr enc ms' p = eval_expr enc ms p"
    and "eval_expr enc ms p = Some (MV_Ptr (MP_Addr b off))" and "b \<in> F"
  shows "eval_expr enc ms' (ME_Load ty p) = eval_expr enc ms (ME_Load ty p)"
  using assms(2,3) mem_load_agree[OF keeps_agree[OF assms(1)] assms(4)] by simp

lemma eval_PtrAdd_keeps:
  assumes "keeps F ms ms'" and "eval_expr enc ms' p = eval_expr enc ms p"
    and "eval_expr enc ms' i = eval_expr enc ms i"
    and "eval_expr enc ms p = Some (MV_Ptr (MP_Addr b off))" and "b \<in> F"
  shows "eval_expr enc ms' (ME_PtrAdd p i) = eval_expr enc ms (ME_PtrAdd p i)"
  using assms(2,3,4) ptr_add_agree[OF keeps_agree[OF assms(1)] assms(5)]
  by (simp split: option.splits MVal.splits)

end
