theory CoreInterpLemmas
  imports CoreInterp
begin

(* ========================================================================== *)
(* Lemmas about tdiv, tmod *)
(* ========================================================================== *)

(* The quotient and the remainder of finite integers. *)
lemma tdiv_abs: "\<bar>tdiv i1 i2\<bar> = \<bar>i1\<bar> div \<bar>i2\<bar>"
  by (cases "i1 = 0"; cases "i2 = 0") (simp_all add: abs_mult abs_sgn_eq pos_imp_zdiv_nonneg_iff)

lemma tdiv_abs_le: "\<bar>tdiv i1 i2\<bar> \<le> \<bar>i1\<bar>"
  unfolding tdiv_abs by (cases "i2 = 0") (simp_all add: zdiv_mono2[of "\<bar>i1\<bar>" 1 "\<bar>i2\<bar>", simplified])

(* In a signed type with minimum -M, the quotient fits except in one case. *)
lemma tdiv_fits_signed:
  assumes "- M \<le> i1" "i1 < M" "- M \<le> i2" "i2 < M" "i2 \<noteq> 0"
  shows "(- M \<le> tdiv i1 i2 \<and> tdiv i1 i2 < M) \<longleftrightarrow> \<not> (i1 = - M \<and> i2 = - 1)"
proof (cases "i1 = - M")
  case False
  then have "\<bar>i1\<bar> < M" using assms by simp
  then have "\<bar>tdiv i1 i2\<bar> < M" using tdiv_abs_le[of i1 i2] by simp
  then show ?thesis using False by auto
next
  case True
  have M: "0 < M" using assms by simp
  show ?thesis
  proof (cases "i2 = - 1")
    case True
    then show ?thesis using \<open>i1 = - M\<close> M by simp
  next
    case False
    show ?thesis
    proof (cases "i2 = 1")
      case True
      then show ?thesis using \<open>i1 = - M\<close> M by simp
    next
      case n1: False
      have "2 \<le> \<bar>i2\<bar>" using False n1 assms(5) by simp
      then have "\<bar>i1\<bar> div \<bar>i2\<bar> \<le> \<bar>i1\<bar> div 2" by (intro zdiv_mono2) simp_all
      also have "\<dots> < M" using True M by simp
      finally have "\<bar>tdiv i1 i2\<bar> < M" unfolding tdiv_abs .
      then show ?thesis using False by auto
    qed
  qed
qed

(* For operands that fit a finite integer type, and a non-zero divisor, the
   quotient fits too, except when the most negative value of a signed type
   is divided by -1. *)
lemma tdiv_fits_iff:
  assumes "int_fits s b i1" "int_fits s b i2" "i2 \<noteq> 0"
  shows "int_fits s b (tdiv i1 i2) \<longleftrightarrow> \<not> (s = Signed \<and> i1 = fst (int_range s b) \<and> i2 = - 1)"
proof (cases s)
  case Signed
  show ?thesis
    using assms tdiv_fits_signed[of "- fst (int_range s b)" i1 i2] unfolding Signed
    by (cases b; simp del: tdiv.simps; arith)
next
  case Unsigned
  have nn: "0 \<le> i1" "0 < i2" using assms unfolding Unsigned by (cases b; simp)+
  have "tdiv i1 i2 = i1 div i2" using nn by (simp add: sgn_if)
  moreover have "0 \<le> i1 div i2" "i1 div i2 \<le> i1"
    using nn by (simp_all add: pos_imp_zdiv_nonneg_iff zdiv_mono2[of i1 1 i2, simplified])
  ultimately show ?thesis using assms(1) unfolding Unsigned by (cases b) (simp_all del: tdiv.simps)
qed

(* The remainder always fits. *)
lemma tmod_fits:
  assumes "int_fits s b i1" "int_fits s b i2" "i2 \<noteq> 0"
  shows "int_fits s b (tmod i1 i2)"
proof -
  have "\<bar>tmod i1 i2\<bar> < \<bar>i2\<bar>" using assms(3) by (simp add: abs_mult abs_sgn_eq)
  moreover have "0 \<le> i1 \<Longrightarrow> 0 \<le> tmod i1 i2" using assms(3) by (simp add: sgn_if)
  ultimately show ?thesis using assms(1,2) by (cases s; cases b) (auto simp del: tmod.simps)
qed


(* ========================================================================== *)
(* eval_binop of CoreBinop_Modulo on finite ints *)
(* ========================================================================== *)

(* In finite integers, CoreBinop_Modulo i1 i2 is an error if i2 = 0, or if
   i1 = INT_MIN and i2 = -1; otherwise it equals i1 % i2 (as computed by tmod). *)
lemma eval_binop_Modulo_finite:
  assumes "int_fits s b i1" "int_fits s b i2"
  shows "eval_binop CoreBinop_Modulo (CV_FiniteInt s b i1) (CV_FiniteInt s b i2) =
          (if i2 = 0 \<or> (s = Signed \<and> i1 = fst (int_range s b) \<and> i2 = - 1) then Inl RuntimeError
           else Inr (CV_FiniteInt s b (tmod i1 i2)))"
proof (cases "i2 = 0")
  case True
  then show ?thesis by simp
next
  case False
  show ?thesis
    using tdiv_fits_iff[OF assms False] tmod_fits[OF assms False] False
    by (simp add: Let_def del: tdiv.simps tmod.simps int_fits.simps)
qed


(* ========================================================================== *)
(* Lemmas about value_position and value_position_list *)
(* ========================================================================== *)

lemma value_position_Inl [simp]: "value_position state (Inl err) = Inl err"
  by (simp add: value_position_def)

lemma value_position_list_Inl [simp]: "value_position_list state (Inl err) = Inl err"
  by (simp add: value_position_list_def)

(* The check does nothing in ghost code. *)
lemma value_position_Ghost [simp]:
  "IS_Ghost state = Ghost \<Longrightarrow> value_position state r = r"
  by (simp add: value_position_def split: sum.splits)

lemma value_position_list_Ghost [simp]:
  "IS_Ghost state = Ghost \<Longrightarrow> value_position_list state r = r"
  by (simp add: value_position_list_def split: sum.splits)

(* A result that passes the check is the result that went in, and (in executable
   code) it is not allocated. *)
lemma value_position_Inr_iff:
  "value_position state r = Inr v
   \<longleftrightarrow> r = Inr v \<and> (IS_Ghost state = NotGhost \<longrightarrow> \<not> is_allocated (IS_ExternAlloc state) v)"
  by (auto simp: value_position_def split: sum.splits)

lemma value_position_list_Inr_iff:
  "value_position_list state r = Inr vs
   \<longleftrightarrow> r = Inr vs \<and> (IS_Ghost state = NotGhost
                      \<longrightarrow> (\<forall>v \<in> set vs. \<not> is_allocated (IS_ExternAlloc state) v))"
  by (auto simp: value_position_list_def list_ex_iff split: sum.splits)

lemma value_position_InrD: "value_position state r = Inr v \<Longrightarrow> r = Inr v"
  by (simp add: value_position_Inr_iff)

lemma value_position_list_InrD: "value_position_list state r = Inr vs \<Longrightarrow> r = Inr vs"
  by (simp add: value_position_list_Inr_iff)

(* The check either passes its argument through, or replaces a successful result
   by RuntimeError: that is the only error it adds. *)
lemma value_position_cases:
  obtains (same) "value_position state r = r"
  | (error) v where "r = Inr v" and "value_position state r = Inl RuntimeError"
proof (cases r)
  case (Inl err)
  then show ?thesis using same by simp
next
  case (Inr v)
  show ?thesis
  proof (cases "IS_Ghost state = NotGhost \<and> is_allocated (IS_ExternAlloc state) v")
    case True
    with Inr show ?thesis using error by (simp add: value_position_def)
  next
    case False
    with Inr show ?thesis using same by (simp add: value_position_def)
  qed
qed

lemma value_position_list_cases:
  obtains (same) "value_position_list state r = r"
  | (error) vs where "r = Inr vs" and "value_position_list state r = Inl RuntimeError"
proof (cases r)
  case (Inl err)
  then show ?thesis using same by simp
next
  case (Inr vs)
  show ?thesis
  proof (cases "IS_Ghost state = NotGhost \<and> list_ex (is_allocated (IS_ExternAlloc state)) vs")
    case True
    with Inr show ?thesis using error by (simp add: value_position_list_def)
  next
    case False
    with Inr show ?thesis using same by (simp add: value_position_list_def)
  qed
qed

lemma value_position_Inl_iff:
  "value_position state r = Inl err
   \<longleftrightarrow> r = Inl err \<or> (err = RuntimeError \<and> (\<exists>v. r = Inr v \<and> IS_Ghost state = NotGhost
                                               \<and> is_allocated (IS_ExternAlloc state) v))"
  by (auto simp: value_position_def split: sum.splits)

lemma value_position_list_Inl_iff:
  "value_position_list state r = Inl err
   \<longleftrightarrow> r = Inl err \<or> (err = RuntimeError \<and> (\<exists>vs. r = Inr vs \<and> IS_Ghost state = NotGhost
                            \<and> (\<exists>v \<in> set vs. is_allocated (IS_ExternAlloc state) v)))"
  by (auto simp: value_position_list_def list_ex_iff split: sum.splits)

(* In particular the check neither adds nor hides a TypeError or an
   InsufficientFuel. *)
lemma value_position_eq_InsufficientFuel [simp]:
  "value_position state r = Inl InsufficientFuel \<longleftrightarrow> r = Inl InsufficientFuel"
  by (auto simp: value_position_Inl_iff)

lemma value_position_eq_TypeError [simp]:
  "value_position state r = Inl TypeError \<longleftrightarrow> r = Inl TypeError"
  by (auto simp: value_position_Inl_iff)

lemma value_position_list_eq_InsufficientFuel [simp]:
  "value_position_list state r = Inl InsufficientFuel \<longleftrightarrow> r = Inl InsufficientFuel"
  by (auto simp: value_position_list_Inl_iff)

lemma value_position_list_eq_TypeError [simp]:
  "value_position_list state r = Inl TypeError \<longleftrightarrow> r = Inl TypeError"
  by (auto simp: value_position_list_Inl_iff)

(* A value that is checked is the result of the check or is replaced by
   RuntimeError. *)
lemma value_position_Inr_cases:
  obtains (ok) "value_position state (Inr v) = Inr v"
  | (error) "value_position state (Inr v) = Inl RuntimeError"
  by (rule value_position_cases[of state "Inr v"]) auto

lemma value_position_list_Inr_cases:
  obtains (ok) "value_position_list state (Inr vs) = Inr vs"
  | (error) "value_position_list state (Inr vs) = Inl RuntimeError"
  by (rule value_position_list_cases[of state "Inr vs"]) auto

(* The check only looks at the mode and the allocation oracle of the state. *)
lemma value_position_cong_state:
  assumes "IS_Ghost state' = IS_Ghost state" and "IS_ExternAlloc state' = IS_ExternAlloc state"
  shows "value_position state' r = value_position state r"
  using assms by (cases r) (simp_all add: value_position_def)

lemma value_position_list_cong_state:
  assumes "IS_Ghost state' = IS_Ghost state" and "IS_ExternAlloc state' = IS_ExternAlloc state"
  shows "value_position_list state' r = value_position_list state r"
  using assms by (cases r) (simp_all add: value_position_list_def)

(* So the check is the same after a change to any other part of the state, and
   in particular in a state with a new local variable. *)
lemma value_position_update_irrelevant [simp]:
  "value_position (state \<lparr> IS_Globals := gl \<rparr>) = value_position state"
  "value_position (state \<lparr> IS_Locals := lo \<rparr>) = value_position state"
  "value_position (state \<lparr> IS_Refs := rf \<rparr>) = value_position state"
  "value_position (state \<lparr> IS_Store := sto \<rparr>) = value_position state"
  "value_position (state \<lparr> IS_Owned := ow \<rparr>) = value_position state"
  "value_position (state \<lparr> IS_ConstLocals := cl \<rparr>) = value_position state"
  "value_position (state \<lparr> IS_TyArgs := ta \<rparr>) = value_position state"
  "value_position (state \<lparr> IS_Functions := fs \<rparr>) = value_position state"
  "value_position (state \<lparr> IS_World := w \<rparr>) = value_position state"
  by (rule ext, rule value_position_cong_state; simp)+

lemma value_position_list_update_irrelevant [simp]:
  "value_position_list (state \<lparr> IS_Globals := gl \<rparr>) = value_position_list state"
  "value_position_list (state \<lparr> IS_Locals := lo \<rparr>) = value_position_list state"
  "value_position_list (state \<lparr> IS_Refs := rf \<rparr>) = value_position_list state"
  "value_position_list (state \<lparr> IS_Store := sto \<rparr>) = value_position_list state"
  "value_position_list (state \<lparr> IS_Owned := ow \<rparr>) = value_position_list state"
  "value_position_list (state \<lparr> IS_ConstLocals := cl \<rparr>) = value_position_list state"
  "value_position_list (state \<lparr> IS_TyArgs := ta \<rparr>) = value_position_list state"
  "value_position_list (state \<lparr> IS_Functions := fs \<rparr>) = value_position_list state"
  "value_position_list (state \<lparr> IS_World := w \<rparr>) = value_position_list state"
  by (rule ext, rule value_position_list_cong_state; simp)+

lemma value_position_bind_const_local [simp]:
  "value_position (bind_const_local varName val state) = value_position state"
  by (rule ext, rule value_position_cong_state; simp add: Let_def)

lemma value_position_bind_mutable_local [simp]:
  "value_position (bind_mutable_local varName val state) = value_position state"
  by (rule ext, rule value_position_cong_state; simp add: Let_def)

lemma value_position_bind_var_local [simp]:
  "value_position (bind_var_local mode varName val state) = value_position state"
  by (rule ext, rule value_position_cong_state; simp add: Let_def)

(* bind_var_local is bind_mutable_local, followed in NotGhost mode by making
   the new cell an owner. *)
lemma bind_var_local_eq:
  "bind_var_local mode varName val state
     = (bind_mutable_local varName val state)
         \<lparr> IS_Owned := (if mode = NotGhost
                        then finsert (length (IS_Store state)) (IS_Owned state)
                        else IS_Owned state) \<rparr>"
  by (simp add: Let_def)

lemma bind_var_local_Ghost [simp]:
  "bind_var_local Ghost varName val state = bind_mutable_local varName val state"
  by simp

(* A scalar is never allocated, so it passes the check. *)
lemma value_position_Bool [simp]: "value_position state (Inr (CV_Bool b)) = Inr (CV_Bool b)"
  by (simp add: value_position_def)

lemma value_position_list_Nil [simp]: "value_position_list state (Inr []) = Inr []"
  by (simp add: value_position_list_def)


(* ========================================================================== *)
(* Lemmas about decreases-terms *)
(* ========================================================================== *)

(* A successful decreases check: there is no term, or the term has a value
   that passed decreases_value_error and is below the entry of fnName. *)
lemma call_decreases_InrD:
  assumes "call_decreases ev fnName decr st = Inr m"
  shows "(decr = None \<and> m = None)
       \<or> (\<exists>tm v. decr = Some tm \<and> m = Some v
              \<and> fmlookup (IS_Decreases st) fnName \<noteq> Some DE_Bottom
              \<and> ev (st \<lparr> IS_Ghost := Ghost,
                           IS_Decreases := fmupd fnName DE_Bottom (IS_Decreases st) \<rparr>) tm
                  = Inr v
              \<and> decreases_value_error v = None
              \<and> decreases_error (fmlookup (IS_Decreases st) fnName) (Some v) = None)"
  using assms
  by (cases decr) (auto simp: call_decreases_def split: if_splits sum.splits option.splits)

(* A failed decreases check is a RuntimeError, or the error of the term or of
   its value. *)
lemma call_decreases_InlD:
  assumes "call_decreases ev fnName decr st = Inl err"
  shows "err = RuntimeError
       \<or> (\<exists>tm. decr = Some tm
              \<and> (ev (st \<lparr> IS_Ghost := Ghost,
                           IS_Decreases := fmupd fnName DE_Bottom (IS_Decreases st) \<rparr>) tm
                    = Inl err
                  \<or> (\<exists>v. ev (st \<lparr> IS_Ghost := Ghost,
                                 IS_Decreases := fmupd fnName DE_Bottom (IS_Decreases st) \<rparr>) tm
                          = Inr v
                        \<and> decreases_value_error v = Some err)))"
proof (cases decr)
  case None
  with assms show ?thesis by simp
next
  case (Some tm)
  show ?thesis
  proof (cases "fmlookup (IS_Decreases st) fnName = Some DE_Bottom")
    case True
    with assms Some show ?thesis by (simp add: call_decreases_def)
  next
    case False
    let ?st' = "st \<lparr> IS_Ghost := Ghost,
                       IS_Decreases := fmupd fnName DE_Bottom (IS_Decreases st) \<rparr>"
    show ?thesis
    proof (cases "eval_decreases (ev ?st') decr")
      case (Inl e)
      with assms Some False have "e = err" by (simp add: call_decreases_def)
      with eval_decreases_Inl[OF Inl] Some show ?thesis by auto
    next
      case (Inr m)
      with assms Some False have "err = RuntimeError"
        by (auto simp: call_decreases_def split: option.splits dest: decreases_error_SomeD)
      then show ?thesis by simp
    qed
  qed
qed

(* Binding the arguments of a call and setting the decreases-entry commute:
   process_one_arg does not look at the entries. *)
lemma process_one_arg_update_decreases_entry:
  "process_one_arg a (Inr (update_decreases_entry fnName m st))
     = map_sum id (update_decreases_entry fnName m) (process_one_arg a (Inr st))"
proof (cases m)
  case None
  show ?thesis unfolding None by (cases "process_one_arg a (Inr st)") simp_all
next
  case (Some v)
  show ?thesis
    unfolding Some
    by (cases "(a, (Inr st :: InterpError + _))" rule: process_one_arg.cases)
       (simp_all add: Let_def)
qed

lemma fold_process_one_arg_update_decreases_entry:
  "fold process_one_arg args (Inr (update_decreases_entry fnName m st))
     = map_sum id (update_decreases_entry fnName m) (fold process_one_arg args (Inr st))"
proof (induction args arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons a args)
  show ?case
  proof (cases "process_one_arg a (Inr st)")
    case (Inl err)
    then show ?thesis
      by (simp add: process_one_arg_update_decreases_entry fold_process_one_arg_error)
  next
    case (Inr st')
    then show ?thesis
      by (simp add: process_one_arg_update_decreases_entry Cons.IH)
  qed
qed



(* ========================================================================== *)
(* Lemmas about call_args_alias *)
(* ========================================================================== *)

(* The check only ever fails with InsufficientFuel or RuntimeError (type
   soundness). *)
lemma call_args_alias_Some_sound:
  "call_args_alias args lvs = Some err \<Longrightarrow> err = InsufficientFuel \<or> err = RuntimeError"
  unfolding call_args_alias_def by (auto split: if_splits)

lemma call_args_alias_not_fuelD:
  "call_args_alias args lvs \<noteq> Some InsufficientFuel \<Longrightarrow> r \<in> set lvs \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
  unfolding call_args_alias_def by (auto simp: list_ex_iff)

lemma call_args_alias_NoneD:
  assumes "call_args_alias args lvs = None"
  shows "\<And>r. r \<in> set lvs \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
    and "\<not> args_alias args lvs"
  using assms unfolding call_args_alias_def by (auto simp: list_ex_iff split: if_splits)

lemma call_args_alias_NoneI:
  assumes "\<And>r. r \<in> set lvs \<Longrightarrow> r \<noteq> Inl InsufficientFuel"
    and "\<not> args_alias args lvs"
  shows "call_args_alias args lvs = None"
  using assms unfolding call_args_alias_def by (auto simp: list_ex_iff)

(* Selecting arguments (and their lvalues) can only remove aliasing pairs:
   the erased call of EraseGhostSimulation has a subset of the pairs of the
   full call, and the compiled call of MatchCompilePassSimCall the same pairs.
   The lvalues of the selected arguments need not be equal to the originals,
   only alias no more than they do (the erased state has other addresses). *)
lemma args_alias_sublist_rel:
  assumes sel_lt: "\<And>k. k < length sel \<Longrightarrow> sel ! k < length args"
    and dist: "distinct sel"
    and len1: "length args' = length sel"
    and flags: "\<And>k. k < length sel \<Longrightarrow> fst (snd (args' ! k)) = fst (snd (args ! (sel ! k)))"
    and rel: "\<And>k k'. k < length sel \<Longrightarrow> k' < length sel \<Longrightarrow> res_alias (lvs' ! k) (lvs' ! k')
               \<Longrightarrow> res_alias (lvs ! (sel ! k)) (lvs ! (sel ! k'))"
    and no: "\<not> args_alias args lvs"
  shows "\<not> args_alias args' lvs'"
proof
  assume "args_alias args' lvs'"
  then obtain i j where ij: "i < length args'" "j < length args'" and pa: "pair_alias args' lvs' i j"
    unfolding args_alias_iff by blast
  from pa have ne: "i \<noteq> j" and ref: "fst (snd (args' ! i)) = Ref \<or> fst (snd (args' ! j)) = Ref"
    and ra: "res_alias (lvs' ! i) (lvs' ! j)"
    unfolding pair_alias_def by simp_all
  have ne': "sel ! i \<noteq> sel ! j" using dist ne ij len1 by (simp add: distinct_conv_nth)
  have "pair_alias args lvs (sel ! i) (sel ! j)"
    unfolding pair_alias_def using ne' ref flags[of i] flags[of j] rel[OF _ _ ra] ij len1 by simp
  hence "args_alias args lvs" unfolding args_alias_iff using sel_lt[of i] sel_lt[of j] ij len1 by auto
  with no show False ..
qed

lemma call_args_alias_None_rel:
  assumes none: "call_args_alias args lvs = None"
    and sel_lt: "\<And>k. k < length sel \<Longrightarrow> sel ! k < length args"
    and dist: "distinct sel"
    and len1: "length args' = length sel" and len2: "length lvs' = length sel"
    and flags: "\<And>k. k < length sel \<Longrightarrow> fst (snd (args' ! k)) = fst (snd (args ! (sel ! k)))"
    and nf: "\<And>k. k < length sel \<Longrightarrow> lvs' ! k \<noteq> Inl InsufficientFuel"
    and rel: "\<And>k k'. k < length sel \<Longrightarrow> k' < length sel \<Longrightarrow> res_alias (lvs' ! k) (lvs' ! k')
               \<Longrightarrow> res_alias (lvs ! (sel ! k)) (lvs ! (sel ! k'))"
  shows "call_args_alias args' lvs' = None"
proof (rule call_args_alias_NoneI)
  fix r assume "r \<in> set lvs'"
  then obtain k where "k < length lvs'" "r = lvs' ! k" by (auto simp: in_set_conv_nth)
  thus "r \<noteq> Inl InsufficientFuel" using nf len2 by simp
next
  show "\<not> args_alias args' lvs'"
    by (rule args_alias_sublist_rel[OF sel_lt dist len1 flags rel call_args_alias_NoneD(2)[OF none]])
qed

(* The same, for a call with the same parameters and transformed arguments. *)
lemma call_args_alias_None_map:
  assumes none: "call_args_alias args lvs = None"
    and len2: "length lvs' = length args"
    and nf: "\<And>k. k < length args \<Longrightarrow> lvs' ! k \<noteq> Inl InsufficientFuel"
    and rel: "\<And>k k'. k < length args \<Longrightarrow> k' < length args \<Longrightarrow> res_alias (lvs' ! k) (lvs' ! k')
               \<Longrightarrow> res_alias (lvs ! k) (lvs ! k')"
  shows "call_args_alias args lvs' = None"
proof (rule call_args_alias_None_rel[where sel = "[0..<length args]", OF none])
  fix k assume "k < length [0..<length args]"
  thus "[0..<length args] ! k < length args" by simp
next
  show "distinct [0..<length args]" by simp
  show "length args = length [0..<length args]" by simp
  show "length lvs' = length [0..<length args]" using len2 by simp
next
  fix k assume "k < length [0..<length args]"
  thus "fst (snd (args ! k)) = fst (snd (args ! ([0..<length args] ! k)))" by simp
next
  fix k assume "k < length [0..<length args]"
  thus "lvs' ! k \<noteq> Inl InsufficientFuel" using nf by simp
next
  fix k k' assume "k < length [0..<length args]" "k' < length [0..<length args]"
    and "res_alias (lvs' ! k) (lvs' ! k')"
  thus "res_alias (lvs ! ([0..<length args] ! k)) (lvs ! ([0..<length args] ! k'))"
    using rel by simp
qed


(* ========================================================================== *)
(* Lemmas about leave_scope and overwrite_error (the leak rules) *)
(* ========================================================================== *)

(* Leaving a scope either succeeds, with the state of restore_scope, or is a
   RuntimeError. *)
lemma leave_scope_Inr_iff:
  "leave_scope old new = Inr s \<longleftrightarrow> \<not> scope_leaks old new \<and> s = restore_scope old new"
  by (auto simp: leave_scope_def)

lemma leave_scope_InrD:
  "leave_scope old new = Inr s \<Longrightarrow> s = restore_scope old new"
  by (simp add: leave_scope_Inr_iff)

lemma leave_scope_Inl_iff:
  "leave_scope old new = Inl err \<longleftrightarrow> scope_leaks old new \<and> err = RuntimeError"
  by (auto simp: leave_scope_def)

lemma leave_scope_cases:
  obtains (no_leak) "\<not> scope_leaks old new" "leave_scope old new = Inr (restore_scope old new)"
  | (leak) "scope_leaks old new" "leave_scope old new = Inl RuntimeError"
  by (cases "scope_leaks old new") (simp_all add: leave_scope_def)

lemma leave_scope_no_leak:
  "\<not> scope_leaks old new \<Longrightarrow> leave_scope old new = Inr (restore_scope old new)"
  by (simp add: leave_scope_def)

lemma leave_scope_eq_InsufficientFuel [simp]:
  "leave_scope old new \<noteq> Inl InsufficientFuel"
  by (simp add: leave_scope_def)

lemma leave_scope_eq_TypeError [simp]:
  "leave_scope old new \<noteq> Inl TypeError"
  by (simp add: leave_scope_def)

(* The form in which the interpreter uses leave_scope: a run that goes on
   after the exit succeeded has left the scope without a leak, and went on in
   the state of restore_scope. *)
lemma leave_scope_case_Inr [simp]:
  "(case leave_scope old new of Inl err \<Rightarrow> Inl err | Inr s \<Rightarrow> k s) = Inr r
     \<longleftrightarrow> \<not> scope_leaks old new \<and> k (restore_scope old new) = Inr r"
  "Inr r = (case leave_scope old new of Inl err \<Rightarrow> Inl err | Inr s \<Rightarrow> k s)
     \<longleftrightarrow> \<not> scope_leaks old new \<and> Inr r = k (restore_scope old new)"
  by (auto simp: leave_scope_def)

lemma leave_scope_case_Inl:
  "(case leave_scope old new of Inl err \<Rightarrow> Inl err | Inr s \<Rightarrow> k s) = Inl e
     \<longleftrightarrow> (scope_leaks old new \<and> e = RuntimeError)
         \<or> (\<not> scope_leaks old new \<and> k (restore_scope old new) = Inl e)"
  by (auto simp: leave_scope_def)

(* The check looks at the length of the old store, and at the owners, the
   store and the allocation oracle of the new state. *)
lemma scope_leaks_cong:
  assumes "length (IS_Store old') = length (IS_Store old)"
    and "IS_Owned new' = IS_Owned new" and "IS_Store new' = IS_Store new"
    and "IS_ExternAlloc new' = IS_ExternAlloc new"
  shows "scope_leaks old' new' = scope_leaks old new"
  using assms by (simp add: scope_leaks_def)

(* A scope that made no cell has nothing to check. *)
lemma scope_leaks_no_growth:
  "length (IS_Store new) \<le> length (IS_Store old) \<Longrightarrow> \<not> scope_leaks old new"
  by (auto simp: scope_leaks_def)

lemma scope_leaks_same [simp]: "\<not> scope_leaks s s"
  by (simp add: scope_leaks_no_growth)

(* Without owners at or above the old length there is nothing to check. *)
lemma scope_leaks_no_new_owner:
  assumes "\<And>a. a |\<in>| IS_Owned new \<Longrightarrow> length (IS_Store old) \<le> a
              \<Longrightarrow> a < length (IS_Store new) \<Longrightarrow> False"
  shows "\<not> scope_leaks old new"
  using assms unfolding scope_leaks_def by blast

(* The check of an assignment is the check of a value position, applied to
   the value that is replaced. *)
lemma overwrite_error_value_position:
  "overwrite_error state r = (case value_position state r of Inl err \<Rightarrow> Some err | Inr _ \<Rightarrow> None)"
  by (cases r) (simp_all add: overwrite_error_def value_position_def)

lemma overwrite_error_None_iff:
  "overwrite_error state r = None
     \<longleftrightarrow> (\<exists>v. r = Inr v \<and> \<not> (IS_Ghost state = NotGhost \<and> is_allocated (IS_ExternAlloc state) v))"
  by (cases r) (simp_all add: overwrite_error_def)

lemma overwrite_error_NoneD:
  "overwrite_error state r = None \<Longrightarrow> \<exists>v. r = Inr v"
  by (auto simp: overwrite_error_None_iff)

lemma overwrite_error_Some_iff:
  "overwrite_error state r = Some err
     \<longleftrightarrow> r = Inl err
         \<or> (\<exists>v. r = Inr v \<and> IS_Ghost state = NotGhost
                  \<and> is_allocated (IS_ExternAlloc state) v \<and> err = RuntimeError)"
  by (cases r) (auto simp: overwrite_error_def)

(* The form in which the interpreter uses overwrite_error. *)
lemma overwrite_error_case_Inr [simp]:
  "(case overwrite_error state r of None \<Rightarrow> k | Some err \<Rightarrow> Inl err) = Inr res
     \<longleftrightarrow> overwrite_error state r = None \<and> k = Inr res"
  "Inr res = (case overwrite_error state r of None \<Rightarrow> k | Some err \<Rightarrow> Inl err)
     \<longleftrightarrow> overwrite_error state r = None \<and> Inr res = k"
  by (cases "overwrite_error state r"; auto)+

lemma overwrite_error_Ghost [simp]:
  "IS_Ghost state = Ghost \<Longrightarrow> overwrite_error state (Inr v) = None"
  by (simp add: overwrite_error_def)

lemma overwrite_error_Inl [simp]: "overwrite_error state (Inl err) = Some err"
  by (simp add: overwrite_error_def)

lemma overwrite_error_eq_InsufficientFuel [simp]:
  "overwrite_error state r = Some InsufficientFuel \<longleftrightarrow> r = Inl InsufficientFuel"
  by (auto simp: overwrite_error_Some_iff)

lemma overwrite_error_eq_TypeError [simp]:
  "overwrite_error state r = Some TypeError \<longleftrightarrow> r = Inl TypeError"
  by (auto simp: overwrite_error_Some_iff)

lemma overwrite_error_cong_state:
  assumes "IS_Ghost state' = IS_Ghost state" and "IS_ExternAlloc state' = IS_ExternAlloc state"
  shows "overwrite_error state' r = overwrite_error state r"
  using assms by (cases r) (simp_all add: overwrite_error_def)

lemma overwrite_error_update_irrelevant [simp]:
  "overwrite_error (state \<lparr> IS_Globals := gl \<rparr>) = overwrite_error state"
  "overwrite_error (state \<lparr> IS_Locals := lo \<rparr>) = overwrite_error state"
  "overwrite_error (state \<lparr> IS_Refs := rf \<rparr>) = overwrite_error state"
  "overwrite_error (state \<lparr> IS_Store := sto \<rparr>) = overwrite_error state"
  "overwrite_error (state \<lparr> IS_Owned := ow \<rparr>) = overwrite_error state"
  "overwrite_error (state \<lparr> IS_ConstLocals := cl \<rparr>) = overwrite_error state"
  "overwrite_error (state \<lparr> IS_TyArgs := ta \<rparr>) = overwrite_error state"
  "overwrite_error (state \<lparr> IS_Functions := fs \<rparr>) = overwrite_error state"
  "overwrite_error (state \<lparr> IS_World := w \<rparr>) = overwrite_error state"
  by (rule ext, rule overwrite_error_cong_state; simp)+


(* ========================================================================== *)
(* Lemmas about raise_mode, arg_state, and map_args *)
(* ========================================================================== *)

(* When the mode of a state is already g, setting it to g changes nothing. *)
lemma IS_Ghost_update_same:
  "IS_Ghost state = g \<Longrightarrow> state \<lparr> IS_Ghost := g \<rparr> = state"
  by auto

(* Raising the mode by a NotGhost flag changes nothing, and nor does raising
   the mode of a state that is in Ghost mode already. Raising by a Ghost flag
   gives Ghost mode. *)
lemma raise_mode_NotGhost [simp]:
  "raise_mode state NotGhost = state"
  by (simp add: param_mode_def)

lemma raise_mode_Ghost [simp]:
  "raise_mode state Ghost = state \<lparr> IS_Ghost := Ghost \<rparr>"
  by (simp add: param_mode_def)

lemma raise_mode_in_Ghost:
  "IS_Ghost state = Ghost \<Longrightarrow> raise_mode state g = state"
  by (simp add: param_mode_def)

(* Raising the mode by the mode the state is in already changes nothing. *)
lemma param_mode_same:
  "param_mode g g = g"
  by (simp add: param_mode_def)

lemma raise_mode_same:
  "IS_Ghost state = g \<Longrightarrow> raise_mode state g = state"
  by (cases g) (simp_all add: param_mode_def IS_Ghost_update_same)

lemma arg_state_NotGhost_param [simp]:
  "arg_state state (n, vr, NotGhost) = state"
  by (simp add: param_mode_def)

(* The evaluator is only ever applied to the actuals, each in the state for its
   parameter. This congruence rule lets the interpreter below pass itself,
   partially applied, to map_args. *)
lemma map_args_cong [fundef_cong]:
  assumes "state = state'" and "args = args'" and "tms = tms'"
    and "\<And>arg tm. (arg, tm) \<in> set (zip args' tms')
                   \<Longrightarrow> ev (arg_state state' arg) tm = ev' (arg_state state' arg) tm"
  shows "map_args ev state args tms = map_args ev' state' args' tms'"
  using assms unfolding map_args_def by (auto intro: map_cong)

lemma length_map_args [simp]:
  "length (map_args ev state args tms) = min (length args) (length tms)"
  by (simp add: map_args_def)

lemma nth_map_args [simp]:
  "i < length args \<Longrightarrow> i < length tms
   \<Longrightarrow> map_args ev state args tms ! i = ev (arg_state state (args ! i)) (tms ! i)"
  by (simp add: map_args_def)

lemma map_args_Nil [simp]:
  "map_args ev state [] tms = []"
  "map_args ev state args [] = []"
  by (simp_all add: map_args_def)

lemma map_args_Cons [simp]:
  "map_args ev state (arg # args) (tm # tms)
   = ev (arg_state state arg) tm # map_args ev state args tms"
  by (simp add: map_args_def)

(* Two evaluations of the arguments agree if they agree on each argument. *)
lemma map_args_eqI:
  assumes "length args = length tms"
    and "\<And>i. i < length tms
              \<Longrightarrow> ev (arg_state state (args ! i)) (tms ! i) = ev' (arg_state state' (args ! i)) (tms ! i)"
  shows "map_args ev state args tms = map_args ev' state' args tms"
  using assms by (intro nth_equalityI) simp_all

(* When no parameter is ghost, every argument is evaluated in the state itself. *)
lemma map_args_no_ghost:
  assumes "length args = length tms"
    and "\<And>arg. arg \<in> set args \<Longrightarrow> snd (snd arg) = NotGhost"
  shows "map_args ev state args tms = map (ev state) tms"
  using assms by (intro nth_equalityI) (simp_all add: param_mode_def)

(* In ghost code, every argument is evaluated in the state itself. *)
lemma map_args_Ghost:
  assumes "length args = length tms" and "IS_Ghost state = Ghost"
  shows "map_args ev state args tms = map (ev state) tms"
  using assms by (intro nth_equalityI) (simp_all add: param_mode_def IS_Ghost_update_same)



(* ========================================================================== *)
(* Taking a successful function call apart *)
(* ========================================================================== *)

(* A call that succeeds found its function, was given the right numbers of
   arguments, bound them successfully, passed the decreases check with some
   measure m (None for a function without a decreases-term), and then its body
   (call_body), run with the decreases-entry set from m, produced the call's
   result. The contract checks are gone from the conclusion: they passed, and
   a passing check does not change anything (checked_call_Inr).

   This is the elimination rule that the frame, preservation, world and ghost
   erasure proofs use to get at the body of a call. For a function without a
   decreases-term see interp_function_call_no_decreases_InrE below. *)
lemma interp_function_call_InrE:
  assumes H: "interp_function_call d (Suc fuel) state fnName argTys argTms = Inr r"
  obtains f preCallState m where
    "fmlookup (IS_Functions state) fnName = Some f"
    and "length argTms = length (IF_Args f)"
    and "length argTys = length (IF_TyArgs f)"
    and "fold process_one_arg
           (zip (IF_Args f)
                (zip (map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms)
                     (map_args (interp_term d fuel) state (IF_Args f) argTms)))
           (Inr (state \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                         IS_TyArgs := fmap_of_list (zip (IF_TyArgs f)
                                        (map (apply_subst (IS_TyArgs state)) argTys)) \<rparr>))
         = Inr preCallState"
    and "call_decreases (interp_term d fuel) fnName (IF_Decreases f) preCallState = Inr m"
    and "call_body (interp_statement_list d fuel) state f
           (map (apply_subst (IS_TyArgs state)) argTys)
           (map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms)
           (map_args (interp_term d fuel) state (IF_Args f) argTms)
           (update_decreases_entry fnName m preCallState) = Inr r"
    and "IS_Ghost state = NotGhost \<Longrightarrow> IF_Ghost f = NotGhost"
proof (cases "fmlookup (IS_Functions state) fnName")
  case None
  with H show ?thesis by simp
next
  case lk: (Some f)
  show ?thesis
  proof (cases "(IS_Ghost state = NotGhost \<and> IF_Ghost f = Ghost)
                \<or> length argTms \<noteq> length (IF_Args f) \<or> length argTys \<noteq> length (IF_TyArgs f)")
    case True
    with H lk show ?thesis by (auto split: if_split_asm)
  next
    case len: False
    hence len_args: "length argTms = length (IF_Args f)"
      and len_tys: "length argTys = length (IF_TyArgs f)"
      and ngh: "\<not> (IS_Ghost state = NotGhost \<and> IF_Ghost f = Ghost)" by auto
    from ngh have gh: "IS_Ghost state = NotGhost \<Longrightarrow> IF_Ghost f = NotGhost"
      by (cases "IF_Ghost f") auto
    let ?refResults = "map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms"
    let ?valResults = "map_args (interp_term d fuel) state (IF_Args f) argTms"
    let ?resolvedTys = "map (apply_subst (IS_TyArgs state)) argTys"
    let ?calleeTyArgs = "fmap_of_list (zip (IF_TyArgs f) ?resolvedTys)"
    let ?clearedState = "state \<lparr> IS_Locals := fmempty, IS_Refs := fmempty,
                                  IS_ConstLocals := {||},
                                  IS_TyArgs := ?calleeTyArgs \<rparr>"
    show ?thesis
    proof (cases "fold process_one_arg (zip (IF_Args f) (zip ?refResults ?valResults))
                    (Inr ?clearedState)")
      case (Inl err)
      with H lk len_args len_tys ngh show ?thesis by (simp add: Let_def)
    next
      case fold: (Inr preCallState)
      from H lk len_args len_tys ngh fold
      have "(case call_args_alias (IF_Args f)
                    (map_args (interp_lvalue d fuel False) state (IF_Args f) argTms) of
               Some err \<Rightarrow> Inl err
             | None \<Rightarrow>
                 (case call_decreases (interp_term d fuel) fnName (IF_Decreases f)
                         preCallState of
                    Inl err \<Rightarrow> Inl err
                  | Inr m \<Rightarrow>
                      checked_call (interp_term_list d fuel) fnName m f ?refResults ?valResults
                         ?calleeTyArgs ?clearedState
                         (call_body (interp_statement_list d fuel) state f ?resolvedTys
                            ?refResults ?valResults (update_decreases_entry fnName m preCallState))))
             = Inr r"
        by (simp add: Let_def)
      then obtain m where
        ms: "call_decreases (interp_term d fuel) fnName (IF_Decreases f) preCallState = Inr m"
        and "checked_call (interp_term_list d fuel) fnName m f ?refResults ?valResults
              ?calleeTyArgs ?clearedState
              (call_body (interp_statement_list d fuel) state f ?resolvedTys
                 ?refResults ?valResults (update_decreases_entry fnName m preCallState)) = Inr r"
        by (auto split: option.splits sum.splits)
      from checked_call_Inr[OF this(2)]
      have body: "call_body (interp_statement_list d fuel) state f ?resolvedTys
                    ?refResults ?valResults (update_decreases_entry fnName m preCallState) = Inr r" .
      show ?thesis by (rule that[OF lk len_args len_tys fold ms body gh])
    qed
  qed
qed

(* The same for a function without a decreases-term: nothing is evaluated for
   the term, and the body runs in the pre call state itself. This is the rule
   as it was before functions had decreases-terms; it is the one to use for a
   ghost-free program, where no function has a decreases-term. *)
lemma interp_function_call_no_decreases_InrE:
  assumes H: "interp_function_call d (Suc fuel) state fnName argTys argTms = Inr r"
    and nd: "\<forall>f. fmlookup (IS_Functions state) fnName = Some f \<longrightarrow> IF_Decreases f = None"
  obtains f preCallState where
    "fmlookup (IS_Functions state) fnName = Some f"
    and "length argTms = length (IF_Args f)"
    and "length argTys = length (IF_TyArgs f)"
    and "fold process_one_arg
           (zip (IF_Args f)
                (zip (map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms)
                     (map_args (interp_term d fuel) state (IF_Args f) argTms)))
           (Inr (state \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                         IS_TyArgs := fmap_of_list (zip (IF_TyArgs f)
                                        (map (apply_subst (IS_TyArgs state)) argTys)) \<rparr>))
         = Inr preCallState"
    and "call_body (interp_statement_list d fuel) state f
           (map (apply_subst (IS_TyArgs state)) argTys)
           (map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms)
           (map_args (interp_term d fuel) state (IF_Args f) argTms) preCallState = Inr r"
    and "IS_Ghost state = NotGhost \<Longrightarrow> IF_Ghost f = NotGhost"
proof (rule interp_function_call_InrE[OF H])
  fix f preCallState m
  assume lk: "fmlookup (IS_Functions state) fnName = Some f"
    and len_args: "length argTms = length (IF_Args f)"
    and len_tys: "length argTys = length (IF_TyArgs f)"
    and fold: "fold process_one_arg
           (zip (IF_Args f)
                (zip (map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms)
                     (map_args (interp_term d fuel) state (IF_Args f) argTms)))
           (Inr (state \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                         IS_TyArgs := fmap_of_list (zip (IF_TyArgs f)
                                        (map (apply_subst (IS_TyArgs state)) argTys)) \<rparr>))
         = Inr preCallState"
    and ms: "call_decreases (interp_term d fuel) fnName (IF_Decreases f) preCallState = Inr m"
    and body: "call_body (interp_statement_list d fuel) state f
           (map (apply_subst (IS_TyArgs state)) argTys)
           (map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms)
           (map_args (interp_term d fuel) state (IF_Args f) argTms)
           (update_decreases_entry fnName m preCallState) = Inr r"
    and gh: "IS_Ghost state = NotGhost \<Longrightarrow> IF_Ghost f = NotGhost"
  from nd lk have "IF_Decreases f = None" by simp
  with ms have "m = None" by simp
  with body have body': "call_body (interp_statement_list d fuel) state f
           (map (apply_subst (IS_TyArgs state)) argTys)
           (map_args (interp_writable_lvalue d fuel) state (IF_Args f) argTms)
           (map_args (interp_term d fuel) state (IF_Args f) argTms) preCallState = Inr r"
    by simp
  show thesis by (rule that[OF lk len_args len_tys fold body' gh])
qed

(* The clause of interp_function_call for a function without a decreases-term:
   the clause as it was before functions had decreases-terms. *)
lemma interp_function_call_no_decreases:
  assumes lk: "fmlookup (IS_Functions state) fnName = Some f"
    and nd: "IF_Decreases f = None"
  shows "interp_function_call d (Suc fuel) state fnName argTys argTms =
    (if IS_Ghost state = NotGhost \<and> IF_Ghost f = Ghost then Inl TypeError
     else if length argTms \<noteq> length (IF_Args f) then Inl TypeError
     else if length argTys \<noteq> length (IF_TyArgs f) then Inl TypeError
     else
       let refResults = map_args (interp_lvalue d fuel True) state (IF_Args f) argTms;
           valResults = map_args (interp_term d fuel) state (IF_Args f) argTms;
           argTuples = zip (IF_Args f) (zip refResults valResults);
           calleeTyArgsList = map (apply_subst (IS_TyArgs state)) argTys;
           calleeTyArgsMap = fmap_of_list (zip (IF_TyArgs f) calleeTyArgsList);
           clearedState = state \<lparr> IS_Locals := fmempty,
                                  IS_Refs := fmempty,
                                  IS_ConstLocals := {||},
                                  IS_TyArgs := calleeTyArgsMap \<rparr>
       in
         (case fold process_one_arg argTuples (Inr clearedState) of
           Inl err \<Rightarrow> Inl err
         | Inr preCallState \<Rightarrow>
             (case call_args_alias (IF_Args f)
                     (map_args (interp_lvalue d fuel False) state (IF_Args f) argTms) of
               Some err \<Rightarrow> Inl err
             | None \<Rightarrow>
             checked_call (interp_term_list d fuel) fnName None f refResults valResults
               calleeTyArgsMap clearedState
               (call_body (interp_statement_list d fuel) state f calleeTyArgsList
                  refResults valResults preCallState))))"
  using lk nd by (simp add: Let_def cong: sum.case_cong option.case_cong)

(* For such a function the contract checks run in the states they ran in
   before, with no update of the decreases-entries left in them. *)
lemma checked_call_no_decreases:
  "checked_call ev fnName None f refResults valResults calleeTyArgs clearedState bodyResult =
    (case check_conditions ev (IF_Requires f)
            (contract_pre_args (IF_Args f) refResults valResults)
            (clearedState \<lparr> IS_Ghost := Ghost \<rparr>) of
       Some err \<Rightarrow> Inl err
     | None \<Rightarrow>
         (case bodyResult of
            Inl err \<Rightarrow> Inl err
          | Inr (newState, retVal) \<Rightarrow>
              (case check_conditions ev (IF_Ensures f)
                      (contract_post_args (IF_Args f) refResults valResults retVal)
                      (newState \<lparr> IS_Locals := fmempty,
                                  IS_Refs := fmempty,
                                  IS_ConstLocals := {||},
                                  IS_TyArgs := calleeTyArgs,
                                  IS_Ghost := Ghost \<rparr>) of
                 Some err \<Rightarrow> Inl err
               | None \<Rightarrow> Inr (newState, retVal))))"
  by (auto simp: checked_call_def split: option.splits sum.splits)

(* The result of a call that reaches its body, built from its parts: it is the
   result of the body, a value or an error (for a value, the converse of
   interp_function_call_InrE). For a function without a contract, without a
   decreases-term and without ghost parameters, so that every argument is
   evaluated in the state itself. *)
lemma interp_function_call_I:
  assumes "fmlookup (IS_Functions state) fnName = Some f"
      and "length argTms = length (IF_Args f)"
      and "length argTys = length (IF_TyArgs f)"
      and "IS_Ghost state = NotGhost \<longrightarrow> IF_Ghost f = NotGhost"
      and ng: "\<And>arg. arg \<in> set (IF_Args f) \<Longrightarrow> snd (snd arg) = NotGhost"
      and "fold process_one_arg
             (zip (IF_Args f) (zip (map (interp_writable_lvalue d fuel state) argTms)
                                   (map (interp_term d fuel state) argTms)))
             (Inr (state \<lparr> IS_Locals := fmempty, IS_Refs := fmempty, IS_ConstLocals := {||},
                           IS_TyArgs := fmap_of_list (zip (IF_TyArgs f)
                                          (map (apply_subst (IS_TyArgs state)) argTys)) \<rparr>))
           = Inr preCallState"
      and "call_args_alias (IF_Args f) (map (interp_lvalue d fuel False state) argTms) = None"
      and "IF_Requires f = []" and "IF_Ensures f = []"
      and "call_body (interp_statement_list d fuel) state f
             (map (apply_subst (IS_TyArgs state)) argTys)
             (map (interp_writable_lvalue d fuel state) argTms)
             (map (interp_term d fuel state) argTms) preCallState = r"
      and "IF_Decreases f = None"
  shows "interp_function_call d (Suc fuel) state fnName argTys argTms = r"
proof -
  have m: "map_args ev state (IF_Args f) argTms = map (ev state) argTms"
    for ev :: "'a InterpState \<Rightarrow> CoreTerm \<Rightarrow> 'b"
    by (rule map_args_no_ghost[OF assms(2)[symmetric] ng])
  from assms(1-4,6-11) show ?thesis
    by (auto simp: Let_def checked_call_no_contract m)
qed

(* A call that succeeds passed the aliasing check. *)
lemma interp_function_call_Inr_no_alias:
  assumes H: "interp_function_call d (Suc fuel) state fnName argTys argTms = Inr r"
    and lk: "fmlookup (IS_Functions state) fnName = Some f"
  shows "call_args_alias (IF_Args f)
           (map_args (interp_lvalue d fuel False) state (IF_Args f) argTms) = None"
  using H lk by (auto simp: Let_def split: if_split_asm sum.splits option.splits)

(* A call of a ghost function from executable code is a TypeError. *)
lemma interp_function_call_ghost_from_exec:
  assumes "fmlookup (IS_Functions state) fnName = Some f"
    and "IS_Ghost state = NotGhost" and "IF_Ghost f = Ghost"
  shows "interp_function_call d (Suc fuel) state fnName argTys argTms = Inl TypeError"
  using assms by simp


end
