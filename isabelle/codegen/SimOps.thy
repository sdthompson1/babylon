theory SimOps
  imports CodeGenTypingTerm
begin

(* ========================================================================== *)
(* The correspondence of the operators                                        *)
(* ========================================================================== *)

(* Core's operators on scalar values (CoreInterp.eval_unop, CoreInterp.eval_binop,
   cast_value, short_circuit) agree with the MiniC operators that the
   generator emits for them (unop_of, binop_of, ME_Cast, and the statements
   of the short-circuit operators), through scalar_val: whenever the Core
   operator succeeds on booleans or finite integers, the MiniC operator is
   defined on their MiniC values and gives the MiniC value of the result.

   The value-level lemmas come first; they need no typing, only (for == and
   !=) that the operands are two booleans or two integers of one type. The
   last section restates them with the premises a simulation proof has: the
   type of the term, the types of the operands and value_has_type of the
   operand values.

   Both interpreters define eval_unop and eval_binop, so these names are
   always qualified here. *)


section \<open>The integer functions\<close>

(* MiniC's truncated division, remainder and complement are Core's. *)
lemma c_tdiv_eq: "c_tdiv = tdiv"
  by (intro ext) (simp add: c_tdiv_def)

lemma c_tmod_eq: "c_tmod = tmod"
  by (intro ext) (simp add: c_tmod_def)

lemma c_compl_eq: "c_compl s b i = int_complement s b i"
  by (cases s) (simp_all add: c_compl_def Let_def case_prod_beta)


section \<open>Scalar values of typed values\<close>

(* A value of a scalar type has a MiniC value, of the C type of its type. *)
lemma scalar_val_typed:
  assumes "scalar_ty ty = Some cty" and "value_has_type env v ty"
  shows "\<exists>mv. scalar_val hmap v = Some mv \<and> val_has_ty mv cty"
proof (cases ty)
  case CoreTy_Bool
  then obtain b where "v = CV_Bool b" using assms(2) value_has_type_Bool by blast
  then show ?thesis using assms(1) CoreTy_Bool by (auto simp: int_fits_unsigned)
next
  case (CoreTy_FiniteInt s b)
  then obtain i where "v = CV_FiniteInt s b i" "int_fits s b i"
    using assms(2) value_has_type_FiniteInt by blast
  then show ?thesis using assms(1) CoreTy_FiniteInt by auto
next
  case (CoreTy_Extern n l)
  then show ?thesis using assms by (cases v) (auto split: CoreType.splits option.splits)
qed (use assms(1) in simp_all)

(* The same for a value typed at an instance of the type (a scalar type has
   the same C type at every instance). *)
lemma scalar_val_typed_subst:
  assumes "scalar_ty ty = Some cty" and "value_has_type env v (apply_subst \<sigma> ty)"
  shows "\<exists>mv. scalar_val hmap v = Some mv \<and> val_has_ty mv cty"
  using scalar_val_typed[OF scalar_ty_apply_subst[OF assms(1)] assms(2)] .

(* The MiniC value of a boolean is a well-formed uint8_t. *)
lemma bool_scalar_has_ty: "val_has_ty (MV_U8 (if b then 1 else 0)) CTy_U8"
  by (simp add: int_fits_unsigned)

(* Booleans and finite integer types have no type variables. *)
lemma apply_subst_int_bool:
  "ty = CoreTy_Bool \<or> (\<exists>s b. ty = CoreTy_FiniteInt s b) \<Longrightarrow> apply_subst \<sigma> ty = ty"
  by auto


section \<open>Unary operators\<close>

(* Negation is an error on both sides when the result does not fit; the
   complement always fits; logical not on the 0/1 encoding is a test for 0. *)
lemma eval_unop_sim:
  assumes "CoreInterp.eval_unop op v = Inr r" and "scalar_val hmap v = Some mv"
  shows "\<exists>mr. MiniCSemantics.eval_unop (unop_of op) mv = Some mr \<and> scalar_val hmap r = Some mr"
  using assms
  by (cases op; cases v)
     (auto simp: MiniCSemantics.eval_unop_def bool_val_def c_compl_eq
           simp del: int_complement.simps split: if_splits)

lemma eval_unop_Not_bool:
  "MiniCSemantics.eval_unop CU_Not (MV_U8 (if b then 1 else 0)) = Some (MV_U8 (if \<not> b then 1 else 0))"
  by (simp add: MiniCSemantics.eval_unop_def bool_val_def)


section \<open>Binary operators\<close>

(* Two finite integers of one type: every operator that lowers to a MiniC
   operator. Both sides make the same range check on the result, the same
   check on a shift count, and reject a zero divisor; % is an error on both
   sides when the quotient does not fit. *)
lemma eval_binop_sim_int:
  assumes "CoreInterp.eval_binop op (CV_FiniteInt s b i1) (CV_FiniteInt s b i2) = Inr r"
    and "binop_of op = Some cop"
  shows "\<exists>mr. MiniCSemantics.eval_binop cop (MV_Int s b i1) (MV_Int s b i2) = Some mr
              \<and> scalar_val hmap r = Some mr"
  using assms
  by (cases op)
     (auto simp: MiniCSemantics.eval_binop_def eval_cmp_binop_def eval_int_binop_def bool_val_def
                 c_tdiv_eq c_tmod_eq Let_def
           simp del: tdiv.simps tmod.simps split: if_splits sum.splits)

(* Two booleans: == and != compare the 0/1 encodings (Core rejects every
   other operator that lowers to a MiniC operator). *)
lemma eval_binop_sim_bool:
  assumes "CoreInterp.eval_binop op (CV_Bool b1) (CV_Bool b2) = Inr r"
    and "binop_of op = Some cop"
  shows "\<exists>mr. MiniCSemantics.eval_binop cop (MV_U8 (if b1 then 1 else 0)) (MV_U8 (if b2 then 1 else 0)) = Some mr
              \<and> scalar_val hmap r = Some mr"
  using assms
  by (cases op)
     (auto simp: MiniCSemantics.eval_binop_def eval_cmp_binop_def eval_int_binop_def bool_val_def
           split: if_splits)

(* The operands on which == and != correspond: two booleans, or two finite
   integers of one type. (Core's equality is defined on any two values, and
   is false on a boolean and an integer, or on integers of two types.) *)
fun same_scalar_type :: "CoreValue \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "same_scalar_type (CV_Bool _) (CV_Bool _) = True"
| "same_scalar_type (CV_FiniteInt s1 b1 _) (CV_FiniteInt s2 b2 _) = (s1 = s2 \<and> b1 = b2)"
| "same_scalar_type _ _ = False"

lemma same_scalar_type_cases:
  assumes "same_scalar_type v1 v2"
  obtains (Bool) b1 b2 where "v1 = CV_Bool b1" "v2 = CV_Bool b2"
        | (Int) s b i1 i2 where "v1 = CV_FiniteInt s b i1" "v2 = CV_FiniteInt s b i2"
  using assms by (cases "(v1, v2)" rule: same_scalar_type.cases) auto

(* An arithmetic, bitwise, shift or ordering operator succeeds on scalars
   only for two finite integers of one type. *)
lemma eval_binop_Inr_same_scalar_type:
  assumes "CoreInterp.eval_binop op v1 v2 = Inr r" and "binop_of op = Some cop"
    and "\<not> is_eq_neq_binop op"
    and "scalar_val hmap v1 = Some mv1" and "scalar_val hmap v2 = Some mv2"
  shows "same_scalar_type v1 v2"
proof -
  consider (B) b where "v1 = CV_Bool b" | (I) s b i where "v1 = CV_FiniteInt s b i"
    | (E) n l h where "v1 = CV_Extern n l h"
    using assms(4) by (cases v1) simp_all
  then show ?thesis
  proof cases
    case B
    then show ?thesis using assms(1,2,3) by (cases op) (simp_all split: if_splits)
  next
    case E
    then show ?thesis using assms(1,2,3) by (cases op) (simp_all split: if_splits)
  next
    case I
    consider (B2) b2 where "v2 = CV_Bool b2" | (I2) s2 b2 i2 where "v2 = CV_FiniteInt s2 b2 i2"
      | (E2) n2 l2 h2 where "v2 = CV_Extern n2 l2 h2"
      using assms(5) by (cases v2) simp_all
    then show ?thesis
    proof cases
      case B2
      then show ?thesis using assms(1,2,3) I by (cases op) (simp_all split: if_splits)
    next
      case E2
      then show ?thesis using assms(1,2,3) I by (cases op) (simp_all split: if_splits)
    next
      case I2
      then show ?thesis using assms(1,2,3) I
        by (cases op) (simp_all add: Let_def del: tdiv.simps tmod.simps split: if_splits)
    qed
  qed
qed

(* Every operator that lowers to a MiniC operator. The premise on == and !=
   is the only one beyond the success of the Core operator. *)
lemma eval_binop_sim:
  assumes ev: "CoreInterp.eval_binop op v1 v2 = Inr r" and cop: "binop_of op = Some cop"
    and sv1: "scalar_val hmap v1 = Some mv1" and sv2: "scalar_val hmap v2 = Some mv2"
    and eq: "is_eq_neq_binop op \<Longrightarrow> same_scalar_type v1 v2"
  shows "\<exists>mr. MiniCSemantics.eval_binop cop mv1 mv2 = Some mr \<and> scalar_val hmap r = Some mr"
proof -
  have "same_scalar_type v1 v2"
    using eq eval_binop_Inr_same_scalar_type[OF ev cop _ sv1 sv2] by blast
  then show ?thesis
  proof (cases rule: same_scalar_type_cases)
    case (Bool b1 b2)
    then show ?thesis using eval_binop_sim_bool[OF ev[unfolded Bool] cop] sv1 sv2 by simp
  next
    case (Int s b i1 i2)
    then show ?thesis using eval_binop_sim_int[OF ev[unfolded Int] cop] sv1 sv2 by simp
  qed
qed


section \<open>Integer casts\<close>

(* A cast to a finite integer type is a range check on both sides. Of the
   scalar values, cast_value accepts only finite integers (a boolean or an
   extern handle is a TypeError), so there is no premise on v. *)
lemma cast_value_sim_int:
  assumes "cast_value (CoreTy_FiniteInt s b) v = Inr r" and "scalar_val hmap v = Some mv"
  shows "\<exists>mr. MiniCSemantics.eval_cast (CTy_Int s b) mv = Some mr \<and> scalar_val hmap r = Some mr"
  using assms by (cases v) (auto simp: eval_cast_def split: if_splits)

(* The same keyed on the target having a scalar C type, as cast_result
   tests it (cast_value to bool or to an extern type is a TypeError). *)
lemma cast_value_sim:
  assumes "cast_value toTy v = Inr r" and "scalar_ty toTy = Some cty" and "scalar_val hmap v = Some mv"
  shows "\<exists>mr. MiniCSemantics.eval_cast cty mv = Some mr \<and> scalar_val hmap r = Some mr"
proof (cases toTy)
  case (CoreTy_FiniteInt s b)
  then show ?thesis using assms cast_value_sim_int by auto
qed (use assms in simp_all)

lemma scalar_ty_not_array: "scalar_ty ty = Some cty \<Longrightarrow> \<not> is_array_type ty"
  by (cases ty) simp_all


section \<open>The short-circuit operators\<close>

(* The operators without a MiniC operator are the three logical ones, and
   only they short-circuit. *)
lemma binop_of_None_iff:
  "binop_of op = None \<longleftrightarrow> op = CoreBinop_And \<or> op = CoreBinop_Or \<or> op = CoreBinop_Implies"
  by (cases op) simp_all

lemma binop_of_None_logical: "binop_of op = None \<longleftrightarrow> is_logical_binop op"
  by (cases op) simp_all

lemma short_circuit_binop_of_Some: "binop_of op = Some cop \<Longrightarrow> short_circuit op v = None"
  by (cases op) simp_all

(* The generated code for e1 op e2 (lower_term, CoreTm_Binop) is
     tmp = e1;  (And, Or)      tmp = !e1;  (Implies)
     if (tmp) { S2; tmp = e2 }                  (And)
     if (tmp) {} else { S2; tmp = e2 }          (Or, Implies)
   with result tmp. sc_tmp op b1 is the truth value that tmp holds after
   the first assignment, when e1 has the value b1. *)
definition sc_tmp :: "CoreBinop \<Rightarrow> bool \<Rightarrow> bool" where
  "sc_tmp op b1 = (if op = CoreBinop_Implies then \<not> b1 else b1)"

lemma sc_tmp_simps [simp]:
  "sc_tmp CoreBinop_And b1 = b1" "sc_tmp CoreBinop_Or b1 = b1" "sc_tmp CoreBinop_Implies b1 = (\<not> b1)"
  by (simp_all add: sc_tmp_def)

(* The first assignment: the value assigned to tmp. *)
lemma sc_tmp_init:
  "(if op = CoreBinop_Implies then MiniCSemantics.eval_unop CU_Not (MV_U8 (if b1 then 1 else 0))
    else Some (MV_U8 (if b1 then 1 else 0)))
   = Some (MV_U8 (if sc_tmp op b1 then 1 else 0))"
  by (simp add: sc_tmp_def eval_unop_Not_bool)

(* The test: Core short-circuits exactly when the generated if statement
   skips the right operand (And runs it when tmp is non-zero, Or and Implies
   when tmp is zero), and the result is then what tmp holds. *)
lemma short_circuit_sim:
  assumes "binop_of op = None"
  shows "short_circuit op (CV_Bool b1)
         = (if (op = CoreBinop_And) = sc_tmp op b1 then None else Some (CV_Bool (sc_tmp op b1)))"
  using assms by (cases op) auto

(* The same in terms of the integer i that tmp holds (0 or 1), which the if
   statement tests. *)
lemma short_circuit_sim_int:
  assumes "binop_of op = None" and "i = (if sc_tmp op b1 then 1 else 0 :: int)"
  shows "short_circuit op (CV_Bool b1)
         = (if (op = CoreBinop_And) = (i \<noteq> 0) then None else Some (CV_Bool (i \<noteq> 0)))"
  using assms by (simp add: short_circuit_sim)

lemma short_circuit_Some_tmp:
  assumes "binop_of op = None" and "short_circuit op (CV_Bool b1) = Some r"
  shows "r = CV_Bool (sc_tmp op b1)"
    and "scalar_val hmap r = Some (MV_U8 (if sc_tmp op b1 then 1 else 0))"
    and "(op = CoreBinop_And) \<noteq> sc_tmp op b1"
  using assms by (auto simp: short_circuit_sim split: if_splits)

lemma short_circuit_None_tmp:
  assumes "binop_of op = None" and "short_circuit op (CV_Bool b1) = None"
  shows "(op = CoreBinop_And) = sc_tmp op b1"
  using assms by (auto simp: short_circuit_sim split: if_splits)

(* When Core does not short-circuit, the result is the right operand, which
   is a boolean: what the second assignment tmp = e2 stores. *)
lemma generic_bool_binop_Inr:
  assumes "generic_bool_binop f v1 v2 = Inr r"
  obtains b1 b2 where "v1 = CV_Bool b1" and "v2 = CV_Bool b2" and "r = CV_Bool (f b1 b2)"
  using assms by (cases "(f, v1, v2)" rule: generic_bool_binop.cases) auto

lemma logical_binop_rhs:
  assumes "binop_of op = None" and "short_circuit op v1 = None"
    and "CoreInterp.eval_binop op v1 v2 = Inr r"
  shows "r = v2" and "\<exists>b2. v2 = CV_Bool b2"
proof -
  have "r = v2 \<and> (\<exists>b2. v2 = CV_Bool b2)"
  proof (cases op)
    case CoreBinop_And
    then show ?thesis using assms(2,3) by (auto elim!: generic_bool_binop_Inr split: if_splits)
  next
    case CoreBinop_Or
    then show ?thesis using assms(2,3) by (auto elim!: generic_bool_binop_Inr split: if_splits)
  next
    case CoreBinop_Implies
    then show ?thesis using assms(2,3) by (auto elim!: generic_bool_binop_Inr split: if_splits)
  qed (use assms(1) in simp_all)
  then show "r = v2" and "\<exists>b2. v2 = CV_Bool b2" by simp_all
qed

lemma logical_binop_not_short:
  assumes "binop_of op = None" and "short_circuit op (CV_Bool b1) = None"
  shows "CoreInterp.eval_binop op (CV_Bool b1) (CV_Bool b2) = Inr (CV_Bool b2)"
  using assms by (cases op) (auto split: if_splits)


section \<open>The operators of typed terms\<close>

(* The premises are the typing of the term (in NotGhost mode, where every
   numeric type is a finite integer type), the types of the operands, and
   value_has_type of the operand values at any instance of those types
   (booleans and finite integer types are their own instances; take \<sigma> =
   fmempty for the types themselves). *)

(* The types of a unary operator: one scalar type for operand and result. *)
lemma unop_typed_scalar:
  assumes "core_term_type env NotGhost (CoreTm_Unop op t) = Some ty" and "tyenv_well_formed env"
    and "core_term_type env NotGhost t = Some ty1"
  shows "ty1 = ty" and "\<exists>cty. scalar_ty ty = Some cty" and "apply_subst \<sigma> ty = ty"
proof -
  obtain tyt where tt: "core_term_type env NotGhost t = Some tyt" and tyeq: "ty = tyt"
    and shape: "(\<exists>s b. tyt = CoreTy_FiniteInt s b \<and> op \<noteq> CoreUnop_Not) \<or> (tyt = CoreTy_Bool \<and> op = CoreUnop_Not)"
    using unop_typed[OF assms(1,2)] by blast
  show "ty1 = ty" using tt tyeq assms(3) by simp
  show "\<exists>cty. scalar_ty ty = Some cty" using shape tyeq by auto
  show "apply_subst \<sigma> ty = ty" using shape tyeq by auto
qed

lemma unop_sim_typed:
  assumes ty: "core_term_type env NotGhost (CoreTm_Unop op t) = Some ty" and wf: "tyenv_well_formed env"
    and t1: "core_term_type env NotGhost t = Some ty1"
    and vt: "value_has_type env' v (apply_subst \<sigma> ty1)"
    and sv: "scalar_val hmap v = Some mv"
    and ev: "CoreInterp.eval_unop op v = Inr r"
  shows "\<exists>mr cty. MiniCSemantics.eval_unop (unop_of op) mv = Some mr \<and> scalar_val hmap r = Some mr
                  \<and> scalar_ty ty = Some cty \<and> val_has_ty mr cty"
proof -
  obtain tyt where tt: "core_term_type env NotGhost t = Some tyt" and tyeq: "ty = tyt"
    and shape: "(\<exists>s b. tyt = CoreTy_FiniteInt s b \<and> op \<noteq> CoreUnop_Not) \<or> (tyt = CoreTy_Bool \<and> op = CoreUnop_Not)"
    using unop_typed[OF ty wf] by blast
  have e: "ty1 = ty" using tt t1 tyeq by simp
  obtain mr where mr: "MiniCSemantics.eval_unop (unop_of op) mv = Some mr" and sr: "scalar_val hmap r = Some mr"
    using eval_unop_sim[OF ev sv] by blast
  from shape show ?thesis
  proof
    assume "\<exists>s b. tyt = CoreTy_FiniteInt s b \<and> op \<noteq> CoreUnop_Not"
    then obtain s b where tyt: "tyt = CoreTy_FiniteInt s b" and nn: "op \<noteq> CoreUnop_Not" by blast
    have "value_has_type env' v (CoreTy_FiniteInt s b)" using vt unfolding e tyeq tyt by simp
    then obtain i where v: "v = CV_FiniteInt s b i" and fits: "int_fits s b i"
      using value_has_type_FiniteInt by blast
    have "val_has_ty mv (CTy_Int s b)" using sv v fits by auto
    from eval_unop_has_ty[OF this mr] have "val_has_ty mr (CTy_Int s b)" using nn by (cases op) auto
    then show ?thesis using mr sr tyeq tyt by simp
  next
    assume a: "tyt = CoreTy_Bool \<and> op = CoreUnop_Not"
    have "value_has_type env' v CoreTy_Bool" using vt a unfolding e tyeq by simp
    then obtain b where v: "v = CV_Bool b" using value_has_type_Bool by blast
    have "val_has_ty mv CTy_U8" using sv v bool_scalar_has_ty by auto
    from eval_unop_has_ty[OF this mr] have "val_has_ty mr CTy_U8" using a by simp
    then show ?thesis using mr sr tyeq a by simp
  qed
qed

(* The types of a binary operator: both operands have one scalar type, and
   the result type is scalar too. *)
lemma binop_typed_scalar:
  assumes "core_term_type env NotGhost (CoreTm_Binop op t1 t2) = Some ty" and "tyenv_well_formed env"
    and "core_term_type env NotGhost t1 = Some ty1" and "core_term_type env NotGhost t2 = Some ty2"
  shows "ty2 = ty1" and "\<exists>cty1. scalar_ty ty1 = Some cty1" and "\<exists>cty. scalar_ty ty = Some cty"
    and "apply_subst \<sigma> ty1 = ty1" and "apply_subst \<sigma> ty = ty"
    and "binop_of op = None \<Longrightarrow> ty1 = CoreTy_Bool \<and> ty = CoreTy_Bool"
proof -
  obtain tyL where tL: "core_term_type env NotGhost t1 = Some tyL" and tR: "core_term_type env NotGhost t2 = Some tyL"
    and shape: "(\<exists>s b. tyL = CoreTy_FiniteInt s b) \<or> tyL = CoreTy_Bool"
    and none: "binop_of op = None \<longrightarrow> tyL = CoreTy_Bool \<and> ty = CoreTy_Bool"
    and some: "\<And>cop. binop_of op = Some cop \<Longrightarrow> (is_cmp cop \<longrightarrow> ty = CoreTy_Bool) \<and> (\<not> is_cmp cop \<longrightarrow> ty = tyL \<and> (\<exists>s b. tyL = CoreTy_FiniteInt s b))"
    using binop_typed[OF assms(1,2)] by blast
  have e1: "ty1 = tyL" and e2: "ty2 = tyL" using tL tR assms(3,4) by simp_all
  have tyshape: "ty = CoreTy_Bool \<or> ty = tyL"
    using none some by (cases "binop_of op") auto
  show "ty2 = ty1" using e1 e2 by simp
  show "\<exists>cty1. scalar_ty ty1 = Some cty1" using shape e1 by auto
  show "\<exists>cty. scalar_ty ty = Some cty" using shape tyshape by auto
  show "apply_subst \<sigma> ty1 = ty1" using shape e1 by auto
  show "apply_subst \<sigma> ty = ty" using shape tyshape by auto
  show "binop_of op = None \<Longrightarrow> ty1 = CoreTy_Bool \<and> ty = CoreTy_Bool" using none e1 by simp
qed

(* A binary operator that lowers to a MiniC operator. *)
lemma binop_sim_typed:
  assumes ty: "core_term_type env NotGhost (CoreTm_Binop op t1 t2) = Some ty" and wf: "tyenv_well_formed env"
    and t1: "core_term_type env NotGhost t1 = Some ty1" and t2: "core_term_type env NotGhost t2 = Some ty2"
    and vt1: "value_has_type env' v1 (apply_subst \<sigma> ty1)" and vt2: "value_has_type env' v2 (apply_subst \<sigma> ty2)"
    and cop: "binop_of op = Some cop"
    and sv1: "scalar_val hmap v1 = Some mv1" and sv2: "scalar_val hmap v2 = Some mv2"
    and ev: "CoreInterp.eval_binop op v1 v2 = Inr r"
  shows "\<exists>mr cty. MiniCSemantics.eval_binop cop mv1 mv2 = Some mr \<and> scalar_val hmap r = Some mr
                  \<and> scalar_ty ty = Some cty \<and> val_has_ty mr cty"
proof -
  obtain tyL where tL: "core_term_type env NotGhost t1 = Some tyL" and tR: "core_term_type env NotGhost t2 = Some tyL"
    and shape: "(\<exists>s b. tyL = CoreTy_FiniteInt s b) \<or> tyL = CoreTy_Bool"
    and res: "(is_cmp cop \<longrightarrow> ty = CoreTy_Bool) \<and> (\<not> is_cmp cop \<longrightarrow> ty = tyL \<and> (\<exists>s b. tyL = CoreTy_FiniteInt s b))"
    by (rule binop_typed[OF ty wf]) (use cop in blast)
  have e1: "ty1 = tyL" and e2: "ty2 = tyL" using tL tR t1 t2 by simp_all
  from shape show ?thesis
  proof
    assume "\<exists>s b. tyL = CoreTy_FiniteInt s b"
    then obtain s b where tyL: "tyL = CoreTy_FiniteInt s b" by blast
    have "value_has_type env' v1 (CoreTy_FiniteInt s b)" using vt1 unfolding e1 tyL by simp
    then obtain i1 where v1: "v1 = CV_FiniteInt s b i1" and f1: "int_fits s b i1"
      using value_has_type_FiniteInt by blast
    have "value_has_type env' v2 (CoreTy_FiniteInt s b)" using vt2 unfolding e2 tyL by simp
    then obtain i2 where v2: "v2 = CV_FiniteInt s b i2" and f2: "int_fits s b i2"
      using value_has_type_FiniteInt by blast
    have m1: "mv1 = MV_Int s b i1" and m2: "mv2 = MV_Int s b i2" using sv1 sv2 v1 v2 by simp_all
    obtain mr where mr: "MiniCSemantics.eval_binop cop mv1 mv2 = Some mr" and sr: "scalar_val hmap r = Some mr"
      using eval_binop_sim_int[OF ev[unfolded v1 v2] cop] unfolding m1 m2 by blast
    have h1: "val_has_ty mv1 (CTy_Int s b)" and h2: "val_has_ty mv2 (CTy_Int s b)" using m1 m2 f1 f2 by simp_all
    have "val_has_ty mr (if is_cmp cop then CTy_U8 else CTy_Int s b)" by (rule eval_binop_has_ty[OF h1 h2 mr])
    moreover have "scalar_ty ty = Some (if is_cmp cop then CTy_U8 else CTy_Int s b)" using res tyL by auto
    ultimately show ?thesis using mr sr by blast
  next
    assume tyL: "tyL = CoreTy_Bool"
    then have c: "is_cmp cop" and tyb: "ty = CoreTy_Bool" using res by auto
    have "value_has_type env' v1 CoreTy_Bool" using vt1 unfolding e1 tyL by simp
    then obtain b1 where v1: "v1 = CV_Bool b1" using value_has_type_Bool by blast
    have "value_has_type env' v2 CoreTy_Bool" using vt2 unfolding e2 tyL by simp
    then obtain b2 where v2: "v2 = CV_Bool b2" using value_has_type_Bool by blast
    have m1: "mv1 = MV_U8 (if b1 then 1 else 0)" and m2: "mv2 = MV_U8 (if b2 then 1 else 0)"
      using sv1 sv2 v1 v2 by simp_all
    obtain mr where mr: "MiniCSemantics.eval_binop cop mv1 mv2 = Some mr" and sr: "scalar_val hmap r = Some mr"
      using eval_binop_sim_bool[OF ev[unfolded v1 v2] cop] unfolding m1 m2 by blast
    have h1: "val_has_ty mv1 CTy_U8" and h2: "val_has_ty mv2 CTy_U8"
      unfolding m1 m2 by (rule bool_scalar_has_ty)+
    have "val_has_ty mr CTy_U8" using eval_binop_has_ty[OF h1 h2 mr] c by simp
    then show ?thesis using mr sr tyb by simp
  qed
qed

(* The left operand of a short-circuit operator: it is a boolean; the first
   assignment gives tmp the value sc_tmp op b1; Core short-circuits exactly
   when the generated test skips the right operand. *)
lemma logical_lhs_typed:
  assumes ty: "core_term_type env NotGhost (CoreTm_Binop op t1 t2) = Some ty" and wf: "tyenv_well_formed env"
    and t1: "core_term_type env NotGhost t1 = Some ty1"
    and vt1: "value_has_type env' v1 (apply_subst \<sigma> ty1)"
    and nop: "binop_of op = None"
    and sv1: "scalar_val hmap v1 = Some mv1"
  obtains b1 where "v1 = CV_Bool b1" and "mv1 = MV_U8 (if b1 then 1 else 0)"
    and "(if op = CoreBinop_Implies then MiniCSemantics.eval_unop CU_Not mv1 else Some mv1)
         = Some (MV_U8 (if sc_tmp op b1 then 1 else 0))"
    and "short_circuit op v1
         = (if (op = CoreBinop_And) = sc_tmp op b1 then None else Some (CV_Bool (sc_tmp op b1)))"
proof -
  obtain tyL where tL: "core_term_type env NotGhost t1 = Some tyL" and tyL: "tyL = CoreTy_Bool"
    by (rule binop_typed[OF ty wf]) (use nop in blast)
  have "ty1 = CoreTy_Bool" using tL t1 tyL by simp
  then have "value_has_type env' v1 CoreTy_Bool" using vt1 by simp
  then obtain b1 where v1: "v1 = CV_Bool b1" using value_has_type_Bool by blast
  have m1: "mv1 = MV_U8 (if b1 then 1 else 0)" using sv1 v1 by simp
  show thesis
    by (rule that[OF v1 m1 sc_tmp_init[of op b1, folded m1] short_circuit_sim[OF nop, of b1, folded v1]])
qed

(* An integer cast (a cast whose target has a scalar C type): source and
   target are finite integer types. *)
lemma cast_typed_scalar:
  assumes "core_term_type env NotGhost (CoreTm_Cast toTy t) = Some ty" and "tyenv_well_formed env"
    and "core_term_type env NotGhost t = Some fromTy"
    and "scalar_ty toTy = Some cty"
  shows "ty = toTy" and "\<exists>s b. toTy = CoreTy_FiniteInt s b \<and> cty = CTy_Int s b"
    and "\<exists>s' b'. fromTy = CoreTy_FiniteInt s' b'"
    and "apply_subst \<sigma> fromTy = fromTy" and "apply_subst \<sigma> toTy = toTy"
proof -
  from cast_typed[OF assms(1)] have ty: "ty = toTy" and co: "cast_ok env fromTy toTy"
    using assms(3) by auto
  have "is_numeric_type toTy" using co assms(4) by (cases toTy) (auto simp: cast_ok_def)
  then obtain s b where t: "toTy = CoreTy_FiniteInt s b" using assms(4) by (cases toTy) auto
  have "is_numeric_type fromTy" using co unfolding t by (cases fromTy) (auto simp: cast_ok_def)
  then obtain s' b' where f: "fromTy = CoreTy_FiniteInt s' b'"
    using core_term_type_notghost_runtime[OF assms(3,2)] by (rule runtime_numeric_finite)
  show "ty = toTy" by (rule ty)
  show "\<exists>s b. toTy = CoreTy_FiniteInt s b \<and> cty = CTy_Int s b" using t assms(4) by auto
  show "\<exists>s' b'. fromTy = CoreTy_FiniteInt s' b'" using f by blast
  show "apply_subst \<sigma> fromTy = fromTy" using f by simp
  show "apply_subst \<sigma> toTy = toTy" using t by simp
qed

lemma cast_sim_typed:
  assumes "core_term_type env NotGhost (CoreTm_Cast toTy t) = Some ty"
    and "scalar_ty toTy = Some cty"
    and "scalar_val hmap v = Some mv"
    and "cast_value toTy v = Inr r"
  shows "\<exists>mr. MiniCSemantics.eval_cast cty mv = Some mr \<and> scalar_val hmap r = Some mr
              \<and> scalar_ty ty = Some cty \<and> val_has_ty mr cty"
proof -
  have ty: "ty = toTy" using cast_typed[OF assms(1)] by simp
  obtain mr where mr: "MiniCSemantics.eval_cast cty mv = Some mr" and sr: "scalar_val hmap r = Some mr"
    using cast_value_sim[OF assms(4,2,3)] by blast
  show ?thesis using mr sr ty assms(2) eval_cast_has_ty[OF mr] by simp
qed

end
