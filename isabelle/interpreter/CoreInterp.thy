theory CoreInterp
  imports InterpState QDepth "../util/NatToString" "../core/ContractNames" "HOL.Bit_Operations"
begin 

(* ========================================================================== *)
(* Types used by the interpreter *)
(* ========================================================================== *)

(* Interpreter errors *)
datatype InterpError = 
  TypeError           (* Type mismatch, e.g. 1 + true, or other compile-time error *)
  | RuntimeError      (* Runtime failure, e.g division by zero, array index out of bounds *)
  | InsufficientFuel  (* Fuel ran out *)

(* Result of executing a statement *)
datatype 'w ExecResult =
  Continue "'w InterpState"
  | Return "'w InterpState" "CoreValue"


(* ========================================================================== *)
(* Integer operations *)
(* ========================================================================== *)

(* Check if a number (finite integer, int or real) is zero *)
fun is_zero :: "CoreValue \<Rightarrow> bool" where
  "is_zero (CV_FiniteInt _ _ i) = (i = 0)"
| "is_zero (CV_Int i) = (i = 0)"
| "is_zero (CV_Real r) = (r = 0)"
| "is_zero _ = False"

(* Check if a shift operation is valid: shift count must be non-negative
   and less than the bit size of the value being shifted *)
fun is_valid_shift :: "CoreValue \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "is_valid_shift (CV_FiniteInt _ b1 _) (CV_FiniteInt _ _ i2) =
    (i2 \<ge> 0 \<and> nat i2 < bit_size b1)"
| "is_valid_shift _ _ = False"

(* Truncated division and modulo. Division rounds towards zero, and remainder has
   sign of dividend, like C/Java/Javascript. *)
(* See CoreInterpLemmas.thy for some lemmas about tdiv and tmod. *)
fun tdiv :: "int \<Rightarrow> int \<Rightarrow> int" where
  "tdiv i1 i2 = sgn i1 * sgn i2 * (abs i1 div abs i2)"

(* Truncated modulo - remainder has sign of dividend, like C/Java/JavaScript *)
fun tmod :: "int \<Rightarrow> int \<Rightarrow> int" where
  "tmod i1 i2 = sgn i1 * (abs i1 mod abs i2)"

(* Bitwise complement for finite integers *)
fun int_complement :: "Signedness \<Rightarrow> IntBits \<Rightarrow> int \<Rightarrow> int" where
  "int_complement sign bits i =
    (let (min_val, max_val) = int_range sign bits in
     case sign of
       Signed \<Rightarrow> -i - 1
     | Unsigned \<Rightarrow> max_val - i)"

(* Evaluate a unary operator *)
fun eval_unop :: "CoreUnop \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "eval_unop CoreUnop_Negate val =
    (case val of
      CV_FiniteInt sign bits i \<Rightarrow>
        if int_fits sign bits (-i) then Inr (CV_FiniteInt sign bits (-i))
        else Inl RuntimeError  \<comment> \<open>overflow (negation of largest negative number)\<close>
    | CV_Int i \<Rightarrow> Inr (CV_Int (-i))
    | CV_Real r \<Rightarrow> Inr (CV_Real (-r))
    | _ \<Rightarrow> Inl TypeError)"
| "eval_unop CoreUnop_Complement val =
    (case val of
      CV_FiniteInt sign bits i \<Rightarrow> 
        Inr (CV_FiniteInt sign bits (int_complement sign bits i))  \<comment> \<open>complement always fits\<close>
    | _ \<Rightarrow> Inl TypeError)"
| "eval_unop CoreUnop_Not val =
    (case val of
      CV_Bool b \<Rightarrow> Inr (CV_Bool (\<not>b))
    | _ \<Rightarrow> Inl TypeError)"

(* Evaluate a generic binop int * int \<rightarrow> int *)
(* Checks types and overflow (only CV_FiniteInt accepted) *)
fun generic_finite_int_binop :: "(int \<Rightarrow> int \<Rightarrow> int) \<Rightarrow> CoreValue \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "generic_finite_int_binop f (CV_FiniteInt s1 b1 i1) (CV_FiniteInt s2 b2 i2) =
    (if s1 = s2 \<and> b1 = b2 then
      let result = f i1 i2 in
      if int_fits s1 b1 result then Inr (CV_FiniteInt s1 b1 result)
      else Inl RuntimeError  \<comment> \<open>overflow\<close>
     else Inl TypeError)"   \<comment> \<open>mismatched signedness or number of bits\<close>
| "generic_finite_int_binop _ _ _ = Inl TypeError"  \<comment> \<open>mismatched types\<close>

(* Evaluate a generic binop int * int \<rightarrow> bool *)
(* Checks types (only CV_FiniteInt accepted) *)
fun generic_finite_int_cmp_binop :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> CoreValue \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "generic_finite_int_cmp_binop f (CV_FiniteInt s1 b1 i1) (CV_FiniteInt s2 b2 i2) =
    (if s1 = s2 \<and> b1 = b2 then Inr (CV_Bool (f i1 i2))
      else Inl TypeError)"  \<comment> \<open>mismatched signedness or number of bits\<close>
| "generic_finite_int_cmp_binop _ _ _ = Inl TypeError"  \<comment> \<open>mismatched types\<close>

(* Like generic_finite_int_binop, but also accepts CV_Int *)
fun generic_integer_binop :: "(int \<Rightarrow> int \<Rightarrow> int) \<Rightarrow> CoreValue \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "generic_integer_binop f (CV_Int i1) (CV_Int i2) = Inr (CV_Int (f i1 i2))"
| "generic_integer_binop f v1 v2 = generic_finite_int_binop f v1 v2"

(* Like generic_integer_binop, but also accepts CV_Real *)
fun generic_numeric_binop :: "(int \<Rightarrow> int \<Rightarrow> int) \<Rightarrow> (real \<Rightarrow> real \<Rightarrow> real)
                                \<Rightarrow> CoreValue \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "generic_numeric_binop fi fr (CV_Real r1) (CV_Real r2) = Inr (CV_Real (fr r1 r2))"
| "generic_numeric_binop fi fr v1 v2 = generic_integer_binop fi v1 v2"

(* Evaluate a generic comparison of two numbers of the same type: ints, reals,
   or finite integers. *)
fun generic_numeric_cmp_binop :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> (real \<Rightarrow> real \<Rightarrow> bool)
                                    \<Rightarrow> CoreValue \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "generic_numeric_cmp_binop fi fr (CV_Int i1) (CV_Int i2) = Inr (CV_Bool (fi i1 i2))"
| "generic_numeric_cmp_binop fi fr (CV_Real r1) (CV_Real r2) = Inr (CV_Bool (fr r1 r2))"
| "generic_numeric_cmp_binop fi fr v1 v2 = generic_finite_int_cmp_binop fi v1 v2"

(* Evaluate a generic binop bool * bool \<rightarrow> bool *)
(* Checks types *)
fun generic_bool_binop :: "(bool \<Rightarrow> bool \<Rightarrow> bool) \<Rightarrow> CoreValue \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "generic_bool_binop f (CV_Bool b1) (CV_Bool b2) = Inr (CV_Bool (f b1 b2))"
| "generic_bool_binop _ _ _ = Inl TypeError"

(* Evaluate a binop *)
(* Arithmetic and ordering work on finite integers, ints and reals; modulo on
   finite integers and ints; the bitwise operators and shifts on finite
   integers only.
   The result is RuntimeError if the result would overflow, if a shift count is invalid,
   or if we are dividing by zero. Modulo also requires that the corresponding division
   would not overflow (as in C). *)
fun eval_binop :: "CoreBinop \<Rightarrow> CoreValue \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "eval_binop CoreBinop_Add v1 v2 = generic_numeric_binop (\<lambda>x y. x + y) (\<lambda>x y. x + y) v1 v2"
| "eval_binop CoreBinop_Subtract v1 v2 = generic_numeric_binop (\<lambda>x y. x - y) (\<lambda>x y. x - y) v1 v2"
| "eval_binop CoreBinop_Multiply v1 v2 = generic_numeric_binop (\<lambda>x y. x * y) (\<lambda>x y. x * y) v1 v2"
| "eval_binop CoreBinop_Divide v1 v2 =
    (if is_zero v2 then Inl RuntimeError  \<comment> \<open>division by zero\<close>
    else generic_numeric_binop tdiv (\<lambda>x y. x / y) v1 v2)"
| "eval_binop CoreBinop_Modulo v1 v2 =
    (if is_zero v2 then Inl RuntimeError  \<comment> \<open>division by zero\<close>
    else (case generic_integer_binop tdiv v1 v2 of
            Inl err \<Rightarrow> Inl err  \<comment> \<open>the quotient overflows (or the operands are mistyped)\<close>
          | Inr _ \<Rightarrow> generic_integer_binop tmod v1 v2))"
| "eval_binop CoreBinop_BitAnd v1 v2 = generic_finite_int_binop (\<lambda>x y. and x y) v1 v2"
| "eval_binop CoreBinop_BitOr v1 v2 = generic_finite_int_binop (\<lambda>x y. or x y) v1 v2"
| "eval_binop CoreBinop_BitXor v1 v2 = generic_finite_int_binop (\<lambda>x y. xor x y) v1 v2"
| "eval_binop CoreBinop_ShiftLeft v1 v2 =
    (if \<not> is_valid_shift v1 v2 then Inl RuntimeError
    else generic_finite_int_binop (\<lambda>x y. push_bit (nat y) x) v1 v2)"
| "eval_binop CoreBinop_ShiftRight v1 v2 =
    (if \<not> is_valid_shift v1 v2 then Inl RuntimeError
    else generic_finite_int_binop (\<lambda>x y. drop_bit (nat y) x) v1 v2)"
  (* Equality and inequality compare any two values *)
| "eval_binop CoreBinop_Equal v1 v2 = Inr (CV_Bool (v1 = v2))"
| "eval_binop CoreBinop_NotEqual v1 v2 = Inr (CV_Bool (v1 \<noteq> v2))"
| "eval_binop CoreBinop_Less v1 v2 =
    generic_numeric_cmp_binop (\<lambda>x y. x < y) (\<lambda>x y. x < y) v1 v2"
| "eval_binop CoreBinop_LessEqual v1 v2 =
    generic_numeric_cmp_binop (\<lambda>x y. x \<le> y) (\<lambda>x y. x \<le> y) v1 v2"
| "eval_binop CoreBinop_Greater v1 v2 =
    generic_numeric_cmp_binop (\<lambda>x y. x > y) (\<lambda>x y. x > y) v1 v2"
| "eval_binop CoreBinop_GreaterEqual v1 v2 =
    generic_numeric_cmp_binop (\<lambda>x y. x \<ge> y) (\<lambda>x y. x \<ge> y) v1 v2"
| "eval_binop CoreBinop_And v1 v2 = generic_bool_binop (\<lambda>x y. x \<and> y) v1 v2"
| "eval_binop CoreBinop_Or v1 v2 = generic_bool_binop (\<lambda>x y. x \<or> y) v1 v2"
| "eval_binop CoreBinop_Implies v1 v2 = generic_bool_binop (\<lambda>x y. x \<longrightarrow> y) v1 v2"

(* Short-circuit evaluation for the logical binops: if the lhs value alone
   determines the result, the rhs is not evaluated. *)
fun short_circuit :: "CoreBinop \<Rightarrow> CoreValue \<Rightarrow> CoreValue option" where
  "short_circuit CoreBinop_And v = (if v = CV_Bool False then Some (CV_Bool False) else None)"
| "short_circuit CoreBinop_Or v = (if v = CV_Bool True then Some (CV_Bool True) else None)"
| "short_circuit CoreBinop_Implies v = (if v = CV_Bool False then Some (CV_Bool True) else None)"
| "short_circuit _ _ = None"


(* ========================================================================== *)
(* Array helpers *)
(* ========================================================================== *)

(* Make a one-dimensional CV_Array of values, as a fixed-sized array (so that the
   allocatable flag is False). *)
fun make_1d_array :: "CoreValue list \<Rightarrow> CoreValue" where
  "make_1d_array vals = 
    CV_Array False [int (length vals)]
             (fmap_of_list (zip (map (\<lambda>i.[int i]) [0..<length vals]) vals))"

(* Convert a list of CV_FiniteInt u64 values to a list of ints, or return a type error *)
fun interpret_index_vals :: "CoreValue list \<Rightarrow> InterpError + int list" where
  "interpret_index_vals [] = Inr []"
| "interpret_index_vals (CV_FiniteInt Unsigned IntBits_64 i # rest) =
    (case interpret_index_vals rest of
      Inr restVals \<Rightarrow> Inr (i # restVals)
    | Inl err \<Rightarrow> Inl err)"
| "interpret_index_vals (_ # rest) = Inl TypeError"

(* Convert an array size to a CoreValue: u64 for 1-d, record for 2-d *)
fun array_size_to_value :: "int list \<Rightarrow> CoreValue" where
  "array_size_to_value [n] = CV_FiniteInt Unsigned IntBits_64 n"
| "array_size_to_value sizes =
    CV_Record (zip (tuple_field_names (length sizes))
                   (map (CV_FiniteInt Unsigned IntBits_64) sizes))"


(* ========================================================================== *)
(* Pattern match helpers *)
(* ========================================================================== *)

fun pattern_matches :: "CoreValue \<Rightarrow> CorePattern \<Rightarrow> bool"
and pattern_matches_fields ::
  "(string \<times> CoreValue) list \<Rightarrow> (string \<times> CorePattern) list \<Rightarrow> bool" where
  "pattern_matches (CV_Bool b1) (CorePat_Bool b2) = (b1 = b2)"
| "pattern_matches (CV_FiniteInt _ _ i1) (CorePat_Int i2) = (i1 = i2)"
| "pattern_matches (CV_Variant ctor1 v) (CorePat_Variant ctor2 p) =
    (ctor1 = ctor2 \<and> pattern_matches v p)"
| "pattern_matches (CV_Record vflds) (CorePat_Record pflds) =
    pattern_matches_fields vflds pflds"
| "pattern_matches _ CorePat_Wildcard = True"
| "pattern_matches _ _ = False"
| "pattern_matches_fields [] [] = True"
| "pattern_matches_fields ((vn, v) # vs) ((pn, p) # ps) =
    (vn = pn \<and> pattern_matches v p \<and> pattern_matches_fields vs ps)"
| "pattern_matches_fields _ _ = False"

fun find_matching_arm :: "CoreValue \<Rightarrow> (CorePattern \<times> 'a) list \<Rightarrow> InterpError + 'a" where
  "find_matching_arm _ [] = Inl RuntimeError"  (* no match found *)
| "find_matching_arm val ((pat, rhs) # rest) =
    (if pattern_matches val pat then Inr rhs
    else find_matching_arm val rest)"

(* A matching arm returned by find_matching_arm is one of the arms. *)
lemma find_matching_arm_in_arms:
  "find_matching_arm v arms = Inr rhs \<Longrightarrow> rhs \<in> snd ` set arms"
  by (induction v arms rule: find_matching_arm.induct) (auto split: if_splits)


(* ========================================================================== *)
(* Lvalue path operations *)
(* ========================================================================== *)

(* Get the subvalue at a specific path within a value *)
fun get_value_at_path :: "CoreValue \<Rightarrow> LValuePath list \<Rightarrow> InterpError + CoreValue" where
  "get_value_at_path val [] = Inr val"
| "get_value_at_path (CV_Record flds) (LVPath_RecordProj fldName # rest) =
    (case map_of flds fldName of
      Some val \<Rightarrow> get_value_at_path val rest
    | None \<Rightarrow> Inl TypeError)"  (* field not present in record *)
| "get_value_at_path (CV_Variant ctorName payload) (LVPath_VariantProj expectedCtor # rest) =
    (if ctorName = expectedCtor then get_value_at_path payload rest
    else Inl RuntimeError)"   (* variant projection from wrong ctor *)
| "get_value_at_path (CV_Array _ _ elementMap) (LVPath_ArrayProj indices # rest) =
    (case fmlookup elementMap indices of
      Some val \<Rightarrow> get_value_at_path val rest
    | None \<Rightarrow> Inl RuntimeError)"    (* array index out of bounds *)
| "get_value_at_path (CV_Array allocatable sizes elementMap) (LVPath_ArrayCast dims # rest) =
    \<comment> \<open>A cast to T[*] from an array of type T[n] or T[] is a TypeError.
        A cast to T[n] for an array whose runtime size is not n is a RuntimeError.
        Otherwise, the CV_Array's allocatable-flag is updated (to reflect the result of
        the cast), then get_value_at_path continues with the rest of the path.\<close>
    (if allocatable_dims dims \<and> \<not> allocatable then Inl TypeError
     else if sizes_match_dims sizes dims then
       get_value_at_path (CV_Array (allocatable_dims dims) sizes elementMap) rest
     else Inl RuntimeError)"    (* array's runtime sizes don't match the cast's dims *)
| "get_value_at_path _ _ = Inl TypeError"   (* wrong kind of projection for value *)

(* Update a specific path within a value *)
fun update_value_at_path :: "CoreValue \<Rightarrow> LValuePath list \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "update_value_at_path _ [] new_val = Inr new_val"
| "update_value_at_path (CV_Record flds) (LVPath_RecordProj field # rest) new_val =
    (case map_of flds field of
      Some old_val \<Rightarrow> 
        (case update_value_at_path old_val rest new_val of
          Inr updated_val \<Rightarrow> Inr (CV_Record (AList.update field updated_val flds))
        | Inl err \<Rightarrow> Inl err)
    | None \<Rightarrow> Inl TypeError)"
| "update_value_at_path (CV_Variant ctor_name old_val) (LVPath_VariantProj expected_ctor # rest) new_val =
    (if ctor_name = expected_ctor then
      (case update_value_at_path old_val rest new_val of
        Inr updated_val \<Rightarrow> Inr (CV_Variant ctor_name updated_val)
      | Inl err \<Rightarrow> Inl err)
    else Inl RuntimeError)"  (* ctor name didn't match *)
| "update_value_at_path (CV_Array allocatable sizes elementMap) (LVPath_ArrayProj indices # rest) new_val =
    (case fmlookup elementMap indices of
      Some old_val \<Rightarrow>
        (case update_value_at_path old_val rest new_val of
          Inr updated_val \<Rightarrow>
            Inr (CV_Array allocatable sizes (fmupd indices updated_val elementMap))
        | Inl err \<Rightarrow> Inl err)
    | None \<Rightarrow> Inl RuntimeError)"  (* array index out of bounds *)
| "update_value_at_path (CV_Array allocatable sizes elementMap) (LVPath_ArrayCast dims # rest) new_val =
    \<comment> \<open>A cast to T[*] from an array of type T[n] or T[] is a TypeError.
        A cast to T[n] for an array whose runtime size is not n is a RuntimeError.

        Otherwise, the cast is performed (by updating the allocatable-flag), the casted
        array value is updated (by a recursive call to update_value_at_path with the rest
        of the path), and then the cast is 'undone' (by resetting the flag back how it
        was originally).

        If the update changed the size of the array, this is a RuntimeError. This prevents
        a program from e.g. casting a T[3] array to T[], and then assigning a T[5] array to
        it (which would break type soundness). This can happen in Ghost code. (In NotGhost
        code, assignments at incomplete type are not allowed, so that assignment would not
        typecheck.)\<close>
    (if allocatable_dims dims \<and> \<not> allocatable then Inl TypeError
     else if sizes_match_dims sizes dims then
      (case update_value_at_path (CV_Array (allocatable_dims dims) sizes elementMap) rest new_val of
        Inr updated_val \<Rightarrow>
          (case updated_val of
            CV_Array _ sizes' elementMap' \<Rightarrow>
              if sizes' = sizes then Inr (CV_Array allocatable sizes' elementMap')
              else Inl RuntimeError
          | _ \<Rightarrow> Inl TypeError)   \<comment> \<open>non-array written through an array cast\<close>
      | Inl err \<Rightarrow> Inl err)
     else Inl RuntimeError)"
| "update_value_at_path _ _ _ = Inl TypeError"  (* path didn't match the found value *)

(* Given a type and an lvalue path, compute the type of the sub-value at that path.
   This mirrors get_value_at_path but operates on types instead of values.
   Returns None if the path is incompatible with the type. *)
fun type_at_path :: "CoreTyEnv \<Rightarrow> CoreType \<Rightarrow> LValuePath list \<Rightarrow> CoreType option" where
  "type_at_path env ty [] = Some ty"
| "type_at_path env (CoreTy_Record fieldTypes) (LVPath_RecordProj field # rest) =
    (case map_of fieldTypes field of
      Some fieldTy \<Rightarrow> type_at_path env fieldTy rest
    | None \<Rightarrow> None)"
| "type_at_path env (CoreTy_Datatype dtName argTypes) (LVPath_VariantProj ctor # rest) =
    (case fmlookup (TE_DataCtors env) ctor of
      Some (dtName2, tyvars, payloadTy) \<Rightarrow>
        if dtName = dtName2 then
          type_at_path env (apply_subst (fmap_of_list (zip tyvars argTypes)) payloadTy) rest
        else None
    | None \<Rightarrow> None)"
| "type_at_path env (CoreTy_Array elemTy dims) (LVPath_ArrayProj _ # rest) =
    type_at_path env elemTy rest"
  \<comment> \<open>An array cast step changes the dimensions (e.g. from T[*] to T[]) while keeping
      the element type the same. The new dims must be well-kinded, and the cast must not
      convert non-allocatable dimensions to allocatable (get_value_at_path and
      update_value_at_path give TypeError for that cast).\<close>
| "type_at_path env (CoreTy_Array elemTy dims) (LVPath_ArrayCast dims' # rest) =
    (if array_dims_well_kinded dims' \<and> (allocatable_dims dims' \<longrightarrow> allocatable_dims dims)
     then type_at_path env (CoreTy_Array elemTy dims') rest
     else None)"
| "type_at_path _ _ (_ # _) = None"

(* Lemma: type_at_path does not depend on TE_ProofGoal. *)
lemma type_at_path_TE_ProofGoal_irrelevant [simp]:
  "type_at_path (env \<lparr> TE_ProofGoal := g \<rparr>) ty p = type_at_path env ty p"
proof (induction p arbitrary: ty)
  case Nil then show ?case by simp
next
  case (Cons step rest)
  show ?case
    by (cases ty; cases step) (auto simp: Cons.IH split: option.splits)
qed

(* Lemma: type_at_path does not depend on TE_ProofTopLevel. *)
lemma type_at_path_TE_ProofTopLevel_irrelevant [simp]:
  "type_at_path (env \<lparr> TE_ProofTopLevel := b \<rparr>) ty p = type_at_path env ty p"
proof (induction p arbitrary: ty)
  case Nil then show ?case by simp
next
  case (Cons step rest)
  show ?case
    by (cases ty; cases step) (auto simp: Cons.IH split: option.splits)
qed


(* ========================================================================== *)
(* Store and scope operations *)
(* ========================================================================== *)

(* Allocate a new address in the store and store the given value *)
fun alloc_store :: "'w InterpState \<Rightarrow> CoreValue \<Rightarrow> ('w InterpState \<times> nat)" where
  "alloc_store state val =
    (let addr = length (IS_Store state);
         new_store = IS_Store state @ [val]
    in (state \<lparr> IS_Store := new_store \<rparr>, addr))"

(* Bind a local variable to a value, in a fresh store cell. Whether the name
   counts as a const local is left as it was; the two helpers below settle
   that, and are what the interpreter uses. *)
fun bind_local :: "string \<Rightarrow> CoreValue \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState" where
  "bind_local varName val state =
    (let (state', addr) = alloc_store state val
     in state' \<lparr> IS_Locals := fmupd varName addr (IS_Locals state'),
                 IS_Refs := fmdrop varName (IS_Refs state') \<rparr>)"

(* Bind a const local variable to a value, in a fresh store cell. Used for the
   variable of a Let or a Quantifier, a Var parameter, and a Ref declaration
   whose base is read-only (which copies the value). *)
fun bind_const_local :: "string \<Rightarrow> CoreValue \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState" where
  "bind_const_local varName val state =
    (bind_local varName val state)
      \<lparr> IS_ConstLocals := finsert varName (IS_ConstLocals state) \<rparr>"

(* Bind a non-const local variable to a value, in a fresh store cell. Used for
   the variable of an Obtain, and (through bind_var_local) of a Var
   declaration. The name is removed from IS_ConstLocals in case it was
   previously a const local (now shadowed by this fresh non-const binding). *)
fun bind_mutable_local :: "string \<Rightarrow> CoreValue \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState" where
  "bind_mutable_local varName val state =
    (bind_local varName val state)
      \<lparr> IS_ConstLocals := fminus (IS_ConstLocals state) {|varName|} \<rparr>"

(* Bind the variable of a Var declaration (CoreStmt_VarDecl, CoreStmt_VarDeclCall)
   that is executed in the given mode. In NotGhost mode the new cell becomes
   an owner (see IS_Owned). *)
fun bind_var_local :: "GhostOrNot \<Rightarrow> string \<Rightarrow> CoreValue \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState" where
  "bind_var_local mode varName val state =
    (if mode = NotGhost
     then (bind_mutable_local varName val state)
            \<lparr> IS_Owned := finsert (length (IS_Store state)) (IS_Owned state) \<rparr>
     else bind_mutable_local varName val state)"

(* Bind a name as a ref to an existing store location (an address and a path
   into the value stored there). Used for a Ref parameter, and a Ref
   declaration whose base is writable (which aliases the base). The name is
   dropped from IS_Locals and IS_ConstLocals so that the new ref properly
   shadows any previous binding with the same name. *)
fun bind_ref :: "string \<Rightarrow> (nat \<times> LValuePath list) \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState" where
  "bind_ref varName addrAndPath state =
    state \<lparr> IS_Locals := fmdrop varName (IS_Locals state),
            IS_Refs := fmupd varName addrAndPath (IS_Refs state),
            IS_ConstLocals := fminus (IS_ConstLocals state) {|varName|} \<rparr>"

(* Restore scope after exiting a block:
   - old_state: the state before entering the scope
   - new_state: the state after executing the inner scope
   Returns: new_state with locals/refs restored and store truncated. The
   type arguments, the ghost mode, the decreases-entries and the owners of
   the old state are put back too. *)
fun restore_scope :: "'w InterpState \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState" where
  "restore_scope old_state new_state =
    new_state \<lparr> IS_Locals := IS_Locals old_state,
                IS_Refs := IS_Refs old_state,
                IS_ConstLocals := IS_ConstLocals old_state,
                IS_TyArgs := IS_TyArgs old_state,
                IS_Ghost := IS_Ghost old_state,
                IS_Decreases := IS_Decreases old_state,
                IS_Store := take (length (IS_Store old_state)) (IS_Store new_state),
                IS_Owned := IS_Owned old_state \<rparr>"

(* Exchange values at two lvalue locations *)
fun perform_swap :: "'w InterpState \<Rightarrow> (nat \<times> LValuePath list) \<Rightarrow> (nat \<times> LValuePath list) \<Rightarrow> InterpError + 'w InterpState" where
  "perform_swap state (addr1, path1) (addr2, path2) =
    (case get_value_at_path (IS_Store state ! addr1) path1 of
      Inl err \<Rightarrow> Inl err
    | Inr val1 \<Rightarrow>
        (case get_value_at_path (IS_Store state ! addr2) path2 of
          Inl err \<Rightarrow> Inl err
        | Inr val2 \<Rightarrow>
            \<comment> \<open>Perform the first update and continue from the resulting store, so that
                if addr1 = addr2 the second update sees the first update's result.\<close>
            (case update_value_at_path (IS_Store state ! addr1) path1 val2 of
              Inl err \<Rightarrow> Inl err
            | Inr new_val1 \<Rightarrow>
                (let store1 = (IS_Store state)[addr1 := new_val1] in
                case update_value_at_path (store1 ! addr2) path2 val1 of
                  Inl err \<Rightarrow> Inl err
                | Inr new_val2 \<Rightarrow>
                    Inr (state \<lparr> IS_Store := store1[addr2 := new_val2] \<rparr>)))))"


(* ========================================================================== *)
(* Function call helpers *)
(* ========================================================================== *)

(* Get all Inr values from a list, drop Inl values *)
fun rights :: "('a + 'b) list \<Rightarrow> 'b list" where
  "rights [] = []"
| "rights (Inl _ # xs) = rights xs"
| "rights (Inr x # xs) = x # rights xs"

(* Determine whether a given name refers to a pure function (no Ref parameters) *)
fun is_pure_fun :: "'w InterpState \<Rightarrow> string \<Rightarrow> bool" where
  "is_pure_fun state fnName =
    (case fmlookup (IS_Functions state) fnName of
      Some funInfo \<Rightarrow> 
        (\<not> list_ex (\<lambda>(_, vr, _). vr = Ref) (IF_Args funInfo))
        \<and> (\<not> IF_Impure funInfo)
    | None \<Rightarrow> False)"

(* Add a single function argument to the state. *)
(* Takes: (parameter info, lvalue result, rvalue result) and current state
   Returns: updated state, or error
   The parameter's ghost flag is not used here. *)
fun process_one_arg :: "((string \<times> VarOrRef \<times> GhostOrNot)
                        \<times> (InterpError + (nat \<times> LValuePath list))
                        \<times> (InterpError + CoreValue))
                \<Rightarrow> InterpError + 'w InterpState
                \<Rightarrow> InterpError + 'w InterpState" where
  "process_one_arg _ (Inl err) = Inl err"
| "process_one_arg ((name, Var, _), _, Inr val) (Inr state) =
    Inr (bind_const_local name val state)"
| "process_one_arg ((name, Var, _), _, Inl err) _ = Inl err"
| "process_one_arg ((name, Ref, _), Inr (addr, path), Inr _) (Inr state) =
    Inr (bind_ref name (addr, path) state)"
| "process_one_arg ((name, Ref, _), Inl err, _) _ = Inl err"
| "process_one_arg ((name, Ref, _), _, Inl err) _ = Inl err"

(* Once an error has occurred, folding further arguments keeps it. *)
lemma fold_process_one_arg_error:
  "fold process_one_arg xs (Inl err) = Inl err"
  by (induct xs) simp_all

(* Apply extern function ref updates back to the store. *)
(* Takes list of ref lvalues and corresponding new values, returns updated state. *)
fun apply_ref_updates :: "'w InterpState \<Rightarrow> (nat \<times> LValuePath list) list \<Rightarrow> CoreValue list 
                            \<Rightarrow> InterpError + 'w InterpState" where
  "apply_ref_updates state [] [] = Inr state"
| "apply_ref_updates state ((addr, path) # rest_lvals) (newVal # rest_vals) =
    (case update_value_at_path (IS_Store state ! addr) path newVal of
      Inr updated_val \<Rightarrow>
        (let state' = state \<lparr> IS_Store := (IS_Store state)[addr := updated_val] \<rparr>
         in apply_ref_updates state' rest_lvals rest_vals)
    | Inl err \<Rightarrow> Inl err)"
| "apply_ref_updates _ _ _ = Inl TypeError"  (* mismatched list lengths *)


(* ========================================================================== *)
(* Default values *)
(* ========================================================================== *)

(* Extract the size of each Fixed dimension as an int list. If the input
   contains any non-Fixed dimension, the result is meaningless (only used in
   the all-Fixed branch of default_value). *)
fun fixed_dim_sizes :: "CoreDimension list \<Rightarrow> int list" where
  "fixed_dim_sizes [] = []"
| "fixed_dim_sizes (CoreDim_Fixed n # ds) = n # fixed_dim_sizes ds"
| "fixed_dim_sizes (_ # ds) = fixed_dim_sizes ds"

(* Compute the default value of a (ground) CoreType. Fuel is required
   because the recursion goes through datatype payload types substituted by
   the datatype's tyArgs, which need not be syntactically smaller than the
   input. Runs out-of-fuel with InsufficientFuel; encounters a CoreTy_Var
   with TypeError (statically impossible for a well-typed, ground input). *)
function default_value :: "nat \<Rightarrow> 'w InterpState \<Rightarrow> CoreType \<Rightarrow> InterpError + CoreValue"
  and default_value_list :: "nat \<Rightarrow> 'w InterpState \<Rightarrow> CoreType list \<Rightarrow> InterpError + CoreValue list"
where
  "default_value 0 _ _ = Inl InsufficientFuel"
| "default_value (Suc _) _ CoreTy_Bool = Inr (CV_Bool False)"
| "default_value (Suc _) _ (CoreTy_FiniteInt sign bits) = Inr (CV_FiniteInt sign bits 0)"
| "default_value (Suc fuel) state (CoreTy_Record flds) =
    (case default_value_list fuel state (map snd flds) of
      Inl err \<Rightarrow> Inl err
    | Inr vals \<Rightarrow> Inr (CV_Record (zip (map fst flds) vals)))"
| "default_value (Suc fuel) state (CoreTy_Datatype dtName tyArgs) =
    (case fmlookup (IS_DataCtorsByType state) dtName of
      Some (ctorName # _) \<Rightarrow>
        (case fmlookup (IS_DataCtors state) ctorName of
          None \<Rightarrow> Inl TypeError
        | Some (_, tyvars, payloadTy) \<Rightarrow>
            if length tyvars = length tyArgs then
              let subst = fmap_of_list (zip tyvars tyArgs);
                  substPayloadTy = apply_subst subst payloadTy in
              (case default_value fuel state substPayloadTy of
                Inl err \<Rightarrow> Inl err
              | Inr v \<Rightarrow> Inr (CV_Variant ctorName v))
            else Inl TypeError)
    | _ \<Rightarrow> Inl TypeError)"
| "default_value (Suc fuel) state (CoreTy_Array elemTy dims) =
    (if list_all (\<lambda>d. dim_category d = DimCat_Fixed) dims then
       let sizes = fixed_dim_sizes dims in
       (case default_value fuel state elemTy of
         Inl err \<Rightarrow> Inl err
       | Inr ev \<Rightarrow>
           Inr (CV_Array (allocatable_dims dims) sizes
                  (fmap_of_list (map (\<lambda>idx. (idx, ev)) (all_indices sizes)))))
     else
       Inr (CV_Array (allocatable_dims dims) (replicate (length dims) 0) fmempty))"
| "default_value (Suc _) _ CoreTy_MathInt = Inr (CV_Int 0)"
| "default_value (Suc _) _ CoreTy_MathReal = Inr (CV_Real 0)"
| "default_value (Suc _) _ (CoreTy_Var _) = Inl TypeError"

| "default_value_list 0 _ _ = Inl InsufficientFuel"
| "default_value_list (Suc _) _ [] = Inr []"
| "default_value_list (Suc fuel) state (ty # tys) =
    (case default_value fuel state ty of
      Inl err \<Rightarrow> Inl err
    | Inr v \<Rightarrow>
        (case default_value_list fuel state tys of
          Inl err \<Rightarrow> Inl err
        | Inr vs \<Rightarrow> Inr (v # vs)))"

  \<comment> \<open>The default value of an extern type has handle 0, modelling C's NULL.
     This is placed after the list clauses so that the existing clause numbering
     (default_value.simps, the induction rule's cases) is unchanged.\<close>
| "default_value (Suc _) _ (CoreTy_Extern n l) = Inr (CV_Extern n l 0)"

  by pat_completeness auto
termination by lexicographic_order


(* ========================================================================== *)
(* Allocated *)
(* ========================================================================== *)

(* Does a value currently hold allocated storage?
    - An array of type T[*] is allocated iff all of its sizes are non-zero.
    - Any other array, a record or a variant is allocated iff some component (element,
      field or payload) is.
    - Scalars are never allocated.
    - A value CV_Extern n l k of an extern type is decided by the allocation oracle, except
      in cases where the type already implies that the value is unallocated
      (l = CoreAlloc_Never, or l = CoreAlloc_IfNotDefault and k = 0); in such cases the
      oracle is "overruled" and we directly return False.
   Notes:
    - Recursion is on the value, so no fuel is needed.
    - We don't need to be told the value's type; in particular, we can tell whether an array
      has type T[*] by looking at its allocatable-flag.
    - Technically speaking, it is incorrect for us to give a definition of "allocated" on a
      T[]-array, because "allocated" is not even well-typed for such arrays. But a well-typed
      program will never evaluate "allocated" at an incomplete type, so this does not matter
      in practice. *)
function is_allocated :: "(string \<Rightarrow> CoreAllocLevel \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "is_allocated extAlloc (CV_Bool _) = False"
| "is_allocated extAlloc (CV_FiniteInt _ _ _) = False"
| "is_allocated extAlloc (CV_Int _) = False"
| "is_allocated extAlloc (CV_Real _) = False"
| "is_allocated extAlloc (CV_Record fieldValues) =
    list_ex (\<lambda>fld. is_allocated extAlloc (snd fld)) fieldValues"
| "is_allocated extAlloc (CV_Variant ctor payload) = is_allocated extAlloc payload"
| "is_allocated extAlloc (CV_Array allocatable sizes valuesMap) =
    (if allocatable
     then list_all (\<lambda>s. s \<noteq> 0) sizes
     else list_ex (\<lambda>idx. case fmlookup valuesMap idx of
                            Some v \<Rightarrow> is_allocated extAlloc v
                          | None \<Rightarrow> False)
                  (all_indices sizes))"
| "is_allocated extAlloc (CV_Extern n l k) =
    (case l of
       CoreAlloc_Never \<Rightarrow> False
     | CoreAlloc_IfNotDefault \<Rightarrow> k \<noteq> 0 \<and> extAlloc n l k
     | CoreAlloc_Unknown \<Rightarrow> extAlloc n l k)"
  by pat_completeness auto

termination is_allocated
proof (relation "measure (\<lambda>(extAlloc, val). size val)")
  show "wf (measure (\<lambda>(extAlloc, val). size val))" by simp
next
  \<comment> \<open>Record case: fld is a (name, value) pair of the record.\<close>
  fix extAlloc :: "string \<Rightarrow> CoreAllocLevel \<Rightarrow> nat \<Rightarrow> bool"
  fix fieldValues :: "(string \<times> CoreValue) list"
  fix fld :: "string \<times> CoreValue"
  assume "fld \<in> set fieldValues"
  hence "(fst fld, snd fld) \<in> set fieldValues" by simp
  hence "size (snd fld) < size (CV_Record fieldValues)"
    by (rule size_record_field)
  thus "((extAlloc, snd fld), extAlloc, CV_Record fieldValues)
        \<in> measure (\<lambda>(extAlloc, val). size val)"
    by simp
next
  \<comment> \<open>Variant case: payload is a direct subterm.\<close>
  fix extAlloc :: "string \<Rightarrow> CoreAllocLevel \<Rightarrow> nat \<Rightarrow> bool"
  fix ctor :: string
  fix payload :: CoreValue
  show "((extAlloc, payload), extAlloc, CV_Variant ctor payload)
        \<in> measure (\<lambda>(extAlloc, val). size val)"
    by simp
next
  \<comment> \<open>Array case: element found by lookup.\<close>
  fix extAlloc :: "string \<Rightarrow> CoreAllocLevel \<Rightarrow> nat \<Rightarrow> bool"
  fix allocatable :: bool
  fix sizes :: "int list"
  fix valuesMap :: "(int list, CoreValue) fmap"
  fix x :: "int list"
  fix x2 :: CoreValue
  assume "fmlookup valuesMap x = Some x2"
  hence "size x2 < size (CV_Array allocatable sizes valuesMap)"
    by (rule size_array_lookup)
  thus "((extAlloc, x2), extAlloc, CV_Array allocatable sizes valuesMap)
        \<in> measure (\<lambda>(extAlloc, val). size val)"
    by simp
qed

(* A record is allocated iff one of its field values is. *)
lemma is_allocated_Record:
  "is_allocated extAlloc (CV_Record flds) \<longleftrightarrow> (\<exists>v \<in> snd ` set flds. is_allocated extAlloc v)"
  by (auto simp: list_ex_iff)


(* ========================================================================== *)
(* Allocated values: no copies (value positions) and no leaks *)
(* ========================================================================== *)

(* Every subterm of a term or statement sits in a "place position" or in a "value
   position". In a place position, the enclosing construct only needs to know where
   the thing is; in a value position, it needs the contents, to store them somewhere
   else or to compute with them.

   Core has the following rules about value positions - note that these apply in NotGhost
   mode only (Ghost code can freely copy allocated values):

    R1. A value in a value position must not be allocated.
    R2. A term in a value position must not have incomplete type (this is what allows R1
        to be well-defined, since "allocated" is not defined at incomplete types; it is
        enforced by the typechecker, not the interpreter).
    R3. CoreTm_Default must not produce an allocated value, whatever position
        it is in.
    R4. A function called by executable code must not return an allocated value.
        This holds for an extern function as well as for one with a Core body.

   The rationale is that in compiled code, an "allocated" value contains an "owned" pointer
   to a heap block (like a unique_ptr in C++). A value position (might) copy its term, and
   copying an allocated value would lead to two pointers owning the same heap block, which
   would lead to memory bugs (e.g. double-free, use-after-free) later on.

   Violation of the rules results in a RuntimeError, signalling undefined behaviour.

   Value positions are marked in the interpreter below by a call to the function
   "value_position", which returns either the same value that was passed to it, or a
   RuntimeError if the rule R1 was violated.

   In executable code the operands of operators, index terms and conditions are
   scalars, so the check cannot fail there; it is applied all the same, so that
   every value position is visible in the text of the interpreter.

   CoreStmt_Return makes no check of its own: the returned value is checked when
   the call returns (R4, in call_body). *)
definition value_position ::
    "'w InterpState \<Rightarrow> InterpError + CoreValue \<Rightarrow> InterpError + CoreValue" where
  "value_position state r =
    (case r of
       Inr v \<Rightarrow> if IS_Ghost state = NotGhost
                   \<and> is_allocated (IS_ExternAlloc state) v
                then Inl RuntimeError else Inr v
     | Inl err \<Rightarrow> Inl err)"

(* The same check for a list of values, each of them in a value position. *)
definition value_position_list ::
    "'w InterpState \<Rightarrow> InterpError + CoreValue list \<Rightarrow> InterpError + CoreValue list" where
  "value_position_list state r =
    (case r of
       Inr vs \<Rightarrow> if IS_Ghost state = NotGhost
                    \<and> list_ex (is_allocated (IS_ExternAlloc state)) vs
                 then Inl RuntimeError else Inr vs
     | Inl err \<Rightarrow> Inl err)"

(* Two further rules keep an allocated value from being lost. They, too, apply in
   NotGhost mode only, and a violation is a RuntimeError:

    L1. A cell made by a Var declaration that was executed in NotGhost mode (an "owner",
        IS_Owned) must not hold an allocated value when its scope ends.
    L2. The value that an assignment replaces must not be allocated.

   The write-back of the Ref arguments of an extern function is not checked (that is
   how an extern function frees memory).
*)

(* The check for rule L1. Returns True when the exit would drop an owner that holds an
   allocated value. (old_state: the state before the scope was entered; new_state: the
   state at its end). *)
definition scope_leaks :: "'w InterpState \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "scope_leaks old_state new_state \<longleftrightarrow>
    (\<exists>a. a |\<in>| IS_Owned new_state
         \<and> length (IS_Store old_state) \<le> a \<and> a < length (IS_Store new_state)
         \<and> is_allocated (IS_ExternAlloc new_state) (IS_Store new_state ! a))"

(* A wrapper around restore_scope that checks rule L1 (scope_leaks) before closing the
   scope. *)
definition leave_scope :: "'w InterpState \<Rightarrow> 'w InterpState \<Rightarrow> InterpError + 'w InterpState" where
  "leave_scope old_state new_state =
    (if scope_leaks old_state new_state then Inl RuntimeError
     else Inr (restore_scope old_state new_state))"

(* The check for rule L2. "r" is the result of reading the LHS of the assignment.
   - If reading the LHS fails, then writing to it would fail too, so we propagate
     the error.
   - If the LHS has an allocated value (and we are in NotGhost mode) then raise a
     RuntimeError.
   - Otherwise, continue normally. *)
definition overwrite_error ::
    "'w InterpState \<Rightarrow> InterpError + CoreValue \<Rightarrow> InterpError option" where
  "overwrite_error state r =
    (case r of
       Inr v \<Rightarrow> if IS_Ghost state = NotGhost
                   \<and> is_allocated (IS_ExternAlloc state) v
                then Some RuntimeError else None
     | Inl err \<Rightarrow> Some err)"


(* See also CoreInterpLemmas.thy for lemmas about value_position, value_position_list
   and overwrite_error. *)


(* ========================================================================== *)
(* Casting *)
(* ========================================================================== *)

(* Apply a cast to a value.
    - RuntimeError if the cast fails (overflow for casts to a finite integer type;
      array's runtime size doesn't match for array casts to CoreDim_Fixed).
    - TypeError if the cast itself is invalid (only array or numeric targets are allowed,
      and for array casts, T[]/T[n] to T[*] is illegal).
    - Otherwise: successful cast, returns the new value.
   A real cast to an integer type (finite or int) rounds downwards (towards minus
   infinity), i.e. takes the floor, before any range check. All other numeric
   casts leave the numerical value unchanged.
   An array cast simply sets the array's allocatable flag appropriately for the new
   type. *)
fun cast_value :: "CoreType \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "cast_value (CoreTy_FiniteInt sign bits) (CV_FiniteInt _ _ i) =
     (if int_fits sign bits i then Inr (CV_FiniteInt sign bits i)
      else Inl RuntimeError)"
| "cast_value (CoreTy_FiniteInt sign bits) (CV_Int i) =
     (if int_fits sign bits i then Inr (CV_FiniteInt sign bits i)
      else Inl RuntimeError)"
| "cast_value (CoreTy_FiniteInt sign bits) (CV_Real r) =
     (if int_fits sign bits \<lfloor>r\<rfloor> then Inr (CV_FiniteInt sign bits \<lfloor>r\<rfloor>)
      else Inl RuntimeError)"
| "cast_value (CoreTy_FiniteInt _ _) _ = Inl TypeError"
| "cast_value CoreTy_MathInt (CV_FiniteInt _ _ i) = Inr (CV_Int i)"
| "cast_value CoreTy_MathInt (CV_Int i) = Inr (CV_Int i)"
| "cast_value CoreTy_MathInt (CV_Real r) = Inr (CV_Int \<lfloor>r\<rfloor>)"
| "cast_value CoreTy_MathInt _ = Inl TypeError"
| "cast_value CoreTy_MathReal (CV_FiniteInt _ _ i) = Inr (CV_Real (of_int i))"
| "cast_value CoreTy_MathReal (CV_Int i) = Inr (CV_Real (of_int i))"
| "cast_value CoreTy_MathReal (CV_Real r) = Inr (CV_Real r)"
| "cast_value CoreTy_MathReal _ = Inl TypeError"
| "cast_value (CoreTy_Array _ dims) (CV_Array allocatable sizes elems) =
     (if allocatable_dims dims \<and> \<not> allocatable then Inl TypeError
      else if sizes_match_dims sizes dims then Inr (CV_Array (allocatable_dims dims) sizes elems)
      else Inl RuntimeError)"
| "cast_value (CoreTy_Array _ _) _ = Inl TypeError"
| "cast_value _ _ = Inl TypeError"

(* Apply an optional cast to a value (used for the return value of an
   impure call on the rhs of VarDeclCall / AssignCall). None passes the value
   through; Some t casts to t as for CoreTm_Cast. *)
fun apply_cast_opt :: "CoreType option \<Rightarrow> CoreValue \<Rightarrow> InterpError + CoreValue" where
  "apply_cast_opt None v = Inr v"
| "apply_cast_opt (Some t) v = cast_value t v"


(* ========================================================================== *)
(* Helpers for Quantifier and Obtain *)
(* ========================================================================== *)

(* The set of all values of a (ground) type; this is what a quantified variable
   of that type ranges over.
   Whether a value has a ground type depends only on the datatype tables of the
   type environment (value_has_type reads nothing else), so "any environment
   that has the state's tables" picks out a single set. *)
definition values_of_type :: "'w InterpState \<Rightarrow> CoreType \<Rightarrow> CoreValue set" where
  "values_of_type state ty =
    {v. \<exists>env. TE_Datatypes env = IS_Datatypes state
             \<and> TE_DataCtors env = IS_DataCtors state
             \<and> value_has_type env v ty}"

(* The result of f at the least fuel where it is not InsufficientFuel, or
   InsufficientFuel if there is no such fuel. *)
definition converged :: "(nat \<Rightarrow> InterpError + 'a) \<Rightarrow> InterpError + 'a" where
  "converged f =
    (if \<exists>m. f m \<noteq> Inl InsufficientFuel
     then f (LEAST m. f m \<noteq> Inl InsufficientFuel)
     else Inl InsufficientFuel)"

(* Given a set of values, and an "evaluation function", return None if all values
   evaluate to Inr b (with b boolean), or an error otherwise.

   This is used when interpreting a quantifier term, "forall (x:ty) e" or
   "exists (x:ty) e", or for "obtain" statements. The argument "vals" represents all
   values of type "ty", and the function "r" represents evaluating the expression "e"
   with "x" bound to that value.

   The error InsufficientFuel takes priority over all other errors. Otherwise,
   an instance that is still out of fuel could turn into an error at greater depth
   and change the answer, breaking fuel monotonicity.

   After that, TypeError takes priority over RuntimeError. TypeError can result from
   some instance returning Inl TypeError, or some instance returning Inr x where x
   is not CV_Bool.
*)
definition instances_error ::
    "CoreValue set \<Rightarrow> (CoreValue \<Rightarrow> InterpError + CoreValue) \<Rightarrow> InterpError option" where
  "instances_error vals r =
    (if \<exists>v \<in> vals. r v = Inl InsufficientFuel then Some InsufficientFuel
     else if \<exists>v \<in> vals. r v = Inl TypeError \<or> (\<exists>w. r v = Inr w \<and> (\<forall>b. w \<noteq> CV_Bool b))
          then Some TypeError
     else if \<exists>v \<in> vals. r v = Inl RuntimeError then Some RuntimeError
     else None)"

(* Evaluate a quantifier term, "forall x:ty e" or "exists x:ty e", given the set of
   all values of type "ty", and a function that evaluates "e" given a value for "x". *)
definition eval_quantifier ::
    "Quantifier \<Rightarrow> CoreValue set \<Rightarrow> (CoreValue \<Rightarrow> InterpError + CoreValue)
      \<Rightarrow> InterpError + CoreValue" where
  "eval_quantifier quant vals r =
    \<comment> \<open>Check for error using instances_error.\<close>
    (case instances_error vals r of
      Some err \<Rightarrow> Inl err
    | None \<Rightarrow>
        \<comment> \<open>Since instances_error returned None, we know that `r v` is either CV_Bool True
           or CV_False for every v \<in> vals, so we can evaluate the quantifier using a HOL
           \<forall> or \<exists> expression.\<close>
        Inr (CV_Bool (case quant of
               Quant_Forall \<Rightarrow> (\<forall>v \<in> vals. r v = Inr (CV_Bool True))
             | Quant_Exists \<Rightarrow> (\<exists>v \<in> vals. r v = Inr (CV_Bool True)))))"

(* Choose a value satisfying the condition of an Obtain, given the tag of the
   Obtain and the result of the condition at each value of the domain. It is a
   RuntimeError if there is no such value.

   The value chosen depends only on the tag and on the set of values that
   satisfy the condition. So an Obtain that runs twice with equivalent
   conditions gives the same value, but two Obtains with different tags may
   give different values, even when their types and conditions are the same. *)
definition choose_witness ::
    "Location \<Rightarrow> CoreValue set \<Rightarrow> (CoreValue \<Rightarrow> InterpError + CoreValue)
      \<Rightarrow> InterpError + CoreValue" where
  "choose_witness loc vals r =
    (case instances_error vals r of
      Some err \<Rightarrow> Inl err
    | None \<Rightarrow>
        if \<exists>v \<in> vals. r v = Inr (CV_Bool True)
        then Inr (snd (SOME (l, v). l = loc \<and> v \<in> vals \<and> r v = Inr (CV_Bool True)))
        else Inl RuntimeError)"

(* Given the values of a list of conditions (the invariants of a loop, or the
   preconditions or postconditions of a function), return None if all of them
   are true, or an error otherwise. A false condition is a RuntimeError, and a
   non-boolean condition is a TypeError. *)
definition conditions_error :: "CoreValue list \<Rightarrow> InterpError option" where
  "conditions_error vals =
    (if \<exists>v \<in> set vals. \<forall>b. v \<noteq> CV_Bool b then Some TypeError
     else if CV_Bool False \<in> set vals then Some RuntimeError
     else None)"


(* ========================================================================== *)
(* Decreases-terms *)
(* ========================================================================== *)

(* Check a decreases-value for validity. 

   Negative MathInts are rejected with a RuntimeError. (The integers are not well-ordered,
   so this is the convention under which a decreases-value is bounded below.)

   Values of an invalid decreases type (e.g. variants, arrays), or out-of-range
   FiniteInts, are rejected with a TypeError. (This cannot occur in a well-typed program.)

   The check descends recursively into record fields.

   Not to be confused with decreases_error, which is the check that the value actually
   decreased.
*)
function decreases_value_error :: "CoreValue \<Rightarrow> InterpError option"
and decreases_fields_error :: "(string \<times> CoreValue) list \<Rightarrow> InterpError option" where
  "decreases_value_error (CV_Bool _) = None"
| "decreases_value_error (CV_FiniteInt sign bits i) =
    (if int_fits sign bits i then None else Some TypeError)"
| "decreases_value_error (CV_Int i) = (if i < 0 then Some RuntimeError else None)"
| "decreases_value_error (CV_Record flds) = decreases_fields_error flds"
| "decreases_value_error (CV_Variant _ _) = Some TypeError"
| "decreases_value_error (CV_Array _ _ _) = Some TypeError"
| "decreases_value_error (CV_Real _) = Some TypeError"

| "decreases_fields_error [] = None"
| "decreases_fields_error ((_, v) # flds) =
    (case decreases_value_error v of
       Some err \<Rightarrow> Some err
     | None \<Rightarrow> decreases_fields_error flds)"

  \<comment> \<open>Placed last so that the existing clause numbering is unchanged.\<close>
| "decreases_value_error (CV_Extern _ _ _) = Some TypeError"
  by pat_completeness auto

termination decreases_value_error
  by (relation "measure (case_sum (\<lambda>v. Suc (size v)) (\<lambda>flds. size (CV_Record flds)))") auto


(* This predicate says that two decreases-values have the same shape: both are bools,
   both finite integers (of any sign and width), both mathematical integers, or both
   records with equally many fields of the same shapes, in order. *)
function (sequential) same_shape :: "CoreValue \<Rightarrow> CoreValue \<Rightarrow> bool"
and same_shapes :: "(string \<times> CoreValue) list \<Rightarrow> (string \<times> CoreValue) list \<Rightarrow> bool" where
  "same_shape (CV_Bool _) (CV_Bool _) = True"
| "same_shape (CV_FiniteInt _ _ _) (CV_FiniteInt _ _ _) = True"
| "same_shape (CV_Int _) (CV_Int _) = True"
| "same_shape (CV_Record flds1) (CV_Record flds2) = same_shapes flds1 flds2"
| "same_shape _ _ = False"

| "same_shapes [] [] = True"
| "same_shapes ((_, a) # flds1) ((_, b) # flds2) = (same_shape a b \<and> same_shapes flds1 flds2)"
| "same_shapes _ _ = False"
  by pat_completeness auto

termination same_shape
  by (relation "measure (case_sum (\<lambda>(a, b). Suc (size a))
                                  (\<lambda>(flds1, flds2). size (CV_Record flds1)))") auto

(* Lexicographic comparison of two decreases-values: false is below true,
   integers are ordered as usual, records are compared field by field. *)
function (sequential) decreases_lex :: "CoreValue \<Rightarrow> CoreValue \<Rightarrow> bool"
and decreases_fields_lex :: "(string \<times> CoreValue) list \<Rightarrow> (string \<times> CoreValue) list \<Rightarrow> bool" where
  "decreases_lex (CV_Bool a) (CV_Bool b) = (\<not> a \<and> b)"
| "decreases_lex (CV_FiniteInt _ _ a) (CV_FiniteInt _ _ b) = (a < b)"
| "decreases_lex (CV_Int a) (CV_Int b) = (a < b)"
| "decreases_lex (CV_Record flds1) (CV_Record flds2) = decreases_fields_lex flds1 flds2"
| "decreases_lex _ _ = False"

| "decreases_fields_lex ((_, a) # flds1) ((_, b) # flds2) =
    (decreases_lex a b \<or> (a = b \<and> decreases_fields_lex flds1 flds2))"
| "decreases_fields_lex _ _ = False"
  by pat_completeness auto

termination decreases_lex
  by (relation "measure (case_sum (\<lambda>(a, b). Suc (size a))
                                  (\<lambda>(flds1, flds2). size (CV_Record flds1)))") auto


(* The ordering used for decreases-values.
   Values of the same shape are compared by decreases_lex, and values of different shape
   are never ordered.
   On values that pass decreases_value_error, this is a well-founded ordering
   (decreases_lt_wf, DecreasesOrder.thy).
*)
definition decreases_lt :: "CoreValue \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "decreases_lt v u = (same_shape v u \<and> decreases_lex v u)"


(* Compare a new decreases-value with the previous one.
   Returns Some RuntimeError if the value didn't decrease, or None otherwise.
   Also returns None if there is nothing to compare (a function with no active call,
   or no decreases-term at all). 

   Not to be confused with decreases_value_error, which is checking whether a
   decreases-value is itself valid (e.g., not a negative MathInt).
*)
fun decreases_error :: "DecreasesEntry option \<Rightarrow> CoreValue option \<Rightarrow> InterpError option" where
  "decreases_error _ None = None"
| "decreases_error None (Some newVal) = None"
| "decreases_error (Some DE_Bottom) (Some newVal) = Some RuntimeError"
| "decreases_error (Some (DE_Value oldVal)) (Some newVal) =
    (if decreases_lt newVal oldVal then None else Some RuntimeError)"

lemma decreases_error_SomeD:
  "decreases_error entry newVal = Some err \<Longrightarrow> err = RuntimeError"
  by (cases "(entry, newVal)" rule: decreases_error.cases) (auto split: if_splits)


(* Evaluate an optional decreases-term with the given term evaluator, and
   check it is a valid decreases-value (using decreases_value_error), e.g. not
   a negative MathInt.
   (This was not included in the main interpreter mutual induction because doing
   so would have impacted a lot of existing proofs.) *)
fun eval_decreases :: "(CoreTerm \<Rightarrow> InterpError + CoreValue) \<Rightarrow> CoreTerm option
    \<Rightarrow> InterpError + CoreValue option" where
  "eval_decreases ev None = Inr None"
| "eval_decreases ev (Some decrTm) =
    (case ev decrTm of
       Inl err \<Rightarrow> Inl err
     | Inr v \<Rightarrow> (case decreases_value_error v of
                  Some err \<Rightarrow> Inl err
                | None \<Rightarrow> Inr (Some v)))"

(* The evaluator is only ever applied to the decreases-term itself. This
   congruence rule lets the interpreter below pass itself, partially applied,
   to eval_decreases. *)
lemma eval_decreases_cong [fundef_cong]:
  assumes "decr = decr'"
    and "\<And>tm. decr' = Some tm \<Longrightarrow> ev tm = ev' tm"
  shows "eval_decreases ev decr = eval_decreases ev' decr'"
  using assms by (cases decr') simp_all

lemma eval_decreases_Inl:
  "eval_decreases ev decr = Inl err \<Longrightarrow>
   \<exists>tm. decr = Some tm
        \<and> (ev tm = Inl err \<or> (\<exists>v. ev tm = Inr v \<and> decreases_value_error v = Some err))"
  by (cases decr) (auto split: sum.splits option.splits)


(* Make the decreases check for a call of fnName. The state st is the one in which
   the arguments are bound.
   On success: returns Inr with the value of the decreases-term, or None if there isn't a
   decreases-term.
   On failure: returns Inl RuntimeError if the value didn't decrease or was invalid (e.g.
   negative MathInt), or Inl TypeError (type error, impossible in well-typed programs). 
*)
definition call_decreases ::
    "('w InterpState \<Rightarrow> CoreTerm \<Rightarrow> InterpError + CoreValue) \<Rightarrow> string \<Rightarrow> CoreTerm option
     \<Rightarrow> 'w InterpState \<Rightarrow> InterpError + CoreValue option" where
  "call_decreases ev fnName decr st =
    (case decr of
       None \<Rightarrow> Inr None
     | Some _ \<Rightarrow>
         \<comment> \<open>If the previous decreases-value is 'bottom', then it cannot decrease,
            so return RuntimeError immediately. This arises when a decreases-term
            calls its own function (directly or indirectly).\<close>
         if fmlookup (IS_Decreases st) fnName = Some DE_Bottom then Inl RuntimeError
         else
           \<comment> \<open>Evaluate the decreases-term in the state (in Ghost mode), temporarily
              setting the function's own entry to DE_Bottom\<close>
           (case eval_decreases
                   (ev (st \<lparr> IS_Ghost := Ghost,
                             IS_Decreases := fmupd fnName DE_Bottom (IS_Decreases st) \<rparr>))
                   decr of
              Inl err \<Rightarrow> Inl err
            | Inr m \<Rightarrow>
                \<comment> \<open>Check that the value did actually decrease.\<close>
                (case decreases_error (fmlookup (IS_Decreases st) fnName) m of
                   Some err \<Rightarrow> Inl err
                 | None \<Rightarrow> Inr m)))"

lemma call_decreases_None [simp]: "call_decreases ev fnName None st = Inr None"
  by (simp add: call_decreases_def)

(* The evaluator is only ever applied to the decreases-term itself. *)
lemma call_decreases_cong [fundef_cong]:
  assumes "fnName = fnName'" and "decr = decr'" and "st = st'"
    and "\<And>tm s. decr' = Some tm \<Longrightarrow> ev s tm = ev' s tm"
  shows "call_decreases ev fnName decr st = call_decreases ev' fnName' decr' st'"
proof (cases decr')
  case None
  with assms(2) show ?thesis by simp
next
  case (Some tm)
  have "\<And>s. eval_decreases (ev s) decr' = eval_decreases (ev' s) decr'"
    by (rule eval_decreases_cong[OF refl]) (use assms(4) in blast)
  with Some assms(1-3) show ?thesis by (simp add: call_decreases_def)
qed

(* See CoreInterpLemmas.thy for: call_decreases_InrD, call_decreases_InlD *)


(* Store the latest decreases-value for function fnName into the state.
   Used when entering the function.
   If there was no decreases-term, the state is left unchanged. *)
fun update_decreases_entry ::
    "string \<Rightarrow> CoreValue option \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpState" where
  "update_decreases_entry fnName None st = st"
| "update_decreases_entry fnName (Some v) st =
    st \<lparr> IS_Decreases := fmupd fnName (DE_Value v) (IS_Decreases st) \<rparr>"

(* update_decreases_entry changes no other field. *)
lemma update_decreases_entry_fields [simp]:
  "IS_Globals (update_decreases_entry fnName m st) = IS_Globals st"
  "IS_Locals (update_decreases_entry fnName m st) = IS_Locals st"
  "IS_Refs (update_decreases_entry fnName m st) = IS_Refs st"
  "IS_Store (update_decreases_entry fnName m st) = IS_Store st"
  "IS_ConstLocals (update_decreases_entry fnName m st) = IS_ConstLocals st"
  "IS_TyArgs (update_decreases_entry fnName m st) = IS_TyArgs st"
  "IS_Ghost (update_decreases_entry fnName m st) = IS_Ghost st"
  "IS_Datatypes (update_decreases_entry fnName m st) = IS_Datatypes st"
  "IS_DataCtors (update_decreases_entry fnName m st) = IS_DataCtors st"
  "IS_DataCtorsByType (update_decreases_entry fnName m st) = IS_DataCtorsByType st"
  "IS_Functions (update_decreases_entry fnName m st) = IS_Functions st"
  "IS_World (update_decreases_entry fnName m st) = IS_World st"
  "IS_ExternAlloc (update_decreases_entry fnName m st) = IS_ExternAlloc st"
  by (cases m; simp)+

(* See CoreInterpLemmas.thy for: process_one_arg_update_decreases_entry,
   fold_process_one_arg_update_decreases_entry. *)


(* ========================================================================== *)
(* Function contracts *)
(* ========================================================================== *)

(* Pre- and post-condition terms have free variables: arg@@i for preconditions, and
   arg@@i, old@@i and return for postconditions.
   To evaluate a pre- or post-condition, we therefore need to construct a state containing these
   variables. We do this by starting from the "cleared state" produced by interp_function_call, and
   then adding the new variables one by one, by means of calls to process_one_arg.
   The arguments to be passed to process_one_arg are calculated by the functions "contract_pre_args"
   and "contract_post_args", defined below. *)

(* For a precondition: the list needs to contain one item per function argument, to represent
   each arg@@i variable. This is straightforward: we can use the same `refResults` and `varResults`
   that were used to generate the pre-call state; we just need to install them under different
   names (arg@@i, instead of the actual names from IF_Args). *)
definition contract_pre_args ::
    "(string \<times> VarOrRef \<times> GhostOrNot) list \<Rightarrow> (InterpError + (nat \<times> LValuePath list)) list
     \<Rightarrow> (InterpError + CoreValue) list
     \<Rightarrow> ((string \<times> VarOrRef \<times> GhostOrNot) \<times> (InterpError + (nat \<times> LValuePath list))
          \<times> (InterpError + CoreValue)) list" where
  "contract_pre_args args refResults valResults =
     zip (zip (contract_arg_names (length args)) (map snd args))
         (zip refResults valResults)"

(* For a postcondition: it is a little more complicated. We need to create list entries not only
   for arg@@i (which now represents the value 'after' the call), but old@@i (the values before the
   call) and return (the function return value) as well. *)
definition contract_post_args ::
    "(string \<times> VarOrRef \<times> GhostOrNot) list \<Rightarrow> (InterpError + (nat \<times> LValuePath list)) list
     \<Rightarrow> (InterpError + CoreValue) list \<Rightarrow> CoreValue
     \<Rightarrow> ((string \<times> VarOrRef \<times> GhostOrNot) \<times> (InterpError + (nat \<times> LValuePath list))
          \<times> (InterpError + CoreValue)) list" where
  "contract_post_args args refResults valResults retVal =
     \<comment> \<open>First, we need the argument names (arg@@i, old@@i, return), which come from
        contract_post_names.\<close>
     zip (zip (contract_post_names (length args))
              \<comment> \<open>Next, we need the VarOrRef flag for each argument. arg@@i retains its flag
                 from the original declaration; old@@i and return are always Var. (Each
                 comes with a ghost flag, which process_one_arg does not use.)\<close>
              (map snd args @ replicate (Suc (length args)) (Var, Ghost)))
         \<comment> \<open>Now we pass the 'address and lvalue path' for each argument. This is only relevant for
            Ref arguments (process_one_arg ignores it for Var arguments), and it can be taken
            directly from refResults (this was computed before the call, but that's OK, because
            the addresses and paths haven't changed since then). For the old@@i and return
            arguments, which are Var, no address or path is needed, so we can just pass a dummy
            error value.\<close>
         (zip (refResults @ replicate (Suc (length args)) (Inl TypeError))
              \<comment> \<open>Finally, we need the 'value' for each argument. This is only really relevant for
                 Var arguments, and the values of those don't change across the call, hence the
                 duplicated `valResults` below (i.e. arg@@i = old@@i for each i, for Var arguments).
                 The retVal follows afterwards.\<close>
              (valResults @ valResults @ [Inr retVal]))"

(* Check a list of pre- or post-conditions of a function.

   The inputs are an evaluator function (interp_term_list, partially applied to
   depth and fuel); a list of contract terms to be checked; and the argument tuples
   (contract_pre_args or contract_post_args).

   The function evaluates all the terms and checks the result, returning None
   if all conditions hold, or the error otherwise. *)
definition check_conditions ::
    "('w InterpState \<Rightarrow> CoreTerm list \<Rightarrow> InterpError + CoreValue list) \<Rightarrow> CoreTerm list
     \<Rightarrow> ((string \<times> VarOrRef \<times> GhostOrNot) \<times> (InterpError + (nat \<times> LValuePath list))
          \<times> (InterpError + CoreValue)) list
     \<Rightarrow> 'w InterpState \<Rightarrow> InterpError option" where
  "check_conditions ev tms args st =
    (if tms = [] then None
     else case fold process_one_arg args (Inr st) of
            Inl err \<Rightarrow> Some err
          | Inr st' \<Rightarrow>
              (case ev st' tms of
                 Inl err \<Rightarrow> Some err
               | Inr vals \<Rightarrow> conditions_error vals))"

(* The evaluator is only ever applied to the conditions themselves. *)
lemma check_conditions_cong:
  assumes "tms = tms'" and "args = args'" and "st = st'"
    and "\<And>s. ev s tms' = ev' s tms'"
  shows "check_conditions ev tms args st = check_conditions ev' tms' args' st'"
proof (cases "fold process_one_arg args' (Inr st')")
  case (Inl err)
  then show ?thesis using assms(1-3) by (simp add: check_conditions_def)
next
  case (Inr s)
  have "ev s tms' = ev' s tms'" by (rule assms(4))
  with Inr show ?thesis using assms(1-3) by (simp add: check_conditions_def)
qed

lemma check_conditions_Nil [simp]: "check_conditions ev [] args st = None"
  by (simp add: check_conditions_def)

(* This wrapper adds pre- and post-condition checks to a function call
   (see also interp_function_call).

   Inputs: 
    - ev: term-list evaluator (interp_term_list, partially applied to fuel and depth)
    - fnName, m: the name of the function, and the result of its decreases check
        (call_decreases)
    - f: the InterpFun to be called
    - refResults, valResults: term arguments (already evaluated)
    - calleeTyArgs: type arguments
    - clearedState: the "cleared state" (the initial state before the call, with the
        calling frame's local variables removed)
    - bodyResult: the result of running the function body

   We first check all the preconditions of f, in the cleared state (but with Ghost mode set
   and with fnName's decreases-entry updated). If any fail, the error is returned as the
   result, and bodyResult is not used.

   Otherwise, if bodyResult was successful, the postconditions are checked, in an appropriate
   state (based on the bodyResult). If any postcondition fails, the error is returned as the
   result.

   Otherwise, bodyResult is returned, as if the contracts weren't there at all. *)
definition checked_call ::
    "('w InterpState \<Rightarrow> CoreTerm list \<Rightarrow> InterpError + CoreValue list)
     \<Rightarrow> string \<Rightarrow> CoreValue option \<Rightarrow> 'w InterpFun
     \<Rightarrow> (InterpError + (nat \<times> LValuePath list)) list \<Rightarrow> (InterpError + CoreValue) list
     \<Rightarrow> (string, CoreType) fmap \<Rightarrow> 'w InterpState
     \<Rightarrow> InterpError + ('w InterpState \<times> CoreValue)
     \<Rightarrow> InterpError + ('w InterpState \<times> CoreValue)" where
  "checked_call ev fnName m f refResults valResults calleeTyArgs clearedState bodyResult =
    (case check_conditions ev (IF_Requires f)
            (contract_pre_args (IF_Args f) refResults valResults)
            (update_decreases_entry fnName m (clearedState \<lparr> IS_Ghost := Ghost \<rparr>)) of
       Some err \<Rightarrow> Inl err
     | None \<Rightarrow>
         (case bodyResult of
            Inl err \<Rightarrow> Inl err
          | Inr (newState, retVal) \<Rightarrow>
              (case check_conditions ev (IF_Ensures f)
                      (contract_post_args (IF_Args f) refResults valResults retVal)
                      (update_decreases_entry fnName m
                         (newState \<lparr> IS_Locals := fmempty,
                                     IS_Refs := fmempty,
                                     IS_ConstLocals := {||},
                                     IS_TyArgs := calleeTyArgs,
                                     IS_Ghost := Ghost \<rparr>)) of
                 Some err \<Rightarrow> Inl err
               | None \<Rightarrow> Inr (newState, retVal))))"

(* The evaluator is only ever applied to the contract. This congruence rule
   lets the interpreter below pass interp_term_list, partially applied, to
   checked_call. (The order of the premises fixes the order of the induction
   hypotheses of the interpreter: the body first, then the preconditions, then
   the postconditions.) *)
lemma checked_call_cong [fundef_cong]:
  assumes "f = f'" and "refResults = refResults'" and "valResults = valResults'"
    and "calleeTyArgs = calleeTyArgs'" and "clearedState = clearedState'"
    and "bodyResult = bodyResult'"
    and "\<And>s. ev s (IF_Requires f') = ev' s (IF_Requires f')"
    and "\<And>s. ev s (IF_Ensures f') = ev' s (IF_Ensures f')"
    and "fnName = fnName'" and "m = m'"
  shows "checked_call ev fnName m f refResults valResults calleeTyArgs clearedState bodyResult
         = checked_call ev' fnName' m' f' refResults' valResults' calleeTyArgs' clearedState'
             bodyResult'"
  using assms(1-6,9,10)
  by (simp add: checked_call_def
                check_conditions_cong[where ev = ev and ev' = ev' and tms' = "IF_Requires f'",
                                      OF refl refl refl assms(7)]
                check_conditions_cong[where ev = ev and ev' = ev' and tms' = "IF_Ensures f'",
                                      OF refl refl refl assms(8)]
           cong: option.case_cong sum.case_cong prod.case_cong)

(* A successful checked call is a successful body. *)
lemma checked_call_Inr:
  "checked_call ev fnName m f refResults valResults calleeTyArgs clearedState bodyResult = Inr r
   \<Longrightarrow> bodyResult = Inr r"
  by (auto simp: checked_call_def split: option.splits sum.splits)

(* Without a contract, a checked call is just the body. *)
lemma checked_call_no_contract:
  "IF_Requires f = [] \<Longrightarrow> IF_Ensures f = []
   \<Longrightarrow> checked_call ev fnName m f refResults valResults calleeTyArgs clearedState bodyResult
       = bodyResult"
  by (cases bodyResult) (auto simp: checked_call_def)

(* This is the last step of a function call. It runs the body statement list, or calls the
   external function, and returns the resulting post-call interpreter state, and the return value.

   When the call is made by executable code, the returned value must not be
   allocated (rule R4 above). This applies to a Core body and to an external function
   alike. The check is value_position, applied in the caller's state, i.e. in the mode
   of the call.

   Inputs:
    - run: statement-list evaluator (interp_statement_list, partially applied to depth and fuel)
    - state: the caller's state (just before the call)
    - f: the InterpFun being called
    - tyArgs: the actual type arguments of the call (ground types, one per type parameter of f)
    - refResults, valResults: term arguments (already evaluated)
    - preCallState: the state at the start of the call body (i.e. 'state', but with the caller's
        local variables removed, the callee's argument variables bound instead, and the
        callee's decreases-entry set if applicable)

   Returns: new state (after the function has returned) and return value; or an error.
   (This is the "bodyResult" that is passed to checked_call.)
*)
definition call_body ::
    "('w InterpState \<Rightarrow> CoreStatement list \<Rightarrow> InterpError + 'w ExecResult)
     \<Rightarrow> 'w InterpState \<Rightarrow> 'w InterpFun \<Rightarrow> CoreType list
     \<Rightarrow> (InterpError + (nat \<times> LValuePath list)) list \<Rightarrow> (InterpError + CoreValue) list
     \<Rightarrow> 'w InterpState \<Rightarrow> InterpError + ('w InterpState \<times> CoreValue)" where
  "call_body run state f tyArgs refResults valResults preCallState =
    (case IF_Body f of
      Inl bodyStmts \<Rightarrow>
        \<comment> \<open>For a Core body, interpret the body statements in the preCallState,
           producing postCallState and a return value.\<close>
        (case run preCallState bodyStmts of
          Inr (Return postCallState retVal) \<Rightarrow>
            \<comment> \<open>A function called by executable code must not return an allocated
               value (R4).\<close>
            (case value_position state (Inr retVal) of
               Inl err \<Rightarrow> Inl err
             | Inr _ \<Rightarrow>
                 \<comment> \<open>Restore the state how it was before the call (keeping ref updates)
                     and pass the return value back to the caller. `leave_scope` also
                     checks for memory leaks.\<close>
                 (case leave_scope state postCallState of
                    Inl err \<Rightarrow> Inl err
                  | Inr newState \<Rightarrow> Inr (newState, retVal)))
        | Inr (Continue _) \<Rightarrow>
            Inl RuntimeError  \<comment> \<open>Reached end of function without return statement\<close>
        | Inl err \<Rightarrow>
            Inl err)
    | Inr externFun \<Rightarrow>
        \<comment> \<open>For an external function, we need to call the externFun and apply any ref updates
           that it gives us. The external 'world' might change as well.\<close>
        (let vals = rights valResults;
             refs = rights (map (\<lambda>((_, vr, _), refResult).
                                    if vr = Ref then refResult else Inl TypeError)
                                (zip (IF_Args f) refResults))
        in case externFun (IS_World state) tyArgs vals of
          None \<Rightarrow> Inl RuntimeError  \<comment> \<open>The function is not defined at these arguments\<close>
        | Some (newWorld, refUpdates, retVal) \<Rightarrow>
            (case apply_ref_updates (state \<lparr> IS_World := newWorld \<rparr>) refs refUpdates of
              Inr finalState \<Rightarrow>
                \<comment> \<open>A function called by executable code must not return an
                   allocated value (R4).\<close>
                (case value_position state (Inr retVal) of
                   Inl err \<Rightarrow> Inl err
                 | Inr _ \<Rightarrow> Inr (finalState, retVal))
            | Inl err \<Rightarrow> Inl err)))"

(* The evaluator is only ever applied to the body statements, in preCallState.
   This congruence rule lets the interpreter below pass interp_statement_list,
   partially applied, to call_body. (The premise is conditional on IF_Body
   so that the induction hypothesis the function package generates for the body
   is the same as the one it would generate for an inline case split.) *)
lemma call_body_cong [fundef_cong]:
  assumes "state = state'" and "f = f'" and "tyArgs = tyArgs'" and "refResults = refResults'"
    and "valResults = valResults'" and "preCallState = preCallState'"
    and "\<And>bodyStmts. IF_Body f' = Inl bodyStmts
                     \<Longrightarrow> run preCallState' bodyStmts = run' preCallState' bodyStmts"
  shows "call_body run state f tyArgs refResults valResults preCallState
         = call_body run' state' f' tyArgs' refResults' valResults' preCallState'"
proof (cases "IF_Body f'")
  case (Inl bodyStmts)
  then have "run preCallState' bodyStmts = run' preCallState' bodyStmts" by (rule assms(7))
  with Inl assms(1-6) show ?thesis by (simp add: call_body_def)
next
  case (Inr externFun)
  with assms(1-6) show ?thesis by (simp add: call_body_def)
qed

(* A successful call of an extern function: the function is defined at the
   arguments, its ref updates were applied, and the result passed value_position. *)
lemma call_body_extern_InrD:
  assumes "IF_Body f = Inr externFun"
    and "call_body run state f tyArgs refResults valResults preCallState = Inr (state', retVal)"
  shows "\<exists>newWorld refUpdates.
           externFun (IS_World state) tyArgs (rights valResults)
             = Some (newWorld, refUpdates, retVal)
         \<and> apply_ref_updates (state \<lparr> IS_World := newWorld \<rparr>)
               (rights (map (\<lambda>((_, vr, _), refResult).
                                if vr = Ref then refResult else Inl TypeError)
                            (zip (IF_Args f) refResults)))
               refUpdates = Inr state'
         \<and> value_position state (Inr retVal) = Inr retVal"
  using assms
  by (auto simp: call_body_def Let_def value_position_def
           split: option.splits sum.splits if_splits)


(* ========================================================================== *)
(* Argument aliasing (minic/DESIGN.md, section 3.4)                           *)
(* ========================================================================== *)

(* In Babylon it's illegal (i.e., undefined behaviour) for a `ref` argument to a function
   to alias any other lvalue argument (whether `ref` or not) to the same function. In the
   interpreter, any violation of this rule results in a RuntimeError. This section
   contains definitions and lemmas that support the aliasing checks. *)

(* A term is of "lvalue shape" if it starts with one of the constructors
   that can be used for an lvalue. This does NOT look recursively into sub-terms.
   (All lvalues have lvalue shape, but not everything of lvalue shape is an lvalue.) *)
fun lvalue_shape :: "CoreTerm \<Rightarrow> bool" where
  "lvalue_shape (CoreTm_Var _) = True"
| "lvalue_shape (CoreTm_RecordProj _ _) = True"
| "lvalue_shape (CoreTm_VariantProj _ _) = True"
| "lvalue_shape (CoreTm_ArrayProj _ _) = True"
| "lvalue_shape (CoreTm_Cast _ _) = True"
| "lvalue_shape _ = False"

(* Remove all array casts from an lvalue path. (Array casts are irrelevant
   for the aliasing check.) *)
definition strip_casts :: "LValuePath list \<Rightarrow> LValuePath list" where
  "strip_casts = filter (\<lambda>s. case s of LVPath_ArrayCast _ \<Rightarrow> False | _ \<Rightarrow> True)"

(* True if p is a prefix of q. *)
definition path_prefix :: "LValuePath list \<Rightarrow> LValuePath list \<Rightarrow> bool" where
  "path_prefix p q = (take (length p) q = p)"

(* True if two lvalues (each expressed as an address and LValuePath) alias.
   Two lvalues alias if they have the same address and one path is a prefix of the other. *)
definition lvalues_alias :: "nat \<times> LValuePath list \<Rightarrow> nat \<times> LValuePath list \<Rightarrow> bool" where
  "lvalues_alias l1 l2 =
    (fst l1 = fst l2
     \<and> (path_prefix (strip_casts (snd l1)) (strip_casts (snd l2))
        \<or> path_prefix (strip_casts (snd l2)) (strip_casts (snd l1))))"

lemma lvalues_alias_sym: "lvalues_alias l1 l2 = lvalues_alias l2 l1"
  by (auto simp: lvalues_alias_def)

(* True if two interp_lvalue results were both Inr and they alias (according to lvalues_alias). *)
definition res_alias :: "(InterpError + nat \<times> LValuePath list) \<Rightarrow> (InterpError + nat \<times> LValuePath list) \<Rightarrow> bool" where
  "res_alias r1 r2 = (case (r1, r2) of (Inr l1, Inr l2) \<Rightarrow> lvalues_alias l1 l2 | _ \<Rightarrow> False)"

lemma res_alias_iff:
  "res_alias r1 r2 \<longleftrightarrow> (\<exists>l1 l2. r1 = Inr l1 \<and> r2 = Inr l2 \<and> lvalues_alias l1 l2)"
  unfolding res_alias_def by (cases r1; cases r2) auto

(* Given the formal arguments of a function, and the interp_lvalue results for each actual
   argument, and a pair (i,j), returns true if args i and j violate the aliasing rules.
   (In other words: i and j are different, at least one is a Ref arg, and both alias
   according to res_alias.) *)
definition pair_alias :: "(string \<times> VarOrRef \<times> GhostOrNot) list \<Rightarrow> (InterpError + nat \<times> LValuePath list) list
                            \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "pair_alias args lvs i j =
    (i \<noteq> j \<and> (fst (snd (args ! i)) = Ref \<or> fst (snd (args ! j)) = Ref)
     \<and> res_alias (lvs ! i) (lvs ! j))"

lemma pair_alias_iff:
  "pair_alias args lvs i j \<longleftrightarrow>
   (i \<noteq> j \<and> (fst (snd (args ! i)) = Ref \<or> fst (snd (args ! j)) = Ref)
    \<and> (\<exists>l1 l2. lvs ! i = Inr l1 \<and> lvs ! j = Inr l2 \<and> lvalues_alias l1 l2))"
  unfolding pair_alias_def res_alias_iff ..

(* True if any pair of args (i,j) alias (according to pair_alias). *)
definition args_alias :: "(string \<times> VarOrRef \<times> GhostOrNot) list \<Rightarrow> (InterpError + nat \<times> LValuePath list) list \<Rightarrow> bool" where
  "args_alias args lvs = list_ex (\<lambda>i. list_ex (pair_alias args lvs i) [0..<length args]) [0..<length args]"

lemma args_alias_iff:
  "args_alias args lvs \<longleftrightarrow> (\<exists>i j. i < length args \<and> j < length args \<and> pair_alias args lvs i j)"
  unfolding args_alias_def list_ex_iff set_upt Bex_def atLeastLessThan_iff by blast

(* Given the formal arguments of a function, and the interp_lvalue results for each actual
   argument, returns:
    - Some InsufficientFuel if any interp_lvalue result was out of fuel;
    - Some RuntimeError if an aliasing error is present (according to args_alias);
    - None, otherwise.
   This is the main aliasing check invoked by interp_function_call.
*)
definition call_args_alias :: "(string \<times> VarOrRef \<times> GhostOrNot) list \<Rightarrow> (InterpError + nat \<times> LValuePath list) list
                               \<Rightarrow> InterpError option" where
  "call_args_alias args lvs =
    (if list_ex (\<lambda>r. r = Inl InsufficientFuel) lvs then Some InsufficientFuel
     else if args_alias args lvs then Some RuntimeError
     else None)"

(* See CoreInterpLemmas.thy for lemmas about call_args_alias. *)


(* ========================================================================== *)
(* Ghost mode handling *)
(* ========================================================================== *)

(* If g = Ghost, set the state to Ghost mode; otherwise leave it unchanged. *)
abbreviation raise_mode :: "'w InterpState \<Rightarrow> GhostOrNot \<Rightarrow> 'w InterpState" where
  "raise_mode state g \<equiv> state \<lparr> IS_Ghost := param_mode (IS_Ghost state) g \<rparr>"

(* The state in which the actual for the parameter `arg` is evaluated. *)
abbreviation arg_state :: "'w InterpState \<Rightarrow> string \<times> VarOrRef \<times> GhostOrNot \<Rightarrow> 'w InterpState" where
  "arg_state state arg \<equiv> raise_mode state (snd (snd arg))"

(* Evaluate the arguments of a call with the evaluator `ev`, each in the state
   for its parameter (arg_state). `args` are the parameters (IF_Args) and `tms`
   the actuals. *)
definition map_args ::
    "('w InterpState \<Rightarrow> CoreTerm \<Rightarrow> 'a) \<Rightarrow> 'w InterpState
     \<Rightarrow> (string \<times> VarOrRef \<times> GhostOrNot) list \<Rightarrow> CoreTerm list \<Rightarrow> 'a list" where
  "map_args ev state args tms = map (\<lambda>(arg, tm). ev (arg_state state arg) tm) (zip args tms)"

(* See CoreInterpLemmas.thy for lemmas about raise_mode, arg_state, map_args. *)


(* ========================================================================== *)
(* The main interpreter definitions *)
(* ========================================================================== *)

(* The interpreter runs both Ghost and NotGhost code. As a consequence, it is
   not executable.

   The fuel has two levels. The first argument of each function is the
   depth `d` (a tree that branches over the values, see QDepth.thy), the
   second is the ordinary fuel. Every case passes the depth through
   unchanged, except Quantifier and Obtain, which at depth `QSup df`
   evaluate the instance of their body at each value v at the depth `df v`
   and at whatever fuel that instance needs. (Quantifier and Obtain are
   ghost-only constructs, so ghost-free programs do not use the depth at all.)

   "The program terminates with result r" is therefore "there are d and fuel at which
   the interpreter returns r". If this exists, it is independent of the precise
   amount of fuel used (so long as it is sufficient); see CoreInterpFuelMono.thy.

   A program need not have a result. It has one (possibly an error) when every
   function and every while loop has a decreases-term and the datatypes are acyclic
   through their first constructor (core_termination, CoreTermination.thy).

   Type soundness (type_soundness, TypeSoundness.thy) rules out TypeError for
   well-typed programs, and a future verifier theorem will rule out RuntimeError
   for successfully verified programs.
*)

function interp_term :: "QDepth \<Rightarrow> nat \<Rightarrow> 'w InterpState \<Rightarrow> CoreTerm \<Rightarrow> InterpError + CoreValue"
  and interp_term_list :: "QDepth \<Rightarrow> nat \<Rightarrow> 'w InterpState \<Rightarrow> CoreTerm list \<Rightarrow> InterpError + CoreValue list"
  and interp_lvalue :: "QDepth \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> 'w InterpState \<Rightarrow> CoreTerm \<Rightarrow> InterpError + nat \<times> LValuePath list"
  and interp_statement :: "QDepth \<Rightarrow> nat \<Rightarrow> 'w InterpState \<Rightarrow> CoreStatement \<Rightarrow> InterpError + 'w ExecResult"
  and interp_statement_list :: "QDepth \<Rightarrow> nat \<Rightarrow> 'w InterpState \<Rightarrow> CoreStatement list \<Rightarrow> InterpError + 'w ExecResult"
  and interp_function_call :: "QDepth \<Rightarrow> nat \<Rightarrow> 'w InterpState \<Rightarrow> string \<Rightarrow> CoreType list \<Rightarrow> CoreTerm list \<Rightarrow> InterpError + ('w InterpState \<times> CoreValue)"
where
  (* Interpret a term *)
  "interp_term _ 0 _ _ = Inl InsufficientFuel"

  (* Literals *)
| "interp_term _ (Suc _) _ (CoreTm_LitBool b) = Inr (CV_Bool b)"
| "interp_term _ (Suc _) _ (CoreTm_LitInt i) =
    (case get_type_for_int i of
      Some (sign, bits) \<Rightarrow> Inr (CV_FiniteInt sign bits i)
    | None \<Rightarrow> Inl TypeError)"
| "interp_term d (Suc fuel) state (CoreTm_LitArray _ tms) =
    (case value_position_list state (interp_term_list d fuel state tms) of
      Inl err \<Rightarrow> Inl err
    | Inr vals \<Rightarrow> Inr (make_1d_array vals))"

  (* Variable lookup (local var or global constant) *)
| "interp_term _ (Suc _) state (CoreTm_Var varName) =
    (case fmlookup (IS_Locals state) varName of
      Some addr \<Rightarrow> Inr (IS_Store state ! addr)
    | None \<Rightarrow>
      (case fmlookup (IS_Refs state) varName of
        Some (addr, path) \<Rightarrow> get_value_at_path (IS_Store state ! addr) path
      | None \<Rightarrow>
        (case fmlookup (IS_Globals state) varName of
          Some val \<Rightarrow> Inr val
        | None \<Rightarrow> Inl TypeError)))"  \<comment> \<open>name not in scope\<close>

  (* Cast (delegates to cast_value). The operand of an array cast is in a place
     position (the cast makes a view of the array and reads nothing); the operand
     of any other cast is in a value position. *)
| "interp_term d (Suc fuel) state (CoreTm_Cast targetTy tm) =
    (let operand = interp_term d fuel state tm in
     case (if is_array_type targetTy then operand else value_position state operand) of
      Inl err \<Rightarrow> Inl err
    | Inr v \<Rightarrow> cast_value targetTy v)"

  (* Unary operator *)
| "interp_term d (Suc fuel) state (CoreTm_Unop op tm) =
    (case value_position state (interp_term d fuel state tm) of
      Inl err \<Rightarrow> Inl err
    | Inr val \<Rightarrow> eval_unop op val)"

  (* Binary operator *)
| "interp_term d (Suc fuel) state (CoreTm_Binop op lhsTm rhsTm) =
    (case value_position state (interp_term d fuel state lhsTm) of
      Inl err \<Rightarrow> Inl err
    | Inr lhsVal \<Rightarrow>
        (case short_circuit op lhsVal of
          Some result \<Rightarrow> Inr result
        | None \<Rightarrow>
            (case value_position state (interp_term d fuel state rhsTm) of
              Inl err \<Rightarrow> Inl err
            | Inr rhsVal \<Rightarrow> eval_binop op lhsVal rhsVal)))"

  (* Let. The right-hand side is in a place position: its value is bound with no
     check. The result of the body is in a value position. *)
| "interp_term d (Suc fuel) state (CoreTm_Let varName rhsTm bodyTm) =
    (case interp_term d fuel state rhsTm of
      Inl err \<Rightarrow> Inl err
    | Inr rhsVal \<Rightarrow>
        value_position (bind_const_local varName rhsVal state)
          (interp_term d fuel (bind_const_local varName rhsVal state) bodyTm))"

  (* Function call. The arguments are in place positions. *)
| "interp_term d (Suc fuel) state (CoreTm_FunctionCall fnName argTypes argTms) =
    (if is_pure_fun state fnName then
      (case interp_function_call d fuel state fnName argTypes argTms of
        \<comment> \<open>Pure functions don't change the state, so we can ignore the new state here\<close>
        Inr (newState, retVal) \<Rightarrow> Inr retVal
      | Inl err \<Rightarrow> Inl err)
    else Inl TypeError)"  \<comment> \<open>attempt to call non-pure function in term context\<close>

  (* Variant construction *)
| "interp_term d (Suc fuel) state (CoreTm_VariantCtor ctorName _ payloadTm) =
    (case value_position state (interp_term d fuel state payloadTm) of
      Inl err \<Rightarrow> Inl err
    | Inr payloadValue \<Rightarrow> Inr (CV_Variant ctorName payloadValue))"

  (* Record construction *)
| "interp_term d (Suc fuel) state (CoreTm_Record nameTermPairs) =
    (case value_position_list state (interp_term_list d fuel state (map snd nameTermPairs)) of
      Inl err \<Rightarrow> Inl err
    | Inr vals \<Rightarrow> Inr (CV_Record (zip (map fst nameTermPairs) vals)))"

  (* Record projection. The base of a projection is in a place position. *)
| "interp_term d (Suc fuel) state (CoreTm_RecordProj tm fldName) =
    (case interp_term d fuel state tm of
      Inr (CV_Record nameTmPairs) \<Rightarrow>
        (case map_of nameTmPairs fldName of
          Some val \<Rightarrow> Inr val
        | None \<Rightarrow> Inl TypeError)
    | Inr _ \<Rightarrow> Inl TypeError
    | Inl err \<Rightarrow> Inl err)"

  (* Variant projection (get payload; ctor name must match) *)
| "interp_term d (Suc fuel) state (CoreTm_VariantProj tm expectedCtorName) =
    (case interp_term d fuel state tm of
      Inr (CV_Variant actualCtorName payload) \<Rightarrow>
        (if actualCtorName = expectedCtorName then Inr payload
        else Inl RuntimeError)  \<comment> \<open>constructor name mismatch\<close>
    | Inr _ \<Rightarrow> Inl TypeError  \<comment> \<open>not a variant value\<close>
    | Inl err \<Rightarrow> Inl err)"

  (* Array projection (indexing). The base is in a place position; the index
     terms are in value positions. *)
| "interp_term d (Suc fuel) state (CoreTm_ArrayProj arrayTm idxTms) =
    (case interp_term d fuel state arrayTm of
      Inr (CV_Array _ _ elementMap) \<Rightarrow>
        (case value_position_list state (interp_term_list d fuel state idxTms) of
          Inr indexVals \<Rightarrow>
            (case interpret_index_vals indexVals of
              Inr indices \<Rightarrow>
                (case fmlookup elementMap indices of
                  Some result \<Rightarrow> Inr result
                | None \<Rightarrow> Inl RuntimeError)  \<comment> \<open>array index out of bounds\<close>
            | Inl err \<Rightarrow> Inl err)  \<comment> \<open>index terms not of type u64\<close>
        | Inl err \<Rightarrow> Inl err)  \<comment> \<open>error evaluating index terms\<close>
    | Inr _ \<Rightarrow> Inl TypeError  \<comment> \<open>not an array value\<close>
    | Inl err \<Rightarrow> Inl err)"  \<comment> \<open>error evaluating array term\<close>

  (* Pattern match. The scrutinee is in a place position; the result of the
     chosen arm is in a value position. *)
| "interp_term d (Suc fuel) state (CoreTm_Match scrutTm arms) =
    (case interp_term d fuel state scrutTm of
      Inr scrutVal \<Rightarrow>
        (case find_matching_arm scrutVal arms of
          Inr armTm \<Rightarrow> value_position state (interp_term d fuel state armTm)
        | Inl err \<Rightarrow> Inl err)
    | Inl err \<Rightarrow> Inl err)"

  (* Sizeof. The operand is in a place position. *)
| "interp_term d (Suc fuel) state (CoreTm_Sizeof tm) =
    (case interp_term d fuel state tm of
      Inr (CV_Array _ sizes _) \<Rightarrow> Inr (array_size_to_value sizes)
    | Inr _ \<Rightarrow> Inl TypeError
    | Inl err \<Rightarrow> Inl err)"

  (* Quantifier. The body is evaluated at every value v of the variable's type,
     each at its own depth `df v` and its own converged fuel, and the results
     are combined by eval_quantifier. *)
| "interp_term QZero (Suc _) _ (CoreTm_Quantifier _ _ _ _) = Inl InsufficientFuel"
| "interp_term (QSup df) (Suc _) state (CoreTm_Quantifier quant varName varTy bodyTm) =
    eval_quantifier quant
      (values_of_type state (apply_subst (IS_TyArgs state) varTy))
      (\<lambda>v. converged (\<lambda>m. interp_term (df v) m (bind_const_local varName v state) bodyTm))"

  (* Allocated: evaluate the operand, then delegate to is_allocated. The operand is
     in a place position. *)
| "interp_term d (Suc fuel) state (CoreTm_Allocated tm) =
    (case interp_term d fuel state tm of
      Inl err \<Rightarrow> Inl err
    | Inr v \<Rightarrow> Inr (CV_Bool (is_allocated (IS_ExternAlloc state) v)))"

  (* Default value: resolve any current-frame tyvars via IS_TyArgs, then
     delegate to the recursive default_value helper. In executable code the
     default value must not be allocated (R3). *)
| "interp_term _ (Suc fuel) state (CoreTm_Default ty) =
    value_position state (default_value fuel state (apply_subst (IS_TyArgs state) ty))"

  (* Evaluate an lvalue to an (addr, path) pair.

     When writable = True, only writable lvalues can be evaluated (TypeError otherwise).

     When writable = False, non-writable lvalues can also be evaluated, but be aware of
     one gap: a non-writable lvalue pointing to a global constant (such as "c" or "c.1[2]",
     where "c" is in IS_Globals) will fail to evaluate, and return TypeError. This is
     because global constants don't have a store address. Fortunately, for the call_args_alias
     check, this does not matter (global constants can't, by their nature, alias anything
     writable), but it is something to keep in mind.

     This function also doesn't check for "bad paths" (e.g. an incorrect field name, or an
     array index out of range); that happens later, when the path is used. It does, however,
     check whether the base variable name exists (in IS_Locals or IS_Refs) and whether any
     array indices can be successfully evaluated. The index terms are in value
     positions. *)
| "interp_lvalue _ 0 _ _ _ = Inl InsufficientFuel"
| "interp_lvalue d (Suc fuel) writable state tm =
    (case tm of
      CoreTm_Var varName \<Rightarrow>
        if writable \<and> varName |\<in>| IS_ConstLocals state then Inl TypeError  \<comment> \<open>read-only variable\<close>
        else
        (case fmlookup (IS_Locals state) varName of
          Some addr \<Rightarrow> Inr (addr, [])
        | None \<Rightarrow>
            (case fmlookup (IS_Refs state) varName of
              Some (addr, path) \<Rightarrow> Inr (addr, path)
            | None \<Rightarrow> Inl TypeError))
    | CoreTm_RecordProj tm fldName \<Rightarrow>
        (case interp_lvalue d fuel writable state tm of
          Inr (addr, path) \<Rightarrow> Inr (addr, path @ [LVPath_RecordProj fldName])
        | Inl err \<Rightarrow> Inl err)
    | CoreTm_VariantProj tm ctorName \<Rightarrow>
        (case interp_lvalue d fuel writable state tm of
          Inr (addr, path) \<Rightarrow> Inr (addr, path @ [LVPath_VariantProj ctorName])
        | Inl err \<Rightarrow> Inl err)
    | CoreTm_ArrayProj tm indexTms \<Rightarrow>
        (case interp_lvalue d fuel writable state tm of
          Inr (addr, path) \<Rightarrow>
            (case value_position_list state (interp_term_list d fuel state indexTms) of
              Inr indexVals \<Rightarrow>
                (case interpret_index_vals indexVals of
                  Inr indices \<Rightarrow> Inr (addr, path @ [LVPath_ArrayProj indices])
                | Inl err \<Rightarrow> Inl err)
            | Inl err \<Rightarrow> Inl err)
        | Inl err \<Rightarrow> Inl err)
    | CoreTm_Cast targetTy tm \<Rightarrow>
        \<comment> \<open>An array cast of an lvalue is an lvalue (a view of the same storage);
            record the cast as a path step. Casts to other types are not lvalues.\<close>
        (case targetTy of
          CoreTy_Array _ dims \<Rightarrow>
            (case interp_lvalue d fuel writable state tm of
              Inr (addr, path) \<Rightarrow> Inr (addr, path @ [LVPath_ArrayCast dims])
            | Inl err \<Rightarrow> Inl err)
        | _ \<Rightarrow> Inl TypeError)
    | _ \<Rightarrow> Inl TypeError)"

  (* Interpret a list of terms *)
| "interp_term_list _ 0 _ _ = Inl InsufficientFuel"
| "interp_term_list _ (Suc _) _ [] = Inr []"
| "interp_term_list d (Suc fuel) state (tm # tms) =
    (case interp_term d fuel state tm of
      Inl err \<Rightarrow> Inl err
    | Inr val \<Rightarrow>
        (case interp_term_list d fuel state tms of
          Inl err \<Rightarrow> Inl err
        | Inr vals \<Rightarrow> Inr (val # vals)))"

  (* Interpret a statement *)
| "interp_statement _ 0 _ _ = Inl InsufficientFuel"

  (* Variable declaration *)
| "interp_statement d (Suc fuel) state (CoreStmt_VarDecl declGhost varName Var varTy initialTm) =
    \<comment> \<open>The initializer is an ordinary (pure) term; impure-call initializers use
        CoreStmt_VarDeclCall. The state is unchanged by evaluating it.
        The initializer is evaluated in the mode raised by the declaration's flag,
        and is in a value position.\<close>
    (case value_position (raise_mode state declGhost)
            (interp_term d fuel (raise_mode state declGhost) initialTm) of
       Inr initialVal \<Rightarrow>
         Inr (Continue (bind_var_local (param_mode (IS_Ghost state) declGhost)
                          varName initialVal state))
     | Inl err \<Rightarrow> Inl err)"

| "interp_statement d (Suc fuel) state (CoreStmt_VarDeclCall declGhost varName _ castOpt fnName argTys argTms) =
    \<comment> \<open>Run the (possibly impure) call, observing its state effect, then apply the
        optional cast to the returned value before binding it. If declGhost = Ghost, the
        call is made in ghost mode, otherwise the ambient mode of the state. The original
        mode is put back again afterwards. The call's result, after the cast, is in a
        value position (in the mode of the call).\<close>
    (case interp_function_call d fuel (raise_mode state declGhost) fnName argTys argTms of
       Inr (newState, retVal) \<Rightarrow>
         (case value_position (raise_mode state declGhost)
                 (apply_cast_opt castOpt retVal) of
            Inr initialVal \<Rightarrow>
              Inr (Continue (bind_var_local (param_mode (IS_Ghost state) declGhost)
                               varName initialVal
                               (newState \<lparr> IS_Ghost := IS_Ghost state \<rparr>)))
          | Inl err \<Rightarrow> Inl err)
     | Inl err \<Rightarrow> Inl err)"
| "interp_statement d (Suc fuel) state (CoreStmt_VarDecl declGhost varName Ref _ lvalueTm) =
    \<comment> \<open>The lvalue term is evaluated in the mode raised by the declaration's flag.
        It is in a place position (even when its value is copied, in the read-only
        case below).\<close>
    (case lvalue_base_name lvalueTm of
      Some baseName \<Rightarrow>
        \<comment> \<open>Determine whether the base is read-only. The base is read-only iff:
           - it is in IS_ConstLocals (an explicit const local), or
           - it is not in IS_Locals \<union> IS_Refs at all, in which case it must be a
             global (which is implicitly read-only).
           Locals shadow globals, so we must check IS_Locals/IS_Refs first. \<close>
        if baseName |\<in>| IS_ConstLocals state
           \<or> (fmlookup (IS_Locals state) baseName = None
              \<and> fmlookup (IS_Refs state) baseName = None) then
          \<comment> \<open>Base variable is read-only: copy the value instead of aliasing.
             A compiler would likely use a read-only pointer, but copying is
             semantically equivalent since the source is immutable.\<close>
          (case interp_term d fuel (raise_mode state declGhost) lvalueTm of
            Inl err \<Rightarrow> Inl err
          | Inr val \<Rightarrow> Inr (Continue (bind_const_local varName val state)))
        else
          \<comment> \<open>Base variable is writable: use interp_lvalue (in writable mode) to
             get the address and path, and store those in IS_Refs.

             Also call interp_term, throwing away the result, but propagating any error
             it returns -- this ensures that a bad reference, such as `a[10]` where 10
             is out of bounds for the array, fails immediately, rather than when it is
             first used.\<close>
          (case interp_lvalue d fuel True (raise_mode state declGhost) lvalueTm of
            Inr addrAndPath \<Rightarrow>
              (case interp_term d fuel (raise_mode state declGhost) lvalueTm of
                Inr _ \<Rightarrow> Inr (Continue (bind_ref varName addrAndPath state))
              | Inl err \<Rightarrow> Inl err)
          | Inl err \<Rightarrow> Inl err)
    | None \<Rightarrow> Inl TypeError)"

  (* Assignment *)
| "interp_statement d (Suc fuel) state (CoreStmt_Assign assignGhost lhsLvalue rhsTm) =
    \<comment> \<open>Resolve the lhs to an address and path; the rhs is an ordinary (pure)
        term (impure-call rhs's use CoreStmt_AssignCall). State is unchanged by
        evaluating it. Both sides are evaluated in the mode raised by the assignment's
        flag. The lhs is in a place position and the rhs in a value position.\<close>
    (case interp_lvalue d fuel True (raise_mode state assignGhost) lhsLvalue of
      Inr (addr, path) \<Rightarrow>
        (case value_position (raise_mode state assignGhost)
                (interp_term d fuel (raise_mode state assignGhost) rhsTm) of
          Inr rhsVal \<Rightarrow>
            \<comment> \<open>The value that the assignment replaces must not be allocated (L2).\<close>
            (case overwrite_error (raise_mode state assignGhost)
                    (get_value_at_path (IS_Store state ! addr) path) of
              Some err \<Rightarrow> Inl err
            | None \<Rightarrow>
                (let oldVal = IS_Store state ! addr in
                case update_value_at_path oldVal path rhsVal of
                  Inr newVal \<Rightarrow>
                    Inr (Continue (state \<lparr> IS_Store := (IS_Store state)[addr := newVal] \<rparr>))
                | Inl err \<Rightarrow> Inl err))
        | Inl err \<Rightarrow> Inl err)
    | Inl err \<Rightarrow> Inl err)"

  (* Assignment from an impure call *)
| "interp_statement d (Suc fuel) state (CoreStmt_AssignCall assignGhost lhsLvalue castOpt fnName argTys argTms) =
    \<comment> \<open>Note the order of operations: evaluate the rhs first, then resolve the lhs to
        an address and path (in the new state). So in a[i] = f(i), where f modifies i,
        the element written is determined by the new value of i, not the old.

        If assignGhost = Ghost, the call is made in Ghost mode, otherwise the ambient mode
        of the state; the mode is put back afterwards. The call's result, after the cast,
        is in a value position (in the mode of the call).\<close>
    (case interp_function_call d fuel (raise_mode state assignGhost) fnName argTys argTms of
      Inr (newState, retVal) \<Rightarrow>
        (case value_position (raise_mode state assignGhost)
                (apply_cast_opt castOpt retVal) of
          Inr rhsVal \<Rightarrow>
            (case interp_lvalue d fuel True newState lhsLvalue of
              Inr (addr, path) \<Rightarrow>
                \<comment> \<open>The value that the assignment replaces must not be allocated (L2).
                    Checked in newState, as the call might have written to the assignment
                    LHS (through a 'ref' parameter).\<close>
                (case overwrite_error (raise_mode state assignGhost)
                        (get_value_at_path (IS_Store newState ! addr) path) of
                  Some err \<Rightarrow> Inl err
                | None \<Rightarrow>
                    (let oldVal = IS_Store newState ! addr in
                    case update_value_at_path oldVal path rhsVal of
                      Inr newVal \<Rightarrow>
                        Inr (Continue (newState \<lparr> IS_Store := (IS_Store newState)[addr := newVal],
                                                  IS_Ghost := IS_Ghost state \<rparr>))
                    | Inl err \<Rightarrow> Inl err))
            | Inl err \<Rightarrow> Inl err)
        | Inl err \<Rightarrow> Inl err)
    | Inl err \<Rightarrow> Inl err)"

  (* Swap *)
| "interp_statement d (Suc fuel) state (CoreStmt_Swap swapGhost lhsTm rhsTm) =
    \<comment> \<open>Both lvalues are resolved in the mode raised by the swap's flag. Both are in place positions.\<close>
    (case interp_lvalue d fuel True (raise_mode state swapGhost) lhsTm of
      Inl err \<Rightarrow> Inl err
    | Inr lhsLvalue \<Rightarrow>
        (case interp_lvalue d fuel True (raise_mode state swapGhost) rhsTm of
          Inl err \<Rightarrow> Inl err
        | Inr rhsLvalue \<Rightarrow>
            (case perform_swap state lhsLvalue rhsLvalue of
              Inl err \<Rightarrow> Inl err
            | Inr newState \<Rightarrow> Inr (Continue newState))))"

  (* Return. No value_position check is made here: the returned value is checked
     when the call returns (call_body). *)
| "interp_statement d (Suc fuel) state (CoreStmt_Return tm) =
    (case interp_term d fuel state tm of
      Inr val \<Rightarrow> Inr (Return state val)
    | Inl err \<Rightarrow> Inl err)"

  (* While.
      - Each time the condition is about to be tested (including the last time,
        when it is false), the invariants are evaluated first, and it is a
        RuntimeError if one of them is false.
      - Each time the body is about to run, the decreases-term (if any) is evaluated
        and checked (see eval_decreases); after the body it is evaluated and checked
        again, in the state the next iteration will start from, and it is a RuntimeError
        if its value has not strictly decreased (see decreases_error).
      - The invariants and the decreases-term are ghost code. The condition is
        evaluated in the mode raised by the loop's flag, and is in a value position.
        The body runs in the mode raised by the loop's flag too: the whole body
        of a ghost loop is ghost code. The mode is put back afterwards (by leave_scope). *)
| "interp_statement d (Suc fuel) state (CoreStmt_While whileGhost condTm invars decr bodyStmts) =
    (case interp_term_list d fuel (state \<lparr> IS_Ghost := Ghost \<rparr>) invars of
      Inl err \<Rightarrow> Inl err
    | Inr invarVals \<Rightarrow>
        (case conditions_error invarVals of
          Some err \<Rightarrow> Inl err
        | None \<Rightarrow>
            (case value_position (raise_mode state whileGhost)
                    (interp_term d fuel (raise_mode state whileGhost) condTm) of
              Inr (CV_Bool True) \<Rightarrow>
                (case eval_decreases (interp_term d fuel (state \<lparr> IS_Ghost := Ghost \<rparr>)) decr of
                  Inl err \<Rightarrow> Inl err
                | Inr decrVal \<Rightarrow>
                    (case interp_statement_list d fuel (raise_mode state whileGhost) bodyStmts of
                      Inr (Continue state') \<Rightarrow>
                        (case leave_scope state state' of
                          Inl err \<Rightarrow> Inl err
                        | Inr state'' \<Rightarrow>
                            (case eval_decreases
                                    (interp_term d fuel (state'' \<lparr> IS_Ghost := Ghost \<rparr>))
                                    decr of
                              Inl err \<Rightarrow> Inl err
                            | Inr decrVal' \<Rightarrow>
                                (case decreases_error (map_option DE_Value decrVal) decrVal' of
                                  Some err \<Rightarrow> Inl err
                                | None \<Rightarrow>
                                    interp_statement d fuel state''
                                      (CoreStmt_While whileGhost condTm invars decr bodyStmts))))
                    | Inr (Return state' retVal) \<Rightarrow>
                        (case leave_scope state state' of
                          Inl err \<Rightarrow> Inl err
                        | Inr state'' \<Rightarrow> Inr (Return state'' retVal))
                    | Inl err \<Rightarrow> Inl err))
            | Inr (CV_Bool False) \<Rightarrow> Inr (Continue state)
            | Inr _ \<Rightarrow> Inl TypeError
            | Inl err \<Rightarrow> Inl err)))"

  (* Pattern match. The scrutinee is evaluated in the mode raised by the match's
     flag, and is in a place position. The chosen arm runs in the mode raised by
     the match's flag too: every arm of a ghost match is ghost code. The mode is
     put back afterwards (by leave_scope). *)
| "interp_statement d (Suc fuel) state (CoreStmt_Match matchGhost scrutTm arms) =
    (case interp_term d fuel (raise_mode state matchGhost) scrutTm of
      Inr scrutVal \<Rightarrow>
        (case find_matching_arm scrutVal arms of
          Inr armStmts \<Rightarrow>
            (case interp_statement_list d fuel (raise_mode state matchGhost) armStmts of
              Inr (Continue state') \<Rightarrow>
                (case leave_scope state state' of
                  Inl err \<Rightarrow> Inl err
                | Inr state'' \<Rightarrow> Inr (Continue state''))
            | Inr (Return state' retVal) \<Rightarrow>
                (case leave_scope state state' of
                  Inl err \<Rightarrow> Inl err
                | Inr state'' \<Rightarrow> Inr (Return state'' retVal))
            | Inl err \<Rightarrow> Inl err)
        | Inl err \<Rightarrow> Inl err)
    | Inl err \<Rightarrow> Inl err)"

  (* Assert: the condition is evaluated (as ghost code), and it is a RuntimeError
     if it is false. The proof body is not run.
     "assert *" (no condition) only occurs inside a proof body, so it should
     never be executed. *)
| "interp_statement d (Suc fuel) state (CoreStmt_Assert (Some condTm) _) =
    (case interp_term d fuel (state \<lparr> IS_Ghost := Ghost \<rparr>) condTm of
      Inr (CV_Bool True) \<Rightarrow> Inr (Continue state)
    | Inr (CV_Bool False) \<Rightarrow> Inl RuntimeError  \<comment> \<open>assertion failed\<close>
    | Inr _ \<Rightarrow> Inl TypeError
    | Inl err \<Rightarrow> Inl err)"
| "interp_statement _ (Suc _) _ (CoreStmt_Assert None _) = Inl TypeError"

  (* Assume: a no-op; the condition is not evaluated. (To be revisited later.) *)
| "interp_statement _ (Suc _) state (CoreStmt_Assume _) = Inr (Continue state)"

  (* ShowHide: a no-op. *)
| "interp_statement _ (Suc _) state (CoreStmt_ShowHide _ _) = Inr (Continue state)"

  (* Obtain: brings a new variable into scope, bound to a value of its type
     that satisfies the condition. It is a RuntimeError if there is no such
     value. Like a Quantifier, this evaluates the condition at every value v
     of the type, each at its own depth `df v` and its own converged fuel. The
     condition is ghost code. *)
| "interp_statement QZero (Suc _) _ (CoreStmt_Obtain _ _ _ _) = Inl InsufficientFuel"
| "interp_statement (QSup df) (Suc _) state (CoreStmt_Obtain obLoc varName varTy condTm) =
    (case choose_witness obLoc
            (values_of_type state (apply_subst (IS_TyArgs state) varTy))
            (\<lambda>v. converged (\<lambda>m. interp_term (df v) m
                                    ((bind_mutable_local varName v state) \<lparr> IS_Ghost := Ghost \<rparr>)
                                    condTm)) of
      Inr witness \<Rightarrow> Inr (Continue (bind_mutable_local varName witness state))
    | Inl err \<Rightarrow> Inl err)"

  (* Fix, Use - only appear in proofs; should never be executed *)
| "interp_statement _ (Suc _) _ (CoreStmt_Fix _ _) = Inl TypeError"
| "interp_statement _ (Suc _) _ (CoreStmt_Use _) = Inl TypeError"

  (* Block: interpret a list of statements in a fresh scope. *)
| "interp_statement d (Suc fuel) state (CoreStmt_Block body) =
    (case interp_statement_list d fuel state body of
      Inr (Continue state') \<Rightarrow>
        (case leave_scope state state' of
          Inl err \<Rightarrow> Inl err
        | Inr state'' \<Rightarrow> Inr (Continue state''))
    | Inr (Return state' retVal) \<Rightarrow>
        (case leave_scope state state' of
          Inl err \<Rightarrow> Inl err
        | Inr state'' \<Rightarrow> Inr (Return state'' retVal))
    | Inl err \<Rightarrow> Inl err)"

  (* Interpret a list of statements *)
| "interp_statement_list _ 0 _ _ = Inl InsufficientFuel"
| "interp_statement_list _ (Suc _) state [] = Inr (Continue state)"
| "interp_statement_list d (Suc fuel) state (stmt # stmts) =
    (case interp_statement d fuel state stmt of
      Inl err \<Rightarrow> Inl err
    | Inr (Continue state') \<Rightarrow> interp_statement_list d fuel state' stmts
    | Inr (Return state' retVal) \<Rightarrow> Inr (Return state' retVal))"

  (* Interpret a function call *)
| "interp_function_call _ 0 _ _ _ _ = Inl InsufficientFuel"
| "interp_function_call d (Suc fuel) state fnName argTys argTms =
    \<comment> \<open>Look up the function and check we have the correct number of arguments.\<close>
    (case fmlookup (IS_Functions state) fnName of
      Some f \<Rightarrow>
        (if IS_Ghost state = NotGhost \<and> IF_Ghost f = Ghost then Inl TypeError  \<comment> \<open>executable code calls a ghost function\<close>
        else if length argTms \<noteq> length (IF_Args f) then Inl TypeError  \<comment> \<open>wrong number of term args\<close>
        else if length argTys \<noteq> length (IF_TyArgs f) then Inl TypeError  \<comment> \<open>wrong number of type args\<close>
        else
            \<comment> \<open>Evaluate each argument, both as an lvalue and as an rvalue.\<close>
            \<comment> \<open>(Both are needed, because, e.g., `a[10]` might evaluate successfully as an
                lvalue, but fail as an rvalue, if 10 was out of bounds for the array.)\<close>
            \<comment> \<open>Each argument is evaluated in the mode raised by the flag of its
                parameter (map_args, arg_state): the actual for a ghost parameter is
                ghost code.\<close>
            let refResults = map_args (interp_lvalue d fuel True) state (IF_Args f) argTms;
                valResults = map_args (interp_term d fuel) state (IF_Args f) argTms;
                argTuples = zip (IF_Args f) (zip refResults valResults);
                \<comment> \<open>Resolve each argTy against the caller's IS_TyArgs (which is
                    ground by the well-formedness invariant) before binding it.
                    This gives the callee a fully ground IS_TyArgs.\<close>
                calleeTyArgsList = map (apply_subst (IS_TyArgs state)) argTys;
                calleeTyArgsMap = fmap_of_list (zip (IF_TyArgs f) calleeTyArgsList);
                \<comment> \<open>Create a 'cleared state' for running the function body. The mode
                    (IS_Ghost) is kept: the body runs in the mode of the call.\<close>
                clearedState = state \<lparr> IS_Locals := fmempty,
                                       IS_Refs := fmempty,
                                       IS_ConstLocals := {||},
                                       IS_TyArgs := calleeTyArgsMap \<rparr>
            in
              \<comment> \<open>Create a 'pre call state' by adding the arguments, one by one, into the
                  cleared state.\<close>
              (case fold process_one_arg argTuples (Inr clearedState) of
                Inl err \<Rightarrow> Inl err
              | Inr preCallState \<Rightarrow>
                  \<comment> \<open>Aliasing check: The language does not allow two arguments, one (or both)
                      of which is a 'ref', to overlap. The interpreter checks this rule,
                      returning RuntimeError if a violation is found. (This check requires
                      another call to interp_lvalue, this time with writable = False, for each
                      argument.)\<close>
                  (case call_args_alias (IF_Args f)
                          (map_args (interp_lvalue d fuel False) state (IF_Args f) argTms) of
                    Some err \<Rightarrow> Inl err
                  | None \<Rightarrow>
                  \<comment> \<open>The decreases check, for a function with a decreases-term: the
                     term is evaluated in the pre call state, and its value has to be
                     below that of the innermost active call of the same function.\<close>
                  (case call_decreases (interp_term d fuel) fnName (IF_Decreases f)
                          preCallState of
                    Inl err \<Rightarrow> Inl err
                  | Inr m \<Rightarrow>
                  \<comment> \<open>Now delegate to 'checked_call' to run the pre- and post-condition checks,
                     and 'call_body' to run the function itself.\<close>
                  checked_call (interp_term_list d fuel) fnName m f refResults valResults
                    calleeTyArgsMap clearedState
                    (call_body (interp_statement_list d fuel) state f calleeTyArgsList
                       refResults valResults (update_decreases_entry fnName m preCallState))))))
    | None \<Rightarrow> Inl TypeError)"

  by pat_completeness auto

(* Termination: lexicographic order on (depth, fuel), with the child relation
   on depths. Only the Quantifier and Obtain cases change the depth; every other
   recursive call keeps the depth and decreases the fuel. *)
termination
proof (relation "inv_image (qdepth_child <*lex*> less_than) (\<lambda>x. case x of
    Inl (Inl (d, fuel, _)) \<Rightarrow> (d, fuel)
  | Inl (Inr (Inl (d, fuel, _))) \<Rightarrow> (d, fuel)
  | Inl (Inr (Inr (d, fuel, _))) \<Rightarrow> (d, fuel)
  | Inr (Inl (d, fuel, _)) \<Rightarrow> (d, fuel)
  | Inr (Inr (Inl (d, fuel, _))) \<Rightarrow> (d, fuel)
  | Inr (Inr (Inr (d, fuel, _))) \<Rightarrow> (d, fuel)
)")
  show "wf (inv_image (qdepth_child <*lex*> less_than) (\<lambda>x. case x of
    Inl (Inl (d, fuel, _)) \<Rightarrow> (d, fuel)
  | Inl (Inr (Inl (d, fuel, _))) \<Rightarrow> (d, fuel)
  | Inl (Inr (Inr (d, fuel, _))) \<Rightarrow> (d, fuel)
  | Inr (Inl (d, fuel, _)) \<Rightarrow> (d, fuel)
  | Inr (Inr (Inl (d, fuel, _))) \<Rightarrow> (d, fuel)
  | Inr (Inr (Inr (d, fuel, _))) \<Rightarrow> (d, fuel)))"
    using wf_qdepth_child by auto
qed (auto simp: qdepth_child_def)


(* An abbreviation for interp_lvalue in writable mode. *)
abbreviation interp_writable_lvalue :: "QDepth \<Rightarrow> nat \<Rightarrow> 'w InterpState \<Rightarrow> CoreTerm \<Rightarrow> InterpError + nat \<times> LValuePath list" where
  "interp_writable_lvalue d fuel \<equiv> interp_lvalue d fuel True"

(* Only terms of lvalue_shape succeed under interp_lvalue (others are TypeError). *)
lemma interp_lvalue_not_shape:
  "\<not> lvalue_shape tm \<Longrightarrow> interp_lvalue d (Suc fuel) writable state tm = Inl TypeError"
  by (cases tm) simp_all

(* The writable mode of interp_lvalue resolves at least as much as the non-writable. *)
lemma interp_lvalue_writable_Inr:
  "interp_writable_lvalue d fuel state tm = Inr r \<Longrightarrow> interp_lvalue d fuel False state tm = Inr r"
proof (induction fuel arbitrary: tm r)
  case (Suc fuel)
  thus ?case by (cases tm) (auto split: sum.splits if_splits CoreType.splits)
qed simp


end
