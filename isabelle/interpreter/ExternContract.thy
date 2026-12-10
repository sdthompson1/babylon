theory ExternContract
  imports InterpState
begin

(* This file defines the obligations that all extern functions are expected to satisfy.
   Discharging these is the responsibility of whoever provides the extern functions. *)

(* An extern function is applied to the world, the type arguments of the call (one
   ground type for each type parameter of the function, in order; see ExternFunc)
   and the values of the term arguments. Each clause below speaks of the function
   applied to all three. *)

(* Typing: for every valid input (type args, term args, world), the extern
   function returns a valid return value of the (substituted) return type, together
   with a valid list of ref updates (one per Ref parameter) at the (substituted)
   Ref-parameter types. The substitution is the one that the type args make: it
   maps each type parameter of the function to the type arg at its position.
   "Valid input" means that there is one type arg for each type parameter, that the
   type args are ground, well-kinded types (but not necessarily runtime types;
   extern functions can be called from ghost code), and that the term args (values)
   have the substituted parameter types. *)
definition extern_fun_well_typed :: "CoreTyEnv \<Rightarrow> FunInfo \<Rightarrow> 'w ExternFunc \<Rightarrow> bool" where
  "extern_fun_well_typed env funInfo externFun =
   (\<forall>world tys vals.
       let tySubst = fmap_of_list (zip (FI_TyArgs funInfo) tys) in
       \<comment> \<open>There is one type argument for each type parameter, and each is a ground,
           well-kinded type in the caller's env.\<close>
       length tys = length (FI_TyArgs funInfo) \<and>
       (\<forall>ty' \<in> set tys. type_tyvars ty' = {} \<and> is_well_kinded env ty') \<and>
       \<comment> \<open>Term arguments (vals) have the substituted parameter types.\<close>
       list_all2 (value_has_type env)
                 vals
                 (map (\<lambda>(ty, _). apply_subst tySubst ty) (FI_TmArgs funInfo))
       \<longrightarrow>
       (case externFun world tys vals of (newWorld, refUpdates, retVal) \<Rightarrow>
          \<comment> \<open>Return value has the substituted return type.\<close>
          value_has_type env retVal (apply_subst tySubst (FI_ReturnType funInfo)) \<and>
          \<comment> \<open>One ref update per Ref parameter, in IF_Args order, at the substituted type.\<close>
          list_all2 (value_has_type env)
                    refUpdates
                    (map (\<lambda>(ty, _). apply_subst tySubst ty)
                         (filter (\<lambda>(_, vor, _). vor = Ref) (FI_TmArgs funInfo)))))"

(* An extern function marked "pure" always returns the same world that was
   passed into it. (This holds for all inputs, not just well-typed ones.) *)
definition extern_fun_respects_purity :: "FunInfo \<Rightarrow> 'w ExternFunc \<Rightarrow> bool" where
  "extern_fun_respects_purity funInfo externFun =
   (\<not> FI_Impure funInfo \<longrightarrow> (\<forall>world tys vals. fst (externFun world tys vals) = world))"

(* Ghost independence: this says that the result of an extern function is unchanged
   by ghost erasure. Specifically, if an extern function is called with all its
   "ghost" arguments omitted, then it returns the same results, except that the
   ghost ref-updates are omitted. The type arguments are the same in both calls:
   there are no ghost type parameters, and ghost erasure does not change the type
   arguments of a call. (This holds for all inputs of the correct length, not just
   well-typed ones.) *)
definition extern_fun_ghost_independent :: "FunInfo \<Rightarrow> 'w ExternFunc \<Rightarrow> bool" where
  "extern_fun_ghost_independent funInfo externFun =
   (\<forall>world tys vals. length vals = length (FI_TmArgs funInfo) \<longrightarrow>
      (case externFun world tys vals of (newWorld, refUpdates, retVal) \<Rightarrow>
         externFun world tys (drop_ghost (param_ghost_flags funInfo) vals)
           = (newWorld, drop_ghost (ref_param_ghost_flags funInfo) refUpdates, retVal)))"

(* The extern fun contract itself is the conjunction of the above clauses. *)
definition extern_fun_contract :: "CoreTyEnv \<Rightarrow> FunInfo \<Rightarrow> 'w ExternFunc \<Rightarrow> bool" where
  "extern_fun_contract env funInfo externFun =
   (extern_fun_well_typed env funInfo externFun \<and>
    extern_fun_respects_purity funInfo externFun \<and>
    extern_fun_ghost_independent funInfo externFun)"

(* A pure extern function returns the world it was given. *)
lemma extern_fun_contract_pure_world:
  assumes "extern_fun_contract env funInfo externFun" and "\<not> FI_Impure funInfo"
  shows "fst (externFun world tys vals) = world"
  using assms unfolding extern_fun_contract_def extern_fun_respects_purity_def by simp

(* An extern function called without its ghost arguments returns the same
   world and value, and the ref updates of the parameters that are not
   ghost. *)
lemma extern_fun_ghost_independentD:
  assumes "extern_fun_ghost_independent funInfo externFun"
    and "length vals = length (FI_TmArgs funInfo)"
    and "externFun world tys vals = (newWorld, refUpdates, retVal)"
  shows "externFun world tys (drop_ghost (param_ghost_flags funInfo) vals)
           = (newWorld, drop_ghost (ref_param_ghost_flags funInfo) refUpdates, retVal)"
proof -
  note inst = assms(1)[unfolded extern_fun_ghost_independent_def,
                       THEN spec[where x = world], THEN spec[where x = tys],
                       THEN spec[where x = vals]]
  from inst assms(2) show ?thesis by (simp add: assms(3))
qed

end
