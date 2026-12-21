theory SimCallExtCore
  imports SimCallStmt SimCallExtern
begin

(* ========================================================================== *)
(* Stage 6d: Core's side of a call of an extern function, any parameters      *)
(* (minic/DESIGN.md, sections 6.2 and 12)                                     *)
(* ========================================================================== *)

(* call_core_extern_pure (SimCallExtern.thy) is Core's side of a call of an
   extern function all of whose parameters are by value. This is the same
   for any parameters, as the statement form of the call claim needs it:
   the facts about the arguments are those of a function with a body
   (call_core_any, SimCallCore.thy), and then, in place of the body, the
   Core function is applied to the world, the type arguments and the
   values, and its updates are written back to the locations of the ref
   arguments, in parameter order (apply_ref_updates). *)

section \<open>The locations of the ref arguments\<close>

(* call_body picks the results of the ref arguments out of the list of all
   the lvalue results. When each of them is a location, that is the list of
   the locations by the positions of the ref parameters. *)
lemma rights_pick:
  assumes "length xs = length ys" and "\<forall>i < length xs. P (xs ! i) \<longrightarrow> (\<exists>l. ys ! i = Inr l)"
  shows "rights (map (\<lambda>(x, y). if P x then y else Inl e) (zip xs ys))
         = map (\<lambda>i. projr (ys ! i)) (filter (\<lambda>i. P (xs ! i)) [0..<length xs])"
  using assms
proof (induction xs ys rule: list_induct2)
  case Nil
  then show ?case by simp
next
  case (Cons x xs y ys)
  have rest: "\<forall>i < length xs. P (xs ! i) \<longrightarrow> (\<exists>l. ys ! i = Inr l)"
  proof (intro allI impI)
    fix i assume "i < length xs" and "P (xs ! i)"
    with Cons.prems[rule_format, of "Suc i"] show "\<exists>l. ys ! i = Inr l" by simp
  qed
  have up: "[0..<length (x # xs)] = 0 # map Suc [0..<length xs]"
    by (simp add: upt_conv_Cons map_Suc_upt del: upt_Suc)
  have tl: "map (\<lambda>i. projr ((y # ys) ! i)) (filter (\<lambda>i. P ((x # xs) ! i)) (map Suc [0..<length xs]))
            = map (\<lambda>i. projr (ys ! i)) (filter (\<lambda>i. P (xs ! i)) [0..<length xs])"
    by (simp add: filter_map comp_def)
  show ?case
  proof (cases "P x")
    case True
    with Cons.prems[rule_format, of 0] obtain l where y: "y = Inr l" by auto
    show ?thesis unfolding up using True y Cons.IH[OF rest] tl by simp
  next
    case False
    show ?thesis unfolding up using False Cons.IH[OF rest] tl by simp
  qed
qed

lemma ref_params_nth:
  assumes "k < length (ref_params info)"
  shows "ref_params info ! k < length (FI_TmArgs info)"
    and "fst (snd (FI_TmArgs info ! (ref_params info ! k))) = Ref"
proof -
  have "ref_params info ! k \<in> set (ref_params info)" using assms by simp
  then show "ref_params info ! k < length (FI_TmArgs info)"
    and "fst (snd (FI_TmArgs info ! (ref_params info ! k))) = Ref"
    unfolding ref_params_def by simp_all
qed

lemma ref_params_distinct: "distinct (ref_params info)"
  unfolding ref_params_def by simp

lemma ref_params_mem:
  "i \<in> set (ref_params info) \<longleftrightarrow> i < length (FI_TmArgs info) \<and> fst (snd (FI_TmArgs info ! i)) = Ref"
  unfolding ref_params_def by auto

(* The updates of a list of locations, taken apart: one update after
   another. *)
lemma apply_ref_updates_length:
  "apply_ref_updates st locs us = Inr st' \<Longrightarrow> length us = length locs"
  by (induction st locs us arbitrary: st' rule: apply_ref_updates.induct)
     (auto simp: Let_def split: sum.splits)


context codegen_sim
begin

section \<open>Core's side of the call\<close>

(* A successful call of a function without a body: the arguments evaluated
   in the caller's state, each as a writable lvalue and as a term; the ref
   arguments resolved; the outcome of the aliasing check; the Core function
   applied to the world, the type arguments and the values; its updates
   written to the locations of the ref arguments in parameter order, from
   the caller's state with the new world; and the check of the returned
   value in the caller's state. Core binds the arguments also for a function
   without a body (the fold of process_one_arg); the state that this gives
   is not used by the call, and is what the entry of the call is stated for
   (ext_entry, SimCallExtArgs.thy). The Core function is well typed: its
   updates have the types of the ref parameters (the state matches the
   environment). *)
lemma call_core_extern:
  fixes st st' :: "'w InterpState"
  assumes fr: "frame_rel cg fm st ms"
    and info: "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
    and call: "interp_function_call d (Suc k) st f tys args = Inr (st', v)"
  shows "\<exists>E rrs vs w' us ifargs stn.
           extern_ok f E \<and> extern_fun_well_typed genv info E
           \<and> length rrs = length (FI_TmArgs info) \<and> length vs = length (FI_TmArgs info)
           \<and> length args = length (FI_TmArgs info)
           \<and> (\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i))
           \<and> (\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i))
           \<and> (\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p)))
           \<and> (\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                 (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                 interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                 interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2)
           \<and> E (IS_World st) (map (ity st) tys) vs = Some (w', us, v)
           \<and> apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'
           \<and> value_position st (Inr v) = Inr v
           \<and> map fst ifargs = CF_Args cf \<and> length ifargs = length (FI_TmArgs info)
           \<and> (\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i)))
           \<and> fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
proof -
  from call_core_any[OF fr info cf call] obtain ifn rrs vs pre where
    ifl: "fmlookup (IS_Functions st) f = Some ifn"
    and ifn: "map fst (IF_Args ifn) = CF_Args cf"
    and ial: "length (IF_Args ifn) = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (IF_Args ifn). fst (snd (IF_Args ifn ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)" and lvs: "length vs = length (FI_TmArgs info)"
    and alen: "length args = length (FI_TmArgs info)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and refok: "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> (\<exists>a p. rrs ! i = Inr (a, p))"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                 (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                 interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                 interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and fold: "fold process_one_arg (zip (IF_Args ifn) (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr pre"
    and cb: "call_body (interp_statement_list d k) st ifn (map (ity st) tys) rrs (map Inr vs) pre = Inr (st', v)"
    by (elim exE conjE)
  from fr_funs[OF fr] cf have
    "\<exists>ifn. fmlookup (IS_Functions st) f = Some ifn \<and> map fst (IF_Args ifn) = CF_Args cf
        \<and> (case CF_Body cf of Some body \<Rightarrow> IF_Body ifn = Inl body
            | None \<Rightarrow> (\<exists>E. IF_Body ifn = Inr E \<and> extern_ok f E))"
    unfolding funs_rel_def by blast
  with body ifl obtain E where ifb: "IF_Body ifn = Inr E" and ok: "extern_ok f E" by auto
  have wt: "extern_fun_well_typed genv info E"
  proof -
    from fr_matches[OF fr] have fe: "funs_exist_in_state st (CG_TyEnv cg)" unfolding state_matches_env_def by blast
    from fe[unfolded funs_exist_in_state_def, rule_format, OF info] ifl
    have "fun_info_matches_interp_fun (CG_TyEnv cg) info ifn" by simp
    then have "extern_fun_contract (CG_TyEnv cg) info E" unfolding fun_info_matches_interp_fun_def ifb by simp
    then have "extern_fun_contract genv info E"
      unfolding extern_fun_contract_ground_cong_env[OF same_tablesD(2,1)[OF fr_tables[OF fr]]] .
    then show ?thesis unfolding extern_fun_contract_def by blast
  qed
  \<comment> \<open>the locations that are updated: those of the ref arguments, in parameter order\<close>
  have pick: "rights (map (\<lambda>(x, y). if fst (snd x) = Ref then y else Inl TypeError) (zip (IF_Args ifn) rrs))
              = map (\<lambda>i. projr (rrs ! i)) (filter (\<lambda>i. fst (snd (IF_Args ifn ! i)) = Ref) [0..<length (IF_Args ifn)])"
  proof (rule rights_pick)
    show "length (IF_Args ifn) = length rrs" using ial lrr by simp
    show "\<forall>i < length (IF_Args ifn). fst (snd (IF_Args ifn ! i)) = Ref \<longrightarrow> (\<exists>l. rrs ! i = Inr l)"
      using ifv refok ial alen by auto
  qed
  have same: "(\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
              = (\<lambda>(x :: string \<times> VarOrRef \<times> GhostOrNot, y :: InterpError + nat \<times> LValuePath list).
                    if fst (snd x) = Ref then y else Inl TypeError)"
    by (auto simp: fun_eq_iff)
  have flt: "filter (\<lambda>i. fst (snd (IF_Args ifn ! i)) = Ref) [0..<length (IF_Args ifn)] = ref_params info"
    unfolding ref_params_def ial by (rule filter_cong) (use ifv ial in auto)
  have refs: "rights (map (\<lambda>((_, vr, _), refResult). if vr = Ref then refResult else Inl TypeError)
                          (zip (IF_Args ifn) rrs))
              = map (\<lambda>i. projr (rrs ! i)) (ref_params info)"
    unfolding same pick flt ..
  from cb obtain w' us r where Er: "E (IS_World st) (map (ity st) tys) vs = Some (w', us, r)"
    unfolding call_body_def ifb
    by (cases "E (IS_World st) (map (ity st) tys) vs") (auto simp: Let_def)
  from cb have "(case apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us of
                   Inr finalState \<Rightarrow>
                     (case value_position st (Inr r) of
                        Inl err \<Rightarrow> Inl err
                      | Inr _ \<Rightarrow> Inr (finalState, r))
                 | Inl err \<Rightarrow> Inl err) = Inr (st', v)"
    unfolding call_body_def ifb by (simp add: Let_def refs Er)
  then have aru: "apply_ref_updates (st \<lparr> IS_World := w' \<rparr>) (map (\<lambda>i. projr (rrs ! i)) (ref_params info)) us = Inr st'"
    and rv: "r = v" and vp: "value_position st (Inr v) = Inr v"
    by (auto split: sum.splits dest: value_position_InrD)
  have ifv': "\<forall>i < length (FI_TmArgs info). fst (snd (IF_Args ifn ! i)) = fst (snd (FI_TmArgs info ! i))"
    using ifv ial by simp
  show ?thesis
    by (rule exI[of _ E], rule exI[of _ rrs], rule exI[of _ vs], rule exI[of _ w'], rule exI[of _ us],
        rule exI[of _ "IF_Args ifn"], rule exI[of _ pre])
       (intro conjI ok wt lrr lvs alen rrsdef evs refok nal Er[unfolded rv] aru vp ifn ial ifv' fold)
qed

end

end
