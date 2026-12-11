theory SimCallFun
  imports SimStmtStep
begin

(* ========================================================================== *)
(* Stage 6c: the function that a call runs                                    *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

(* The generated program has, for every function of the module, the MiniC
   function that lower_function gives. For a function with a body, its
   parameters are fun_params (the return buffer, the sizes, the
   parameters) and its body is the lowering of the Core body in the
   environment fun_cg (CodeGenTyping.thy), from the generator state that
   check_fun_names leaves. *)

context codegen_sim
begin

section \<open>The pieces of the generator\<close>

lemma generated_parts:
  obtains globals init gst' funs where
    "check_module_names m = None" and "check_main m mainName = None"
    and "lower_globals P m \<lparr> CS_Counter = 0,
                            CS_Used = fset_of_list (module_fun_names m) |\<union>| fmdom (TE_GlobalVars genv) |\<union>| {|''main''|} \<rparr>
         = Inr ((globals, init), gst')"
    and "lower_functions m cnames (fset_of_list (module_fun_names m)) fun_used (sorted_list_of_fmap (CM_Functions m))
         = Inr funs"
    and "prog = \<lparr> MP_Globals = globals, MP_Funcs = funs @ [main_fun mainName init] \<rparr>"
    and "fun_used = CS_Used gst'"
proof -
  let ?gst = "\<lparr> CS_Counter = 0,
                 CS_Used = fset_of_list (module_fun_names m) |\<union>| fmdom (TE_GlobalVars genv) |\<union>| {|''main''|} \<rparr>"
  from generated obtain globals init gst' funs where
    cmn: "check_module_names m = None" and cm: "check_main m mainName = None"
    and lg: "lower_globals P m ?gst = Inr ((globals, init), gst')"
    and lfs: "lower_functions m cnames (fset_of_list (module_fun_names m)) (CS_Used gst')
                (sorted_list_of_fmap (CM_Functions m)) = Inr funs"
    and prog: "prog = \<lparr> MP_Globals = globals, MP_Funcs = funs @ [main_fun mainName init] \<rparr>"
    unfolding codegen_module_def Let_def by (auto split: option.splits sum.splits prod.splits)
  have U: "fun_used = CS_Used gst'" unfolding fun_used_def lg by simp
  show thesis by (rule that[OF cmn cm lg lfs[folded U] prog U])
qed


section \<open>The function that is called\<close>

lemma generated_fun:
  assumes cf: "fmlookup (CM_Functions m) f = Some cf"
  obtains mf where "lookup_fun prog f = Some mf"
    and "lower_function m cnames (fset_of_list (module_fun_names m)) fun_used f cf = Inr mf"
proof -
  obtain globals init gst' funs where
    cmn: "check_module_names m = None" and cm: "check_main m mainName = None"
    and lg: "lower_globals P m \<lparr> CS_Counter = 0,
                            CS_Used = fset_of_list (module_fun_names m) |\<union>| fmdom (TE_GlobalVars genv) |\<union>| {|''main''|} \<rparr>
         = Inr ((globals, init), gst')"
    and lfs: "lower_functions m cnames (fset_of_list (module_fun_names m)) fun_used (sorted_list_of_fmap (CM_Functions m))
         = Inr funs"
    and prog: "prog = \<lparr> MP_Globals = globals, MP_Funcs = funs @ [main_fun mainName init] \<rparr>"
    and U: "fun_used = CS_Used gst'"
    by (rule generated_parts)
  note la = lower_functions_Inr[OF lfs]
  have funs_names: "map MF_Name funs = module_fun_names m"
  proof -
    have "list_all2 (\<lambda>fc mf. MF_Name mf = fst fc) (sorted_list_of_fmap (CM_Functions m)) funs"
      using la by (rule list_all2_mono) (rule lower_function_name)
    then show ?thesis unfolding module_fun_names_def by (induction rule: list_all2_induct) simp_all
  qed
  have dist: "distinct (map MF_Name funs)" unfolding funs_names by (rule distinct_module_fun_names)
  from cf have "(f, cf) \<in> set (sorted_list_of_fmap (CM_Functions m))" by (simp add: in_sorted_list_of_fmap)
  then obtain i where i: "i < length (sorted_list_of_fmap (CM_Functions m))"
      "sorted_list_of_fmap (CM_Functions m) ! i = (f, cf)"
    by (auto simp: in_set_conv_nth)
  have lf: "lower_function m cnames (fset_of_list (module_fun_names m)) fun_used f cf = Inr (funs ! i)"
    and len: "length funs = length (sorted_list_of_fmap (CM_Functions m))"
    using la i unfolding list_all2_conv_all_nth by auto
  have mem: "funs ! i \<in> set funs" using i len by simp
  have name: "MF_Name (funs ! i) = f" by (rule lower_function_name[OF lf])
  have "find (\<lambda>x. MF_Name x = f) funs = Some (funs ! i)"
    using find_name_distinct[OF dist mem] name by simp
  then have lk: "lookup_fun prog f = Some (funs ! i)" by (simp add: lookup_fun_def prog find_append_cases)
  show thesis by (rule that[OF lk lf])
qed

(* A function with a body. *)
lemma generated_body:
  assumes cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
  obtains mf info u st1 cg' st2 where "lookup_fun prog f = Some mf"
    and "fmlookup (TE_Functions genv) f = Some info"
    and "check_fun_names (fset_of_list (module_fun_names m)) f cf info \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
         = Inr (u, st1)"
    and "MF_Name mf = f" and "MF_Params mf = fun_params cf info"
    and "MF_Ret mf = rk_cty (ret_kind (FI_ReturnType info))" and "MF_Extern mf = None"
    and "lower_stmts (fun_cg m f cf info) body st1 = Inr ((MF_Body mf, cg'), st2)"
proof -
  from generated_fun[OF cf] obtain mf where lk: "lookup_fun prog f = Some mf"
    and lf: "lower_function m cnames (fset_of_list (module_fun_names m)) fun_used f cf = Inr mf"
    by blast
  from lower_function_Inr[OF lf] obtain info u st1 where
    info: "fmlookup (TE_Functions genv) f = Some info"
    and chk: "check_fun_names (fset_of_list (module_fun_names m)) f cf info \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
              = Inr (u, st1)"
    and nm: "MF_Name mf = f" and ps: "MF_Params mf = fun_params cf info"
    and rt: "MF_Ret mf = rk_cty (ret_kind (FI_ReturnType info))"
    and ex: "CF_Body cf = None \<longrightarrow> MF_Extern mf \<noteq> None"
    and bd: "\<forall>body. CF_Body cf = Some body \<longrightarrow>
           MF_Extern mf = None \<and> (\<exists>cg' st2. lower_stmts (fun_cg m f cf info) body st1 = Inr ((MF_Body mf, cg'), st2))"
    by (elim exE conjE)
  from bd[rule_format, OF body] obtain cg' st2 where ne: "MF_Extern mf = None"
    and ls: "lower_stmts (fun_cg m f cf info) body st1 = Inr ((MF_Body mf, cg'), st2)" by blast
  show thesis by (rule that[OF lk info chk nm ps rt ne ls])
qed

(* A function without a body: an extern function. The program has the
   same prototype for it, and no body: a call of it runs the model that the
   context has for the name (call_fun, calls_extern). *)
lemma generated_extern:
  assumes cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = None"
  obtains mf info cname where "lookup_fun prog f = Some mf"
    and "fmlookup (TE_Functions genv) f = Some info"
    and "MF_Name mf = f" and "MF_Params mf = fun_params cf info"
    and "MF_Ret mf = rk_cty (ret_kind (FI_ReturnType info))" and "MF_Extern mf = Some cname"
proof -
  from generated_fun[OF cf] obtain mf where lk: "lookup_fun prog f = Some mf"
    and lf: "lower_function m cnames (fset_of_list (module_fun_names m)) fun_used f cf = Inr mf"
    by blast
  from lower_function_Inr[OF lf] obtain info u st1 where
    info: "fmlookup (TE_Functions genv) f = Some info"
    and chk: "check_fun_names (fset_of_list (module_fun_names m)) f cf info \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
              = Inr (u, st1)"
    and nm: "MF_Name mf = f" and ps: "MF_Params mf = fun_params cf info"
    and rt: "MF_Ret mf = rk_cty (ret_kind (FI_ReturnType info))"
    and ex: "CF_Body cf = None \<longrightarrow> MF_Extern mf \<noteq> None"
    and bd: "\<forall>body. CF_Body cf = Some body \<longrightarrow>
           MF_Extern mf = None \<and> (\<exists>cg' st2. lower_stmts (fun_cg m f cf info) body st1 = Inr ((MF_Body mf, cg'), st2))"
    by (elim exE conjE)
  from ex body obtain cname where ne: "MF_Extern mf = Some cname" by auto
  show thesis by (rule that[OF lk info nm ps rt ne])
qed

section \<open>What the module's typing says of it\<close>

(* The module is ghost free: no function is ghost or has a ghost parameter,
   and none has a contract (so checked_call checks nothing). *)
lemma fun_info_exec:
  assumes "fmlookup (TE_Functions genv) f = Some info"
  shows "FI_Ghost info = NotGhost" and "no_ghost_params info"
    and "FI_Requires info = []" and "FI_Ensures info = []"
  using gf assms unfolding core_module_ghost_free_def by blast+

(* The body is typed, in executable mode, in the environment that the
   generator lowers it in, and it is ghost free. *)
lemma generated_body_typed:
  assumes cf: "fmlookup (CM_Functions m) f = Some cf" and body: "CF_Body cf = Some body"
    and info: "fmlookup (TE_Functions genv) f = Some info"
  shows "length (CF_Args cf) = length (FI_TmArgs info)" and "distinct (CF_Args cf)"
    and "\<exists>env'. core_statement_list_type (CG_TyEnv (fun_cg m f cf info)) NotGhost body = Some env'"
    and "core_statement_list_ghost_free body"
proof -
  have nwt: "normalized_module_well_typed m" using wt norm core_module_well_typed_on_normalized by blast
  then have mf: "module_functions_well_typed genv (CM_Functions m)"
    unfolding normalized_module_well_typed_def by blast
  from mf[unfolded module_functions_well_typed_def, rule_format, OF cf] obtain info' where
    i': "fmlookup (TE_Functions genv) f = Some info'"
    and len: "length (CF_Args cf) = length (FI_TmArgs info')" and dist: "distinct (CF_Args cf)"
    and bt: "case CF_Body cf of None \<Rightarrow> True
             | Some body \<Rightarrow> core_statement_list_type (module_body_env_for genv (CF_Args cf) info')
                               (FI_Ghost info') body \<noteq> None"
    and ct: "fun_contracts_well_typed genv info'"
    by (elim exE conjE)
  from i' info have ii: "info' = info" by simp
  show "length (CF_Args cf) = length (FI_TmArgs info)" using len unfolding ii .
  show "distinct (CF_Args cf)" by (rule dist)
  have ng: "FI_Ghost info = NotGhost" by (rule fun_info_exec(1)[OF info])
  from bt have "core_statement_list_type (module_body_env_for genv (CF_Args cf) info) NotGhost body \<noteq> None"
    unfolding ii body ng by simp
  then show "\<exists>env'. core_statement_list_type (CG_TyEnv (fun_cg m f cf info)) NotGhost body = Some env'"
    unfolding fun_cg_def by simp
  show "core_statement_list_ghost_free body"
    using gf cf body unfolding core_module_ghost_free_def by blast
qed

end

end
