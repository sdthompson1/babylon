theory SimCallEnterInv
  imports SimCallEmpty
begin

(* ========================================================================== *)
(* Stage 6c: the statement invariant at the entry of a callee                 *)
(* (minic/DESIGN.md, section 12)                                              *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>A by-value argument that is passed by pointer\<close>

(* Core binds a by-value argument as a copy; the generated code passes the
   address of the argument's place, and the parameter becomes a const cell of
   the callee whose region is that place. The cell has to be apart from what
   the callee can write (share_ok), which is the targets of its ref
   parameters. What the caller knows of the place is one of two things:

    - the argument resolved, as an lvalue, to a location in a mutable cell,
      and the place is a place of that location: the aliasing check of the
      call keeps it apart from every ref argument;
    - the place is protected against the caller's whole write set (prot_ok,
      the notion of the sharing clause): it is storage that the argument's
      own statements allocated, or a part of a const cell of the caller or
      of a global. The callee's write set is inside the caller's. *)
definition arg_apart :: "nat \<Rightarrow> nat set \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreType \<Rightarrow> VarOrRef
                         \<Rightarrow> CoreTerm \<Rightarrow> MVal \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "arg_apart k F fm st ms pty vor a av ty v \<longleftrightarrow>
     (vor = Var \<longrightarrow> \<not> is_scalar pty \<longrightarrow>
        (\<exists>b off. av = MV_Ptr (MP_Addr b off)
           \<and> ((\<exists>adr path. interp_lvalue d k False st a = Inr (adr, path) \<and> adr \<in> FM_Mut fm
                  \<and> lv_place F fm ms adr path (MP_Addr b off))
              \<or> prot_ok fm st ms ty v (b, off))))"


section \<open>Protection against a write set that is inside another\<close>

(* A range that is disjoint from rg, in a block that is not in X, is
   disjoint from every range that is inside rg or in a block of X. *)
lemma disjoint_inside:
  assumes d: "ptr_regions_disjoint rho rg" and nx: "\<And>b off. fst rho = MP_Addr b off \<Longrightarrow> b \<notin> X"
    and ins: "inside rg' rg X"
  shows "ptr_regions_disjoint rho rg'"
proof (cases "fst rho")
  case MP_Null
  then show ?thesis unfolding ptr_regions_disjoint_def by simp
next
  case A: (MP_Addr b off)
  show ?thesis
  proof (cases "fst rg'")
    case MP_Null
    then show ?thesis unfolding ptr_regions_disjoint_def A by simp
  next
    case A': (MP_Addr b' off')
    from ins[unfolded inside_def, rule_format, OF A'] show ?thesis
    proof
      assume "b' \<in> X"
      with nx[OF A] have "b \<noteq> b'" by blast
      then show ?thesis unfolding ptr_regions_disjoint_def A A' by simp
    next
      assume "\<exists>off1. fst rg = MP_Addr b' off1 \<and> off1 \<le> off' \<and> off' + snd rg' \<le> off1 + snd rg"
      then obtain off1 where f: "fst rg = MP_Addr b' off1" and l1: "off1 \<le> off'"
        and l2: "off' + snd rg' \<le> off1 + snd rg" by blast
      from d[unfolded ptr_regions_disjoint_def A f]
      have "b \<noteq> b' \<or> off + snd rho \<le> off1 \<or> off1 + snd rg \<le> off" by simp
      then show ?thesis unfolding ptr_regions_disjoint_def A A' using l1 l2 by auto
    qed
  qed
qed

(* What is protected against a write set is protected against a write set
   that is inside it (every range inside one of its ranges or in one of its
   blocks; the blocks among its blocks). *)
lemma prot_in_inside:
  assumes pi: "prot_in R X mem ty v r"
    and ins: "\<And>rg'. rg' \<in> R' \<Longrightarrow> \<exists>rg \<in> R. inside rg' rg X" and sub: "X' \<subseteq> X"
  shows "prot_in R' X' mem ty v r"
proof -
  note P = pi[unfolded prot_in_def]
  have nr: "fst r \<notin> X" and nc: "cell_reach genv enc mem ty v r \<inter> X = {}" using P by blast+
  have own: "ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg'" if "rg' \<in> R'" for rg'
  proof -
    from ins[OF that] obtain rg where rg: "rg \<in> R" and i: "inside rg' rg X" by blast
    from P rg have d: "ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg" by blast
    show ?thesis by (rule disjoint_inside[OF d _ i]) (use nr in \<open>simp add: region_ptr_def\<close>)
  qed
  have rng: "ptr_regions_disjoint rho rg'" if "rg' \<in> R'" and rho: "rho \<in> cell_ranges mem ty v r" for rg' rho
  proof -
    from ins[OF that(1)] obtain rg where rg: "rg \<in> R" and i: "inside rg' rg X" by blast
    from P rg rho have d: "ptr_regions_disjoint rho rg" by blast
    show ?thesis
    proof (rule disjoint_inside[OF d _ i])
      fix b off assume f: "fst rho = MP_Addr b off"
      from rho obtain bs where rb: "region_bytes genv enc mem ty r = Some bs"
        and m: "rho \<in> reach_ranges genv enc mem ty v bs"
        unfolding cell_ranges_def by (auto split: option.splits)
      from f m have "(MP_Addr b off, snd rho) \<in> reach_ranges genv enc mem ty v bs" by (metis prod.collapse)
      then have "b \<in> cell_reach genv enc mem ty v r" unfolding cell_reach_def rb reach_ranges_blocks by auto
      with nc show "b \<notin> X" by blast
    qed
  qed
  show ?thesis unfolding prot_in_def using own rng nr nc sub by blast
qed

(* A cell whose block and reached blocks are apart, as blocks, from a write
   set is protected against it. *)
lemma prot_in_blocks:
  assumes rB: "fst r \<notin> B" and cB: "cell_reach genv enc mem ty v r \<inter> B = {}"
    and RB: "\<And>b off n. (MP_Addr b off, n) \<in> R \<Longrightarrow> b \<in> B" and XB: "X \<subseteq> B"
  shows "prot_in R X mem ty v r"
  unfolding prot_in_def
proof (intro conjI ballI)
  fix rg assume rg: "rg \<in> R"
  show "ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg"
  proof (cases "fst rg")
    case MP_Null
    then show ?thesis unfolding ptr_regions_disjoint_def by (simp add: region_ptr_def)
  next
    case (MP_Addr b off)
    then have "(MP_Addr b off, snd rg) \<in> R" using rg by (metis prod.collapse)
    from RB[OF this] rB have "fst r \<noteq> b" by blast
    then show ?thesis unfolding ptr_regions_disjoint_def MP_Addr by (simp add: region_ptr_def)
  qed
next
  fix rg rho assume rg: "rg \<in> R" and rho: "rho \<in> cell_ranges mem ty v r"
  show "ptr_regions_disjoint rho rg"
  proof (cases "fst rho")
    case MP_Null
    then show ?thesis unfolding ptr_regions_disjoint_def by simp
  next
    case A: (MP_Addr b off)
    from rho obtain bs where rb: "region_bytes genv enc mem ty r = Some bs"
      and m: "rho \<in> reach_ranges genv enc mem ty v bs"
      unfolding cell_ranges_def by (auto split: option.splits)
    from A m have "(MP_Addr b off, snd rho) \<in> reach_ranges genv enc mem ty v bs" by (metis prod.collapse)
    then have bc: "b \<in> cell_reach genv enc mem ty v r" unfolding cell_reach_def rb reach_ranges_blocks by auto
    show ?thesis
    proof (cases "fst rg")
      case MP_Null
      then show ?thesis unfolding ptr_regions_disjoint_def A by simp
    next
      case A': (MP_Addr b' off')
      then have "(MP_Addr b' off', snd rg) \<in> R" using rg by (metis prod.collapse)
      from RB[OF this] bc cB have "b \<noteq> b'" by blast
      then show ?thesis unfolding ptr_regions_disjoint_def A A' by simp
    qed
  qed
next
  show "fst r \<notin> X" using rB XB by blast
  show "cell_reach genv enc mem ty v r \<inter> X = {}" using cB XB by blast
qed


section \<open>Below a descriptor: the data block\<close>

(* A walk from a descriptor that reads it ends at a node that does not reach
   the descriptor's data block (below_desc, SimCallWalk.thy, for that
   block). *)
lemma below_desc_data:
  "gnode mem (CoreTy_Array elemTy dims) q0 v bs \<Longrightarrow> \<not> dims_all_fixed dims
   \<Longrightarrow> place_of G genv enc mem (CoreTy_Array elemTy dims) q0 path q \<Longrightarrow> get_value_at_path v path = Inr v'
   \<Longrightarrow> reads_on path \<Longrightarrow> desc_ptr enc bs = Some (MP_Addr blk off)
   \<Longrightarrow> \<exists>ty' bs'. type_at_path genv (CoreTy_Array elemTy dims) path = Some ty' \<and> gnode mem ty' q v' bs'
          \<and> blk \<notin> wr_reach mem ty' v' bs'"
proof (induction path arbitrary: dims q0 v bs)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  let ?T = "CoreTy_Array elemTy dims"
  note nd = Cons.prems(1) and nf = Cons.prems(2) and dp = Cons.prems(6)
  from Cons.prems(3) obtain q1 ty1 where sp: "step_place G genv enc mem ?T q0 s q1"
    and t1: "type_at_path genv ?T [s] = Some ty1"
    and po: "place_of G genv enc mem ty1 q1 rest q" by auto
  from Cons.prems(4) obtain v1 where sg: "step_get v s = Some v1"
    and g1: "get_value_at_path v1 rest = Inr v'"
    by (auto simp: get_value_at_path_Cons)
  from gnode_step[OF nd sp t1 sg] obtain bs1 where n1: "gnode mem ty1 q1 v1 bs1" by blast
  show ?case
  proof (cases "\<not> is_cast s \<or> (\<exists>dims'. s = LVPath_ArrayCast dims' \<and> dims_all_fixed dims')")
    case rs: True
    from gnode_walk[OF n1 po g1] obtain ty' bs' where tp: "type_at_path genv ty1 rest = Some ty'"
      and n': "gnode mem ty' q v' bs'" and w': "wr_reach mem ty' v' bs' \<subseteq> wr_reach mem ty1 v1 bs1" by blast
    have t: "type_at_path genv ?T (s # rest) = Some ty'"
      unfolding type_at_path_Cons1_Some[OF t1] by (rule tp)
    have "blk \<notin> wr_reach mem ty1 v1 bs1" by (rule read_step_data[OF nd nf sp t1 sg rs n1 dp])
    with w' have "blk \<notin> wr_reach mem ty' v' bs'" by blast
    with t n' show ?thesis by blast
  next
    case False
    then obtain dims' where s: "s = LVPath_ArrayCast dims'" and nf': "\<not> dims_all_fixed dims'"
      unfolding is_cast_iff by blast
    have ro: "reads_on rest" using Cons.prems(5) False unfolding reads_on_Cons by blast
    from sg[unfolded s] obtain al sizes elems where v: "v = CV_Array al sizes elems" by (cases v) auto
    from sg[unfolded s v] have match: "sizes_match_dims sizes dims'"
      and v1: "v1 = CV_Array (allocatable_dims dims') sizes elems"
      by (auto split: if_splits)
    from t1[unfolded s] have alloc: "allocatable_dims dims' \<longrightarrow> allocatable_dims dims"
      and ty1: "ty1 = CoreTy_Array elemTy dims'"
      by (auto split: if_splits)
    let ?T' = "CoreTy_Array elemTy dims'"
    have same: "dims_all_fixed dims' = dims_all_fixed dims" using nf nf' by simp
    from sp[unfolded s step_place_cast] same have q: "q1 = q0" by simp
    note rep1 = gnodeD(2)[OF nd, unfolded v]
    note S = step_place_sound_cast_same[OF venc rep1 match same alloc, of "allocatable_dims dims'"]
    have gs: "gsz genv enc ?T' = gsz genv enc ?T" by (rule conjunct1[OF conjunct2[OF S]])
    have be: "bs1 = bs" using gnodeD(1)[OF n1, unfolded ty1 q gs] gnodeD(1)[OF nd] by simp
    from Cons.IH[OF n1[unfolded ty1] nf' po[unfolded ty1] g1 ro dp[folded be]] obtain ty' bs' where
      tp: "type_at_path genv ?T' rest = Some ty'" and n': "gnode mem ty' q v' bs'"
      and W: "blk \<notin> wr_reach mem ty' v' bs'" by blast
    have t: "type_at_path genv ?T (s # rest) = Some ty'"
      unfolding type_at_path_Cons1_Some[OF t1] ty1 by (rule tp)
    show ?thesis using t n' W by blast
  qed
qed


section \<open>Casts that end at an allocatable array\<close>

(* Well-kinded dimensions of a complete array type that are not all fixed
   are allocatable. *)
lemma complete_dims_allocatable:
  assumes wk: "array_dims_well_kinded dims" and cT: "is_complete_type (CoreTy_Array ety dims)"
    and nf: "\<not> dims_all_fixed dims"
  shows "allocatable_dims dims"
proof -
  from wk have ne: "dims \<noteq> []" and un: "dims_uniform dims" unfolding array_dims_well_kinded_def by blast+
  from dims_uniform_cases[OF un] nf have nfx: "list_all (\<lambda>d. dim_category d \<noteq> DimCat_Fixed) dims" by blast
  from ne obtain d ds where dd: "dims = d # ds" by (cases dims) auto
  from nfx dd have d1: "dim_category d \<noteq> DimCat_Fixed" by simp
  from cT dd have d2: "d \<noteq> CoreDim_Unknown" by simp
  from d1 d2 have "d = CoreDim_Allocatable" by (cases d) simp_all
  then show ?thesis unfolding allocatable_dims_def dd by simp
qed

(* A walk of casts that ends at a type with an allocatable dimension starts
   at such a type and keeps the place and the size: a cast to an
   allocatable array is from one (type_at_path), and between two descriptor
   types the place is the same. *)
lemma alloc_casts_same:
  assumes rd0: "mem_read mem qk (gsz genv enc tyk) = Some bsk" and rep0: "rep_val genv enc hmap mem tyk vk bsk"
  shows "place_of G genv enc mem tyk qk cs q1 \<Longrightarrow> \<forall>s \<in> set cs. is_cast s
         \<Longrightarrow> type_at_path genv tyk cs = Some (CoreTy_Array ety dims) \<Longrightarrow> allocatable_dims dims
         \<Longrightarrow> get_value_at_path vk cs = Inr v1
         \<Longrightarrow> q1 = qk \<and> gsz genv enc tyk = gsz genv enc (CoreTy_Array ety dims)
             \<and> (\<exists>dimsk. tyk = CoreTy_Array ety dimsk \<and> allocatable_dims dimsk)"
proof (induction cs arbitrary: q1 dims v1 rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc s xs)
  from snoc.prems(2) obtain dimsL where s: "s = LVPath_ArrayCast dimsL" by (auto simp: is_cast_iff)
  from snoc.prems(1)[unfolded place_of_snoc] obtain q' ty' ty2 where pl': "place_of G genv enc mem tyk qk xs q'"
    and tp': "type_at_path genv tyk xs = Some ty'"
    and stp: "step_place G genv enc mem ty' q' s q1" and tps: "type_at_path genv ty' [s] = Some ty2" by blast
  have t2: "ty2 = CoreTy_Array ety dims"
    using snoc.prems(3) tp' tps by (simp add: PlaceOf.type_at_path_append)
  from tps[unfolded s t2] obtain dimsP where ty': "ty' = CoreTy_Array ety dimsP" and dl: "dimsL = dims"
    and al: "allocatable_dims dimsL \<longrightarrow> allocatable_dims dimsP"
    by (cases ty') (auto split: if_splits)
  from al dl snoc.prems(4) have alP: "allocatable_dims dimsP" by simp
  from snoc.prems(5)[unfolded get_value_at_path_snoc] obtain v' where gv': "get_value_at_path vk xs = Inr v'"
    and sg: "step_get v' s = Some v1" by blast
  have casts: "\<forall>s \<in> set xs. is_cast s" using snoc.prems(2) by simp
  from snoc.IH[OF pl' casts tp'[unfolded ty'] alP gv'] have qe: "q' = qk"
    and ge: "gsz genv enc tyk = gsz genv enc (CoreTy_Array ety dimsP)"
    and kd: "\<exists>dimsk. tyk = CoreTy_Array ety dimsk \<and> allocatable_dims dimsk" by blast+
  have nfP: "\<not> dims_all_fixed dimsP" using alP dims_all_fixed_not_allocatable by blast
  have nfL: "\<not> dims_all_fixed dims" using snoc.prems(4) dims_all_fixed_not_allocatable by blast
  from stp[unfolded ty' s dl step_place_cast] nfP nfL have q1: "q1 = q'" by simp
  from place_of_sound[OF venc rep0 rd0 pl' gv'] tp' obtain bs1 where
    rep1: "rep_val genv enc hmap mem ty' v' bs1" by auto
  from sg[unfolded s] obtain al' sizes elems where v': "v' = CV_Array al' sizes elems" by (cases v') auto
  from sg[unfolded s v' dl] have m': "sizes_match_dims sizes dims" by (auto split: if_splits)
  have m: "sizes_match_dims sizes dimsP" by (rule rep_val_Desc_E[OF rep1[unfolded ty' v'] nfP])
  have len: "length dims = length dimsP"
    using RepVal.sizes_match_dims_length[OF m] RepVal.sizes_match_dims_length[OF m'] by simp
  have g: "gsz genv enc (CoreTy_Array ety dims) = gsz genv enc (CoreTy_Array ety dimsP)" using nfP nfL len by simp
  show ?case using q1 qe ge g kd by simp
qed


section \<open>The normal form of a path that ends in casts\<close>

lemma norm_path_casts: "\<forall>x \<in> set t. is_cast x \<Longrightarrow> norm_path t = t"
proof (induction t)
  case (Cons s r)
  have "strip_casts r = []" using Cons.prems by (simp add: strip_casts_filter filter_empty_conv)
  then show ?case using Cons by simp
qed simp

lemma norm_path_append_casts:
  assumes "\<forall>x \<in> set t. is_cast x"
  shows "norm_path (p @ t) = norm_path p @ t"
proof (induction p)
  case Nil
  show ?case using norm_path_casts[OF assms] by simp
next
  case (Cons s r)
  have "strip_casts (r @ t) = strip_casts r" by (rule strip_casts_append_casts[OF assms])
  then show ?case using Cons by simp
qed


section \<open>The invariant at entry, clause by clause\<close>

(* The setting: the hypotheses of call_enter, and the frame map fmn that
   call_enter_rel gives, with what it says of the cells (parg_inv for those
   of the caller, pcells for those of the by-value parameters). It is a
   locale, so that the exit of the callee (SimCallView.thy) can extend it. *)
end

locale call_entry = codegen_sim m cnames mainName prog enc P hmap d ctx
  for m and cnames and mainName and prog and enc and P and hmap and d and ctx :: "'w MContext" +
  fixes cg :: CGEnv and fm fm0 fmn :: FrameMap and st stn :: "'w InterpState" and ms1 ms0 :: "'w MState"
    and f :: string and cf :: CoreFunction and info :: FunInfo and tys :: "CoreType list"
    and args :: "CoreTerm list" and vs :: "CoreValue list" and rvals svals avals :: "MVal list"
    and rrs :: "(InterpError + nat \<times> LValuePath list) list"
    and ifargs :: "(string \<times> VarOrRef \<times> GhostOrNot) list" and subst :: TypeSubst
    and R :: "Region option" and W :: "(nat \<times> LValuePath list \<times> MPtr) set" and K :: "(nat \<times> LValuePath list) set"
    and F1 T :: "nat set" and k :: nat
  assumes fr: "frame_rel cg fm st ms1" and si: "stmt_inv cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and cok: "callok st (f, tys)"
    and F1: "FM_Foot fm \<subseteq> F1" and F1b: "F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and bp: "bind_params enc (ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>) (fun_params cf info)
               (rvals @ svals @ avals) = Some ms0"
    and lr: "length rvals = length (ret_params info)" and ls: "length svals = length tys"
    and la: "length avals = length (FI_TmArgs info)"
    and sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and rbne: "\<forall>r' r. FM_Ret fm = Some r' \<longrightarrow> R = Some r \<longrightarrow> fst r' \<noteq> fst r"
    and lvs: "length vs = length (FI_TmArgs info)" and alen: "length args = length (FI_TmArgs info)"
    and args: "\<forall>i < length (FI_TmArgs info). \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                 \<and> arg_ok F1 st ms1 (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) e
                      (apply_subst subst (fst (FI_TmArgs info ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
    and refs: "\<forall>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow>
                 (\<exists>adr path q. rrs ! i = Inr (adr, path) \<and> avals ! i = MV_Ptr q
                    \<and> adr < length (IS_Store st)
                    \<and> type_at_path genv (FM_Typing fm ! adr) path
                        = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                    \<and> lv_place F1 fm ms1 adr path q)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and apart: "\<forall>i < length (FI_TmArgs info). arg_apart k F1 fm st ms1 (fst (FI_TmArgs info ! i))
                  (fst (snd (FI_TmArgs info ! i))) (args ! i) (avals ! i)
                  (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i)"
    and Tnew: "T \<inter> FM_Foot fm = {}" and TF1: "T \<subseteq> F1"
    and walks: "\<forall>i < length (FI_TmArgs info).
                  param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) \<longrightarrow>
                  (\<exists>e. eval_expr enc ms1 e = Some (avals ! i)
                     \<and> arg_walk cg k T fm st ms1 (args ! i) e
                           (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i))"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and fm0: "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)},
                         FM_Base := MM_Next (MS_Mem ms1), FM_StoreBase := length (IS_Store st),
                         FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>"
    and W: "W = {(a, p, q). \<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref
                     \<and> rrs ! i = Inr (a, p) \<and> avals ! i = MV_Ptr q}"
    and K: "K = FM_Keep fm \<union> {(a, p). \<exists>q. (a, p, q) \<in> FM_Wr fm}"
    and frn: "frame_rel (fun_cg m f cf info) fmn stn ms0"
    and pinv: "parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    and pcs: "pcells (param_cell st ms0 (FM_Foot fm0) (MM_Next (MS_Mem ms1)) info subst vs avals)
                 (cleared st info tys) ifargs (length (FI_TmArgs info)) fmn stn"
    and pvars: "\<forall>i < length (FI_TmArgs info). var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i)
                   (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))) (avals ! i)"
    and pnew: "\<forall>x \<in> fst ` set (fun_params cf info). \<exists>cty b. fmlookup (MS_Locals ms0) x = Some (MVar_Scalar cty b)
                   \<and> MM_Next (MS_Mem ms1) \<le> b \<and> b < MM_Next (MS_Mem ms0)"
    and pret: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>r. R = Some r \<and> var_holds (FM_Foot fm0) ms0 ret_param CTy_CharPtr (MV_Ptr (region_ptr r)))"
begin

lemma ce_fields:
  shows "FM_Mut fmn = FM_Mut fm" and "FM_Wr fmn = W" and "FM_Keep fmn = K"
    and "FM_StoreBase fmn = length (IS_Store st)" and "FM_Base fmn = MM_Next (MS_Mem ms1)"
    and "FM_Ret fmn = R" and "FM_Heap fmn = FM_Heap fm"
    and "FM_Foot fmn = F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)}"
    and "FM_GRegion fmn = FM_GRegion fm" and "FM_Fun fmn = f"
  using pg_mut[OF pinv] pg_wr[OF pinv] pg_keep[OF pinv] pg_store_base[OF pinv] pg_base[OF pinv]
        pg_ret[OF pinv] pg_heap[OF pinv] pg_foot[OF pinv] pg_gregion[OF pinv] pg_fun[OF pinv]
  unfolding fm0 by simp_all

(* The caller's cells are as they were. *)
lemma ce_old:
  assumes "a < length (IS_Store st)"
  shows "IS_Store stn ! a = IS_Store st ! a" and "FM_Typing fmn ! a = FM_Typing fm ! a"
    and "FM_Regions fmn ! a = FM_Regions fm ! a" and "FM_Alias fmn a = FM_Alias fm a"
  using pg_old[OF pinv, of a] assms unfolding fm0 by simp_all

lemma ce_mut_lt: "a \<in> FM_Mut fm \<Longrightarrow> a < length (IS_Store st)"
  by (rule mut_len[OF fr_owned[OF fr]])

lemma ce_len: "length (IS_Store st) \<le> length (IS_Store stn)"
  using pg_len[OF pinv] by simp

lemma ce_next: "MM_Next (MS_Mem ms0) = MM_Next (MS_Mem ms1) + length (fun_params cf info)"
  using bp_next[OF bp] by simp

lemma ce_tyargs: "IS_TyArgs stn = callee_tyargs st info tys"
  using pg_tyargs[OF pinv] by simp

(* A target of the callee: the argument of a ref parameter, which resolved
   to a valid path of a mutable cell that the caller can write. *)
lemma ce_target:
  assumes t: "(a, p, q) \<in> W"
  shows "\<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<and> rrs ! i = Inr (a, p)
            \<and> avals ! i = MV_Ptr q
            \<and> interp_lvalue d k True st (args ! i) = Inr (a, p)
            \<and> type_at_path genv (FM_Typing fm ! a) p = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
            \<and> get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)
            \<and> lv_place F1 fm ms1 a p q"
    and "a < length (IS_Store st)" and "a \<in> FM_Mut fm" and "FM_Alias fm a = None"
    and "a \<in> fm_own fm st \<or> (\<exists>p0 q0 rest. (a, p0, q0) \<in> FM_Wr fm \<and> p = p0 @ rest)"
proof -
  from t[unfolded W] obtain i where i: "i < length (FI_TmArgs info)" and r: "fst (snd (FI_TmArgs info ! i)) = Ref"
    and rk: "rrs ! i = Inr (a, p)" and av: "avals ! i = MV_Ptr q" by blast
  have ia: "i < length args" using i alen by simp
  have lv: "interp_lvalue d k True st (args ! i) = Inr (a, p)" using rrsdef[rule_format, OF ia] rk by simp
  from refs[rule_format, OF i r] rk av
  have tp: "type_at_path genv (FM_Typing fm ! a) p = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))"
    and lp: "lv_place F1 fm ms1 a p q" by auto
  have gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)"
    by (rule lvalue_value_path[OF lv evs[rule_format, OF ia]])
  note w = lvalue_writable[OF fr si lv]
  show "\<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<and> rrs ! i = Inr (a, p)
            \<and> avals ! i = MV_Ptr q
            \<and> interp_lvalue d k True st (args ! i) = Inr (a, p)
            \<and> type_at_path genv (FM_Typing fm ! a) p = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
            \<and> get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)
            \<and> lv_place F1 fm ms1 a p q"
    using i r rk av lv tp gv lp by blast
  show "a < length (IS_Store st)" by (rule w(3))
  show "a \<in> FM_Mut fm" by (rule w(2))
  show "FM_Alias fm a = None" by (rule w(4))
  show "a \<in> fm_own fm st \<or> (\<exists>p0 q0 rest. (a, p0, q0) \<in> FM_Wr fm \<and> p = p0 @ rest)" by (rule w(1))
qed

(* The frame has no mutable cell of its own: its write set is its targets. *)
lemma ce_own: "fm_own fmn stn = {}"
  unfolding fm_own_def ce_fields using ce_mut_lt by fastforce

lemma ce_env_wr: "env_wr fmn stn"
  unfolding env_wr_def
proof (intro conjI allI impI)
  fix x a assume "fmlookup (IS_Locals stn) x = Some a" and "x |\<notin>| IS_ConstLocals stn"
  with pg_locals[OF pinv] show "a \<in> fm_own fmn stn" by blast
next
  fix x a path assume lk: "fmlookup (IS_Refs stn) x = Some (a, path)"
  from pg_refs[OF pinv lk] obtain i where i: "i < length (FI_TmArgs info)"
    and r: "fst (snd (ifargs ! i)) = Ref" and rk: "rrs ! i = Inr (a, path)" by blast
  have r': "fst (snd (FI_TmArgs info ! i)) = Ref" using ifv i r by simp
  from refs[rule_format, OF i r'] rk obtain q where "avals ! i = MV_Ptr q" by auto
  then have "(a, path, q) \<in> W" unfolding W using i r' rk by blast
  then have "\<exists>p q rest. (a, p, q) \<in> FM_Wr fmn \<and> path = p @ rest"
    unfolding ce_fields(2) by (intro exI[of _ path] exI[of _ q] exI[of _ "[]"]) simp
  then show "a \<in> fm_own fmn stn \<or> (\<exists>p q rest. (a, p, q) \<in> FM_Wr fmn \<and> path = p @ rest)" ..
next
  fix x a assume lk: "fmlookup (IS_Locals stn) x = Some a" and "x |\<in>| IS_ConstLocals stn"
  from pg_locals[OF pinv lk] have "length (IS_Store st) \<le> a" by simp
  then show "a \<notin> FM_Mut fmn" unfolding ce_fields(1) using ce_mut_lt[of a] by auto
next
  fix x ap assume "fmlookup (IS_Refs stn) x = Some ap"
  from pg_refs[OF pinv this] show "x |\<notin>| IS_ConstLocals stn" by blast
qed

(* The pointer of a target is in a block older than the call. *)
lemma ce_target_ptr:
  assumes t: "(a, p, q) \<in> W"
  shows "ptr_in F1 q"
proof -
  note T = ce_target[OF t]
  from T(1) have lp: "lv_place F1 fm ms1 a p q" by blast
  let ?r = "FM_Regions fm ! a"
  from lp have po: "place_of F1 genv enc (MS_Mem ms1) (FM_Typing fm ! a) (region_ptr ?r) p q"
    by (simp add: lv_place_plain[OF T(4)])
  show ?thesis
  proof (cases "p = []")
    case True
    with po have q: "q = region_ptr ?r" by simp
    have "fst ?r \<in> FM_Foot fm" by (rule foot_ok_cell[OF fr_foot[OF fr] T(2) T(4)])
    then show ?thesis unfolding q using F1 by (cases ?r) (auto simp: region_ptr_def)
  next
    case False
    from place_of_ptr_in[OF po False] show ?thesis by simp
  qed
qed

lemma ce_targets_ok: "targets_ok fmn stn"
  unfolding targets_ok_def ce_fields
proof (intro conjI)
  show "\<forall>(a, p, q) \<in> W. a < length (IS_Store st) \<and> a \<in> FM_Mut fm \<and> ptr_in {..<MM_Next (MS_Mem ms1)} q
          \<and> (\<exists>ty v. type_at_path genv (FM_Typing fmn ! a) p = Some ty
                \<and> (is_complete_type ty
                    \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                     \<and> is_complete_type elemTy))
                \<and> get_value_at_path (IS_Store stn ! a) p = Inr v)"
  proof (intro ballI, clarify)
    fix a p q assume t: "(a, p, q) \<in> W"
    note T = ce_target[OF t]
    from T(1) obtain i where
      tp: "type_at_path genv (FM_Typing fm ! a) p = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))"
      and gv: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)" by blast
    let ?ty = "ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
    have cT: "is_complete_type (FM_Typing fm ! a)" by (rule mut_complete[OF fr_owned[OF fr] T(3)])
    from type_at_path_kind[OF disjI1[OF cT] tp]
    have kind: "is_complete_type ?ty
                \<or> (\<exists>elemTy dims. ?ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims \<and> is_complete_type elemTy)"
      by (auto dest: dims_fixed_no_unknown)
    have pin: "ptr_in {..<MM_Next (MS_Mem ms1)} q" by (rule ptr_in_mono[OF ce_target_ptr[OF t] F1b])
    show "a < length (IS_Store st) \<and> a \<in> FM_Mut fm \<and> ptr_in {..<MM_Next (MS_Mem ms1)} q
          \<and> (\<exists>ty v. type_at_path genv (FM_Typing fmn ! a) p = Some ty
                \<and> (is_complete_type ty
                    \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                     \<and> is_complete_type elemTy))
                \<and> get_value_at_path (IS_Store stn ! a) p = Inr v)"
      unfolding ce_old(1)[OF T(2)] ce_old(2)[OF T(2)] using T(2) T(3) pin tp kind gv by blast
  qed
  show "\<forall>a p q p' q'. (a, p, q) \<in> W \<longrightarrow> (a, p', q') \<in> W \<longrightarrow> (p, q) \<noteq> (p', q') \<longrightarrow>
          \<not> lvalues_alias (a, p) (a, p')"
  proof (intro allI impI)
    fix a p q p' q' assume t1: "(a, p, q) \<in> W" and t2: "(a, p', q') \<in> W" and ne: "(p, q) \<noteq> (p', q')"
    from ce_target(1)[OF t1] obtain i where i: "i < length (FI_TmArgs info)"
      and ri: "fst (snd (FI_TmArgs info ! i)) = Ref" and rki: "rrs ! i = Inr (a, p)" and avi: "avals ! i = MV_Ptr q"
      and lvi: "interp_lvalue d k True st (args ! i) = Inr (a, p)" by blast
    from ce_target(1)[OF t2] obtain j where j: "j < length (FI_TmArgs info)"
      and rkj: "rrs ! j = Inr (a, p')" and avj: "avals ! j = MV_Ptr q'"
      and lvj: "interp_lvalue d k True st (args ! j) = Inr (a, p')" by blast
    have ij: "i \<noteq> j" using ne rki rkj avi avj by auto
    have ia: "i < length args" and ja: "j < length args" using i j alen by simp_all
    show "\<not> lvalues_alias (a, p) (a, p')"
      by (rule nal[rule_format, OF ia ja ij disjI1[OF ri] interp_lvalue_writable_Inr[OF lvi]
                 interp_lvalue_writable_Inr[OF lvj]])
  qed
qed

lemma ce_ret_ty: "ity stn (TE_ReturnType (CG_TyEnv (fun_cg m f cf info))) = ity st (apply_subst subst (FI_ReturnType info))"
proof -
  have "TE_ReturnType (CG_TyEnv (fun_cg m f cf info)) = FI_ReturnType info"
    unfolding par_cg_full[OF len, symmetric] by (simp add: par_env_ret)
  then show ?thesis unfolding ce_tyargs subst using callee_ity[OF info tylen fun_sig_tyvars(2)[OF info]] by simp
qed

lemma ce_ret_buf: "ret_buf_ok (fun_cg m f cf info) fmn stn ms0"
proof (rule ret_buf_okI)
  show "\<forall>r. FM_Ret fmn = Some r \<longrightarrow> fst r < FM_Base fmn \<and> fst r \<notin> FM_Foot fmn"
    unfolding ce_fields using rbuf rnone by auto
  assume "CG_Ret (fun_cg m f cf info) = RK_Buf"
  then have rk: "ret_kind (FI_ReturnType info) = RK_Buf" unfolding par_cg_full[OF len, symmetric] by simp
  from rbuf[rule_format, OF rk] obtain b where Rb: "R = Some (b, 0)" and b: "b < MM_Next (MS_Mem ms1)" "b \<notin> F1"
    and pr: "ptr_range_ok (MS_Mem ms1) (MP_Addr b 0) (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
    by blast
  have bh: "b \<notin> FM_Heap fm" using b(2) fr_heap_foot[OF fr] F1 by blast
  have "fmlookup (MM_Blocks (MS_Mem ms0)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b" using bp_old[OF bp, of b] b(1) by simp
  then have pr0: "ptr_range_ok (MS_Mem ms0) (MP_Addr b 0) (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))"
    using pr by (simp add: ptr_range_ok_def)
  show "\<exists>r. FM_Ret fmn = Some r \<and> fst r < FM_Base fmn \<and> fst r \<notin> FM_Heap fmn \<and> fst r \<notin> FM_Foot fmn
            \<and> ptr_range_ok (MS_Mem ms0) (region_ptr r)
                 (gsz genv enc (ity stn (TE_ReturnType (CG_TyEnv (fun_cg m f cf info)))))"
    unfolding ce_fields ce_ret_ty Rb using b bh pr0 by (simp add: region_ptr_def)
qed

lemma ce_keep: "keep_ok fmn stn"
  unfolding keep_ok_def ce_fields
proof (intro ballI, clarify)
  fix a p assume kp: "(a, p) \<in> K"
  \<comment> \<open>a kept path of the caller, or a target of the caller: in both cases an older cell, a valid path, and
      every target of the caller extends it or does not alias it\<close>
  have base: "a < FM_StoreBase fm \<and> (\<exists>v. get_value_at_path (IS_Store st ! a) p = Inr v)
              \<and> (\<forall>p1 q1. (a, p1, q1) \<in> FM_Wr fm \<longrightarrow> (\<exists>rest. p1 = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, p1))"
  proof (cases "(a, p) \<in> FM_Keep fm")
    case True
    note Kc = keep_okD[OF si_keep[OF si] True]
    show ?thesis using Kc(1) Kc(2) Kc(3) by blast
  next
    case False
    with kp[unfolded K] obtain q0 where t0: "(a, p, q0) \<in> FM_Wr fm" by blast
    note tk = si_targets[OF si, unfolded targets_ok_def]
    from tk[THEN conjunct1, rule_format, OF t0] have a: "a < FM_StoreBase fm"
      and v: "\<exists>v. get_value_at_path (IS_Store st ! a) p = Inr v" by auto
    have "(\<exists>rest. p1 = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, p1)" if t1: "(a, p1, q1) \<in> FM_Wr fm" for p1 q1
    proof (cases "(p, q0) = (p1, q1)")
      case True
      then show ?thesis by simp
    next
      case False
      from tk[THEN conjunct2, rule_format, OF t0 t1 False] show ?thesis by simp
    qed
    then show ?thesis using a v by blast
  qed
  have alt: "a < length (IS_Store st)" using base si_store_base[OF si] by simp
  have "(\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt)" if t: "(a, pt, q) \<in> W" for pt q
  proof -
    from ce_target(5)[OF t] have "\<exists>p0 q0 rest. (a, p0, q0) \<in> FM_Wr fm \<and> pt = p0 @ rest"
      using base fm_ownD(1)[of a fm st] by fastforce
    then obtain p0 q0 rest where t0: "(a, p0, q0) \<in> FM_Wr fm" and pt: "pt = p0 @ rest" by blast
    from base t0 have "(\<exists>r. p0 = p @ r) \<or> \<not> lvalues_alias (a, p) (a, p0)" by blast
    then show ?thesis
    proof
      assume "\<exists>r. p0 = p @ r"
      then show ?thesis unfolding pt by auto
    next
      assume "\<not> lvalues_alias (a, p) (a, p0)"
      then have na: "\<not> lvalues_alias (a, p0) (a, p)" by (simp add: lvalues_alias_sym)
      from lvalues_alias_extend[OF na, of rest] have "\<not> lvalues_alias (a, p) (a, pt)"
        unfolding pt by (simp add: lvalues_alias_def)
      then show ?thesis ..
    qed
  qed
  then show "a < length (IS_Store st) \<and> (\<exists>v. get_value_at_path (IS_Store stn ! a) p = Inr v)
        \<and> (\<forall>pt q. (a, pt, q) \<in> W \<longrightarrow> (\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt))"
    unfolding ce_old(1)[OF alt] using alt base by blast
qed

lemma ce_stack: "\<forall>b \<in> set (MS_Stack ms0). b < MM_Next (MS_Mem ms0) \<and> b \<notin> FM_Heap fmn"
proof -
  have heapb: "FM_Heap fm \<subseteq> {..<MM_Next (MS_Mem ms1)}" using fr_heap_foot[OF fr] fr_foot_below[OF fr] by blast
  show ?thesis unfolding ce_fields using bp_stack[OF bp] heapb ce_next by auto
qed

(* The three clauses that are the content of the entry. *)

(* The two memories agree on the blocks that existed at the call. *)
lemma ce_agree1: "mem_agree F1 (MS_Mem ms1) (MS_Mem ms0)"
  unfolding mem_agree_def using bp_old[OF bp] F1b by auto

lemma ce_agree: "mem_agree (FM_Foot fm) (MS_Mem ms1) (MS_Mem ms0)"
  by (rule mem_agree_mono[OF ce_agree1 F1])

(* A place of a location in a cell of the caller, in the callee's frame map
   and memory. *)
lemma ce_lv_place_old:
  assumes lp: "lv_place F1 fm ms1 a p q" and alt: "a < length (IS_Store st)"
  shows "lv_place (FM_Foot fmn) fmn ms0 a p q"
proof -
  have "lv_place (FM_Foot fmn) fm ms0 a p q"
    using lp unfolding lv_place_def ce_fields(8) by (intro place_of_mono[OF place_of_agree[OF ce_agree1]]) auto
  then have "lv_place (FM_Foot fmn) fm0 ms0 a p q"
    by (subst lv_place_fm_cong[of fm0 fm]) (simp_all add: fm0)
  then show ?thesis
    by (subst parg_lv_place[OF pinv]) (simp_all add: alt)
qed

(* The place of a target. *)
lemma ce_lv_place:
  assumes tw: "(a, p, q) \<in> W"
  shows "lv_place (FM_Foot fmn) fmn ms0 a p q"
proof -
  note T = ce_target[OF tw]
  from T(1) have lp: "lv_place F1 fm ms1 a p q" by blast
  show ?thesis by (rule ce_lv_place_old[OF lp T(2)])
qed

(* The pieces are the targets: valid paths of mutable cells, no two of which
   alias. (F1: two paths of one owned cell.) *)
lemma ce_pieces: "pieces_ok fmn stn ms0"
proof (rule pieces_ok_targets[OF frn ce_own ce_targets_ok])
  fix a p q assume "(a, p, q) \<in> FM_Wr fmn"
  then have "(a, p, q) \<in> W" unfolding ce_fields(2) .
  then show "lv_place (FM_Foot fmn) fmn ms0 a p q" by (rule ce_lv_place)
qed

(* F2: the callee's write set is inside the caller's. A target of the
   callee is in an own cell of the caller, and then its piece is inside the
   piece of that cell (loc_piece_in_cell); or its path extends the path p0
   of a target of the caller, and then its piece is inside the piece of that
   target: the walk to it passes a place of p0 (gnode_walk from there),
   which may be another place than the caller's pointer, but the piece is
   the same at both (twin_walk, twin_piece). The geometry is taken in the
   callee's own relation, where the caller's cells are what they were and
   the caller's pieces are the same (ce_piece_old). *)
lemma ce_piece_old:
  assumes t: "t \<in> wr_tags fm st"
  shows "piece fmn stn ms0 t = piece fm st ms1 t"
proof -
  have "piece fmn stn ms0 t = piece fm st ms0 t"
  proof (cases t)
    case (WT_Cell a)
    with t have "a \<in> fm_own fm st" by simp
    then have al: "a < length (IS_Store st)" by (rule fm_ownD(2))
    show ?thesis unfolding WT_Cell piece_def cell_range_def by (simp add: ce_old[OF al])
  next
    case (WT_Target a p q)
    with t have "(a, p, q) \<in> FM_Wr fm" by simp
    then have al: "a < length (IS_Store st)" by (rule target_facts(2)[OF fr si])
    show ?thesis unfolding WT_Target piece_def
      by (simp add: ce_old[OF al] cong: option.case_cong sum.case_cong)
  qed
  also have "\<dots> = piece fm st ms1 t" by (rule piece_agree[OF fr si ce_agree t])
  finally show ?thesis .
qed

lemma ce_wr_inside:
  assumes tw: "(a, p, q) \<in> W" and pc: "piece fmn stn ms0 (WT_Target a p q) = Some (rg, X)"
  shows "\<exists>t0 \<in> wr_tags fm st. \<exists>rg0 X0. piece fm st ms1 t0 = Some (rg0, X0) \<and> inside rg rg0 X0 \<and> X \<subseteq> X0"
proof -
  note T = ce_target[OF tw]
  note alt = T(2) and am = T(3) and al = T(4)
  have amn: "a \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule am)
  note lpn = ce_lv_place[OF tw]
  let ?T = "FM_Typing fmn ! a" and ?r = "FM_Regions fmn ! a" and ?v0 = "IS_Store stn ! a"
  let ?C = "cell_reach genv enc (MS_Mem ms0) ?T ?v0 ?r"
  from T(5) show ?thesis
  proof
    assume own: "a \<in> fm_own fm st"
    have t0: "WT_Cell a \<in> wr_tags fm st" using own by simp
    have p0: "piece fm st ms1 (WT_Cell a) = Some (cell_range fmn a, ?C)"
      unfolding ce_piece_old[OF t0, symmetric] by (simp add: piece_def)
    note L = loc_piece_in_cell[OF frn amn lpn pc]
    have ins: "inside rg (cell_range fmn a) ?C"
      unfolding inside_def cell_range_def region_ptr_def using L(2) by auto
    show ?thesis using t0 p0 ins L(1) by blast
  next
    assume "\<exists>p0 q0 rest. (a, p0, q0) \<in> FM_Wr fm \<and> p = p0 @ rest"
    then obtain p0 q0 rest where tg: "(a, p0, q0) \<in> FM_Wr fm" and pe: "p = p0 @ rest" by blast
    have t0: "WT_Target a p0 q0 \<in> wr_tags fm st" using tg by simp
    note TF = target_facts[OF fr si tg]
    from TF(8) obtain rg0 X0 where pc1: "piece fm st ms1 (WT_Target a p0 q0) = Some (rg0, X0)" by blast
    have pcn: "piece fmn stn ms0 (WT_Target a p0 q0) = Some (rg0, X0)" unfolding ce_piece_old[OF t0] by (rule pc1)
    from pcn obtain ty0 v0 bs0 where tp0: "type_at_path genv ?T p0 = Some ty0"
      and gv0: "get_value_at_path ?v0 p0 = Inr v0"
      and rd0: "mem_read (MS_Mem ms0) q0 (gsz genv enc ty0) = Some bs0"
      and rg0: "rg0 = wr_range ty0 q0 bs0" and X0: "X0 = wr_reach (MS_Mem ms0) ty0 v0 bs0"
      by (rule piece_targetE)
    from pc obtain ty v bs where tp: "type_at_path genv ?T p = Some ty"
      and gv: "get_value_at_path ?v0 p = Inr v"
      and rd: "mem_read (MS_Mem ms0) q (gsz genv enc ty) = Some bs"
      and rge: "rg = wr_range ty q bs" and Xe: "X = wr_reach (MS_Mem ms0) ty v bs"
      by (rule piece_targetE)
    \<comment> \<open>the cell\<close>
    from gnode_cell[OF frn amn] obtain bsc where n0: "gnode (MS_Mem ms0) ?T (region_ptr ?r) ?v0 bsc" by blast
    note rdc = gnodeD(1)[OF n0] and repc = gnodeD(2)[OF n0]
    \<comment> \<open>the callee's walk, in two parts\<close>
    have aln: "FM_Alias fmn a = None" unfolding ce_old(4)[OF alt] by (rule al)
    from lpn have po: "place_of (FM_Foot fmn) genv enc (MS_Mem ms0) ?T (region_ptr ?r) (p0 @ rest) q"
      unfolding pe by (simp add: lv_place_plain[OF aln])
    from place_of_appendD[OF po] tp0 obtain q1 where
      po1: "place_of (FM_Foot fmn) genv enc (MS_Mem ms0) ?T (region_ptr ?r) p0 q1"
      and po2: "place_of (FM_Foot fmn) genv enc (MS_Mem ms0) ty0 q1 rest q" by auto
    from get_value_at_path_appendD[OF gv[unfolded pe]] gv0 have gvr: "get_value_at_path v0 rest = Inr v" by auto
    from gnode_walk[OF n0 po1 gv0] tp0 obtain bs1 where n1: "gnode (MS_Mem ms0) ty0 q1 v0 bs1" by auto
    from gnode_walk[OF n1 po2 gvr] obtain ty' bs' where tp': "type_at_path genv ty0 rest = Some ty'"
      and n': "gnode (MS_Mem ms0) ty' q v bs'"
      and w': "wr_reach (MS_Mem ms0) ty' v bs' \<subseteq> wr_reach (MS_Mem ms0) ty0 v0 bs1"
      and i': "inside (wr_range ty' q bs') (wr_range ty0 q1 bs1) (wr_reach (MS_Mem ms0) ty0 v0 bs1)" by blast
    have te: "ty' = ty" using tp[unfolded pe] tp0 tp' by (simp add: PlaceOf.type_at_path_append)
    have be: "bs' = bs" using gnodeD(1)[OF n'] rd unfolding te by simp
    \<comment> \<open>the caller's place of p0 is a twin of the callee's\<close>
    have poc: "place_of (FM_Foot fm) genv enc (MS_Mem ms0) ?T (region_ptr ?r) p0 q0"
      unfolding ce_old(2,3)[OF alt] by (rule place_of_agree[OF ce_agree TF(7)])
    from place_of_sound[OF venc repc rdc poc gv0] tp0 obtain bs0' where
      rd0': "mem_read (MS_Mem ms0) q0 (gsz genv enc ty0) = Some bs0'"
      and rep0: "rep_val genv enc hmap (MS_Mem ms0) ty0 v0 bs0'" by auto
    have bb: "bs0' = bs0" using rd0 rd0' by simp
    have twn: "twin (MS_Mem ms0) ty0 q1 q0"
      by (rule twin_walk[OF twin_refl rdc repc rdc repc po1 poc gv0 tp0])
    note TP = twin_piece[OF twn gnodeD(1)[OF n1] gnodeD(2)[OF n1] rd0 rep0[unfolded bb] gnodeD(4)[OF n1]]
    have ins: "inside rg rg0 X0"
      unfolding rge rg0 X0 TP(1)[symmetric] TP(2)[symmetric] using i'[unfolded te be] .
    have sub: "X \<subseteq> X0" unfolding Xe X0 TP(2)[symmetric] using w'[unfolded te be] .
    show ?thesis using t0 pc1 ins sub by blast
  qed
qed

lemma ce_tagE:
  assumes "t \<in> wr_tags fmn stn"
  obtains a p q where "t = WT_Target a p q" and "(a, p, q) \<in> W"
  using assms unfolding wr_tags_def ce_own ce_fields(2) by auto

lemma ce_X_sub: "frame_X fmn stn ms0 \<subseteq> frame_X fm st ms1"
proof
  fix b assume "b \<in> frame_X fmn stn ms0"
  then obtain t rg X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
    and bX: "b \<in> X" by (rule frame_X_E)
  from t obtain a p q where te: "t = WT_Target a p q" and tw: "(a, p, q) \<in> W" by (rule ce_tagE)
  from ce_wr_inside[OF tw pc[unfolded te]] obtain t0 rg0 X0 where t0: "t0 \<in> wr_tags fm st"
    and p0: "piece fm st ms1 t0 = Some (rg0, X0)" and sub: "X \<subseteq> X0" by blast
  from frame_X_I[OF t0 p0] sub bX show "b \<in> frame_X fm st ms1" by blast
qed

lemma ce_R_inside:
  assumes "rg \<in> frame_R fmn stn ms0"
  shows "\<exists>rg0 \<in> frame_R fm st ms1. inside rg rg0 (frame_X fm st ms1)"
proof -
  from assms obtain t X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
    by (rule frame_R_E)
  from t obtain a p q where te: "t = WT_Target a p q" and tw: "(a, p, q) \<in> W" by (rule ce_tagE)
  from ce_wr_inside[OF tw pc[unfolded te]] obtain t0 rg0 X0 where t0: "t0 \<in> wr_tags fm st"
    and p0: "piece fm st ms1 t0 = Some (rg0, X0)" and ins: "inside rg rg0 X0" by blast
  have "inside rg rg0 (frame_X fm st ms1)" by (rule inside_trans[OF ins frame_X_I[OF t0 p0] inside_refl])
  with frame_R_I[OF t0 p0] show ?thesis by blast
qed

(* So what is protected in the caller, in blocks that existed at the call,
   is protected in the callee. *)
lemma ce_prot:
  assumes po: "prot_ok fm st ms1 ty v r" and va: "val_at F1 ms1 (region_ptr r) ty v"
  shows "prot_ok fmn stn ms0 ty v r"
proof -
  from va obtain bs where pin: "ptr_in F1 (region_ptr r)"
    and rd: "mem_read (MS_Mem ms1) (region_ptr r) (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms1) ty v bs"
    and rb: "reach_blocks genv enc (MS_Mem ms1) ty v bs \<subseteq> F1" unfolding val_at_def by blast
  have r: "fst r \<in> F1" using pin by (simp add: region_ptr_def)
  have reach: "cell_reach genv enc (MS_Mem ms1) ty v r \<subseteq> F1"
    unfolding cell_reach_def region_bytes_def rd using rb by simp
  have cr: "cell_rep genv enc hmap (MS_Mem ms1) ty v r" unfolding cell_rep_def region_bytes_def using rd rep by blast
  have p1: "prot_in (frame_R fm st ms1) (frame_X fm st ms1) (MS_Mem ms0) ty v r"
    unfolding prot_in_def cell_ranges_frame[OF ce_agree1 r reach cr] cell_reach_frame[OF ce_agree1 r reach]
    using po[unfolded prot_ok_in prot_in_def] .
  show ?thesis
    unfolding prot_ok_in by (rule prot_in_inside[OF p1 _ ce_X_sub]) (rule ce_R_inside)
qed

(* The sharing clause for what the caller had: its const cells and the
   globals. *)
lemma ce_share_old:
  assumes c: "c < length (IS_Store st)" and nm: "c \<notin> FM_Mut fmn" and al: "FM_Alias fmn c = None"
  shows "prot_ok fmn stn ms0 (FM_Typing fmn ! c) (IS_Store stn ! c) (FM_Regions fmn ! c)"
proof -
  have nm': "c \<notin> FM_Mut fm" using nm unfolding ce_fields(1) .
  have al': "FM_Alias fm c = None" using al unfolding ce_old(4)[OF c] .
  have po: "prot_ok fm st ms1 (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c)"
    using si_share[OF si] c nm' al' unfolding share_ok_def by blast
  have va: "val_at F1 ms1 (region_ptr (FM_Regions fm ! c)) (FM_Typing fm ! c) (IS_Store st ! c)"
    by (rule val_at_mono[OF frame_rel_cell[OF fr c al'] F1])
  show ?thesis unfolding ce_old[OF c] by (rule ce_prot[OF po va])
qed

lemma ce_globals: "IS_Globals stn = IS_Globals st"
  using fold_process_one_arg_preserves_globals_funs[OF fold] by simp

lemma ce_share_global:
  assumes g: "fmlookup (IS_Globals stn) g = Some v" and gt: "fmlookup (TE_GlobalVars genv) g = Some ty"
  shows "prot_ok fmn stn ms0 ty v (FM_GRegion fmn g)"
proof -
  note g' = g[unfolded ce_globals]
  have po: "prot_ok fm st ms1 ty v (FM_GRegion fm g)"
    using si_share[OF si] g' gt unfolding share_ok_def by blast
  have va: "val_at F1 ms1 (region_ptr (FM_GRegion fm g)) ty v"
    by (rule val_at_mono[OF frame_rel_global[OF fr g' gt] F1])
  show ?thesis unfolding ce_fields(9) by (rule ce_prot[OF po va])
qed

(* The callee's write set is in blocks of the caller's footprint. *)
lemma ce_R_old:
  assumes "(MP_Addr b off, n) \<in> frame_R fmn stn ms0"
  shows "b \<in> FM_Foot fm"
proof -
  from ce_R_inside[OF assms] obtain rg0 where r0: "rg0 \<in> frame_R fm st ms1"
    and i: "inside (MP_Addr b off, n) rg0 (frame_X fm st ms1)" by blast
  from i[unfolded inside_def, rule_format, of b off]
  have "b \<in> frame_X fm st ms1 \<or> (\<exists>off1. fst rg0 = MP_Addr b off1)" by auto
  then show ?thesis
  proof
    assume "b \<in> frame_X fm st ms1"
    with frame_X_foot[OF fr si] show ?thesis by blast
  next
    assume "\<exists>off1. fst rg0 = MP_Addr b off1"
    then obtain off1 where "fst rg0 = MP_Addr b off1" by blast
    then have "(MP_Addr b off1, snd rg0) \<in> frame_R fm st ms1" using r0 by (metis prod.collapse)
    then show ?thesis by (rule frame_R_foot[OF fr si])
  qed
qed

lemma ce_X_old: "frame_X fmn stn ms0 \<subseteq> FM_Foot fm"
  using ce_X_sub frame_X_foot[OF fr si] by blast

(* A state that the callee's frame clause allows, seen by the caller.

   The callee may write its targets, which are inside the caller's write set
   (F2), and the return buffer of the call, which is not: the buffer is a
   block that the call's statements declared. So the caller's invariant is
   taken in the state msE of the call with the buffer's block as the later
   state has it (inv_outside: nothing of the caller's reads that block), and
   from msE the later state, with the caller's variables, is one that the
   caller's own frame clause allows. *)
lemma ce_kept_up:
  fixes ms' msE :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
    and sameE: "\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and bufE: "\<forall>r. R = Some r \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) (fst r) = fmlookup (MM_Blocks (MS_Mem ms')) (fst r)"
    and nxE: "MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1)"
  shows "frame_kept (frame_R fm st ms1) (frame_X fm st ms1) (MS_Mem msE) (MS_Mem ms')"
proof (rule frame_keptI)
  fix b data assume lk: "fmlookup (MM_Blocks (MS_Mem msE)) b = Some data" and bX: "b \<notin> frame_X fm st ms1"
  show "\<exists>data'. fmlookup (MM_Blocks (MS_Mem ms')) b = Some data' \<and> length data' = length data
          \<and> (\<forall>k < length data.
                (\<forall>ofs n. (MP_Addr b ofs, n) \<in> frame_R fm st ms1 \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                \<longrightarrow> data' ! k = data ! k)"
  proof (cases "\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r")
    case False
    then obtain r where Rr: "R = Some r" and b: "b = fst r" by blast
    from bufE Rr lk have "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data" unfolding b by simp
    then show ?thesis by simp
  next
    case True
    from sameE True lk have lk1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data" by simp
    have b1: "b < MM_Next (MS_Mem ms1)" using fr_mem_wf[OF fr] lk1 unfolding mem_wf_def by blast
    have lk0: "fmlookup (MM_Blocks (MS_Mem ms0)) b = Some data" using bp_old[OF bp, of b] b1 lk1 by simp
    have bXn: "b \<notin> frame_X fmn stn ms0" using bX ce_X_sub by blast
    from frame_kept_live[OF ef_kept[OF ef] lk0 bXn] obtain data' where
      lk': "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data'" and len: "length data' = length data"
      and same: "\<forall>k < length data.
                   (\<forall>ofs n. (MP_Addr b ofs, n) \<in> frame_R fmn stn ms0 \<union> RR \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                   \<longrightarrow> data' ! k = data ! k" by blast
    have "data' ! k = data ! k"
      if k: "k < length data"
        and out: "\<forall>ofs n. (MP_Addr b ofs, n) \<in> frame_R fm st ms1 \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n)" for k
    proof (rule same[rule_format, OF k])
      fix ofs n assume "(MP_Addr b ofs, n) \<in> frame_R fmn stn ms0 \<union> RR"
      then show "\<not> (ofs \<le> k \<and> k < ofs + n)"
      proof
        assume rin: "(MP_Addr b ofs, n) \<in> frame_R fmn stn ms0"
        from ce_R_inside[OF rin] obtain rg0 where r0: "rg0 \<in> frame_R fm st ms1"
          and ins: "inside (MP_Addr b ofs, n) rg0 (frame_X fm st ms1)" by blast
        from ins[unfolded inside_def, rule_format, of b ofs] bX obtain off1 where f: "fst rg0 = MP_Addr b off1"
          and l1: "off1 \<le> ofs" and l2: "ofs + n \<le> off1 + snd rg0" by auto
        have "(MP_Addr b off1, snd rg0) \<in> frame_R fm st ms1" using r0 f by (metis prod.collapse)
        from out[rule_format, OF this] l1 l2 show ?thesis by auto
      next
        assume "(MP_Addr b ofs, n) \<in> RR"
        with RRb True show ?thesis by blast
      qed
    qed
    with lk' len show ?thesis by blast
  qed
next
  fix b assume b: "b < MM_Next (MS_Mem msE)" and dead: "fmlookup (MM_Blocks (MS_Mem msE)) b = None"
  show "fmlookup (MM_Blocks (MS_Mem ms')) b = None"
  proof (cases "\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r")
    case False
    then obtain r where Rr: "R = Some r" and be: "b = fst r" by blast
    from bufE Rr dead show ?thesis unfolding be by simp
  next
    case True
    from sameE True dead have d1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = None" by simp
    have b1: "b < MM_Next (MS_Mem ms1)" using b nxE by simp
    have d0: "fmlookup (MM_Blocks (MS_Mem ms0)) b = None" using bp_old[OF bp, of b] b1 d1 by simp
    have b0: "b < MM_Next (MS_Mem ms0)" using b1 ce_next by simp
    show ?thesis by (rule frame_kept_dead[OF ef_kept[OF ef] b0 d0])
  qed
qed

lemma ce_wf0: "mem_wf (MS_Mem ms0)"
  by (rule bind_params_wf[OF bp]) (simp add: fr_mem_wf[OF fr])

lemma ce_ext_up:
  fixes ms' msE :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
    and sameE: "\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and bufE: "\<forall>r. R = Some r \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) (fst r) = fmlookup (MM_Blocks (MS_Mem ms')) (fst r)"
    and nxE: "MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1)"
    and gE: "MS_Globals msE = MS_Globals ms1" and lE: "MS_Locals msE = MS_Locals ms1"
  shows "ext_frame (frame_R fm st ms1) (frame_X fm st ms1) msE
           (ms' \<lparr> MS_Locals := MS_Locals ms1, MS_Stack := MS_Stack msE \<rparr>)"
  unfolding ext_frame_def
proof (intro conjI)
  let ?ms2 = "ms' \<lparr> MS_Locals := MS_Locals ms1, MS_Stack := MS_Stack msE \<rparr>"
  show g: "MS_Globals ?ms2 = MS_Globals msE" using ef_globals[OF ef] bp_globals[OF bp] gE by simp
  show "vars_le msE ?ms2" unfolding vars_le_def MiniCSemantics.lookup_var_def using g lE
    by (auto split: option.splits)
  show "MM_Next (MS_Mem msE) \<le> MM_Next (MS_Mem ?ms2)" using ef_next[OF ef] ce_next nxE by simp
  show "frame_kept (frame_R fm st ms1) (frame_X fm st ms1) (MS_Mem msE) (MS_Mem ?ms2)"
    using ce_kept_up[OF ef RRb sameE bufE nxE] by simp
  show "\<exists>new. MS_Stack ?ms2 = new @ MS_Stack msE \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem msE) \<le> b \<and> b < MM_Next (MS_Mem ?ms2)
                \<and> fmlookup (MM_Blocks (MS_Mem ?ms2)) b \<noteq> None)"
    by (intro exI[of _ "[]"]) simp
  show "mem_wf (MS_Mem msE) \<longrightarrow> mem_wf (MS_Mem ?ms2)" using ef_wf[OF ef ce_wf0] by simp
qed

(* The buffer of the call is live in every state that the callee's frame
   clause allows. *)
lemma ce_buf_live:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'" and Rr: "R = Some r"
  shows "fst r < MM_Next (MS_Mem ms1)" and "fst r \<notin> F1"
    and "\<exists>data. fmlookup (MM_Blocks (MS_Mem ms')) (fst r) = Some data"
proof -
  from Rr rnone have rk: "ret_kind (FI_ReturnType info) = RK_Buf" by auto
  from rbuf[rule_format, OF rk] Rr obtain b where r: "r = (b, 0)" and b1: "b < MM_Next (MS_Mem ms1)" and bF: "b \<notin> F1"
    and pr: "ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
               (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info))))" by auto
  show "fst r < MM_Next (MS_Mem ms1)" and "fst r \<notin> F1" using b1 bF r by simp_all
  from pr obtain data where l1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data"
    by (auto simp: ptr_range_ok_def split: option.splits)
  have l0: "fmlookup (MM_Blocks (MS_Mem ms0)) b = Some data" using bp_old[OF bp, of b] b1 l1 by simp
  have bX: "b \<notin> frame_X fmn stn ms0" using ce_X_old F1 bF by blast
  from frame_kept_live[OF ef_kept[OF ef] l0 bX] show "\<exists>data. fmlookup (MM_Blocks (MS_Mem ms')) (fst r) = Some data"
    unfolding r by auto
qed

(* The state of the call with the buffer as a later state has it. *)
lemma ce_msE:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
  shows "\<exists>msE :: 'w MState. MS_Globals msE = MS_Globals ms1 \<and> MS_Locals msE = MS_Locals ms1
          \<and> MS_Stack msE = MS_Stack ms1 \<and> MS_World msE = MS_World ms1
          \<and> MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1) \<and> mem_wf (MS_Mem msE)
          \<and> (\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b)
          \<and> (\<forall>r. R = Some r \<longrightarrow>
                fmlookup (MM_Blocks (MS_Mem msE)) (fst r) = fmlookup (MM_Blocks (MS_Mem ms')) (fst r))"
proof (cases R)
  case None
  show ?thesis using fr_mem_wf[OF fr] by (intro exI[of _ ms1]) (simp add: None)
next
  case (Some r)
  note L = ce_buf_live[OF ef Some]
  from L(3) obtain data where dl: "fmlookup (MM_Blocks (MS_Mem ms')) (fst r) = Some data" by blast
  let ?msE = "ms1 \<lparr> MS_Mem := (MS_Mem ms1) \<lparr> MM_Blocks := fmupd (fst r) data (MM_Blocks (MS_Mem ms1)) \<rparr> \<rparr>"
  have wfE: "mem_wf (MS_Mem ?msE)" using fr_mem_wf[OF fr] L(1) unfolding mem_wf_def by auto
  show ?thesis using wfE dl by (intro exI[of _ ?msE]) (simp add: Some)
qed

(* The caller's relation and invariant there. *)
lemma ce_caller_inv:
  fixes msE :: "'w MState"
  assumes gE: "MS_Globals msE = MS_Globals ms1" and lE: "MS_Locals msE = MS_Locals ms1"
    and sE: "MS_Stack msE = MS_Stack ms1" and wE: "MS_World msE = MS_World ms1"
    and nxE: "MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1)" and wfE: "mem_wf (MS_Mem msE)"
    and sameE: "\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
  shows "frame_rel cg fm st msE" and "stmt_inv cg fm st msE"
    and "frame_R fm st msE = frame_R fm st ms1" and "frame_X fm st msE = frame_X fm st ms1"
    and "keeps F1 ms1 msE"
proof -
  define B where "B = {b. \<exists>r. R = Some r \<and> b = fst r}"
  have Rold: "\<forall>r. R = Some r \<longrightarrow> fst r < MM_Next (MS_Mem ms1) \<and> fst r \<notin> F1" using rbuf rnone by auto
  have Bf: "B \<inter> FM_Foot fm = {}" unfolding B_def using Rold F1 by auto
  have Bb: "B \<subseteq> {..<MM_Next (MS_Mem ms1)}" unfolding B_def using Rold by auto
  have Br: "\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r \<notin> B" unfolding B_def using rbne by auto
  have sameB: "\<forall>b. b \<notin> B \<longrightarrow> fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    unfolding B_def using sameE by blast
  note io = inv_outside[OF fr si Bf Bb Br sameB nxE wfE lE gE sE wE]
  show "frame_rel cg fm st msE" and "stmt_inv cg fm st msE"
    and "frame_R fm st msE = frame_R fm st ms1" and "frame_X fm st msE = frame_X fm st ms1"
    by (rule io(1), rule io(2), rule io(3), rule io(4))
  have ag: "mem_agree F1 (MS_Mem ms1) (MS_Mem msE)" unfolding mem_agree_def using sameE Rold by auto
  show "keeps F1 ms1 msE"
    unfolding keeps_def vars_le_def MiniCSemantics.lookup_var_def using ag lE gE by (auto split: option.splits)
qed

(* What the caller's variables say, in a state that the callee's frame
   clause allows (with the caller's variables). *)
lemma ce_caller_aux:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
  shows "\<exists>msE :: 'w MState. keeps F1 ms1 msE \<and> aux_rel cg fm st msE (ms' \<lparr> MS_Locals := MS_Locals ms1 \<rparr>)"
proof -
  from ce_msE[OF ef] obtain msE :: "'w MState" where gE: "MS_Globals msE = MS_Globals ms1"
    and lE: "MS_Locals msE = MS_Locals ms1"
    and sE: "MS_Stack msE = MS_Stack ms1" and wE: "MS_World msE = MS_World ms1"
    and nxE: "MM_Next (MS_Mem msE) = MM_Next (MS_Mem ms1)" and wfE: "mem_wf (MS_Mem msE)"
    and sameE: "\<forall>b. (\<forall>r. R = Some r \<longrightarrow> b \<noteq> fst r) \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) b = fmlookup (MM_Blocks (MS_Mem ms1)) b"
    and bufE: "\<forall>r. R = Some r \<longrightarrow>
                  fmlookup (MM_Blocks (MS_Mem msE)) (fst r) = fmlookup (MM_Blocks (MS_Mem ms')) (fst r)"
    by (elim exE conjE)
  note ci = ce_caller_inv[OF gE lE sE wE nxE wfE sameE]
  let ?ms2 = "ms' \<lparr> MS_Locals := MS_Locals ms1, MS_Stack := MS_Stack msE \<rparr>"
  have e1: "ext_frame (frame_R fm st msE \<union> ret_range cg fm st) (frame_X fm st msE) msE ?ms2"
    unfolding ci(3) ci(4) by (rule ext_frame_mono[OF ce_ext_up[OF ef RRb sameE bufE nxE gE lE]]) simp_all
  have "aux_rel cg fm st msE ?ms2" by (rule aux_stableD(1)[OF ci(2) e1])
  then have "aux_rel cg fm st msE (ms' \<lparr> MS_Locals := MS_Locals ms1 \<rparr>)" by simp
  with ci(5) show ?thesis by blast
qed


(* Three ways in which a pointer is apart from the callee's write set. *)

(* It is in a block that the arguments' statements allocated. *)
lemma ce_new_apart:
  assumes "ptr_in T q"
  shows "(\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (q, n) rg) \<and> \<not> ptr_in (frame_X fmn stn ms0) q"
proof -
  from assms obtain b off where q: "q = MP_Addr b off" and bT: "b \<in> T" by (rule ptr_in_AddrE)
  have bF: "b \<notin> FM_Foot fm" using bT Tnew by blast
  show ?thesis
  proof (intro conjI ballI)
    fix rg assume rg: "rg \<in> frame_R fmn stn ms0"
    show "ptr_regions_disjoint (q, n) rg"
    proof (cases "fst rg")
      case MP_Null
      then show ?thesis unfolding ptr_regions_disjoint_def q by simp
    next
      case (MP_Addr b2 o2)
      then have "(MP_Addr b2 o2, snd rg) \<in> frame_R fmn stn ms0" using rg by (metis prod.collapse)
      from ce_R_old[OF this] bF have "b \<noteq> b2" by blast
      then show ?thesis unfolding ptr_regions_disjoint_def q MP_Addr by simp
    qed
  next
    show "\<not> ptr_in (frame_X fmn stn ms0) q" unfolding q using ce_X_old bF by auto
  qed
qed

(* It is apart from the caller's write set. *)
lemma ce_caller_apart:
  assumes d: "\<forall>rg \<in> frame_R fm st ms1. ptr_regions_disjoint (q, n) rg" and nx: "\<not> ptr_in (frame_X fm st ms1) q"
  shows "(\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (q, n) rg) \<and> \<not> ptr_in (frame_X fmn stn ms0) q"
proof (intro conjI ballI)
  fix rg assume "rg \<in> frame_R fmn stn ms0"
  from ce_R_inside[OF this] obtain rg0 where r0: "rg0 \<in> frame_R fm st ms1"
    and ins: "inside rg rg0 (frame_X fm st ms1)" by blast
  show "ptr_regions_disjoint (q, n) rg"
    by (rule disjoint_inside[OF d[rule_format, OF r0] _ ins]) (use nx in auto)
next
  show "\<not> ptr_in (frame_X fmn stn ms0) q" using nx ce_X_sub by (cases q) auto
qed

(* It is the pointer of a base variable of the caller, at an incomplete
   type: clause 8 of the caller's invariant. *)
lemma ce_base_view_apart:
  assumes lk: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (r, ty0, pb @ pv)"
    and wb: "walk_base fm st ms1 (rep_base rep) r ty0 pb q0 tyb vb"
    and nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
    and ncb: "\<not> is_complete_type tyb" and cT: "is_complete_type ty0"
  shows "(\<forall>rg \<in> frame_R fm st ms1. ptr_regions_disjoint (q0, gsz genv enc tyb) rg)
         \<and> \<not> ptr_in (frame_X fm st ms1) q0"
proof -
  from walk_baseD(1)[OF wb] obtain a0 where ra: "rep_addr (rep_base rep) = Some a0"
    and ev0: "eval_expr enc ms1 a0 = Some (MV_Ptr q0)" by blast
  note rat = walk_baseD(2)[OF wb] and tpb = walk_baseD(4)[OF wb]
  have nonil: False if "pb = []" using that tpb cT ncb by simp
  show ?thesis
  proof (cases "rep_base rep")
    case (VR_Ptr n')
    from ra have a0: "a0 = ME_Var n'" unfolding VR_Ptr by simp
    from rat[unfolded VR_Ptr] obtain q' where vh: "var_holds (FM_Foot fm) ms1 n' CTy_CharPtr (MV_Ptr q')" by auto
    from var_holds_eval(1)[OF vh] ev0 have q': "q' = q0" unfolding a0 by simp
    have "ptr_apart (FM_Foot fm) (frame_R fm st ms1) (frame_X fm st ms1) ms1 (ro_loc fm loc) tyb q0"
    proof (cases "\<exists>ll. rep = VR_Lazy ll")
      case True
      then obtain ll where rep: "rep = VR_Lazy ll" by blast
      from VR_Ptr have b: "ll_base ll = VR_Ptr n'" unfolding rep by simp
      from lzt rep have tb: "tyb = ity st (ll_base_ty ll)" by simp
      show ?thesis unfolding tb
        by (rule pa_lazy[OF si_apart[OF si] lk[unfolded rep] b vl vh[unfolded q']])
    next
      case False
      then have nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll" by blast
      from VR_Ptr have rep: "rep = VR_Ptr n'" unfolding rep_base_not_lazy[OF nlz] .
      from nl nlz have pv: "pv = []" by blast
      show ?thesis
        by (rule pa_ptr[OF si_apart[OF si] lk[unfolded rep] vl root[unfolded pv append_Nil2] tpb vh[unfolded q']])
    qed
    then show ?thesis unfolding ptr_apart_def using ncb by blast
  next
    case (VR_Buf n')
    from rat[unfolded VR_Buf] have "pb = []" by auto
    from nonil[OF this] show ?thesis ..
  next
    case (VR_Scalar n' c)
    from rat[unfolded VR_Scalar] have "pb = []" by auto
    from nonil[OF this] show ?thesis ..
  next
    case (VR_Lazy ll)
    with ra show ?thesis by simp
  qed
qed

(* A location of a mutable cell of the caller and a target that it does not
   alias: their pieces are apart. *)
lemma ce_loc_target_apart:
  assumes am: "a \<in> FM_Mut fm" and lp: "lv_place (FM_Foot fmn) fmn ms0 a p1 q1"
    and pc1: "piece fmn stn ms0 (WT_Target a p1 q1) = Some (rg1, X1)"
    and tw: "(a2, p2, q2) \<in> W" and pc2: "piece fmn stn ms0 (WT_Target a2 p2 q2) = Some (rg2, X2)"
    and na: "a2 = a \<Longrightarrow> \<not> lvalues_alias (a, p1) (a, p2)"
  shows "ptr_regions_disjoint rg1 rg2" and "X1 \<inter> X2 = {}" and "\<not> ptr_in X2 (fst rg1)" and "\<not> ptr_in X1 (fst rg2)"
proof -
  have amn: "a \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule am)
  have am2: "a2 \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule ce_target(3)[OF tw])
  note lp2 = ce_lv_place[OF tw]
  have "ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {} \<and> \<not> ptr_in X2 (fst rg1) \<and> \<not> ptr_in X1 (fst rg2)"
  proof (cases "a2 = a")
    case True
    note na1 = na[OF True]
    have na2: "\<not> lvalues_alias (a, p2) (a, p1)" using na1 by (simp add: lvalues_alias_sym)
    note A = loc_pieces_apart[OF frn amn lp lp2[unfolded True] na1 pc1 pc2[unfolded True]]
    note B = loc_pieces_apart[OF frn amn lp2[unfolded True] lp na2 pc2[unfolded True] pc1]
    show ?thesis using A(1) A(2) A(3) B(3) by blast
  next
    case False
    then have ne: "a \<noteq> a2" and ne': "a2 \<noteq> a" by simp_all
    note A = cells_pieces_apart[OF frn amn am2 ne lp lp2 pc1 pc2]
    note B = cells_pieces_apart[OF frn am2 amn ne' lp2 lp pc2 pc1]
    show ?thesis using A(1) A(2) A(3) B(3) by blast
  qed
  then show "ptr_regions_disjoint rg1 rg2" and "X1 \<inter> X2 = {}" and "\<not> ptr_in X2 (fst rg1)"
    and "\<not> ptr_in X1 (fst rg2)" by blast+
qed

(* The block of a mutable cell is reached by no target. *)
lemma ce_cell_live:
  assumes am: "a \<in> FM_Mut fm"
  shows "fst (FM_Regions fm ! a) \<notin> frame_X fmn stn ms0"
proof
  assume "fst (FM_Regions fm ! a) \<in> frame_X fmn stn ms0"
  then obtain t rg X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
    and bX: "fst (FM_Regions fm ! a) \<in> X" by (rule frame_X_E)
  from t obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and t2: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
  have amn: "a \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule am)
  have am2: "a2 \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule ce_target(3)[OF t2])
  note L = loc_piece_in_cell(1)[OF frn am2 ce_lv_place[OF t2] pc[unfolded te]]
  have re: "FM_Regions fmn ! a = FM_Regions fm ! a" by (rule ce_old(3)[OF ce_mut_lt[OF am]])
  have in2: "fst (FM_Regions fmn ! a)
             \<in> cell_reach genv enc (MS_Mem ms0) (FM_Typing fmn ! a2) (IS_Store stn ! a2) (FM_Regions fmn ! a2)"
    unfolding re using L bX by blast
  show False
  proof (cases "a2 = a")
    case True
    from mut_cell_bytes[OF frn amn] in2[unfolded True] show False by auto
  next
    case False
    then have "a \<noteq> a2" by simp
    with fr_owned[OF frn, unfolded mut_owned_def] amn am2 in2 show False by blast
  qed
qed

(* The pointer passed for an argument that resolves to a location of view
   type in a mutable cell of the caller: the descriptor of the argument. It
   is apart from the pieces of the targets because it is new (a cast of a
   fixed array made it, in a block that the arguments' statements
   allocated); or it is the descriptor of an allocatable array in the cell,
   seen through casts between descriptor types (apart from its own data,
   desc_self_apart, and from the other targets by the aliasing check: the
   location without its last casts aliases what the argument aliases); or it
   is the view that a pointer variable of the caller holds (clause 8 of the
   caller's invariant). Which of the three is view_end2 for the walk to the
   argument. *)
lemma ce_arg_view_apart:
  assumes i: "i < length (FI_TmArgs info)"
    and bpi: "param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))"
    and lv: "interp_lvalue d k w st (args ! i) = Inr (a, p)" and am: "a \<in> FM_Mut fm"
    and avi: "avals ! i = MV_Ptr qi"
    and nci: "\<not> is_complete_type (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))"
    and na: "\<And>a2 p2 q2. (a2, p2, q2) \<in> W \<Longrightarrow> (a2, p2, q2) \<noteq> (a, p, qi) \<Longrightarrow> \<not> lvalues_alias (a, p) (a2, p2)"
  shows "(\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (qi, gsz genv enc (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))) rg)
         \<and> \<not> ptr_in (frame_X fmn stn ms0) qi"
proof -
  let ?n = "length (FI_TmArgs info)"
  let ?tyi = "ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
  have alt: "a < length (IS_Store st)" by (rule ce_mut_lt[OF am])
  have al: "FM_Alias fm a = None" by (rule mut_plain[OF fr_owned[OF fr] am])
  have ia: "i < length args" using i alen by simp
  have gvi: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)"
    by (rule lvalue_value_path[OF lv evs[rule_format, OF ia]])
  \<comment> \<open>the walk to the argument\<close>
  from interp_lvalue_base[OF lv] obtain y where base: "lvalue_base_name (args ! i) = Some y" by blast
  from walks[rule_format, OF i bpi] obtain e where eve: "eval_expr enc ms1 e = Some (avals ! i)"
    and aw: "arg_walk cg k T fm st ms1 (args ! i) e ?tyi (vs ! i)" by blast
  from aw base obtain q' rep loc rr ty0 v0 pb pv rest q0 tyb vb where
    ev: "eval_expr enc ms1 e = Some (MV_Ptr q')" and stb: "stable (FM_Foot fm \<union> T) ms1 e"
    and lky: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (rr, ty0, pb @ pv)"
    and va: "val_at (FM_Foot fm) ms1 (region_ptr rr) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and lval: "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and wb: "walk_base fm st ms1 (rep_base rep) rr ty0 pb q0 tyb vb"
    and gv: "get_value_at_path vb rest = Inr (vs ! i)" and tpr: "type_at_path genv tyb rest = Some ?tyi"
    and pl: "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 rest q'"
    and cl: "\<forall>w adr path. interp_lvalue d k w st (args ! i) = Inr (adr, path) \<longrightarrow>
                cell_loc fm adr path = (rr, ty0, pb @ rest)"
    and nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
    by (rule arg_walkE)
  have q': "q' = qi" using eve ev avi by simp
  from cl[rule_format, OF lv] have rr: "rr = FM_Regions fm ! a" and ty0: "ty0 = FM_Typing fm ! a"
    and pe: "p = pb @ rest" by (simp_all add: cell_loc_def al)
  note tpb = walk_baseD(4)[OF wb] and vab = walk_baseD(5)[OF wb] and plb = walk_baseD(3)[OF wb]
  have tpi: "type_at_path genv (FM_Typing fm ! a) p = Some ?tyi"
    unfolding ty0[symmetric] pe PlaceOf.type_at_path_append tpb using tpr by simp
  have cT: "is_complete_type ty0" unfolding ty0 by (rule mut_complete[OF fr_owned[OF fr] am])
  have okb: "okty tyb" by (rule okty_path[OF _ tpb]) (simp add: okty_def cT)
  from vab obtain bs0 where rd0: "mem_read (MS_Mem ms1) q0 (gsz genv enc tyb) = Some bs0"
    and rep0: "rep_val genv enc hmap (MS_Mem ms1) tyb vb bs0" unfolding val_at_def by blast
  from view_end2[OF okb rd0 rep0 pl[unfolded q'] tpr gv nci]
  have "ptr_in T qi
        \<or> (\<exists>c cs tyc. rest = c @ cs \<and> (\<forall>s \<in> set cs. is_cast s)
             \<and> place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 c qi \<and> type_at_path genv tyb c = Some tyc
             \<and> place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyc qi cs qi
             \<and> gsz genv enc ?tyi = gsz genv enc tyc
             \<and> (\<exists>ety dims. tyc = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)
             \<and> (is_complete_type tyc \<or> c = []))" .
  then show ?thesis
  proof
    assume "ptr_in T qi"
    then show "(\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (qi, gsz genv enc ?tyi) rg)
               \<and> \<not> ptr_in (frame_X fmn stn ms0) qi" by (rule ce_new_apart)
  next
    assume "\<exists>c cs tyc. rest = c @ cs \<and> (\<forall>s \<in> set cs. is_cast s)
             \<and> place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 c qi \<and> type_at_path genv tyb c = Some tyc
             \<and> place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyc qi cs qi
             \<and> gsz genv enc ?tyi = gsz genv enc tyc
             \<and> (\<exists>ety dims. tyc = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)
             \<and> (is_complete_type tyc \<or> c = [])"
    then obtain c cs tyc where rest: "rest = c @ cs" and cs: "\<forall>s \<in> set cs. is_cast s"
      and plc: "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 c qi"
      and tpc: "type_at_path genv tyb c = Some tyc"
      and plcs: "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyc qi cs qi"
      and g: "gsz genv enc ?tyi = gsz genv enc tyc"
      and kd0: "\<exists>ety dims. tyc = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims"
      and cc: "is_complete_type tyc \<or> c = []" by blast
    from kd0 obtain ety dims where kd: "tyc = CoreTy_Array ety dims" and nf: "\<not> dims_all_fixed dims" by blast
    show "(\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (qi, gsz genv enc ?tyi) rg)
          \<and> \<not> ptr_in (frame_X fmn stn ms0) qi"
    proof (cases "is_complete_type tyc")
      case False
      \<comment> \<open>the pointer of the base variable, a view\<close>
      with cc have c0: "c = []" by simp
      from plc[unfolded c0] have qe: "qi = q0" by simp
      from tpc[unfolded c0] have tb: "tyc = tyb" by simp
      note B = ce_base_view_apart[OF lky vl root wb nl lzt False[unfolded tb] cT]
      show ?thesis unfolding qe g tb by (rule ce_caller_apart[OF B[THEN conjunct1] B[THEN conjunct2]])
    next
      case True
      \<comment> \<open>the descriptor of an allocatable array in the caller's cell\<close>
      let ?p1 = "pb @ c"
      have pe1: "p = ?p1 @ cs" unfolding pe rest by simp
      have FT: "FM_Foot fm \<union> T \<subseteq> F1" using F1 TF1 by blast
      have po1: "place_of (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) ty0 (region_ptr rr) ?p1 qi"
        by (rule place_of_append[OF place_of_mono[OF plb] tpb place_ofT_place_of[OF plc]]) simp
      have lp1: "lv_place F1 fm ms1 a ?p1 qi"
        unfolding lv_place_plain[OF al] using place_of_mono[OF po1 FT] unfolding rr ty0 .
      note lpn = ce_lv_place_old[OF lp1 alt]
      have tpn: "type_at_path genv (FM_Typing fmn ! a) ?p1 = Some tyc"
        unfolding ce_old(2)[OF alt] ty0[symmetric] PlaceOf.type_at_path_append tpb using tpc by simp
      from get_value_at_path_appendD[OF gvi[unfolded pe1]] obtain vc where
        gvc: "get_value_at_path (IS_Store st ! a) ?p1 = Inr vc"
        and gvcs: "get_value_at_path vc cs = Inr (vs ! i)" by blast
      have amn: "a \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule am)
      from loc_piece[OF frn amn lpn tpn gvc[folded ce_old(1)[OF alt]]] obtain bsc where
        nd: "gnode (MS_Mem ms0) tyc qi vc bsc"
        and pc1: "piece fmn stn ms0 (WT_Target a ?p1 qi)
                  = Some (wr_range tyc qi bsc, wr_reach (MS_Mem ms0) tyc vc bsc)" by blast
      have wr1: "wr_range tyc qi bsc = (qi, gsz genv enc tyc)"
        by (rule wr_range_complete[OF True]) (simp add: kd nf)
      have tcs: "type_at_path genv tyc cs = Some ?tyi"
        using tpr tpc unfolding rest by (simp add: PlaceOf.type_at_path_append)
      have plcs0: "place_of (FM_Foot fm \<union> T) genv enc (MS_Mem ms0) tyc qi cs qi"
        by (rule place_of_agree[OF mem_agree_mono[OF ce_agree1 FT] place_ofT_place_of[OF plcs]])
      have each: "ptr_regions_disjoint (qi, gsz genv enc tyc) rg2 \<and> \<not> ptr_in X2 qi"
        if t2: "(a2, p2, q2) \<in> W" and pc2: "piece fmn stn ms0 (WT_Target a2 p2 q2) = Some (rg2, X2)"
        for a2 p2 q2 rg2 X2
      proof (cases "(a2, p2, q2) = (a, p, qi)")
        case same: True
        from pc2 same have pcs2: "piece fmn stn ms0 (WT_Target a p qi) = Some (rg2, X2)" by simp
        from pcs2 obtain ty2 v2 bs2 where t2': "type_at_path genv (FM_Typing fmn ! a) p = Some ty2"
          and g2: "get_value_at_path (IS_Store stn ! a) p = Inr v2"
          and rd2: "mem_read (MS_Mem ms0) qi (gsz genv enc ty2) = Some bs2"
          and rge: "rg2 = wr_range ty2 qi bs2" and Xe: "X2 = wr_reach (MS_Mem ms0) ty2 v2 bs2"
          by (rule piece_targetE)
        have te: "ty2 = ?tyi" using t2'[unfolded ce_old(2)[OF alt]] tpi by simp
        have ve: "v2 = vs ! i" using g2[unfolded ce_old(1)[OF alt]] gvi by simp
        note D = desc_self_apart[OF nd True kd nf plcs0 gvcs tcs nci g rd2[unfolded te]]
        show ?thesis unfolding rge Xe te ve using D by blast
      next
        case other: False
        note na0 = na[OF t2 other]
        have na1: "\<not> lvalues_alias (a, ?p1) (a, p2)" if "a2 = a"
          using na0 unfolding that pe1 lvalues_alias_casts[OF cs] .
        note A = ce_loc_target_apart[OF am lpn pc1 t2 pc2 na1]
        show ?thesis using A(1) A(3) unfolding wr1 by simp
      qed
      show ?thesis
        unfolding g
      proof (intro conjI ballI)
        fix rg assume "rg \<in> frame_R fmn stn ms0"
        then obtain t X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
          by (rule frame_R_E)
        from t obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and t2: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
        from each[OF t2 pc[unfolded te]] show "ptr_regions_disjoint (qi, gsz genv enc tyc) rg" by blast
      next
        show "\<not> ptr_in (frame_X fmn stn ms0) qi"
        proof
          assume "ptr_in (frame_X fmn stn ms0) qi"
          then obtain b off where qe: "qi = MP_Addr b off" and bX: "b \<in> frame_X fmn stn ms0" by (rule ptr_in_AddrE)
          from bX obtain t rg X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
            and bin: "b \<in> X" by (rule frame_X_E)
          from t obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and t2: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
          from each[OF t2 pc[unfolded te]] bin show False unfolding qe by simp
        qed
      qed
    qed
  qed
qed

(* The place of a component of a location in a mutable cell of the caller is
   in no block that the callee may change in any way, when no target is at
   or above the location. A target that does not alias the location is apart
   from its piece (ce_loc_target_apart), and the component is in the block
   of the piece's range or in a block that the piece reaches. A target that
   aliases it is strictly below it: what the target reaches, a component of
   the node at the location's path without casts reaches, and the place of a
   component is in no such block (child_block). *)
lemma ce_child_out:
  assumes am: "a \<in> FM_Mut fm" and lpk: "lv_place (FM_Foot fmn) fmn ms0 a pk qk"
    and tpk: "type_at_path genv (FM_Typing fmn ! a) pk = Some tyk"
    and gvk: "get_value_at_path (IS_Store stn ! a) pk = Inr vk"
    and sp: "step_place G genv enc (MS_Mem ms0) tyk qk s q" and t1: "type_at_path genv tyk [s] = Some ty1"
    and sg: "step_get vk s = Some v1" and nc: "\<not> is_cast s"
    and nab: "\<And>a2 p2 q2. (a2, p2, q2) \<in> W \<Longrightarrow> a2 = a \<Longrightarrow> \<not> path_prefix (strip_casts p2) (strip_casts pk)"
  shows "\<not> ptr_in (frame_X fmn stn ms0) q"
proof -
  let ?T = "FM_Typing fmn ! a" and ?r = "FM_Regions fmn ! a" and ?v0 = "IS_Store stn ! a"
  let ?rp = "region_ptr ?r" and ?M = "MS_Mem ms0" and ?G = "FM_Foot fmn"
  let ?k = "strip_casts pk"
  note TA = PlaceOf.type_at_path_append
  have amn: "a \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule am)
  have aln: "FM_Alias fmn a = None" by (rule mut_plain[OF fr_owned[OF frn] amn])
  \<comment> \<open>the location and its piece\<close>
  from loc_piece[OF frn amn lpk tpk gvk] obtain bsk where ndk: "gnode ?M tyk qk vk bsk"
    and pck: "piece fmn stn ms0 (WT_Target a pk qk) = Some (wr_range tyk qk bsk, wr_reach ?M tyk vk bsk)" by blast
  \<comment> \<open>the component, at the place of the path without casts\<close>
  from gnode_step[OF ndk sp t1 sg] obtain bs1 where n1: "gnode ?M ty1 q v1 bs1" by blast
  from step_pathD[OF ndk sp t1 sg nc gnodeD(1)[OF n1]] obtain l where
    ps: "path_step genv enc ?M tyk bsk s = Some (ty1, bs1, l)" and ql: "q = loc_ptr qk l" by blast
  from lpk have pok: "place_of ?G genv enc ?M ?T ?rp pk qk" by (simp add: lv_place_plain[OF aln])
  note C = loc_child[OF frn amn pok tpk gvk gnodeD(1)[OF ndk] ps sg nc, folded ql]
  from C(1)[unfolded place_of_snoc] obtain qK tyK ty1' where pK: "place_of UNIV genv enc ?M ?T ?rp ?k qK"
    and tK: "type_at_path genv ?T ?k = Some tyK" and spK: "step_place UNIV genv enc ?M tyK qK s q"
    and t1K: "type_at_path genv tyK [s] = Some ty1'" by blast
  from C(3)[unfolded get_value_at_path_snoc] obtain vK where gK: "get_value_at_path ?v0 ?k = Inr vK"
    and sgK: "step_get vK s = Some v1" by blast
  from gnode_cell[OF frn amn] obtain bsc where n0: "gnode ?M ?T ?rp ?v0 bsc" by blast
  note rdc = gnodeD(1)[OF n0] and repc = gnodeD(2)[OF n0]
  from gnode_walk[OF n0 pK gK] tK obtain bsK where nK: "gnode ?M tyK qK vK bsK" by auto
  have nck: "no_cast ?k" unfolding no_cast_def using strip_casts_no_cast[of _ pk] by (auto simp: is_cast_iff)
  \<comment> \<open>each target\<close>
  have each: "\<not> ptr_in X2 q"
    if t2: "(a2, p2, q2) \<in> W" and pc2: "piece fmn stn ms0 (WT_Target a2 p2 q2) = Some (rg2, X2)"
    for a2 p2 q2 rg2 X2
  proof (cases "a2 = a \<and> lvalues_alias (a, pk) (a, p2)")
    case False
    have na1: "\<not> lvalues_alias (a, pk) (a, p2)" if "a2 = a" using False that by simp
    note A = ce_loc_target_apart[OF am lpk pck t2 pc2 na1]
    show ?thesis by (rule child_block(1)[OF ndk sp t1 sg nc A(3) A(2)])
  next
    case True
    then have a2: "a2 = a" and al: "lvalues_alias (a, pk) (a, p2)" by simp_all
    note t2' = t2[unfolded a2] and pc2' = pc2[unfolded a2]
    note np = nab[OF t2 a2]
    from al np have pre: "path_prefix ?k (strip_casts p2)" unfolding lvalues_alias_def by simp
    then obtain u where sp2: "strip_casts p2 = ?k @ u" unfolding path_prefix_def by (metis append_take_drop_id)
    have "u \<noteq> []"
    proof
      assume "u = []"
      with sp2 have "strip_casts p2 = ?k" by simp
      with np show False unfolding path_prefix_def by simp
    qed
    then obtain s2 r2 where u: "u = s2 # r2" by (cases u) auto
    have nc2: "\<not> is_cast s2" by (rule strip_casts_no_cast[of _ p2]) (simp add: sp2 u)
    from pc2' obtain ty2 v2 bs2 where tp2: "type_at_path genv ?T p2 = Some ty2"
      and gv2: "get_value_at_path ?v0 p2 = Inr v2"
      and rdq2: "mem_read ?M q2 (gsz genv enc ty2) = Some bs2"
      and rge2: "rg2 = wr_range ty2 q2 bs2" and Xe2: "X2 = wr_reach ?M ty2 v2 bs2" by (rule piece_targetE)
    from ce_lv_place[OF t2'] have po2: "place_of ?G genv enc ?M ?T ?rp p2 q2" by (simp add: lv_place_plain[OF aln])
    from norm_path_split[of p2] obtain cs2 where e2: "norm_path p2 = ?k @ (s2 # (r2 @ cs2))"
      and c2: "\<forall>s \<in> set cs2. is_cast s" unfolding sp2 u by auto
    note P2 = place_of_norm[OF repc rdc po2 gv2, unfolded e2]
    note T2 = type_at_norm_path[OF tp2, unfolded e2]
    note V2 = get_at_norm_path[OF gv2, unfolded e2]
    from place_of_appendD[OF P2] obtain qK' tyK' where pK': "place_of ?G genv enc ?M ?T ?rp ?k qK'"
      and tK': "type_at_path genv ?T ?k = Some tyK'"
      and pw: "place_of ?G genv enc ?M tyK' qK' (s2 # (r2 @ cs2)) q2" by blast
    have tke: "tyK' = tyK" using tK tK' by simp
    from get_value_at_path_appendD[OF V2] obtain vK' where gK': "get_value_at_path ?v0 ?k = Inr vK'"
      and gw: "get_value_at_path vK' (s2 # (r2 @ cs2)) = Inr v2" by blast
    have vke: "vK' = vK" using gK gK' by simp
    have qke: "qK' = qK" by (rule cf_place_unique[OF rdc repc nck gK pK pK'])
    from pw[unfolded tke qke] obtain qb tyb where spb: "step_place ?G genv enc ?M tyK qK s2 qb"
      and tb: "type_at_path genv tyK [s2] = Some tyb" and por: "place_of ?G genv enc ?M tyb qb (r2 @ cs2) q2"
      by auto
    from gw[unfolded vke get_value_at_path_Cons] obtain vb where sgb: "step_get vK s2 = Some vb"
      and gr: "get_value_at_path vb (r2 @ cs2) = Inr v2" by blast
    from gnode_step[OF nK spb tb sgb] obtain bsb where nB: "gnode ?M tyb qb vb bsb" by blast
    from gnode_walk[OF nB por gr] obtain ty' bs' where tw2: "type_at_path genv tyb (r2 @ cs2) = Some ty'"
      and n2: "gnode ?M ty' q2 v2 bs'" and sub: "wr_reach ?M ty' v2 bs' \<subseteq> wr_reach ?M tyb vb bsb" by blast
    from T2 have "type_at_path genv tyK (s2 # (r2 @ cs2)) = Some ty2" unfolding TA tK by simp
    moreover have "type_at_path genv tyK ([s2] @ (r2 @ cs2)) = Some ty'"
      unfolding TA[of genv tyK "[s2]" "r2 @ cs2"] tb using tw2 by simp
    ultimately have te: "ty' = ty2" by simp
    have be: "bs' = bs2" using gnodeD(1)[OF n2] rdq2 unfolding te by simp
    have "\<not> ptr_in (wr_reach ?M tyb vb bsb) q"
      by (rule child_block(2)[OF nK spK t1K sgK nc spb tb sgb nB nc2])
    with sub[unfolded te be] show ?thesis unfolding Xe2 by (cases q) auto
  qed
  show ?thesis
  proof
    assume "ptr_in (frame_X fmn stn ms0) q"
    then obtain b off where qe: "q = MP_Addr b off" and bX: "b \<in> frame_X fmn stn ms0" by (rule ptr_in_AddrE)
    from bX obtain t rg X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
      and bin: "b \<in> X" by (rule frame_X_E)
    from t obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and t2: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
    from each[OF t2 pc[unfolded te]] bin show False unfolding qe by simp
  qed
qed

(* The pointer passed for an argument of an empty fixed array type that
   resolves to a location in a mutable cell of the caller: it is in no block
   that the callee may change in any way. Such a place has no bytes and its
   piece has no range (wr_range), so the pieces say nothing of it; where it
   is, the walk to the argument says (cast_end). It is new (a cast of a
   fixed array made a descriptor, and the place of an empty array seen
   through a descriptor is the descriptor's); or it is the pointer of the
   base variable of the caller, which is in no block that the caller's frame
   may change (ptr_var_out, lazy_base_out: the stability clause of the
   caller's invariant), or the cell itself (ce_cell_live); or it is the
   place of a component of a location in the cell (ce_child_out: a target
   at or above that location would alias the argument). *)
lemma ce_arg_empty_out:
  assumes i: "i < length (FI_TmArgs info)"
    and bpi: "param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))"
    and lv: "interp_lvalue d k w st (args ! i) = Inr (a, p)" and am: "a \<in> FM_Mut fm"
    and avi: "avals ! i = MV_Ptr qi"
    and E: "empty_array (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))"
    and na: "\<And>a2 p2 q2. (a2, p2, q2) \<in> W \<Longrightarrow> (a2, p2, q2) \<noteq> (a, p, qi) \<Longrightarrow> \<not> lvalues_alias (a, p) (a2, p2)"
  shows "\<not> ptr_in (frame_X fmn stn ms0) qi"
proof -
  let ?n = "length (FI_TmArgs info)"
  let ?tyi = "ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
  have alt: "a < length (IS_Store st)" by (rule ce_mut_lt[OF am])
  have al: "FM_Alias fm a = None" by (rule mut_plain[OF fr_owned[OF fr] am])
  have ia: "i < length args" using i alen by simp
  have gvi: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)"
    by (rule lvalue_value_path[OF lv evs[rule_format, OF ia]])
  \<comment> \<open>the walk to the argument\<close>
  from interp_lvalue_base[OF lv] obtain y where base: "lvalue_base_name (args ! i) = Some y" by blast
  from walks[rule_format, OF i bpi] obtain e where eve: "eval_expr enc ms1 e = Some (avals ! i)"
    and aw: "arg_walk cg k T fm st ms1 (args ! i) e ?tyi (vs ! i)" by blast
  from aw base obtain q' rep loc rr ty0 v0 pb pv rest q0 tyb vb where
    ev: "eval_expr enc ms1 e = Some (MV_Ptr q')" and stb: "stable (FM_Foot fm \<union> T) ms1 e"
    and lky: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (rr, ty0, pb @ pv)"
    and va: "val_at (FM_Foot fm) ms1 (region_ptr rr) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and lval: "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and wb: "walk_base fm st ms1 (rep_base rep) rr ty0 pb q0 tyb vb"
    and gv: "get_value_at_path vb rest = Inr (vs ! i)" and tpr: "type_at_path genv tyb rest = Some ?tyi"
    and pl: "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 rest q'"
    and cl: "\<forall>w adr path. interp_lvalue d k w st (args ! i) = Inr (adr, path) \<longrightarrow>
                cell_loc fm adr path = (rr, ty0, pb @ rest)"
    and nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
    by (rule arg_walkE)
  have q': "q' = qi" using eve ev avi by simp
  from cl[rule_format, OF lv] have rr: "rr = FM_Regions fm ! a" and ty0: "ty0 = FM_Typing fm ! a"
    and pe: "p = pb @ rest" by (simp_all add: cell_loc_def al)
  note tpb = walk_baseD(4)[OF wb] and vab = walk_baseD(5)[OF wb] and plb = walk_baseD(3)[OF wb]
  from vab obtain bs0 where rd0: "mem_read (MS_Mem ms1) q0 (gsz genv enc tyb) = Some bs0"
    and rep0: "rep_val genv enc hmap (MS_Mem ms1) tyb vb bs0" unfolding val_at_def by blast
  have kd: "empty_array ?tyi \<or> (\<exists>ety dims. ?tyi = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims)"
    using E by simp
  from cast_end[OF rd0 rep0 pl[unfolded q'] tpr gv kd]
  have "ptr_in T qi
        \<or> (\<exists>c cs. rest = c @ cs \<and> (\<forall>s \<in> set cs. is_cast s)
             \<and> place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 c qi \<and> (c = [] \<or> \<not> is_cast (last c)))" .
  then show ?thesis
  proof
    assume "ptr_in T qi"
    from ce_new_apart[OF this, of 0] show ?thesis by blast
  next
    assume "\<exists>c cs. rest = c @ cs \<and> (\<forall>s \<in> set cs. is_cast s)
             \<and> place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 c qi \<and> (c = [] \<or> \<not> is_cast (last c))"
    then obtain c cs where rest: "rest = c @ cs" and cs: "\<forall>s \<in> set cs. is_cast s"
      and plc: "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 c qi"
      and lc: "c = [] \<or> \<not> is_cast (last c)" by blast
    show ?thesis
    proof (cases "c = []")
      case True
      \<comment> \<open>the pointer of the base variable, or the cell\<close>
      from plc[unfolded True] have qe: "qi = q0" by simp
      from walk_baseD(1)[OF wb] obtain a0 where ra: "rep_addr (rep_base rep) = Some a0"
        and ev0: "eval_expr enc ms1 a0 = Some (MV_Ptr q0)" by blast
      note rat = walk_baseD(2)[OF wb]
      have B: "\<not> ptr_in (frame_X fm st ms1) q0 \<or> q0 = region_ptr (FM_Regions fm ! a)"
      proof (cases "rep_base rep")
        case (VR_Ptr n')
        from ra have a0: "a0 = ME_Var n'" unfolding VR_Ptr by simp
        from rat[unfolded VR_Ptr] obtain q'' where vh: "var_holds (FM_Foot fm) ms1 n' CTy_CharPtr (MV_Ptr q'')"
          by auto
        from var_holds_eval(1)[OF vh] ev0 have q'': "q'' = q0" unfolding a0 by simp
        have "\<not> ptr_in (frame_X fm st ms1) q0"
        proof (cases "\<exists>ll. rep = VR_Lazy ll")
          case True
          then obtain ll where rep: "rep = VR_Lazy ll" by blast
          from VR_Ptr have b: "ll_base ll = VR_Ptr n'" unfolding rep by simp
          show ?thesis by (rule lazy_base_out[OF si lky[unfolded rep] b vh[unfolded q'']])
        next
          case False
          then have nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll" by blast
          from VR_Ptr have rep: "rep = VR_Ptr n'" unfolding rep_base_not_lazy[OF nlz] .
          from nl nlz have pv: "pv = []" by blast
          show ?thesis
            by (rule ptr_var_out[OF si lky[unfolded rep] vl root[unfolded pv append_Nil2] tpb vh[unfolded q'']])
        qed
        then show ?thesis ..
      next
        case (VR_Buf n')
        from rat[unfolded VR_Buf] have "pb = []" by auto
        with plb have "q0 = region_ptr rr" by simp
        then show ?thesis unfolding rr by simp
      next
        case (VR_Scalar n' sc)
        from rat[unfolded VR_Scalar] have "pb = []" by auto
        with plb have "q0 = region_ptr rr" by simp
        then show ?thesis unfolding rr by simp
      next
        case (VR_Lazy ll)
        with ra show ?thesis by simp
      qed
      from B show ?thesis
      proof
        assume "\<not> ptr_in (frame_X fm st ms1) q0"
        then show ?thesis unfolding qe using ce_X_sub by (cases q0) auto
      next
        assume "q0 = region_ptr (FM_Regions fm ! a)"
        then show ?thesis unfolding qe using ce_cell_live[OF am] by (simp add: region_ptr_def)
      qed
    next
      case False
      \<comment> \<open>the place of a component of a location in the cell\<close>
      with lc have ncl: "\<not> is_cast (last c)" by simp
      from False obtain c' s where ce: "c = c' @ [s]" by (metis rev_exhaust)
      have nc: "\<not> is_cast s" using ncl unfolding ce by simp
      from plc[unfolded ce place_ofT_snoc] obtain qk tyk ty1 where
        plk: "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 c' qk"
        and tpk: "type_at_path genv tyb c' = Some tyk"
        and stp: "step_place (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyk qk s qi"
        and tps: "type_at_path genv tyk [s] = Some ty1" by blast
      let ?pk = "pb @ c'"
      have FT: "FM_Foot fm \<union> T \<subseteq> F1" using F1 TF1 by blast
      have pok: "place_of (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) ty0 (region_ptr rr) ?pk qk"
        by (rule place_of_append[OF place_of_mono[OF plb] tpb place_ofT_place_of[OF plk]]) simp
      have lpk: "lv_place F1 fm ms1 a ?pk qk"
        unfolding lv_place_plain[OF al] using place_of_mono[OF pok FT] unfolding rr ty0 .
      note lpn = ce_lv_place_old[OF lpk alt]
      have tpn: "type_at_path genv (FM_Typing fmn ! a) ?pk = Some tyk"
        unfolding ce_old(2)[OF alt] ty0[symmetric] PlaceOf.type_at_path_append tpb using tpk by simp
      have pe1: "p = ?pk @ (s # cs)" unfolding pe rest ce by simp
      from get_value_at_path_appendD[OF gvi[unfolded pe1]] obtain vk where
        gvk: "get_value_at_path (IS_Store st ! a) ?pk = Inr vk"
        and gvs: "get_value_at_path vk (s # cs) = Inr (vs ! i)" by blast
      from gvs[unfolded get_value_at_path_Cons] obtain v1 where sg: "step_get vk s = Some v1" by blast
      have po1: "place_of (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyk qk [s] qi" using stp tps by simp
      have po0: "place_of (FM_Foot fm \<union> T) genv enc (MS_Mem ms0) tyk qk [s] qi"
        by (rule place_of_agree[OF mem_agree_mono[OF ce_agree1 FT] po1])
      then have stp0: "step_place (FM_Foot fm \<union> T) genv enc (MS_Mem ms0) tyk qk s qi" by auto
      have spe: "strip_casts p = strip_casts ?pk @ [s]"
        unfolding pe1 using nc cs by (simp add: strip_casts_filter filter_empty_conv)
      have nab: "\<not> path_prefix (strip_casts p2) (strip_casts ?pk)"
        if t2: "(a2, p2, q2) \<in> W" and a2: "a2 = a" for a2 p2 q2
      proof
        assume pp: "path_prefix (strip_casts p2) (strip_casts ?pk)"
        then have "length (take (length (strip_casts p2)) (strip_casts ?pk)) = length (strip_casts p2)"
          unfolding path_prefix_def by simp
        then have le: "length (strip_casts p2) \<le> length (strip_casts ?pk)" by simp
        have "path_prefix (strip_casts p2) (strip_casts p)" using pp le unfolding spe path_prefix_def by simp
        then have al2: "lvalues_alias (a, p) (a2, p2)" unfolding lvalues_alias_def a2 by simp
        with na[OF t2] have "(a2, p2, q2) = (a, p, qi)" by blast
        then have p2e: "p2 = p" by simp
        from le[unfolded p2e spe] show False by simp
      qed
      show ?thesis
        by (rule ce_child_out[OF am lpn tpn gvk[folded ce_old(1)[OF alt]] stp0 tps sg nc]) (rule nab; assumption)
    qed
  qed
qed


(* The same for an argument of an empty fixed array type, which has no
   bytes: the address passed does not lie strictly inside a range that the
   callee can write, and is in none of its blocks. NOT PROVED, and not
   provable from the invariant as it stands (gap G8). The piece of such a
   location has no range (wr_range, gap G5), so the geometry of
   SimCallGeom.thy says nothing of where the address is. It is: a new
   descriptor, or the place of an allocatable array of the cell, or the
   pointer of a view variable of the caller (the three cases above, when the
   path ends with a cast of a descriptor to the empty type); or the place of
   a component of the cell that has the empty type, which is inside the
   bytes of its parent node and apart from its siblings (children_apart, for
   the bytes of a component in place of its wr_range); or the pointer of a
   variable of the caller at an empty array type, of which the caller's
   invariant says nothing (G8). *)
lemma ce_arg_empty_apart:
  assumes i: "i < length (FI_TmArgs info)"
    and bpi: "param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))"
    and lv: "interp_lvalue d k w st (args ! i) = Inr (a, p)" and am: "a \<in> FM_Mut fm"
    and avi: "avals ! i = MV_Ptr qi"
    and E: "empty_array (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))"
    and na: "\<And>a2 p2 q2. (a2, p2, q2) \<in> W \<Longrightarrow> (a2, p2, q2) \<noteq> (a, p, qi) \<Longrightarrow> \<not> lvalues_alias (a, p) (a2, p2)"
  shows "(\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (qi, 0) rg) \<and> \<not> ptr_in (frame_X fmn stn ms0) qi"
  sorry

(* A by-value argument that is an lvalue in a mutable cell of the caller
   (the first alternative of arg_apart). The aliasing check keeps its
   location apart from the location of every ref argument, so its piece is
   apart from the pieces of the targets (ce_loc_target_apart). The sharing
   clause asks this of the bytes of the place and of the ranges that its
   representation reads. The ranges are the range of the piece or lie in
   blocks of the piece (node_ranges). The bytes of the place are the range
   of the piece at a complete type; at a view type they are a descriptor
   (ce_arg_view_apart); an empty fixed array has none
   (ce_arg_empty_apart). *)
lemma ce_share_loc:
  assumes i: "i < length (FI_TmArgs info)" and vr: "fst (snd (FI_TmArgs info ! i)) = Var"
    and ns: "\<not> is_scalar (fst (FI_TmArgs info ! i))"
    and lv: "interp_lvalue d k False st (args ! i) = Inr (adr, path)" and am: "adr \<in> FM_Mut fm"
    and lp: "lv_place F1 fm ms1 adr path (MP_Addr b off)" and av: "avals ! i = MV_Ptr (MP_Addr b off)"
  shows "prot_ok fmn stn ms0 (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i) (b, off)"
proof -
  let ?n = "length (FI_TmArgs info)"
  let ?tyi = "ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
  let ?q = "MP_Addr b off"
  let ?R = "frame_R fmn stn ms0" and ?X = "frame_X fmn stn ms0"
  have ia: "i < length args" using i alen by simp
  have bpi: "param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))"
    unfolding vr using ns by (simp add: param_by_ptr_def)
  have alt: "adr < length (IS_Store st)" by (rule ce_mut_lt[OF am])
  have al: "FM_Alias fm adr = None" by (rule mut_plain[OF fr_owned[OF fr] am])
  have gvi: "get_value_at_path (IS_Store st ! adr) path = Inr (vs ! i)"
    by (rule lvalue_value_path[OF lv evs[rule_format, OF ia]])
  \<comment> \<open>the type of the location, from the walk\<close>
  from interp_lvalue_base[OF lv] obtain y where base: "lvalue_base_name (args ! i) = Some y" by blast
  from walks[rule_format, OF i bpi] obtain e where eve: "eval_expr enc ms1 e = Some (avals ! i)"
    and aw: "arg_walk cg k T fm st ms1 (args ! i) e ?tyi (vs ! i)" by blast
  from aw base obtain q' rep loc rr ty0 v0 pb pv rest q0 tyb vb where
    ev: "eval_expr enc ms1 e = Some (MV_Ptr q')" and stb: "stable (FM_Foot fm \<union> T) ms1 e"
    and lky: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (rr, ty0, pb @ pv)"
    and va: "val_at (FM_Foot fm) ms1 (region_ptr rr) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and lval: "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and wb: "walk_base fm st ms1 (rep_base rep) rr ty0 pb q0 tyb vb"
    and gv: "get_value_at_path vb rest = Inr (vs ! i)" and tpr: "type_at_path genv tyb rest = Some ?tyi"
    and pl: "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 rest q'"
    and cl: "\<forall>w adr path. interp_lvalue d k w st (args ! i) = Inr (adr, path) \<longrightarrow>
                cell_loc fm adr path = (rr, ty0, pb @ rest)"
    and nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
    by (rule arg_walkE)
  from cl[rule_format, OF lv] have ty0: "ty0 = FM_Typing fm ! adr" and pe: "path = pb @ rest"
    by (simp_all add: cell_loc_def al)
  have tpi: "type_at_path genv (FM_Typing fm ! adr) path = Some ?tyi"
    unfolding ty0[symmetric] pe PlaceOf.type_at_path_append walk_baseD(4)[OF wb] using tpr by simp
  \<comment> \<open>the node and the piece\<close>
  have amn: "adr \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule am)
  note lpn = ce_lv_place_old[OF lp alt]
  from loc_piece[OF frn amn lpn tpi[folded ce_old(2)[OF alt]] gvi[folded ce_old(1)[OF alt]]] obtain bs where
    nd: "gnode (MS_Mem ms0) ?tyi ?q (vs ! i) bs"
    and pc1: "piece fmn stn ms0 (WT_Target adr path ?q)
              = Some (wr_range ?tyi ?q bs, wr_reach (MS_Mem ms0) ?tyi (vs ! i) bs)" by blast
  let ?rg1 = "wr_range ?tyi ?q bs" and ?X1 = "wr_reach (MS_Mem ms0) ?tyi (vs ! i) bs"
  \<comment> \<open>no target aliases the argument\<close>
  have nav: "\<not> lvalues_alias (adr, path) (a2, p2)" if t2: "(a2, p2, q2) \<in> W" for a2 p2 q2
  proof -
    from t2[unfolded W] obtain j where j: "j < ?n" and rj: "fst (snd (FI_TmArgs info ! j)) = Ref"
      and rkj: "rrs ! j = Inr (a2, p2)" by blast
    have ij: "i \<noteq> j" using vr rj by auto
    have ja: "j < length args" using j alen by simp
    have lvj: "interp_lvalue d k True st (args ! j) = Inr (a2, p2)" using rrsdef[rule_format, OF ja] rkj by simp
    show ?thesis
      by (rule nal[rule_format, OF ia ja ij disjI2[OF rj] lv interp_lvalue_writable_Inr[OF lvj]])
  qed
  have tg: "ptr_regions_disjoint ?rg1 rg2 \<and> ?X1 \<inter> X2 = {} \<and> \<not> ptr_in X2 (fst ?rg1) \<and> \<not> ptr_in ?X1 (fst rg2)"
    if t2: "(a2, p2, q2) \<in> W" and pc2: "piece fmn stn ms0 (WT_Target a2 p2 q2) = Some (rg2, X2)"
    for a2 p2 q2 rg2 X2
  proof -
    have na1: "\<not> lvalues_alias (adr, path) (adr, p2)" if "a2 = adr" using nav[OF t2] that by simp
    note A = ce_loc_target_apart[OF am lpn pc1 t2 pc2 na1]
    show ?thesis using A by blast
  qed
  have tagE: thesis
    if "t \<in> wr_tags fmn stn" and "piece fmn stn ms0 t = Some (rg, X)"
      and "ptr_regions_disjoint ?rg1 rg \<Longrightarrow> ?X1 \<inter> X = {} \<Longrightarrow> \<not> ptr_in X (fst ?rg1) \<Longrightarrow> \<not> ptr_in ?X1 (fst rg) \<Longrightarrow> thesis"
    for t rg X thesis
  proof -
    from that(1) obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and t2: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
    from tg[OF t2 that(2)[unfolded te]] that(3) show thesis by blast
  qed
  \<comment> \<open>the range of the piece, and a range in a block of the piece, are apart from the write set\<close>
  have rgp: "rg_apart ?R ?X ?rg1"
    unfolding rg_apart_def
  proof (intro conjI ballI allI impI)
    fix rg assume "rg \<in> ?R"
    then obtain t X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)" by (rule frame_R_E)
    show "ptr_regions_disjoint ?rg1 rg" by (rule tagE[OF t pc])
  next
    fix b' off' assume f: "fst ?rg1 = MP_Addr b' off'"
    show "b' \<notin> ?X"
    proof
      assume "b' \<in> ?X"
      then obtain t rg X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
        and bin: "b' \<in> X" by (rule frame_X_E)
      show False by (rule tagE[OF t pc]) (use f bin in simp)
    qed
  qed
  have blkp: "rg_apart ?R ?X rho" if f: "fst rho = MP_Addr b' o'" and br: "b' \<in> ?X1" for rho b' o'
    unfolding rg_apart_def
  proof (intro conjI ballI allI impI)
    fix rg assume "rg \<in> ?R"
    then obtain t X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)" by (rule frame_R_E)
    have n4: "\<not> ptr_in ?X1 (fst rg)" by (rule tagE[OF t pc])
    show "ptr_regions_disjoint rho rg"
    proof (cases "fst rg")
      case MP_Null
      then show ?thesis unfolding ptr_regions_disjoint_def f by simp
    next
      case (MP_Addr b2 o2)
      with n4 br have "b' \<noteq> b2" by auto
      then show ?thesis unfolding ptr_regions_disjoint_def f MP_Addr by simp
    qed
  next
    fix b2 off2 assume "fst rho = MP_Addr b2 off2"
    with f have be: "b2 = b'" by simp
    show "b2 \<notin> ?X"
    proof
      assume "b2 \<in> ?X"
      then obtain t rg X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
        and bin: "b2 \<in> X" by (rule frame_X_E)
      have "?X1 \<inter> X = {}" by (rule tagE[OF t pc])
      with br bin be show False by blast
    qed
  qed
  \<comment> \<open>the ranges that the representation reads\<close>
  have rng: "\<forall>rho \<in> reach_ranges genv enc (MS_Mem ms0) ?tyi (vs ! i) bs. rg_apart ?R ?X rho"
  proof
    fix rho assume rin: "rho \<in> reach_ranges genv enc (MS_Mem ms0) ?tyi (vs ! i) bs"
    show "rg_apart ?R ?X rho"
    proof (cases "fst rho")
      case MP_Null
      then show ?thesis unfolding rg_apart_def ptr_regions_disjoint_def by simp
    next
      case (MP_Addr b' o')
      from node_ranges[OF nd rin MP_Addr] show ?thesis
      proof
        assume "rho = ?rg1"
        then show ?thesis using rgp by simp
      next
        assume "b' \<in> ?X1"
        then show ?thesis by (rule blkp[OF MP_Addr])
      qed
    qed
  qed
  \<comment> \<open>the bytes of the place\<close>
  have own: "rg_apart ?R ?X (?q, gsz genv enc ?tyi)"
  proof (cases "is_complete_type ?tyi")
    case True
    show ?thesis
    proof (cases "empty_array ?tyi")
      case False
      show ?thesis using rgp unfolding wr_range_complete[OF True False] .
    next
      case E: True
      have g0: "gsz genv enc ?tyi = 0" by (rule empty_array_gsz[OF E])
      have na: "\<not> lvalues_alias (adr, path) (a2, p2)" if "(a2, p2, q2) \<in> W" and "(a2, p2, q2) \<noteq> (adr, path, ?q)"
        for a2 p2 q2 by (rule nav[OF that(1)])
      from ce_arg_empty_apart[OF i bpi lv am av E na] show ?thesis unfolding rg_apart_def g0 by simp
    qed
  next
    case False
    have na: "\<not> lvalues_alias (adr, path) (a2, p2)" if "(a2, p2, q2) \<in> W" and "(a2, p2, q2) \<noteq> (adr, path, ?q)"
      for a2 p2 q2 by (rule nav[OF that(1)])
    from ce_arg_view_apart[OF i bpi lv am av False na] show ?thesis unfolding rg_apart_def by simp
  qed
  have pa: "prot_at ?R ?X (MS_Mem ms0) ?tyi (vs ! i) ?q"
    unfolding prot_at_def using gnodeD(1)[OF nd] gnodeD(2)[OF nd] own rng by blast
  show ?thesis unfolding prot_ok_in by (rule prot_at_in[OF pa])
qed

(* The cell of a by-value parameter: a new block (a scalar), or the place
   of the argument, which is protected by arg_apart: against the caller's
   write set (ce_prot), or as a location in a mutable cell (ce_share_loc). *)
lemma ce_share_new:
  assumes c: "length (IS_Store st) \<le> c" and c': "c < length (IS_Store stn)"
  shows "prot_ok fmn stn ms0 (FM_Typing fmn ! c) (IS_Store stn ! c) (FM_Regions fmn ! c)"
proof -
  let ?n = "length (FI_TmArgs info)"
  have c0: "length (IS_Store (cleared st info tys)) \<le> c" using c by simp
  from pcellsD(2)[OF pcs c0 c'] obtain i where i: "i < ?n" and iv: "fst (snd (ifargs ! i)) = Var"
    and pcell: "param_cell st ms0 (FM_Foot fm0) (MM_Next (MS_Mem ms1)) info subst vs avals i
                  (IS_Store stn ! c) (FM_Typing fmn ! c) (FM_Regions fmn ! c)" by blast
  let ?pty = "fst (FI_TmArgs info ! i)" and ?r = "FM_Regions fmn ! c"
  let ?ty = "ity st (apply_subst subst ?pty)"
  note PC = pcell[unfolded param_cell_def]
  note ve = PC[THEN conjunct1] and te = PC[THEN conjunct2, THEN conjunct1]
    and va = PC[THEN conjunct2, THEN conjunct2, THEN conjunct1]
    and kind = PC[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have vr: "fst (snd (FI_TmArgs info ! i)) = Var" using ifv i iv by simp
  show ?thesis
    unfolding ve te
  proof (cases "is_scalar ?pty")
    case True
    with kind have nb: "MM_Next (MS_Mem ms1) \<le> fst ?r" by simp
    from True obtain cty where sc: "scalar_ty ?pty = Some cty" by auto
    have tys: "?ty = ?pty" by (simp add: scalar_ty_ity[OF sc])
    have sc': "scalar_ty ?ty = Some cty" unfolding tys by (rule sc)
    from va[unfolded ve te] obtain bs where
      rd: "mem_read (MS_Mem ms0) (region_ptr ?r) (gsz genv enc ?ty) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms0) ?ty (vs ! i) bs" unfolding val_at_def by blast
    have cr: "cell_reach genv enc (MS_Mem ms0) ?ty (vs ! i) ?r = {}"
      unfolding cell_reach_def region_bytes_def rd using reach_blocks_scalar[OF sc' rep] by simp
    have rF: "fst ?r \<notin> FM_Foot fm" using nb fr_foot_below[OF fr] by auto
    show "prot_ok fmn stn ms0 ?ty (vs ! i) ?r"
      unfolding prot_ok_in
      by (rule prot_in_blocks[where B = "FM_Foot fm", OF rF _ ce_R_old ce_X_old]) (simp add: cr)
  next
    case False
    with kind have av: "avals ! i = MV_Ptr (region_ptr ?r)" by simp
    obtain b off where r: "?r = (b, off)" by (cases ?r)
    have rp: "region_ptr ?r = MP_Addr b off" unfolding r region_ptr_def by simp
    note A = apart[rule_format, OF i, unfolded arg_apart_def, rule_format, OF vr False]
    from A av[unfolded rp]
    have alt: "(\<exists>adr path. interp_lvalue d k False st (args ! i) = Inr (adr, path) \<and> adr \<in> FM_Mut fm
                   \<and> lv_place F1 fm ms1 adr path (MP_Addr b off))
               \<or> prot_ok fm st ms1 ?ty (vs ! i) (b, off)" by auto
    from alt show "prot_ok fmn stn ms0 ?ty (vs ! i) ?r"
      unfolding r
    proof
      assume "\<exists>adr path. interp_lvalue d k False st (args ! i) = Inr (adr, path) \<and> adr \<in> FM_Mut fm
                 \<and> lv_place F1 fm ms1 adr path (MP_Addr b off)"
      then obtain adr path where lv: "interp_lvalue d k False st (args ! i) = Inr (adr, path)"
        and am: "adr \<in> FM_Mut fm" and lp: "lv_place F1 fm ms1 adr path (MP_Addr b off)" by blast
      show "prot_ok fmn stn ms0 ?ty (vs ! i) (b, off)"
        by (rule ce_share_loc[OF i vr False lv am lp av[unfolded rp]])
    next
      assume po: "prot_ok fm st ms1 ?ty (vs ! i) (b, off)"
      from args[rule_format, OF i] obtain e where
        ok: "arg_ok F1 st ms1 ?pty (fst (snd (FI_TmArgs info ! i))) e (apply_subst subst ?pty) (vs ! i)"
        and ev: "eval_expr enc ms1 e = Some (avals ! i)" by blast
      have pb: "param_by_ptr ?pty Var" using False by (simp add: param_by_ptr_def)
      from ok[unfolded vr arg_ok_def] pb have "place_ok F1 st ms1 e (apply_subst subst ?pty) (vs ! i)" by simp
      then obtain q where evq: "eval_expr enc ms1 e = Some (MV_Ptr q)"
        and vq: "val_at F1 ms1 q ?ty (vs ! i)" unfolding place_ok_def by blast
      from ev evq av rp have "q = MP_Addr b off" by simp
      then have va1: "val_at F1 ms1 (region_ptr (b, off)) ?ty (vs ! i)" using vq by (simp add: region_ptr_def)
      show "prot_ok fmn stn ms0 ?ty (vs ! i) (b, off)" by (rule ce_prot[OF po va1])
    qed
  qed
qed

(* A const cell of the caller and a global are protected against the
   caller's write set, which contains the callee's (F2); the cell of a
   by-value parameter is a new block, or protected by arg_apart. *)
lemma ce_share: "share_ok fmn stn ms0"
  unfolding share_ok_def
proof (intro conjI allI impI)
  fix c assume c: "c < length (IS_Store stn)" and nm: "c \<notin> FM_Mut fmn" and al: "FM_Alias fmn c = None"
  show "prot_ok fmn stn ms0 (FM_Typing fmn ! c) (IS_Store stn ! c) (FM_Regions fmn ! c)"
  proof (cases "c < length (IS_Store st)")
    case True
    show ?thesis by (rule ce_share_old[OF True nm al])
  next
    case False
    then have "length (IS_Store st) \<le> c" by simp
    then show ?thesis by (rule ce_share_new[OF _ c])
  qed
next
  fix g v ty assume "fmlookup (IS_Globals stn) g = Some v" and "fmlookup (TE_GlobalVars genv) g = Some ty"
  then show "prot_ok fmn stn ms0 ty v (FM_GRegion fmn g)" by (rule ce_share_global)
qed

(* Blocks that no state that the callee's frame clause allows has changed:
   those outside the caller's footprint, other than the buffer of the call.
   The blocks that the arguments' statements allocated (T) and the blocks of
   the parameters' variables are such. *)
lemma ce_agree_out:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
    and Sb: "S \<subseteq> {..<MM_Next (MS_Mem ms0)}" and SF: "S \<inter> FM_Foot fm = {}"
    and SR: "\<forall>r. R = Some r \<longrightarrow> fst r \<notin> S"
  shows "keeps S ms0 ms'"
proof -
  have "mem_agree S (MS_Mem ms0) (MS_Mem ms')"
  proof (rule ext_frame_blocks_agree(2)[OF ef Sb])
    show "S \<inter> frame_X fmn stn ms0 = {}" using ce_X_old SF by blast
    fix p n b off assume rin: "(p, n) \<in> frame_R fmn stn ms0 \<union> RR" and p: "p = MP_Addr b off"
    show "b \<notin> S"
    proof (cases "(p, n) \<in> RR")
      case True
      with RRb p obtain r where "R = Some r" and "b = fst r" by blast
      with SR show ?thesis by blast
    next
      case False
      with rin p have "(MP_Addr b off, n) \<in> frame_R fmn stn ms0" by simp
      from ce_R_old[OF this] SF show ?thesis by blast
    qed
  qed
  then show ?thesis unfolding keeps_def using ef_vars[OF ef] by simp
qed

lemma ce_new_keeps:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
  shows "keeps (T \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)}) ms0 ms'"
proof (rule ce_agree_out[OF ef RRb])
  show "T \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)} \<subseteq> {..<MM_Next (MS_Mem ms0)}"
    using TF1 F1b ce_next by auto
  show "(T \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)}) \<inter> FM_Foot fm = {}"
    using Tnew fr_foot_below[OF fr] by auto
  show "\<forall>r. R = Some r \<longrightarrow> fst r \<notin> T \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)}"
    using rbuf rnone TF1 by auto
qed

(* A parameter's variable is in a block of the frame, so it holds what it
   held. *)
lemma ce_var_kept:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
    and vh: "var_holds F ms0 x cty mv" and x: "x \<in> fst ` set (fun_params cf info)"
  shows "var_holds (FM_Foot fmn) ms' x cty mv"
proof -
  let ?S = "T \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)}"
  have "var_holds ?S ms0 x cty mv"
    using vh pnew[rule_format, OF x] unfolding var_holds_def MiniCSemantics.lookup_var_def by auto
  from var_holds_keeps[OF this ce_new_keeps[OF ef RRb]] show ?thesis
    by (rule var_holds_mono) (use TF1 in \<open>auto simp: ce_fields(8)\<close>)
qed

(* A range that is apart from the callee's write set, in a block of the
   caller's, is read as it was. *)
lemma ce_range_kept:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
    and dj: "\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (MP_Addr b off, n) rg"
    and nX: "b \<notin> frame_X fmn stn ms0" and nb: "\<forall>r. R = Some r \<longrightarrow> fst r \<noteq> b"
    and rd: "mem_read (MS_Mem ms0) (MP_Addr b off) n = Some data"
  shows "mem_read (MS_Mem ms') (MP_Addr b off) n = Some data"
proof -
  have "ranges_agree (MS_Mem ms0) (MS_Mem ms') {(MP_Addr b off, n)}"
  proof (rule ext_frame_ranges_agree[OF ef])
    fix p n' b' off' assume "(p, n') \<in> {(MP_Addr b off, n)}" and "p = MP_Addr b' off'"
    then show "b' \<notin> frame_X fmn stn ms0" using nX by simp
  next
    fix rg rg' assume rg: "rg \<in> {(MP_Addr b off, n)}" and rg': "rg' \<in> frame_R fmn stn ms0 \<union> RR"
    from rg' show "ptr_regions_disjoint rg rg'"
    proof
      assume "rg' \<in> frame_R fmn stn ms0"
      with dj rg show ?thesis by simp
    next
      assume rr: "rg' \<in> RR"
      show ?thesis
      proof (cases "fst rg'")
        case MP_Null
        then show ?thesis using rg unfolding ptr_regions_disjoint_def by simp
      next
        case (MP_Addr b2 o2)
        then have "(MP_Addr b2 o2, snd rg') \<in> RR" using rr by (metis prod.collapse)
        with RRb obtain r where "R = Some r" and "b2 = fst r" by blast
        with nb have "b \<noteq> b2" by blast
        then show ?thesis using rg unfolding ptr_regions_disjoint_def MP_Addr by simp
      qed
    qed
  qed
  from ranges_agree_read[OF this _ rd] show ?thesis by simp
qed

lemma ce_live_kept:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and nX: "b \<notin> frame_X fmn stn ms0" and rd: "mem_read (MS_Mem ms0) (MP_Addr b off) n = Some data"
  shows "mem_read (MS_Mem ms') (MP_Addr b off) n \<noteq> None"
  by (rule frame_kept_readable[OF ef_kept[OF ef] rd nX])

(* The root of the location of a variable of the callee: a protected cell
   (the cell of a by-value parameter, or a global) with the empty path, or
   the cell of the target of a ref parameter with the target's path. *)
lemma ce_var_root:
  assumes vl: "var_loc stn x = Some loc" and lr: "loc_root fmn loc = (r, ty0, path)"
  shows "(path = [] \<and> (\<exists>v0. val_at (FM_Foot fmn) ms0 (region_ptr r) ty0 v0 \<and> prot_ok fmn stn ms0 ty0 v0 r))
         \<or> (\<exists>a q i. (a, path, q) \<in> W \<and> r = FM_Regions fmn ! a \<and> ty0 = FM_Typing fmn ! a
               \<and> i < length (FI_TmArgs info) \<and> x = CF_Args cf ! i \<and> fst (snd (FI_TmArgs info ! i)) = Ref
               \<and> avals ! i = MV_Ptr q)"
proof (cases loc)
  case (CL_Global g)
  from vl obtain v where gv: "fmlookup (IS_Globals stn) g = Some v"
    unfolding CL_Global var_loc_def by (auto split: option.splits prod.splits)
  from fr_globals[OF frn] gv obtain gty where gt: "fmlookup (TE_GlobalVars genv) g = Some gty"
    unfolding globals_rep_def by blast
  from lr have e: "r = FM_GRegion fmn g" "ty0 = gty" "path = []" unfolding CL_Global by (simp_all add: gt)
  have va: "val_at (FM_Foot fmn) ms0 (region_ptr r) ty0 v" unfolding e by (rule frame_rel_global[OF frn gv gt])
  have pk: "prot_ok fmn stn ms0 ty0 v r" unfolding e by (rule ce_share_global[OF gv gt])
  show ?thesis using e(3) va pk by blast
next
  case (CL_Cell c pth)
  have cn: "c < length (IS_Store stn)"
    by (rule var_loc_cell_bound[OF fr_matches[OF frn] vl[unfolded CL_Cell]])
  show ?thesis
  proof (cases "c < length (IS_Store st)")
    case False
    then have c0: "length (IS_Store (cleared st info tys)) \<le> c" by simp
    note al = pcellsD(1)[OF pcs c0 cn]
    have pth: "pth = []"
    proof (cases "fmlookup (IS_Locals stn) x")
      case (Some a)
      with vl show ?thesis unfolding CL_Cell var_loc_def by simp
    next
      case None
      with vl have rf: "fmlookup (IS_Refs stn) x = Some (c, pth)"
        unfolding CL_Cell var_loc_def by (auto split: option.splits prod.splits)
      from pg_refs[OF pinv rf] obtain i where i: "i < length (FI_TmArgs info)"
        and r: "fst (snd (ifargs ! i)) = Ref" and rk: "rrs ! i = Inr (c, pth)" by blast
      have r': "fst (snd (FI_TmArgs info ! i)) = Ref" using ifv i r by simp
      from refs[rule_format, OF i r'] rk have "c < length (IS_Store st)" by auto
      with False show ?thesis by simp
    qed
    from lr have e: "r = FM_Regions fmn ! c" "ty0 = FM_Typing fmn ! c" "path = []"
      unfolding CL_Cell pth by (simp_all add: cell_loc_def al)
    have va: "val_at (FM_Foot fmn) ms0 (region_ptr r) ty0 (IS_Store stn ! c)"
      unfolding e by (rule frame_rel_cell[OF frn cn al])
    have pk: "prot_ok fmn stn ms0 ty0 (IS_Store stn ! c) r"
      unfolding e by (rule ce_share_new[OF _ cn]) (use False in simp)
    show ?thesis using e(3) va pk by blast
  next
    case True
    have rf: "fmlookup (IS_Refs stn) x = Some (c, pth)"
    proof (cases "fmlookup (IS_Locals stn) x")
      case (Some a)
      with vl have "a = c" unfolding CL_Cell var_loc_def by simp
      with pg_locals[OF pinv Some] True show ?thesis by simp
    next
      case None
      with vl show ?thesis unfolding CL_Cell var_loc_def by (auto split: option.splits prod.splits)
    qed
    from pg_refs[OF pinv rf] obtain i where i: "i < length (FI_TmArgs info)" and xi: "fst (ifargs ! i) = x"
      and r: "fst (snd (ifargs ! i)) = Ref" and rk: "rrs ! i = Inr (c, pth)" by blast
    have r': "fst (snd (FI_TmArgs info ! i)) = Ref" using ifv i r by simp
    from refs[rule_format, OF i r'] rk obtain qi where avi: "avals ! i = MV_Ptr qi" by auto
    have tw: "(c, pth, qi) \<in> W" unfolding W using i r' rk avi by blast
    note Tg = ce_target[OF tw]
    have alc: "FM_Alias fmn c = None" unfolding ce_old(4)[OF True] by (rule Tg(4))
    from lr have e: "r = FM_Regions fmn ! c" "ty0 = FM_Typing fmn ! c" "path = pth"
      unfolding CL_Cell by (simp_all add: cell_loc_def alc)
    have xa: "x = CF_Args cf ! i" using ifn i ifl xi by (metis nth_map)
    show ?thesis using tw e i xa r' avi by blast
  qed
qed

(* The base of the walk to an argument that resolves into a mutable cell, in
   a state that the callee's frame clause allows: the pointer q0 of the base
   is still a place of the base's path, and it is anchored at the base's
   type. For a base that is a pointer variable of the caller this is the
   caller's invariant (its variables in such a state: ce_caller_aux; the
   root of a lazy reference's tree has the same path in every state:
   ll_at_base); a base that is a buffer or a scalar is the cell itself,
   whose block no target reaches. *)
lemma ce_base_kept:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
    and lk: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (FM_Regions fm ! a, FM_Typing fm ! a, pb @ pv)"
    and am: "a \<in> FM_Mut fm"
    and wb: "walk_base fm st ms1 (rep_base rep) (FM_Regions fm ! a) (FM_Typing fm ! a) pb q0 tyb vb"
    and nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
  shows "place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) pb q0"
    and "anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') tyb q0"
proof -
  let ?r = "FM_Regions fm ! a" and ?ty0 = "FM_Typing fm ! a"
  let ?ms2 = "ms' \<lparr> MS_Locals := MS_Locals ms1 \<rparr>"
  from walk_baseD(1)[OF wb] obtain a0 where ra: "rep_addr (rep_base rep) = Some a0"
    and ev0: "eval_expr enc ms1 a0 = Some (MV_Ptr q0)" by blast
  note rat = walk_baseD(2)[OF wb] and plb = walk_baseD(3)[OF wb] and tpb = walk_baseD(4)[OF wb]
  have alt: "a < length (IS_Store st)" by (rule ce_mut_lt[OF am])
  have al: "FM_Alias fm a = None" by (rule mut_plain[OF fr_owned[OF fr] am])
  have Fsub: "FM_Foot fm \<subseteq> FM_Foot fmn" unfolding ce_fields(8) using F1 by blast
  \<comment> \<open>the base is the cell\<close>
  have cell: "place_of (FM_Foot fm) genv enc (MS_Mem ms') ?ty0 (region_ptr ?r) pb q0
              \<and> anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') tyb q0" if pb: "pb = []"
  proof -
    from plb pb have q0: "q0 = region_ptr ?r" by simp
    from tpb pb have tb: "tyb = ?ty0" by simp
    have cT: "is_complete_type ?ty0" by (rule mut_complete[OF fr_owned[OF fr] am])
    have va: "val_at (FM_Foot fm) ms1 (region_ptr ?r) ?ty0 (IS_Store st ! a)" by (rule frame_rel_cell[OF fr alt al])
    then obtain bs where pin: "ptr_in (FM_Foot fm) (region_ptr ?r)"
      and rd: "mem_read (MS_Mem ms1) (region_ptr ?r) (gsz genv enc ?ty0) = Some bs" unfolding val_at_def by blast
    have rd0: "mem_read (MS_Mem ms0) (region_ptr ?r) (gsz genv enc ?ty0) = Some bs"
      using mem_read_agree_in[OF ce_agree pin] rd by simp
    have rp: "region_ptr ?r = MP_Addr (fst ?r) (snd ?r)" by (simp add: region_ptr_def)
    have "mem_read (MS_Mem ms') (region_ptr ?r) (gsz genv enc ?ty0) \<noteq> None"
      unfolding rp by (rule ce_live_kept[OF ef ce_cell_live[OF am] rd0[unfolded rp]])
    then have "anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') ?ty0 (region_ptr ?r)"
      by (rule anchored_completeI[OF ptr_in_mono[OF pin Fsub] cT])
    then show ?thesis unfolding pb q0 tb by simp
  qed
  have "place_of (FM_Foot fm) genv enc (MS_Mem ms') ?ty0 (region_ptr ?r) pb q0
        \<and> anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') tyb q0"
  proof (cases "rep_base rep")
    case (VR_Ptr n')
    from ra have a0: "a0 = ME_Var n'" unfolding VR_Ptr by simp
    from rat[unfolded VR_Ptr] obtain q' where vh: "var_holds (FM_Foot fm) ms1 n' CTy_CharPtr (MV_Ptr q')" by auto
    from var_holds_eval(1)[OF vh] ev0 have q': "q' = q0" unfolding a0 by simp
    from ce_caller_aux[OF ef RRb] obtain msE :: "'w MState" where kE: "keeps F1 ms1 msE"
      and ar: "aux_rel cg fm st msE ?ms2" by blast
    note vr = ar_vars[OF ar] and pr = ar_ptrs[OF ar]
    have vhE: "var_holds (FM_Foot fm) msE n' CTy_CharPtr (MV_Ptr q0)"
      by (rule var_holds_keeps[OF vh[unfolded q'] keeps_mono[OF kE F1]])
    from vr[unfolded vars_rel_def, rule_format, OF lk] vl root
    have ra2: "rep_at fm (IS_TyArgs st) ?ms2 rep (?r, ?ty0, pb @ pv)" by auto
    have both: "(\<exists>q. var_holds (FM_Foot fm) ?ms2 n' CTy_CharPtr (MV_Ptr q)
                    \<and> place_of (FM_Foot fm) genv enc (MS_Mem ?ms2) ?ty0 (region_ptr ?r) pb q)
              \<and> (\<exists>q. var_holds (FM_Foot fm) msE n' CTy_CharPtr (MV_Ptr q)
                    \<and> var_holds (FM_Foot fm) ?ms2 n' CTy_CharPtr (MV_Ptr q)
                    \<and> anchored (FM_Foot fm) (MS_Mem msE) (MS_Mem ?ms2) tyb q)"
    proof (cases "\<exists>ll. rep = VR_Lazy ll")
      case True
      then obtain ll where rep: "rep = VR_Lazy ll" by blast
      from VR_Ptr have b: "ll_base ll = VR_Ptr n'" unfolding rep by simp
      from lzt rep have tb: "tyb = ity st (ll_base_ty ll)" and ln: "length pv = ll_steps ll" by simp_all
      from ra2[unfolded rep] have la: "ll_at fm (IS_TyArgs st) ?ms2 ll (?r, ?ty0, pb @ pv)" by simp
      from ll_at_base(2)[OF la] obtain pb' pv' where e: "pb @ pv = pb' @ pv'" and ln': "length pv' = ll_steps ll"
        and rb: "rep_at fm (IS_TyArgs st) ?ms2 (ll_base ll) (?r, ?ty0, pb')" by blast
      from e ln ln' have pbe: "pb' = pb" by simp
      from rb[unfolded b pbe] have A: "\<exists>q. var_holds (FM_Foot fm) ?ms2 n' CTy_CharPtr (MV_Ptr q)
                    \<and> place_of (FM_Foot fm) genv enc (MS_Mem ?ms2) ?ty0 (region_ptr ?r) pb q" by simp
      show ?thesis using A pr_lazy[OF pr lk[unfolded rep] b] unfolding tb by blast
    next
      case False
      then have nlz: "\<forall>ll. rep \<noteq> VR_Lazy ll" by blast
      from VR_Ptr have rep: "rep = VR_Ptr n'" unfolding rep_base_not_lazy[OF nlz] .
      from nl nlz have pv: "pv = []" by blast
      from ra2[unfolded rep pv] have A: "\<exists>q. var_holds (FM_Foot fm) ?ms2 n' CTy_CharPtr (MV_Ptr q)
                    \<and> place_of (FM_Foot fm) genv enc (MS_Mem ?ms2) ?ty0 (region_ptr ?r) pb q" by simp
      show ?thesis using A pr_ptr[OF pr lk[unfolded rep] vl root[unfolded pv append_Nil2] tpb] by blast
    qed
    then obtain qa qb where v2: "var_holds (FM_Foot fm) ?ms2 n' CTy_CharPtr (MV_Ptr qa)"
      and po: "place_of (FM_Foot fm) genv enc (MS_Mem ?ms2) ?ty0 (region_ptr ?r) pb qa"
      and vE: "var_holds (FM_Foot fm) msE n' CTy_CharPtr (MV_Ptr qb)"
      and v2b: "var_holds (FM_Foot fm) ?ms2 n' CTy_CharPtr (MV_Ptr qb)"
      and an: "anchored (FM_Foot fm) (MS_Mem msE) (MS_Mem ?ms2) tyb qb" by blast
    from var_holds_fun[OF vhE vE] have qb: "qb = q0" by simp
    from var_holds_fun[OF v2 v2b] have qa: "qa = q0" using qb by simp
    have agE: "mem_agree (FM_Foot fm) (MS_Mem msE) (MS_Mem ms0)"
      by (rule mem_agree_trans[OF mem_agree_sym[OF mem_agree_mono[OF keeps_agree[OF kE] F1]] ce_agree])
    have "anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') tyb q0"
      using anchored_shift[OF an[unfolded qb] Fsub agE] by simp
    with po[unfolded qa] show ?thesis by simp
  next
    case (VR_Buf n')
    from rat[unfolded VR_Buf] have "pb = []" by auto
    then show ?thesis by (rule cell)
  next
    case (VR_Scalar n' c)
    from rat[unfolded VR_Scalar] have "pb = []" by auto
    then show ?thesis by (rule cell)
  next
    case (VR_Lazy ll)
    with ra show ?thesis by simp
  qed
  then show "place_of (FM_Foot fm) genv enc (MS_Mem ms') ?ty0 (region_ptr ?r) pb q0"
    and "anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') tyb q0" by blast+
qed

(* The descriptor of an allocatable array on the way to a target, from which
   the target's path reads on (an index, or a cast to a fixed type): its
   bytes are apart from every piece of the callee's write set, and neither
   its block nor the block of its data is reached by a target.

   For a target that does not alias the array's location this is
   ce_loc_target_apart (the array's piece is its descriptor, with the data
   block among the blocks it reaches). A target that aliases it is at or
   below it up to casts (it cannot be above: it would alias the target p,
   which the call's check excludes, or it is p itself). The two paths in
   normal form share the array's path without its casts, whose place is one
   (place_path_loc); the casts from there to the array keep the place
   (alloc_casts_same); and the walk from there to the target reads the
   descriptor, so the target's piece is in blocks that the array reaches
   (below_desc), which the array's own block is not (gnodeD(5)), and does
   not reach the data block (below_desc_data). *)
lemma ce_desc_apart:
  assumes tw: "(a, p, q) \<in> W" and pe: "p = p1 @ s # r" and rs: "reads_on (s # r)"
    and lp1: "lv_place (FM_Foot fmn) fmn ms0 a p1 q1"
    and tp1: "type_at_path genv (FM_Typing fmn ! a) p1 = Some (CoreTy_Array ety dims)"
    and nf: "\<not> dims_all_fixed dims" and cT: "is_complete_type (CoreTy_Array ety dims)"
    and rd1: "mem_read (MS_Mem ms0) q1 (gsz genv enc (CoreTy_Array ety dims)) = Some bs"
  shows "\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (q1, gsz genv enc (CoreTy_Array ety dims)) rg"
    and "\<not> ptr_in (frame_X fmn stn ms0) q1"
    and "\<And>blk off. desc_ptr enc bs = Some (MP_Addr blk off) \<Longrightarrow> blk \<notin> frame_X fmn stn ms0"
proof -
  let ?TN = "CoreTy_Array ety dims"
  let ?T = "FM_Typing fmn ! a" and ?r = "FM_Regions fmn ! a" and ?v0 = "IS_Store stn ! a"
  let ?rp = "region_ptr ?r" and ?M = "MS_Mem ms0" and ?G = "FM_Foot fmn"
  note Tg = ce_target[OF tw]
  note alt = Tg(2) and am = Tg(3)
  have amn: "a \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule am)
  have aln: "FM_Alias fmn a = None" by (rule mut_plain[OF fr_owned[OF frn] amn])
  from Tg(1) obtain i where gvi: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)" by blast
  have gvp: "get_value_at_path ?v0 p = Inr (vs ! i)" unfolding ce_old(1)[OF alt] by (rule gvi)
  from get_value_at_path_appendD[OF gvp[unfolded pe]] obtain v1 where
    gv1: "get_value_at_path ?v0 p1 = Inr v1" by blast
  \<comment> \<open>the array's location and its piece\<close>
  from loc_piece[OF frn amn lp1 tp1 gv1] obtain bsN where ndN: "gnode ?M ?TN q1 v1 bsN"
    and pcN: "piece fmn stn ms0 (WT_Target a p1 q1) = Some (wr_range ?TN q1 bsN, wr_reach ?M ?TN v1 bsN)" by blast
  have bsN: "bsN = bs" using gnodeD(1)[OF ndN] rd1 by simp
  have nem: "\<not> empty_array ?TN" using nf by simp
  have wrN: "wr_range ?TN q1 bsN = (q1, gsz genv enc ?TN)" by (rule wr_range_complete[OF cT nem])
  have reN: "wr_reach ?M ?TN v1 bsN = reach_blocks genv enc ?M ?TN v1 bsN" using cT by (simp add: wr_reach_def)
  have dataN: "blk \<in> reach_blocks genv enc ?M ?TN v1 bsN" if "desc_ptr enc bs = Some (MP_Addr blk off)" for blk off
    by (rule desc_ptr_reach[OF gnodeD(2)[OF ndN] nf that[folded bsN]])
  \<comment> \<open>the cell, and the node of the array's path without its casts\<close>
  from gnode_cell[OF frn amn] obtain bsc where n0: "gnode ?M ?T ?rp ?v0 bsc" by blast
  note rdc = gnodeD(1)[OF n0] and repc = gnodeD(2)[OF n0]
  from lp1 have po1: "place_of ?G genv enc ?M ?T ?rp p1 q1" by (simp add: lv_place_plain[OF aln])
  let ?k = "strip_casts p1"
  from norm_path_split[of p1] obtain cs1 where e1: "norm_path p1 = ?k @ cs1" and c1: "\<forall>s \<in> set cs1. is_cast s"
    by blast
  note P1 = place_of_norm[OF repc rdc po1 gv1, unfolded e1]
  note T1 = type_at_norm_path[OF tp1, unfolded e1]
  note V1 = get_at_norm_path[OF gv1, unfolded e1]
  from place_of_appendD[OF P1] obtain qk tyk where pk: "place_of ?G genv enc ?M ?T ?rp ?k qk"
    and tk: "type_at_path genv ?T ?k = Some tyk" and pcs: "place_of ?G genv enc ?M tyk qk cs1 q1" by blast
  from get_value_at_path_appendD[OF V1] obtain vk where gk: "get_value_at_path ?v0 ?k = Inr vk"
    and gcs: "get_value_at_path vk cs1 = Inr v1" by blast
  have tcs: "type_at_path genv tyk cs1 = Some ?TN" using T1 tk by (simp add: PlaceOf.type_at_path_append)
  have nck: "no_cast ?k" unfolding no_cast_def using strip_casts_no_cast[of _ p1] by (auto simp: is_cast_iff)
  from gnode_walk[OF n0 pk gk] tk obtain bsk where nK: "gnode ?M tyk qk vk bsk" by auto
  \<comment> \<open>the casts keep the place: that node is the array\<close>
  have K: "q1 = qk \<and> gsz genv enc tyk = gsz genv enc ?TN
           \<and> (\<exists>dimsk. tyk = CoreTy_Array ety dimsk \<and> \<not> dims_all_fixed dimsk)"
  proof (cases "cs1 = []")
    case True
    with pcs tcs nf show ?thesis by simp
  next
    case False
    then obtain xs sl where cl: "cs1 = xs @ [sl]" by (metis rev_exhaust)
    from c1 cl obtain dimsL where sl: "sl = LVPath_ArrayCast dimsL" by (auto simp: is_cast_iff)
    from tcs[unfolded cl] obtain tyx where tl: "type_at_path genv tyx [sl] = Some ?TN"
      unfolding PlaceOf.type_at_path_append by (auto split: option.splits)
    from tl[unfolded sl] have wk: "array_dims_well_kinded dims" by (cases tyx) (auto split: if_splits)
    have alN: "allocatable_dims dims" by (rule complete_dims_allocatable[OF wk cT nf])
    from alloc_casts_same[OF gnodeD(1)[OF nK] gnodeD(2)[OF nK] pcs c1 tcs alN gcs]
    show ?thesis using dims_all_fixed_not_allocatable by blast
  qed
  then obtain dimsk where qk: "qk = q1" and gk1: "gsz genv enc tyk = gsz genv enc ?TN"
    and tyk: "tyk = CoreTy_Array ety dimsk" and nfk: "\<not> dims_all_fixed dimsk" by blast
  have bsk: "bsk = bs" using gnodeD(1)[OF nK] rd1 unfolding qk gk1 by simp
  have cT0: "is_complete_type ?T" by (rule mut_complete[OF fr_owned[OF frn] amn])
  have cTk: "is_complete_type tyk"
  proof (cases "?k = []")
    case True
    with tk cT0 show ?thesis by simp
  next
    case False
    have okT: "okty ?T" using cT0 by (simp add: okty_def)
    have "last ?k \<in> set ?k" using False by simp
    then have "\<not> is_cast (last ?k)" by (rule strip_casts_no_cast)
    then show ?thesis by (rule okty_path_last[OF okT tk False])
  qed
  note nKa = nK[unfolded tyk qk bsk]
  note nr = gnodeD(5)[OF nKa cTk[unfolded tyk]]
  \<comment> \<open>each target\<close>
  have each: "ptr_regions_disjoint (q1, gsz genv enc ?TN) rg2 \<and> \<not> ptr_in X2 q1
              \<and> (\<forall>blk off. desc_ptr enc bs = Some (MP_Addr blk off) \<longrightarrow> blk \<notin> X2)"
    if t2: "(a2, p2, q2) \<in> W" and pc2: "piece fmn stn ms0 (WT_Target a2 p2 q2) = Some (rg2, X2)"
    for a2 p2 q2 rg2 X2
  proof (cases "a2 = a \<and> lvalues_alias (a, p1) (a, p2)")
    case False
    have na1: "\<not> lvalues_alias (a, p1) (a, p2)" if "a2 = a" using False that by simp
    note A = ce_loc_target_apart[OF am lp1 pcN t2 pc2 na1]
    have d1: "ptr_regions_disjoint (q1, gsz genv enc ?TN) rg2" using A(1) unfolding wrN .
    have d2: "reach_blocks genv enc ?M ?TN v1 bsN \<inter> X2 = {}" using A(2) unfolding reN .
    have d3: "\<not> ptr_in X2 q1" using A(3) unfolding wrN by simp
    show ?thesis using d1 d2 d3 dataN by blast
  next
    case True
    then have a2: "a2 = a" and al: "lvalues_alias (a, p1) (a, p2)" by simp_all
    note t2' = t2[unfolded a2] and pc2' = pc2[unfolded a2]
    have spe: "strip_casts p = ?k @ strip_casts (s # r)" unfolding pe strip_casts_append ..
    \<comment> \<open>the target is at or below the array\<close>
    have pre: "path_prefix ?k (strip_casts p2)"
    proof (rule ccontr)
      assume np: "\<not> path_prefix ?k (strip_casts p2)"
      with al have pp: "path_prefix (strip_casts p2) ?k" unfolding lvalues_alias_def by simp
      then have "length (take (length (strip_casts p2)) ?k) = length (strip_casts p2)"
        unfolding path_prefix_def by simp
      then have le: "length (strip_casts p2) \<le> length ?k" by simp
      have "path_prefix (strip_casts p2) (strip_casts p)"
        using pp le unfolding spe path_prefix_def by simp
      then have alp: "lvalues_alias (a, p) (a, p2)" unfolding lvalues_alias_def by simp
      show False
      proof (cases "(p, q) = (p2, q2)")
        case True
        then have p2e: "p2 = p" by simp
        have "path_prefix ?k (strip_casts p)" unfolding spe path_prefix_def by simp
        with np show False unfolding p2e by simp
      next
        case False
        from ce_targets_ok[unfolded targets_ok_def ce_fields, THEN conjunct2, rule_format, OF tw t2' False] alp
        show False by simp
      qed
    qed
    then obtain u where sp2: "strip_casts p2 = ?k @ u" unfolding path_prefix_def by (metis append_take_drop_id)
    from pc2' obtain ty2 v2 bs2 where tp2: "type_at_path genv ?T p2 = Some ty2"
      and gv2: "get_value_at_path ?v0 p2 = Inr v2"
      and rdq2: "mem_read ?M q2 (gsz genv enc ty2) = Some bs2"
      and rge2: "rg2 = wr_range ty2 q2 bs2" and Xe2: "X2 = wr_reach ?M ty2 v2 bs2" by (rule piece_targetE)
    from ce_lv_place[OF t2'] have po2: "place_of ?G genv enc ?M ?T ?rp p2 q2" by (simp add: lv_place_plain[OF aln])
    from norm_path_split[of p2] obtain cs2 where e2: "norm_path p2 = ?k @ (u @ cs2)"
      and c2: "\<forall>s \<in> set cs2. is_cast s" unfolding sp2 by auto
    note P2 = place_of_norm[OF repc rdc po2 gv2, unfolded e2]
    note T2 = type_at_norm_path[OF tp2, unfolded e2]
    note V2 = get_at_norm_path[OF gv2, unfolded e2]
    from place_of_appendD[OF P2] obtain qk' tyk' where pk': "place_of ?G genv enc ?M ?T ?rp ?k qk'"
      and tk': "type_at_path genv ?T ?k = Some tyk'" and pw: "place_of ?G genv enc ?M tyk' qk' (u @ cs2) q2" by blast
    have tke: "tyk' = tyk" using tk tk' by simp
    from get_value_at_path_appendD[OF V2] obtain vk' where gk': "get_value_at_path ?v0 ?k = Inr vk'"
      and gw: "get_value_at_path vk' (u @ cs2) = Inr v2" by blast
    have vke: "vk' = vk" using gk gk' by simp
    from place_path_loc[OF rdc repc nck gk pk] obtain tyx bsx lx where
      plx: "path_loc genv enc ?M ?T bsc ?k = Some (tyx, bsx, lx)" and qke: "qk = loc_ptr ?rp lx" by blast
    from place_path_loc[OF rdc repc nck gk pk'] plx have qke': "qk' = qk" unfolding qke by auto
    have pw': "place_of ?G genv enc ?M (CoreTy_Array ety dimsk) q1 (u @ cs2) q2"
      using pw unfolding tke qke' tyk qk .
    have gw': "get_value_at_path vk (u @ cs2) = Inr v2" using gw unfolding vke .
    \<comment> \<open>the walk from the array to the target reads on\<close>
    have ro: "reads_on (u @ cs2)"
    proof (cases "u = []")
      case False
      then obtain x xs where u: "u = x # xs" by (cases u) auto
      have "x \<in> set (strip_casts p2)" unfolding sp2 u by simp
      then have "\<not> is_cast x" by (rule strip_casts_no_cast)
      then show ?thesis unfolding u by (simp add: reads_on_Cons)
    next
      case True
      have same: "(p, q) = (p2, q2)"
      proof (rule ccontr)
        assume ne: "(p, q) \<noteq> (p2, q2)"
        have "path_prefix (strip_casts p2) (strip_casts p)" unfolding sp2 True spe path_prefix_def by simp
        then have "lvalues_alias (a, p) (a, p2)" unfolding lvalues_alias_def by simp
        with ce_targets_ok[unfolded targets_ok_def ce_fields, THEN conjunct2, rule_format, OF tw t2' ne]
        show False by simp
      qed
      then have p2e: "p2 = p" by simp
      have "strip_casts (s # r) = []" using sp2[unfolded True p2e spe] by simp
      then have casts: "\<forall>x \<in> set (s # r). is_cast x"
        by (auto simp: strip_casts_filter filter_empty_conv split: if_splits)
      have "norm_path p2 = (?k @ cs1) @ s # r" unfolding p2e pe norm_path_append_casts[OF casts] e1 ..
      with e2 have "u @ cs2 = cs1 @ s # r" by simp
      moreover have "reads_on (cs1 @ s # r)" using rs unfolding reads_on_def by auto
      ultimately show ?thesis by simp
    qed
    from below_desc[OF nKa nfk pw' gw' ro] obtain ty' bs' where
      tw2: "type_at_path genv (CoreTy_Array ety dimsk) (u @ cs2) = Some ty'"
      and n2: "gnode ?M ty' q2 v2 bs'"
      and Wr: "wr_reach ?M ty' v2 bs' \<subseteq> reach_blocks genv enc ?M (CoreTy_Array ety dimsk) vk bs"
      and Rg: "\<forall>b off. fst (wr_range ty' q2 bs') = MP_Addr b off
                \<longrightarrow> b \<in> reach_blocks genv enc ?M (CoreTy_Array ety dimsk) vk bs" by blast
    have te: "ty' = ty2" using T2 tk tw2 unfolding tyk by (simp add: PlaceOf.type_at_path_append)
    have be: "bs' = bs2" using gnodeD(1)[OF n2] rdq2 unfolding te by simp
    have G2: "\<not> ptr_in X2 q1" unfolding Xe2 using Wr[unfolded te be] nr by (cases q1) auto
    have G1: "ptr_regions_disjoint (q1, gsz genv enc ?TN) rg2"
    proof (cases "fst rg2")
      case MP_Null
      then show ?thesis unfolding ptr_regions_disjoint_def by (simp split: MPtr.splits)
    next
      case A: (MP_Addr b2 o2)
      from Rg[unfolded te be, rule_format, OF A[unfolded rge2]]
      have b2: "b2 \<in> reach_blocks genv enc ?M (CoreTy_Array ety dimsk) vk bs" .
      show ?thesis
      proof (cases q1)
        case MP_Null
        then show ?thesis unfolding ptr_regions_disjoint_def by simp
      next
        case Q: (MP_Addr b off)
        from nr[OF Q] b2 have "b \<noteq> b2" by blast
        then show ?thesis unfolding ptr_regions_disjoint_def Q using A by simp
      qed
    qed
    have G3: "blk \<notin> X2" if dpb: "desc_ptr enc bs = Some (MP_Addr blk off)" for blk off
    proof -
      from below_desc_data[OF nKa nfk pw' gw' ro dpb] obtain ty'' bs'' where
        t'': "type_at_path genv (CoreTy_Array ety dimsk) (u @ cs2) = Some ty''"
        and n2': "gnode ?M ty'' q2 v2 bs''" and nb: "blk \<notin> wr_reach ?M ty'' v2 bs''" by blast
      have e'': "ty'' = ty2" using t'' tw2 te by simp
      have "bs'' = bs2" using gnodeD(1)[OF n2'] rdq2 unfolding e'' by simp
      with nb show ?thesis unfolding Xe2 e'' by simp
    qed
    show ?thesis using G1 G2 G3 by blast
  qed
  \<comment> \<open>so, for the whole write set\<close>
  show "\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (q1, gsz genv enc ?TN) rg"
  proof
    fix rg assume "rg \<in> frame_R fmn stn ms0"
    then obtain t X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)" by (rule frame_R_E)
    from t obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and t2: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
    from each[OF t2 pc[unfolded te]] show "ptr_regions_disjoint (q1, gsz genv enc ?TN) rg" by blast
  qed
  show "\<not> ptr_in (frame_X fmn stn ms0) q1"
  proof
    assume "ptr_in (frame_X fmn stn ms0) q1"
    then obtain b off where qe: "q1 = MP_Addr b off" and bX: "b \<in> frame_X fmn stn ms0" by (rule ptr_in_AddrE)
    from bX obtain t rg X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
      and bin: "b \<in> X" by (rule frame_X_E)
    from t obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and t2: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
    from each[OF t2 pc[unfolded te]] bin show False unfolding qe by simp
  qed
  show "blk \<notin> frame_X fmn stn ms0" if dpb: "desc_ptr enc bs = Some (MP_Addr blk off)" for blk off
  proof
    assume "blk \<in> frame_X fmn stn ms0"
    then obtain t rg X where t: "t \<in> wr_tags fmn stn" and pc: "piece fmn stn ms0 t = Some (rg, X)"
      and bin: "blk \<in> X" by (rule frame_X_E)
    from t obtain a2 p2 q2 where te: "t = WT_Target a2 p2 q2" and t2: "(a2, p2, q2) \<in> W" by (rule ce_tagE)
    from each[OF t2 pc[unfolded te]] dpb bin show False by blast
  qed
qed

(* So a state that the callee's frame clause allows has kept it. *)
lemma ce_desc_kept:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
    and tw: "(a, p, q) \<in> W" and pe: "p = p1 @ s # r" and rs: "reads_on (s # r)"
    and lp1: "lv_place (FM_Foot fmn) fmn ms0 a p1 q1"
    and tp1: "type_at_path genv (FM_Typing fmn ! a) p1 = Some (CoreTy_Array ety dims)"
    and nf: "\<not> dims_all_fixed dims" and cT: "is_complete_type (CoreTy_Array ety dims)"
    and nd: "gnode (MS_Mem ms0) (CoreTy_Array ety dims) q1 v1 bs1" and pin: "ptr_in F1 q1"
  shows "desc_kept (MS_Mem ms0) (MS_Mem ms') (CoreTy_Array ety dims) q1"
proof -
  note rd1 = gnodeD(1)[OF nd]
  note A = ce_desc_apart[OF tw pe rs lp1 tp1 nf cT rd1]
  from pin obtain b off where q1: "q1 = MP_Addr b off" and bF: "b \<in> F1" by (rule ptr_in_AddrE)
  have nb: "\<forall>r. R = Some r \<longrightarrow> fst r \<noteq> b" using ce_buf_live(2)[OF ef] bF by blast
  have nX: "b \<notin> frame_X fmn stn ms0" using A(2) unfolding q1 by simp
  have rd': "mem_read (MS_Mem ms') q1 (gsz genv enc (CoreTy_Array ety dims)) = Some bs1"
    unfolding q1 by (rule ce_range_kept[OF ef RRb A(1)[unfolded q1] nX nb rd1[unfolded q1]])
  show ?thesis
  proof (rule desc_keptI[OF rd1 rd'])
    fix pd sizes assume dp: "desc_ptr enc bs1 = Some pd" and pn: "pd \<noteq> MP_Null"
      and ds: "desc_sizes enc (length dims) bs1 = Some sizes"
    from gnode_desc_data[OF nd nf dp pn ds] obtain data where
      rdd: "mem_read (MS_Mem ms0) pd (gsz genv enc ety * sizes_count sizes) = Some data" by blast
    from pn obtain blk off' where pd: "pd = MP_Addr blk off'" by (cases pd) simp_all
    have "blk \<notin> frame_X fmn stn ms0" by (rule A(3)[OF dp[unfolded pd]])
    from ce_live_kept[OF ef this rdd[unfolded pd]]
    show "mem_read (MS_Mem ms') pd (gsz genv enc ety * sizes_count sizes) \<noteq> None" unfolding pd .
  qed
qed

(* The walk to a target, in a state that the callee's frame clause allows:
   the base by ce_base_kept, the rest by walk_kept (SimCallWalk.thy): the
   views that the arguments' statements made are in blocks that nothing
   writes, and the descriptor of an allocatable array on the way is kept
   (ce_desc_kept). The target's own place is anchored at its type: readable
   at a complete type; at a view type its descriptor is apart from the write
   set (ce_arg_view_apart) and its data, which is the target's own range, is
   in no block that a target reaches. *)
lemma ce_tgt_kept:
  fixes ms' :: "'w MState"
  assumes ef: "ext_frame (frame_R fmn stn ms0 \<union> RR) (frame_X fmn stn ms0) ms0 ms'"
    and RRb: "\<forall>p n b off. (p, n) \<in> RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
    and tw: "(a, p, q) \<in> W"
  shows "place_of (FM_Foot fmn) genv enc (MS_Mem ms') (FM_Typing fmn ! a) (region_ptr (FM_Regions fmn ! a)) p q"
    and "\<exists>ty. type_at_path genv (FM_Typing fmn ! a) p = Some ty
              \<and> anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') ty q"
proof -
  let ?n = "length (FI_TmArgs info)"
  let ?G = "FM_Foot fm \<union> T"
  note Tg = ce_target[OF tw]
  note alt = Tg(2) and am = Tg(3) and al = Tg(4)
  from Tg(1) obtain i where i: "i < ?n" and r': "fst (snd (FI_TmArgs info ! i)) = Ref"
    and avi: "avals ! i = MV_Ptr q" and lv: "interp_lvalue d k True st (args ! i) = Inr (a, p)"
    and gvi: "get_value_at_path (IS_Store st ! a) p = Inr (vs ! i)" by blast
  let ?tyi = "ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
  have ia: "i < length args" using i alen by simp
  have bpi: "param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))"
    unfolding r' by (simp add: param_by_ptr_def)
  have amn: "a \<in> FM_Mut fmn" unfolding ce_fields(1) by (rule am)
  have aln: "FM_Alias fmn a = None" unfolding ce_old(4)[OF alt] by (rule al)
  have Fsub: "FM_Foot fm \<subseteq> FM_Foot fmn" unfolding ce_fields(8) using F1 by blast
  have FT: "?G \<subseteq> F1" using F1 TF1 by blast
  have GF: "?G \<subseteq> FM_Foot fmn" unfolding ce_fields(8) using FT by blast
  \<comment> \<open>the walk to the argument\<close>
  from interp_lvalue_base[OF lv] obtain y where base: "lvalue_base_name (args ! i) = Some y" by blast
  from walks[rule_format, OF i bpi] obtain e where eve: "eval_expr enc ms1 e = Some (avals ! i)"
    and aw: "arg_walk cg k T fm st ms1 (args ! i) e ?tyi (vs ! i)" by blast
  from aw base obtain q' rep loc rr ty0 v0 pb pv rest q0 tyb vb where
    ev: "eval_expr enc ms1 e = Some (MV_Ptr q')" and stb: "stable (FM_Foot fm \<union> T) ms1 e"
    and lky: "fmlookup (CG_Vars cg) y = Some rep" and vl: "var_loc st y = Some loc"
    and root: "loc_root fm loc = (rr, ty0, pb @ pv)"
    and va: "val_at (FM_Foot fm) ms1 (region_ptr rr) ty0 v0" and vt: "value_has_type genv v0 ty0"
    and lval: "loc_value st loc = get_value_at_path v0 (pb @ pv)"
    and gvb: "get_value_at_path v0 pb = Inr vb"
    and wb: "walk_base fm st ms1 (rep_base rep) rr ty0 pb q0 tyb vb"
    and gv: "get_value_at_path vb rest = Inr (vs ! i)" and tpr: "type_at_path genv tyb rest = Some ?tyi"
    and pl: "place_ofT T (FM_Foot fm \<union> T) genv enc (MS_Mem ms1) tyb q0 rest q'"
    and cl: "\<forall>w adr path. interp_lvalue d k w st (args ! i) = Inr (adr, path) \<longrightarrow>
                cell_loc fm adr path = (rr, ty0, pb @ rest)"
    and nl: "(\<forall>ll. rep \<noteq> VR_Lazy ll) \<longrightarrow> pv = []"
    and lzt: "\<forall>ll. rep = VR_Lazy ll \<longrightarrow> tyb = ity st (ll_base_ty ll) \<and> length pv = ll_steps ll"
    by (rule arg_walkE)
  have q': "q' = q" using eve ev avi by simp
  from cl[rule_format, OF lv] have rr: "rr = FM_Regions fm ! a" and ty0: "ty0 = FM_Typing fm ! a"
    and pe: "p = pb @ rest" by (simp_all add: cell_loc_def al)
  note wb' = wb[unfolded rr ty0]
  note tpb = walk_baseD(4)[OF wb'] and plb = walk_baseD(3)[OF wb']
  have tpi: "type_at_path genv (FM_Typing fm ! a) p = Some ?tyi"
    unfolding pe PlaceOf.type_at_path_append tpb using tpr by simp
  have cT0: "is_complete_type (FM_Typing fm ! a)" by (rule mut_complete[OF fr_owned[OF fr] am])
  have okb: "okty tyb" by (rule okty_path[OF _ tpb]) (simp add: okty_def cT0)
  \<comment> \<open>the base, later\<close>
  note B = ce_base_kept[OF ef RRb lky vl root[unfolded rr ty0] am wb' nl lzt]
  \<comment> \<open>the node of the base\<close>
  from gnode_cell[OF frn amn] obtain bsc where
    n0: "gnode (MS_Mem ms0) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) (IS_Store st ! a) bsc"
    unfolding ce_old(1,2,3)[OF alt] by blast
  have plb0: "place_of (FM_Foot fm) genv enc (MS_Mem ms0) (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) pb q0"
    by (rule place_of_agree[OF ce_agree plb])
  from get_value_at_path_appendD[OF gvi[unfolded pe]] obtain vb' where
    gvb': "get_value_at_path (IS_Store st ! a) pb = Inr vb'"
    and gvr: "get_value_at_path vb' rest = Inr (vs ! i)" by blast
  from gnode_walk[OF n0 plb0 gvb'] tpb obtain bs0 where nb: "gnode (MS_Mem ms0) tyb q0 vb' bs0" by auto
  have pin0: "ptr_in F1 q0" using walk_baseD(5)[OF wb'] F1 unfolding val_at_def by (auto intro: ptr_in_mono)
  have plT: "place_ofT T ?G genv enc (MS_Mem ms0) tyb q0 rest q"
    by (rule place_ofT_agree[OF mem_agree_mono[OF ce_agree1 FT] pl[unfolded q']])
  have agT: "mem_agree T (MS_Mem ms0) (MS_Mem ms')"
    by (rule mem_agree_mono[OF keeps_agree[OF ce_new_keeps[OF ef RRb]]]) simp
  have lpb: "lv_place (FM_Foot fmn) fmn ms0 a pb q0"
    unfolding lv_place_plain[OF aln] ce_old(2,3)[OF alt] by (rule place_of_mono[OF plb0 Fsub])
  have tpbn: "type_at_path genv (FM_Typing fmn ! a) pb = Some tyb" unfolding ce_old(2)[OF alt] by (rule tpb)
  \<comment> \<open>the base can be read, and its descriptor is kept\<close>
  have r0: "mem_read (MS_Mem ms') q0 (gsz genv enc tyb) \<noteq> None"
  proof (cases "is_complete_type tyb")
    case True
    show ?thesis by (rule anchored_completeD(2)[OF B(2) True])
  next
    case False
    with okb have ac: "array_of_complete tyb" unfolding okty_def by blast
    from B(2) False ac obtain elemTy dims bs where "tyb = CoreTy_Array elemTy dims" and "is_complete_type elemTy"
      and "ptr_in (FM_Foot fmn) q0"
      and "mem_read (MS_Mem ms0) q0 (gsz genv enc tyb) = Some bs"
      and rd': "mem_read (MS_Mem ms') q0 (gsz genv enc tyb) = Some bs"
      and "\<forall>pd. desc_ptr enc bs = Some pd \<longrightarrow> pd \<noteq> MP_Null \<longrightarrow>
              ptr_in (FM_Foot fmn) pd \<and> mem_read (MS_Mem ms') pd (snd (wr_range tyb q0 bs)) \<noteq> None"
      by (rule anchored_descE)
    then show ?thesis by simp
  qed
  have d0: "reads_on rest \<longrightarrow> desc_kept (MS_Mem ms0) (MS_Mem ms') tyb q0"
  proof
    assume rs: "reads_on rest"
    show "desc_kept (MS_Mem ms0) (MS_Mem ms') tyb q0"
    proof (cases "\<exists>ety dims. tyb = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims")
      case False
      then show ?thesis by (intro desc_kept_fixed) blast
    next
      case True
      then obtain ety dims where tb: "tyb = CoreTy_Array ety dims" and nf: "\<not> dims_all_fixed dims" by blast
      from rs obtain s r where re: "rest = s # r" by (cases rest) simp_all
      show ?thesis
      proof (cases "is_complete_type tyb")
        case cT: True
        show ?thesis unfolding tb
          by (rule ce_desc_kept[OF ef RRb tw pe[unfolded re] rs[unfolded re] lpb tpbn[unfolded tb] nf cT[unfolded tb]
                    nb[unfolded tb] pin0])
      next
        case nc: False
        with okb have ac: "array_of_complete tyb" unfolding okty_def by blast
        from B(2) nc ac obtain elemTy dims' bs where te: "tyb = CoreTy_Array elemTy dims'" and "is_complete_type elemTy"
          and "ptr_in (FM_Foot fmn) q0"
          and rd0: "mem_read (MS_Mem ms0) q0 (gsz genv enc tyb) = Some bs"
          and rd': "mem_read (MS_Mem ms') q0 (gsz genv enc tyb) = Some bs"
          and dat: "\<forall>pd. desc_ptr enc bs = Some pd \<longrightarrow> pd \<noteq> MP_Null \<longrightarrow>
                  ptr_in (FM_Foot fmn) pd \<and> mem_read (MS_Mem ms') pd (snd (wr_range tyb q0 bs)) \<noteq> None"
          by (rule anchored_descE)
        show ?thesis unfolding tb
        proof (rule desc_keptI[OF rd0[unfolded tb] rd'[unfolded tb]])
          fix pd sizes assume dp: "desc_ptr enc bs = Some pd" and pn: "pd \<noteq> MP_Null"
            and ds: "desc_sizes enc (length dims) bs = Some sizes"
          have wr: "wr_range tyb q0 bs = (pd, gsz genv enc ety * sizes_count sizes)"
            unfolding tb by (rule wr_range_desc[OF nc[unfolded tb] dp ds])
          from dat[rule_format, OF dp pn]
          show "mem_read (MS_Mem ms') pd (gsz genv enc ety * sizes_count sizes) \<noteq> None" unfolding wr by simp
        qed
      qed
    qed
  qed
  \<comment> \<open>the descriptors that the rest of the walk reads\<close>
  have H6: "\<forall>c s r qc tyc. rest = c @ s # r \<longrightarrow> reads_on (s # r) \<longrightarrow> c \<noteq> [] \<longrightarrow> \<not> is_cast (last c)
              \<longrightarrow> place_ofT T ?G genv enc (MS_Mem ms0) tyb q0 c qc \<longrightarrow> type_at_path genv tyb c = Some tyc
              \<longrightarrow> desc_kept (MS_Mem ms0) (MS_Mem ms') tyc qc"
  proof (intro allI impI)
    fix c s r qc tyc
    assume re: "rest = c @ s # r" and rs: "reads_on (s # r)" and cne: "c \<noteq> []" and ncl: "\<not> is_cast (last c)"
      and plc: "place_ofT T ?G genv enc (MS_Mem ms0) tyb q0 c qc" and tpc: "type_at_path genv tyb c = Some tyc"
    show "desc_kept (MS_Mem ms0) (MS_Mem ms') tyc qc"
    proof (cases "\<exists>ety dims. tyc = CoreTy_Array ety dims \<and> \<not> dims_all_fixed dims")
      case False
      then show ?thesis by (intro desc_kept_fixed) blast
    next
      case True
      then obtain ety dims where tc: "tyc = CoreTy_Array ety dims" and nf: "\<not> dims_all_fixed dims" by blast
      have cTc: "is_complete_type tyc" by (rule okty_path_last[OF okb tpc cne ncl])
      from get_value_at_path_appendD[OF gvr[unfolded re]] obtain vc where
        gvc: "get_value_at_path vb' c = Inr vc" by blast
      from gnode_walk[OF nb place_ofT_place_of[OF plc] gvc] tpc obtain bsc' where
        ndc: "gnode (MS_Mem ms0) tyc qc vc bsc'" by auto
      have pinc: "ptr_in F1 qc" using place_ofT_ptr_in[OF plc cne] FT by (auto intro: ptr_in_mono)
      have lpc: "lv_place (FM_Foot fmn) fmn ms0 a (pb @ c) qc"
        unfolding lv_place_plain[OF aln] ce_old(2,3)[OF alt]
        by (rule place_of_append[OF place_of_mono[OF plb0 Fsub] tpb place_of_mono[OF place_ofT_place_of[OF plc] GF]])
      have tp1: "type_at_path genv (FM_Typing fmn ! a) (pb @ c) = Some (CoreTy_Array ety dims)"
        unfolding ce_old(2)[OF alt] PlaceOf.type_at_path_append tpb using tpc tc by simp
      have pe1: "p = (pb @ c) @ s # r" unfolding pe re by simp
      show ?thesis unfolding tc
        by (rule ce_desc_kept[OF ef RRb tw pe1 rs lpc tp1 nf cTc[unfolded tc] ndc[unfolded tc] pinc])
    qed
  qed
  from walk_kept[OF agT nb plT gvr r0 d0 H6]
  have plT': "place_ofT T ?G genv enc (MS_Mem ms') tyb q0 rest q"
    and rdq: "\<exists>ty'. type_at_path genv tyb rest = Some ty' \<and> mem_read (MS_Mem ms') q (gsz genv enc ty') \<noteq> None"
    by blast+
  have rdq': "mem_read (MS_Mem ms') q (gsz genv enc ?tyi) \<noteq> None" using rdq tpr by simp
  show "place_of (FM_Foot fmn) genv enc (MS_Mem ms') (FM_Typing fmn ! a) (region_ptr (FM_Regions fmn ! a)) p q"
    unfolding ce_old(2,3)[OF alt] pe
    by (rule place_of_append[OF place_of_mono[OF B(1) Fsub] tpb place_of_mono[OF place_ofT_place_of[OF plT'] GF]])
  \<comment> \<open>the target's place is anchored\<close>
  have pinq: "ptr_in (FM_Foot fmn) q" unfolding ce_fields(8) using ce_target_ptr[OF tw] by (auto intro: ptr_in_mono)
  have "anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') ?tyi q"
  proof (cases "is_complete_type ?tyi")
    case True
    show ?thesis by (rule anchored_completeI[OF pinq True rdq'])
  next
    case nci: False
    have okt: "okty ?tyi" by (rule okty_path[OF okb tpr])
    with nci obtain ety dims where te: "?tyi = CoreTy_Array ety dims" and ce: "is_complete_type ety"
      unfolding okty_def array_of_complete_def by blast
    from nci[unfolded te] ce have "\<not> list_all (\<lambda>d. d \<noteq> CoreDim_Unknown) dims" by simp
    then have nf: "\<not> dims_all_fixed dims" using dims_fixed_no_unknown by blast
    have na: "\<not> lvalues_alias (a, p) (a2, p2)" if t2: "(a2, p2, q2) \<in> W" and other: "(a2, p2, q2) \<noteq> (a, p, q)"
      for a2 p2 q2
    proof -
      from t2[unfolded W] obtain j where j: "j < ?n" and rj: "fst (snd (FI_TmArgs info ! j)) = Ref"
        and rkj: "rrs ! j = Inr (a2, p2)" and avj: "avals ! j = MV_Ptr q2" by blast
      have rki: "rrs ! i = Inr (a, p)" using rrsdef[rule_format, OF ia] lv by simp
      have ij: "i \<noteq> j" using other rki rkj avi avj by auto
      have ja: "j < length args" using j alen by simp
      have lvj: "interp_lvalue d k True st (args ! j) = Inr (a2, p2)" using rrsdef[rule_format, OF ja] rkj by simp
      show ?thesis
        by (rule nal[rule_format, OF ia ja ij disjI1[OF r'] interp_lvalue_writable_Inr[OF lv]
                       interp_lvalue_writable_Inr[OF lvj]])
    qed
    note V = ce_arg_view_apart[OF i bpi lv am avi nci na]
    from loc_piece[OF frn amn ce_lv_place[OF tw] tpi[folded ce_old(2)[OF alt]] gvi[folded ce_old(1)[OF alt]]]
    obtain bs where nd: "gnode (MS_Mem ms0) ?tyi q (vs ! i) bs"
      and pc: "piece fmn stn ms0 (WT_Target a p q)
               = Some (wr_range ?tyi q bs, wr_reach (MS_Mem ms0) ?tyi (vs ! i) bs)" by blast
    note rd = gnodeD(1)[OF nd]
    from ce_target_ptr[OF tw] obtain b off where qe: "q = MP_Addr b off" and bF: "b \<in> F1" by (rule ptr_in_AddrE)
    have nbq: "\<forall>r. R = Some r \<longrightarrow> fst r \<noteq> b" using ce_buf_live(2)[OF ef] bF by blast
    have nXq: "b \<notin> frame_X fmn stn ms0" using V unfolding qe by simp
    have rd': "mem_read (MS_Mem ms') q (gsz genv enc ?tyi) = Some bs"
      unfolding qe by (rule ce_range_kept[OF ef RRb V[THEN conjunct1, unfolded qe] nXq nbq rd[unfolded qe]])
    have tg: "WT_Target a p q \<in> wr_tags fmn stn" using tw by (simp add: ce_fields(2))
    from ce_pieces[unfolded pieces_ok_def, THEN conjunct1, rule_format, OF tg pc]
    have nXr: "\<not> ptr_in (frame_X fmn stn ms0) (fst (wr_range ?tyi q bs))" by blast
    note L = loc_piece_in_cell(2)[OF frn amn ce_lv_place[OF tw] pc]
    have foot: "fst (FM_Regions fmn ! a) \<in> FM_Foot fmn"
      and footr: "cell_reach genv enc (MS_Mem ms0) (FM_Typing fmn ! a) (IS_Store stn ! a) (FM_Regions fmn ! a)
                  \<subseteq> FM_Foot fmn"
      using fr_foot[OF frn] ce_len alt aln unfolding foot_ok_def by auto
    show ?thesis
    proof (rule anchored_descI[OF pinq nci te ce rd rd'])
      fix pd assume dp: "desc_ptr enc bs = Some pd" and pn: "pd \<noteq> MP_Null"
      from pn obtain blk off' where pd: "pd = MP_Addr blk off'" by (cases pd) simp_all
      from gnode_desc_sizes[OF nd[unfolded te] nf] obtain sizes where
        ds: "desc_sizes enc (length dims) bs = Some sizes" by blast
      have wr: "wr_range ?tyi q bs = (pd, gsz genv enc ety * sizes_count sizes)"
        unfolding te by (rule wr_range_desc[OF nci[unfolded te] dp ds])
      from gnode_desc_data[OF nd[unfolded te] nf dp pn ds] obtain data where
        rdd: "mem_read (MS_Mem ms0) pd (gsz genv enc ety * sizes_count sizes) = Some data" by blast
      have nX: "blk \<notin> frame_X fmn stn ms0" using nXr unfolding wr pd by simp
      have "blk \<in> FM_Foot fmn" using L[rule_format, of blk off'] foot footr unfolding wr pd by auto
      then show "ptr_in (FM_Foot fmn) pd \<and> mem_read (MS_Mem ms') pd (snd (wr_range ?tyi q bs)) \<noteq> None"
        unfolding wr using ce_live_kept[OF ef nX rdd[unfolded pd]] by (simp add: pd)
    qed
  qed
  with tpi show "\<exists>ty. type_at_path genv (FM_Typing fmn ! a) p = Some ty
              \<and> anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') ty q"
    unfolding ce_old(2)[OF alt] by blast
qed

(* The names of the parameters' variables. *)
lemma ce_pname:
  assumes i: "i < length (FI_TmArgs info)"
  shows "CF_Args cf ! i \<in> fst ` set (fun_params cf info)"
proof -
  let ?k = "length (ret_params info) + length (FI_TyArgs info) + i"
  have kl: "?k < length (fun_params cf info)" unfolding fun_params_length[OF len] using i by simp
  have "fst (fun_params cf info ! ?k) = CF_Args cf ! i" unfolding fun_params_arg_nth[OF len i] by simp
  with nth_mem[OF kl] show ?thesis by (metis image_eqI)
qed

lemma ce_sname:
  assumes j: "j < length (FI_TyArgs info)"
  shows "size_param (FI_TyArgs info ! j) \<in> fst ` set (fun_params cf info)"
proof -
  let ?k = "length (ret_params info) + j"
  have kl: "?k < length (fun_params cf info)" unfolding fun_params_length[OF len] using j by simp
  have "fst (fun_params cf info ! ?k) = size_param (FI_TyArgs info ! j)" unfolding fun_params_size_nth[OF len j] by simp
  with nth_mem[OF kl] show ?thesis by (metis image_eqI)
qed

lemma ce_rname:
  assumes rk: "ret_kind (FI_ReturnType info) = RK_Buf"
  shows "ret_param \<in> fst ` set (fun_params cf info)"
proof -
  have kl: "0 < length (fun_params cf info)" unfolding fun_params_length[OF len] using rk by simp
  have "fst (fun_params cf info ! 0) = ret_param" unfolding fun_params_ret0[OF len rk] by simp
  with nth_mem[OF kl] show ?thesis by (metis image_eqI)
qed

(* The stability clause. In every state that the callee's frame clause
   allows: the parameters' variables are in blocks of the frame and hold
   what they held (ce_var_kept); the cell of a by-value parameter and a
   global are protected, so anchored (ce_share, prot_anchored); the walk to a
   target can be taken again and the target's place is anchored
   (ce_tgt_kept). *)
lemma ce_aux: "aux_stable (fun_cg m f cf info) fmn stn ms0"
  unfolding aux_stable_def
proof (intro allI impI)
  fix ms' :: "'w MState"
  let ?cgf = "fun_cg m f cf info"
  let ?RR = "ret_range ?cgf fmn stn"
  assume ef: "ext_frame (frame_R fmn stn ms0 \<union> ?RR) (frame_X fmn stn ms0) ms0 ms'"
  have RRb: "\<forall>p n b off. (p, n) \<in> ?RR \<longrightarrow> p = MP_Addr b off \<longrightarrow> (\<exists>r. R = Some r \<and> b = fst r)"
    unfolding ret_range_def ce_fields(6) by (auto split: option.splits simp: region_ptr_def)
  have RRF: "b \<notin> FM_Foot fmn" if "(pp, nn) \<in> ?RR" and "pp = MP_Addr b off" for pp nn b off
  proof -
    from RRb that obtain r where Rr: "R = Some r" and b: "b = fst r" by blast
    from ce_buf_live(1)[OF ef Rr] ce_buf_live(2)[OF ef Rr] show ?thesis unfolding b ce_fields(8) by auto
  qed
  \<comment> \<open>a pointer variable is a parameter's own\<close>
  have ptrvar: "n = x \<and> x \<in> fst ` set (fun_params cf info)"
    if lk: "fmlookup (CG_Vars ?cgf) x = Some (VR_Ptr n)" for x n
  proof -
    from par_cg_ptr[OF len le_refl lk[folded par_cg_full[OF len]]] obtain i where nx: "n = x"
      and i: "i < length (FI_TmArgs info)" and xi: "x = CF_Args cf ! i" by blast
    show ?thesis using nx ce_pname[OF i] xi by simp
  qed
  \<comment> \<open>the pointer of a ref parameter is its target's\<close>
  have refptr: "qv = q"
    if j: "j < length (FI_TmArgs info)" and rj: "fst (snd (FI_TmArgs info ! j)) = Ref" and avj: "avals ! j = MV_Ptr q"
      and vh: "var_holds F ms0 (CF_Args cf ! j) CTy_CharPtr (MV_Ptr qv)" for j q qv F
  proof -
    have "var_holds (FM_Foot fm0) ms0 (CF_Args cf ! j) CTy_CharPtr (MV_Ptr q)"
      using pvars[rule_format, OF j] unfolding avj rj by (simp add: param_cty_def param_by_ptr_def)
    from var_holds_fun[OF this vh] show ?thesis by simp
  qed
  show "aux_rel ?cgf fmn stn ms0 ms'"
  proof (rule aux_relI)
    show "vars_rel ?cgf fmn stn ms'"
      unfolding vars_rel_def
    proof (intro allI impI)
      fix x rep assume lk: "fmlookup (CG_Vars ?cgf) x = Some rep"
      from fr_vars[OF frn, unfolded vars_rel_def, rule_format, OF lk] obtain loc where
        vl: "var_loc stn x = Some loc" and ra: "rep_at fmn (IS_TyArgs stn) ms0 rep (loc_root fmn loc)"
        and kd: "\<forall>sty. tyenv_lookup_var (CG_TyEnv ?cgf) x = Some sty \<longrightarrow> rep_kind_ok sty rep" by blast
      obtain r ty0 path where lr: "loc_root fmn loc = (r, ty0, path)" by (rule prod_cases3)
      have "rep_at fmn (IS_TyArgs stn) ms' rep (r, ty0, path)"
      proof (cases rep)
        case (VR_Scalar n cty)
        from ra[unfolded lr VR_Scalar] show ?thesis unfolding VR_Scalar using ef_vars[OF ef] unfolding vars_le_def by auto
      next
        case (VR_Buf n)
        from ra[unfolded lr VR_Buf] show ?thesis unfolding VR_Buf using ef_vars[OF ef] unfolding vars_le_def by auto
      next
        case (VR_Lazy ll)
        with lk have False
          using par_cg_not_lazy[of f cf info "length (FI_TmArgs info)" x ll] unfolding par_cg_full[OF len] by simp
        then show ?thesis ..
      next
        case (VR_Ptr n)
        note pv = ptrvar[OF lk[unfolded VR_Ptr]]
        from pv have nx: "n = x" and xp: "x \<in> fst ` set (fun_params cf info)" by blast+
        from ra[unfolded lr VR_Ptr] obtain qv where vh: "var_holds (FM_Foot fmn) ms0 n CTy_CharPtr (MV_Ptr qv)"
          and po: "place_of (FM_Foot fmn) genv enc (MS_Mem ms0) ty0 (region_ptr r) path qv" by auto
        have vh': "var_holds (FM_Foot fmn) ms' n CTy_CharPtr (MV_Ptr qv)"
          unfolding nx by (rule ce_var_kept[OF ef RRb vh[unfolded nx] xp])
        have "place_of (FM_Foot fmn) genv enc (MS_Mem ms') ty0 (region_ptr r) path qv"
          using ce_var_root[OF vl lr]
        proof (elim disjE exE conjE)
          assume "path = []"
          then show ?thesis using po by simp
        next
          fix a q j assume tw: "(a, path, q) \<in> W" and re: "r = FM_Regions fmn ! a" and te: "ty0 = FM_Typing fmn ! a"
            and j: "j < length (FI_TmArgs info)" and xj: "x = CF_Args cf ! j"
            and rj: "fst (snd (FI_TmArgs info ! j)) = Ref" and avj: "avals ! j = MV_Ptr q"
          have "qv = q" by (rule refptr[OF j rj avj vh[unfolded nx xj]])
          then show ?thesis unfolding re te using ce_tgt_kept(1)[OF ef RRb tw] by simp
        qed
        with vh' show ?thesis unfolding VR_Ptr by auto
      qed
      with vl kd show "(\<exists>loc. var_loc stn x = Some loc \<and> rep_at fmn (IS_TyArgs stn) ms' rep (loc_root fmn loc))
            \<and> (\<forall>sty. tyenv_lookup_var (CG_TyEnv ?cgf) x = Some sty \<longrightarrow> rep_kind_ok sty rep)"
        unfolding lr[symmetric] by blast
    qed
    show "sizes_rel ?cgf fmn stn ms'"
      unfolding sizes_rel_def
    proof (intro allI impI)
      fix Tv assume tv: "Tv |\<in>| TE_TypeVars (CG_TyEnv ?cgf)"
      from fr_sizes[OF frn, unfolded sizes_rel_def, rule_format, OF tv]
      have vh: "var_holds (FM_Foot fmn) ms0 (size_param Tv) CTy_U64 (MV_U64 (int (asz stn Tv)))"
        and bd: "asz stn Tv \<le> fun_bound P m (FM_Fun fmn) Tv" by blast+
      have "Tv \<in> set (FI_TyArgs info)"
        using tv unfolding par_cg_full[OF len, symmetric] by (simp add: par_env_tvs fset_of_list_elem)
      then obtain j where j: "j < length (FI_TyArgs info)" and tj: "Tv = FI_TyArgs info ! j"
        by (auto simp: in_set_conv_nth)
      have xp: "size_param Tv \<in> fst ` set (fun_params cf info)" unfolding tj by (rule ce_sname[OF j])
      show "var_holds (FM_Foot fmn) ms' (size_param Tv) CTy_U64 (MV_U64 (int (asz stn Tv)))
            \<and> asz stn Tv \<le> fun_bound P m (FM_Fun fmn) Tv"
        using ce_var_kept[OF ef RRb vh xp] bd by blast
    qed
    show "ptrs_rel ?cgf fmn stn ms0 ms'"
    proof (rule ptrs_relI)
      fix x n loc r ty0 path ty
      assume lk: "fmlookup (CG_Vars ?cgf) x = Some (VR_Ptr n)" and vl: "var_loc stn x = Some loc"
        and lr: "loc_root fmn loc = (r, ty0, path)" and tp: "type_at_path genv ty0 path = Some ty"
      note pv = ptrvar[OF lk]
      from pv have nx: "n = x" and xp: "x \<in> fst ` set (fun_params cf info)" by blast+
      from fr_vars[OF frn] lk vl have "rep_at fmn (IS_TyArgs stn) ms0 (VR_Ptr n) (loc_root fmn loc)"
        unfolding vars_rel_def by fastforce
      then obtain qv where vh: "var_holds (FM_Foot fmn) ms0 n CTy_CharPtr (MV_Ptr qv)"
        and po: "place_of (FM_Foot fmn) genv enc (MS_Mem ms0) ty0 (region_ptr r) path qv"
        unfolding lr by auto
      have vh': "var_holds (FM_Foot fmn) ms' n CTy_CharPtr (MV_Ptr qv)"
        unfolding nx by (rule ce_var_kept[OF ef RRb vh[unfolded nx] xp])
      have "anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') ty qv"
        using ce_var_root[OF vl lr]
      proof (elim disjE exE conjE)
        fix v0 assume p0: "path = []" and va: "val_at (FM_Foot fmn) ms0 (region_ptr r) ty0 v0"
          and pok: "prot_ok fmn stn ms0 ty0 v0 r"
        from po p0 have qe: "qv = region_ptr r" by simp
        from tp p0 have te: "ty = ty0" by simp
        show ?thesis unfolding qe te by (rule prot_anchored[OF pok va ef]) (rule RRF)
      next
        fix a q j assume tw: "(a, path, q) \<in> W" and re: "r = FM_Regions fmn ! a" and te: "ty0 = FM_Typing fmn ! a"
          and j: "j < length (FI_TmArgs info)" and xj: "x = CF_Args cf ! j"
          and rj: "fst (snd (FI_TmArgs info ! j)) = Ref" and avj: "avals ! j = MV_Ptr q"
        have qq: "qv = q" by (rule refptr[OF j rj avj vh[unfolded nx xj]])
        from ce_tgt_kept(2)[OF ef RRb tw] tp[unfolded te] show ?thesis unfolding qq by auto
      qed
      with vh vh' show "\<exists>q. var_holds (FM_Foot fmn) ms0 n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fmn) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') ty q" by blast
    next
      fix x rep aa loc r ty0 path
      assume lk: "fmlookup (CG_Vars ?cgf) x = Some rep" and np: "\<And>n. rep \<noteq> VR_Ptr n"
        and vl: "var_loc stn x = Some loc" and lr: "loc_root fmn loc = (r, ty0, path)"
      show "anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') ty0 (region_ptr r)"
        using ce_var_root[OF vl lr]
      proof (elim disjE exE conjE)
        fix v0 assume va: "val_at (FM_Foot fmn) ms0 (region_ptr r) ty0 v0" and pok: "prot_ok fmn stn ms0 ty0 v0 r"
        show ?thesis by (rule prot_anchored[OF pok va ef]) (rule RRF)
      next
        fix a q j assume j: "j < length (FI_TmArgs info)" and xj: "x = CF_Args cf ! j"
          and rj: "fst (snd (FI_TmArgs info ! j)) = Ref"
        have "fmlookup (CG_Vars ?cgf) x = Some (VR_Ptr x)"
          unfolding par_cg_full[OF len, symmetric] xj using par_cg_lookup[OF len dist j le_refl, of f] rj
          by (simp add: param_rep_def param_by_ptr_def)
        with lk have "rep = VR_Ptr x" by simp
        with np[of x] show ?thesis by simp
      qed
    next
      fix x ll n assume "fmlookup (CG_Vars ?cgf) x = Some (VR_Lazy ll)"
      then have False
        using par_cg_not_lazy[of f cf info "length (FI_TmArgs info)" x ll] unfolding par_cg_full[OF len] by simp
      then show "\<exists>q. var_holds (FM_Foot fmn) ms0 n CTy_CharPtr (MV_Ptr q)
                  \<and> var_holds (FM_Foot fmn) ms' n CTy_CharPtr (MV_Ptr q)
                  \<and> anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') (ity stn (ll_base_ty ll)) q" ..
    qed
    show "\<exists>r. FM_Ret fmn = Some r \<and> var_holds (FM_Foot fmn) ms' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      if rkb: "CG_Ret ?cgf = RK_Buf"
    proof -
      from rkb have rk: "ret_kind (FI_ReturnType info) = RK_Buf" unfolding par_cg_full[OF len, symmetric] by simp
      from pret[rule_format, OF rk] obtain r where Rr: "R = Some r"
        and vh: "var_holds (FM_Foot fm0) ms0 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))" by blast
      show ?thesis unfolding ce_fields(6) using Rr ce_var_kept[OF ef RRb vh ce_rname[OF rk]] by blast
    qed
    show "place_of (FM_Foot fmn) genv enc (MS_Mem ms') (FM_Typing fmn ! a) (region_ptr (FM_Regions fmn ! a)) p q"
      if "(a, p, q) \<in> FM_Wr fmn" for a p q
      by (rule ce_tgt_kept(1)[OF ef RRb that[unfolded ce_fields(2)]])
    show "mem_read (MS_Mem ms') q (gsz genv enc ty) = mem_read (MS_Mem ms0) q (gsz genv enc ty)"
      if t: "(a, p, q) \<in> FM_Wr fmn" and tp: "type_at_path genv (FM_Typing fmn ! a) p = Some ty"
        and nc: "\<not> is_complete_type ty" for a p q ty
    proof -
      from ce_tgt_kept(2)[OF ef RRb t[unfolded ce_fields(2)]] tp
      have an: "anchored (FM_Foot fmn) (MS_Mem ms0) (MS_Mem ms') ty q" by auto
      from ce_targets_ok[unfolded targets_ok_def, THEN conjunct1] t tp nc
      have ac: "array_of_complete ty" unfolding array_of_complete_def by fastforce
      from an nc ac obtain elemTy dims bs where "ty = CoreTy_Array elemTy dims" and "is_complete_type elemTy"
        and "ptr_in (FM_Foot fmn) q"
        and r0: "mem_read (MS_Mem ms0) q (gsz genv enc ty) = Some bs"
        and r1: "mem_read (MS_Mem ms') q (gsz genv enc ty) = Some bs"
        and "\<forall>pd. desc_ptr enc bs = Some pd \<longrightarrow> pd \<noteq> MP_Null \<longrightarrow>
                ptr_in (FM_Foot fmn) pd \<and> mem_read (MS_Mem ms') pd (snd (wr_range ty q bs)) \<noteq> None"
        by (rule anchored_descE)
      then show ?thesis by simp
    qed
  qed
qed

(* The pointer of a ref parameter of a view type: the descriptor of its
   argument (ce_arg_view_apart; the aliasing check keeps the argument apart
   from every other target). *)
lemma ce_apart_ref:
  assumes lk: "fmlookup (CG_Vars (fun_cg m f cf info)) x = Some (VR_Ptr n)"
    and rf: "fmlookup (IS_Refs stn) x = Some (a, p)"
    and tp: "type_at_path genv (FM_Typing fmn ! a) p = Some ty" and nc: "\<not> is_complete_type ty"
    and vh: "var_holds (FM_Foot fmn) ms0 n CTy_CharPtr (MV_Ptr q)"
  shows "(\<forall>rg \<in> frame_R fmn stn ms0. ptr_regions_disjoint (q, gsz genv enc ty) rg)
         \<and> \<not> ptr_in (frame_X fmn stn ms0) q"
proof -
  let ?n = "length (FI_TmArgs info)"
  from pg_refs[OF pinv rf] obtain i where i: "i < ?n" and xi: "fst (ifargs ! i) = x"
    and r: "fst (snd (ifargs ! i)) = Ref" and rk: "rrs ! i = Inr (a, p)" by blast
  let ?tyi = "ity st (apply_subst subst (fst (FI_TmArgs info ! i)))"
  have r': "fst (snd (FI_TmArgs info ! i)) = Ref" using ifv i r by simp
  from refs[rule_format, OF i r'] rk obtain qi where avi: "avals ! i = MV_Ptr qi"
    and alt: "a < length (IS_Store st)"
    and tpi: "type_at_path genv (FM_Typing fm ! a) p = Some ?tyi" by auto
  have tw: "(a, p, qi) \<in> W" unfolding W using i r' rk avi by blast
  note am = ce_target(3)[OF tw]
  have ia: "i < length args" using i alen by simp
  have lv: "interp_lvalue d k True st (args ! i) = Inr (a, p)" using rrsdef[rule_format, OF ia] rk by simp
  \<comment> \<open>the parameter's variable holds the pointer passed\<close>
  have xa: "x = CF_Args cf ! i" using ifn i ifl xi by (metis nth_map)
  have bpi: "param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))"
    unfolding r' by (simp add: param_by_ptr_def)
  have "fmlookup (CG_Vars (fun_cg m f cf info)) x = Some (VR_Ptr x)"
    unfolding par_cg_full[OF len, symmetric] xa using par_cg_lookup[OF len dist i le_refl, of f] bpi
    by (simp add: param_rep_def)
  with lk have nx: "n = x" by simp
  have vhi: "var_holds (FM_Foot fm0) ms0 x CTy_CharPtr (MV_Ptr qi)"
    using pvars[rule_format, OF i] unfolding xa avi r' by (simp add: param_cty_def param_by_ptr_def)
  from var_holds_fun[OF vhi vh[unfolded nx]] have qq: "q = qi" by simp
  have tyeq: "ty = ?tyi" using tp[unfolded ce_old(2)[OF alt]] tpi by simp
  \<comment> \<open>no other target aliases it\<close>
  have na: "\<not> lvalues_alias (a, p) (a2, p2)" if t2: "(a2, p2, q2) \<in> W" and other: "(a2, p2, q2) \<noteq> (a, p, qi)"
    for a2 p2 q2
  proof -
    from t2[unfolded W] obtain j where j: "j < ?n" and rj: "fst (snd (FI_TmArgs info ! j)) = Ref"
      and rkj: "rrs ! j = Inr (a2, p2)" and avj: "avals ! j = MV_Ptr q2" by blast
    have ij: "i \<noteq> j" using other rk rkj avi avj by auto
    have ja: "j < length args" using j alen by simp
    have lvj: "interp_lvalue d k True st (args ! j) = Inr (a2, p2)" using rrsdef[rule_format, OF ja] rkj by simp
    show ?thesis
      by (rule nal[rule_format, OF ia ja ij disjI1[OF r'] interp_lvalue_writable_Inr[OF lv]
                     interp_lvalue_writable_Inr[OF lvj]])
  qed
  show ?thesis unfolding qq tyeq by (rule ce_arg_view_apart[OF i bpi lv am avi nc[unfolded tyeq] na])
qed

(* The pointers of the parameters' variables (clause 8). A by-value
   aggregate parameter holds the region of its const cell, which is
   protected (ce_share); a ref parameter is at a location that can be
   written, and owes something only at a view type (ce_apart_ref). There is
   no lazy variable. *)
lemma ce_apart: "ptrs_apart (fun_cg m f cf info) fmn stn ms0"
proof (rule ptrs_apartI)
  fix x n loc r ty0 path ty q
  assume lk: "fmlookup (CG_Vars (fun_cg m f cf info)) x = Some (VR_Ptr n)" and vl: "var_loc stn x = Some loc"
    and lr: "loc_root fmn loc = (r, ty0, path)" and tp: "type_at_path genv ty0 path = Some ty"
    and vh: "var_holds (FM_Foot fmn) ms0 n CTy_CharPtr (MV_Ptr q)"
  let ?R = "frame_R fmn stn ms0" and ?X = "frame_X fmn stn ms0"
  from fr_vars[OF frn] lk vl have "rep_at fmn (IS_TyArgs stn) ms0 (VR_Ptr n) (loc_root fmn loc)"
    unfolding vars_rel_def by fastforce
  then obtain q' where vh': "var_holds (FM_Foot fmn) ms0 n CTy_CharPtr (MV_Ptr q')"
    and po: "place_of (FM_Foot fmn) genv enc (MS_Mem ms0) ty0 (region_ptr r) path q'"
    unfolding lr by auto
  from var_holds_fun[OF vh' vh] have qq: "q = q'" by simp
  \<comment> \<open>a variable that holds the region of a protected cell\<close>
  have prot: "ptr_apart (FM_Foot fmn) ?R ?X ms0 (ro_loc fmn loc) ty q"
    if p0: "path = []" and va: "val_at (FM_Foot fmn) ms0 (region_ptr r) ty0 v0"
      and pok: "prot_ok fmn stn ms0 ty0 v0 r" for v0
  proof -
    from po p0 have q': "q' = region_ptr r" by simp
    from tp p0 have te: "ty = ty0" by simp
    obtain b off where r: "r = (b, off)" by (cases r)
    have rp: "region_ptr r = MP_Addr b off" unfolding r region_ptr_def by simp
    from va obtain bs where rd: "mem_read (MS_Mem ms0) (region_ptr r) (gsz genv enc ty0) = Some bs"
      and rep: "rep_val genv enc hmap (MS_Mem ms0) ty0 v0 bs" unfolding val_at_def by blast
    have pa: "prot_at ?R ?X (MS_Mem ms0) ty0 v0 (MP_Addr b off)"
      by (rule prot_in_at[OF pok[unfolded prot_ok_in r] rd[unfolded rp] rep rep])
    show ?thesis unfolding qq q' te rp by (rule prot_at_apart[OF va[unfolded rp] pa])
  qed
  show "ptr_apart (FM_Foot fmn) ?R ?X ms0 (ro_loc fmn loc) ty q"
  proof (cases loc)
    case (CL_Global g)
    from vl obtain v where gv: "fmlookup (IS_Globals stn) g = Some v"
      unfolding CL_Global var_loc_def by (auto split: option.splits prod.splits)
    from fr_globals[OF frn] gv obtain gty where gt: "fmlookup (TE_GlobalVars genv) g = Some gty"
      unfolding globals_rep_def by blast
    from lr have e: "r = FM_GRegion fmn g" "ty0 = gty" "path = []" unfolding CL_Global by (simp_all add: gt)
    have va: "val_at (FM_Foot fmn) ms0 (region_ptr r) ty0 v" unfolding e by (rule frame_rel_global[OF frn gv gt])
    have pk: "prot_ok fmn stn ms0 ty0 v r" unfolding e by (rule ce_share_global[OF gv gt])
    show ?thesis by (rule prot[OF e(3) va pk])
  next
    case (CL_Cell c pth)
    have cn: "c < length (IS_Store stn)"
      by (rule var_loc_cell_bound[OF fr_matches[OF frn] vl[unfolded CL_Cell]])
    show ?thesis
    proof (cases "c < length (IS_Store st)")
      case False
      then have c0: "length (IS_Store (cleared st info tys)) \<le> c" by simp
      note al = pcellsD(1)[OF pcs c0 cn]
      have pth: "pth = []"
      proof (cases "fmlookup (IS_Locals stn) x")
        case (Some a)
        with vl show ?thesis unfolding CL_Cell var_loc_def by simp
      next
        case None
        with vl have rf: "fmlookup (IS_Refs stn) x = Some (c, pth)"
          unfolding CL_Cell var_loc_def by (auto split: option.splits prod.splits)
        from pg_refs[OF pinv rf] obtain i where i: "i < length (FI_TmArgs info)"
          and r: "fst (snd (ifargs ! i)) = Ref" and rk: "rrs ! i = Inr (c, pth)" by blast
        have r': "fst (snd (FI_TmArgs info ! i)) = Ref" using ifv i r by simp
        from refs[rule_format, OF i r'] rk have "c < length (IS_Store st)" by auto
        with False show ?thesis by simp
      qed
      from lr have e: "r = FM_Regions fmn ! c" "ty0 = FM_Typing fmn ! c" "path = []"
        unfolding CL_Cell pth by (simp_all add: cell_loc_def al)
      have va: "val_at (FM_Foot fmn) ms0 (region_ptr r) ty0 (IS_Store stn ! c)"
        unfolding e by (rule frame_rel_cell[OF frn cn al])
      have pk: "prot_ok fmn stn ms0 ty0 (IS_Store stn ! c) r"
        unfolding e by (rule ce_share_new[OF _ cn]) (use False in simp)
      show ?thesis by (rule prot[OF e(3) va pk])
    next
      case True
      have rf: "fmlookup (IS_Refs stn) x = Some (c, pth)"
      proof (cases "fmlookup (IS_Locals stn) x")
        case (Some a)
        with vl have "a = c" unfolding CL_Cell var_loc_def by simp
        with pg_locals[OF pinv Some] True show ?thesis by simp
      next
        case None
        with vl show ?thesis unfolding CL_Cell var_loc_def by (auto split: option.splits prod.splits)
      qed
      from pg_refs[OF pinv rf] obtain i where i: "i < length (FI_TmArgs info)"
        and r: "fst (snd (ifargs ! i)) = Ref" and rk: "rrs ! i = Inr (c, pth)" by blast
      have r': "fst (snd (FI_TmArgs info ! i)) = Ref" using ifv i r by simp
      from refs[rule_format, OF i r'] rk obtain qi where avi: "avals ! i = MV_Ptr qi" by auto
      have tw: "(c, pth, qi) \<in> W" unfolding W using i r' rk avi by blast
      note T = ce_target[OF tw]
      have nro: "ro_loc fmn loc = False" unfolding CL_Cell using T(3) by (simp add: ce_fields(1))
      have alc: "FM_Alias fmn c = None" unfolding ce_old(4)[OF True] by (rule T(4))
      from lr have e: "ty0 = FM_Typing fmn ! c" "path = pth" unfolding CL_Cell by (simp_all add: cell_loc_def alc)
      show ?thesis
        unfolding nro ptr_apart_def using ce_apart_ref[OF lk rf tp[unfolded e] _ vh] by blast
    qed
  qed
next
  fix x ll n loc q
  assume "fmlookup (CG_Vars (fun_cg m f cf info)) x = Some (VR_Lazy ll)"
  then have False
    using par_cg_not_lazy[of f cf info "length (FI_TmArgs info)" x ll] unfolding par_cg_full[OF len] by simp
  then show "ptr_apart (FM_Foot fmn) (frame_R fmn stn ms0) (frame_X fmn stn ms0) ms0 (ro_loc fmn loc)
               (ity stn (ll_base_ty ll)) q" ..
qed

lemma ce_stmt_inv: "stmt_inv (fun_cg m f cf info) fmn stn ms0"
  unfolding stmt_inv_def
  using ce_env_wr ce_targets_ok ce_pieces ce_share ce_aux ce_ret_buf ce_stack ce_keep ce_len ce_next ce_apart
  by (simp add: ce_fields)

end


context codegen_sim
begin

section \<open>Entering\<close>

(* The relation, the statement invariant and names_ok for the states that
   the body of the callee starts in. The frame map of the callee is the
   caller's with the callee's bases, the return region R, the targets W (one
   per ref parameter: the location that the argument resolved to and the
   pointer passed) and the kept paths K (the caller's, and the caller's
   targets), and one const cell per by-value parameter (parg_inv). The last
   four conjuncts are the hypotheses of the locale call_entry that the
   caller of this lemma does not have yet. *)
lemma call_enter:
  fixes st stn :: "'w InterpState" and ms1 ms0 :: "'w MState"
  assumes fr: "frame_rel cg fm st ms1" and si: "stmt_inv cg fm st ms1"
    and info: "fmlookup (TE_Functions genv) f = Some info"
    and len: "length (CF_Args cf) = length (FI_TmArgs info)" and dist: "distinct (CF_Args cf)"
    and chk: "check_fun_names (fset_of_list (module_fun_names m)) f cf info \<lparr> CS_Counter = 0, CS_Used = fun_used \<rparr>
              = Inr (u, st1)"
    and tylen: "length tys = length (FI_TyArgs info)"
    and tywk: "list_all (is_well_kinded (CG_TyEnv cg)) tys"
    and tycp: "list_all is_complete_type tys"
    and tyrt: "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and cok: "callok st (f, tys)"
    and F1: "FM_Foot fm \<subseteq> F1" and F1b: "F1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
    and bp: "bind_params enc (ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>) (fun_params cf info)
               (rvals @ svals @ avals) = Some ms0"
    and lr: "length rvals = length (ret_params info)" and ls: "length svals = length tys"
    and la: "length avals = length (FI_TmArgs info)"
    and sv: "\<forall>i < length tys. svals ! i = MV_U64 (int (gsz genv enc (ity st (tys ! i))))"
    and subst: "subst = fmap_of_list (zip (FI_TyArgs info) tys)"
    and rbuf: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>b. rvals = [MV_Ptr (MP_Addr b 0)] \<and> R = Some (b, 0) \<and> b < MM_Next (MS_Mem ms1) \<and> b \<notin> F1
                      \<and> ptr_range_ok (MS_Mem ms1) (MP_Addr b 0)
                           (gsz genv enc (ity st (apply_subst subst (FI_ReturnType info)))))"
    and rnone: "ret_kind (FI_ReturnType info) \<noteq> RK_Buf \<longrightarrow> R = None"
    and rbne: "\<forall>r' r. FM_Ret fm = Some r' \<longrightarrow> R = Some r \<longrightarrow> fst r' \<noteq> fst r"
    and lvs: "length vs = length (FI_TmArgs info)" and alen: "length args = length (FI_TmArgs info)"
    and args: "\<forall>i < length (FI_TmArgs info). \<exists>e.
                 value_has_type genv (vs ! i) (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                 \<and> arg_ok F1 st ms1 (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) e
                      (apply_subst subst (fst (FI_TmArgs info ! i))) (vs ! i)
                 \<and> eval_expr enc ms1 e = Some (avals ! i)"
    and refs: "\<forall>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow>
                 (\<exists>adr path q. rrs ! i = Inr (adr, path) \<and> avals ! i = MV_Ptr q
                    \<and> adr < length (IS_Store st)
                    \<and> type_at_path genv (FM_Typing fm ! adr) path
                        = Some (ity st (apply_subst subst (fst (FI_TmArgs info ! i))))
                    \<and> lv_place F1 fm ms1 adr path q)"
    and rrsdef: "\<forall>i < length args. rrs ! i = interp_lvalue d k True st (args ! i)"
    and evs: "\<forall>i < length args. interp_term d k st (args ! i) = Inr (vs ! i)"
    and nal: "\<forall>i j l1 l2. i < length args \<longrightarrow> j < length args \<longrightarrow> i \<noteq> j \<longrightarrow>
                  (fst (snd (FI_TmArgs info ! i)) = Ref \<or> fst (snd (FI_TmArgs info ! j)) = Ref) \<longrightarrow>
                  interp_lvalue d k False st (args ! i) = Inr l1 \<longrightarrow>
                  interp_lvalue d k False st (args ! j) = Inr l2 \<longrightarrow> \<not> lvalues_alias l1 l2"
    and apart: "\<forall>i < length (FI_TmArgs info). arg_apart k F1 fm st ms1 (fst (FI_TmArgs info ! i))
                  (fst (snd (FI_TmArgs info ! i))) (args ! i) (avals ! i)
                  (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i)"
    and Tnew: "T \<inter> FM_Foot fm = {}" and TF1: "T \<subseteq> F1"
    and walks: "\<forall>i < length (FI_TmArgs info).
                  param_by_ptr (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i))) \<longrightarrow>
                  (\<exists>e. eval_expr enc ms1 e = Some (avals ! i)
                     \<and> arg_walk cg k T fm st ms1 (args ! i) e
                           (ity st (apply_subst subst (fst (FI_TmArgs info ! i)))) (vs ! i))"
    and ifn: "map fst ifargs = CF_Args cf" and ifl: "length ifargs = length (FI_TmArgs info)"
    and ifv: "\<forall>i < length (FI_TmArgs info). fst (snd (ifargs ! i)) = fst (snd (FI_TmArgs info ! i))"
    and lrr: "length rrs = length (FI_TmArgs info)"
    and fold: "fold process_one_arg (zip ifargs (zip rrs (map Inr vs))) (Inr (cleared st info tys)) = Inr stn"
    and fm0: "fm0 = fm \<lparr> FM_Fun := f, FM_Foot := F1 \<union> {MM_Next (MS_Mem ms1) ..< MM_Next (MS_Mem ms0)},
                         FM_Base := MM_Next (MS_Mem ms1), FM_StoreBase := length (IS_Store st),
                         FM_Ret := R, FM_Wr := W, FM_Keep := K \<rparr>"
    and W: "W = {(a, p, q). \<exists>i < length (FI_TmArgs info). fst (snd (FI_TmArgs info ! i)) = Ref
                     \<and> rrs ! i = Inr (a, p) \<and> avals ! i = MV_Ptr q}"
    and K: "K = FM_Keep fm \<union> {(a, p). \<exists>q. (a, p, q) \<in> FM_Wr fm}"
  shows "\<exists>fmn. frame_rel (fun_cg m f cf info) fmn stn ms0 \<and> stmt_inv (fun_cg m f cf info) fmn stn ms0
           \<and> names_ok ms0 st1
           \<and> parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn
           \<and> pcells (param_cell st ms0 (FM_Foot fm0) (MM_Next (MS_Mem ms1)) info subst vs avals)
                 (cleared st info tys) ifargs (length (FI_TmArgs info)) fmn stn
           \<and> (\<forall>i < length (FI_TmArgs info). var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i)
                   (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))) (avals ! i))
           \<and> (\<forall>x \<in> fst ` set (fun_params cf info). \<exists>cty b. fmlookup (MS_Locals ms0) x = Some (MVar_Scalar cty b)
                   \<and> MM_Next (MS_Mem ms1) \<le> b \<and> b < MM_Next (MS_Mem ms0))
           \<and> (ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>r. R = Some r \<and> var_holds (FM_Foot fm0) ms0 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))))"
proof -
  from call_enter_rel[OF fr info len dist chk tylen tywk tycp tyrt cok F1 F1b bp lr ls la sv subst lvs args refs
         ifn ifl ifv lrr fold fm0]
  obtain fmn where frn: "frame_rel (fun_cg m f cf info) fmn stn ms0" and nmn: "names_ok ms0 st1"
    and pinv: "parg_inv fm0 (cleared st info tys) ifargs rrs (length (FI_TmArgs info)) fmn stn"
    and pcs: "pcells (param_cell st ms0 (FM_Foot fm0) (MM_Next (MS_Mem ms1)) info subst vs avals)
                 (cleared st info tys) ifargs (length (FI_TmArgs info)) fmn stn"
    and pvars: "\<forall>i < length (FI_TmArgs info). var_holds (FM_Foot fm0) ms0 (CF_Args cf ! i)
                   (param_cty (fst (FI_TmArgs info ! i)) (fst (snd (FI_TmArgs info ! i)))) (avals ! i)"
    by (elim exE conjE)
  note cn = check_fun_names_Inr[OF chk]
  have pnew: "\<forall>x \<in> fst ` set (fun_params cf info). \<exists>cty b. fmlookup (MS_Locals ms0) x = Some (MVar_Scalar cty b)
                   \<and> MM_Next (MS_Mem ms1) \<le> b \<and> b < MM_Next (MS_Mem ms0)"
    using bp_param_new[OF bp cn(4)] by simp
  have pret: "ret_kind (FI_ReturnType info) = RK_Buf \<longrightarrow>
                 (\<exists>r. R = Some r \<and> var_holds (FM_Foot fm0) ms0 ret_param CTy_CharPtr (MV_Ptr (region_ptr r)))"
  proof
    assume rk: "ret_kind (FI_ReturnType info) = RK_Buf"
    from rbuf[rule_format, OF rk] obtain b where rv: "rvals = [MV_Ptr (MP_Addr b 0)]" and Rb: "R = Some (b, 0)" by blast
    have l0: "0 < length (fun_params cf info)" unfolding fun_params_length[OF len] using rk by simp
    have F: "MM_Next (MS_Mem (ms1 \<lparr> MS_Locals := fmempty, MS_Stack := [] \<rparr>)) + 0 \<in> FM_Foot fm0"
      unfolding fm0 using bp_next[OF bp] l0 by simp
    from bp_var_holds[OF bp cn(4) l0 F]
    have "var_holds (FM_Foot fm0) ms0 ret_param CTy_CharPtr (MV_Ptr (MP_Addr b 0))"
      unfolding fun_params_ret0[OF len rk] rv by simp
    then show "\<exists>r. R = Some r \<and> var_holds (FM_Foot fm0) ms0 ret_param CTy_CharPtr (MV_Ptr (region_ptr r))"
      unfolding Rb by (simp add: region_ptr_def)
  qed
  note ce = call_entry.intro[OF codegen_sim_axioms call_entry_axioms.intro[OF fr si info len dist tylen tywk tycp
          tyrt cok F1 F1b bp lr ls la sv subst rbuf rnone rbne lvs alen args refs rrsdef evs nal apart Tnew TF1
          walks ifn ifl ifv lrr fold fm0 W K frn pinv pcs pvars pnew pret]]
  have sin: "stmt_inv (fun_cg m f cf info) fmn stn ms0" by (rule call_entry.ce_stmt_inv[OF ce])
  show ?thesis by (rule exI[of _ fmn]) (intro conjI frn sin nmn pinv pcs pvars pnew pret)
qed

end

end
