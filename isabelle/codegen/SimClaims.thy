theory SimClaims
  imports SimRelBind PlaceRanges
begin

(* ========================================================================== *)
(* The simulation proof: the claims                                           *)
(* (minic/DESIGN.md, section 12.4)                                            *)
(* ========================================================================== *)

(* The simulation theorem is proved by one induction on the fuel of the Core
   interpreter, for its six functions together, in the manner of the match
   compiler's simulation (core_passes/MatchCompilePassSimTerms.thy). This
   theory states the claims of that induction as predicates on the fuel:

     term_sim     lower_term            against interp_term
     terms_sim    cg_mapM lower_term    against interp_term_list
     place_sim    lower_addr            against interp_term   (the place of a value)
     lvalue_sim   lower_addr            against interp_lvalue (the location of an lvalue)
     stmt_sim     lower_stmt            against interp_statement
     stmts_sim    lower_stmts           against interp_statement_list
     call_sim     lower_call            against interp_function_call
     call_stmt_sim  the same, for the call of a call statement

   lower_addr has two readings and so two claims. Each case of the induction
   step is a lemma that takes the claims it needs, at lower fuel, as
   assumptions (SimTerm*.thy for the term cases); one induction on the fuel
   ties the knot at the end (stage 6e).

   Every claim is about a Core run in executable mode (the relation says
   IS_Ghost st = NotGhost) of a term or statement that is typed in NotGhost
   mode in the generator's environment, whose types all fit at the actual
   sizes (term_szok), and whose lowering succeeded. Each concludes that the
   generated statements run, from any MiniC state related to the Core
   state, to a state that the claim describes. The MiniC fuel is hidden in
   runs: it is unrelated to the Core fuel (DESIGN.md section 9, risk 6).

   The term, term-list, place and lvalue claims are proved in stage 6a. The
   statement claims are proved in stage 6b (SimStmt*.thy), for the
   statements without calls. The call claim has two forms: call_sim,
   without ref parameters, is the assumption of the case of a call inside a
   term; call_stmt_sim, with the statement invariant of the caller as a
   premise, is the assumption of the two call statements. Stage 6c proves
   them for a function that has a body. *)

(* What a frame can write is made of pieces: its own mutable cells, and the
   targets of its ref parameters. A piece is named by a tag. *)
datatype WrTag = WT_Cell nat | WT_Target nat "LValuePath list" MPtr

(* A value that reaches no block has a representation that reads no byte
   range (every range is in a block). *)
lemma reach_ranges_empty:
  assumes "reach_blocks env enc mem ty v bs = {}"
  shows "reach_ranges env enc mem ty v bs = {}"
proof (rule ccontr)
  assume "reach_ranges env enc mem ty v bs \<noteq> {}"
  then obtain p n where pn: "(p, n) \<in> reach_ranges env enc mem ty v bs" by auto
  from reach_ranges_Addr[OF pn] obtain b off where p: "p = MP_Addr b off" by blast
  from pn have "b \<in> reach_blocks env enc mem ty v bs" unfolding reach_ranges_blocks p by blast
  with assms show False by simp
qed

(* The representation at the root of the tree of a lazy reference, and the
   static type of that root node. *)
fun ll_base :: "LazyLv \<Rightarrow> VarRep" where
  "ll_base (LL_Base rep _) = rep"
| "ll_base (LL_Field ll _ _) = ll_base ll"
| "ll_base (LL_Payload ll _ _) = ll_base ll"
| "ll_base (LL_Index ll _ _) = ll_base ll"
| "ll_base (LL_Cast ll _) = ll_base ll"

fun ll_base_ty :: "LazyLv \<Rightarrow> CoreType" where
  "ll_base_ty (LL_Base _ sty) = sty"
| "ll_base_ty (LL_Field ll _ _) = ll_base_ty ll"
| "ll_base_ty (LL_Payload ll _ _) = ll_base_ty ll"
| "ll_base_ty (LL_Index ll _ _) = ll_base_ty ll"
| "ll_base_ty (LL_Cast ll _) = ll_base_ty ll"

definition rep_base :: "VarRep \<Rightarrow> VarRep" where
  "rep_base rep = (case rep of VR_Lazy ll \<Rightarrow> ll_base ll | _ \<Rightarrow> rep)"

lemma rep_base_Lazy [simp]: "rep_base (VR_Lazy ll) = ll_base ll"
  by (simp add: rep_base_def)

lemma rep_base_not_lazy: "\<forall>ll. rep \<noteq> VR_Lazy ll \<Longrightarrow> rep_base rep = rep"
  by (cases rep) (simp_all add: rep_base_def)

context codegen_sim
begin

section \<open>Terms\<close>

(* A term does not change the Core state, and its statements write only to
   blocks that they allocate (mext): so the relation holds again after them
   (frame_rel_mext), and the claim does not have to say so. The result is
   valid in the state after the statements and depends only on the
   footprint of the relation and on the blocks the statements allocated. *)
definition term_sim :: "nat \<Rightarrow> CoreTerm \<Rightarrow> bool" where
  "term_sim fuel tm \<longleftrightarrow>
    (\<forall>cg s S e s' fm (st :: 'w InterpState) ms ty v.
       lower_term cg tm s = Inr ((S, e), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       core_term_type (CG_TyEnv cg) NotGhost tm = Some ty \<longrightarrow> term_szok cg st tm \<longrightarrow>
       interp_term d fuel st tm = Inr v \<longrightarrow>
       (\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v))"

(* The same with one more conclusion, for the forms whose result, when it is
   a place, is storage of the term's own (an array literal, a constructor,
   a record, a call, a Match, a Sizeof, a Default): the place and what the
   value reaches are in blocks that the term's statements allocated. For
   these forms lower_addr gives the result of lower_term, and this is what
   the place claim says of a term that is not an lvalue. *)
definition term_sim_own :: "nat \<Rightarrow> CoreTerm \<Rightarrow> bool" where
  "term_sim_own fuel tm \<longleftrightarrow>
    (\<forall>cg s S e s' fm (st :: 'w InterpState) ms ty v.
       lower_term cg tm s = Inr ((S, e), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       core_term_type (CG_TyEnv cg) NotGhost tm = Some ty \<longrightarrow> term_szok cg st tm \<longrightarrow>
       interp_term d fuel st tm = Inr v \<longrightarrow>
       (\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v
              \<and> (scalar_ty ty = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))))"

(* A list of terms, as the generator lowers the elements of an array
   literal, the indices of a projection and (in 6c) scalar arguments: all
   the statements first, then the results are used. Every result is valid
   in the state after all the statements. *)
definition terms_sim :: "nat \<Rightarrow> CoreTerm list \<Rightarrow> bool" where
  "terms_sim fuel tms \<longleftrightarrow>
    (\<forall>cg s rs s' fm (st :: 'w InterpState) ms tys vs.
       cg_mapM (lower_term cg) tms s = Inr (rs, s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       list_all2 (\<lambda>tm ty. core_term_type (CG_TyEnv cg) NotGhost tm = Some ty) tms tys \<longrightarrow>
       (\<forall>tm \<in> set tms. term_szok cg st tm) \<longrightarrow>
       interp_term_list d fuel st tms = Inr vs \<longrightarrow>
       (\<exists>ms'. runs ctx ms (concat (map fst rs)) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> length rs = length tms \<and> length vs = length tms
              \<and> (\<forall>i < length tms.
                    res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (snd (rs ! i)) (tys ! i) (vs ! i))))"

(* lower_addr, first reading: the place of a value. Whatever the term is (an
   lvalue, an aggregate that is not one, or a scalar materialised in a
   temporary), the address points at bytes that represent its value.

   For a term that is not an lvalue the place is storage of its own: it is
   in a block that the term's statements allocated, and so is every block
   that the representation reaches. Stage 6c needs this of a by-value
   argument that is not an lvalue (the aliasing check of a call compares
   lvalues only: DESIGN.md section 3.4). *)
definition place_sim :: "nat \<Rightarrow> CoreTerm \<Rightarrow> bool" where
  "place_sim fuel tm \<longleftrightarrow>
    (\<forall>cg s S a s' fm (st :: 'w InterpState) ms ty v.
       lower_addr cg tm s = Inr ((S, a), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       core_term_type (CG_TyEnv cg) NotGhost tm = Some ty \<longrightarrow> term_szok cg st tm \<longrightarrow>
       interp_term d fuel st tm = Inr v \<longrightarrow>
       (\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue tm \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))))"

(* lower_addr, second reading: the location of an lvalue. If the lvalue
   resolves to a cell and a path (in either mode of interp_lvalue: the
   aliasing check of a call resolves by-value arguments too), and the path
   is valid in the store, the address is a place of the path in the region
   of the cell (place_of, PlaceOf.thy; for a path that path_loc knows, it
   is loc_ptr of path_loc: place_of_path_loc).

   interp_lvalue does not check that the path is valid, and the generated
   address computation for an invalid path can be undefined (pointer
   arithmetic outside the block), hence the premise. Every consumer has it:
   an assignment and a swap write through the path, and a ref declaration
   and a ref argument evaluate the term as an rvalue too.

   The place is in the location of the cell (cell_loc, SimRel.thy): for a
   cell with bytes of its own, the path in the cell's region at the cell's
   type; for an alias cell, which has no region, the path of the cell's
   location followed by the path, in the region of its base. *)
definition lv_place :: "nat set \<Rightarrow> FrameMap \<Rightarrow> 'w MState \<Rightarrow> nat \<Rightarrow> LValuePath list \<Rightarrow> MPtr \<Rightarrow> bool" where
  "lv_place G fm ms adr path q \<longleftrightarrow>
     place_of G genv enc (MS_Mem ms) (cell_ty fm adr) (cell_ptr fm adr) (cell_pfx fm adr @ path) q"

lemma lv_place_plain:
  "FM_Alias fm adr = None \<Longrightarrow>
   lv_place G fm ms adr path q
   = place_of G genv enc (MS_Mem ms) (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q"
  unfolding lv_place_def by (simp add: cell_parts_plain)

lemma lv_place_loc:
  "(\<And>path. cell_loc fm adr path = (r, ty0, p @ path)) \<Longrightarrow>
   lv_place G fm ms adr path q = place_of G genv enc (MS_Mem ms) ty0 (region_ptr r) (p @ path) q"
  unfolding lv_place_def by (simp add: cell_parts_loc)

definition lvalue_sim :: "nat \<Rightarrow> CoreTerm \<Rightarrow> bool" where
  "lvalue_sim fuel tm \<longleftrightarrow>
    (\<forall>cg s S a s' fm (st :: 'w InterpState) ms ty w adr path v.
       lower_addr cg tm s = Inr ((S, a), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       core_term_type (CG_TyEnv cg) NotGhost tm = Some ty \<longrightarrow> term_szok cg st tm \<longrightarrow>
       interp_lvalue d fuel w st tm = Inr (adr, path) \<longrightarrow>
       get_value_at_path (IS_Store st ! adr) path = Inr v \<longrightarrow>
       (\<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> adr < length (IS_Store st)
              \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
              \<and> eval_expr enc ms' a = Some (MV_Ptr q)
              \<and> lv_place (FM_Foot fm \<union> new_blocks ms ms') fm ms' adr path q))"


section \<open>What a statement or a call leaves alone\<close>

(* The frame clause of the statement and call claims, on the MiniC side. A
   term writes only blocks it allocated (mext). A statement or a call also
   writes cells and frees and allocates heap blocks, so its frame clause
   has two parameters: the byte ranges R that may be written, and the
   blocks X that may be changed in any way, freed included. Outside them,
   every block that was live is live with the same bytes, a dead block
   stays dead, the globals and the old variable bindings are kept, and the
   stack list grew by live blocks that are new. The world may change. *)
(* frame_kept R X mem mem' is the part about the memory (ExternRep.thy: the
   hypothesis on the models of extern functions says the same of a model). *)
definition ext_frame :: "(MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "ext_frame R X ms ms' \<longleftrightarrow>
     MS_Globals ms' = MS_Globals ms \<and> vars_le ms ms'
     \<and> MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')
     \<and> frame_kept R X (MS_Mem ms) (MS_Mem ms')
     \<and> (\<exists>new. MS_Stack ms' = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None))
     \<and> (mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ms'))"

(* With nothing to write and the world unchanged, this is what a term does
   (when the simulation is tight: if it also left no new block that is not
   on the stack list). *)
lemma ext_frame_mext:
  assumes "ext_frame {} {} ms ms'" and "MS_World ms' = MS_World ms"
    and "tight \<longrightarrow> new_on_stack ms ms'"
  shows "mext ms ms'"
proof -
  from assms(1) have gl: "MS_Globals ms' = MS_Globals ms" and vl: "vars_le ms ms'"
    and nx: "MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')"
    and fk: "frame_kept {} {} (MS_Mem ms) (MS_Mem ms')"
    and stk: "\<exists>new. MS_Stack ms' = new @ MS_Stack ms \<and> distinct new
                \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                      \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None)"
    and wf: "mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ms')"
    unfolding ext_frame_def by blast+
  (* With no byte range and no block excepted, a live block keeps all its
     bytes, and a dead block below MM_Next stays dead. *)
  from fk have live: "\<forall>b data. fmlookup (MM_Blocks (MS_Mem ms)) b = Some data \<longrightarrow>
                        (\<exists>data'. fmlookup (MM_Blocks (MS_Mem ms')) b = Some data' \<and> length data' = length data
                           \<and> (\<forall>k < length data. data' ! k = data ! k))"
    and dead: "\<forall>b < MM_Next (MS_Mem ms). fmlookup (MM_Blocks (MS_Mem ms)) b = None
                 \<longrightarrow> fmlookup (MM_Blocks (MS_Mem ms')) b = None"
    unfolding frame_kept_def by simp_all
  have same: "fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem ms)) b"
    if b: "b < MM_Next (MS_Mem ms)" for b
  proof (cases "fmlookup (MM_Blocks (MS_Mem ms)) b")
    case None
    with dead b show ?thesis by simp
  next
    case (Some data)
    with live obtain data' where lk': "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data'"
      and len: "length data' = length data" and eq: "\<forall>k < length data. data' ! k = data ! k"
      by blast
    have "data' = data" by (rule nth_equalityI[OF len]) (use eq len in simp)
    then show ?thesis using lk' Some by simp
  qed
  show ?thesis
    unfolding mextwt_def using gl assms(2,3) vl nx stk wf by (simp add: same)
qed

(* The region of a cell, as a byte range. *)
definition cell_range :: "FrameMap \<Rightarrow> nat \<Rightarrow> MPtr \<times> nat" where
  "cell_range fm a = (region_ptr (FM_Regions fm ! a), gsz genv enc (FM_Typing fm ! a))"


section \<open>What a frame can write\<close>

(* What can be written through a place q of type ty that holds the bytes bs
   of the value v. At a complete type: the bytes themselves, and every
   block that the value reaches may be changed in any way (they are heap
   blocks that the value owns: an assignment drops them, an extern call
   frees or replaces them). At an incomplete type, which for a location
   inside a mutable cell is T[] with T complete (the cell's type is
   complete, and an array cast keeps the element type): not the
   descriptor, which is a view and cannot be assigned, but the data it
   points to, and what the elements reach.

   A fixed array with no elements has no range: nothing is written through
   it, and its place may be the descriptor of a view (empty_array), about
   whose whereabouts no claim says anything. Every other place of a
   location in a mutable cell is determined by the cell (SimCallGeom.thy). *)
abbreviation wr_range :: "CoreType \<Rightarrow> MPtr \<Rightarrow> MByte list \<Rightarrow> MPtr \<times> nat" where
  "wr_range \<equiv> piece_range genv enc"

abbreviation wr_reach :: "MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> nat set" where
  "wr_reach \<equiv> piece_reach genv enc"

lemmas wr_range_def = piece_range_def[of genv enc]
lemmas wr_reach_def = piece_reach_def[of genv enc]

lemma wr_range_complete:
  "is_complete_type ty \<Longrightarrow> \<not> empty_array ty \<Longrightarrow> wr_range ty q bs = (q, gsz genv enc ty)"
  by (simp add: wr_range_def)

lemma wr_range_empty: "is_complete_type ty \<Longrightarrow> empty_array ty \<Longrightarrow> wr_range ty q bs = (MP_Null, 0)"
  by (simp add: wr_range_def)

(* A value of an empty fixed array type: no bytes, no elements, and it
   reaches nothing, in any memory. *)
lemma empty_array_rep:
  assumes "rep_val genv enc hmap mem ty v bs" and "empty_array ty"
  shows "bs = []" and "reach_blocks genv enc mem' ty v bs = {}" and "val_owned genv enc mem' ty v bs"
    and "rep_val genv enc hmap mem' ty v bs"
    and "\<exists>al sizes. v = CV_Array al sizes fmempty \<and> sizes_count sizes = 0"
proof -
  from assms(2) obtain elemTy dims where ty: "ty = CoreTy_Array elemTy dims" and fx: "dims_all_fixed dims"
    and z: "dims_count dims = 0" unfolding empty_array_def by blast
  from assms(1)[unfolded ty] obtain al sizes elems where v: "v = CV_Array al sizes elems"
    by (cases v) simp_all
  note E = rep_val_FixedArray_E[OF assms(1)[unfolded ty v] fx]
  have cnt: "sizes_count sizes = 0" unfolding E(1) using z by simp
  have noel: "\<And>idx. fmlookup elems idx = None" by (rule no_elems_of_count_0[OF E(2) cnt])
  have el: "elems = fmempty" by (rule fmap_ext) (simp add: noel)
  show "bs = []" using E(3) cnt by simp
  show "reach_blocks genv enc mem' ty v bs = {}" unfolding ty v using fx noel by simp
  show "val_owned genv enc mem' ty v bs" unfolding ty v using fx noel by simp
  show "rep_val genv enc hmap mem' ty v bs"
    unfolding ty v
    by (rule rep_val_FixedArray_I[OF fx _ E(2)])
       (use E(1) E(3) noel sizes_match_dims_fixed_I[OF fx] in simp_all)
  show "\<exists>al sizes. v = CV_Array al sizes fmempty \<and> sizes_count sizes = 0" using v el cnt by blast
qed

(* And its representation reads no byte range. *)
lemma empty_array_ranges:
  assumes "rep_val genv enc hmap mem ty v bs" and "empty_array ty"
  shows "reach_ranges genv enc mem' ty v bs = {}"
  by (rule reach_ranges_empty[OF empty_array_rep(2)[OF assms]])

(* The frame's own mutable cells: the ones it made, in scope or shadowed. *)
definition fm_own :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> nat set" where
  "fm_own fm st = {a. FM_StoreBase fm \<le> a \<and> a < length (IS_Store st) \<and> a \<in> FM_Mut fm}"

(* The pieces that a frame can write: its own mutable cells, whole; and the
   targets of its ref parameters (FM_Wr), each at the place that the
   parameter holds. A piece has a byte range and a set of blocks that it
   reaches. A target whose path is not valid at the moment is no piece:
   using it is a RuntimeError in Core. *)
definition wr_tags :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> WrTag set" where
  "wr_tags fm st = WT_Cell ` fm_own fm st \<union> {WT_Target a p q | a p q. (a, p, q) \<in> FM_Wr fm}"

definition piece :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> WrTag \<Rightarrow> ((MPtr \<times> nat) \<times> nat set) option" where
  "piece fm st ms t =
     (case t of
        WT_Cell a \<Rightarrow>
          Some (cell_range fm a,
                cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a))
      | WT_Target a p q \<Rightarrow>
          (case type_at_path genv (FM_Typing fm ! a) p of
             None \<Rightarrow> None
           | Some ty \<Rightarrow>
               (case get_value_at_path (IS_Store st ! a) p of
                  Inl _ \<Rightarrow> None
                | Inr v \<Rightarrow>
                    (case mem_read (MS_Mem ms) q (gsz genv enc ty) of
                       None \<Rightarrow> None
                     | Some bs \<Rightarrow> Some (wr_range ty q bs, wr_reach (MS_Mem ms) ty v bs)))))"

(* The frame's write set: the byte ranges it may write, and the blocks it
   may change in any way. *)
definition frame_R :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> (MPtr \<times> nat) set" where
  "frame_R fm st ms = {rg. \<exists>t \<in> wr_tags fm st. \<exists>X. piece fm st ms t = Some (rg, X)}"

definition frame_X :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> nat set" where
  "frame_X fm st ms = \<Union> {X. \<exists>t \<in> wr_tags fm st. \<exists>rg. piece fm st ms t = Some (rg, X)}"

(* A byte range is inside a write set: inside one of its ranges, or in one
   of its blocks. *)
definition range_in :: "MPtr \<times> nat \<Rightarrow> (MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> bool" where
  "range_in rg R X \<longleftrightarrow>
     (\<exists>b off. fst rg = MP_Addr b off
        \<and> (b \<in> X \<or> (\<exists>off' n'. (MP_Addr b off', n') \<in> R \<and> off' \<le> off \<and> off + snd rg \<le> off' + n')))"


section \<open>Calls\<close>

(* The result of a call, as lower_call gives it (CallRes), for the declared
   return type rty of the callee and the value v: a scalar declared type
   comes back as a value; the unit type as nothing; anything else in the
   return buffer, which the call's statements declared, at the instantiated
   type ity st (apply_subst subst rty). *)
definition call_res_ok :: "nat set \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> 'w MState
                           \<Rightarrow> CoreType \<Rightarrow> CoreType \<Rightarrow> CallRes \<Rightarrow> CoreValue \<Rightarrow> bool" where
  "call_res_ok F st ms ms' rty irty res v \<longleftrightarrow>
     (case ret_kind rty of
        RK_Scalar cty \<Rightarrow>
          (\<exists>e mv. res = CR_Scalar e \<and> stable F ms' e \<and> scalar_val hmap v = Some mv \<and> val_has_ty mv cty
                  \<and> eval_expr enc ms' e = Some mv)
      | RK_Unit \<Rightarrow> res = CR_Unit \<and> v = CV_Record []
      | RK_Buf \<Rightarrow>
          (\<exists>p q. res = CR_Place p \<and> stable F ms' p \<and> eval_expr enc ms' p = Some (MV_Ptr q)
                 \<and> val_at (new_blocks ms ms') ms' q (ity st irty) v))"

(* The call claim, in the form without ref parameters. It is the assumption
   of the term step (a call inside a term is a call of a pure function,
   which has none), and stage 6e uses it for the call of the Core main. The
   typing of the call is taken apart, as in the match compiler's call_sim.

   The call's statements declare the return buffer or the result variable,
   evaluate the arguments and execute the MS_Call. With no ref parameter the
   callee can write nothing that existed before: the frame clause has the
   empty write set (with equal worlds it is mext, ext_frame_mext). When
   the simulation is tight, the call left no block behind: every block
   that is live after it and was not live before is on the stack list
   (new_on_stack, MiniCExec.thy). The
   claim needs no invariant of the caller, and it concludes nothing about
   the Core state that the call returns except its world: a pure call
   returns the state it was given (pure_call_state), and the relation holds
   again by frame_rel_mext.

   callok is the dynamic size bound of this call site; the callee's own
   bound comes from it. That the type arguments are complete and runtime
   types is part of the typing of a call in executable code (it is not in
   call_args_typed); the callee runs at them (clause 3 of the relation).

   A call that has ref parameters is a statement of its own; its claim has
   the statement invariant of the caller as a premise (stage 6c, part 3). *)
definition call_sim :: "nat \<Rightarrow> string \<Rightarrow> CoreType list \<Rightarrow> CoreTerm list \<Rightarrow> bool" where
  "call_sim fuel f tys args \<longleftrightarrow>
    (\<forall>cg s S res s' fm (st :: 'w InterpState) ms info st' v.
       lower_call cg f tys args s = Inr ((S, res), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info \<longrightarrow>
       call_args_typed (CG_TyEnv cg) info tys args \<longrightarrow>
       list_all is_complete_type tys \<longrightarrow> list_all (is_runtime_type (CG_TyEnv cg)) tys \<longrightarrow>
       list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info) \<longrightarrow>
       (\<forall>t \<in> set args. term_szok cg st t) \<longrightarrow> (\<forall>ty \<in> set tys. szok st ty) \<longrightarrow>
       szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) \<longrightarrow>
       callok st (f, tys) \<longrightarrow>
       interp_function_call d fuel st f tys args = Inr (st', v) \<longrightarrow>
       (\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame {} {} ms ms' \<and> IS_World st' = MS_World ms'
              \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> (tight \<longrightarrow> new_on_stack ms ms')))"


section \<open>Statements\<close>

(* The statement invariant holds between statements and not inside a term.
   Apart from two clauses (the first and the fifth) it does not depend on
   which variables are visible: it is about the frame's write set, which is
   read off the frame map and the store. So it is the same statement inside
   a nested scope as outside, and survives a variable being shadowed.

   1. What the frame's variables can write is in the write set: a local
      that is not const is one of the frame's own mutable cells, and a
      reference points into one of them, or its path extends the path of a
      target. And a const local is not a mutable cell: so its cell (or, for
      an alias cell, the cell or global it is a name for) is protected by
      the sharing clause, and a ref that is declared on it can be a name
      for a part of it (alias_ok, SimRel.thy). A reference is never const
      (Core binds a ref to a read-only base as a const local holding a
      copy, bind_const_local), so a const name is a local or a global. *)
definition env_wr :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "env_wr fm st \<longleftrightarrow>
     (\<forall>x a. fmlookup (IS_Locals st) x = Some a \<longrightarrow> x |\<notin>| IS_ConstLocals st \<longrightarrow> a \<in> fm_own fm st)
     \<and> (\<forall>x a path. fmlookup (IS_Refs st) x = Some (a, path) \<longrightarrow>
          a \<in> fm_own fm st \<or> (\<exists>p q rest. (a, p, q) \<in> FM_Wr fm \<and> path = p @ rest))
     \<and> (\<forall>x a. fmlookup (IS_Locals st) x = Some a \<longrightarrow> x |\<in>| IS_ConstLocals st \<longrightarrow> a \<notin> FM_Mut fm)
     \<and> (\<forall>x ap. fmlookup (IS_Refs st) x = Some ap \<longrightarrow> x |\<notin>| IS_ConstLocals st)"

(* 2. The targets: each is a location in a mutable cell of a caller, at a
      place in memory older than the frame; its path is valid; its type is
      complete, or T[] with T complete. Two targets do not alias (the
      aliasing check of the call: lvalues_alias). *)
definition targets_ok :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "targets_ok fm st \<longleftrightarrow>
     (\<forall>(a, p, q) \<in> FM_Wr fm.
        a < FM_StoreBase fm \<and> a \<in> FM_Mut fm \<and> ptr_in {..<FM_Base fm} q
        \<and> (\<exists>ty v. type_at_path genv (FM_Typing fm ! a) p = Some ty
              \<and> (is_complete_type ty
                  \<or> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> \<not> dims_all_fixed dims
                                   \<and> is_complete_type elemTy))
              \<and> get_value_at_path (IS_Store st ! a) p = Inr v))
     \<and> (\<forall>a p q p' q'. (a, p, q) \<in> FM_Wr fm \<longrightarrow> (a, p', q') \<in> FM_Wr fm \<longrightarrow> (p, q) \<noteq> (p', q') \<longrightarrow>
          \<not> lvalues_alias (a, p) (a, p'))"

(* 3. The pieces are apart from each other: two of them have disjoint
      ranges and reach disjoint blocks, and none is in a block that a piece
      reaches. What a piece reaches is heap blocks. *)
definition pieces_ok :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "pieces_ok fm st ms \<longleftrightarrow>
     (\<forall>t \<in> wr_tags fm st. \<forall>rg X. piece fm st ms t = Some (rg, X) \<longrightarrow>
        X \<subseteq> FM_Heap fm \<and> \<not> ptr_in (frame_X fm st ms) (fst rg))
     \<and> (\<forall>t1 \<in> wr_tags fm st. \<forall>t2 \<in> wr_tags fm st. t1 \<noteq> t2 \<longrightarrow>
          (\<forall>rg1 X1 rg2 X2. piece fm st ms t1 = Some (rg1, X1) \<longrightarrow> piece fm st ms t2 = Some (rg2, X2) \<longrightarrow>
             ptr_regions_disjoint rg1 rg2 \<and> X1 \<inter> X2 = {}))"

(* 4. Sharing. A const cell holds a copy in Core and may be a pointer to
      the original in MiniC, so it must not be written under its reader:
      every const cell that has bytes of its own, and every global, is
      apart from the write set. Its bytes, and the byte ranges that its
      representation reads (reach_ranges: for a descriptor, the data it
      points to), are disjoint from every range of the write set; it is in
      no block of the write set and reaches none. (The ranges are compared
      as bytes: a parameter of type T[] can be a view of one part of a
      block while a ref parameter is another part of the same block,
      DESIGN.md section 12.6.)

      A cell of an empty fixed array type (placeless) has no bytes, and
      nothing is asked of where its address lies among the ranges of the
      write set: ptr_regions_disjoint is strict for a range of no bytes (one
      that lies strictly inside another range is not disjoint from it), no
      write can change such a cell, and its address may be one of which the
      invariant knows only the block (the pointer that a frame holds for a
      ref to an empty array is the place of a component, or the descriptor
      of a view, somewhere in a caller). Its block is in no block of the
      write set, as for every cell: that is what keeps the address valid. *)
abbreviation cell_ranges :: "MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> Region \<Rightarrow> (MPtr \<times> nat) set" where
  "cell_ranges \<equiv> region_ranges genv enc"

lemmas cell_ranges_def = region_ranges_def[of genv enc]

definition prot_ok :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> Region \<Rightarrow> bool" where
  "prot_ok fm st ms ty v r \<longleftrightarrow>
     (\<forall>rg \<in> frame_R fm st ms.
         (placeless ty \<or> ptr_regions_disjoint (region_ptr r, gsz genv enc ty) rg)
         \<and> (\<forall>rg' \<in> cell_ranges (MS_Mem ms) ty v r. ptr_regions_disjoint rg' rg))
     \<and> fst r \<notin> frame_X fm st ms
     \<and> cell_reach genv enc (MS_Mem ms) ty v r \<inter> frame_X fm st ms = {}"

(* The same against any write set (region_apart, ExternRep.thy). *)
abbreviation prot_in :: "(MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> Region \<Rightarrow> bool" where
  "prot_in \<equiv> region_apart genv enc"

lemmas prot_in_def = region_apart_def[of genv enc]

lemma prot_ok_in: "prot_ok fm st ms ty v r = prot_in (frame_R fm st ms) (frame_X fm st ms) (MS_Mem ms) ty v r"
  unfolding prot_ok_def prot_in_def ..

definition share_ok :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "share_ok fm st ms \<longleftrightarrow>
     (\<forall>c < length (IS_Store st). c \<notin> FM_Mut fm \<longrightarrow> FM_Alias fm c = None \<longrightarrow>
        prot_ok fm st ms (FM_Typing fm ! c) (IS_Store st ! c) (FM_Regions fm ! c))
     \<and> (\<forall>g v ty. fmlookup (IS_Globals st) g = Some v \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          prot_ok fm st ms ty v (FM_GRegion fm g))"

(* The byte range of the return buffer, which a `return` writes. *)
definition ret_range :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> (MPtr \<times> nat) set" where
  "ret_range cg fm st =
     (case FM_Ret fm of
        None \<Rightarrow> {}
      | Some r \<Rightarrow> {(region_ptr r, gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))})"

(* The data range of a descriptor. *)
lemma wr_range_desc:
  assumes "\<not> is_complete_type (CoreTy_Array ety dims)"
    and "desc_ptr enc bs = Some p" and "desc_sizes enc (length dims) bs = Some sizes"
  shows "wr_range (CoreTy_Array ety dims) q bs = (p, gsz genv enc ety * sizes_count sizes)"
  using assms(1) by (simp add: wr_range_def assms(2,3) del: is_complete_type.simps)

(* Frozen places: a value that nothing writes. The place q holds the value v
   at the type ty in mem0, what the representation reaches is in F, and the
   later memory mem has the same bytes at q and in every byte range that the
   representation reads (reach_ranges; ranges_agree also says that the
   blocks of those ranges are live in mem). So v is represented at q in mem
   as well, with the same ranges (frozenE), and a walk into the value from q
   passes the same places in mem as in mem0, each of them frozen
   (frozen_step, SimAnchor.thy).

   rep_val is not injective, and the value is an argument only so that a
   walk can follow it: the notion does not depend on which of the values
   that the bytes represent is taken (frozen_value, SimAnchor.thy). *)
definition frozen :: "nat set \<Rightarrow> MMem \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> MPtr \<Rightarrow> bool" where
  "frozen F mem0 mem ty v q \<longleftrightarrow>
     ptr_in F q
     \<and> (\<exists>bs. mem_read mem0 q (gsz genv enc ty) = Some bs
          \<and> rep_val genv enc hmap mem0 ty v bs
          \<and> reach_blocks genv enc mem0 ty v bs \<subseteq> F
          \<and> ranges_agree mem0 mem (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs)))"

lemma frozenI:
  assumes "ptr_in F q" and "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and "rep_val genv enc hmap mem0 ty v bs" and "reach_blocks genv enc mem0 ty v bs \<subseteq> F"
    and "ranges_agree mem0 mem (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs))"
  shows "frozen F mem0 mem ty v q"
  unfolding frozen_def using assms by blast

lemma frozenE:
  assumes fz: "frozen F mem0 mem ty v q"
  obtains bs where "ptr_in F q" and "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and "mem_read mem q (gsz genv enc ty) = Some bs"
    and "rep_val genv enc hmap mem0 ty v bs" and "rep_val genv enc hmap mem ty v bs"
    and "reach_blocks genv enc mem0 ty v bs \<subseteq> F"
    and "ranges_agree mem0 mem (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs))"
    and "reach_ranges genv enc mem ty v bs = reach_ranges genv enc mem0 ty v bs"
    and "reach_blocks genv enc mem ty v bs = reach_blocks genv enc mem0 ty v bs"
proof -
  from fz[unfolded frozen_def] obtain bs where pin: "ptr_in F q"
    and rd: "mem_read mem0 q (gsz genv enc ty) = Some bs"
    and rep: "rep_val genv enc hmap mem0 ty v bs"
    and rb: "reach_blocks genv enc mem0 ty v bs \<subseteq> F"
    and ag: "ranges_agree mem0 mem (insert (q, gsz genv enc ty) (reach_ranges genv enc mem0 ty v bs))"
    by blast
  from pin obtain b off where q: "q = MP_Addr b off" by (rule ptr_in_AddrE)
  have rd': "mem_read mem q (gsz genv enc ty) = Some bs"
    unfolding q by (rule ranges_agree_read[OF ag _ rd[unfolded q]]) (simp add: q)
  have ag': "ranges_agree mem0 mem (reach_ranges genv enc mem0 ty v bs)"
    by (rule ranges_agree_subset[OF ag]) blast
  note Fr = rep_val_ranges_frame[OF venc rep ag']
  show thesis by (rule that[OF pin rd rd' rep Fr(1) rb ag Fr(2) Fr(3)])
qed

(* An array type whose element type is complete: for an incomplete type,
   the type T[] (or T[,]) of a view of an array of complete elements. *)
definition array_of_complete :: "CoreType \<Rightarrow> bool" where
  "array_of_complete ty \<longleftrightarrow> (\<exists>elemTy dims. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy)"

lemma array_of_completeI: "is_complete_type elemTy \<Longrightarrow> array_of_complete (CoreTy_Array elemTy dims)"
  unfolding array_of_complete_def by blast

lemma array_of_complete_Array [simp]: "array_of_complete (CoreTy_Array elemTy dims) = is_complete_type elemTy"
  unfolding array_of_complete_def by simp

(* The variables that have an address. That a pointer variable holds a
   place of its location (vars_rel) is not enough for a reference that is
   declared on it: `ref r = y.f` computes its pointer from the pointer that
   y holds at the declaration, so that pointer has to be the one y holds
   later, and the walk from it has to be possible later. So a pointer
   variable holds the same pointer q in the state ms of the invariant and
   in every state ms' that the frame clause allows, and q is anchored
   there:

    - it is in the footprint;
    - at a complete type, the bytes of the value can be read at q (they
      may have been written: a step into a record, a variant or a fixed
      array is an offset and reads nothing);
    - at an incomplete type T[] with T complete, the descriptor at q has
      the bytes it had in ms, and its data pointer, unless it is null, is
      in the footprint and the data can be read there (also when the data
      has no bytes: an array of elements of size 0 has a data pointer, and
      its elements are places). The data may have been written: it can be
      the data of a target of the frame;
    - at any other incomplete type (a record with a field of type T[], an
      array of descriptors: {a: i32[]}, i32[][2]) the place is frozen, for
      some value: the bytes at q and every byte range that the
      representation reads are as they were in ms. The walk into such a
      value reads descriptors inside it, so nothing less would do; and
      such a location is read-only (the type of a mutable cell is
      complete, and so is what its paths lead to, up to one array cast),
      so nothing less is needed. The front end accepts such a type for a
      parameter and builds no value of one, so the functions that have
      such a variable are called from ghost code or from C only; the
      generator compiles them all the same.

   The value of the third case is under a quantifier because ptrs_rel is
   about the variables and the Core state, and several lemmas change the
   state under it (ptrs_rel_cong): with the value at the variable's
   location as an argument, each of them would have to show that the value
   of a read-only location did not change. What a walk needs is the value
   that it follows, and the notion does not depend on the choice
   (frozen_value).

   A variable that is held in a buffer or in a scalar has its cell as its
   place, and the cell is anchored in the same sense (its block is not
   freed and its bytes can be read).

   The tree of a lazy reference reads the pointer variable of its base
   (ll_base) at every use, whatever has become of the Core variable that
   the pointer variable was made for (it may be shadowed). So the same is
   said of that pointer variable, at the type of the base node of the
   tree: the third conjunct of ptrs_rel. *)
definition anchored :: "nat set \<Rightarrow> MMem \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> bool" where
  "anchored F mem0 mem ty q \<longleftrightarrow>
     ptr_in F q
     \<and> (if is_complete_type ty then mem_read mem q (gsz genv enc ty) \<noteq> None
        else if array_of_complete ty then
             (\<exists>elemTy dims bs. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy
                \<and> mem_read mem0 q (gsz genv enc ty) = Some bs \<and> mem_read mem q (gsz genv enc ty) = Some bs
                \<and> (\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                      ptr_in F p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None))
        else (\<exists>v. frozen F mem0 mem ty v q))"

lemma anchored_completeI:
  assumes "ptr_in F q" and "is_complete_type ty" and "mem_read mem q (gsz genv enc ty) \<noteq> None"
  shows "anchored F mem0 mem ty q"
  using assms unfolding anchored_def by simp

lemma anchored_completeD:
  assumes "anchored F mem0 mem ty q" and "is_complete_type ty"
  shows "ptr_in F q" and "mem_read mem q (gsz genv enc ty) \<noteq> None"
  using assms unfolding anchored_def by simp_all

lemma anchored_ptr_in: "anchored F mem0 mem ty q \<Longrightarrow> ptr_in F q"
  unfolding anchored_def by blast

(* The second case: a view of an array of complete elements. *)
lemma anchored_descI:
  assumes "ptr_in F q" and "\<not> is_complete_type ty"
    and "ty = CoreTy_Array elemTy dims" and "is_complete_type elemTy"
    and "mem_read mem0 q (gsz genv enc ty) = Some bs" and "mem_read mem q (gsz genv enc ty) = Some bs"
    and "\<And>p. desc_ptr enc bs = Some p \<Longrightarrow> p \<noteq> MP_Null \<Longrightarrow>
            ptr_in F p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None"
  shows "anchored F mem0 mem ty q"
proof -
  have ac: "array_of_complete ty" unfolding array_of_complete_def using assms(3,4) by blast
  have "\<exists>elemTy dims bs. ty = CoreTy_Array elemTy dims \<and> is_complete_type elemTy
          \<and> mem_read mem0 q (gsz genv enc ty) = Some bs \<and> mem_read mem q (gsz genv enc ty) = Some bs
          \<and> (\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                ptr_in F p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None)"
    using assms(3-7) by blast
  then show ?thesis unfolding anchored_def if_not_P[OF assms(2)] if_P[OF ac] using assms(1) by (rule_tac conjI)
qed

lemma anchored_descE:
  assumes "anchored F mem0 mem ty q" and "\<not> is_complete_type ty" and "array_of_complete ty"
  obtains elemTy dims bs where "ty = CoreTy_Array elemTy dims" and "is_complete_type elemTy"
    and "ptr_in F q"
    and "mem_read mem0 q (gsz genv enc ty) = Some bs" and "mem_read mem q (gsz genv enc ty) = Some bs"
    and "\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
            ptr_in F p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None"
proof -
  note A = assms(1)[unfolded anchored_def if_not_P[OF assms(2)] if_P[OF assms(3)]]
  from A[THEN conjunct2] obtain elemTy dims bs where t: "ty = CoreTy_Array elemTy dims"
    and c: "is_complete_type elemTy"
    and r0: "mem_read mem0 q (gsz genv enc ty) = Some bs" and r1: "mem_read mem q (gsz genv enc ty) = Some bs"
    and dp: "\<forall>p. desc_ptr enc bs = Some p \<longrightarrow> p \<noteq> MP_Null \<longrightarrow>
                ptr_in F p \<and> mem_read mem p (snd (wr_range ty q bs)) \<noteq> None"
    by (elim exE conjE)
  show thesis by (rule that[OF t c A[THEN conjunct1] r0 r1 dp])
qed

(* The third case: any other incomplete type. *)
lemma anchored_frozenI:
  assumes "frozen F mem0 mem ty v q" and "\<not> is_complete_type ty" and "\<not> array_of_complete ty"
  shows "anchored F mem0 mem ty q"
proof -
  have pin: "ptr_in F q" by (rule frozenE[OF assms(1)])
  have "\<exists>v. frozen F mem0 mem ty v q" using assms(1) by blast
  then show ?thesis unfolding anchored_def if_not_P[OF assms(2)] if_not_P[OF assms(3)] using pin by (rule_tac conjI)
qed

lemma anchored_frozenE:
  assumes "anchored F mem0 mem ty q" and "\<not> is_complete_type ty" and "\<not> array_of_complete ty"
  obtains v where "frozen F mem0 mem ty v q"
  using assms(1)[unfolded anchored_def if_not_P[OF assms(2)] if_not_P[OF assms(3)]] by blast

definition ptrs_rel :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "ptrs_rel cg fm st ms ms' \<longleftrightarrow>
     (\<forall>x n loc r ty0 path ty.
        fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<longrightarrow> var_loc st x = Some loc \<longrightarrow>
        loc_root fm loc = (r, ty0, path) \<longrightarrow> type_at_path genv ty0 path = Some ty \<longrightarrow>
        (\<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty q))
     \<and> (\<forall>x rep loc r ty0 path.
        fmlookup (CG_Vars cg) x = Some rep \<longrightarrow> (\<exists>a. rep_addr rep = Some a) \<longrightarrow> (\<forall>n. rep \<noteq> VR_Ptr n) \<longrightarrow>
        var_loc st x = Some loc \<longrightarrow> loc_root fm loc = (r, ty0, path) \<longrightarrow>
        anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') ty0 (region_ptr r))
     \<and> (\<forall>x ll n.
        fmlookup (CG_Vars cg) x = Some (VR_Lazy ll) \<longrightarrow> ll_base ll = VR_Ptr n \<longrightarrow>
        (\<exists>q. var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q)
            \<and> var_holds (FM_Foot fm) ms' n CTy_CharPtr (MV_Ptr q)
            \<and> anchored (FM_Foot fm) (MS_Mem ms) (MS_Mem ms') (ity st (ll_base_ty ll)) q))"

(* 5. What the frame's variables say stays true under every write that the
      frame may make. aux_rel is the part of the relation that is about the
      MiniC variables of the frame and not about the cells: the
      representations of the variables in scope (which, for a pointer or a
      lazy reference, read pointer and index variables and descriptors),
      the size parameters, the pointers that the pointer variables hold
      (ptrs_rel, below), the pointer to the return buffer, and the places
      of the targets (with the descriptor of a target of type T[], which
      gives its data range). The clause says that it holds in every state
      that the frame clause of a statement allows (ext_frame with the
      frame's write set), so in particular now.

      This is how the relation of an enclosing scope comes back when a
      nested scope is left, also for a variable that the nested scope
      shadowed: the body's frame clause is inside the write set of the
      scope's entry, and the representations do not read the store. *)
definition aux_rel :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "aux_rel cg fm st ms ms' \<longleftrightarrow>
     vars_rel cg fm st ms' \<and> sizes_rel cg fm st ms' \<and> ptrs_rel cg fm st ms ms'
     \<and> (CG_Ret cg = RK_Buf \<longrightarrow>
          (\<exists>r. FM_Ret fm = Some r
               \<and> var_holds (FM_Foot fm) ms' ret_param CTy_CharPtr (MV_Ptr (region_ptr r))))
     \<and> (\<forall>(a, p, q) \<in> FM_Wr fm.
          place_of (FM_Foot fm) genv enc (MS_Mem ms') (FM_Typing fm ! a) (region_ptr (FM_Regions fm ! a)) p q
          \<and> (\<forall>ty. type_at_path genv (FM_Typing fm ! a) p = Some ty \<longrightarrow> \<not> is_complete_type ty \<longrightarrow>
                mem_read (MS_Mem ms') q (gsz genv enc ty) = mem_read (MS_Mem ms) q (gsz genv enc ty)))"

definition aux_stable :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "aux_stable cg fm st ms \<longleftrightarrow>
     (\<forall>ms'. ext_frame (frame_R fm st ms \<union> ret_range cg fm st) (frame_X fm st ms) ms ms'
            \<longrightarrow> aux_rel cg fm st ms ms')"

(* 6. The return region of the frame map, if there is one, is in a block
      older than the frame (so that the range of the return buffer in the
      frame clause, ret_range, is in no block that the frame allocates) and
      outside the footprint (the frame clause of every statement allows a
      write of ret_range, and nothing that the relation or the invariant
      reads may be there).
      A function that returns through a buffer has the region of the
      buffer: writable, of the size of the return type, in a block older
      than the frame that is no heap block and is outside the footprint.
      Nothing that the relation or the invariant reads is in the buffer
      (the cells, the globals and what they reach are in the footprint:
      foot_ok; so are the pieces of the write set and the blocks of the
      frame's variables), so a `return` can write it. (That ret$ points to
      it is part of aux_rel.) *)
definition ret_buf_ok :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "ret_buf_ok cg fm st ms \<longleftrightarrow>
     (\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r < FM_Base fm \<and> fst r \<notin> FM_Foot fm)
     \<and> (CG_Ret cg = RK_Buf \<longrightarrow>
        (\<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm \<and> fst r \<notin> FM_Heap fm \<and> fst r \<notin> FM_Foot fm
            \<and> ptr_range_ok (MS_Mem ms) (region_ptr r)
                 (gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))))"

lemma ret_buf_okI:
  assumes "\<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r < FM_Base fm \<and> fst r \<notin> FM_Foot fm"
    and "CG_Ret cg = RK_Buf \<Longrightarrow>
           \<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm \<and> fst r \<notin> FM_Heap fm \<and> fst r \<notin> FM_Foot fm
               \<and> ptr_range_ok (MS_Mem ms) (region_ptr r) (gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))"
  shows "ret_buf_ok cg fm st ms"
  unfolding ret_buf_ok_def using assms by blast

lemma ret_buf_okD:
  assumes "ret_buf_ok cg fm st ms" and "CG_Ret cg = RK_Buf"
  shows "\<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm \<and> fst r \<notin> FM_Heap fm \<and> fst r \<notin> FM_Foot fm
               \<and> ptr_range_ok (MS_Mem ms) (region_ptr r) (gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))"
  using assms unfolding ret_buf_ok_def by blast

lemma ret_buf_ok_base: "ret_buf_ok cg fm st ms \<Longrightarrow> \<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r < FM_Base fm"
  unfolding ret_buf_ok_def by blast

lemma ret_buf_ok_out: "ret_buf_ok cg fm st ms \<Longrightarrow> \<forall>r. FM_Ret fm = Some r \<longrightarrow> fst r < FM_Base fm \<and> fst r \<notin> FM_Foot fm"
  unfolding ret_buf_ok_def by blast

(* The range of the return buffer is in no block of the footprint. *)
lemma ret_range_out:
  assumes "ret_buf_ok cg fm st ms" and "(p, n) \<in> ret_range cg' fm st'" and "p = MP_Addr b off"
  shows "b \<notin> FM_Foot fm"
proof -
  from assms(2) obtain r where r: "FM_Ret fm = Some r" and p: "p = region_ptr r"
    unfolding ret_range_def by (auto split: option.splits)
  from ret_buf_ok_out[OF assms(1)] r have "fst r \<notin> FM_Foot fm" by blast
  with p assms(3) show ?thesis by (simp add: region_ptr_def)
qed

(* 7. The kept paths. A target of a caller has to be a valid path again
      when this frame returns (targets_ok of the caller), and the frame's
      own invariant speaks of its own targets only. So the frame map holds
      the paths that the callers need (FM_Keep: the targets of the caller,
      and its kept paths), in cells older than the frame; each is valid,
      and every target of the frame either extends it, as a list, or does
      not alias it. A write of the frame is at a path that extends one of
      its targets, or in a cell of its own: it keeps a kept path valid in
      the first case (update_get_prefix) and leaves its value alone in the
      second (update_get_other). Core's frame theorem for a call
      (interp_function_call_frame) is at the granularity of cells and
      does not say this of two paths of one cell. *)
definition keep_ok :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> bool" where
  "keep_ok fm st \<longleftrightarrow>
     (\<forall>(a, p) \<in> FM_Keep fm.
        a < FM_StoreBase fm \<and> (\<exists>v. get_value_at_path (IS_Store st ! a) p = Inr v)
        \<and> (\<forall>pt q. (a, pt, q) \<in> FM_Wr fm \<longrightarrow> (\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt)))"

lemma keep_okD:
  assumes "keep_ok fm st" and "(a, p) \<in> FM_Keep fm"
  shows "a < FM_StoreBase fm" and "\<exists>v. get_value_at_path (IS_Store st ! a) p = Inr v"
    and "\<And>pt q. (a, pt, q) \<in> FM_Wr fm \<Longrightarrow> (\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt)"
  using assms unfolding keep_ok_def by blast+

lemma keep_ok_empty: "FM_Keep fm = {} \<Longrightarrow> keep_ok fm st"
  unfolding keep_ok_def by simp

(* The clause reads the frame map through FM_Keep, FM_Wr and FM_StoreBase,
   and the state through the cells below FM_StoreBase. *)
lemma keep_ok_cong:
  assumes "keep_ok fm st" and "FM_Keep fm' = FM_Keep fm" and "FM_Wr fm' = FM_Wr fm"
    and "FM_StoreBase fm' = FM_StoreBase fm"
    and "\<And>a. a < FM_StoreBase fm \<Longrightarrow> IS_Store st' ! a = IS_Store st ! a"
  shows "keep_ok fm' st'"
  unfolding keep_ok_def assms(2,3,4)
proof (intro ballI, clarify)
  fix a p assume k: "(a, p) \<in> FM_Keep fm"
  note K = keep_okD[OF assms(1) k]
  show "a < FM_StoreBase fm \<and> (\<exists>v. get_value_at_path (IS_Store st' ! a) p = Inr v)
        \<and> (\<forall>pt q. (a, pt, q) \<in> FM_Wr fm \<longrightarrow> (\<exists>rest. pt = p @ rest) \<or> \<not> lvalues_alias (a, p) (a, pt))"
    using K(1) K(2) K(3) assms(5)[OF K(1)] by simp
qed

(* 8. The pointers of the frame's variables are apart from the write set.
      A pointer variable (a VR_Ptr variable, or the pointer variable at the
      root of the tree of a lazy reference) holds a place of its location,
      and the frame hands that pointer on: a reference that is declared on
      the variable is computed from it, and when the variable is passed by
      value the pointer becomes the region of a const cell of the callee.
      Two things have to be known of it that the cells do not give:

       - a pointer to a read-only location (a global, or a cell that is
         not mutable: a const cell, or an alias cell) is protected as a
         const cell is (the sharing clause): it holds a value whose bytes,
         and the byte ranges that its representation reads, are disjoint
         from every range of the write set, and it neither lies in nor
         reaches a block of the write set. For the pointer of a by-value
         aggregate parameter this is the sharing clause of its cell; for a
         reference to a part of a read-only location it says that the part
         is protected as the whole is, also when the pointer is the
         descriptor of a view that a cast made (which is in a block of its
         own, of which the cells say nothing);
       - at an incomplete type, the bytes at the pointer are disjoint from
         every range of the write set and in none of its blocks. For a
         location in a mutable cell the type is T[] and these bytes are the
         descriptor of a view: the piece of a target of type T[] is the
         data and not the descriptor, and the descriptor may be one that a
         cast made in a caller.

      The notion is stated against any write set (ptr_apart), so that a
      declaration can establish it before the new frame map is there. *)
fun ro_loc :: "FrameMap \<Rightarrow> CLoc \<Rightarrow> bool" where
  "ro_loc fm (CL_Cell a p) = (a \<notin> FM_Mut fm)"
| "ro_loc fm (CL_Global g) = True"

definition ptr_apart :: "nat set \<Rightarrow> (MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> 'w MState \<Rightarrow> bool \<Rightarrow> CoreType \<Rightarrow> MPtr \<Rightarrow> bool" where
  "ptr_apart F R X ms ro ty q \<longleftrightarrow>
     (ro \<longrightarrow> (\<exists>b off v. q = MP_Addr b off \<and> val_at F ms q ty v \<and> prot_in R X (MS_Mem ms) ty v (b, off)))
     \<and> (\<not> is_complete_type ty \<longrightarrow>
          (\<forall>rg \<in> R. ptr_regions_disjoint (q, gsz genv enc ty) rg) \<and> \<not> ptr_in X q)"

definition ptrs_apart :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "ptrs_apart cg fm st ms \<longleftrightarrow>
     (\<forall>x n loc r ty0 path ty q.
        fmlookup (CG_Vars cg) x = Some (VR_Ptr n) \<longrightarrow> var_loc st x = Some loc \<longrightarrow>
        loc_root fm loc = (r, ty0, path) \<longrightarrow> type_at_path genv ty0 path = Some ty \<longrightarrow>
        var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q) \<longrightarrow>
        ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc) ty q)
     \<and> (\<forall>x ll n loc q.
        fmlookup (CG_Vars cg) x = Some (VR_Lazy ll) \<longrightarrow> ll_base ll = VR_Ptr n \<longrightarrow>
        var_loc st x = Some loc \<longrightarrow>
        var_holds (FM_Foot fm) ms n CTy_CharPtr (MV_Ptr q) \<longrightarrow>
        ptr_apart (FM_Foot fm) (frame_R fm st ms) (frame_X fm st ms) ms (ro_loc fm loc)
                  (ity st (ll_base_ty ll)) q)"

(* The statement invariant: the eight clauses; the frame's blocks and cells
   are above its bases; and no block of the stack list of the current scope
   is a heap block (so that the scope exit frees no block that a cell may
   still reach: heap_ok, SimRel.thy). *)
definition stmt_inv :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "stmt_inv cg fm st ms \<longleftrightarrow>
     env_wr fm st \<and> targets_ok fm st \<and> pieces_ok fm st ms \<and> share_ok fm st ms
     \<and> aux_stable cg fm st ms \<and> ret_buf_ok cg fm st ms
     \<and> FM_Base fm \<le> MM_Next (MS_Mem ms) \<and> FM_StoreBase fm \<le> length (IS_Store st)
     \<and> (\<forall>b \<in> set (MS_Stack ms). b < MM_Next (MS_Mem ms) \<and> b \<notin> FM_Heap fm)
     \<and> keep_ok fm st
     \<and> ptrs_apart cg fm st ms"

lemma stmt_invD:
  assumes "stmt_inv cg fm st ms"
  shows si_env: "env_wr fm st" and si_targets: "targets_ok fm st" and si_pieces: "pieces_ok fm st ms"
    and si_share: "share_ok fm st ms" and si_aux: "aux_stable cg fm st ms"
    and si_ret: "ret_buf_ok cg fm st ms"
    and si_base: "FM_Base fm \<le> MM_Next (MS_Mem ms)" and si_store_base: "FM_StoreBase fm \<le> length (IS_Store st)"
    and si_stack: "\<forall>b \<in> set (MS_Stack ms). b < MM_Next (MS_Mem ms) \<and> b \<notin> FM_Heap fm"
    and si_keep: "keep_ok fm st"
    and si_apart: "ptrs_apart cg fm st ms"
  using assms unfolding stmt_inv_def by blast+

(* How a function hands back the value v (the three RetKinds): as the MiniC
   return value; as nothing; or in the return buffer, with MO_Return None.

   For the buffer the clause is about its bytes only: they are bytes that
   represent the value, in some memory. Core makes no check at a `return`
   (a function may return a value that holds an allocated array; the check
   is made when the call returns, call_body), so the value may reach blocks
   outside the buffer, and a scope that the `return` leaves may free some
   of them. The caller (stage 6c) has the check: a value that passed it
   reaches no block, and then bytes that represent it in one memory
   represent it in every memory. *)
definition ret_ok :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreValue \<Rightarrow> MVal option \<Rightarrow> bool" where
  "ret_ok cg fm st ms v mv \<longleftrightarrow>
     (case CG_Ret cg of
        RK_Scalar cty \<Rightarrow> (\<exists>x. mv = Some x \<and> scalar_val hmap v = Some x \<and> val_has_ty x cty)
      | RK_Unit \<Rightarrow> mv = None
      | RK_Buf \<Rightarrow> mv = None
          \<and> (\<exists>r bs mem0. FM_Ret fm = Some r
                 \<and> mem_read (MS_Mem ms) (region_ptr r)
                       (gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg)))) = Some bs
                 \<and> rep_val genv enc hmap mem0 (ity st (TE_ReturnType (CG_TyEnv cg))) v bs))"

(* Every type of a statement fits at the actual sizes, and every call site
   in it respects the dynamic size bound (callok, SimRel.thy). *)
definition stmt_szok :: "CGEnv \<Rightarrow> 'w InterpState \<Rightarrow> CoreStatement \<Rightarrow> bool" where
  "stmt_szok cg st stmt \<longleftrightarrow>
     (\<exists>tys. stmt_types (CG_TyEnv cg) stmt = Some tys \<and> (\<forall>ty \<in> set tys. szok st ty))
     \<and> (\<forall>c \<in> set (stmt_calls stmt). callok st c)"

definition stmts_szok :: "CGEnv \<Rightarrow> 'w InterpState \<Rightarrow> CoreStatement list \<Rightarrow> bool" where
  "stmts_szok cg st stmts \<longleftrightarrow>
     (\<exists>tys. stmts_types (CG_TyEnv cg) stmts = Some tys \<and> (\<forall>ty \<in> set tys. szok st ty))
     \<and> (\<forall>c \<in> set (stmts_calls stmts). callok st c)"

(* What a statement keeps of the frame map: the function, the bases, the
   return region, the regions of the globals, the targets and the kept
   paths; the footprint
   does not shrink (a block that a scope exit frees stays in it); and, for
   the n cells that existed before, the type, the region, the bound,
   whether the cell is an alias and whether it is mutable. *)
definition fm_kept :: "FrameMap \<Rightarrow> FrameMap \<Rightarrow> nat \<Rightarrow> bool" where
  "fm_kept fm fm' n \<longleftrightarrow>
     FM_Fun fm' = FM_Fun fm \<and> FM_Base fm' = FM_Base fm \<and> FM_StoreBase fm' = FM_StoreBase fm
     \<and> FM_Ret fm' = FM_Ret fm \<and> FM_GRegion fm' = FM_GRegion fm \<and> FM_Wr fm' = FM_Wr fm
     \<and> FM_Keep fm' = FM_Keep fm
     \<and> FM_Foot fm \<subseteq> FM_Foot fm'
     \<and> (\<forall>a < n. FM_Typing fm' ! a = FM_Typing fm ! a \<and> FM_Regions fm' ! a = FM_Regions fm ! a
                 \<and> FM_Bound fm' ! a = FM_Bound fm ! a \<and> FM_Alias fm' a = FM_Alias fm a
                 \<and> (a \<in> FM_Mut fm' \<longleftrightarrow> a \<in> FM_Mut fm))"

(* The write set after a statement is inside the write set before it, up to
   new blocks: every range is a range of before or lies in a block that
   was allocated since, and so is every block. This is what makes the frame
   clauses of two statements compose. *)
definition wr_le :: "'w MState \<Rightarrow> (MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> (MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> bool" where
  "wr_le ms R' X' R X \<longleftrightarrow>
     X' \<subseteq> X \<union> {MM_Next (MS_Mem ms)..}
     \<and> (\<forall>rg \<in> R'. rg \<in> R \<or> ptr_in {MM_Next (MS_Mem ms)..} (fst rg))"

(* What the mutable cells reach: the blocks that the frames own. (A mutable
   cell reaches heap blocks only, mut_owned.) *)
definition mut_reach :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> nat set" where
  "mut_reach fm st ms =
     (\<Union>a \<in> FM_Mut fm. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a))"

lemma mut_reach_stack [simp]: "mut_reach fm st (ms \<lparr> MS_Stack := s \<rparr>) = mut_reach fm st ms"
  unfolding mut_reach_def by simp

lemma mut_reachI:
  "a \<in> FM_Mut fm \<Longrightarrow> b \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
   \<Longrightarrow> b \<in> mut_reach fm st ms"
  unfolding mut_reach_def by blast

lemma mut_reachE:
  assumes "b \<in> mut_reach fm st ms"
  obtains a where "a \<in> FM_Mut fm"
    and "b \<in> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
  using assms unfolding mut_reach_def by blast

(* What a statement or a call does not lose, from the state (fm, st, ms) in
   which it starts to the state (fm', st', ms') in which it ends.

    - A mutable cell that was made since the start is an owner of the Core
      state (IS_Owned: the cell of a `var` declaration that was executed).
      So when its scope is left, Core has checked that it holds no
      allocated value (leave_scope), and it reaches no block.
    - A cell that was an owner is one still.
    - When the simulation is tight, the blocks are accounted for (acct,
      MiniCExec.thy): a block that is live at the end, and that either was
      not live at the start or was reached by a mutable cell then, is on
      the stack list of the current scope or is reached by a mutable cell
      now. So no block was lost: one that the statements allocated is freed
      by the scope or owned by a cell, and one that a cell owned was freed
      or is still owned by a cell.

   The clause is stated from the start state, so that no claim needs a
   premise for it; two of them compose (leak_step_trans). *)
definition leak_step :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState
                          \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "leak_step fm st ms fm' st' ms' \<longleftrightarrow>
     (\<forall>a \<in> FM_Mut fm'. length (IS_Store st) \<le> a \<longrightarrow> a |\<in>| IS_Owned st')
     \<and> (\<forall>a < length (IS_Store st). a |\<in>| IS_Owned st \<longrightarrow> a |\<in>| IS_Owned st')
     \<and> (tight \<longrightarrow> acct (mut_reach fm st ms) ms (mut_reach fm' st' ms') ms')"

lemma leak_stepI:
  assumes "\<And>a. a \<in> FM_Mut fm' \<Longrightarrow> length (IS_Store st) \<le> a \<Longrightarrow> a |\<in>| IS_Owned st'"
    and "\<And>a. a < length (IS_Store st) \<Longrightarrow> a |\<in>| IS_Owned st \<Longrightarrow> a |\<in>| IS_Owned st'"
    and "tight \<Longrightarrow> acct (mut_reach fm st ms) ms (mut_reach fm' st' ms') ms'"
  shows "leak_step fm st ms fm' st' ms'"
  unfolding leak_step_def using assms by blast

lemma leak_stepD:
  assumes "leak_step fm st ms fm' st' ms'"
  shows ls_new: "\<And>a. a \<in> FM_Mut fm' \<Longrightarrow> length (IS_Store st) \<le> a \<Longrightarrow> a |\<in>| IS_Owned st'"
    and ls_old: "\<And>a. a < length (IS_Store st) \<Longrightarrow> a |\<in>| IS_Owned st \<Longrightarrow> a |\<in>| IS_Owned st'"
    and ls_acct: "tight \<Longrightarrow> acct (mut_reach fm st ms) ms (mut_reach fm' st' ms') ms'"
  using assms unfolding leak_step_def by blast+

(* The start state is read through its memory, its store and its owners,
   and not through its stack list. *)
lemma leak_step_stack [simp]:
  "leak_step fm st (ms \<lparr> MS_Stack := s \<rparr>) fm' st' ms' = leak_step fm st ms fm' st' ms'"
  unfolding leak_step_def by simp

(* Two steps. *)
lemma leak_step_trans:
  assumes 1: "leak_step fm st ms fm1 st1 ms1" and 2: "leak_step fm1 st1 ms1 fm2 st2 ms2"
    and fk: "fm_kept fm1 fm2 (length (IS_Store st1))" and len: "length (IS_Store st) \<le> length (IS_Store st1)"
    and stk: "set (MS_Stack ms1) \<subseteq> set (MS_Stack ms2)"
  shows "leak_step fm st ms fm2 st2 ms2"
proof (rule leak_stepI)
  fix a assume a: "a \<in> FM_Mut fm2" and la: "length (IS_Store st) \<le> a"
  show "a |\<in>| IS_Owned st2"
  proof (cases "length (IS_Store st1) \<le> a")
    case True
    then show ?thesis by (rule ls_new[OF 2 a])
  next
    case False
    then have lt: "a < length (IS_Store st1)" by simp
    with fk a have "a \<in> FM_Mut fm1" unfolding fm_kept_def by blast
    from ls_new[OF 1 this la] have "a |\<in>| IS_Owned st1" .
    then show ?thesis by (rule ls_old[OF 2 lt])
  qed
next
  fix a assume lt: "a < length (IS_Store st)" and o: "a |\<in>| IS_Owned st"
  from lt len have lt1: "a < length (IS_Store st1)" by simp
  show "a |\<in>| IS_Owned st2" by (rule ls_old[OF 2 lt1 ls_old[OF 1 lt o]])
next
  assume t: tight
  show "acct (mut_reach fm st ms) ms (mut_reach fm2 st2 ms2) ms2"
    by (rule acct_trans[OF ls_acct[OF 1 t] ls_acct[OF 2 t] stk])
qed

(* What the mutable cells reach is the same in a later state that keeps the
   footprint. *)
lemma mut_reach_keeps:
  assumes fr: "frame_rel cg fm st ms" and k: "keeps (FM_Foot fm) ms ms'"
  shows "mut_reach fm st ms' = mut_reach fm st ms"
proof -
  have "cell_reach genv enc (MS_Mem ms') (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)
        = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)"
    if a: "a \<in> FM_Mut fm" for a
  proof -
    note M = mut_ownedD[OF fr_owned[OF fr] a]
    show ?thesis
      by (rule cell_reach_frame[OF keeps_agree[OF k] foot_ok_cell[OF fr_foot[OF fr] M(1) M(2)]
            foot_ok_cell_reach[OF fr_foot[OF fr] M(1) M(2)]])
  qed
  then show ?thesis unfolding mut_reach_def by simp
qed

(* A step that leaves the Core state and the frame map alone and keeps the
   footprint loses nothing, if every block that is new is on the stack
   list: the cells reach what they reached. *)
lemma leak_step_keeps:
  assumes fr: "frame_rel cg fm st ms" and k: "keeps (FM_Foot fm) ms ms'"
    and nos: "tight \<Longrightarrow> new_on_stack ms ms'"
  shows "leak_step fm st ms fm st ms'"
proof (rule leak_stepI)
  fix a assume "a \<in> FM_Mut fm" and "length (IS_Store st) \<le> a"
  with mut_len[OF fr_owned[OF fr]] show "a |\<in>| IS_Owned st" by fastforce
next
  assume t: tight
  have "mut_reach fm st ms' = mut_reach fm st ms" by (rule mut_reach_keeps[OF fr k])
  then show "acct (mut_reach fm st ms) ms (mut_reach fm st ms') ms'"
    using new_on_stack_acct_same[OF nos[OF t]] by simp
qed

(* The statements of a term lose nothing (mext). *)
lemma leak_step_mext:
  assumes fr: "frame_rel cg fm st ms" and mx: "mext ms ms'"
  shows "leak_step fm st ms fm st ms'"
  by (rule leak_step_keeps[OF fr mextw_keeps[OF mx fr_foot_below[OF fr]] mextw_new[OF mx]])

lemma leak_step_refl: "frame_rel cg fm st ms \<Longrightarrow> leak_step fm st ms fm st ms"
  by (rule leak_step_mext) simp_all

(* A mutable cell whose value is not allocated reaches no block. *)
lemma mut_unalloc_reach:
  assumes fr: "frame_rel cg fm st ms" and a: "a \<in> FM_Mut fm"
    and na: "\<not> is_allocated ea (IS_Store st ! a)"
  shows "cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) = {}"
proof -
  note M = mut_ownedD[OF fr_owned[OF fr] a]
  from cells_rep_cell[OF fr_cells[OF fr] M(1) M(2)] obtain bs where
    rb: "region_bytes genv enc (MS_Mem ms) (FM_Typing fm ! a) (FM_Regions fm ! a) = Some bs"
    and rp: "rep_val genv enc hmap (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bs"
    unfolding cell_rep_def by blast
  have "reach_blocks genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) bs = {}"
    by (rule unallocated_reach_empty[OF venc genv_wf rp cell_typed[OF fr M(1)] M(3) na])
  then show ?thesis unfolding cell_reach_def rb by simp
qed

(* The conclusion of the two statement claims, for a statement or a list
   lowered to S with the new environment cg' and run by Core to res.

   The statements run to a normal outcome if Core continues, and to
   MO_Return if Core returns, handing the value back as the function's
   RetKind says. In both cases the relation and the statement invariant
   hold again, for the state that Core gives: for the environment after the
   statement if Core continues, and for some environment if it returns (a
   return leaves the rest of a list undone, so the generator's final
   environment describes more variables than the state has). The store
   has not become shorter (a scope that is left drops the cells it made,
   not older ones), and the frame map is kept for the cells that existed
   before (fm_kept): a declaration adds a cell with its type and region, a
   scope exit drops cells. A heap block that is new to the frame map is a
   new block. And nothing was lost (leak_step, above).

   The frame clause says what the statements did to the memory that existed
   before: they wrote only inside the frame's write set, and the return
   buffer (a `return` in a function that returns through one). And the
   write set has not grown, except by new blocks (wr_le). *)
definition stmt_post :: "CGEnv \<Rightarrow> CGState \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> MStmt list
                          \<Rightarrow> 'w ExecResult \<Rightarrow> bool" where
  "stmt_post cg' s' fm st ms S res \<longleftrightarrow>
     (\<exists>ms' out fm'.
        runs ctx ms S ms' out \<and> names_ok ms' s'
        \<and> ext_frame (frame_R fm st ms \<union> ret_range cg' fm st) (frame_X fm st ms) ms ms'
        \<and> fm_kept fm fm' (length (IS_Store st))
        \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
        \<and> leak_step fm st ms fm' (result_state res) ms'
        \<and> (case res of
             Continue st' \<Rightarrow> out = MO_Normal \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> frame_rel cg' fm' st' ms' \<and> stmt_inv cg' fm' st' ms'
                    \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
           | Return st' v \<Rightarrow>
               (\<exists>mv cg''. out = MO_Return mv \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> CG_Ret cg'' = CG_Ret cg'
                    \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')
                    \<and> frame_rel cg'' fm' st' ms' \<and> stmt_inv cg'' fm' st' ms'
                    \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
                    \<and> ret_ok cg'' fm' st' ms' v mv)))"

(* The statement claims. *)
definition stmt_sim :: "nat \<Rightarrow> CoreStatement \<Rightarrow> bool" where
  "stmt_sim fuel stmt \<longleftrightarrow>
    (\<forall>cg s S cg' s' fm (st :: 'w InterpState) ms env' res.
       lower_stmt cg stmt s = Inr ((S, cg'), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> stmt_inv cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       TE_ProofGoal (CG_TyEnv cg) = None \<longrightarrow>
       core_statement_type (CG_TyEnv cg) NotGhost stmt = Some env' \<longrightarrow>
       core_statement_ghost_free stmt \<longrightarrow> stmt_szok cg st stmt \<longrightarrow>
       interp_statement d fuel st stmt = Inr res \<longrightarrow>
       stmt_post cg' s' fm st ms S res)"

definition stmts_sim :: "nat \<Rightarrow> CoreStatement list \<Rightarrow> bool" where
  "stmts_sim fuel stmts \<longleftrightarrow>
    (\<forall>cg s S cg' s' fm (st :: 'w InterpState) ms env' res.
       lower_stmts cg stmts s = Inr ((S, cg'), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> stmt_inv cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       TE_ProofGoal (CG_TyEnv cg) = None \<longrightarrow>
       core_statement_list_type (CG_TyEnv cg) NotGhost stmts = Some env' \<longrightarrow>
       core_statement_list_ghost_free stmts \<longrightarrow> stmts_szok cg st stmts \<longrightarrow>
       interp_statement_list d fuel st stmts = Inr res \<longrightarrow>
       stmt_post cg' s' fm st ms S res)"

(* The call claim for the two call statements. Against call_sim: the callee
   may have ref parameters, the statement invariant of the caller is a
   premise (a ref argument is a location that the caller can write, inside
   its write set and apart from what it protects), and the conclusion is
   that of a statement that continues: the frame clause with the caller's
   write set, and the caller's relation and invariant for the state that
   Core's call returns, under a frame map that differs from the caller's in
   the footprint and the heap blocks, with a write set that has not grown
   but by new blocks. The environment is the caller's: a call declares
   temporaries only. The result is as in call_sim. Nothing was lost
   (leak_step). *)
definition call_stmt_sim :: "nat \<Rightarrow> string \<Rightarrow> CoreType list \<Rightarrow> CoreTerm list \<Rightarrow> bool" where
  "call_stmt_sim fuel f tys args \<longleftrightarrow>
    (\<forall>cg s S res s' fm (st :: 'w InterpState) ms info st' v.
       lower_call cg f tys args s = Inr ((S, res), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> stmt_inv cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info \<longrightarrow>
       call_args_typed (CG_TyEnv cg) info tys args \<longrightarrow>
       list_all is_complete_type tys \<longrightarrow> list_all (is_runtime_type (CG_TyEnv cg)) tys \<longrightarrow>
       (\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)) \<longrightarrow>
       (\<forall>t \<in> set args. term_szok cg st t) \<longrightarrow> (\<forall>ty \<in> set tys. szok st ty) \<longrightarrow>
       szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) \<longrightarrow>
       callok st (f, tys) \<longrightarrow>
       interp_function_call d fuel st f tys args = Inr (st', v) \<longrightarrow>
       (\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> leak_step fm st ms fm' st' ms'))"


section \<open>Introduction and elimination\<close>

lemma term_simI:
  assumes "\<And>cg s S e s' fm (st :: 'w InterpState) ms ty v.
       lower_term cg tm s = Inr ((S, e), s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       core_term_type (CG_TyEnv cg) NotGhost tm = Some ty \<Longrightarrow> term_szok cg st tm \<Longrightarrow>
       interp_term d fuel st tm = Inr v \<Longrightarrow>
       \<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
  shows "term_sim fuel tm"
  unfolding term_sim_def using assms by blast

lemma term_simD:
  assumes "term_sim fuel tm" and "lower_term cg tm s = Inr ((S, e), s')"
    and "frame_rel cg fm st ms" and "names_ok ms s"
    and "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty" and "term_szok cg st tm"
    and "interp_term d fuel st tm = Inr v"
  obtains ms' where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
  using assms unfolding term_sim_def by blast

lemma term_sim_ownI:
  assumes "\<And>cg s S e s' fm (st :: 'w InterpState) ms ty v.
       lower_term cg tm s = Inr ((S, e), s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       core_term_type (CG_TyEnv cg) NotGhost tm = Some ty \<Longrightarrow> term_szok cg st tm \<Longrightarrow>
       interp_term d fuel st tm = Inr v \<Longrightarrow>
       \<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v
              \<and> (scalar_ty ty = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
  shows "term_sim_own fuel tm"
  unfolding term_sim_own_def using assms by blast

lemma term_sim_ownD:
  assumes "term_sim_own fuel tm" and "lower_term cg tm s = Inr ((S, e), s')"
    and "frame_rel cg fm st ms" and "names_ok ms s"
    and "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty" and "term_szok cg st tm"
    and "interp_term d fuel st tm = Inr v"
  obtains ms' where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
    and "scalar_ty ty = None \<Longrightarrow>
           \<exists>q. eval_expr enc ms' e = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v"
proof -
  from assms(1)[unfolded term_sim_own_def, rule_format, OF assms(2-7)] obtain ms' where
    A: "runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
        \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v
        \<and> (scalar_ty ty = None \<longrightarrow>
           (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))" ..
  show thesis
  proof (rule that[of ms'])
    show "runs ctx ms S ms' MO_Normal" using A by simp
    show "mext ms ms'" using A by simp
    show "names_ok ms' s'" using A by simp
    show "res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v" using A by simp
    show "\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v"
      if "scalar_ty ty = None" using A that by simp
  qed
qed

lemma term_sim_own_term: "term_sim_own fuel tm \<Longrightarrow> term_sim fuel tm"
  unfolding term_sim_own_def term_sim_def by blast

lemma terms_simI:
  assumes "\<And>cg s rs s' fm (st :: 'w InterpState) ms tys vs.
       cg_mapM (lower_term cg) tms s = Inr (rs, s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       list_all2 (\<lambda>tm ty. core_term_type (CG_TyEnv cg) NotGhost tm = Some ty) tms tys \<Longrightarrow>
       (\<forall>tm \<in> set tms. term_szok cg st tm) \<Longrightarrow>
       interp_term_list d fuel st tms = Inr vs \<Longrightarrow>
       \<exists>ms'. runs ctx ms (concat (map fst rs)) ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> length rs = length tms \<and> length vs = length tms
              \<and> (\<forall>i < length tms.
                    res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (snd (rs ! i)) (tys ! i) (vs ! i))"
  shows "terms_sim fuel tms"
  unfolding terms_sim_def using assms by blast

lemma terms_simD:
  assumes "terms_sim fuel tms" and "cg_mapM (lower_term cg) tms s = Inr (rs, s')"
    and "frame_rel cg fm st ms" and "names_ok ms s"
    and "list_all2 (\<lambda>tm ty. core_term_type (CG_TyEnv cg) NotGhost tm = Some ty) tms tys"
    and "\<forall>tm \<in> set tms. term_szok cg st tm"
    and "interp_term_list d fuel st tms = Inr vs"
  obtains ms' where "runs ctx ms (concat (map fst rs)) ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "length rs = length tms" and "length vs = length tms"
    and "\<And>i. i < length tms \<Longrightarrow>
           res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' (snd (rs ! i)) (tys ! i) (vs ! i)"
  using assms unfolding terms_sim_def by blast

lemma place_simI:
  assumes "\<And>cg s S a s' fm (st :: 'w InterpState) ms ty v.
       lower_addr cg tm s = Inr ((S, a), s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       core_term_type (CG_TyEnv cg) NotGhost tm = Some ty \<Longrightarrow> term_szok cg st tm \<Longrightarrow>
       interp_term d fuel st tm = Inr v \<Longrightarrow>
       \<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v
              \<and> (\<not> is_lvalue tm \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' a = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
  shows "place_sim fuel tm"
  unfolding place_sim_def using assms by blast

lemma place_simD:
  assumes "place_sim fuel tm" and "lower_addr cg tm s = Inr ((S, a), s')"
    and "frame_rel cg fm st ms" and "names_ok ms s"
    and "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty" and "term_szok cg st tm"
    and "interp_term d fuel st tm = Inr v"
  obtains ms' where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "place_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' a ty v"
    and "\<not> is_lvalue tm \<Longrightarrow>
           \<exists>q. eval_expr enc ms' a = Some (MV_Ptr q) \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v"
  using assms unfolding place_sim_def by blast

lemma lvalue_simI:
  assumes "\<And>cg s S a s' fm (st :: 'w InterpState) ms ty w adr path v.
       lower_addr cg tm s = Inr ((S, a), s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       core_term_type (CG_TyEnv cg) NotGhost tm = Some ty \<Longrightarrow> term_szok cg st tm \<Longrightarrow>
       interp_lvalue d fuel w st tm = Inr (adr, path) \<Longrightarrow>
       get_value_at_path (IS_Store st ! adr) path = Inr v \<Longrightarrow>
       \<exists>ms' q. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> adr < length (IS_Store st)
              \<and> stable (FM_Foot fm \<union> new_blocks ms ms') ms' a
              \<and> eval_expr enc ms' a = Some (MV_Ptr q)
              \<and> lv_place (FM_Foot fm \<union> new_blocks ms ms') fm ms' adr path q"
  shows "lvalue_sim fuel tm"
  unfolding lvalue_sim_def using assms by blast

lemma lvalue_simD:
  assumes "lvalue_sim fuel tm" and "lower_addr cg tm s = Inr ((S, a), s')"
    and "frame_rel cg fm st ms" and "names_ok ms s"
    and "core_term_type (CG_TyEnv cg) NotGhost tm = Some ty" and "term_szok cg st tm"
    and "interp_lvalue d fuel w st tm = Inr (adr, path)"
    and "get_value_at_path (IS_Store st ! adr) path = Inr v"
  obtains ms' q where "runs ctx ms S ms' MO_Normal" and "mext ms ms'" and "names_ok ms' s'"
    and "adr < length (IS_Store st)"
    and "stable (FM_Foot fm \<union> new_blocks ms ms') ms' a"
    and "eval_expr enc ms' a = Some (MV_Ptr q)"
    and "lv_place (FM_Foot fm \<union> new_blocks ms ms') fm ms' adr path q"
  using assms unfolding lvalue_sim_def by blast

lemma call_simI:
  assumes "\<And>cg s S res s' fm (st :: 'w InterpState) ms info st' v.
       lower_call cg f tys args s = Inr ((S, res), s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info \<Longrightarrow>
       call_args_typed (CG_TyEnv cg) info tys args \<Longrightarrow>
       list_all is_complete_type tys \<Longrightarrow> list_all (is_runtime_type (CG_TyEnv cg)) tys \<Longrightarrow>
       list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info) \<Longrightarrow>
       \<forall>t \<in> set args. term_szok cg st t \<Longrightarrow> \<forall>ty \<in> set tys. szok st ty \<Longrightarrow>
       szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) \<Longrightarrow>
       callok st (f, tys) \<Longrightarrow>
       interp_function_call d fuel st f tys args = Inr (st', v) \<Longrightarrow>
       \<exists>ms'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame {} {} ms ms' \<and> IS_World st' = MS_World ms'
              \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> (tight \<longrightarrow> new_on_stack ms ms')"
  shows "call_sim fuel f tys args"
  unfolding call_sim_def by (intro allI impI assms)

lemma call_simD:
  assumes "call_sim fuel f tys args" and "lower_call cg f tys args s = Inr ((S, res), s')"
    and "frame_rel cg fm st ms" and "names_ok ms s"
    and "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and "call_args_typed (CG_TyEnv cg) info tys args"
    and "list_all is_complete_type tys" and "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and "list_all (\<lambda>(_, vor, _). vor = Var) (FI_TmArgs info)"
    and "\<forall>t \<in> set args. term_szok cg st t" and "\<forall>ty \<in> set tys. szok st ty"
    and "szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
    and "callok st (f, tys)"
    and "interp_function_call d fuel st f tys args = Inr (st', v)"
  obtains ms' where "runs ctx ms S ms' MO_Normal" and "names_ok ms' s'"
    and "ext_frame {} {} ms ms'" and "IS_World st' = MS_World ms'"
    and "call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
           (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v"
    and "tight \<longrightarrow> new_on_stack ms ms'"
proof -
  from assms(1)[unfolded call_sim_def, rule_format, OF assms(2-9) assms(10)[rule_format] assms(11)[rule_format]
         assms(12-14)]
  obtain ms' where
    A: "runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
        \<and> ext_frame {} {} ms ms' \<and> IS_World st' = MS_World ms'
        \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
              (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
        \<and> (tight \<longrightarrow> new_on_stack ms ms')" ..
  show thesis by (rule that[of ms']) (use A in blast)+
qed

lemma call_stmt_simI:
  assumes "\<And>cg s S res s' fm (st :: 'w InterpState) ms info st' v.
       lower_call cg f tys args s = Inr ((S, res), s') \<Longrightarrow>
       frame_rel cg fm st ms \<Longrightarrow> stmt_inv cg fm st ms \<Longrightarrow> names_ok ms s \<Longrightarrow>
       fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info \<Longrightarrow>
       call_args_typed (CG_TyEnv cg) info tys args \<Longrightarrow>
       list_all is_complete_type tys \<Longrightarrow> list_all (is_runtime_type (CG_TyEnv cg)) tys \<Longrightarrow>
       \<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i) \<Longrightarrow>
       \<forall>t \<in> set args. term_szok cg st t \<Longrightarrow> \<forall>ty \<in> set tys. szok st ty \<Longrightarrow>
       szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) \<Longrightarrow>
       callok st (f, tys) \<Longrightarrow>
       interp_function_call d fuel st f tys args = Inr (st', v) \<Longrightarrow>
       \<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> leak_step fm st ms fm' st' ms'"
  shows "call_stmt_sim fuel f tys args"
  unfolding call_stmt_sim_def by (intro allI impI) (rule assms; assumption)

lemma call_stmt_simD:
  assumes "call_stmt_sim fuel f tys args" and "lower_call cg f tys args s = Inr ((S, res), s')"
    and "frame_rel cg fm st ms" and "stmt_inv cg fm st ms" and "names_ok ms s"
    and "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and "call_args_typed (CG_TyEnv cg) info tys args"
    and "list_all is_complete_type tys" and "list_all (is_runtime_type (CG_TyEnv cg)) tys"
    and "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)"
    and "\<forall>t \<in> set args. term_szok cg st t" and "\<forall>ty \<in> set tys. szok st ty"
    and "szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
    and "callok st (f, tys)"
    and "interp_function_call d fuel st f tys args = Inr (st', v)"
  shows "\<exists>ms' fm'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (frame_R fm st ms) (frame_X fm st ms) ms ms'
              \<and> fm_kept fm fm' (length (IS_Store st))
              \<and> FM_Heap fm' \<subseteq> FM_Heap fm \<union> new_blocks ms ms'
              \<and> frame_rel cg fm' st' ms' \<and> stmt_inv cg fm' st' ms'
              \<and> wr_le ms (frame_R fm' st' ms') (frame_X fm' st' ms') (frame_R fm st ms) (frame_X fm st ms)
              \<and> call_res_ok (FM_Foot fm' \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v
              \<and> leak_step fm st ms fm' st' ms'"
  by (rule assms(1)[unfolded call_stmt_sim_def, rule_format,
        OF assms(2-9) assms(10)[rule_format] assms(11)[rule_format] assms(12)[rule_format] assms(13-15)])

end

end
