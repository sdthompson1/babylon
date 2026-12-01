theory SimClaims
  imports SimRelBind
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
   statement and call claims are stated here and not proved: they are
   provisional, and stages 6b and 6c may revise them. The call claim is
   used in 6a, as an assumption, by the case of a call inside a term. *)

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
   and a ref argument evaluate the term as an rvalue too. *)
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
              \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms')
                    (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q))"


section \<open>What a statement or a call leaves alone\<close>

(* The frame clause of the statement and call claims, on the MiniC side. A
   term writes only blocks it allocated (mext). A statement or a call also
   writes cells and frees and allocates heap blocks, so its frame clause
   has two parameters: the byte ranges R that may be written, and the
   blocks X that may be changed in any way, freed included. Outside them,
   every block that was live is live with the same bytes, a dead block
   stays dead, the globals and the old variable bindings are kept, and the
   stack list grew by live blocks that are new. The world may change. *)
definition frame_kept :: "(MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> MMem \<Rightarrow> MMem \<Rightarrow> bool" where
  "frame_kept R X mem mem' \<longleftrightarrow>
     (\<forall>b data. fmlookup (MM_Blocks mem) b = Some data \<longrightarrow> b \<notin> X \<longrightarrow>
        (\<exists>data'. fmlookup (MM_Blocks mem') b = Some data' \<and> length data' = length data
           \<and> (\<forall>k < length data.
                 (\<forall>(p, n) \<in> R. \<forall>ofs. p = MP_Addr b ofs \<longrightarrow> \<not> (ofs \<le> k \<and> k < ofs + n))
                 \<longrightarrow> data' ! k = data ! k)))
     \<and> (\<forall>b < MM_Next mem. fmlookup (MM_Blocks mem) b = None \<longrightarrow> fmlookup (MM_Blocks mem') b = None)"

definition ext_frame :: "(MPtr \<times> nat) set \<Rightarrow> nat set \<Rightarrow> 'w MState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "ext_frame R X ms ms' \<longleftrightarrow>
     MS_Globals ms' = MS_Globals ms \<and> vars_le ms ms'
     \<and> MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')
     \<and> frame_kept R X (MS_Mem ms) (MS_Mem ms')
     \<and> (\<exists>new. MS_Stack ms' = new @ MS_Stack ms \<and> distinct new
          \<and> (\<forall>b \<in> set new. MM_Next (MS_Mem ms) \<le> b \<and> b < MM_Next (MS_Mem ms')
                \<and> fmlookup (MM_Blocks (MS_Mem ms')) b \<noteq> None))
     \<and> (mem_wf (MS_Mem ms) \<longrightarrow> mem_wf (MS_Mem ms'))"

(* With nothing to write and the world unchanged, this is what a term does. *)
lemma ext_frame_mext:
  assumes "ext_frame {} {} ms ms'" and "MS_World ms' = MS_World ms"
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
    unfolding mextw_def using gl assms(2) vl nx stk wf by (simp add: same)
qed

(* The region of a cell, as a byte range, and the regions and the reachable
   blocks of a set of cells. *)
definition cell_range :: "FrameMap \<Rightarrow> nat \<Rightarrow> MPtr \<times> nat" where
  "cell_range fm a = (region_ptr (FM_Regions fm ! a), gsz genv enc (FM_Typing fm ! a))"

definition cells_reach :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> nat set \<Rightarrow> nat set" where
  "cells_reach fm st ms W =
     (\<Union>a \<in> W. cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a))"


section \<open>Calls\<close>

(* The cells that the ref arguments of a call are based on. *)
definition ref_roots :: "'w InterpState \<Rightarrow> FunInfo \<Rightarrow> CoreTerm list \<Rightarrow> nat set" where
  "ref_roots st info args =
     {a. \<exists>i path fuel. i < length args \<and> fst (snd (FI_TmArgs info ! i)) = Ref
           \<and> interp_lvalue d fuel True st (args ! i) = Inr (a, path)}"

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

(* The call claim (provisional; stage 6c). The typing of the call is taken
   apart, as in the match compiler's call_sim, so that the claim serves a
   pure call inside a term and an impure call in a statement.

   The call's statements declare the return buffer or the result variable,
   evaluate the arguments and execute the MS_Call. Afterwards the relation
   holds between the state that Core returns and the MiniC state, with a
   frame map that differs from the old one in the footprint only (the
   caller's store has the same cells: restore_scope cuts the callee's
   off). On the MiniC side the call may have written the cells that its ref
   arguments are based on, and changed, freed or replaced the heap blocks
   that those cells reach; nothing else that existed before.

   For a call with no ref parameter (every call inside a term), that frame
   clause and the equal worlds give mext (ext_frame_mext), which is what
   the term claim needs.

   The clause is at the granularity of whole cells, which is enough for
   what it is used for: the caller's own cells are described by the
   relation in the conclusion, and the frame clause protects the blocks
   that are not cells (pending temporaries). *)
definition call_sim :: "nat \<Rightarrow> string \<Rightarrow> CoreType list \<Rightarrow> CoreTerm list \<Rightarrow> bool" where
  "call_sim fuel f tys args \<longleftrightarrow>
    (\<forall>cg s S res s' fm (st :: 'w InterpState) ms info st' v.
       lower_call cg f tys args s = Inr ((S, res), s') \<longrightarrow>
       frame_rel cg fm st ms \<longrightarrow> names_ok ms s \<longrightarrow>
       fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info \<longrightarrow>
       call_args_typed (CG_TyEnv cg) info tys args \<longrightarrow>
       (\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)) \<longrightarrow>
       (\<forall>t \<in> set args. term_szok cg st t) \<longrightarrow> (\<forall>ty \<in> set tys. szok st ty) \<longrightarrow>
       szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) \<longrightarrow>
       interp_function_call d fuel st f tys args = Inr (st', v) \<longrightarrow>
       (\<exists>ms' F'. runs ctx ms S ms' MO_Normal \<and> names_ok ms' s'
              \<and> ext_frame (cell_range fm ` ref_roots st info args)
                          (cells_reach fm st ms (ref_roots st info args)) ms ms'
              \<and> FM_Foot fm \<subseteq> F' \<and> F' \<subseteq> FM_Foot fm \<union> new_blocks ms ms'
              \<and> frame_rel cg (fm \<lparr> FM_Foot := F' \<rparr>) st' ms'
              \<and> call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
                    (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v))"


section \<open>Statements\<close>

(* The places that the frame can write at a statement boundary: its own
   mutable locals, whole; and the targets of its refs (ref parameters and
   ref locals), each a place of the reference's path with the blocks that
   the value there reaches. A reference whose path is not valid at the
   moment has no entry: using it is a RuntimeError in Core. *)
definition frame_writes :: "FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> (MPtr \<times> nat \<times> nat set) set" where
  "frame_writes fm st ms =
     {(q, n, X). \<exists>x a. fmlookup (IS_Locals st) x = Some a \<and> x |\<notin>| IS_ConstLocals st
                  \<and> (q, n) = cell_range fm a
                  \<and> X = cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)}
     \<union> {(q, n, X). \<exists>x a path ty' v' bs'. fmlookup (IS_Refs st) x = Some (a, path)
                  \<and> place_of (FM_Foot fm) genv enc (MS_Mem ms) (FM_Typing fm ! a)
                       (region_ptr (FM_Regions fm ! a)) path q
                  \<and> type_at_path genv (FM_Typing fm ! a) path = Some ty' \<and> n = gsz genv enc ty'
                  \<and> get_value_at_path (IS_Store st ! a) path = Inr v'
                  \<and> mem_read (MS_Mem ms) q n = Some bs'
                  \<and> X = reach_blocks genv enc (MS_Mem ms) ty' v' bs'}"

(* The cells those places are in. *)
definition frame_write_cells :: "'w InterpState \<Rightarrow> nat set" where
  "frame_write_cells st =
     {a. (\<exists>x. fmlookup (IS_Locals st) x = Some a \<and> x |\<notin>| IS_ConstLocals st)
         \<or> (\<exists>x path. fmlookup (IS_Refs st) x = Some (a, path))}"

(* The invariant that holds between statements and not inside a term
   (provisional; stage 6b):
    - the cells that the frame can write are mutable cells (FM_Mut), which
      is where the relation has ownership (mut_owned);
    - every other cell of the store (the const cells of this frame and of
      its callers: by-value parameters and refs to read-only bases) shares
      nothing with what the frame can write: its region is apart from the
      place and in no block that the place reaches, and it reaches neither
      a block that the place reaches nor the block of the place. (Inside
      the body of `let x = a in ...` the cell of x is the place of a, which
      is why this is not part of frame_rel. A by-value parameter shares
      with the caller's storage, which the callee cannot write except
      through its ref parameters; the aliasing check of the call keeps
      those apart.) The conditions on reachable blocks are at the
      granularity of blocks, as reach_blocks is; a parameter of incomplete
      type T[] that is a view of part of a cell, passed next to a ref into
      another part of the same cell, needs byte ranges (stage 6c;
      DESIGN.md section 12.6);
    - the frame's blocks and cells are above its bases;
    - a function that returns through a buffer has the pointer ret$ to it:
      a writable region of the size of the return type, in a block older
      than the frame, that no cell and no global is in or reaches. *)
definition stmt_inv :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> bool" where
  "stmt_inv cg fm st ms \<longleftrightarrow>
     frame_write_cells st \<subseteq> FM_Mut fm
     \<and> (\<forall>a < length (IS_Store st). a \<notin> FM_Mut fm \<longrightarrow>
        (\<forall>(q, n, X) \<in> frame_writes fm st ms.
           ptr_regions_disjoint (cell_range fm a) (q, n)
           \<and> fst (FM_Regions fm ! a) \<notin> X
           \<and> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a) \<inter> X = {}
           \<and> \<not> ptr_in (cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a) (FM_Regions fm ! a)) q))
     \<and> FM_Base fm \<le> MM_Next (MS_Mem ms) \<and> FM_StoreBase fm \<le> length (IS_Store st)
     \<and> (CG_Ret cg = RK_Buf \<longrightarrow>
          (\<exists>r. FM_Ret fm = Some r \<and> fst r < FM_Base fm
              \<and> var_holds (FM_Foot fm) ms ret_param CTy_CharPtr (MV_Ptr (region_ptr r))
              \<and> ptr_range_ok (MS_Mem ms) (region_ptr r)
                   (gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))
              \<and> (\<forall>a < length (IS_Store st).
                    ptr_regions_disjoint (cell_range fm a)
                      (region_ptr r, gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))
                    \<and> fst r \<notin> cell_reach genv enc (MS_Mem ms) (FM_Typing fm ! a) (IS_Store st ! a)
                                   (FM_Regions fm ! a))
              \<and> (\<forall>g v. fmlookup (IS_Globals st) g = Some v \<longrightarrow> fst (FM_GRegion fm g) \<noteq> fst r)))"

(* How a function hands back the value v (the three RetKinds): as the MiniC
   return value; as nothing; or in the return buffer, with MO_Return None. *)
definition ret_ok :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreValue \<Rightarrow> MVal option \<Rightarrow> bool" where
  "ret_ok cg fm st ms v mv \<longleftrightarrow>
     (case CG_Ret cg of
        RK_Scalar cty \<Rightarrow> (\<exists>x. mv = Some x \<and> scalar_val hmap v = Some x \<and> val_has_ty x cty)
      | RK_Unit \<Rightarrow> mv = None
      | RK_Buf \<Rightarrow> mv = None
          \<and> (\<exists>r. FM_Ret fm = Some r
                 \<and> val_at {fst r} ms (region_ptr r) (ity st (TE_ReturnType (CG_TyEnv cg))) v))"

(* Every type of a statement fits at the actual sizes. *)
definition stmt_szok :: "CGEnv \<Rightarrow> 'w InterpState \<Rightarrow> CoreStatement \<Rightarrow> bool" where
  "stmt_szok cg st stmt \<longleftrightarrow> (\<exists>tys. stmt_types (CG_TyEnv cg) stmt = Some tys \<and> (\<forall>ty \<in> set tys. szok st ty))"

definition stmts_szok :: "CGEnv \<Rightarrow> 'w InterpState \<Rightarrow> CoreStatement list \<Rightarrow> bool" where
  "stmts_szok cg st stmts \<longleftrightarrow> (\<exists>tys. stmts_types (CG_TyEnv cg) stmts = Some tys \<and> (\<forall>ty \<in> set tys. szok st ty))"

(* The byte range of the return buffer, which a `return` writes. *)
definition ret_range :: "CGEnv \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> (MPtr \<times> nat) set" where
  "ret_range cg fm st =
     (case FM_Ret fm of
        None \<Rightarrow> {}
      | Some r \<Rightarrow> {(region_ptr r, gsz genv enc (ity st (TE_ReturnType (CG_TyEnv cg))))})"

(* What a statement keeps of the frame map: the function, the bases, the
   return region and the regions of the globals; and, for the n cells that
   existed before, the type, the region and whether the cell is mutable. *)
definition fm_kept :: "FrameMap \<Rightarrow> FrameMap \<Rightarrow> nat \<Rightarrow> bool" where
  "fm_kept fm fm' n \<longleftrightarrow>
     FM_Fun fm' = FM_Fun fm \<and> FM_Base fm' = FM_Base fm \<and> FM_StoreBase fm' = FM_StoreBase fm
     \<and> FM_Ret fm' = FM_Ret fm \<and> FM_GRegion fm' = FM_GRegion fm
     \<and> (\<forall>a < n. FM_Typing fm' ! a = FM_Typing fm ! a \<and> FM_Regions fm' ! a = FM_Regions fm ! a
                 \<and> (a \<in> FM_Mut fm' \<longleftrightarrow> a \<in> FM_Mut fm))"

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
   scope exit drops cells.

   The frame clause says what the statements did to the memory that existed
   before: they wrote only places that the frame can write, and the return
   buffer (a `return` in a function that returns through one). *)
definition stmt_post :: "CGEnv \<Rightarrow> CGState \<Rightarrow> FrameMap \<Rightarrow> 'w InterpState \<Rightarrow> 'w MState \<Rightarrow> MStmt list
                          \<Rightarrow> 'w ExecResult \<Rightarrow> bool" where
  "stmt_post cg' s' fm st ms S res \<longleftrightarrow>
     (\<exists>ms' out fm'.
        runs ctx ms S ms' out \<and> names_ok ms' s'
        \<and> ext_frame (cell_range fm ` frame_write_cells st \<union> ret_range cg' fm st)
                    (cells_reach fm st ms (frame_write_cells st)) ms ms'
        \<and> fm_kept fm fm' (length (IS_Store st))
        \<and> (case res of
             Continue st' \<Rightarrow> out = MO_Normal \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> frame_rel cg' fm' st' ms' \<and> stmt_inv cg' fm' st' ms'
           | Return st' v \<Rightarrow>
               (\<exists>mv cg''. out = MO_Return mv \<and> length (IS_Store st) \<le> length (IS_Store st')
                    \<and> CG_Ret cg'' = CG_Ret cg'
                    \<and> TE_ReturnType (CG_TyEnv cg'') = TE_ReturnType (CG_TyEnv cg')
                    \<and> frame_rel cg'' fm' st' ms' \<and> stmt_inv cg'' fm' st' ms'
                    \<and> ret_ok cg'' fm' st' ms' v mv)))"

(* The statement claims (provisional; stage 6b). *)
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
              \<and> place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms')
                    (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q"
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
    and "place_of (FM_Foot fm \<union> new_blocks ms ms') genv enc (MS_Mem ms')
           (FM_Typing fm ! adr) (region_ptr (FM_Regions fm ! adr)) path q"
  using assms unfolding lvalue_sim_def by blast

lemma call_simD:
  assumes "call_sim fuel f tys args" and "lower_call cg f tys args s = Inr ((S, res), s')"
    and "frame_rel cg fm st ms" and "names_ok ms s"
    and "fmlookup (TE_Functions (CG_TyEnv cg)) f = Some info"
    and "call_args_typed (CG_TyEnv cg) info tys args"
    and "\<forall>i < length args. fst (snd (FI_TmArgs info ! i)) = Ref \<longrightarrow> is_writable_lvalue (CG_TyEnv cg) (args ! i)"
    and "\<forall>t \<in> set args. term_szok cg st t" and "\<forall>ty \<in> set tys. szok st ty"
    and "szok st (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info))"
    and "interp_function_call d fuel st f tys args = Inr (st', v)"
  obtains ms' F' where "runs ctx ms S ms' MO_Normal" and "names_ok ms' s'"
    and "ext_frame (cell_range fm ` ref_roots st info args)
                   (cells_reach fm st ms (ref_roots st info args)) ms ms'"
    and "FM_Foot fm \<subseteq> F'" and "F' \<subseteq> FM_Foot fm \<union> new_blocks ms ms'"
    and "frame_rel cg (fm \<lparr> FM_Foot := F' \<rparr>) st' ms'"
    and "call_res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms ms' (FI_ReturnType info)
           (apply_subst (fmap_of_list (zip (FI_TyArgs info) tys)) (FI_ReturnType info)) res v"
  using assms unfolding call_sim_def by blast

end

end
