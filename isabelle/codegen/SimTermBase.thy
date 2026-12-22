theory SimTermBase
  imports SimClaims SimLower
begin

(* ========================================================================== *)
(* The simulation of terms: common steps                                      *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

(* The steps that the cases of the term simulation (SimTerm*.thy) share:
   declaring and filling a temporary, running a nested scope, carrying a
   result from the state after its statements to a later state, and
   storing a result into a buffer. *)


section \<open>MiniC: temporaries and scopes\<close>

(* A term's statements keep the blocks that existed before them. *)
lemma mext_keeps:
  assumes "mextt t ms ms'" and "F \<subseteq> {..<MM_Next (MS_Mem ms)}"
  shows "keeps F ms ms'"
  using mextw_keeps[OF assms] .

lemma mextw_mext_trans:
  assumes "mextwt t n ms1 ms2" and "mextwt t n ms2 ms3"
  shows "mextwt t n ms1 ms3"
  using mextw_trans'[OF assms] .

(* mext, weakened to an earlier starting point, composes. *)
lemma mext_weaken:
  assumes "mextt t ms1 ms2" and "n \<le> MM_Next (MS_Mem ms1)"
  shows "mextwt t n ms1 ms2"
  using mextw_mono[OF assms] .

lemma mext_next: "mextt t ms ms' \<Longrightarrow> MM_Next (MS_Mem ms) \<le> MM_Next (MS_Mem ms')"
  by (rule mextw_next)

(* A fresh scalar variable, declared and assigned. *)
lemma runs_decl_assign:
  assumes fresh: "MiniCSemantics.lookup_var ms x = None" and wf: "mem_wf (MS_Mem ms)"
    and venc: "valid_encoding (MC_Enc ctx)"
    and ev: "eval_expr (MC_Enc ctx) ms e = Some v" and ty: "val_has_ty v cty"
  obtains ms' where "runs ctx ms [MS_DeclScalar x cty, MS_Assign x e] ms' MO_Normal"
    and "mextt t ms ms'" and "MM_Next (MS_Mem ms') = Suc (MM_Next (MS_Mem ms))"
    and "MiniCSemantics.lookup_var ms' x = Some (MVar_Scalar cty (MM_Next (MS_Mem ms)))"
    and "\<And>y. y \<noteq> x \<Longrightarrow> MiniCSemantics.lookup_var ms' y = MiniCSemantics.lookup_var ms y"
    and "mem_read (MS_Mem ms') (MP_Addr (MM_Next (MS_Mem ms)) 0) (ty_width (MC_Enc ctx) cty)
         = Some (encode_val (MC_Enc ctx) v)"
    and "mem_load (MC_Enc ctx) (MS_Mem ms') cty (MP_Addr (MM_Next (MS_Mem ms)) 0) = Some v"
proof -
  let ?enc = "MC_Enc ctx"
  let ?b = "MM_Next (MS_Mem ms)"
  let ?ms1 = "declare_var ms x (MVar_Scalar cty) (ty_width ?enc cty)"
  have r1: "runs1 ctx ms (MS_DeclScalar x cty) ?ms1 MO_Normal" by (rule runs1_DeclScalar)
  have e1: "mextt t ms ?ms1" by (rule mext_declare[OF fresh])
  have ev1: "eval_expr ?enc ?ms1 e = Some v" by (rule eval_expr_mext[OF e1 wf ev])
  have lk1: "MiniCSemantics.lookup_var ?ms1 x = Some (MVar_Scalar cty ?b)" by (simp add: lookup_var_declare)
  have blk1: "fmlookup (MM_Blocks (MS_Mem ?ms1)) ?b = Some (replicate (ty_width ?enc cty) MB_Undef)"
    by (rule declare_var_block)
  have len: "length (encode_val ?enc v) = ty_width ?enc cty" by (rule length_encode_val[OF venc ty])
  have rd1: "mem_read (MS_Mem ?ms1) (MP_Addr ?b 0) (ty_width ?enc cty) = Some (replicate (ty_width ?enc cty) MB_Undef)"
    using blk1 by (simp add: mem_read_def)
  obtain m' where st: "mem_store ?enc (MS_Mem ?ms1) cty (MP_Addr ?b 0) v = Some m'"
    and wr: "mem_write (MS_Mem ?ms1) (MP_Addr ?b 0) (encode_val ?enc v) = Some m'"
    using mem_store_of_read[OF venc rd1 ty] by blast
  let ?ms2 = "?ms1 \<lparr> MS_Mem := m' \<rparr>"
  have av: "assign_var ?enc ?ms1 x v = Some ?ms2" by (rule assign_var_I[OF lk1 st])
  have r2: "runs1 ctx ?ms1 (MS_Assign x e) ?ms2 MO_Normal" by (rule runs1_Assign[OF ev1 av])
  have run: "runs ctx ms [MS_DeclScalar x cty, MS_Assign x e] ?ms2 MO_Normal"
    by (rule runs_Cons[OF r1 runs_single[OF r2]])
  have e2: "mextwt t ?b ?ms1 ?ms2" by (rule mextw_store[OF st]) simp
  have ext: "mextt t ms ?ms2" by (rule mextw_mext_trans[OF e1 e2])
  have nx: "MM_Next (MS_Mem ?ms2) = Suc ?b" using mem_write_next[OF wr] by simp
  have lk2: "MiniCSemantics.lookup_var ?ms2 x = Some (MVar_Scalar cty ?b)" using lk1 by simp
  have oth: "\<And>y. y \<noteq> x \<Longrightarrow> MiniCSemantics.lookup_var ?ms2 y = MiniCSemantics.lookup_var ms y"
    by (simp add: lookup_var_declare)
  have rd2: "mem_read (MS_Mem ?ms2) (MP_Addr ?b 0) (ty_width ?enc cty) = Some (encode_val ?enc v)"
    using mem_read_mem_write[OF wr] len by simp
  have ld2: "mem_load ?enc (MS_Mem ?ms2) cty (MP_Addr ?b 0) = Some v"
    using mem_load_mem_store[OF venc st] by simp
  show ?thesis by (rule that[OF run ext nx lk2 oth rd2 ld2])
qed

(* A fresh buffer, declared. *)
lemma runs_decl_buf:
  assumes fresh: "MiniCSemantics.lookup_var ms x = None"
    and sz: "eval_size (MC_Enc ctx) ms e = Some n" and nz: "n \<noteq> 0"
  shows "runs ctx ms [MS_DeclBuf x e] (declare_var ms x MVar_Buf n) MO_Normal"
    and "mextt t ms (declare_var ms x MVar_Buf n)"
  by (rule runs_single[OF runs1_DeclBuf[OF sz nz]]) (rule mext_declare[OF fresh])

(* A nested scope: the body runs with an empty stack list and may write
   blocks from n on; the exit frees what the body declared and puts the
   bindings back. *)
lemma runs_scope_mextw:
  assumes run: "runs ctx (ms \<lparr> MS_Stack := [] \<rparr>) S msj out"
    and ext: "mextwt t n (ms \<lparr> MS_Stack := [] \<rparr>) msj" and n: "n \<le> MM_Next (MS_Mem ms)"
  obtains ms' where "runs_scope ctx ms S ms' out" and "mextwt t n ms ms'"
    and "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
    and "MS_Stack ms' = MS_Stack ms"
    and "MM_Next (MS_Mem ms') = MM_Next (MS_Mem msj)"
    and "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow> fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem msj)) b"
proof -
  from mextw_scope_exit[OF ext n] obtain ms' where ex: "scope_exit ms msj = Some ms'"
    and e: "mextwt t n ms ms'" and loc: "MS_Locals ms' = MS_Locals ms" and stk: "MS_Stack ms' = MS_Stack ms"
    and nx: "MM_Next (MS_Mem ms') = MM_Next (MS_Mem msj)"
    and blk: "\<And>b. b < MM_Next (MS_Mem ms) \<Longrightarrow> fmlookup (MM_Blocks (MS_Mem ms')) b = fmlookup (MM_Blocks (MS_Mem msj)) b"
    by blast
  have rs: "runs_scope ctx ms S ms' out" by (rule runs_scope_I[OF run ex])
  have lv: "MiniCSemantics.lookup_var ms' = MiniCSemantics.lookup_var ms"
    by (rule lookup_var_cong[OF loc mextw_globals[OF e]])
  show ?thesis by (rule that[OF rs e lv stk nx blk])
qed


context codegen_sim
begin

section \<open>Results in later states\<close>

lemma foot_new_below:
  assumes "frame_rel cg fm st ms" and "mext ms ms1"
  shows "FM_Foot fm \<union> new_blocks ms ms1 \<subseteq> {..<MM_Next (MS_Mem ms1)}"
  using fr_foot_below[OF assms(1)] mext_next[OF assms(2)] by (auto simp: new_blocks_def)

(* What was established after the first of two runs holds after the
   second; what was established for the second alone holds for both. *)
lemma later_keeps:
  assumes "frame_rel cg fm st ms" and "mext ms ms1" and "mext ms1 ms2"
  shows "keeps (FM_Foot fm \<union> new_blocks ms ms1) ms1 ms2"
  by (rule mext_keeps[OF assms(3) foot_new_below[OF assms(1,2)]])

lemma later_sub1:
  assumes "mext ms ms1" and "mext ms1 ms2"
  shows "FM_Foot fm \<union> new_blocks ms ms1 \<subseteq> FM_Foot fm \<union> new_blocks ms ms2"
  using mext_next[OF assms(1)] mext_next[OF assms(2)] by (auto simp: new_blocks_def)

lemma later_sub2:
  assumes "mext ms ms1" and "mext ms1 ms2"
  shows "FM_Foot fm \<union> new_blocks ms1 ms2 \<subseteq> FM_Foot fm \<union> new_blocks ms ms2"
  using mext_next[OF assms(1)] mext_next[OF assms(2)] by (auto simp: new_blocks_def)

lemma res_ok_later:
  assumes "frame_rel cg fm st ms" and "mext ms ms1" and "mext ms1 ms2"
    and "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e ty v"
  shows "res_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 e ty v"
  by (rule res_ok_mono[OF res_ok_keeps[OF assms(4) later_keeps[OF assms(1-3)]] later_sub1[OF assms(2,3)]])

lemma res_ok_shift:
  assumes "mext ms ms1" and "mext ms1 ms2"
    and "res_ok (FM_Foot fm \<union> new_blocks ms1 ms2) st ms2 e ty v"
  shows "res_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 e ty v"
  by (rule res_ok_mono[OF assms(3) later_sub2[OF assms(1,2)]])

lemma place_ok_later:
  assumes "frame_rel cg fm st ms" and "mext ms ms1" and "mext ms1 ms2"
    and "place_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e ty v"
  shows "place_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 e ty v"
  by (rule place_ok_mono[OF place_ok_keeps[OF assms(4) later_keeps[OF assms(1-3)]] later_sub1[OF assms(2,3)]])

lemma place_ok_shift:
  assumes "mext ms ms1" and "mext ms1 ms2"
    and "place_ok (FM_Foot fm \<union> new_blocks ms1 ms2) st ms2 e ty v"
  shows "place_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 e ty v"
  by (rule place_ok_mono[OF assms(3) later_sub2[OF assms(1,2)]])

(* The relation's own footprint, seen from the end of a run. *)
lemma stable_foot_later:
  assumes "frame_rel cg fm st ms" and "mext ms ms1" and "stable (FM_Foot fm) ms e"
  shows "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 e"
    and "eval_expr enc ms1 e = eval_expr enc ms e"
proof -
  have k: "keeps (FM_Foot fm) ms ms1" by (rule mext_keeps[OF assms(2) fr_foot_below[OF assms(1)]])
  show "stable (FM_Foot fm \<union> new_blocks ms ms1) ms1 e"
    by (rule stable_mono[OF stable_keeps(1)[OF assms(3) k]]) simp
  show "eval_expr enc ms1 e = eval_expr enc ms e" by (rule stable_keeps(2)[OF assms(3) k])
qed

(* A term's statements leave the names in use in use. *)
lemma names_ok_mext_used:
  assumes "names_ok ms s" and "used_le s s'"
  shows "names_ok ms s'"
  by (rule names_ok_used_le[OF assms])


section \<open>The empty run\<close>

(* A term with no statements. *)
lemma term_res_nil:
  assumes "res_ok (FM_Foot fm) st ms e ty v" and "names_ok ms s"
  shows "\<exists>ms'. runs ctx ms [] ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v"
proof (intro exI[of _ ms] conjI)
  show "runs ctx ms [] ms MO_Normal" by simp
  show "mext ms ms" by simp
  show "names_ok ms s" by (rule assms(2))
  show "res_ok (FM_Foot fm \<union> new_blocks ms ms) st ms e ty v"
    by (rule res_ok_mono[OF assms(1)]) simp
qed

end

end
