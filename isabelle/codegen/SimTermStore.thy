theory SimTermStore
  imports SimTermBase
begin

(* ========================================================================== *)
(* The simulation of terms: storing a result                                  *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

(* The generator stores the result of a term in two ways: store_at writes it
   at an address (a field of a record temporary, the payload of a
   constructor, an element of an array literal), and temp_store writes it
   into a temporary of its own (the result of a Match, and the value that
   lower_addr materialises). In both the result is a value for a scalar
   static type and a place otherwise, and what is written is the bytes that
   represent the Core value at the instantiated type. This theory has one
   lemma for each, so that the cases do not take the two kinds of result
   apart themselves. *)

context codegen_sim
begin

section \<open>The bytes of a result\<close>

(* A result of either kind stands for bytes that represent the value: the
   encoding of the scalar, or what is read at the place. *)
lemma res_ok_bytes:
  assumes r: "res_ok F st ms e ty v" and vt: "value_has_type genv v (ity st ty)"
  obtains bs where "length bs = gsz genv enc (ity st ty)"
    and "rep_val genv enc hmap (MS_Mem ms) (ity st ty) v bs"
    and "reach_blocks genv enc (MS_Mem ms) (ity st ty) v bs \<subseteq> F"
    and "\<And>cty. scalar_ty ty = Some cty \<Longrightarrow>
           \<exists>mv. eval_expr enc ms e = Some mv \<and> val_has_ty mv cty \<and> bs = encode_val enc mv"
    and "scalar_ty ty = None \<Longrightarrow>
           \<exists>q. eval_expr enc ms e = Some (MV_Ptr q) \<and> ptr_in F q
               \<and> mem_read (MS_Mem ms) q (gsz genv enc (ity st ty)) = Some bs"
  sorry


section \<open>Storing at an address\<close>

(* store_at writes the bytes of the result at the destination, which is in a
   block b that the result does not depend on. The bytes represent the value
   in the memory after the write too. (What the write does to the rest of
   the state follows from mem_write: mextw_write, keeps_write,
   mem_read_after_write_sub.) *)
lemma runs_store_at:
  assumes fr: "frame_rel cg fm st ms"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and r: "res_ok F st ms e ty v" and vt: "value_has_type genv v (ity st ty)"
    and dst: "eval_expr enc ms dst = Some (MV_Ptr (MP_Addr b off))"
    and rng: "ptr_range_ok (MS_Mem ms) (MP_Addr b off) (gsz genv enc (ity st ty))"
    and bF: "b \<notin> F"
  obtains bs m' where "runs1 ctx ms (store_at cg ty dst e) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and "mem_write (MS_Mem ms) (MP_Addr b off) bs = Some m'"
    and "length bs = gsz genv enc (ity st ty)"
    and "rep_val genv enc hmap m' (ity st ty) v bs"
    and "reach_blocks genv enc m' (ity st ty) v bs \<subseteq> F"
  sorry


section \<open>Temporaries\<close>

(* The temporary that temp_for declares for a value of static type ty: a
   scalar variable or a buffer, in the block b, which is live and has room
   for the value at the instantiated type. *)
definition temp_var :: "'w InterpState \<Rightarrow> 'w MState \<Rightarrow> CoreType \<Rightarrow> string \<Rightarrow> nat \<Rightarrow> bool" where
  "temp_var st ms ty tmp b \<longleftrightarrow>
     MiniCSemantics.lookup_var ms tmp
       = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
     \<and> (\<exists>data. fmlookup (MM_Blocks (MS_Mem ms)) b = Some data
              \<and> gsz genv enc (ity st ty) \<le> length data)"

(* The declaration of a temporary: one new block, which is the temporary's. *)
lemma temp_for_decl:
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and tf: "temp_for cg hint ty s = Inr ((tmp, decl), s')"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
  obtains ms1 where "runs ctx ms [decl] ms1 MO_Normal" and "mext ms ms1" and "names_ok ms1 s'"
    and "MM_Next (MS_Mem ms1) = Suc (MM_Next (MS_Mem ms))"
    and "temp_var st ms1 ty tmp (MM_Next (MS_Mem ms))"
  sorry

(* A temporary is still there in a later state (also inside a nested scope,
   and after writes to newer blocks). *)
lemma temp_var_mextw:
  assumes "temp_var st ms ty tmp b" and "mextw n ms ms'" and "b < MM_Next (MS_Mem ms)"
  shows "temp_var st ms' ty tmp b"
  sorry

lemma temp_var_stack [simp]:
  "temp_var st (ms \<lparr> MS_Stack := stk \<rparr>) ty tmp b = temp_var st ms ty tmp b"
  unfolding temp_var_def by simp

(* temp_store writes the result into the temporary, whose block b the result
   does not depend on. Afterwards the temporary is a result for the value
   (temp_result: its value, or its address as a place), and its address is
   a place of the value; if the value reaches no block (it is not allocated:
   value_position_reach), the place is the block b alone. *)
lemma runs_temp_store:
  assumes fr: "frame_rel cg fm st ms"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and tv: "temp_var st ms ty tmp b"
    and r: "res_ok F st ms e ty v" and vt: "value_has_type genv v (ity st ty)"
    and bF: "b \<notin> F"
  obtains m' where "runs1 ctx ms (temp_store cg ty tmp e) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and "\<And>n. n \<le> b \<Longrightarrow> mextw n ms (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "\<And>G. b \<notin> G \<Longrightarrow> keeps G ms (ms \<lparr> MS_Mem := m' \<rparr>)"
    and "temp_var st (ms \<lparr> MS_Mem := m' \<rparr>) ty tmp b"
    and "res_ok (insert b F) st (ms \<lparr> MS_Mem := m' \<rparr>) (temp_result ty tmp) ty v"
    and "eval_expr enc (ms \<lparr> MS_Mem := m' \<rparr>) (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr b 0))"
    and "\<And>G. stable G (ms \<lparr> MS_Mem := m' \<rparr>) (ME_AddrOf tmp)"
    and "val_at (insert b F) (ms \<lparr> MS_Mem := m' \<rparr>) (MP_Addr b 0) (ity st ty) v"
    and "(\<And>mem bs. rep_val genv enc hmap mem (ity st ty) v bs
              \<Longrightarrow> reach_blocks genv enc mem (ity st ty) v bs = {})
         \<Longrightarrow> val_at {b} (ms \<lparr> MS_Mem := m' \<rparr>) (MP_Addr b 0) (ity st ty) v"
  sorry

end

end
