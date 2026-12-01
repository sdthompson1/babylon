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

(* A write to one block leaves every other block as it was. *)
lemma write_blocks_agree:
  assumes "mem_write mem (MP_Addr b off) new = Some mem'" and "b \<notin> S"
  shows "blocks_agree mem mem' S"
  unfolding blocks_agree_def using mem_write_lookup[OF assms(1)] assms(2) by auto

(* A range inside a live block can be written. *)
lemma ptr_range_ok_write:
  assumes "ptr_range_ok mem p n" and "length new = n"
  shows "\<exists>mem'. mem_write mem p new = Some mem'"
  using assms by (auto simp: ptr_range_ok_def mem_write_def split: MPtr.splits option.splits)

(* A result of either kind stands for bytes that represent the value: the
   encoding of the scalar, or what is read at the place. *)
lemma res_ok_bytes_ex:
  assumes r: "res_ok F st ms e ty v" and vt: "value_has_type genv v (ity st ty)"
  shows "\<exists>bs. length bs = gsz genv enc (ity st ty)
           \<and> rep_val genv enc hmap (MS_Mem ms) (ity st ty) v bs
           \<and> reach_blocks genv enc (MS_Mem ms) (ity st ty) v bs \<subseteq> F
           \<and> (case scalar_ty ty of
                Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v = Some mv \<and> eval_expr enc ms e = Some mv
                                  \<and> val_has_ty mv cty \<and> bs = encode_val enc mv
              | None \<Rightarrow> \<exists>q. eval_expr enc ms e = Some (MV_Ptr q) \<and> ptr_in F q
                             \<and> mem_read (MS_Mem ms) q (gsz genv enc (ity st ty)) = Some bs)"
proof (cases "scalar_ty ty")
  case None
  from res_ok_placeD[OF r None] obtain q where ev: "eval_expr enc ms e = Some (MV_Ptr q)"
    and va: "val_at F ms q (ity st ty) v" by (rule place_okE)
  from va obtain b off bs where q: "q = MP_Addr b off" and b: "b \<in> F"
    and rd: "mem_read (MS_Mem ms) q (gsz genv enc (ity st ty)) = Some bs"
    and rep: "rep_val genv enc hmap (MS_Mem ms) (ity st ty) v bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) (ity st ty) v bs \<subseteq> F"
    by (rule val_atE)
  have len: "length bs = gsz genv enc (ity st ty)" by (rule mem_read_length[OF rd])
  have pin: "ptr_in F q" unfolding q using b by simp
  show ?thesis unfolding None using len rep reach ev pin rd by auto
next
  case (Some cty)
  from res_ok_scalarD[OF r Some] obtain mv where sv: "scalar_val hmap v = Some mv"
    and ht: "val_has_ty mv cty" and ev: "eval_expr enc ms e = Some mv" by blast
  have ity: "ity st ty = ty" by (rule scalar_ty_ity[OF Some])
  have shape: "case v of CV_Bool _ \<Rightarrow> ty = CoreTy_Bool
               | CV_FiniteInt s' b' i' \<Rightarrow> ty = CoreTy_FiniteInt s' b' \<and> int_fits s' b' i'
               | CV_Extern n' l' _ \<Rightarrow> ty = CoreTy_Extern n' l'
               | _ \<Rightarrow> False"
    using sv vt[unfolded ity] by (cases v) simp_all
  have rep: "rep_val genv enc hmap (MS_Mem ms) ty v (encode_val enc mv)"
    by (rule rep_val_scalar_I[OF sv shape])
  have reach: "reach_blocks genv enc (MS_Mem ms) ty v (encode_val enc mv) = {}"
    by (rule reach_blocks_scalar[OF Some rep])
  have len: "length (encode_val enc mv) = gsz genv enc ty"
    unfolding scalar_ty_width[OF Some, symmetric] by (rule length_encode_val[OF venc ht])
  show ?thesis unfolding Some ity using len rep reach sv ev ht by auto
qed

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
proof -
  from res_ok_bytes_ex[OF r vt] obtain bs where len: "length bs = gsz genv enc (ity st ty)"
    and rep: "rep_val genv enc hmap (MS_Mem ms) (ity st ty) v bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) (ity st ty) v bs \<subseteq> F"
    and k: "case scalar_ty ty of
                Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v = Some mv \<and> eval_expr enc ms e = Some mv
                                  \<and> val_has_ty mv cty \<and> bs = encode_val enc mv
              | None \<Rightarrow> \<exists>q. eval_expr enc ms e = Some (MV_Ptr q) \<and> ptr_in F q
                             \<and> mem_read (MS_Mem ms) q (gsz genv enc (ity st ty)) = Some bs"
    by (elim exE conjE)
  show thesis
  proof (rule that[OF len rep reach])
    fix cty assume "scalar_ty ty = Some cty"
    with k show "\<exists>mv. eval_expr enc ms e = Some mv \<and> val_has_ty mv cty \<and> bs = encode_val enc mv"
      by auto
  next
    assume "scalar_ty ty = None"
    with k show "\<exists>q. eval_expr enc ms e = Some (MV_Ptr q) \<and> ptr_in F q
                    \<and> mem_read (MS_Mem ms) q (gsz genv enc (ity st ty)) = Some bs"
      by simp
  qed
qed

(* The bytes of a result are written to a block that the result does not
   depend on: the statement that does it (st, given with what it needs to
   run), and what holds afterwards. Shared by store_at and temp_store. *)
lemma res_bytes_written:
  assumes fr: "frame_rel cg fm st ms"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and r: "res_ok F st ms e ty v" and vt: "value_has_type genv v (ity st ty)"
    and rng: "ptr_range_ok (MS_Mem ms) (MP_Addr b off) (gsz genv enc (ity st ty))"
    and bF: "b \<notin> F"
  obtains bs m' where "mem_write (MS_Mem ms) (MP_Addr b off) bs = Some m'"
    and "length bs = gsz genv enc (ity st ty)"
    and "rep_val genv enc hmap m' (ity st ty) v bs"
    and "reach_blocks genv enc m' (ity st ty) v bs \<subseteq> F"
    and "reach_blocks genv enc m' (ity st ty) v bs = reach_blocks genv enc (MS_Mem ms) (ity st ty) v bs"
    and "case scalar_ty ty of
           Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v = Some mv \<and> eval_expr enc ms e = Some mv
                             \<and> val_has_ty mv cty \<and> bs = encode_val enc mv
         | None \<Rightarrow> \<exists>q. eval_expr enc ms e = Some (MV_Ptr q)
                        \<and> mem_read (MS_Mem ms) q (gsz genv enc (ity st ty)) = Some bs"
proof -
  let ?gty = "ity st ty"
  from res_ok_bytes_ex[OF r vt] obtain bs where len: "length bs = gsz genv enc ?gty"
    and rep: "rep_val genv enc hmap (MS_Mem ms) ?gty v bs"
    and reach: "reach_blocks genv enc (MS_Mem ms) ?gty v bs \<subseteq> F"
    and k: "case scalar_ty ty of
                Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v = Some mv \<and> eval_expr enc ms e = Some mv
                                  \<and> val_has_ty mv cty \<and> bs = encode_val enc mv
              | None \<Rightarrow> \<exists>q. eval_expr enc ms e = Some (MV_Ptr q) \<and> ptr_in F q
                             \<and> mem_read (MS_Mem ms) q (gsz genv enc ?gty) = Some bs"
    by (elim exE conjE)
  from ptr_range_ok_write[OF rng len] obtain m' where
    wr: "mem_write (MS_Mem ms) (MP_Addr b off) bs = Some m'" by blast
  have nb: "b \<notin> reach_blocks genv enc (MS_Mem ms) ?gty v bs" using reach bF by blast
  have ag: "blocks_agree (MS_Mem ms) m' (reach_blocks genv enc (MS_Mem ms) ?gty v bs)"
    by (rule write_blocks_agree[OF wr nb])
  have rep': "rep_val genv enc hmap m' ?gty v bs" by (rule rep_val_frame[OF venc rep ag])
  have req: "reach_blocks genv enc m' ?gty v bs = reach_blocks genv enc (MS_Mem ms) ?gty v bs"
    by (rule reach_blocks_agree[OF ag])
  have reach': "reach_blocks genv enc m' ?gty v bs \<subseteq> F" unfolding req by (rule reach)
  have k': "case scalar_ty ty of
           Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v = Some mv \<and> eval_expr enc ms e = Some mv
                             \<and> val_has_ty mv cty \<and> bs = encode_val enc mv
         | None \<Rightarrow> \<exists>q. eval_expr enc ms e = Some (MV_Ptr q)
                        \<and> mem_read (MS_Mem ms) q (gsz genv enc ?gty) = Some bs"
    using k by (auto split: option.splits)
  show thesis by (rule that[OF wr len rep' reach' req k'])
qed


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
proof -
  let ?gty = "ity st ty"
  have "\<exists>bs m'. mem_write (MS_Mem ms) (MP_Addr b off) bs = Some m'
          \<and> length bs = gsz genv enc ?gty
          \<and> rep_val genv enc hmap m' ?gty v bs
          \<and> reach_blocks genv enc m' ?gty v bs \<subseteq> F
          \<and> (case scalar_ty ty of
                Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v = Some mv \<and> eval_expr enc ms e = Some mv
                                  \<and> val_has_ty mv cty \<and> bs = encode_val enc mv
              | None \<Rightarrow> \<exists>q. eval_expr enc ms e = Some (MV_Ptr q)
                             \<and> mem_read (MS_Mem ms) q (gsz genv enc ?gty) = Some bs)"
    by (rule res_bytes_written[OF fr wk szk r vt rng bF]) (intro exI conjI)
  then obtain bs m' where
    wr: "mem_write (MS_Mem ms) (MP_Addr b off) bs = Some m'"
    and len: "length bs = gsz genv enc ?gty"
    and rep': "rep_val genv enc hmap m' ?gty v bs"
    and reach': "reach_blocks genv enc m' ?gty v bs \<subseteq> F"
    and k: "case scalar_ty ty of
           Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v = Some mv \<and> eval_expr enc ms e = Some mv
                             \<and> val_has_ty mv cty \<and> bs = encode_val enc mv
         | None \<Rightarrow> \<exists>q. eval_expr enc ms e = Some (MV_Ptr q)
                        \<and> mem_read (MS_Mem ms) q (gsz genv enc ?gty) = Some bs"
    by (elim exE conjE)
  have dp: "eval_ptr (MC_Enc ctx) ms dst = Some (MP_Addr b off)"
    unfolding ctx_enc eval_ptr_def dst by simp
  have run: "runs1 ctx ms (store_at cg ty dst e) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
  proof (cases "scalar_ty ty")
    case None
    from k[unfolded None] obtain q where ev: "eval_expr enc ms e = Some (MV_Ptr q)"
      and rd: "mem_read (MS_Mem ms) q (gsz genv enc ?gty) = Some bs" by auto
    have sp: "eval_ptr (MC_Enc ctx) ms e = Some q" unfolding ctx_enc eval_ptr_def ev by simp
    have sz: "eval_size (MC_Enc ctx) ms (cg_size cg ty) = Some (gsz genv enc ?gty)"
      unfolding ctx_enc eval_size_def eval_int_def eval_cg_size(1)[OF fr wk szk] by simp
    show ?thesis unfolding store_at_def None option.case
      by (rule runs1_Copy[OF dp sp sz rd wr])
  next
    case (Some cty)
    from k[unfolded Some] obtain mv where ev: "eval_expr enc ms e = Some mv"
      and ht: "val_has_ty mv cty" and bs: "bs = encode_val enc mv" by auto
    have st: "mem_store (MC_Enc ctx) (MS_Mem ms) cty (MP_Addr b off) mv = Some m'"
      unfolding ctx_enc mem_store_def using ht wr[unfolded bs] by simp
    show ?thesis unfolding store_at_def Some option.case
      by (rule runs1_Store[OF dp ev[folded ctx_enc] st])
  qed
  show thesis by (rule that[OF run wr len rep' reach'])
qed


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
proof -
  let ?b = "MM_Next (MS_Mem ms)" and ?n = "gsz genv enc (ity st ty)"
  from tf have fn: "fresh_name (CG_Fun cg) hint s = Inr (tmp, s')"
    and decl: "decl = (case scalar_ty ty of
                         Some cty \<Rightarrow> MS_DeclScalar tmp cty
                       | None \<Rightarrow> MS_DeclBuf tmp (buf_size (cg_size cg ty)))"
    by (auto simp: temp_for_def elim!: cg_bind_InrE)
  note f = fresh_name_Inr[OF fn]
  have fresh: "MiniCSemantics.lookup_var ms tmp = None" by (rule names_ok_fresh[OF nm f(1)])
  show thesis
  proof (cases "scalar_ty ty")
    case (Some cty)
    let ?ms1 = "declare_var ms tmp (MVar_Scalar cty) (ty_width enc cty)"
    have run: "runs ctx ms [decl] ?ms1 MO_Normal"
      unfolding decl Some option.case using runs_single[OF runs1_DeclScalar[of ctx ms tmp cty]]
      unfolding ctx_enc .
    have w: "ty_width enc cty = ?n"
      unfolding scalar_ty_ity[OF Some] by (rule scalar_ty_width[OF Some])
    have tv: "temp_var st ?ms1 ty tmp ?b"
      unfolding temp_var_def Some option.case by (simp add: lookup_var_declare w)
    show ?thesis
      by (rule that[OF run mext_declare[OF fresh] names_ok_declare[OF nm f(2)] _ tv]) simp
  next
    case None
    note ev = eval_cg_size(1)[OF fr wk szk]
    from eval_buf_size[OF ev gsz_fits[OF szk]] obtain k where
      sz: "eval_size enc ms (buf_size (cg_size cg ty)) = Some k" and nz: "k \<noteq> 0" and le: "?n \<le> k"
      by blast
    let ?ms1 = "declare_var ms tmp MVar_Buf k"
    have run: "runs ctx ms [decl] ?ms1 MO_Normal"
      unfolding decl None option.case by (rule runs_decl_buf(1)[OF fresh sz[folded ctx_enc] nz])
    have tv: "temp_var st ?ms1 ty tmp ?b"
      unfolding temp_var_def None option.case using le by (simp add: lookup_var_declare)
    show ?thesis
      by (rule that[OF run mext_declare[OF fresh] names_ok_declare[OF nm f(2)] _ tv]) simp
  qed
qed

(* A temporary is still there in a later state (also inside a nested scope,
   and after writes to newer blocks). *)
lemma temp_var_mextw:
  assumes "temp_var st ms ty tmp b" and "mextw n ms ms'" and "b < MM_Next (MS_Mem ms)"
  shows "temp_var st ms' ty tmp b"
proof -
  from assms(1) obtain data where
    lk: "MiniCSemantics.lookup_var ms tmp
           = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
    and blk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
    and le: "gsz genv enc (ity st ty) \<le> length data"
    unfolding temp_var_def by blast
  have lk': "MiniCSemantics.lookup_var ms' tmp
           = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
    by (rule mextw_var[OF assms(2) lk])
  from mextw_length[OF assms(2,3)] blk
  have "map_option length (fmlookup (MM_Blocks (MS_Mem ms')) b) = Some (length data)" by simp
  then obtain data' where blk': "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data'"
    and len: "length data' = length data" by auto
  show ?thesis unfolding temp_var_def using lk' blk' le len by simp
qed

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
proof -
  let ?gty = "ity st ty" and ?n = "gsz genv enc (ity st ty)" and ?p = "MP_Addr b 0"
  from tv obtain data where
    lk: "MiniCSemantics.lookup_var ms tmp
           = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
    and blk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data" and le: "?n \<le> length data"
    unfolding temp_var_def by blast
  have rng: "ptr_range_ok (MS_Mem ms) ?p ?n" unfolding ptr_range_ok_def using blk le by simp
  have "\<exists>bs m'. mem_write (MS_Mem ms) ?p bs = Some m'
          \<and> length bs = ?n
          \<and> rep_val genv enc hmap m' ?gty v bs
          \<and> reach_blocks genv enc m' ?gty v bs \<subseteq> F
          \<and> (case scalar_ty ty of
                Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v = Some mv \<and> eval_expr enc ms e = Some mv
                                  \<and> val_has_ty mv cty \<and> bs = encode_val enc mv
              | None \<Rightarrow> \<exists>q. eval_expr enc ms e = Some (MV_Ptr q)
                             \<and> mem_read (MS_Mem ms) q ?n = Some bs)"
    by (rule res_bytes_written[OF fr wk szk r vt rng bF]) (intro exI conjI)
  then obtain bs m' where
    wr: "mem_write (MS_Mem ms) ?p bs = Some m'"
    and len: "length bs = ?n"
    and rep': "rep_val genv enc hmap m' ?gty v bs"
    and reach': "reach_blocks genv enc m' ?gty v bs \<subseteq> F"
    and k: "case scalar_ty ty of
           Some cty \<Rightarrow> \<exists>mv. scalar_val hmap v = Some mv \<and> eval_expr enc ms e = Some mv
                             \<and> val_has_ty mv cty \<and> bs = encode_val enc mv
         | None \<Rightarrow> \<exists>q. eval_expr enc ms e = Some (MV_Ptr q)
                        \<and> mem_read (MS_Mem ms) q ?n = Some bs"
    by (elim exE conjE)
  let ?ms' = "ms \<lparr> MS_Mem := m' \<rparr>"
  have lk': "MiniCSemantics.lookup_var ?ms' tmp
           = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)"
    using lk by simp
  have vb: "var_block (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b) = b"
    by (simp split: option.splits)
  have addr: "eval_expr enc ms (ME_AddrOf tmp) = Some (MV_Ptr ?p)" using lk vb by simp
  have addr': "eval_expr enc ?ms' (ME_AddrOf tmp) = Some (MV_Ptr ?p)" using lk' vb by simp
  \<comment> \<open>the statement\<close>
  have run: "runs1 ctx ms (temp_store cg ty tmp e) ?ms' MO_Normal"
  proof (cases "scalar_ty ty")
    case None
    from k[unfolded None] obtain q where ev: "eval_expr enc ms e = Some (MV_Ptr q)"
      and rd: "mem_read (MS_Mem ms) q ?n = Some bs" by auto
    have dp: "eval_ptr (MC_Enc ctx) ms (ME_AddrOf tmp) = Some ?p"
      unfolding ctx_enc eval_ptr_def addr by simp
    have sp: "eval_ptr (MC_Enc ctx) ms e = Some q" unfolding ctx_enc eval_ptr_def ev by simp
    have sz: "eval_size (MC_Enc ctx) ms (cg_size cg ty) = Some ?n"
      unfolding ctx_enc eval_size_def eval_int_def eval_cg_size(1)[OF fr wk szk] by simp
    show ?thesis unfolding temp_store_def None option.case
      by (rule runs1_Copy[OF dp sp sz rd wr])
  next
    case (Some cty)
    from k[unfolded Some] obtain mv where ev: "eval_expr enc ms e = Some mv"
      and ht: "val_has_ty mv cty" and bs: "bs = encode_val enc mv" by auto
    have st: "mem_store (MC_Enc ctx) (MS_Mem ms) cty ?p mv = Some m'"
      unfolding ctx_enc mem_store_def using ht wr[unfolded bs] by simp
    have lks: "MiniCSemantics.lookup_var ms tmp = Some (MVar_Scalar cty b)" using lk Some by simp
    show ?thesis unfolding temp_store_def Some option.case
      by (rule runs1_Assign[OF ev[folded ctx_enc] assign_var_I[OF lks st]])
  qed
  \<comment> \<open>the state after it\<close>
  have ext: "mextw n ms ?ms'" if "n \<le> b" for n by (rule mextw_write[OF wr that])
  have kp: "keeps G ms ?ms'" if "b \<notin> G" for G by (rule keeps_write[OF wr that])
  from mem_write_block_length[OF wr blk] obtain data' where
    blk': "fmlookup (MM_Blocks m') b = Some data'" and len': "length data' = length data"
    by blast
  have tv': "temp_var st ?ms' ty tmp b"
    unfolding temp_var_def using lk' blk' le len' by simp
  \<comment> \<open>the value at the temporary\<close>
  from ptr_range_ok_read[OF rng] obtain bs0 where rd0: "mem_read (MS_Mem ms) ?p ?n = Some bs0" by blast
  have l0: "length bs0 = ?n" by (rule mem_read_length[OF rd0])
  have "mem_read m' ?p ?n = Some (splice 0 bs bs0)"
    by (rule mem_read_after_write_sub[OF rd0, of 0 bs]) (simp_all add: len wr)
  then have rd': "mem_read (MS_Mem ?ms') ?p ?n = Some bs"
    using splice_all[of bs bs0] len l0 by simp
  have va: "val_at G ?ms' ?p ?gty v" if "b \<in> G" and "reach_blocks genv enc m' ?gty v bs \<subseteq> G" for G
    by (rule val_atI[OF _ rd']) (use rep' that in simp_all)
  have va1: "val_at (insert b F) ?ms' ?p ?gty v" by (rule va) (use reach' in auto)
  have stb: "stable G ?ms' (ME_AddrOf tmp)" for G by (rule stable_AddrOf[OF lk'])
  have res: "res_ok (insert b F) st ?ms' (temp_result ty tmp) ty v"
  proof (cases "scalar_ty ty")
    case None
    show ?thesis unfolding temp_result_def None option.case
      by (rule res_ok_placeI[OF place_okI[OF addr' va1 stb] None])
  next
    case (Some cty)
    from k[unfolded Some] obtain mv where sv: "scalar_val hmap v = Some mv"
      and ht: "val_has_ty mv cty" and bs: "bs = encode_val enc mv" by auto
    have w: "ty_width enc cty = ?n"
      unfolding scalar_ty_ity[OF Some] by (rule scalar_ty_width[OF Some])
    have ld: "mem_load enc (MS_Mem ?ms') cty ?p = Some mv"
      by (rule mem_load_of_read[OF rd'[folded w]]) (simp add: bs decode_val_encode_val[OF venc ht])
    have lks: "MiniCSemantics.lookup_var ?ms' tmp = Some (MVar_Scalar cty b)" using lk' Some by simp
    have vh: "var_holds (insert b F) ?ms' tmp cty mv" unfolding var_holds_def using lks ld by simp
    show ?thesis unfolding temp_result_def Some option.case
      by (rule res_ok_scalarI[OF Some sv ht var_holds_eval[OF vh]])
  qed
  show thesis
  proof (rule that[OF run ext kp tv' res addr' stb va1])
    assume nr: "\<And>mem bs. rep_val genv enc hmap mem ?gty v bs \<Longrightarrow> reach_blocks genv enc mem ?gty v bs = {}"
    show "val_at {b} ?ms' ?p ?gty v" by (rule va) (simp_all add: nr[OF rep'])
  qed
qed

end

end
