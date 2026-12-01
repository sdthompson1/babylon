theory SimTermAgg
  imports SimTermStore SimPlace
begin

(* ========================================================================== *)
(* The simulation of terms: constructors and records *)
(* (minic/DESIGN.md, section 12.5)                                            *)
(* ========================================================================== *)

context codegen_sim
begin

section \<open>Helpers: the tables, and values that reach no block\<close>

(* The datatype tables of the generator's environment are the module's, so
   the tag functions agree. *)
lemma fr_dt_ctors:
  assumes "frame_rel cg fm st ms"
  shows "dt_ctors (CG_TyEnv cg) = dt_ctors genv"
  by (rule ext) (simp add: dt_ctors_def same_tablesD(3)[OF fr_tables[OF assms]])

lemma fr_tag:
  assumes "frame_rel cg fm st ms"
  shows "tag_ty (CG_TyEnv cg) dn = tag_ty genv dn" and "tag_size (CG_TyEnv cg) dn = tag_size genv dn"
    and "tag_lit (CG_TyEnv cg) dn c = tag_lit genv dn c" and "tag_off (CG_TyEnv cg) dn = tag_off genv dn"
  unfolding tag_ty_def tag_size_def tag_lit_def tag_off_def tag_bits_def ctor_tag_def fr_dt_ctors[OF assms]
  by simp_all

(* Bytes that represent a value and reach no block represent it in every
   memory. *)
lemma rep_val_no_reach:
  assumes "rep_val genv enc hmap mem gty v bs" and "reach_blocks genv enc mem gty v bs = {}"
  shows "rep_val genv enc hmap mem' gty v bs" and "reach_blocks genv enc mem' gty v bs = {}"
proof -
  have ag: "blocks_agree mem mem' (reach_blocks genv enc mem gty v bs)"
    unfolding assms(2) by (simp add: blocks_agree_def)
  show "rep_val genv enc hmap mem' gty v bs" by (rule rep_val_frame[OF venc assms(1) ag])
  show "reach_blocks genv enc mem' gty v bs = {}" using reach_blocks_agree[OF ag] assms(2) by simp
qed

(* The bytes of a value in a value position: they represent it in every
   memory and reach no block (value_position_reach). *)
definition unalloc_rep :: "CoreType \<Rightarrow> CoreValue \<Rightarrow> MByte list \<Rightarrow> bool" where
  "unalloc_rep gty v bs \<longleftrightarrow>
     (\<forall>mem. rep_val genv enc hmap mem gty v bs \<and> reach_blocks genv enc mem gty v bs = {})"

lemma unalloc_repI:
  assumes "rep_val genv enc hmap mem gty v bs" and "reach_blocks genv enc mem gty v bs = {}"
  shows "unalloc_rep gty v bs"
  unfolding unalloc_rep_def using rep_val_no_reach[OF assms] by blast

lemma unalloc_repD:
  assumes "unalloc_rep gty v bs"
  shows "rep_val genv enc hmap mem gty v bs" and "reach_blocks genv enc mem gty v bs = {}"
  using assms unfolding unalloc_rep_def by blast+


section \<open>Helpers: a buffer temporary and the stores into it\<close>

(* The declaration of a fresh buffer for a value of an aggregate type: one
   new block, with room for the value at the instantiated type. *)
lemma buf_decl:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and fn: "fresh_name (CG_Fun cg) hint s = Inr (tmp, s1)"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty" and sc: "scalar_ty ty = None"
  obtains ms1 data where "runs ctx ms [MS_DeclBuf tmp (buf_size (cg_size cg ty))] ms1 MO_Normal"
    and "mext ms ms1" and "names_ok ms1 s1"
    and "MM_Next (MS_Mem ms1) = Suc (MM_Next (MS_Mem ms))"
    and "MiniCSemantics.lookup_var ms1 tmp = Some (MVar_Buf (MM_Next (MS_Mem ms)))"
    and "fmlookup (MM_Blocks (MS_Mem ms1)) (MM_Next (MS_Mem ms)) = Some data"
    and "gsz genv enc (ity st ty) \<le> length data"
proof -
  have tf: "temp_for cg hint ty s = Inr ((tmp, MS_DeclBuf tmp (buf_size (cg_size cg ty))), s1)"
    by (simp add: temp_for_def cg_bind_def cg_return_def fn sc)
  from temp_for_decl[OF fr nm tf wk szk] obtain ms1 where
    run: "runs ctx ms [MS_DeclBuf tmp (buf_size (cg_size cg ty))] ms1 MO_Normal"
    and ext: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and nx: "MM_Next (MS_Mem ms1) = Suc (MM_Next (MS_Mem ms))"
    and tv: "temp_var st ms1 ty tmp (MM_Next (MS_Mem ms))"
    by blast
  from tv[unfolded temp_var_def sc option.case] obtain data where
    lk: "MiniCSemantics.lookup_var ms1 tmp = Some (MVar_Buf (MM_Next (MS_Mem ms)))"
    and blk: "fmlookup (MM_Blocks (MS_Mem ms1)) (MM_Next (MS_Mem ms)) = Some data"
    and le: "gsz genv enc (ity st ty) \<le> length data"
    by blast
  show thesis by (rule that[OF run ext nm1 nx lk blk le])
qed

(* The address of a buffer, and of an offset inside it. *)
lemma buf_addr:
  fixes ms :: "'w MState"
  assumes lk: "MiniCSemantics.lookup_var ms tmp = Some (MVar_Buf b)"
  shows "eval_expr enc ms (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr b 0))"
  using lk by simp

lemma buf_addr_off:
  fixes ms :: "'w MState"
  assumes lk: "MiniCSemantics.lookup_var ms tmp = Some (MVar_Buf b)"
    and blk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
    and offv: "eval_expr enc ms offe = Some (MV_U64 (int off))" and le: "off \<le> length data"
  shows "eval_expr enc ms (CodeGenEnv.ptr_add (ME_AddrOf tmp) offe) = Some (MV_Ptr (MP_Addr b off))"
proof -
  have rd: "mem_read (MS_Mem ms) (MP_Addr b 0) (length data) = Some (slice 0 (length data) data)"
    by (rule mem_read_block[OF blk]) simp
  from eval_cg_ptr_add[OF buf_addr[OF lk] offv rd le] show ?thesis by simp
qed

(* store_at into a buffer temporary at an offset: the block of the buffer
   gets the bytes of the result spliced in. The block b is one that the
   result does not depend on. (Used for the payload of a constructor and
   the fields of a record; an array literal stores its elements in the
   same way.) *)
lemma buf_store:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes fr: "frame_rel cg fm st ms"
    and wk: "is_well_kinded (CG_TyEnv cg) ty" and szk: "szok st ty"
    and r: "res_ok F st ms e ty v" and vt: "value_has_type genv v (ity st ty)"
    and lk: "MiniCSemantics.lookup_var ms tmp = Some (MVar_Buf b)"
    and blk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
    and offv: "eval_expr enc ms offe = Some (MV_U64 (int off))"
    and rng: "off + gsz genv enc (ity st ty) \<le> length data"
    and bF: "b \<notin> F"
  obtains bs m' where
        "runs1 ctx ms (store_at cg ty (CodeGenEnv.ptr_add (ME_AddrOf tmp) offe) e) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and "mem_write (MS_Mem ms) (MP_Addr b off) bs = Some m'"
    and "fmlookup (MM_Blocks m') b = Some (splice off bs data)"
    and "length bs = gsz genv enc (ity st ty)"
    and "rep_val genv enc hmap m' (ity st ty) v bs"
    and "reach_blocks genv enc m' (ity st ty) v bs \<subseteq> F"
proof -
  have le: "off \<le> length data" using rng by simp
  have dst: "eval_expr enc ms (CodeGenEnv.ptr_add (ME_AddrOf tmp) offe) = Some (MV_Ptr (MP_Addr b off))"
    by (rule buf_addr_off[OF lk blk offv le])
  have ok: "ptr_range_ok (MS_Mem ms) (MP_Addr b off) (gsz genv enc (ity st ty))"
    unfolding ptr_range_ok_def using blk rng by simp
  have "\<exists>bs m'. runs1 ctx ms (store_at cg ty (CodeGenEnv.ptr_add (ME_AddrOf tmp) offe) e) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal
          \<and> mem_write (MS_Mem ms) (MP_Addr b off) bs = Some m'
          \<and> length bs = gsz genv enc (ity st ty)
          \<and> rep_val genv enc hmap m' (ity st ty) v bs
          \<and> reach_blocks genv enc m' (ity st ty) v bs \<subseteq> F"
    by (rule runs_store_at[OF fr wk szk r vt dst ok bF]) (intro exI conjI)
  then obtain bs m' where
    run: "runs1 ctx ms (store_at cg ty (CodeGenEnv.ptr_add (ME_AddrOf tmp) offe) e) (ms \<lparr> MS_Mem := m' \<rparr>) MO_Normal"
    and wr: "mem_write (MS_Mem ms) (MP_Addr b off) bs = Some m'"
    and len: "length bs = gsz genv enc (ity st ty)"
    and rep: "rep_val genv enc hmap m' (ity st ty) v bs"
    and reach: "reach_blocks genv enc m' (ity st ty) v bs \<subseteq> F"
    by (elim exE conjE)
  from mem_write_block_length[OF wr blk] have blk': "fmlookup (MM_Blocks m') b = Some (splice off bs data)"
    by auto
  show thesis by (rule that[OF run wr blk' len rep reach])
qed


section \<open>Helpers: typing\<close>

lemma variant_ctor_typed_full:
  assumes "core_term_type env NotGhost (CoreTm_VariantCtor c tys t) = Some ty"
  obtains dtName tyvars payloadTy where "ty = CoreTy_Datatype dtName tys"
    and "fmlookup (TE_DataCtors env) c = Some (dtName, tyvars, payloadTy)"
    and "core_term_type env NotGhost t = Some (apply_subst (fmap_of_list (zip tyvars tys)) payloadTy)"
    and "length tys = length tyvars"
    and "is_complete_type (apply_subst (fmap_of_list (zip tyvars tys)) payloadTy)"
  using assms by (auto simp: Let_def split: option.splits if_splits intro: that)

(* The payload type of an instantiated datatype is the instance of the
   payload type. *)
lemma subst_payload:
  assumes wf: "tyenv_well_formed env" and na: "TE_AbstractTypes env = {||}"
    and ct: "fmlookup (TE_DataCtors env) c = Some (dtName, tyvars, payloadTy)"
    and len: "length targs = length tyvars"
  shows "apply_subst \<sigma> (apply_subst (fmap_of_list (zip tyvars targs)) payloadTy)
         = apply_subst (fmap_of_list (zip tyvars (map (apply_subst \<sigma>) targs))) payloadTy"
proof -
  have "is_well_kinded (env \<lparr> TE_TypeVars := TE_AbstractTypes env |\<union>| fset_of_list tyvars \<rparr>) payloadTy"
    using wf ct unfolding tyenv_well_formed_def tyenv_payloads_well_kinded_def by blast
  then have pwk: "is_well_kinded (env \<lparr> TE_TypeVars := fset_of_list tyvars \<rparr>) payloadTy"
    by (simp add: na)
  have sub: "type_tyvars payloadTy \<subseteq> set tyvars"
    using is_well_kinded_type_tyvars_subset[OF pwk] by (simp add: fset_of_list.rep_eq)
  have dist: "distinct tyvars"
    using wf ct unfolding tyenv_well_formed_def tyenv_ctor_tyvars_distinct_def by blast
  show ?thesis by (rule apply_subst_compose_zip[OF len[symmetric] sub dist, symmetric])
qed


section \<open>The constructor of a variant\<close>

(* A buffer temporary: the tag is stored, then the payload's statements run,
   then the payload is stored after the tag. The payload is a value
   position, so its bytes reach no block and the whole value is in the
   temporary. *)
lemma term_sim_own_VariantCtor:
  assumes IH: "term_sim k t"
  shows "term_sim_own (Suc k) (CoreTm_VariantCtor c tys t)"
proof (rule term_sim_ownI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_VariantCtor c tys t) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_VariantCtor c tys t) = Some ty"
    and sz: "term_szok cg st (CoreTm_VariantCtor c tys t)"
    and ev: "interp_term d (Suc k) st (CoreTm_VariantCtor c tys t) = Inr v"
  let ?env = "CG_TyEnv cg"
  \<comment> \<open>typing\<close>
  from variant_ctor_typed_full[OF ty] obtain dtName tyvars payloadTy where
    dt: "ty = CoreTy_Datatype dtName tys"
    and lk: "fmlookup (TE_DataCtors ?env) c = Some (dtName, tyvars, payloadTy)"
    and tp0: "core_term_type ?env NotGhost t = Some (apply_subst (fmap_of_list (zip tyvars tys)) payloadTy)"
    and len: "length tys = length tyvars"
    and cpl0: "is_complete_type (apply_subst (fmap_of_list (zip tyvars tys)) payloadTy)"
    by blast
  define pty where "pty = apply_subst (fmap_of_list (zip tyvars tys)) payloadTy"
  have tp: "core_term_type ?env NotGhost t = Some pty" using tp0 by (simp add: pty_def)
  have cpl: "is_complete_type pty" using cpl0 by (simp add: pty_def)
  have lkg: "fmlookup (TE_DataCtors genv) c = Some (dtName, tyvars, payloadTy)"
    using lk same_tablesD(2)[OF fr_tables[OF fr]] by simp
  have mem: "c \<in> set (dt_ctors genv dtName)" by (rule ctor_in_dt_ctors[OF genv_wf lkg])
  have sc: "scalar_ty ty = None" unfolding dt by simp
  let ?targs = "map (ity st) tys"
  let ?dty = "CoreTy_Datatype dtName ?targs"
  let ?gp = "apply_subst (fmap_of_list (zip tyvars ?targs)) payloadTy"
  have ityd: "ity st ty = ?dty" unfolding dt by simp
  have ityp: "ity st pty = ?gp"
    unfolding pty_def by (rule subst_payload[OF genv_wf genv_no_abstract lkg len])
  let ?N = "gsz genv enc ?dty" and ?ts = "tag_size genv dtName" and ?psz = "gsz genv enc ?gp"
  have inside: "?ts + ?psz \<le> ?N"
    by (rule payload_inside[OF genv_acyclic genv_tables_ok mem lkg]) (simp add: len)
  \<comment> \<open>the lowering\<close>
  have unf: "lower_term cg (CoreTm_VariantCtor c tys t) s =
      cg_bind (fresh_name (CG_Fun cg) ''var'')
        (\<lambda>tmp. cg_bind (lower_term cg t)
          (\<lambda>(S1, e1). cg_return ([MS_DeclBuf tmp (buf_size (cg_size cg ty)), MS_Uninit (ME_AddrOf tmp) (cg_size cg ty),
                                   MS_Store (tag_ty ?env dtName) (ME_AddrOf tmp) (tag_lit ?env dtName c)]
                                  @ S1 @ [store_at cg pty (CodeGenEnv.ptr_add (ME_AddrOf tmp) (tag_off ?env dtName)) e1],
                                  ME_AddrOf tmp))) s"
    unfolding lower_term.simps by (simp add: cg_bind_def ty_of_Some[OF ty] ty_of_Some[OF tp] dt)
  from low[unfolded unf] obtain tmp s1 where fn: "fresh_name (CG_Fun cg) ''var'' s = Inr (tmp, s1)"
    and r1: "cg_bind (lower_term cg t)
          (\<lambda>(S1, e1). cg_return ([MS_DeclBuf tmp (buf_size (cg_size cg ty)), MS_Uninit (ME_AddrOf tmp) (cg_size cg ty),
                                   MS_Store (tag_ty ?env dtName) (ME_AddrOf tmp) (tag_lit ?env dtName c)]
                                  @ S1 @ [store_at cg pty (CodeGenEnv.ptr_add (ME_AddrOf tmp) (tag_off ?env dtName)) e1],
                                  ME_AddrOf tmp)) s1 = Inr ((S, e), s')"
    by (rule cg_bind_InrE)
  from r1 obtain r s2 where l1': "lower_term cg t s1 = Inr (r, s2)"
    and r2: "(\<lambda>(S1, e1). cg_return ([MS_DeclBuf tmp (buf_size (cg_size cg ty)), MS_Uninit (ME_AddrOf tmp) (cg_size cg ty),
                                   MS_Store (tag_ty ?env dtName) (ME_AddrOf tmp) (tag_lit ?env dtName c)]
                                  @ S1 @ [store_at cg pty (CodeGenEnv.ptr_add (ME_AddrOf tmp) (tag_off ?env dtName)) e1],
                                  ME_AddrOf tmp)) r s2 = Inr ((S, e), s')"
    by (rule cg_bind_InrE)
  obtain S1 e1 where r: "r = (S1, e1)" by (cases r)
  from r2 have S: "S = [MS_DeclBuf tmp (buf_size (cg_size cg ty)), MS_Uninit (ME_AddrOf tmp) (cg_size cg ty),
                 MS_Store (tag_ty ?env dtName) (ME_AddrOf tmp) (tag_lit ?env dtName c)]
                @ S1 @ [store_at cg pty (CodeGenEnv.ptr_add (ME_AddrOf tmp) (tag_off ?env dtName)) e1]"
    and e: "e = ME_AddrOf tmp" and s2: "s2 = s'" unfolding r by (auto simp: cg_return_def)
  have low1: "lower_term cg t s1 = Inr ((S1, e1), s')" using l1' r s2 by simp
  \<comment> \<open>the Core run\<close>
  from ev obtain pv where vp: "value_position st (interp_term d k st t) = Inr pv"
    and v: "v = CV_Variant c pv"
    by (auto split: sum.splits)
  note ev1 = value_position_InrD[OF vp]
  have vp': "value_position st (Inr pv) = Inr pv" using vp unfolding ev1 .
  have sz1: "term_szok cg st t" using term_all_VariantCtor[OF sz] by simp
  have wkd: "is_well_kinded ?env ty" by (rule fr_type_wk[OF fr ty])
  from term_all_type[OF sz] ty have szd: "szok st ty" by auto
  have pwk: "is_well_kinded ?env pty" by (rule fr_type_wk[OF fr tp])
  from term_all_type[OF sz1] tp have pszk: "szok st pty" by auto
  have vtp: "value_has_type genv pv (ity st pty)" by (rule fr_term_typed(1)[OF fr tp ev1])
  \<comment> \<open>the buffer\<close>
  let ?b = "MM_Next (MS_Mem ms)"
  from buf_decl[OF fr nm fn wkd szd sc] obtain ms1 data1 where
    run1: "runs ctx ms [MS_DeclBuf tmp (buf_size (cg_size cg ty))] ms1 MO_Normal"
    and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and nx1: "MM_Next (MS_Mem ms1) = Suc ?b"
    and lk1: "MiniCSemantics.lookup_var ms1 tmp = Some (MVar_Buf ?b)"
    and blk1: "fmlookup (MM_Blocks (MS_Mem ms1)) ?b = Some data1"
    and le1: "gsz genv enc (ity st ty) \<le> length data1"
    by blast
  have le1': "?N \<le> length data1" using le1 unfolding ityd .
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have ptr1: "eval_ptr (MC_Enc ctx) ms1 (ME_AddrOf tmp) = Some (MP_Addr ?b 0)"
    unfolding ctx_enc eval_ptr_def using lk1 by simp
  \<comment> \<open>the buffer is marked as not initialised\<close>
  have szv: "eval_size (MC_Enc ctx) ms1 (cg_size cg ty) = Some ?N"
    unfolding ctx_enc eval_size_def eval_int_def eval_cg_size(1)[OF fr1 wkd szd] ityd by simp
  have ok1: "ptr_range_ok (MS_Mem ms1) (MP_Addr ?b 0) ?N"
    unfolding ptr_range_ok_def using blk1 le1' by simp
  from ptr_range_ok_write[OF ok1, of "replicate ?N MB_Undef"] obtain m2 where
    wr2: "mem_write (MS_Mem ms1) (MP_Addr ?b 0) (replicate ?N MB_Undef) = Some m2" by auto
  let ?ms2 = "ms1 \<lparr> MS_Mem := m2 \<rparr>"
  have run2: "runs1 ctx ms1 (MS_Uninit (ME_AddrOf tmp) (cg_size cg ty)) ?ms2 MO_Normal"
    by (rule runs1_Uninit[OF ptr1 szv wr2])
  from mem_write_block_length[OF wr2 blk1] obtain data2 where
    blk2: "fmlookup (MM_Blocks m2) ?b = Some data2" and len2: "length data2 = length data1"
    by blast
  have x12: "mextw ?b ms1 ?ms2" by (rule mextw_write[OF wr2 le_refl])
  \<comment> \<open>the tag\<close>
  let ?tv = "MV_Int Unsigned (tag_bits genv dtName) (int (ctor_tag genv dtName c))"
  let ?tb = "encode_val enc ?tv"
  have fits: "int_fits Unsigned (tag_bits genv dtName) (int (ctor_tag genv dtName c))"
    by (rule ctor_tag_fits[OF mem genv_tags])
  have tht: "val_has_ty ?tv (tag_ty genv dtName)" unfolding tag_ty_def using fits by simp
  have tlen: "length ?tb = ?ts"
    using length_encode_val[OF venc tht] by (simp add: tag_ty_def tag_size_def)
  have tev: "eval_expr (MC_Enc ctx) ?ms2 (tag_lit ?env dtName c) = Some ?tv"
    unfolding fr_tag(3)[OF fr] unfolding ctx_enc tag_lit_def using fits by simp
  have ptr2: "eval_ptr (MC_Enc ctx) ?ms2 (ME_AddrOf tmp) = Some (MP_Addr ?b 0)"
    unfolding ctx_enc eval_ptr_def using lk1 by simp
  have ok2: "ptr_range_ok m2 (MP_Addr ?b 0) ?ts"
    unfolding ptr_range_ok_def using blk2 len2 le1' inside by simp
  from ptr_range_ok_write[OF ok2 tlen] obtain m3 where
    wr3: "mem_write m2 (MP_Addr ?b 0) ?tb = Some m3" by blast
  let ?ms3 = "ms1 \<lparr> MS_Mem := m3 \<rparr>"
  have st3: "mem_store (MC_Enc ctx) (MS_Mem ?ms2) (tag_ty ?env dtName) (MP_Addr ?b 0) ?tv = Some m3"
    unfolding ctx_enc fr_tag(1)[OF fr] mem_store_def using tht wr3 by simp
  have run3: "runs1 ctx ?ms2 (MS_Store (tag_ty ?env dtName) (ME_AddrOf tmp) (tag_lit ?env dtName c)) ?ms3 MO_Normal"
    using runs1_Store[OF ptr2 tev st3] by simp
  from mem_write_block_length[OF wr3 blk2] have
    blk3: "fmlookup (MM_Blocks (MS_Mem ?ms3)) ?b = Some (splice 0 ?tb data2)"
    by auto
  let ?data3 = "splice 0 ?tb data2"
  have len3: "length ?data3 = length data1"
    using length_splice[of 0 ?tb data2] tlen len2 le1' inside by simp
  have wr3': "mem_write (MS_Mem ?ms2) (MP_Addr ?b 0) ?tb = Some m3" using wr3 by simp
  have x23: "mextw ?b ?ms2 ?ms3" using mextw_write[OF wr3' le_refl] by simp
  have ext3: "mext ms ?ms3" by (rule mextw_trans'[OF mextw_trans'[OF ext1 x12] x23])
  have nm3: "names_ok ?ms3 s1" by (rule names_ok_cong[OF nm1]) simp
  have fr3: "frame_rel cg fm st ?ms3" by (rule frame_rel_mext[OF fr ext3])
  have lk3: "MiniCSemantics.lookup_var ?ms3 tmp = Some (MVar_Buf ?b)" using lk1 by simp
  have nx3: "MM_Next (MS_Mem ?ms3) = Suc ?b"
    using mem_write_next[OF wr2] mem_write_next[OF wr3] nx1 by simp
  \<comment> \<open>the payload's statements\<close>
  from term_simD[OF IH low1 fr3 nm3 tp sz1 ev1] obtain ms4 where
    run4: "runs ctx ?ms3 S1 ms4 MO_Normal" and ext4: "mext ?ms3 ms4" and nm4: "names_ok ms4 s'"
    and r4: "res_ok (FM_Foot fm \<union> new_blocks ?ms3 ms4) st ms4 e1 pty pv"
    by blast
  have fr4: "frame_rel cg fm st ms4" by (rule frame_rel_mext[OF fr3 ext4])
  have lk4: "MiniCSemantics.lookup_var ms4 tmp = Some (MVar_Buf ?b)" by (rule mextw_var[OF ext4 lk3])
  have blk4: "fmlookup (MM_Blocks (MS_Mem ms4)) ?b = Some ?data3"
    using mextw_below[OF ext4, of ?b] nx3 blk3 by simp
  have ext04: "mext ms ms4" by (rule mext_trans[OF ext3 ext4])
  \<comment> \<open>the payload is stored after the tag\<close>
  have offv: "eval_expr enc ms4 (tag_off ?env dtName) = Some (MV_U64 (int ?ts))"
    unfolding fr_tag(4)[OF fr] unfolding tag_off_def by (rule eval_u64_lit_Some) simp
  have rng: "?ts + gsz genv enc (ity st pty) \<le> length ?data3"
    unfolding ityp len3 using inside le1' by simp
  have bF: "?b \<notin> FM_Foot fm \<union> new_blocks ?ms3 ms4"
    using fr_foot_below[OF fr] nx3 by (auto simp: new_blocks_def)
  have "\<exists>bs m'. runs1 ctx ms4 (store_at cg pty (CodeGenEnv.ptr_add (ME_AddrOf tmp) (tag_off ?env dtName)) e1)
                   (ms4 \<lparr> MS_Mem := m' \<rparr>) MO_Normal
          \<and> mem_write (MS_Mem ms4) (MP_Addr ?b ?ts) bs = Some m'
          \<and> fmlookup (MM_Blocks m') ?b = Some (splice ?ts bs ?data3)
          \<and> length bs = gsz genv enc (ity st pty)
          \<and> rep_val genv enc hmap m' (ity st pty) pv bs"
    by (rule buf_store[OF fr4 pwk pszk r4 vtp lk4 blk4 offv rng bF]) (intro exI conjI)
  then obtain bs5 m5 where
    run5: "runs1 ctx ms4 (store_at cg pty (CodeGenEnv.ptr_add (ME_AddrOf tmp) (tag_off ?env dtName)) e1)
                   (ms4 \<lparr> MS_Mem := m5 \<rparr>) MO_Normal"
    and wr5: "mem_write (MS_Mem ms4) (MP_Addr ?b ?ts) bs5 = Some m5"
    and blk5: "fmlookup (MM_Blocks m5) ?b = Some (splice ?ts bs5 ?data3)"
    and len5: "length bs5 = gsz genv enc (ity st pty)"
    and rep5: "rep_val genv enc hmap m5 (ity st pty) pv bs5"
    by (elim exE conjE)
  let ?ms5 = "ms4 \<lparr> MS_Mem := m5 \<rparr>"
  let ?data5 = "splice ?ts bs5 ?data3"
  have len5': "length bs5 = ?psz" using len5 unfolding ityp .
  have x45: "mextw ?b ms4 ?ms5" by (rule mextw_write[OF wr5 le_refl])
  have ext5: "mext ms ?ms5" by (rule mextw_trans'[OF ext04 x45])
  have nm5: "names_ok ?ms5 s'" by (rule names_ok_cong[OF nm4]) simp
  have lk5: "MiniCSemantics.lookup_var ?ms5 tmp = Some (MVar_Buf ?b)" using lk4 by simp
  have run: "runs ctx ms S ?ms5 MO_Normal"
    unfolding S
    using runs_append[OF run1 runs_Cons[OF run2 runs_Cons[OF run3 runs_append[OF run4 runs_single[OF run5]]]]]
    by simp
  \<comment> \<open>the value in the buffer\<close>
  have nr5: "reach_blocks genv enc m5 (ity st pty) pv bs5 = {}"
    by (rule value_position_reach(2)[OF fr vp' vtp cpl rep5])
  have ld5: "length ?data5 = length data1"
    using length_splice[of ?ts bs5 ?data3] len5' len3 inside le1' by simp
  let ?bs = "slice 0 ?N ?data5"
  have rd: "mem_read (MS_Mem ?ms5) (MP_Addr ?b 0) ?N = Some ?bs"
    using mem_read_block[OF blk5, of 0 ?N] ld5 le1' by simp
  have lbs: "length ?bs = ?N" using ld5 le1' by simp
  have tag: "take ?ts ?bs = ?tb"
  proof -
    have "take ?ts ?bs = slice 0 ?ts ?data5" using inside by (simp add: take_slice min_def)
    also have "\<dots> = slice 0 ?ts ?data3"
      by (rule slice_splice_before) (use len3 inside le1' in simp_all)
    also have "\<dots> = ?tb"
      using slice_splice_same[of 0 ?tb data2] tlen len2 inside le1' by simp
    finally show ?thesis .
  qed
  have pl: "slice ?ts ?psz ?bs = bs5"
  proof -
    have "slice ?ts ?psz ?bs = slice ?ts ?psz ?data5" using slice_slice[OF inside, of 0 ?data5] by simp
    also have "\<dots> = bs5"
      using slice_splice_same[of ?ts bs5 ?data3] len5' len3 inside le1' by simp
    finally show ?thesis .
  qed
  have rep: "rep_val genv enc hmap (MS_Mem ?ms5) ?dty (CV_Variant c pv) ?bs"
    using lkg mem lbs tag rep5[unfolded ityp] pl len by simp
  have reach: "reach_blocks genv enc (MS_Mem ?ms5) ?dty (CV_Variant c pv) ?bs = {}"
    unfolding reach_blocks_Variant_payload[OF lkg] pl using nr5[unfolded ityp] by simp
  have bnew: "?b \<in> new_blocks ms ?ms5"
    using mextw_next[OF ext4] nx3 mem_write_next[OF wr5] by (simp add: new_blocks_def)
  have va: "val_at (new_blocks ms ?ms5) ?ms5 (MP_Addr ?b 0) (ity st ty) v"
  proof -
    have sub: "reach_blocks genv enc (MS_Mem ?ms5) ?dty (CV_Variant c pv) ?bs \<subseteq> new_blocks ms ?ms5"
      unfolding reach by simp
    show ?thesis unfolding ityd v by (rule val_atI[OF _ rd rep sub]) (simp add: bnew)
  qed
  have ev5: "eval_expr enc ?ms5 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr ?b 0))" by (rule buf_addr[OF lk5])
  have stb: "stable (FM_Foot fm \<union> new_blocks ms ?ms5) ?ms5 (ME_AddrOf tmp)" by (rule stable_AddrOf[OF lk5])
  have po: "place_ok (FM_Foot fm \<union> new_blocks ms ?ms5) st ?ms5 (ME_AddrOf tmp) ty v"
    by (rule place_okI[OF ev5 val_at_mono[OF va] stb]) simp
  have res: "res_ok (FM_Foot fm \<union> new_blocks ms ?ms5) st ?ms5 (ME_AddrOf tmp) ty v"
    by (rule res_ok_placeI[OF po sc])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v
              \<and> (scalar_ty ty = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    unfolding e using run ext5 nm5 res ev5 va by blast
qed


section \<open>Records\<close>

(* The offset of a field in the record type as instantiated in the state. *)
definition fld_off :: "'w InterpState \<Rightarrow> (string \<times> CoreType) list \<Rightarrow> string \<Rightarrow> nat" where
  "fld_off st fldTys f
   = field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) (map (\<lambda>(n, t). (n, ity st t)) fldTys) f"

lemma map_of_ity_flds:
  "map_of fldTys f = Some fty \<Longrightarrow> map_of (map (\<lambda>(n, t). (n, ity st t)) fldTys) f = Some (ity st fty)"
  by (induction fldTys) auto

lemma map_fst_ity_flds: "map fst (map (\<lambda>(n, t). (n, ity st t)) fldTys) = map fst fldTys"
  by (induction fldTys) auto

lemma fld_off_bound:
  assumes "map_of fldTys f = Some fty"
  shows "fld_off st fldTys f + gsz genv enc (ity st fty) \<le> gsz genv enc (ity st (CoreTy_Record fldTys))"
  unfolding fld_off_def ity_Record by (rule field_offset_bound[OF map_of_ity_flds[OF assms]])

(* Two fields of a record occupy disjoint ranges. *)
lemma fld_off_disjoint:
  assumes dist: "distinct (map fst fldTys)"
    and f: "map_of fldTys f = Some tf" and g: "map_of fldTys g = Some tg" and ne: "f \<noteq> g"
  shows "fld_off st fldTys f + gsz genv enc (ity st tf) \<le> fld_off st fldTys g
         \<or> fld_off st fldTys g + gsz genv enc (ity st tg) \<le> fld_off st fldTys f"
proof -
  let ?ftys = "map (\<lambda>(n, t). (n, ity st t)) fldTys"
  have dist': "distinct (map fst ?ftys)" unfolding map_fst_ity_flds by (rule dist)
  from map_of_SomeD[OF map_of_ity_flds[OF f, of st]] obtain i where
    i: "i < length ?ftys" and fi: "?ftys ! i = (f, ity st tf)" by (auto simp: in_set_conv_nth)
  from map_of_SomeD[OF map_of_ity_flds[OF g, of st]] obtain j where
    j: "j < length ?ftys" and gj: "?ftys ! j = (g, ity st tg)" by (auto simp: in_set_conv_nth)
  have ij: "i \<noteq> j" using fi gj ne by auto
  from field_offset_disjoint[OF dist' i j ij, of genv "enc_ptr_size enc" "\<lambda>_. 0"]
  show ?thesis unfolding fld_off_def fi gj by simp
qed

lemma eval_fld_off:
  assumes "frame_rel cg fm st ms" and "is_well_kinded (CG_TyEnv cg) (CoreTy_Record fldTys)"
    and "szok st (CoreTy_Record fldTys)"
  shows "eval_expr enc ms (field_off (CG_TyEnv cg) fldTys f) = Some (MV_U64 (int (fld_off st fldTys f)))"
  unfolding fld_off_def by (rule eval_field_off(1)[OF assms])

(* A record all of whose fields reach no block reaches no block. *)
lemma reach_blocks_Record_empty:
  assumes len: "length fvs = length ftys"
    and el: "\<And>i. i < length ftys \<Longrightarrow>
               reach_blocks genv enc mem (snd (ftys ! i)) (snd (fvs ! i))
                 (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys (fst (ftys ! i)))
                        (gsz genv enc (snd (ftys ! i))) bs) = {}"
  shows "reach_blocks genv enc mem (CoreTy_Record ftys) (CV_Record fvs) bs = {}"
proof -
  let ?f = "\<lambda>((n1 :: string, v), (n2, fty)).
               reach_blocks genv enc mem fty v
                 (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ftys n2) (gsz genv enc fty) bs)"
  have "?f z = {}" if "z \<in> set (zip fvs ftys)" for z
  proof -
    from that obtain i where i: "i < length (zip fvs ftys)" and z: "z = zip fvs ftys ! i"
      by (auto simp: in_set_conv_nth)
    obtain n1 v where a: "fvs ! i = (n1, v)" by (cases "fvs ! i")
    obtain n2 fty where b: "ftys ! i = (n2, fty)" by (cases "ftys ! i")
    from el[of i] i a b show ?thesis unfolding z by simp
  qed
  then show ?thesis by simp
qed

(* The lowering of one field of a record: the statements of the term, then
   the store of its result at the offset of the field in the buffer. *)
abbreviation (input) lower_fld :: "CGEnv \<Rightarrow> (string \<times> CoreType) list \<Rightarrow> string \<Rightarrow> string \<times> CoreTerm \<Rightarrow> MStmt list CG" where
  "lower_fld cg fldTys tmp \<equiv>
     (\<lambda>(f, t). cg_bind (cg_lift (CG_Fun cg) ''unknown field'' (map_of fldTys f))
                 (\<lambda>fty. cg_bind (lower_term cg t)
                   (\<lambda>(S, e). cg_return (S @ [store_at cg fty (CodeGenEnv.ptr_add (ME_AddrOf tmp)
                                                                   (field_off (CG_TyEnv cg) fldTys f)) e]))))"

(* The fields of a record, from any point of the list on. The buffer is the
   block b with the bytes data. Afterwards the range of every field that
   was lowered holds the bytes of its value, and the rest of the block is
   as it was. *)
lemma record_fields:
  fixes st :: "'w InterpState" and ms :: "'w MState"
  assumes IH: "\<And>j t. j < k \<Longrightarrow> t \<in> snd ` set fs \<Longrightarrow> term_sim j t"
    and low: "cg_mapM (lower_fld cg fldTys tmp) fs s = Inr (rs, s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and wkr: "is_well_kinded (CG_TyEnv cg) (CoreTy_Record fldTys)" and szr: "szok st (CoreTy_Record fldTys)"
    and distT: "distinct (map fst fldTys)" and distF: "distinct (map fst fs)"
    and ftyp: "\<And>f t. (f, t) \<in> set fs \<Longrightarrow>
                \<exists>fty. map_of fldTys f = Some fty \<and> core_term_type (CG_TyEnv cg) NotGhost t = Some fty
                      \<and> is_complete_type fty \<and> term_szok cg st t"
    and ev: "interp_term_list d j st (map snd fs) = Inr vs" and jk: "j \<le> k"
    and na: "\<forall>v \<in> set vs. \<not> is_allocated (IS_ExternAlloc st) v"
    and lk: "MiniCSemantics.lookup_var ms tmp = Some (MVar_Buf b)"
    and bnx: "b < MM_Next (MS_Mem ms)" and foot: "FM_Foot fm \<subseteq> {..<b}"
    and blk: "fmlookup (MM_Blocks (MS_Mem ms)) b = Some data"
    and room: "gsz genv enc (ity st (CoreTy_Record fldTys)) \<le> length data"
  shows "\<exists>ms' data'. runs ctx ms (concat rs) ms' MO_Normal \<and> mextw b ms ms' \<and> names_ok ms' s'
           \<and> fmlookup (MM_Blocks (MS_Mem ms')) b = Some data' \<and> length data' = length data
           \<and> length vs = length fs
           \<and> (\<forall>i < length fs. \<forall>fty. map_of fldTys (fst (fs ! i)) = Some fty \<longrightarrow>
                 unalloc_rep (ity st fty) (vs ! i)
                   (slice (fld_off st fldTys (fst (fs ! i))) (gsz genv enc (ity st fty)) data'))
           \<and> (\<forall>ofs n. (\<forall>f t fty. (f, t) \<in> set fs \<longrightarrow> map_of fldTys f = Some fty \<longrightarrow>
                          ofs + n \<le> fld_off st fldTys f \<or> fld_off st fldTys f + gsz genv enc (ity st fty) \<le> ofs)
                       \<longrightarrow> slice ofs n data' = slice ofs n data)"
  using assms
proof (induction fs arbitrary: s rs ms data vs j)
  case Nil
  from Nil.prems(2) have rs: "rs = []" and s': "s' = s" by simp_all
  from Nil.prems(10) have vs: "vs = []" by (cases j) simp_all
  show ?case unfolding rs vs s'
    using Nil.prems(4,16) by (intro exI[of _ ms] exI[of _ data]) simp
next
  case (Cons ft fs)
  obtain f t where ft: "ft = (f, t)" by (cases ft)
  note IH = Cons.prems(1) and low = Cons.prems(2) and fr = Cons.prems(3) and nm = Cons.prems(4)
    and wkr = Cons.prems(5) and szr = Cons.prems(6) and distT = Cons.prems(7) and distF = Cons.prems(8)
    and ftyp = Cons.prems(9) and ev = Cons.prems(10) and jk = Cons.prems(11) and na = Cons.prems(12)
    and lk = Cons.prems(13) and bnx = Cons.prems(14) and foot = Cons.prems(15) and blk = Cons.prems(16)
    and room = Cons.prems(17)
  \<comment> \<open>the lowering\<close>
  from low obtain y s1 rs' where fx: "lower_fld cg fldTys tmp ft s = Inr (y, s1)"
    and low': "cg_mapM (lower_fld cg fldTys tmp) fs s1 = Inr (rs', s')" and rs: "rs = y # rs'"
    by (auto elim!: cg_bind_InrE)
  from fx[unfolded ft] obtain fty S1 e1 where mo: "map_of fldTys f = Some fty"
    and lt: "lower_term cg t s = Inr ((S1, e1), s1)"
    and y: "y = S1 @ [store_at cg fty (CodeGenEnv.ptr_add (ME_AddrOf tmp) (field_off (CG_TyEnv cg) fldTys f)) e1]"
    by (auto elim!: cg_bind_InrE simp: cg_lift_Inr split: prod.splits)
  \<comment> \<open>typing\<close>
  from ftyp[of f t] mo have tt: "core_term_type (CG_TyEnv cg) NotGhost t = Some fty"
    and cpl: "is_complete_type fty" and szt: "term_szok cg st t"
    unfolding ft by auto
  have wkf: "is_well_kinded (CG_TyEnv cg) fty" by (rule fr_type_wk[OF fr tt])
  from term_all_type[OF szt] tt have szf: "szok st fty" by auto
  \<comment> \<open>the Core run\<close>
  from ev obtain j' v1 vs' where j: "j = Suc j'" and ev1: "interp_term d j' st t = Inr v1"
    and ev2: "interp_term_list d j' st (map snd fs) = Inr vs'" and vs: "vs = v1 # vs'"
    unfolding ft by (cases j) (auto split: sum.splits)
  have j'k: "j' < k" and j'k': "j' \<le> k" using j jk by simp_all
  have vp1: "value_position st (Inr v1) = Inr v1" using na vs by (simp add: value_position_Inr_iff)
  have vt1: "value_has_type genv v1 (ity st fty)" by (rule fr_term_typed(1)[OF fr tt ev1])
  \<comment> \<open>the statements of the field\<close>
  have T: "term_sim j' t" by (rule IH[OF j'k]) (simp add: ft)
  from term_simD[OF T lt fr nm tt szt ev1] obtain ms1 where
    run1: "runs ctx ms S1 ms1 MO_Normal" and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and r1: "res_ok (FM_Foot fm \<union> new_blocks ms ms1) st ms1 e1 fty v1"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have lk1: "MiniCSemantics.lookup_var ms1 tmp = Some (MVar_Buf b)" by (rule mextw_var[OF ext1 lk])
  have blk1: "fmlookup (MM_Blocks (MS_Mem ms1)) b = Some data" using mextw_below[OF ext1 bnx] blk by simp
  \<comment> \<open>the store\<close>
  let ?off = "fld_off st fldTys f" and ?sz = "gsz genv enc (ity st fty)"
  have offv: "eval_expr enc ms1 (field_off (CG_TyEnv cg) fldTys f) = Some (MV_U64 (int ?off))"
    by (rule eval_fld_off[OF fr1 wkr szr])
  have rng: "?off + ?sz \<le> length data" using fld_off_bound[OF mo, of st] room by simp
  have bF: "b \<notin> FM_Foot fm \<union> new_blocks ms ms1" using foot bnx by (auto simp: new_blocks_def)
  have "\<exists>bs m'. runs1 ctx ms1 (store_at cg fty (CodeGenEnv.ptr_add (ME_AddrOf tmp) (field_off (CG_TyEnv cg) fldTys f)) e1)
                   (ms1 \<lparr> MS_Mem := m' \<rparr>) MO_Normal
          \<and> mem_write (MS_Mem ms1) (MP_Addr b ?off) bs = Some m'
          \<and> fmlookup (MM_Blocks m') b = Some (splice ?off bs data)
          \<and> length bs = ?sz
          \<and> rep_val genv enc hmap m' (ity st fty) v1 bs"
    by (rule buf_store[OF fr1 wkf szf r1 vt1 lk1 blk1 offv rng bF]) (intro exI conjI)
  then obtain bs m2 where
    run2: "runs1 ctx ms1 (store_at cg fty (CodeGenEnv.ptr_add (ME_AddrOf tmp) (field_off (CG_TyEnv cg) fldTys f)) e1)
                   (ms1 \<lparr> MS_Mem := m2 \<rparr>) MO_Normal"
    and wr2: "mem_write (MS_Mem ms1) (MP_Addr b ?off) bs = Some m2"
    and blk2: "fmlookup (MM_Blocks m2) b = Some (splice ?off bs data)"
    and len2: "length bs = ?sz"
    and rep2: "rep_val genv enc hmap m2 (ity st fty) v1 bs"
    by (elim exE conjE)
  let ?ms2 = "ms1 \<lparr> MS_Mem := m2 \<rparr>" and ?data2 = "splice ?off bs data"
  have ur: "unalloc_rep (ity st fty) v1 bs"
    by (rule unalloc_repI[OF rep2 value_position_reach(2)[OF fr vp1 vt1 cpl rep2]])
  have ld2: "length ?data2 = length data" using length_splice[of ?off bs data] len2 rng by simp
  have x01: "mextw b ms ms1" by (rule mext_weaken[OF ext1]) (use bnx in simp)
  have x12: "mextw b ms1 ?ms2" by (rule mextw_write[OF wr2 le_refl])
  have fr2: "frame_rel cg fm st ?ms2" by (rule frame_rel_mextw[OF fr1 x12 foot])
  have nm2: "names_ok ?ms2 s1" by (rule names_ok_cong[OF nm1]) simp
  have lk2: "MiniCSemantics.lookup_var ?ms2 tmp = Some (MVar_Buf b)" using lk1 by simp
  have bnx2: "b < MM_Next (MS_Mem ?ms2)" using mextw_next[OF ext1] mem_write_next[OF wr2] bnx by simp
  have blk2': "fmlookup (MM_Blocks (MS_Mem ?ms2)) b = Some ?data2" using blk2 by simp
  have room2: "gsz genv enc (ity st (CoreTy_Record fldTys)) \<le> length ?data2" using room ld2 by simp
  \<comment> \<open>the other fields\<close>
  have IH': "\<And>j t. j < k \<Longrightarrow> t \<in> snd ` set fs \<Longrightarrow> term_sim j t" using IH by auto
  have distF': "distinct (map fst fs)" using distF by simp
  have ftyp': "\<And>f t. (f, t) \<in> set fs \<Longrightarrow>
                \<exists>fty. map_of fldTys f = Some fty \<and> core_term_type (CG_TyEnv cg) NotGhost t = Some fty
                      \<and> is_complete_type fty \<and> term_szok cg st t"
    using ftyp by auto
  have na': "\<forall>v \<in> set vs'. \<not> is_allocated (IS_ExternAlloc st) v" using na vs by simp
  from Cons.IH[OF IH' low' fr2 nm2 wkr szr distT distF' ftyp' ev2 j'k' na' lk2 bnx2 foot blk2' room2]
  obtain ms' data' where run3: "runs ctx ?ms2 (concat rs') ms' MO_Normal" and x23: "mextw b ?ms2 ms'"
    and nm': "names_ok ms' s'"
    and blk': "fmlookup (MM_Blocks (MS_Mem ms')) b = Some data'" and ld': "length data' = length ?data2"
    and lvs: "length vs' = length fs"
    and reps: "\<And>i fty. i < length fs \<Longrightarrow> map_of fldTys (fst (fs ! i)) = Some fty \<Longrightarrow>
                 unalloc_rep (ity st fty) (vs' ! i)
                   (slice (fld_off st fldTys (fst (fs ! i))) (gsz genv enc (ity st fty)) data')"
    and kept: "\<And>ofs n. (\<forall>f t fty. (f, t) \<in> set fs \<longrightarrow> map_of fldTys f = Some fty \<longrightarrow>
                          ofs + n \<le> fld_off st fldTys f \<or> fld_off st fldTys f + gsz genv enc (ity st fty) \<le> ofs)
                       \<Longrightarrow> slice ofs n data' = slice ofs n ?data2"
    by blast
  \<comment> \<open>together\<close>
  have run: "runs ctx ms (concat rs) ms' MO_Normal"
    unfolding rs y using runs_append[OF runs_snoc[OF run1 run2] run3] by simp
  have ext: "mextw b ms ms'" by (rule mextw_trans'[OF mextw_trans'[OF x01 x12] x23])
  have ld: "length data' = length data" using ld' ld2 by simp
  have lvs': "length vs = length (ft # fs)" using lvs vs by simp
  \<comment> \<open>the bytes of this field are not touched by the stores of the others\<close>
  have fnot: "f \<notin> fst ` set fs" using distF unfolding ft by simp
  have head_kept: "slice ?off ?sz data' = bs"
  proof -
    have "slice ?off ?sz data' = slice ?off ?sz ?data2"
    proof (rule kept, intro allI impI)
      fix g t' gty assume g: "(g, t') \<in> set fs" and mg: "map_of fldTys g = Some gty"
      have ne: "f \<noteq> g" using fnot g by force
      from fld_off_disjoint[OF distT mo mg ne, of st]
      show "?off + ?sz \<le> fld_off st fldTys g \<or> fld_off st fldTys g + gsz genv enc (ity st gty) \<le> ?off" .
    qed
    also have "\<dots> = bs" using slice_splice_same[of ?off bs data] len2 rng by simp
    finally show ?thesis .
  qed
  have reps': "\<forall>i < length (ft # fs). \<forall>fty. map_of fldTys (fst ((ft # fs) ! i)) = Some fty \<longrightarrow>
                 unalloc_rep (ity st fty) (vs ! i)
                   (slice (fld_off st fldTys (fst ((ft # fs) ! i))) (gsz genv enc (ity st fty)) data')"
  proof (intro allI impI)
    fix i fty' assume i: "i < length (ft # fs)" and m': "map_of fldTys (fst ((ft # fs) ! i)) = Some fty'"
    show "unalloc_rep (ity st fty') (vs ! i)
            (slice (fld_off st fldTys (fst ((ft # fs) ! i))) (gsz genv enc (ity st fty')) data')"
    proof (cases i)
      case 0
      with m' mo have "fty' = fty" unfolding ft by simp
      then show ?thesis unfolding 0 vs ft using ur head_kept by simp
    next
      case (Suc i')
      with i have i': "i' < length fs" by simp
      from reps[OF i', of fty'] m' show ?thesis unfolding Suc vs by simp
    qed
  qed
  have kept': "\<forall>ofs n. (\<forall>f t fty. (f, t) \<in> set (ft # fs) \<longrightarrow> map_of fldTys f = Some fty \<longrightarrow>
                          ofs + n \<le> fld_off st fldTys f \<or> fld_off st fldTys f + gsz genv enc (ity st fty) \<le> ofs)
                       \<longrightarrow> slice ofs n data' = slice ofs n data"
  proof (intro allI impI)
    fix ofs n
    assume dj: "\<forall>f t fty. (f, t) \<in> set (ft # fs) \<longrightarrow> map_of fldTys f = Some fty \<longrightarrow>
                  ofs + n \<le> fld_off st fldTys f \<or> fld_off st fldTys f + gsz genv enc (ity st fty) \<le> ofs"
    have "slice ofs n data' = slice ofs n ?data2" by (rule kept) (use dj in auto)
    also have "\<dots> = slice ofs n data"
    proof (rule slice_splice_disjoint)
      from dj[rule_format, of f t fty] mo show "ofs + n \<le> ?off \<or> ?off + length bs \<le> ofs"
        unfolding ft len2 by simp
      show "?off + length bs \<le> length data" using len2 rng by simp
    qed
    finally show "slice ofs n data' = slice ofs n data" .
  qed
  show ?case
    using run ext nm' blk' ld lvs' reps' kept' by blast
qed

(* A buffer temporary; each field is stored right after its statements.
   Core evaluates the fields as a list (interp_term_list), each at a fuel of
   its own below k. The fields are value positions, so their bytes reach no
   block and the whole value is in the temporary. *)
lemma term_sim_own_Record:
  assumes IH: "\<And>j t. j < k \<Longrightarrow> t \<in> snd ` set flds \<Longrightarrow> term_sim j t"
  shows "term_sim_own (Suc k) (CoreTm_Record flds)"
proof (rule term_sim_ownI)
  fix cg s S e s' fm and st :: "'w InterpState" and ms :: "'w MState" and ty v
  assume low: "lower_term cg (CoreTm_Record flds) s = Inr ((S, e), s')"
    and fr: "frame_rel cg fm st ms" and nm: "names_ok ms s"
    and ty: "core_term_type (CG_TyEnv cg) NotGhost (CoreTm_Record flds) = Some ty"
    and sz: "term_szok cg st (CoreTm_Record flds)"
    and ev: "interp_term d (Suc k) st (CoreTm_Record flds) = Inr v"
  let ?env = "CG_TyEnv cg"
  \<comment> \<open>typing\<close>
  from ty obtain tys where rec0: "ty = CoreTy_Record (zip (map fst flds) tys)"
    and dist: "distinct (map fst flds)"
    and th: "those (map (\<lambda>(name, tm). core_term_type ?env NotGhost tm) flds) = Some tys"
    and cpls: "list_all is_complete_type tys"
    by (auto split: option.splits if_splits)
  have len: "length tys = length flds" using those_Some_nth[OF th] by simp
  define fldTys where "fldTys = zip (map fst flds) tys"
  have rec: "ty = CoreTy_Record fldTys" unfolding fldTys_def by (rule rec0)
  have distT: "distinct (map fst fldTys)" unfolding fldTys_def using dist len by simp
  have ftyp: "\<exists>fty. map_of fldTys f = Some fty \<and> core_term_type ?env NotGhost t = Some fty
                      \<and> is_complete_type fty \<and> term_szok cg st t" if ft: "(f, t) \<in> set flds" for f t
  proof -
    from record_field_typed[OF ty[unfolded rec] ft] obtain fty where mo: "map_of fldTys f = Some fty"
      and tt: "core_term_type ?env NotGhost t = Some fty" by blast
    have "fty \<in> set tys" using map_of_SomeD[OF mo] unfolding fldTys_def by (auto dest: set_zip_rightD)
    then have "is_complete_type fty" using cpls by (simp add: list_all_iff)
    then show ?thesis using mo tt term_all_Record[OF sz ft] by blast
  qed
  have sc: "scalar_ty ty = None" unfolding rec by simp
  have wkd: "is_well_kinded ?env ty" by (rule fr_type_wk[OF fr ty])
  from term_all_type[OF sz] ty have szd: "szok st ty" by auto
  \<comment> \<open>the lowering\<close>
  have unf: "lower_term cg (CoreTm_Record flds) s =
      cg_bind (fresh_name (CG_Fun cg) ''rec'')
        (\<lambda>tmp. cg_bind (cg_mapM (lower_fld cg fldTys tmp) flds)
          (\<lambda>rs. cg_return ([MS_DeclBuf tmp (buf_size (cg_size cg ty))] @ concat rs, ME_AddrOf tmp))) s"
    unfolding lower_term.simps by (simp add: cg_bind_def ty_of_Some[OF ty] rec)
  from low[unfolded unf] obtain tmp s1 where fn: "fresh_name (CG_Fun cg) ''rec'' s = Inr (tmp, s1)"
    and r1: "cg_bind (cg_mapM (lower_fld cg fldTys tmp) flds)
          (\<lambda>rs. cg_return ([MS_DeclBuf tmp (buf_size (cg_size cg ty))] @ concat rs, ME_AddrOf tmp)) s1 = Inr ((S, e), s')"
    by (rule cg_bind_InrE)
  from r1 obtain rs s2 where lm0: "cg_mapM (lower_fld cg fldTys tmp) flds s1 = Inr (rs, s2)"
    and r2: "cg_return ([MS_DeclBuf tmp (buf_size (cg_size cg ty))] @ concat rs, ME_AddrOf tmp) s2 = Inr ((S, e), s')"
    by (rule cg_bind_InrE)
  from r2 have S: "S = [MS_DeclBuf tmp (buf_size (cg_size cg ty))] @ concat rs"
    and e: "e = ME_AddrOf tmp" and s2: "s2 = s'" by (auto simp: cg_return_def)
  note lm = lm0[unfolded s2]
  \<comment> \<open>the Core run\<close>
  from ev obtain vals where vpl: "value_position_list st (interp_term_list d k st (map snd flds)) = Inr vals"
    and v: "v = CV_Record (zip (map fst flds) vals)"
    by (auto split: sum.splits)
  from vpl[unfolded value_position_list_Inr_iff] fr_mode[OF fr]
  have evl: "interp_term_list d k st (map snd flds) = Inr vals"
    and na: "\<forall>v \<in> set vals. \<not> is_allocated (IS_ExternAlloc st) v"
    by simp_all
  \<comment> \<open>the buffer\<close>
  let ?b = "MM_Next (MS_Mem ms)"
  from buf_decl[OF fr nm fn wkd szd sc] obtain ms1 data1 where
    run1: "runs ctx ms [MS_DeclBuf tmp (buf_size (cg_size cg ty))] ms1 MO_Normal"
    and ext1: "mext ms ms1" and nm1: "names_ok ms1 s1"
    and nx1: "MM_Next (MS_Mem ms1) = Suc ?b"
    and lk1: "MiniCSemantics.lookup_var ms1 tmp = Some (MVar_Buf ?b)"
    and blk1: "fmlookup (MM_Blocks (MS_Mem ms1)) ?b = Some data1"
    and le1: "gsz genv enc (ity st ty) \<le> length data1"
    by blast
  have fr1: "frame_rel cg fm st ms1" by (rule frame_rel_mext[OF fr ext1])
  have bnx: "?b < MM_Next (MS_Mem ms1)" using nx1 by simp
  \<comment> \<open>the fields\<close>
  from record_fields[OF IH lm fr1 nm1 wkd[unfolded rec] szd[unfolded rec] distT dist ftyp evl le_refl na
                       lk1 bnx fr_foot_below[OF fr] blk1 le1[unfolded rec]]
  obtain ms2 data2 where run2: "runs ctx ms1 (concat rs) ms2 MO_Normal" and x12: "mextw ?b ms1 ms2"
    and nm2: "names_ok ms2 s'"
    and blk2: "fmlookup (MM_Blocks (MS_Mem ms2)) ?b = Some data2" and ld2: "length data2 = length data1"
    and lvs: "length vals = length flds"
    and reps: "\<And>i fty. i < length flds \<Longrightarrow> map_of fldTys (fst (flds ! i)) = Some fty \<Longrightarrow>
                 unalloc_rep (ity st fty) (vals ! i)
                   (slice (fld_off st fldTys (fst (flds ! i))) (gsz genv enc (ity st fty)) data2)"
    by blast
  have ext: "mext ms ms2" by (rule mextw_trans'[OF ext1 x12])
  have run: "runs ctx ms S ms2 MO_Normal" unfolding S by (rule runs_append[OF run1 run2])
  have lk2: "MiniCSemantics.lookup_var ms2 tmp = Some (MVar_Buf ?b)" by (rule mextw_var[OF x12 lk1])
  \<comment> \<open>the value in the buffer\<close>
  let ?ftys = "map (\<lambda>(n, t). (n, ity st t)) fldTys"
  let ?fvs = "zip (map fst flds) vals"
  let ?N = "gsz genv enc (CoreTy_Record ?ftys)"
  have ityr: "ity st ty = CoreTy_Record ?ftys" unfolding rec by (rule ity_Record)
  have room: "?N \<le> length data2" using le1 ld2 unfolding ityr by simp
  let ?bs = "slice 0 ?N data2"
  have rd: "mem_read (MS_Mem ms2) (MP_Addr ?b 0) ?N = Some ?bs"
    using mem_read_block[OF blk2, of 0 ?N] room by simp
  have lbs: "length ?bs = ?N" using room by simp
  have lenT: "length ?ftys = length flds" unfolding fldTys_def using len by simp
  have fld: "fst (?fvs ! i) = fst (?ftys ! i)
             \<and> unalloc_rep (snd (?ftys ! i)) (snd (?fvs ! i))
                 (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ?ftys (fst (?ftys ! i)))
                        (gsz genv enc (snd (?ftys ! i))) ?bs)"
    if i: "i < length ?ftys" for i
  proof -
    from i lenT have i': "i < length flds" by simp
    have nT: "?ftys ! i = (fst (flds ! i), ity st (tys ! i))"
      unfolding fldTys_def using i' len by simp
    have nV: "?fvs ! i = (fst (flds ! i), vals ! i)" using i' lvs by simp
    have mo: "map_of fldTys (fst (flds ! i)) = Some (tys ! i)"
      unfolding fldTys_def using map_of_zip_nth[of "map fst flds" tys i] dist len i' by simp
    note ur = reps[OF i' mo]
    have inside: "fld_off st fldTys (fst (flds ! i)) + gsz genv enc (ity st (tys ! i)) \<le> ?N"
      using fld_off_bound[OF mo, of st] unfolding rec[symmetric] ityr .
    have sl: "slice (fld_off st fldTys (fst (flds ! i))) (gsz genv enc (ity st (tys ! i))) ?bs
              = slice (fld_off st fldTys (fst (flds ! i))) (gsz genv enc (ity st (tys ! i))) data2"
      using slice_slice[OF inside, of 0 data2] by simp
    show ?thesis unfolding nT nV fst_conv snd_conv fld_off_def[symmetric] sl using ur by simp
  qed
  have rep: "rep_val genv enc hmap (MS_Mem ms2) (CoreTy_Record ?ftys) (CV_Record ?fvs) ?bs"
  proof (rule rep_val_Record_I)
    show "distinct (map fst ?ftys)" unfolding map_fst_ity_flds by (rule distT)
    show "length ?bs = gsz genv enc (CoreTy_Record ?ftys)" by (rule lbs)
    show "length ?fvs = length ?ftys" using lenT lvs by simp
    fix i assume i: "i < length ?ftys"
    from fld[OF i] show "fst (?fvs ! i) = fst (?ftys ! i)
           \<and> rep_val genv enc hmap (MS_Mem ms2) (snd (?ftys ! i)) (snd (?fvs ! i))
               (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ?ftys (fst (?ftys ! i)))
                      (gsz genv enc (snd (?ftys ! i))) ?bs)"
      using unalloc_repD(1) by blast
  qed
  have reach: "reach_blocks genv enc (MS_Mem ms2) (CoreTy_Record ?ftys) (CV_Record ?fvs) ?bs = {}"
  proof (rule reach_blocks_Record_empty)
    show "length ?fvs = length ?ftys" using lenT lvs by simp
    fix i assume i: "i < length ?ftys"
    from fld[OF i] show "reach_blocks genv enc (MS_Mem ms2) (snd (?ftys ! i)) (snd (?fvs ! i))
                 (slice (field_offset genv (enc_ptr_size enc) (\<lambda>_. 0) ?ftys (fst (?ftys ! i)))
                        (gsz genv enc (snd (?ftys ! i))) ?bs) = {}"
      using unalloc_repD(2) by blast
  qed
  have bnew: "?b \<in> new_blocks ms ms2" using mextw_next[OF x12] nx1 by (simp add: new_blocks_def)
  have va: "val_at (new_blocks ms ms2) ms2 (MP_Addr ?b 0) (ity st ty) v"
  proof -
    have sub: "reach_blocks genv enc (MS_Mem ms2) (CoreTy_Record ?ftys) (CV_Record ?fvs) ?bs \<subseteq> new_blocks ms ms2"
      unfolding reach by simp
    show ?thesis unfolding ityr v by (rule val_atI[OF _ rd rep sub]) (simp add: bnew)
  qed
  have ev2: "eval_expr enc ms2 (ME_AddrOf tmp) = Some (MV_Ptr (MP_Addr ?b 0))" by (rule buf_addr[OF lk2])
  have stb: "stable (FM_Foot fm \<union> new_blocks ms ms2) ms2 (ME_AddrOf tmp)" by (rule stable_AddrOf[OF lk2])
  have po: "place_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 (ME_AddrOf tmp) ty v"
    by (rule place_okI[OF ev2 val_at_mono[OF va] stb]) simp
  have res: "res_ok (FM_Foot fm \<union> new_blocks ms ms2) st ms2 (ME_AddrOf tmp) ty v"
    by (rule res_ok_placeI[OF po sc])
  show "\<exists>ms'. runs ctx ms S ms' MO_Normal \<and> mext ms ms' \<and> names_ok ms' s'
              \<and> res_ok (FM_Foot fm \<union> new_blocks ms ms') st ms' e ty v
              \<and> (scalar_ty ty = None \<longrightarrow>
                   (\<exists>q. eval_expr enc ms' e = Some (MV_Ptr q)
                        \<and> val_at (new_blocks ms ms') ms' q (ity st ty) v))"
    unfolding e using run ext nm2 res ev2 va by blast
qed

end

end
