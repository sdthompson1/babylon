theory GlobalInit
  imports GlobalInitValue
begin

(* ========================================================================== *)
(* Stage 6e: global initialisation                                            *)
(* (minic/DESIGN.md, sections 3.7 and 12.6)                                   *)
(* ========================================================================== *)

(* The state after global initialisation (global_init, the last theorem):
   the allocation of the globals succeeds and the statements that
   lower_globals made run, without undefined behaviour, to a state in which
   every global of the module is represented at its type in its own block.
   GlobalInitBase.thy has the setting and GlobalInitValue.thy the
   initialisation of one value. *)

context ginit
begin


section \<open>The initialisation of the globals\<close>

(* The block of a global of the module is live and has room for its type;
   its variable is bound. *)
lemma global_block:
  assumes gty: "fmlookup (TE_GlobalVars genv) g = Some ty" and inl: "(g, global_decl genv ty) \<in> set GL"
    and sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cl: "type_tyvars ty = {}"
  shows "fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty (gblk g) | None \<Rightarrow> MVar_Buf (gblk g))"
    and "\<exists>n. gsz genv enc ty \<le> n \<and> fmlookup (MM_Blocks M0) (gblk g) = Some (replicate n (MB_Byte 0))"
proof -
  note at = global_at_gblk[OF inl]
  show "fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty (gblk g) | None \<Rightarrow> MVar_Buf (gblk g))"
    using at unfolding global_at_def global_decl_def by (auto split: option.splits)
  show "\<exists>n. gsz genv enc ty \<le> n \<and> fmlookup (MM_Blocks M0) (gblk g) = Some (replicate n (MB_Byte 0))"
  proof (cases "scalar_ty ty")
    case (Some cty)
    have "fmlookup (MM_Blocks M0) (gblk g) = Some (replicate (ty_width enc cty) (MB_Byte 0))"
      using at unfolding global_at_def global_decl_def Some by simp
    then show ?thesis using scalar_ty_width[OF Some, of enc genv] by auto
  next
    case None
    from at obtain n where n: "eval_size enc (closed_state w) (buf_size (size_of genv ty)) = Some n"
      and lk: "fmlookup (MM_Blocks M0) (gblk g) = Some (replicate n (MB_Byte 0))"
      unfolding global_at_def global_decl_def None by auto
    have lt: "gsz genv enc ty < u64_max" by (rule size_fits_lt[OF sf])
    obtain k where k: "eval_size enc (closed_state w) (buf_size (size_of genv ty)) = Some k" and le: "gsz genv enc ty \<le> k"
      by (rule eval_buf_size[OF size_of_closed_eval[OF cl sf] lt])
    from n k have "n = k" by simp
    then show ?thesis using lk le by auto
  qed
qed

(* The initialisation statements of all the globals run from the allocated
   memory, and afterwards every global is represented in its block. *)
lemma globals_run:
  assumes lgm: "cg_mapM (lower_global_f genv) gvs gst0 = Inr (rs, gst')" and gl: "GL = concat (map fst rs)"
  shows "\<exists>mem'. runs ctx (gstate M0) (concat (map snd rs)) (gstate mem') MO_Normal \<and> shaped mem'
          \<and> (\<forall>g v ty. (g, v) \<in> set gvs \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty
                \<longrightarrow> cell_rep genv enc hmap mem' ty v (gblk g, 0))"
proof -
  define mk where "mk = (\<lambda>(gv :: string \<times> CoreValue, r :: (string \<times> MGlobal) list \<times> MStmt list).
      \<lparr> II_Bufs = tl (fst r), II_Stmts = snd r, II_Ty = the (fmlookup (TE_GlobalVars genv) (fst gv)),
        II_Val = snd gv, II_Blk = gblk (fst gv), II_Off = 0 \<rparr>)"
  define cs where "cs = map mk (zip gvs rs)"
  note la = cg_mapM_list_all2[OF lgm]
  have len: "length rs = length gvs" using list_all2_lengthD[OF la] by simp
  have lcs: "length cs = length gvs" unfolding cs_def using len by simp
  (* one global *)
  have one: "\<exists>ty gs S s1 s2. fmlookup (TE_GlobalVars genv) g = Some ty
               \<and> init_value genv g ty v (ME_AddrOf g) s1 = Inr ((gs, S), s2)
               \<and> rs ! i = ((g, global_decl genv ty) # gs, S)
               \<and> cs ! i = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
    if i: "i < length gvs" and gv: "gvs ! i = (g, v)" for i g v
  proof -
    from list_all2_nthD[OF la i] gv obtain s1 s2 where f: "lower_global_f genv (g, v) s1 = Inr (rs ! i, s2)" by auto
    from f obtain ty gs S where gty: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and iv: "init_value genv g ty v (ME_AddrOf g) s1 = Inr ((gs, S), s2)"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)"
      by (rule lower_global_f_InrE)
    have "cs ! i = mk (gvs ! i, rs ! i)" unfolding cs_def using i len by simp
    then have "cs ! i = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
      unfolding gv r mk_def by (simp add: gty)
    then show ?thesis using gty iv r by blast
  qed
  have stmts: "map II_Stmts cs = map snd rs"
    by (rule nth_equalityI) (use lcs len one in \<open>auto simp: mk_def cs_def\<close>)
  have bufs: "map (\<lambda>c. map fst (II_Bufs c)) cs = map tl (map (\<lambda>r. map fst (fst r)) rs)"
    by (rule nth_equalityI) (use lcs len in \<open>auto simp: mk_def cs_def map_tl\<close>)
  have names_GL: "map fst GL = concat (map (\<lambda>r. map fst (fst r)) rs)" unfolding gl by (simp add: map_concat comp_def)
  have dGL: "distinct (concat (map (\<lambda>r. map fst (fst r)) rs))"
    using globals_names(1) unfolding names_GL .
  (* the parts of an item *)
  have item: "\<exists>i g v ty gs S s1 s2. i < length gvs \<and> gvs ! i = (g, v) \<and> fmlookup (TE_GlobalVars genv) g = Some ty
               \<and> init_value genv g ty v (ME_AddrOf g) s1 = Inr ((gs, S), s2)
               \<and> rs ! i = ((g, global_decl genv ty) # gs, S)
               \<and> c = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
    if c: "c \<in> set cs" for c
  proof -
    from c obtain i where i: "i < length gvs" and e: "cs ! i = c" using lcs by (auto simp: in_set_conv_nth)
    obtain g v where gv: "gvs ! i = (g, v)" by (cases "gvs ! i")
    from one[OF i gv] e show ?thesis using i gv by blast
  qed
  have in_GL: "set (fst (rs ! i)) \<subseteq> set GL" if "i < length gvs" for i
    unfolding gl using that len by (auto intro!: bexI[of _ "rs ! i"])
  (* the premises of init_seq *)
  have cl: "\<forall>c \<in> set cs. ii_claim c"
  proof
    fix c assume "c \<in> set cs"
    from item[OF this] obtain i g v ty gs S s1 s2 where i: "i < length gvs" and gv: "gvs ! i = (g, v)"
      and gty: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and iv: "init_value genv g ty v (ME_AddrOf g) s1 = Inr ((gs, S), s2)"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)"
      and c: "c = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
      by blast
    have mem: "(g, v) \<in> set gvs" using i gv by (metis nth_mem)
    from gvs_typed[OF mem] gty have vt: "value_has_type genv v ty"
      and sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cty: "type_tyvars ty = {}" by auto
    have inl: "(g, global_decl genv ty) \<in> set GL" and gsub: "set gs \<subseteq> set GL" using in_GL[OF i] unfolding r by auto
    note gb = global_block[OF gty inl sf cty]
    have ba: "base_at (ME_AddrOf g) (gblk g) 0" by (rule base_at_AddrOf) (simp add: gb(1))
    have ib: "inblock (gblk g) (0 + gsz genv enc ty)" using gb(2) unfolding inblock_def by auto
    have ri: "rs ! i \<in> set rs" using i len by simp
    have mi: "map fst (fst (rs ! i)) \<in> set (map (\<lambda>r. map fst (fst r)) rs)" using ri by auto
    have "hd (map fst (fst (rs ! i))) \<notin> set (tl (map fst (fst (rs ! i))))"
      by (rule distinct_concat_hd_tl[OF dGL mi mi]) (simp add: r)
    then have gn: "g \<notin> fst ` set gs" unfolding r by simp
    have nbk: "gblk g \<notin> gblk ` fst ` set gs"
    proof
      assume "gblk g \<in> gblk ` fst ` set gs"
      then obtain n where n: "n \<in> fst ` set gs" and e: "gblk g = gblk n" by blast
      have gG: "g \<in> fst ` set GL" using inl by force
      have nG: "n \<in> fst ` set GL" using n gsub by auto
      have "g = n" by (rule inj_onD[OF gblk_inj e gG nG])
      then show False using gn n by simp
    qed
    show "ii_claim c" unfolding c using init_value_claim[OF iv vt sf gvs_buffers_fit[OF mem gty] ba ib gsub nbk] by simp
  qed
  have names: "distinct (concat (map (\<lambda>c. map fst (II_Bufs c)) cs))"
    unfolding bufs by (rule distinct_concat_tl[OF dGL])
  have inGL: "\<forall>c \<in> set cs. fst ` set (II_Bufs c) \<subseteq> fst ` set GL"
  proof
    fix c assume "c \<in> set cs"
    from item[OF this] obtain i g ty gs S where i: "i < length gvs"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)" and b: "II_Bufs c = gs" by auto
    show "fst ` set (II_Bufs c) \<subseteq> fst ` set GL" unfolding b using in_GL[OF i] unfolding r by auto
  qed
  have nb: "\<forall>c \<in> set cs. \<forall>c' \<in> set cs. II_Blk c \<notin> ii_B c'"
  proof (intro ballI)
    fix c c' assume c: "c \<in> set cs" and c': "c' \<in> set cs"
    from item[OF c] obtain i g ty gs S where i: "i < length gvs"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)" and blk: "II_Blk c = gblk g" by auto
    from item[OF c'] obtain j g' ty' gs' S' where j: "j < length gvs"
      and r': "rs ! j = ((g', global_decl genv ty') # gs', S')" and b': "II_Bufs c' = gs'" by auto
    have ri: "rs ! i \<in> set rs" and rj: "rs ! j \<in> set rs" using i j len by simp_all
    have mi: "map fst (fst (rs ! i)) \<in> set (map (\<lambda>r. map fst (fst r)) rs)" using ri by auto
    have mj: "map fst (fst (rs ! j)) \<in> set (map (\<lambda>r. map fst (fst r)) rs)" using rj by auto
    have "hd (map fst (fst (rs ! i))) \<notin> set (tl (map fst (fst (rs ! j))))"
      by (rule distinct_concat_hd_tl[OF dGL mi mj]) (simp add: r)
    then have gn: "g \<notin> fst ` set gs'" unfolding r r' by simp
    show "II_Blk c \<notin> ii_B c'"
      unfolding blk b'
    proof
      assume "gblk g \<in> gblk ` fst ` set gs'"
      then obtain n where n: "n \<in> fst ` set gs'" and e: "gblk g = gblk n" by blast
      have gG: "g \<in> fst ` set GL" using in_GL[OF i] unfolding r by force
      have nG: "n \<in> fst ` set GL" using in_GL[OF j] n unfolding r' by auto
      have "g = n" by (rule inj_onD[OF gblk_inj e gG nG])
      then show False using gn n by simp
    qed
  qed
  have blk_i: "II_Blk (cs ! i) = gblk (fst (gvs ! i))" if "i < length gvs" for i
    using one[OF that, of "fst (gvs ! i)" "snd (gvs ! i)"] by auto
  have gname: "fst (gvs ! i) \<in> fst ` set GL" if i: "i < length gvs" for i
  proof -
    from one[OF i, of "fst (gvs ! i)" "snd (gvs ! i)"] obtain ty gs S where
      r: "rs ! i = ((fst (gvs ! i), global_decl genv ty) # gs, S)" by auto
    show ?thesis using in_GL[OF i] unfolding r by force
  qed
  have dj: "\<forall>i < length cs. \<forall>j < length cs. i \<noteq> j \<longrightarrow> ii_W (cs ! i) \<inter> ii_W (cs ! j) = {}"
  proof (intro allI impI)
    fix i j assume i: "i < length cs" and j: "j < length cs" and ne: "i \<noteq> j"
    have "fst (gvs ! i) \<noteq> fst (gvs ! j)"
      using distinct_sorted_list_of_fmap_keys[of "CM_GlobalVars m"] i j ne lcs
      by (simp add: distinct_conv_nth)
    then have "gblk (fst (gvs ! i)) \<noteq> gblk (fst (gvs ! j))"
      using inj_onD[OF gblk_inj _ gname gname] i j lcs by auto
    then show "ii_W (cs ! i) \<inter> ii_W (cs ! j) = {}" using blk_i i j lcs by auto
  qed
  have z: "\<forall>c \<in> set cs. zero_on M0 (II_Blk c) (II_Off c) (gsz genv enc (II_Ty c))"
  proof
    fix c assume "c \<in> set cs"
    from item[OF this] obtain i g v ty gs S where i: "i < length gvs" and gv: "gvs ! i = (g, v)"
      and gty: "fmlookup (TE_GlobalVars genv) g = Some ty"
      and r: "rs ! i = ((g, global_decl genv ty) # gs, S)"
      and c: "c = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>"
      by blast
    have mem: "(g, v) \<in> set gvs" using i gv by (metis nth_mem)
    from gvs_typed[OF mem] gty have sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cty: "type_tyvars ty = {}" by auto
    have inl: "(g, global_decl genv ty) \<in> set GL" using in_GL[OF i] unfolding r by auto
    from global_block(2)[OF gty inl sf cty] obtain n where n: "gsz genv enc ty \<le> n"
      and lk: "fmlookup (MM_Blocks M0) (gblk g) = Some (replicate n (MB_Byte 0))" by blast
    show "zero_on M0 (II_Blk c) (II_Off c) (gsz genv enc (II_Ty c))"
      unfolding c zero_on_def mem_read_def using lk n by (simp add: min_absorb1)
  qed
  have fr: "\<forall>c \<in> set cs. fresh_bufs M0 (II_Bufs c)" by simp
  from init_seq[OF cl names inGL nb dj shaped_M0 z fr] obtain mem' where
    run: "runs ctx (gstate M0) (concat (map II_Stmts cs)) (gstate mem') MO_Normal"
    and u: "upd_in M0 mem' (\<Union>c \<in> set cs. ii_W c) (\<Union>c \<in> set cs. ii_B c)"
    and rep: "\<forall>c \<in> set cs. rep_in mem' (II_Ty c) (II_Val c) (II_Blk c) (II_Off c) (ii_B c)"
    by blast
  have cr: "cell_rep genv enc hmap mem' ty v (gblk g, 0)"
    if mem: "(g, v) \<in> set gvs" and gty: "fmlookup (TE_GlobalVars genv) g = Some ty" for g v ty
  proof -
    from mem obtain i where i: "i < length gvs" and gv: "gvs ! i = (g, v)" by (auto simp: in_set_conv_nth)
    from one[OF i gv] gty obtain gs S where
      c: "cs ! i = \<lparr> II_Bufs = gs, II_Stmts = S, II_Ty = ty, II_Val = v, II_Blk = gblk g, II_Off = 0 \<rparr>" by auto
    have "cs ! i \<in> set cs" using i lcs by simp
    from rep[rule_format, OF this] have "rep_in mem' ty v (gblk g) 0 (gblk ` fst ` set gs)" unfolding c by simp
    then show ?thesis unfolding rep_in_def cell_rep_def region_bytes_def region_ptr_def by auto
  qed
  show ?thesis using run[unfolded stmts] upd_in_shaped[OF u] cr by blast
qed

end


context codegen_sim
begin

(* The state after global initialisation. G is the global environment that
   alloc_globals builds and ms0 the state after the stores; the generated
   main is main_fun mainName init. Nothing else about how ms0 was made is
   needed for the relation of the first frame (InitFrame.thy). *)
theorem global_init:
  fixes w :: 'w
  shows "\<exists>init G mem0 (ms0 :: 'w MState).
     lookup_fun prog ''main'' = Some (main_fun mainName init)
     \<and> alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (mem0, G)
     \<and> runs ctx \<lparr> MS_Mem = mem0, MS_Globals = G, MS_Locals = fmempty, MS_Stack = [], MS_World = w \<rparr>
             init ms0 MO_Normal
     \<and> MS_Globals ms0 = G \<and> MS_Locals ms0 = fmempty \<and> MS_Stack ms0 = [] \<and> MS_World ms0 = w
     \<and> mem_wf (MS_Mem ms0)
     \<and> fmdom G |\<subseteq>| fun_used
     \<and> (\<forall>g ty. fmlookup (TE_GlobalVars genv) g = Some ty \<longrightarrow>
          (\<exists>b. fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
               \<and> (\<forall>v. fmlookup (CM_GlobalVars m) g = Some v \<longrightarrow>
                     cell_rep genv enc hmap (MS_Mem ms0) ty v (b, 0))))
     \<and> live_blocks (MS_Mem ms0) = live_blocks mem0"
proof -
  obtain init rs gst' where ml: "lookup_fun prog ''main'' = Some (main_fun mainName init)"
    and lgm: "cg_mapM (lower_global_f genv) gvs gst0 = Inr (rs, gst')"
    and gl: "MP_Globals prog = concat (map fst rs)" and init: "init = concat (map snd rs)"
    and U: "fun_used = CS_Used gst'"
    by (rule globals_parts)
  have sz: "\<forall>x e. (x, MG_Buf e) \<in> set (MP_Globals prog) \<longrightarrow> (\<exists>n. eval_size enc (closed_state w) e = Some n \<and> n \<noteq> 0)"
    using globals_sizes by blast
  from alloc_globals_ok[OF sz globals_names(1), of empty_mem fmempty] obtain M0 G where
    al: "alloc_globals enc w empty_mem fmempty (MP_Globals prog) = Some (M0, G)" by blast
  interpret I: ginit m cnames mainName prog enc P hmap d ctx tight w G M0
    by unfold_locales (rule al)
  from I.globals_run[OF lgm gl] obtain mem' where
    run: "runs ctx (I.gstate M0) (concat (map snd rs)) (I.gstate mem') MO_Normal" and sh: "I.shaped mem'"
    and cr: "\<forall>g v ty. (g, v) \<in> set gvs \<longrightarrow> fmlookup (TE_GlobalVars genv) g = Some ty
                \<longrightarrow> cell_rep genv enc hmap mem' ty v (I.gblk g, 0)"
    by blast
  have domG: "fmdom (TE_GlobalVars genv) = fmdom (CM_GlobalVars m)"
    using closed unfolding core_module_closed_def by blast
  have used: "fmdom G |\<subseteq>| fun_used"
  proof -
    have "fset (fmdom G) \<subseteq> fset fun_used"
      unfolding I.G_dom using globals_names(2) by (simp add: fset_of_list.rep_eq)
    then show ?thesis by (simp add: less_eq_fset.rep_eq)
  qed
  have globs: "\<exists>b. fmlookup G g = Some (case scalar_ty ty of Some cty \<Rightarrow> MVar_Scalar cty b | None \<Rightarrow> MVar_Buf b)
               \<and> (\<forall>v. fmlookup (CM_GlobalVars m) g = Some v \<longrightarrow> cell_rep genv enc hmap mem' ty v (b, 0))"
    if gty: "fmlookup (TE_GlobalVars genv) g = Some ty" for g ty
  proof -
    have "g |\<in>| fmdom (CM_GlobalVars m)" unfolding domG[symmetric] using gty by (rule fmdomI)
    then obtain v0 where gv0: "fmlookup (CM_GlobalVars m) g = Some v0" by (auto simp: fmlookup_dom_iff)
    then have mem: "(g, v0) \<in> set gvs" by (simp add: in_sorted_list_of_fmap)
    from gvs_typed[OF mem] gty have sf: "size_fits genv (enc_ptr_size enc) (\<lambda>_. 0) ty" and cl: "type_tyvars ty = {}" by auto
    from mem obtain i where i: "i < length gvs" and gvi: "gvs ! i = (g, v0)" by (auto simp: in_set_conv_nth)
    from list_all2_nthD[OF cg_mapM_list_all2[OF lgm] i] gvi obtain s1 s2 where
      f: "lower_global_f genv (g, v0) s1 = Inr (rs ! i, s2)" by auto
    from f gty obtain gs S where r: "rs ! i = ((g, global_decl genv ty) # gs, S)"
      by (auto elim!: lower_global_f_InrE)
    have "rs ! i \<in> set rs" using i list_all2_lengthD[OF cg_mapM_list_all2[OF lgm]] by simp
    then have inl: "(g, global_decl genv ty) \<in> set (MP_Globals prog)" unfolding gl using r by (auto intro!: bexI[of _ "rs ! i"])
    note gb = I.global_block[OF gty inl sf cl]
    have "cell_rep genv enc hmap mem' ty v (I.gblk g, 0)" if "fmlookup (CM_GlobalVars m) g = Some v" for v
      using cr gty that by (simp add: in_sorted_list_of_fmap)
    then show ?thesis using gb(1) by blast
  qed
  \<comment> \<open>the initialisation stores into the blocks of the globals, and allocates and frees nothing\<close>
  have live: "live_blocks mem' = live_blocks M0"
  proof -
    have "(fmlookup (MM_Blocks mem') b \<noteq> None) = (fmlookup (MM_Blocks M0) b \<noteq> None)" for b
      using sh[unfolded I.shaped_def, THEN conjunct2, rule_format, of b]
      by (cases "fmlookup (MM_Blocks mem') b"; cases "fmlookup (MM_Blocks M0) b") simp_all
    then show ?thesis unfolding live_blocks_def by simp
  qed
  show ?thesis
    apply (rule exI[of _ init], rule exI[of _ G], rule exI[of _ M0], rule exI[of _ "I.gstate mem'"])
    using ml al run[folded init] I.shaped_wf[OF sh] used globs live by (simp add: I.gstate_def)
qed

end

end
