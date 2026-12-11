theory StateRep
  imports RepValPath "../interpreter/ExternContract"
begin

(* ========================================================================== *)
(* The store-level representation relation and ownership                      *)
(* (minic/DESIGN.md, section 4)                                               *)
(* ========================================================================== *)

(* This theory defines the part of the state relation of section 4 that does
   not involve the generator's environment: a region per cell of IS_Store
   whose bytes represent the cell's value, the blocks that a cell reaches
   and owns, and the globals in their blocks. The relation itself (the frame
   map, ownership and sharing between cells, the statement invariant) is
   stage 6's: SimRel.thy and SimClaims.thy, which use the notions defined
   here. The hypothesis on the models of extern functions is in
   ExternRep.thy. *)


section \<open>Regions and cells\<close>

(* A region: a block and an offset in it. *)
type_synonym Region = "nat \<times> nat"

definition region_ptr :: "Region \<Rightarrow> MPtr" where
  "region_ptr r = MP_Addr (fst r) (snd r)"

(* Two byte ranges (region, length) that do not overlap. *)
definition regions_disjoint :: "Region \<Rightarrow> nat \<Rightarrow> Region \<Rightarrow> nat \<Rightarrow> bool" where
  "regions_disjoint r1 n1 r2 n2 =
    (fst r1 \<noteq> fst r2 \<or> snd r1 + n1 \<le> snd r2 \<or> snd r2 + n2 \<le> snd r1)"

(* The bytes of a region of the size of a type. *)
definition region_bytes :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> Region \<Rightarrow> MByte list option" where
  "region_bytes env enc mem ty r = mem_read mem (region_ptr r) (gsz env enc ty)"

(* A cell: the value v of type ty is represented by the bytes of region r. *)
definition cell_rep :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> (nat \<Rightarrow> MPtr) \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> Region \<Rightarrow> bool" where
  "cell_rep env enc hmap mem ty v r =
    (\<exists>bs. region_bytes env enc mem ty r = Some bs \<and> rep_val env enc hmap mem ty v bs)"

(* The heap blocks reachable from a cell. *)
definition cell_reach :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> Region \<Rightarrow> nat set" where
  "cell_reach env enc mem ty v r =
    (case region_bytes env enc mem ty r of
       Some bs \<Rightarrow> reach_blocks env enc mem ty v bs
     | None \<Rightarrow> {})"

(* A cell whose blocks form a tree (section 4). *)
definition cell_owned :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> MMem \<Rightarrow> CoreType \<Rightarrow> CoreValue \<Rightarrow> Region \<Rightarrow> bool" where
  "cell_owned env enc mem ty v r =
    (case region_bytes env enc mem ty r of
       Some bs \<Rightarrow> val_owned env enc mem ty v bs \<and> fst r \<notin> reach_blocks env enc mem ty v bs
     | None \<Rightarrow> False)"

lemma cell_rep_bytes:
  assumes "cell_rep env enc hmap mem ty v r"
  obtains bs where "mem_read mem (region_ptr r) (gsz env enc ty) = Some bs" and "rep_val env enc hmap mem ty v bs"
  using assms unfolding cell_rep_def region_bytes_def by blast


section \<open>The store and the globals\<close>

(* Every cell of the store (IS_Store, typed by storeTyping as in
   state_matches_env) has a region whose bytes represent it. *)
definition store_rep :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> (nat \<Rightarrow> MPtr) \<Rightarrow> MMem
                         \<Rightarrow> CoreValue list \<Rightarrow> CoreType list \<Rightarrow> Region list \<Rightarrow> bool" where
  "store_rep env enc hmap mem store storeTyping regions =
    (length regions = length store \<and> length storeTyping = length store
     \<and> (\<forall>i < length store. cell_rep env enc hmap mem (storeTyping ! i) (store ! i) (regions ! i)))"

(* Every global is represented in its region (the generator gives each
   global its own block, section 3.7). *)
definition globals_rep :: "CoreTyEnv \<Rightarrow> MEncoding \<Rightarrow> (nat \<Rightarrow> MPtr) \<Rightarrow> MMem
                           \<Rightarrow> (string, CoreValue) fmap \<Rightarrow> (string \<Rightarrow> Region) \<Rightarrow> bool" where
  "globals_rep env enc hmap mem globals gregion =
    (\<forall>g v. fmlookup globals g = Some v \<longrightarrow>
       (\<exists>ty. fmlookup (TE_GlobalVars env) g = Some ty \<and> cell_rep env enc hmap mem ty v (gregion g)))"


section \<open>Byte ranges\<close>

(* Two pointer regions do not overlap. *)
definition ptr_regions_disjoint :: "MPtr \<times> nat \<Rightarrow> MPtr \<times> nat \<Rightarrow> bool" where
  "ptr_regions_disjoint r1 r2 =
    (case (fst r1, fst r2) of
       (MP_Addr b1 o1, MP_Addr b2 o2) \<Rightarrow> b1 \<noteq> b2 \<or> o1 + snd r1 \<le> o2 \<or> o2 + snd r2 \<le> o1
     | _ \<Rightarrow> True)"


end
