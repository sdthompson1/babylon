theory RepValUpdate
  imports RepValPath
begin

(* ========================================================================== *)
(* Paths without casts, and what an update keeps                              *)
(* (minic/DESIGN.md, sections 4 and 12.8)                                     *)
(* ========================================================================== *)

(* The simulation of an assignment (stage 6b) uses path_update_sound
   (RepValPath.thy) for the representation of the updated cell. This theory
   has what it needs besides: that a valid path without array casts has a
   location (path_loc is defined, and path_casts_ok holds); how the location
   of a path splits at a prefix; and that an update with a value that
   reaches no block (the right-hand side of an assignment is in a value
   position, so it is not allocated) leaves the cell reaching no more than
   before, and owning what it reaches. *)


section \<open>Paths without casts\<close>

definition no_cast :: "LValuePath list \<Rightarrow> bool" where
  "no_cast path \<longleftrightarrow> (\<forall>s \<in> set path. \<forall>dims. s \<noteq> LVPath_ArrayCast dims)"

lemma no_cast_Nil [simp]: "no_cast []"
  by (simp add: no_cast_def)

lemma no_cast_Cons: "no_cast (s # rest) \<longleftrightarrow> (\<forall>dims. s \<noteq> LVPath_ArrayCast dims) \<and> no_cast rest"
  by (auto simp: no_cast_def)

lemma no_cast_append: "no_cast (p @ q) \<longleftrightarrow> no_cast p \<and> no_cast q"
  by (auto simp: no_cast_def)

(* A path without casts is its own stripped form. *)
lemma no_cast_strip: "no_cast path \<Longrightarrow> strip_casts path = path"
  sorry

(* A valid path without casts in a represented value has a location. *)
lemma path_loc_defined:
  assumes "valid_encoding enc" and "rep_val env enc hmap mem ty v bs"
    and "get_value_at_path v path = Inr v'" and "no_cast path"
  shows "\<exists>ty' bs' l. path_loc env enc mem ty bs path = Some (ty', bs', l)"
  sorry

(* It has no cast that an update could not go through. *)
lemma path_casts_ok_no_cast:
  "no_cast path \<Longrightarrow> path_casts_ok env enc mem ty bs path"
  sorry


section \<open>The location of a path with a prefix\<close>

lemma loc_compose_assoc: "loc_compose (loc_compose l1 l2) l3 = loc_compose l1 (loc_compose l2 l3)"
  sorry

lemma path_loc_append:
  "path_loc env enc mem ty bs (p @ rest) = Some (ty', bs', l) \<longleftrightarrow>
   (\<exists>ty1 bs1 l1 l2. path_loc env enc mem ty bs p = Some (ty1, bs1, l1)
       \<and> path_loc env enc mem ty1 bs1 rest = Some (ty', bs', l2) \<and> l = loc_compose l1 l2)"
  sorry


section \<open>Values that reach no block\<close>

(* A value whose representation reaches no block owns what it reaches. *)
lemma reach_empty_owned:
  "reach_blocks env enc mem ty v bs = {} \<Longrightarrow> val_owned env enc mem ty v bs"
  sorry

(* After the update of path_update_sound with a new sub-value that reaches
   no block: the updated value reaches no more than the old one did, and
   owns what it reaches. *)
theorem path_update_unalloc:
  assumes "valid_encoding enc"
    and "rep_val env enc hmap mem ty v bs" and "val_owned env enc mem ty v bs"
    and "path_loc env enc mem ty bs path = Some (ty', bs0, l)"
    and "path_casts_ok env enc mem ty bs path"
    and "get_value_at_path v path = Inr vold"
    and "update_value_at_path v path v' = Inr w"
    and "rep_val env enc hmap mem' ty' v' bs'"
    and "update_at env enc mem mem' ty v bs ty' vold bs0 l bs' bs''"
    and "reach_blocks env enc mem' ty' v' bs' = {}"
  shows "reach_blocks env enc mem' ty w bs'' \<subseteq> reach_blocks env enc mem ty v bs"
    and "val_owned env enc mem' ty w bs''"
  sorry

end
