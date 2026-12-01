theory CorePathFacts
  imports RepValUpdate
begin

(* ========================================================================== *)
(* Core facts about paths that the simulation of statements needs             *)
(* (minic/DESIGN.md, section 12.8)                                            *)
(* ========================================================================== *)

(* These are about the interpreter alone (get_value_at_path,
   update_value_at_path, interp_lvalue, lvalues_alias of CoreInterp.thy):
   what an update at one path does to the value at another, and where a
   writable lvalue resolves to. *)


section \<open>An update, seen from a prefix and from elsewhere\<close>

(* The value at a prefix of the updated path is the old value there,
   updated at the rest of the path. *)
lemma update_get_prefix:
  assumes "no_cast p" and "update_value_at_path v (p @ rest) x = Inr w"
  shows "\<exists>vp wp. get_value_at_path v p = Inr vp \<and> update_value_at_path vp rest x = Inr wp
                \<and> get_value_at_path w p = Inr wp"
  sorry

(* The value at a path that does not alias the updated one (neither is a
   prefix of the other, array casts apart: lvalues_alias) is unchanged. *)
lemma update_get_other:
  assumes "no_cast p1" and "update_value_at_path v p1 x = Inr w"
    and "\<not> path_prefix (strip_casts p1) (strip_casts p2)"
    and "\<not> path_prefix (strip_casts p2) (strip_casts p1)"
  shows "get_value_at_path w p2 = get_value_at_path v p2"
  sorry

(* A location that does not alias another does not alias it when its path
   is extended. *)
lemma lvalues_alias_extend:
  assumes "\<not> lvalues_alias (a, p) (a, p2)"
  shows "\<not> path_prefix (strip_casts (p @ rest)) (strip_casts p2)"
    and "\<not> path_prefix (strip_casts p2) (strip_casts (p @ rest))"
  sorry


section \<open>Where a writable lvalue resolves to\<close>

(* In writable mode interp_lvalue resolves to the cell of a local that is
   not const, with the path that the term spells; or to the cell of a
   reference, with the path of the reference followed by what the term
   spells. *)
lemma interp_lvalue_writable_base:
  assumes "interp_lvalue d fuel True st tm = Inr (a, path)"
  shows "(\<exists>x. fmlookup (IS_Locals st) x = Some a \<and> x |\<notin>| IS_ConstLocals st)
         \<or> (\<exists>x p rest. fmlookup (IS_Refs st) x = Some (a, p) \<and> path = p @ rest)"
  sorry

end
