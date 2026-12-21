theory CoreInterpOwned
  imports CoreInterpFrame
begin

(* Facts about the owners of a state (IS_Owned): the store cells made by an
   executable `var` declaration. *)


(* ========================================================================== *)
(* A call hands back the caller's owners *)
(* ========================================================================== *)

lemma apply_ref_updates_owned:
  assumes "apply_ref_updates state lvs vals = Inr state'"
  shows "IS_Owned state' = IS_Owned state"
  using assms
proof (induction lvs arbitrary: state vals)
  case Nil
  then show ?case by (cases vals) simp_all
next
  case (Cons lv rest)
  obtain addr path where lv_eq: "lv = (addr, path)" by (cases lv)
  from Cons.prems obtain v vs where vals_eq: "vals = v # vs"
    by (cases vals) (simp_all add: lv_eq)
  from Cons.prems obtain updated where
    rest_eq: "apply_ref_updates (state \<lparr> IS_Store := (IS_Store state)[addr := updated] \<rparr>)
                rest vs = Inr state'"
    unfolding lv_eq vals_eq by (auto simp: Let_def split: sum.splits)
  from Cons.IH[OF rest_eq] show ?case by simp
qed

lemma call_body_owned:
  assumes "call_body run state f tyArgs refResults valResults preCallState = Inr (state', v)"
  shows "IS_Owned state' = IS_Owned state"
proof (cases "IF_Body f")
  case (Inl body)
  with assms show ?thesis
    by (auto simp: call_body_def split: sum.splits ExecResult.splits)
next
  case (Inr ext)
  with assms obtain w refs upds where
    "apply_ref_updates (state \<lparr> IS_World := w \<rparr>) refs upds = Inr state'"
    by (auto simp: call_body_def Let_def split: option.splits sum.splits)
  from apply_ref_updates_owned[OF this] show ?thesis by simp
qed

(* A successful call hands back the caller's owners. *)
theorem interp_function_call_owned:
  assumes "interp_function_call d fuel state fnName argTys argTms = Inr (state', v)"
  shows "IS_Owned state' = IS_Owned state"
proof (cases fuel)
  case 0
  with assms show ?thesis by simp
next
  case (Suc fuel')
  from assms[unfolded Suc] show ?thesis
    by (rule interp_function_call_InrE) (rule call_body_owned)
qed

end
