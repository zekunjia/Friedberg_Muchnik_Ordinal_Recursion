module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Stamp

@[expose] public section

namespace OrdinalRecursion.Short.Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

variable {n H X G : Obj β} {t : StrictCofinalityIndex β}

theorem stamped (p : D.Rec n X) : ∃ m, D.Meta X m := by
  obtain ⟨hn, H, v, a⟩ := D.rec_step p
  obtain ⟨t, rfl⟩ := of_cut h hn
  obtain ⟨C, s, Y, w, rfl, ⟨_, G, k, r, _, d, rk, f⟩, _, blanked⟩ := D.sol.shape _ _ _ a
  have key := d.thin B
  have row : Mem r (pool h l) := by
    obtain ⟨j, rfl⟩ := (in_domain h l).1 rk.1
    exact tick_pool _ _ _
  have z : Mem (zeroObj h) (pool h l) := bit_pool h l false
  rcases f with main | ⟨_, ⟨_, rfl⟩ | ⟨x, e, b⟩⟩
  · obtain ⟨_, u, b, g, q, c⟩ := (primary_iff B).1 main
    have ub := in_pool h l (D.present.list.domain _ _ g)
    obtain ⟨j, rfl⟩ := (in_domain h l).1 q.1
    rcases c with ⟨_, i⟩ | ⟨_, rfl⟩
    · obtain ⟨J, _, rfl⟩ := (issue_iff h l).1 i
      have ans := D.sol.answer _ _ _ _ _ _ _ _ _ _ hn v a
      obtain ⟨y, hy⟩ := D.row_exists ans
      refine D.stamp (i := !Base.src h t) (v := true) (j := true) key
        (tick_pool h l _) row (tick_pool h l _) ub ans.exposure hy (fst_pair _ _) ?_
      intro _ _ eq
      refine ⟨D.present.list.domain _ _ g, ?_⟩
      intro U X' e live
      obtain rfl := D.present.list.single _ _ _ g e
      refine ⟨_, tail_eq h l _ _, (ans.empty _ live).1 ?_⟩
      rcases hy with ⟨z, _⟩ | ⟨_, cy, _⟩
      · exact z
      · subst y; exact (ZFSet.mem_irrefl _ (show Mem (domain h l) (domain h l) from cy)).elim
    · obtain ⟨rfl, rfl⟩ := blanked _ rfl
      exact D.stamped_blank (i := !Base.src h t) (v := true) key
        (tick_pool h l _) row (tick_pool h l _) ub
  · obtain ⟨rfl, rfl⟩ := blanked _ rfl
    exact D.stamped_blank (i := false) (v := false) key z row z z
  · obtain ⟨m, _, rfl, _⟩ := (pending_iff h l _ _ _).1 e
    obtain ⟨_, _, rfl⟩ := (issue_iff h l).1 ((reserve_iff h l).1 b)
    have ans := D.sol.answer _ _ _ _ _ _ _ _ _ _ hn v a
    obtain ⟨y, hy⟩ := D.row_exists ans
    refine D.stamp (i := Base.src h m) (v := false) (j := true) key
      (tick_pool h l _) row z z ans.exposure hy (fst_pair _ _) ?_
    exact fun e => (zero_ne_one h e).elim

theorem prior (v : D.Past (obj h t) H) :
    Prior D.E H n X ↔ Mem n (obj h t) ∧ D.Rec n X :=
  prior_iff h l D.sol.rule t.property v

theorem view (v : D.Past (obj h t) H) :
    ∃ G, View h l D.E (Project h l) (obj h t) H G := by
  refine view_exists h l D.present (projection h l) v.1 ?_ ?_
  · exact fun _ _ _ a b => D.rec_unique ((D.prior v).1 a).2 ((D.prior v).1 b).2
  · intro i x p
    obtain ⟨m, d, e, _⟩ := D.stamped ((D.prior v).1 p).2
    exact ⟨m, d, e⟩

theorem archive (v : D.Past (obj h t) H) (u : View h l D.E (Project h l) (obj h t) H G) :
    ∀ x m, RowAt G x m → Archived h l D.E D.L D.z m := by
  intro x m hm
  obtain ⟨X, p⟩ := u.prior h l D.present (u.2.1.1.row hm).1
  obtain ⟨y, _, e, d⟩ := D.stamped ((D.prior v).1 p).2
  obtain rfl := (projection h l).single _ _ _ e (u.value h l p hm)
  exact d

theorem step (v : D.Past (obj h t) H) : ∃ X, D.M (obj h t) H X := by
  obtain ⟨G, u⟩ := D.view v
  obtain ⟨C, a⟩ := program_exists B D.present D.z u
  exact (D.sol.step _ _).2 ⟨C, a, program_legal B D.present D.sol.live u (D.archive v u) a⟩

theorem total : NameRule.length h l (RecordRule.ByName D.E D.M) = kappa β := by
  apply D.sol.rule.never_stops h l
  intro i hi H g
  obtain ⟨t, rfl⟩ := of_cut h hi
  obtain ⟨X, q⟩ := D.step g
  obtain ⟨k, e, _⟩ := D.present.inverse X
  exact ⟨k, X, e, q⟩

theorem past (t : StrictCofinalityIndex β) : ∃! H, D.Past (obj h t) H :=
  (D.sol.rule.maximal h l t.property).2 (D.total.symm ▸ t.property.le)

theorem rec_all (t : StrictCofinalityIndex β) : ∃ X, D.Rec (obj h t) X := by
  obtain ⟨H, v, _⟩ := D.past t
  obtain ⟨x, a⟩ := D.step v
  exact ⟨x, D.step_rec (obj_cut h t) v a⟩

end OrdinalRecursion.Short.Machine
