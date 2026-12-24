module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Retirement
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Priority
open Eval High

theorem projectum_delay (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) :
    ∃ ℓ, Delay h (point h (proper_projectum h (l.trans_le (projectum_le h)))) ℓ := by
  let W := point h (proper_projectum h (l.trans_le (projectum_le h)))
  obtain ⟨E, e⟩ := presentation h l.le
  choose f g u using e.inverse
  have graph : Native2 Mem (fun j y => f j = y) :=
    e.inverse_native.congr fun w => ⟨fun v => (u _ _ v).symm, fun v => v ▸ g _⟩
  have sub (w) : ∃ A, ∀ t, Mem t A ↔ Mem t W ∧ t ≠ f w :=
    Bounded.separate (p := fun t => t ≠ f w) (.neg (.eq (.coord 0) (.param _))) W
  choose ℓ cut using sub
  refine ⟨ℓ, ?_, fun j => ⟨f j, e.list.domain _ _ (g j), fun y => ((cut j _).mp y).2 rfl⟩,
    fun R n i => ?_⟩
  · have w := (@Term.coord (Obj β) 2 0).lift
    have y := (@Term.coord (Obj β) 2 1).lift
    have b := Term.last (v := coords (α := Obj β) 2)
    have x := Term.last (v := Bind (coords (α := Obj β) 2))
    have m := Bounded.eq (R := Mem) x b.lift
    have s := y.simple.ball ((Bounded.mem x (.param W)).conj m.neg)
    have t := (Term.param W).simple.ball (m.neg.implies (.mem x y.lift))
    apply ((graph.apply w b).conj (.matrix (s.conj t))).ex.congr
    intro a
    constructor
    · rintro ⟨j, e, d, q⟩
      change f (a 0) = j at e
      subst j
      exact obj_ext fun z => (cut _ z).trans ⟨fun ⟨v, p⟩ => q z v p, d z⟩
    · intro v
      refine ⟨f (a 0), rfl, ?_⟩
      change (∀ z, Mem z (a 1) → Mem z W ∧ z ≠ f (a 0)) ∧
        ∀ z, Mem z W → z ≠ f (a 0) → Mem z (a 1)
      rw [← v]
      exact ⟨fun z => (cut _ z).mp, fun z r p => (cut _ z).mpr ⟨r, p⟩⟩
  · have good : Native2 Mem (fun m t => Mem t W ∧ ∀ w, Cancel h R i m w → Mem t (ℓ w)) := by
      have c := @Term.coord (Obj β) 2
      have b := (native_cancel h n i).apply (c 0).lift .last
      apply ((e.native.apply (c 1).lift .last).conj b).ex.congr
      intro a
      constructor
      · rintro ⟨w, r, ok⟩
        change E (a 1) w at r
        have m := e.list.domain _ _ r
        exact ⟨m, fun v j => (cut _ _).mpr ⟨m, fun eq =>
          ok (by rw [e.list.single _ _ _ (show E (f v) w from eq ▸ r) (g v)]; exact j)⟩⟩
      · rintro ⟨m, k⟩
        obtain ⟨v, r, _⟩ := e.total _ m
        exact ⟨v, r, fun q => ((cut v _).mp (k v q)).2 (u v _ r)⟩
    exact good.pack_pairs

end Priority
end OrdinalRecursion.Splitting
