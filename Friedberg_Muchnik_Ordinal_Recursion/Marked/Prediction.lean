module

public import Friedberg_Muchnik_Ordinal_Recursion.Marked.Club

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet Pairing

universe u

variable {β ρ σ μ δ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {F : Obj β} {P : Obj β → Prop}

def LimitOfCardinals (β ρ : Ordinal.{u}) : Prop :=
  ∀ δ < ρ, ∃ σ < ρ, δ < σ ∧ MCardinal β σ

theorem successor_or_limit (h : IsSuccLimit β) (c : MCardinal β ρ)
    (w : ω < ρ) (b : ρ ≤ theta β) : (∃ μ, SuccessorData β ρ μ) ∨ LimitOfCardinals β ρ := by
  by_cases t : LimitOfCardinals β ρ
  · exact .inr t
  unfold LimitOfCardinals at t
  push Not at t
  obtain ⟨δ, d, q⟩ := t
  let τ := max δ ω
  have lt : τ < ρ := max_lt d w
  have ht := lt.trans c.1
  refine .inl ⟨internalCardinality β τ, b, c, (internalCardinality_le h ht).trans_lt lt,
    omega_le_internalCardinality h ht (le_max_right _ _), internalCardinality_mCardinal h ht, ?_⟩
  intro κ hk _ mc
  have r : κ ≤ δ := le_of_not_gt fun v => q κ hk v mc
  exact mc.le_internalCardinality h (r.trans (le_max_left _ _)) ht

theorem LimitOfCardinals.successor (q : LimitOfCardinals β ρ) (b : ρ ≤ theta β)
    (w : ω < ρ) (d : δ < ρ) : ∃ σ < ρ, δ < σ ∧ ∃ μ, SuccessorData β σ μ := by
  obtain ⟨μ, lt, gt, c⟩ := q _ (max_lt d w)
  let T := {σ | σ < ρ ∧ μ < σ ∧ MCardinal β σ}
  have ne : T.Nonempty := q μ lt
  obtain ⟨s, t, m⟩ := csInf_mem ne
  refine ⟨sInf T, s, ((le_max_left _ _).trans_lt gt).trans t, μ,
    s.le.trans b, m, t, (le_max_right _ _).trans gt.le, c, ?_⟩
  intro κ hk _ mc
  exact le_of_not_gt fun u =>
    hk.not_ge (csInf_le (s := T) ⟨0, fun _ _ => zero_le⟩ ⟨hk.trans s, u, mc⟩)

namespace Marked

def Hit (h : IsSuccLimit β) (F : Obj β) (ρ δ : Ordinal.{u}) (i j : Obj β)
    (P : Obj β → Prop) : Prop :=
  ∃ b < ρ, δ < b ∧ IsSuccLimit b ∧ ClosedPairs b ∧
    ∃ (hb : b < β) (Z : Obj β), RowAt F (point h hb) (Eval.triple i j Z) ∧
      ∀ x, Mem x Z ↔ Cut b x ∧ P x

theorem Prediction.hit_at (p : Prediction h l F) (a : SuccessorData β σ μ)
    {i j : Obj β} (hi : Mem i (Eval.tag h 2)) (hj : Cut σ j) (d : δ < σ)
    (q : Internal (fun x => Cut σ x ∧ P x)) : Hit h F σ δ i j P := by
  obtain ⟨X, g⟩ := q
  obtain ⟨b, hb, lt, lim, cl, r⟩ := p.unbounded a hi hj (X := X) (fun x m => ((g x).mpr m).1) d
  refine ⟨b, hb, lt, lim, cl, hb.trans a.card.1, _, r, fun x => ?_⟩
  rw [mem_meet, ← g]
  exact ⟨fun t => ⟨t.2, t.1.2⟩,
    fun t => ⟨⟨toZFSet_subset_toZFSet_iff.mpr hb.le t.1, t.2⟩, t.1⟩⟩

theorem Prediction.hit_limit (p : Prediction h l F) (u : LimitOfCardinals β ρ)
    (w : ω < ρ) (t : ρ ≤ theta β) {i j : Obj β}
    (hi : Mem i (Eval.tag h 2)) (hj : Cut ρ j) (d : δ < ρ)
    (q : ∀ σ < ρ, Internal (fun x => Cut σ x ∧ P x)) : Hit h F ρ δ i j P := by
  obtain ⟨ν, v, e⟩ := mem_toZFSet_iff.mp hj
  obtain ⟨σ, s, m, μ, a⟩ := u.successor t w (max_lt d v)
  have j' : Cut σ j := mem_toZFSet_iff.mpr ⟨ν, (le_max_right _ _).trans_lt m, e⟩
  obtain ⟨b, hb, r⟩ := p.hit_at a hi j' ((le_max_left _ _).trans_lt m) (q σ s)
  exact ⟨b, hb.trans s, r⟩

theorem Prediction.hit_strict (p : Prediction h l F) (c : MCardinal β ρ)
    (w : ω < ρ) (t : ρ ≤ theta β) (u : ρ < theta β ∨ LimitOfCardinals β ρ)
    {i j : Obj β} (hi : Mem i (Eval.tag h 2)) (hj : Cut ρ j) (d : δ < ρ)
    (q : StrictPredicate Mem P) : Hit h F ρ δ i j P := by
  have lim (v : LimitOfCardinals β ρ) : Hit h F ρ δ i j P :=
    p.hit_limit v w t hi hj d (fun _ lt => threshold_backward h l (lt.trans_le t) q)
  rcases u with lt | v
  · rcases successor_or_limit h c w t with ⟨μ, a⟩ | v
    · exact p.hit_at a hi hj d (threshold_backward h l lt q)
    · exact lim v
  · exact lim v

theorem Prediction.value (p : Prediction h l F) {x z : Obj β}
    (cx : Cut (projectum β) x) (r : RowAt F x z) :
    z = (ops h).empty ∨ ∃ i j X, z = Eval.triple i j X ∧ Mem i (Eval.tag h 2) ∧ Mem j x ∧
      (∀ u, Mem u X → Mem u x) ∧ Outer.Record.NoLast x := by
  rcases ((p.row cx).mp r).2.2 with ⟨i, j, X, D, f, eq⟩ | ⟨_, eq⟩
  · obtain ⟨mi, mj, s, c, _⟩ := f.1
    refine .inr ⟨i, j, X, eq, mi, mj, s, fun u m => ?_⟩
    obtain ⟨v, n, t⟩ := c.2.1 u m
    exact ⟨v, c.1 _ n, t⟩
  · exact .inl eq

end Marked
end
end OrdinalRecursion
