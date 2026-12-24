module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartialBoundCofinal
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartialBoundTrace

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β δ : Ordinal.{u}} {R : Obj β → Obj β → Prop}

theorem total_bound (h : IsSuccLimit β) (a : δ < kappa β) (n : StrictGraph Mem R)
    (t : TotalOn δ R) (c : ∀ i x, Cut δ i → R i x → Cut (kappa β) x) :
    ∃ b < kappa β, ∀ i x, Cut δ i → R i x → Cut b x := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have d := (kappa_spec h).1.trans (projectum_le h)
  let P i x := Cut δ i ∧ R i x
  have g : StrictGraph Mem P :=
    (SigmaOne.matrix (Bounded.cut h (a.le.trans d) (@Term.coord (Obj β) 2 0))).strict.conj n
  have u : TotalOn δ P := by
    intro x m
    obtain ⟨y, e, s⟩ := t x m
    exact ⟨y, ⟨m, e⟩, fun _ p => s _ p.2⟩
  obtain ⟨f, m, e⟩ := graph_of_total h (a.le.trans d) d (fun _ _ p => p.1)
    (fun x y p => c x y p.1 p.2) u
  have k : StrictMap β δ (kappa β) f := ⟨a.le.trans d, d, m, e ▸ g⟩
  obtain ⟨b, l, s⟩ := PartialBound.bounded_kappa h k a
  refine ⟨b, l, fun x y v p => ?_⟩
  have q : P x y := ⟨v, p⟩
  rw [e] at q
  obtain ⟨i, hi, _, w⟩ := q
  exact mem_toZFSet_iff.2 ⟨_, s i hi, w⟩

namespace PartialBound

def Filled (R : Obj β → Obj β → Prop) (D z i x : Obj β) :=
  (Mem i D ∧ R i x) ∨ (¬ Mem i D ∧ x = z)

theorem fill (h : IsSuccLimit β) (a : δ < theta β) (n : StrictGraph Mem R)
    (s : ∀ i x y, Cut δ i → R i x → R i y → x = y) (z : Obj β) :
    ∃ D : Obj β, (∀ i, Mem i D ↔ Cut δ i ∧ ∃ x, R i x) ∧
      StrictGraph Mem (Filled R D z) ∧ TotalOn δ (Filled R D z) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have d : StrictPredicate Mem (fun i => ∃ x, R i x) := (n.apply (Term.coord 0).lift .last).ex
  obtain ⟨D, e⟩ := threshold_backward h a d
  refine ⟨D, fun i => (e i).symm, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 2
    have m := Bounded.mem (R := Mem) (c 0) (.param D)
    exact ((SigmaOne.matrix m).strict.conj n).disj
      (SigmaOne.matrix (m.neg.conj (.eq (c 1) (.param z)))).strict
  · intro i t
    by_cases m : Mem i D
    · obtain ⟨x, p⟩ := ((e i).2 m).2
      exact ⟨x, .inl ⟨m, p⟩, fun y q => s i y x t (q.resolve_right (fun u => u.1 m)).2 p⟩
    · exact ⟨z, .inr ⟨m, rfl⟩, fun _ q => (q.resolve_left (fun u => m u.1)).2⟩

end PartialBound

theorem partial_bound (h : IsSuccLimit β) (a : δ < theta β) (t : theta β ≤ kappa β)
    (n : StrictGraph Mem R)
    (s : ∀ i x y, Cut δ i → Cut (kappa β) x → Cut (kappa β) y → R i x → R i y → x = y) :
    ∃ b < kappa β, ∀ i x, Cut δ i → Cut (kappa β) x → R i x → Cut b x := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have d := (kappa_spec h).1.trans (projectum_le h)
  let P i x := Cut (kappa β) x ∧ R i x
  have p : StrictGraph Mem P :=
    (SigmaOne.matrix (Bounded.cut h d (@Term.coord (Obj β) 2 1))).strict.conj n
  let z := point h h.pos
  have zc : Cut (kappa β) z := (cut_point h _).2 (kappa_limit h).pos
  obtain ⟨D, e, g, u⟩ := PartialBound.fill h a p
    (fun i x y m r q => s i x y m r.1 q.1 r.2 q.2) z
  obtain ⟨b, l, v⟩ := total_bound h (a.trans_le t) g u (by
    rintro i x m (⟨_, c, _⟩|⟨_, rfl⟩)
    · exact c
    · exact zc)
  exact ⟨b, l, fun i x m c r => v i x m (.inl ⟨(e i).2 ⟨m, x, c, r⟩, c, r⟩)⟩

end OrdinalRecursion.Splitting
