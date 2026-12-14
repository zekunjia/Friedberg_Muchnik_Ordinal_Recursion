module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.NormalForm
public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.Reflection

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet Hull MatrixTest

universe u

variable {β : Ordinal.{u}} {H K : Set (Obj β)} {x y : Obj β}

theorem BasisClosed.unpair (b : BasisClosed H) (hp : Eval.pair x y ∈ H) : x ∈ H ∧ y ∈ H := by
  let e := fun i : Fin 3 => RudExpr.overPairs (n := 1) (.sing (.var 0)) (.var i)
  have inc (i : Fin 3) : (e i).evalObj (fun _ => Eval.pair x y) ∈ H := b.eval _ (fun _ => hp)
  have eq (i : Fin 3) :
      ((e i).evalObj (fun _ => Eval.pair x y)).val =
        (Fin.cons (α := fun _ => ZFSet.{u}) y.val
          (Fin.cons x.val (fun _ : Fin 1 => (Eval.pair x y).val))) i := by
    ext z
    simp only [e, RudExpr.evalObj, RudExpr.mem_overPairs, RudExpr.eval_sing,
      mem_singleton, RudExpr.eval]
    constructor
    · rintro ⟨a, c, h, p⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp (show ZFSet.pair a c = ZFSet.pair x.val y.val from h)
      exact p
    · exact fun p => ⟨x.val, y.val, rfl, p⟩
  have ex : (e 1).evalObj (fun _ => Eval.pair x y) = x := Subtype.ext (eq 1)
  have ey : (e 0).evalObj (fun _ => Eval.pair x y) = y := Subtype.ext (eq 0)
  exact ⟨ex ▸ inc 1, ey ▸ inc 0⟩

theorem StrictGraph.reflection (h : IsSuccLimit β)
    {P : Obj β → Obj β → Prop} (p : StrictGraph Mem P) :
    ∃ (n : ℕ) (a : Fin n → Obj β), ∀ H : Set (Obj β), Hull H → OutsideClosed h H →
      (∀ i, a i ∈ H) → ∀ x ∈ H, (∃ y, P x y) → ∃ y ∈ H, P x y := by
  obtain ⟨Q, nQ, test⟩ := p.rejection h
  let R := fun x t => ¬ ∃ y z, Eval.pair y z = t ∧ ¬ Q x y z
  have nR : Native2 Mem R := by
    have x := @Term.coord (Obj β) 1 0
    have y := Term.last (v := coords (α := Obj β) 1)
    have q := (nQ.apply x.lift.lift y.lift .last).pair_rejection h
    refine q.subst (f := fun w : Fin 2 → Obj β => (![w 0], w 1)) ?_
    intro _ ht
    cases ht with
    | last => exact .coord 1
    | prev ht =>
      obtain ⟨i, rfl⟩ := ht
      have e : i = 0 := Subsingleton.elim _ _
      subst i
      exact .coord 0
  obtain ⟨m, e, a, he⟩ := represent h nR
  refine ⟨m, a, ?_⟩
  rintro H hd s ha x hx ⟨y, hy⟩
  obtain ⟨z, hz⟩ := (test _ _).mp hy
  have q : ¬ Holds e a x (Eval.pair y z) := by
    rw [← he]
    exact not_not.mpr ⟨_, _, rfl, hz⟩
  obtain ⟨t, ht⟩ := s.reflect h hd.basis hd.nonempty e
    (fun i => ⟨a i, ha i⟩) ⟨x, hx⟩ ⟨_, q⟩
  change ¬ Holds e a x t.val at ht
  rw [← he] at ht
  obtain ⟨y', z', eq, hz'⟩ := not_not.mp ht
  exact ⟨y', (hd.basis.unpair (eq.symm ▸ t.property)).1, (test _ _).mpr ⟨z', hz'⟩⟩

namespace Hull

theorem collapse_rank_mono (sub : H ⊆ K) (x : H) :
    (collapse x).rank ≤ (collapse (H := K) ⟨x.val, sub x.property⟩).rank := by
  apply rank_le_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_collapse.mp hz
  exact (collapse_rank_mono sub y).trans_lt
    (rank_lt_of_mem (collapse_mem (x := (⟨y.val, sub y.property⟩ : K))
      (y := ⟨x.val, sub x.property⟩) hy))
termination_by x.val.val.rank
decreasing_by exact rank_lt_of_mem hy

theorem height_mono (hd : Hull H) (kd : Hull K) (sub : H ⊆ K) : height H ≤ height K := by
  apply le_of_not_gt
  intro t
  obtain ⟨x, eq⟩ := mem_range.mp (ordinal_mem_collapsed.mpr t)
  let y : K := ⟨x.val, sub x.property⟩
  have ord : (collapse x).IsOrdinal := by rw [eq]; exact isOrdinal_toZFSet _
  have m := (kd.collapse_ordinal_iff (x := y)).mpr (hd.collapse_ordinal_iff.mp ord)
  have lt : (collapse y).rank < height K :=
    ordinal_mem_collapsed.mp (by rw [m.toZFSet_rank_eq]; exact collapse_mem_range y)
  have g := collapse_rank_mono sub x
  rw [eq, rank_toZFSet] at g
  exact lt.not_ge g

end Hull

end
end OrdinalRecursion
