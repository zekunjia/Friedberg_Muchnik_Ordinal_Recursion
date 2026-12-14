module

public import Friedberg_Muchnik_Ordinal_Recursion.Display.Cutoffs
public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.Threshold
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Enrollment

@[expose] public section

namespace OrdinalRecursion.Schedule

open Order Ordinal ZFSet

universe u
variable {β δ : Ordinal.{u}} {P : Obj β → Obj β → Prop}
  (h : IsSuccLimit β) (l : CofBelow β)

include h l in
theorem bounded_relation (hd : δ < kappa β) (n : StrictGraph Mem P)
    (dom : ∀ x y, P x y → Cut δ x) (cod : ∀ x y, P x y → Cut (kappa β) y)
    (single : ∀ x y z, P x y → P x z → y = z)
    (inside : Internal (fun x => ∃ y, P x y)) :
    ∃ b : StrictCofinalityIndex β, ∀ x y, P x y → Mem y (obj h b) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  obtain ⟨D, d⟩ := inside
  let R := fun x y => P x y ∨ (Cut δ x ∧ ¬ Mem x D ∧ y = zeroObj h)
  have le := hd.le.trans (Approximation.cap h)
  have row : ∀ x y, R x y → Cut δ x := fun x y r => r.elim (dom x y) And.left
  have col : ∀ x y, R x y → Cut (kappa β) y := by
    rintro x y (a | ⟨_, _, rfl⟩)
    · exact cod _ _ a
    · exact (cut_point h h.pos).2 (kappa_limit h).pos
  have all : TotalOn δ R := by
    intro x hx
    by_cases m : Mem x D
    · obtain ⟨y, hy⟩ := (d _).2 m
      refine ⟨y, .inl hy, ?_⟩
      rintro z (p | q)
      · exact single _ _ _ p hy
      · exact (q.2.1 m).elim
    · refine ⟨zeroObj h, .inr ⟨hx, m, rfl⟩, ?_⟩
      rintro z (p | q)
      · exact (m ((d _).1 ⟨z, p⟩)).elim
      · exact q.2.2
  have w := @Term.coord (Obj β) 2
  have a : StrictGraph Mem R := SigmaTwo.disj n (SigmaOne.strict (.matrix
    ((Bounded.cut h le (w 0)).conj
      ((Bounded.mem (w 0) (.param D)).neg.conj (.eq (w 1) (.param (zeroObj h)))))))
  obtain ⟨f, m, u⟩ := graph_of_total h le (Approximation.cap h) row col all
  rw [u] at a
  have g : StrictMap β δ (kappa β) f := ⟨le, Approximation.cap h, m, a⟩
  obtain ⟨b, hb, k⟩ := g.bounded_kappa h l hd
  refine ⟨⟨b, hb⟩, fun x y p => ?_⟩
  have r : R x y := .inl p
  rw [u] at r
  obtain ⟨i, hi, _, v⟩ := r
  exact mem_toZFSet_iff.2 ⟨_, k i hi, v⟩

include h l in
theorem bounded_partial (hd : δ < kappa β) (ht : δ < theta β) (n : StrictGraph Mem P)
    (dom : ∀ x y, P x y → Cut δ x) (cod : ∀ x y, P x y → Cut (kappa β) y)
    (single : ∀ x y z, P x y → P x z → y = z) :
    ∃ b : StrictCofinalityIndex β, ∀ x y, P x y → Mem y (obj h b) := by
  have existsP : StrictPredicate Mem (fun x => ∃ y, P x y) :=
    (n.apply (Term.coord 0).lift .last).ex
  obtain ⟨D, u⟩ := threshold_backward h l ht existsP
  apply bounded_relation h l hd n dom cod single
  exact ⟨D, fun x => (and_iff_right_of_imp (by rintro ⟨y, p⟩; exact dom x y p)).symm.trans (u x)⟩

include h l in
theorem bounded_initial (hd : δ < kappa β) (n : StrictGraph Mem P)
    (dom : ∀ x y, P x y → Cut δ x) (cod : ∀ x y, P x y → Cut (kappa β) y)
    (single : ∀ x y z, P x y → P x z → y = z)
    (down : ∀ x y, P x y → ∀ z, Mem z x → ∃ w, P z w) :
    ∃ b : StrictCofinalityIndex β, ∀ x y, P x y → Mem y (obj h b) := by
  apply bounded_relation h l hd n dom cod single
  let empty := fun i : Ordinal.{u} => ¬∃ x y, P x y ∧ i.toZFSet = x.val
  have endp : empty δ := by
    rintro ⟨x, y, p, r⟩
    have z : x.val ∈ δ.toZFSet := dom x y p
    rw [← r] at z
    exact mem_irrefl _ z
  let d := sInf {i | empty i}
  have missing : empty d := csInf_mem (s := {i | empty i}) ⟨δ, endp⟩
  have least (i) (q : empty i) : d ≤ i :=
    csInf_le (s := {i | empty i}) ⟨0, fun _ _ => zero_le⟩ q
  have db := ((least δ endp).trans_lt hd).trans_le (Approximation.cap h)
  refine ⟨point h db, fun x => ?_⟩
  constructor
  · rintro ⟨y, p⟩
    obtain ⟨i, _, rfl⟩ := (cut_iff h (hd.le.trans (Approximation.cap h)) x).1 (dom x y p)
    rw [point_mem]
    rcases lt_trichotomy i d with lt | rfl | lt
    · exact lt
    · exact (missing ⟨_, _, p, rfl⟩).elim
    obtain ⟨w, v⟩ := down _ _ p _ ((point_mem h db _).2 lt)
    exact (missing ⟨_, w, v, rfl⟩).elim
  · intro t
    obtain ⟨i, hi, rfl⟩ := (cut_iff h db.le x).1 t
    by_contra no
    apply hi.not_ge
    apply least
    rintro ⟨x, y, p, r⟩
    exact no ⟨y, (show x = point h (hi.trans db) from Subtype.ext r.symm) ▸ p⟩

end OrdinalRecursion.Schedule
