module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Offers

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable {A : Obj β → Prop} {O X B : Bool → Obj β → Prop} {W : Obj β}

/-- Two β-r.e. sets of strictly smaller degrees whose join has the degree of A. -/
def NontrivialDegreeSplitting (h : IsSuccLimit β) (A : Obj β → Prop) (X : Bool → Obj β → Prop) :=
  (∀ i, Native1 Mem (X i)) ∧ (∀ i, StrictlyBelow (X i) A) ∧
    SameDegree A (join h (X false) (X true))

/-- A β-r.e. partition of A realizing a nontrivial splitting of its strong degree. -/
def RealizesNontrivialSplitting (h : IsSuccLimit β) (A : Obj β → Prop) (X : Bool → Obj β → Prop) :=
  Partition A X ∧ NontrivialDegreeSplitting h A X

def NontrivialSplittingCondition (A : Obj β → Prop) (W : Obj β) (O : Bool → Obj β → Prop) :=
  Permissions A O W ∧
    (∀ i, ToOracle (SideTest A O W i) A ∧ ¬ Via (H Mem A) (SideTest A O W i)) ∧
    RobustPair A A O

def RealizationCondition (A : Obj β → Prop) (W : Obj β) (B O : Bool → Obj β → Prop) :=
  Permissions A O W ∧
    ∀ i, ToOracle (SideTest A O W i) (B i) ∧ Robust (B i) A O i

theorem NontrivialDegreeSplitting.incomparable (h : IsSuccLimit β)
    (d : NontrivialDegreeSplitting h A X) (i : Bool) :
    ¬ Strong Mem (X i) (X (!i)) := by
  intro b
  have u : Strong Mem (join h (X false) (X true)) (X (!i)) := by
    apply (join_le_iff h).mpr
    cases i
    · exact ⟨b, Strong.refl _ _⟩
    · exact ⟨Strong.refl _ _, b⟩
  exact (d.2.1 (!i)).2 (d.2.2.1.trans u)

theorem NontrivialSplittingCondition.realizes (h : IsSuccLimit β) (sw : Small W)
    (c : NontrivialSplittingCondition A W O)
    (p : Partition A X) (o : Permitted O X) : RealizesNontrivialSplitting h A X := by
  have low (i) := (c.1.upper h sw p o i).toOracle (c.2.1 i).1
  refine ⟨p, p.native, fun i => ⟨low i, fun g => ?_⟩, c.2.2.reduce h p o,
    (join_le_iff h).mpr ⟨low false, low true⟩⟩
  apply (c.2.1 i).2
  obtain ⟨R, nr, r⟩ := g
  obtain ⟨Q, nq, q⟩ := c.1.upper h sw p o i
  refine ⟨fun P N U V S T => ∃ x y, R P N x y ∧ Q x y U V S T, ?_, ?_⟩
  · have k (j : Fin 6) := (@Term.coord (Obj β) 6 j).lift.lift
    have x := (Term.last (v := coords (α := Obj β) 6)).lift
    exact ((nr.apply (k 0) (k 1) x .last).conj
      (nq.apply x .last (k 2) (k 3) (k 4) (k 5))).ex.ex
  · intro P N
    rw [r]
    constructor
    · rintro ⟨x, y, hr, m⟩
      obtain ⟨U, V, S, T, hq, g⟩ := (q x y).mp m
      exact ⟨U, V, S, T, ⟨x, y, hr, hq⟩, g⟩
    · rintro ⟨U, V, S, T, ⟨x, y, hr, hq⟩, g⟩
      exact ⟨x, y, hr, (q x y).mpr ⟨U, V, S, T, hq, g⟩⟩

theorem RealizationCondition.realizes (h : IsSuccLimit β) (sw : Small W)
    (c : RealizationCondition A W B O) (p : Partition A X) (o : Permitted O X) :
    ∀ i, SameDegree (X i) (B i) :=
  fun i => ⟨(c.1.upper h sw p o i).toOracle (c.2 i).1, (c.2 i).2.reduce p o⟩

theorem NontrivialSplittingCondition.prescribe (h : IsSuccLimit β) (a : Native1 Mem A)
    (sw : Small W) (w : ∀ x, Mem x W → A x) (c : NontrivialSplittingCondition A W O) (D : Obj β) :
    ∃ X, RealizesNontrivialSplitting h A X ∧ Permitted O X ∧ ∀ x, Mem x W → (X true x ↔ Mem x D) := by
  obtain ⟨X, p, o, e⟩ := c.1.assign h a D
  exact ⟨X, c.realizes h sw p o, o, fun x m => (e x m).trans (and_iff_right (w x m))⟩

theorem RealizationCondition.prescribe (h : IsSuccLimit β) (a : Native1 Mem A)
    (sw : Small W) (w : ∀ x, Mem x W → A x) (c : RealizationCondition A W B O) (D : Obj β) :
    ∃ X, Partition A X ∧ (∀ i, SameDegree (X i) (B i)) ∧ Permitted O X ∧
      ∀ x, Mem x W → (X true x ↔ Mem x D) := by
  obtain ⟨X, p, o, e⟩ := c.1.assign h a D
  exact ⟨X, p, c.realizes h sw p o, o, fun x m => (e x m).trans (and_iff_right (w x m))⟩

/-- Some β-r.e. partition of A realizes a nontrivial splitting of its degree
exactly when there are permissions with strictly lower side tests and a
uniform reduction of A to the join of the parts. -/
theorem exists_partition_realizing_splitting_iff (h : IsSuccLimit β) (a : Native1 Mem A)
    (sw : Small W) (w : ∀ x, Mem x W → A x) :
    (∃ X, RealizesNontrivialSplitting h A X) ↔ ∃ O, NontrivialSplittingCondition A W O := by
  constructor
  · rintro ⟨X, part, _, low, leJoin, _⟩
    refine ⟨allowBoth X W, part.permissions h w, fun i => ?_, part.robustPair h sw leJoin⟩
    have b := part.test_le h sw a w i
    exact ⟨b.trans (low i).1, fun g => (low i).2 (g.toOracle b)⟩
  · rintro ⟨O, c⟩
    obtain ⟨X, p, _⟩ := c.prescribe h a sw w W
    exact ⟨X, p⟩

/-- A partition with prescribed strong degrees exists exactly when the two
side tests reduce to the prescribed sets and the converse offers are robust. -/
theorem realization_iff (h : IsSuccLimit β) (a : Native1 Mem A)
    (sw : Small W) (w : ∀ x, Mem x W → A x) (B : Bool → Obj β → Prop) :
    (∃ X, Partition A X ∧ ∀ i, SameDegree (X i) (B i)) ↔
      ∃ O, RealizationCondition A W B O := by
  constructor
  · rintro ⟨X, part, d⟩
    exact ⟨allowBoth X W, part.permissions h w, fun i =>
      ⟨(part.test_le h sw a w i).trans (d i).1, part.robust h sw (d i).2⟩⟩
  · rintro ⟨O, c⟩
    obtain ⟨X, p, d, _⟩ := c.prescribe h a sw w W
    exact ⟨X, p, d⟩

end OrdinalRecursion.Splitting
