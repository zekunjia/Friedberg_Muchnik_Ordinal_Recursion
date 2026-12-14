module

public import Friedberg_Muchnik_Ordinal_Recursion.ReductionVariants
public import Friedberg_Muchnik_Ordinal_Recursion.AllocationOmissions
public import Friedberg_Muchnik_Ordinal_Recursion.Priority

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order Allocation Priority

universe u
variable {β : Ordinal.{u}} {T Q P K : Type (u+1)}
  [LinearOrder T] [LinearOrder P] [WellFoundedLT P] [WellFoundedLT T]
  [LinearOrder K]

def Normalized (h : IsSuccLimit β) (A : Bool → Obj β → Prop) : Prop :=
  ∀ i, Native1 Mem (A i) ∧ (∀ x, A i x → Cut (projectum β) x) ∧
    A i (zeroObj h) ∧ ¬ A i (oneObj h)

def DisagreementAt (h : IsSuccLimit β) (U : MixedFamily β) : Prop :=
  ∃ A, Normalized h A ∧ Disagreements Mem U (ops h).empty (FullSupport (projectum β)) A

def StageValues (a : Plan (Obj β) T Q P) (i : Bool) : Prop :=
  ∃ E : Obj β → Obj β → Prop, Native2 Mem E ∧
    (∀ t, ∃ s L, E s L ∧ ∀ x, Mem x L ↔ a.live t i x) ∧
    ∀ s L, E s L → ∃ t, ∀ x, Mem x L ↔ a.live t i x

structure Presented (h : IsSuccLimit β) (a : Plan (Obj β) T Q P) : Prop where
  below : ∀ x, a.below x ↔ Cut (projectum β) x
  addresses : ∃ D : Obj β, ∀ x, a.D x ↔ Mem x D
  one : a.one = oneObj h
  zero : ¬ a.D (zeroObj h)
  stages : ∀ i, StageValues a i

variable {a : Plan (Obj β) T Q P} {h : IsSuccLimit β} {i : Bool}

theorem StageValues.exits (v : StageValues a i) :
    Native1 Mem (fun x => ∃ t, ¬ a.live t i x) := by
  obtain ⟨E, e, forward, back⟩ := v
  have x := @Term.coord (Obj β) 1 0
  have s := Term.last (v := coords (α := Obj β) 1)
  refine ((e.apply s.lift .last).conj (.matrix (.neg (.mem x.lift.lift .last)))).ex.ex.congr ?_
  intro w
  constructor
  · rintro ⟨z, L, g, no⟩
    obtain ⟨t, spec⟩ := back z L g
    exact ⟨t, mt (spec _).2 no⟩
  · rintro ⟨t, no⟩
    obtain ⟨z, L, g, spec⟩ := forward t
    exact ⟨z, L, g, mt (spec _).1 no⟩

theorem Presented.native (v : Presented h a) (i : Bool) : Native1 Mem (a.A i) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  obtain ⟨D, spec⟩ := v.addresses
  have x := @Term.coord (Obj β) 1 0
  have below := (Bounded.cut h (projectum_le h) x).congr
    (q := fun w => a.below (w 0)) (fun _ => (v.below _).symm)
  have inside := (Bounded.mem (R := Mem) x (.param D)).congr
    (q := fun w => a.D (w 0)) (fun _ => (spec _).symm)
  exact (SigmaOne.matrix (below.conj (inside.neg.conj (.neg (.eq x (.param a.one)))))).disj
    ((SigmaOne.matrix inside).conj (v.stages i).exits)

theorem Presented.normalized (v : Presented h a) : Normalized h a.A := by
  intro i
  refine ⟨v.native i, fun x e => (v.below x).1 (a.A_below e), ?_, ?_⟩
  · refine .inl ⟨(v.below _).2 ((cut_point h _).2 (projectum_limit h).pos), v.zero, ?_⟩
    rw [v.one]
    exact zero_ne_one h
  · rw [← v.one]
    rintro (⟨_, _, ne⟩ | ⟨g, _⟩)
    · exact ne rfl
    · exact a.oneOutside g

inductive Branch where
  | short
  | long

def Instructions (h : IsSuccLimit β) (U : MixedFamily β)
    (branch : Branch) (L : Ledger (Obj β) K) : Prop :=
  match branch with
  | .short => ∃ s : ShortData (Obj β) K, s.ledger = L ∧
      ∀ A, s.ledger.Accounts A → s.Laws Mem U (ops h).empty (FullSupport (projectum β)) A
  | .long => ∃ (B G : Type (u+1)) (_ : LinearOrder B) (_ : LinearOrder G)
      (s : LongData (Obj β) K B G), s.ledger = L ∧
      ∀ A, s.ledger.Accounts A → s.Laws Mem U (ops h).empty (FullSupport (projectum β)) A

def Installation (h : IsSuccLimit β) (U : MixedFamily β) (branch : Branch) : Prop :=
  ∃ (T Q P K : Type (u+1)) (_ : LinearOrder T) (_ : LinearOrder P) (_ : LinearOrder K)
    (_ : WellFoundedLT P) (_ : WellFoundedLT T) (_ : NoMaxOrder T)
    (a : Plan (Obj β) T Q P) (b : Program.{u+1, u+1, u+1, u+1} (Obj β) T Q) (step : Q → K),
    Presented h a ∧ a.implements b ∧ Instructions h U branch (a.ledger b step)

theorem Installation.disagreement {U : MixedFamily β} {branch : Branch}
    (run : Installation h U branch) : DisagreementAt h U := by
  obtain ⟨T, Q, P, K, ot, op, ok, wp, wt, unbounded, a, b, step, v, impl, instr⟩ := run
  have ac := a.ledger_accounts b step impl
  refine ⟨a.A, v.normalized, ?_⟩
  cases branch with
  | short =>
    obtain ⟨s, eq, laws⟩ := instr
    exact (laws _ (eq.symm ▸ ac)).disagreement
  | long =>
    obtain ⟨B, G, ob, og, s, eq, laws⟩ := instr
    exact (laws _ (eq.symm ▸ ac)).disagreement

theorem DisagreementAt.incomparable {U : MixedFamily β} (b : DisagreementAt h U)
    (enum : Enumerates Mem U) : IncomparableAt β := by
  obtain ⟨A, norm, diff⟩ := b
  exact ⟨A, fun i => (norm i).1, diff.not_strong (ops h).empty_spec enum⟩

end OrdinalRecursion
