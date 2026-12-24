module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalEnumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BlockCover
import Mathlib.Data.Set.Finite.Range

@[expose] public section

namespace OrdinalRecursion.Splitting.BlockCover

open Ordinal Order ZFSet Decision

universe u
variable {β γ α : Ordinal.{u}} {X H F D x y z t : Obj β}
  (h : IsSuccLimit β) (l : IsSuccLimit γ) (b : γ < β)

def Pick (X i H x : Obj β) : Prop :=
  (¬ ∃ j, Mem j i ∧ RowAt H j x) ∧
    ∀ y, Mem y X → (¬ ∃ j, Mem j i ∧ RowAt H j y) → RowAt (order h b) x y

theorem local_pick (X : Obj β) : LocalRule (Pick h b X) := by
  have c := @Term.coord (Obj β) 3
  have y := Term.last (v := coords (α := Obj β) 3)
  have u := ((c 0).simple.bex (Bounded.rowAt (c 1).lift .last (c 2).lift)).neg
  have v := ((c 0).lift.simple.bex (Bounded.rowAt (c 1).lift.lift .last y.lift)).neg
  exact u.conj (.ball (.param X) (v.implies (.rowAt (.param (order h b)) (c 2).lift .last)))

theorem one (s : Solves (Pick h b X) D X H) (r : RowAt H x y) (t : RowAt H x z) : y = z := by
  obtain ⟨i, m⟩ := s.1.row r
  have n := (s.1.row t).2
  obtain ⟨a, c⟩ := (s.2 x i y m).1 r
  obtain ⟨d, e⟩ := (s.2 x i z n).1 t
  exact Subtype.ext ((OrderCode.graph_ordered γ).antisymm (c z n d) (e y m a))

theorem finite_history (a : α < ω) (g : α < β)
    (sub : Included X (level h l b)) (s : Solves (Pick h b X) (point h g) X H) :
    H.val ∈ S γ := by
  classical
  let _ : Finite (Set.Iio α) := finite_Iio_of_lt_omega0 a
  let f (i : Set.Iio α) := if e : ∃ y, RowAt H (point h (i.property.trans g)) y then
    ZFSet.pair i.val.toZFSet e.choose.val else ∅
  apply (S_rudClosed γ).finite_subset (empty_mem_S l)
  · apply (Set.finite_range f).subset
    intro z hz
    obtain ⟨x, hx, y, hy, eq⟩ := s.1 (objOfMem (y := H) hz) hz
    obtain ⟨i, hi, rfl⟩ := (cut_iff h g.le _).1 hx
    have e : ∃ y, RowAt H (point h (hi.trans g)) y :=
      ⟨y, show Mem (Eval.pair _ y) H by rw [← eq]; exact hz⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    dsimp only [f]
    rw [dite_eq_left e, one h b s e.choose_spec (show RowAt H _ y by rw [RowAt, ← eq]; exact hz)]
    exact (congrArg Subtype.val eq).symm
  · intro z hz
    obtain ⟨x, hx, y, hy, eq⟩ := s.1 (objOfMem (y := H) hz) hz
    obtain ⟨i, hi, rfl⟩ := (cut_iff h g.le _).1 hx
    rw [show z = ZFSet.pair i.toZFSet y.val from congrArg Subtype.val eq]
    exact pair_mem_S ((toZFSet_mem_S l).2 ((hi.trans a).trans_le (omega0_le_of_isSuccLimit l)))
      (sub _ hy)

theorem finite (a : α < ω) (g : α < β) (X : Obj β) :
    ∃ H, Solves (Pick h b X) (point h g) X H := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp a
  induction n with
  | zero =>
    refine ⟨(ops h).empty, fun z hz => ((ops h).empty_spec z hz).elim, ?_⟩
    intro x hx
    obtain ⟨i, hi, _⟩ := mem_toZFSet_iff.mp (show Cut (0 : ℕ) x from hx)
    exact (hi.not_ge zero_le).elim
  | succ n ih =>
    simp only [Nat.cast_succ] at g ⊢
    obtain ⟨H, s⟩ := ih (natCast_lt_omega0 n) ((lt_succ _).trans g)
    exact (local_pick h b X).extend h g s

theorem select (w : ω < β) (sub : Included X (level h l b)) (no : ¬ Fits ω X) :
    ∃ H, InjectionTable (point h w) X H := by
  obtain ⟨H, s⟩ := CardinalEnumeration.solve_limit h w isSuccLimit_omega0
    (D := X) (L := level h l b) (local_pick h b X) (S_transitive _)
    (fun _ i _ => finite_history h l b i _ sub)
    (fun _ i => finite h b i _ X)
  have inj (x y z t : Obj β) (r : RowAt H x y) (q : RowAt H z t) : x = z ↔ y = t := by
    constructor
    · rintro rfl
      exact one h b s r q
    rintro rfl
    obtain ⟨m, u⟩ := s.1.row r
    obtain ⟨n, v⟩ := s.1.row q
    rcases CardinalEnumeration.compare (μ := ω) m n with p|e|p
    · exact (((s.2 _ n _ v).1 q).1 ⟨_, p, cut_row.2 ⟨p, r⟩⟩).elim
    · exact e
    · exact (((s.2 _ m _ u).1 r).1 ⟨_, p, cut_row.2 ⟨p, q⟩⟩).elim
  refine ⟨H, ?_, fun _ _ _ _ _ _ _ _ => inj _ _ _ _⟩
  intro i hi
  let unused (x : Obj β) := ¬ ∃ j, Mem j i ∧ RowAt (cut i H) j x
  have avail : ∃ y, Mem y (level h l b) ∧ Mem y X ∧ unused y := by
    by_contra bad
    apply no
    obtain ⟨G, e⟩ := inverse_rows H
    refine ⟨i, G, hi, ?_, ?_⟩
    · intro x hx
      have p : ¬ unused x := fun m => bad ⟨x, sub _ hx, hx, m⟩
      obtain ⟨j, hj, r⟩ := not_not.1 p
      exact ⟨_, hj, (e _ _).2 (cut_row.1 r).2⟩
    · intro x _ y _ j _ k _ r q
      exact (inj _ _ _ _ ((e _ _).1 r) ((e _ _).1 q)).symm
  obtain ⟨x, _, ⟨hx, m⟩, p⟩ := least h l b (fun y => Mem y X ∧ unused y) avail
  exact ⟨_, hx, (s.2 i hi x hx).2 ⟨m, fun y hy e => p y (sub y hy) ⟨hy, e⟩⟩⟩

include l b in
theorem infinite (w : ω < β) (eq : γ + ω = β) (P : Obj β) (no : ¬ Fits ω P) :
    ∃ H, InjectionTable (point h w) P H := by
  obtain ⟨_, j⟩ := inject h l b eq P
  obtain ⟨X, _, sub, f, g⟩ := image_rows j
  have a : ¬ Fits ω X := by
    rintro ⟨i, I, hi, e⟩
    obtain ⟨K, k⟩ := f.compose e
    exact no ⟨i, K, hi, k⟩
  obtain ⟨_, k⟩ := select h l b w sub a
  exact k.compose g

end OrdinalRecursion.Splitting.BlockCover
