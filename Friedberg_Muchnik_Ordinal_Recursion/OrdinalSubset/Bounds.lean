module

public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Charge

namespace OrdinalRecursion.OrdinalSubset

@[expose] public section

open Order Ordinal HighOrdinal
open High (field snd snd_pair fst fst_pair simple_fst simple_snd simple_field simple_matrix)
open Eval (pair)

universe u

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d r q H L Y k a x z : Obj β} {i : Bool} {n m t : CofinalityIndex β}

namespace Construction

variable (s : Construction β)

def Under (H k z : Obj β) : Prop :=
  ∀ u, Mem u H → ∀ d, Mem d (snd u) → Mem (High.field 0 d) k → Mem (block d) z

def First (H k z : Obj β) : Prop := Under H k z ∧ ∀ y, Mem y z → ¬ Under H k y

omit [Balanced β] in
theorem bounded_under {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {K Z : Γ → Obj β}
    (H : Obj β) (k : Simple v K) (z : Simple v Z) :
    Bounded Mem v (fun w => Under H (K w) (Z w)) :=
  (Term.param H).simple.ball ((simple_snd Term.last.simple).ball
    (((simple_field 0 Term.last.simple).mem k.lift.lift).implies
      ((simple_field 10 Term.last.simple).mem z.lift.lift)))

omit [Balanced β] in
theorem first_native (H : Obj β) : Native2 Mem (First H) := by
  have k := (Term.coord (α := Obj β) (n := 2) 0).simple
  have z := (Term.coord (α := Obj β) (n := 2) 1).simple
  exact .matrix ((bounded_under H k z).conj (z.ball (bounded_under H k.lift Term.last.simple).neg))

theorem under_iff {s : Construction β} {a b : Ordinal.{u}} (ha : a < β) (hb : b < β) :
    Under (s.history n) (point limit ha) (point limit hb) ↔ s.BoundedBefore n a b := by
  constructor
  · intro f m mn r g h
    obtain ⟨u, y, l⟩ := s.at_iff.mpr ⟨m, mn, g⟩
    exact f u y r l h
  · intro f u y r l h
    obtain ⟨m, mn, g⟩ := s.at_iff.mp ⟨u, y, l⟩
    exact f _ mn _ g h

theorem least_bound (n : CofinalityIndex β) {a : Ordinal.{u}} (ha : a < projectum β)
    (exists_bound : ∃ b < projectum β, s.BoundedBefore n a b) :
    ∃ z, Cut (projectum β) z ∧ First (s.history n) (point limit (ha.trans s.projectum_lt)) z := by
  obtain ⟨b, ⟨hb, h⟩, v⟩ := wellFounded_lt.has_min
    {b | b < projectum β ∧ s.BoundedBefore n a b} exists_bound
  refine ⟨point limit (hb.trans s.projectum_lt), mem_toZFSet_iff.mpr ⟨b, hb, rfl⟩,
    (under_iff _ _).mpr h, ?_⟩
  intro y hy q
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit (hb.trans s.projectum_lt).le y).mp hy
  exact v j ⟨hj.trans hb, (under_iff _ _).mp q⟩ hj

theorem local_bound (n : CofinalityIndex β) {δ : Ordinal.{u}} (hδ : δ < projectum β) :
    ∃ j < projectum β, s.BoundedBefore n δ j := by
  induction δ using Ordinal.limitRecOn with
  | zero =>
    refine ⟨0, hδ, ?_⟩
    intro m _ r _ g
    obtain ⟨i, hi, _⟩ := mem_toZFSet_iff.mp g
    exact (hi.not_ge zero_le).elim
  | add_one δ ih =>
    have h := (lt_succ δ).trans hδ
    obtain ⟨b, hb, v⟩ := ih h
    exact s.successor_bound n h hb v
  | limit δ l ih =>
    obtain ⟨j, hj, f⟩ := regular_partial_bound limit s.hd hδ (first_native (s.history n)) (by
      intro x y z _ hy hz p q
      rcases compare hy hz with lt | e | lt
      · exact (q.2 _ lt p.1).elim
      · exact e
      · exact (p.2 _ lt q.1).elim)
    refine ⟨j, hj, ?_⟩
    intro m mn r g h
    obtain ⟨a, ha, k⟩ := mem_toZFSet_iff.mp h
    have u := l.succ_lt ha
    have v := u.trans hδ
    obtain ⟨z, hz, b⟩ := s.least_bound n v (ih _ u v)
    have zlt := f _ _ (mem_toZFSet_iff.mpr ⟨succ a, u, rfl⟩) hz b
    obtain ⟨w, o, e⟩ := s.at_iff.mpr ⟨m, mn, g⟩
    have yz := b.1 _ o _ e (mem_toZFSet_iff.mpr ⟨a, lt_succ a, k⟩)
    exact (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans yz zlt

end Construction
end
end OrdinalRecursion.OrdinalSubset
