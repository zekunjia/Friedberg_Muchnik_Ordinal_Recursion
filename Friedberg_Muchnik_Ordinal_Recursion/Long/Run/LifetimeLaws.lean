module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalRead
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Lifetimes

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}
  {G : StrictCofinalityIndex β → Obj β} {y : Block β} {a b : Set.Iio ρ}
  {r s j m n : StrictCofinalityIndex β}

namespace Lifetimes

open Labels

variable (p : R.Lifetimes G) (u : R.Metadata)
include p u

theorem old_bit (lt : m < n) (hy : Mem (blockObj h y) (d.span l n))
    (hb : Mem (t.labelObj b) (d.span l n)) :
    OldBit h l (G n) (d.span l n) (obj h m) (blockObj h y) (t.labelObj b) ↔ R.Bit y b m := by
  have e := u.bits n m y b
  simp only [p.bound, p.oldBits, mem_oldBits, obj_mem, and_iff_right lt, and_iff_right hy,
    and_iff_right hb] at e
  exact e.trans (p.bit_iff u).symm

theorem prior_injury (lt : m < n) (hy : Mem (blockObj h y) (d.span l n))
    (hb : Mem (t.labelObj b) (d.span l n)) :
    R.Injury y b m ↔ ∃ a, Mem a (t.labelObj b) ∧
      OldBit h l (G n) (d.span l n) (obj h m) (blockObj h y) a := by
  have below (v : Obj β) (f : Mem v (t.labelObj b)) : Mem v (d.span l n) := by
    rw [d.span_iff] at hb ⊢
    exact (isOrdinal_toZFSet _).isTransitive.mem_trans f hb
  constructor
  · rintro ⟨a, e, g⟩
    have m := (t.labelObj_mem _ _).mpr e
    exact ⟨_, m, (p.old_bit u lt hy (below _ m)).mpr g⟩
  · rintro ⟨x, m, g⟩
    obtain ⟨a, rfl⟩ := t.of_label_cut ((isOrdinal_toZFSet _).isTransitive.mem_trans m
      (t.labelObj_cut b))
    exact ⟨a, (t.labelObj_mem _ _).mp m, (p.old_bit u lt hy (below _ m)).mp g⟩

theorem visit_span (v : R.Visit y b j) (le : j ≤ n) :
    Mem (blockObj h y) (d.span l n) ∧ Mem (t.labelObj b) (d.span l n) := by
  have hy := ((u.opens _ _).mp (p.visited u _ _ _ v)).1
  rw [p.bound] at hy
  have hb := ((p.visit_iff u).mp v).2.2.2.2
  exact ⟨d.span_mono l le hy, d.span_mono l le
    (d.span_cut l _ (toZFSet_mem_toZFSet_iff.mpr hb))⟩

theorem remains_iff (v : R.Visit y b j) (le : j ≤ n) :
    Remains h l (d.span l n) (G n) (obj h j) (blockObj h y) (t.labelObj b) (obj h r) ↔
      r ≤ j ∧ R.Visit y b r ∧ R.Survives y b r j := by
  obtain ⟨hy, hb⟩ := p.visit_span u v le
  constructor
  · rintro (eq | ⟨lt, w, none⟩)
    · obtain rfl := (obj_eq h _ _).mp eq
      exact ⟨le_rfl, v, fun m a b => (lt_asymm a b).elim⟩
    have lr := (obj_mem h _ _).mp lt
    rw [p.history _ _ (lr.trans_le le), Profile.visited_iff] at w
    refine ⟨lr.le, w.2.2, ?_⟩
    intro m a b hit
    obtain ⟨x, e, g⟩ := (p.prior_injury u (b.trans_le le) hy hb).mp hit
    exact none _ ((obj_mem h _ _).mpr b) ((obj_mem h _ _).mpr a) _ e g
  · rintro ⟨lr, w, none⟩
    rcases lr.eq_or_lt with rfl | lt
    · exact .inl rfl
    refine .inr ⟨(obj_mem h _ _).mpr lt, ?_, ?_⟩
    · rw [p.history _ _ (lt.trans_le le), Profile.visited_iff]
      exact ⟨hy, hb, w⟩
    · intro x e m a ha g
      obtain ⟨s, lt', rfl⟩ := (Schedule.within h).mp e
      exact none s ((obj_mem h _ _).mp m) lt'
        ((p.prior_injury u (lt'.trans_le le) hy hb).mpr ⟨a, ha, g⟩)

theorem earliest_iff (v : R.Visit y b j) (le : j ≤ n) :
    (Remains h l (d.span l n) (G n) (obj h j) (blockObj h y) (t.labelObj b) (obj h r) ∧
      ∀ x, Mem x (obj h r) → ¬Remains h l (d.span l n) (G n) (obj h j) (blockObj h y)
        (t.labelObj b) x) ↔ R.Earliest y b j r := by
  rw [p.remains_iff u v le]
  constructor
  · rintro ⟨⟨lt, g, surv⟩, none⟩
    exact ⟨lt, g, surv, fun s a f w => none _ ((obj_mem h _ _).mpr a)
      ((p.remains_iff u v le).mpr ⟨a.le.trans lt, f, w⟩)⟩
  · rintro ⟨lt, g, surv, none⟩
    refine ⟨⟨lt, g, surv⟩, ?_⟩
    intro x m w
    obtain ⟨s, a, rfl⟩ := (Schedule.within h).mp m
    obtain ⟨_, f, e⟩ := (p.remains_iff u v le).mp w
    exact none s a f e

theorem birth_at (v : R.Visit y b j) (le : j ≤ n) (cutoff : untilAt h l (obj h n) = obj h j) :
    R.Birth y b n r ↔ (t.AboveKappa ∧ r = start h) ∨ (¬t.AboveKappa ∧ R.Earliest y b j r) := by
  obtain ⟨hy, hb⟩ := p.visit_span u v le
  rw [p.birth_iff, and_iff_right hy, and_iff_right hb, cutoff, Labels.Initial, eq_zero,
    p.earliest_iff u v le]

theorem birth (y : Block β) (b : Set.Iio ρ) (n r : StrictCofinalityIndex β) (v : R.Visit y b n) :
    R.Birth y b n r ↔ (t.AboveKappa ∧ r = start h) ∨ (¬t.AboveKappa ∧ R.Earliest y b n r) :=
  p.birth_at u v le_rfl (primary_until h l (p.primary u _ _ _ v))

theorem reserve (y : Block β) (b : Set.Iio ρ) (n m r : StrictCofinalityIndex β) (v : R.Visit y b n)
    (a : Slots h l (t.source y b) n m) :
    R.Birth y b m r ↔ R.Birth y b n r :=
  (p.birth_at u v a.lt.le (reserve_until h l a)).trans (p.birth u _ _ _ _ v).symm

end Lifetimes

end

end OrdinalRecursion.Long.Run
