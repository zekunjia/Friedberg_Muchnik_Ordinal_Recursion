module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.ShortTables
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishInjective

@[expose] public section

namespace OrdinalRecursion.Schedule.Finish

open Order Ordinal ZFSet Pairing Decision OrderType

universe u
variable {β μ : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {F X : Obj β} {k : StrictCofinalityIndex β}

theorem tags (hk : k.val < theta β) (large : ω < theta β) (b : theta β ≤ kappa β) :
    ∃ μ < theta β, ∃ I, Tags h I k μ := by
  let r := max ω k.val
  have hr : r < theta β := max_lt large hk
  have hb := hr.trans_le (theta_spec h (names h)).1
  let m := internalCardinality β r
  have cm : MCardinal β m := internalCardinality_mCardinal h hb
  have im : ω ≤ m := omega_le_internalCardinality h hb (le_max_left _ _)
  have small : m < theta β := (internalCardinality_le h hb).trans_lt hr
  obtain ⟨f, a, d⟩ := internalCardinality_spec h hb
  obtain ⟨I, _, read⟩ := a.table h
  have eq (j z : StrictCofinalityIndex β) (hj : j < k) :
      RowAt I (obj h j) (obj h z) ↔ f j.val = z.val := by
    rw [read]
    constructor
    · rintro ⟨i, _, e, u⟩
      obtain rfl : i = j.val := toZFSet_injective e
      exact toZFSet_injective u
    · intro e
      exact ⟨j.val, lt_of_lt_of_le hj (show k.val ≤ r from le_max_right _ _), rfl,
        congrArg toZFSet e⟩
  refine ⟨m, small, I, ?_, ?_, fun _ _ => code_lt_cardinal h cm im, cm.isSuccLimit h im⟩
  · intro j hj
    have p := a.maps j.val (lt_of_lt_of_le hj (show k.val ≤ r from le_max_right _ _))
    exact ⟨⟨_, p.trans (small.trans_le b)⟩, p, (eq j _ hj).2 rfl⟩
  · intro i j hi hj x y u v
    rw [← Subtype.val_inj, ← Subtype.val_inj (a := x) (b := y),
      ← (eq i x hi).1 u, ← (eq j y hj).1 v]
    exact ⟨congrArg f, fun e => d (lt_of_lt_of_le (show i.val < k.val from hi) (le_max_right _ _))
      (lt_of_lt_of_le (show j.val < k.val from hj) (le_max_right _ _)) e⟩

def Support (h : IsSuccLimit β) (F : Obj β) (k : StrictCofinalityIndex β) (X : Obj β) : Prop :=
  ∀ x, Mem x X ↔ ∃ t, x = obj h t ∧ ∃ j, j < k ∧ Event h F j t

def CodeRow (h : IsSuccLimit β) (l : CofBelow β) (H : Obj β) (k : StrictCofinalityIndex β)
    (x y : Obj β) : Prop :=
  ∃ j, Mem j (obj h k) ∧ ∃ z, Mem z (domain h l) ∧
    Reads (kappa β) z x y ∧ RowAt H j z

theorem codeRow_at (H : Obj β) (t y : StrictCofinalityIndex β) :
    CodeRow h l H k (obj h t) (obj h y) ↔ ∃ j, j < k ∧ Value h l H j t y := by
  simp only [CodeRow, ex_prior h, ex_dom h l, reads_at h l, exists_eq_left, Value]

include l in
theorem injection (p : Pattern h F k) (s : Support h F k X) {I : Obj β}
    (g : Tags h I k μ) (hm : μ < kappa β) :
    ∃ J, InjectionTable X (point h (hm.trans_le (Approximation.cap h))) J := by
  obtain ⟨H, e⟩ := equations h l F I
  let U := point h (hm.trans_le (Approximation.cap h))
  let P := fun x y => Mem x X ∧ Mem y U ∧ CodeRow h l H k x y
  have test : Bounded Mem (coords 2) (fun w => P (w 0) (w 1)) := by
    have t := @Term.coord (Obj β) 2
    have j := Term.last (v := coords (α := Obj β) 2)
    have v := (Term.param (obj h k)).simple.bex ((Term.param (domain h l)).simple.bex
      ((bounded_reads h (kappa_mCardinal h l).1 .last (t 0).lift.lift (t 1).lift.lift).conj
        (.rowAt (.param H) j.lift .last)))
    exact .conj (.mem (t 0) (.param X)) (.conj (.mem (t 1) (.param U)) v)
  obtain ⟨J, _, j⟩ := internal_relation (X := X) (Y := U) (E := P) test
    (fun _ _ a => ⟨a.1, a.2.1⟩)
  refine ⟨J, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, rfl, i, hi, a⟩ := (s _).1 hx
    obtain ⟨y, hy, v⟩ := e.total g i hi t a
    have cy : Mem (obj h y) U := (point_mem h _ _).2 hy
    exact ⟨_, cy, (j _ _).2 ⟨hx, cy, (codeRow_at h l _ _ _).2 ⟨i, hi, v⟩⟩⟩
  · intro x hx z hz y hy w hw r u
    obtain ⟨t, rfl, _⟩ := (s _).1 hx
    obtain ⟨v, rfl, _⟩ := (s _).1 hz
    obtain ⟨a, rfl⟩ := of_cut h (toZFSet_subset_toZFSet_iff.2 hm.le hy)
    obtain ⟨b, rfl⟩ := of_cut h (toZFSet_subset_toZFSet_iff.2 hm.le hw)
    obtain ⟨i, hi, ci⟩ := (codeRow_at h l _ _ _).1 ((j _ _).1 r).2.2
    obtain ⟨o, ho, co⟩ := (codeRow_at h l _ _ _).1 ((j _ _).1 u).2.2
    rw [obj_eq, obj_eq]
    constructor
    · rintro rfl
      obtain rfl := p.single _ _ _ ((e _ _ _).1 ci).1 ((e _ _ _).1 co).1
      exact e.single g p i hi _ _ _ ci co
    · rintro rfl
      exact e.injective g p _ hi _ ho _ _ _ ci co

include l in
theorem small (p : Pattern h F k) (s : Support h F k X)
    (hk : k.val < theta β) (large : ω < theta β) (b : theta β ≤ kappa β) :
    OrderType.length X < theta β := by
  obtain ⟨μ, hm, I, g⟩ := tags h hk large b
  obtain ⟨J, j⟩ := injection h l p s g (hm.trans_le b)
  have c := theta_mCardinal h l
  by_contra! ge
  obtain ⟨U, u⟩ := inj_into h l c.1 ((longEnough_iff h l c.1).2 ge)
  obtain ⟨V, v⟩ := u.compose j
  exact c.2 μ hm (v.target h _ _)

end OrdinalRecursion.Schedule.Finish
