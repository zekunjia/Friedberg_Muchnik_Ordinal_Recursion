module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.BoundedRelation
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishRule

@[expose] public section

namespace OrdinalRecursion.Schedule

open Order Ordinal ZFSet OrderType

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {n m t : StrictCofinalityIndex β} {X Y : Obj β} {T : StrictCofinalityIndex β → Prop}

def Prefix (h : IsSuccLimit β) (T : StrictCofinalityIndex β → Prop)
    (n : StrictCofinalityIndex β) (X : Obj β) : Prop :=
  ∀ x, Mem x X ↔ ∃ t, t < n ∧ T t ∧ x = obj h t

theorem Prefix.inside (p : Prefix h T n X) {x} (hx : Mem x X) : Cut (kappa β) x := by
  obtain ⟨t, _, _, rfl⟩ := (p x).1 hx
  exact obj_cut h t

theorem Prefix.below (p : Prefix h T n X) : Below X := by
  intro z hz
  exact toZFSet_subset_toZFSet_iff.2 (kappa_spec h).1 (p.inside h (x := objOfMem hz) hz)

theorem Prefix.at_time (p : Prefix h T n X) (t : StrictCofinalityIndex β) :
    Mem (obj h t) X ↔ t < n ∧ T t := by
  rw [p]
  simp only [obj_eq h]
  constructor
  · rintro ⟨_, tn, u, rfl⟩
    exact ⟨tn, u⟩
  · rintro ⟨tn, u⟩
    exact ⟨t, tn, u, rfl⟩

include h l in
theorem rank_transfer (p : Prefix h T n X) (q : Prefix h T m Y) (ht : t < m)
    {y} (a : Index X (obj h t) y) : Index Y (obj h t) y := by
  induction t using WellFoundedLT.induction generalizing y with
  | ind t ih =>
    obtain ⟨tx, ty, mx, le, no, all⟩ := (index_eq h l).1 a
    have tn := (p.at_time h t).1 mx
    have my := (q.at_time h t).2 ⟨ht, tn.2⟩
    refine (index_eq h l).2 ⟨tx, ty, my, le, ?_, ?_⟩
    · rintro ⟨z, hz, r⟩
      obtain ⟨i, hi, rfl⟩ := (within h).1 hz
      have ix := (p.at_time h i).2 ⟨hi.trans tn.1, ((q.at_time h i).1 (r.cuts h l).2.2).2⟩
      obtain ⟨u, c, _⟩ := index_total h l (p.below h) ix
      have eq := (ih i hi (hi.trans ht) c).unique h l r
      exact no ⟨_, hz, eq ▸ c⟩
    · intro z hz
      obtain ⟨x, hx, r⟩ := all z hz
      obtain ⟨i, hi, rfl⟩ := (within h).1 hx
      exact ⟨_, hx, ih i hi (hi.trans ht) r⟩

include h l in
theorem bound_by_ranks {Good : Obj β → Prop}
    (strict : StrictPredicate Mem Good)
    (sound : ∀ X, Good X → (∃ n, Prefix h T n X) ∧ OrderType.length X < theta β)
    (cover : ∀ t, T t → ∃ X, Good X ∧ Mem (obj h t) X)
    (s : theta β < kappa β) :
    ∃ b, ∀ t, b ≤ t → ¬ T t := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  let R := fun y x => ∃ X, Good X ∧ Index X x y
  have graph : StrictGraph Mem R := by
    have c := @Term.coord (Obj β) 2
    exact ((strict.apply .last).conj (SigmaOne.strict (.matrix
      (bounded_index h l .last (c 1).lift (c 0).lift)))).ex
  have dom : ∀ y x, R y x → Cut (theta β) y := by
    rintro y x ⟨X, g, t⟩
    exact toZFSet_subset_toZFSet_iff.2 (sound X g).2.le ((index_range h l).1 ⟨x, t⟩)
  have cod : ∀ y x, R y x → Cut (kappa β) x := by
    rintro y x ⟨X, g, t⟩
    obtain ⟨n, p⟩ := (sound X g).1
    exact p.inside h (t.cuts h l).2.2
  have single : ∀ y x z, R y x → R y z → x = z := by
    rintro y x z ⟨X, g, a⟩ ⟨Y, f, b⟩
    obtain ⟨n, p⟩ := (sound X g).1
    obtain ⟨m, q⟩ := (sound Y f).1
    obtain ⟨t, tn, _, rfl⟩ := (p _).1 (a.cuts h l).2.2
    obtain ⟨u, um, _, rfl⟩ := (q _).1 (b.cuts h l).2.2
    rcases le_total n m with le | le
    · exact (rank_transfer h l p q (tn.trans_le le) a).injective h l b
    · exact a.injective h l (rank_transfer h l q p (um.trans_le le) b)
  have down : ∀ y x, R y x → ∀ z, Mem z y → ∃ u, R z u := by
    rintro y x ⟨X, g, a⟩ z hz
    obtain ⟨u, _, e⟩ := ((index_eq h l).1 a).2.2.2.2.2 _ hz
    exact ⟨u, X, g, e⟩
  obtain ⟨b, k⟩ := bounded_initial h l s graph dom cod single down
  refine ⟨b, ?_⟩
  intro t ht u
  obtain ⟨X, g, m⟩ := cover t u
  obtain ⟨n, p⟩ := (sound X g).1
  obtain ⟨y, v, _⟩ := index_total h l (p.below h) m
  exact ht.not_gt ((obj_mem h _ _).1 (k _ _ ⟨X, g, v⟩))

end OrdinalRecursion.Schedule
