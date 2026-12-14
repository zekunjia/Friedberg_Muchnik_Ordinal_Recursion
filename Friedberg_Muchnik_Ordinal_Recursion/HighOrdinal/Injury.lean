module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Certification

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {r d : Obj β} {n : CofinalityIndex β}

theorem Fires.best (f : Fires hp n r) (hd : Mem d (level n)) (h : Ready p (level n) (run hp n) d) :
    place r ≤ place d :=
  le_of_not_gt fun lt => (fires_iff.1 f).2.2 d hd h ((higher_iff h.1 f.valid).2 lt)

theorem Fires.tied (f : Fires hp n r) (g : Fires hp n d) : place r = place d :=
  le_antisymm (f.best (fires_iff.1 g).1 g.ready) (g.best (fires_iff.1 f).1 f.ready)

theorem winner (hr : Mem r (level n)) (h : Ready p (level n) (run hp n) r) :
    ∃ d, Fires hp n d ∧ place d ≤ place r := by
  let S := {d | Mem d (level n) ∧ Ready p (level n) (run hp n) d}
  obtain ⟨d, ⟨hd, g⟩, lo⟩ := (wellFounded_lt.onFun (f := @place β _)).has_min S
    ⟨r, hr, h⟩
  have f : Fires hp n d := fires_iff.2 ⟨hd, g, fun t ht b hh =>
    lo t ⟨ht, b⟩ ((higher_iff b.1 g.1).1 hh)⟩
  exact ⟨d, f, f.best hr h⟩

theorem Fires.preserved (f : Fires hp n r) (test : IsTest r)
    (q : ∀ s ≥ n, ∀ d, Fires hp s d → place r ≤ place d) (m : CofinalityIndex β) :
    Negative (run hp m) r := by
  rintro x hneg ⟨d, hd, td, hi, rfl⟩
  obtain ⟨s, _, g⟩ := previous hd
  rcases lt_or_ge s n with early | late
  · exact (f.test test).2.2.2.1 _ hneg ⟨d, g.later early, td, hi, rfl⟩
  have ne : place r ≠ place d := by
    intro e
    have t := (f.valid.fixed g.valid (f.valid.equal_place g.valid e)).1.trans hi
    cases h : side r <;> simp [h] at t
  have lt : place r < place d := lt_of_le_of_ne (q s late d g) ne
  have after : n < s := lt_of_le_of_ne late fun e => ne (f.tied (e.symm ▸ g))
  exact (g.test td).2.2.2.2.1 r (f.later after) ((higher_iff f.valid g.valid).2 lt) hneg

theorem Fires.no_repeat {m : CofinalityIndex β} (f : Fires hp n r)
    (q : ∀ s ≥ n, ∀ d, Fires hp s d → place r ≤ place d)
    (g : Fires hp m d) (lt : n < m) (e : place r = place d) (a : address r = address d) :
    False := by
  have same : Same r d := ⟨f.valid.equal_place g.valid e, a⟩
  by_cases td : IsTest d
  · have tr : IsTest r := (f.valid.identifies g.valid a).1.trans td
    exact (g.test td).2.2.2.2.2 r (f.later lt) same (f.preserved tr q m)
  · exact (g.protect td).2.2 r (f.later lt) same

end OrdinalRecursion.HighOrdinal

end
