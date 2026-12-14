module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Run

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {W U r s d : Obj β} {n m : CofinalityIndex β}

def Certified (p : Predicate β) (n : CofinalityIndex β) (r : Obj β) : Prop :=
  High.field 0 r = number n ∧ ∃ W, Good p W ∧ Mem r W

theorem certified_exists (hp : Checked p) (n : CofinalityIndex β) : ∃ r, Certified p n r := by
  obtain ⟨W, h, r, hr, e⟩ := covers_total hp n
  exact ⟨r, e, W, h, hr⟩

theorem Certified.check (a : Certified p n r) :
    Update p (level n) (High.field 3 r) (High.field 4 r) := by
  obtain ⟨e, W, h, hr⟩ := a
  obtain ⟨b, _, f⟩ := h r hr
  rw [e] at b
  rwa [pool_eq b] at f

theorem Certified.source (a : Certified p n r) (hd : Mem d (High.field 3 r)) :
    ∃ m < n, ∃ s, Certified p m s ∧ Mem d (High.field 4 s) := by
  obtain ⟨e, W, h, hr⟩ := a
  obtain ⟨s, hs, t, u⟩ := (h r hr).2.1.1 d hd
  rw [e] at t
  obtain ⟨m, hm, eq⟩ := mem_number t
  exact ⟨m, hm, s, ⟨eq, W, h, hs⟩, u⟩

theorem Certified.includes (a : Certified p n r) (lt : m < n) :
    ∃ s, Certified p m s ∧ ∀ d, Mem d (High.field 4 s) → Mem d (High.field 3 r) := by
  obtain ⟨e, W, h, hr⟩ := a
  have l : Mem (number m) (High.field 0 r) := e.symm ▸ number_mem.2 lt
  obtain ⟨s, hs, t, g⟩ := (h r hr).2.1.2 _ l
  exact ⟨s, ⟨t, W, h, hs⟩, g⟩

theorem certified_unique (hp : Checked p) (n : CofinalityIndex β) :
    ∀ r s, Certified p n r → Certified p n s → High.field 4 r = High.field 4 s := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    have incl (r s : Obj β) (a : Certified p n r) (b : Certified p n s) :
        Eval.Extends (High.field 3 r) (High.field 3 s) := by
      intro d hd
      obtain ⟨m, lt, i, ci, hi⟩ := a.source hd
      obtain ⟨j, cj, f⟩ := b.includes lt
      exact f d ((ih m lt i j ci cj) ▸ hi)
    intro r s a b
    have eq := obj_ext fun d => ⟨incl r s a b d, incl s r b a d⟩
    have f := a.check
    rw [eq] at f
    exact (update_exists hp _ _).unique f b.check

noncomputable def chosen (hp : Checked p) (n : CofinalityIndex β) :=
  Classical.choose (certified_exists hp n)

theorem chosen_spec (hp : Checked p) (n : CofinalityIndex β) : Certified p n (chosen hp n) :=
  Classical.choose_spec (certified_exists hp n)

noncomputable def run (hp : Checked p) (n : CofinalityIndex β) := High.field 3 (chosen hp n)
noncomputable def winners (hp : Checked p) (n : CofinalityIndex β) := High.field 4 (chosen hp n)

def Fires (hp : Checked p) (n : CofinalityIndex β) (d : Obj β) : Prop := Mem d (winners hp n)

theorem fires_iff : Fires hp n d ↔ Win p (level n) (run hp n) d :=
  (update_iff.1 (chosen_spec hp n).check) d

theorem previous (h : Mem d (run hp n)) : ∃ m < n, Fires hp m d := by
  obtain ⟨m, lt, s, a, g⟩ := (chosen_spec hp n).source h
  rw [certified_unique hp m _ _ a (chosen_spec hp m)] at g
  exact ⟨m, lt, g⟩

theorem Fires.later (f : Fires hp n d) (h : n < m) : Mem d (run hp m) := by
  obtain ⟨s, a, g⟩ := (chosen_spec hp m).includes h
  rw [certified_unique hp n _ _ a (chosen_spec hp n)] at g
  exact g _ f

theorem run_mono (h : n ≤ m) (hd : Mem d (run hp n)) : Mem d (run hp m) := by
  obtain ⟨j, t, f⟩ := previous hd
  exact f.later (t.trans_le h)

theorem Fires.ready (f : Fires hp n d) : Ready p (level n) (run hp n) d := (fires_iff.1 f).2.1

theorem Fires.valid (f : Fires hp n d) : Valid (level n) d := f.ready.1

theorem Fires.test (f : Fires hp n d) (hd : IsTest d) : TestReady p (run hp n) d :=
  f.ready.2.resolve_right fun t => t.1 hd

theorem Fires.protect (f : Fires hp n d) (hd : ¬ IsTest d) : Protection (run hp n) d :=
  f.ready.2.resolve_left fun t => hd t.1

end OrdinalRecursion.HighOrdinal

end
