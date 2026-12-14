module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Bounds

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order ZFSet
open High (snd_pair)

universe u
variable {β : Ordinal.{u}} {D K T A B C F x r : Obj β} {i : Bool}

def Fits (D T A B : Obj β) : Prop :=
  (∀ x, Mem x A → Mem D x ∧ Mem x T ∧ ¬ Mem x B) ∧
  (∀ x, Mem x B → Mem D x ∧ Mem x T)

namespace Setting

variable (s : Setting β)

include s in
theorem make (d : Cut (projectum β) D) (k : K.val ∈ S (projectum β))
    (u : Cut (projectum β) T) (i : Bool) (p : Fits D T A C) (q : Fits D T B F) :
    ∃ r : Obj β, r.val ∈ S (projectum β) ∧ Good r ∧ High.field 0 r = D ∧ High.field 1 r = K ∧
      add r i = A ∧ add r (!i) = B ∧ keep r i = C ∧ keep r (!i) = F := by
  let P := fun j => if j = i then A else B
  let Q := fun j => if j = i then C else F
  let a := record D K T P Q
  have fits (j) : Fits D T (P j) (Q j) := by
    by_cases e : j = i
    · simpa [P, Q, e] using p
    · simpa [P, Q, e] using q
  obtain ⟨l, b, t, w, f⟩ := fields D K T P Q
  have good : Good a := by
    unfold Good
    rw [show High.field 0 a = D from l, show High.field 2 a = T from t]
    refine ⟨d, u, fun j => ?_⟩
    rw [show add a j = P j from w j, show keep a j = Q j from f j]
    exact fits j
  have l' := projectum_limit s.h
  have inside : a.val ∈ S (projectum β) := by
    obtain ⟨α, hα, e⟩ := (cut_iff s.h s.projectum_lt.le T).mp u
    have pin (j) : (P j).val ∈ S (projectum β) := by
      apply mem_small s.h s.hc s.projectum_lt hα
      intro x m
      have lt := ((fits j).1 x m).2.1
      rw [e] at lt
      exact lt
    have qin (j) : (Q j).val ∈ S (projectum β) := by
      apply mem_small s.h s.hc s.projectum_lt hα
      intro x m
      have lt := ((fits j).2 x m).2
      rw [e] at lt
      exact lt
    have tin := point_small l' u
    exact pair_mem_S (point_small l' d) (pair_mem_S k (pair_mem_S tin
      (pair_mem_S (pin true) (pair_mem_S (pin false) (pair_mem_S (qin true)
        (pair_mem_S (qin false) tin))))))
  refine ⟨a, inside, good, l, b, w i |>.trans ?_, w (!i) |>.trans ?_, f i |>.trans ?_,
    f (!i) |>.trans ?_⟩ <;> simp [P, Q]

def Free (t : CofinalityIndex β) (D : Obj β) (i : Bool) (A B : Obj β) : Prop :=
  (∀ x, Mem x B → ¬ Already (s.history t) i x) ∧
  ∀ u r, Mem r (s.marks u) → High.field 0 r = D →
    (∀ x, Mem x A → ¬ Mem x (keep r i)) ∧ (∀ x, Mem x B → ¬ Mem x (add r i))

theorem capture {t : CofinalityIndex β} (d : s.Calm D) (e : High.field 0 r = D)
    (inside : r.val ∈ S (projectum β)) (g : Good r) (i : Bool)
    (p : s.Free t D i (add r i) (keep r i)) (q : s.Free t D (!i) (add r (!i)) (keep r (!i)))
    (z : s.Purpose (s.zone t) (s.history t) r) :
    ∃ u a, Mem a (s.marks u) ∧ High.field 0 a = D ∧ High.field 1 a = High.field 1 r := by
  have free (j : Bool) : s.Free t D j (add r j) (keep r j) := by
    have h : j = i ∨ j = !i := by cases j <;> cases i <;> simp
    exact h.elim (fun f => f.symm ▸ p) (fun f => f.symm ▸ q)
  by_contra bad
  have no (u a) (m : Mem a (s.marks u)) : ¬ Conflict r a := by
    rintro ⟨f, eq | ⟨j, x, h, n⟩ | ⟨j, x, h, n⟩⟩
    · exact bad ⟨u, a, m, f.symm.trans e, eq.symm⟩
    · exact ((free j).2 u a m (f.symm.trans e)).1 x h n
    · exact ((free j).2 u a m (f.symm.trans e)).2 x n h
  have fresh : Fresh (s.history t) r := by
    refine ⟨fun j x hx w => (free j).1 x hx w, ?_⟩
    intro b hb
    obtain ⟨u, _, rfl⟩ := s.past.mp hb
    rw [snd_pair]
    intro a ha
    refine ⟨?_, no u a ha⟩
    rw [e]
    exact d.2 u a ha
  obtain ⟨a, ha, c⟩ := s.maximal inside (t := t) ⟨g, fresh, z⟩
  exact no t a ha c

theorem beyond {t : CofinalityIndex β} {Y : Obj β}
    (bound : ∀ u r, Mem r (s.marks u) → High.field 0 r = D → Mem (High.field 2 r) T)
    (u : Cut (projectum β) T) (l : Mem T x) (i : Bool)
    (no : ∀ y, Mem y Y → Mem T y ∧ ¬ Already (s.history t) i y) :
    s.Free t D i ((ops s.h).singleton x) Y := by
  refine ⟨fun y m => (no y m).2, ?_⟩
  intro v a m e
  constructor
  · intro y hy k
    obtain rfl := ((ops s.h).singleton_spec y x).mp hy
    have b := cut_trans u (((s.ready m).1.2.2 i).2 _ k).2 (bound v a m e)
    exact High.irreflexive _ (cut_trans u l b)
  · intro y hy k
    have b := cut_trans u (((s.ready m).1.2.2 i).1 _ k).2.1 (bound v a m e)
    exact High.irreflexive _ (cut_trans u (no y hy).1 b)

end Setting

end OrdinalRecursion.Regular

end
