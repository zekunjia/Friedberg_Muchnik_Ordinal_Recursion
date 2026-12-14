module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Construction

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order ZFSet
open High (snd snd_pair irreflexive)

universe u
variable {β : Ordinal.{u}} {r a x D : Obj β} {i : Bool}

theorem Good.add_cut (g : Good r) (e : Mem x (add r i)) : Cut (projectum β) x :=
  (isOrdinal_toZFSet _).isTransitive.mem_trans ((g.2.2 i).1 _ e).2.1 g.2.1

theorem Good.keep_cut (g : Good r) (e : Mem x (keep r i)) : Cut (projectum β) x :=
  (isOrdinal_toZFSet _).isTransitive.mem_trans ((g.2.2 i).2 _ e).2 g.2.1

theorem Good.no_harm (g : Good r) : ¬ Harm r r := by
  rintro ⟨j, y, m, n⟩
  exact ((g.2.2 j).1 y m).2.2 n

theorem cut_trans {x y z : Obj β} (e : Cut (projectum β) z) (a : Mem x y) (b : Mem y z) :
    Mem x z := ((isOrdinal_toZFSet _).mem e).isTransitive.mem_trans a b

theorem compare (h : IsSuccLimit β) {x y : Obj β} (a : Cut (projectum β) x)
    (b : Cut (projectum β) y) : Mem x y ∨ x = y ∨ Mem y x := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) _).mp a
  obtain ⟨j, hj, rfl⟩ := (cut_iff h (projectum_le h) _).mp b
  rw [point_mem, point_mem, point_eq]
  exact lt_trichotomy i j

namespace Setting

variable (s : Setting β) {t u : CofinalityIndex β}

def Output (i : Bool) (x : Obj β) : Prop :=
  ∃ t r, Acts (s.marks t) r ∧ Mem x (add r i)

theorem value_iff {j M : Obj β} :
    s.Value j M ↔ ∃ t, j = s.Number t ∧ M = s.marks t := by
  constructor
  · intro e
    have ex := e
    obtain ⟨_, v, _⟩ := ex
    obtain ⟨t, rfl⟩ := s.number_of_cut v.2.1
    exact ⟨t, rfl, (s.value_total _ (s.number_cut t)).unique e (s.value t)⟩
  · rintro ⟨t, rfl, rfl⟩
    exact s.value t

theorem output_native (i : Bool) : Native1 Mem (s.Output i) := by
  have x := @Term.coord (Obj β) 1 0
  have j := Term.last (v := coords (α := Obj β) 1)
  have M := Term.last (v := Bind (coords (α := Obj β) 1))
  have r := (Term.last (v := Bind (Bind (coords (α := Obj β) 1)))).simple
  have acts := bounded_acts M.lift.simple r
  have value := s.value_native.apply j.lift M
  have hit := M.simple.bex (acts.conj (x.lift.lift.lift.simple.mem (simple_add i r)))
  refine (value.conj (.matrix hit)).ex.ex.congr ?_
  intro w
  constructor
  · rintro ⟨_, _, e, a, _, ha, m⟩
    obtain ⟨t, rfl, rfl⟩ := s.value_iff.mp e
    exact ⟨t, a, ha, m⟩
  · rintro ⟨t, a, ha, m⟩
    exact ⟨_, _, s.value t, a, ha.1, ha, m⟩

theorem output_cut (e : s.Output i x) : Cut (projectum β) x := by
  obtain ⟨_, _, hr, q⟩ := e
  exact (s.ready hr.1).1.add_cut q

theorem already_iff {x : Obj β} :
    Already (s.history t) i x ↔
      ∃ u < t, ∃ r, Acts (s.marks u) r ∧ Mem x (add r i) := by
  constructor
  · rintro ⟨b, m, r, _, q, e⟩
    obtain ⟨u, hu, rfl⟩ := s.past.mp m
    rw [snd_pair] at q
    exact ⟨u, hu, r, q, e⟩
  · rintro ⟨u, hu, r, q, e⟩
    refine ⟨_, s.past.mpr ⟨u, hu, rfl⟩, r, ?_⟩
    rw [snd_pair]
    exact ⟨q.1, q, e⟩

theorem already_output (e : Already (s.history t) i x) : s.Output i x := by
  obtain ⟨u, _, r, m⟩ := s.already_iff.mp e
  exact ⟨u, r, m⟩

theorem already_mono (le : t ≤ u) (e : Already (s.history t) i x) :
    Already (s.history u) i x := by
  obtain ⟨v, lt, m⟩ := s.already_iff.mp e
  exact s.already_iff.mpr ⟨v, lt.trans_le le, m⟩

theorem prior (lt : t < u) (m : Mem r (s.marks t)) (n : Mem a (s.marks u)) :
    (Mem (High.field 0 r) (High.field 0 a) → Mem (High.field 2 r) (High.field 0 a)) ∧
      ¬ Conflict a r := by
  have e := (s.ready n).2.1.2 _ (s.past.mpr ⟨t, lt, rfl⟩)
  rw [snd_pair] at e
  exact e r m

theorem compatible (m : Mem r (s.marks t)) (n : Mem a (s.marks u)) (c : Conflict r a) :
    r = a := by
  rcases lt_trichotomy t u with lt | rfl | lt
  · exact ((s.prior lt m n).2 (conflict_symm r a c)).elim
  · exact s.independent m n c
  · exact ((s.prior lt n m).2 c).elim

theorem no_harm (m : Mem r (s.marks t)) (n : Mem a (s.marks u))
    (e : High.field 0 r = High.field 0 a) : ¬ Harm r a := by
  intro q
  obtain rfl := s.compatible m n ⟨e, .inr (.inl q)⟩
  exact (s.ready m).1.no_harm q

def Calm (D : Obj β) : Prop :=
  Cut (projectum β) D ∧ ∀ t r, Mem r (s.marks t) → Mem (High.field 0 r) D → Mem (High.field 2 r) D

namespace Calm

variable {s : Setting β}

theorem acts (c : s.Calm D) (m : Mem r (s.marks t)) (e : High.field 0 r = D) :
    Acts (s.marks t) r := by
  subst D
  exact ⟨m, fun _ => c.2 t _⟩

theorem added (c : s.Calm D) (m : Mem r (s.marks t)) (e : High.field 0 r = D)
    (q : Mem x (add r i)) : s.Output i x := ⟨t, r, c.acts m e, q⟩

theorem missing (c : s.Calm D) (i : Bool) : ¬ s.Output i D := by
  rintro ⟨t, r, m, e⟩
  obtain ⟨d, b, _⟩ := (((s.ready m.1).1.2.2 i).1 _ e)
  exact irreflexive D (cut_trans c.1 b (c.2 _ _ m.1 d))

theorem kept (c : s.Calm D) (m : Mem r (s.marks t)) (e : High.field 0 r = D)
    (q : Mem x (keep r i)) : ¬ s.Output i x := by
  subst D
  rintro ⟨u, a, n, y⟩
  have g := (s.ready m).1
  have b := (s.ready n.1).1
  obtain ⟨v, w⟩ := (g.2.2 i).2 _ q
  obtain ⟨d, z, _⟩ := (b.2.2 i).1 _ y
  rcases compare s.h b.1 g.1 with lt | eq | gt
  · exact irreflexive _ (cut_trans c.1 v (cut_trans c.1 z (c.2 u a n.1 lt)))
  · exact s.no_harm n.1 m eq ⟨i, x, y, q⟩
  · have f : Mem (High.field 2 r) (High.field 0 a) := by
      rcases lt_trichotomy t u with lt | rfl | lt
      · exact (s.prior lt m n.1).1 gt
      · exact n.2 r m gt
      · exact ((s.ready m).2.1.1 i x q (s.already_iff.mpr ⟨u, lt, a, n, y⟩)).elim
    exact irreflexive _ (cut_trans b.1 d (cut_trans b.1 w f))

end Calm

end Setting

end OrdinalRecursion.Regular

end
