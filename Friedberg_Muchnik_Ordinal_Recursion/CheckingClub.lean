module

public import Friedberg_Muchnik_Ordinal_Recursion.CheckingOuter

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet Hull StrictHull

universe u

structure OrdinalClub (σ : Ordinal.{u}) (C : Ordinal.{u} → Prop) : Prop where
  below : ∀ y, C y → y < σ
  unbounded : ∀ δ < σ, ∃ y, C y ∧ δ < y
  closed : ∀ y < σ, IsSuccLimit y → (∀ δ < y, ∃ z < y, C z ∧ δ < z) → C y

namespace Outer.System

variable {β μ σ : Ordinal.{u}} {h : IsSuccLimit β} {a : SuccessorData β σ μ}
  {y z δ : Ordinal.{u}} {n : ℕ} {P : Obj β → Obj β → Prop}

variable (s : Outer.System h a)

def Good (y : Ordinal.{u}) : Prop :=
  μ < y ∧ y < σ ∧ ∀ x, x ∈ s.atCut y → Cut σ x → Cut y x

theorem next (l : CofBelow β) (hy : μ < y) (hy' : y < σ) :
    ∃ z, s.Good z ∧ y ≤ z := by
  obtain ⟨z, b⟩ := s.bounded l hy.le hy'
  have zσ := b.below.trans b.height_lt
  have yz : y ≤ z := by
    apply le_of_not_gt
    intro lt
    let x := point h (zσ.trans a.card.1)
    have cx : Cut σ x := (cut_point h _).mpr zσ
    have cy : Cut y x := (cut_point h _).mpr lt
    exact (lt_irrefl z) ((cut_point h _).mp ((b.cut x).mpr ⟨cx, s.load hy'.le x cy⟩))
  have sub : s.atCut z ⊆ s.atCut y :=
    s.sub_of_loads zσ.le (fun x t => ((b.cut x).mp t).2)
  exact ⟨z, ⟨hy.trans_le yz, zσ, fun x hx t => (b.cut x).mpr ⟨t, sub hx⟩⟩, yz⟩

theorem club (l : CofBelow β) : OrdinalClub σ s.Good := by
  refine ⟨fun _ t => t.2.1, ?_, ?_⟩
  · intro δ hδ
    have t := max_lt hδ a.smaller
    have v := a.limit h
    obtain ⟨z, hz, yz⟩ := s.next l ((le_max_right _ _).trans_lt (lt_succ _)) (v.succ_lt t)
    exact ⟨z, hz, ((le_max_left _ _).trans_lt (lt_succ _)).trans_le yz⟩
  · intro y hy v cof
    obtain ⟨z, hz, e, _⟩ := cof 0 v.pos
    refine ⟨e.1.trans hz, hy, ?_⟩
    intro x hx t
    obtain ⟨u, hu, xu⟩ := finite_support v hy hx
    obtain ⟨w, hw, q, uw⟩ := cof u hu
    exact toZFSet_subset_toZFSet_iff.mpr hw.le
      (q.2.2 x (s.mono uw.le (hw.trans hy).le xu) t)

theorem at_good (l : CofBelow β) (g : s.Good y) : BoundedHull h a (s.atCut y) y := by
  obtain ⟨z, b⟩ := s.bounded l g.1.le g.2.1
  have zσ := b.below.trans b.height_lt
  have eq : y.toZFSet = z.toZFSet := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ S β := (S_transitive β).mem_trans hx
        ((toZFSet_mem_S h).mpr (g.2.1.trans a.card.1))
      exact (b.cut ⟨x, hx'⟩).mpr
        ⟨toZFSet_subset_toZFSet_iff.mpr g.2.1.le hx, s.load g.2.1.le _ hx⟩
    · intro hx
      have hx' : x ∈ S β := (S_transitive β).mem_trans hx
        ((toZFSet_mem_S h).mpr (zσ.trans a.card.1))
      obtain ⟨t, m⟩ := (b.cut ⟨x, hx'⟩).mp hx
      exact g.2.2 _ m t
  exact (toZFSet_injective eq).symm ▸ b

def Bad (d : Obj β) : Prop :=
  Cut σ d ∧ (¬ Mem (point h a.previous.1) d ∨
    ∃ x, Reach s.pick s.params d x ∧ Cut σ x ∧ ¬ Mem x d)

theorem bad_strict : StrictPredicate Mem s.Bad := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 1 0
  have lt := Bounded.cut h a.card.1.le t
  have init := (Bounded.mem (R := Mem) (.param (point h a.previous.1)) t).neg
  have comp := (reach_strict h s.unary s.params).apply t.lift .last
  have u := (Bounded.cut h a.card.1.le (Term.last (v := coords (α := Obj β) 1))).conj
    (.neg (.mem .last t.lift))
  exact (SigmaOne.matrix lt).strict.conj
    ((SigmaOne.matrix init).strict.disj (comp.conj (SigmaOne.matrix u).strict).ex)

theorem bad_iff (hy : y < σ) : s.Bad (point h (hy.trans a.card.1)) ↔ ¬s.Good y := by
  let d := point h (hy.trans a.card.1)
  have eq : loadBound h a y = d := Subtype.ext (congrArg Ordinal.toZFSet (min_eq_left hy.le))
  have at' (x : Obj β) : x ∈ s.atCut y ↔ Reach s.pick s.params d x := by
    unfold atCut
    rw [eq]
    rfl
  constructor
  · rintro ⟨_, bad | ⟨x, hx, cx, no⟩⟩ g
    · exact bad ((point_mem h _ _).mpr g.1)
    · exact no (g.2.2 x ((at' x).mpr hx) cx)
  · intro bad
    refine ⟨(cut_point h _).mpr hy, ?_⟩
    by_cases t : μ < y
    · right
      by_contra no
      exact bad ⟨t, hy, fun x hx cx =>
        Classical.byContradiction fun e => no ⟨x, (at' x).mp hx, cx, e⟩⟩
    · exact .inl (mt (point_mem h _ _).mp t)

theorem initial_segments (l : CofBelow β) (hd : δ < σ) :
    Internal (fun x => Cut δ x ∧ s.Bad x) ∧ Internal (fun x => Cut δ x ∧ ¬ s.Bad x) := by
  obtain ⟨B, t⟩ := threshold_backward h l (hd.trans_le a.bound) s.bad_strict
  refine ⟨⟨B, t⟩, ?_⟩
  let D := point h (hd.trans a.card.1)
  let T : Obj β := ⟨D.val \ B.val, (S_rudClosed β).diff D.property B.property⟩
  refine ⟨T, fun x => ?_⟩
  change Cut δ x ∧ ¬s.Bad x ↔ x.val ∈ D.val \ B.val
  rw [mem_sdiff]
  change Cut δ x ∧ ¬s.Bad x ↔ Cut δ x ∧ ¬Mem x B
  rw [← t]
  tauto

theorem eventually_mem (x : Obj β) :
    ∃ i < σ, ∀ y < σ, i < y → x ∈ s.atCut y := by
  obtain ⟨k, t, r⟩ := s.enumerates x
  obtain ⟨i, hi, rfl⟩ := (cut_iff h a.card.1.le k).mp t
  exact ⟨i, hi, fun y hy iy => r _ (s.hull y) (s.outside y) (s.constant y)
    (s.load hy.le _ ((cut_point h _).mpr iy))⟩

theorem eventually_many (p : Fin n → Obj β) :
    ∃ i < σ, ∀ y < σ, i < y → ∀ j, p j ∈ s.atCut y := by
  induction n with
  | zero => exact ⟨0, (a.limit h).pos, fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨i, hi, u⟩ := s.eventually_mem (p 0)
    obtain ⟨j, hj, v⟩ := ih (fun k => p k.succ)
    refine ⟨_, max_lt hi hj, fun y hy t k => ?_⟩
    exact Fin.cases (u y hy ((le_max_left _ _).trans_lt t))
      (v y hy ((le_max_right _ _).trans_lt t)) k

theorem eventually_closed (p : StrictGraph Mem P)
    (single : ∀ x y z, P x y → P x z → y = z) :
    ∃ i < σ, ∀ y < σ, i < y →
      ∀ x z, x ∈ s.atCut y → P x z → z ∈ s.atCut y := by
  obtain ⟨m, b, r⟩ := p.reflection h
  obtain ⟨i, hi, t⟩ := s.eventually_many b
  refine ⟨i, hi, ?_⟩
  intro y hy iy x z hx e
  obtain ⟨v, hv, q⟩ := r _ (s.hull y) (s.outside y) (t y hy iy) x hx ⟨z, e⟩
  exact single _ _ _ q e ▸ hv

include s in
theorem bounded_range (l : CofBelow β) (hd : δ < σ) (p : StrictGraph Mem P)
    (single : ∀ x y z, P x y → P x z → y = z) :
    ∃ y < σ, ∀ x z, Cut δ x → Cut σ z → P x z → Cut y z := by
  obtain ⟨i, hi, f⟩ := s.eventually_closed p single
  obtain ⟨y, g, t⟩ := (s.club l).unbounded _ (max_lt hi hd)
  refine ⟨y, g.2.1, ?_⟩
  intro x z hx hz e
  have m := s.load g.2.1.le x (toZFSet_subset_toZFSet_iff.mpr
    ((le_max_right _ _).trans t.le) hx)
  exact g.2.2 z (f y g.2.1 ((le_max_left _ _).trans_lt t) x z m e) hz

end Outer.System

theorem strict_bounded_successor {β μ δ : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
    (a : SuccessorData β (theta β) μ) (hd : δ < theta β)
    {P : Obj β → Obj β → Prop} (p : StrictGraph Mem P)
    (single : ∀ x y z, P x y → P x z → y = z) :
    ∃ y < theta β, ∀ x z, Cut δ x → Cut (theta β) z → P x z → Cut y z := by
  obtain ⟨s⟩ := Outer.system_exists h l a
  exact s.bounded_range l hd p single

end
end OrdinalRecursion
