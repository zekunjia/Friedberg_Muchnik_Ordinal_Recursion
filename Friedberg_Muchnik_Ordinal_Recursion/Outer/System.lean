module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Cut
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Value
public import Friedberg_Muchnik_Ordinal_Recursion.StrictHull.Reach

namespace OrdinalRecursion.Outer

@[expose] public section

open Order Ordinal ZFSet Hull StrictHull Pairing

universe u

variable {β μ σ : Ordinal.{u}} {h : IsSuccLimit β} {a : SuccessorData β σ μ}
  {y z : Ordinal.{u}} {H : Set (Obj β)} {n : ℕ}

structure System (h : IsSuccLimit β) (a : SuccessorData β σ μ) where
  pick : Obj β → Obj β → Prop
  unary : Unary pick
  misses : ∀ d, (∃ y, ¬ SectionOfCode h d y) → ∃ y, pick d y ∧ ¬ SectionOfCode h d y
  arity : ℕ
  params : Fin arity → Obj β
  previous : ∃ i, params i = point h a.previous.1
  top : ∃ i, params i = point h a.card.1
  pairing : ∃ i, params i = ⟨unpairGraph σ, unpairGraph_mem_S h a.card.1⟩
  enumerates : ∀ x, ∃ k, Cut σ k ∧
    ∀ H : Set (Obj β), Hull H → OutsideClosed h H → (∀ i, params i ∈ H) → k ∈ H → x ∈ H

theorem system_exists (h : IsSuccLimit β) (l : CofBelow β) (a : SuccessorData β (theta β) μ) :
    Nonempty (System h a) := by
  have n : Native2 Mem (SectionOfCode h) := FixedPoint.native h (universalTable_spec h)
  obtain ⟨P, np, sub, uq, dom⟩ := n.choose_outside h l
  obtain ⟨_, E, g, e⟩ := theta_spec h (names h)
  obtain ⟨m, b, reflects⟩ := g.reflection h
  let r : Fin 3 → Obj β :=
    ![point h a.previous.1, point h a.card.1, ⟨unpairGraph (theta β), unpairGraph_mem_S h a.card.1⟩]
  let c := Fin.append r b
  have enc (x : Obj β) : ∃ k, Cut (theta β) k ∧
      ∀ H : Set (Obj β), Hull H → OutsideClosed h H → (∀ i, c i ∈ H) →
        k ∈ H → x ∈ H := by
    obtain ⟨k, t⟩ := e.onto x
    refine ⟨k, e.domain _ _ t, ?_⟩
    intro H hd s hf hk
    have hb (i : Fin m) : b i ∈ H := by
      simpa only [c, Fin.append_right] using hf (Fin.natAdd 3 i)
    obtain ⟨y, hy, f⟩ := reflects H hd s hb k hk ⟨x, t⟩
    exact e.single _ _ _ f t ▸ hy
  have left (i : Fin 3) : c (Fin.castAdd m i) = r i := Fin.append_left _ _ _
  refine ⟨⟨P, ⟨np, uq⟩, ?_, 3 + m, c, ⟨_, left 0⟩, ⟨_, left 1⟩, ⟨_, left 2⟩, enc⟩⟩
  intro d q
  obtain ⟨y, hy⟩ := dom d q
  exact ⟨y, hy, sub _ _ hy⟩

namespace System

variable (s : System h a)

noncomputable def loadBound (h : IsSuccLimit β) (a : SuccessorData β σ μ) (y : Ordinal.{u}) :
    Obj β := point h ((min_le_right y σ).trans_lt a.card.1)

theorem load_iff (hy : y ≤ σ) (x : Obj β) : Mem x (loadBound h a y) ↔ Cut y x := by
  change x.val ∈ (min y σ).toZFSet ↔ _
  rw [min_eq_left hy]
  rfl

def atCut (y : Ordinal.{u}) : Set (Obj β) := {x | Reach s.pick s.params (loadBound h a y) x}

theorem load (hy : y ≤ σ) (x : Obj β) (hx : Cut y x) : x ∈ s.atCut y :=
  Reach.load _ ((load_iff hy x).mpr hx)

theorem constant (y : Ordinal.{u}) (i : Fin s.arity) : s.params i ∈ s.atCut y :=
  Reach.constant i

theorem previous_in (y : Ordinal.{u}) : point h a.previous.1 ∈ s.atCut y := by
  obtain ⟨i, e⟩ := s.previous
  exact e ▸ s.constant y i

theorem top_in (y : Ordinal.{u}) : point h a.card.1 ∈ s.atCut y := by
  obtain ⟨i, e⟩ := s.top
  exact e ▸ s.constant y i

theorem pairing_in (y : Ordinal.{u}) :
    (⟨unpairGraph σ, unpairGraph_mem_S h a.card.1⟩ : Obj β) ∈ s.atCut y := by
  obtain ⟨i, e⟩ := s.pairing
  exact e ▸ s.constant y i

theorem basis (y : Ordinal.{u}) : BasisClosed (s.atCut y) :=
  fun i _ _ x z => Reach.basis i x z

theorem step (y : Ordinal.{u}) (x z : Obj β) (hx : x ∈ s.atCut y) (p : s.pick x z) :
    z ∈ s.atCut y := Reach.select hx p

theorem outside (y : Ordinal.{u}) : OutsideClosed h (s.atCut y) := by
  intro d hd q
  obtain ⟨x, t, no⟩ := s.misses d q
  exact ⟨x, s.step _ _ _ hd t, no⟩

theorem hull (y : Ordinal.{u}) : Hull (s.atCut y) :=
  Hull.of_outside h ⟨_, s.top_in y⟩ (s.basis y) (s.outside y)

theorem sub_of_loads (hy : y ≤ σ) (seed : ∀ x, Cut y x → x ∈ s.atCut z) :
    s.atCut y ⊆ s.atCut z :=
  fun _ r => Reach.least (fun x t => seed x ((load_iff hy x).mp t)) (s.constant z)
    (s.basis z) (s.step z) r

theorem mono (e : y ≤ z) (hz : z ≤ σ) : s.atCut y ⊆ s.atCut z :=
  s.sub_of_loads (e.trans hz) (fun x t => s.load hz x (toZFSet_subset_toZFSet_iff.mpr e t))

theorem height_lt (l : CofBelow β) (hy : y < σ) : height (s.atCut y) < σ := by
  obtain ⟨m, b, reflect⟩ := s.unary.strict.reflection h
  let p := Fin.append s.params b
  obtain ⟨K, v, kd, yv, c⟩ := strict_hull_bound h l a hy p
  have cb (i : Fin m) : b i ∈ K := by
    simpa only [p, Fin.append_right] using c (Fin.natAdd s.arity i)
  have cp (i : Fin s.arity) : s.params i ∈ K := by
    simpa only [p, Fin.append_left] using c (Fin.castAdd m i)
  have step' : ∀ x z, x ∈ K → s.pick x z → z ∈ K := by
    intro x z hx hz
    obtain ⟨u, m, t⟩ := reflect K kd.hull kd.outside cb x hx ⟨z, hz⟩
    exact s.unary.single _ _ _ t hz ▸ m
  have base (x : Obj β) (hx : Mem x (loadBound h a y)) : x ∈ K :=
    ((kd.cut x).mp (toZFSet_subset_toZFSet_iff.mpr yv.le ((load_iff hy.le x).mp hx))).2
  have sub : s.atCut y ⊆ K := fun _ r => Reach.least base cp kd.hull.basis step' r
  exact ((s.hull y).height_mono kd.hull sub).trans_lt kd.height_lt

theorem bounded (l : CofBelow β) (hy : μ ≤ y) (hy' : y < σ) :
    ∃ b, BoundedHull h a (s.atCut y) b :=
  BoundedHull.mk_of_cut h a (s.hull _) (s.outside _) (s.height_lt l hy')
    (s.previous_in _) (fun x t => s.load hy'.le x (toZFSet_subset_toZFSet_iff.mpr hy t))
    (s.top_in _) (s.pairing_in _)

variable {s}

theorem finite_support (hy : IsSuccLimit y) (hy' : y < σ) {x : Obj β}
    (hx : x ∈ s.atCut y) : ∃ z < y, x ∈ s.atCut z := by
  change Reach _ _ _ x at hx
  induction hx with
  | load x hx =>
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (hy'.trans a.card.1).le x).mp
      ((load_iff hy'.le x).mp hx)
    exact ⟨_, hy.succ_lt hi, s.load ((hy.succ_lt hi).trans hy').le _
      ((cut_point h _).mpr (lt_succ _))⟩
  | constant i => exact ⟨0, hy.pos, s.constant _ i⟩
  | basis i _ _ ix iz =>
    obtain ⟨u, hu, hx⟩ := ix
    obtain ⟨v, hv, hz⟩ := iz
    have hm := max_lt hu hv
    exact ⟨_, hm, s.basis _ i _ _ (s.mono (le_max_left _ _) (hm.trans hy').le hx)
      (s.mono (le_max_right _ _) (hm.trans hy').le hz)⟩
  | select _ t ix =>
    obtain ⟨u, hu, hx⟩ := ix
    exact ⟨u, hu, s.step _ _ _ hx t⟩

end System

end
end OrdinalRecursion.Outer
