module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ThresholdCardinals
public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Club
public import Friedberg_Muchnik_Ordinal_Recursion.Marked.Prediction
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionHull

namespace OrdinalRecursion.Outer

@[expose] public section

open Order Ordinal ZFSet Hull StrictHull Pairing

universe u

variable {β μ σ : Ordinal.{u}} {h : IsSuccLimit β} {a : SuccessorData β σ μ}
  {y z δ : Ordinal.{u}} {n : ℕ} {P : Obj β → Obj β → Prop}

theorem complete_system (h : IsSuccLimit β) (a : SuccessorData β (theta β) μ) :
    Nonempty (System h a) := by
  have n : Native2 Mem (SectionOfCode h) := FixedPoint.native h (universalTable_spec h)
  obtain ⟨P, np, sub, uq, dom⟩ := Splitting.PartialBound.choose_outside h n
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

theorem height_small (hy : y < σ) : height (s.atCut y) < σ := by
  obtain ⟨m, b, reflect⟩ := s.unary.strict.reflection h
  let p := Fin.append s.params b
  obtain ⟨K, v, kd, yv, c⟩ := Splitting.Prediction.strict_hull_bound h a hy p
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

theorem bounded_at (hy : μ ≤ y) (hy' : y < σ) :
    ∃ b, BoundedHull h a (s.atCut y) b :=
  BoundedHull.mk_of_cut h a (s.hull _) (s.outside _) (s.height_small hy')
    (s.previous_in _) (fun x t => s.load hy'.le x (toZFSet_subset_toZFSet_iff.mpr hy t))
    (s.top_in _) (s.pairing_in _)

theorem next_point (hy : μ < y) (hy' : y < σ) :
    ∃ z, s.Good z ∧ y ≤ z := by
  obtain ⟨z, b⟩ := s.bounded_at hy.le hy'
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

theorem closed_unbounded : OrdinalClub σ s.Good := by
  refine ⟨fun _ t => t.2.1, ?_, ?_⟩
  · intro δ hδ
    have t := max_lt hδ a.smaller
    have v := a.limit h
    obtain ⟨z, hz, yz⟩ := s.next_point ((le_max_right _ _).trans_lt (lt_succ _)) (v.succ_lt t)
    exact ⟨z, hz, ((le_max_left _ _).trans_lt (lt_succ _)).trans_le yz⟩
  · intro y hy v cof
    obtain ⟨z, hz, e, _⟩ := cof 0 v.pos
    refine ⟨e.1.trans hz, hy, ?_⟩
    intro x hx t
    obtain ⟨u, hu, xu⟩ := finite_support v hy hx
    obtain ⟨w, hw, q, uw⟩ := cof u hu
    exact toZFSet_subset_toZFSet_iff.mpr hw.le
      (q.2.2 x (s.mono uw.le (hw.trans hy).le xu) t)

theorem hull_at_good (g : s.Good y) : BoundedHull h a (s.atCut y) y := by
  obtain ⟨z, b⟩ := s.bounded_at g.1.le g.2.1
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

include s in
theorem range_below (hd : δ < σ) (p : StrictGraph Mem P)
    (single : ∀ x y z, P x y → P x z → y = z) :
    ∃ y < σ, ∀ x z, Cut δ x → Cut σ z → P x z → Cut y z := by
  obtain ⟨i, hi, f⟩ := s.eventually_closed p single
  obtain ⟨y, g, t⟩ := (s.closed_unbounded).unbounded _ (max_lt hi hd)
  refine ⟨y, g.2.1, ?_⟩
  intro x z hx hz e
  have m := s.load g.2.1.le x (toZFSet_subset_toZFSet_iff.mpr
    ((le_max_right _ _).trans t.le) hx)
  exact g.2.2 z (f y g.2.1 ((le_max_left _ _).trans_lt t) x z m e) hz

end System

end
end OrdinalRecursion.Outer

namespace OrdinalRecursion.Splitting.Prediction

@[expose] public section

open Ordinal Order Pairing Marked

universe u

variable {β μ α : Ordinal.{u}}

theorem theta_lt (h : IsSuccLimit β) (kt : kappa β < theta β)
    (a : SuccessorData β (theta β) μ) : theta β < projectum β := by
  refine (theta_le h (names h)).lt_of_ne ?_
  intro e
  obtain ⟨s⟩ := Outer.complete_system h a
  obtain ⟨f, u, g⟩ := strict_cofinal_map h
  obtain ⟨y, t, b⟩ := s.range_below kt u.strict (fun _ _ _ p q => Graph.right_unique p q)
  obtain ⟨j, jk, r⟩ := g y (t.trans_eq e)
  have w := b (point h (jk.trans_le u.dom)) (point h ((u.maps j jk).trans_le u.cod))
    ((cut_point h _).mpr jk) ((cut_point h _).mpr ((u.maps j jk).trans_eq e.symm)) ⟨_, jk, rfl, rfl⟩
  exact r.not_gt ((cut_point h _).mp w)

structure ScopeData (β : Ordinal.{u}) : Prop where
  hp : projectum β < β
  lt : kappa β < theta β

namespace ScopeData

variable (l : ScopeData β)

theorem bound (h : IsSuccLimit β) (l : ScopeData β) : theta β < β :=
  (theta_le h (names h)).trans_lt l.hp

theorem omega_theta (h : IsSuccLimit β) (l : ScopeData β) : ω < theta β :=
  (omega0_le_of_isSuccLimit (kappa_limit h)).trans_lt l.lt

theorem omega (h : IsSuccLimit β) (l : ScopeData β) : ω < projectum β :=
  (l.omega_theta h).trans_le (theta_le h (names h))

theorem above (h : IsSuccLimit β) (l : ScopeData β) (ha : α < theta β) :
    ∃ ρ < projectum β, α < ρ ∧ ω < ρ ∧ MCardinal β ρ := by
  have c := theta_card h ((theta_le h (names h)).trans_lt l.hp)
  have o := l.omega_theta h
  rcases (theta_le h (names h)).eq_or_lt with e | lt
  · rcases successor_or_limit h c o le_rfl with ⟨_, a⟩ | mc
    · exact ((theta_lt h l.lt a).ne e).elim
    obtain ⟨ρ, hr, t, k⟩ := mc _ (max_lt ha o)
    exact ⟨ρ, hr.trans_eq e, (le_max_left _ _).trans_lt t, (le_max_right _ _).trans_lt t, k⟩
  · exact ⟨_, lt, ha, o, c⟩

end ScopeData

end
end OrdinalRecursion.Splitting.Prediction
