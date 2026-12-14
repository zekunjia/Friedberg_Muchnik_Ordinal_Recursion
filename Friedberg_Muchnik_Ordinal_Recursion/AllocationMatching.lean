module

public import Friedberg_Muchnik_Ordinal_Recursion.Allocation

namespace OrdinalRecursion.Allocation.Plan

@[expose] public section

universe u v w x

variable {α : Type u} {T : Type v} {Q : Type w} {P : Type x}
  [LinearOrder T] [LinearOrder P] [WellFoundedLT P] [WellFoundedLT T]
  (a : Plan α T Q P)

def edge (t : T) (p : P) (y : α) : Prop :=
  a.time p = t ∧ a.candidates (a.request p) (a.live t (a.hand p)) y ∧
    ∀ r, a.time r < t → a.hand r = a.hand p → r ≤ p → a.assignment r ≠ some y

def selected (t : T) (p : P) (y : α) : Prop := (a.run t).assign p = some y

def conflict (p : P) (y : α) (r : P) (z : α) : Prop :=
  r = p ∨ (z = y ∧ a.hand r = a.hand p)

def available (t : T) (p : P) (y : α) : Prop :=
  a.edge t p y ∧ ∀ r, r < p → a.hand r = a.hand p → ¬ a.selected t r y

theorem select_iff (t : T) (p : P) (y : α) :
    a.selected t p y ↔ a.selector.choose (a.available t p) = some y := by
  unfold selected
  rw [a.assign_eq]
  rfl

theorem selected_available {t : T} {p : P} {y : α} (h : a.selected t p y) :
    a.available t p y :=
  a.selector.spec ((a.select_iff _ _ _).mp h)

theorem edge_mem {t : T} {p : P} {y : α} (h : a.edge t p y) : a.D y :=
  ((a.live_iff _ _ _).mp h.2.1.2.1).1

variable {σ : Type*} [LinearOrder σ]

def Greedy (t : T) (rank : P → α → σ) (M : P → α → Prop) : Prop :=
  ∀ p y, M p y ↔ a.edge t p y ∧
    ∀ r z, rank r z < rank p y → a.conflict p y r z → ¬ M r z

theorem greedy_unique [WellFoundedLT σ] {t : T} {rank : P → α → σ}
    {M N : P → α → Prop} (hM : a.Greedy t rank M) (hN : a.Greedy t rank N) : M = N := by
  have eq (s : σ) : ∀ p y, rank p y = s → (M p y ↔ N p y) := by
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      intro p y he
      rw [hM p y, hN p y]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · exact fun h r z hr hc hz => h r z hr hc ((ih _ (hr.trans_eq he) r z rfl).mpr hz)
      · exact fun h r z hr hc hz => h r z hr hc ((ih _ (hr.trans_eq he) r z rfl).mp hz)
  exact funext fun p => funext fun y => propext (eq _ p y rfl)

theorem greedy_byRank {ρ : Type*} [LinearOrder ρ] [WellFoundedLT ρ]
    {key : α → ρ} (hs : a.selector = Selector.byRank key)
    (hk : Set.InjOn key {y | a.D y})
    (π : P → ρ → σ) (hpos : ∀ z, StrictMono fun p => π p z)
    (haddr : ∀ p, StrictMono (π p)) (t : T) :
    a.Greedy t (fun p y => π p (key y)) (a.selected t) := by
  intro p y
  constructor
  · intro hy
    have hav := a.selected_available hy
    refine ⟨hav.1, ?_⟩
    intro r z hr hc hz
    rcases hc with rfl | ⟨rfl, hi⟩
    · have he : z = y := Option.some.inj (hz.symm.trans hy)
      subst z
      exact lt_irrefl _ hr
    · exact hav.2 r ((hpos _).lt_iff_lt.mp hr) hi hz
  · rintro ⟨he, hn⟩
    have hav : a.available t p y := by
      refine ⟨he, fun r hr hi => ?_⟩
      exact hn r y (hpos _ hr) (Or.inr ⟨rfl, hi⟩)
    obtain ⟨z, hz⟩ := a.selector.some_of_exists (X := a.available t p) ⟨y, hav⟩
    have hy := (a.select_iff t p z).mpr hz
    have hd := a.edge_mem (a.selected_available hy).1
    rw [hs] at hz
    have hzy : key z ≤ key y := le_of_not_gt (Selector.byRank_min hz hav)
    have hyz : key y ≤ key z :=
      le_of_not_gt fun h => hn p z (haddr p h) (Or.inl rfl) hy
    exact hk hd (a.edge_mem he) (le_antisymm hzy hyz) ▸ hy

theorem greedy_eq_selected {ρ : Type*} [LinearOrder ρ] [WellFoundedLT ρ] [WellFoundedLT σ]
    {key : α → ρ} (hs : a.selector = Selector.byRank key)
    (hk : Set.InjOn key {y | a.D y})
    (π : P → ρ → σ) (hpos : ∀ z, StrictMono fun p => π p z)
    (haddr : ∀ p, StrictMono (π p)) {t : T} {M : P → α → Prop}
    (h : a.Greedy t (fun p y => π p (key y)) M) : M = a.selected t :=
  a.greedy_unique h (a.greedy_byRank hs hk π hpos haddr t)

end

end OrdinalRecursion.Allocation.Plan
