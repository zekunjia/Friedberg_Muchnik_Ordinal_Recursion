module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmega.Sequence
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Carrier
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeTrace

namespace OrdinalRecursion.AlephOmega

@[expose] public section

open Ordinal Order ZFSet

universe u

variable {β γ ρ μ δ : Ordinal.{u}} {X : ZFSet.{u}}

theorem LCardinal.reflect (r : LCardinal ρ) (l : IsSuccLimit μ) (lt : μ < ρ)
    (mem : X ∈ S γ) (sub : X ⊆ S μ) : X ∈ S ρ := by
  let B := max γ ρ + ω
  have h : IsSuccLimit B := isSuccLimit_add _ isSuccLimit_omega0
  have a : γ ≤ B := (le_max_left _ _).trans (lt_add_of_pos_right _ omega0_pos).le
  have b : ρ < B := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ omega0_pos)
  exact reflect_subset_of_le_projectum h (uniformization h) (r _ h b) (r.le_projectum h b.le)
    l lt (S_mono a mem) sub

theorem reflect_map (lt : μ < alpha) (d : δ < μ)
    {f : Ordinal.{u} → Ordinal.{u}} (m : InternalMap γ μ δ f) :
    InternalMap alpha μ δ f := by
  obtain ⟨n, hn⟩ := below_iff.mp lt
  have l := (seq_card n).limit (seq_ge n)
  obtain ⟨G, g⟩ := m.graph
  have mem : G.val ∈ S alpha := by
    apply alpha_card.reflect l (seq_below n) G.property
    intro z hz
    obtain ⟨i, hi, rfl⟩ := (g z).mp hz
    exact pair_mem_S ((toZFSet_mem_S l).mpr (hi.trans hn))
      ((toZFSet_mem_S l).mpr ((m.maps _ hi).trans (d.trans hn)))
  exact ⟨lt, d.trans lt, m.maps, ⟨G.val, mem⟩, g⟩

theorem lcard_iff (lt : μ < alpha) : LCardinal μ ↔ MCardinal alpha μ := by
  refine ⟨fun r => r _ alpha_limit lt, ?_⟩
  intro c _ _ b
  refine ⟨b, ?_⟩
  rintro δ d ⟨f, m, i⟩
  exact c.2 δ d ⟨f, reflect_map lt d m, i⟩

noncomputable def space (h : IsSuccLimit β) (b : alpha < β) : Obj β :=
  ⟨S alpha, by rw [← C_eq_S alpha_limit]; exact (C_mem_S h).mpr b⟩

def InfiniteCard (h : IsSuccLimit β) (b : alpha < β) (x : Obj β) : Prop :=
  Cut alpha x ∧ ¬ Cut ω x ∧
    ∀ y, Mem y x → ∀ G, Mem G (space h b) → ¬ InjectionTable x y G

theorem bounded_card (h : IsSuccLimit β) (b : alpha < β)
    {Γ : Type (u + 1)} {s : Scope Γ (Obj β)} {x : Γ → Obj β}
    (hx : Term s x) : Bounded Mem s (fun w => InfiniteCard h b (x w)) := by
  have y := Term.last (v := s)
  exact (Bounded.cut h b.le hx).conj ((Bounded.cut h (omega0_le_of_isSuccLimit h) hx).neg.conj
    (.ball hx (.ball (.param (space h b)) (Bounded.injectionTable hx.lift.lift y.lift .last).neg)))

theorem card_point (h : IsSuccLimit β) (b : alpha < β) (lt : μ < alpha) :
    InfiniteCard h b (point h (lt.trans b)) ↔ ∃ n, μ = sequence n := by
  rw [seq_iff, lcard_iff lt]
  constructor
  · rintro ⟨_, w, no⟩
    refine ⟨le_of_not_gt ((cut_point h _).not.mp w), lt, lt, ?_⟩
    rintro δ d ⟨f, m, i⟩
    obtain ⟨G, g⟩ := m.graph
    let F : Obj β := ⟨G.val, S_mono b.le G.property⟩
    have p : InternalMap β μ δ f := ⟨lt.trans b, d.trans (lt.trans b), m.maps, F, g⟩
    exact no _ ((point_mem h _ _).mpr d) F G.property (InjectionTable.of_graph h p i g)
  · rintro ⟨w, _, c⟩
    refine ⟨(cut_point h _).mpr lt, (cut_point h _).not.mpr w.not_gt, ?_⟩
    intro y my G _ p
    obtain ⟨δ, d, rfl⟩ := (cut_iff h (lt.trans b).le y).mp my
    exact ((lcard_iff lt).mpr c β h (lt.trans b)).2 δ d
      (p.target h (lt.trans b) (d.trans (lt.trans b)))

theorem card_iff (h : IsSuccLimit β) (b : alpha < β) {x : Obj β} :
    InfiniteCard h b x ↔ ∃ n, (sequence n).toZFSet = x.val := by
  constructor
  · intro p
    obtain ⟨μ, lt, rfl⟩ := (cut_iff h b.le x).mp p.1
    obtain ⟨n, rfl⟩ := (card_point h b lt).mp p
    exact ⟨n, rfl⟩
  · rintro ⟨n, e⟩
    rw [show x = point h ((seq_below n).trans b) from Subtype.ext e.symm]
    exact (card_point h b (seq_below n)).mpr ⟨n, rfl⟩

end
end OrdinalRecursion.AlephOmega
