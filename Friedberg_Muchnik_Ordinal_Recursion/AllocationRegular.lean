module

public import Friedberg_Muchnik_Ordinal_Recursion.AllocationSections
public import Mathlib.SetTheory.Cardinal.Regular

namespace OrdinalRecursion.Allocation.Plan

@[expose] public section

open Cardinal

universe u v w

variable {α P : Type u} {T : Type v} {Q : Type w}
  [LinearOrder T] [LinearOrder P] [WellFoundedLT P] [WellFoundedLT T]
  (a : Plan α T Q P) (b : Program.{u, v, w, u} α T Q)

theorem loss_lt {q : Q} {K : Type u} (hne : Nonempty K) (j : b.Slot q)
    (h : ∀ t, b.first q j t →
      ¬ Contains (fun y => (a.W q y ∧ b.U q j y) ∧ a.live t (a.side q) y) K) :
    #(Subtype (a.loss b q j)) < #K := by
  rw [← not_le, Cardinal.le_def]
  intro hf
  obtain ⟨k⟩ := hne
  obtain ⟨t, ht, _⟩ := (hf.some k).property.2.2
  apply h t ht
  refine Contains.mono (show Contains (a.loss b q j) K from hf) ?_
  rintro y ⟨hw, hu, s, hs, hl⟩
  exact ⟨⟨hw, hu⟩, b.first_unique hs ht ▸ hl⟩

theorem regular_response_nonempty {q : Q} {K : Type u}
    (h : a.implements b) (hg : b.genuine q)
    (hr : a.RankBound q K) (hp : Contains (a.pool q) K)
    (hreg : (#K).IsRegular) (hslots : #(b.Slot q) < #K)
    (hpos : #K ≤ #{p : P | a.request p = q})
    (hsmall : ∀ j t, b.first q j t →
      ¬ Contains (fun y => (a.W q y ∧ b.U q j y) ∧ a.live t (a.side q) y) K) :
    ∃ y, a.response b q y := by
  let lossSets (j : b.Slot q) : Set α := {y | a.loss b q j y}
  have hl : #(⋃ j, lossSets j) < #K :=
    (card_iUnion_lt_iff_forall_of_isRegular hreg hslots).mpr
      (fun j => a.loss_lt b (mk_ne_zero_iff.mp hreg.ne_zero) j (hsmall j))
  obtain ⟨_, hf⟩ := a.batch_injection q (a.rank_bound_excludes_fit hr hp)
  by_contra hn
  have hsub : {y | a.assigned q y} ⊆ ⋃ j, lossSets j := by
    intro y hy
    apply Set.mem_iUnion.mpr
    apply a.blocked_mem_loss b h hg hy
    by_contra hb
    exact hn ⟨y, hy, hb⟩
  exact hl.not_ge ((hpos.trans (mk_le_of_injective hf)).trans (mk_le_mk_of_subset hsub))

variable (χ : Q → Type u)

noncomputable def variableRun : Plan α T Q P :=
  ({a with sectionOf := fullSection a.W χ} : Plan α T Q P).realize b
    (failureTest a.W b (fun q X => Contains X (χ q)))

noncomputable def variableProgram : Program α T Q :=
  (a.variableRun b χ).evaluated b (failureTest a.W b (fun q X => Contains X (χ q)))

theorem variable_implements : (a.variableRun b χ).implements (a.variableProgram b χ) :=
  realize_implements ({a with sectionOf := fullSection a.W χ} : Plan α T Q P) b _

theorem variable_avoids {q : Q} {j : b.Slot q}
    (h : ¬ (a.variableRun b χ).Large (fun q X => Contains X (χ q)) q
      (fun y => a.W q y ∧ b.U q j y)) {y : α}
    (hy : (a.variableRun b χ).response (a.variableProgram b χ) q y) : ¬ b.U q j y :=
  (a.variableRun b χ).avoids_failure b (size := fun q X => Contains X (χ q)) h hy

theorem variable_response_iff {q : Q} (hg : b.genuine q)
    (hr : a.RankBound q (χ q)) (hreg : (#(χ q)).IsRegular)
    (hslots : #(b.Slot q) < #(χ q)) (hpos : #(χ q) ≤ #{p : P | a.request p = q}) :
    (∃ y, (a.variableRun b χ).response (a.variableProgram b χ) q y) ↔
      Contains ((a.variableRun b χ).atExposure q) (χ q) := by
  let r := a.variableRun b χ
  let c := a.variableProgram b χ
  constructor
  · rintro ⟨_, hy⟩
    exact (r.assigned_mem hy.1).2.2
  · intro hw
    exact r.regular_response_nonempty c (a.variable_implements b χ) hg hr
      (r.full_pool (χ := χ) rfl hw) hreg hslots hpos (fun _ _ hf => hf.1)

theorem variable_large {q : Q} (hg : b.genuine q)
    (hr : a.RankBound q (χ q)) (hreg : (#(χ q)).IsRegular)
    (hslots : #(b.Slot q) < #(χ q)) (hpos : #(χ q) ≤ #{p : P | a.request p = q})
    (hw : (a.variableRun b χ).Large (fun q X => Contains X (χ q)) q (a.W q)) :
    ∃ y, (a.variableRun b χ).response (a.variableProgram b χ) q y :=
  (a.variable_response_iff b χ hg hr hreg hslots hpos).mpr (hw (a.exposure q))

namespace TwoSides

def parity (n : ℕ) : Bool := decide (n % 2 = 1)

def index (i : Bool) (n : ℕ) : ℕ := 2 * n + if i then 1 else 0

theorem parity_index (i : Bool) (n : ℕ) : parity (index i n) = i := by
  cases i
  · change decide ((2 * n + 0) % 2 = 1) = false
    exact decide_eq_false (by omega)
  · change decide ((2 * n + 1) % 2 = 1) = true
    exact decide_eq_true (by omega)

theorem index_injective (i : Bool) : Function.Injective (index i) := by
  intro m n h
  unfold index at h
  omega

def requests (i : Bool) (n : ℕ) : Prop := 2 ≤ n ∧ parity n = i

noncomputable def plan : Plan ℕ ℕ Bool ℕ where
  below := fun _ => True
  D := fun n => 2 ≤ n
  one := 1
  oneBelow := trivial
  oneOutside := by decide
  within := fun _ _ => trivial
  layer := id
  request := parity
  side := id
  exposure := fun _ => 0
  W := requests
  sectionOf := fullSection requests (fun _ => ℕ)
  announced := fun _ _ _ _ => False
  selector := Selector.byRank id

def program : Program ℕ ℕ Bool where
  zero := 0
  genuine := fun _ => True
  Slot := fun _ => Unit
  U := fun i _ y => y = index i 1
  active := fun _ _ _ => False

noncomputable def runBoth : Plan ℕ ℕ Bool ℕ := plan.variableRun program (fun _ => ℕ)

noncomputable def activeProgram : Program ℕ ℕ Bool :=
  plan.variableProgram program (fun _ => ℕ)

theorem rank_bound (i : Bool) : plan.RankBound i ℕ := by
  rintro p _ ⟨f⟩
  let g (n : ℕ) : Fin (p + 1) := ⟨(f n).val, Nat.lt_succ_of_le (f n).property⟩
  have h : Function.Injective g :=
    fun _ _ he => f.injective (Subtype.ext (congrArg Fin.val he))
  exact Infinite.not_finite (Finite.of_injective g h)

theorem many_positions (i : Bool) : #ℕ ≤ #{p : ℕ | plan.request p = i} := by
  rw [Cardinal.le_def]
  refine ⟨⟨fun n => ⟨index i n, parity_index i n⟩, fun _ _ h => ?_⟩⟩
  exact index_injective i (congrArg (fun p : {p : ℕ // plan.request p = i} => p.val) h)

theorem large (i : Bool) :
    runBoth.Large (fun _ X => Contains X ℕ) i (requests i) := by
  apply runBoth.large_of_layers (χ := fun _ => ℕ)
  intro t
  let f := fun n => index i (t + n + 1)
  have h (n : ℕ) : (requests i (f n) ∧ runBoth.D (f n) ∧ t ≤ runBoth.layer (f n)) := by
    have ht : 2 ≤ f n ∧ t ≤ f n := by
      unfold f index
      omega
    exact ⟨⟨ht.1, parity_index _ _⟩, ht⟩
  refine ⟨⟨fun n => ⟨f n, h n⟩, fun m n he => ?_⟩⟩
  have he' : f m = f n := congrArg Subtype.val he
  have := index_injective i he'
  omega

theorem receives (i : Bool) : ∃ y, runBoth.response activeProgram i y :=
  plan.variable_large program (fun _ => ℕ) (q := i) trivial (rank_bound i)
    (by rw [mk_nat]; exact isRegular_aleph0)
    (by rw [mk_nat]; exact mk_lt_aleph0_iff.mpr (inferInstanceAs (Finite Unit)))
    (many_positions i) (large i)

theorem avoids (i : Bool) {y : ℕ} (hy : runBoth.response activeProgram i y) :
    y ≠ index i 1 := by
  apply plan.variable_avoids program (fun _ => ℕ) (q := i) (j := ()) _ hy
  intro h
  obtain ⟨f⟩ := h 0
  have h0 : (f 0).val = index i 1 := (f 0).property.1.2
  have h1 : (f 1).val = index i 1 := (f 1).property.1.2
  exact Nat.zero_ne_one (f.injective (Subtype.ext (h0.trans h1.symm)))

theorem restrained_mem (i : Bool) : runBoth.A i (index i 1) := by
  by_contra hn
  have he := runBoth.response_account activeProgram
    (plan.variable_implements program (fun _ => ℕ)) i (index i 1)
  rcases he.mp ⟨trivial, hn⟩ with h | ⟨q, _, hi, hy⟩
  · change index i 1 = 1 at h
    unfold index at h
    omega
  · change q = i at hi
    subst q
    exact avoids i hy rfl

theorem distinct_omissions (i : Bool) :
    ∃ y, runBoth.response activeProgram i y ∧ ¬ runBoth.A i y ∧ runBoth.A (!i) y := by
  obtain ⟨y, hy⟩ := receives i
  have hw : requests i y := (runBoth.response_mem activeProgram hy).1
  have he := runBoth.response_account activeProgram
    (plan.variable_implements program (fun _ => ℕ))
  refine ⟨y, hy, ((he i y).mpr (Or.inr ⟨i, trivial, rfl, hy⟩)).2, ?_⟩
  by_contra hn
  rcases (he (!i) y).mp ⟨trivial, hn⟩ with h | ⟨q, _, hi, hq⟩
  · change y = 1 at h
    exact (show ¬ 2 ≤ y by omega) hw.1
  · change q = (!i) at hi
    have hq' : requests q y := (runBoth.response_mem activeProgram hq).1
    have : i = (!i) := hw.2.symm.trans (hq'.2.trans hi)
    cases i <;> contradiction

end TwoSides

end

end OrdinalRecursion.Allocation.Plan
