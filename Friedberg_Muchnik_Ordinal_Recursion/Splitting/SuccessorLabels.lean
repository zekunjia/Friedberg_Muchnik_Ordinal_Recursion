module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SuccessorLabelsLookup
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LabelsInner
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.OrderedLabelSpec

namespace OrdinalRecursion.Splitting.Report

@[expose] public section

open Ordinal Order High Outer

universe u

variable {β μ : Ordinal.{u}} {h : IsSuccLimit β}

namespace Blocks

variable (d : Blocks h μ) (u : Inner h μ)
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {B X N : Γ → Obj β}

noncomputable def key (b : Obj β) : Obj β := d.argument (fst b) (u.key (snd b))

def Predicts (i : Bool) (b x n : Obj β) : Prop :=
  (fst x = fst b ∧ u.Predicts i (snd b) (snd x) n) ∨
  (Mem (fst x) (fst b) ∧ d.Says i (fst b) (u.key (snd b)) x n)

theorem simple_key (b : Simple v B) : Simple v (fun w => d.key u (B w)) :=
  d.simple_argument (simple_fst b) (u.simple_key (simple_snd b))

theorem predicts_bounded (i : Bool) (b : Simple v B) (x : Simple v X) (n : Simple v N) :
    Bounded Mem v (fun w => d.Predicts u i (B w) (X w) (N w)) :=
  (((simple_fst x).eq (simple_fst b)).conj
     (u.bounded_predicts i (simple_snd b) (simple_snd x) n)).disj
    (((simple_fst x).mem (simple_fst b)).conj
      (d.says_bounded i (simple_fst b) (u.simple_key (simple_snd b)) x n))

theorem hit (c s : Bool) (j : Obj β) (cj : Cut (theta β) j)
    (V : Bool → Obj β → Obj β → Prop) (r : ∀ i, StrictGraph Mem (V i)) :
    ∃ b, d.Valid b ∧ u.Kind c (snd b) ∧ u.side (snd b) = boolObj h s ∧ d.key u b = j ∧
      ∀ x n, Mem x (d.pred b) → Cut (kappa β) n → ∀ i, d.Predicts u i b x n ↔ V i x n := by
  obtain ⟨y, m, Z, q, cy, ly, _, cm, list, cq, inj, prev⟩ := d.choose cj r
  let W (i : Bool) (x n : Obj β) := V i (Eval.pair y x) n
  have w (i : Bool) : StrictGraph Mem (W i) :=
    simple_apply (P := V i) (r i) (Eval.simple_pair (Term.param y).simple (Term.coord 0).simple)
      (Term.coord 1).simple
  obtain ⟨b, cb, kind, side, ek, now⟩ :=
    u.hit c s (d.inner.encode q m) (d.inner.small cq cm) W w
  refine ⟨Eval.pair y b, d.valid_pair.mpr ⟨cy, ly, cb⟩, ?_, ?_, ?_, ?_⟩
  · rwa [snd_pair]
  · rwa [snd_pair]
  · rw [key, fst_pair, snd_pair, ek, d.argument_eq cq cm inj]
  intro x n ex cn i
  obtain ⟨vx, e⟩ := d.earlier.mp ex
  obtain ⟨z, a, rfl, _, _, _⟩ := d.of_valid vx
  simp only [Before, fst_pair, snd_pair] at e
  simp only [Predicts, fst_pair, snd_pair, ek, d.says_iff cq cm list]
  rcases e with m | ⟨rfl, ma⟩
  · have ne : z ≠ y := by
      rintro rfl
      exact ZFSet.mem_irrefl _ m
    simp only [ne, false_and, false_or, and_iff_right m]
    exact prev _ _ vx (by rwa [fst_pair]) cn i
  · simp only [true_and, show ¬Mem z z from ZFSet.mem_irrefl _, false_and, or_false]
    exact now a n ma cn i

noncomputable def ordered : OrderedLabels h where
  Valid := d.Valid
  pred := d.pred
  Code := fun b => u.Kind true (snd b)
  Side := fun s b => u.Side s (snd b)
  key := d.key u
  Vote := d.Predicts u false
  Harm := d.Predicts u true
  valid_bounded := d.valid_bounded
  simple_pred := d.simple_pred
  code_bounded := fun {_ _ _} b => u.bounded_kind true (simple_snd b)
  side_bounded := fun s {_ _ _} b => u.bounded_side s (simple_snd b)
  simple_key := d.simple_key u
  vote_bounded := d.predicts_bounded u false
  harm_bounded := d.predicts_bounded u true
  compare := fun _ _ => d.compare
  earlier := fun _ _ _ p => (d.earlier.mp p).1
  trans := fun _ _ _ => d.trans
  least := d.least
  exclusive := fun b => u.exclusive (snd b)
  correct_code := by
    intro j c V v
    obtain ⟨b, cb, cd, _, e, q⟩ := d.hit u true false j c (fun _ => V) (fun _ => v)
    exact ⟨b, cb, cd, e, fun a n h k => q a n h k false⟩
  correct_diag := by
    intro s j c V R v r
    let p : Bool → Obj β → Obj β → Prop := fun i => if i then R else V
    have z : ∀ i, StrictGraph Mem (p i) := by
      rintro (_|_)
      · exact v
      · exact r
    obtain ⟨b, cb, cd, d, e, q⟩ := d.hit u false s j c p z
    exact ⟨b, cb, ⟨cd, d⟩, e, fun a n h k => ⟨q a n h k false, q a n h k true⟩⟩

end Blocks

theorem successor_labels (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (kt : kappa β < theta β) {μ : Ordinal.{u}} (u : SuccessorData β (theta β) μ)
    (k : kappa β < μ) : Nonempty (OrderedLabels h) := by
  obtain ⟨d⟩ := Blocks.exists_blocks h u k.le
  let l : Prediction.ScopeData β := ⟨proper_projectum h hc, kt⟩
  obtain ⟨F, t⟩ := Prediction.table_exists h l
  let p : Inner h μ := ⟨d.inner, k, u.smaller.le, .inl u.smaller, l, F, t⟩
  exact ⟨d.ordered p⟩

end
end OrdinalRecursion.Splitting.Report
