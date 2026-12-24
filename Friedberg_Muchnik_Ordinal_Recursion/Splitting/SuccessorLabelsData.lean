module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionLists
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Select
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LabelsCoding

namespace OrdinalRecursion.Splitting.Report

@[expose] public section

open Ordinal Order Pairing High Outer

universe u

variable {β μ : Ordinal.{u}} {h : IsSuccLimit β}

structure Blocks (h : IsSuccLimit β) (μ : Ordinal.{u}) where
  a : SuccessorData β (theta β) μ
  small : kappa β ≤ μ
  sys : Outer.System h a
  L : Obj β
  I : Obj β
  fam : Families (theta β) μ L I
  predict : ∀ P, StrictPredicate Mem P → sys.Predicts L P

namespace Blocks

variable (d : Blocks h μ) {x y z b m j n : Obj β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {X Y Z : Γ → Obj β}

theorem exists_blocks (h : IsSuccLimit β) (a : SuccessorData β (theta β) μ)
    (k : kappa β ≤ μ) : Nonempty (Blocks h μ) := by
  obtain ⟨s⟩ := complete_system h a
  obtain ⟨L, I, t, p⟩ := s.prediction_families
  exact ⟨⟨a, k, s, L, I, t, p⟩⟩

include d in
theorem outer : Alphabet h (theta β) := ⟨d.a.card, d.a.infinite.trans d.a.smaller.le⟩
include d in
theorem inner : Alphabet h μ := ⟨d.a.previous, d.a.infinite⟩

noncomputable def top : Obj β := point h d.a.card.1
noncomputable def width : Obj β := point h d.a.previous.1
noncomputable def box : Obj β := productObj d.top d.width

def Valid (x : Obj β) := Mem x d.box ∧ Mem d.width (fst x)

theorem valid_bounded (r : Simple v X) : Bounded Mem v (fun w => d.Valid (X w)) :=
  (r.mem (Term.param _).simple).conj ((Term.param _).simple.mem (simple_fst r))

theorem valid_pair : d.Valid (Eval.pair y b) ↔ Cut (theta β) y ∧ Mem d.width y ∧ Cut μ b := by
  unfold Valid box
  rw [fst_pair, productObj_iff]
  constructor
  · rintro ⟨⟨x, z, e, p, q⟩, t⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
    exact ⟨p, t, q⟩
  · exact fun t => ⟨⟨_, _, rfl, t.1, t.2.2⟩, t.2.1⟩

theorem of_valid (t : d.Valid x) :
    ∃ y b, x = Eval.pair y b ∧ Cut (theta β) y ∧ Mem d.width y ∧ Cut μ b := by
  obtain ⟨y, b, rfl, _, _⟩ := productObj_iff.mp t.1
  exact ⟨_, _, rfl, d.valid_pair.mp t⟩

def Before (x y : Obj β) :=
  Mem (fst x) (fst y) ∨ (fst x = fst y ∧ Mem (snd x) (snd y))

theorem before_bounded (x : Simple v X) (y : Simple v Y) :
    Bounded Mem v (fun w => Before (X w) (Y w)) :=
  ((simple_fst x).mem (simple_fst y)).disj
    (((simple_fst x).eq (simple_fst y)).conj ((simple_snd x).mem (simple_snd y)))

noncomputable def pred (y : Obj β) : Obj β :=
  Long.select h d.box fun x => Mem d.width (fst x) ∧ Before x y

theorem simple_pred (r : Simple v X) : Simple v (fun w => d.pred (X w)) :=
  Long.simple_select h (P := fun w x => Mem d.width (fst x) ∧ Before x (X w))
    (Term.param _).simple (((Term.param _).simple.mem (simple_fst Term.last.simple)).conj
      (before_bounded Term.last.simple r.lift))

theorem earlier : Mem x (d.pred y) ↔ d.Valid x ∧ Before x y := by
  have r := (@Term.coord (Obj β) 1 0).simple
  have t := ((Term.param d.width).simple.mem (simple_fst r)).conj
    (before_bounded r (Term.param y).simple)
  rw [pred, Long.mem_select h _ t, Valid, and_assoc]

theorem trans (v : d.Valid z) (q : Mem x (d.pred y)) (p : Mem y (d.pred z)) :
    Mem x (d.pred z) := by
  obtain ⟨s, r, rfl, c, _, e⟩ := d.of_valid v
  have rs := (ZFSet.isOrdinal_toZFSet _).mem c
  have m := (ZFSet.isOrdinal_toZFSet _).mem e
  obtain ⟨hx, u⟩ := d.earlier.mp q
  have t := (d.earlier.mp p).2
  simp only [Before, fst_pair, snd_pair] at t
  refine d.earlier.mpr ⟨hx, ?_⟩
  simp only [Before, fst_pair, snd_pair]
  rcases u with a|⟨a, b⟩ <;> rcases t with w|⟨w, k⟩
  · exact .inl (rs.isTransitive.mem_trans a w)
  · exact .inl (w ▸ a)
  · exact .inl (a.symm ▸ w)
  · exact .inr ⟨a.trans w, m.isTransitive.mem_trans b k⟩

theorem compare (p : d.Valid x) (q : d.Valid y) : Mem x (d.pred y) ∨ x = y ∨ Mem y (d.pred x) := by
  obtain ⟨i, m, rfl, ci, _, cm⟩ := d.of_valid p
  obtain ⟨j, n, rfl, cj, _, cn⟩ := d.of_valid q
  rw [earlier, earlier, and_iff_right p, and_iff_right q]
  simp only [Before, fst_pair, snd_pair]
  rcases Tame.compare ci cj with a|rfl|a
  · exact .inl (.inl a)
  · rcases Tame.compare cm cn with b|rfl|b
    · exact .inl (.inr ⟨rfl, b⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr ⟨rfl, b⟩))
  · exact .inr (.inr (.inl a))

theorem least (b : Obj β) (v : d.Valid b) (P : Obj β → Prop)
    (p : ∃ x, Mem x (d.pred b) ∧ P x) :
    ∃ x, Mem x (d.pred b) ∧ P x ∧ ∀ y, Mem y (d.pred x) → ¬ P y := by
  have wf := InvImage.wf (fun x : Obj β => (fst x).val) ZFSet.mem_wf
  obtain ⟨x, px, t⟩ := wf.has_min {x | Mem x (d.pred b) ∧ P x} p
  have wg := InvImage.wf (fun x : Obj β => (snd x).val) ZFSet.mem_wf
  obtain ⟨y, ⟨⟨m, py⟩, e⟩, u⟩ := wg.has_min
    {y | (Mem y (d.pred b) ∧ P y) ∧ fst y = fst x} ⟨x, px, rfl⟩
  refine ⟨y, m, py, ?_⟩
  intro z q pz
  have a := d.trans v q m
  rcases (d.earlier.mp q).2 with r|⟨r, k⟩
  · exact t z ⟨a, pz⟩ (show Mem (fst z) (fst x) from e ▸ r)
  · exact u z ⟨⟨a, pz⟩, r.trans e⟩ k

end Blocks

end
end OrdinalRecursion.Splitting.Report
