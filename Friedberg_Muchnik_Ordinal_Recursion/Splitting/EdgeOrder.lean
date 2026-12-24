module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.EdgeCodes

namespace OrdinalRecursion.Splitting.Report.Edge

@[expose] public section

open Ordinal Order Pairing High Outer

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β}
  (d : Blocks h (kappa β)) {x y z b m j n r : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X Y Z : Γ → Obj β}

def Before (x y : Obj β) :=
  Mem (fst x) (fst y) ∨ (fst x = fst y ∧ (Code d y → Code d x) ∧
    ((Code d x → Code d y) → Mem (snd x) (snd y)))

theorem before_bounded (x : Simple v X) (y : Simple v Y) :
    Bounded Mem v (fun w => Before d (X w) (Y w)) :=
  ((simple_fst x).mem (simple_fst y)).disj (((simple_fst x).eq (simple_fst y)).conj
    (((bounded_code d y).implies (bounded_code d x)).conj
      (((bounded_code d x).implies (bounded_code d y)).implies ((simple_snd x).mem (simple_snd y)))))

noncomputable def pred (y : Obj β) : Obj β :=
  Long.select h d.box fun x => Mem d.width (fst x) ∧ Before d x y

theorem simple_pred (r : Simple v X) : Simple v (fun w => pred d (X w)) :=
  Long.simple_select h (P := fun w x => Mem d.width (fst x) ∧ Before d x (X w))
    (Term.param _).simple (((Term.param _).simple.mem (simple_fst Term.last.simple)).conj
      (before_bounded d Term.last.simple r.lift))

theorem earlier : Mem x (pred d y) ↔ d.Valid x ∧ Before d x y := by
  have r := (@Term.coord (Obj β) 1 0).simple
  have t := ((Term.param d.width).simple.mem (simple_fst r)).conj
    (before_bounded d r (Term.param y).simple)
  rw [pred, Long.mem_select h _ t, Blocks.Valid, and_assoc]

theorem different (m : Mem x (pred d y)) : x ≠ y := by
  rintro rfl
  rcases ((earlier d).mp m).2 with p|⟨_, _, q⟩
  · exact ZFSet.mem_irrefl _ p
  · exact ZFSet.mem_irrefl _ (q id)

theorem coordinates (q : d.Valid z) :
    Cut (theta β) (fst z) ∧ Cut (kappa β) (snd z) ∧ z = Eval.pair (fst z) (snd z) := by
  obtain ⟨a, b, rfl, p, _, m⟩ := d.of_valid q
  rw [fst_pair, snd_pair]
  exact ⟨p, m, rfl⟩

theorem trans (v : d.Valid z) (q : Mem x (pred d y)) (p : Mem y (pred d z)) :
    Mem x (pred d z) := by
  obtain ⟨cx, cy, _⟩ := coordinates d v
  obtain ⟨hx, u⟩ := (earlier d).mp q
  have t := ((earlier d).mp p).2
  refine (earlier d).mpr ⟨hx, ?_⟩
  rcases u with a|⟨a, b, g⟩ <;> rcases t with w|⟨w, k, r⟩
  · exact .inl (((ZFSet.isOrdinal_toZFSet _).mem cx).isTransitive.mem_trans a w)
  · exact .inl (w ▸ a)
  · exact .inl (a.symm ▸ w)
  · refine .inr ⟨a.trans w, b ∘ k, ?_⟩
    intro e
    exact ((ZFSet.isOrdinal_toZFSet _).mem cy).isTransitive.mem_trans
      (g (k ∘ e)) (r (e ∘ b))

theorem compare (p : d.Valid x) (q : d.Valid y) : Mem x (pred d y) ∨ x = y ∨ Mem y (pred d x) := by
  obtain ⟨ci, cm, e⟩ := coordinates d p
  obtain ⟨cj, cn, f⟩ := coordinates d q
  rw [earlier, earlier, and_iff_right p, and_iff_right q]
  rcases Tame.compare ci cj with a|a|a
  · exact .inl (.inl a)
  · by_cases u : Code d y → Code d x
    · by_cases v : Code d x → Code d y
      · rcases Tame.compare cm cn with b|b|b
        · exact .inl (.inr ⟨a, u, fun _ => b⟩)
        · exact .inr (.inl (e.trans ((congrArg₂ Eval.pair a b).trans f.symm)))
        · exact .inr (.inr (.inr ⟨a.symm, v, fun _ => b⟩))
      · exact .inl (.inr ⟨a, u, fun t => (v t).elim⟩)
    · exact .inr (.inr (.inr ⟨a.symm, fun _ => (not_imp.mp u).1, fun t => (u t).elim⟩))
  · exact .inr (.inr (.inl a))

theorem least (b : Obj β) (v : d.Valid b) (P : Obj β → Prop)
    (p : ∃ x, Mem x (pred d b) ∧ P x) :
    ∃ x, Mem x (pred d b) ∧ P x ∧ ∀ y, Mem y (pred d x) → ¬ P y := by
  have wf := InvImage.wf (fun x : Obj β => (fst x).val) ZFSet.mem_wf
  obtain ⟨x, px, t⟩ := wf.has_min {x | Mem x (pred d b) ∧ P x} p
  let S (a : Obj β) := (Mem a (pred d b) ∧ P a) ∧ fst a = fst x
  let Q := ∃ a, S a ∧ Code d a
  have e : ∃ z, S z ∧ (Q → Code d z) := by
    by_cases c : Q
    · obtain ⟨a, u, r⟩ := c
      exact ⟨a, u, fun _ => r⟩
    · exact ⟨x, ⟨px, rfl⟩, fun q => (c q).elim⟩
  have wg := InvImage.wf (fun x : Obj β => (snd x).val) ZFSet.mem_wf
  obtain ⟨y, ⟨⟨⟨m, py⟩, fy⟩, gy⟩, u⟩ := wg.has_min {y | S y ∧ (Q → Code d y)} e
  refine ⟨y, m, py, ?_⟩
  intro z q pz
  have a := trans d v q m
  rcases ((earlier d).mp q).2 with r|⟨r, k, g⟩
  · exact t z ⟨a, pz⟩ (show Mem (fst z) (fst x) from fy ▸ r)
  · have sz : S z := ⟨⟨a, pz⟩, r.trans fy⟩
    exact u z ⟨sz, k ∘ gy⟩ (g fun e => gy ⟨z, sz, e⟩)

end
end OrdinalRecursion.Splitting.Report.Edge
