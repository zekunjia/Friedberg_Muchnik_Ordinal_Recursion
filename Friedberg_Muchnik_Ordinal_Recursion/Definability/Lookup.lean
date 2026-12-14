module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.InjectionTable

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal

universe u
variable {β : Ordinal.{u}} {D y : Obj β} {P : Obj β → Prop}

noncomputable def lookup (h : IsSuccLimit β) (D : Obj β) (P : Obj β → Prop) : Obj β := by
  classical
  exact if a : ∃! y, Mem y D ∧ P y then a.choose else (ops h).empty

theorem lookup_eq (h : IsSuccLimit β) (m : Mem y D) (a : P y)
    (u : ∀ z, Mem z D → P z → z = y) : lookup h D P = y := by
  have q : ∃! z, Mem z D ∧ P z := ⟨y, ⟨m, a⟩, fun z p => u z p.1 p.2⟩
  simp only [lookup, dite_eq_left q]
  exact u _ q.choose_spec.1.1 q.choose_spec.1.2

theorem lookup_forall (h : IsSuccLimit β) {Q : Obj β → Prop} :
    (∀ x, Mem x (lookup h D P) → Q x) ↔
    ∀ y, Mem y D → P y → (∀ z, Mem z D → P z → z = y) → ∀ x, Mem x y → Q x := by
  constructor
  · intro all y m p u
    rwa [lookup_eq h m p u] at all
  intro v
  unfold lookup
  split
  · next a =>
    exact v _ a.choose_spec.1.1 a.choose_spec.1.2 fun z mz p => a.choose_spec.2 z ⟨mz, p⟩
  · exact fun x m => ((ops h).empty_spec x m).elim

theorem Simple.lookup (h : IsSuccLimit β) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {d : Γ → Obj β} {p : Γ → Obj β → Prop} (hd : Simple v d)
    (hp : Bounded Mem (Bind v) (fun w => p w.1 w.2)) :
    Simple v (fun w => OrdinalRecursion.lookup h (d w) (p w)) := by
  intro Δ s f hf q hq
  have a := hd.subst hf
  have b := hp.subst (Subst.bind hf)
  have c := b.subst (f := fun w : (Δ × Obj β) × Obj β => (w.1.1, w.2))
    (s := Bind (Bind s)) (by
      intro t ht
      cases ht with
      | last => exact .last
      | prev ht => exact (Term.var ht).lift.lift)
  have e := hq.subst (f := fun w : (Δ × Obj β) × Obj β => (w.1.1, w.2))
    (s := Bind (Bind s)) (by
      intro t ht
      cases ht with
      | last => exact .last
      | prev ht => exact (Term.var ht).lift.lift)
  have j := Term.last (v := s)
  have uniq := a.lift.ball (c.implies (.eq .last j.lift))
  exact (a.ball (b.implies (uniq.implies (.ball j e)))).congr fun w =>
    (lookup_forall h (D := d (f w)) (P := p (f w)) (Q := fun x => q (w, x))).symm

end OrdinalRecursion
