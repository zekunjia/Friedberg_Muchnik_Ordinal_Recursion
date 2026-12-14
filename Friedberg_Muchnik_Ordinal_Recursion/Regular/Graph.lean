module

public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects
public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Variants

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal High

universe u
variable {β γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

def PackedGraph (γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) (r : Obj β) : Prop :=
  ∃ x y, r = Eval.pair x y ∧ Graph γ f x y

theorem packedGraph_pair (x y : Obj β) : PackedGraph γ f (Eval.pair x y) ↔ Graph γ f x y := by
  constructor
  · rintro ⟨a, b, e, g⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
    exact g
  · exact fun g => ⟨x, y, rfl, g⟩

theorem Native2.pack_pairs {P : Obj β → Obj β → Prop} (n : Native2 Mem P) :
    Native1 Mem (fun r => ∃ x y, r = Eval.pair x y ∧ P x y) := by
  have r := (@Term.coord (Obj β) 1 0).lift.lift
  have x := (Term.last (v := coords (α := Obj β) 1)).lift
  have e := r.simple.eq (Eval.simple_pair x.simple Term.last.simple)
  exact ((SigmaOne.matrix e).conj (n.apply x .last)).ex.ex

theorem Native1.at_pair {P : Obj β → Prop} (n : Native1 Mem P) :
    Native2 Mem (fun x y => P (Eval.pair x y)) := by
  have a := @Term.coord (Obj β) 2
  have p := Eval.simple_pair (a 0).lift.simple (a 1).lift.simple
  exact ((SigmaOne.matrix (Term.last.simple.eq p)).conj (n.apply .last)).ex.congr
    (fun _ => ⟨fun ⟨_, e, g⟩ => Eq.mp (congrArg P e) g, fun g => ⟨_, rfl, g⟩⟩)

theorem NativeMap.packed_graph (g : NativeMap β γ (projectum β) f) :
    Native1 (@Mem β) (PackedGraph γ f) := g.native.pack_pairs

theorem NativeMap.packed_complement (h : IsSuccLimit β)
    (g : NativeMap β γ (projectum β) f) :
    Native1 (@Mem β) (fun r => ¬ PackedGraph γ f r) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have r := (@Term.coord (Obj β) 1 0).simple
  have bad := (r.eq (Eval.simple_pair (simple_fst r) (simple_snd r))).neg
  apply ((SigmaOne.matrix bad).disj (g.full_complement h).pack_pairs).congr
  intro w
  constructor
  · rintro (malformed | ⟨x, y, e, neg⟩) a
    · obtain ⟨x, y, e, _⟩ := a
      exact malformed (by rw [e, fst_pair, snd_pair])
    · exact neg ((packedGraph_pair x y).mp (e ▸ a))
  · intro neg
    by_cases e : w 0 = Eval.pair (fst (w 0)) (snd (w 0))
    · exact .inr ⟨_, _, e, fun a => neg ⟨_, _, e, a⟩⟩
    · exact .inl e

def PackedRecRegular (β : Ordinal.{u}) : Prop :=
  ∀ γ < projectum β, ∀ f : Ordinal.{u} → Ordinal.{u}, (∀ i < γ, f i < projectum β) →
    Native1 (@Mem β) (PackedGraph γ f) → Native1 (@Mem β) (fun r => ¬ PackedGraph γ f r) →
    ∃ j < projectum β, ∀ i < γ, f i < j

theorem packedRecRegular_iff (h : IsSuccLimit β) : PackedRecRegular β ↔ RecRegular β := by
  constructor
  · intro reg γ lt f g _
    exact reg γ lt f g.maps g.packed_graph (g.packed_complement h)
  · intro reg γ lt f maps n c
    exact reg γ lt f ⟨lt.le.trans (projectum_le h), projectum_le h, maps,
      n.at_pair.congr (fun _ => packedGraph_pair _ _)⟩
      (c.at_pair.congr (fun _ => (packedGraph_pair _ _).not))

theorem packed_regular_iff (h : IsSuccLimit β) :
    PackedRecRegular β ↔ projectumCof β = projectum β :=
  (packedRecRegular_iff h).trans (recRegular_iff h)

end
end OrdinalRecursion
