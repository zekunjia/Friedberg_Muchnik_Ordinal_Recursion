module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Restriction

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal Restriction

universe u
variable {β δ γ : Ordinal.{u}} {E : Obj β → Obj β → Prop}

theorem exactGraph_unique {D G F : Obj β} (g : ExactGraph E D G)
    (f : ExactGraph E D F) : G = F :=
  obj_ext fun z => (g z).trans (f z).symm

theorem proper_restriction (h : IsSuccLimit β) (dlt : δ < sigmaOneCof β) (n : Native2 Mem E)
    (D : Obj β) (e : D.val = δ.toZFSet) (f : FunctionalOn E D) :
    ∃! G, ExactGraph E D G := by
  obtain ⟨p, b, spec⟩ := n.matrix3 h
  have cut (x : Obj β) : Mem x D ↔ Cut δ x := by unfold Mem Cut; rw [e]
  obtain ⟨B, rows⟩ := proper_collection h dlt b (fun x hx => by
    obtain ⟨y, u, _⟩ := f x ((cut x).2 hx)
    exact ⟨y, (spec x y).1 u⟩)
  let box : Obj β := ⟨ZFSet.prod D.val B.val, (S_rudClosed _).prod D.property B.property⟩
  obtain ⟨G, g⟩ := Bounded.separate (p := Bit p B D)
    (bit_bounded b (.param B) (.param D) (.coord 0)) box
  have ok : ExactGraph E D G := by
    refine (cert_iff h dlt D e f b spec G).2 ⟨B, fun z hz => ((g z).1 hz).2, ?_⟩
    intro x hx
    obtain ⟨y, hy, w, hw, m⟩ := rows x ((cut x).1 hx)
    exact ⟨y, hy, w, hw, m, (g _).2 ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩,
      x, hx, y, hy, w, hw, m, rfl⟩⟩
  exact ⟨G, ok, fun _ eg => exactGraph_unique eg ok⟩

def Allowed (γ : Ordinal.{u}) (D : Obj β) : Prop :=
  Cut (sigmaOneCof β) D ∧ ∀ x, Mem x D → Cut γ x

def Restricted (γ : Ordinal.{u}) (E : Obj β → Obj β → Prop) (D G : Obj β) : Prop :=
  Allowed γ D ∧ ExactGraph E D G

theorem restriction_native (h : IsSuccLimit β) (b : γ ≤ β) (n : Native2 Mem E)
    (f : ∀ x, Cut γ x → ∃! y, E x y) : Native2 Mem (Restricted γ E) := by
  obtain ⟨p, bp, spec⟩ := n.matrix3 h
  have D := @Term.coord (Obj β) 2 0
  have G := @Term.coord (Obj β) 2 1
  have ad := (Bounded.cut h (sigmaOneCof_le h) D).conj (Bounded.ball D (Bounded.cut h b .last))
  have cert := (SigmaOne.matrix (cert_bounded bp Term.last D.lift G.lift)).ex
  refine ((SigmaOne.matrix ad).conj cert).congr ?_
  intro w
  refine and_congr_right fun a => ?_
  obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.1 a.1
  exact (cert_iff h hi (w 0) e.symm (fun x hx => f _ (a.2 x hx)) bp spec (w 1)).symm

theorem restriction_total (h : IsSuccLimit β) (n : Native2 Mem E)
    (f : ∀ x, Cut γ x → ∃! y, E x y) {D : Obj β} (a : Allowed γ D) :
    ∃! G, Restricted γ E D G := by
  obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.1 a.1
  obtain ⟨G, g, u⟩ := proper_restriction h hi n D e.symm (fun x hx => f _ (a.2 x hx))
  exact ⟨G, ⟨a, g⟩, fun F hf => u F hf.2⟩

end OrdinalRecursion
