module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Choice
public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.TraceTransfer

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β μ ρ : Ordinal.{u}}

theorem uniformization (h : IsSuccLimit β) : Uniformization β := by
  intro R n
  obtain ⟨F, f, sub, unique, dom⟩ := n.uniformize h
  refine ⟨F, f, sub, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := dom x hx
  exact ⟨y, hy, fun z hz => unique x z y hz hy⟩

theorem CofBelow.proper (h : IsSuccLimit β) (l : CofBelow β) : projectum β < β :=
  l.proper_of_uniformization h (uniformization h)

theorem CofBelow.ordinal_trace (h : IsSuccLimit β) (l : CofBelow β) : OrdinalTrace β :=
  ordinal_trace_of_uniformization h l (uniformization h)

theorem native_trace (h : IsSuccLimit β) (l : CofBelow β) (hm : μ < projectum β)
    {P : Obj β → Prop} (n : Native1 Mem P) : Internal (fun x => Cut μ x ∧ P x) :=
  l.ordinal_trace h hm n

theorem CofBelow.unbounded_cardinals (h : IsSuccLimit β) (l : CofBelow β)
    (hm : μ < projectum β) :
    ∃ ρ < projectum β, μ < ρ ∧ ω ≤ ρ ∧ MCardinal β ρ :=
  l.cardinal_above h (uniformization h) hm

theorem CofBelow.regular_successor (h : IsSuccLimit β) (l : CofBelow β)
    (hr : ρ < projectum β) (hc : MCardinal β ρ)
    (hm : μ < ρ) (hw : ω ≤ μ) (mc : MCardinal β μ)
    (greatest : ∀ κ < ρ, ω ≤ κ → MCardinal β κ → κ ≤ μ) :
    NativeRegular β ρ :=
  NativeRegular.successor h (uniformization h) (l.ordinal_trace h)
    hr hc hm hw mc greatest

end OrdinalRecursion
