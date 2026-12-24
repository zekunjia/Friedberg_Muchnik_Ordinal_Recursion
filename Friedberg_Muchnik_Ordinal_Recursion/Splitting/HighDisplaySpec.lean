module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Select
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval

universe u
variable {β : Ordinal.{u}}

namespace HighDisplay

noncomputable def parts (A : Obj β) : Obj β :=
  ⟨A.val.sUnion.sUnion, (S_rudClosed β).sUnion ((S_rudClosed β).sUnion A.property)⟩

theorem components {A i x : Obj β} (r : RowAt A i x) :
    Mem i (parts A) ∧ Mem x (parts A) :=
  RudExpr.pair_components r

noncomputable def dom (h : IsSuccLimit β) (A : Obj β) :=
  Long.select h (parts A) (fun i => ∃ x, Mem x (parts A) ∧ RowAt A i x)

noncomputable def ran (h : IsSuccLimit β) (A : Obj β) :=
  Long.select h (parts A) (fun x => ∃ i, Mem i (parts A) ∧ RowAt A i x)

theorem mem_dom (h : IsSuccLimit β) {A i : Obj β} :
    Mem i (dom h A) ↔ ∃ x, RowAt A i x := by
  have p := @Term.coord (Obj β) 1 0
  rw [dom, Long.mem_select h _ ((Term.param (parts A)).simple.bex
    (.rowAt (.param A) p.lift .last))]
  exact ⟨fun ⟨_, x, _, r⟩ => ⟨x, r⟩, fun ⟨x, r⟩ =>
    ⟨(components r).1, x, (components r).2, r⟩⟩

theorem mem_ran (h : IsSuccLimit β) {A x : Obj β} :
    Mem x (ran h A) ↔ ∃ i, RowAt A i x := by
  have p := @Term.coord (Obj β) 1 0
  rw [ran, Long.mem_select h _ ((Term.param (parts A)).simple.bex
    (.rowAt (.param A) .last p.lift))]
  exact ⟨fun ⟨_, i, _, r⟩ => ⟨i, r⟩, fun ⟨i, r⟩ =>
    ⟨(components r).2, i, (components r).1, r⟩⟩

end HighDisplay

structure HighDisplay (h : IsSuccLimit β) where
  f : Ordinal.{u} → Ordinal.{u}
  bounds : StrictMap β (kappa β) (projectum β) f
  mono : MonotoneOn f (Set.Iio (kappa β))
  cofinal : ∀ j < projectum β, ∃ i < kappa β, j ≤ f i
  J : Obj β → Obj β → Prop
  strict : StrictGraph Mem J
  list : ListsLevel (theta β) J
  stages : Obj β → Obj β → Prop
  whole : StrictGraph Mem stages
  total : TotalOn (kappa β) stages
  index : ∀ n A, stages n A → Cut (kappa β) n
  rows : ∀ n A z, stages n A → Mem z A → ∃ i x, z = pair i x
  sound : ∀ n A i x, stages n A → RowAt A i x → J i x
  bounded : ∀ n b A i x, Graph (kappa β) f n b → stages n A → RowAt A i x → Mem i b
  increasing : ∀ n m A B, stages n A → stages m B → Mem n m → Included A B
  cover : ∀ i x, J i x → ∃ n A, stages n A ∧ RowAt A i x
  small : ∀ n A, stages n A → Small A
  small_dom : ∀ n A, stages n A → Small (HighDisplay.dom h A)
  small_ran : ∀ n A, stages n A → Small (HighDisplay.ran h A)
  stable : ∀ δ < kappa β, δ < theta β → ∃ b < kappa β, ∀ n A, stages n A → ¬ Cut b n →
    ∀ i x, Cut δ i → J i x → RowAt A i x

end OrdinalRecursion.Splitting
