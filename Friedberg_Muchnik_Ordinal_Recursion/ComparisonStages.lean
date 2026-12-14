module

public import Friedberg_Muchnik_Ordinal_Recursion.NativeStages
public import Friedberg_Muchnik_Ordinal_Recursion.PairRegularTable

namespace OrdinalRecursion.Comparison

@[expose] public section

open Ordinal Order

universe u

variable {β : Ordinal.{u}} {E S : Obj β → Obj β → Prop}

def Trace (A : Obj β → Prop) (G δ Y : Obj β) : Prop :=
  ∀ k, Mem k Y ↔ Mem k δ ∧ ∃ x, RowAt G k x ∧ A x

structure Stages (E S : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem S
  domain : ∀ n G, S n G → Cut ω n
  total : TotalOn ω S
  increasing : ∀ n m G F, S n G → S m F → Mem n m → G.val ⊆ F.val
  exact_union : ∀ k x, E k x ↔ ∃ n G, S n G ∧ RowAt G k x

theorem Stages.sub (s : Stages E S) {n G} (g : S n G) (k x : Obj β)
    (r : RowAt G k x) : E k x :=
  (s.exact_union k x).mpr ⟨n, G, g, r⟩

theorem stages (h : IsSuccLimit β) (cof : c β = ω) (e : Native2 Mem E) :
    ∃ S, Stages E S := by
  let D := fun (_ z : Obj β) => ∃ k x, z = orderedObj k x ∧ E k x
  have d : Native2 Mem D := by
    have z := (@Term.coord (Obj β) 2 1).lift.lift
    have k := (Term.last (v := coords (α := Obj β) 2)).lift
    exact ((SigmaOne.matrix (z.simple.eq (k.simple_pair .last))).conj (e.apply k .last)).ex.ex
  obtain ⟨F, f⟩ := native_stages h d
  let a := (ops h).empty
  refine ⟨F a, f.native.apply (.param a) (.coord 0) (.coord 1), ?_, ?_, f.increasing a, ?_⟩
  · rw [← cof]
    exact f.domain a
  · rw [← cof]
    exact f.total a
  · intro k x
    unfold RowAt
    rw [← f.exact_union a]
    constructor
    · exact fun r => ⟨k, x, rfl, r⟩
    · rintro ⟨j, y, eq, r⟩
      rw [← Subtype.val_inj, orderedObj_val, orderedObj_val, ZFSet.pair_inj,
        Subtype.val_inj, Subtype.val_inj] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact r

end

end OrdinalRecursion.Comparison
