module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Spec
public import Friedberg_Muchnik_Ordinal_Recursion.Scale.Regularity

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet High Addresses OrderType

universe u
variable {β : Ordinal.{u}} {L : ObjRel4 β} {O : ObjRel4 β}
  {T : Ordinal.{u} → Ordinal.{u}}

theorem size_native (h : IsSuccLimit β) (l : CofBelow β) (s : RegularScale β T) :
    Native2 Mem (Size h l T) := by
  change Native2 Mem (fun r C => Size h l T r C)
  by_cases lt : projectumCof β < theta β
  · simp only [Size, lt, ↓reduceIte]
    exact s.native.native
  · simp only [Size, lt, ↓reduceIte]
    exact SigmaOne.matrix (.eq (.coord 1) (.param (point h (l.proper h))))

theorem size_exists (h : IsSuccLimit β) (l : CofBelow β) (s : RegularScale β T)
    {r : Obj β} (hr : Cut (projectumCof β) r) : ∃! C, Size h l T r C := by
  by_cases lt : projectumCof β < theta β
  · simp only [Size, lt, ↓reduceIte]
    exact s.native.totalOn h r hr
  · simp only [Size, lt, ↓reduceIte]
    exact ⟨_, rfl, fun _ e => e⟩

theorem size_cardinal (h : IsSuccLimit β) (l : CofBelow β) (s : RegularScale β T)
    {r C : Obj β} (e : Size h l T r C) :
    ∃ γ, ∃ mc : MCardinal β γ, γ ≤ projectum β ∧ ω ≤ γ ∧ C = point h mc.1 := by
  by_cases lt : projectumCof β < theta β
  · simp only [Size, lt, ↓reduceIte] at e
    obtain ⟨i, hi, _, eq⟩ := e
    exact ⟨_, s.cardinal i hi, (s.native.maps i hi).le,
      (le_max_right _ _).trans (s.lower i hi).le, Subtype.ext eq.symm⟩
  · simp only [Size, lt, ↓reduceIte] at e
    exact ⟨_, projectum_mCardinal h (l.proper h), le_rfl, (l.omega_lt h).le, e⟩

theorem live_not_large (h : IsSuccLimit β) (l : CofBelow β)
    (env : Single.Live h (projectum β) L) (s : RegularScale β T) :
    Native4 Mem (fun z i r W => ¬ Large h l L T z i r W) := by
  have q := @Term.coord (Obj β) 4
  have C := (Term.last (v := coords (α := Obj β) 4)).lift.lift
  have t := (Term.last (v := Bind (coords (α := Obj β) 4))).lift
  have size := (size_native h l s).apply (q 2).lift.lift.lift C
  have val := env.native.apply (q 0).lift.lift.lift (q 1).lift.lift.lift t .last
  have bad := (Simple.longEnough h l
    ((q 3).lift.lift.lift.simple.meet Term.last.simple) C.simple).neg
  exact (size.conj (val.conj (SigmaOne.matrix bad))).ex.ex.ex.congr
    (by intro w; simp only [Large, not_forall, exists_prop])

theorem Environment.not_large (h : IsSuccLimit β) (l : CofBelow β) (env : Environment h l L O)
    (s : RegularScale β T) :
    Native4 Mem (fun z i r W => ¬ Large h l L T z i r W) :=
  live_not_large h l env.live s

end

end OrdinalRecursion.Batch
