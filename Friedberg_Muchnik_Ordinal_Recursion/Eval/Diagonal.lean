module

public import Friedberg_Muchnik_Ordinal_Recursion.Eval.FixedPoint
public import Friedberg_Muchnik_Ordinal_Recursion.Eval.Universal
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Threshold
public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Reductions

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)

def SectionOfCode : Obj β → Obj β → Prop :=
  FixedPoint.SectionOf h (universalTable h)

/-- A universal Σ₁ relation over `S_β`. Fixing its first argument gives a four-place
relation, and every Σ₁ relation of that arity occurs this way by `codedTable_spec`. -/
def codedTable : ObjRel5 β := FixedPoint.Table h (universalTable h)

theorem codedTable_spec : Universal Mem (codedTable h) :=
  FixedPoint.table_spec h (universalTable_spec h)

theorem self_reference {Φ : Obj β → Obj β → Prop} (p : Native2 Mem Φ) :
    ∃ z, ∀ x, SectionOfCode h z x ↔ Φ z x :=
  FixedPoint.fixed h (universalTable_spec h) p

def SelfApplication (x : Obj β) : Prop := SectionOfCode h x x

theorem selfApplication_native : Native1 Mem (SelfApplication h) :=
  (FixedPoint.native h (universalTable_spec h)).apply (.coord 0) (.coord 0)

theorem selfApplication_negative :
    ¬ Native1 Mem (fun x => ¬ SelfApplication h x) := by
  intro no
  obtain ⟨z, e⟩ := (FixedPoint.universal h (universalTable_spec h) _).1 no
  exact iff_not_self (e z)

theorem internal_compatibility {Y : Obj β → Prop} (g : Internal Y)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {s t : Γ → Obj β}
    (a : Term v s) (b : Term v t) : Bounded Mem v (fun w => H Mem Y (s w) (t w)) := by
  obtain ⟨y, ey⟩ := g
  have pos := Bounded.mem (R := Mem) (Term.last (v := v)) (.param y)
  apply ((Bounded.ball a pos).conj (Bounded.ball b pos.neg)).congr
  intro w
  simp only [H, ey]

theorem Test.native_of_internal {X Y : Obj β → Prop} (test : Test Mem X Y)
    (g : Internal Y) : Native1 Mem X := by
  obtain ⟨E, e, spec⟩ := test
  have x := @Term.coord (Obj β) 1 0
  have t := Term.last (v := coords (α := Obj β) 1)
  exact ((e.apply x.lift.lift t.lift .last).conj
    (.matrix (internal_compatibility g t.lift .last))).ex.ex.congr fun w => (spec (w 0)).symm

theorem selfApplication_not_weak {Y : Obj β → Prop} (g : Internal Y) :
    ¬ Weak Mem (SelfApplication h) Y :=
  fun e => selfApplication_negative h (e.2.native_of_internal g)

theorem exists_native_not_strong_to_internal (h : IsSuccLimit β) :
    ∃ X : Obj β → Prop, Native1 Mem X ∧ ∀ Y : Obj β → Prop, Internal Y → ¬ Strong Mem X Y :=
  ⟨SelfApplication h, selfApplication_native h,
    fun _ g e => selfApplication_not_weak h g (e.weak (ops h))⟩

theorem Disagreements.transfer {U V : ObjRel5 β} {empty : Obj β}
    {qual : Obj β → Prop} {A : Bool → Obj β → Prop}
    (diff : Disagreements Mem U empty qual A) (u : Enumerates Mem U)
    (v : Native5 Mem V) : Disagreements Mem V empty qual A := by
  intro i e
  have code : Native4 Mem (V e) :=
    v.apply (.param e) (.coord 0) (.coord 1) (.coord 2) (.coord 3)
  obtain ⟨k, eq⟩ := u (V e) code
  obtain ⟨P, p, mismatch⟩ := diff i k
  refine ⟨P, p, ?_⟩
  simp only [eq]
  exact mismatch

end OrdinalRecursion
