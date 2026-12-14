module

public import Friedberg_Muchnik_Ordinal_Recursion.Addresses.Sections
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Instruction

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Addresses

universe u
variable {β : Ordinal.{u}}

structure Live (h : IsSuccLimit β) (κ : Ordinal.{u}) (L : ObjRel4 β) : Prop where
  native : Native4 Mem L
  total : ∀ z i, TotalOn (sigmaOneCof β) (L z i)
  time : ∀ z i t X, L z i t X → Cut (sigmaOneCof β) t
  domain : ∀ z i t X, L z i t X → ∀ y, Mem y X → Domain h κ y
  decreasing : ∀ z i s t X Y, L z i s X → L z i t Y → Mem s t → Y.val ⊆ X.val
  layers : ∀ z i t X, L z i t X → ∀ y b, Layer h κ y b → ¬Mem b t → Mem y X

def Limits (E : Obj β → Obj β → Prop) (L : ObjRel4 β) (z i W ν B a : Obj β) : Prop :=
  ∀ j b t U X, Mem j ν → TripleAt B j b t → E b U → L z i t X →
    ¬OrderType.LongEnough (meet (meet W U) X) a

def LegalAt (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z C a : Obj β) : Prop :=
  (∃ data, C = blank h data ∧ a = zeroObj h) ∨
  ∃ data i W ν B, C = Eval.quintuple data i W ν B ∧ RequestOK h κ i W ν B ∧
    Cut (projectum β) a ∧ Limits E L z i W ν B a

def Legal (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z C : Obj β) : Prop :=
  ∃ a, LegalAt h κ E L z C a

structure Answer (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z i W ν B s Y : Obj β) : Prop where
  exposure : Cut (sigmaOneCof β) s
  subset : Y.val ⊆ W.val
  live : ∀ X, L z i s X → Y.val ⊆ X.val
  small : ¬FullSupport (projectum β) Y
  empty : ∀ X, L z i s X → (Y = zeroObj h ↔ ¬FullSupport (projectum β) (meet W X))
  avoids : ∀ j b t U, Mem j ν → TripleAt B j b t → E b U → ∀ y, Mem y Y → ¬Mem y U
  row : Y ≠ zeroObj h → ∃ r, Cut κ r ∧ ∀ y, Mem y Y → Row h κ y r

structure Solution (h : IsSuccLimit β) (l : CofBelow β) (κ : Ordinal.{u})
    (E : Obj β → Obj β → Prop) (L : ObjRel4 β) (P : ObjRel4 β) (z : Obj β)
    (A : Obj β → Obj β → Prop) (M : ObjRel3 β) : Prop where
  live : Live h κ L
  rejection : Native3 Mem (fun n G X => ¬M n G X)
  single : ∀ n G X Y, M n G X → M n G Y → X = Y
  rule : NameRule (RecordRule.ByName E M)
  step : ∀ n G, (∃ X, M n G X) ↔ ∃ C, P z n G C ∧ Legal h κ E L z C
  shape : ∀ n G X, M n G X → ∃ C s Y w,
    X = Eval.pairTriple C s Y w ∧ P z n G C ∧ Legal h κ E L z C ∧
    (∀ data, C = blank h data → s = zeroObj h ∧ Y = zeroObj h)
  answer : ∀ n G data i W ν B s Y w, Cut (kappa β) n →
    NameRule.Pass (RecordRule.ByName E M) (projectumObj h l) n G →
    M n G (Eval.pairTriple (Eval.quintuple data i W ν B) s Y w) → Answer h κ E L z i W ν B s Y
  native : ∀ i, Native1 Mem (A i)
  below : ∀ i y, A i y → Cut (projectum β) y
  account : ∀ i y, Cut (projectum β) y →
    (¬A i y ↔ y = oneObj h ∨ ∃ n data W ν B s Y w,
      RecordRule.Record (projectumObj h l) E M n
        (Eval.pairTriple (Eval.quintuple data i W ν B) s Y w) ∧
        Mem y Y)

theorem Legal.blank (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z data : Obj β) :
    Legal h κ E L z (Single.blank h data) :=
  ⟨_, Or.inl ⟨data, rfl, rfl⟩⟩

theorem Legal.requestOK {h : IsSuccLimit β} {κ : Ordinal.{u}} {E : Obj β → Obj β → Prop}
    {L : ObjRel4 β} {z data i W ν B : Obj β}
    (e : Legal h κ E L z (Eval.quintuple data i W ν B)) : RequestOK h κ i W ν B := by
  obtain ⟨_, (⟨d, eq, _⟩ | ⟨d, j, U, μ, D, eq, p, _⟩)⟩ := e
  · exact (blank_ne_request h d data i W ν B eq.symm).elim
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Eval.quintuple_eq.mp eq
    exact p

end

end OrdinalRecursion.Single
