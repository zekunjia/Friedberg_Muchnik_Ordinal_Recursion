module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Spec
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchStage

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order High Addresses Batch

universe u
variable {β : Ordinal.{u}}

def Large (_h : IsSuccLimit β) (_l : sigmaOneCof β < projectum β) (L : ObjRel4 β)
    (_T : Ordinal.{u} → Ordinal.{u}) (z i _r W : Obj β) : Prop :=
  ∀ t X, L z i t X → RegularMatch.Wide (meet W X)

def Names (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (n G : Obj β) : Prop :=
  Cut (kappa β) n ∧ RelationOn n (point h (Matched.proper h l)) G ∧
  TableCheck.Covered n (point h (Matched.proper h l)) G ∧ ∀ j a b, RowAt G j a → RowAt G j b → a = b

structure Environment (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (L : ObjRel4 β) (O : ObjRel4 β) : Prop where
  live : Single.Live h (projectum β) L
  native : Native4 Mem O
  cover : ∀ z n G i, Names h l n G → Cover (O z G i)
  below : ∀ z G i y, O z G i y → Cut (projectum β) y

structure Answer (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (T : Ordinal.{u} → Ordinal.{u})
    (Rs : ObjRel5 β) (_V : ObjRel3 β) (L : ObjRel4 β) (_O : ObjRel4 β)
    (z _G B r χ i W Y : Obj β) : Prop where
  subset : Y.val ⊆ W.val
  small : ∃ H, InjectionTable Y χ H
  acts : Large h l L T z i r W → Y ≠ zeroObj h
  avoids : ∀ j U, Mem j (fst B) → Rs B j r i U →
    ¬Large h l L T z i r (meet W U) → ∀ y, Mem y Y → ¬Mem y U

structure Solution (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (E : Obj β → Obj β → Prop)
    (T : Ordinal.{u} → Ordinal.{u}) (Rq Rs : ObjRel5 β) (V : ObjRel3 β)
    (L : ObjRel4 β) (O : ObjRel4 β) (P : ObjRel4 β) (z : Obj β)
    (A : Obj β → Obj β → Prop) (M : ObjRel3 β) (J : ObjRel3 β) : Prop where
  env : Environment h l L O
  rejection : Native3 Mem (fun n G X => ¬M n G X)
  single : ∀ n G X Y, M n G X → M n G Y → X = Y
  rule : NameRule (RecordRule.ByName E M)
  step : ∀ n G, Names h l n G → ((∃ X, M n G X) ↔ ∃ B, P z n G B ∧ Prepared B)
  shape : ∀ n G X, M n G X → ∃ B r χ K S w,
    X = record B r χ K S w ∧ P z n G B ∧ Prepared B ∧ Cut (projectumCof β) r ∧
    (theta β ≤ projectumCof β → r = zeroObj h) ∧ Cut (projectum β) χ ∧ Mem (fst B) χ ∧
    (projectumCof β < theta β → Graph (projectumCof β) T r χ)
  increasing : ∀ n G B r χ K S w, M n G (record B r χ K S w) →
    ∀ m B' r' χ' K' S' w', Single.Prior E G m (record B' r' χ' K' S' w') →
      Cut (projectumCof β) r' → (theta β ≤ projectumCof β → r' = zeroObj h) → Mem r' r ∨ r' = r
  answer : ∀ n G B r χ K S w j i W, Cut (kappa β) n →
    NameRule.Pass (RecordRule.ByName E M) (point h (Matched.proper h l)) n G →
    M n G (record B r χ K S w) → Mem j (fst B) → Rq B j r i W →
    (∃! Y, J (record B r χ K S w) j Y) ∧
    ∀ Y, J (record B r χ K S w) j Y → Answer h l T Rs V L O z G B r χ i W Y
  earlier : ∀ n G i y, Cut (kappa β) n →
    NameRule.Pass (RecordRule.ByName E M) (point h (Matched.proper h l)) n G →
    (O z G i y ↔ y = oneObj h ∨ ∃ m X, Single.Prior E G m X ∧ Omitted Rq J X i y)
  native : ∀ i, Native1 Mem (A i)
  below : ∀ i y, A i y → Cut (projectum β) y
  account : ∀ i y, Cut (projectum β) y →
    (¬A i y ↔ y = oneObj h ∨ ∃ n X,
      RecordRule.Record (point h (Matched.proper h l)) E M n X ∧ Omitted Rq J X i y)

theorem live_not_large (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    {L : ObjRel4 β} (env : Single.Live h (projectum β) L)
    (T : Ordinal.{u} → Ordinal.{u}) : Native4 Mem (fun z i r W => ¬Large h l L T z i r W) := by
  have q := @Term.coord (Obj β) 4
  have t := (Term.last (v := coords (α := Obj β) 4)).lift
  have a := env.native.apply (q 0).lift.lift (q 1).lift.lift t .last
  have b := (RegularMatch.bounded_wide h l ((q 3).lift.lift.simple.meet Term.last.simple)).neg
  exact (a.conj (SigmaOne.matrix b)).ex.ex.congr
    (by intro w; simp only [Large, not_forall, exists_prop])

end OrdinalRecursion.Splitting.RegularBatch
