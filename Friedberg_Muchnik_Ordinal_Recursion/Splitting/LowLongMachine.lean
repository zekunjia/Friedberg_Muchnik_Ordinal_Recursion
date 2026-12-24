module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityCells

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal ZFSet High Eval Schedule LowPriority

universe u

open Batch Addresses

variable {β : Ordinal.{u}}

structure Tests (h : IsSuccLimit β) where
  O : ObjRel4 β
  Big : ObjRel4 β
  old : Native4 Mem O
  reject : Native4 Mem (fun z i r W => ¬ Big z i r W)
  mono : ∀ z i r s U W, Cut (kappa β) r → Cut (kappa β) s → Mem r s ∨ r = s →
    (∀ x, Mem x U → Mem x W) → Big z i s U → Big z i r W
  large : ∀ z i r k W, Cut (projectum β) k →
    (∀ x, Row h (projectum β) x k → Mem x W) → Big z i r W

structure Reply (h : IsSuccLimit β) (F : Tests h) (Rs : ObjRel5 β)
    (z B r i W Y : Obj β) : Prop where
  subset : Y.val ⊆ W.val
  acts : F.Big z i r W → Y ≠ zeroObj h
  avoids : ∀ j U, Mem j (fst B) → Rs B j r i U →
    ¬ F.Big z i r (meet W U) → ∀ y, Mem y Y → ¬Mem y U

structure Machine (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (E : Obj β → Obj β → Prop) (Rq Rs : ObjRel5 β)
    (F : Tests h) (P : ObjRel4 β) (z : Obj β) (A : Obj β → Obj β → Prop)
    (M J : ObjRel3 β) : Prop where
  rule : NameRule (RecordRule.ByName E M)
  step : ∀ n G, RegularBatch.Names h l n G →
    ((∃ X, M n G X) ↔ ∃ B, P z n G B ∧ Prepared B)
  shape : ∀ n G X, M n G X → ∃ B r χ K S w,
    X = record B r χ K S w ∧ P z n G B ∧ Prepared B ∧ Cut (kappa β) r
  increasing : ∀ n G B r χ K S w, M n G (record B r χ K S w) →
    ∀ m B' r' χ' K' S' w', Single.Prior E G m (record B' r' χ' K' S' w') →
      M m (Decision.cut m G) (record B' r' χ' K' S' w') → Mem r' r ∨ r' = r
  answer : ∀ n G B r χ K S w j i W, Cut (kappa β) n →
    NameRule.Pass (RecordRule.ByName E M) (source h l) n G →
    M n G (record B r χ K S w) → Mem j (fst B) → Rq B j r i W →
    (∃! Y, J (record B r χ K S w) j Y) ∧
    ∀ Y, J (record B r χ K S w) j Y → Reply h F Rs z B r i W Y
  earlier : ∀ n G i y, Cut (kappa β) n →
    NameRule.Pass (RecordRule.ByName E M) (source h l) n G →
    (F.O z G i y ↔ y = oneObj h ∨ ∃ m X, Single.Prior E G m X ∧ Omitted Rq J X i y)
  native : ∀ i, Native1 Mem (A i)
  below : ∀ i y, A i y → Cut (projectum β) y
  account : ∀ i y, Cut (projectum β) y →
    (¬A i y ↔ y = oneObj h ∨ ∃ n X,
      RecordRule.Record (source h l) E M n X ∧ Omitted Rq J X i y)

def ExistsBatch (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (E : Obj β → Obj β → Prop) (Rq Rs : ObjRel5 β) :=
  ∃ F : Tests h, ∀ P, Single.Strict P → ∃ z A M J, Machine h l E Rq Rs F P z A M J

end OrdinalRecursion.Splitting.LowLong
