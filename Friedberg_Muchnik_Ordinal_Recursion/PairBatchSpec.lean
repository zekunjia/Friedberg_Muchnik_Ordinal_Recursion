module

public import Friedberg_Muchnik_Ordinal_Recursion.PairFirst
public import Friedberg_Muchnik_Ordinal_Recursion.PairCertified

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet High Addresses

universe u
variable {β : Ordinal.{u}}

abbrev Operation (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Obj β → Obj β → Prop
abbrev Display (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Prop
abbrev Omissions (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Obj β → Prop
abbrev Responses (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Prop

noncomputable def width (β : Ordinal.{u}) :=
  if d β < theta β then projectum β else d β

def Prepared (B : Obj β) : Prop :=
  B = Eval.pair (fst B) (snd B) ∧ Cut (width β) (fst B)

structure Programs (h : IsSuccLimit β) (Rq Rs : Operation β) (V : Display β) : Prop where
  request : Native5 Mem Rq
  restraint : Native5 Mem Rs
  display : Native3 Mem V
  request_unique : ∀ B j r i W k U, Prepared B → Mem j (fst B) → Cut (d β) r →
    Rq B j r i W → Rq B j r k U → i = k ∧ W = U
  restraint_unique : ∀ B j r i W k U, Prepared B → Mem j (fst B) → Cut (d β) r →
    Rs B j r i W → Rs B j r k U → i = k ∧ W = U
  display_unique : ∀ B j W U, Prepared B → Mem j (fst B) → V B j W → V B j U → W = U
  requests : ∀ B j r i W, Prepared B → Mem j (fst B) → Cut (d β) r → Rq B j r i W →
    Mem i (Decision.two h) ∧ ∀ y, Mem y W → Domain h (projectum β) y
  restraints : ∀ B j r i U, Prepared B → Mem j (fst B) → Cut (d β) r → Rs B j r i U →
    Mem i (Decision.two h)

def Size (h : IsSuccLimit β) (l : CofBelow β) (T : Ordinal.{u} → Ordinal.{u}) (r C : Obj β) : Prop :=
  if d β < theta β then Graph (d β) T r C else C = point h (l.proper h)

def Large (h : IsSuccLimit β) (l : CofBelow β) (L : Single.LiveMap β)
    (T : Ordinal.{u} → Ordinal.{u}) (z i r W : Obj β) : Prop :=
  ∀ C t X, Size h l T r C → L z i t X → OrderType.LongEnough (meet W X) C

noncomputable def content (B r χ K S : Obj β) : Obj β :=
  Eval.pair B (Eval.pair r (Eval.pair χ (Eval.pair K S)))

noncomputable def record (B r χ K S w : Obj β) : Obj β :=
  Eval.pair (content B r χ K S) w

theorem record_inj {B r χ K S w B' r' χ' K' S' w' : Obj β} :
    record B r χ K S w = record B' r' χ' K' S' w' ↔
      B = B' ∧ r = r' ∧ χ = χ' ∧ K = K' ∧ S = S' ∧ w = w' := by
  simp only [record, content, Eval.pair_eq, and_assoc]

def Cover (O : Obj β → Prop) : Prop :=
  ∃ δ < projectum β, ∃ F : Obj β → Obj β → Prop,
    Native2 Mem F ∧ (∀ k y, F k y → Cut δ k) ∧
    (∀ k x y, F k x → F k y → x = y) ∧ ∀ y, O y ↔ ∃ k, F k y

def Names (h : IsSuccLimit β) (l : CofBelow β) (n G : Obj β) : Prop :=
  Cut (kappa β) n ∧ Decision.Clean n (NameRule.carrier h l) G ∧
  TableCheck.Covered n (NameRule.carrier h l) G ∧ ∀ j a b, RowAt G j a → RowAt G j b → a = b

structure Environment (h : IsSuccLimit β) (l : CofBelow β)
    (L : Single.LiveMap β) (O : Omissions β) : Prop where
  live : Single.Live h (projectum β) L
  native : Native4 Mem O
  cover : ∀ z n G i, Names h l n G → Cover (O z G i)
  below : ∀ z G i y, O z G i y → Cut (projectum β) y

def FirstOutside (O : Obj β → Prop) (V y : Obj β) : Prop :=
  Cut (projectum β) y ∧ Mem y V ∧ ¬O y ∧ ∀ x, Mem x y → Mem x V → O x

structure Answer (h : IsSuccLimit β) (l : CofBelow β) (T : Ordinal.{u} → Ordinal.{u})
    (Rs : Operation β) (V : Display β) (L : Single.LiveMap β) (O : Omissions β)
    (z G B r χ i W Y : Obj β) : Prop where
  subset : Y.val ⊆ W.val
  small : ∃ H, InjectionTable Y χ H
  acts : Large h l L T z i r W → Y ≠ zeroObj h
  avoids : ∀ j U, Mem j (fst B) → Rs B j r i U →
    ¬Large h l L T z i r (meet W U) → ∀ y, Mem y Y → ¬Mem y U
  protects : ∀ j X y, Mem j (fst B) → V B j X → FirstOutside (O z G i) X y → ¬Mem y Y

def Omitted (Rq : Operation β) (J : Responses β) (X i y : Obj β) : Prop :=
  ∃ B r χ K S w j W Y, X = record B r χ K S w ∧ Mem j (fst B) ∧
    Rq B j r i W ∧ J X j Y ∧ Mem y Y

structure Solution (h : IsSuccLimit β) (l : CofBelow β) (E : Obj β → Obj β → Prop)
    (T : Ordinal.{u} → Ordinal.{u}) (Rq Rs : Operation β) (V : Display β)
    (L : Single.LiveMap β) (O : Omissions β) (P : Single.Instruction β) (z : Obj β)
    (A : Obj β → Obj β → Prop) (M : Single.Step β) (J : Responses β) : Prop where
  env : Environment h l L O
  rejection : Native3 Mem (fun n G X => ¬M n G X)
  single : ∀ n G X Y, M n G X → M n G Y → X = Y
  rule : NameRule (RecordRule.ByName E M)
  step : ∀ n G, Names h l n G → ((∃ X, M n G X) ↔ ∃ B, P z n G B ∧ Prepared B)
  shape : ∀ n G X, M n G X → ∃ B r χ K S w,
    X = record B r χ K S w ∧ P z n G B ∧ Prepared B ∧ Cut (d β) r ∧
    (theta β ≤ d β → r = zeroObj h) ∧ Cut (projectum β) χ ∧ Mem (fst B) χ ∧
    (d β < theta β → Graph (d β) T r χ)
  increasing : ∀ n G B r χ K S w, M n G (record B r χ K S w) →
    ∀ m B' r' χ' K' S' w', Single.Prior E G m (record B' r' χ' K' S' w') →
      Cut (d β) r' → (theta β ≤ d β → r' = zeroObj h) → Mem r' r ∨ r' = r
  answer : ∀ n G B r χ K S w j i W, Cut (kappa β) n →
    NameRule.Pass (RecordRule.ByName E M) (NameRule.carrier h l) n G →
    M n G (record B r χ K S w) → Mem j (fst B) → Rq B j r i W →
    (∃! Y, J (record B r χ K S w) j Y) ∧
    ∀ Y, J (record B r χ K S w) j Y → Answer h l T Rs V L O z G B r χ i W Y
  earlier : ∀ n G i y, Cut (kappa β) n →
    NameRule.Pass (RecordRule.ByName E M) (NameRule.carrier h l) n G →
    (O z G i y ↔ y = oneObj h ∨ ∃ m X, Single.Prior E G m X ∧ Omitted Rq J X i y)
  native : ∀ i, Native1 Mem (A i)
  below : ∀ i y, A i y → Cut (projectum β) y
  account : ∀ i y, Cut (projectum β) y →
    (¬A i y ↔ y = oneObj h ∨ ∃ n X,
      RecordRule.Record (NameRule.carrier h l) E M n X ∧ Omitted Rq J X i y)

end

end OrdinalRecursion.Batch
