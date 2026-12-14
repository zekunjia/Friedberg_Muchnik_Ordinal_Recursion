module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Big
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.PaymentsSpec

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} (R : Run t d)

namespace Run

def StepGraph (x z : Obj β) : Prop :=
  ∃ n, x = obj h n ∧ z = Eval.pair (R.step n).pack (obj h (R.index n))

def Survives (y : Block β) (b : Set.Iio ρ) (r n : StrictCofinalityIndex β) : Prop :=
  ∀ m, r < m → m < n → ¬R.Injury y b m

def Earliest (y : Block β) (b : Set.Iio ρ) (n r : StrictCofinalityIndex β) : Prop :=
  r ≤ n ∧ R.Visit y b r ∧ R.Survives y b r n ∧
    ∀ s, s < r → R.Visit y b s → ¬R.Survives y b s n

structure Metadata : Prop where
  strict : StrictGraph Mem R.StepGraph
  evaluator : ∀ e P U V, codedTable h e P (ops h).empty U V ↔ ∃ w, R.mat e P U V w
  bound : ∀ n, Cut (projectum β) (R.step n).bound
  below : ∀ n x, Mem x (R.step n).bound → Cut (theta β) x
  clock : ∀ n x, Cut (kappa β) x → Mem x (R.step n).bound
  shown : ∀ n x, Mem x (d.cut n) → Mem x (R.step n).bound
  time : ∀ n, (R.step n).time = obj h n
  table : ∀ n, (R.step n).display = d.table n
  src : ∀ n, (R.step n).src = source h l (obj h n)
  dst : ∀ n, (R.step n).dst = target h l (obj h n)
  level : ∀ i n m, Slots h l i n m → (R.step m).level = obj h (R.index n)
  big : ∀ n, t.BigTable d R.live R.scale R.z (d.table n) (R.step n).bound (R.step n).big
  opens : ∀ n y, Mem (blockObj h y) (R.step n).opens ↔
    Mem (blockObj h y) (R.step n).bound ∧ ∀ m, m < n → ¬R.Closed y m
  bits : ∀ n m y b, Mem (Eval.triple (obj h m) (blockObj h y) (t.labelObj b)) (R.step n).oldBits ↔
    m < n ∧ Mem (blockObj h y) (R.step n).bound ∧ Mem (t.labelObj b) (R.step n).bound ∧
    ∃ q, R.Chosen y b m q

structure Dynamics : Prop where
  column : ∀ n, Cut (projectum β) (R.column n)
  fresh : ¬t.AboveKappa → ∀ y b r, R.Visit y b r → ∀ x, Mem x (R.input y b r) →
    ¬R.ledger.Prior (t.source y b) r x
  visit : ∀ y b n m, t.Valid y b → Mem (blockObj h y) (R.step n).opens →
    Slots h l (t.source y b) n m → b.val < d.u n.val → R.Visit y b n
  primary : ∀ y b n, R.Visit y b n → Primary h l (obj h n)
  visited : ∀ y b n, R.Visit y b n → Mem (blockObj h y) (R.step n).opens
  birth : ∀ y b n r, R.Visit y b n → (R.Birth y b n r ↔
    (t.AboveKappa ∧ r = start h) ∨ (¬t.AboveKappa ∧ R.Earliest y b n r))
  reserve : ∀ y b n m r, R.Visit y b n → Slots h l (t.source y b) n m →
    (R.Birth y b m r ↔ R.Birth y b n r)
  candidate : ∀ n y b q, (R.step n).Candidate (blockObj h y) (t.labelObj b) (blockObj h q) ↔
    ∃ r m U V, R.Candidate ⟨y, b, r, n, m, q, U, V⟩
  candidate_label : ∀ n y b q, (R.step n).Candidate y b q → Cut ρ b
  eligible : ∀ m y b q, (R.step m).Eligible (blockObj h y) (t.labelObj b) (blockObj h q) ↔
    Mem (blockObj h y) (R.step m).opens ∧ ∃ r n U V, R.Eligible ⟨y, b, r, n, m, q, U, V⟩
  eligible_label : ∀ m y b q, (R.step m).Eligible y b q → Cut ρ b

end Run

structure Laws (A : Bool → Obj β → Prop) : Prop extends R.Metadata, R.Dynamics, R.Payments A

end
end OrdinalRecursion.Long
