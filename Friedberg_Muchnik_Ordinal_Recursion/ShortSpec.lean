module

public import Friedberg_Muchnik_Ordinal_Recursion.SmallView
public import Friedberg_Muchnik_Ordinal_Recursion.Endpoints
public import Friedberg_Muchnik_Ordinal_Recursion.Diagonal
public import Friedberg_Muchnik_Ordinal_Recursion.Witness

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal Schedule Priority Addresses

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}

def Thin (h : IsSuccLimit β) (X : Obj β) : Prop :=
  (∀ x, Mem x X → Domain h (kappa β) x) ∧
  ∀ x, Mem x X → ∀ y, Mem y X → ∀ r, Cut (kappa β) r →
    Row h (kappa β) x r → Row h (kappa β) y r → x = y

structure Base (h : IsSuccLimit β) (l : CofBelow β) where
  cat : Catalog h
  plan : Enrollment h
  row : Tick β → Obj β
  read : ∀ x i, Mem x (row i) ↔ Row h (kappa β) x (obj h i)
  mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop
  test : Bounded Mem (coords 5) (fun w => mat (w 0) (w 1) (w 2) (w 3) (w 4))
  correct : ∀ e P U V, codedTable h e P (ops h).empty U V ↔ ∃ w, mat e P U V w

namespace Base

variable (B : Base h l)

noncomputable def side (h : IsSuccLimit β) (k : Tick β) : Bool := by
  classical
  exact decide (first k ≠ start h)

def Enabled (a t : Tick β) : Prop :=
  (first a).val < B.plan.length ∧
  B.plan.enabled (second (first a)) (second a) t

noncomputable def descriptor (a : Tick β) : Obj β :=
  B.plan.descriptor (second (first a)) (second a)

def Visit (a q n m : Tick β) : Prop :=
  B.Enabled a n ∧ (stageClock h l).Slots ((stageClock h l).pair a q) n m

def Seen (a t : Tick β) : Prop := ∃ q m, B.Visit a q t m

def Primary (t : Tick β) : Prop := ∃ a, B.Seen a t

def Decode (q : Tick β) (U V w : Obj β) : Prop :=
  B.cat.value (first q) = U ∧ B.cat.value (first (second q)) = V ∧
    B.cat.value (second (second q)) = w

end Base

structure Run (β : Ordinal.{u}) where
  ledger : Ledger (Obj β) (Tick β)
  marker : Tick β → Tick β
  finish : Tick β → Tick β → Tick β → Obj β → Obj β → Prop

namespace Run

variable (B : Base h l) (R : Run β)

def Index (j a t : Tick β) : Prop :=
  ∃ x b U V, R.finish x b t U V ∧ first x = j ∧ second x = a

def Injury (a t : Tick β) : Prop := ∃ x b U V, R.finish x b t U V ∧ first x < first a

def Survives (a b t : Tick β) : Prop :=
  ∀ s, b < s → s < t → ¬ R.Injury a s

def Birth (a t b : Tick β) : Prop :=
  b ≤ t ∧ B.Seen a b ∧ R.Survives a b t ∧
    ∀ u, u < b → B.Seen a u → ¬ R.Survives a u t

def Unfinished (a b t : Tick β) : Prop :=
  ¬∃ s, b < s ∧ s < t ∧ ∃ c U V, R.finish a c s U V

def Test (a b q n : Tick β) (U V : Obj β) : Prop :=
  (∃ w, B.Decode q U V w ∧ B.mat (B.descriptor a) (B.row (R.marker b)) U V w) ∧
  R.ledger.Pass Mem (!Base.side h (first a)) n U V

structure Local (A : Bool → Obj β → Prop) : Prop where
  native : ∀ i, Native1 Mem (A i)
  accounts : R.ledger.Accounts A
  inside : ∀ x, R.ledger.inside x ↔ Cut (projectum β) x
  one : R.ledger.one = oneObj h
  located : ∀ i t x, R.ledger.response i t x → Domain h (kappa β) x
  exclusions : ∀ X, Thin h X → ∀ t, B.cat.value t = X →
    ∀ i u, t ≤ u → ∀ x, Mem x X → ¬R.ledger.response i u x
  history : Nonempty (Histories h R.Index)
  marked : ∀ t, B.Primary t → ∀ s, s < t →
    (B.Primary s → R.marker s < R.marker t) ∧
    ∀ i x, R.ledger.response i s x → ∀ r, Mem x (B.row r) → r < R.marker t
  primary : ∀ t, B.Primary t → ∀ i x, R.ledger.response i t x →
    ∃ r, Mem x (B.row r) ∧ R.marker t < r
  other : ∀ t, ¬ B.Primary t → ∀ i x, R.ledger.response i t x →
    ∃ a b U V, R.finish a b t U V ∧ Base.side h (first a) = i ∧ Mem x (B.row (R.marker b))
  attempt : ∀ a q n m b U V, B.Visit a q n m → R.Birth B a n b → R.Unfinished a b n →
    R.Test B a b q n U V →
    (∃ x, Mem x U ∧ R.ledger.response (!Base.side h (first a)) n x) ∨ R.finish a b m U V
  unique : ∀ a b c d m U V W Z, R.finish a b m U V → R.finish c d m W Z → a = c
  reserve : ∀ a b m U V, R.finish a b m U V →
    (∃ q n, B.Visit a q n m ∧ R.Birth B a n b ∧ R.Unfinished a b n ∧ R.Test B a b q n U V ∧
      ∀ x, ¬R.ledger.response (!Base.side h (first a)) n x) ∧
    (∃ x, Mem x (B.row (R.marker b)) ∧ R.ledger.response (Base.side h (first a)) m x) ∧
    (∀ x, ¬R.ledger.response (!Base.side h (first a)) m x) ∧ ¬B.Primary m
  protect : ∀ a b m U V, R.finish a b m U V → ∀ n q, B.Visit a q n m →
    ∀ t, m < t → ∀ x, Mem x U → ∀ r, Mem x (B.row r) → R.marker n < r →
      ¬R.ledger.response (!Base.side h (first a)) t x

end Run
end OrdinalRecursion.Short
