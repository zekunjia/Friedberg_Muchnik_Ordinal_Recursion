module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Carrier

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order
open High (field fst_pair snd_pair snd)
open Eval (pair)

universe u
variable {β : Ordinal.{u}}

noncomputable section

structure Setting (β : Ordinal.{u}) where
  h : IsSuccLimit β
  hc : sigmaOneCof β < projectum β
  hd : projectumCof β = projectum β
  projectum_lt : projectum β < β
  V : Obj β → Obj β → Prop
  stages : Exhaustion h V
  G : Obj β → Obj β → Prop
  predicts : Predictor h G
  R : Obj β
  rank : InjectionTable (pool h projectum_lt) (point h projectum_lt) R
  names : Obj β → Obj β → Prop
  list : ListsLevel (projectum β) names
  nameTest : Obj β → Obj β → Obj β → Prop
  nameBounded : Matrix3 nameTest
  named : ∀ k e, names k e ↔ ∃ w, nameTest k e w
  test : (Fin 5 → Obj β) → Prop
  testBounded : Bounded Mem (coords 5) test
  universal : ∀ E : Obj β → Obj β → Obj β → Prop, Native3 Mem E →
    ∃ e, ∀ x U V, E x U V ↔ ∃ w, test ![e, x, U, V, w]

theorem setting_exists (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) :
    Nonempty (Setting β) := by
  have pp := regular_proper h hc hd
  obtain ⟨V, v⟩ := native_exhaustion h
  obtain ⟨G, g⟩ := predictor h hc hd
  obtain ⟨R, r⟩ := ranks h pp
  obtain ⟨N, n, d⟩ := names h
  obtain ⟨W, b, a⟩ := n.matrix3 h
  have spec := codedTable_spec h
  let z := zeroObj h
  have t : Native4 Mem (fun e x U V => codedTable h e x z U V) :=
    spec.1.apply (.coord 0) (.coord 1) (.param z) (.coord 2) (.coord 3)
  obtain ⟨P, hp, m⟩ := t.packed h
  refine ⟨⟨h, hc, hd, pp, V, v, G, g, R, r, N, d, W, b, a, P, hp, ?_⟩⟩
  intro E e
  obtain ⟨k, he⟩ := spec.2 (fun x _ U V => E x U V) (e.apply (.coord 0) (.coord 2) (.coord 3))
  exact ⟨k, fun x U V => (he x z U V).trans (m k x U V)⟩

def add (r : Obj β) (i : Bool) := field (if i then 3 else 4) r
def keep (r : Obj β) (i : Bool) := field (if i then 5 else 6) r

/-- An action has lower bound `D`, key `K` and upper bound `t` in slots 0–2.
Slots 3–4 list the elements to add on the true and false sides respectively.
Slots 5–6 list the elements to keep out in the same order. -/
def record (D K t : Obj β) (A B : Bool → Obj β) :=
  pair D (pair K (pair t (pair (A true) (pair (A false) (pair (B true) (pair (B false) t))))))

theorem fields (D K t : Obj β) (A B : Bool → Obj β) :
    let r := record D K t A B
    High.field 0 r = D ∧ High.field 1 r = K ∧ High.field 2 r = t ∧
      (∀ i, add r i = A i) ∧ (∀ i, keep r i = B i) := by
  dsimp only [add, keep, record]
  simp only [Bool.forall_bool, Bool.false_eq_true, ite_true, ite_false, field, fst_pair, snd_pair,
    and_self]

def key (h : IsSuccLimit β) (b i : Bool) (k z : Obj β) :=
  pair (pair (boolObj h b) (boolObj h i)) (pair k z)

theorem key_eq (h : IsSuccLimit β) {b i b' i' : Bool} {k z k' z' : Obj β} :
    key h b i k z = key h b' i' k' z' ↔ b = b' ∧ i = i' ∧ k = k' ∧ z = z' := by
  have eq (a c : Bool) : boolObj h a = boolObj h c ↔ a = c := by
    cases a <;> cases c <;> simp [boolObj, zero_ne_one h, (zero_ne_one h).symm]
  simp only [key, Eval.pair_eq, eq, and_assoc]

local notation "lowerBound" => High.field 0
local notation "actionKey" => High.field 1
local notation "upperBound" => High.field 2

def Good (r : Obj β) : Prop :=
  Cut (projectum β) (lowerBound r) ∧ Cut (projectum β) (upperBound r) ∧ ∀ i : Bool,
    (∀ x, Mem x (add r i) → Mem (lowerBound r) x ∧ Mem x (upperBound r) ∧ ¬ Mem x (keep r i)) ∧
    (∀ x, Mem x (keep r i) → Mem (lowerBound r) x ∧ Mem x (upperBound r))

def Harm (r t : Obj β) : Prop :=
  ∃ i, ∃ x, Mem x (add r i) ∧ Mem x (keep t i)

def Conflict (r t : Obj β) : Prop :=
  lowerBound r = lowerBound t ∧ (actionKey r = actionKey t ∨ Harm r t ∨ Harm t r)

theorem conflict_symm (r t : Obj β) : Conflict r t → Conflict t r :=
  fun c => ⟨c.1.symm, c.2.imp Eq.symm Or.symm⟩

def Acts (M r : Obj β) : Prop :=
  Mem r M ∧ ∀ t, Mem t M → Mem (lowerBound t) (lowerBound r) → Mem (upperBound t) (lowerBound r)

def Already (H : Obj β) (i : Bool) (x : Obj β) : Prop :=
  ∃ a, Mem a H ∧ ∃ r, Mem r (snd a) ∧ Acts (snd a) r ∧ Mem x (add r i)

def Fresh (H r : Obj β) : Prop :=
  (∀ i, ∀ x, Mem x (keep r i) → ¬ Already H i x) ∧
  ∀ a, Mem a H → ∀ t, Mem t (snd a) →
    (Mem (lowerBound t) (lowerBound r) → Mem (upperBound t) (lowerBound r)) ∧ ¬ Conflict r t

/-- Evidence for an action. Slots 0–2 give a name `k`, its value `e` and a naming witness.
For a diagonal action, slots 3–7 give the prediction, input, positive and negative
supports and test witness. Auxiliary actions use only the naming data. -/
def ticket (k e n z x U V w : Obj β) :=
  pair k (pair e (pair n (pair z (pair x (pair U (pair V (pair w k)))))))

theorem ticket_fields (k e n z x U V w : Obj β) :
    let a := ticket k e n z x U V w
    High.field 0 a = k ∧ High.field 1 a = e ∧ High.field 2 a = n ∧
    High.field 3 a = z ∧ High.field 4 a = x ∧
      High.field 5 a = U ∧ High.field 6 a = V ∧ High.field 7 a = w := by
  dsimp only [ticket]
  simp only [field, fst_pair, snd_pair, and_self]

namespace Setting

variable (s : Setting β)

local notation "prediction" => High.field 3
local notation "testInput" => High.field 4
local notation "positiveSupport" => High.field 5
local notation "negativeSupport" => High.field 6

def Auxiliary (r a : Obj β) (i : Bool) : Prop :=
  actionKey r = key s.h false i (High.field 0 a) (zeroObj s.h) ∧
    (∃ x, Mem x (add r i) ∧ Mem x (High.field 1 a)) ∧ ∃ y, Mem y (keep r i) ∧ Mem y (High.field 1 a)

def Diagonal (H r a : Obj β) (i : Bool) : Prop :=
  actionKey r = key s.h true i (High.field 0 a) (prediction a) ∧ s.G (lowerBound r) (prediction a) ∧
  s.test ![High.field 1 a, testInput a, positiveSupport a, negativeSupport a, High.field 7 a] ∧
  Mem (testInput a) (add r i) ∧
  (∀ x, Mem x (positiveSupport a) → (Mem x (lowerBound r) ∧ Mem x (prediction a)) ∨
    Already H (!i) x ∨ Mem x (add r (!i))) ∧
  (∀ x, Mem x (negativeSupport a) → (Mem x (lowerBound r) ∧ ¬ Mem x (prediction a)) ∨
    x = lowerBound r ∨ ¬ Cut (projectum β) x ∨ Mem x (keep r (!i)))

def Purpose (L H r : Obj β) : Prop :=
  ∃ a, Mem a L ∧ s.nameTest (High.field 0 a) (High.field 1 a) (High.field 2 a) ∧
    Mem (High.field 0 a) (lowerBound r) ∧ ∃ i, s.Auxiliary r a i ∨ s.Diagonal H r a i

def Ready (L H r : Obj β) : Prop :=
  Good r ∧ Fresh H r ∧ s.Purpose L H r

end Setting

end

end OrdinalRecursion.Regular

end
