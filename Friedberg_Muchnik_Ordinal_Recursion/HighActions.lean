module

public import Friedberg_Muchnik_Ordinal_Recursion.HighGreedy
public import Friedberg_Muchnik_Ordinal_Recursion.Diagonal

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
  hc : c β < projectum β
  hd : d β = projectum β
  pp : projectum β < β
  V : Obj β → Obj β → Prop
  stages : Exhaustion h V
  G : Obj β → Obj β → Prop
  predicts : Predictor h G
  R : Obj β
  rank : InjectionTable (pool h pp) (point h pp) R
  names : Obj β → Obj β → Prop
  list : ListsLevel (projectum β) names
  nameTest : Obj β → Obj β → Obj β → Prop
  nameBounded : Matrix3 nameTest
  named : ∀ k e, names k e ↔ ∃ w, nameTest k e w
  test : (Fin 5 → Obj β) → Prop
  testBounded : Bounded Mem (coords 5) test
  universal : ∀ E : Obj β → Obj β → Obj β → Prop, Native3 Mem E →
    ∃ e, ∀ x U V, E x U V ↔ ∃ w, test ![e, x, U, V, w]

theorem setting_exists (h : IsSuccLimit β) (hc : c β < projectum β) (hd : d β = projectum β) :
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

def lev (r : Obj β) := field 0 r
def task (r : Obj β) := field 1 r
def top (r : Obj β) := field 2 r
def add (r : Obj β) (i : Bool) := field (if i then 3 else 4) r
def keep (r : Obj β) (i : Bool) := field (if i then 5 else 6) r

def record (D K t : Obj β) (A B : Bool → Obj β) :=
  pair D (pair K (pair t (pair (A true) (pair (A false) (pair (B true) (pair (B false) t))))))

theorem fields (D K t : Obj β) (A B : Bool → Obj β) :
    let r := record D K t A B
    lev r = D ∧ task r = K ∧ top r = t ∧ (∀ i, add r i = A i) ∧ (∀ i, keep r i = B i) := by
  dsimp only [lev, task, top, add, keep, record]
  simp only [Bool.forall_bool, Bool.false_eq_true, ite_true, ite_false, field, fst_pair, snd_pair,
    and_self]

def mark (h : IsSuccLimit β) (i : Bool) := if i then oneObj h else zeroObj h

def key (h : IsSuccLimit β) (b i : Bool) (k z : Obj β) :=
  pair (pair (mark h b) (mark h i)) (pair k z)

theorem key_eq (h : IsSuccLimit β) {b i b' i' : Bool} {k z k' z' : Obj β} :
    key h b i k z = key h b' i' k' z' ↔ b = b' ∧ i = i' ∧ k = k' ∧ z = z' := by
  have eq (a c : Bool) : mark h a = mark h c ↔ a = c := by
    cases a <;> cases c <;> simp [mark, zero_ne_one h, (zero_ne_one h).symm]
  simp only [key, Eval.pair_eq, eq, and_assoc]

def Good (r : Obj β) : Prop :=
  Cut (projectum β) (lev r) ∧ Cut (projectum β) (top r) ∧ ∀ i : Bool,
    (∀ x, Mem x (add r i) → Mem (lev r) x ∧ Mem x (top r) ∧ ¬ Mem x (keep r i)) ∧
    (∀ x, Mem x (keep r i) → Mem (lev r) x ∧ Mem x (top r))

def Harm (r t : Obj β) : Prop :=
  ∃ i, ∃ x, Mem x (add r i) ∧ Mem x (keep t i)

def Conflict (r t : Obj β) : Prop :=
  lev r = lev t ∧ (task r = task t ∨ Harm r t ∨ Harm t r)

theorem conflict_symm (r t : Obj β) : Conflict r t → Conflict t r :=
  fun c => ⟨c.1.symm, c.2.imp Eq.symm Or.symm⟩

def Acts (M r : Obj β) : Prop :=
  Mem r M ∧ ∀ t, Mem t M → Mem (lev t) (lev r) → Mem (top t) (lev r)

def Already (H : Obj β) (i : Bool) (x : Obj β) : Prop :=
  ∃ a, Mem a H ∧ ∃ r, Mem r (snd a) ∧ Acts (snd a) r ∧ Mem x (add r i)

def Fresh (H r : Obj β) : Prop :=
  (∀ i, ∀ x, Mem x (keep r i) → ¬ Already H i x) ∧
  ∀ a, Mem a H → ∀ t, Mem t (snd a) →
    (Mem (lev t) (lev r) → Mem (top t) (lev r)) ∧ ¬ Conflict r t

def addr (a : Obj β) := field 0 a
def data (a : Obj β) := field 1 a
def nameProof (a : Obj β) := field 2 a
def guess (a : Obj β) := field 3 a
def input (a : Obj β) := field 4 a
def pos (a : Obj β) := field 5 a
def neg (a : Obj β) := field 6 a
def proofOf (a : Obj β) := field 7 a

def ticket (k e n z x U V w : Obj β) :=
  pair k (pair e (pair n (pair z (pair x (pair U (pair V (pair w k)))))))

theorem ticket_fields (k e n z x U V w : Obj β) :
    let a := ticket k e n z x U V w
    addr a = k ∧ data a = e ∧ nameProof a = n ∧ guess a = z ∧ input a = x ∧
      pos a = U ∧ neg a = V ∧ proofOf a = w := by
  dsimp only [addr, data, nameProof, guess, input, pos, neg, proofOf, ticket]
  simp only [field, fst_pair, snd_pair, and_self]

namespace Setting

variable (s : Setting β)

def Auxiliary (r a : Obj β) (i : Bool) : Prop :=
  task r = key s.h false i (addr a) (zeroObj s.h) ∧
    (∃ x, Mem x (add r i) ∧ Mem x (data a)) ∧ ∃ y, Mem y (keep r i) ∧ Mem y (data a)

def Diagonal (H r a : Obj β) (i : Bool) : Prop :=
  task r = key s.h true i (addr a) (guess a) ∧ s.G (lev r) (guess a) ∧
  s.test ![data a, input a, pos a, neg a, proofOf a] ∧ Mem (input a) (add r i) ∧
  (∀ x, Mem x (pos a) → (Mem x (lev r) ∧ Mem x (guess a)) ∨
    Already H (!i) x ∨ Mem x (add r (!i))) ∧
  (∀ x, Mem x (neg a) → (Mem x (lev r) ∧ ¬ Mem x (guess a)) ∨
    x = lev r ∨ ¬ Cut (projectum β) x ∨ Mem x (keep r (!i)))

def Purpose (L H r : Obj β) : Prop :=
  ∃ a, Mem a L ∧ s.nameTest (addr a) (data a) (nameProof a) ∧
    Mem (addr a) (lev r) ∧ ∃ i, s.Auxiliary r a i ∨ s.Diagonal H r a i

def Ready (L H r : Obj β) : Prop :=
  Good r ∧ Fresh H r ∧ s.Purpose L H r

end Setting

end

end OrdinalRecursion.Regular

end
