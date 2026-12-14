module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Basis
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Graphs

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u

theorem Bounded.finite_or {α Γ : Type u} {R : α → α → Prop} {v : Scope Γ α}
    {n : ℕ} {p : Fin n → Γ → Prop} {x : Γ → α} (t : Term v x)
    (b : ∀ i, Bounded R v (p i)) : Bounded R v (fun w => ∃ i, p i w) := by
  induction n with
  | zero =>
    exact (Bounded.eq t t).neg.congr fun _ => ⟨fun e => (e rfl).elim,
      fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ n ih =>
    exact ((b 0).disj (ih (p := fun i => p i.succ) fun i => b _)).congr
      fun w => (Fin.exists_fin_succ (P := fun i => p i w)).symm

namespace Eval

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x y : Γ → Obj β}

noncomputable def pair (x y : Obj β) : Obj β :=
  ⟨ZFSet.pair x.val y.val, pair_mem_S x.property y.property⟩

theorem pair_val (x y : Obj β) : (pair x y).val = ZFSet.pair x.val y.val := rfl

noncomputable def triple (x y z : Obj β) := pair x (pair y z)
noncomputable def leftTriple (x y z : Obj β) := pair (pair x y) z
noncomputable def quadruple (a b c d : Obj β) := pair a (pair b (pair c d))
noncomputable def quintuple (a b c d e : Obj β) := pair a (pair b (pair c (pair d e)))

noncomputable def pairTriple (x y z w : Obj β) := pair (triple x y z) w

theorem pair_eq {a b c d : Obj β} : pair a b = pair c d ↔ a = c ∧ b = d := by
  rw [← Subtype.val_inj]
  change ZFSet.pair a.val b.val = ZFSet.pair c.val d.val ↔ _
  rw [ZFSet.pair_inj, Subtype.val_inj, Subtype.val_inj]

theorem triple_eq {a b c x y z : Obj β} :
    triple a b c = triple x y z ↔ a = x ∧ b = y ∧ c = z := by
  simp only [triple, pair_eq]

theorem pairTriple_eq {a b c d w x y z : Obj β} :
    pairTriple a b c d = pairTriple w x y z ↔ (a = w ∧ b = x ∧ c = y) ∧ d = z := by
  simp only [pairTriple, pair_eq, triple_eq]

theorem quadruple_eq {a b c d w x y z : Obj β} :
    quadruple a b c d = quadruple w x y z ↔ a = w ∧ b = x ∧ c = y ∧ d = z := by
  simp only [quadruple, pair_eq]

theorem quintuple_eq {a b c d e v w x y z : Obj β} :
    quintuple a b c d e = quintuple v w x y z ↔ a = v ∧ b = w ∧ c = x ∧ d = y ∧ e = z := by
  simp only [quintuple, pair_eq]

theorem simple_binary (e : RudExpr 2) (hx : Simple v x) (hy : Simple v y) :
    Simple v (fun w => e.evalObj ![x w, y w]) := by
  apply e.simple (a := fun w => ![x w, y w])
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hx
  · refine Fin.cases ?_ (fun i => Fin.elim0 i) i
    exact hy

theorem simple_pair (hx : Simple v x) (hy : Simple v y) :
    Simple v (fun w => pair (x w) (y w)) := by
  have b := simple_binary (RudExpr.orderedPair (.var 0) (.var 1)) hx hy
  have eq : (fun w => pair (x w) (y w)) =
      fun w => (RudExpr.orderedPair (.var 0) (.var 1)).evalObj ![x w, y w] := by
    funext w
    apply Subtype.ext
    simp only [RudExpr.evalObj, RudExpr.eval_orderedPair, RudExpr.eval]
    rfl
  rw [eq]
  exact b

theorem simple_triple {z : Γ → Obj β} (hx : Simple v x) (hy : Simple v y) (hz : Simple v z) :
    Simple v (fun w => triple (x w) (y w) (z w)) :=
  simple_pair hx (simple_pair hy hz)

theorem simple_triple_of_terms {z : Γ → Obj β} (hx : Term v x) (hy : Term v y) (hz : Term v z) :
    Simple v (fun w => triple (x w) (y w) (z w)) :=
  simple_triple hx.simple hy.simple hz.simple

theorem simple_quadruple {a b c d : Γ → Obj β}
    (ha : Simple v a) (hb : Simple v b) (hc : Simple v c) (hd : Simple v d) :
    Simple v (fun w => quadruple (a w) (b w) (c w) (d w)) :=
  simple_pair ha (simple_triple hb hc hd)

theorem simple_quintuple {a b c d e : Γ → Obj β}
    (ha : Simple v a) (hb : Simple v b) (hc : Simple v c) (hd : Simple v d) (he : Simple v e) :
    Simple v (fun w => quintuple (a w) (b w) (c w) (d w) (e w)) :=
  simple_pair ha (simple_quadruple hb hc hd he)

variable (h : IsSuccLimit β)

noncomputable def tag (n : ℕ) : Obj β :=
  point h ((natCast_lt_omega0 n).trans_le (omega0_le_of_isSuccLimit h))

theorem tag_eq {m n : ℕ} : tag h m = tag h n ↔ m = n :=
  (point_eq h _ _).trans Nat.cast_injective.eq_iff

noncomputable def var (i : Fin 5) : Obj β := pair (tag h i.val) (tag h 0)
noncomputable def literal (a : Obj β) : Obj β := pair (tag h 5) a
noncomputable def node (j : Fin 7) (a b : Obj β) : Obj β :=
  pair (tag h (6 + j.val)) (pair a b)

noncomputable def op (j : Fin 7) (a b : Obj β) : Obj β :=
  (FamilyBasis.basisExpr j).evalObj ![a, b]

abbrev Input (β : Ordinal.{u}) := Fin 5 → Obj β

def Rule (w : Input β) (W D r : Obj β) : Prop :=
  (∃ i, r = pair (var h i) (w i)) ∨
  (∃ a, Mem a W ∧ r = pair (literal h a) a) ∨
  ∃ j, ∃ a, Mem a W ∧ ∃ b, Mem b W ∧ ∃ s, Mem s W ∧ ∃ t, Mem t W ∧
    Mem (pair a s) D ∧ Mem (pair b t) D ∧ r = pair (node h j a b) (op j s t)

def Check (w : Input β) (W D : Obj β) : Prop := ∀ r, Mem r D → Rule h w W D r

def Evaluates (w : Input β) (e y : Obj β) : Prop :=
  ∃ W D, Check h w W D ∧ Mem (pair e y) D

private theorem someMember {W : Γ → Obj β} {f : Γ → Obj β → Prop} (b : Term v W)
    (a : Bounded Mem (Bind v) (fun w => f w.1 w.2)) :
    Bounded Mem v (fun w => ∃ z, Mem z (W w) ∧ f w z) :=
  b.simple.bex (p := fun w => f w.1 w.2) a

theorem rule_bounded {input : Γ → Input β} {W D r : Γ → Obj β}
    (a : ∀ i, Term v (fun u => input u i)) (b : Term v W) (d : Term v D) (t : Term v r) :
    Bounded Mem v (fun u => Rule h (input u) (W u) (D u) (r u)) := by
  unfold Rule
  refine Bounded.disj (.finite_or t ?_) (.disj (someMember b ?_) (.finite_or t ?_))
  · intro i
    exact t.simple.eq (simple_pair (Term.param (var h i)).simple (a i).simple)
  · have y := (Term.last (v := v)).simple
    exact t.lift.simple.eq (simple_pair (simple_pair (Term.param (tag h 5)).simple y) y)
  · intro j
    refine someMember b (someMember b.lift (someMember b.lift.lift
      (someMember b.lift.lift.lift ?_)))
    have k := (Term.last (v := v)).lift.lift.lift.simple
    have l := (Term.last (v := Bind v)).lift.lift.simple
    have m := (Term.last (v := Bind (Bind v))).lift.simple
    have n := (Term.last (v := Bind (Bind (Bind v)))).simple
    have D' := d.lift.lift.lift.lift.simple
    have j' := simple_pair (Term.param (tag h (6 + j.val))).simple (simple_pair k l)
    exact .conj ((simple_pair k m).mem D') <| .conj ((simple_pair l n).mem D')
      (t.lift.lift.lift.lift.simple.eq
        (simple_pair j' (simple_binary (FamilyBasis.basisExpr j) m n)))

theorem evaluates_native {input : Γ → Input β} {e y : Γ → Obj β}
    (a : ∀ i, Term v (fun u => input u i)) (k : Term v e) (t : Term v y) :
    SigmaOne Mem v (fun u => Evaluates h (input u) (e u) (y u)) := by
  have W := Term.last (v := v)
  have D := Term.last (v := Bind v)
  have b := rule_bounded h (input := fun u => input u.1.1.1)
    (fun i => (a i).lift.lift.lift) W.lift.lift D.lift .last
  exact (SigmaOne.matrix ((Bounded.ball D b).conj
    ((simple_pair k.lift.lift.simple t.lift.lift.simple).mem D.simple))).ex.ex

end Eval

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

def TripleAt (H i x y : Obj β) : Prop := Mem (Eval.triple i x y) H

theorem bounded_tripleAt {H i x y : Γ → Obj β} (hH : Term v H)
    (hi : Term v i) (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => TripleAt (H w) (i w) (x w) (y w)) :=
  (Eval.simple_triple_of_terms hi hx hy).mem hH.simple

def RelationOn (D C H : Obj β) : Prop :=
  ∀ z, Mem z H → ∃ x, Mem x D ∧ ∃ y, Mem y C ∧ z = Eval.pair x y

theorem bounded_relationOn {D C H : Γ → Obj β} (hd : Term v D) (hc : Term v C)
    (hr : Term v H) : Bounded Mem v (fun w => RelationOn (D w) (C w) (H w)) := by
  have z := Term.last (v := v)
  have x := Term.last (v := Bind v)
  exact hr.simple.ball (hd.lift.simple.bex (hc.lift.lift.simple.bex
    (z.lift.lift.simple.eq (Eval.simple_pair x.lift.simple Term.last.simple))))

end OrdinalRecursion
