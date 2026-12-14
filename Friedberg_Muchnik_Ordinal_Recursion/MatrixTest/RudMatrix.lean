module

public import Mathlib.Tactic.TypeStar
public import Friedberg_Muchnik_Ordinal_Recursion.Names.FullProjectum
public import Friedberg_Muchnik_Ordinal_Recursion.Pairing.Cardinals

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal ZFSet

universe u
variable {β : Ordinal.{u}} {n : ℕ}

theorem names (h : IsSuccLimit β) : HasNames β :=
  names_of_pairing h (fun _ _ => Pairing.code_lt_projectum h)

namespace MatrixTest

def args {α : Type*} (z x y : α) (a : Fin n → α) : Fin (n + 3) → α :=
  Fin.cons z (Fin.cons x (Fin.cons y a))

def Holds (e : RudExpr (n + 3)) (a : Fin n → Obj β) (x y : Obj β) : Prop :=
  ∃ z : Obj β, (e.evalObj (args z x y a)).val ≠ ∅

theorem term_index (h : Order.IsSuccLimit β) {t : (Fin 2 → Obj β) × Obj β → Obj β}
    (u : Term (Bind (coords 2)) t) (i : Fin n) :
    ∃ c : Obj β, ∃ j : Fin (n + 3), ∀ (a : Fin n → Obj β), a i = c →
      ∀ z x y, t (![x, y], z) = args z x y a j := by
  cases u with
  | param c => exact ⟨c, i.succ.succ.succ, fun a ha _ _ _ => by simp [args, ha]⟩
  | var v =>
    cases v with
    | last => exact ⟨(ops h).empty, 0, fun _ _ _ _ _ => rfl⟩
    | prev v =>
      obtain ⟨j, rfl⟩ := v
      cases j using Fin.cases with
      | zero => exact ⟨(ops h).empty, (0 : Fin (n + 2)).succ, fun _ _ _ _ _ => rfl⟩
      | succ j =>
        have eq : j = 0 := Subsingleton.elim _ _
        subst j
        exact ⟨(ops h).empty, (0 : Fin (n + 1)).succ.succ, fun _ _ _ _ _ => rfl⟩

theorem represent (h : Order.IsSuccLimit β) {P : Obj β → Obj β → Prop} (p : Native2 Mem P) :
    ∃ (m : ℕ) (e : RudExpr (m + 3)) (a : Fin m → Obj β), P = Holds e a := by
  obtain ⟨q, b, hp⟩ := SigmaOne.packed h p
  obtain ⟨m, t, r, ht, hr⟩ := b.rud_truth h
  choose a j hj using fun i : Fin m => term_index h (ht i) i
  refine ⟨m, .comp r (fun i => .var (j i)), a, ?_⟩
  funext x y
  apply propext
  refine (hp ![x, y]).trans (exists_congr ?_)
  intro z
  have eq : (fun i => (args z x y a (j i)).val) = fun i => (t (![x, y], z) i).val := by
    funext i
    exact congrArg Subtype.val (hj i a rfl z x y).symm
  change q (![x, y], z) ↔ r.eval (fun i => (args z x y a (j i)).val) ≠ ∅
  rw [eq, hr]
  constructor
  · intro hq hz
    have hm : (∅ : ZFSet.{u}) ∈ truthFlag (q (![x, y], z)) := mem_truthFlag.2 ⟨rfl, hq⟩
    exact notMem_empty _ (hz ▸ hm)
  · intro hn
    by_contra hnq
    exact hn ((eq_empty _).2 fun _ hz => hnq (mem_truthFlag.1 hz).2)

theorem native (h : Order.IsSuccLimit β) (e : RudExpr (n + 3)) (a : Fin n → Obj β) :
    Native2 Mem (Holds e a) := by
  let data := fun w : (Fin 2 → Obj β) × Obj β => args w.2 (w.1 0) (w.1 1) a
  have hs : ∀ i, Simple (Bind (coords 2)) (fun w => data w i) := by
    intro i
    refine Fin.cases Term.last.simple (fun j => ?_) i
    refine Fin.cases (Term.coord 0).lift.simple (fun k => ?_) j
    refine Fin.cases (Term.coord 1).lift.simple (fun k => ?_) k
    exact (Term.param (a k)).simple
  refine SigmaOne.ex (p := fun w => (e.evalObj (data w)).val ≠ ∅)
    (.matrix (((e.simple hs).eq (Term.param (ops h).empty).simple).neg.congr ?_))
  intro w
  exact not_congr ⟨fun t => congrArg Subtype.val t, fun t => Subtype.ext t⟩

end MatrixTest

end OrdinalRecursion
