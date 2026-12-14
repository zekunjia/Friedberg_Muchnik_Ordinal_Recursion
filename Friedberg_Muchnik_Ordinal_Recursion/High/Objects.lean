module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Restriction
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion.High

universe u

variable {β : Ordinal.{u}}

theorem simple_matrix {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {p : Obj β → Obj β → Obj β → Prop} (hp : Matrix3 p)
    {x y z : Γ → Obj β} (a : Simple v x) (b : Simple v y) (c : Simple v z) :
    Bounded Mem v (fun w => p (x w) (y w) (z w)) := by
  refine Bounded.subst_simple hp (f := fun w => ![x w, y w, z w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact a
  · exact b
  · exact c

def fstCode : RudExpr 1 := .overPairs (.sing (.var 0)) (.var 1)
def sndCode : RudExpr 1 := .overPairs (.sing (.var 0)) (.var 0)

noncomputable def fst (r : Obj β) : Obj β := fstCode.evalObj ![r]
noncomputable def snd (r : Obj β) : Obj β := sndCode.evalObj ![r]

theorem fst_pair (x y : Obj β) : fst (Eval.pair x y) = x := by
  apply Subtype.ext
  ext z
  simp [fst, fstCode, RudExpr.evalObj, RudExpr.mem_overPairs, RudExpr.eval, Eval.pair,
    ZFSet.pair_inj]

theorem snd_pair (x y : Obj β) : snd (Eval.pair x y) = y := by
  apply Subtype.ext
  ext z
  simp [snd, sndCode, RudExpr.evalObj, RudExpr.mem_overPairs, RudExpr.eval, Eval.pair,
    ZFSet.pair_inj]

/-- Read slot `n` of a right-nested pair by applying `snd` exactly `n` times, then `fst`.
Slots start at zero. The final tail is accessed separately, as in `tripleTail`.
The projections are rudimentary, so bounded formulas can inspect the code via `simple_field`. -/
noncomputable def field : ℕ → Obj β → Obj β
  | 0, x => fst x
  | n + 1, x => field n (snd x)

noncomputable def tripleTail (r : Obj β) := snd (snd r)

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β}

theorem unary (e : RudExpr 1) (hx : Simple v x) :
    Simple v (fun w => e.evalObj ![x w]) := by
  apply e.simple (a := fun w => ![x w])
  intro i
  rw [Subsingleton.elim i 0]
  exact hx

theorem simple_fst (hx : Simple v x) : Simple v (fun w => fst (x w)) := unary fstCode hx
theorem simple_snd (hx : Simple v x) : Simple v (fun w => snd (x w)) := unary sndCode hx

theorem simple_field (n : ℕ) (hx : Simple v x) : Simple v (fun w => field n (x w)) := by
  induction n generalizing x with
  | zero => exact simple_fst hx
  | succ n ih => exact ih (simple_snd hx)

theorem trans_pair {a b T : Obj β} (h : T.val.IsTransitive) (e : Mem (Eval.pair a b) T) :
    Mem a T ∧ Mem b T := by
  have t : ({a.val, b.val} : ZFSet) ∈ T.val :=
    h.mem_trans (ZFSet.mem_pair.2 (.inr rfl)) e
  exact ⟨h.mem_trans (ZFSet.mem_pair.2 (.inl rfl)) t,
    h.mem_trans (ZFSet.mem_pair.2 (.inr rfl)) t⟩

theorem irreflexive (x : Obj β) : ¬ Mem x x :=
  fun h => (lt_irrefl _) (ZFSet.rank_lt_of_mem h)

end OrdinalRecursion.High

end
