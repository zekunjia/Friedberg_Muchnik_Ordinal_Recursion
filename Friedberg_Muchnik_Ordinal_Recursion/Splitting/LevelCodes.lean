module

public import Friedberg_Muchnik_Ordinal_Recursion.Addresses.Wide
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanWords

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L G K V R S T U W : Obj height.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})}
  {r k w s t : Γ → Obj height}

noncomputable def alphabet (L : Obj height.{u}) := productObj L (space limit proper)

def Code (L G R K V : Obj height.{u}) :=
  Mem (pair K V) (alphabet L) ∧
    ∃ y, Mem y rows ∧ RowAt G (pair K V) y ∧ Pairing.Reads alpha R K y

theorem code_exists (l : Included L rows) (g : InjectionTable (alphabet L) rows G)
    (m : Mem K L) (n : Mem V (space limit proper)) : ∃ R, Mem R rows ∧ Code L G R K V := by
  have e : Mem (pair K V) (alphabet L) := productObj_iff.mpr ⟨_, _, rfl, m, n⟩
  obtain ⟨y, my, a⟩ := g.1 _ e
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit proper.le _).mp (l _ m)
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit proper.le _).mp my
  have b := Pairing.code_lt_cardinal limit (alpha_card _ limit proper) omega_lt_alpha.le hi hj
  exact ⟨_, (cut_point limit (b.trans proper)).mpr b, e, _, my, a,
    (Pairing.reads_point limit _ _ _).mpr ⟨b, rfl⟩⟩

theorem Code.unique (g : InjectionTable (alphabet L) rows G)
    (a : Code L G R K V) (b : Code L G R U W) : K = U ∧ V = W := by
  obtain ⟨m, x, e, p, h⟩ := a
  obtain ⟨n, y, f, q, i⟩ := b
  exact pair_eq.mp ((g.2 _ m _ n _ e _ f p q).mpr (h.determines i).2)

theorem Code.width (a : Code L G R K V) : Included K R := by
  obtain ⟨_, _, _, _, i, _, m, n, _⟩ := a
  have d : K.val ⊆ R.val := by
    rw [← m, ← n]
    exact toZFSet_subset_toZFSet_iff.mpr (Pairing.fst_le i)
  exact fun _ e => d e

theorem bounded_code (L G : Obj height.{u}) (a : Simple v r) (b : Simple v k) (c : Simple v w) :
    Bounded Mem v (fun p => Code L G (r p) (k p) (w p)) := by
  have y := Term.last (v := v)
  have tests := Pairing.bounded_reads limit proper (Term.last (v := Bind (Bind v)))
    (Term.last (v := Bind v)).lift y.lift.lift
  have n := (tests.subst_last a.lift.lift).subst_last b.lift
  have u := simple_pair b c
  exact (u.mem (Term.param (alphabet L)).simple).conj ((Term.param rows).simple.bex
    (((simple_pair u.lift y.simple).mem (Term.param G).simple).conj n))

theorem bounded_next (a : Simple v s) (b : Simple v t) :
    Bounded Mem v (fun p => SuccessorGraph (s p) (t p)) :=
  ((Bounded.successor (Term.last (v := v)).lift Term.last).subst_last b.lift).subst_last a

theorem next_in_time (d : Mem S time) : Mem (Scale.step S) time := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).mp d
  rw [Scale.step_point]
  exact (cut_point limit _).mpr (omegaOne_limit.succ_lt hi)

theorem next_included (d : Mem U time) (a : Mem S U) (e : SuccessorGraph S T) : Included T U := by
  intro z m
  rcases e.2.2 _ m with rfl|b
  · exact a
  exact ((ZFSet.isOrdinal_toZFSet omegaOne).mem d).isTransitive.mem_trans b a

end OrdinalRecursion.Splitting.Friedman.Levels
