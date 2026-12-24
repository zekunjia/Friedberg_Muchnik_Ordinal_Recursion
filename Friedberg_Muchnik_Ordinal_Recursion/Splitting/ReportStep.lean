module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportDecisions
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Ready
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HighDisplaySize
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SmallTests

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

open Decision Schedule Splitting.Priority

variable {h : IsSuccLimit β} {L : Ballot h} {ℓ : Obj β → Obj β} {J : HighDisplay h}
  {H P Q R B D Y r j i n k s : Obj β}

variable (J : HighDisplay h) (L : Ballot h) (W : Obj β)

noncomputable def output (n H A D B P Q : Obj β) :=
  let T := votes L W n H A D P Q
  quadruple D T (losses L false n H A D B T) (losses L true n H A D B T)

def Bits (h : IsSuccLimit β) (_ x : Obj β) := diagonal h x

theorem bits_native : Native2 Mem (Bits h) :=
  (diagonal_native h).apply (.coord 1)

def Step (ℓ : Obj β → Obj β) (n H u : Obj β) :=
  ∃ A B P Q, J.stages n A ∧ Answers (Bits h) H (HighDisplay.ran h A) B ∧
    Answers (Blocked h W ℓ false) H (HighDisplay.ran h A) P ∧
    Answers (Blocked h W ℓ true) H (HighDisplay.ran h A) Q ∧
    u = output L W n H A (HighDisplay.ran h A) B P Q

theorem total (l : Delay h W ℓ) (n H : Obj β) (a : Cut (kappa β) n) :
    ∃ u, Step J L W ℓ n H u := by
  obtain ⟨A, s, _⟩ := J.total n a
  have r := J.small_ran _ _ s
  obtain ⟨B, b⟩ := answers h bits_native r H
  obtain ⟨P, p⟩ := answers h (blocked_native h W l false) r H
  obtain ⟨Q, q⟩ := answers h (blocked_native h W l true) r H
  exact ⟨_, A, B, P, Q, s, b, p, q, rfl⟩

theorem strict_step (l : Delay h W ℓ) (pc : projectum β ≤ sigmaOneCof β) :
    Strict3 Mem (Step J L W ℓ) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let v := coords (α := Obj β) 3
  have i := fun j => (@Term.coord (Obj β) 3 j).lift.lift.lift.lift.simple
  have A := (Term.last (v := v)).lift.lift.lift.simple
  have B := (Term.last (v := Bind v)).lift.lift.simple
  have P := (Term.last (v := Bind (Bind v))).lift.simple
  have Q := (Term.last (v := Bind (Bind (Bind v)))).simple
  have D := HighDisplay.simple_ran h A
  have T := simple_votes L W (i 0) (i 1) A D P Q
  have U := fun s => simple_losses L s (i 0) (i 1) A D B T
  have O := simple_pair D (simple_pair T (simple_pair (U false) (U true)))
  have a := J.whole.on_simple (i 0) A
  have b := (strict_answers h pc (bits_native (h := h))).on_simple (i 1) D B
  have g := fun s => strict_answers h pc (blocked_native h W l s)
  have p := (g false).on_simple (i 1) D P
  have q := (g true).on_simple (i 1) D Q
  exact (a.conj (b.conj (p.conj (q.conj (SigmaOne.matrix ((i 2).eq O)).strict)))).ex.ex.ex.ex

end Report
end OrdinalRecursion.Splitting
