module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.MaskDelay
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityEvents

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

variable {h : IsSuccLimit β} {ℓ : Obj β → Obj β}
  {H P Q R B D Y r j i n k s : Obj β}

noncomputable def result (s : Bool) (u : Obj β) :=
  if s then snd (snd (snd u)) else fst (snd (snd u))

theorem simple_result (s : Bool) (y : Simple v a) :
    Simple v (fun g => result s (a g)) := by
  cases s
  · exact simple_fst (simple_snd (simple_snd y))
  · exact simple_snd (simple_snd (simple_snd y))

def Known (H m : Obj β) :=
  ∀ z, Mem z H → ¬ Mem (fst m) (fst (data z)) → Included (fst (data z)) (snd m)

theorem bounded_known (y : Simple v a) (n : Simple v b) :
    Bounded Mem v (fun g => Known (a g) (b g)) :=
  let D := simple_fst (simple_data (Term.last (v := v)).simple)
  y.ball (((simple_fst n.lift).mem D).neg.implies (bounded_included D (simple_snd n.lift)))

def Lost (i : Bool) (m z H : Obj β) :=
  Mem (fst m) (result i (data z)) ∧ Known H m

theorem bounded_lost (i : Bool) (u : Simple v a) (z : Simple v b) (y : Simple v c) :
    Bounded Mem v (fun g => Lost i (a g) (b g) (c g)) :=
  ((simple_fst u).mem (simple_result i (simple_data z))).conj (bounded_known y u)

noncomputable def masks (w : Obj β) := fst (data (fst w))

theorem simple_masks (u : Simple v a) : Simple v (fun g => masks (a g)) :=
  simple_fst (simple_data (simple_fst u))

variable (h : IsSuccLimit β) (W : Obj β)

def Withdraw (R : Obj β → Obj β → Prop) (i : Bool) (m w : Obj β) :=
  R (inc h (fst (fst w))) (snd w) ∧ w = pair (fst w) (snd w) ∧
    Mem (fst w) (snd w) ∧ Lost i m (fst w) (snd w)

theorem withdraw_reject {F : Obj β → Obj β → Prop}
    (p : Native2 Mem (fun n H => ¬ F n H)) (i : Bool) :
    Native2 Mem (fun m w => ¬ Withdraw h F i m w) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have u := (@Term.coord (Obj β) 2 1).simple
  have z := simple_fst u
  have y := simple_snd u
  have r := p.on_simple (simple_inc h (simple_fst z)) y
  have b := (u.eq (simple_pair z y)).conj ((z.mem y).conj
    (bounded_lost i (Term.coord 0).simple z y))
  exact (r.disj (.matrix b.neg)).congr fun _ => not_and_or.symm

def Prior (ℓ : Obj β → Obj β) (i : Bool) (H U : Obj β) :=
  ∀ z, Mem z H → ∀ x, Mem x U → Lost i (fst x) z (cut (inc h (fst z)) H) →
    Mem (snd x) (ℓ (pair z (cut (inc h (fst z)) H))) ∨
      Mem (snd x) (slice h W (fst (data z)) (fst x))

theorem prior_rejection (l : Delay h W ℓ) (i : Bool) (p : Simple v a) (u : Simple v b) :
    SigmaOne Mem v (fun g => ¬ Prior h W ℓ i (a g) (b g)) := by
  have z := (Term.last (v := v)).simple
  have x := (Term.last (v := Bind v)).simple
  have y := (Term.last (v := Bind (Bind v))).simple
  have f := simple_cut (simple_inc h (simple_fst z)) p.lift
  have g := l.native.on_simple (simple_pair z f).lift.lift y
  have r := bounded_lost i (simple_fst x) z.lift f.lift
  have S := simple_slice h (Term.param W).simple (simple_fst (simple_data z.lift)) (simple_fst x)
  have m := (((simple_snd x.lift).mem y).disj ((simple_snd x.lift).mem S.lift)).neg

  have b := (SigmaOne.matrix (u.lift.lift.mem_term .last)).conj
    ((SigmaOne.matrix r).conj ((g.conj (.matrix m)).ex))
  apply ((SigmaOne.matrix (p.lift.mem_term .last)).conj b.ex).ex.congr
  intro w
  constructor
  · rintro ⟨z, mz, x, mx, a, y, eq, no⟩ all
    exact no (Or.imp_left (fun m => eq ▸ m) (all z mz x mx a))
  · intro no
    unfold Prior at no
    push Not at no
    obtain ⟨z, mz, x, mx, a, b, c⟩ := no
    exact ⟨z, mz, x, mx, a, _, rfl, not_or.mpr ⟨b, c⟩⟩

noncomputable def mask (q : Obj β) := fst (snd (snd q))

def Blocked (ℓ : Obj β → Obj β) (i : Bool) (H q : Obj β) :=
  SectionOfCode h (fst (snd q)) (triple (tagSupport (fst q) W) (mask q) (snd (snd (snd q)))) ∨
    ¬ Prior h W ℓ i H (mask q)

theorem blocked_native (l : Delay h W ℓ) (i : Bool) :
    Native2 Mem (Blocked h W ℓ i) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have q := (@Term.coord (Obj β) 2 1).simple
  have u := simple_snd (simple_snd q)
  have y := simple_binary tagCode (simple_fst q) (Term.param W).simple
  have p := (FixedPoint.native h (universalTable_spec h)).on_simple (simple_fst (simple_snd q))
    (simple_triple y (simple_fst u) (simple_snd u))
  exact p.disj (prior_rejection h W l i (Term.coord 0).simple (simple_fst u))

end Report
end OrdinalRecursion.Splitting
