module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityWindows
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Ready
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Retirement

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Priority

open High Eval

variable (h : IsSuccLimit β) {R E : Obj β → Obj β → Prop} {ℓ : Obj β → Obj β}
  {i j k m n s t q r x y z P U H G : Obj β}

variable (W : Obj β)

def Check (ℓ : Obj β → Obj β) (n H p Y U w : Obj β) :=
  (fst (snd p) = zeroObj h ∧ Mem w (snd (snd p)) ∧ ¬ diagonal h w) ∨
  (fst (snd p) ≠ zeroObj h ∧ Mask W U ∧
    ¬ SectionOfCode h (snd (snd p)) (triple (tagSupport Y W) U w) ∧
    Compatible h ℓ n H (fst p) U)

def Ready (ℓ : Obj β → Obj β) (n H p Y U w : Obj β) :=
  Y = pair (fst Y) (snd Y) ∧ Version h H (fst (fst Y)) (snd Y) ∧ ¬ Named h H Y ∧
    Check h W ℓ n H p Y U w

noncomputable def event (p Y U : Obj β) := pair Y (pair (fst p) U)

variable (B : Windows h)

def Permit (y Y p v : Obj β) :=
  fst Y = pair (fst (fst Y)) (snd (fst Y)) ∧ Mem (snd (fst Y)) y ∧ ¬ B.Q (snd (fst Y)) p v

def Act (ℓ : Obj β → Obj β) (n H y Y p v U w a : Obj β) :=
  (¬ Current h H (fst (fst Y)) y ∧ a = reset h (fst (fst Y)) y) ∨
  (Current h H (fst (fst Y)) y ∧
    ((Permit h B y Y p v ∧ Ready h W ℓ n H p Y U w ∧ a = event p Y U) ∨
      (¬ (Permit h B y Y p v ∧ Ready h W ℓ n H p Y U w) ∧ a = (ops h).empty)))

def Step (E : Obj β → Obj β → Prop) (ℓ : Obj β → Obj β) (n H a : Obj β) :=
  Cut (kappa β) n ∧ ∃ z, E n z ∧
    ((¬ Cut (Approximation.tau β) (fst (fst (fst z))) ∧ a = (ops h).empty) ∨
      (Cut (Approximation.tau β) (fst (fst (fst z))) ∧ ∃ y,
        B.F (fst (fst (fst z))) n y ∧
        Act h W B ℓ n H y (fst z) (fst (fst (snd z))) (snd (fst (snd z)))
          (fst (snd (snd z))) (snd (snd (snd z))) a))

structure ListCodes (E : Obj β → Obj β → Prop) : Prop where
  strict : StrictGraph Mem E
  lists : ListsLevel (kappa β) E
  total : TotalOn (kappa β) E
  often : ∀ x b, Cut (kappa β) b → ∃ i, E i x ∧ Mem b i

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f g : Γ → Obj β}

private theorem rejected {a b c d e f g j k : Prop} :
    (¬ (a ∧ b ∧ c) ∨ (d ∧ (¬e ∨ f)) ∨ (¬ d ∧ (¬g ∨ j ∨ ¬k))) ↔
    ¬ (a ∧ b ∧ c ∧ ((d ∧ e ∧ ¬ f) ∨ (¬ d ∧ g ∧ ¬ j ∧ k))) := by
  by_cases h : d <;> simp only [h, not_true_eq_false, not_false_eq_true, true_and, false_and,
    false_or, or_false, not_and_or, not_not, or_assoc]

theorem failed (l : Delay h W ℓ) (u : Simple v a) (t : Simple v b) (p : Simple v c)
    (Y : Simple v d) (U : Simple v e) (w : Simple v f) :
    SigmaOne Mem v (fun z => ¬ Ready h W ℓ (a z) (b z) (c z) (d z) (e z) (f z)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have z := (simple_fst (simple_snd p)).eq (Term.param (zeroObj h)).simple
  have s := simple_snd (simple_snd p)
  have r := (sectionAt_native h).on_simple w w
  have k := (SigmaOne.matrix (w.mem s).neg).disj r
  have arg := simple_triple (simple_binary tagCode Y (Term.param W).simple) U w
  have q := (FixedPoint.native h (universalTable_spec h)).on_simple s arg
  have y := violation_native h l.native u t (simple_fst p) U
  have j := (SigmaOne.matrix (bounded_mask W U).neg).disj (q.disj y)
  have m := ((SigmaOne.matrix z).conj k).disj ((SigmaOne.matrix z.neg).conj j)
  have b := (Y.eq (simple_pair (simple_fst Y) (simple_snd Y))).conj
    ((bounded_version h t (simple_fst (simple_fst Y)) (simple_snd Y)).conj (bounded_named h t Y).neg)
  apply ((SigmaOne.matrix b.neg).disj m).congr
  intro x
  change (¬ (_ ∧ _ ∧ _) ∨ (_ ∧ (¬ _ ∨ diagonal h _)) ∨
    ((¬ _) ∧ (¬ _ ∨ SectionOfCode h _ _ ∨ ¬ _))) ↔ _
  exact rejected

theorem total_step (l : ListCodes E) (ℓ : Obj β → Obj β) (n H : Obj β)
    (c : Cut (kappa β) n) : ∃ a, Step h W B E ℓ n H a := by
  obtain ⟨z, t, _⟩ := l.total _ c
  let Y := fst z
  let k := fst (fst Y)
  by_cases b : Cut (Approximation.tau β) k
  · obtain ⟨y, g, _⟩ := B.total k n b c
    suffices ∃ a, Act h W B ℓ n H y Y (fst (fst (snd z))) (snd (fst (snd z)))
        (fst (snd (snd z))) (snd (snd (snd z))) a by
      obtain ⟨a, s⟩ := this
      exact ⟨a, c, z, t, .inr ⟨b, y, g, s⟩⟩
    by_cases u : Current h H k y
    · by_cases r : Permit h B y Y (fst (fst (snd z))) (snd (fst (snd z))) ∧
          Ready h W ℓ n H (fst (fst (snd z))) Y (fst (snd (snd z))) (snd (snd (snd z)))
      · exact ⟨_, .inr ⟨u, .inl ⟨r.1, r.2, rfl⟩⟩⟩
      · exact ⟨_, .inr ⟨u, .inr ⟨r, rfl⟩⟩⟩
    · exact ⟨_, .inl ⟨u, rfl⟩⟩
  · exact ⟨_, c, z, t, .inl ⟨b, rfl⟩⟩

theorem bad_permit (y : Simple v a) (Y : Simple v b) (p : Simple v c) (u : Simple v d) :
    SigmaOne Mem v (fun z => ¬ Permit h B (a z) (b z) (c z) (d z)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have k := simple_fst Y
  have j := simple_snd k
  have m := k.eq (simple_pair (simple_fst k) j)
  exact ((SigmaOne.matrix m.neg).disj ((SigmaOne.matrix (j.mem y).neg).disj
    (B.native.on_simple j p u))).congr fun _ => by simp only [Permit, not_and_or, not_not]

theorem strict_step (l : Delay h W ℓ) (e : ListCodes E) : Strict3 Mem (Step h W B E ℓ) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have c := @Term.coord (Obj β) 3
  have z := (Term.last (v := coords (α := Obj β) 3)).simple
  have y := (Term.last (v := Bind (coords (α := Obj β) 3))).simple
  have Y := simple_fst z
  have k := simple_fst (simple_fst Y)
  have p := simple_fst (simple_fst (simple_snd z))
  have v := simple_snd (simple_fst (simple_snd z))
  have U := simple_fst (simple_snd (simple_snd z))
  have w := simple_snd (simple_snd (simple_snd z))
  have b := failed h W l (c 0).lift.lift.simple (c 1).lift.lift.simple p.lift Y.lift U.lift w.lift
  have m := bad_permit h B y Y.lift p.lift v.lift
  have r := (SigmaTwo.rejection m).congr fun _ => not_not
  have s := (SigmaTwo.rejection b).congr fun _ => not_not
  have q := (c 2).lift.lift.simple.eq (simple_pair Y.lift (simple_pair (simple_fst p.lift) U.lift))
  have o := Bounded.eq (R := Mem) (c 2).lift (.param (ops h).empty)
  have bad := (m.disj b).congr fun _ => not_and_or.symm
  have j := (r.conj (s.conj (SigmaOne.matrix q).strict)).disj
    (bad.strict.conj (SigmaOne.matrix o).lift.strict)
  have u := bounded_current h (c 1).lift.lift.simple k.lift y
  have a := (c 2).lift.lift.simple.eq (simple_reset h k.lift y)
  have g := (SigmaOne.matrix (u.neg.conj a)).strict.disj ((SigmaOne.matrix u).strict.conj j)
  have d : Matrix3 (fun i _ _ : Obj β => Cut (Approximation.tau β) i) :=
    Bounded.cut h (tau_cap h) (.coord 0)
  have i := simple_matrix d k k k
  have t := (SigmaOne.matrix (i.neg.conj o)).strict.disj ((SigmaOne.matrix i).strict.conj
    ((B.strict.on_simple k.lift (c 0).lift.lift.simple y).conj g).ex)
  exact (SigmaOne.matrix (Bounded.cut h (Approximation.cap h) (c 0))).strict.conj
    (((e.strict.apply (c 0).lift .last).conj t).ex)

end Priority
end OrdinalRecursion.Splitting
