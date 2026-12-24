module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TransfiniteHistory

@[expose] public section

namespace OrdinalRecursion.Splitting.Transfinite

open Ordinal Order ZFSet Decision NativeRun High Eval

universe u
variable {β : Ordinal.{u}} {A B : ObjRel3 β} {D H F x y z : Obj β}

structure Selection (A B : ObjRel3 β) : Prop where
  reject : Native3 Mem (fun i H y => ¬ B i H y)
  read : ∀ i H w, B i H w → A i H (fst w)
  select : ∀ i H, (∃ y, A i H y) → ∃! w, B i H w

theorem select_step (h : IsSuccLimit β) (n : Strict3 Mem A) : ∃ B, Selection A B := by
  let T := fun x y : Obj β => A (fst x) (snd x) y
  have a : StrictGraph Mem T := by
    have c := @Term.coord (Obj β) 2
    refine SigmaTwo.subst_simple n (f := fun w : Fin 2 → Obj β => ![fst (w 0), snd (w 0), w 1]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases (simple_fst (c 0).simple) (fun j => ?_) i
    refine Fin.cases (simple_snd (c 0).simple) (fun k => ?_) j
    exact Fin.cases (c 1).simple (fun o => Fin.elim0 o) k
  obtain ⟨W, r, d, s⟩ := strict_select h a
  refine ⟨fun i H w => W (pair i H) w, ?_, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 3
    refine SigmaOne.subst_simple r (f := fun w : Fin 3 → Obj β => ![Eval.pair (w 0) (w 1), w 2]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases (simple_pair (c 0).simple (c 1).simple) (fun j => ?_) i
    exact Fin.cases (c 2).simple (fun k => Fin.elim0 k) j
  · intro i H w u
    simpa only [T, fst_pair, snd_pair] using d _ _ u
  · intro i H u
    apply s
    simpa only [T, fst_pair, snd_pair] using u

namespace Selection

variable (s : Selection A B)
include s

theorem unique (v : History B D H) (w : History B D F) : H = F := by
  induction D using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) generalizing H F with
  | h D ih =>
    apply v.1.ext w.1
    intro x y
    by_cases hx : Mem x D
    · have eq := ih x hx (v.restrict hx) (w.restrict hx)
      obtain ⟨a, ra, ea⟩ := v.2.2 x hx
      obtain ⟨b, rb, eb⟩ := w.2.2 x hx
      rw [← eq] at eb
      have ab := (s.select x _ ⟨_, s.read _ _ _ ea⟩).unique ea eb
      subst b
      exact ⟨fun r => v.1.unique ra r ▸ rb, fun r => w.1.unique rb r ▸ ra⟩
    · exact iff_of_false (fun r => hx (v.1.domain r)) (fun r => hx (w.1.domain r))

theorem single (v : Value B x y) (w : Value B x z) : y = z := by
  obtain ⟨H, a, e⟩ := v
  obtain ⟨F, b, g⟩ := w
  obtain rfl := s.unique a b
  exact (s.select x H ⟨_, s.read _ _ _ e⟩).unique e g

theorem reached (h : IsSuccLimit β) (l : kappa β ≤ sigmaOneCof β)
    (d : Cut (kappa β) D) (prev : ∀ x, Mem x D → ∃ w, Value B x w) :
    ∃! H, History B D H := by
  have t (x) (m : Mem x D) : ∃! w, Value B x w := by
    obtain ⟨w, a⟩ := prev x m
    exact ⟨w, a, fun _ b => s.single b a⟩
  obtain ⟨G, sh, g⟩ := short_graph h d (value_strict h s.reject) t
    (.inl (toZFSet_subset_toZFSet_iff.2 l d))
  have v : History B D G := by
    refine ⟨sh, d, fun x m => ?_⟩
    obtain ⟨y, r, H, v, a⟩ := g x m
    have e : cut x G = H := by
      obtain ⟨_, u, _⟩ := v.1
      rw [← u.cut_eq]
      apply Decision.cut_eq
      intro i mi z
      obtain ⟨j, q, u⟩ := g i (((isOrdinal_toZFSet _).mem d).isTransitive.mem_trans mi m)
      obtain ⟨k, w, _⟩ := v.2.2 i mi
      obtain rfl := s.single u (v.at w)
      exact ⟨fun p => sh.unique q p ▸ w, fun p => v.1.unique w p ▸ q⟩
    exact ⟨y, r, e ▸ a⟩
  exact ⟨G, v, fun _ b => s.unique b v⟩

theorem length (h : IsSuccLimit β) (l : kappa β ≤ sigmaOneCof β) :
    (TotalOn (kappa β) (History B) ∧ TotalOn (kappa β) (Value B)) ∨
    ∃ i H, History B i H ∧ (¬ ∃ y, A i H y) ∧
      (∀ j, Mem j i → (∃! G, History B j G) ∧ ∃! w, Value B j w) ∧
      (∀ j, Mem i j → ¬ ∃ G, History B j G) := by
  let S := {i : Obj β | Cut (kappa β) i ∧ ¬ ∃ w, Value B i w}
  by_cases bad : S.Nonempty
  · obtain ⟨i, ⟨d, f⟩, m⟩ := (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf).has_min S bad
    have t (j) (a : Mem j i) : ∃ w, Value B j w := by
      by_contra b
      exact m j ⟨(isOrdinal_toZFSet _).isTransitive.mem_trans a d, b⟩ a
    obtain ⟨H, v, _⟩ := s.reached h l d t
    refine .inr ⟨i, H, v, ?_, ?_, ?_⟩
    · intro q
      obtain ⟨w, u, _⟩ := s.select i H q
      exact f ⟨w, H, v, u⟩
    · intro j a
      obtain ⟨w, p⟩ := t j a
      exact ⟨⟨_, v.restrict a, fun _ e => s.unique e (v.restrict a)⟩,
        ⟨w, p, fun _ e => s.single e p⟩⟩
    · rintro j a ⟨G, b⟩
      obtain ⟨w, r, _⟩ := b.2.2 i a
      exact f ⟨_, b.at r⟩
  have t (i) (d : Cut (kappa β) i) : ∃ w, Value B i w :=
    Classical.byContradiction fun a => bad ⟨i, d, a⟩
  refine .inl ⟨fun i d => s.reached h l d
    (fun j m => t j ((isOrdinal_toZFSet _).isTransitive.mem_trans m d)), ?_⟩
  intro i d
  obtain ⟨w, v⟩ := t i d
  exact ⟨_, v, fun _ b => s.single b v⟩

end Selection

/-- A partial strict Σ₂ instruction has a unique run of certificates up to
κ or its first undefined step. Every proper history has native rejection. -/
theorem partial_run (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (n : Strict3 Mem A) :
    ∃ B, Selection A B ∧ Native2 Mem (fun i H => ¬ History B i H) ∧
      StrictGraph Mem (Value B) ∧
      ((TotalOn (kappa β) (History B) ∧ TotalOn (kappa β) (Value B)) ∨
       ∃ i H, History B i H ∧ (¬ ∃ y, A i H y) ∧
        (∀ j, Mem j i → (∃! G, History B j G) ∧ ∃! w, Value B j w) ∧
        (∀ j, Mem i j → ¬ ∃ G, History B j G)) := by
  obtain ⟨B, s⟩ := select_step h n
  exact ⟨B, s, history_rejection h s.reject, value_strict h s.reject,
    s.length h ((kappa_spec h).1.trans pc)⟩

end OrdinalRecursion.Splitting.Transfinite
