module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Collection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ShortTrace
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Approximation

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

theorem collect (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β) (s : Small A) :
    LocalCollection.Collects A := by
  intro E n t
  let _ : Nonempty (Obj β) := ⟨A⟩
  obtain ⟨D, G, d, tot, inj⟩ := s
  obtain ⟨δ, l, rfl⟩ := (cut_iff h (projectum_le h) _).mp d
  let Q i x := Mem x A ∧ RowAt G x i
  let R i y := (∃ x, Q i x ∧ E x y) ∨ ¬ ∃ x, Mem x A ∧ RowAt G x i
  have q := @Term.coord (Obj β) 2
  have p := (Bounded.mem (R := Mem) (Term.last (v := coords (α := Obj β) 2))
    (.param A)).conj (.rowAt (.param G) .last (q 0).lift)
  have r : Native2 Mem R :=
    ((SigmaOne.matrix p).conj (n.apply .last (q 1).lift)).ex.disj
      (.matrix ((Term.param A).simple.bex (.rowAt (.param G) .last (q 0).lift)).neg)
  obtain ⟨B, b⟩ := proper_native_collection h (l.trans_le pc) r (fun i _ => by
    by_cases v : ∃ x, Q i x
    · obtain ⟨x, p⟩ := v
      obtain ⟨y, a⟩ := t x p.1
      exact ⟨_, .inl ⟨x, p, a⟩⟩
    exact ⟨A, .inr v⟩)
  refine ⟨B, fun x m => ?_⟩
  obtain ⟨i, ci, f⟩ := tot x m
  obtain ⟨y, my, a⟩ := b i ci
  obtain ⟨z, ⟨l, g⟩, e⟩ := a.resolve_right (not_not.mpr ⟨x, m, f⟩)
  obtain rfl := (inj _ l _ m i ci i ci g f).mpr rfl
  exact ⟨_, my, e⟩

def Answers (R : Obj β → Obj β → Prop) (q A T : Obj β) :=
  Small A ∧ (∀ x, Mem x A → Mem x T → R q x) ∧
    ¬ ∃ x, Mem x A ∧ ¬ Mem x T ∧ R q x

variable {R : Obj β → Obj β → Prop} {q T : Obj β}

theorem Answers.correct (g : Answers R q A T) (m : Mem x A) : Mem x T ↔ R q x :=
  ⟨g.2.1 x m, fun a => by_contra fun b => g.2.2 ⟨x, m, b, a⟩⟩

theorem answers (h : IsSuccLimit β) (n : Native2 Mem R) (s : Small A) (q : Obj β) :
    ∃ T, Answers R q A T := by
  obtain ⟨T, t⟩ := s.trace h (n.apply (.param q) (.coord 0))
  exact ⟨T, s, fun x _ a => ((t x).mpr a).2, fun ⟨x, m, b, a⟩ => b ((t x).mp ⟨m, a⟩)⟩

theorem strict_answers (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (n : Native2 Mem R) : Strict3 Mem (Answers R) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have i := @Term.coord (Obj β) 3
  have p := n.apply (i 0).lift .last
  have u := (Bounded.mem (R := Mem) .last (i 2).lift).neg
  have b := bounded_forall_on h ((small_native h).apply (i 1))
    (fun _ s => collect h pc s) (i 1) ((SigmaOne.matrix u).disj p)
  have e := (SigmaOne.matrix (Bounded.mem .last (i 1).lift)).conj
    ((SigmaOne.matrix u).conj p)
  apply (b.strict.conj (.rejection e.ex)).congr
  intro z
  simp only [Answers, or_iff_not_imp_left, not_not, and_assoc]

end Report
end OrdinalRecursion.Splitting
