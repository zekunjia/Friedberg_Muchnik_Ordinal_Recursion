module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Auxiliary

@[expose] public section

namespace OrdinalRecursion.Regular.Setting

open Ordinal Order ZFSet

universe u

variable {β : Ordinal.{u}} {s : Setting β} {i : Bool} {k e D z U V r : Obj β}
  {t : CofinalityIndex β}

def Correct (s : Setting β) (i : Bool) (e : Obj β) : Prop :=
  ∀ x, ¬ s.Output i x ↔ ∃ U V w,
    s.test ![e, x, U, V, w] ∧ H Mem (s.Output (!i)) U V

theorem Correct.forbidden (c : s.Correct i e) (d : s.Calm D) (n : s.names k e)
    (trace : ∀ x, Mem x z ↔ Mem x D ∧ s.Output (!i) x)
    (m : Mem r (s.marks t)) (a : High.field 0 r = D)
    (b : High.field 1 r = key s.h true i k z) : False := by
  obtain ⟨v, _, w, _, j, p | p⟩ := (s.ready m).2.2
  · exact Bool.false_ne_true ((key_eq s.h).mp (p.1.symm.trans b)).1
  · obtain ⟨_, rfl, eq, g⟩ := (key_eq s.h).mp (p.1.symm.trans b)
    have name := (s.named _ _).mpr ⟨_, w⟩
    rw [eq] at name
    have u := s.list.single _ _ _ name n
    obtain ⟨_, _, comp, x, hp, hn⟩ := p
    rw [u] at comp
    rw [a, g] at hp hn
    refine (c _).2 ⟨_, _, _, comp, ?_, ?_⟩ (d.added m a x)
    · intro y hy
      rcases hp y hy with q | old | new
      · exact ((trace y).mp q.2).2
      · exact s.already_output old
      · exact d.added m a new
    · intro y hy hit
      rcases hn y hy with q | rfl | out | reserve
      · exact q.2 ((trace y).mpr ⟨q.1, hit⟩)
      · exact d.missing _ hit
      · exact out (s.output_cut hit)
      · exact d.kept m a reserve hit

theorem tail (s : Setting β) (i : Bool) (t : CofinalityIndex β) (D U V : Obj β) :
    ∃ B F, (∀ x, Mem x B ↔ Mem x U ∧ Mem D x ∧ ¬ Already (s.history t) i x) ∧
      ∀ x, Mem x F ↔ Mem x V ∧ Mem D x ∧ Cut (projectum β) x := by
  have x := @Term.coord (Obj β) 1 0
  have m := Bounded.mem (R := Mem) (.param D) x
  have a := bounded_already i (Term.param (s.history t)).simple x.simple
  obtain ⟨B, b⟩ := Bounded.separate
    (p := fun x => Mem D x ∧ ¬ Already (s.history t) i x) (m.conj a.neg) U
  obtain ⟨F, f⟩ := Bounded.separate
    (p := fun x => Mem D x ∧ Cut (projectum β) x) (m.conj (Bounded.cut s.h s.projectum_lt.le x)) V
  exact ⟨B, F, b, f⟩

theorem support {j : Bool} (d : s.Calm D)
    (trace : ∀ x, Mem x z ↔ Mem x D ∧ s.Output j x) (q : H Mem (s.Output j) U V) :
    ∃ u T, Cut (projectum β) T ∧ ∀ t ≥ u, ∃ B F,
      Fits D T B F ∧ s.Free t D j B F ∧
      (∀ x, Mem x U → (Mem x D ∧ Mem x z) ∨ Already (s.history t) j x ∨ Mem x B) ∧
      (∀ x, Mem x V → (Mem x D ∧ ¬ Mem x z) ∨ x = D ∨
        ¬ Cut (projectum β) x ∨ Mem x F) := by
  obtain ⟨u, P, cp, up⟩ := s.auxiliary U j (.inl q.1)
  obtain ⟨v, N, cn, vn⟩ := s.auxiliary V j (.inr q.2)
  obtain ⟨T, ct, pt, nt⟩ := above s.h cp cn
  refine ⟨u, T, ct, ?_⟩
  intro t ht
  obtain ⟨B, F, b, f⟩ := s.tail j t D U V
  have yes (x : Obj β) (m : Mem x B) := q.1 x ((b x).mp m).1
  have no (x : Obj β) (m : Mem x F) := q.2 x ((f x).mp m).1
  refine ⟨B, F, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x m
    obtain ⟨p, e, notYet⟩ := (b x).mp m
    have xp := up _ p (s.output_cut (yes _ m)) (fun a => notYet (s.already_mono ht a))
    exact ⟨e, cut_trans ct xp pt, fun a => no _ a (yes _ m)⟩
  · intro x m
    obtain ⟨n, e, cx⟩ := (f x).mp m
    have xn := vn _ n cx (fun a => no _ m (s.already_output a))
    exact ⟨e, cut_trans ct xn nt⟩
  · exact fun x m a => no x m (s.already_output a)
  · intro w a m e
    exact ⟨fun x p k => d.kept m e k (yes _ p), fun x n g => no _ n (d.added m e g)⟩
  · intro x hx
    rcases compare s.h (s.output_cut (q.1 _ hx)) d.1 with lt | rfl | gt
    · exact .inl ⟨lt, (trace _).mpr ⟨lt, q.1 _ hx⟩⟩
    · exact (d.missing _ (q.1 _ hx)).elim
    · by_cases a : Already (s.history t) j x
      · exact .inr (.inl a)
      · exact .inr (.inr ((b x).mpr ⟨hx, gt, a⟩))
  · intro x hx
    by_cases cx : Cut (projectum β) x
    · rcases compare s.h cx d.1 with lt | eq | gt
      · exact .inl ⟨lt, fun a => q.2 _ hx ((trace _).mp a).2⟩
      · exact .inr (.inl eq)
      · exact .inr (.inr (.inr ((f x).mpr ⟨hx, gt, cx⟩)))
    · exact .inr (.inr (.inl cx))

end OrdinalRecursion.Regular.Setting

end
