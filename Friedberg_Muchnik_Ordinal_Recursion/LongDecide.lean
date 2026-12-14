module

public import Friedberg_Muchnik_Ordinal_Recursion.LongFresh
public import Friedberg_Muchnik_Ordinal_Recursion.Lookup
public import Friedberg_Muchnik_Ordinal_Recursion.ShortSyntax

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Decision

universe u

variable {β : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {S R X Y : Γ → Obj β} {s : Obj β}

abbrev Rule (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Prop

noncomputable def solve (h : IsSuccLimit β) (l : CofBelow β) (s : Obj β) (A : Rule β) : Obj β :=
  lookup h (Marked.carrier h l) (Solves A s s)

theorem solves (h : IsSuccLimit β) (l : CofBelow β) (cs : Cut (projectum β) s)
    {A : Rule β} (a : LocalRule A) : Solves A s s (solve h l s A) := by
  obtain ⟨δ, d, rfl⟩ := (cut_iff h (projectum_le h) s).mp cs
  let S := point h (d.trans (l.proper h))
  have small : SmallRows S A := smallRows_of_bound d (fun _ t => t)
  obtain ⟨H, m⟩ := a.exists h l small d.le
  have v : Mem H (Marked.carrier h l) := m.in_carrier h l small d
  have eq : solve h l S A = H := lookup_eq h v m (fun _ _ p => p.unique h _ m)
  rw [show solve h l (point h (d.trans_le (projectum_le h))) A = H from eq]
  exact m

theorem simple_clean (s : Simple v S) (r : Simple v R) :
    Bounded Mem v (fun w => Clean (S w) (S w) (R w)) := by
  have z := (Term.last (v := v)).lift.lift
  have x := (Term.last (v := Bind v)).lift
  exact r.ball (s.lift.bex (s.lift.lift.bex (z.simple.eq (x.simple_pair .last))))

theorem simple_solve (h : IsSuccLimit β) (l : CofBelow β) (s : Simple v S) {A : Γ → Rule β}
    (a : Bounded Mem (Bind (Bind (Bind v))) (fun w =>
      A w.1.1.1 w.1.2 (cut w.1.2 w.1.1.2) w.2)) :
    Simple v (fun w => solve h l (S w) (A w)) := by
  refine Simple.lookup h (p := fun w => Solves (A w) (S w) (S w))
    (Term.param (Marked.carrier h l)).simple ?_
  have r := (Term.last (v := v)).lift.lift
  have x := (Term.last (v := Bind v)).lift
  exact (simple_clean s.lift Term.last.simple).conj
    (s.lift.ball (s.lift.lift.ball (Pairing.bounded_equiv (.rowAt r x .last) a)))

def First (s : Obj β) (P : Obj β → Prop) (x : Obj β) :=
  Mem x s ∧ P x ∧ ∀ y, Mem y x → ¬P y

theorem first_bounded {P : Γ → Obj β → Prop} (s : Simple v S) (x : Simple v X)
    (p : Bounded Mem v (fun w => P w (X w)))
    (q : Bounded Mem (Bind v) (fun w => P w.1 w.2)) :
    Bounded Mem v (fun w => First (S w) (P w) (X w)) :=
  (x.mem s).conj (p.conj (x.ball q.neg))

theorem first_of_exists (h : IsSuccLimit β) (cs : Cut (projectum β) s)
    {P : Obj β → Prop} (p : ∃ x, Mem x s ∧ P x) : ∃! x, First s P x := by
  obtain ⟨δ, d, rfl⟩ := (cut_iff h (projectum_le h) s).mp cs
  have a := d.trans_le (projectum_le h)
  let A := {i : Ordinal.{u} | ∃ t : i < δ, P (point h (t.trans a))}
  have ne : A.Nonempty := by
    obtain ⟨x, m, q⟩ := p
    obtain ⟨i, hi, rfl⟩ := (cut_iff h a.le _).mp m
    exact ⟨i, hi, q⟩
  have least {i : Ordinal.{u}} (t : i < δ) (u : P (point h (t.trans a))) : sInf A ≤ i :=
    csInf_le (s := A) ⟨0, fun _ _ => zero_le⟩ ⟨t, u⟩
  obtain ⟨t, u⟩ := csInf_mem ne
  refine ⟨point h (t.trans a), ⟨(point_mem h _ _).mpr t, u, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := (cut_iff h (t.trans a).le y).mp hy
    exact fun v => hj.not_ge (least (hj.trans t) v)
  · rintro y ⟨m, v, q⟩
    obtain ⟨j, hj, rfl⟩ := (cut_iff h a.le y).mp m
    exact (point_eq h _ _).mpr ((least hj v).eq_of_not_lt
      fun lt => q _ ((point_mem h _ _).mpr lt) u).symm

theorem First.unique (h : IsSuccLimit β) (cs : Cut (projectum β) s)
    {P : Obj β → Prop} {x y : Obj β} (a : First s P x) (b : First s P y) : x = y :=
  (first_of_exists h cs (P := P) ⟨x, a.1, a.2.1⟩).unique a b

end
end OrdinalRecursion.Long
