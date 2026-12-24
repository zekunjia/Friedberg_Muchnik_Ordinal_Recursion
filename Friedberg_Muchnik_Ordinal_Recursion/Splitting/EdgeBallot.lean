module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.EdgeMessages
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Ballot
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.EdgeOrder

namespace OrdinalRecursion.Splitting.Report.Edge

@[expose] public section

open Ordinal Order Pairing High Outer

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β}
  (d : Blocks h (kappa β)) {x y z b m j n r : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X Y Z : Γ → Obj β}

noncomputable def base : Ballot h where
  Valid := d.Valid
  pred := pred d
  Code := Code d
  Side := Side d
  key := key d
  Vote := Vote d
  Harm := Prior d
  valid_bounded := d.valid_bounded
  simple_pred := simple_pred d
  code_bounded := bounded_code d
  side_bounded := fun s => bounded_side d s
  simple_key := simple_key d
  vote_bounded := bounded_vote d
  harm_bounded := bounded_prior d
  compare := fun _ _ => compare d
  earlier := fun _ _ _ p => ((earlier d).mp p).1
  trans := fun _ _ _ => trans d
  least := least d
  exclusive := exclusive d
  extra := d.box
  Turn := Turn d
  bounded_turn := bounded_turn d
  cofinal := cofinal d

def Local (i : Bool) (b x n : Obj β) :=
  Side d i b ∧ Forecast (base d) (Vote d b) (Error d b) i x n

def Harm (b x n : Obj β) :=
  (Mem (fst x) (fst b) ∧ Prior d b x n) ∨
    (fst x = fst b ∧ Code d x ∧ (Local d false b x n ∨ Local d true b x n))

theorem bounded_local (i : Bool) (b : Simple v X) (x : Simple v Y) (n : Simple v Z) :
    Bounded Mem v (fun w => Local d i (X w) (Y w) (Z w)) := by
  have a := (Term.last (v := v)).lift.simple
  have p : Test v (fun w => Vote d (X w)) := bounded_vote d b.lift.lift a Term.last.simple
  have q : Test v (fun w => Error d (X w)) := bounded_error d b.lift.lift a Term.last.simple
  exact (bounded_side d i b).conj (bounded_forecast (base d) d.a.previous.1 i p q x n)

theorem bounded_harm (b : Simple v X) (x : Simple v Y) (n : Simple v Z) :
    Bounded Mem v (fun w => Harm d (X w) (Y w) (Z w)) :=
  (((simple_fst x).mem (simple_fst b)).conj (bounded_prior d b x n)).disj
    (((simple_fst x).eq (simple_fst b)).conj ((bounded_code d x).conj
      ((bounded_local d false b x n).disj (bounded_local d true b x n))))

noncomputable def ballot : Ballot h :=
  { base d with Harm := Harm d, harm_bounded := bounded_harm d }

variable {V R E : Obj β → Obj β → Prop}

theorem exact_previous (p : Exact d V R E b) (v : Permitted (ballot d) V)
    (m : fst r = fst b) (c : Code d r) (a t : Obj β) (u : Mem a (pred d r))
    (ct : Cut (kappa β) t) : Vote d b a t ↔ V a t := by
  obtain ⟨va, l⟩ := (earlier d).mp u
  rcases l with q | ⟨q, f, _⟩
  · exact p.votes _ _ va (m ▸ q) ct
  have no : ¬ Mem (fst a) (fst b) := by rw [q, m]; exact ZFSet.mem_irrefl _
  refine iff_of_false (fun w => no w.1) ?_
  intro w
  rcases (v a t w).2 with s | s
  · exact (exclusive d a false s).1 (f c)
  · exact (exclusive d a true s).1 (f c)

theorem exact_scheduled (p : Exact d V R E b) (v : Permitted (ballot d) V)
    (m : Mem x (pred d b)) (c : Cut (kappa β) n) (t : Turn d b n) : Vote d b x n ↔ V x n := by
  obtain ⟨vx, l⟩ := (earlier d).mp m
  rcases l with q | ⟨q, _⟩
  · exact p.votes _ _ vx q c
  have no : ¬ Mem (fst x) (fst b) := by rw [q]; exact ZFSet.mem_irrefl _
  refine iff_of_false (fun w => no w.1) ?_
  intro w
  have u : Turn d x n := (v x n w).1
  exact different d m ((coordinates d vx).2.2.trans
    ((congrArg₂ Eval.pair q (u.symm.trans t)).trans (coordinates d p.valid).2.2.symm))

end
end OrdinalRecursion.Splitting.Report.Edge
