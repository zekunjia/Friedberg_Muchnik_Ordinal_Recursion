module

public import Friedberg_Muchnik_Ordinal_Recursion.Approximates.Table
public import Friedberg_Muchnik_Ordinal_Recursion.Issue.First
public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Result
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Certified
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ < projectum β}
  {L : ObjRel4 β} {P : ObjRel4 β} {C : ObjRel5 β}
  {z n G X Y W V j i a b t s B ν H F w u : Obj β}

open Issue.Engine

def Stops (E : Obj β → Obj β → Prop) (B y : Obj β) : Prop :=
  ∃ j b t U, TripleAt B j b t ∧ E b U ∧ Mem y U

theorem stops_native (e : Presentation E) : Native2 Mem (Stops E) := by
  have q := @Term.coord (Obj β) 2
  have j := (Term.last (v := coords (α := Obj β) 2)).lift.lift.lift
  have b := (Term.last (v := Bind (coords (α := Obj β) 2))).lift.lift
  have t := (Term.last (v := Bind (Bind (coords (α := Obj β) 2)))).lift
  have atSlot := bounded_tripleAt (q 0).lift.lift.lift.lift j b t
  exact ((SigmaOne.matrix atSlot).conj ((e.native.apply b .last).conj
    (.matrix (.mem (q 1).lift.lift.lift.lift .last)))).ex.ex.ex.ex

theorem native5_simple {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {a b c d f : Γ → Obj β} {R : ObjRel5 β} (n : Native5 Mem R)
    (ha : Simple v a) (hb : Simple v b) (hc : Simple v c)
    (hd : Simple v d) (hf : Simple v f) :
    SigmaOne Mem v (fun w => R (a w) (b w) (c w) (d w) (f w)) := by
  refine SigmaOne.subst_simple n (f := fun w => ![a w, b w, c w, d w, f w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact hf

abbrev Machine (h : IsSuccLimit β) (l : CofBelow β) (hk : κ < projectum β)
    (E U : Obj β → Obj β → Prop) := Issue.Engine h l hk.le (Issue.Event h κ E) U

variable (D : Machine h l hk E U)

def Fetch (z i Q s F : Obj β) : Prop :=
  ∃ d, Issue.token d = Q ∧ D.Result (Eval.pair i z) s d F

theorem fetch_native : Native5 Mem (Fetch D) := by
  have c := @Term.coord (Obj β) 5
  have d := Term.last (v := coords (α := Obj β) 5)
  have eq := (Issue.simple_token d.simple).eq (c 2).lift.simple
  exact ((SigmaOne.matrix eq).conj (D.result_native.on_simple
    (Eval.simple_pair (c 1).lift.simple (c 0).lift.simple) (c 3).lift.simple d.simple
    (c 4).lift.simple)).ex

theorem fetch_unique (e : Presentation E) {Q R : Obj β}
    (m : Fetch D z i Q s F) (n : Fetch D z i Q t R) : s = t ∧ F = R := by
  obtain ⟨d, r, b⟩ := m
  obtain ⟨a, g, c⟩ := n
  obtain rfl := Issue.event_token e (D.starts_info b.1).2 (D.starts_info c.1).2 (r.trans g.symm)
  exact D.result_unique b c

theorem fetch_total (e : Presentation E) {m data : Obj β}
    (ok : Issue.Permitted h κ i W m) :
    ∃ s F, Fetch D z i (Eval.quadruple i W m data) s F := by
  obtain ⟨k, c, v, _, _⟩ := Issue.event_exists h l e ok data
  obtain ⟨s, a, _⟩ := D.first (Eval.pair i z) v
  obtain ⟨F, r⟩ := D.result_total a (by rw [Issue.side_item, fst_pair])
  exact ⟨s, F, _, Issue.token_item _ _ _ _ _ _, r⟩

theorem fetch_fields {d m data : Obj β} (r : D.Result (Eval.pair i z) s d F)
    (e : Issue.token d = Eval.quadruple i W m data) :
    High.field 4 d = W ∧ High.field 1 d = m ∧ High.field 3 d = i := by
  obtain ⟨k, C, j, V, u, B, rfl, _⟩ := (D.starts_info r.1).2
  rw [Issue.token_item] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Eval.quadruple_eq.mp e
  exact ⟨Issue.request_item _ _ _ _ _ _, Issue.count_item _ _ _ _ _ _, Issue.side_item _ _ _ _ _ _⟩

structure Filter (h : IsSuccLimit β) (l : CofBelow β) (E : Obj β → Obj β → Prop)
    (R : ObjRel3 β) : Prop where
  strict : SigmaTwo Mem (coords 3) (fun w => R (w 0) (w 1) (w 2))
  verify : ∀ {μ} (hm : μ < projectum β) {F H : Obj β},
    InjectionTable (batch h l F) (point h (hm.trans_le (projectum_le h))) H → ∀ B,
    (∃! Y, R B F Y) ∧ ∀ Y, R B F Y ↔ ∀ y, Mem y Y ↔ Mem y (batch h l F) ∧ ¬Stops E B y

theorem filter_exists (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E) :
    ∃ R, Filter h l E R := by
  obtain ⟨V, t, eq⟩ := (stops_native e).strict_trace_test h l false
  refine ⟨fun B F Y => V B (batch h l F) Y, ?_, ?_⟩
  · have q := @Term.coord (Obj β) 3
    have b := t (q 0) (q 1) (q 2)
    refine b.subst_simple (f := fun w : Fin 3 → Obj β => ![w 0, batch h l (w 1), w 2]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (q 0).simple
    · exact simple_batch h l (q 1)
    · exact (q 2).simple
  · intro μ hm F H g B
    exact eq hm g B

theorem filter_exact {Q : Obj β} {R : ObjRel3 β} (f : Filter h l E R)
    (v : Fetch D z i Q s F) (B : Obj β) :
    (∃! Y, R B F Y) ∧ ∀ Y, R B F Y ↔ ∀ y, Mem y Y ↔ Mem y (batch h l F) ∧ ¬Stops E B y := by
  obtain ⟨d, _, r⟩ := v
  obtain ⟨μ, hm, eq⟩ := (cut_iff h (projectum_le h) _).mp
    (D.family.count_lt d (D.starts_info r.1).2)
  have g := D.batch_injection r
  rw [eq] at g
  exact f.verify hm g B

end

end OrdinalRecursion.Single
