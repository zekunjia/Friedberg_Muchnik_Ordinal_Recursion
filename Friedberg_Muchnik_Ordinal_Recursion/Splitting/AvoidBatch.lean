module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.AvoidHistory

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order High Eval

universe u

variable {β μ : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x y r t s u e w H A B O Y N V z l : Γ → Obj β}

theorem simple_batch (i : Bool) (a : Simple v x) : Simple v (fun w => batch i (x w)) := by
  cases i
  · exact simple_fst a
  · exact simple_fst (simple_snd a)

theorem simple_action (a : Simple v x) : Simple v (fun w => action (x w)) :=
  simple_snd (simple_snd a)

theorem simple_block (a : Simple v x) : Simple v (fun w => block (x w)) :=
  simple_fst (simple_snd a)

theorem simple_offer (a : Simple v x) : Simple v (fun w => offer (x w)) :=
  simple_snd (simple_snd a)

theorem simple_input (a : Simple v x) : Simple v (fun w => input (x w)) :=
  simple_fst (simple_snd a)

theorem simple_output (a : Simple v x) : Simple v (fun w => output (x w)) :=
  simple_snd (simple_snd a)

theorem bounded_side (h : IsSuccLimit β) (i : Bool) (a : Simple v x) :
    Bounded Mem v (fun w => Side h i (x w)) :=
  (a.eq (Term.param (ops h).empty).simple).neg.conj
    ((simple_fst a).eq (Term.param (boolObj h i)).simple)

theorem bounded_previous (i : Bool) (s : Simple v H) (a : Simple v x) :
    Bounded Mem v (fun w => Previous i (H w) (x w)) :=
  s.bex (a.lift.mem (simple_batch i (simple_snd Term.last.simple)))

theorem bounded_live (i : Bool) (s : Simple v H) (a : Simple v x) :
    Bounded Mem v (fun w => Live i (H w) (x w)) :=
  a.ball (bounded_previous i s.lift Term.last.simple).neg

theorem bounded_protects (h : IsSuccLimit β) (i : Bool) (s : Simple v H)
    (a : Simple v x) (b : Simple v r) :
    Bounded Mem v (fun w => Protects h i (H w) (x w) (r w)) := by
  have g := simple_action (simple_snd b)
  have q := simple_output (simple_offer g)
  exact (bounded_side h i g).conj ((a.mem q).conj (bounded_live i s q))

theorem bounded_right (h : IsSuccLimit β) (s : Simple v H) (a : Simple v x) :
    Bounded Mem v (fun w => Right h (H w) (x w)) := by
  have q := bounded_protects h false s.lift a.lift Term.last.simple
  have g := bounded_protects h true s.lift.lift a.lift.lift Term.last.simple
  have b := simple_block (simple_action (simple_snd (Term.last (v := v)).simple))
  have d := simple_block (simple_action (simple_snd (Term.last (v := Bind v)).simple))
  exact s.bex (q.conj (s.lift.ball (g.implies (d.mem b.lift).neg)))

theorem bounded_assigned (h : IsSuccLimit β) (i : Bool) (s : Simple v H) (a : Simple v x) :
    Bounded Mem v (fun w => Assigned h i (H w) (x w)) := by
  have p := bounded_previous false s a
  have q := bounded_previous true s a
  have b := bounded_right h s a
  cases i
  · exact p.disj (q.neg.conj b.neg)
  · exact q.disj (p.neg.conj b)

theorem bounded_batches (h : IsSuccLimit β) (s : Simple v H) (a : Simple v A)
    (g : Simple v Y) : Bounded Mem v (fun w => Batches h (H w) (A w) (Y w)) := by
  have d (i) : Bounded Mem v (fun w => ∀ x, Mem x (batch i (Y w)) ↔
      Mem x (A w) ∧ Assigned h i (H w) x) := by
    have b := simple_batch i g
    have k := bounded_assigned h i s.lift Term.last.simple
    refine ((b.ball ((a.lift.mem_term .last).conj k)).conj
      (a.ball (k.implies (b.lift.mem_term .last)))).congr ?_
    intro w
    exact ⟨fun ⟨p, q⟩ x => ⟨p x, fun ⟨m, t⟩ => q x m t⟩,
      fun o => ⟨fun x => (o x).mp, fun x m t => (o x).mpr ⟨m, t⟩⟩⟩
  exact ((d false).conj (d true)).congr fun _ => by unfold Batches; rw [Bool.forall_bool]

theorem batches_exist (h : IsSuccLimit β) (A H : Obj β) :
    ∃ L R, ∀ a, Batches h H A (triple L R a) := by
  have d (i) := Bounded.separate (p := Assigned h i H)
    (bounded_assigned h i (Term.param H).simple (Term.coord 0).simple) A
  obtain ⟨L, p⟩ := d false
  obtain ⟨R, q⟩ := d true
  refine ⟨L, R, fun a i x => ?_⟩
  cases i
  · simpa only [batch, triple, fst_pair, Bool.false_eq_true, ite_false] using p x
  · simpa only [batch, triple, fst_pair, snd_pair, ite_true] using q x

theorem bounded_matches (h : IsSuccLimit β) (i : Bool)
    (a : Simple v u) (b : Simple v e) (c : Simple v r) :
    Bounded Mem v (fun w => Matches h i (u w) (e w) (r w)) := by
  have d := simple_action (simple_snd c)
  exact (bounded_side h i d).conj (((simple_block d).eq a).conj
    ((simple_fst (simple_offer d)).eq b))

theorem bounded_pending (h : IsSuccLimit β) (i : Bool) (a : Simple v u) (b : Simple v e)
    (c : Simple v H) (d : Simple v B) (f : Simple v Y) :
    Bounded Mem v (fun w => Pending h i (u w) (e w) (H w) (B w) (Y w)) := by
  have r := (Term.last (v := v)).simple
  have T := simple_offer (simple_action (simple_snd r))
  exact c.bex ((bounded_matches h i a.lift b.lift r).conj
    (((simple_input T).bex (d.lift.lift.mem_term .last)).conj
      ((simple_output T).ball (((simple_batch i f).lift.lift.mem_term .last).neg))))

theorem bounded_span (h : IsSuccLimit β) (i : Bool) (a : Simple v u) (b : Simple v e)
    (c : Simple v H) (d : Simple v l) :
    Bounded Mem v (fun w => Span h i (u w) (e w) (H w) (l w)) := by
  have r := (Term.last (v := v)).simple
  have t := simple_fst (Term.last (v := Bind v)).simple
  have m := bounded_matches h i a.lift.lift b.lift.lift Term.last.simple
  have s := d.ball (c.lift.bex (m.conj ((r.lift.mem t).disj (r.lift.eq t))))
  have z := simple_fst r
  have p := c.ball ((bounded_matches h i a.lift b.lift r).implies
    ((bounded_included z d.lift).conj (z.mem d.lift)))
  refine (s.conj p).congr ?_
  intro w
  constructor
  · rintro ⟨f, g⟩ x
    refine ⟨f x, ?_⟩
    rintro ⟨r, m, t, l | l⟩
    · exact (g r m t).1 x l
    · exact l.symm ▸ (g r m t).2
  · intro f
    refine ⟨fun x => (f x).mp, fun r m t => ?_⟩
    exact ⟨fun x l => (f x).mpr ⟨r, m, t, .inl l⟩,
      (f _).mpr ⟨r, m, t, .inr rfl⟩⟩

theorem span_exists (h : IsSuccLimit β) (hc : Collection β)
    (i : Bool) (u e H : Obj β) : ∃ l, Span h i u e H l := by
  have f : Native2 (@Mem β) (fun r y => fst r = y) :=
    .matrix ((simple_fst (Term.coord 0).simple).eq (Term.coord 1).simple)
  obtain ⟨B, b⟩ := hc _ f H (fun _ _ => ⟨_, rfl⟩)
  let D := (ops h).union B ⟨B.val.sUnion, (S_rudClosed β).sUnion B.property⟩
  let F := fun x => ∃ r, Mem r H ∧ Matches h i u e r ∧ (Mem x (fst r) ∨ x = fst r)
  have n : Bounded Mem (coords 1) (fun w => F (w 0)) := by
    have x := (@Term.coord (Obj β) 1 0).lift.simple
    have r := (Term.last (v := coords (α := Obj β) 1)).simple
    have t := simple_fst r
    exact (Term.param H).simple.bex ((bounded_matches h i (Term.param u).simple
      (Term.param e).simple r).conj ((x.mem t).disj (x.eq t)))
  obtain ⟨l, k⟩ := Bounded.separate (p := F) n D
  refine ⟨l, fun x => (k x).trans ⟨And.right, fun g => ⟨?_, g⟩⟩⟩
  obtain ⟨r, m, _, q⟩ := g
  obtain ⟨_, a, rfl⟩ := b r m
  apply ((ops h).union_spec _ _ _).mpr
  exact q.elim (fun j => .inr (ZFSet.mem_sUnion.mpr ⟨_, a, j⟩)) (fun j => .inl (j.symm ▸ a))

end OrdinalRecursion.Splitting.Avoid
