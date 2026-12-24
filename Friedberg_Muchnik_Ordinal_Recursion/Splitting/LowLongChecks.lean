module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongChoices

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y z u w₁ a : Γ → Obj β}

namespace Chart
variable (d : Chart h l)

theorem seen_test (p : Simple v x) (q : Simple v y) :
    Bounded Mem v (fun w => d.Seen (x w) (y w)) :=
  (Term.param (source h l)).simple.bex (Short.simple_row (st p.lift) q.lift Term.last.simple)

theorem chosen_test (p : Simple v x) (q : Simple v y) :
    Bounded Mem v (fun w => d.ChosenSide (x w) (y w)) :=
  ((p.eq (Term.param _).simple).conj (d.L.side_bounded false q)).disj
    ((p.eq (Term.param _).simple).conj (d.L.side_bounded true q))

theorem small_test (p : Simple v x) (q : Simple v y) (k : Simple v w₁) (b : Simple v z) (n : Simple v u) (r : Simple v a) :
    Bounded Mem v (fun w => d.SmallAt (x w) (y w) (w₁ w) (z w) (u w) (a w)) :=
  (simple_pair (d.sx k) (simple_pair (d.sy k) (simple_pair (d.sx b)
    (simple_pair (d.sy b) (simple_triple q n r))))).mem (sw p)

theorem safe_test (p : Simple v x) (b : Simple v y) (q : Simple v z) :
    Bounded Mem v (fun w => d.Safe (x w) (y w) (z w)) := by
  have t := (Term.param (v := v) (times h l)).simple
  have j := (Term.last (v := v)).simple.lift.lift
  have n := (Term.last (v := Bind v)).simple
  have i := simple_turn h l (sn p)
  have k := simple_stamp h l n.lift Term.last.simple i.lift.lift.lift
  have a := d.L.harm_bounded b.lift.lift.lift j k
  have u := d.small_test p.lift.lift.lift q.lift.lift.lift b.lift.lift.lift j n.lift Term.last.simple
  exact (d.L.simple_pred b).ball ((b.lift.mem (d.L.simple_pred Term.last.simple)).neg.implies (t.lift.ball
    ((n.mem (sn p.lift.lift)).neg.implies (t.lift.lift.ball (a.implies u)))))

theorem match_test (p : Simple v x) (b : Simple v y) (q : Simple v z) :
    Bounded Mem v (fun w => d.Match (x w) (y w) (z w)) :=
  (d.active_test (ss p) b).conj ((d.chosen_test (simple_turn h l (sn p)) b).conj
    ((d.seen_test p (d.L.simple_key b)).conj ((q.mem (ss p)).conj ((d.seen_test p q).conj
      (((simple_triple (d.sx b) (d.sy b) q).mem (sd p)).neg.conj ((d.L.bounded_turn b (sn p)).conj (d.safe_test p b q)))))))

theorem keep_test (p : Simple v x) (r : Simple v y) (b : Simple v z) (q : Simple v u) :
    Bounded Mem v (fun w => d.Keep (x w) (y w) (z w) (u w)) :=
  (d.match_test p b q).conj (d.small_test p q b b (sn p) r)

theorem vote_test (p : Simple v x) (r : Simple v y) (b : Simple v z) :
    Bounded Mem v (fun w => d.Vote (x w) (y w) (z w)) :=
  (ss p).bex (d.keep_test p.lift r.lift b.lift Term.last.simple)

theorem voted_test (p : Simple v x) (t : Simple v y) (b : Simple v z) :
    Bounded Mem v (fun w => d.Voted (x w) (y w) (z w)) :=
  (simple_triple (d.sx b) (d.sy b) t).mem (sv p)

theorem agreed_test (p : Simple v x) (b : Simple v y) :
    Bounded Mem v (fun w => d.Agreed (x w) (y w)) :=
  (d.L.simple_pred b).ball ((sn p.lift).ball
    ((d.voted_test p.lift.lift Term.last.simple (Term.last (v := v)).lift.simple).implies
      (d.L.vote_bounded b.lift.lift (Term.last (v := v)).lift.simple Term.last.simple)))

theorem agrees_test (p : Simple v x) (r : Simple v y) (b : Simple v z) :
    Bounded Mem v (fun w => d.Agrees (x w) (y w) (z w)) :=
  (d.L.simple_pred b).ball ((b.lift.mem (d.L.simple_pred Term.last.simple)).neg.implies ((d.vote_test p.lift r.lift Term.last.simple).implies
    (d.L.vote_bounded b.lift Term.last.simple (sn p.lift))))

theorem action_test (p : Simple v x) (r : Simple v y) (b : Simple v z) :
    Bounded Mem v (fun w => d.Action (x w) (y w) (z w)) := by
  have m := (ss p).bex (d.match_test p.lift b.lift Term.last.simple)
  have a := d.agreed_test p b
  have v := d.agrees_test p r b
  have t := (sn p).ball (d.voted_test p.lift Term.last.simple b.lift).neg
  have k := (d.seen_test p (d.L.simple_key b)).conj ((ss p).bex
    ((d.seen_test p.lift Term.last.simple).conj ((simple_triple (d.sx b.lift) (d.sy b.lift) Term.last.simple).mem (sq p.lift)).neg))
  exact (m.conj ((d.vote_test p r b).neg.conj (t.conj v))).disj
    ((d.active_test (ss p) b).conj ((d.L.code_bounded b).conj (a.conj (v.neg.disj k))))

theorem simple_side (b : Simple v x) (n : Simple v y) :
    Simple v (fun w => d.side (x w) (y w)) :=
  Long.simple_branch (d.L.code_bounded b)
    (Long.simple_branch ((simple_turn h l n).eq (Term.param _).simple)
      (Term.param _).simple (Term.param _).simple) (simple_turn h l n)

theorem protect_test (p : Simple v x) (r : Simple v y) (i : Simple v z) (q : Simple v u) :
    Bounded Mem v (fun w => d.Protect (x w) (y w) (z w) (u w)) :=
  ((simple_pair i q).mem (sh p)).disj ((i.eq (simple_turn h l (sn p))).conj
    ((ss p).bex ((ss p.lift).bex (d.keep_test p.lift.lift r.lift.lift
      (d.sr (Term.last (v := v)).lift.simple Term.last.simple) q.lift.lift))))

end Chart

end OrdinalRecursion.Splitting.LowLong
