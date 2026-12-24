module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.OrderedLabelSpec

@[expose] public section

namespace OrdinalRecursion.Splitting.Report.OrderData

open Order Ordinal

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} (L : OrderData h)
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {N B R T A : Γ → Obj β}

def hitSide (s : Bool) (n r a : Obj β) : Prop :=
  (L.Vote r a n ∧ ¬ L.Side (!s) a) ∨ (¬ L.Vote r a n ∧ ¬ L.Side s a)

def first (n b r a : Obj β) : Prop :=
  ∀ y, Mem y (L.pred a) → (L.Vote r y n ↔ L.Vote b y n)

def avoid (s : Bool) (n b r : Obj β) : Prop :=
  (∀ a, Mem a (L.pred b) → L.first n b r a → ¬ (L.Vote r a n ↔ L.Vote b a n) → ¬ L.hitSide s n r a) ∧
    (L.first n b r b → ¬ L.Vote r b n)

def off (s : Bool) (n : Obj β) (V : Obj β → Prop) (r : Obj β) : Prop :=
  ∃ a, Mem a (L.pred r) ∧ (∀ y, Mem y (L.pred a) → (L.Vote r y n ↔ V y)) ∧
    ¬ (L.Vote r a n ↔ V a) ∧ L.hitSide s n r a

private theorem test_iff {p q : Γ → Prop} (a : Bounded Mem v p) (b : Bounded Mem v q) :
    Bounded Mem v (fun w => p w ↔ q w) :=
  ((a.implies b).conj (b.implies a)).congr fun _ => iff_def.symm

theorem bounded_hit (s : Bool) (n : Simple v N) (r : Simple v R) (a : Simple v A) :
    Bounded Mem v (fun w => L.hitSide s (N w) (R w) (A w)) :=
  let z := L.vote_bounded r a n
  (z.conj (L.side_bounded (!s) a).neg).disj (z.neg.conj (L.side_bounded s a).neg)

theorem bounded_first (n : Simple v N) (b : Simple v B) (r : Simple v R) (a : Simple v A) :
    Bounded Mem v (fun w => L.first (N w) (B w) (R w) (A w)) :=
  (L.simple_pred a).ball (test_iff (L.vote_bounded r.lift Term.last.simple n.lift)
    (L.vote_bounded b.lift Term.last.simple n.lift))

theorem bounded_avoid (s : Bool) (n : Simple v N) (b : Simple v B) (r : Simple v R) :
    Bounded Mem v (fun w => L.avoid s (N w) (B w) (R w)) := by
  have a := (Term.last (v := v)).simple
  have z := test_iff (L.vote_bounded r.lift a n.lift) (L.vote_bounded b.lift a n.lift)
  exact ((L.simple_pred b).ball ((L.bounded_first n.lift b.lift r.lift a).implies
    (z.neg.implies (L.bounded_hit s n.lift r.lift a).neg))).conj
    ((L.bounded_first n b r b).implies (L.vote_bounded r b n).neg)

theorem bounded_off (s : Bool) (n : Simple v N) (t : Simple v T) (r : Simple v R) :
    Bounded Mem v (fun w => L.off s (N w) (fun a => Mem a (T w)) (R w)) := by
  have a := (Term.last (v := v)).simple
  have u := test_iff (L.vote_bounded r.lift a n.lift) (a.mem t.lift)
  have f := (L.simple_pred a).ball (test_iff (L.vote_bounded r.lift.lift Term.last.simple n.lift.lift)
    (Term.last.simple.mem t.lift.lift))
  exact (L.simple_pred r).bex (f.conj (u.neg.conj (L.bounded_hit s n.lift r.lift a)))

variable {s : Bool} {n : Obj β} {V : Obj β → Prop} {b r a : Obj β}

theorem hit_iff (x : L.Side s b) : L.hitSide s n r b ↔ L.Vote r b n :=
  ⟨fun q => q.elim And.left (fun e => (e.2 x).elim),
    fun w => .inl ⟨w, (L.exclusive b s x).2⟩⟩

theorem hit_other (u : ¬ L.hitSide s n r a) : L.hitSide (!s) n r a := by
  by_cases e : L.Vote r a n
  · have k : L.Side (!s) a := Classical.byContradiction fun q => u (.inl ⟨e, q⟩)
    exact .inl ⟨e, (L.exclusive _ _ k).2⟩
  · have k : L.Side s a := Classical.byContradiction fun q => u (.inr ⟨e, q⟩)
    exact .inr ⟨e, (L.exclusive _ _ k).2⟩

theorem spared (_ : L.Valid r) (c : ∀ a, Mem a (L.pred r) → (L.Vote r a n ↔ V a)) :
    ∀ s, ¬ L.off s n V r :=
  fun _ ⟨a, m, _, d, _⟩ => d (c a m)

theorem off_other (cr : L.Valid r) (no : ¬ L.off s n V r)
    (e : ¬ ∀ a, Mem a (L.pred r) → (L.Vote r a n ↔ V a)) : L.off (!s) n V r := by
  obtain ⟨i, p⟩ := not_forall.mp e
  obtain ⟨x, m, q, first⟩ := L.least r cr (fun a => ¬ (L.Vote r a n ↔ V a)) ⟨i, not_imp.mp p⟩
  have f (y) (p : Mem y (L.pred x)) : L.Vote r y n ↔ V y := not_not.mp (first y p)
  exact ⟨x, m, f, q, L.hit_other fun a => no ⟨x, m, f, q, a⟩⟩

theorem protects (cr : L.Valid r) (m : Mem b (L.pred r)) (side : L.Side s b)
    (c : ∀ a, Mem a (L.pred b) → (L.Vote b a n ↔ V a)) (yes : V b) (p : L.avoid s n b r) :
    ¬ L.off s n V r ∧ L.off (!s) n V r := by
  have cb := L.earlier b r cr m
  have fail (u : ∀ a, Mem a (L.pred b) → (L.Vote r a n ↔ V a)) : ¬ L.Vote r b n :=
    p.2 fun a i => (u a i).trans (c a i).symm
  have no : ¬ L.off s n V r := by
    rintro ⟨a, d, f, e, t⟩
    have ca := L.earlier a r cr d
    rcases L.compare a b ca cb with k|k|k
    · have l : L.first n b r a := fun y z => (f _ z).trans
        (c _ (L.trans _ _ _ cb z k)).symm
      exact p.1 a k l (fun g => e (g.trans (c _ k))) t
    · subst a
      exact fail f ((L.hit_iff side).mp t)
    · exact fail (fun y z => f y (L.trans _ _ _ ca z k)) ((f _ k).mpr yes)
  exact ⟨no, L.off_other cr no fun f => fail
    (fun y z => f y (L.trans _ _ _ cr z m))
    ((f b m).mpr yes)⟩

theorem safe (cr : L.Valid r) (m : Mem b (L.pred r)) (side : L.Side s b)
    (c : ∀ a, Mem a (L.pred b) → (L.Vote b a n ↔ V a)) (neg : ¬ V b) (no : ¬ L.off s n V r) :
    L.avoid s n b r := by
  constructor
  · intro a d f e t
    have u := L.trans _ _ _ cr d m
    have l (y) (z : Mem y (L.pred a)) := L.trans _ _ _ (L.earlier b r cr m) z d
    exact no ⟨a, u, fun y z => (f y z).trans (c y (l y z)),
      fun g => e (g.trans (c _ d).symm), t⟩
  · intro f y
    exact no ⟨b, m, fun x z => (f x z).trans (c _ z), fun e => neg (e.mp y),
      (L.hit_iff side).mpr y⟩

end OrdinalRecursion.Splitting.Report.OrderData
