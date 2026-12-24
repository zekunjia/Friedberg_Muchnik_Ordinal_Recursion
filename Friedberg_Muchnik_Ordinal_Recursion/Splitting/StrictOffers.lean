module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Positive

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Eval

def Offers (F G : Obj β → Prop) :=
  ∃ S, StrictGraph Mem S ∧ ∀ P, F P ↔ ∃ U, S P U ∧ G U

def Equivalent (F G : Obj β → Prop) := Offers F G ∧ Offers G F

def Together (F G : Obj β → Prop) (P : Obj β) :=
  ∃ U V, P = pair U V ∧ F U ∧ G V

variable {F G F' G' D : Obj β → Prop} (h : IsSuccLimit β)

theorem Offers.refl (F : Obj β → Prop) : Offers F F :=
  ⟨Eq, (show Native2 Mem Eq from .matrix (.eq (.coord 0) (.coord 1))).strict,
    fun x => ⟨fun a => ⟨x, rfl, a⟩, fun ⟨_, e, a⟩ => e.symm ▸ a⟩⟩

include h in
theorem Offers.trans (a : Offers F G) (b : Offers G G') : Offers F G' := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨S, s, r⟩ := a
  obtain ⟨T, t, e⟩ := b
  refine ⟨fun x y => ∃ z, S x z ∧ T z y,
    ((s.apply (Term.coord 0).lift .last).conj (t.apply .last (Term.coord 1).lift)).ex, ?_⟩
  intro x
  rw [r]
  constructor
  · rintro ⟨z, m, k⟩
    obtain ⟨y, g, u⟩ := (e z).mp k
    exact ⟨y, ⟨z, m, g⟩, u⟩
  · rintro ⟨y, ⟨z, m, g⟩, u⟩
    exact ⟨z, m, (e z).mpr ⟨y, g, u⟩⟩

include h in
theorem Equivalent.trans (a : Equivalent F G) (b : Equivalent G G') : Equivalent F G' :=
  ⟨a.1.trans h b.1, b.2.trans h a.2⟩

theorem together_pair {x y : Obj β} : Together F G (pair x y) ↔ F x ∧ G y := by
  refine ⟨?_, fun a => ⟨x, y, rfl, a⟩⟩
  rintro ⟨u, v, e, d⟩
  obtain ⟨rfl, rfl⟩ := pair_eq.mp e
  exact d

include h in
theorem Offers.together (a : Offers F F') (b : Offers G G') :
    Offers (Together F G) (Together F' G') := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨S, s, r⟩ := a
  obtain ⟨T, t, e⟩ := b
  refine ⟨fun x y => ∃ u v p q, x = pair u v ∧ y = pair p q ∧ S u p ∧ T v q, ?_, ?_⟩
  · let k := coords (α := Obj β) 2
    have i := @Term.coord (Obj β) 2
    have u := (Term.last (v := k)).lift.lift.lift
    have v := (Term.last (v := Bind k)).lift.lift
    have p := (Term.last (v := Bind (Bind k))).lift
    have c := (i 0).lift.lift.lift.lift.simple.eq (simple_pair u.simple v.simple)
    have d := (i 1).lift.lift.lift.lift.simple.eq (simple_pair p.simple Term.last.simple)
    exact ((SigmaOne.matrix c).strict.conj ((SigmaOne.matrix d).strict.conj
      ((s.apply u p).conj (t.apply v .last)))).ex.ex.ex.ex
  · intro x
    constructor
    · rintro ⟨u, v, rfl, f, g⟩
      obtain ⟨p, sp, fp⟩ := (r u).mp f
      obtain ⟨q, tq, gq⟩ := (e v).mp g
      exact ⟨_, ⟨u, v, p, q, rfl, rfl, sp, tq⟩, together_pair.mpr ⟨fp, gq⟩⟩
    · rintro ⟨_, ⟨u, v, p, q, rfl, rfl, sp, tq⟩, yes⟩
      obtain ⟨fp, gq⟩ := together_pair.mp yes
      exact together_pair.mpr ⟨(r u).mpr ⟨p, sp, fp⟩, (e v).mpr ⟨q, tq, gq⟩⟩

theorem positive_join_iff (P : Obj β) :
    positive (join h F G) P ↔ ValidTags h P ∧
      positive F (slice (zeroObj h) P) ∧ positive G (slice (oneObj h) P) := by
  constructor
  · intro g
    obtain ⟨v, a, b⟩ := (join_supports h P (ops h).empty).mp
      ((H.empty_right (ops h).empty_spec (join h F G) P).mpr g)
    exact ⟨v, a.1, b.1⟩
  · rintro ⟨v, a, b⟩ z mz
    rcases v z mz with y | y
    · obtain ⟨x, m, rfl⟩ := mem_tagSupport.mp y
      exact (join_zero h x).mpr (a x m)
    · obtain ⟨x, m, rfl⟩ := mem_tagSupport.mp y
      exact (join_one h x).mpr (b x m)

theorem positive_join_equivalent (F G : Obj β → Prop) :
    Equivalent (positive (join h F G)) (Together (positive F) (positive G)) := by
  have i := @Term.coord (Obj β) 2
  constructor
  · refine ⟨fun P Q => ValidTags h P ∧ Q = pair (slice (zeroObj h) P) (slice (oneObj h) P),
      (SigmaOne.matrix ((bounded_validTags h (i 0).simple).conj ((i 1).simple.eq
        (simple_pair (simple_slice _ (i 0).simple) (simple_slice _ (i 0).simple))))).strict, ?_⟩
    intro P
    rw [positive_join_iff]
    exact ⟨fun ⟨v, y⟩ => ⟨_, ⟨v, rfl⟩, together_pair.mpr y⟩,
      fun ⟨_, ⟨v, eq⟩, y⟩ => ⟨v, together_pair.mp (eq ▸ y)⟩⟩
  · refine ⟨fun P Q => ∃ U V, P = pair U V ∧
      Join Mem Q (tagSupport (zeroObj h) U) (tagSupport (oneObj h) V), ?_, ?_⟩
    · have u := (Term.last (v := coords (α := Obj β) 2)).lift
      have v := Term.last (v := Bind (coords (α := Obj β) 2))
      have y := (i 1).lift.lift
      have a := simple_tagSupport (zeroObj h) u.simple
      have b := simple_tagSupport (oneObj h) v.simple
      have q := (a.ball (.mem .last y.lift)).conj ((b.ball (.mem .last y.lift)).conj
        (.ball y ((a.lift.mem_term .last).disj (b.lift.mem_term .last))))
      exact (SigmaOne.matrix ((i 0).lift.lift.simple.eq
        (simple_pair u.simple v.simple) |>.conj q)).ex.ex.strict
    · intro P
      constructor
      · rintro ⟨U, V, rfl, a, b⟩
        refine ⟨_, ⟨U, V, rfl, (ops h).join _ _⟩, fun x m => ?_⟩
        rcases ((ops h).union_spec _ _ _).mp m with z | z
        · obtain ⟨y, r, rfl⟩ := mem_tagSupport.mp z
          exact (join_zero h y).mpr (a y r)
        · obtain ⟨y, r, rfl⟩ := mem_tagSupport.mp z
          exact (join_one h y).mpr (b y r)
      · rintro ⟨_, ⟨U, V, rfl, a, b, _⟩, q⟩
        exact together_pair.mpr ⟨fun y m => (join_zero h y).mp
          (q _ (a _ (mem_tagSupport.mpr ⟨y, m, rfl⟩))), fun y m => (join_one h y).mp
          (q _ (b _ (mem_tagSupport.mpr ⟨y, m, rfl⟩)))⟩

theorem offers_iff (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem F) (b : Native1 Mem G) :
    Offers (positive F) (positive G) ↔ Strong Mem (join h D F) (join h D G) :=
  (strong_join_iff_positive h n m wk a b).symm.trans (join_le_join_left_iff h).symm

end OrdinalRecursion.Splitting
