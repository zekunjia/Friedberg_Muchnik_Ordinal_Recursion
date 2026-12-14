module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Enrollment
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.SmallView
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Instruction

@[expose] public section

namespace OrdinalRecursion.Schedule

open Order Ordinal Decision TableCheck Single

universe u
variable {β : Ordinal.{u}} {E P : Obj β → Obj β → Prop}
  {d H G J i x r : Obj β} (h : IsSuccLimit β) (l : CofBelow β)

structure Projection (P : Obj β → Obj β → Prop) : Prop where
  test : Bounded Mem (coords 2) (fun w => P (w 0) (w 1))
  single : ∀ X u v, P X u → P X v → u = v

def View (h : IsSuccLimit β) (l : CofBelow β) (E P : Obj β → Obj β → Prop)
    (d H G : Obj β) : Prop :=
  (RelationOn d (projectumObj h l) H ∧ Covered d (projectumObj h l) H) ∧
  (RelationOn d (pool h l) G ∧ Covered d (pool h l) G) ∧
  ¬∃ i x r, Prior E H i x ∧ RowAt G i r ∧ ¬ P x r

theorem Projection.apply (p : Projection P)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}
    (a : Term v x) (b : Term v y) : Bounded Mem v (fun w => P (x w) (y w)) := by
  refine p.test.subst (f := fun w => ![x w, y w]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases a (fun j => ?_) i
  exact Fin.cases b (fun z => Fin.elim0 z) j

theorem view_strict (e : Presentation E) (p : Projection P) :
    Strict3 Mem (View h l E P) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c := @Term.coord (Obj β) 3
  have i := Term.last (v := coords (α := Obj β) 3)
  have x := Term.last (v := Bind (coords (α := Obj β) 3))
  have a := (bounded_relationOn (c 0) (.param (projectumObj h l)) (c 1)).conj
    (covered_bounded (c 0) (.param (projectumObj h l)) (c 1))
  have b := (bounded_relationOn (c 0) (.param (pool h l)) (c 2)).conj
    (covered_bounded (c 0) (.param (pool h l)) (c 2))
  have err := ((prior_native e).apply (c 1).lift.lift.lift i.lift.lift x.lift).conj
    (.matrix ((Bounded.rowAt (c 2).lift.lift.lift i.lift.lift .last).conj
      (p.apply x.lift .last).neg))
  exact (SigmaOne.strict (.matrix a)).conj ((SigmaOne.strict (.matrix b)).conj
    (.rejection err.ex.ex.ex))

theorem View.prior (e : Presentation E) (v : View h l E P d H G)
    (hi : Mem i d) : ∃ x, Prior E H i x := by
  obtain ⟨k, hk, y⟩ := v.1.2 _ hi
  obtain ⟨x, hx, _⟩ := e.total _ hk
  exact ⟨x, k, y, hx⟩

theorem View.value (v : View h l E P d H G)
    (a : Prior E H i x) (b : RowAt G i r) : P x r :=
  Classical.byContradiction fun q => v.2.2 ⟨i, x, r, a, b, q⟩

theorem View.row (p : Projection P) (v : View h l E P d H G)
    (a : Prior E H i x) (hi : Mem i d) : RowAt G i r ↔ P x r := by
  obtain ⟨y, _, u⟩ := v.2.1.2 _ hi
  exact ⟨v.value h l a, fun b => p.single _ _ _ (v.value h l a u) b ▸ u⟩

theorem clean_ext {D C : Obj β} (g : RelationOn D C G) (j : RelationOn D C J)
    (eq : ∀ i r, RowAt G i r ↔ RowAt J i r) : G = J := by
  apply obj_ext
  intro z
  constructor
  · intro hz
    obtain ⟨i, _, r, _, rfl⟩ := g z hz
    exact (eq i r).1 hz
  · intro hz
    obtain ⟨i, _, r, _, rfl⟩ := j z hz
    exact (eq i r).2 hz

theorem View.unique (e : Presentation E) (p : Projection P)
    (v : View h l E P d H G) (u : View h l E P d H J) : G = J := by
  apply clean_ext v.2.1.1 u.2.1.1
  intro i r
  by_cases hi : Mem i d
  · obtain ⟨x, a⟩ := v.prior h l e hi
    rw [v.row h l p a hi, u.row h l p a hi]
  exact iff_of_false (fun a => hi (v.2.1.1.row a).1) (fun a => hi (u.2.1.1.row a).1)

theorem view_exists (e : Presentation E) (p : Projection P) {n : StrictCofinalityIndex β}
    (c : RelationOn (obj h n) (projectumObj h l) H ∧ Covered (obj h n) (projectumObj h l) H)
    (one : ∀ i x y, Prior E H i x → Prior E H i y → x = y)
    (all : ∀ i x, Prior E H i x → ∃ r, Mem r (pool h l) ∧ P x r) :
    ∃ G, View h l E P (obj h n) H G := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  let R := fun i r => ∃ x, Prior E H i x ∧ P x r
  have t := @Term.coord (Obj β) 2
  have strict : StrictGraph Mem R :=
    (((prior_native e).apply (.param H) (t 0).lift .last).conj
      (.matrix (p.apply .last (t 1).lift))).ex.strict
  have unique : ∀ i r s, R i r → R i s → r = s := by
    rintro i r s ⟨x, a, b⟩ ⟨y, u, v⟩
    exact p.single _ _ _ b (one i y x u a ▸ v)
  have tot (i) (hi : Cut n.val i) : ∃ r, Mem r (pool h l) ∧ R i r := by
    obtain ⟨k, hk, m⟩ := c.2 _ hi
    obtain ⟨x, hx, _⟩ := e.total _ hk
    have a : Prior E H i x := ⟨k, m, hx⟩
    obtain ⟨r, hr, z⟩ := all _ _ a
    exact ⟨r, hr, x, a, z⟩
  have t' : TotalOn n.val R := by
    intro i hi
    obtain ⟨r, _, m⟩ := tot i hi
    exact ⟨r, m, fun s z => unique _ _ _ z m⟩
  have small : ∀ i r, Cut n.val i → R i r → Mem r (pool h l) := by
    intro i r hi a
    obtain ⟨s, hs, m⟩ := tot i hi
    exact unique _ _ _ m a ▸ hs
  obtain ⟨G, d, g⟩ := pool_table h l n.property strict t' small
  refine ⟨G, c, ⟨d, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨r, hr, m⟩ := tot i hi
    exact ⟨r, hr, (g _ _).2 ⟨hi, m⟩⟩
  · rintro ⟨i, x, r, a, b, no⟩
    obtain ⟨_, y, u, v⟩ := (g _ _).1 b
    exact no (one i y x u a ▸ v)

end OrdinalRecursion.Schedule
