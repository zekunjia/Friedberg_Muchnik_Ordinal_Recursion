module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Projection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PairChoice
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TransfiniteGraphs

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority

open Order Ordinal ZFSet Decision TableCheck Schedule Single

universe u
variable {β δ : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {R : Obj β → Obj β → Prop} {X : Obj β}

noncomputable abbrev pool := Regular.pool h (Matched.proper h l)

theorem in_pool (a : Cut (projectum β) X) : Mem X (pool h l) := by
  obtain ⟨i, hi, eq⟩ := mem_toZFSet_iff.1 a
  exact (show X.val ∈ S (projectum β) from eq ▸ (toZFSet_mem_S (projectum_limit h)).2 hi)

theorem pool_pair {x y : Obj β} (a : Mem x (pool h l)) (b : Mem y (pool h l)) :
    Mem (Eval.pair x y) (pool h l) := (S_rudClosed _).pair a b

theorem pool_table (hd : δ < kappa β) (r : StrictGraph Mem R) (t : TotalOn δ R)
    (u : ∀ x y, Cut δ x → R x y → Mem y (pool h l)) :
    ∃ H, RelationOn (point h (hd.trans_le (Approximation.cap h))) (pool h l) H ∧
      ∀ x y, RowAt H x y ↔ Cut δ x ∧ R x y := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  obtain ⟨I, a⟩ := Regular.ranks h (Matched.proper h l)
  let D := point h (hd.trans_le (Approximation.cap h))
  let Z := fun x i => (Mem x D ∧ Mem i (point h (Matched.proper h l))) ∧ ∃ y, R x y ∧ RowAt I y i
  have c := @Term.coord (Obj β) 2
  have nz : StrictGraph Mem Z :=
    (SigmaOne.strict (.matrix ((Bounded.mem (R := Mem) (c 0) (.param D)).conj
      (.mem (c 1) (.param (point h (Matched.proper h l))))))).conj ((r.apply (c 0).lift .last).conj
        (SigmaOne.strict (.matrix (.rowAt (.param I) .last (c 1).lift)))).ex
  have tz : TotalOn δ Z := by
    intro x hx
    obtain ⟨y, hy, v⟩ := t _ hx
    have my := u _ _ hx hy
    obtain ⟨i, hi, ri⟩ := a.1 _ my
    refine ⟨i, ⟨⟨hx, hi⟩, y, hy, ri⟩, ?_⟩
    rintro j ⟨⟨_, hj⟩, z, hz, rj⟩
    obtain rfl := v z hz
    exact (a.2 _ my _ my _ hj _ hi rj ri).1 rfl
  have db := hd.le.trans (Approximation.cap h)
  obtain ⟨G, eg, _⟩ := Transfinite.short_exact h hd nz tz (D := D) rfl
    (.inr (fun _ _ _ q => q.1.2))
  have g (x i) : RowAt G x i ↔ Z x i :=
    (Scale.exact_row eg).trans ⟨And.right, fun z => ⟨z.1.1,z⟩⟩
  let P := fun x y => (Mem x D ∧ Mem y (pool h l)) ∧
    ∃ i, Mem i (point h (Matched.proper h l)) ∧ RowAt G x i ∧ RowAt I y i
  have b : Bounded Mem (coords 2) (fun w => P (w 0) (w 1)) :=
    .conj (.conj (.mem (c 0) (.param D)) (.mem (c 1) (.param (pool h l))))
      ((Term.param (point h (Matched.proper h l))).simple.bex ((Bounded.rowAt (.param G) (c 0).lift .last).conj
        (.rowAt (.param I) (c 1).lift .last)))
  obtain ⟨H, clean, w⟩ := internal_relation (X := D) (Y := pool h l) (E := P) b (fun _ _ q => q.1)
  refine ⟨H, clean, fun x y => ?_⟩
  rw [w]
  constructor
  · rintro ⟨⟨hx, hy⟩, i, hi, r1, r2⟩
    obtain ⟨_, z, hz, r3⟩ := (g _ _).1 r1
    obtain rfl := (a.2 _ hy _ (u x z hx hz) _ hi _ hi r2 r3).2 rfl
    exact ⟨hx, hz⟩
  · rintro ⟨hx, p⟩
    have hy := u _ _ hx p
    obtain ⟨i, hi, v⟩ := a.1 _ hy
    exact ⟨⟨hx, hy⟩, i, hi, (g _ _).2 ⟨⟨hx, hi⟩, y, p, v⟩, v⟩

variable {β : Ordinal.{u}} {E P : Obj β → Obj β → Prop}
  {d H G J i x r : Obj β} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)

def View (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (E P : Obj β → Obj β → Prop)
    (d H G : Obj β) : Prop :=
  (RelationOn d (point h (Matched.proper h l)) H ∧ Covered d (point h (Matched.proper h l)) H) ∧
  (RelationOn d (pool h l) G ∧ Covered d (pool h l) G) ∧
  ¬∃ i x r, Prior E H i x ∧ RowAt G i r ∧ ¬ P x r

theorem view_strict (e : Presentation E) (p : Projection P) :
    Strict3 Mem (View h l E P) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c := @Term.coord (Obj β) 3
  have i := Term.last (v := coords (α := Obj β) 3)
  have x := Term.last (v := Bind (coords (α := Obj β) 3))
  have a := (bounded_relationOn (c 0) (.param (point h (Matched.proper h l))) (c 1)).conj
    (covered_bounded (c 0) (.param (point h (Matched.proper h l))) (c 1))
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

theorem View.unique (e : Presentation E) (p : Projection P)
    (v : View h l E P d H G) (u : View h l E P d H J) : G = J := by
  apply clean_ext v.2.1.1 u.2.1.1
  intro i r
  by_cases hi : Mem i d
  · obtain ⟨x, a⟩ := v.prior h l e hi
    rw [v.row h l p a hi, u.row h l p a hi]
  exact iff_of_false (fun a => hi (v.2.1.1.row a).1) (fun a => hi (u.2.1.1.row a).1)

theorem view_exists (e : Presentation E) (p : Projection P) {n : StrictCofinalityIndex β}
    (c : RelationOn (obj h n) (point h (Matched.proper h l)) H ∧ Covered (obj h n) (point h (Matched.proper h l)) H)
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

end OrdinalRecursion.Splitting.LowPriority
