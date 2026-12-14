module

public import Friedberg_Muchnik_Ordinal_Recursion.Addresses.Sections
public import Friedberg_Muchnik_Ordinal_Recursion.NameRule.Run
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Carrier
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Approximation

@[expose] public section

namespace OrdinalRecursion.Schedule

open Order Ordinal ZFSet Decision TableCheck

universe u
variable {β δ : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {R : Obj β → Obj β → Prop} {X : Obj β}

noncomputable abbrev pool := Regular.pool h (l.proper h)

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
  obtain ⟨I, a⟩ := Regular.ranks h (l.proper h)
  let D := point h (hd.trans_le (Approximation.cap h))
  let Z := fun x i => (Mem x D ∧ Mem i (projectumObj h l)) ∧ ∃ y, R x y ∧ RowAt I y i
  have c := @Term.coord (Obj β) 2
  have nz : StrictGraph Mem Z :=
    (SigmaOne.strict (.matrix ((Bounded.mem (R := Mem) (c 0) (.param D)).conj
      (.mem (c 1) (.param (projectumObj h l)))))).conj ((r.apply (c 0).lift .last).conj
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
  obtain ⟨f, m, eq⟩ := graph_of_total h db (projectum_le h)
    (P := Z) (fun _ _ v => v.1.1) (fun _ _ v => v.1.2) tz
  have sm : StrictMap β δ (projectum β) f := ⟨db, projectum_le h, m, eq ▸ nz⟩
  obtain ⟨G, _, g⟩ := (sm.internal_short h l hd).table h
  rw [← eq] at g
  let P := fun x y => (Mem x D ∧ Mem y (pool h l)) ∧
    ∃ i, Mem i (projectumObj h l) ∧ RowAt G x i ∧ RowAt I y i
  have b : Bounded Mem (coords 2) (fun w => P (w 0) (w 1)) :=
    .conj (.conj (.mem (c 0) (.param D)) (.mem (c 1) (.param (pool h l))))
      ((Term.param (projectumObj h l)).simple.bex ((Bounded.rowAt (.param G) (c 0).lift .last).conj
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

end OrdinalRecursion.Schedule
