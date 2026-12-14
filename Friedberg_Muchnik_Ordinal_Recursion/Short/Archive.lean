module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Boxes

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal Schedule Addresses Single High Pairing

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {E : Obj β → Obj β → Prop} {L : ObjRel4 β}
  {n G i r a u B z data s Y W m : Obj β}

def Above (r x : Obj β) : Prop :=
  ∃ v, Cut (kappa β) v ∧ Row h (kappa β) x v ∧ Mem r v

def Tail (U r W : Obj β) : Prop :=
  ∀ x, Mem x W ↔ Mem x U ∧ Above h r x

def Region (r W : Obj β) : Prop :=
  ∀ x, Mem x W → ∃ v, Row h (kappa β) x v ∧ (v = r ∨ Mem r v)

def ThinKey (E : Obj β → Obj β → Prop) (a : Obj β) : Prop :=
  ∃ X, E a X ∧ Thin h X

def Archived (E : Obj β → Obj β → Prop) (L : ObjRel4 β) (z m : Obj β) : Prop :=
  ThinKey h E (smallKey m) ∧
  (visiting m = oneObj h → sending m = oneObj h → High.tripleTail m = domain h l →
    Cut (projectum β) (support m) ∧ Cut (sigmaOneCof β) (High.field 1 m) ∧
      ∀ U X, E (support m) U → L z (side m) (High.field 1 m) X →
        ∃ W, Tail h U (marker m) W ∧ ¬ FullSupport (projectum β) (meet W X))

theorem Region.inside (w : Region h r W) : ∀ x, Mem x W → Domain h (kappa β) x := by
  intro x hx
  obtain ⟨_, e, _⟩ := w x hx
  exact row_dom h e

theorem Tail.region {U : Obj β} (w : Tail h U r W) : Region h r W := by
  intro x hx
  obtain ⟨v, _, a, t⟩ := ((w _).1 hx).2
  exact ⟨v, a, .inr t⟩

theorem ThinKey.cut (e : Presentation E) (p : ThinKey h E a) : Cut (projectum β) a := by
  obtain ⟨X, x, _⟩ := p
  exact e.list.domain _ _ x

include l in
theorem ThinKey.small (e : Presentation E) (p : ThinKey h E a)
    {U X : Obj β} (v : E a U) : ¬FullSupport (projectum β) (meet (meet W U) X) := by
  obtain ⟨D, m, d⟩ := p
  obtain rfl := e.list.single _ _ _ m v
  exact fun full => thin_small h l d
    (full_mono h l (Single.below_domain h l (kappa_lt_projectum h l).le d.1)
      (fun _ hx => (mem_meet.1 (mem_meet.1 hx).1).2) full)

theorem Archived.small (p : Archived h l E L z m) (w : Region h r W)
    (d : Protect h l m i r) {U X : Obj β} (v : E (support m) U)
    (x : L z i (High.field 1 m) X) : ¬FullSupport (projectum β) (meet (meet W U) X) := by
  obtain ⟨visit, send, rfl, blank, lt⟩ := d
  obtain ⟨T, t, no⟩ := (p.2 visit send blank).2.2 U X v x
  have below := Single.below_domain h l (kappa_lt_projectum h l).le
    (W := meet T X) (fun _ hx => (t.region h).inside h _ (mem_meet.1 hx).1)
  apply mt (full_mono h l below _) no
  intro y hy
  obtain ⟨wy, uy⟩ := mem_meet.1 (mem_meet.1 hy).1
  obtain ⟨v, d, q⟩ := w _ wy
  have mv : Mem (marker m) v := by
    rcases q with rfl | q
    · exact lt
    · obtain ⟨j, rfl⟩ := of_cut h d.1
      exact (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans lt q
  exact mem_meet.2 ⟨(t y).2 ⟨uy, v, d.1, d, mv⟩, (mem_meet.1 hy).2⟩

theorem Listed.legal (e : Presentation E) (live : Live h (kappa β) L)
    (p : Listed h l n G i r a u B) (f : Functional G) (hu : Cut (kappa β) u)
    (ha : ThinKey h E a) (hi : Mem i (Decision.two h)) (w : Region h r W)
    (arch : ∀ x m, RowAt G x m → Archived h l E L z m) :
    Legal h (kappa β) E L z (Eval.quintuple data i W u B) := by
  apply Legal.short h l (kappa_lt_projectum h l) e live
    ⟨hi, w.inside h, p.valid h l f hu (ha.cut h e)⟩ hu
  intro j b t U X _ slot v x
  rcases (p.read h l slot).2.2.2 with ⟨s, _, m, _, g, p'⟩ | ⟨_, rfl, rfl⟩
  · rcases p' with ⟨_, rfl, rfl⟩ | ⟨_, d, rfl, rfl⟩
    · exact (arch s m g).1.small h l e v
    · exact (arch s m g).small h l w d v x
  · exact ha.small h l e v

theorem Listed.avoids_current {n : StrictCofinalityIndex β}
    (p : Listed h l (obj h n) G i r a (obj h (width h l n)) B)
    (ans : Single.Answer h (kappa β) E L z i W (obj h (width h l n)) B s Y)
    (e : Presentation E) {U : Obj β} (v : E a U) :
    ∀ x, Mem x Y → ¬Mem x U := by
  obtain ⟨j, hj, d⟩ := width_room h l (t := n) le_rfl false
  have ht : Cut (sigmaOneCof β) (zeroObj h) := (cut_point h _).2 (sigmaOneCof_limit h).pos
  apply ans.avoids j a (zeroObj h) U hj _ v
  apply p.2 j hj _ (e.list.domain _ _ v) _ ht
  refine .inr ⟨?_, rfl, rfl⟩
  rintro ⟨b, _, t, _, x, hx, m, _, _, q⟩
  have eq : x = obj h n := by
    rcases q with ⟨a, _⟩ | ⟨a, _⟩ <;> exact (a.determines d).1
  exact irreflexive _ (eq ▸ hx)

theorem Listed.avoids_prior {n t : StrictCofinalityIndex β}
    (p : Listed h l (obj h n) G i r a (obj h (width h l n)) B)
    (ans : Single.Answer h (kappa β) E L z i W (obj h (width h l n)) B s Y)
    (e : Presentation E) (tn : t < n) (mg : Mem m (pool h l)) (row : RowAt G (obj h t) m)
    {U : Obj β} (v : E (smallKey m) U) : ∀ x, Mem x Y → ¬Mem x U := by
  obtain ⟨j, hj, d⟩ := width_room h l tn.le false
  have ht : Cut (sigmaOneCof β) (zeroObj h) := (cut_point h _).2 (sigmaOneCof_limit h).pos
  exact ans.avoids _ _ _ _ hj (p.2 _ hj _ (e.list.domain _ _ v) _ ht (.inl
    ⟨_, (obj_mem h _ _).2 tn, m, mg, row, .inl ⟨d, rfl, rfl⟩⟩)) v

theorem Listed.protects {n t : StrictCofinalityIndex β}
    (p : Listed h l (obj h n) G i r a (obj h (width h l n)) B)
    (ans : Single.Answer h (kappa β) E L z i W (obj h (width h l n)) B s Y)
    (e : Presentation E) (tn : t < n) (mg : Mem m (pool h l)) (row : RowAt G (obj h t) m)
    (d : Protect h l m i r) (ht : Cut (sigmaOneCof β) (High.field 1 m))
    {U : Obj β} (v : E (support m) U) : ∀ x, Mem x Y → ¬Mem x U := by
  obtain ⟨j, hj, w⟩ := width_room h l tn.le true
  exact ans.avoids _ _ _ _ hj (p.2 _ hj _ (e.list.domain _ _ v) _ ht (.inl
    ⟨_, (obj_mem h _ _).2 tn, m, mg, row, .inr ⟨w, d, rfl, rfl⟩⟩)) v

end OrdinalRecursion.Short
