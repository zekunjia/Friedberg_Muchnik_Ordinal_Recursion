module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Bounds

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order ZFSet Pairing
open High (simple_field)

universe u
variable {β : Ordinal.{u}} {D X M z : Obj β}

def Bounds (D M z : Obj β) : Prop :=
  ∀ r, Mem r M → High.field 0 r = D → Mem (High.field 2 r) z

def FirstBound (D M z : Obj β) : Prop :=
  Cut (projectum β) z ∧ Bounds D M z ∧ ∀ y, Mem y z → ¬ Bounds D M y

theorem first_bound_unique (h : IsSuccLimit β) {x y : Obj β}
    (a : FirstBound D M x) (b : FirstBound D M y) : x = y :=
  ((compare h a.1 b.1).resolve_left (fun t => b.2.2 _ t a.2.1)).resolve_right
    (fun t => a.2.2 _ t b.2.1)

theorem bounded_bounds {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {D M z : Γ → Obj β}
    (d : Term v D) (m : Term v M) (a : Term v z) :
    Bounded Mem v (fun w => Bounds (D w) (M w) (z w)) := by
  have r := (Term.last (v := v)).simple
  exact m.simple.ball (((simple_field 0 r).eq d.lift.simple).implies
    ((simple_field 2 r).mem a.lift.simple))

namespace Setting

variable (s : Setting β)

def Envelope (k z : Obj β) : Prop :=
  ∃ D i M, Decode k D i ∧ s.Value i M ∧ FirstBound D M z

theorem envelope_native : Native2 Mem s.Envelope := by
  have x := @Term.coord (Obj β) 2
  have D := Term.last (v := coords (α := Obj β) 2)
  have i := Term.last (v := Bind (coords (α := Obj β) 2))
  have M := Term.last (v := Bind (Bind (coords (α := Obj β) 2)))
  have z := (x 1).lift.lift.lift
  have g := (native_decode s.h).apply (x 0).lift.lift.lift D.lift.lift i.lift
  have b := (Bounded.cut s.h s.projectum_lt.le z).conj ((bounded_bounds D.lift.lift M z).conj
    (.ball z (bounded_bounds D.lift.lift.lift M.lift .last).neg))
  exact (g.conj ((s.value_native.apply i.lift M).conj (.matrix b))).ex.ex.ex

theorem envelope_single : Functional s.Envelope := by
  rintro k x y ⟨D, i, M, ⟨a, _, ea, da, ia⟩, u, p⟩ ⟨F, j, N, ⟨b, _, eb, db, ib⟩, v, q⟩
  obtain rfl := toZFSet_injective (ea.trans eb.symm)
  have d : D = F := Subtype.ext (da.symm.trans db)
  have t : i = j := Subtype.ext (ia.symm.trans ib)
  subst F j
  have mn : M = N := NativeRun.Value.unique s.single u v
  subst N
  exact first_bound_unique s.h p q

theorem bound (d : Cut (projectum β) D) (t : CofinalityIndex β) :
    ∃ z, FirstBound D (s.marks t) z := by
  let F := {i : Ordinal.{u} | ∃ hi : i < projectum β,
    Bounds D (s.marks t) (point s.h (hi.trans s.projectum_lt))}
  obtain ⟨T, ht, _, b⟩ := s.extent_bound d
  obtain ⟨i, hi, rfl⟩ := (cut_iff s.h s.projectum_lt.le T).mp ht
  have ne : F.Nonempty := ⟨i, hi, b t⟩
  obtain ⟨k, ⟨hk, u⟩, min⟩ := wellFounded_lt.has_min F ne
  refine ⟨point s.h (hk.trans s.projectum_lt), (cut_point s.h _).2 hk, u, ?_⟩
  intro y hy v
  obtain ⟨j, hj, rfl⟩ := (cut_iff s.h (hk.trans s.projectum_lt).le y).mp hy
  exact min j ⟨hj.trans hk, v⟩ hj

theorem predict {P : Obj β → Prop} (p : Native1 Mem P) (x : Cut (projectum β) X) :
    ∃ D, s.Calm D ∧ Mem X D ∧ ∃ z, s.G D z ∧ ∀ a, Mem a z ↔ Mem a D ∧ P a := by
  obtain ⟨ξ, hx, rfl⟩ := (cut_iff s.h s.projectum_lt.le X).mp x
  obtain ⟨δ, d, hi, _, cl, b, D, z, e, g, val⟩ := s.predicts.predicts
    s.envelope_native s.envelope_single p _ (max_lt hx s.hc)
  have ed : D = point s.h (d.trans s.projectum_lt) := Subtype.ext e
  subst D
  refine ⟨_, ⟨(cut_point s.h (d.trans s.projectum_lt)).2 d, ?_⟩,
    (point_mem s.h _ _).mpr ((le_max_left _ _).trans_lt hi), z, g, val⟩
  intro t r m low
  have cd : Cut δ (High.field 0 r) := low
  obtain ⟨a, ha, eq⟩ := (cut_iff s.h (d.trans s.projectum_lt).le _).mp cd
  obtain ⟨u, first⟩ := s.bound (s.ready m).1.1 t
  have ct : t.val < δ := t.property.trans ((le_max_right _ _).trans_lt hi)
  have ck := cl a t.val ha ct
  let k := point s.h ((ck.trans d).trans s.projectum_lt)
  have q : Decode k (High.field 0 r) (s.Number t) := by
    rw [eq]
    exact (decode_point s.h _ _ _).mpr rfl
  have env : s.Envelope k u := ⟨_, _, _, q, s.value t, first⟩
  have lt := b k u ((cut_point s.h _).mpr ck) first.1 env
  exact (isOrdinal_toZFSet δ).isTransitive.mem_trans (first.2.1 r m rfl) lt

theorem calm_above (x : Cut (projectum β) X) : ∃ D, s.Calm D ∧ Mem X D := by
  obtain ⟨D, a, b, _⟩ := s.predict (s.output_native true) x
  exact ⟨D, a, b⟩

end Setting

end OrdinalRecursion.Regular

end
