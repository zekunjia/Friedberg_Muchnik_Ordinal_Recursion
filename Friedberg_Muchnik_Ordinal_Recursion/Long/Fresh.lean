module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Spec
public import Friedberg_Muchnik_Ordinal_Recursion.Display.EnumerationStages
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Regions

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {O : ObjRel4 β} {L : ObjRel4 β}
  {z i n G w x y b r : Obj β}

def Coordinate (h : IsSuccLimit β) (x w : Obj β) : Prop :=
  ∃ y b r, Column h y b r w x

def Used (h : IsSuccLimit β) (O : ObjRel4 β) (z G i w : Obj β) : Prop :=
  ∃ x, O z G i x ∧ Coordinate h x w

def Fresh (h : IsSuccLimit β) (O : ObjRel4 β) (z G i w : Obj β) : Prop :=
  Cut (projectum β) w ∧ ¬Used h O z G i w ∧ ∀ a, Mem a w → Used h O z G i a

theorem Fresh.avoids (l : CofBelow β) (f : Fresh h O z G i w) :
    Mem x (column h l y b r w) → ¬O z G i x :=
  fun m p => f.2.1 ⟨x, p, y, b, r, (mem_column h l).mp m⟩

theorem coordinate_native (h : IsSuccLimit β) (l : CofBelow β) : Native2 Mem (Coordinate h) := by
  have q := @Term.coord (Obj β) 2
  have y := (Term.last (v := coords (α := Obj β) 2)).lift.lift
  have b := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
  exact (SigmaOne.matrix (bounded_column h l y.simple b.simple Term.last.simple
    (q 1).lift.lift.lift.simple (q 0).lift.lift.lift.simple)).ex.ex.ex

theorem Coordinate.unique (l : CofBelow β) {u : Obj β}
    (q : Coordinate h x w) (p : Coordinate h x u) : w = u := by
  obtain ⟨_, _, _, a⟩ := q
  obtain ⟨_, _, _, b⟩ := p
  exact (a.unique l b).2.2.2

theorem missing (h : IsSuccLimit β) (l : CofBelow β) (m : Batch.Cover (O z G i)) :
    ∃ w, Cut (projectum β) w ∧ ¬Used h O z G i w := by
  obtain ⟨δ, lt, F, f, d, s, u⟩ := m
  let E := fun k w => ∃ x, F k x ∧ Coordinate h x w
  have n : Native2 Mem E := by
    have t := @Term.coord (Obj β) 2
    exact ((f.apply (t 0).lift .last).conj ((coordinate_native h l).apply .last (t 1).lift)).ex
  by_contra! p
  refine lt.not_ge (NativeTarget.projectum_bound h (NativeTarget.of_listing h
    (uniformization h) (projectum_le h) (lt.trans_le (projectum_le h)).le n ?_ ?_ ?_))
  · rintro k w ⟨x, r, _⟩
    exact d k x r
  · rintro k w v ⟨x, r, a⟩ ⟨y, t, b⟩
    obtain rfl := s k x y r t
    exact a.unique l b
  · intro w cw
    obtain ⟨x, r, q⟩ := p w cw
    obtain ⟨k, t⟩ := (u x).mp r
    exact ⟨k, x, t, q⟩

theorem fresh_total (h : IsSuccLimit β) (l : CofBelow β) (env : Batch.Environment h l L O)
    (z i : Obj β) (g : Batch.Names h l n G) : ∃! w, Fresh h O z G i w := by
  let A := {a : Ordinal.{u} | ∃ t : a < projectum β,
    ¬Used h O z G i (point h (t.trans (l.proper h)))}
  have ne : A.Nonempty := by
    obtain ⟨w, c, p⟩ := missing h l (env.cover z n G i g)
    obtain ⟨a, t, rfl⟩ := (cut_iff h (projectum_le h) _).mp c
    exact ⟨a, t, p⟩
  have least {a : Ordinal.{u}} (t : a < projectum β)
      (p : ¬Used h O z G i (point h (t.trans (l.proper h)))) : sInf A ≤ a :=
    csInf_le (s := A) ⟨0, fun _ _ => zero_le⟩ ⟨t, p⟩
  obtain ⟨t, p⟩ := csInf_mem ne
  refine ⟨point h (t.trans (l.proper h)), ⟨(cut_point h _).mpr t, p, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (cut_iff h (t.trans (l.proper h)).le x).mp hx
    exact Classical.byContradiction fun u => ha.not_ge (least (ha.trans t) u)
  · rintro v ⟨c, m, q⟩
    obtain ⟨a, ha, rfl⟩ := (cut_iff h (projectum_le h) _).mp c
    exact (point_eq h _ _).mpr ((least ha m).eq_of_not_lt
      fun lt => p (q _ ((point_mem h _ _).mpr lt))).symm

section Tests

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {Z H I W : Γ → Obj β}

theorem used_native (h : IsSuccLimit β) (l : CofBelow β) (env : Batch.Environment h l L O)
    (hz : Term v Z) (hg : Term v H) (hi : Term v I) (hw : Term v W) :
    SigmaOne Mem v (fun a => Used h O (Z a) (H a) (I a) (W a)) :=
  ((env.native.apply hz.lift hg.lift hi.lift .last).conj
    ((coordinate_native h l).apply .last hw.lift)).ex

def UsedAt (h : IsSuccLimit β) (O : ObjRel4 β) (a w : Obj β) : Prop :=
  ∃ z G i, a = Eval.pair z (Eval.pair G i) ∧ Used h O z G i w

theorem used_at_iff : UsedAt h O (Eval.pair z (Eval.pair G i)) w ↔ Used h O z G i w := by
  refine ⟨?_, fun p => ⟨z, G, i, rfl, p⟩⟩
  rintro ⟨z', G', i', eq, p⟩
  obtain ⟨rfl, e⟩ := Eval.pair_eq.mp eq
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
  exact p

theorem used_at_native (h : IsSuccLimit β) (l : CofBelow β) (env : Batch.Environment h l L O) :
    Native2 Mem (UsedAt h O) := by
  have q := @Term.coord (Obj β) 2
  have z := (Term.last (v := coords (α := Obj β) 2)).lift.lift
  have G := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
  have e := (q 0).lift.lift.lift.simple.eq (Eval.simple_pair z.simple
    (Eval.simple_pair G.simple Term.last.simple))
  exact ((SigmaOne.matrix e).conj (used_native h l env z G .last (q 1).lift.lift.lift)).ex.ex.ex

theorem fresh_strict (h : IsSuccLimit β) (l : CofBelow β) (env : Batch.Environment h l L O)
    (hz : Term v Z) (hg : Term v H) (hi : Term v I) (hw : Term v W) :
    SigmaTwo Mem v (fun a => Fresh h O (Z a) (H a) (I a) (W a)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have all := Display.blank_strict h l (used_at_native h l env)
  have a := Eval.simple_pair hz.simple (Eval.simple_pair hg.simple hi.simple)
  have t := (all.apply (Term.coord (0 : Fin 2)) (.coord 1)).subst_simple
    (f := fun w => ![Eval.pair (Z w) (Eval.pair (H w) (I w)), W w])
    (s := v) (by
      rintro _ ⟨j, rfl⟩
      exact Fin.cases a (fun k => Fin.cases hw.simple (fun u => Fin.elim0 u) k) j)
  have q := SigmaTwo.rejection (used_native h l env hz hg hi hw)
  refine (t.conj q).congr ?_
  intro w
  change (Cut _ (W w) ∧ Display.Blank _ (Eval.pair (Z w) (Eval.pair (H w) (I w))) (W w)) ∧ _ ↔ _
  simp only [Display.Blank, used_at_iff, Fresh]
  tauto

end Tests
end
end OrdinalRecursion.Long
