module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Effects

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order ZFSet Pairing
open High (simple_field)

universe u
variable {β δ η : Ordinal.{u}} {D a r x y z : Obj β}

theorem point_small (l : IsSuccLimit η) (hx : Cut η x) : x.val ∈ S η := by
  obtain ⟨i, hi, eq⟩ := mem_toZFSet_iff.mp hx
  rw [← eq]
  exact (toZFSet_mem_S l).mpr hi

theorem key_small (h : IsSuccLimit β) (l : IsSuccLimit η)
    (b i : Bool) (m : x.val ∈ S η) (n : y.val ∈ S η) : (key h b i x y).val ∈ S η := by
  have tag (q : Bool) : (boolObj h q).val ∈ S η := by
    cases q
    · exact (toZFSet_mem_S l).mpr l.pos
    · exact (toZFSet_mem_S l).mpr (l.succ_lt l.pos)
  exact pair_mem_S (pair_mem_S (tag b) (tag i)) (pair_mem_S m n)

theorem above (h : IsSuccLimit β) (e : Cut (projectum β) x) (f : Cut (projectum β) y) :
    ∃ z, Cut (projectum β) z ∧ Mem x z ∧ Mem y z := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) x).mp e
  obtain ⟨j, hj, rfl⟩ := (cut_iff h (projectum_le h) y).mp f
  have k := (projectum_limit h).succ_lt (max_lt hi hj)
  exact ⟨point h (k.trans_le (projectum_le h)), (cut_point h _).2 k,
    (point_mem h _ _).2 ((le_max_left i j).trans_lt (lt_succ _)),
    (point_mem h _ _).2 ((le_max_right i j).trans_lt (lt_succ _))⟩

namespace Setting

variable (s : Setting β)

def Extent (D k z : Obj β) : Prop :=
  ∃ i M, s.Value i M ∧ ∃ r, Mem r M ∧ High.field 0 r = D ∧ High.field 1 r = k ∧ High.field 2 r = z

theorem extent_native (D : Obj β) : Native2 Mem (s.Extent D) := by
  have t := @Term.coord (Obj β) 2
  have i := Term.last (v := coords (α := Obj β) 2)
  have M := Term.last (v := Bind (coords (α := Obj β) 2))
  have r := (Term.last (v := Bind (Bind (coords (α := Obj β) 2)))).simple
  have v := s.value_native.apply i.lift M
  have e := (simple_field 0 r).eq (Term.param D).simple
  have k := (simple_field 1 r).eq (t 0).lift.lift.lift.simple
  have z := (simple_field 2 r).eq (t 1).lift.lift.lift.simple
  exact (v.conj (.matrix (M.simple.bex (e.conj (k.conj z))))).ex.ex

theorem extent_single (D : Obj β) : Functional (s.Extent D) := by
  rintro k y z ⟨_, _, m, r, hr, e, a, rfl⟩ ⟨_, _, n, t, ht, f, b, rfl⟩
  obtain ⟨i, rfl, rfl⟩ := s.value_iff.mp m
  obtain ⟨j, rfl, rfl⟩ := s.value_iff.mp n
  exact congrArg (High.field 2) (s.compatible hr ht ⟨e.trans f.symm, .inl (a.trans b.symm)⟩)

theorem keys_small (d : Cut (projectum β) D) :
    ∃ η < projectum β, IsSuccLimit η ∧
      ∀ t r, Mem r (s.marks t) → High.field 0 r = D → (High.field 1 r).val ∈ S η := by
  obtain ⟨δ, lt, rfl⟩ := (cut_iff s.h s.projectum_lt.le D).mp d
  obtain ⟨τ, b, _, f⟩ := s.predicts.small δ lt
  have cl : ClosedPairs (projectum β) := fun _ _ => code_lt_projectum s.h
  have o := (omega0_le_of_isSuccLimit (sigmaOneCof_limit s.h)).trans_lt s.hc
  obtain ⟨η, p, l, q⟩ := cl.above o (max_lt lt b)
  refine ⟨η, p, l, ?_⟩
  intro t r hr e
  obtain ⟨a, _, _, k, i, aux | diag⟩ := (s.ready hr).2.2
  · rw [e] at k
    rw [aux.1]
    apply key_small s.h l _ _ _ ((toZFSet_mem_S l).mpr l.pos)
    exact point_small l (toZFSet_subset_toZFSet_iff.2
      ((le_max_left _ _).trans q.le) k)
  · rw [e] at k
    rw [diag.1]
    apply key_small s.h l
    · exact point_small l (toZFSet_subset_toZFSet_iff.2
        ((le_max_left _ _).trans q.le) k)
    · exact S_mono ((le_max_right _ _).trans q.le)
        (f _ _ (congrArg Subtype.val e) diag.2.1)

theorem extent_bound (d : Cut (projectum β) D) :
    ∃ T, Cut (projectum β) T ∧ Mem D T ∧
      ∀ t r, Mem r (s.marks t) → High.field 0 r = D → Mem (High.field 2 r) T := by
  obtain ⟨η, p, l, small⟩ := s.keys_small d
  obtain ⟨α, ha, b⟩ := small_bound s.h s.hd p l (s.extent_native D) (s.extent_single D)
  obtain ⟨T, ht, dt, at'⟩ := above s.h d ((cut_point s.h (ha.trans s.projectum_lt)).2 ha)
  refine ⟨T, ht, dt, fun t r m e => ?_⟩
  have ex : s.Extent D (High.field 1 r) (High.field 2 r) := ⟨_, _, s.value t, _, m, e, rfl, rfl⟩
  exact cut_trans (y := point s.h (ha.trans s.projectum_lt)) ht
    (b _ _ (small t r m e) (s.ready m).1.2.1 ex) at'

end Setting

end OrdinalRecursion.Regular

end
