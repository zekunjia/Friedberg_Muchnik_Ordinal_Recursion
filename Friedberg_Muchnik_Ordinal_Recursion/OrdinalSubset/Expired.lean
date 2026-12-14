module

public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Quiet

namespace OrdinalRecursion.OrdinalSubset

@[expose] public section

open Order Ordinal HighOrdinal
open High (field snd snd_pair fst fst_pair simple_fst simple_snd simple_field simple_matrix)
open Eval (pair)

universe u

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d r q H L Y k a x z : Obj β} {i : Bool} {n m t : CofinalityIndex β}

namespace Construction

variable (s : Construction β)

def Lost (k : Obj β) : Prop :=
  ∀ n d, s.Acts n d → High.field 0 d = k → ∃ y, Mem y (High.field 5 d) ∧ s.Oracle (!side d) y

def Expired (H k x G : Obj β) : Prop :=
  ∀ u, Mem u H → ∀ d, Mem d (snd u) → High.field 0 d = k → address d = x → ¬ Clear G d

theorem expired_native (H k : Obj β) : Native2 Mem (Expired H k) := by
  have x := (Term.coord (α := Obj β) (n := 2) 0).simple
  have G := (Term.coord (α := Obj β) (n := 2) 1).simple
  have d := (Term.last (v := Bind (coords (α := Obj β) 2))).simple
  exact .matrix ((Term.param H).simple.ball ((simple_snd Term.last.simple).ball
    (((simple_field 0 d).eq (Term.param k).simple).implies
      (((simple_field 8 d).eq x.lift.lift).implies (bounded_clear G.lift.lift d).neg))))

theorem expired (hk : Cut (projectum β) k) (lost : s.Lost k) :
    ∃ N, ∀ n ≥ N, ∀ m d, s.Acts m d → High.field 0 d = k → ¬ Clear (s.history n) d := by
  obtain ⟨a, ha, e⟩ := mem_toZFSet_iff.mp hk
  obtain ⟨M, q⟩ := s.quiet ((projectum_limit limit).succ_lt ha)
  obtain ⟨N, b⟩ := s.collect_histories (Expired (s.history M) k) (expired_native _ _) (by
    intro x _
    by_cases g : ∃ m d, s.Acts m d ∧ High.field 0 d = k ∧ address d = x
    · obtain ⟨m, d, f, t, h⟩ := g
      obtain ⟨y, u, z⟩ := lost m d f t
      obtain ⟨l, w⟩ := s.oracle_iff.mp z
      refine ⟨l, ?_⟩
      intro i hi r hr _ v
      obtain ⟨j, _, p⟩ := s.at_iff.mp ⟨i, hi, hr⟩
      obtain rfl := f.address_unique p (h.trans v.symm)
      obtain rfl := f.unique p
      exact fun c => c _ u w
    · refine ⟨first, ?_⟩
      intro i hi r hr l v
      obtain ⟨j, _, p⟩ := s.at_iff.mp ⟨i, hi, hr⟩
      exact (g ⟨j, r, p, l, v⟩).elim)
  refine ⟨N, ?_⟩
  intro n hn m d p t c
  have mlt := q m d p (t.symm ▸
    (show Cut (succ a) k from mem_toZFSet_iff.mpr ⟨a, lt_succ a, e⟩))
  obtain ⟨u, hu, hd⟩ := s.at_iff.mpr ⟨_, mlt, p⟩
  obtain ⟨l, lt, w⟩ := b _ p.sparse.1
  exact w _ hu _ hd t rfl fun y hy v => c _ hy (s.entered_mono (lt.le.trans hn) v)

end Construction
end
end OrdinalRecursion.OrdinalSubset
