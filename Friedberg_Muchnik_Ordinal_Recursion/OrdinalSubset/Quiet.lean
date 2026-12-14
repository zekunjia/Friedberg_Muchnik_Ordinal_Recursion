module

public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Collect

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

theorem Acts.address_below {s : Construction β} (a : s.Acts n r)
    {b : Ordinal.{u}} (h : Cut b (block r)) : Cut b (address r) := by
  obtain ⟨_, _, j, hj, _, _, ⟨i, _, e, f, _⟩, _⟩ := a.sparse
  have u : i.toZFSet ∈ b.toZFSet := e.symm ▸
    (show j.val ∈ b.toZFSet from (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans hj
      (a.add_below h))
  exact mem_toZFSet_iff.mpr ⟨_, (Pairing.fst_le i).trans_lt (toZFSet_mem_toZFSet_iff.mp u), f⟩

theorem Acts.address_unique {s : Construction β} (a : s.Acts n r) (b : s.Acts m d)
    (eq : address r = address d) : n = m := by
  rcases lt_trichotomy n m with l | e | l
  · exact ((b.respects a l).1 eq.symm).elim
  · exact e
  · exact ((a.respects b l).1 eq).elim

def Writes (x y : Obj β) : Prop := ∃ Y, s.Value y Y ∧ ∃ r, Mem r Y ∧ address r = x

theorem writes_native : Native2 Mem s.Writes := by
  have a := @Term.coord (Obj β) 2
  exact ((s.value_native.apply (a 1).lift .last).conj
    (.matrix (Term.last.simple.bex
      ((simple_field 8 Term.last.simple).eq (a 0).lift.lift.simple)))).ex

theorem writes_iff : s.Writes x (number n) ↔ ∃ r, s.Acts n r ∧ address r = x := by
  constructor
  · rintro ⟨Y, g, r, h, e⟩
    obtain rfl := (s.value_total _ (number_cut n)).unique g (s.value n)
    exact ⟨r, h, e⟩
  · rintro ⟨r, h, e⟩
    exact ⟨_, s.value n, r, h, e⟩

theorem quiet {δ : Ordinal.{u}} (lt : δ < projectum β) :
    ∃ N, ∀ n r, s.Acts n r → Cut δ (High.field 0 r) → n < N := by
  obtain ⟨b, hb, v⟩ := s.global_bound lt
  obtain ⟨N, hN, f⟩ := high_partial_bound limit s.hc.le hb s.writes_native (by
    intro x y z _ hy hz gy gz
    obtain ⟨n, rfl⟩ := cut_number hy
    obtain ⟨m, rfl⟩ := cut_number hz
    obtain ⟨r, a, e⟩ := s.writes_iff.mp gy
    obtain ⟨d, g, w⟩ := s.writes_iff.mp gz
    exact congrArg number (a.address_unique g (e.trans w.symm)))
  refine ⟨⟨N, hN⟩, ?_⟩
  intro n r a hk
  exact (cut_point limit _).mp (f _ _ (a.address_below (v n r a hk))
    (number_cut n) (s.writes_iff.mpr ⟨r, a, rfl⟩))

theorem never (r : Obj β) (k : Cut (projectum β) (High.field 0 r)) (N : CofinalityIndex β)
    (eventual : ∀ n ≥ N, Admitted s.matrix (s.history n) r) : False := by
  obtain ⟨a, ha, e⟩ := mem_toZFSet_iff.mp k
  obtain ⟨M, q⟩ := s.quiet ((projectum_limit limit).succ_lt ha)
  obtain ⟨J, t⟩ := eventually_visible r
  let n := max (max N J) M
  have hn : N ≤ n ∧ J ≤ n ∧ M ≤ n :=
    ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨x, m⟩ := t n hn.2.1
  obtain ⟨d, g, y⟩ := s.winner m (eventual n hn.1)
  have u : Cut (succ a) (High.field 0 r) := mem_toZFSet_iff.mpr ⟨a, lt_succ a, e⟩
  apply hn.2.2.not_gt
  apply q n d g
  rcases compare g.ok.1.small k with lt | eq | lt
  · exact (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans lt u
  · rwa [eq]
  · exact (y lt).elim

end Construction
end
end OrdinalRecursion.OrdinalSubset
