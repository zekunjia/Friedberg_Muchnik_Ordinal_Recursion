module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Solution
public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Ticket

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

theorem bounded_disjoint (i : Bool) (V : Obj β) (absent : ∀ x, Mem x V → ¬ s.Oracle i x) :
    ∃ b < projectum β, ∀ x, Mem x V → Cut (projectum β) x → Cut b x := by
  obtain ⟨k, w, h⟩ := program_cover (Eval.triple (tag i) (tag false) V)
  have aux : tag (β := β) false ≠ HighOrdinal.zero :=
    fun e => Bool.false_ne_true ((tag_zero _).mp e)
  have lost : s.Lost (number k) := by
    intro n d f eq
    obtain ⟨g, t, e⟩ := identifies f eq h
    rcases f.ok.2.2.2.2 with ⟨u, _⟩ | ⟨_, u, _⟩
    · exact (aux (t.symm.trans u)).elim
    · rw [e] at u
      exact (absent _ u (g ▸ f.oracle)).elim
  obtain ⟨b, hb, q⟩ := s.no_opportunity h lost
  refine ⟨b, hb, ?_⟩
  intro x hx a
  by_contra v
  apply q x a v (absent _ hx)
  exact ⟨HighOrdinal.zero, HighOrdinal.zero, HighOrdinal.zero,
    ⟨fun y hy => (zero_empty y hy).elim, fun y hy => (zero_empty y hy).elim⟩,
    .inr ⟨aux, hx, rfl⟩, 0, (projectum_limit limit).pos, fun y hy => (zero_empty y hy).elim⟩

def Correct (i : Bool) (e : Obj β) : Prop :=
  ∀ x, ¬ s.Oracle i x ↔ ∃ U V w,
    s.matrix ![e, x, U, V, w] ∧ OrdinalRecursion.H Mem (s.Oracle (!i)) U V

theorem no_correct (i : Bool) (e : Obj β) : ¬ s.Correct i e := by
  intro c
  obtain ⟨k, w, h⟩ := program_cover (Eval.triple (tag i) HighOrdinal.zero e)
  have lost : s.Lost (number k) := by
    intro n d f eq
    obtain ⟨g, t, l⟩ := identifies f eq h
    rcases f.ok.2.2.2.2 with ⟨_, u, v⟩ | ⟨u, _⟩
    · by_contra! no
      rw [l] at u
      rw [g] at no v
      exact (c _).mpr ⟨_, _, _, u, fun x hx => s.earlier (v _ hx), no⟩ (g ▸ f.oracle)
    · exact (u t).elim
  obtain ⟨b, hb, q⟩ := s.no_opportunity h lost
  obtain ⟨x, hx, v, absent⟩ := s.holes i hb
  obtain ⟨U, V, p, a, m⟩ := (c x).mp absent
  exact q _ hx v absent ⟨U, V, p, m, .inl ⟨rfl, a⟩, s.bounded_disjoint _ _ m.2⟩

theorem no_test (i : Bool) : ¬ Test Mem (fun x => ¬ s.Oracle i x) (s.Oracle (!i)) := by
  rintro ⟨E, n, c⟩
  obtain ⟨e, h⟩ := s.universal E n
  apply s.no_correct i e
  intro x
  refine (c x).trans ?_
  constructor
  · rintro ⟨U, V, a, b⟩
    obtain ⟨w, u⟩ := (h x U V).mp a
    exact ⟨U, V, w, u, b⟩
  · rintro ⟨U, V, w, a, b⟩
    exact ⟨U, V, (h x U V).mpr ⟨w, a⟩, b⟩

end Construction
end
end OrdinalRecursion.OrdinalSubset

namespace OrdinalRecursion

@[expose] public section
universe u

theorem no_negative_tests_above {β : Ordinal.{u}} (h : Order.IsSuccLimit β)
    (hc : projectum β < sigmaOneCof β) (hd : projectumCof β = projectum β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      (∀ i x, A i x → Cut (projectum β) x) ∧
      ∀ i, ¬ Test Mem (fun x => ¬ A i x) (A (!i)) := by
  let _ : HighOrdinal.Balanced β := ⟨h, hc.le⟩
  obtain ⟨p, hp, z⟩ := HighOrdinal.matrix_exists (β := β)
  let s : OrdinalSubset.Construction β := ⟨hc, hd, p, hp, z⟩
  exact ⟨s.Oracle, s.oracle_native, fun _ _ g => OrdinalSubset.Construction.oracle_cut g, s.no_test⟩

end
end OrdinalRecursion
