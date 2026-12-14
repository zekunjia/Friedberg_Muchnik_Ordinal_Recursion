module

public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Bounds
public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Gap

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

theorem collect_histories (P : Obj β → Obj β → Prop) (b : Native2 Mem P)
    (total : ∀ x, Cut (projectum β) x → ∃ n, P x (s.history n)) :
    ∃ N, ∀ x, Cut (projectum β) x → ∃ n < N, P x (s.history n) := by
  let E := fun x L => ∃ j G, PoolGraph j L ∧ s.Valid j G ∧ P x G
  have nat : Native2 Mem E := by
    have a := @Term.coord (Obj β) 2
    have j := (Term.last (v := coords (α := Obj β) 2)).lift
    exact ((pool_spec.native.apply j (a 1).lift.lift).conj
      ((s.valid_native.apply j .last).conj (b.apply (a 0).lift.lift .last))).ex.ex
  obtain ⟨B, h⟩ := proper_native_collection limit s.hc nat (by
    intro x hx
    obtain ⟨n, g⟩ := total x hx
    exact ⟨_, _, _, has_level n, s.valid n, g⟩)
  obtain ⟨N, l⟩ := level_cover B
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨L, a, j, G, f, g, w⟩ := h x hx
  obtain ⟨n, rfl, rfl⟩ := s.valid_iff.mp g
  obtain rfl := (pool_spec.total _ (number_cut n)).unique f (has_level n)
  refine ⟨n, ?_, w⟩
  by_contra! ge
  exact ZFSet.mem_irrefl _ (level_mono ge (x := level n) ((level_trans N).mem_trans a l))

def Bound (δ b : Ordinal.{u}) : Prop :=
  ∀ n r, s.Acts n r → Cut δ (High.field 0 r) → Cut b (block r)

theorem global_bound {δ : Ordinal.{u}} (hδ : δ < projectum β) :
    ∃ b < projectum β, s.Bound δ b := by
  by_contra! e
  let k := point limit (hδ.trans s.projectum_lt)
  let P := fun x H => ∃ u, Mem u H ∧ ∃ r, Mem r (snd u) ∧
    Mem (High.field 0 r) k ∧ ¬ Mem (block r) x
  have b : Native2 Mem P := by
    have x := (Term.coord (α := Obj β) (n := 2) 0).simple
    have G := (Term.coord (α := Obj β) (n := 2) 1).simple
    exact .matrix (G.bex ((simple_snd Term.last.simple).bex
      (((simple_field 0 Term.last.simple).mem (Term.param k).simple).conj
        ((simple_field 10 Term.last.simple).mem x.lift.lift).neg)))
  obtain ⟨N, w⟩ := s.collect_histories P b (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (cut_iff limit (projectum_le limit) x).mp hx
    specialize e a ha
    unfold Bound at e
    push Not at e
    obtain ⟨n, r, g, j, l⟩ := e
    obtain ⟨t, h, f⟩ := s.at_iff.mpr ⟨_, lt_later n, g⟩
    exact ⟨_, t, h, r, f, j, l⟩)
  obtain ⟨a, ha, h⟩ := s.local_bound N hδ
  obtain ⟨n, hn, t, y, r, g, j, l⟩ := w
    (point limit (ha.trans s.projectum_lt)) ((cut_point limit _).mpr ha)
  obtain ⟨m, mn, f⟩ := s.at_iff.mp ⟨t, y, g⟩
  exact l (h m (mn.trans hn) r f j)

theorem entered_mono (lt : n ≤ m) (g : Entered (s.history n) i x) :
    Entered (s.history m) i x := by
  obtain ⟨t, tn, r, b⟩ := s.entered_iff.mp g
  exact s.entered_iff.mpr ⟨t, tn.trans_le lt, r, b⟩

theorem settles (i : Bool) (U : Obj β) (h : ∀ x, Mem x U → s.Oracle i x) :
    ∃ N, ∀ n ≥ N, ∀ x, Mem x U → Entered (s.history n) i x := by
  let P := fun x G => Mem x U → Entered G i x
  have b : Native2 Mem P := by
    have x := (Term.coord (α := Obj β) (n := 2) 0).simple
    have G := (Term.coord (α := Obj β) (n := 2) 1).simple
    exact .matrix ((x.mem (Term.param U).simple).implies (bounded_entered i G x))
  obtain ⟨N, w⟩ := s.collect_histories P b (by
    intro x _
    by_cases hx : Mem x U
    · obtain ⟨j, t⟩ := s.oracle_iff.mp (h _ hx)
      exact ⟨j, fun _ => t⟩
    · exact ⟨first, fun e => (hx e).elim⟩)
  refine ⟨N, ?_⟩
  intro n hn x hx
  obtain ⟨m, mn, g⟩ := w x (oracle_cut (h _ hx))
  exact s.entered_mono (mn.le.trans hn) (g hx)

theorem holes (i : Bool) {δ : Ordinal.{u}} (lt : δ < projectum β) :
    ∃ x, Cut (projectum β) x ∧ ¬ Cut δ x ∧ ¬ s.Oracle i x := by
  by_contra! e
  let P := fun (x G : Obj β) => ¬ Cut δ x → Entered G i x
  have b : Native2 Mem P := by
    have x := (Term.coord (α := Obj β) (n := 2) 0).simple
    have G := (Term.coord (α := Obj β) (n := 2) 1).simple
    exact .matrix ((x.mem (Term.param (point limit (lt.trans s.projectum_lt))).simple).neg.implies
      (bounded_entered i G x))
  obtain ⟨N, w⟩ := s.collect_histories P b (by
    intro x h
    by_cases hx : Cut δ x
    · exact ⟨first, fun z => (z hx).elim⟩
    · obtain ⟨j, t⟩ := s.oracle_iff.mp (e _ h hx)
      exact ⟨j, fun _ => t⟩)
  obtain ⟨x, hx, z, y⟩ := s.gap N δ lt
  obtain ⟨m, mn, g⟩ := w x hx
  exact y i (s.entered_mono mn.le (g z))

end Construction
end
end OrdinalRecursion.OrdinalSubset
