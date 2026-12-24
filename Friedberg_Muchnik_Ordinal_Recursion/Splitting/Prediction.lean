module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionPowers
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionTransfer
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump

namespace OrdinalRecursion.Splitting.Prediction

@[expose] public section

open Order Ordinal ZFSet Decision

universe u

variable {β μ : Ordinal.{u}}

def Initial (F b G : Obj β) : Prop :=
  Cut (theta β) b ∧ ∀ z, Mem z G ↔ ∃ x, Mem x b ∧ ∃ y, RowAt F x y ∧ z = Eval.pair x y

theorem initial_iff {F b G : Obj β} : Initial F b G ↔ Cut (theta β) b ∧ G = cut b F := by
  simp only [Initial, ← mem_cut]
  exact and_congr_right fun _ => ⟨obj_ext, fun e => e ▸ fun _ => Iff.rfl⟩

theorem initial_native (h : IsSuccLimit β) (F : Obj β) : Native2 Mem (Initial F) := by
  have c := @Term.coord (Obj β) 2
  have t := (theta_le h (names h)).trans (projectum_le h)
  exact .matrix (((Bounded.cut h t (c 0)).conj
    ((c 1).simple.eq (simple_cut (c 0).simple (Term.param F).simple))).congr fun _ => initial_iff.symm)

/-- One graph on the strict enumeration length simultaneously predicts all the
indicated strict Σ₂ sets, with either mark and any smaller ordinal parameter. -/
theorem prediction_exists (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (kt : kappa β < theta β) :
    ∃ F : Obj β, Native2 Mem (RowAt F) ∧ TotalOn (theta β) (RowAt F) ∧
      (∀ u, Mem u F → ∃ x y, Cut (theta β) x ∧ u = Eval.pair x y) ∧
      Native2 Mem (Initial F) ∧ TotalOn (theta β) (Initial F) ∧
      (∀ x z, RowAt F x z → z = (ops h).empty ∨ ∃ i j X, z = Eval.triple i j X ∧
        Mem i (Eval.tag h 2) ∧ Mem j x ∧ (∀ t, Mem t X → Mem t x) ∧ Outer.Record.NoLast x) ∧
      ∀ ρ, MCardinal β ρ → ω < ρ → ρ ≤ theta β → (ρ < theta β ∨ LimitOfCardinals β ρ) →
      ∀ P, StrictPredicate Mem P → ∀ i j, Mem i (Eval.tag h 2) → Cut ρ j →
        ∀ δ < ρ, Marked.Hit h F ρ δ i j P := by
  obtain ⟨F, p⟩ := table_exists h ⟨proper_projectum h hc, kt⟩
  refine ⟨F, .matrix (.rowAt (.param F) (.coord 0) (.coord 1)), fun _ => p.total,
    ?_, initial_native h F, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, hx, y, _, e⟩ := p.1 u hu
    exact ⟨x, y, hx, e⟩
  · intro b hb
    exact ⟨cut b F, initial_iff.mpr ⟨hb, rfl⟩, fun _ u => (initial_iff.mp u).2⟩
  · exact fun _ _ r => p.value (p.1.row r).1 r
  · exact fun _ c w b u _ v _ _ i j _ t => p.hit_strict c w b u i j t v

open Outer

/-- If there is a largest smaller infinite cardinal of the level, prediction
uses a list indexed by that cardinal. The same tail is closed under any given
finite family of partial strict Σ₂ functions of finite arities. -/
theorem prediction_lists (h : IsSuccLimit β) (kt : kappa β < theta β)
    (a : SuccessorData β (theta β) μ) :
    theta β < projectum β ∧
    ∃ (s : Outer.System h a) (L I : Obj β), OrdinalClub (theta β) s.Good ∧
      (∀ y, s.Good y → μ < y ∧ IsSuccLimit y ∧ ClosedPairs y) ∧
      StrictPredicate Mem s.Bad ∧ Families (theta β) μ L I ∧
      ∀ P, StrictPredicate Mem P → ∀ k (arity : Fin k → ℕ)
      (Q : ∀ i, (Fin (arity i) → Obj β) → Obj β → Prop),
        (∀ i, StrictFunction (theta β) (Q i)) →
        ∃ j < theta β, ∀ y (g : s.Good y), j < y →
          (∃ m Z, Cut μ m ∧ Value L (point h (g.2.1.trans a.card.1)) m Z ∧
            ∀ x, Mem x Z ↔ Cut y x ∧ P x) ∧
          ∀ i x z, (∀ r, Cut y (x r)) → Cut (theta β) z → Q i x z → Cut y z := by
  obtain ⟨s⟩ := complete_system h a
  obtain ⟨L, I, t, r⟩ := s.prediction_families
  refine ⟨theta_lt h kt a, s, L, I, s.closed_unbounded,
    fun _ g => ⟨g.1, (s.hull_at_good g).limit, (s.hull_at_good g).closed⟩, s.bad_strict, t, ?_⟩
  intro P p k arity Q f
  obtain ⟨i, hi, u⟩ := r P p
  obtain ⟨j, hj, v⟩ := closed_powers s arity Q f
  refine ⟨_, max_lt hi hj, ?_⟩
  intro y g gt
  obtain ⟨m, Z, w, e⟩ := u y g ((le_max_left _ _).trans_lt gt)
  exact ⟨⟨m, Z, (t.list_domain _ _ _ w).2.1, w, e⟩, v y g ((le_max_right _ _).trans_lt gt)⟩

end
end OrdinalRecursion.Splitting.Prediction
