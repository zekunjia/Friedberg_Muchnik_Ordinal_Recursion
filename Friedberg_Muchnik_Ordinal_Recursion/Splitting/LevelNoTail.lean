module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelSupply
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelChainTest

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L : Obj height.{u}} {F S : Obj height.{u} → Prop}
  {R E : Obj height.{u} → Obj height → Prop}

def Joint (L : Obj height.{u}) (S F : Obj height → Prop)
    (E R : Obj height → Obj height → Prop) (x t : Obj height) :=
  (∃ y, Mem y t ∧ R x y) ∧ ∃ K U, Graph omegaOne alephL x K ∧ Graph omegaOne alephL t U ∧
    Supply L S F E K U

theorem joint_expanded (L : Obj height.{u}) (s : Matrix S) (f : Matrix F)
    (n : Native2 Mem E) (r : Expanded R) : Expanded (Joint L S F E R) := by
  intro Γ Δ φ v x t a d
  have K := Argument.last (φ := φ) (v := v)
  have U := Argument.last (φ := extend φ) (v := Bind v)
  have h := ((K.mem d.lift).conj (r a.lift K)).ex
  exact h.conj ((a.lift.lift.heightGraph K.lift).conj
    ((d.lift.lift.heightGraph U).conj (external_supply L s f n K.lift U))).ex.ex

theorem stationary_of_frequent (l : Included L rows) (s : Matrix S) (f : Matrix F)
    (n : Native2 Mem E) (a : Sound L S F E) (e : Frequent L S F E) :
    StationaryChains S (Range L E) := by
  intro R r t
  have b : ∀ x, Mem x time → ∃ y, Mem y time ∧ Joint L S F E R x y := by
    intro x m
    obtain ⟨j, hj, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).1 m
    obtain ⟨y, u, v⟩ := t _ m
    obtain ⟨i, hi, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).1 u
    obtain ⟨k, hk, p⟩ := supply_exists l s e (segment_cut hj)
    have w := max_lt (omegaOne_limit.succ_lt hi) hk
    exact ⟨idx w, (cut_point limit _).2 w,
      ⟨_, (point_mem limit _ _).2 ((lt_succ i).trans_le (le_max_left _ _)), v⟩,
      _, _, idx_graph hj, idx_graph w, supply_mono p (segment_incl hk w (le_max_right _ _))⟩
  obtain ⟨γ, d, u, c⟩ := Expanded.close (joint_expanded L s f n r) b
  have h : ClosedAt R γ := by
    intro x m
    obtain ⟨_, z, ⟨y, p, q⟩, _⟩ := c _ m
    exact ⟨y, Cut.of_mem z p, q⟩
  have p : ∀ j, ∀ hj : j < γ, Supply L S F E (segment (hj.trans d)) (segment d) := by
    intro j hj
    obtain ⟨t', z, _, K, U, k, v, o⟩ := c (idx (hj.trans d)) ((cut_point limit _).2 hj)
    obtain ⟨i, hi, rfl⟩ := (cut_iff limit (d.trans (one_lt_alpha.trans proper)).le _).1 z
    obtain rfl := k.right_unique (idx_graph (hj.trans d))
    obtain rfl := v.right_unique (idx_graph (hi.trans d))
    exact supply_mono o (segment_incl _ d hi.le)
  obtain ⟨T, g⟩ := table_exists n (segment_cut d)
  obtain ⟨X, x⟩ := f.maximum (segment_cut d)
  obtain ⟨Y, y⟩ := s.maximum (segment_cut d)
  refine ⟨γ, d, u, h, localRange L (segment d) T, Y, ⟨T, g, rfl⟩,
    range_chain g.1 L T, (mem_range g.1).2 ⟨X, (mem_words_iff (block_small g.1)).2
      (fun _ m => ((x _).1 m).1), ?_⟩, y⟩
  have i : Mem (zeroObj limit) (segment d) :=
    (point_mem limit _ _).2 (omega0_pos.trans_le (alephL_mem _).1)
  exact obj_ext fun z => ⟨image_covers d u g x y p z, image_sound a g i x y z⟩

/-- A sound strict Σ₂ comparison cannot, for each successful matrix
question, supply successful lists arbitrarily far out in the levels,
unless success of matrix questions already has a strict Σ₂ test. -/
theorem strict_of_tail (l : Included L rows) (s : Matrix S) (f : Matrix F)
    (r : StrictGraph Mem R)
    (a : ∀ P Q, R P Q → Lists L F Q → Success S P)
    (t : ∀ P, Success S P → ∀ K, Cut alpha K → ∃ Q, R P Q ∧ Lists L F Q ∧ Late K Q) :
    StrictPredicate Mem (Success S) := by
  obtain ⟨E, n, eq⟩ := strict_claim r
  have u : Sound L S F E := fun P Q z c p => a P Q ((eq P Q).2 ⟨z, c, p⟩)
  have v : Frequent L S F E := by
    intro P p K k
    obtain ⟨Q, y, q, w⟩ := t P p K k
    obtain ⟨z, c, o⟩ := (eq P Q).1 y
    exact ⟨Q, z, c, o, q, w⟩
  exact strict_of_chains s (range_strict L n) (range_unique L E)
    (stationary_of_frequent l s f n u v)

end OrdinalRecursion.Splitting.Friedman.Levels
