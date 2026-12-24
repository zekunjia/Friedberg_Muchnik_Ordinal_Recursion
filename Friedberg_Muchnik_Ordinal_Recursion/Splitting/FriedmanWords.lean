module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Select
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalReflection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanHull
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {γ : Ordinal.{u}} {D P : Obj height.{u}} {R : Obj height.{u} → Obj height → Prop}

theorem bounded_level (p : D.val ∈ S alpha) :
    ∃ i < omegaOne, D.val ∈ S (alephL i) := by
  obtain ⟨ν, n, q⟩ := mem_fine alpha_limit ⟨D.val, p⟩
  obtain ⟨i, hi, a⟩ := cofinal n
  refine ⟨i, hi, ?_⟩
  rw [← C_eq_S ((alephL_mem i).2.limit (alephL_mem i).1)]
  exact C_mono a.le q

theorem small_domain (p : D.val ∈ S alpha) : Small D := by
  obtain ⟨i, hi, q⟩ := bounded_level p
  have b := alephL_lt.mpr hi
  obtain ⟨T, t⟩ := ranks_of_level limit ((alephL_mem i).2.limit (alephL_mem i).1)
    (b.trans proper) (P := D) (fun _ r => (S_transitive _).mem_trans r q)
  exact ⟨_, T, (cut_point limit _).mpr (b.trans_eq projectum_eq.symm), t⟩

theorem subset_small (p : D.val ∈ S alpha) {X : ZFSet.{u}} (x : X ∈ S γ)
    (sub : X ⊆ D.val) : X ∈ S alpha := by
  obtain ⟨i, hi, q⟩ := bounded_level p
  exact small (alephL_lt.mpr hi) x (fun _ m => (S_transitive _).mem_trans (sub m) q)

noncomputable def words (D : Obj height.{u}) : Obj height :=
  Long.select limit (space limit proper) (fun P => Included P D)

theorem mem_words : Mem P (words D) ↔ P.val ∈ S alpha ∧ Included P D :=
  Long.mem_select limit (space limit proper)
    (bounded_included (Term.coord 0).simple (Term.param D).simple)

theorem mem_words_iff (p : D.val ∈ S alpha) : Mem P (words D) ↔ Included P D := by
  refine mem_words.trans (and_iff_right_of_imp fun sub => ?_)
  exact subset_small p P.property (fun _ m => sub (objOfMem (y := P) m) m)

theorem simple_words {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})}
    {X : Γ → Obj height} (x : Simple v X) : Simple v (fun w => words (X w)) :=
  Long.simple_select limit (P := fun w U => Included U (X w)) (Term.param _).simple
    (bounded_included Term.last.simple x.lift)

theorem words_small (p : D.val ∈ S alpha) : (words D).val ∈ S alpha := by
  obtain ⟨i, hi, q⟩ := bounded_level p
  have l := (alephL_mem i).2.limit (alephL_mem i).1
  have j := omegaOne_limit.succ_lt hi
  refine small (alephL_lt.mpr j) (words D).property ?_
  intro X m
  have sub := (mem_words_iff p).mp (show Mem (objOfMem (y := words D) m) _ from m)
  apply (alephL_mem (succ i)).2.reflect l (alephL_mono (lt_succ _))
    (objOfMem (y := words D) m).property
  exact fun _ e => (S_transitive _).mem_trans (sub (objOfMem e) e) q

noncomputable def time : Obj height.{u} := point limit (one_lt_alpha.trans proper)
noncomputable def rows : Obj height.{u} := point limit proper
noncomputable def block (U : Obj height.{u}) : Obj height := productObj U time

theorem block_small (d : Cut alpha D) : (block D).val ∈ S alpha := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit proper.le _).mp d
  exact (S_rudClosed _).prod ((toZFSet_mem_S alpha_limit).mpr hi)
    ((toZFSet_mem_S alpha_limit).mpr one_lt_alpha)

theorem words_injection (d : Cut alpha D) :
    ∃ δ, ∃ b : δ < alpha, ∃ G, InjectionTable (words (block D)) (point limit (b.trans proper)) G := by
  obtain ⟨V, G, c, g⟩ := small_domain (words_small (block_small d))
  rw [projectum_eq] at c
  obtain ⟨δ, b, rfl⟩ := (cut_iff limit proper.le _).mp c
  exact ⟨δ, b, G, g⟩

theorem products_small (ds : List (Obj height.{u})) (m : ∀ x ∈ ds, x.val ∈ S alpha) :
    (ds.foldr productObj ((ops limit).singleton (ops limit).empty)).val ∈ S alpha := by
  induction ds with
  | nil =>
    change ({∅} : ZFSet.{u}) ∈ S alpha
    simpa using (S_rudClosed _).upair (empty_mem_S alpha_limit.{u}) (empty_mem_S alpha_limit)
  | cons d ds ih =>
    exact (S_rudClosed _).prod (m d (.head _)) (ih fun x h => m x (.tail _ h))

/-- On any domain belonging to the projectum level, a whole table of
either sign of a Σ₁ predicate has a uniform strict Σ₂ value test. -/
theorem words_trace (n : Native2 Mem R) (s : Bool) :
    ∃ V : ObjRel3 height.{u},
      (∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj height)} {a D T : Γ → Obj height},
        Term v a → Term v D → Term v T → SigmaTwo Mem v (fun w => V (a w) (D w) (T w))) ∧
      ∀ D, D.val ∈ S alpha → ∀ a, (∃! T, V a D T) ∧
        ∀ T, V a D T ↔ Exact (fun x => SignedProp s (R a x)) D T := by
  obtain ⟨V, v, t⟩ := n.strict_trace_test limit cof_below s
  refine ⟨V, v, fun D p => ?_⟩
  obtain ⟨K, G, d, g⟩ := small_domain p
  obtain ⟨μ, lt, rfl⟩ := (cut_iff limit (projectum_le limit) K).mp d
  exact t lt g

end
end OrdinalRecursion.Splitting.Friedman
