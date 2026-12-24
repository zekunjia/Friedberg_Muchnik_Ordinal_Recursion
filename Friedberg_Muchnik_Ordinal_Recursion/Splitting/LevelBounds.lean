module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelListEquivalence
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanUse

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval ZFSet

universe u
variable {L K V U N X : Obj height.{u}} {F : Obj height.{u} → Prop}
  {E : Obj height.{u} → Obj height → Prop} {β : Ordinal.{u}}

def Witness (L : Obj height.{u}) (F : Obj height → Prop) (E : Obj height → Obj height → Prop)
    (U N : Obj height) :=
  Mem U L → ∃ X z, Exact (fun x => ¬ F x) (block U) X ∧ Mem z N ∧ Output E U X z

def AboveWitness (h : IsSuccLimit β) (b : height < β) (L : Obj height.{u})
    (F : Obj height → Prop) (E : Obj height → Obj height → Prop) (U N : Obj β) :=
  Mem U (up b L) → ∃ X, Mem X (base h b) ∧ ∃ z, Mem z (base h b) ∧
    AboveTop h b F U X ∧ Mem z N ∧ ¬ Raised E (pair U X) z

theorem above_witness (h : IsSuccLimit β) (b : height < β) (U N : Obj height.{u}) :
    AboveWitness h b L F E (up b U) (up b N) ↔ Witness L F E U N := by
  have eq (x y : Obj height) : Eval.pair (up b x) (up b y) = up b (pair x y) := rfl
  unfold AboveWitness AboveTop Witness Output
  simp only [base_exists, base_all, eq, raised_up]
  rfl

theorem bounded_witness (h : IsSuccLimit β) (b : height < β) (f : Matrix F)
    (n : Native2 Mem E) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}
    (a : Term v x) (d : Term v y) :
    Bounded Mem v (fun w => AboveWitness h b L F E (x w) (y w)) := by
  have X := (Term.last (v := v)).lift
  have test := (n.bounded_raised h limit b .last (Term.last (v := Bind v)).lift
    ).subst_last (a.lift.lift.simple_pair X)
  exact (Bounded.mem a (.param (up b L))).implies ((Term.param (base h b)).simple.bex
    ((Term.param (base h b)).simple.bex ((bounded_top h b f a.lift.lift X).conj
      ((Bounded.mem .last d.lift.lift).conj test.neg))))

theorem witness_bound (l : Included L rows) (f : Matrix F) (n : Native2 Mem E)
    (claim : ∀ U X, Higher L F (pair U X) ↔ Claim E U X) :
    ∃ g, InternalMap height omegaOne omegaOne g ∧
      ∀ i, ∀ hi : i < omegaOne, ∀ j, ∀ hj : j < omegaOne, g i = j →
        Witness L F E (segment hi) (segment hj) := by
  have h := isSuccLimit_add height.{u} isSuccLimit_omega0
  have b : height.{u} < height + ω := lt_add_of_pos_right _ omega0_pos
  have p := proper.trans b
  let R := fun x t => ∃ M N, Graph omegaOne alephL x M ∧ Graph omegaOne alephL t N ∧
    AboveWitness h b L F E M N
  have a : Native2 Mem R := by
    have M := (Term.last (v := coords (α := Obj (height.{u} + ω)) 2)).lift
    have u := (enumeration h p).bounded (Term.coord (0 : Fin 2)).lift.lift M
    have k := (enumeration h p).bounded (Term.coord (1 : Fin 2)).lift.lift .last
    exact (SigmaOne.matrix (u.conj (k.conj (bounded_witness h b f n M .last)))).ex.ex
  have dom : ∀ x t, R x t → Cut omegaOne x :=
    fun _ _ ⟨_, _, ⟨i, hi, e, _⟩, _⟩ => mem_toZFSet_iff.mpr ⟨i, hi, e⟩
  have cod : ∀ x t, R x t → Cut omegaOne t :=
    fun _ _ ⟨_, _, _, ⟨j, hj, e, _⟩, _⟩ => mem_toZFSet_iff.mpr ⟨j, hj, e⟩
  have all : ∀ x, Cut omegaOne x → ∃ t, R x t := by
    intro x c
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (one_lt_alpha.trans p).le _).mp c
    suffices ∃ j, ∃ hj : j < omegaOne, Witness L F E (segment hi) (segment hj) by
      obtain ⟨j, hj, u⟩ := this
      exact ⟨up b (idx hj), up b (segment hi), up b (segment hj), ⟨i, hi, rfl, rfl⟩,
        ⟨j, hj, rfl, rfl⟩, (above_witness h b _ _).mpr u⟩
    by_cases d : Mem (segment hi) L
    · obtain ⟨Y, y⟩ := f.maximum (segment_cut hi)
      obtain ⟨z, k, t⟩ := (claim _ _).1 (higher_pair l y d)
      obtain ⟨j, hj, m⟩ := cut_bound k
      exact ⟨j, hj, fun _ => ⟨Y, z, y, m, t⟩⟩
    exact ⟨i, hi, fun m => (d m).elim⟩
  obtain ⟨g, k, t⟩ := restrict_selection h b a dom cod all
  refine ⟨g, k, ?_⟩
  rintro i hi j hj rfl
  obtain ⟨s, hs, eq, M, N, u, v, w⟩ := t i hi
  obtain rfl : M = up b (segment hi) := u.right_unique ⟨i, hi, rfl, rfl⟩
  obtain rfl : N = up b (segment hs) := v.right_unique ⟨s, hs, rfl, rfl⟩
  subst s
  exact (above_witness h b _ _).mp w

end OrdinalRecursion.Splitting.Friedman.Levels
