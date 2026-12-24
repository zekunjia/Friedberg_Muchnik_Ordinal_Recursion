module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalInversion
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalJumps

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order
open scoped Classical Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)
  {R J S : ℕ → Prop} {D X Y : Obj β → Prop}

theorem realize (r : Oracle h R) (j : Jump R J) (c : sigmaOneCof β < β)
    (a : CE J S) (b : oracle J ≤ᵀ oracle S) :
    ∃ A, Native1 Mem (Numbers h A) ∧ oracle (Z e R (Numbers h A)) ≡ᵀ oracle S := by
  obtain ⟨A, u, v⟩ := Inversion.invert e r j c a b
  have l := (omega0_le_of_isSuccLimit (sigmaOneCof_limit h)).trans_lt c
  obtain ⟨p, _, w⟩ := realized_jump e r l u
  exact ⟨_, p, TuringEquivalent.trans _ _ _ w v⟩

theorem interval_native (r : Oracle h R) (j : Jump R J) (c : sigmaOneCof β < β)
    (d : oracle (Z e R D) ≡ᵀ oracle J) (a : CE J S) (b : oracle J ≤ᵀ oracle S) :
    ∃ A, Native1 Mem (Numbers h A) ∧ Strong Mem D (Numbers h A) ∧
      Strong Mem (Numbers h A) (diagonal h) ∧ oracle (Z e R (Numbers h A)) ≡ᵀ oracle S := by
  obtain ⟨A, n, k⟩ := realize e r j c a b
  exact ⟨_, n, (strong_iff e r).mpr (d.1.trans (b.trans k.2)), diagonal_complete h n, k⟩

theorem representative (r : Oracle h R) (j : Jump R J) (c : sigmaOneCof β < β)
    (d : oracle (Z e R D) ≡ᵀ oracle J) (n : Native1 Mem X) (b : Strong Mem D X) :
    ∃ A, Native1 Mem (Numbers h A) ∧ SameDegree (Numbers h A) X := by
  obtain ⟨a, k⟩ := native_range e r j n
  obtain ⟨A, p, v⟩ := realize e r j c a (d.2.trans (((strong_iff e r).mp b).trans k.2))
  exact ⟨A, p, (strong_iff e r).mpr (v.1.trans k.1), (strong_iff e r).mpr (k.2.trans v.2)⟩

structure Representative (β : Ordinal.{u}) where
  pred : Obj β → Prop

instance : Preorder (Representative β) where
  le A B := Strong Mem A.pred B.pred
  le_refl A := Strong.refl Mem A.pred
  le_trans _ _ _ a b := Strong.trans a b

abbrev StrongDegree (β : Ordinal.{u}) := Antisymmetrization (Representative β) (· ≤ ·)

def degree (X : Obj β → Prop) : StrongDegree β :=
  toAntisymmetrization (· ≤ ·) ⟨X⟩

noncomputable def tdegree (A : ℕ → Prop) : TuringDegree :=
  toAntisymmetrization TuringReducible (oracle A)

theorem degree_le : degree X ≤ degree Y ↔ Strong Mem X Y := Iff.rfl

theorem tdegree_le {P Q} : tdegree P ≤ tdegree Q ↔ oracle P ≤ᵀ oracle Q := Iff.rfl

theorem tdegree_eq {P Q} : tdegree P = tdegree Q ↔ oracle P ≡ᵀ oracle Q :=
  toAntisymmetrization_eq _ _ _

def Interval (h : IsSuccLimit β) (D : Obj β → Prop) (q : StrongDegree β) :=
  ∃ X, Native1 Mem X ∧ Strong Mem D X ∧ Strong Mem X (diagonal h) ∧ degree X = q

def Range (J : ℕ → Prop) (q : TuringDegree) :=
  ∃ A, CE J A ∧ oracle J ≤ᵀ oracle A ∧ tdegree A = q

theorem iso (r : Oracle h R) (j : Jump R J) (c : sigmaOneCof β < β)
    (d : oracle (Z e R D) ≡ᵀ oracle J) :
    ∃ F : {q // Interval h D q} ≃o {q // Range J q},
      ∀ q X, q.val = degree X → (F q).val = tdegree (Z e R X) := by
  have a (q : {q // Interval h D q}) :
      ∃ z : {q // Range J q}, ∀ X, q.val = degree X → z.val = tdegree (Z e R X) := by
    obtain ⟨X, n, b, _, l⟩ := q.property
    obtain ⟨p, u⟩ := native_range e r j n
    refine ⟨⟨_, _, p, d.2.trans (((strong_iff e r).mp b).trans u.2), tdegree_eq.mpr u⟩,
      fun Y y => tdegree_eq.mpr ⟨?_, ?_⟩⟩
    · exact (strong_iff e r).mp (degree_le.mp (l.trans y).le)
    · exact (strong_iff e r).mp (degree_le.mp (l.trans y).ge)
  choose F k using a
  have s (x y) : F x ≤ F y ↔ x ≤ y := by
    obtain ⟨X, _, _, _, l⟩ := x.property
    obtain ⟨Y, _, _, _, p⟩ := y.property
    change (F x).val ≤ (F y).val ↔ x.val ≤ y.val
    rw [k x X l.symm, k y Y p.symm, ← l, ← p, tdegree_le, degree_le, strong_iff e r]
  have i : Function.Injective F := fun x y u =>
    le_antisymm ((s x y).mp u.le) ((s y x).mp u.ge)
  have v : Function.Surjective F := by
    intro y
    obtain ⟨S, a, b, t⟩ := y.property
    obtain ⟨A, n, l, p, u⟩ := interval_native e r j c d a b
    let x : {q // Interval h D q} := ⟨_, _, n, l, p, rfl⟩
    exact ⟨x, Subtype.ext ((k x _ rfl).trans ((tdegree_eq.mpr u).trans t))⟩
  exact ⟨⟨Equiv.ofBijective F ⟨i, v⟩, s _ _⟩, k⟩

/-- When the projectum and the Σ₁-cofinality are ω below β, the interval
of β-r.e. strong degrees from the half-jump through the complete degree
is isomorphic to the Turing degrees of sets c.e. in R′ and above R′.
The isomorphism uses all mixed answers, preserves binary joins, and sends
the endpoints to R′ and R′′. Every degree in the interval is represented
by a β-r.e. subset of ω. -/
theorem degree_range (h : IsSuccLimit β) (p : projectum β = ω) (c : sigmaOneCof β = ω)
    (b : ω < β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (w : Weak Mem (diagonal h) D) :
    ∃ (e : Enumeration h) (R J L : ℕ → Prop), Oracle h R ∧ Jump R J ∧ Jump J L ∧
      (∃ F : {q // Interval h D q} ≃o {q // Range J q},
        ∀ q X, q.val = degree X → (F q).val = tdegree (Z e R X)) ∧
      (∀ X Y, tdegree (Z e R (join h X Y)) = tdegree (merge (Z e R X) (Z e R Y))) ∧
      tdegree (Z e R D) = tdegree J ∧ tdegree (Z e R (diagonal h)) = tdegree L ∧
      ∀ X, Native1 Mem X → Strong Mem D X →
        ∃ A, Native1 Mem (Numbers h A) ∧ SameDegree (Numbers h A) X := by
  obtain ⟨e⟩ := enumeration h p c
  obtain ⟨R, r⟩ := exists_oracle h e
  have j := half_jump e r n m w
  have d := negative_equiv e R D
  have y := c.trans_lt b
  exact ⟨e, R, _, _, r, j, top_jump e r j b n m w, iso e r j y d.symm,
    fun _ _ => tdegree_eq.mpr (join_equiv e r), tdegree_eq.mpr d.symm,
    tdegree_eq.mpr (negative_equiv e _ _).symm, fun _ => representative e r j y d.symm⟩

end OrdinalRecursion.Splitting.Numerical

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

/-- When the projectum and Σ₁-cofinality are both ω < β, every enumerable
strong degree at or above the half-jump has an enumerable representative contained in ω. -/
theorem numerical_representatives (h : IsSuccLimit β) (p : projectum β = ω)
    (c : sigmaOneCof β = ω) (b : ω < β) :
    ∃ D, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      StrictlyBelow (fun _ => False) D ∧ StrictlyBelow D (diagonal h) ∧
      ∀ X, Native1 Mem X → Strong Mem D X →
        ∃ A, Native1 Mem (Numerical.Numbers h A) ∧ SameDegree (Numerical.Numbers h A) X := by
  obtain ⟨D, n, m, w, z, y, _⟩ := exists_half_jump h (c.trans_lt b)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, a⟩ := Numerical.degree_range h p c b n m w
  exact ⟨D, n, m, w, z, y, a⟩

end OrdinalRecursion.Splitting
