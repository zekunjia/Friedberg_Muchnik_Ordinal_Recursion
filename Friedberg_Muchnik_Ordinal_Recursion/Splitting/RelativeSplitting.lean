module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeTests
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeSeparation

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)

variable (T : Tests B)

theorem part_dec (a : Total B f) (i : ℕ) :
    Dec B (fun n => part T f (unpair n).2 i (unpair n).1) :=
  equal (owner_total Total.right ((state_total T a).comp Total.right) Total.left) (Total.const i)

theorem piece_semi (a : Total B f) (i : ℕ) : Semi B (piece T f i) :=
  semi_search (p := fun x s => part T f s i x) (part_dec T a i) (fun _ => Iff.rfl)

theorem piece_le (a : Total B f) (p : ∀ x, A x ↔ ∃ k, f (pair x k) = 0)
    (u : oracle B ≤ᵀ oracle A) (i : ℕ) (hi : i ≠ 0) :
    oracle (piece T f i) ≤ᵀ oracle A := by
  have lift : ∀ {P}, Dec B P → Dec A P := fun v => total_iff.mp ((total_iff.mpr v.val).trans u)
  have v := lift (part_dec T a i)
  have l := lift (listed_dec Total.right ((state_total T a).comp Total.right) Total.left)
  have d : Dec A (fun n => A (unpair n).1) := Total.call Total.left
  apply Semi.decide (semi_search (p := fun x s => part T f s i x) v (fun _ => Iff.rfl))
  apply semi_search (p := fun x s => ¬ A x ∨ present T f s x ∧ ¬ part T f s i x)
    (d.neg.disj (l.conj v.neg))
  intro x
  constructor
  · intro h
    by_cases b : A x
    · obtain ⟨s,c⟩ := appears T f ((p x).mp b).choose_spec
      exact ⟨s,.inr ⟨c,fun z => h ⟨s,z⟩⟩⟩
    · exact ⟨0,.inl b⟩

  · rintro ⟨s,q⟩ ⟨t,w⟩
    have g : present T f t x := fun e => hi (Eq.trans (Eq.symm w) e)
    rcases q with b | ⟨m,b⟩
    · exact b ((p x).mpr (entered T f g).1)
    · exact b ((permanent T f (le_max_left s t) m).symm.trans
        ((permanent T f (le_max_right s t) g).trans w))

theorem union_turing_le {P Q : ℕ → Prop} (p : ∀ x, A x ↔ P x ∨ Q x)
    (u : oracle P ≤ᵀ oracle R) (v : oracle Q ≤ᵀ oracle R) : oracle A ≤ᵀ oracle R :=
  total_iff.mpr (((show Dec R P from total_iff.mp u).disj (total_iff.mp v)).congr
    (fun i => (p i).symm)).val

include e

theorem semi (r : Oracle h R) (u : oracle R ≤ᵀ oracle B) (c : CE B A) : Semi B A := by
  obtain ⟨F, l, q⟩ := c
  have l' : Nat.RecursiveIn {oracle (merge B B)} F := by
    apply Nat.RecursiveIn.subst l
    intro g v
    obtain rfl := Set.mem_singleton_iff.mp v
    exact total_iff.mp (merge_left _ _)
  obtain ⟨k,g⟩ := universal e r B l'
  apply semi_search (p := fun i j => checked e R B k i (unpair j).1 (unpair j).2 B)
  · apply (tests e r u).compute (P := fun _ => B) (Total.const k) Total.left
      (Total.left.comp Total.right) (Total.right.comp Total.right)
    intro n j _ m
    exact Total.call m
  · intro i
    rw [q, Part.dom_iff_mem]
    constructor
    · rintro ⟨o,v⟩
      obtain ⟨w,m⟩ := (g i o).mp v
      exact ⟨pair o w, by simpa only [unpair_pair] using m⟩
    · rintro ⟨j,d⟩
      exact ⟨_,(g i _).mpr ⟨_,d⟩⟩

theorem split (r : Oracle h R) (u : oracle R ≤ᵀ oracle B) :
    ∀ S, CE B S → oracle B ≤ᵀ oracle S → ¬ oracle S ≤ᵀ oracle B →
      ∃ P Q, CE B P ∧ CE B Q ∧ oracle B ≤ᵀ oracle P ∧ oracle B ≤ᵀ oracle Q ∧
        ¬ oracle P ≤ᵀ oracle B ∧ ¬ oracle Q ≤ᵀ oracle B ∧
        ¬ oracle S ≤ᵀ oracle P ∧ ¬ oracle S ≤ᵀ oracle Q ∧ oracle S ≡ᵀ oracle (merge P Q) := by
  intro S c d g
  obtain ⟨f, a, p⟩ := semi e r u c

  let t := tests e r u
  let P := piece t f 1
  let Q := piece t f 2
  have m := cover (T := t) p
  have x := separates p t a g (i := 1) (.inl rfl)
  have y := separates p t a g (i := 2) (.inr rfl)
  have b := semi_of_le (TuringReducible.rfl (f := oracle B))
  have l := merge_right B P
  have z := merge_right B Q
  refine ⟨merge B P, merge B Q, (b.merge (piece_semi t a 1)).ce,
    (b.merge (piece_semi t a 2)).ce, merge_left .., merge_left .., ?_, ?_, x, y,
    union_turing_le m (l.trans (merge_left ..)) (z.trans (merge_right ..)),
    merge_le (merge_le d (piece_le t a p d 1 (by decide)))
      (merge_le d (piece_le t a p d 2 (by decide)))⟩
  · exact fun j => y (union_turing_le m (l.trans (j.trans (merge_left ..))) z)
  · exact fun j => x (union_turing_le m l (z.trans (j.trans (merge_left ..))))

end
end OrdinalRecursion.Splitting.Numerical.Routing
