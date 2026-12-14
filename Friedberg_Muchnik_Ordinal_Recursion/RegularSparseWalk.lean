module

public import Friedberg_Muchnik_Ordinal_Recursion.HighObjects
public import Friedberg_Muchnik_Ordinal_Recursion.PairCardinals
public import Friedberg_Muchnik_Ordinal_Recursion.HighRegular
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Regular.Path

@[expose] public section
open Ordinal Order High Pairing
open Eval (pair simple_pair)

universe u
variable {β δ : Ordinal.{u}} {z B D E a b x y r q : Obj β}

def Link (B q r : Obj β) : Prop :=
  SuccessorGraph (fst q) (fst r) ∧ Mem (pair (snd q) (snd r)) B

def Valid (z B a D : Obj β) : Prop :=
  ∀ r, Mem r D → (fst r = z ∧ snd r = a) ∨ ∃ q, Mem q D ∧ Link B q r

def Reaches (z B a n x : Obj β) : Prop :=
  ∃ D, Valid z B a D ∧ ∃ r, Mem r D ∧ fst r = n ∧ snd r = x

theorem base (h : IsSuccLimit β) (B a : Obj β) : Reaches (zeroObj h) B a (zeroObj h) a := by
  let r := pair (zeroObj h) a
  have eq : fst r = zeroObj h ∧ snd r = a := ⟨fst_pair _ _, snd_pair _ _⟩
  refine ⟨(ops h).singleton r, ?_, r, ((ops h).singleton_spec _ _).mpr rfl, eq⟩
  intro t m
  obtain rfl := ((ops h).singleton_spec _ _).mp m
  exact .inl eq

noncomputable def num (h : IsSuccLimit β) (n : ℕ) :=
  point h ((natCast_lt_omega0 n).trans_le (omega0_le_of_isSuccLimit h))

theorem extend (h : IsSuccLimit β) {n : ℕ} (t : Reaches (zeroObj h) B a (num h n) x)
    (e : Mem (pair x y) B) : Reaches (zeroObj h) B a (num h (n+1)) y := by
  obtain ⟨D, v, q, m, s, f⟩ := t
  let r := pair (num h (n+1)) y
  let T := (ops h).union D ((ops h).singleton r)
  have mem (p : Obj β) : Mem p T ↔ Mem p D ∨ p = r := by
    unfold T
    rw [(ops h).union_spec, (ops h).singleton_spec]
  refine ⟨T, ?_, r, (mem _).mpr (.inr rfl), fst_pair _ _, snd_pair _ _⟩
  intro p hp
  rcases (mem _).mp hp with mp | rfl
  · rcases v p mp with b | ⟨j, mj, o⟩
    · exact .inl b
    · exact .inr ⟨j, (mem _).mpr (.inl mj), o⟩
  · right
    refine ⟨q, (mem _).mpr (.inl m), ?_⟩
    simp only [Link, r, fst_pair, snd_pair, s, f, successor_iff]
    exact ⟨by change insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet =
                ((↑(n+1) : Ordinal.{u})).toZFSet
              rw [Nat.cast_succ, toZFSet_add_one], e⟩

theorem step (h : IsSuccLimit β) {n : ℕ} (t : Reaches (zeroObj h) B a (num h (n+1)) x) :
    ∃ y, Reaches (zeroObj h) B a (num h n) y ∧ Mem (pair y x) B := by
  obtain ⟨D, v, r, m, s, f⟩ := t
  rcases v _ m with ⟨g, _⟩ | ⟨q, b, j, u⟩
  · have eq : ((↑(n+1) : Ordinal.{u})) = 0 :=
      toZFSet_injective (congrArg Subtype.val (s.symm.trans g))
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) eq).elim
  · have k : (fst r).val = (↑(n+1) : Ordinal.{u}).toZFSet := congrArg Subtype.val s
    obtain ⟨i, _, ei⟩ := mem_toZFSet_iff.mp (k ▸ j.1 :
      (fst q).val ∈ (↑(n+1) : Ordinal.{u}).toZFSet)
    have t := (successor_iff _ _).mp j
    rw [k, ← ei, ← toZFSet_add_one, toZFSet_injective.eq_iff, Nat.cast_succ] at t
    have eq : i = (n : Ordinal.{u}) := succ_injective t
    refine ⟨snd q, ⟨D, v, q, b, Subtype.ext ?_, rfl⟩, by rwa [← f]⟩
    rw [← ei, eq]
    rfl

theorem unique (h : IsSuccLimit β)
    (single : ∀ k x y : Obj β, Mem (pair k x) B → Mem (pair k y) B → x = y)
    {n : ℕ} (t : Reaches (zeroObj h) B a (num h n) x)
    (u : Reaches (zeroObj h) B a (num h n) y) : x = y := by
  induction n generalizing x y with
  | zero =>
    have first {w : Obj β} (g : Reaches (zeroObj h) B a (num h 0) w) : w = a := by
      obtain ⟨T, v, r, m, s, f⟩ := g
      rcases v _ m with b | ⟨q, _, j, _⟩
      · exact f.symm.trans b.2
      · have k := j.1
        rw [s] at k
        change (fst q).val ∈ (↑(0 : ℕ) : Ordinal.{u}).toZFSet at k
        rw [Nat.cast_zero, toZFSet_zero] at k
        exact (ZFSet.notMem_empty _ k).elim
    exact (first t).trans (first u).symm
  | succ n ih =>
    obtain ⟨i, p, g⟩ := step h t
    obtain ⟨j, q, f⟩ := step h u
    obtain rfl := ih p q
    exact single _ _ _ g f

end
end OrdinalRecursion.Regular.Path
