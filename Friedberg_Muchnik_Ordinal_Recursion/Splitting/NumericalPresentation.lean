module

public import Friedberg_Muchnik_Ordinal_Recursion.Names.Presentation

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)

theorem cut_tag (i : ℕ) : Cut ω (tag h i) := (cut_point h _).mpr (natCast_lt_omega0 i)

theorem tag_mem (i j : ℕ) : Mem (tag h i) (tag h j) ↔ i < j :=
  (point_mem h _ _).trans Nat.cast_lt

theorem number_iff {x : Obj β} : Cut ω x ↔ ∃ n, x = tag h n := by
  constructor
  · intro a
    obtain ⟨i, b, rfl⟩ := (cut_iff h (omega0_le_of_isSuccLimit h) x).mp a
    obtain ⟨n, rfl⟩ := lt_omega0.mp b
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact cut_tag h n

theorem below_tag {x : Obj β} {n : ℕ} :
    Mem x (tag h n) ↔ ∃ i < n, x = tag h i := by
  constructor
  · intro a
    have c : Cut ω x := (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans a (cut_tag h n)
    obtain ⟨i, rfl⟩ := (number_iff h).mp c
    exact ⟨i, (tag_mem h _ _).mp a, rfl⟩
  · rintro ⟨i, b, rfl⟩
    exact (tag_mem h _ _).mpr b

def At (E : ℕ ≃ Obj β) (i x : Obj β) := ∃ n : ℕ, i = tag h n ∧ E n = x

/-- A bijection between the ordinary natural numbers and the entire level
with a Σ₁ graph in both directions. -/
structure Enumeration (h : IsSuccLimit β) where
  E : ℕ ≃ Obj β
  graph : Native2 Mem (At h E)

theorem enumeration (p : projectum β = ω) (c : sigmaOneCof β = ω) :
    Nonempty (Enumeration h) := by
  obtain ⟨N, n⟩ := presentation h (by rw [p, c])
  have t (i) := n.total (tag h i) (by rw [p]; exact cut_tag h i)
  choose f e _ using t
  have b : Function.Bijective f := by
    constructor
    · intro i j eq
      exact (tag_eq h).mp ((n.inverse _).unique (e i) (eq.symm ▸ e j))
    · intro x
      obtain ⟨i, r⟩ := n.list.onto x
      obtain ⟨k, rfl⟩ := (number_iff h).mp (p ▸ n.list.domain _ _ r)
      exact ⟨k, n.list.single _ _ _ (e k) r⟩
  let E := Equiv.ofBijective f b
  refine ⟨⟨E, n.native.congr ?_⟩⟩
  intro w
  constructor
  · intro r
    obtain ⟨k, eq⟩ := (number_iff h).mp (p ▸ n.list.domain _ _ r)
    exact ⟨k, eq, n.list.single _ _ _ (e k) (eq ▸ r)⟩
  · rintro ⟨k, a, u⟩
    rw [a, ← u]
    exact e k

theorem pair_bound (a b : ℕ) :
    max a b * max a b ≤ Nat.pair a b ∧ Nat.pair a b < (max a b + 1) * (max a b + 1) := by
  unfold Nat.pair
  split
  · rw [max_eq_right (show a ≤ b by omega)]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  · rw [max_eq_left (show b ≤ a by omega)]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem pair_order {a b x y : ℕ} (t : max a b < max x y ∨
    (max a b = max x y ∧ (a < x ∨ (a = x ∧ b < y)))) : Nat.pair a b < Nat.pair x y := by
  rcases t with t | ⟨e, t⟩
  · exact (pair_bound a b).2.trans_le ((Nat.mul_le_mul t t).trans (pair_bound x y).1)
  have eq := congrArg (fun n : ℕ => n * n) e
  unfold Nat.pair
  split <;> split
  all_goals
    first | rw [max_eq_left (show b ≤ a by omega)] at eq
          | rw [max_eq_right (show a ≤ b by omega)] at eq
    first | rw [max_eq_left (show y ≤ x by omega)] at eq
          | rw [max_eq_right (show x ≤ y by omega)] at eq
    omega

theorem pair_lt {a b x y : ℕ} :
    Pairing.code.{u} a b < Pairing.code x y → Nat.pair a b < Nat.pair x y := by
  have cm (a b : ℕ) : max (a : Ordinal.{u}) b = ↑(max a b) := by
    rcases le_total a b with q | q
    · rw [max_eq_right (Nat.cast_le.mpr q), max_eq_right q]
    · rw [max_eq_left (Nat.cast_le.mpr q), max_eq_left q]
  rw [code_lt_iff, cm, cm]
  simp only [Nat.cast_lt, Nat.cast_inj]
  exact pair_order

theorem code_nat (a b : ℕ) : Pairing.code.{u} a b = Nat.pair a b := by
  let E (n : ℕ) := Pairing.code.{u} (Nat.unpair n).1 (Nat.unpair n).2
  have back {m n} (lt : E m < E n) : m < n := by
    simpa only [Nat.pair_unpair] using pair_lt lt
  have inj : Function.Injective E := by
    intro m n e
    obtain ⟨x, y⟩ := code_inj.mp e
    exact Nat.pairEquiv.symm.injective (Prod.ext (Nat.cast_inj.mp x) (Nat.cast_inj.mp y))
  have mono : StrictMono E := by
    intro i j lt
    rcases lt_trichotomy (E i) (E j) with u | u | u
    · exact u
    · exact (lt.ne (inj u)).elim
    · exact (lt.asymm (back u)).elim
  have onto (i : Ordinal.{u}) (t : i < ω) : ∃ n, E n = i := by
    obtain ⟨m, e⟩ := lt_omega0.mp ((fst_le i).trans_lt t)
    obtain ⟨n, f⟩ := lt_omega0.mp ((snd_le i).trans_lt t)
    refine ⟨Nat.pair m n, ?_⟩
    simp only [E, Nat.unpair_pair, ← e, ← f, code_unpair]
  have eq (n : ℕ) : E n = n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_trichotomy (E n) n with lt | e | lt
      · obtain ⟨m, f⟩ := lt_omega0.mp (lt.trans (natCast_lt_omega0 n))
        have k := Nat.cast_lt.mp (f ▸ lt : (m : Ordinal.{u}) < n)
        exact (k.ne (inj ((ih m k).trans f.symm))).elim
      · exact e
      · obtain ⟨m, f⟩ := onto _ (natCast_lt_omega0 n)
        have k := back (f.symm ▸ lt : E m < E n)
        exact (k.ne (Nat.cast_inj.mp ((ih m k).symm.trans f))).elim
  simpa only [E, Nat.unpair_pair] using eq (Nat.pair a b)

end OrdinalRecursion.Splitting.Numerical
