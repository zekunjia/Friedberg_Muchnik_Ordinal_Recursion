module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalReflection
public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.Recursion

@[expose] public section

namespace OrdinalRecursion.Splitting.BlockCover

open Ordinal Order ZFSet NativeRun

universe u
variable {β γ α : Ordinal.{u}} {x y z : Obj β}

theorem last_block (h : IsSuccLimit β) (w : ω < β) (n : ¬ LimitLevels β) :
    ∃ γ < β, IsSuccLimit γ ∧ γ + ω = β := by
  obtain ⟨a, ⟨p, e⟩, _⟩ := existsUnique_level h
  induction a using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl _ p).elim
  | add_one a _ =>
    rw [mul_add_one] at e
    have z : 0 < a := lt_of_le_of_ne zero_le (fun eq => by
      rw [← eq, mul_zero, zero_add] at e
      exact w.ne e)
    exact ⟨ω * a, e ▸ lt_add_of_pos_right _ omega0_pos,
      isSuccLimit_mul_left isSuccLimit_omega0 z, e⟩
  | limit a ha _ =>
    apply False.elim
    apply n
    intro ν t
    rw [← e] at t
    obtain ⟨j, hj, lt⟩ := (lt_mul_iff_of_isSuccLimit ha).mp t
    have z : 0 < j := lt_of_le_of_ne zero_le (fun eq => by
      rw [← eq, mul_zero] at lt
      exact lt.not_ge zero_le)
    exact ⟨ω * j, ((isNormal_mul_right omega0_pos).strictMono hj).trans_eq e,
      isSuccLimit_mul_left isSuccLimit_omega0 z, lt⟩

def Step (z x H y : Obj β) :=
  ((¬ ∃ i, Mem i x ∧ SuccessorGraph i x) ∧ z = y) ∨
  ∃ i a, SuccessorGraph i x ∧ RowAt H i a ∧ SuccessorGraph a y

theorem native (h : IsSuccLimit β) : Native4 (@Mem β) Step := by
  let _ : Nonempty (Obj β) := ⟨point h h.pos⟩
  have c := @Term.coord (Obj β) 4
  have i := Term.last (v := coords (α := Obj β) 4)
  have u := ((c 1).simple.bex (Bounded.successor i (c 1).lift)).neg
  exact (SigmaOne.matrix (u.conj (.eq (c 0) (c 3)))).disj
    (SigmaOne.matrix ((Bounded.successor i.lift (c 1).lift.lift).conj
      ((Bounded.rowAt (c 2).lift.lift i.lift .last).conj
        (.successor .last (c 3).lift.lift)))).ex.ex

theorem single : NativeRun.Single (Step (β := β)) := by
  intro z x H v y a ry ra
  rcases ry with ⟨u, rfl⟩|⟨i, t, m, r, p⟩ <;> rcases ra with ⟨d, rfl⟩|⟨j, s, n, q, e⟩
  · rfl
  · exact (u ⟨j, n.1, n⟩).elim
  · exact (d ⟨i, m.1, m⟩).elim
  have ij : i = j := by
    rcases n.2.2 i m.1 with eq|e
    · exact eq
    rcases m.2.2 j n.1 with eq|f
    · exact eq.symm
    exact (mem_asymm e f).elim
  subst j
  obtain rfl := v.1.unique r q
  exact Subtype.ext (((successor_iff _ _).1 p).symm.trans ((successor_iff _ _).1 e))

theorem total : Total (Step (β := β)) := by
  intro z x H v
  by_cases ht : ∃ i, Mem i x ∧ SuccessorGraph i x
  · obtain ⟨i, m, p⟩ := ht
    obtain ⟨a, q, _⟩ := v.2.2 i m
    exact ⟨⟨_, (S_rudClosed _).insert a.property a.property⟩, .inr ⟨i, a, p, q,
      (successor_iff _ _).2 rfl⟩⟩
  exact ⟨_, .inl ⟨ht, rfl⟩⟩

theorem cof (h : IsSuccLimit β) (b : γ < β) (eq : γ + ω = β) : sigmaOneCof β = ω := by
  have w := omega0_le_of_isSuccLimit h
  have p := omega0_le_of_isSuccLimit (sigmaOneCof_limit h)
  have m (i) (hi : i < ω) : γ + i < β := ((add_lt_add_iff_left γ).2 hi).trans_eq eq
  have read (i) (hi : i < ω) :
      Value Step (point h b) (point h (hi.trans_le w)) (point h (m i hi)) := by
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hi
    induction n with
    | zero =>
      obtain ⟨H, a, _⟩ := histories h (native h) single total (point h b)
        (point h (hi.trans_le w)) ((cut_point h _).2 (hi.trans_le p))
      refine ⟨H, a, .inl ⟨?_, (point_eq h _ _).2 (by simp)⟩⟩
      rintro ⟨u, hu, _⟩
      obtain ⟨j, hj, _⟩ := mem_toZFSet_iff.1 (show Cut (0 : ℕ) u from hu)
      exact hj.not_ge zero_le
    | succ n ih =>
      have k := natCast_lt_omega0.{u} n
      obtain ⟨H, a, _⟩ := histories h (native h) single total (point h b)
        (point h (hi.trans_le w)) ((cut_point h _).2 (hi.trans_le p))
      have lt : (n : Ordinal.{u}) < (↑(n+1 : ℕ) : Ordinal.{u}) := Nat.cast_lt.mpr n.lt_succ_self
      obtain ⟨r, row, _⟩ := a.2.2 (point h (k.trans_le w)) ((point_mem h _ _).mpr lt)
      obtain rfl := (a.at row).unique single (ih k)
      refine ⟨H, a, .inr ⟨_, _, (successor_iff _ _).2 ?_, row, (successor_iff _ _).2 ?_⟩⟩
      · change insert (n : Ordinal.{u}).toZFSet _ = (↑(n+1 : ℕ) : Ordinal.{u}).toZFSet
        rw [Nat.cast_succ, toZFSet_add_one]
        rfl
      · change insert (γ + n).toZFSet _ = (γ + (↑(n+1 : ℕ) : Ordinal.{u})).toZFSet
        rw [Nat.cast_succ, ← add_assoc, toZFSet_add_one]
        rfl
  refine le_antisymm (recCof_min ⟨w, fun i => γ + i, ⟨w, le_rfl, m, ?_⟩, ?_⟩) p
  · have c := @Term.coord (Obj β) 2
    refine ((SigmaOne.matrix (Bounded.cut h w (c 0))).conj
      ((value_native h (native h)).apply (.param (point h b)) (c 0) (c 1))).congr ?_
    intro v
    constructor
    · rintro ⟨a, s⟩
      obtain ⟨i, hi, e⟩ := (cut_iff h w _).1 a
      rw [e] at s
      exact ⟨i, hi, congrArg Subtype.val e.symm, congrArg Subtype.val ((read _ hi).unique single s)⟩
    · rintro ⟨i, hi, r, e⟩
      have a : point h (hi.trans_le w) = v 0 := Subtype.ext r
      have t : point h (m _ hi) = v 1 := Subtype.ext e
      rw [← a, ← t]
      exact ⟨(cut_point h _).2 hi, read i hi⟩
  · intro j hj
    rw [← eq] at hj
    exact (Ordinal.lt_add_iff omega0_ne_zero).1 hj

end OrdinalRecursion.Splitting.BlockCover
