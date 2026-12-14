module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmega.Cardinal

namespace OrdinalRecursion.AlephOmega

@[expose] public section

open Ordinal Order

universe u

variable {ρ μ : Ordinal.{u}}

noncomputable def nextCard (ρ : Ordinal.{u}) : Ordinal.{u} :=
  sInf {μ | ρ < μ ∧ LCardinal μ}

theorem next_spec (ρ : Ordinal.{u}) : ρ < nextCard ρ ∧ LCardinal (nextCard ρ) :=
  csInf_mem (s := {μ | ρ < μ ∧ LCardinal μ}) (above ρ)

theorem next_le (r : LCardinal μ) (lt : ρ < μ) : nextCard ρ ≤ μ :=
  csInf_le (s := {μ | ρ < μ ∧ LCardinal μ}) ⟨0, fun _ _ => zero_le⟩ ⟨lt, r⟩

noncomputable def sequence : ℕ → Ordinal.{u}
  | 0 => ω
  | n + 1 => nextCard (sequence n)

theorem seq_card (n : ℕ) : LCardinal (sequence.{u} n) := by
  cases n with
  | zero => exact omega_card
  | succ n => exact (next_spec (sequence n)).2

theorem seq_lt (n : ℕ) : sequence.{u} n < sequence (n + 1) :=
  (next_spec (sequence n)).1

theorem seq_mono : StrictMono (sequence.{u}) := strictMono_nat_of_lt_succ seq_lt

theorem seq_ge (n : ℕ) : ω ≤ sequence.{u} n := seq_mono.monotone (Nat.zero_le _)

noncomputable def alpha : Ordinal.{u} := ⨆ n, sequence n

theorem below_iff : μ < alpha ↔ ∃ n, μ < sequence n := Ordinal.lt_iSup_iff

theorem seq_below (n : ℕ) : sequence.{u} n < alpha := below_iff.mpr ⟨_, seq_lt n⟩

theorem omega_lt_alpha : ω < alpha.{u} := seq_below 0

theorem alpha_card : LCardinal alpha.{u} := by
  intro β h b
  refine ⟨b, ?_⟩
  intro δ hd t
  obtain ⟨n, hn⟩ := below_iff.mp hd
  exact (seq_card n β h ((seq_below n).trans b)).2 _ hn
    (InternalTarget.restrict h t (seq_below n).le)

theorem alpha_limit : IsSuccLimit alpha.{u} := alpha_card.limit omega_lt_alpha.le

theorem seq_iff : (∃ n, μ = sequence n) ↔ ω ≤ μ ∧ μ < alpha ∧ LCardinal μ := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨seq_ge n, seq_below n, seq_card n⟩
  · rintro ⟨w, b, c⟩
    obtain ⟨n, lt⟩ := below_iff.mp b
    induction n with
    | zero => exact (lt.not_ge w).elim
    | succ n ih =>
      rcases lt_trichotomy μ (sequence n) with l|e|g
      · exact ih l
      · exact ⟨n, e⟩
      · exact (lt.not_ge (next_le c g)).elim

end
end OrdinalRecursion.AlephOmega
