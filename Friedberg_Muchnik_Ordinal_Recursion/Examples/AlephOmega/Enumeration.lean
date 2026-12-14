module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmega.Index

namespace OrdinalRecursion.AlephOmega

@[expose] public section

open Ordinal Order ZFSet

universe u

variable {β : Ordinal.{u}}

noncomputable def enumeration (i : Ordinal.{u}) : Ordinal.{u} :=
  if a : i < ω then sequence (lt_omega0.mp a).choose else 0

theorem enumeration_nat (n : ℕ) : enumeration.{u} n = sequence n := by
  have h := natCast_lt_omega0.{u} n
  have e : n = (lt_omega0.mp h).choose := Nat.cast_injective (lt_omega0.mp h).choose_spec
  unfold enumeration
  rw [dite_eq_left h]
  exact congrArg sequence e.symm

def Index (h : IsSuccLimit β) (b : alpha < β) (x y : Obj β) : Prop :=
  Cut ω x ∧ Cut alpha y ∧ ∃ G, Mem G (space h b) ∧ Trace h b G ∧ RowAt G x y

theorem index_iff (h : IsSuccLimit β) (b : alpha < β) {x y : Obj β} :
    Index h b x y ↔ Graph ω enumeration x y := by
  constructor
  · rintro ⟨c, a, G, _, t, r⟩
    obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.mp c
    obtain ⟨n, rfl⟩ := lt_omega0.mp hi
    rw [show x = idx h n from Subtype.ext e.symm] at r
    refine ⟨_, hi, e, ?_⟩
    rw [enumeration_nat, trace_value h b t a r]
    rfl
  · rintro ⟨i, hi, e, f⟩
    obtain ⟨n, rfl⟩ := lt_omega0.mp hi
    rw [enumeration_nat] at f
    refine ⟨mem_toZFSet_iff.mpr ⟨_, hi, e⟩, mem_toZFSet_iff.mpr ⟨_, seq_below n, f⟩, ?_⟩
    rw [show x = idx h n from Subtype.ext e.symm,
      show y = value h b n from Subtype.ext f.symm]
    exact finite_trace h b n

section BoundedTests

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {G x y : Γ → Obj β}

theorem bounded_entry (h : IsSuccLimit β) (b : alpha < β)
    (g : Term v G) (a : Term v x) (c : Term v y) :
    Bounded Mem v (fun w => Entry h b (G w) (x w) (y w)) := by
  have i := Term.last (v := v)
  have z := Term.last (v := Bind v)
  have start := (Bounded.eq (R := Mem) a (.param (idx h 0))).conj (.eq c (.param (value h b 0)))
  have least := Bounded.ball c.lift.lift
    ((bounded_card h b .last).implies (Bounded.mem z.lift .last).neg)
  have prev := a.simple.bex (c.lift.simple.bex ((Bounded.rowAt g.lift.lift i.lift z).conj
    ((Bounded.successor i.lift a.lift.lift).conj least)))
  exact (bounded_card h b c).conj (start.disj prev)

theorem bounded_trace (h : IsSuccLimit β) (b : alpha < β) (g : Term v G) :
    Bounded Mem v (fun w => Trace h b (G w)) := by
  have i := Term.last (v := v)
  exact .ball (.param (value h b 0)) (.ball (.param (point h b))
    ((Bounded.rowAt g.lift.lift i.lift .last).implies
      (bounded_entry h b g.lift.lift i.lift .last)))

theorem bounded_enumeration (h : IsSuccLimit β) (b : alpha < β)
    (a : Term v x) (c : Term v y) :
    Bounded Mem v (fun w => Graph ω enumeration (x w) (y w)) := by
  have cert := (Term.param (v := v) (space h b)).simple.bex
    ((bounded_trace h b .last).conj (Bounded.rowAt .last a.lift c.lift))
  exact ((Bounded.cut h (omega0_le_of_isSuccLimit h) a).conj
    ((Bounded.cut h b.le c).conj cert)).congr (fun _ => index_iff h b)

end BoundedTests

theorem enumeration_internal (h : IsSuccLimit β) (b : alpha < β) :
    InternalMap β ω alpha enumeration := by
  apply InternalMap.of_bounded h (omega_lt_alpha.trans b) b _ (bounded_enumeration h b)
  intro i hi
  obtain ⟨n, rfl⟩ := lt_omega0.mp hi
  rw [enumeration_nat]
  exact seq_below n

theorem recCof_eq (h : IsSuccLimit β) (b : alpha < β) : recCof β alpha = ω := by
  refine le_antisymm (recCof_min ⟨omega_lt_alpha.le, _, (enumeration_internal h b).native, ?_⟩)
    (omega0_le_of_isSuccLimit (recCof_limit h b.le alpha_limit))
  intro j hj
  obtain ⟨n, m⟩ := below_iff.mp hj
  refine ⟨n, natCast_lt_omega0 n, ?_⟩
  rw [enumeration_nat]
  exact m.le

end
end OrdinalRecursion.AlephOmega
