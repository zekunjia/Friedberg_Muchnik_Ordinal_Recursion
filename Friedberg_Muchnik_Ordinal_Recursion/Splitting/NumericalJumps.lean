module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalCertificates

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing
open scoped Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)
  {A R B Q : ℕ → Prop}

theorem numbers_le (r : Oracle h R) (u : oracle R ≤ᵀ oracle Q) (a : oracle A ≤ᵀ oracle Q) :
    oracle (fun i => Numbers h A (e.E i)) ≤ᵀ oracle Q := by
  classical
  let d (i : ℕ) := if m : ∃ j, e.E i = tag h j then m.choose else 0
  have p (i j) : d i = j ↔ e.E i = tag h j ∨ (¬ Cut ω (e.E i) ∧ tag h j = tag h 0) := by
    unfold d
    split
    · next m =>
      rw [or_iff_left (fun w => w.1 ((number_iff h).mpr m))]
      exact ⟨fun eq => m.choose_spec.trans ((tag_eq h).mpr eq),
        fun z => (tag_eq h).mp (m.choose_spec.symm.trans z)⟩
    · next m =>
      rw [or_iff_right (fun t => m ⟨j, t⟩), and_iff_right (mt (number_iff h).mp m), tag_eq, eq_comm]
  have k : Native2 Mem (fun i j => ∃ x, At h e.E i x ∧
      (x = j ∨ (¬ Cut ω x ∧ j = tag h 0))) := by
    have c (i : Fin 2) := (@Term.coord (Obj β) 2 i).lift
    exact ((e.graph.apply (c 0) .last).conj (.matrix ((Bounded.eq .last (c 1)).disj
      ((Bounded.cut h (omega0_le_of_isSuccLimit h) .last).neg.conj
        (.eq (c 1) (.param (tag h 0))))))).ex
  have t : Total Q d := by
    apply Total.of_graph
    simp only [p]
    simpa only [at_tag, exists_eq_left'] using r.semi u (on_numbers k)
  have ct : oracle (fun i => Cut ω (e.E i)) ≤ᵀ oracle Q :=
    r.predicate e u (.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) (.coord 0)))
      (.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) (.coord 0)).neg)
  apply le_of_test ((total_iff.mp ct).sum ((total_iff.mp a).comp t))
  intro i
  simp only [Nat.add_eq_zero_iff, bit_zero]
  constructor
  · rintro ⟨j, c, y⟩
    exact ⟨(number_iff h).mpr ⟨_, c⟩, ((p _ _).mpr (.inl c)).symm ▸ y⟩
  · rintro ⟨c, y⟩
    exact ⟨_, ((p _ _).mp rfl).resolve_right (fun w => w.1 c), y⟩

theorem rows (b : ω < β) (n : ℕ) :
    ∃ U : Obj β, ∀ x, Mem x U ↔ ∃ i, x = tag h (Nat.pair n i) := by
  let T : Obj β := ⟨unpairGraph ω, unpairGraph_mem_S h b⟩
  let C := point h b
  let P := fun x => ∃ i, Mem i C ∧ TripleAt T x (tag h n) i
  have bp : Bounded Mem (coords 1) (fun w => P (w 0)) :=
    (Term.param C).simple.bex (bounded_tripleAt (.param T) (Term.coord 0).lift
      (.param (tag h n)) .last)
  obtain ⟨U, u⟩ := Bounded.separate (p := P) bp C
  refine ⟨U, fun x => ?_⟩
  rw [u]
  constructor
  · rintro ⟨c, i, m, a⟩
    obtain ⟨j, rfl⟩ := (number_iff h).mp m
    exact ⟨j, (pair_nat h).mp ((lookup_iff h _ _ _).mp ⟨C, T, ⟨_, b, rfl, rfl⟩, a⟩)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨cut_tag h _, _, cut_tag h i, ?_⟩
    exact (entry_unpairGraph h (H := T) (τ := ω) rfl _ _ _).mpr
      ⟨natCast_lt_omega0 _, code_nat _ _⟩

theorem rows_negative (b : ω < β) :
    Query h (Numbers h B) (fun n => ¬ ∃ v, ¬ B (Nat.pair n v)) := by
  let T : Obj β := ⟨unpairGraph ω, unpairGraph_mem_S h b⟩
  let C := point h b
  refine ⟨fun i U _ => ∀ x, Mem x C → ∀ j, Mem j C → ¬ TripleAt T x i j ∨ Mem x U, ?_, ?_⟩
  · have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift.lift
    have x := (Term.last (v := coords (α := Obj β) 3)).lift
    exact .matrix (.ball (.param C) (.ball (.param C)
      ((bounded_tripleAt (.param T) x (c 0) .last).neg.disj (.mem x (c 1)))))
  · intro n
    constructor
    · intro t
      obtain ⟨U, d⟩ := rows (h := h) b n
      refine ⟨U, (ops h).empty, ?_, ?_, fun x p => ((ops h).empty_spec x p).elim⟩
      · intro x _ j m
        obtain ⟨v, rfl⟩ := (number_iff h).mp m
        exact or_iff_not_imp_left.mpr fun w => (d _).mpr
          ⟨v, (pair_nat h).mp ((lookup_iff h _ _ _).mp ⟨C, T, ⟨_, b, rfl, rfl⟩, not_not.mp w⟩)⟩
      · intro x m
        obtain ⟨v, rfl⟩ := (d x).mp m
        exact (numbers_tag h).mpr (not_not.mp fun w => t ⟨v, w⟩)
    · rintro ⟨U, _, g, a, _⟩ ⟨v, w⟩
      have z : TripleAt T (tag h (Nat.pair n v)) (tag h n) (tag h v) :=
        (entry_unpairGraph h (H := T) (τ := ω) rfl _ _ _).mpr
          ⟨natCast_lt_omega0 _, code_nat _ _⟩
      exact w ((numbers_tag h).mp (a _ ((g _ (cut_tag h _) _ (cut_tag h v)).resolve_left
        (not_not.mpr z))))

theorem rows_positive : Query h (Numbers h B) (fun n => ∃ v, ¬ B (Nat.pair n v)) := by
  refine ⟨fun i _ V => ∃ x j, Decode x i j ∧ Cut ω j ∧ Mem x V, ?_, ?_⟩
  · have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift.lift
    have x := (Term.last (v := coords (α := Obj β) 3)).lift
    exact (((native_decode h).apply x (c 0) .last).conj
      (.matrix ((Bounded.cut h (omega0_le_of_isSuccLimit h) .last).conj (.mem x (c 2))))).ex.ex
  · intro n
    constructor
    · rintro ⟨v, w⟩
      let x := tag h (Nat.pair n v)
      refine ⟨(ops h).empty, (ops h).singleton x, ⟨_, _, (pair_nat h).mpr rfl, cut_tag h v,
        ((ops h).singleton_spec x _).mpr rfl⟩, fun z m => ((ops h).empty_spec z m).elim, ?_⟩
      intro z m
      obtain rfl := ((ops h).singleton_spec z _).mp m
      exact mt (numbers_tag h).mp w
    · rintro ⟨_, _, ⟨x, j, d, c, z⟩, _, p⟩
      obtain ⟨v, rfl⟩ := (number_iff h).mp c
      obtain rfl := (pair_nat h).mp d
      exact ⟨_, mt (numbers_tag h).mpr (p _ z)⟩

theorem realized_jump (r : Oracle h R) (b : ω < β) (a : CE R A) :
    Native1 Mem (Numbers h (Bad e R A)) ∧ Jump (merge R A) (Halts e R A) ∧
    oracle (Z e R (Numbers h (Bad e R A))) ≡ᵀ oracle (Halts e R A) := by
  have j := halts_jump e r a
  have k := numbers_le e r (merge_left _ _) (bad_le e r (merge_left _ _) (merge_right R A))
  refine ⟨(r.native_iff h).mpr (bad_semi e r a).ce, j, ?_, ?_⟩
  · exact (negative_equiv e _ _).2.trans (j.complete _ (negative_ce e r (merge_left _ _) k))
  · exact (rows_positive.semi e r).decide ((rows_negative b).semi e r)

end OrdinalRecursion.Splitting.Numerical
