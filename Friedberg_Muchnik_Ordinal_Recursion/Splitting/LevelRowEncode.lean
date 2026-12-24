module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelRowTest

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels.SingleLevel

open Ordinal Order High Eval

universe u

variable {L G K V R D S T U W X Y Z P Q e : Obj height.{u}}
  {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})} {r k w x b z : Γ → Obj height}
  {F : Obj height.{u} → Prop}

noncomputable def encode (P : Obj height.{u}) :=
  Long.select limit (block rows) (fun z =>
    ∃ e, Mem e P ∧ RowCode (fst z) (fst e) (snd e))

theorem mem_encode : Mem Z (encode P) ↔ Mem Z (block rows) ∧
    ∃ e, Mem e P ∧ RowCode (fst Z) (fst e) (snd e) :=
  Long.mem_select limit _ ((Term.param P).simple.bex
    (bounded_row_code (simple_fst (Term.coord 0).lift.simple)
      (simple_fst Term.last.simple) (simple_snd Term.last.simple)))

theorem simple_encode (a : Simple v x) : Simple v (fun w => encode (x w)) :=
  Long.simple_select limit (P := fun w z =>
    ∃ e, Mem e (x w) ∧ RowCode (fst z) (fst e) (snd e))
    (Term.param (block rows)).simple (a.lift.bex
      (bounded_row_code (simple_fst Term.last.lift.simple)
        (simple_fst Term.last.simple) (simple_snd Term.last.simple)))

theorem encode_valid (d : ListDomain L P) : Valid (encode P) := by
  obtain ⟨U, u, p⟩ := d
  obtain ⟨T, t, b⟩ := row_code_bound u
  refine ⟨T, t, fun z m => ?_⟩
  obtain ⟨r, e, a, c⟩ := mem_encode.mp m
  obtain ⟨i, s, rfl, _, g⟩ := productObj_iff.mp r
  rw [fst_pair] at c
  exact productObj_iff.mpr ⟨_, _, rfl, b _ _ _ (p _ a).2.2.1 c, g⟩

theorem encode_result (l : Included L rows) :
    Lists L F P ↔ ListDomain L P ∧ Success (rejects L F) (encode P) := by
  refine and_congr_right fun d => ?_
  constructor
  · intro p
    refine ⟨encode_valid d, fun z m v => ?_⟩
    obtain ⟨r, e, a, c⟩ := mem_encode.mp m
    obtain ⟨i, s, rfl, _, g⟩ := productObj_iff.mp r
    rw [fst_pair] at c
    obtain ⟨_, _, b⟩ := d
    exact (rejects_iff (b _ a).2.1 c g).mp v ((lex_all c.1).mp (p _ a) _ (next_in_time g))
  · intro n e a
    obtain ⟨_, _, b⟩ := d
    obtain ⟨_, k, _, w⟩ := b e a
    obtain ⟨r, c, _⟩ := row_code_exists (l _ k) w
    apply (lex_all c.1).mpr
    intro s t
    have m := mem_encode.mpr ⟨productObj_iff.mpr ⟨r, s, rfl, c.below, t⟩,
      e, a, by rw [fst_pair]; exact c⟩
    have q := not_not.mp (mt (rejects_iff (F := F) k c t).mpr (n.2 _ m))
    exact q.truncate (rectangle c.1 (next_in_time t)) (initial_product t (Scale.step_eq.mpr rfl).2.1)

theorem encode_offers (l : Included L rows) : Offers (Lists L F) (Success (rejects L F)) := by
  refine ⟨fun P Q => ListDomain L P ∧ Q = encode P,
    (SigmaOne.matrix ((bounded_domain L (Term.coord 0).simple).conj
      ((Term.coord 1).simple.eq (simple_encode (Term.coord 0).simple)))).strict, fun P => ?_⟩
  rw [encode_result l]
  exact ⟨fun v => ⟨_, ⟨v.1, rfl⟩, v.2⟩, fun ⟨_, ⟨a, e⟩, b⟩ => ⟨a, e ▸ b⟩⟩

end OrdinalRecursion.Splitting.Friedman.Levels.SingleLevel
