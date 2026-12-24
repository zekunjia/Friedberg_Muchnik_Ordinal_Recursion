module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelRepresentative

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L G K V R S T U P Q X Z : Obj height.{u}} {Γ : Type (u+1)}
  {v : Scope Γ (Obj height.{u})} {p t x : Γ → Obj height}
  {F A B : Obj height.{u} → Prop}

theorem row_inclusion (k : Mem K rows) : Included K rows :=
  fun _ e => Cut.of_mem (δ := alpha) k e

theorem block_inclusion (k : Mem K rows) : Included (block K) (block rows) :=
  incl_prod (row_inclusion k) (fun _ e => e)

theorem lex_all (k : Mem K rows) :
    Lex (block K) A B ↔ ∀ t, Mem t time → Lex (productObj K t) A B := by
  refine ⟨fun g _ b => g.truncate (block_inclusion k)
    (initial_product b (time_inclusion b)), ?_⟩
  intro g
  rcases lex_total (block K) A B with h|h
  · exact h
  rcases h with h|⟨z, m, a, b, u⟩
  · exact .inl h.flip
  obtain ⟨r, s, rfl, l, d⟩ := productObj_iff.mp m
  have n := next_in_time d
  have e : Mem (pair r s) (productObj K (Scale.step s)) :=
    productObj_iff.mpr ⟨_, _, rfl, l, (Scale.step_eq.mpr rfl).1⟩
  have lt : Lex (productObj K (Scale.step s)) B A :=
    .inr ⟨_, e, a, b, fun y v => u y (incl_prod (fun _ x => x) (time_inclusion n) _ v)⟩
  exact (a (((g _ n).antisymm (rectangle k n) lt _ e).mp b)).elim

theorem simple_block (a : Simple v p) : Simple v (fun w => block (p w)) :=
  Long.simple_product a (Term.param time).simple

def EntryAtMost (L U e : Obj height.{u}) :=
  e = pair (fst e) (snd e) ∧ Mem (fst e) L ∧ Included (fst e) U ∧ Included (snd e) (block (fst e))

def ListDomain (L P : Obj height.{u}) := ∃ U, Mem U rows ∧ ∀ e, Mem e P → EntryAtMost L U e

/-- A list consists of pairs of an allowed width and a word on its whole
block. The widths must have a common strict upper bound below the projectum. -/
def Lists (L : Obj height.{u}) (F : Obj height → Prop) (P : Obj height) :=
  ListDomain L P ∧ ∀ e, Mem e P →
    Lex (block (fst e)) (bit true (snd e)) (fun z => ¬ F z)

theorem bounded_entry_at_most (L : Obj height.{u}) (a : Simple v t) (b : Simple v x) :
    Bounded Mem v (fun w => EntryAtMost L (t w) (x w)) := by
  have k := simple_fst b
  have y := simple_snd b
  exact (b.eq (simple_pair k y)).conj ((k.mem (Term.param L).simple).conj
    ((bounded_included k a).conj (bounded_included y (simple_block k))))

theorem bounded_domain (L : Obj height.{u}) (a : Simple v p) :
    Bounded Mem v (fun w => ListDomain L (p w)) :=
  (Term.param rows).simple.bex (a.lift.ball (bounded_entry_at_most L
    Term.last.lift.simple Term.last.simple))

def Upper (L : Obj height.{u}) (F : Obj height → Prop) (U X : Obj height) :=
  Mem U L ∧ ∀ k, Mem k L → Included k U →
    Lex (block k) (bit true X) (fun z => ¬ F z)

theorem maximum_upper (x : Exact (fun z => ¬ F z) (block U) X) (m : Mem U L) :
    Upper L F U X :=
  ⟨m, fun _ _ i => .inl (maximum_agree x (incl_prod i (fun _ e => e)))⟩

noncomputable def samples (L U X : Obj height.{u}) :=
  Long.select limit (alphabet L)
    (fun e => Included (fst e) U ∧ snd e = meet X (block (fst e)))

theorem simple_samples (L : Obj height.{u}) (a : Simple v t) (b : Simple v x) :
    Simple v (fun w => samples L (t w) (x w)) := by
  have z := Term.last (v := v)
  have k := simple_fst z.simple
  exact Long.simple_select limit (P := fun w e =>
    Included (fst e) (t w) ∧ snd e = meet (x w) (block (fst e))) (Term.param _).simple
      ((bounded_included k a.lift).conj ((simple_snd z.simple).eq (b.lift.meet (simple_block k))))

theorem mem_samples : Mem Z (samples L U X) ↔ Mem Z (alphabet L) ∧
    Included (fst Z) U ∧ snd Z = meet X (block (fst Z)) := by
  have z := (@Term.coord (Obj height.{u}) 1 0).simple
  have k := simple_fst z
  exact Long.mem_select limit _ ((bounded_included k (Term.param U).simple).conj
    ((simple_snd z).eq ((Term.param X).simple.meet (simple_block k))))

theorem upper_iff (l : Included L rows) (m : Mem U L) :
    Upper L F U X ↔ Lists L F (samples L U X) := by
  constructor
  · intro h
    refine ⟨⟨U, l _ m, fun e r => ?_⟩, fun e r => ?_⟩
    · obtain ⟨p, i, y⟩ := mem_samples.mp r
      obtain ⟨k, w, rfl, b, _⟩ := productObj_iff.mp p
      simp only [EntryAtMost, fst_pair, snd_pair] at *
      exact ⟨trivial, b, i, y.symm ▸ show Included (meet X (block k)) (block k) from
        fun _ a => (mem_meet.mp a).2⟩
    · obtain ⟨p, i, y⟩ := mem_samples.mp r
      obtain ⟨k, w, rfl, b, _⟩ := productObj_iff.mp p
      rw [y, fst_pair]
      rw [fst_pair] at i
      exact (h.2 _ b i).left fun _ a => mem_meet.trans (and_iff_left a)
  · intro h
    refine ⟨m, fun k b i => ?_⟩
    have w : Mem (meet X (block k)) (space limit proper) :=
      subset_small (block_small (l _ b)) (meet X (block k)).property
        (fun _ r => (mem_meet.mp (show Mem (objOfMem (y := meet X (block k)) r) _ from r)).2)
    have e := h.2 (pair k (meet X (block k))) (mem_samples.mpr
      ⟨productObj_iff.mpr ⟨k, _, rfl, b, w⟩, by rwa [fst_pair], by rw [fst_pair, snd_pair]⟩)
    rw [fst_pair, snd_pair] at e
    exact e.left fun _ a => (mem_meet.trans (and_iff_left a)).symm

end OrdinalRecursion.Splitting.Friedman.Levels
