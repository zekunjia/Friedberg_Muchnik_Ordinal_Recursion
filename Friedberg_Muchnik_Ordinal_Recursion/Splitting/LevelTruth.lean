module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanOffers
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelLists

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {D U Q P M T z : Obj height.{u}} {E : Obj height.{u} → Obj height → Prop}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {a : Γ → Obj height}

noncomputable def entries (U : Obj height.{u}) := productObj U (words (block U))

noncomputable def queries (U : Obj height.{u}) := words (entries U)

noncomputable def cells (U : Obj height.{u}) :=
  productObj (productObj (words (block U)) (queries U)) U

theorem cut_small (u : Cut alpha U) : U.val ∈ S alpha := by
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit proper.le _).mp u
  exact (toZFSet_mem_S alpha_limit).mpr hj

theorem entries_small (u : Cut alpha U) : (entries U).val ∈ S alpha :=
  (S_rudClosed _).prod (cut_small u) (words_small (block_small u))

theorem cells_small (u : Cut alpha U) : (cells U).val ∈ S alpha :=
  (S_rudClosed _).prod ((S_rudClosed _).prod (words_small (block_small u))
    (words_small (entries_small u))) (cut_small u)

theorem simple_queries (u : Simple v a) : Simple v (fun w => queries (a w)) :=
  simple_words (Long.simple_product u (simple_words (simple_block u)))

theorem simple_cells (u : Simple v a) : Simple v (fun w => cells (a w)) :=
  Long.simple_product (Long.simple_product (simple_words (simple_block u)) (simple_queries u)) u

theorem query_mem (u : Cut alpha U) (p : ListDomain D P)
    (g : ∀ e, Mem e P → Mem (fst e) U) : Mem P (queries U) := by
  obtain ⟨K, m, h⟩ := p
  apply (mem_words_iff (entries_small u)).2
  intro e b
  have i : Included (fst e) U := fun _ t =>
    ((ZFSet.isOrdinal_toZFSet alpha).mem u).isTransitive.mem_trans t (g _ b)
  exact productObj_iff.mpr ⟨_, _, (h _ b).1, g _ b, (mem_words_iff (block_small u)).2
    (included_trans (h _ b).2.2.2 (block_incl i))⟩

theorem query_width (m : Mem Q (queries U)) (a : Mem z Q) : Mem (fst z) U := by
  obtain ⟨x, y, rfl, b, _⟩ := productObj_iff.mp ((mem_words.mp m).2 _ a)
  rwa [fst_pair]

def Reject (E : Obj height.{u} → Obj height → Prop) (r : Obj height) :=
  ∃ x y, r = pair x y ∧ E x y

def Table (E : Obj height.{u} → Obj height → Prop) (U T : Obj height) :=
  Cut alpha U ∧ Exact (fun r => ¬ Reject E r) (cells U) T

theorem Table.read (d : Table E U T) (p : Mem P (words (block U))) (q : Mem Q (queries U))
    (m : Mem z U) : RowAt T (pair P Q) z ↔ Output E P Q z := by
  have g : Mem (pair (pair P Q) z) (cells U) :=
    productObj_iff.mpr ⟨_, _, rfl, productObj_iff.mpr ⟨_, _, rfl, p, q⟩, m⟩
  rw [RowAt, d.2, and_iff_right g]
  constructor
  · exact fun r e => r ⟨_, _, rfl, e⟩
  · rintro r ⟨_, _, e, h⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp e
    exact r h

theorem rejection_two (e : Native2 Mem E) : Native2 Mem (fun _ r => Reject E r) :=
  e.pack_pairs.apply (.coord 1)

theorem table_exists (e : Native2 Mem E) (u : Cut alpha U) : ∃ T, Table E U T := by
  obtain ⟨V, _, m⟩ := words_trace (rejection_two e) false
  obtain ⟨⟨T, t, _⟩, q⟩ := m _ (cells_small u) (zeroObj limit)
  exact ⟨T, u, (q T).1 t⟩

theorem table_strict (e : Native2 Mem E) : StrictGraph Mem (Table E) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  obtain ⟨V, v, m⟩ := words_trace (rejection_two e) false
  have u := @Term.coord (Obj height.{u}) 2 0
  have t := @Term.coord (Obj height.{u}) 2 1
  have d := simple_cells u.simple
  have q := v (.param (zeroObj limit)) .last t.lift
  have a := ((SigmaOne.matrix (Term.last.simple.eq d.lift)).strict.conj q).ex
  refine ((SigmaOne.matrix (Bounded.cut limit proper.le u)).strict.conj a).congr ?_
  intro w
  apply and_congr_right
  intro c
  have b := (m _ (cells_small c) (zeroObj limit)).2 (w 1)
  exact ⟨fun ⟨M, p, s⟩ => b.1 (by change M = cells (w 0) at p; subst M; exact s),
    fun g => ⟨_, rfl, b.2 g⟩⟩

end OrdinalRecursion.Splitting.Friedman.Levels
