module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.IndicesCards

namespace OrdinalRecursion.AlephOmegaOne.Indices

@[expose] public section

open Order Ordinal Cardinal ZFSet

universe u

variable {β α δ : Ordinal.{u}}

theorem order_bound {R : Set.Iio α → Set.Iio δ → Prop}
    (total : ∀ i, ∃ j, R i j)
    (mono : ∀ i i' j j', R i j → R i' j' → i < i' → j < j') : α ≤ δ := by
  have bound (i : Ordinal.{u}) (hi : i < α) (j : Set.Iio δ) (r : R ⟨i, hi⟩ j) : i ≤ j.val := by
    induction i using WellFoundedLT.induction generalizing j with
    | ind i ih =>
      apply le_of_forall_lt
      intro a m
      obtain ⟨b, s⟩ := total ⟨a, m.trans hi⟩
      exact (ih a m (m.trans hi) b s).trans_lt (mono _ _ _ _ s r m)
  apply le_of_forall_lt
  intro i hi
  obtain ⟨j, r⟩ := total ⟨i, hi⟩
  exact (bound i hi j r).trans_lt j.property

def OrderWitness (h : IsSuccLimit β) (lt : top < β) (x y G : Obj β) : Prop :=
  (∀ i, Mem i x → ∃ a, Mem a y ∧ RowAt G i a) ∧
  (∀ a, Mem a y → (InfiniteCard h lt a ↔ ∃ i, Mem i x ∧ RowAt G i a)) ∧
  ∀ i, Mem i x → ∀ j, Mem j x → ∀ a, Mem a y → ∀ b, Mem b y →
    RowAt G i a → RowAt G j b → (Mem i j ↔ Mem a b)

theorem bounded_order (h : IsSuccLimit β) (lt : top < β)
    {Γ : Type (u + 1)} {s : Scope Γ (Obj β)} {x y g : Γ → Obj β}
    (hx : Term s x) (hy : Term s y) (hg : Term s g) :
    Bounded Mem s (fun w => OrderWitness h lt (x w) (y w) (g w)) := by
  have i := Term.last (v := s)
  have j := Term.last (v := Bind s)
  have a := Term.last (v := Bind (Bind s))
  have total := Bounded.ball hx (hy.lift.simple.bex (Bounded.rowAt hg.lift.lift i.lift .last))
  have onto := Bounded.ball hy (Pairing.bounded_equiv (bounded_card h lt i)
    (hx.lift.simple.bex (Bounded.rowAt hg.lift.lift .last i.lift)))
  have ia := Bounded.rowAt hg.lift.lift.lift.lift i.lift.lift.lift a.lift
  have jb := Bounded.rowAt hg.lift.lift.lift.lift j.lift.lift .last
  have cmp := Pairing.bounded_equiv (Bounded.mem (R := Mem) i.lift.lift.lift j.lift.lift)
    (.mem a.lift .last)
  exact total.conj (onto.conj (.ball hx (.ball hx.lift (.ball hy.lift.lift
    (.ball hy.lift.lift.lift (ia.implies (jb.implies cmp)))))))

theorem index_unique (v : Constructible.{u}) (h : IsSuccLimit β) (lt : top < β)
    (ha : α < ω₁) (hd : δ < ω₁) {G : Obj β}
    (w : OrderWitness h lt (point h (ha.trans (omega_one_lt_top.trans lt)))
      (point h ((cut_lt_top.mpr hd).trans lt)) G) : α = δ := by
  let ix := fun i : Set.Iio α => point h (i.property.trans (ha.trans (omega_one_lt_top.trans lt)))
  let val := fun j : Set.Iio δ =>
    point h ((cut_lt_cut.mpr j.property).trans ((cut_lt_top.mpr hd).trans lt))
  let R := fun i j => RowAt G (ix i) (val j)
  have total (i : Set.Iio α) : ∃ j, R i j := by
    have m : Mem (ix i) (point h (ha.trans (omega_one_lt_top.trans lt))) :=
      (point_mem h _ _).mpr i.property
    obtain ⟨a, ma, r⟩ := w.1 (ix i) m
    have card := (w.2.1 a ma).mpr ⟨ix i, m, r⟩
    obtain ⟨j, _, e⟩ := (infinite_card_iff v h lt).mp card
    have mj : j < δ := cut_lt_cut.mp
      (toZFSet_mem_toZFSet_iff.mp (e.symm ▸ ma : (cut j).toZFSet ∈ (cut δ).toZFSet))
    refine ⟨⟨j, mj⟩, ?_⟩
    unfold R
    rwa [show val ⟨j, mj⟩ = a from Subtype.ext e]
  have onto (j : Set.Iio δ) : ∃ i, R i j := by
    have m : Mem (val j) (point h ((cut_lt_top.mpr hd).trans lt)) :=
      (point_mem h _ _).mpr (cut_lt_cut.mpr j.property)
    have c := (infinite_card_iff v h lt (x := val j)).mpr ⟨j, j.property.trans hd, rfl⟩
    obtain ⟨i, mi, r⟩ := (w.2.1 _ m).mp c
    obtain ⟨k, hk, rfl⟩ := (cut_iff h (ha.trans (omega_one_lt_top.trans lt)).le i).mp mi
    exact ⟨⟨k, hk⟩, r⟩
  have cmp (i i' : Set.Iio α) (j j' : Set.Iio δ) (r : R i j) (s : R i' j') :
      i < i' ↔ j < j' := by
    have eq := w.2.2 (ix i) ((point_mem h _ _).mpr i.property)
      (ix i') ((point_mem h _ _).mpr i'.property)
      (val j) ((point_mem h _ _).mpr (cut_lt_cut.mpr j.property))
      (val j') ((point_mem h _ _).mpr (cut_lt_cut.mpr j'.property)) r s
    exact (point_mem h _ _).symm.trans
      (eq.trans ((point_mem h _ _).trans cut_lt_cut))
  exact le_antisymm (order_bound total fun i i' j j' r s => (cmp i i' j j' r s).mp)
    (order_bound (R := fun j i => R i j) onto fun j j' i i' r s => (cmp i i' j j' r s).mpr)

end

end OrdinalRecursion.AlephOmegaOne.Indices
