module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanTrial
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanRefinement
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanUse

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order

universe u
variable {F : Obj height.{u} → Prop} {T V : Obj height.{u} → Obj height → Prop}
  {E : Bool → Obj height.{u} → Obj height → Prop} {Y : Bool → Obj height.{u} → Prop}
  {r P U W N L : Obj height.{u}}

def Sound (F : Obj height.{u} → Prop) (T : Obj height → Obj height → Prop)
    (E : Bool → Obj height → Obj height → Prop) :=
  ∀ P, Valid P → ∀ U : Bool → Obj height, T P (Eval.pair (U false) (U true)) →
    (∀ i, Valid (U i) ∧ ∃ U' Q z, Included (U i) U' ∧ Cut alpha z ∧
      Output (E i) U' Q z ∧ Success F Q) → Success F P

def Limited (r W : Obj height.{u}) :=
  ∃ t, Mem t time ∧ ∀ s, Mem s time → RowAt W r s → Mem s t

def Copies (F : Obj height.{u} → Prop) (r W : Obj height.{u}) :=
  ∀ v t, Mem v r → Mem t time → ¬ F (Eval.pair v t) →
    ∀ s, Mem s time → ¬ Mem s t → RowAt W r s → RowAt W v t

def Avoidance (E : Obj height.{u} → Obj height → Prop) (N L r U : Obj height.{u}) :=
  ∃ W U' Q z, Mem W L ∧ Mem U' (alphabet N) ∧ Mem Q (alphabet N) ∧ Mem z N ∧
    Included U U' ∧ Output E U' Q z ∧ Included Q W ∧ Limited r W

theorem limited_of_miss (c : Copies F r W) (p : Success F P)
    (s : Included P (block r)) (no : ¬ Included P W) : Limited r W := by
  obtain ⟨z, h⟩ := Classical.not_forall.mp no
  obtain ⟨m, n⟩ := not_imp.mp h
  obtain ⟨v, t, rfl, mv, mt⟩ := productObj_iff.mp (s _ m)
  exact ⟨t, mt, fun u b e => Classical.byContradiction fun a =>
    n (c v t mv mt (p.2 _ m) u b a e)⟩

/-- A probe is a successful row where the candidate words copy earlier
true entries through each time used on that row. For each joint output
the two comparisons cannot both use words bounded on the probe, once
the rectangle includes all the parameters. -/
def Probe (F : Obj height.{u} → Prop) (V T : Obj height → Obj height → Prop)
    (E : Bool → Obj height → Obj height → Prop) (r : Obj height) :=
  Cut alpha r ∧ Success F (wholeRow r) ∧
  ∀ U : Bool → Obj height, T (wholeRow r) (Eval.pair (U false) (U true)) →
    (∀ i, Valid (U i)) → ∃ k < omegaOne, ∀ j, ∀ hj : j < omegaOne, k ≤ j →
      ∀ L, V (idx hj) L →
        (∀ W, Mem W L → Copies F r W) ∧
        ¬ ∀ i, Avoidance (E i) (segment hj) L r (U i)

def Exclusion (F : Obj height.{u} → Prop) :=
  ∀ T E, StrictGraph Mem T → (∀ i, Native2 Mem (E i)) → Sound F T E →
    ∃ V, Family F V ∧ ∀ M, Cut alpha M → ∃ r, Included M r ∧ Probe F V T E r

theorem no_refinement (f : Matrix F) (a : Exclusion F) (d : Refinement F Y) : False := by
  obtain ⟨T, t, spec⟩ := d.joint
  choose E n e using fun i => reduces_of_offers (d.below i)
  have s : Sound F T E := by
    intro P _ U p h
    have ok (i) : Success (Y i) (U i) := by
      obtain ⟨_, U', Q, z, sub, c, o, g⟩ := h i
      exact ((e i U').mpr ⟨Q, z, c, o, g⟩).subset sub
    exact (spec _).mpr ⟨_, p, together_pair.mpr ⟨ok false, ok true⟩⟩
  obtain ⟨V, v, high⟩ := a T E t n s
  choose g b use using fun i => bound_function (d.matrix i) f (n i) (e i)
  choose P p fail using fun i =>
    missed v (show UseBound (E i) (Y i) F (g i) from ⟨b i, use i⟩) (n i) (d.strict i)
  choose k h bound using fun i => (p i).1.bound
  have m := max_lt (h false) (h true)
  obtain ⟨r, sub, cr, yes, test⟩ := high (segment m) (segment_cut m)
  have early (i : Bool) : Included (P i) (block r) := by
    have l : k i ≤ max (k false) (k true) := by
      cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact fun _ q => block_incl sub _ (block_incl (segment_incl (h i) m l) _ (bound i _ q))
  obtain ⟨_, req, X, Z, rfl, x, z⟩ := (spec _).mp yes
  let U := fun i : Bool => if i then Z else X
  have good (i) : Success (Y i) (U i) := by
    cases i
    · exact x
    · exact z
  obtain ⟨d, ld, blockTest⟩ := test U req (fun i => (good i).1)
  choose t lt c using fun i => (good i).1.bound
  let q := max (t false) (t true)
  have lq : q < omegaOne := max_lt (lt false) (lt true)
  have output (i) : Included (U i) (block (segment lq)) := by
    have le : t i ≤ q := by
      cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact fun _ y => block_incl (segment_incl (lt i) lq le) _ (c i _ y)
  obtain ⟨k', lk, l⟩ := cut_bound cr
  let j := max (max d k') (max q (max (g false q) (g true q)))
  have hj : j < omegaOne := max_lt (max_lt ld lk)
    (max_lt lq (max_lt ((b false).maps _ lq) ((b true).maps _ lq)))
  have cj : Cut omegaOne (idx hj) := (cut_point limit _).mpr hj
  obtain ⟨L, w, _⟩ := v.total _ cj
  have h1 : max d k' ≤ j := le_max_left _ _
  have h2 : max q (max (g false q) (g true q)) ≤ j := le_max_right _ _
  obtain ⟨copy, bad⟩ := blockTest j hj ((max_le_iff.mp h1).1) L w
  apply bad
  intro i
  have gi : g i q ≤ j := by
    apply le_trans _ (max_le_iff.mp h2).2
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have rj := segment_incl lk hj (max_le_iff.mp h1).2 _ l
  have sub' : Included r (segment hj) := fun _ y =>
    (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans y rj
  obtain ⟨W, U', Q, z', mw, mu, mq, mz, inc, o, I, no⟩ :=
    fail i q lq j hj (max_le_iff.mp h2).1 gi (fun _ y => block_incl sub' _ (early i _ y))
      _ L (good i) (output i) w
  exact ⟨W, U', Q, z', mw, mu, mq, mz, inc, o, I,
    limited_of_miss (copy _ mw) (p i) (early i) no⟩

end
end OrdinalRecursion.Splitting.Friedman
