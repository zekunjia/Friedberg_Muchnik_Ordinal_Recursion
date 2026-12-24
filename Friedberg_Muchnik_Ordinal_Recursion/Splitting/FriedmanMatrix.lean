module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanWords
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictOffers
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanCalibration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Partition

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {F G A B D : Obj height.{u} → Prop} {P Q U : Obj height.{u}}

def Rectangle (F : Obj height.{u} → Prop) (U b T : Obj height.{u}) :=
  Cut alpha U ∧ Cut omegaOne b ∧ Exact F (productObj U b) T

/-- The forbidden positions lie in α × ω₁ of L. On proper rectangles
their exact tables are available by a single strict Σ₂ test. -/
structure Matrix (F : Obj height.{u} → Prop) : Prop where
  domain : ∀ x, F x → Mem x (block rows)
  exists_table : ∀ U b, Cut alpha U → Cut omegaOne b → ∃ T, Rectangle F U b T
  strict : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj height)} {U b T : Γ → Obj height},
    Term v U → Term v b → Term v T →
      SigmaTwo Mem v (fun w => Rectangle F (U w) (b w) (T w))

def Valid (P : Obj height.{u}) := ∃ U, Cut alpha U ∧ Included P (block U)

/-- The row indices in a question must be bounded in α. The time
indices need only be below ω₁ of L. Success means no forbidden entry. -/
def Success (F : Obj height.{u} → Prop) (P : Obj height.{u}) :=
  Valid P ∧ negative F P

theorem bounded_valid {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})}
    {x : Γ → Obj height} (hx : Simple v x) :
    Bounded Mem v (fun w => Valid (x w)) :=
  (Term.param rows).simple.bex
    (bounded_included hx.lift (Long.simple_product Term.last.simple (Term.param time).simple))

theorem valid_empty : Valid (zeroObj limit.{u}) :=
  ⟨zeroObj limit, (cut_point limit _).mpr alpha_limit.pos, fun x e => (mem_not_zero limit x e).elim⟩

theorem success_empty : Success F (zeroObj limit) :=
  ⟨valid_empty, fun x e => (mem_not_zero limit x e).elim⟩

theorem Success.subset (p : Success F P) (s : Included Q P) : Success F Q := by
  obtain ⟨⟨U, c, g⟩, n⟩ := p
  exact ⟨⟨U, c, fun x m => g x (s x m)⟩, fun x m => n x (s x m)⟩

theorem Matrix.entries (f : Matrix F) : StrictPredicate Mem F := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let q := coords (α := Obj height.{u}) 1
  have x := (@Term.coord (Obj height.{u}) 1 0).lift.lift.lift
  have U := (Term.last (v := q)).lift.lift
  have b := (Term.last (v := Bind q)).lift
  apply ((f.strict U b .last).conj (SigmaOne.matrix (.mem x .last)).strict).ex.ex.ex.congr
  intro w
  constructor
  · rintro ⟨_, _, _, ⟨_, _, p⟩, m⟩
    exact ((p _).mp m).2
  · intro g
    obtain ⟨r, t, e, mr, mt⟩ := productObj_iff.mp (f.domain _ g)
    obtain ⟨i, hi, rfl⟩ := (cut_iff limit proper.le r).mp mr
    obtain ⟨j, hj, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le t).mp mt
    have l := alpha_limit.succ_lt hi
    have m := omegaOne_limit.succ_lt hj
    obtain ⟨T, v⟩ := f.exists_table _ _ ((cut_point limit (l.trans proper)).mpr l)
      ((cut_point limit (m.trans (one_lt_alpha.trans proper))).mpr m)
    exact ⟨_, _, T, v, (v.2.2 _).mpr ⟨productObj_iff.mpr ⟨_, _, e,
      (point_mem limit _ _).mpr (lt_succ _), (point_mem limit _ _).mpr (lt_succ _)⟩, g⟩⟩

theorem Matrix.maximum {D : Obj height.{u}} (f : Matrix F) (d : Cut alpha D) :
    ∃ P, Exact (fun z => ¬ F z) (block D) P := by
  have a := TraceCarrier.cut limit (one_lt_alpha.trans_eq theta_eq.symm)
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit proper.le _).mp d
  have b := TraceCarrier.cut limit (hi.trans_eq theta_eq.symm)
  obtain ⟨T, t⟩ := (b.prod a).trace limit cof_below f.entries
  refine ⟨remove (block (point limit (hi.trans proper))) T, fun x => ?_⟩
  rw [mem_remove]
  exact and_congr_right fun m => not_congr
    ⟨fun r => ((t x).mpr r).2, fun g => (t x).mp ⟨m, g⟩⟩

theorem success_of_exact {D : Obj height.{u}} (d : Cut alpha D) (e : Exact (fun z => ¬ F z) (block D) P) :
    Success F P :=
  ⟨⟨D, d, fun x m => ((e x).mp m).1⟩, fun x m => ((e x).mp m).2⟩

/-- A representative A realizes the questions for F when A is enumerable
and its positive tests are equivalent to success by strict Σ₂ offers. -/
def Realizes (F A : Obj height.{u} → Prop) :=
  Native1 Mem A ∧ Equivalent (Success F) (positive A)

theorem Realizes.offers_iff (p : Realizes F A) (q : Realizes G B)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (w : Weak Mem (diagonal limit) D) :
    Offers (Success F) (Success G) ↔ Strong Mem (join limit D A) (join limit D B) :=
  ⟨fun t => (Splitting.offers_iff limit n m w p.1 q.1).mp
    (p.2.2.trans limit (t.trans limit q.2.1)),
   fun r => p.2.1.trans limit (((Splitting.offers_iff limit n m w p.1 q.1).mpr r).trans
    limit q.2.2)⟩

theorem Realizes.least_iff (p : Realizes F A)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (w : Weak Mem (diagonal limit) D) :
    SameDegree (join limit D A) D ↔ StrictPredicate Mem (Success F) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have e := strong_iff_strict_positive limit n m w p.1
  rw [SameDegree, join_le_iff, and_iff_right (Strong.refl _ _),
    and_iff_left (le_join_left limit), e]
  constructor
  · intro a
    obtain ⟨R, r, v⟩ := p.2.1
    exact ((r.apply (Term.coord 0).lift .last).conj (a.apply .last)).ex.congr
      (fun u => (v (u 0)).symm)
  · intro f
    obtain ⟨R, r, v⟩ := p.2.2
    exact ((r.apply (Term.coord 0).lift .last).conj (f.apply .last)).ex.congr
      (fun u => (v (u 0)).symm)

end
end OrdinalRecursion.Splitting.Friedman
