module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelChains

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {Γ Δ : Type (u+1)} {φ : Γ → Δ} {v : Scope Δ (Obj extra.{u})}
  {r i b : Γ → Obj height.{u}} {D K U X Y V B T : Obj height.{u}}
  {F : Obj height.{u} → Prop} {G R : Obj height.{u} → Obj height → Prop}

def ClosedAt (R : Obj height.{u} → Obj height → Prop) (γ : Ordinal.{u}) :=
  ∀ x, Cut γ x → ∃ y, Cut γ y ∧ R x y

def StationaryChains (F : Obj height.{u} → Prop) (G : Obj height → Obj height → Prop) :=
  ∀ R, Expanded R → (∀ x, Mem x time → ∃ y, Mem y time ∧ R x y) →
    ∃ γ, ∃ hi : γ < omegaOne, IsSuccLimit γ ∧ ClosedAt R γ ∧
      ∃ B Y, G (segment hi) B ∧ Chain B ∧ Mem Y B ∧ Exact (fun z => ¬ F z) (block (segment hi)) Y

def Good (F : Obj height.{u} → Prop) (G : Obj height → Obj height → Prop)
    (r i b : Obj height) :=
  Mem b time ∧ ∃ K U B Y, Graph omegaOne alephL r K ∧ Graph omegaOne alephL i U ∧
    Included K U ∧ G U B ∧ Mem Y B ∧ Exact (fun z => ¬ F z) (block U) Y ∧ Restore U B Y K b

theorem external_good (f : Matrix F) (g : StrictGraph Mem G)
    (a : Argument φ v r) (d : Argument φ v i) (e : Argument φ v b) :
    External φ v (fun w => Good F G (r w) (i w) (b w)) := by
  have K := Argument.last (φ := φ) (v := v)
  have U := Argument.last (φ := extend φ) (v := Bind v)
  have B := Argument.last (φ := extend (extend φ)) (v := Bind (Bind v))
  have Y := Argument.last (φ := extend (extend (extend φ))) (v := Bind (Bind (Bind v)))
  have V := Argument.last (φ := extend (extend (extend (extend φ)))) (v := Bind (Bind (Bind (Bind v))))
  have m := (K.lift.lift.lift.lift.product (.const time)).coincide V Y.lift
  have n := (U.lift.lift.lift.product e.lift.lift.lift.lift.lift).coincide V Y.lift
  have s := ((V.mem B.lift.lift).implies (m.implies (n.implies (Y.lift.sub V)))).all
  have x := (Y.mem B.lift).conj ((Argument.top f U.lift.lift Y).conj s)
  have q := (K.lift.lift.lift.sub U.lift.lift).conj ((Argument.graph g U.lift.lift B.lift).conj x)
  have h := (a.lift.lift.lift.lift.heightGraph K.lift.lift.lift).conj
    ((d.lift.lift.lift.lift.heightGraph U.lift.lift).conj q)
  exact (e.mem (.const time)).conj h.ex.ex.ex.ex

def Missing (F : Obj height.{u} → Prop) (G : Obj height → Obj height → Prop)
    (r t : Obj height) :=
  ∀ i, Mem i time → Included t i → ∀ b, ¬ Good F G r i b

theorem missing_expanded (f : Matrix F) (g : StrictGraph Mem G) : Expanded (Missing F G) := by
  intro Γ Δ φ v r t a d
  have i := Argument.last (φ := φ) (v := v)
  have h := external_good f g a.lift.lift i.lift Argument.last
  exact ((i.mem (.const time)).implies ((d.lift.sub i).implies h.neg.all)).all

theorem press (f : Matrix F) (g : StrictGraph Mem G) (s : StationaryChains F G) :
    ∃ r, Mem r time ∧ ∀ t, Mem t time → ∃ i, Mem i time ∧ Included t i ∧
      ∃ b, Good F G r i b := by
  by_contra bad
  have m : ∀ r, Mem r time → ∃ t, Mem t time ∧ Missing F G r t := by
    intro r a
    by_contra no
    refine bad ⟨r, a, fun t b => ?_⟩
    by_contra n
    exact no ⟨t, b, fun i d h y u => n ⟨i, d, h, y, u⟩⟩
  obtain ⟨γ, hi, lim, c, B, Y, p, q, y, x⟩ := s _ (missing_expanded f g) m
  obtain ⟨j, hj, b, d, u⟩ := chain_restore hi lim q (fun _ m => ((x _).1 m).1)
  obtain ⟨t, a, v⟩ := c (idx (hj.trans hi)) ((cut_point limit _).2 hj)
  have i : Mem (idx hi) time := (cut_point limit _).2 hi
  have e : Included t (idx hi) := fun _ n =>
    ((ZFSet.isOrdinal_toZFSet omegaOne).mem i).isTransitive.mem_trans n a
  exact v _ i e b ⟨d, _, _, B, Y, idx_graph (hj.trans hi), idx_graph hi,
    segment_incl _ _ hj.le, p, y, x, u⟩

theorem good_record (f : Matrix F) (g : StrictGraph Mem G) (r : Obj height.{u}) :
    ∃ T : Obj height.{u}, ∀ i b, RowAt T i b ↔ Mem i time ∧ Mem b time ∧ Good F G r i b :=
  Expanded.record (R := Good F G r)
    (fun a b => external_good f g (.const r) a b) time_small time_small

end OrdinalRecursion.Splitting.Friedman.Levels
