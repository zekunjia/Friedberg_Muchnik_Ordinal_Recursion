module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelOffers
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ThreePartitions

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {X L P J : Obj height.{u}} {F A D : Obj height.{u} → Prop}

theorem LocalTest.covers (l : Included L rows) (f : Matrix F)
    (x : Exact (fun z => ¬ F z) (block J) X) (p : Pass L F P) (a : ¬ Close X J P) :
    LocalTest L X J F P := by
  obtain ⟨T, v⟩ := not_forall.mp a
  obtain ⟨d, g⟩ := not_imp.mp v
  obtain ⟨⟨U, m, w⟩, q⟩ := p
  obtain ⟨Y, y⟩ := f.exists_table U T (l U m) d
  refine ⟨U, T, Y, ⟨m, w⟩, y, g, fun r e k b s => ?_⟩
  obtain ⟨_, u, v⟩ := w _ e
  have j := included_trans s v
  have o := q _ e _ b s
  constructor
  · intro sub
    exact o.right (maximum_agree x (incl_prod sub (time_inclusion u))).flip
  · intro _
    rcases compare_time u d with c|c
    · exact .inl ⟨c, o.right (rectangle_agree y (incl_prod j c)).flip⟩
    · have t := o.truncate (rectangle (l _ b) u) (initial_product d c)
      exact .inr ⟨c, t.right (rectangle_agree y (incl_prod j (fun _ m => m))).flip⟩

theorem LocalTest.sound (l : Included L rows) (j : Mem J L)
    (x : Exact (fun z => ¬ F z) (block J) X) (p : LocalTest L X J F P) :
    Pass L F P := by
  obtain ⟨U, T, Y, d, y, no, q⟩ := p
  refine ⟨⟨U, d⟩, fun r m k b v => ?_⟩
  obtain ⟨_, u, s⟩ := d.2 _ m
  have h := included_trans v s
  obtain ⟨first, last⟩ := q _ m _ b v
  rcases included_compare (l _ b) (l _ j) with e|e
  · exact (first e).right (maximum_agree x (incl_prod e (time_inclusion u)))
  rcases last e with ⟨a, g⟩|⟨a, g⟩
  · exact g.right (rectangle_agree y (incl_prod h a))
  have lt := g.right (rectangle_agree y (incl_prod h (fun _ m => m)))
  apply lt.extend (initial_product y.2.1 a)
  intro eq
  have z := maximum_agree x (incl_prod (fun _ m => m) (time_inclusion y.2.1))
  refine no ⟨r, m, included_trans e v, a, fun i p => ?_⟩
  exact (eq i (incl_prod e (fun _ m => m) i p)).trans (z i p).symm

/-- For lists that test every earlier allowed width, a subfamily of the true
lists either suffices to answer every query or has a strict Σ₂ cover of true lists. -/
theorem pass_dichotomy (l : Included L rows) (f : Matrix F) : FamilyDichotomy (Pass L F) := by
  let I := {j // Mem j L}
  choose X g using fun j : I => f.maximum (l _ j.property)
  refine family_dichotomy (fun j : I => Close (X j) j.val)
    (forward_strict L) (fun _ _ => Forward.sound l) ?_ ?_
  · intro P p
    obtain ⟨J, a⟩ := p.1
    let j : I := ⟨J, a.1⟩
    exact ⟨j, fun _ _ c => forward_of_close a p (g j) c⟩
  · intro j
    exact ⟨_, local_strict f L (X j) j.val, fun _ => LocalTest.covers l f (g j),
      fun _ => LocalTest.sound l j.property (g j)⟩

theorem representative_partitions (l : Included L rows) (f : Matrix F)
    {R : Obj height.{u} → Obj height → Prop} (r : StrictGraph Mem R)
    (one : ∀ x y z, R x y → R x z → y = z)
    (e : ∀ P, positive A P ↔ ∃ Q, R P Q ∧ Pass L F Q)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal limit) D) (b : StrictlyBelow D A)
    {Y : Bool → Obj height.{u} → Prop} (p : Partition A Y) :
    (∀ i, Strong Mem (Y i) D ∨ SameDegree (Y i) A) ∧
      (Strong Mem (Y false) (Y true) ∨ Strong Mem (Y true) (Y false)) := by
  have d := (pass_dichotomy l f).pullback limit r one e
  have a := part_dichotomy d n m wk b p
  exact ⟨a, comparable_parts p a b.1 n m⟩

end OrdinalRecursion.Splitting.Friedman.Levels
