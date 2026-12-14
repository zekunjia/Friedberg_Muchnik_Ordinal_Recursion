module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalData
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalReports

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Run

theorem closed_cut
    (o : t.OuterExact (t.AllOuter R.Actual) R.Partials y (t.outer y b)) :
    R.data.ClosedCut y := by
  rcases o with z | ⟨r, lim, _, _, g⟩
  · have f (x : Block β) : ¬ x < y := not_lt_of_ge (z.le.trans (zero_le (a := x.val)))
    exact ⟨fun _ _ _ m => (f _ m).elim, fun _ _ m => (f _ m).elim⟩
  have clock (n : StrictCofinalityIndex β) : (obj h n).val ∈ S y.val :=
    (toZFSet_mem_S lim).mpr ((n.property.trans_le t.kappa).trans r)
  have label (b : Set.Iio ρ) : (t.labelObj b).val ∈ S y.val :=
    (toZFSet_mem_S lim).mpr (b.property.trans r)
  have block (x : Block β) (m : x < y) : (blockObj h x).val ∈ S y.val :=
    (toZFSet_mem_S lim).mpr m
  constructor
  · intro c x p m v
    change R.Sent c x at p
    let key := Eval.pair (obj h c.start)
      (Eval.triple (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q))
    have k : key.val ∈ S y.val := pair_mem_S (clock _) (pair_mem_S (block _ m)
      (pair_mem_S (label _) (block _ v)))
    have z : R.Route key (blockObj h x) := ⟨_, _, _, _, rfl, p.2⟩
    exact (cut_point h _).mp (g 0 key _ k (blockObj_cut h x) z)
  · intro c p m
    change R.Commit c at p
    let key := Eval.triple (obj h c.stop) (blockObj h c.block) (t.labelObj c.label)
    have k : key.val ∈ S y.val := pair_mem_S (clock _) (pair_mem_S (block _ m) (label _))
    have z : R.Choice key (blockObj h c.q) := ⟨_, _, _, rfl, p.2⟩
    exact (cut_point h _).mp (g 1 key _ k (blockObj_cut h c.q) z)

theorem predicted (u : R.Metadata) (k : R.Dynamics) (i : Bool) (e : Obj β) :
    ∃ y b, R.data.ClosedCut y ∧ t.Valid y b ∧ t.source y b = i ∧
      t.code d y b = e ∧ R.data.Named y b ∧ R.data.Exact y b := by
  obtain ⟨y, b, v, j, f, w, p, q⟩ := t.choose_reports d i e u.strict_outer (strict_inner u k)
    u.strict_partials u.single_partials
  refine ⟨y, b, closed_cut p, v, j, f, w, ?_, fun s _ m a _ v => t.exact_bit q s m a v⟩
  intro m d r
  apply t.exact_event p q
  rcases r with ⟨e, _⟩ | ⟨s, e, v, _⟩
  · exact .inl e
  · exact .inr ⟨s, e, v⟩

end Run
end
end OrdinalRecursion.Long
