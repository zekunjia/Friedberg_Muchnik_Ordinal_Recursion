module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.CodeUnique
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Hit
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Prediction
public import Friedberg_Muchnik_Ordinal_Recursion.Priority.Events

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}

noncomputable abbrev EventView (β ρ : Ordinal.{u}) :=
  Priority.Event (Obj β) (StrictCofinalityIndex β) (Block β) (Set.Iio ρ)

noncomputable abbrev Offer (β ρ : Ordinal.{u}) :=
  Priority.Offer (Obj β) (StrictCofinalityIndex β) (Block β) (Set.Iio ρ)

noncomputable abbrev Data (β ρ : Ordinal.{u}) :=
  Priority.LongData (Obj β) (StrictCofinalityIndex β) (Block β) (Set.Iio ρ)

namespace Labels

variable (t : Labels h l ρ)

noncomputable def eventArea (e : Event β ρ) : Obj β :=
  t.region (Eval.tag h e.kind.val) (blockObj h e.block) (t.labelObj e.label)
    (obj h e.time) (obj h e.birth) (boolObj h e.side)

noncomputable def event (e : Event β ρ) : EventView β ρ :=
  ⟨e.block, e.label, e.time, e.index, e.side, fun x => Mem x (t.eventArea e)⟩

def PredictsEvent (y : Block β) (b : Set.Iio ρ) (e : Event β ρ) : Prop :=
  (e.block < y ∧ Mem (t.outerCode e) (t.outer y b)) ∨
    (t.AboveKappa ∧ e.block = y ∧ Mem (t.innerCode e) (t.inner y b))

def Report (y : Block β) (b : Set.Iio ρ) (d : EventView β ρ) : Prop :=
  ∃ e, t.event e = d ∧ t.PredictsEvent y b e

def Occurs (actual : Event β ρ → Prop) (d : EventView β ρ) : Prop :=
  ∃ e, t.event e = d ∧ actual e

def AllOuter (actual : Event β ρ → Prop) (x : Obj β) : Prop :=
  ∃ e, x = t.outerCode e ∧ actual e

def AllInner (actual : Event β ρ → Prop)
    (finish : Block β → Set.Iio ρ → StrictCofinalityIndex β → Prop)
    (y : Block β) (x : Obj β) : Prop :=
  (∃ e, x = t.innerCode e ∧ e.block = y ∧ actual e) ∨
    ∃ m b, x = t.bitCode m b ∧ finish y b m

variable {actual : Event β ρ → Prop} {finish : Block β → Set.Iio ρ → StrictCofinalityIndex β → Prop}
  {n : ℕ} {P : Fin n → Obj β → Obj β → Prop}
  {y : Block β} {b : Set.Iio ρ}

theorem exact_outer (o : t.OuterExact (t.AllOuter actual) P y (t.outer y b))
    (e : Event β ρ) (lt : e.block < y) :
    Mem (t.outerCode e) (t.outer y b) ↔ actual e := by
  rcases o with z | ⟨u, _, cl, v, _⟩
  · exact (not_lt_of_ge (z.le.trans (zero_le (a := e.block.val))) lt).elim
  have le := (y.property.trans_le (theta_le h (names h))).le
  rw [v, and_iff_right (t.outer_fits e cl le u.le lt)]
  refine ⟨?_, fun a => ⟨_, rfl, a⟩⟩
  rintro ⟨f, g, a⟩
  exact t.outer_inj g ▸ a

theorem exact_inner (z : t.InnerExact (t.AllInner actual finish y) b (t.inner y b))
    (e : Event β ρ) (m : t.AboveKappa) (hy : e.block = y) (lt : e.label < b) :
    Mem (t.innerCode e) (t.inner y b) ↔ actual e := by
  obtain ⟨u, _, cl, v⟩ := z m
  rw [v, and_iff_right (t.inner_fits e cl (b.property.trans_le t.bound).le u.le lt)]
  refine ⟨?_, fun a => .inl ⟨_, rfl, hy, a⟩⟩
  rintro (⟨f, p, q, a⟩ | ⟨j, c, p, _⟩)
  · obtain rfl := t.inner_inj (hy.trans q.symm) p
    exact a
  · exact (t.inner_ne_bit e _ _ p).elim

theorem exact_bit (z : t.InnerExact (t.AllInner actual finish y) b (t.inner y b))
    (m : t.AboveKappa) (j : StrictCofinalityIndex β) (a : Set.Iio ρ) (lt : a < b) :
    Mem (t.bitCode j a) (t.inner y b) ↔ finish y a j := by
  obtain ⟨u, _, cl, v⟩ := z m
  rw [v, and_iff_right (t.bit_fits j a cl (b.property.trans_le t.bound).le u.le lt)]
  refine ⟨?_, fun f => .inr ⟨_, _, rfl, f⟩⟩
  rintro (⟨e, p, _, _⟩ | ⟨k, c, p, f⟩)
  · exact (t.inner_ne_bit _ _ _ p.symm).elim
  · obtain ⟨rfl, rfl⟩ := t.bit_inj p
    exact f

theorem exact_event (o : t.OuterExact (t.AllOuter actual) P y (t.outer y b))
    (z : t.InnerExact (t.AllInner actual finish y) b (t.inner y b))
    (d : EventView β ρ) (r : d.block < y ∨ (t.AboveKappa ∧ d.block = y ∧ d.origin < b)) :
    t.Report y b d ↔ t.Occurs actual d := by
  unfold Report Occurs
  apply exists_congr
  intro e
  apply and_congr_right
  rintro rfl
  change e.block < y ∨ (t.AboveKappa ∧ e.block = y ∧ e.label < b) at r
  rcases r with p | ⟨m, p, q⟩
  · simp only [PredictsEvent, p, p.ne, true_and, false_and, and_false, or_false,
      t.exact_outer o e p]
  · simp only [PredictsEvent, lt_self_iff_false, m, p, true_and, false_and, false_or,
      t.exact_inner z e m p q]

end Labels
end
end OrdinalRecursion.Long
