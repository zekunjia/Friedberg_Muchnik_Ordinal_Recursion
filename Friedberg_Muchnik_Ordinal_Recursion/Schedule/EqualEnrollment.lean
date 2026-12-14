module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Enrollment

@[expose] public section

namespace OrdinalRecursion.Schedule

open Order Ordinal ZFSet Approximation

universe u
variable {β δ : Ordinal.{u}} {F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
  {g : Ordinal.{u} → Ordinal.{u}} (h : IsSuccLimit β)

theorem cell_at (a : Approx β δ F g) (j n : StrictCofinalityIndex β) (hj : j.val < δ) (x : Obj β) :
    Cell δ F (obj h j) (obj h n) x ↔
    x = obj h ⟨F j.val n.val, a.maps _ hj _ n.property⟩ := by
  constructor
  · rintro ⟨i, _, t, _, e, q, r⟩
    obtain rfl : i = j.val := toZFSet_injective e
    obtain rfl : t = n.val := toZFSet_injective q
    exact Subtype.ext r.symm
  · rintro rfl
    exact ⟨_, hj, _, n.property, rfl, rfl, rfl⟩

theorem equal_enrollment (l : CofBelow β) (s : theta β = kappa β) (C : Catalog h) :
    Nonempty (Enrollment h) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  obtain ⟨F, g, a, u⟩ := spec h
  let yes := fun j b n e => (∃ x, Cell (tau β) F j n x ∧ ¬ Mem x b) ∧ C.entry b e
  let no := fun (j b n : Obj β) => ∃ x, Cell (tau β) F j n x ∧ Mem x b
  refine ⟨⟨tau β, a.dom, cardinal h l, Approximation.omega_le h, yes, no, ?_, ?_,
    fun j b n => b.val ≤ F j.val n.val, fun _ b => C.value b, ?_, ?_, ?_, ?_, .inl ⟨s, rfl⟩⟩⟩
  · have t := @Term.coord (Obj β) 4
    exact ((a.strict.apply (t 0).lift (t 2).lift .last).conj
      (SigmaOne.strict (.matrix (.neg (.mem .last (t 1).lift))))).ex.conj
        (C.strict.apply (t 1) (t 3))
  · have t := @Term.coord (Obj β) 3
    exact ((a.strict.apply (t 0).lift (t 2).lift .last).conj
      (SigmaOne.strict (.matrix (.mem .last (t 1).lift)))).ex
  · intro j b n e hj
    unfold yes
    simp only [cell_at h a j n hj, exists_eq_left, obj_mem, C.read, not_lt]
    rfl
  · intro j b n hj
    unfold no
    simp only [cell_at h a j n hj, exists_eq_left, obj_mem, not_le]
    rfl
  · intro e
    obtain ⟨b, rfl⟩ := C.onto h e
    obtain ⟨j, hj, v⟩ := u _ b.property
    obtain ⟨n, hn, k⟩ := a.stable j hj
    exact ⟨⟨j, hj.trans_le a.dom⟩, b, ⟨n, hn⟩, hj, rfl, fun t ht =>
      v.trans_eq (k t.val t.property ht).symm⟩
  · intro j hj
    obtain ⟨n, hn, k⟩ := a.stable j.val hj
    exact ⟨⟨n, hn⟩, ⟨_, a.image _ hj⟩, fun b t ht hb => hb.trans_eq (k _ t.property ht)⟩

end OrdinalRecursion.Schedule
