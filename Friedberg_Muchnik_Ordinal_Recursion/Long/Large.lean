module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Large
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Regions
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Enrollment

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Pairing OrderType Schedule

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {i z W U y b r w : Obj β} {L : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}

theorem combine (h : IsSuccLimit β) (l : CofBelow β) {x y : Obj β}
    (a : Cut (projectum β) x) (b : Cut (projectum β) y) :
    ∃ k, Cut (projectum β) k ∧ Reads (projectum β) k x y := by
  obtain ⟨m, hm, rfl⟩ := (cut_iff h (projectum_le h) x).mp a
  obtain ⟨n, hn, rfl⟩ := (cut_iff h (projectum_le h) y).mp b
  have t := code_lt_projectum h hm hn
  exact ⟨point h (t.trans (l.proper h)), (cut_point h _).mpr t,
    (reads_point h _ _ _).mpr ⟨t, rfl⟩⟩

theorem column_coord (h : IsSuccLimit β) (l : CofBelow β) (cy : Cut (projectum β) y)
    (cb : Cut (projectum β) b) (cr : Cut (projectum β) r) (cw : Cut (projectum β) w) :
    ∃ k, ∃ t : k < projectum β, ∀ x, Addresses.Row h (projectum β) x
      (point h (t.trans (l.proper h))) → Column h y b r w x := by
  obtain ⟨i, hi, q⟩ := combine h l cr cw
  obtain ⟨j, hj, u⟩ := combine h l cb hi
  obtain ⟨a, ha, v⟩ := combine h l cy hj
  obtain ⟨k, t, rfl⟩ := (cut_iff h (projectum_le h) _).mp ha
  exact ⟨k, t, fun _ z => ⟨i, hi, q, j, hj, u, _, ha, v, z⟩⟩

theorem meet_live {t X : Obj β} (h : IsSuccLimit β) (l : CofBelow β)
    (env : Single.Live h (projectum β) L) (m : L z i t X) (W : Obj β) : Below (meet W X) := by
  intro a ha
  let x := objOfMem (y := meet W X) ha
  exact Addresses.within h l le_rfl
    (env.domain _ _ _ _ m x (mem_meet.mp (show Mem x (meet W X) from ha)).2)

theorem row_full (h : IsSuccLimit β) (l : CofBelow β) (env : Single.Live h (projectum β) L)
    {k : Ordinal.{u}} (hk : k < projectum β)
    (sub : ∀ x, Addresses.Row h (projectum β) x (point h (hk.trans (l.proper h))) → Mem x W)
    {t X : Obj β} (m : L z i t X) : OrderType.length (meet W X) = projectum β := by
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (sigmaOneCof_le h) _).mp (env.time _ _ _ _ m)
  let f : Set.Iio (projectum β) → Set.Iio (projectum β) := fun j =>
    ⟨_, Addresses.address_lt h l ha hk j.property⟩
  have mono : StrictMono f := fun _ _ e => Addresses.address_strict a k e
  have all (j : Set.Iio (projectum β)) : (f j).val.toZFSet ∈ (meet W X).val := by
    let x := point h ((f j).property.trans (l.proper h))
    have hx : Mem x W := sub x ((Addresses.row_iff h l le_rfl).mpr
      ⟨k, hk, rfl, a, ha, j.val, j.property, rfl⟩)
    have hx' := env.layers _ _ _ _ m x _ ((Addresses.layer_iff h l le_rfl).mpr
      ⟨a, ha, rfl, k, hk, j.val, j.property, rfl⟩) (mem_irrefl _)
    exact mem_meet.mpr ⟨hx, hx'⟩
  have below := meet_live h l env m W
  refine (length_le h l (meet W X)).eq_of_not_lt ?_
  intro lt
  let j : Set.Iio (projectum β) := ⟨_, lt⟩
  let x := point h ((f j).property.trans_le (projectum_le h))
  obtain ⟨u, t, _⟩ := index_total h l below (show Mem x (meet W X) from all j)
  have ge := rank_lower h l below mono all j t
  have sm : u.val ∈ j.val.toZFSet := (index_range h l).mp ⟨x, t⟩
  exact mem_irrefl _ (ge sm)

theorem large_of_column (h : IsSuccLimit β) (l : CofBelow β) (env : Single.Live h (projectum β) L)
    (s : RegularScale β T) (cy : Cut (projectum β) y)
    (cb : Cut (projectum β) b) (cr : Cut (projectum β) r) (cw : Cut (projectum β) w)
    (sub : ∀ x, Column h y b r w x → Mem x W) (z i a : Obj β) : Batch.Large h l L T z i a W := by
  obtain ⟨k, hk, m⟩ := column_coord h l cy cb cr cw
  intro C t X size e
  obtain ⟨γ, mc, le, _, rfl⟩ := Batch.size_cardinal h l s size
  apply (longEnough_iff h l mc.1).mpr
  rw [row_full h l env hk (fun x q => sub x (m x q)) e]
  exact le

theorem large_column (h : IsSuccLimit β) (l : CofBelow β) (env : Single.Live h (projectum β) L)
    (s : RegularScale β T) (cy : Cut (projectum β) y)
    (cb : Cut (projectum β) b) (cr : Cut (projectum β) r) (cw : Cut (projectum β) w)
    (z i a : Obj β) : Batch.Large h l L T z i a (column h l y b r w) :=
  large_of_column h l env s cy cb cr cw (fun _ => (mem_column h l).mpr) z i a

theorem large_row (h : IsSuccLimit β) (l : CofBelow β) (env : Single.Live h (projectum β) L)
    (s : RegularScale β T) (cy : Cut (projectum β) y)
    (cb : Cut (projectum β) b) (cr : Cut (projectum β) r)
    (z i a : Obj β) : Batch.Large h l L T z i a (row h l y b r) := by
  have w := (cut_point h h.pos).mpr (projectum_limit h).pos
  exact large_of_column h l env s cy cb cr w
    (fun _ q => (mem_row h l).mpr ⟨_, w, q⟩) z i a

theorem large_block (h : IsSuccLimit β) (l : CofBelow β) (env : Single.Live h (projectum β) L)
    (s : RegularScale β T) (cy : Cut (projectum β) y)
    (z i a : Obj β) : Batch.Large h l L T z i a (block h l y) := by
  have w := (cut_point h h.pos).mpr (projectum_limit h).pos
  exact large_of_column h l env s cy w w w (fun _ q => (mem_block h l).mpr
    ⟨_, (cut_point h _).mpr (theta_limit h l).pos, _, (cut_point h _).mpr (kappa_limit h).pos,
      _, w, q⟩) z i a

theorem large_tail (h : IsSuccLimit β) (l : CofBelow β) (env : Single.Live h (projectum β) L)
    (s : RegularScale β T) (cy : Cut (projectum β) y) {n : Obj β} (cn : Cut (kappa β) n)
    (z i a : Obj β) : Batch.Large h l L T z i a (tail h l y n) := by
  obtain ⟨m, rfl⟩ := of_cut h cn
  have w := (cut_point h h.pos).mpr (projectum_limit h).pos
  have t := obj_cut h (next h m)
  have p : Cut (projectum β) (obj h (next h m)) :=
    toZFSet_subset_toZFSet_iff.mpr (kappa_spec h).1 t
  exact large_of_column h l env s cy w p w (fun _ q => (mem_tail h l).mpr
    ⟨_, (cut_point h _).mpr (kappa_limit h).pos, _, t,
      (obj_mem h _ _).mpr (next_gt h m), _, w, q⟩) z i a

end
end OrdinalRecursion.Long
