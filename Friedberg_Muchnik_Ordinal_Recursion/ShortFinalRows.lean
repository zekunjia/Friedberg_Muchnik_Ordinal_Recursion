module

public import Friedberg_Muchnik_Ordinal_Recursion.ShortSpec
public import Friedberg_Muchnik_Ordinal_Recursion.PairWide

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal ZFSet Schedule Addresses

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {x y V : Obj β} {i : Tick β}

noncomputable def rowOf (h : IsSuccLimit β) (x : Obj β) : Tick β := by
  classical
  exact if r : ∃ j : Tick β, Row h (kappa β) x (obj h j) then r.choose else start h

theorem domain_of_row {r : Obj β} (m : Row h (kappa β) x r) : Domain h (kappa β) x := by
  obtain ⟨hr, b, hb, t⟩ := m
  exact ⟨b, hb, hb, r, hr, t⟩

theorem rowOf_spec (m : Domain h (kappa β) x) :
    Row h (kappa β) x (obj h (rowOf h x)) := by
  obtain ⟨r, hr⟩ := domain_row h m
  obtain ⟨j, rfl⟩ := of_cut h hr.1
  have q : ∃ i : Tick β, Row h (kappa β) x (obj h i) := ⟨j, hr⟩
  simp only [rowOf, q, ↓reduceDIte]
  exact q.choose_spec

theorem row_of (l : CofBelow β) (m : Row h (kappa β) x (obj h i)) : rowOf h x = i :=
  (obj_eq h _ _).mp (row_unique h l (kappa_spec h).1 (rowOf_spec (domain_of_row m)) m)

namespace Base

variable (B : Base h l)

theorem row_mem (x : Obj β) (i : Tick β) :
    Mem x (B.row i) ↔ Domain h (kappa β) x ∧ rowOf h x = i := by
  rw [B.read]
  exact ⟨fun m => ⟨domain_of_row m, row_of l m⟩, by rintro ⟨m, rfl⟩; exact rowOf_spec m⟩

theorem full (r : Tick β) : FullSupport (projectum β) (B.row r) := by
  have hk := (kappa_spec h).1
  have sub := Single.below_domain h l hk
    (W := B.row r) (fun x m => ((B.row_mem x r).mp m).1)
  have a := (c_limit h).pos
  have b : r.val < projectum β := r.property.trans_le hk
  let f := fun i : Set.Iio (projectum β) =>
    (⟨address 0 r.val i.val, address_lt h l a b i.property⟩ : Set.Iio (projectum β))
  have mono : StrictMono f := fun _ _ e => address_strict 0 r.val e
  have all (i : Set.Iio (projectum β)) : (f i).val.toZFSet ∈ (B.row r).val := by
    have m := (B.read (point h ((f i).property.trans (l.proper h))) r).mpr
      ((row_iff h l hk).mpr ⟨r.val, r.property, rfl, 0, a, i.val, i.property, rfl⟩)
    exact m
  apply (OrderType.fullSupport_iff h l sub).mpr
  refine (OrderType.length_le h l _).eq_of_not_lt ?_
  intro lt
  let j : Set.Iio (projectum β) := ⟨OrderType.length (B.row r), lt⟩
  let z := point h ((f j).property.trans_le (projectum_le h))
  obtain ⟨w, t, _⟩ := OrderType.index_total h l sub (show Mem z (B.row r) from all j)
  have ge := OrderType.rank_lower h l sub mono all j t
  have small : w.val ∈ j.val.toZFSet := (OrderType.index_range h l).1 ⟨z, t⟩
  exact mem_irrefl _ (ge small)

end Base

def Least (h : IsSuccLimit β) (V x : Obj β) : Prop :=
  ∃ r, Cut (kappa β) r ∧ Row h (kappa β) x r ∧
    ∀ y, Mem y V → Row h (kappa β) y r → ¬ Mem y x

theorem representatives (h : IsSuccLimit β) (l : CofBelow β) (V : Obj β) :
    ∃ C, (∀ x, Mem x C → Mem x V ∧ Domain h (kappa β) x) ∧
      (∀ x, Mem x V → Domain h (kappa β) x → ∃ y, Mem y C ∧ rowOf h x = rowOf h y) ∧
      ∀ x y, Mem x C → Mem y C → rowOf h x = rowOf h y → x = y := by
  have hk := (kappa_spec h).1
  have localTest : Bounded Mem (coords 1) (fun w => Least h V (w 0)) := by
    have x := @Term.coord (Obj β) 1 0
    have r := Term.last (v := coords (α := Obj β) 1)
    have y := Term.last (v := Bind (coords (α := Obj β) 1))
    have last := (bounded_row h l hk y r.lift).implies (Bounded.mem y x.lift.lift).neg
    exact (Term.param (point h (hk.trans_lt (l.proper h)))).simple.bex
      ((bounded_row h l hk x.lift r).conj (.ball (.param V) last))
  obtain ⟨C, eq⟩ := localTest.separate (p := Least h V) V
  have sub (x) (m : Mem x C) : Mem x V ∧ Domain h (kappa β) x := by
    obtain ⟨a, _, _, b, _⟩ := (eq _).mp m
    exact ⟨a, domain_of_row b⟩
  refine ⟨C, sub, ?_, ?_⟩
  · intro x m d
    let r := obj h (rowOf h x)
    let F := {y | Mem y V ∧ Row h (kappa β) y r}
    have ne : F.Nonempty := ⟨x, m, rowOf_spec d⟩
    obtain ⟨y, ⟨my, ry⟩, min⟩ :=
      (InvImage.wf (fun t : Obj β => t.val) ZFSet.mem_wf).has_min F ne
    exact ⟨y, (eq y).mpr ⟨my, r, obj_cut h _, ry, fun z mz rz => min z ⟨mz, rz⟩⟩,
      (row_of l ry).symm⟩
  · intro x y mx my e
    obtain ⟨a, _, _, rx, nx⟩ := (eq _).mp mx
    obtain ⟨b, _, _, ry, ny⟩ := (eq _).mp my
    have dx := (sub _ mx).2
    have dy := (sub _ my).2
    have row := rowOf_spec dx
    rw [e] at row
    have f := (row_unique h l hk rx row).trans (row_unique h l hk (rowOf_spec dy) ry)
    rw [f] at rx nx
    exact ((OrderType.compare h (within h l hk dx) (within h l hk dy)).resolve_left
      (ny x a rx)).resolve_right (nx y b ry)

theorem thin_of_rows (l : CofBelow β) (sub : ∀ x, Mem x V → Domain h (kappa β) x)
    (inj : ∀ x y, Mem x V → Mem y V → rowOf h x = rowOf h y → x = y) :
    Thin h V := by
  refine ⟨sub, ?_⟩
  intro x hx y hy r hr rx ry
  obtain ⟨j, rfl⟩ := of_cut h hr
  exact inj x y hx hy ((row_of l rx).trans (row_of l ry).symm)

end OrdinalRecursion.Short

end
