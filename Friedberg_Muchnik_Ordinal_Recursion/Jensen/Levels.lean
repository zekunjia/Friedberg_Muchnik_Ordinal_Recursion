module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Hierarchy
public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Tables

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β δ γ : Ordinal.{u}}

abbrev Obj (β : Ordinal.{u}) := {x : ZFSet.{u} // x ∈ S β}

abbrev ObjRel3 (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Prop
abbrev ObjRel4 (β : Ordinal.{u}) := Obj β → ObjRel3 β
abbrev ObjRel5 (β : Ordinal.{u}) := Obj β → ObjRel4 β

def Mem (x y : Obj β) : Prop := x.val ∈ y.val

def objOfMem {x : ZFSet} {y : Obj β} (h : x ∈ y.val) : Obj β :=
  ⟨x, (S_transitive β).mem_trans h y.property⟩

noncomputable def ops (h : IsSuccLimit β) : SupportOps (@Mem β) where
  empty := ⟨∅, empty_mem_S h⟩
  empty_spec := fun _ => notMem_empty _
  singleton := fun y => ⟨{y.val}, singleton_mem_S y.property⟩
  singleton_spec := fun x y => by
    change x.val ∈ ({y.val} : ZFSet) ↔ x = y
    rw [mem_singleton, Subtype.val_inj]
  union := fun y z => ⟨y.val ∪ z.val, union_mem_S y.property z.property⟩
  union_spec := fun _ _ _ => mem_union

noncomputable def point (h : IsSuccLimit β) (g : γ < β) : Obj β :=
  ⟨γ.toZFSet, (toZFSet_mem_S h).2 g⟩

theorem point_mem (h : IsSuccLimit β) (a : γ < β) (b : δ < β) :
    Mem (point h a) (point h b) ↔ γ < δ := toZFSet_mem_toZFSet_iff

theorem point_eq (h : IsSuccLimit β) (a : γ < β) (b : δ < β) :
    point h a = point h b ↔ γ = δ := by
  rw [← Subtype.val_inj]
  exact toZFSet_injective.eq_iff

def Cut (δ : Ordinal.{u}) (x : Obj β) : Prop := x.val ∈ δ.toZFSet

theorem Cut.of_mem {x y : Obj β} (c : Cut δ x) (m : Mem y x) : Cut δ y :=
  (isOrdinal_toZFSet δ).isTransitive.mem_trans m c

theorem cut_point (h : IsSuccLimit β) (a : γ < β) :
    Cut δ (point h a) ↔ γ < δ := toZFSet_mem_toZFSet_iff

theorem cut_iff (h : IsSuccLimit β) (b : δ ≤ β) (x : Obj β) :
    Cut δ x ↔ ∃ (ξ : Ordinal) (a : ξ < δ), x = point h (a.trans_le b) := by
  constructor
  · intro t
    obtain ⟨ξ, a, e⟩ := mem_toZFSet_iff.1 t
    exact ⟨ξ, a, Subtype.ext e.symm⟩
  · rintro ⟨ξ, a, rfl⟩
    exact (cut_point h _).2 a

theorem cut_top (h : IsSuccLimit β) (x : Obj β) : Cut β x ↔ x.val.IsOrdinal := by
  unfold Cut
  rw [← ordinals_S h, mem_sep]
  exact and_iff_right x.property

theorem internal_bound (h : IsSuccLimit β) (x : Obj β) :
    ∃ γ < β, ∀ ξ : Ordinal, ξ.toZFSet ∈ x.val → ξ < γ := by
  refine ⟨x.val.rank, (rank_lt_of_mem x.property).trans_eq (rank_S h), ?_⟩
  intro ξ e
  simpa only [rank_toZFSet] using rank_lt_of_mem e

theorem all_internal (x : Obj β) {p : ZFSet.{u} → Prop} :
    (∀ y : Obj β, Mem y x → p y.val) ↔ ∀ y ∈ x.val, p y :=
  ⟨fun a _ e => a (objOfMem (y := x) e) e, fun a _ e => a _ e⟩

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {t : Γ → Obj β}

theorem Bounded.transitive (ht : Term v t) :
    Bounded Mem v (fun w => (t w).val.IsTransitive) := by
  have b : Bounded Mem v
      (fun w => ∀ y, Mem y (t w) → ∀ z, Mem z y → Mem z (t w)) :=
    .ball ht (.ball .last (.mem .last ht.lift.lift))
  apply b.congr
  intro w
  constructor
  · intro g y hy z hz
    let y' := objOfMem (y := t w) hy
    exact g y' hy (objOfMem (y := y') hz) hz
  · intro g y hy z hz
    exact g _ hy hz

theorem Bounded.ordinal (ht : Term v t) :
    Bounded Mem v (fun w => (t w).val.IsOrdinal) := by
  apply ((Bounded.transitive ht).conj (.ball ht (Bounded.transitive .last))).congr
  intro w
  rw [isOrdinal_iff_forall_mem_isTransitive]
  exact and_congr_right fun _ => all_internal _ (p := ZFSet.IsTransitive)

theorem Bounded.cut (h : IsSuccLimit β) (b : δ ≤ β) (ht : Term v t) :
    Bounded Mem v (fun w => Cut δ (t w)) := by
  rcases b.eq_or_lt with rfl | e
  · exact (Bounded.ordinal ht).congr fun w => (cut_top h _).symm
  · exact .mem ht (.param (point h e))

/-- `FullSupport p P` means that `P` is a subset of the ordinal `p` of order type `p`,
witnessed by a strictly increasing enumeration with domain `p`. -/
def FullSupport (p : Ordinal.{u}) (P : Obj β) : Prop :=
  ∃ f : Set.Iio p → Set.Iio p, StrictMono f ∧
    ∀ x : ZFSet.{u}, x ∈ P.val ↔ ∃ ξ, x = (f ξ).val.toZFSet

def IncomparableAt (β : Ordinal.{u}) : Prop :=
  ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
    ∀ i, ¬ Strong Mem (A i) (A (!i))

def StrongIncomparability : Prop := ∀ β : Ordinal.{u}, IsSuccLimit β → IncomparableAt β

end OrdinalRecursion
