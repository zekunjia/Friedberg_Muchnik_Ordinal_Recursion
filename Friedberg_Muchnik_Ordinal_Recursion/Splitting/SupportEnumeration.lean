module

public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BlockCover
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BlockCofinality
import Mathlib.Data.Set.Finite.Range

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order ZFSet High Eval

universe u

variable {β : Ordinal.{u}} {P D I : Obj β}

private theorem finite_fits (h : IsSuccLimit β) (P : Obj β)
    (p : (P.val : Set ZFSet.{u}).Finite) : Fits β P := by
  let T := (P.val : Set ZFSet.{u})
  let _ : Finite T := p
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin T
  let elt (x : T) : Obj β := ⟨x.val, (S_transitive _).mem_trans x.property P.property⟩
  let idx (x : T) := tag h (e x).val
  let graph (x : T) := (Eval.pair (elt x) (idx x)).val
  have sub : Set.range graph ⊆ (S β : Set ZFSet.{u}) := by
    rintro _ ⟨x,rfl⟩
    exact (Eval.pair (elt x) (idx x)).property
  obtain ⟨G,g,z⟩ := (S_rudClosed _).realize_finite (empty_mem_S h) (Set.finite_range graph) sub
  let I : Obj β := ⟨G,g⟩
  have row (x i : Obj β) : RowAt I x i ↔ ∃ y, x = elt y ∧ i = idx y := by
    change (Eval.pair x i).val ∈ (G : Set ZFSet.{u}) ↔ _
    rw [z]
    constructor
    · rintro ⟨y,m⟩
      exact ⟨y,Eval.pair_eq.mp (Subtype.ext m.symm)⟩
    rintro ⟨y,rfl,rfl⟩
    exact ⟨y,rfl⟩
  refine ⟨tag h n,I,(cut_point h _).mpr ((natCast_lt_omega0 n).trans_le
    (omega0_le_of_isSuccLimit h)),?_,?_⟩
  · intro x hx
    let y : T := ⟨x.val,hx⟩
    exact ⟨idx y,(point_mem h _ _).mpr (Nat.cast_lt.mpr (e y).isLt),(row _ _).mpr ⟨y,rfl,rfl⟩⟩
  intro x _ y _ i _ j _ r t
  obtain ⟨a,rfl,rfl⟩ := (row _ _).mp r
  obtain ⟨b,rfl,rfl⟩ := (row _ _).mp t
  exact ⟨fun m => congrArg idx (Subtype.ext (congrArg (fun x : Obj β => x.val) m) : a = b),
    fun m => congrArg elt (e.injective (Fin.ext ((tag_eq h).mp m)))⟩

theorem fits_height (h : IsSuccLimit β) (P : Obj β) : Fits β P := by
  rcases (omega0_le_of_isSuccLimit h).eq_or_lt with eq|w
  · apply finite_fits h P
    exact (hereditarilyFinite_of_rank_lt (x := P.val)
      ((rank_lt_of_mem P.property).trans_eq ((rank_S h).trans eq.symm))).self
  by_cases ll : LimitLevels β
  · obtain ⟨μ,t,_,I,m⟩ := ll.inject h P
    exact ⟨_,I,(cut_point h _).mpr t.1,m⟩
  obtain ⟨γ,b,l,e⟩ := BlockCover.last_block h w ll
  obtain ⟨_,q⟩ := BlockCover.inject h l b e P
  obtain ⟨_,r⟩ := ranks_of_level h l b (P := BlockCover.level h l b) (fun _ m => m)
  obtain ⟨I,i⟩ := q.compose r
  exact ⟨_,I,(cut_point h _).mpr b,i⟩

private theorem inverse_onto (i : InjectionTable P D I) {a : Obj β} (m : Mem a P) :
    ∃ G, Onto D P G := by
  let f (x y) := RowAt I y x ∨ y = a ∧ ¬ ∃ z, Mem z P ∧ RowAt I z x
  let g (u) := f (fst u) (snd u)
  have b : Bounded Mem (coords 1) (fun w => g (w 0)) := by
    have u := (@Term.coord (Obj β) 1 0).simple
    have x := simple_fst u
    have y := simple_snd u
    have t := (Term.param (v := coords 1) I).simple
    exact ((simple_pair y x).mem t).disj ((y.eq (Term.param _).simple).conj
      ((Term.param P).simple.bex ((simple_pair Term.last.simple x.lift).mem t.lift)).neg)
  obtain ⟨G,k⟩ := b.separate (p := g) (productObj D P)
  have r (x y) (hx : Mem x D) (hy : Mem y P) : RowAt G x y ↔ f x y := by
    rw [RowAt,k,and_iff_right (productObj_iff.mpr ⟨_,_,rfl,hx,hy⟩)]
    simp only [g,fst_pair,snd_pair]
  refine ⟨G,?_,?_,?_⟩
  · intro x hx
    by_cases t : ∃ y, Mem y P ∧ RowAt I y x
    · obtain ⟨y,hy,p⟩ := t
      exact ⟨y,hy,(r _ _ hx hy).mpr (.inl p)⟩
    exact ⟨a,m,(r _ _ hx m).mpr (.inr ⟨rfl,t⟩)⟩
  · intro x hx y hy z hz u v
    rcases (r _ _ hx hy).mp u with t|⟨rfl,ny⟩ <;>
      rcases (r _ _ hx hz).mp v with q|⟨rfl,nz⟩
    · exact (i.2 y hy z hz x hx x hx t q).mpr rfl
    · exact (nz ⟨_,hy,t⟩).elim
    · exact (ny ⟨_,hz,q⟩).elim
    rfl
  intro y hy
  obtain ⟨x,hx,t⟩ := i.1 y hy
  exact ⟨x,hx,(r _ _ hx hy).mpr (.inl t)⟩

/-- Every set in Sβ is the range of a surjection in Sβ whose domain
is an ordinal less than β. -/
theorem support_enumeration (h : IsSuccLimit β) (P : Obj β) :
    ∃ D G, Cut β D ∧ Onto D P G := by
  by_cases p : ∃ x, Mem x P
  · obtain ⟨_,m⟩ := p
    obtain ⟨D,_,t,i⟩ := fits_height h P
    obtain ⟨G,g⟩ := inverse_onto i m
    exact ⟨D,G,t,g⟩
  obtain ⟨D,G,c,g⟩ := short_empty h (P := P) (fun x hx => p ⟨x,hx⟩)
  exact ⟨D,G,toZFSet_subset_toZFSet_iff.mpr (sigmaOneCof_le h) c,g⟩

theorem short_support_of_collection (h : IsSuccLimit β) (hc : sigmaOneCof β = β) (P : Obj β) :
    ShortSupport P := by
  rw [ShortSupport,hc]
  exact support_enumeration h P

end OrdinalRecursion.Splitting
