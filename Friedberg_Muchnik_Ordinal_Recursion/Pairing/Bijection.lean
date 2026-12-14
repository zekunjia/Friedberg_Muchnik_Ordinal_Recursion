module

public import Friedberg_Muchnik_Ordinal_Recursion.Pairing.Cardinals

namespace OrdinalRecursion.Pairing

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β ρ δ η a b : Ordinal.{u}} {x y z : ZFSet.{u}}

def reverseCode : RudExpr 1 := .overPairs (.var 0) (.sing (.orderedPair (.var 0) (.var 1)))

noncomputable def inverseGraph (ρ : Ordinal.{u}) : ZFSet.{u} :=
  reverseCode.eval (fun _ => unpairGraph ρ)

theorem inverseGraph_mem_S (h : IsSuccLimit β) (hr : ρ < β) : inverseGraph ρ ∈ S β :=
  S_rudClosed β reverseCode (fun _ => unpairGraph ρ) (fun _ => unpairGraph_mem_S h hr)

theorem mem_inverseGraph : z ∈ inverseGraph ρ ↔ ∃ x y, ZFSet.pair x y ∈ unpairGraph ρ ∧
    z = ZFSet.pair y x := by
  simp only [inverseGraph, reverseCode, RudExpr.mem_overPairs, RudExpr.eval_sing,
    mem_singleton, RudExpr.eval_orderedPair]
  rfl

theorem inverseGraph_iff : ZFSet.pair y x ∈ inverseGraph ρ ↔ ZFSet.pair x y ∈ unpairGraph ρ := by
  rw [mem_inverseGraph]
  constructor
  · rintro ⟨a, b, he, h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp h
    exact he
  · exact fun he => ⟨_, _, he, rfl⟩

theorem unpairGraph_iff : ZFSet.pair x y ∈ unpairGraph ρ ↔
    ∃ i < ρ, x = i.toZFSet ∧ y = ZFSet.pair (unpair i).1.toZFSet (unpair i).2.toZFSet := by
  simp only [mem_unpairGraph, row, pair_inj]

theorem unpairGraph_isFunc (ρ : Ordinal.{u}) :
    IsFunc ρ.toZFSet (ZFSet.prod ρ.toZFSet ρ.toZFSet) (unpairGraph ρ) := by
  constructor
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_unpairGraph.mp hz
    exact pair_mem_prod.mpr ⟨toZFSet_mem_toZFSet_iff.mpr hi, pair_mem_prod.mpr
      ⟨toZFSet_mem_toZFSet_iff.mpr ((fst_le i).trans_lt hi),
        toZFSet_mem_toZFSet_iff.mpr ((snd_le i).trans_lt hi)⟩⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp hz
    refine ⟨_, unpairGraph_iff.mpr ⟨i, hi, rfl, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨j, _, he, h⟩ := unpairGraph_iff.mp hy
    obtain rfl := toZFSet_injective he
    exact h

theorem SquareClosed.inverseGraph_isFunc (hc : SquareClosed ρ) :
    IsFunc (ZFSet.prod ρ.toZFSet ρ.toZFSet) ρ.toZFSet (inverseGraph ρ) := by
  constructor
  · intro z hz
    obtain ⟨x, y, he, rfl⟩ := mem_inverseGraph.mp hz
    exact pair_mem_prod.mpr (pair_mem_prod.mp ((unpairGraph_isFunc ρ).1 he)).symm
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_toZFSet_iff.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.mp hy
    refine ⟨(code a b).toZFSet,
      inverseGraph_iff.mpr (mem_unpairGraph_pair.mpr ⟨hc _ ha _ hb, rfl⟩), ?_⟩
    intro w hw
    obtain ⟨i, hi, rfl, _⟩ := unpairGraph_iff.mp (inverseGraph_iff.mp hw)
    exact congrArg Ordinal.toZFSet (mem_unpairGraph_pair.mp (inverseGraph_iff.mp hw)).2.symm

theorem cardpair (h : IsSuccLimit β) (hr : MCardinal β ρ) (hw : ω ≤ ρ) :
    IsSuccLimit ρ ∧ unpair ρ = (0, ρ) ∧ unpairGraph ρ ∈ S β ∧ inverseGraph ρ ∈ S β ∧
    IsFunc ρ.toZFSet (ZFSet.prod ρ.toZFSet ρ.toZFSet) (unpairGraph ρ) ∧
    IsFunc (ZFSet.prod ρ.toZFSet ρ.toZFSet) ρ.toZFSet (inverseGraph ρ) ∧
    ∀ x y, ZFSet.pair x y ∈ unpairGraph ρ ↔ ZFSet.pair y x ∈ inverseGraph ρ :=
  ⟨hr.isSuccLimit h hw, unpair_cardinal h hr hw, unpairGraph_mem_S h hr.1,
    inverseGraph_mem_S h hr.1,
    unpairGraph_isFunc ρ, (squareClosed_cardinal h hr hw).inverseGraph_isFunc,
    fun _ _ => inverseGraph_iff.symm⟩

noncomputable def SquareClosed.equiv (hc : SquareClosed ρ) :
    Set.Iio ρ ≃ Set.Iio ρ × Set.Iio ρ where
  toFun i := (⟨(unpair i).1, (fst_le i).trans_lt i.property⟩,
    ⟨(unpair i).2, (snd_le i).trans_lt i.property⟩)
  invFun p := ⟨code p.1 p.2, hc _ p.1.property _ p.2.property⟩
  left_inv _ := Subtype.ext (code_unpair _)
  right_inv := by
    intro p
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (unpair_code p.1 p.2)))
      (Subtype.ext (congrArg Prod.snd (unpair_code p.1 p.2)))

theorem code_lt_rectangle (ha : a < δ) (hb : b < η) : code a b < code δ η :=
  ((code_strictMono_left b) ha).trans ((code_strictMono_right δ) hb)

theorem SquareClosed.rectangle (hc : SquareClosed ρ) (hd : δ < ρ) (he : η < ρ) :
    ∃ ξ < ρ, ∀ a < δ, ∀ b < η, code a b < ξ :=
  ⟨code δ η, hc δ hd η he, fun _ ha _ hb => code_lt_rectangle ha hb⟩

theorem rectangle_bound (h : IsSuccLimit β) (hr : MCardinal β ρ) (hw : ω ≤ ρ)
    (hd : δ < ρ) (he : η < ρ) : ∃ ξ < ρ, ∀ a < δ, ∀ b < η, code a b < ξ :=
  (squareClosed_cardinal h hr hw).rectangle hd he

end

end OrdinalRecursion.Pairing
