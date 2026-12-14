module

public import Friedberg_Muchnik_Ordinal_Recursion.PairAddresses
public import Friedberg_Muchnik_Ordinal_Recursion.PairNativeRun
public import Friedberg_Muchnik_Ordinal_Recursion.NameRun
public import Friedberg_Muchnik_Ordinal_Recursion.OrderCardinal

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Eval

universe u
variable {β : Ordinal.{u}}

abbrev Instruction (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Obj β → Prop

structure Strict (P : Instruction β) : Prop where
  strict : SigmaTwo Mem (coords 4) (fun w => P (w 0) (w 1) (w 2) (w 3))
  single : ∀ z n G C C', P z n G C → P z n G C' → C = C'

noncomputable def request (data i W ν B : Obj β) : Obj β :=
  Eval.pair data (Eval.pair i (Eval.pair W (Eval.pair ν B)))

noncomputable def blank (h : IsSuccLimit β) (data : Obj β) : Obj β :=
  Eval.pair data (zeroObj h)

noncomputable def output (C s Y : Obj β) : Obj β :=
  Eval.pair C (Eval.pair s Y)

noncomputable def record (C s Y w : Obj β) : Obj β := Eval.pair (output C s Y) w

theorem request_inj {a b i j W X ν μ B D : Obj β} :
    request a i W ν B = request b j X μ D ↔
      a = b ∧ i = j ∧ W = X ∧ ν = μ ∧ B = D := by
  simp only [request, Eval.pair_eq]

theorem output_inj {C C' s t Y Z : Obj β} :
    output C s Y = output C' t Z ↔ C = C' ∧ s = t ∧ Y = Z := by
  simp only [output, Eval.pair_eq]

theorem record_inj {C C' s t Y Z w v : Obj β} :
    record C s Y w = record C' t Z v ↔ C = C' ∧ s = t ∧ Y = Z ∧ w = v := by
  simp only [record, Eval.pair_eq, output_inj, and_assoc]

theorem blank_ne_request (h : IsSuccLimit β) (data a i W ν B : Obj β) :
    blank h data ≠ request a i W ν B := by
  intro e
  have eq := congrArg Subtype.val (Eval.pair_eq.mp e).2
  change (0 : Ordinal.{u}).toZFSet = ZFSet.pair _ _ at eq
  rw [toZFSet_zero] at eq
  exact notMem_empty _ (eq.symm ▸
    (show ({i.val} : ZFSet) ∈ ZFSet.pair i.val (Eval.pair W (Eval.pair ν B)).val from
      mem_pair.mpr (.inl rfl)))

def Slot (B j b t : Obj β) : Prop := Mem (Eval.pair j (Eval.pair b t)) B

def ListOK (ν B : Obj β) : Prop :=
  Cut (projectum β) ν ∧
  (∀ z, Mem z B → ∃ j, Mem j ν ∧ ∃ b, Cut (projectum β) b ∧
    ∃ t, Cut (c β) t ∧ z = Eval.pair j (Eval.pair b t)) ∧
  (∀ j, Mem j ν → ∃ b, Cut (projectum β) b ∧ ∃ t, Cut (c β) t ∧ Slot B j b t) ∧
  ∀ j, Mem j ν → ∀ b, Cut (projectum β) b → ∀ t, Cut (c β) t →
    ∀ a, Cut (projectum β) a → ∀ u, Cut (c β) u →
      Slot B j b t → Slot B j a u → b = a ∧ t = u

def RequestOK (h : IsSuccLimit β) (κ : Ordinal.{u}) (i W ν B : Obj β) : Prop :=
  Mem i (Decision.two h) ∧ (∀ y, Mem y W → Addresses.Domain h κ y) ∧ ListOK ν B

def WellFormed (h : IsSuccLimit β) (κ : Ordinal.{u}) (C : Obj β) : Prop :=
  (∃ data, C = blank h data) ∨
  ∃ data i W ν B, C = request data i W ν B ∧ RequestOK h κ i W ν B

def Prior (E : Obj β → Obj β → Prop) (G n X : Obj β) : Prop :=
  ∃ k, RowAt G n k ∧ E k X

theorem prior_native {E : Obj β → Obj β → Prop} (e : Presentation E) :
    Native3 Mem (Prior E) := by
  have t := @Term.coord (Obj β) 3
  exact ((SigmaOne.matrix (Bounded.rowAt (t 0).lift (t 1).lift .last)).conj
    (e.native.apply .last (t 2).lift)).ex

theorem prior_iff (h : IsSuccLimit β) (l : CofBelow β)
    {E : Obj β → Obj β → Prop} {A : Obj β → Obj β → Obj β → Prop}
    (a : NameRule (RecordRule.ByName E A)) {δ : Ordinal.{u}} (hd : δ < kappa β)
    {G n X : Obj β} (v : NameRule.Pass (RecordRule.ByName E A) (NameRule.carrier h l)
      (point h ((short_cut h hd).trans (l.proper h))) G) :
    Prior E G n X ↔ Cut δ n ∧ RecordRule.Record (NameRule.carrier h l) E A n X := by
  have ex := v.exact h a hd.le ((short_cut h hd).trans (l.proper h))
  unfold Prior RecordRule.Record
  constructor
  · rintro ⟨k, r, e⟩
    obtain ⟨m, t⟩ := (ex n k).mp r
    exact ⟨m, k, t, e⟩
  · rintro ⟨m, k, t, e⟩
    exact ⟨k, (ex n k).mpr ⟨m, t⟩, e⟩

end

end OrdinalRecursion.Single
