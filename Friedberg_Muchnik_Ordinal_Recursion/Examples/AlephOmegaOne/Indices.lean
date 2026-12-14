module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.IndicesOrder

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section

open Order Ordinal Cardinal ZFSet

universe u

namespace Indices

variable {β α : Ordinal.{u}}

theorem witness (v : Constructible.{u}) (h : IsSuccLimit β) (lt : top < β)
    (ha : α < ω₁) :
    ∃ G, Mem G (space h lt) ∧ OrderWitness h lt
      (point h (ha.trans (omega_one_lt_top.trans lt)))
      (point h ((cut_lt_top.mpr ha).trans lt)) G := by
  obtain ⟨G, m, g⟩ := tables v h lt (ha.trans omega_one_lt_top) (cut_lt_top.mpr ha)
    (f := cut) (fun _ hi => cut_lt_cut.mpr hi)
  have read (i a : Obj β) : RowAt G i a ↔ Graph α cut i a := by
    rw [RowAt, Mem, Eval.pair_val, g]
    constructor
    · rintro ⟨k, hk, e⟩
      obtain ⟨ei, ea⟩ := pair_inj.mp e
      exact ⟨k, hk, ei.symm, ea.symm⟩
    · rintro ⟨k, hk, ei, ea⟩
      exact ⟨k, hk, pair_inj.mpr ⟨ei.symm, ea.symm⟩⟩
  refine ⟨G, m, ?_, ?_, ?_⟩
  · intro i mi
    obtain ⟨k, hk, e⟩ := mem_toZFSet_iff.mp (show i.val ∈ α.toZFSet from mi)
    have l := cut_lt_cut.mpr hk
    exact ⟨point h (l.trans ((cut_lt_top.mpr ha).trans lt)), (point_mem h _ _).mpr l,
      (read i _).mpr ⟨k, hk, e, rfl⟩⟩
  · intro a ma
    rw [infinite_card_iff v h lt]
    constructor
    · rintro ⟨k, _, e⟩
      have hk := cut_lt_cut.mp
        (toZFSet_mem_toZFSet_iff.mp (e.symm ▸ ma : (cut k).toZFSet ∈ (cut α).toZFSet))
      exact ⟨point h (hk.trans (ha.trans (omega_one_lt_top.trans lt))),
        (point_mem h _ _).mpr hk, (read _ _).mpr ⟨k, hk, rfl, e⟩⟩
    · rintro ⟨i, _, r⟩
      obtain ⟨k, hk, _, e⟩ := (read i a).mp r
      exact ⟨k, hk.trans ha, e⟩
  · intro i _ j _ a _ b _ r s
    obtain ⟨k, _, ei, ea⟩ := (read i a).mp r
    obtain ⟨t, _, ej, eb⟩ := (read j b).mp s
    rw [Mem, Mem, ← ei, ← ej, ← ea, ← eb, toZFSet_mem_toZFSet_iff,
      toZFSet_mem_toZFSet_iff, cut_lt_cut]

def Index (h : IsSuccLimit β) (lt : top < β) (x y : Obj β) : Prop :=
  Cut ω₁ x ∧ InfiniteCard h lt y ∧ ∃ G, Mem G (space h lt) ∧ OrderWitness h lt x y G

theorem index_iff (v : Constructible.{u}) (h : IsSuccLimit β) (lt : top < β)
    {x y : Obj β} : Index h lt x y ↔ Graph ω₁ cut x y := by
  constructor
  · rintro ⟨cx, card, G, _, w⟩
    obtain ⟨α, ha, rfl⟩ := (cut_iff h (omega_one_lt_top.trans lt).le x).mp cx
    obtain ⟨δ, hd, eq⟩ := (infinite_card_iff v h lt).mp card
    have a : y = point h ((cut_lt_top.mpr hd).trans lt) := Subtype.ext eq.symm
    rw [a] at w
    obtain rfl := index_unique v h lt ha hd w
    exact ⟨α, ha, rfl, eq⟩
  · rintro ⟨α, ha, ex, ey⟩
    refine ⟨mem_toZFSet_iff.mpr ⟨α, ha, ex⟩, (infinite_card_iff v h lt).mpr ⟨α, ha, ey⟩, ?_⟩
    rw [show x = point h (ha.trans (omega_one_lt_top.trans lt)) from Subtype.ext ex.symm,
      show y = point h ((cut_lt_top.mpr ha).trans lt) from Subtype.ext ey.symm]
    exact witness v h lt ha

theorem bounded (v : Constructible.{u}) (h : IsSuccLimit β) (lt : top < β)
    {Γ : Type (u + 1)} {s : Scope Γ (Obj β)} {x y : Γ → Obj β}
    (hx : Term s x) (hy : Term s y) :
    Bounded Mem s (fun w => Graph ω₁ cut (x w) (y w)) := by
  have a := Bounded.cut h (omega_one_lt_top.trans lt).le hx
  have b := bounded_card h lt hy
  have c := (Term.param (space h lt)).simple.bex (bounded_order h lt hx.lift hy.lift .last)
  exact (a.conj (b.conj c)).congr (fun _ => index_iff v h lt)

end Indices

theorem bounded_cut (v : Constructible.{u}) {Γ : Type (u + 1)} {s : Scope Γ (Obj (top.{u} * ω))}
    {x y : Γ → Obj (top.{u} * ω)} (hx : Term s x) (hy : Term s y) :
    Bounded (@Mem (top.{u} * ω)) s (fun w => Graph ω₁ cut (x w) (y w)) :=
  Indices.bounded v (AlephHeight.limit (aleph0_le_aleph _))
    (AlephHeight.proper (aleph0_le_aleph _)) hx hy

theorem native_cut (v : Constructible.{u}) :
    Native2 (@Mem (top.{u} * ω)) (Graph ω₁ cut) :=
  .matrix (bounded_cut v (.coord 0) (.coord 1))

end

end OrdinalRecursion.AlephOmegaOne
