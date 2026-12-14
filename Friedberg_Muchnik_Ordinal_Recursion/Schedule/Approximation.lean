module

public import Mathlib.Data.Set.Finite.Lattice
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Clock

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u

def Strict3 {α : Type u} (R : α → α → Prop) (P : α → α → α → Prop) : Prop :=
  SigmaTwo R (coords 3) (fun w => P (w 0) (w 1) (w 2))

theorem Strict3.apply {α Γ : Type u} {R : α → α → Prop} {P : α → α → α → Prop}
    {v : Scope Γ α} {a b c : Γ → α}
    (p : Strict3 R P) (ha : Term v a) (hb : Term v b) (hc : Term v c) :
    SigmaTwo R v (fun w => P (a w) (b w) (c w)) := by
  refine SigmaTwo.subst p (f := fun w => ![a w, b w, c w]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ha (fun j => ?_) i
  refine Fin.cases hb (fun k => ?_) j
  exact Fin.cases hc (fun o => Fin.elim0 o) k

namespace Approximation

variable {β δ γ : Ordinal.{u}}
  {F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}} {g f : Ordinal.{u} → Ordinal.{u}}

def Cell (δ : Ordinal.{u}) (F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (x t y : Obj β) : Prop :=
  ∃ i < δ, ∃ n < kappa β, i.toZFSet = x.val ∧ n.toZFSet = t.val ∧
    (F i n).toZFSet = y.val

structure Approx (β δ : Ordinal.{u}) (F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (g : Ordinal.{u} → Ordinal.{u}) : Prop where
  dom : δ ≤ kappa β
  maps : ∀ i < δ, ∀ n < kappa β, F i n < kappa β
  strict : Strict3 (@Mem β) (Cell δ F)
  stable : ∀ i < δ, ∃ n < kappa β, ∀ t < kappa β, n ≤ t → F i t = g i

def Cofinal (β δ : Ordinal.{u}) : Prop :=
  ∃ F g, Approx β δ F g ∧ ∀ j < kappa β, ∃ i < δ, j ≤ g i

noncomputable def tau (β : Ordinal.{u}) : Ordinal.{u} :=
  sInf {δ | Cofinal β δ}

theorem cap (h : IsSuccLimit β) : kappa β ≤ β :=
  (kappa_spec h).1.trans (projectum_le h)

theorem Approx.image (a : Approx β δ F g) (i) (hi : i < δ) : g i < kappa β := by
  obtain ⟨n, hn, t⟩ := a.stable i hi
  rw [← t n hn le_rfl]
  exact a.maps i hi n hn

theorem Approx.pull (h : IsSuccLimit β) (a : Approx β δ F g) (b : StrictMap β γ δ f)
    (le : γ ≤ kappa β) : Approx β γ (F ∘ f) (g ∘ f) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  refine ⟨le, fun i hi => a.maps _ (b.maps i hi), ?_, fun i hi => a.stable _ (b.maps i hi)⟩
  have t := @Term.coord (Obj β) 3
  refine ((b.strict.apply (t 0).lift .last).conj
    (a.strict.apply .last (t 1).lift (t 2).lift)).ex.congr ?_
  intro w
  constructor
  · rintro ⟨_, ⟨i, hi, e, z⟩, j, _, n, hn, q, r, s⟩
    obtain rfl := toZFSet_injective (q.trans z.symm)
    exact ⟨i, hi, n, hn, e, r, s⟩
  · rintro ⟨i, hi, n, hn, e, r, s⟩
    exact ⟨point h ((b.maps i hi).trans_le b.cod), ⟨i, hi, e, rfl⟩,
      f i, b.maps i hi, n, hn, rfl, r, s⟩

theorem identity (h : IsSuccLimit β) : Cofinal β (kappa β) := by
  refine ⟨fun i _ => i, id, ⟨le_rfl, fun _ hi _ _ => hi, ?_,
    fun _ _ => ⟨0, (kappa_limit h).pos, fun _ _ _ => rfl⟩⟩, fun i hi => ⟨i, hi, le_rfl⟩⟩
  have t := @Term.coord (Obj β) 3
  refine (SigmaOne.strict (.matrix ((Bounded.cut h (cap h) (t 0)).conj
    ((Bounded.cut h (cap h) (t 1)).conj (Bounded.eq (t 0) (t 2)))))).congr ?_
  intro w
  constructor
  · rintro ⟨a, b, d⟩
    obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.1 a
    obtain ⟨n, hn, r⟩ := mem_toZFSet_iff.1 b
    exact ⟨i, hi, n, hn, e, r, e.trans (congrArg Subtype.val d)⟩
  · rintro ⟨i, hi, n, hn, e, r, s⟩
    exact ⟨mem_toZFSet_iff.2 ⟨i, hi, e⟩, mem_toZFSet_iff.2 ⟨n, hn, r⟩,
      Subtype.ext (e.symm.trans s)⟩

theorem spec (h : IsSuccLimit β) : Cofinal β (tau β) :=
  csInf_mem (s := {δ | Cofinal β δ}) ⟨_, identity h⟩

theorem minimum (e : Cofinal β δ) : tau β ≤ δ :=
  csInf_le (s := {δ | Cofinal β δ}) ⟨0, fun _ _ => zero_le⟩ e

theorem bound (h : IsSuccLimit β) : tau β ≤ kappa β := minimum (identity h)

theorem omega_le (h : IsSuccLimit β) : ω ≤ tau β := by
  by_contra! lt
  let _ : Finite (Set.Iio (tau β)) := finite_Iio_of_lt_omega0 lt
  let _ : Nonempty (StrictCofinalityIndex β) := ⟨⟨0, (kappa_limit h).pos⟩⟩
  obtain ⟨F, g, a, u⟩ := spec h
  let v : Set.Iio (tau β) → StrictCofinalityIndex β := fun i => ⟨g i.val, a.image _ i.property⟩
  obtain ⟨b, hb⟩ := (Set.finite_range v).bddAbove
  obtain ⟨i, hi, ge⟩ := u _ ((kappa_limit h).succ_lt b.property)
  exact (lt_succ b.val).not_ge
    (ge.trans (hb (Set.mem_range_self (f := v) (⟨i, hi⟩ : Set.Iio (tau β)))))

theorem cardinal (h : IsSuccLimit β) (l : CofBelow β) : MCardinal β (tau β) := by
  refine ⟨(bound h).trans_lt (kappa_mCardinal h l).1, ?_⟩
  rintro δ hd ⟨f, b, inj⟩
  obtain ⟨F, g, a, u⟩ := spec h
  have c := b.inverse_internal h inj (omega0_pos.trans_le (omega_le h))
  apply hd.not_ge
  refine minimum ⟨_, _, a.pull h c.native.toStrict (hd.le.trans a.dom), ?_⟩
  intro j hj
  obtain ⟨i, hi, ge⟩ := u j hj
  refine ⟨f i, b.maps i hi, ?_⟩
  simpa only [Function.comp_apply, InternalMap.inverse_left inj hi] using ge

theorem Approx.bounded (a : Approx β δ F g) (hd : δ < tau β) :
    ∃ b < kappa β, ∀ i < δ, g i < b := by
  by_contra! unb
  exact hd.not_ge (minimum ⟨F, g, a, unb⟩)

end Approximation
end OrdinalRecursion
