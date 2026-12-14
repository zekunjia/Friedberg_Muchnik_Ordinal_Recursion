module

public import Friedberg_Muchnik_Ordinal_Recursion.PairRegular
public import Friedberg_Muchnik_Ordinal_Recursion.HullFixed

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet MatrixTest

universe u
variable {β γ μ ρ : Ordinal.{u}} {E : Obj γ → Obj γ → Prop}

def Raised (E : Obj γ → Obj γ → Prop) (x y : Obj β) : Prop :=
  ∃ a b : Obj γ, a.val = x.val ∧ b.val = y.val ∧ E a b

theorem Native2.bounded_raised (h : IsSuccLimit β) (l : IsSuccLimit γ) (hg : γ < β)
    (n : Native2 Mem E) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}
    (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => Raised E (x w) (y w)) := by
  obtain ⟨m, e, a, rfl⟩ := represent l n
  let T : Obj β := ⟨S γ, by rw [← C_eq_S l]; exact (C_mem_S h).mpr hg⟩
  let b : Fin m → Obj β := fun i => ⟨(a i).val, S_mono hg.le (a i).property⟩
  let data := fun w : Γ × Obj β => args w.2 (x w.1) (y w.1) b
  have hs : ∀ i, Simple (Bind v) (fun w => data w i) := by
    intro i
    refine Fin.cases Term.last.simple (fun j => ?_) i
    refine Fin.cases hx.lift.simple (fun k => ?_) j
    exact Fin.cases hy.lift.simple (fun i => (Term.param (b i)).simple) k
  have test : Bounded Mem (Bind v) (fun w => (e.evalObj (data w)).val ≠ ∅) :=
    (((e.simple hs).eq (Term.param (ops h).empty).simple).neg.congr fun _ =>
      not_congr ⟨fun t => congrArg Subtype.val t, fun t => Subtype.ext t⟩)
  apply ((Bounded.mem hx (.param T)).conj
    ((Bounded.mem hy (.param T)).conj ((Term.param T).simple.bex test))).congr
  intro w
  constructor
  · rintro ⟨h₁, h₂, z, hz, he⟩
    refine ⟨⟨(x w).val, h₁⟩, ⟨(y w).val, h₂⟩, rfl, rfl, ⟨z.val, hz⟩, ?_⟩
    simp only [data, RudExpr.evalObj, map_args] at he ⊢
    exact he
  · rintro ⟨r, s, er, es, z, he⟩
    refine ⟨show (x w).val ∈ S γ by rw [← er]; exact r.property,
      show (y w).val ∈ S γ by rw [← es]; exact s.property,
      ⟨z.val, S_mono hg.le z.property⟩, z.property, ?_⟩
    simp only [data, RudExpr.evalObj, map_args, er, es] at he ⊢
    exact he

namespace SmallListing

def Preimage (E : Obj γ → Obj γ → Prop) (μ i j : Ordinal.{u}) : Prop :=
  j < μ ∧ ∃ k x, k.val = j.toZFSet ∧ x.val = i.toZFSet ∧ E k x

noncomputable def least (E : Obj γ → Obj γ → Prop) (μ i : Ordinal.{u}) : Ordinal.{u} :=
  sInf {j | Preimage E μ i j}

theorem least_le {i j : Ordinal.{u}} (e : Preimage E μ i j) : least E μ i ≤ j :=
  csInf_le (s := {k | Preimage E μ i k}) ⟨0, fun _ _ => zero_le⟩ e

theorem least_spec (l : IsSuccLimit γ) (d : ∀ k x, E k x → Cut μ k)
    (all : ∀ x, ∃ k, E k x) {i : Ordinal.{u}} (hi : i < γ) :
    Preimage E μ i (least E μ i) := by
  obtain ⟨k, he⟩ := all (point l hi)
  obtain ⟨j, hj, eq⟩ := mem_toZFSet_iff.mp (d _ _ he)
  exact csInf_mem (s := {k | Preimage E μ i k}) ⟨j, hj, k, point l hi, eq.symm, rfl, he⟩

theorem least_graph (h : IsSuccLimit β) (l : IsSuccLimit γ) (hm : μ < β)
    (d : ∀ k x, E k x → Cut μ k) (all : ∀ x, ∃ k, E k x)
    (x y : Obj β) :
    (Cut γ x ∧ Cut μ y ∧ Raised E y x ∧ ∀ z, Mem z y → ¬Raised E z x) ↔
      Graph γ (least E μ) x y := by
  constructor
  · rintro ⟨cx, cy, ⟨k, a, ek, ea, he⟩, low⟩
    obtain ⟨i, hi, ex⟩ := mem_toZFSet_iff.mp cx
    obtain ⟨j, hj, ey⟩ := mem_toZFSet_iff.mp cy
    have le : least E μ i ≤ j :=
      least_le ⟨hj, k, a, ek.trans ey.symm, ea.trans ex.symm, he⟩
    have eq : least E μ i = j := by
      apply le.eq_or_lt.resolve_right
      intro lt
      obtain ⟨ht, k', a', ek', ea', he'⟩ := least_spec l d all hi
      apply low (point h (ht.trans hm)) _ ⟨k', a', ek', ea'.trans ex, he'⟩
      change (least E μ i).toZFSet ∈ y.val
      rw [← ey, toZFSet_mem_toZFSet_iff]
      exact lt
    exact ⟨i, hi, ex, eq.symm ▸ ey⟩
  · rintro ⟨i, hi, ex, ey⟩
    obtain ⟨ht, k, a, ek, ea, he⟩ := least_spec l d all hi
    refine ⟨mem_toZFSet_iff.mpr ⟨i, hi, ex⟩, mem_toZFSet_iff.mpr ⟨_, ht, ey⟩,
      ⟨k, a, ek.trans ey, ea.trans ex, he⟩, ?_⟩
    rintro z hz ⟨k', a', ek', ea', he'⟩
    change z.val ∈ y.val at hz
    rw [← ey] at hz
    obtain ⟨j, hj, ez⟩ := mem_toZFSet_iff.mp hz
    exact hj.not_ge (least_le ⟨hj.trans ht, k', a', ek'.trans ez.symm, ea'.trans ex.symm, he'⟩)

theorem target (h : IsSuccLimit β) (l : IsSuccLimit γ) (hg : γ < β) (hm : μ < β)
    (n : Native2 Mem E) (d : ∀ k x, E k x → Cut μ k)
    (s : ∀ k x y, E k x → E k y → x = y) (all : ∀ x, ∃ k, E k x) :
    InternalTarget β γ μ := by
  refine ⟨least E μ, InternalMap.of_bounded h hg hm (fun _ hi => (least_spec l d all hi).1) ?_, ?_⟩
  · intro Γ v x y hx hy
    exact ((Bounded.cut h hg.le hx).conj ((Bounded.cut h hm.le hy).conj
      ((n.bounded_raised h l hg hy hx).conj
        (.ball hy (n.bounded_raised h l hg .last hx.lift).neg)))).congr
      (fun w => least_graph h l hm d all (x w) (y w))
  · intro i hi j hj eq
    obtain ⟨_, k, a, ek, ea, he⟩ := least_spec l d all hi
    obtain ⟨_, k', b, ek', eb, he'⟩ := least_spec l d all hj
    rw [eq] at ek
    have e : k = k' := Subtype.ext (ek.trans ek'.symm)
    subst k'
    have ab := s _ _ _ he he'
    subst b
    exact toZFSet_injective (ea.symm.trans eb)

theorem height_lt_cardinal (h : IsSuccLimit β) (u : Uniformization β)
    (l : IsSuccLimit γ) (hg : γ ≤ β) (hr : MCardinal β ρ) (hm : μ < ρ)
    (hp : μ < projectum β) (n : Native2 Mem E) (d : ∀ k x, E k x → Cut μ k)
    (s : ∀ k x y, E k x → E k y → x = y) (all : ∀ x, ∃ k, E k x) :
    γ < ρ := by
  rcases hg.eq_or_lt with eq | lt
  · subst γ
    exact (hp.not_ge (projectum_le_of_listing h u (hm.trans hr.1).le n d s
      (fun _ _ => all _))).elim
  · apply lt_of_not_ge
    intro le
    exact hr.2 _ hm ((target h l lt (hm.trans hr.1) n d s all).restrict h le)

end SmallListing

end

end OrdinalRecursion
