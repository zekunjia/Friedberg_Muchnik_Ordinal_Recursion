module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.StrictEnrollment
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Spec
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Short
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal ZFSet Schedule Addresses OrderType

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {X Y : Obj β}

include h l in
theorem kappa_lt_projectum : kappa β < projectum β := (kappa_le h).trans_lt l.2

theorem base (s : theta β ≤ kappa β) : Nonempty (Base h l) := by
  obtain ⟨C⟩ := catalog h l s
  obtain ⟨D⟩ := enrollment h l s C
  have n : Native4 Mem (fun e P U V => codedTable h e P (ops h).empty U V) :=
    (codedTable_spec h).1.apply (.coord 0) (.coord 1) (.param (ops h).empty)
      (.coord 2) (.coord 3)
  obtain ⟨p, b, g⟩ := n.packed h
  let r := fun i => slice h l (kappa_lt_projectum h l).le (projectumObj h l) (obj h i)
  refine ⟨⟨C, D, r, ?_, fun a b c d e => p ![a, b, c, d, e], ?_, g⟩⟩
  · intro x i
    unfold r
    rw [mem_slice]
    exact and_iff_right_of_imp fun a =>
      Addresses.within h l (kappa_lt_projectum h l).le (row_dom h a)
  · refine b.subst (f := fun w : Fin 5 → Obj β => ![w 0, w 1, w 2, w 3, w 4]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact .coord 0
    · exact .coord 1
    · exact .coord 2
    · exact .coord 3
    · exact .coord 4

include h l in
theorem full_injection (sx : Below X) :
    FullSupport (projectum β) X ↔ ∃ J, InjectionTable (projectumObj h l) X J := by
  have c := (l.infinite_mCardinals h (l.proper h)).1.2
  rw [← longEnough_iff_injection h l sx c, longEnough_iff h l, fullSupport_iff h l sx]
  exact ⟨fun e => e.ge, fun ge => le_antisymm (length_le h l _) ge⟩

include h l in
theorem full_mono (sy : Below Y) (sub : ∀ x, Mem x X → Mem x Y)
    (full : FullSupport (projectum β) X) : FullSupport (projectum β) Y := by
  have sx : Below X := fun _ hx => sy (sub (objOfMem (y := X) hx) hx)
  obtain ⟨I, g⟩ := (full_injection h l sx).1 full
  let P := fun x y => Mem x (projectumObj h l) ∧ Mem y X ∧ RowAt I x y
  have t := @Term.coord (Obj β) 2
  have p : Bounded Mem (coords 2) (fun w => P (w 0) (w 1)) :=
    .conj (.mem (t 0) (.param (projectumObj h l))) (.conj (.mem (t 1) (.param X))
      (.rowAt (.param I) (t 0) (t 1)))
  obtain ⟨G, _, r⟩ := internal_relation (X := projectumObj h l) (Y := X) (E := P) p
    (fun _ _ q => ⟨q.1, q.2.1⟩)
  refine (full_injection h l sy).2 ⟨G, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, iy⟩ := g.1 x hx
    exact ⟨y, sub y hy, (r _ _).2 ⟨hx, hy, iy⟩⟩
  intro x hx z hz y _ w _ a b
  obtain ⟨_, hy, iy⟩ := (r _ _).1 a
  obtain ⟨_, hw, iw⟩ := (r _ _).1 b
  exact g.2 _ hx _ hz _ hy _ hw iy iw

include l in
theorem thin_small (p : Thin h X) : ¬FullSupport (projectum β) X := by
  obtain ⟨H, _, read⟩ := row_graph h l (kappa_lt_projectum h l).le
  have table : InjectionTable X (domain h l) H := by
    constructor
    · intro x hx
      obtain ⟨r, e⟩ := domain_row h (p.1 x hx)
      exact ⟨r, e.1, (read _ _).2 e⟩
    intro x hx y hy r hr s _ a b
    obtain u := (read _ _).1 a
    obtain v := (read _ _).1 b
    exact ⟨by rintro rfl; exact row_unique h l (kappa_lt_projectum h l).le u v,
      by rintro rfl; exact p.2 _ hx _ hy _ hr u v⟩
  intro full
  obtain ⟨I, i⟩ :=
    (full_injection h l (Single.below_domain h l (kappa_lt_projectum h l).le p.1)).1 full
  obtain ⟨G, g⟩ := i.compose table
  exact (l.infinite_mCardinals h (l.proper h)).1.2.2 _ (kappa_lt_projectum h l) (g.target h _ _)

include l in
theorem thin_test {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β} (a : Term v x) :
    Bounded Mem v (fun w => Thin h (x w)) := by
  have i := Term.last (v := v)
  have j := Term.last (v := Bind v)
  have p := bounded_row h l (kappa_lt_projectum h l).le i.lift.lift Term.last
  have q := bounded_row h l (kappa_lt_projectum h l).le j.lift Term.last
  exact .conj (.ball a (bounded_domain h l (kappa_lt_projectum h l).le .last))
    (.ball a (.ball a.lift (.ball (.param (domain h l))
      (p.implies (q.implies (.eq i.lift.lift j.lift))))))

end OrdinalRecursion.Short
