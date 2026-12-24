module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanMatrix
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanSupport

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order

universe u
variable {F A : Obj height.{u} → Prop} {D P G y : Obj height.{u}}

noncomputable def queryImage (G P : Obj height.{u}) :=
  Long.select limit rows (fun y => ∃ x, Mem x P ∧ RowAt G x y)

theorem mem_queryImage : Mem y (queryImage G P) ↔
    Mem y rows ∧ ∃ x, Mem x P ∧ RowAt G x y :=
  Long.mem_select limit rows ((Term.param P).simple.bex
    (Bounded.rowAt (.param G) .last (Term.coord 0).lift))

theorem simple_queryImage {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})}
    {p : Γ → Obj height} (hp : Simple v p) : Simple v (fun w => queryImage G (p w)) :=
  Long.simple_select limit (P := fun w y => ∃ x, Mem x (p w) ∧ RowAt G x y)
    (Term.param rows).simple (hp.lift.bex (.rowAt (.param G) .last Term.last.lift))

theorem image_positive (g : InjectionTable D rows G) (s : Included P D) :
    positive (Image A rows D G) (queryImage G P) ↔ positive A P := by
  constructor
  · intro p x m
    obtain ⟨y, my, a⟩ := g.1 x (s _ m)
    obtain ⟨_, z, mz, b, az⟩ := p y (mem_queryImage.mpr ⟨my, x, m, a⟩)
    exact (g.2 z mz x (s _ m) y my y my b a).mpr rfl ▸ az
  · intro p y m
    obtain ⟨my, x, mx, a⟩ := mem_queryImage.mp m
    exact ⟨my, x, s _ mx, a, p _ mx⟩

theorem Matrix.universal_tests (f : Matrix F) :
    ∃ A, Native1 Mem A ∧ ∀ P, negative F P ↔ positive A (productObj P rows) := by
  obtain ⟨R, r, e⟩ := f.entries.rejection limit
  obtain ⟨N, n⟩ := presentation limit.{u} cof_below.1.le
  let Q := fun z k => ∃ y, N k y ∧ R z y
  have q : Native2 Mem Q :=
    ((n.native.apply (Term.coord 1).lift .last).conj (r.apply (Term.coord 0).lift .last)).ex
  refine ⟨_, q.pack_pairs, ?_⟩
  intro P
  constructor
  · intro p x m
    obtain ⟨z, k, rfl, mz, mk⟩ := productObj_iff.mp m
    have c : Cut (projectum height) k := by rw [projectum_eq]; exact mk
    obtain ⟨y, g, _⟩ := n.total k c
    exact ⟨z, k, rfl, y, g, Classical.byContradiction fun no => p z mz ((e z).mpr ⟨y,no⟩)⟩
  · intro p z m a
    obtain ⟨y, no⟩ := (e z).mp a
    obtain ⟨k, g⟩ := n.list.onto y
    have c : Mem k rows := (show Cut alpha k from projectum_eq ▸ n.list.domain _ _ g)
    obtain ⟨_, _, eq, y', g', yes⟩ := p _ (productObj_iff.mpr ⟨z, k, rfl, m, c⟩)
    obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp eq
    exact no (n.list.single _ _ _ g' g ▸ yes)

/-- Every valid question for a matrix can be translated by a single
bounded operation into a positive test for an enumerable subset of α.
This asserts only the direction from questions to supports. -/
theorem Matrix.to_supports (f : Matrix F) :
    ∃ A : Obj height.{u} → Prop, Native1 Mem A ∧ (∀ x, A x → Cut alpha x) ∧
      ∃ K : Obj height → Obj height,
        (∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj height)} {p : Γ → Obj height},
          Simple v p → Simple v (fun w => K (p w))) ∧
        ∀ P, Success F P ↔ Valid P ∧ positive A (K P) := by
  obtain ⟨A, n, t⟩ := f.universal_tests
  let D := productObj (block rows) rows.{u}
  obtain ⟨G, g⟩ := injection D
  refine ⟨_, image_native n rows D G, fun _ m => m.1, fun P => queryImage G (productObj P rows),
    fun hp => simple_queryImage (Long.simple_product hp (Term.param rows).simple), ?_⟩
  intro P
  apply and_congr_right
  rintro ⟨U,c,s⟩
  refine (t P).trans (image_positive g ?_).symm
  intro x m
  obtain ⟨z,k,rfl,mz,mk⟩ := productObj_iff.mp m
  obtain ⟨a,b,rfl,l,v⟩ := productObj_iff.mp (s _ mz)
  exact productObj_iff.mpr ⟨_, _, rfl, productObj_iff.mpr ⟨_, _, rfl, c.of_mem l, v⟩, mk⟩

theorem Matrix.offers_supports (f : Matrix F) :
    ∃ A, Native1 Mem A ∧ (∀ x, A x → Cut alpha x) ∧ Offers (Success F) (positive A) := by
  obtain ⟨A,n,d,K,k,t⟩ := f.to_supports
  have c := @Term.coord (Obj height.{u}) 2
  have p := (bounded_valid (c 0).simple).conj ((c 1).simple.eq (k (c 0).simple))
  refine ⟨A, n, d, fun P U => Valid P ∧ U = K P, (SigmaOne.matrix p).strict, fun P => ?_⟩
  rw [t]
  exact ⟨fun ⟨v,l⟩ => ⟨_, ⟨v, rfl⟩, l⟩, fun ⟨_, ⟨v, eq⟩, l⟩ => ⟨v, eq ▸ l⟩⟩

theorem realizes_empty_iff : Realizes F (fun _ => False) ↔ StrictPredicate Mem (Success F) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let z := zeroObj limit.{u}
  have e (P : Obj height.{u}) : positive (fun _ => False) P ↔ P = z := by
    refine ⟨fun p => obj_ext fun x => ⟨fun m => (p x m).elim,
      fun m => (mem_not_zero limit x m).elim⟩, ?_⟩
    rintro rfl x m
    exact mem_not_zero limit x m
  constructor
  · intro p
    obtain ⟨R,r,t⟩ := p.2.1
    refine (r.apply (.coord 0) (.param z)).congr ?_
    intro w
    rw [t]
    exact ⟨fun a => ⟨_, a, (e _).mpr rfl⟩, fun ⟨U,a,b⟩ => (e U).mp b ▸ a⟩
  · intro f
    have n : Native1 Mem (fun _ : Obj height.{u} => False) :=
      (SigmaOne.matrix (Bounded.mem (Term.coord 0) (.param z))).congr
        (fun w => iff_false_intro (mem_not_zero limit (w 0)))
    refine ⟨n, ⟨fun P _ => Success F P, f.apply (.coord 0), fun P => ?_⟩,
      fun P _ => P = z, (SigmaOne.matrix (.eq (.coord 0) (.param z))).strict, fun P => ?_⟩
    · exact ⟨fun a => ⟨_, a, (e _).mpr rfl⟩, fun ⟨_,a,_⟩ => a⟩
    · exact (e P).trans ⟨fun a => ⟨_, a, success_empty⟩, fun ⟨_,a,_⟩ => a⟩

end
end OrdinalRecursion.Splitting.Friedman
