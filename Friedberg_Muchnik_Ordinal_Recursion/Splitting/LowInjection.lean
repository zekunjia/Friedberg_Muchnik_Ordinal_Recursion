module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalEnumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PairChoice

@[expose] public section

namespace OrdinalRecursion.Splitting.LowCover

open Ordinal Order Eval Matched

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {P Q F m t : Obj β}

def Listed (P m : Obj β) : Prop :=
  ∃ E, Native2 Mem E ∧ (∀ r x y, E r x → E r y → x = y) ∧
    ∀ x, Mem x P → ∃ r, Mem r m ∧ E r x

theorem listed_of_injection (a : InjectionTable P m F) : Listed P m := by
  have x := @Term.coord (Obj β) 2 1
  have r := @Term.coord (Obj β) 2 0
  refine ⟨fun r x => Mem x P ∧ Mem r m ∧ RowAt F x r,
    .matrix ((Bounded.mem x (.param P)).conj
      ((Bounded.mem r (.param m)).conj (.rowAt (.param F) x r))), ?_, ?_⟩
  · rintro i x y ⟨b, c, g⟩ ⟨d, _, f⟩
    exact (a.2 x b y d i c i c g f).mpr rfl
  · intro x p
    obtain ⟨i, c, g⟩ := a.1 x p
    exact ⟨i, c, p, c, g⟩

theorem Listed.pull (a : Listed P m) (j : InjectionTable Q P F) : Listed Q m := by
  obtain ⟨E, n, single, cover⟩ := a
  have x := (@Term.coord (Obj β) 2 1).lift
  have r := (@Term.coord (Obj β) 2 0).lift
  refine ⟨fun r x => ∃ y, Mem x Q ∧ Mem y P ∧ RowAt F x y ∧ E r y,
    ((SigmaOne.matrix (Bounded.mem x (.param Q))).conj
     ((SigmaOne.matrix (Bounded.mem .last (.param P))).conj
       ((SigmaOne.matrix (.rowAt (.param F) x .last)).conj (n.apply r .last)))).ex, ?_, ?_⟩
  · rintro i x y ⟨a, b, c, g, e⟩ ⟨z, d, f, p, u⟩
    exact (j.2 x b y d a c z f g p).mpr (single i a z e u)
  · intro x p
    obtain ⟨y, c, g⟩ := j.1 x p
    obtain ⟨i, d, e⟩ := cover y c
    exact ⟨i, d, y, p, c, g, e⟩

include h in
theorem Listed.table (a : Listed P m) (sub : Included P t) (ct : Cut (projectum β) t)
    (cm : Cut (projectum β) m) (pp : projectum β < β) :
    ∃ I, Mem I (Regular.pool h pp) ∧ InjectionTable P m I := by
  obtain ⟨ν, v, rfl⟩ := (cut_iff h (projectum_le h) t).mp ct
  obtain ⟨μ, u, rfl⟩ := (cut_iff h (projectum_le h) m).mp cm
  let t := point h (v.trans pp)
  let m := point h (u.trans pp)
  obtain ⟨E, n, single, cover⟩ := a
  let R := fun x y => Mem y m ∧ E y x
  have nr : Native2 Mem R :=
    (SigmaOne.matrix (.mem (.coord 1) (.param m))).conj (n.apply (.coord 1) (.coord 0))
  obtain ⟨G, ng, sg, fn, all⟩ := nr.uniformize h
  let pred := fun z => ∃ x, Mem x P ∧ ∃ y, Mem y m ∧ z = pair x y ∧ Cut ν x ∧ Cut μ y ∧ G x y
  have b : Bounded Mem (coords 1) (fun w => pred (w 0)) := by
    have x := (Term.last (v := coords (α := Obj β) 1)).lift
    have y := Term.last (v := Bind (coords (α := Obj β) 1))
    exact (Term.param P).simple.bex ((Term.param m).simple.bex
      (((Term.coord 0).lift.lift.simple.eq (simple_pair x.simple y.simple)).conj
        ((high_ordinal_trace h).bounded_binary h v u ng x y)))
  obtain ⟨I, g⟩ := b.separate (p := pred) (productObj t m)
  have row (x y) (p : Mem x P) (q : Mem y m) : RowAt I x y ↔ G x y := by
    rw [RowAt, g]
    constructor
    · rintro ⟨_, a, _, z, _, e, _, _, k⟩
      obtain ⟨rfl, rfl⟩ := pair_eq.mp e
      exact k
    · exact fun k => ⟨productObj_iff.mpr ⟨x, y, rfl, sub x p, q⟩, x, p, y, q, rfl, sub x p, q, k⟩
  refine ⟨I, ?_, ?_, ?_⟩
  · apply projectum_relationBound h pp (max ν μ) (max_lt v u) I.val I.property
    intro z hz
    obtain ⟨x, y, e, hx, hy⟩ := productObj_iff.mp ((g _).mp
      (show Mem (objOfMem (y := I) hz) I from hz)).1
    have eq : z = ZFSet.pair x.val y.val := congrArg Subtype.val e
    rw [eq]
    exact ZFSet.pair_mem_prod.mpr
      ⟨toZFSet_subset_toZFSet_iff.mpr (le_max_left ν μ) hx,
        toZFSet_subset_toZFSet_iff.mpr (le_max_right ν μ) hy⟩
  · intro x p
    obtain ⟨y, e⟩ := all x (cover x p)
    exact ⟨y, (sg x y e).1, (row x y p (sg x y e).1).mpr e⟩
  · intro x p z q i c j d e f
    have r := (row x i p c).mp e
    have s := (row z j q d).mp f
    constructor
    · rintro rfl
      exact fn _ _ _ r s
    · rintro rfl
      exact single _ _ _ (sg _ _ r).2 (sg _ _ s).2

def Fails (P m : Obj β) : Prop :=
  (∃ I, InjectionTable (carrier h l) P I) ∨
    ∃ t Q F, Cut (projectum β) t ∧ Included Q t ∧ InjectionTable Q P F ∧
      ¬ ∃ I, Mem I (Regular.pool h (proper h l)) ∧ InjectionTable Q m I

theorem native_fails : Native2 Mem (Fails h l) := by
  let _ : Nonempty (Obj β) := ⟨carrier h l⟩
  have x := @Term.coord (Obj β) 2 0
  have m := @Term.coord (Obj β) 2 1
  have t := (Term.last (v := coords (α := Obj β) 2)).lift.lift
  have q := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
  have a := Bounded.injectionTable (.param (carrier h l)) x.lift .last
  have b := (Term.param (Regular.pool h (proper h l))).simple.bex
    (Bounded.injectionTable q.lift m.lift.lift.lift.lift .last)
  have c := (Bounded.cut h (projectum_le h) t).conj ((bounded_included q.simple t.simple).conj
    ((Bounded.injectionTable q x.lift.lift.lift .last).conj b.neg))
  exact (SigmaOne.matrix a).ex.disj (SigmaOne.matrix c).ex.ex.ex

theorem Listed.not_fails (a : Listed P m) (cm : Cut (projectum β) m) : ¬ Fails h l P m := by
  rintro (⟨I, i⟩ | ⟨t, Q, F, ct, sub, f, no⟩)
  · obtain ⟨μ, lt, rfl⟩ := (cut_iff h (projectum_le h) m).mp cm
    let k := point h (lt.trans_le (projectum_le h))
    obtain ⟨E, n, single, cover⟩ := a.pull i
    have b : Native2 Mem (fun i x => Mem i k ∧ E i x) :=
      (SigmaOne.matrix (.mem (.coord 0) (.param k))).conj n
    exact lt.not_ge (NativeTarget.projectum_bound h
      (NativeTarget.of_listing h (uniformization h) (projectum_le h)
        (lt.trans_le (projectum_le h)).le b (fun _ _ z => z.1)
        (fun _ _ _ u v => single _ _ _ u.2 v.2) cover))
  · exact no ((a.pull f).table h sub ct cm (proper h l))

theorem fails_iff (j : InjectionTable P (carrier h l) F) (cm : Cut (projectum β) m) :
    Fails h l P m ↔ ¬ ∃ I, InjectionTable P m I := by
  constructor
  · exact fun f ⟨_, e⟩ => (listed_of_injection e).not_fails h l cm f
  · intro no
    rcases injection_comparison h (proper h l) (proper h l) (projectum_limit h)
        (projectum_relationBound h (proper h l)) j with ⟨t, K, b, k⟩ | large
    · obtain ⟨Q, G, sub, p, q⟩ := image_rows k
      exact .inr ⟨t, Q, G, b, sub, q, fun ⟨_, _, g⟩ => no (p.compose g)⟩
    · exact .inl large

theorem Listed.injection (a : Listed P m) (j : InjectionTable P (carrier h l) F)
    (cm : Cut (projectum β) m) : ∃ I, InjectionTable P m I :=
  by_contra fun no => a.not_fails h l cm ((fails_iff h l j cm).mpr no)

end OrdinalRecursion.Splitting.LowCover
