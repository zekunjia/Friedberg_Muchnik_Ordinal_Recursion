module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanDecoder
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanMatrix

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {T G U P j H x z : Obj height.{u}} {A : Obj height.{u} → Prop}
    {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {p q : Γ → Obj height}

noncomputable def initialPart (T G H : Obj height.{u}) :=
  Long.select limit T (fun x => ∃ i, Mem i H ∧ RowAt G x i)

theorem mem_initialPart : Mem x (initialPart T G H) ↔ Mem x T ∧ ∃ i, Mem i H ∧ RowAt G x i :=
  Long.mem_select limit T ((Term.param H).simple.bex
    (.rowAt (.param G) (Term.coord 0).lift .last))

theorem simple_initialPart (hp : Simple v p) : Simple v (fun w => initialPart T G (p w)) :=
  Long.simple_select limit (P := fun w x => ∃ i, Mem i (p w) ∧ RowAt G x i) (Term.param T).simple
    (hp.lift.bex (Bounded.rowAt (.param G) Term.last.lift .last))

theorem initialPart_injection (g : InjectionTable T rows G) (c : Cut alpha H) :
    InjectionTable (initialPart T G H) H G := by
  refine ⟨fun _ m => (mem_initialPart.mp m).2, fun x mx y my j mj k mk =>
    g.2 x (mem_initialPart.mp mx).1 y (mem_initialPart.mp my).1 j (c.of_mem mj)
      k (c.of_mem mk)⟩

def Occurs (T G z x : Obj height.{u}) :=
  ∃ j, Mem j rows ∧ ∃ t, Mem t time ∧ z = Eval.pair j t ∧
    (∃ U, Mem U T ∧ RowAt G U j ∧ Mem x U) ∧
      ∃ H, Mem H rows ∧ Graph omegaOne alephL t H ∧ Mem x (initialPart T G H)

theorem bounded_occurs (hp : Term v p) (hq : Term v q) :
    Bounded Mem v (fun w => Occurs T G (p w) (q w)) := by
  have j := (Term.last (v := v)).lift
  have t := Term.last (v := Bind v)
  have e := hp.lift.lift.simple.eq (j.simple_pair t)
  have r := (Term.param T).simple.bex ((Bounded.rowAt (.param G) .last j.lift).conj
    (.mem hq.lift.lift.lift .last))
  have s := (Term.param rows).simple.bex (((enumeration limit proper).bounded t.lift .last).conj
    ((simple_initialPart (T := T) (G := G) Term.last.simple).mem_term hq.lift.lift.lift))
  exact (Term.param rows).simple.bex ((Term.param time).simple.bex (e.conj (r.conj s)))

def Factor (T G : Obj height.{u}) (A : Obj height → Prop) (z : Obj height.{u}) :=
  ∃ x, Mem x T ∧ Occurs T G z x ∧ ¬ A x

noncomputable def forbiddenPart (T G D L : Obj height.{u}) : Obj height :=
  Long.select limit D (Factor T G (fun x => Mem x L))

theorem bounded_forbidden (hp : Term v p) (hq : Term v q) :
    Bounded Mem v (fun w => Factor T G (fun x => Mem x (q w)) (p w)) :=
  (Term.param T).simple.bex ((bounded_occurs hp.lift .last).conj (Bounded.mem .last hq.lift).neg)

theorem simple_forbidden (hp : Simple v p) (hq : Term v q) :
    Simple v (fun w => forbiddenPart T G (p w) (q w)) :=
  Long.simple_select limit (P := fun w => Factor T G (fun x => Mem x (q w))) hp
    (bounded_forbidden .last hq.lift)

theorem occurs_bounded {b : Obj height.{u}} (m : Mem z (productObj U b))
    (h : Graph omegaOne alephL b H) (o : Occurs T G z x) : Mem x (initialPart T G H) := by
  obtain ⟨j, t, rfl, _, mt⟩ := productObj_iff.mp m
  obtain ⟨j', _, t', _, r, _, H', _, e, g⟩ := o
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp r
  obtain ⟨i, _, ei, eh⟩ := h
  obtain ⟨k, _, ek, eu⟩ := e
  have a : k < i := by
    rw [← toZFSet_mem_toZFSet_iff, ek, ei]
    exact mt
  obtain ⟨mx, y, my, row⟩ := mem_initialPart.mp g
  refine mem_initialPart.mpr ⟨mx, y, ?_, row⟩
  rw [Mem, ← eh]
  rw [Mem, ← eu] at my
  exact toZFSet_subset_toZFSet_iff.mpr (alephL_mono a).le my

theorem forbidden_exact {b L : Obj height.{u}} (h : Graph omegaOne alephL b H)
    (t : Exact A (initialPart T G H) L) :
    Exact (Factor T G A) (productObj U b) (forbiddenPart T G (productObj U b) L) := by
  intro z
  have q := @Term.coord (Obj height.{u}) 1 0
  rw [forbiddenPart, Long.mem_select limit _ (bounded_forbidden q (.param L))]
  apply and_congr_right
  intro m
  constructor
  · rintro ⟨x, mx, o, no⟩
    exact ⟨x, mx, o, fun a => no ((t x).mpr ⟨occurs_bounded m h o, a⟩)⟩
  · rintro ⟨x, mx, o, no⟩
    exact ⟨x, mx, o, fun a => no ((t x).mp a).2⟩

theorem factor_matrix (g : InjectionTable T rows G) (n : Native1 Mem A) :
    Matrix (Factor T G A) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have na : Native2 Mem (fun _ x => A x) := n.apply (.coord 1)
  obtain ⟨V, v, spec⟩ := na.strict_trace_test limit cof_below true
  let a := zeroObj limit.{u}
  have trace (b H) (h : Graph omegaOne alephL b H) :
      (∃! L, V a (initialPart T G H) L) ∧
        ∀ L, V a (initialPart T G H) L ↔ Exact A (initialPart T G H) L := by
    obtain ⟨i, hi, _, e⟩ := h
    have c : Cut alpha H := mem_toZFSet_iff.mpr ⟨_, alephL_lt.mpr hi, e⟩
    obtain ⟨j, hj, rfl⟩ := (cut_iff limit proper.le H).mp c
    exact spec (hj.trans_eq projectum_eq.symm) (initialPart_injection g c) a
  have entry (b : Obj height.{u}) (c : Cut omegaOne b) : ∃ H, Graph omegaOne alephL b H := by
    obtain ⟨i, hi, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).mp c
    exact ⟨segment hi, i, hi, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨_, _, ⟨j, mj, t, mt, e, _⟩, _⟩
    exact productObj_iff.mpr ⟨_, _, e, mj, mt⟩
  · intro U b d c
    obtain ⟨H, h⟩ := entry b c
    obtain ⟨L, t, _⟩ := (trace b H h).1
    exact ⟨_, d, c, forbidden_exact h ((trace b H h).2 L |>.mp t)⟩
  · intro Δ w u b r hu hb hr
    have H := (Term.last (v := w)).lift.lift
    have E := (Term.last (v := Bind w)).lift
    have gph := (enumeration limit proper).bounded hb.lift.lift.lift H
    have eq := E.simple.eq (simple_initialPart (T := T) (G := G) H.simple)
    have test := v (.param a) E .last
    have prod := Long.simple_product hu.lift.lift.lift.simple hb.lift.lift.lift.simple
    have out := hr.lift.lift.lift.simple.eq (simple_forbidden (T := T) (G := G) prod .last)
    have row := (SigmaOne.matrix (gph.conj eq)).strict.conj
      (test.conj (SigmaOne.matrix out).strict)
    apply ((SigmaOne.matrix (Bounded.cut limit proper.le hu)).strict.conj
      ((SigmaOne.matrix (Bounded.cut limit (one_lt_alpha.trans proper).le hb)).strict.conj
        row.ex.ex.ex)).congr
    intro z
    constructor
    · rintro ⟨d, c, H, W, L, ⟨h, wEq⟩, t, e⟩
      change W = initialPart T G H at wEq
      change r z = forbiddenPart T G (productObj (u z) (b z)) L at e
      subst W
      refine ⟨d, c, ?_⟩
      rw [e]
      exact forbidden_exact h (((trace _ H h).2 L).mp t)
    · rintro ⟨d, c, t⟩
      obtain ⟨H, h⟩ := entry _ c
      obtain ⟨L, l, _⟩ := (trace _ H h).1
      exact ⟨d, c, H, _, L, ⟨h, rfl⟩, l, t.unique (forbidden_exact h (((trace _ H h).2 L).mp l))⟩

noncomputable def translate (T G P : Obj height.{u}) :=
  Long.select limit T (fun x => ∃ z, Mem z P ∧ Occurs T G z x)

theorem mem_translate : Mem x (translate T G P) ↔ Mem x T ∧ ∃ z, Mem z P ∧ Occurs T G z x :=
  Long.mem_select limit T ((Term.param P).simple.bex
    (bounded_occurs .last (Term.coord 0).lift))

theorem simple_translate (hp : Simple v p) : Simple v (fun w => translate T G (p w)) :=
  Long.simple_select limit (P := fun w x => ∃ z, Mem z (p w) ∧ Occurs T G z x)
    (Term.param T).simple (hp.lift.bex (bounded_occurs .last Term.last.lift))

theorem factor_success :
    Success (Factor T G A) P ↔ Valid P ∧ positive A (translate T G P) := by
  apply and_congr_right
  intro _
  constructor
  · intro p x m
    obtain ⟨mx, z, mz, q⟩ := mem_translate.mp m
    exact Classical.byContradiction fun no => p z mz ⟨x, mx, q, no⟩
  · rintro p z m ⟨x, mx, q, no⟩
    exact no (p x (mem_translate.mpr ⟨mx, z, m, q⟩))

theorem factor_offers (T G : Obj height.{u}) (A : Obj height → Prop) :
    Offers (Success (Factor T G A)) (positive A) := by
  have c := @Term.coord (Obj height.{u}) 2
  have t := (c 1).simple.eq (simple_translate (T := T) (G := G) (c 0).simple)
  refine ⟨fun P X => Valid P ∧ X = translate T G P,
    (SigmaOne.matrix ((bounded_valid (c 0).simple).conj t)).strict, fun P => ?_⟩
  rw [factor_success]
  exact ⟨fun ⟨m, p⟩ => ⟨_, ⟨m, rfl⟩, p⟩, fun ⟨_, ⟨m, e⟩, p⟩ => ⟨m, e ▸ p⟩⟩

noncomputable def wholeRow (j : Obj height.{u}) : Obj height := tagSupport j time

theorem valid_row (c : Cut alpha j) : Valid (wholeRow j) := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit proper.le _).mp c
  have d := (alpha_limit.succ_lt hi).trans proper
  refine ⟨point limit d, (cut_point limit d).mpr (alpha_limit.succ_lt hi), ?_⟩
  intro z mz
  obtain ⟨t, mt, rfl⟩ := mem_tagSupport.mp mz
  exact productObj_iff.mpr ⟨_, _, rfl, (point_mem limit _ _).mpr (lt_succ _), mt⟩

theorem row_translate (tr : T.val.IsTransitive) (g : InjectionTable T rows G)
    (m : Mem U T) (c : Mem j rows) (r : RowAt G U j) :
    translate T G (wholeRow j) = U := by
  apply obj_ext
  intro x
  constructor
  · intro h
    obtain ⟨_, z, mz, a, ma, t, _, e, ⟨W, mw, w, mx⟩, _⟩ := mem_translate.mp h
    obtain ⟨s, _, f⟩ := mem_tagSupport.mp mz
    obtain rfl := (Eval.pair_eq.mp (e.symm.trans f)).1
    exact ((g.2 W mw U m a ma a ma w r).mpr rfl) ▸ mx
  · intro mx
    have mt : Mem x T := tr.mem_trans mx m
    obtain ⟨y, my, gy⟩ := g.1 x mt
    obtain ⟨k, hk, rfl⟩ := (cut_iff limit proper.le y).mp my
    obtain ⟨i, hi, d⟩ := cofinal hk
    let t := point limit (hi.trans (one_lt_alpha.trans proper))
    have e : Mem t time := (point_mem limit _ _).mpr hi
    exact mem_translate.mpr ⟨mt, Eval.pair j t, mem_tagSupport.mpr ⟨t, e, rfl⟩,
      j, c, t, e, rfl, ⟨U, m, r, mx⟩, segment hi,
      (cut_point limit _).mpr (alephL_lt.mpr hi), ⟨i, hi, rfl, rfl⟩,
      mem_initialPart.mpr ⟨mt, _, (point_mem limit _ _).mpr d, gy⟩⟩

theorem row_iff (tr : T.val.IsTransitive) (g : InjectionTable T rows G)
    (m : Mem U T) (c : Mem j rows) (r : RowAt G U j) :
    Success (Factor T G A) (wholeRow j) ↔ positive A U := by
  rw [factor_success, row_translate tr g m c r, and_iff_right (valid_row c)]

end
end OrdinalRecursion.Splitting.Friedman
