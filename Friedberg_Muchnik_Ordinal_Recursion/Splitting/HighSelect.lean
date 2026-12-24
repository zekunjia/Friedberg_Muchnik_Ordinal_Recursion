module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.InitialGraph
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Cover
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Certified

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval High Tame

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {j : Obj β → Obj β}
  {R : Obj β → Obj β → Prop} {G : Obj β → Obj β → Obj β → Prop}
  {x z L s t : Obj β}

namespace HighSelect

def Rows (j : Obj β → Obj β) (R : Obj β → Obj β → Prop) (x : Obj β) :=
  Requests (fun i z => j z = i ∧ R x z)

def Complete (j : Obj β → Obj β) (z L : Obj β) :=
  ∀ y, Mem (j y) (j z) → RowAt L (j y) y

def First (j : Obj β → Obj β) (G : Obj β → Obj β → Obj β → Prop) (x z t : Obj β) :=
  (∃ L, G x t L ∧ Complete j z L) ∧ ¬ ∃ s L, Mem s t ∧ G x s L ∧ Complete j z L

def Pass (j : Obj β → Obj β) (R : Obj β → Obj β → Prop)
    (G : Obj β → Obj β → Obj β → Prop) (x z t : Obj β) :=
  ¬ R x z ∧ First j G x z t

theorem native_rows (n : Native2 Mem (fun x y => j x = y)) (r : Native2 Mem R) :
    Native2 Mem (Rows j R) := by
  have i := (Term.last (v := coords (α := Obj β) 2)).lift
  have c (k : Fin 2) := (@Term.coord (Obj β) 2 k).lift.lift
  have e := (c 1).simple.eq (simple_pair i.simple Term.last.simple)
  exact ((SigmaOne.matrix e).conj ((n.apply .last i).conj (r.apply (c 0) .last))).ex.ex

theorem prior (g : Approximates (Rows j R) G) (c : First j G x z t)
    (y : Obj β) (p : Mem (j y) (j z)) : R x y := by
  obtain ⟨L, f, a⟩ := c.1
  obtain ⟨i, u, e, _, q⟩ := (g.exact_union x (pair (j y) y)).mpr ⟨_, _, f, a y p⟩
  obtain ⟨rfl, rfl⟩ := pair_eq.mp e
  exact q

theorem unique (g : Approximates (Rows j R) G) (inj : Function.Injective j)
    (c : ∀ z, Cut (projectum β) (j z)) {y : Obj β}
    (p : Pass j R G x z s) (q : Pass j R G x y t) : z = y ∧ s = t := by
  have eq : z = y := by
    rcases Tame.compare (c z) (c y) with b | b | b
    · exact (p.1 (prior g q.2 z b)).elim
    · exact inj b
    · exact (q.1 (prior g p.2 y b)).elim
  subst y
  obtain ⟨L, a, u⟩ := p.2.1
  obtain ⟨B, b, v⟩ := q.2.1
  refine ⟨rfl, ?_⟩
  rcases Tame.compare (g.domain _ _ _ a) (g.domain _ _ _ b) with m | m | m
  · exact (q.2.2 ⟨s, L, m, a, u⟩).elim
  · exact m
  · exact (p.2.2 ⟨t, B, m, b, v⟩).elim

include h in
theorem exists_pass (pc : projectum β ≤ sigmaOneCof β) (g : Approximates (Rows j R) G)
    (inj : Function.Injective j) (c : ∀ z, Cut (projectum β) (j z))
    (a : ∃ z, ¬ R x z) : ∃ z t, Pass j R G x z t := by
  let S := {z | ¬ R x z}
  obtain ⟨z, p, least⟩ := (InvImage.wf (fun z => (j z).val) ZFSet.mem_wf).has_min S a
  let E := fun i y => j y = i ∧ R x y
  have d : Stages (Requests E) (G x) :=
    ⟨g.native.apply (.param x) (.coord 0) (.coord 1), g.domain x, g.total x, g.increasing x,
      g.exact_union x⟩
  obtain ⟨s, L, u, v⟩ := prefix_complete h pc d
    (fun _ _ _ b a => inj (b.1.trans a.1.symm)) (c z)
  have e : Complete j z L := fun y m => v _ _ m ⟨rfl, by_contra fun no => least y no m⟩
  obtain ⟨t, b, min⟩ := (InvImage.wf (fun i : Obj β => i.val) ZFSet.mem_wf).has_min
    {i | ∃ L, G x i L ∧ Complete j z L} ⟨s, L, u, e⟩
  exact ⟨z, t, p, b, fun ⟨s, B, m, f, a⟩ => min s ⟨B, f, a⟩ m⟩

open Decision

theorem transfer (g : Approximates (Rows j R) G) (a : G x t L) (e : Complete j z L)
    (B : Obj β) : Included (cut (j z) L) B ↔ Complete j z B := by
  constructor
  · exact fun p y m => p _ (cut_row.mpr ⟨m, e _ m⟩)
  · intro u q m
    obtain ⟨i, mi, y, r, rfl⟩ := mem_cut.mp m
    obtain ⟨k, v, f, w, _⟩ := (g.exact_union x (pair i y)).mpr ⟨t, L, a, r⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp f
    subst i
    exact u y mi

theorem not_first (g : Approximates (Rows j R) G) :
    ¬ First j G x z t ↔ ¬ Cut (sigmaOneCof β) t ∨
      ∃ L, G x t L ∧ (¬ Complete j z L ∨
        ∃ s B, Mem s t ∧ G x s B ∧ Included (cut (j z) L) B) := by
  constructor
  · intro n
    by_cases c : Cut (sigmaOneCof β) t
    · obtain ⟨L, a, _⟩ := g.total _ t c
      refine .inr ⟨L, a, or_iff_not_imp_left.mpr fun k => ?_⟩
      have e := not_not.mp k
      obtain ⟨s, B, m, f, p⟩ := Classical.byContradiction fun no => n ⟨⟨L, a, e⟩, no⟩
      exact ⟨s, B, m, f, (transfer g a e B).mpr p⟩
    · exact .inl c
  · rintro bad ⟨⟨L, a, e⟩, no⟩
    obtain ⟨B, b, f⟩ := bad.resolve_left (not_not.mpr (g.domain _ _ _ a))
    obtain rfl := (g.total _ _ (g.domain _ _ _ a)).unique a b
    obtain ⟨s, U, m, u, k⟩ := f.resolve_left (not_not.mpr e)
    exact no ⟨s, U, m, u, (transfer g a e U).mp k⟩

include h in
theorem incomplete_native (n : Native2 Mem (fun x y => j x = y)) :
    Native2 Mem (fun z L => ¬ Complete j z L) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let v := coords (α := Obj β) 2
  have c (k : Fin 2) := (@Term.coord (Obj β) 2 k).lift.lift.lift
  have y := (Term.last (v := v)).lift.lift
  have i := (Term.last (v := Bind v)).lift
  have a := Term.last (v := Bind (Bind v))
  have b := (Bounded.mem i a).conj (Bounded.rowAt (c 1) i y).neg
  apply ((n.apply y i).conj ((n.apply (c 0) a).conj (.matrix b))).ex.ex.ex.congr
  intro w
  dsimp only
  constructor
  · rintro ⟨x, _, _, rfl, rfl, m, no⟩ e
    exact no (e x m)
  · intro no
    obtain ⟨x, f⟩ := not_forall.mp no
    exact ⟨x, j x, j (w 0), rfl, rfl, not_imp.mp f⟩

include h in
theorem first_rejection (n : Native2 Mem (fun x y => j x = y))
    (g : Approximates (Rows j R) G) :
    Native3 Mem (fun x z t => ¬ First j G x z t) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let v := coords (α := Obj β) 3
  have c := @Term.coord (Obj β) 3
  have L := Term.last (v := v)
  have i := (Term.last (v := Bind v)).lift.lift
  have s := (Term.last (v := Bind (Bind v))).lift
  have B := Term.last (v := Bind (Bind (Bind v)))
  have sub := bounded_included (simple_cut i.simple L.lift.lift.lift.simple) B.simple
  have prev := (SigmaOne.matrix (Bounded.mem s (c 2).lift.lift.lift.lift)).conj
    ((g.native.apply (c 0).lift.lift.lift.lift s B).conj (.matrix sub))
  have prior := ((n.apply (c 1).lift.lift.lift.lift i).conj prev).ex.ex.ex
  have a := ((incomplete_native h n).apply (c 1).lift L).disj prior
  have b := ((g.native.apply (c 0).lift (c 2).lift L).conj a).ex
  apply ((SigmaOne.matrix (Bounded.cut h (sigmaOneCof_le h) (c 2)).neg).disj b).congr
  intro w
  dsimp only
  rw [not_first g]
  apply or_congr_right
  apply exists_congr
  intro Y
  apply and_congr_right
  intro _
  apply or_congr_right
  exact ⟨fun ⟨_, s, B, rfl, t⟩ => ⟨s, B, t⟩, fun ⟨s, B, t⟩ => ⟨_, s, B, rfl, t⟩⟩

end HighSelect

open HighSelect

/-- When β∗ ≤ cf_Σ₁(β), a strict Σ₂ relation has unique certificates
with Σ₁ rejection. Their first coordinates select witnesses. -/
theorem high_select (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    {T : Obj β → Obj β → Prop} (t : StrictGraph Mem T) :
    ∃ W : Obj β → Obj β → Prop, Native2 Mem (fun x w => ¬ W x w) ∧
      (∀ x w, W x w → T x (fst w)) ∧ (∀ x, (∃ y, T x y) → ∃! w, W x w) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨Q, nQ, q⟩ := t.rejection h
  let R := fun x z => Q x (fst z) (snd z)
  have nR : Native2 Mem R := nQ.on_simple (Term.coord 0).simple
    (simple_fst (Term.coord 1).simple) (simple_snd (Term.coord 1).simple)
  obtain ⟨j, n, inj, c⟩ := projectum_embedding h
  obtain ⟨G, g⟩ := native_stages h (native_rows n nR)
  let w := fun z t : Obj β => pair (fst z) (pair z t)
  let W := fun x y => y = w (fst (snd y)) (snd (snd y)) ∧ Pass j R G x (fst (snd y)) (snd (snd y))
  refine ⟨W, ?_, ?_, ?_⟩
  · have x := (@Term.coord (Obj β) 2 0).simple
    have y := (@Term.coord (Obj β) 2 1).simple
    have z := simple_fst (simple_snd y)
    have u := simple_snd (simple_snd y)
    have b := y.eq (simple_pair (simple_fst z) (simple_pair z u))
    have f := (first_rejection h n g).on_simple x z u
    apply ((SigmaOne.matrix b.neg).disj ((nR.on_simple x z).disj f)).congr
    intro v
    simp only [W, w, Pass, not_and_or, not_not]
  · rintro x y ⟨e, u, _⟩
    have f : fst y = fst (fst (snd y)) := (congrArg fst e).trans (fst_pair _ _)
    rw [f]
    exact (q x _).mpr ⟨_, u⟩
  · rintro x ⟨y, a⟩
    obtain ⟨v, b⟩ := (q x y).mp a
    have r : ¬ R x (pair y v) := by simpa only [R, fst_pair, snd_pair] using b
    obtain ⟨z, u, p⟩ := exists_pass h pc g inj c ⟨_, r⟩
    refine ⟨w z u, ?_, ?_⟩
    · simpa only [W, w, fst_pair, snd_pair, true_and] using p
    · rintro k ⟨e, m⟩
      obtain ⟨a, b⟩ := HighSelect.unique g inj c m p
      exact e.trans (congrArg₂ w a b)

end OrdinalRecursion.Splitting
