module

public import Friedberg_Muchnik_Ordinal_Recursion.HighGuess

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order ZFSet Pairing

universe u
variable {β δ : Ordinal.{u}} {E : Obj β → Obj β → Prop}

noncomputable def pool (h : IsSuccLimit β) (pp : projectum β < β) : Obj β :=
  ⟨S (projectum β), by rw [← C_eq_S (projectum_limit h)]; exact (C_mem_S h).2 pp⟩

theorem small_bound (h : IsSuccLimit β) (hd : d β = projectum β)
    (lt : δ < projectum β) (l : IsSuccLimit δ) (n : Native2 Mem E)
    (s : Functional E) :
    ∃ α < projectum β, ∀ x y, x.val ∈ S δ → Cut (projectum β) y → E x y → Cut α y := by
  have db := lt.trans_le (projectum_le h)
  let μ := internalCardinality β δ
  have mc : MCardinal β μ := internalCardinality_mCardinal h db
  have om := omega_le_internalCardinality h db (omega0_le_of_isSuccLimit l)
  have cl : ClosedPairs μ := fun _ _ => code_lt_cardinal h mc om
  let codes := pairingCodes h (mc.isSuccLimit h om) mc.1.le cl
  obtain ⟨f, m, inj⟩ := internalCardinality_spec h db
  have u : StageListing.Unary (fun x y : Obj β => x = y) :=
    ⟨.matrix (.eq (.coord 0) (.coord 1)), fun _ _ _ a b => a.symm.trans b⟩
  obtain ⟨A, a⟩ := StageListing.hull h l codes m.native inj u
  let T := fun i y => ∃ x, A i x ∧ E x y
  have v := @Term.coord (Obj β) 2
  have nt : Native2 Mem T :=
    ((a.native.apply (v 0).lift .last).conj (n.apply .last (v 1).lift)).ex
  have st : Functional T := by
    rintro i y z ⟨x, hx, e⟩ ⟨r, hr, g⟩
    obtain rfl := a.single i x r hx hr
    exact s x y z e g
  obtain ⟨α, ha, b⟩ := regular_partial_bound h hd ((internalCardinality_le h db).trans_lt lt)
    nt (fun _ _ _ _ _ _ => st _ _ _)
  refine ⟨α, ha, fun x y hx hy e => ?_⟩
  obtain ⟨i, k⟩ := a.contains x hx
  exact b i y (a.domain i x k) hy ⟨x, k, e⟩

theorem mem_small (h : IsSuccLimit β) (hc : c β < projectum β)
    (pp : projectum β < β) (lt : δ < projectum β) (X : Obj β)
    (sub : ∀ x, Mem x X → Cut δ x) : X.val ∈ S (projectum β) := by
  have cl : ClosedPairs (projectum β) := fun _ _ => code_lt_projectum h
  obtain ⟨η, lt', l, d⟩ := cl.above ((omega0_le_of_isSuccLimit (c_limit h)).trans_lt hc) lt
  apply reflect_subset_of_le_projectum h (uniformization h) (projectum_mCardinal h pp)
    le_rfl l lt' X.property
  intro x hx
  obtain ⟨i, hi, eq⟩ := mem_toZFSet_iff.mp (sub (objOfMem (y := X) hx) hx)
  change i.toZFSet = x at eq
  rw [← eq]
  exact (toZFSet_mem_S l).mpr (hi.trans d)

theorem ranks (h : IsSuccLimit β) (pp : projectum β < β) :
    ∃ R : Obj β, InjectionTable (pool h pp) (point h pp) R := by
  let p := projectum β
  let D := point h pp
  let L := pool h pp
  have l := projectum_limit h
  have cl : ClosedPairs p := fun _ _ => code_lt_projectum h
  let codes := pairingCodes l l le_rfl cl
  have u : StageListing.Unary (fun x y : Obj p => x = y) :=
    ⟨.matrix (.eq (.coord 0) (.coord 1)), fun _ _ _ a b => a.symm.trans b⟩
  obtain ⟨E, e⟩ := StageListing.hull l l codes (NativeMap.identity l le_rfl)
    (fun _ _ _ _ eq => eq) u
  let least := fun (x i : Obj β) => Raised E i x ∧ ∀ j, Mem j i → ¬ Raised E j x
  let pred := fun r : Obj β => ∃ x, Mem x L ∧ ∃ i, Mem i D ∧ r = Eval.pair x i ∧ least x i
  have b : Bounded Mem (coords 1) (fun w => pred (w 0)) := by
    have r := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    have i := Term.last (v := Bind (coords (α := Obj β) 1))
    have eq := r.lift.lift.simple.eq (Eval.simple_pair x.lift.simple i.simple)
    have e₁ := e.native.bounded_raised h l pp i x.lift
    have e₂ := e.native.bounded_raised h l pp .last x.lift.lift
    exact (Term.param L).simple.bex ((Term.param D).simple.bex
      (eq.conj (e₁.conj (.ball i e₂.neg))))
  obtain ⟨R, g⟩ := Bounded.separate (p := pred) b (productObj L D)
  have row (x i : Obj β) (hx : Mem x L) (hi : Mem i D) :
      RowAt R x i ↔ least x i := by
    have eq : orderedObj x i = Eval.pair x i := Subtype.ext (orderedObj_val x i)
    rw [RowAt, eq, g]
    constructor
    · rintro ⟨_, a, _, k, _, q, t⟩
      obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp q
      exact t
    · exact fun r => ⟨productObj_iff.mpr ⟨x, i, rfl, hx, hi⟩, x, hx, i, hi, rfl, r⟩
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    let F := {i : Ordinal.{u} | ∃ hi : i < p, Raised E (point h (hi.trans pp)) x}
    have ne : F.Nonempty := by
      let y : Obj p := ⟨x.val, hx⟩
      obtain ⟨i, t⟩ := e.contains y hx
      obtain ⟨k, hk, rfl⟩ := (cut_iff l le_rfl i).1 (e.domain i y t)
      exact ⟨k, hk, point l hk, y, rfl, rfl, t⟩
    obtain ⟨k, ⟨hk, q⟩, min⟩ := wellFounded_lt.has_min F ne
    let i := point h (hk.trans pp)
    have hi : Mem i D := (point_mem h _ _).2 hk
    refine ⟨i, hi, (row _ _ hx hi).2 ⟨q, ?_⟩⟩
    intro j hj r
    obtain ⟨s, hs, rfl⟩ := (cut_iff h (hk.trans pp).le _).mp hj
    exact min _ ⟨hs.trans hk, r⟩ hs
  · intro x hx y hy i hi j hj r t
    obtain ⟨k, hk, rfl⟩ := (cut_iff h pp.le _).mp hi
    obtain ⟨s, hs, rfl⟩ := (cut_iff h pp.le _).mp hj
    obtain ⟨a, b⟩ := (row _ _ hx hi).1 r
    obtain ⟨c, d⟩ := (row _ _ hy hj).1 t
    constructor
    · rintro rfl
      rw [point_eq]
      exact le_antisymm (le_of_not_gt fun lt => b _ ((point_mem h _ _).mpr lt) c)
        (le_of_not_gt fun lt => d _ ((point_mem h _ _).mpr lt) a)
    · intro eq
      obtain ⟨i, x', hi, hx, r⟩ := a
      obtain ⟨j, y', hj, hy, t⟩ := c
      have ij : i = j := Subtype.ext (hi.trans ((congrArg Subtype.val eq).trans hj.symm))
      subst j
      exact Subtype.ext (hx.symm.trans ((congrArg Subtype.val (e.single i x' y' r t)).trans hy))

end OrdinalRecursion.Regular

end
