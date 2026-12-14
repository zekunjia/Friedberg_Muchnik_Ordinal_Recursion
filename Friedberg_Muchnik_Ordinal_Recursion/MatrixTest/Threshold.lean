module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Carrier
public import Friedberg_Muchnik_Ordinal_Recursion.StrictHull.Generation

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet Hull

universe u

variable {β μ δ : Ordinal.{u}} {H : Set (Obj β)} {n : ℕ} {P : Obj β → Prop}

namespace MatrixTest

def Relativized (e : RudExpr (n + 3)) (a : Fin n → Obj β) (b x : Obj β) : Prop :=
  ∃ y, Mem y b ∧ ¬ ∃ z, Mem z b ∧ (e.evalObj (args z x y a)).val ≠ ∅

theorem relativized_bounded (h : IsSuccLimit β) (e : RudExpr (n + 3)) (a : Fin n → Obj β)
    (b : Obj β) : Bounded Mem (coords 1) (fun w => Relativized e a b (w 0)) := by
  let data := fun w : ((Fin 1 → Obj β) × Obj β) × Obj β => args w.2 (w.1.1 0) w.1.2 a
  have hs : ∀ i, Simple (Bind (Bind (coords 1))) (fun w => data w i) := by
    intro i
    refine Fin.cases Term.last.simple (fun j => ?_) i
    refine Fin.cases (Term.coord 0).lift.lift.simple (fun k => ?_) j
    refine Fin.cases Term.last.lift.simple (fun l => ?_) k
    exact (Term.param (a l)).simple
  have t : Bounded Mem (Bind (Bind (coords 1))) (fun w => (e.evalObj (data w)).val ≠ ∅) := by
    apply ((e.simple hs).eq (Term.param (ops h).empty).simple).neg.congr
    intro w
    exact not_congr ⟨fun t => congrArg Subtype.val t, fun t => Subtype.ext t⟩
  exact (Term.param b).simple.bex ((Term.param b).simple.bex t).neg

theorem strict_separation (h : IsSuccLimit β) (hd : Hull H) (s : OutsideClosed h H)
    (hh : height H < β) (D : Obj β) (fixed : ∀ x, Mem x D → x ∈ Fixed H)
    (e : RudExpr (n + 3)) (a : Fin n → H) :
    Internal (fun x => Mem x D ∧ Succeeds e (fun i => (a i).val) x) := by
  let b : Obj β := ⟨collapsed H, by
    rw [hd.condensation h, ← C_eq_S hd.height_limit]
    exact (C_mem_S h).mpr hh⟩
  let f := hd.imageObj h
  let c := fun i => f (a i)
  obtain ⟨y, hy⟩ := (relativized_bounded h e c b).separate (p := Relativized e c b) D
  refine ⟨y, fun x => ?_⟩
  rw [hy]
  apply and_congr_right
  intro t
  obtain ⟨hx, eq⟩ := fixed x t
  have fx : f ⟨x, hx⟩ = x := Subtype.ext eq
  have tr (y : H) : Holds e (fun i => (a i).val) x y.val ↔
      ∃ z, Mem z b ∧ (e.evalObj (args z x (f y) c)).val ≠ ∅ := by
    have he := transfer_obj hd e a ⟨x, hx⟩ y f (fun _ => rfl)
    rw [fx] at he
    exact he
  refine (succeeds_transfer h hd s e a ⟨x, hx⟩).trans ?_
  constructor
  · rintro ⟨u, no⟩
    exact ⟨f u, collapse_mem_range u, mt (tr u).mpr no⟩
  · rintro ⟨u, hu, no⟩
    obtain ⟨z, hz⟩ := mem_range.mp (show u.val ∈ collapsed H from hu)
    have eu : f z = u := Subtype.ext hz
    subst u
    exact ⟨z, mt (tr z).mp no⟩

end MatrixTest

theorem StrictHull.small_cut (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < theta β) (hw : ω ≤ δ)
    (a : Fin n → Obj β) :
    ∃ H : Set (Obj β), Hull H ∧ OutsideClosed h H ∧ height H < β ∧
      (∀ z, Cut δ z → z ∈ Fixed H) ∧ ∀ i, a i ∈ H := by
  have hd' := (hd.trans_le (theta_le h (names h))).trans_le (projectum_le h)
  let μ := internalCardinality β δ
  have mc := internalCardinality_mCardinal h hd'
  have om := omega_le_internalCardinality h hd' hw
  have hm := (internalCardinality_le h hd').trans_lt hd
  have lim := mc.isSuccLimit h om
  have cl : ClosedPairs μ := fun _ _ => Pairing.code_lt_cardinal h mc om
  obtain ⟨f, hf, inj⟩ := internalCardinality_spec h hd'
  obtain ⟨R, hr⟩ := hf.graph
  let b : Fin (n + 1) → Obj β := Fin.cons R a
  obtain ⟨H, hu, s, hh, seed, const⟩ :=
    StrictHull.small h l (pairingCodes h lim mc.1.le cl) hm b
  have sub := hu.contains_of_ordinals h lim mc.1.le seed
  have seed' := hu.recover_ordinals h hf inj lim sub (const 0) hr
  exact ⟨H, hu, s, hh, fixed_base (isOrdinal_toZFSet δ).isTransitive seed',
    fun i => const i.succ⟩

theorem internal_finite_trace (h : IsSuccLimit β) (D : Obj β) (fin : (D.val : Set ZFSet).Finite)
    (P : Obj β → Prop) : Internal (fun x => Mem x D ∧ P x) := by
  let A := {x : ZFSet.{u} | ∃ y : Obj β, y.val = x ∧ Mem y D ∧ P y}
  have sub : A ⊆ (D.val : Set ZFSet) := by
    rintro _ ⟨y, rfl, hy, _⟩
    exact hy
  have inc : A ⊆ (S β : Set ZFSet) := by
    rintro _ ⟨y, rfl, _⟩
    exact y.property
  obtain ⟨T, ht, eq⟩ := (S_rudClosed β).realize_finite (empty_mem_S h) (fin.subset sub) inc
  refine ⟨⟨T, ht⟩, fun x => ?_⟩
  change _ ↔ x.val ∈ (T : Set ZFSet)
  rw [eq]
  exact ⟨fun p => ⟨_, rfl, p⟩, fun ⟨_, he, p⟩ => Subtype.ext he ▸ p⟩

theorem strict_trace_fixed (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < theta β)
    (D : Obj β) (fin : δ < ω → (D.val : Set ZFSet).Finite)
    (fixed : ∀ H : Set (Obj β), Hull H → (∀ z, Cut δ z → z ∈ Fixed H) →
      ∀ x, Mem x D → x ∈ Fixed H)
    (p : StrictPredicate Mem P) : Internal (fun x => Mem x D ∧ P x) := by
  rcases lt_or_ge δ ω with hw | hw
  · exact internal_finite_trace h D (fin hw) P
  obtain ⟨R, nR, eq⟩ := p.rejection h
  obtain ⟨m, e, a, rfl⟩ := MatrixTest.represent h nR
  have he : P = MatrixTest.Succeeds e a := funext fun x => propext (eq x)
  rw [he]
  obtain ⟨H, hu, s, hh, seed, ha⟩ := StrictHull.small_cut h l hd hw a
  exact MatrixTest.strict_separation h hu s hh D (fixed H hu seed) e (fun i => ⟨_, ha i⟩)

theorem threshold_backward (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < theta β)
    (p : StrictPredicate Mem P) : Internal (fun x => Cut δ x ∧ P x) := by
  have hd' := (hd.trans_le (theta_le h (names h))).trans_le (projectum_le h)
  apply strict_trace_fixed h l hd (point h hd') ?_ (fun _ _ seed => seed) p
  intro hw
  exact (hereditarilyFinite_of_rank_lt (x := δ.toZFSet) (by simpa using hw)).self

theorem trace_threshold (h : IsSuccLimit β) (l : CofBelow β) :
    (∃ X : Obj β → Prop, StrictPredicate Mem X ∧ (∀ x, X x → Cut δ x) ∧ ¬ Internal X) ↔
      theta β ≤ δ := by
  refine ⟨?_, threshold_forward h (names h)⟩
  rintro ⟨X, n, dom, neg⟩
  apply le_of_not_gt
  intro ht
  obtain ⟨Z, hz⟩ := threshold_backward h l ht n
  exact neg ⟨Z, fun x => (and_iff_right_of_imp (dom x)).symm.trans (hz x)⟩

end

end OrdinalRecursion
