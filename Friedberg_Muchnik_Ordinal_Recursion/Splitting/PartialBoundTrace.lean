module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Products
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowSelect

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order ZFSet Hull MatrixTest StrictHull

universe u
variable {β δ μ : Ordinal.{u}} {P : Obj β → Prop} {m n : ℕ}

namespace PartialBound

theorem choose_outside (h : IsSuccLimit β) {R : Obj β → Obj β → Prop} (n : Native2 Mem R) :
    ∃ F : Obj β → Obj β → Prop, StrictGraph Mem F ∧
      (∀ x y, F x y → ¬ R x y) ∧
      (∀ x y z, F x y → F x z → y = z) ∧
      ∀ x, (∃ y, ¬ R x y) → ∃ y, F x y := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨W, e, d, s⟩ := strict_select h (show StrictGraph Mem (fun x y => ¬ R x y) from
    SigmaTwo.rejection n)
  let F x y := ∃ w, W x w ∧ High.fst w = y
  have q : ∀ x y, F x y → ¬ R x y := by
    rintro x _ ⟨w, g, rfl⟩
    exact d _ _ g
  refine ⟨F, ?_, q, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 2
    have nw : StrictGraph Mem W := (SigmaTwo.rejection e).congr fun _ => not_not
    have a := (High.simple_fst Term.last.simple).eq (c 1).lift.simple
    exact ((nw.apply (c 0).lift .last).conj (SigmaOne.matrix a).strict).ex
  · rintro x _ _ ⟨w, r, rfl⟩ ⟨v, t, rfl⟩
    exact congrArg High.fst ((s x ⟨_, d _ _ r⟩).unique r t)
  · intro x p
    obtain ⟨w, u, _⟩ := s x p
    exact ⟨_, w, u, rfl⟩

theorem small (h : IsSuccLimit β) (c : OrdinalCodes β μ)
    (hm : μ < theta β) (b : Fin m → Obj β) :
    ∃ H : Set (Obj β), Hull H ∧ OutsideClosed h H ∧ height H < β ∧
      (∀ z, Cut μ z → z ∈ H) ∧ ∀ i, b i ∈ H := by
  have n : Native2 Mem (SectionOfCode h) := FixedPoint.native h (universalTable_spec h)
  obtain ⟨P, np, sub, uq, dom⟩ := choose_outside h n
  obtain ⟨k, e, a, rfl⟩ := represent_choice h np
  have p : Unary (Choice e a) := ⟨np, uq⟩
  let d := Fin.append a b
  obtain ⟨E, _, _, _, gen⟩ := generate h c p d
  let H := {z | ∃ i, E i z}
  have ne : H.Nonempty := ⟨_, gen.ordinals _ (Language.tag_small h c 0)⟩
  have s : OutsideClosed h H := by
    intro x hx q
    obtain ⟨y, hy⟩ := dom x q
    exact ⟨y, gen.select x y hx hy, sub _ _ hy⟩
  have hd := Hull.of_outside h ne gen.basis s
  have ha (i : Fin k) : a i ∈ H := by
    simpa only [d, Fin.append_left] using gen.constants (Fin.castAdd m i)
  have hb (i : Fin m) : b i ∈ H := by
    simpa only [d, Fin.append_right] using gen.constants (Fin.natAdd k i)
  refine ⟨H, hd, s, (height_le H h).lt_of_ne ?_, gen.ordinals, hb⟩
  intro eq
  exact hm.not_ge (theta_min (Generated.reproduce h c hd s eq e (fun i => ⟨_, ha i⟩)
    (fun i => ⟨_, gen.constants i⟩) p gen))

theorem small_cut (h : IsSuccLimit β) (hd : δ < theta β) (hw : ω ≤ δ)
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
    PartialBound.small h (pairingCodes h lim mc.1.le cl) hm b
  have sub := hu.contains_of_ordinals h lim mc.1.le seed
  have seed' := hu.recover_ordinals h hf inj lim sub (const 0) hr
  exact ⟨H, hu, s, hh, fixed_base (isOrdinal_toZFSet δ).isTransitive seed',
    fun i => const i.succ⟩

theorem strict_trace_fixed (h : IsSuccLimit β) (hd : δ < theta β)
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
  obtain ⟨H, hu, s, hh, seed, ha⟩ := PartialBound.small_cut h hd hw a
  exact MatrixTest.strict_separation h hu s hh D (fixed H hu seed) e (fun i => ⟨_, ha i⟩)

theorem threshold_backward (h : IsSuccLimit β) (hd : δ < theta β)
    (p : StrictPredicate Mem P) : Internal (fun x => Cut δ x ∧ P x) := by
  have hd' := (hd.trans_le (theta_le h (names h))).trans_le (projectum_le h)
  apply PartialBound.strict_trace_fixed h hd (point h hd') ?_ (fun _ _ seed => seed) p
  intro hw
  exact (hereditarilyFinite_of_rank_lt (x := δ.toZFSet) (by simpa using hw)).self

theorem ordinalProduct_trace (h : IsSuccLimit β) (ds : List (Set.Iio (theta β)))
    (p : StrictPredicate Mem P) : Internal (fun x => Mem x (ordinalProduct h ds) ∧ P x) := by
  have d : TraceCarrier (ordinalProduct h ds) := by
    induction ds with
    | nil => exact TraceCarrier.emptyTuple h
    | cons d _ ih => exact (TraceCarrier.cut h d.property).prod ih
  obtain ⟨δ, hd, fin, fixed⟩ := d
  exact PartialBound.strict_trace_fixed h hd _ fin fixed p

theorem trace_threshold (h : IsSuccLimit β) :
    (∃ X : Obj β → Prop, StrictPredicate Mem X ∧ (∀ x, X x → Cut δ x) ∧ ¬ Internal X) ↔
      theta β ≤ δ := by
  refine ⟨?_, threshold_forward h (names h)⟩
  rintro ⟨X, n, dom, neg⟩
  apply le_of_not_gt
  intro ht
  obtain ⟨Z, hz⟩ := PartialBound.threshold_backward h ht n
  exact neg ⟨Z, fun x => (and_iff_right_of_imp (dom x)).symm.trans (hz x)⟩

end PartialBound
end OrdinalRecursion.Splitting
