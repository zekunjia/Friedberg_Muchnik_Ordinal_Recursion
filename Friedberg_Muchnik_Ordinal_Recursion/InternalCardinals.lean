module

public import Friedberg_Muchnik_Ordinal_Recursion.ReductionVariants
public import Friedberg_Muchnik_Ordinal_Recursion.JensenGraphs
public import Friedberg_Muchnik_Ordinal_Recursion.JensenSeparation
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β δ γ ρ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}

noncomputable def orderedObj (x y : Obj β) : Obj β :=
  (RudExpr.orderedPair (.var 0) (.var 1) : RudExpr 2).evalObj ![x, y]

theorem orderedObj_val (x y : Obj β) :
    (orderedObj x y).val = ZFSet.pair x.val y.val := by
  exact RudExpr.eval_orderedPair (.var 0 : RudExpr 2) (.var 1) (fun i => (![x, y] i).val)

theorem Term.simple_pair {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}
    (hx : Term v x) (hy : Term v y) : Simple v (fun w => orderedObj (x w) (y w)) := by
  apply RudExpr.simple (a := fun w => ![x w, y w])
  intro i
  fin_cases i
  · exact hx.simple
  · exact hy.simple

structure InternalMap (β δ γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Prop where
  dom : δ < β
  cod : γ < β
  maps : ∀ i < δ, f i < γ
  graph : ∃ G : Obj β, ∀ z : ZFSet.{u}, z ∈ G.val ↔
    ∃ i < δ, z = ZFSet.pair i.toZFSet (f i).toZFSet

def MCardinal (β ρ : Ordinal.{u}) : Prop :=
  ρ < β ∧ ∀ δ < ρ, ¬ ∃ f, InternalMap β ρ δ f ∧ Set.InjOn f (Set.Iio ρ)

namespace InternalMap

theorem bounded (hf : InternalMap β δ γ f)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}
    (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => Graph δ f (x w) (y w)) := by
  obtain ⟨G, hG⟩ := hf.graph
  apply ((hx.simple_pair hy).mem (Term.param G).simple).congr
  intro w
  unfold Mem
  rw [orderedObj_val, hG]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨ha, hb⟩ := pair_inj.mp he
    exact ⟨i, hi, ha.symm, hb.symm⟩
  · rintro ⟨i, hi, ha, hb⟩
    exact ⟨i, hi, pair_inj.mpr ⟨ha.symm, hb.symm⟩⟩

theorem native (hf : InternalMap β δ γ f) : NativeMap β δ γ f :=
  ⟨hf.dom.le, hf.cod.le, hf.maps, .matrix (hf.bounded (.coord 0) (.coord 1))⟩

theorem of_bounded (h : IsSuccLimit β) (hd : δ < β) (hc : γ < β)
    (hm : ∀ i < δ, f i < γ)
    (hg : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β},
      Term v x → Term v y → Bounded Mem v (fun w => Graph δ f (x w) (y w))) :
    InternalMap β δ γ f := by
  let D := point h hd
  let C := point h hc
  let B : Obj β := ⟨ZFSet.prod D.val C.val, (S_rudClosed β).prod D.property C.property⟩
  let p (z : Obj β) := ∃ x, Mem x D ∧ ∃ y, Mem y C ∧ z = orderedObj x y ∧ Graph δ f x y
  have bp : Bounded Mem (coords 1) (fun w => p (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    have y := Term.last (v := Bind (coords (α := Obj β) 1))
    exact (Term.param D).simple.bex ((Term.param C).simple.bex
      ((z.lift.lift.simple.eq (x.lift.simple_pair y)).conj (hg x.lift y)))
  obtain ⟨G, hG⟩ := Bounded.separate (p := p) bp B
  refine ⟨hd, hc, hm, G, fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨_, x, _, y, _, he, i, hi, ha, hb⟩ :=
      (hG (objOfMem (y := G) hz)).mp hz
    have he' : z = (orderedObj x y).val := congrArg Subtype.val he
    exact ⟨i, hi, he'.trans ((orderedObj_val x y).trans (pair_inj.mpr ⟨ha.symm, hb.symm⟩))⟩
  · rintro ⟨i, hi, rfl⟩
    let x := point h (hi.trans hd)
    let y := point h ((hm i hi).trans hc)
    have hx : Mem x D := (point_mem h _ _).mpr hi
    have hy : Mem y C := (point_mem h _ _).mpr (hm i hi)
    have hm' : Mem (orderedObj x y) B := by
      unfold Mem
      rw [orderedObj_val]
      exact pair_mem_prod.mpr ⟨hx, hy⟩
    have hz := (hG (orderedObj x y)).mpr ⟨hm', x, hx, y, hy, rfl, i, hi, rfl, rfl⟩
    unfold Mem at hz
    rw [orderedObj_val] at hz
    exact hz

theorem identity (h : IsSuccLimit β) (hd : δ < β) : InternalMap β δ δ id := by
  apply of_bounded h hd hd (fun _ hi => hi)
  intro Γ v x y hx hy
  apply ((Bounded.cut h hd.le hx).conj (.eq hx hy)).congr
  intro w
  constructor
  · rintro ⟨cx, he⟩
    obtain ⟨i, hi, hi'⟩ := mem_toZFSet_iff.mp cx
    exact ⟨i, hi, hi', hi'.trans (congrArg Subtype.val he)⟩
  · rintro ⟨i, hi, ha, hb⟩
    exact ⟨mem_toZFSet_iff.mpr ⟨i, hi, ha⟩, Subtype.ext (ha.symm.trans hb)⟩

theorem comp (h : IsSuccLimit β) (hg : InternalMap β γ ρ g)
    (hf : InternalMap β δ γ f) : InternalMap β δ ρ (g ∘ f) := by
  apply of_bounded h hf.dom hg.cod (fun i hi => hg.maps _ (hf.maps i hi))
  intro Γ v x y hx hy
  have a := (Term.param (v := v) (point h hf.cod)).simple
  apply (a.bex ((hf.bounded hx.lift .last).conj (hg.bounded .last hy.lift))).congr
  intro w
  constructor
  · rintro ⟨_, _, ⟨i, hi, ha, hb⟩, j, _, hc, he⟩
    have hh := toZFSet_injective (hc.trans hb.symm)
    subst j
    exact ⟨i, hi, ha, he⟩
  · rintro ⟨i, hi, ha, hb⟩
    exact ⟨point h ((hf.maps i hi).trans hf.cod), (point_mem h _ _).mpr (hf.maps i hi),
      ⟨i, hi, ha, rfl⟩, f i, hf.maps i hi, rfl, hb⟩

theorem restrict (h : IsSuccLimit β) (hf : InternalMap β δ γ f) (le : ρ ≤ δ) :
    InternalMap β ρ γ f := by
  apply of_bounded h (le.trans_lt hf.dom) hf.cod (fun _ hi => hf.maps _ (hi.trans_le le))
  intro Γ v x y hx hy
  apply ((Bounded.cut h (le.trans hf.dom.le) hx).conj (hf.bounded hx hy)).congr
  intro w
  constructor
  · rintro ⟨hc, i, _, ha, hb⟩
    exact ⟨i, toZFSet_mem_toZFSet_iff.mp (ha.symm ▸ hc : i.toZFSet ∈ ρ.toZFSet), ha, hb⟩
  · rintro ⟨i, hi, ha, hb⟩
    exact ⟨mem_toZFSet_iff.mpr ⟨i, hi, ha⟩, i, hi.trans_le le, ha, hb⟩

noncomputable def inverse (δ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u})
    (j : Ordinal.{u}) : Ordinal.{u} := by
  classical
  exact if h : ∃ i < δ, f i = j then h.choose else 0

theorem inverse_left (inj : Set.InjOn f (Set.Iio δ)) {i : Ordinal} (hi : i < δ) :
    inverse δ f (f i) = i := by
  have he : ∃ j < δ, f j = f i := ⟨i, hi, rfl⟩
  rw [inverse, dite_eq_left he]
  exact inj he.choose_spec.1 hi he.choose_spec.2

theorem inverse_graph (h : IsSuccLimit β) (hf : InternalMap β δ γ f)
    (inj : Set.InjOn f (Set.Iio δ)) (x y : Obj β) :
    Graph γ (inverse δ f) x y ↔ Cut γ x ∧
      (Graph δ f y x ∨ (y = zeroObj h ∧ ∀ i, Mem i (point h hf.dom) → ¬ Graph δ f i x)) := by
  constructor
  · rintro ⟨j, hj, ha, hb⟩
    refine ⟨mem_toZFSet_iff.mpr ⟨j, hj, ha⟩, ?_⟩
    by_cases he : ∃ i < δ, f i = j
    · obtain ⟨i, hi, rfl⟩ := he
      rw [inverse_left inj hi] at hb
      exact Or.inl ⟨i, hi, hb, ha⟩
    · rw [inverse, dite_eq_right he] at hb
      refine Or.inr ⟨Subtype.ext hb.symm, ?_⟩
      rintro _ _ ⟨i, hi, _, hi'⟩
      exact he ⟨i, hi, toZFSet_injective (hi'.trans ha.symm)⟩
  · rintro ⟨hc, hg⟩
    obtain ⟨j, hj, ha⟩ := mem_toZFSet_iff.mp hc
    refine ⟨j, hj, ha, ?_⟩
    rcases hg with ⟨i, hi, hb, he⟩ | ⟨rfl, hnone⟩
    · rw [← toZFSet_injective (he.trans ha.symm), inverse_left inj hi, hb]
    · have ht : ¬ ∃ i < δ, f i = j := by
        rintro ⟨i, hi, rfl⟩
        exact hnone (point h (hi.trans hf.dom)) ((point_mem h _ _).mpr hi)
          ⟨i, hi, rfl, ha⟩
      rw [inverse, dite_eq_right ht]
      rfl

theorem inverse_internal (h : IsSuccLimit β) (hf : InternalMap β δ γ f)
    (inj : Set.InjOn f (Set.Iio δ)) (hd : 0 < δ) :
    InternalMap β γ δ (inverse δ f) := by
  refine of_bounded h hf.cod hf.dom ?_ ?_
  · intro j _
    unfold inverse
    split
    · rename_i he
      exact he.choose_spec.1
    · exact hd
  · intro Γ v x y hx hy
    have blank := Bounded.ball (Term.param (v := v) (point h hf.dom))
      (hf.bounded .last hx.lift).neg
    apply ((Bounded.cut h hf.cod.le hx).conj ((hf.bounded hy hx).disj
      ((Bounded.eq hy (.param (zeroObj h))).conj blank))).congr
    exact fun _ => (hf.inverse_graph h inj _ _).symm

end InternalMap

theorem projectum_mCardinal (h : IsSuccLimit β) (hp : projectum β < β) :
    MCardinal β (projectum β) := by
  refine ⟨hp, ?_⟩
  rintro δ hd ⟨g, hg, ginj⟩
  obtain ⟨f, hf, finj⟩ := projectum_spec h
  apply hd.not_ge
  refine projectum_min ⟨g ∘ f, hg.native.comp h hf, ?_⟩
  exact fun i hi j hj he => finj hi hj (ginj (hf.maps i hi) (hf.maps j hj) he)

theorem recCof_mCardinal (h : IsSuccLimit β) (b : γ ≤ β) (l : IsSuccLimit γ)
    (hc : recCof β γ < β) : MCardinal β (recCof β γ) := by
  refine ⟨hc, ?_⟩
  rintro δ hd ⟨g, hg, ginj⟩
  obtain ⟨le, f, hf, cof⟩ := recCof_spec h b
  have ih := hg.inverse_internal h ginj (recCof_limit h b l).pos
  apply hd.not_ge
  refine recCof_min ⟨hd.le.trans le, f ∘ InternalMap.inverse (recCof β γ) g,
    hf.comp h ih.native, ?_⟩
  intro j hj
  obtain ⟨i, hi, hji⟩ := cof j hj
  refine ⟨g i, hg.maps _ hi, ?_⟩
  rw [Function.comp_apply, InternalMap.inverse_left ginj hi]
  exact hji

theorem c_mCardinal (h : IsSuccLimit β) (hc : c β < β) : MCardinal β (c β) :=
  recCof_mCardinal h le_rfl h hc

theorem d_mCardinal (h : IsSuccLimit β) (hd : d β < β) : MCardinal β (d β) :=
  recCof_mCardinal h (projectum_le h) (projectum_limit h) hd

theorem CofBelow.infinite_mCardinals (h : IsSuccLimit β) (lo : CofBelow β) (hp : projectum β < β) :
    (ω ≤ projectum β ∧ MCardinal β (projectum β)) ∧
    (ω ≤ c β ∧ MCardinal β (c β)) ∧ (ω ≤ d β ∧ MCardinal β (d β)) :=
  ⟨⟨omega0_le_of_isSuccLimit (projectum_limit h), projectum_mCardinal h hp⟩,
   ⟨omega0_le_of_isSuccLimit (c_limit h), c_mCardinal h (lo.1.trans hp)⟩,
   ⟨omega0_le_of_isSuccLimit (d_limit h), d_mCardinal h (lo.2.trans hp)⟩⟩

def InternalTarget (β δ γ : Ordinal.{u}) : Prop :=
  ∃ f, InternalMap β δ γ f ∧ Set.InjOn f (Set.Iio δ)

theorem InternalTarget.refl (h : IsSuccLimit β) (hd : δ < β) : InternalTarget β δ δ :=
  ⟨id, InternalMap.identity h hd, fun _ _ _ _ he => he⟩

theorem InternalTarget.trans (h : IsSuccLimit β) (hf : InternalTarget β δ γ)
    (hg : InternalTarget β γ ρ) : InternalTarget β δ ρ := by
  obtain ⟨f, mf, fi⟩ := hf
  obtain ⟨g, mg, gi⟩ := hg
  exact ⟨g ∘ f, mg.comp h mf, fun i hi j hj he => fi hi hj (gi (mf.maps i hi) (mf.maps j hj) he)⟩

theorem InternalTarget.restrict (h : IsSuccLimit β) (hf : InternalTarget β δ γ) (le : ρ ≤ δ) :
    InternalTarget β ρ γ := by
  obtain ⟨f, mf, fi⟩ := hf
  exact ⟨f, mf.restrict h le, fi.mono (Set.Iio_subset_Iio le)⟩

noncomputable def internalCardinality (β δ : Ordinal.{u}) : Ordinal.{u} :=
  sInf {γ | InternalTarget β δ γ}

theorem internalCardinality_spec (h : IsSuccLimit β) (hd : δ < β) :
    InternalTarget β δ (internalCardinality β δ) :=
  csInf_mem (s := {γ | InternalTarget β δ γ}) ⟨δ, InternalTarget.refl h hd⟩

theorem internalCardinality_min (hi : InternalTarget β δ γ) : internalCardinality β δ ≤ γ :=
  csInf_le (s := {γ | InternalTarget β δ γ}) ⟨0, fun _ _ => zero_le⟩ hi

theorem internalCardinality_le (h : IsSuccLimit β) (hd : δ < β) : internalCardinality β δ ≤ δ :=
  internalCardinality_min (InternalTarget.refl h hd)

theorem internalCardinality_mCardinal (h : IsSuccLimit β) (hd : δ < β) :
    MCardinal β (internalCardinality β δ) := by
  refine ⟨(internalCardinality_le h hd).trans_lt hd, ?_⟩
  intro γ hg he
  exact hg.not_ge (internalCardinality_min ((internalCardinality_spec h hd).trans h he))

theorem MCardinal.le_internalCardinality (h : IsSuccLimit β) (hc : MCardinal β ρ)
    (hle : ρ ≤ δ) (hd : δ < β) : ρ ≤ internalCardinality β δ :=
  le_of_not_gt fun hlt => hc.2 _ hlt ((internalCardinality_spec h hd).restrict h hle)

theorem internalCardinality_eq_iff (h : IsSuccLimit β) (hd : δ < β) :
    internalCardinality β δ = δ ↔ MCardinal β δ := by
  constructor
  · intro he
    exact he ▸ internalCardinality_mCardinal h hd
  · intro hc
    exact le_antisymm (internalCardinality_le h hd) (hc.le_internalCardinality h le_rfl hd)

theorem omega_mCardinal (h : ω < β) : MCardinal β ω := by
  refine ⟨h, ?_⟩
  rintro δ hd ⟨f, hf, hi⟩
  have : Finite (Set.Iio δ) := finite_Iio_of_lt_omega0 hd
  let g (n : ℕ) : Set.Iio δ := ⟨f n, hf.maps _ (natCast_lt_omega0 n)⟩
  have hg : Function.Injective g := by
    intro m n he
    exact Nat.cast_injective (R := Ordinal.{u})
      (hi (natCast_lt_omega0 m) (natCast_lt_omega0 n) (congrArg Subtype.val he))
  exact Infinite.not_finite (Finite.of_injective g hg)

theorem omega_le_internalCardinality (h : IsSuccLimit β) (hd : δ < β) (hω : ω ≤ δ) :
    ω ≤ internalCardinality β δ :=
  (omega_mCardinal (hω.trans_lt hd)).le_internalCardinality h hω hd

namespace InternalMap

noncomputable def shiftFinite (i : Ordinal.{u}) : Ordinal.{u} :=
  if i < ω then succ i else i

theorem shiftFinite_pos (i : Ordinal.{u}) : 0 < shiftFinite i := by
  unfold shiftFinite
  split
  · exact lt_of_le_of_lt zero_le (lt_succ _)
  · exact isSuccLimit_omega0.pos.trans_le (le_of_not_gt (by assumption))

theorem shiftFinite_strictMono : StrictMono (@shiftFinite.{u}) := by
  intro i j hij
  unfold shiftFinite
  split <;> split
  · exact succ_lt_succ_iff.mpr hij
  · exact (isSuccLimit_omega0.succ_lt (by assumption)).trans_le
      (le_of_not_gt (by assumption))
  · exact hij.trans (lt_succ _)
  · exact hij

noncomputable def compress (γ i : Ordinal.{u}) : Ordinal.{u} :=
  if i = γ then 0 else shiftFinite i

theorem compress_injective (γ : Ordinal.{u}) : Function.Injective (compress γ) := by
  intro i j he
  unfold compress at he
  split at he <;> split at he
  · exact (show i = γ by assumption).trans (show j = γ by assumption).symm
  · exact ((shiftFinite_pos j).ne he).elim
  · exact ((shiftFinite_pos i).ne he.symm).elim
  · exact shiftFinite_strictMono.injective he

theorem compress_maps (hω : ω ≤ γ) {i : Ordinal} (hi : i < succ γ) :
    compress γ i < γ := by
  unfold compress
  split
  · exact isSuccLimit_omega0.pos.trans_le hω
  · rename_i ne
    unfold shiftFinite
    split
    · exact (isSuccLimit_omega0.succ_lt (by assumption)).trans_le hω
    · exact (lt_succ_iff.mp hi).lt_of_ne ne

theorem compress_internal (h : IsSuccLimit β) (hγ : succ γ < β) (hω : ω ≤ γ) :
    InternalMap β (succ γ) γ (compress γ) := by
  have hc := (lt_succ γ).trans hγ
  apply of_bounded h hγ hc (fun _ hi => compress_maps hω hi)
  intro Γ v x y hx hy
  have top := Bounded.eq (R := Mem) hx (.param (point h hc))
  have fin := Bounded.cut h (hω.trans hc.le) hx
  have image := (top.conj (.eq hy (.param (zeroObj h)))).disj
    (top.neg.conj ((fin.conj (.successor hx hy)).disj (fin.neg.conj (.eq hx hy))))
  apply ((Bounded.cut h hγ.le hx).conj image).congr
  intro w
  have aux (i : Ordinal.{u}) (e : i.toZFSet = (x w).val) :
      ((x w = point h hc ∧ y w = zeroObj h) ∨ (¬ x w = point h hc) ∧
        ((Cut ω (x w) ∧ SuccessorGraph (x w) (y w)) ∨ (¬ Cut ω (x w) ∧ x w = y w))) ↔
        (compress γ i).toZFSet = (y w).val := by
    have et : x w = point h hc ↔ i = γ := by
      rw [← Subtype.val_inj, ← e]
      exact toZFSet_injective.eq_iff
    have ef : Cut ω (x w) ↔ i < ω := by
      unfold Cut
      rw [← e, toZFSet_mem_toZFSet_iff]
    have ez : y w = zeroObj h ↔ (0 : Ordinal.{u}).toZFSet = (y w).val :=
      ⟨fun he => congrArg Subtype.val he.symm, fun he => Subtype.ext he.symm⟩
    rw [et, ef, ez, successor_iff, ← Subtype.val_inj, ← e]
    by_cases ht : i = γ
    · simp only [ht, compress, ite_eq_left, true_and, not_true_eq_false, false_and, or_false]
    · by_cases hfin : i < ω
      · simp [ht, hfin, compress, shiftFinite, succ_eq_add_one, toZFSet_add_one]
      · simp [ht, hfin, compress, shiftFinite]
  constructor
  · rintro ⟨cx, he⟩
    obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.mp cx
    exact ⟨i, hi, e, (aux i e).mp he⟩
  · rintro ⟨i, hi, e, he⟩
    exact ⟨mem_toZFSet_iff.mpr ⟨i, hi, e⟩, (aux i e).mpr he⟩

end InternalMap

theorem MCardinal.isSuccLimit (h : IsSuccLimit β) (hc : MCardinal β ρ) (hω : ω ≤ ρ) :
    IsSuccLimit ρ := by
  refine Ordinal.isSuccLimit_iff.mpr
    ⟨ne_of_gt (isSuccLimit_omega0.pos.trans_le hω), isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro γ hg
  refine (succ_le_iff.mpr hg).lt_of_ne ?_
  intro he
  have hω' : ω ≤ γ := le_of_not_gt fun hlt =>
    (isSuccLimit_omega0.succ_lt hlt).not_ge (hω.trans_eq he.symm)
  have hf := InternalMap.compress_internal h (he.trans_lt hc.1) hω'
  apply hc.2 γ hg
  rw [← he]
  exact ⟨InternalMap.compress γ, hf, (InternalMap.compress_injective γ).injOn⟩

end

end OrdinalRecursion
