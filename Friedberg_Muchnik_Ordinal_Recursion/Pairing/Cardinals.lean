module

public import Friedberg_Muchnik_Ordinal_Recursion.Pairing.Prefix

namespace OrdinalRecursion.Pairing

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β ρ δ μ i a b : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

def SquareClosed (ρ : Ordinal.{u}) : Prop := ∀ a < ρ, ∀ b < ρ, code a b < ρ

theorem code_lt_zero_iff : code a b < code 0 ρ ↔ max a b < ρ := by
  rw [code_lt_iff, max_eq_right (zero_le : (0 : Ordinal.{u}) ≤ ρ)]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_, h | ⟨rfl, hb⟩⟩)
  · exact h
  · exact (h.not_ge zero_le).elim
  · rwa [max_eq_right (zero_le : (0 : Ordinal.{u}) ≤ b)]

theorem squareClosed_of_max (hm : ρ ≤ max (unpair ρ).1 (unpair ρ).2) : SquareClosed ρ := by
  intro a ha b hb
  have t : code a b < code (unpair ρ).1 (unpair ρ).2 :=
    code_lt_iff.mpr (Or.inl ((max_lt ha hb).trans_le hm))
  rwa [code_unpair] at t

theorem SquareClosed.code_zero (hc : SquareClosed ρ) : code 0 ρ = ρ := by
  apply le_antisymm _ (right_le _ _)
  by_contra! ht
  have hlt : code (unpair ρ).1 (unpair ρ).2 < code 0 ρ := by rwa [code_unpair]
  obtain ⟨ha, hb⟩ := max_lt_iff.mp (code_lt_zero_iff.mp hlt)
  have := hc _ ha _ hb
  rw [code_unpair] at this
  exact lt_irrefl _ this

theorem SquareClosed.unpair_eq (hc : SquareClosed ρ) : unpair ρ = (0, ρ) := by
  simpa only [hc.code_zero] using unpair_code 0 ρ

theorem squareClosed_omega : SquareClosed ω := fun _ ha _ hb => code_lt_omega ha hb

def Reads (ρ : Ordinal.{u}) (x a b : Obj β) : Prop :=
  ∃ i < ρ, i.toZFSet = x.val ∧ (unpair i).1.toZFSet = a.val ∧ (unpair i).2.toZFSet = b.val

theorem bounded_reads (h : IsSuccLimit β) (hr : ρ < β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x a b : Γ → Obj β}
    (hx : Term v x) (ha : Term v a) (hb : Term v b) :
    Bounded Mem v (fun w => Reads ρ (x w) (a w) (b w)) := by
  let H : Obj β := ⟨unpairGraph ρ, unpairGraph_mem_S h hr⟩
  apply (bounded_tripleAt (.param H) hx ha hb).congr
  intro w
  change ZFSet.pair (x w).val (ZFSet.pair (a w).val (b w).val) ∈ unpairGraph ρ ↔ _
  rw [mem_unpairGraph]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [row, pair_inj, pair_inj] at he
    exact ⟨i, hi, he.1.symm, he.2.1.symm, he.2.2.symm⟩
  · rintro ⟨i, hi, hx, ha, hb⟩
    exact ⟨i, hi, pair_inj.mpr ⟨hx.symm, pair_inj.mpr ⟨ha.symm, hb.symm⟩⟩⟩

noncomputable def compress (f : Ordinal.{u} → Ordinal.{u}) (i : Ordinal.{u}) : Ordinal.{u} :=
  code (f (unpair i).1) (f (unpair i).2)

def Fits (ρ δ : Ordinal.{u}) : Prop :=
  ∀ i < ρ, (unpair i).1 < δ ∧ (unpair i).2 < δ

theorem fits_of_max (hm : max (unpair ρ).1 (unpair ρ).2 < δ) : Fits ρ δ :=
  fun _ hi => max_lt_iff.mp ((max_unpair_mono hi.le).trans_lt hm)

theorem compress_inj (hd : Fits ρ δ) (hf : Set.InjOn f (Set.Iio δ)) :
    Set.InjOn (compress f) (Set.Iio ρ) := by
  intro i hi j hj he
  obtain ⟨h₁, h₂⟩ := code_inj.mp he
  exact unpair_injective (Prod.ext (hf (hd i hi).1 (hd j hj).1 h₁) (hf (hd i hi).2 (hd j hj).2 h₂))

theorem compress_maps (hd : Fits ρ δ) (hf : InternalMap β δ μ f) (hc : SquareClosed μ)
    (hi : i < ρ) : compress f i < μ :=
  hc _ (hf.maps _ (hd i hi).1) _ (hf.maps _ (hd i hi).2)

def Recode (δ μ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) (a b y : Obj β) : Prop :=
  ∃ p, Cut μ p ∧ ∃ q, Cut μ q ∧ Graph δ f a p ∧ Graph δ f b q ∧ Reads μ y p q

theorem bounded_recode (h : IsSuccLimit β) (hf : InternalMap β δ μ f)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b y : Γ → Obj β}
    (ha : Term v a) (hb : Term v b) (hy : Term v y) :
    Bounded Mem v (fun w => Recode δ μ f (a w) (b w) (y w)) := by
  let C := point h hf.cod
  have p := Term.last (v := v)
  exact (Term.param C).simple.bex ((Term.param C).simple.bex
    ((hf.bounded ha.lift.lift p.lift).conj ((hf.bounded hb.lift.lift .last).conj
      (bounded_reads h hf.cod hy.lift.lift p.lift .last))))

theorem compress_graph (h : IsSuccLimit β) (hd : Fits ρ δ)
    (hf : InternalMap β δ μ f) (hc : SquareClosed μ) (x y : Obj β) :
    (∃ a, Cut δ a ∧ ∃ b, Cut δ b ∧ Reads ρ x a b ∧ Recode δ μ f a b y) ↔
      Graph ρ (compress f) x y := by
  constructor
  · rintro ⟨a, _, b, _, ⟨i, hi, hx, ha, hb⟩, p, _, q, _, ⟨j, _, hj, hp⟩,
      ⟨k, _, hk, hq⟩, n, _, hy, hn, hn'⟩
    have e₁ := toZFSet_injective (hj.trans ha.symm)
    have e₂ := toZFSet_injective (hk.trans hb.symm)
    subst j k
    have hp' := toZFSet_injective (hp.trans hn.symm)
    have hq' := toZFSet_injective (hq.trans hn'.symm)
    refine ⟨i, hi, hx, ?_⟩
    rwa [compress, hp', hq', code_unpair]
  · rintro ⟨i, hi, hx, hy⟩
    obtain ⟨ha, hb⟩ := hd i hi
    have hp := hf.maps _ ha
    have hq := hf.maps _ hb
    refine ⟨point h (ha.trans hf.dom), toZFSet_mem_toZFSet_iff.mpr ha,
      point h (hb.trans hf.dom), toZFSet_mem_toZFSet_iff.mpr hb, ⟨i, hi, hx, rfl, rfl⟩,
      point h (hp.trans hf.cod), toZFSet_mem_toZFSet_iff.mpr hp,
      point h (hq.trans hf.cod), toZFSet_mem_toZFSet_iff.mpr hq,
      ⟨_, ha, rfl, rfl⟩, ⟨_, hb, rfl, rfl⟩, compress f i, hc _ hp _ hq, hy, ?_, ?_⟩
    · rw [compress, unpair_code]; rfl
    · rw [compress, unpair_code]; rfl

theorem compress_internal (h : IsSuccLimit β) (hr : ρ < β) (hd : Fits ρ δ)
    (hf : InternalMap β δ μ f) (hc : SquareClosed μ) :
    InternalMap β ρ μ (compress f) := by
  apply InternalMap.of_bounded h hr hf.cod (fun _ hi => compress_maps hd hf hc hi)
  intro Γ v x y hx hy
  let D := point h hf.dom
  have a := Term.last (v := v)
  exact ((Term.param D).simple.bex ((Term.param D).simple.bex
    ((bounded_reads h hr hx.lift.lift a.lift .last).conj
      (bounded_recode h hf a.lift .last hy.lift.lift)))).congr
    (fun w => compress_graph h hd hf hc (x w) (y w))

theorem compress_native (h : IsSuccLimit β) (hd : Fits β δ)
    (hf : InternalMap β δ μ f) (hc : SquareClosed μ) :
    NativeMap β β μ (compress f) := by
  refine ⟨le_rfl, hf.cod.le, fun _ hi => compress_maps hd hf hc hi, ?_⟩
  have t := @Term.coord (Obj β) 2
  have a := Term.last (v := coords (α := Obj β) 2)
  have b := Term.last (v := Bind (coords (α := Obj β) 2))
  exact ((SigmaOne.matrix (Bounded.cut h hf.dom.le a)).conj
    (((SigmaOne.matrix (Bounded.cut h hf.dom.le b)).conj
      (((native_decode h).apply (t 0).lift.lift a.lift b).conj
        (.matrix (bounded_recode h hf a.lift b (t 1).lift.lift)))).ex)).ex.congr
    (fun _ => compress_graph h hd hf hc _ _)

theorem smaller_cardinal (h : IsSuccLimit β) (hl : IsSuccLimit ρ) (hr : ρ ≤ β)
    (bad : ¬SquareClosed ρ) :
    ∃ δ μ, Fits ρ δ ∧ μ < ρ ∧ ω ≤ μ ∧ MCardinal β μ ∧ InternalTarget β δ μ := by
  have hw : ω < ρ := (omega0_le_of_isSuccLimit hl).lt_of_ne fun he =>
    bad (he ▸ squareClosed_omega)
  have hm := lt_of_not_ge (mt squareClosed_of_max bad)
  let δ := max ω (succ (max (unpair ρ).1 (unpair ρ).2))
  have hd : δ < ρ := max_lt hw (hl.succ_lt hm)
  have hd' := hd.trans_le hr
  exact ⟨δ, internalCardinality β δ, fits_of_max ((lt_succ _).trans_le (le_max_right _ _)),
    (internalCardinality_le h hd').trans_lt hd,
    omega_le_internalCardinality h hd' (le_max_left _ _),
    internalCardinality_mCardinal h hd', internalCardinality_spec h hd'⟩

theorem squareClosed_cardinal (h : IsSuccLimit β) (hr : MCardinal β ρ) (hw : ω ≤ ρ) :
    SquareClosed ρ := by
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    by_contra bad
    obtain ⟨δ, μ, hd, hm, hw', hc, f, hf, fi⟩ :=
      smaller_cardinal h (hr.isSuccLimit h hw) hr.1.le bad
    exact hr.2 μ hm ⟨compress f, compress_internal h hr.1 hd hf (ih μ hm hc hw'),
      compress_inj hd fi⟩

theorem code_lt_cardinal (h : IsSuccLimit β) (hr : MCardinal β ρ) (hw : ω ≤ ρ)
    (ha : a < ρ) (hb : b < ρ) : code a b < ρ :=
  squareClosed_cardinal h hr hw _ ha _ hb

theorem unpair_cardinal (h : IsSuccLimit β) (hr : MCardinal β ρ) (hw : ω ≤ ρ) :
    unpair ρ = (0, ρ) := (squareClosed_cardinal h hr hw).unpair_eq

theorem squareClosed_projectum (h : IsSuccLimit β) : SquareClosed (projectum β) := by
  rcases (projectum_le h).eq_or_lt with e | t
  · rw [e]
    by_contra bad
    obtain ⟨δ, μ, hd, hm, hw, hc, f, hf, fi⟩ := smaller_cardinal h h le_rfl bad
    exact hm.not_ge (e.symm.le.trans (projectum_min
      ⟨compress f, compress_native h hd hf (squareClosed_cardinal h hc hw), compress_inj hd fi⟩))
  · exact squareClosed_cardinal h (projectum_mCardinal h t)
      (omega0_le_of_isSuccLimit (projectum_limit h))

theorem code_lt_projectum (h : IsSuccLimit β) (ha : a < projectum β) (hb : b < projectum β) :
    code a b < projectum β := squareClosed_projectum h _ ha _ hb

theorem unpair_projectum (h : IsSuccLimit β) : unpair (projectum β) = (0, projectum β) :=
  (squareClosed_projectum h).unpair_eq

end

end OrdinalRecursion.Pairing
