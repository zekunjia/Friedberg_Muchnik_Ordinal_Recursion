module

public import Friedberg_Muchnik_Ordinal_Recursion.NativeTrace
public import Friedberg_Muchnik_Ordinal_Recursion.Presentation

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β δ γ ρ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}

structure StrictMap (β δ γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Prop where
  dom : δ ≤ β
  cod : γ ≤ β
  maps : ∀ i < δ, f i < γ
  strict : StrictGraph (@Mem β) (Graph δ f)

theorem NativeMap.toStrict (a : NativeMap β δ γ f) : StrictMap β δ γ f :=
  ⟨a.dom, a.cod, a.maps, SigmaOne.strict a.native⟩

namespace StrictMap

theorem comp (h : IsSuccLimit β) (b : StrictMap β γ ρ g) (a : StrictMap β δ γ f) :
    StrictMap β δ ρ (g ∘ f) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  refine ⟨a.dom, b.cod, fun i hi => b.maps _ (a.maps i hi), ?_⟩
  have t := @Term.coord (Obj β) 2
  refine ((a.strict.apply (t 0).lift .last).conj
    (b.strict.apply .last (t 1).lift)).ex.congr ?_
  intro w
  constructor
  · rintro ⟨_, ⟨i, hi, x, y⟩, j, _, v, z⟩
    obtain rfl := toZFSet_injective (v.trans y.symm)
    exact ⟨i, hi, x, z⟩
  · rintro ⟨i, hi, x, z⟩
    exact ⟨point h ((a.maps i hi).trans_le a.cod), ⟨i, hi, x, rfl⟩,
      f i, a.maps i hi, rfl, z⟩

theorem restrict (h : IsSuccLimit β) (a : StrictMap β δ γ f) (b : ρ ≤ δ) :
    StrictMap β ρ γ f := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  refine ⟨b.trans a.dom, a.cod, fun i hi => a.maps i (hi.trans_le b), ?_⟩
  have t := Bounded.cut h (b.trans a.dom) (@Term.coord (Obj β) 2 0)
  refine (SigmaTwo.conj a.strict (SigmaOne.strict (.matrix t))).congr ?_
  intro w
  constructor
  · rintro ⟨⟨j, _, e, y⟩, c⟩
    exact ⟨j, toZFSet_mem_toZFSet_iff.1 (e.symm ▸ c : j.toZFSet ∈ ρ.toZFSet), e, y⟩
  · rintro ⟨j, hj, e, y⟩
    exact ⟨⟨j, hj.trans_le b, e, y⟩, mem_toZFSet_iff.2 ⟨j, hj, e⟩⟩

theorem bounded (h : IsSuccLimit β) (a : StrictMap β δ (projectum β) f)
    (hd : δ < kappa β) : ∃ b < projectum β, ∀ i < δ, f i < b := by
  by_contra! unb
  exact hd.not_ge (kappa_min ⟨hd.le.trans (kappa_spec h).1, f, a.maps, unb, a.strict⟩)

theorem pull_list (h : IsSuccLimit β) (a : StrictMap β δ γ f)
    (onto : ∀ j < γ, ∃ i < δ, f i = j) (lst : StrictList β γ) :
    StrictList β δ := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨_, E, n, s⟩ := lst
  let G := fun x y => ∃ z, Graph δ f x z ∧ E z y
  have t := @Term.coord (Obj β) 2
  have g : StrictGraph Mem G :=
    ((a.strict.apply (t 0).lift .last).conj (n.apply .last (t 1).lift)).ex
  refine ⟨a.dom, G, g, ?_, ?_, ?_⟩
  · rintro _ _ ⟨_, ⟨i, hi, eq, _⟩, _⟩
    exact mem_toZFSet_iff.2 ⟨i, hi, eq⟩
  · rintro _ _ _ ⟨x, ⟨i, _, q, e⟩, y⟩ ⟨z, ⟨j, _, r, b⟩, w⟩
    obtain rfl := toZFSet_injective (q.trans r.symm)
    obtain rfl := (Subtype.ext (e.symm.trans b) : x = z)
    exact s.single _ _ _ y w
  · intro y
    obtain ⟨z, hy⟩ := s.onto y
    obtain ⟨j, hj, eq⟩ := mem_toZFSet_iff.1 (s.domain _ _ hy)
    obtain ⟨i, hi, rfl⟩ := onto j hj
    exact ⟨point h (hi.trans_le a.dom), z, ⟨i, hi, rfl, eq⟩, hy⟩

end StrictMap

theorem strict_cofinal_map (h : IsSuccLimit β) :
    ∃ f, StrictMap β (kappa β) (projectum β) f ∧
      ∀ j < projectum β, ∃ i < kappa β, j ≤ f i := by
  obtain ⟨le, f, m, c, n⟩ := kappa_spec h
  exact ⟨f, ⟨le.trans (projectum_le h), projectum_le h, m, n⟩, c⟩

theorem kappa_mCardinal (h : IsSuccLimit β) (l : CofBelow β) : MCardinal β (kappa β) := by
  refine ⟨(kappa_le h).trans_lt (l.2.trans_le (projectum_le h)), ?_⟩
  rintro δ hd ⟨g, hg, inj⟩
  obtain ⟨f, hf, cof⟩ := strict_cofinal_map h
  have a := hg.inverse_internal h inj (kappa_limit h).pos
  obtain ⟨b, hb, bd⟩ := (hf.comp h a.native.toStrict).bounded h hd
  obtain ⟨i, hi, ge⟩ := cof b hb
  have t := bd _ (hg.maps i hi)
  rw [Function.comp_apply, InternalMap.inverse_left inj hi] at t
  exact t.not_ge ge

theorem omega_le_of_list (h : IsSuccLimit β) (s : StrictList β δ) : ω ≤ δ := by
  obtain ⟨b, E, _, e⟩ := s
  have index (n : ℕ) : ∃ i : Set.Iio δ, E (point h (i.property.trans_le b))
      (point h ((natCast_lt_omega0 n).trans_le (omega0_le_of_isSuccLimit h))) := by
    obtain ⟨x, hx⟩ := e.onto (point h ((natCast_lt_omega0 n).trans_le (omega0_le_of_isSuccLimit h)))
    obtain ⟨i, hi, rfl⟩ := (cut_iff h b x).1 (e.domain _ _ hx)
    exact ⟨⟨i, hi⟩, hx⟩
  choose f hf using index
  have inj : Function.Injective f := by
    intro i j he
    have hi := hf i
    rw [he] at hi
    exact Nat.cast_injective (R := Ordinal.{u}) ((point_eq h _ _).1 (e.single _ _ _ hi (hf j)))
  by_contra! lt
  have : Finite (Set.Iio δ) := finite_Iio_of_lt_omega0 lt
  exact Infinite.not_finite (Finite.of_injective f inj)

theorem omega_le_theta (h : IsSuccLimit β) : ω ≤ theta β :=
  omega_le_of_list h (theta_spec h (names h))

theorem theta_mCardinal (h : IsSuccLimit β) (l : CofBelow β) : MCardinal β (theta β) := by
  refine ⟨(theta_le h (names h)).trans_lt (l.proper h), ?_⟩
  rintro δ hd ⟨g, hg, inj⟩
  have z := omega0_pos.trans_le (omega_le_theta h)
  have m := hg.inverse_internal h inj z
  apply hd.not_ge
  apply theta_min
  apply m.native.toStrict.pull_list h _ (theta_spec h (names h))
  exact fun j hj => ⟨g j, hg.maps _ hj, InternalMap.inverse_left inj hj⟩

theorem theta_limit (h : IsSuccLimit β) (l : CofBelow β) : IsSuccLimit (theta β) :=
  (theta_mCardinal h l).isSuccLimit h (omega_le_theta h)

end OrdinalRecursion
