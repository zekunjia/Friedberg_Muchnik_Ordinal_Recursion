module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Small

namespace OrdinalRecursion.AlephOmegaOne.Indices

@[expose] public section

open Order Ordinal Cardinal ZFSet

universe u

variable {β α δ γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

noncomputable def space (h : IsSuccLimit β) (lt : top < β) : Obj β :=
  ⟨S top, by rw [← C_eq_S top_limit]; exact (C_mem_S h).mpr lt⟩

theorem tables (v : Constructible.{u}) (h : IsSuccLimit β) (lt : top < β)
    (ha : α < top) (hd : δ < top) (maps : ∀ i < α, f i < δ) :
    ∃ G : Obj β, Mem G (space h lt) ∧
      ∀ z : ZFSet.{u}, z ∈ G.val ↔ ∃ i < α, z = ZFSet.pair i.toZFSet (f i).toZFSet := by
  let G := ZFSet.range fun i : Set.Iio α => ZFSet.pair i.val.toZFSet (f i).toZFSet
  have row (z : ZFSet.{u}) : z ∈ G ↔ ∃ i < α, z = ZFSet.pair i.toZFSet (f i).toZFSet := by
    unfold G
    rw [mem_range]
    exact ⟨fun ⟨i, r⟩ => ⟨i, i.property, r.symm⟩, fun ⟨i, m, r⟩ => ⟨⟨i, m⟩, r.symm⟩⟩
  obtain ⟨j, hj, b⟩ := cut_cofinal (max_lt ha hd)
  have g : G ∈ S top := by
    apply small v (cut_limit j) (cut_lt_top.mpr hj)
    intro z hz
    obtain ⟨i, m, rfl⟩ := (row z).mp hz
    exact pair_mem_S ((toZFSet_mem_S (cut_limit j)).mpr (m.trans (max_lt_iff.mp b).1))
      ((toZFSet_mem_S (cut_limit j)).mpr ((maps i m).trans (max_lt_iff.mp b).2))
  exact ⟨⟨G, S_mono lt.le g⟩, g, row⟩

theorem injection_iff (v : Constructible.{u}) (h : IsSuccLimit β) (lt : top < β)
    (ha : α < top) (hd : δ < top) :
    (∃ G, Mem G (space h lt) ∧ InjectionTable (point h (ha.trans lt))
      (point h (hd.trans lt)) G) ↔ α.card ≤ δ.card := by
  constructor
  · rintro ⟨G, _, r⟩
    obtain ⟨f, hf, inj⟩ := r.target h (ha.trans lt) (hd.trans lt)
    exact AlephHeight.card_le hf.maps inj
  · intro le
    have mk : #(Set.Iio α) ≤ #(Set.Iio δ) := by
      rwa [cardinalMk_Iio, cardinalMk_Iio, Cardinal.lift_le]
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp mk
    let f (i : Ordinal.{u}) := if m : i < α then (e ⟨i, m⟩).val else 0
    have val (i) (m : i < α) : f i = (e ⟨i, m⟩).val := dite_eq_left m
    have maps (i) (m : i < α) : f i < δ := by rw [val i m]; exact (e _).property
    have inj : Set.InjOn f (Set.Iio α) := by
      intro i mi j mj h
      rw [val i mi, val j mj] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
    obtain ⟨G, m, g⟩ := tables v h lt ha hd maps
    have hf : InternalMap β α δ f := ⟨ha.trans lt, hd.trans lt, maps, G, g⟩
    exact ⟨G, m, InjectionTable.of_graph h hf inj g⟩

def InfiniteCard (h : IsSuccLimit β) (lt : top < β) (x : Obj β) : Prop :=
  Cut top x ∧ ¬ Cut ω x ∧
    ∀ y, Mem y x → ∀ G, Mem G (space h lt) → ¬ InjectionTable x y G

theorem bounded_card (h : IsSuccLimit β) (lt : top < β)
    {Γ : Type (u + 1)} {s : Scope Γ (Obj β)} {x : Γ → Obj β}
    (hx : Term s x) : Bounded Mem s (fun w => InfiniteCard h lt (x w)) := by
  have y := Term.last (v := s)
  exact (Bounded.cut h lt.le hx).conj ((Bounded.cut h (omega0_le_of_isSuccLimit h) hx).neg.conj
    (.ball hx (.ball (.param (space h lt)) (Bounded.injectionTable hx.lift.lift y.lift .last).neg)))

theorem infinite_card_point (v : Constructible.{u}) (h : IsSuccLimit β) (lt : top < β)
    (ha : α < top) :
    InfiniteCard h lt (point h (ha.trans lt)) ↔ ∃ j, α = cut j := by
  constructor
  · rintro ⟨_, w, no⟩
    have eq : α.card.ord = α := by
      apply (ord_card_le α).eq_or_lt.resolve_right
      intro m
      obtain ⟨G, g, inj⟩ := (injection_iff v h lt ha (m.trans ha)).mpr (by rw [card_ord])
      exact no _ ((point_mem h _ _).mpr m) G g inj
    have le := le_of_not_gt ((cut_point h _).not.mp w)
    obtain ⟨j, a⟩ := mem_range_aleph_iff.mpr (aleph0_le_card.mpr le)
    exact ⟨j, eq.symm.trans (congrArg Cardinal.ord a.symm)⟩
  · rintro ⟨j, rfl⟩
    refine ⟨(cut_point h _).mpr ha, (cut_point h _).not.mpr
      (not_lt_of_ge (omega0_le_ord.mpr (aleph0_le_aleph j))), ?_⟩
    intro y my G g inj
    obtain ⟨δ, hd, rfl⟩ := (cut_iff h (ha.trans lt).le y).mp my
    have le := (injection_iff v h lt ha (hd.trans ha)).mp ⟨G, g, inj⟩
    rw [cut, card_ord] at le
    exact hd.not_ge (ord_le.mpr le)

theorem infinite_card_iff (v : Constructible.{u}) (h : IsSuccLimit β) (lt : top < β)
    {x : Obj β} : InfiniteCard h lt x ↔ ∃ j < ω₁, (cut j).toZFSet = x.val := by
  constructor
  · intro r
    obtain ⟨α, ha, rfl⟩ := (cut_iff h lt.le x).mp r.1
    obtain ⟨j, rfl⟩ := (infinite_card_point v h lt ha).mp r
    exact ⟨j, cut_lt_top.mp ha, rfl⟩
  · rintro ⟨j, hj, e⟩
    have m := cut_lt_top.mpr hj
    rw [show x = point h (m.trans lt) from Subtype.ext e.symm]
    exact (infinite_card_point v h lt m).mpr ⟨j, rfl⟩

end

end OrdinalRecursion.AlephOmegaOne.Indices
