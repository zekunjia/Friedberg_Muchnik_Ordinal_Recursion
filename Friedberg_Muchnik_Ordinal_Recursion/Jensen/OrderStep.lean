module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.OrderCode

namespace OrdinalRecursion.OrderCode

@[expose] public section

universe u

open ZFSet RudExpr

variable {R S T D : ZFSet.{u}} {x y z : ZFSet.{u}}

structure WellOrdered (D : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) : Prop where
  anti : ∀ ⦃x y⦄, x ∈ D → y ∈ D → r x y → r y x → x = y
  least : ∀ p : ZFSet.{u} → Prop, (∃ x ∈ D, p x) →
    ∃ x ∈ D, p x ∧ ∀ y ∈ D, p y → r x y

structure Ordered (R : ZFSet.{u}) : Prop extends
    WellOrdered (carrier R) (fun x y => ZFSet.pair x y ∈ R) where
  ends : ∀ ⦃x y⦄, ZFSet.pair x y ∈ R → x ∈ carrier R ∧ y ∈ carrier R

structure Initial (R S : ZFSet.{u}) : Prop where
  subset : R ⊆ S
  previous : ∀ ⦃x y⦄, y ∈ carrier R → ZFSet.pair x y ∈ S → ZFSet.pair x y ∈ R

theorem carrier_mono (h : R ⊆ S) : carrier R ⊆ carrier S :=
  fun _ hx => mem_carrier.mpr (h (mem_carrier.mp hx))

theorem Initial.refl (R : ZFSet.{u}) : Initial R R :=
  ⟨le_rfl, fun _ _ _ h => h⟩

theorem Initial.trans (h : Initial R S) (g : Initial S T) : Initial R T :=
  ⟨fun _ hx => g.subset (h.subset hx),
   fun _ _ hy hx => h.previous hy (g.previous (carrier_mono h.subset hy) hx)⟩

theorem Ordered.antisymm (h : Ordered R) (h₁ : ZFSet.pair x y ∈ R)
    (h₂ : ZFSet.pair y x ∈ R) : x = y :=
  h.anti (h.ends h₁).1 (h.ends h₁).2 h₁ h₂

theorem Ordered.total (h : Ordered R) (hx : x ∈ carrier R) (hy : y ∈ carrier R) :
    ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R := by
  obtain ⟨t, _, ht, hl⟩ := h.least (fun t => t = x ∨ t = y) ⟨_, hx, .inl rfl⟩
  rcases ht with rfl | rfl
  · exact .inl (hl _ hy (.inr rfl))
  · exact .inr (hl _ hx (.inl rfl))

theorem Ordered.trans (h : Ordered R) (hx : ZFSet.pair x y ∈ R)
    (hy : ZFSet.pair y z ∈ R) : ZFSet.pair x z ∈ R := by
  obtain ⟨t, _, ht, hl⟩ := h.least (fun t => t = x ∨ t = y ∨ t = z)
    ⟨_, (h.ends hx).1, .inl rfl⟩
  have h₁ := hl _ (h.ends hx).1 (.inl rfl)
  have h₂ := hl _ (h.ends hx).2 (.inr (.inl rfl))
  have h₃ := hl _ (h.ends hy).2 (.inr (.inr rfl))
  rcases ht with rfl | rfl | rfl
  · exact h₃
  · exact (h.antisymm hx h₁).symm ▸ hy
  · exact h.antisymm hy h₂ ▸ hx

theorem Ordered.lex_least (h : Ordered R) (p : ZFSet.{u} → ZFSet.{u} → Prop)
    (hp : ∃ i ∈ carrier R, ∃ j ∈ carrier R, p i j) :
    ∃ i ∈ carrier R, ∃ j ∈ carrier R, p i j ∧
      ∀ k ∈ carrier R, ∀ l ∈ carrier R, p k l → Lex R i j k l := by
  obtain ⟨i, hi, hj, h₁⟩ := h.least (fun i => ∃ j ∈ carrier R, p i j) hp
  obtain ⟨j, hj, hp', h₂⟩ := h.least (p i) hj
  refine ⟨i, hi, j, hj, hp', ?_⟩
  intro k hk l hl hkl
  exact ⟨h₁ k hk ⟨l, hl, hkl⟩, fun hik => h₂ l hl (hik.symm ▸ hkl)⟩

theorem Ordered.fresh_order (h : Ordered R) (op : RudExpr 2) :
    WellOrdered (fresh op R) (Describes op R) := by
  constructor
  · rintro x y _ _ ⟨i, hi, j, hj, rfl, h₁⟩ ⟨k, hk, l, hl, rfl, h₂⟩
    have a := h₁ k hk l hl rfl
    have b := h₂ i hi j hj rfl
    have he := h.antisymm a.1 b.1
    subst k
    have he := h.antisymm (a.2 rfl) (b.2 rfl)
    subst l
    rfl
  · rintro p ⟨x, hx, hp⟩
    obtain ⟨i, hi, j, hj, he⟩ := (mem_fresh.mp hx).1
    let q := fun i j => op.eval ![i, j] ∈ fresh op R ∧ p (op.eval ![i, j])
    obtain ⟨a, ha, b, hb, hq, hm⟩ := h.lex_least q
      ⟨i, hi, j, hj, he ▸ hx, he ▸ hp⟩
    refine ⟨_, hq.1, hq.2, fun y hy hy' => ⟨a, ha, b, hb, rfl, ?_⟩⟩
    rintro k hk l hl rfl
    exact hm k hk l hl ⟨hy, hy'⟩

private theorem append (h : Ordered R) (hs : R ⊆ S) {r : ZFSet.{u} → ZFSet.{u} → Prop}
    (hd : WellOrdered D r) (dis : ∀ x ∈ D, x ∉ carrier R)
    (spec : ∀ x y, ZFSet.pair x y ∈ S ↔ ZFSet.pair x y ∈ R ∨
      x ∈ carrier R ∧ y ∈ D ∨ x ∈ D ∧ y ∈ D ∧ r x y) :
    Ordered S ∧ Initial R S ∧ carrier S = carrier R ∪ D := by
  have hc : carrier S = carrier R ∪ D := by
    ext x
    rw [mem_carrier, spec, mem_union]
    constructor
    · rintro (hm | ⟨hx, _⟩ | ⟨hx, _⟩)
      · exact .inl (mem_carrier.mpr hm)
      · exact .inl hx
      · exact .inr hx
    · rintro (hx | hx)
      · exact .inl (mem_carrier.mp hx)
      · obtain ⟨_, _, rfl, hm⟩ := hd.least (· = x) ⟨_, hx, rfl⟩
        exact .inr (.inr ⟨hx, hx, hm _ hx rfl⟩)
  have initial : Initial R S := by
    refine ⟨hs, ?_⟩
    intro x y hy hm
    rcases (spec _ _).mp hm with he | ⟨_, h'⟩ | ⟨_, h', _⟩
    · exact he
    · exact (dis _ h' hy).elim
    · exact (dis _ h' hy).elim
  refine ⟨?_, initial, hc⟩
  constructor
  · constructor
    · intro x y hx hy hxy hyx
      by_cases h₁ : x ∈ carrier R
      · have a := initial.previous h₁ hyx
        exact h.antisymm (initial.previous (h.ends a).1 hxy) a
      by_cases h₂ : y ∈ carrier R
      · exact (h₁ (h.ends (initial.previous h₂ hxy)).1).elim
      have extract : ∀ {a b}, a ∉ carrier R → ZFSet.pair a b ∈ S → a ∈ D ∧ b ∈ D ∧ r a b := by
        intro a b ha hab
        rcases (spec _ _).mp hab with h' | ⟨h', _⟩ | h'
        · exact (ha (h.ends h').1).elim
        · exact (ha h').elim
        · exact h'
      have a := extract h₁ hxy
      exact hd.anti a.1 a.2.1 a.2.2 (extract h₂ hyx).2.2
    · intro p hp
      rw [hc] at hp ⊢
      by_cases ho : ∃ x ∈ carrier R, p x
      · obtain ⟨x, hx, hp, hl⟩ := h.least p ho
        refine ⟨x, mem_union.mpr (.inl hx), hp, ?_⟩
        intro y hy hpy
        rcases mem_union.mp hy with hy | hy
        · exact hs (hl y hy hpy)
        · exact (spec _ _).mpr (.inr (.inl ⟨hx, hy⟩))
      have hn : ∀ y ∈ carrier R ∪ D, p y → y ∈ D := by
        intro y hy hpy
        exact (mem_union.mp hy).resolve_left fun h' => ho ⟨y, h', hpy⟩
      obtain ⟨w, hw, hp⟩ := hp
      obtain ⟨x, hx, hp, hl⟩ := hd.least p ⟨w, hn w hw hp, hp⟩
      refine ⟨x, mem_union.mpr (.inr hx), hp, ?_⟩
      intro y hy hpy
      exact (spec _ _).mpr (.inr (.inr ⟨hx, hn y hy hpy, hl y (hn y hy hpy) hpy⟩))
  · intro x y hxy
    rw [hc, mem_union, mem_union]
    rcases (spec _ _).mp hxy with he | ⟨hx, hy⟩ | ⟨hx, hy, _⟩
    · exact ⟨.inl (h.ends he).1, .inl (h.ends he).2⟩
    · exact ⟨.inl hx, .inr hy⟩
    · exact ⟨.inr hx, .inr hy⟩

theorem Ordered.top (h : Ordered R) :
    Ordered (appendTop.run R) ∧ Initial R (appendTop.run R) ∧
    carrier (appendTop.run R) = carrier R ∪ {carrier R} := by
  have hs : R ⊆ appendTop.run R := by
    rw [appendTop, run, eval_join]
    exact fun _ hx => mem_union.mpr (.inl hx)
  have ho : WellOrdered ({carrier R} : ZFSet) (fun _ _ => True) := by
    constructor
    · exact fun _ _ hx hy _ _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    · rintro p ⟨x, hx, hp⟩
      exact ⟨x, hx, hp, fun _ _ _ => trivial⟩
  refine append h hs ho ?_ ?_
  · intro x hx
    rw [mem_singleton.mp hx]
    exact mem_irrefl _
  · intro x y
    rw [mem_appendTop, mem_singleton, mem_singleton]
    tauto

theorem Ordered.image (h : Ordered R) (op : RudExpr 2) :
    Ordered ((appendImage op).run R) ∧ Initial R ((appendImage op).run R) ∧
    carrier ((appendImage op).run R) = carrier R ∪ fresh op R := by
  have hs : R ⊆ (appendImage op).run R := by
    rw [appendImage, run, eval_join]
    exact fun _ hx => mem_union.mpr (.inl hx)
  exact append h hs (h.fresh_order op) (fun _ hx => (mem_fresh.mp hx).2)
    (fun _ _ => mem_appendImage)

end

end OrdinalRecursion.OrderCode
