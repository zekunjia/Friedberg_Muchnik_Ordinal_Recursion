module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Witness
public import Friedberg_Muchnik_Ordinal_Recursion.Eval.Certificates
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Order

namespace OrdinalRecursion

@[expose] public section

universe u

open ZFSet Order Ordinal

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x y : Γ → Obj β}

namespace OrderCode

def sectionCode : RudExpr 2 :=
  .overPairs (.var 0) (.ifEq (.var 0) (.var 3) (.sing (.var 1)))

noncomputable def initialPart (r x : Obj β) : Obj β := sectionCode.evalObj ![r, x]

theorem mem_initialPart {r x y : Obj β} :
    Mem y (initialPart r x) ↔ ZFSet.pair y.val x.val ∈ r.val := by
  simp only [Mem, initialPart, RudExpr.evalObj, sectionCode, RudExpr.mem_overPairs,
    RudExpr.mem_ifEq, RudExpr.eval_sing, mem_singleton]
  constructor
  · rintro ⟨a, b, hp, he, hy⟩
    change b = x.val at he
    change y.val = a at hy
    subst a b
    exact hp
  · exact fun h => ⟨y.val, x.val, h, rfl, rfl⟩

theorem simple_initialPart (hx : Simple v x) (hy : Simple v y) :
    Simple v (fun w => initialPart (x w) (y w)) :=
  Eval.simple_binary _ hx hy

def Segment (x r : Obj β) : Prop :=
  ∃ i : Obj β, Auxiliary.At advance i r ∧ Mem (Eval.pair x x) r

theorem segment_native (hx : Term v x) (hy : Term v y) :
    SigmaOne Mem v (fun w => Segment (x w) (y w)) := by
  exact ((Auxiliary.at_native advance .last hy.lift).conj
    (.matrix ((Eval.simple_pair hx.lift.simple hx.lift.simple).mem hy.lift.simple))).ex

theorem segment_iff (h : IsSuccLimit β) {x r : Obj β} :
    Segment x r ↔ ∃ ν < β, r.val = graph ν ∧ x.val ∈ carrier (graph ν) := by
  constructor
  · rintro ⟨i, hi, hm⟩
    obtain ⟨ν, hν, _, hr⟩ := (Auxiliary.at_iff advance h).mp hi
    change r.val = graph ν at hr
    change ZFSet.pair x.val x.val ∈ r.val at hm
    rw [hr] at hm
    exact ⟨ν, hν, hr, mem_carrier.mpr hm⟩
  · rintro ⟨ν, hν, hr, hm⟩
    refine ⟨point h hν, (Auxiliary.at_iff advance h).mpr ⟨ν, hν, rfl, hr⟩, ?_⟩
    change ZFSet.pair x.val x.val ∈ r.val
    rw [hr]
    exact mem_carrier.mp hm

theorem segment_exists (h : IsSuccLimit β) (x : Obj β) : ∃ r, Segment x r := by
  obtain ⟨ν, hν, hx⟩ := exists_order_segment h x
  exact ⟨⟨_, graph_mem_S h hν⟩, (segment_iff h).mpr ⟨ν, hν, rfl, hx⟩⟩

theorem segment_spec (h : IsSuccLimit β) {x r : Obj β} (hr : Segment x r) (y : Obj β) :
    Mem y (initialPart r x) ↔ ZFSet.pair y.val x.val ∈ graph β := by
  obtain ⟨ν, hν, he, hx⟩ := (segment_iff h).mp hr
  rw [mem_initialPart, he]
  exact ⟨fun hm => graph_mono hν.le hm, (graph_initial hν.le).previous hx⟩

def Minimal (p : Γ × Obj β → Prop) (w : Γ) (x : Obj β) : Prop :=
  p (w, x) ∧ ∃ r, Segment x r ∧ ∀ y, Mem y (initialPart r x) → ¬p (w, y) ∨ y = x

theorem minimal_native {p : Γ × Obj β → Prop} (hp : Bounded Mem (Bind v) p) :
    SigmaOne Mem (Bind v) (fun w => Minimal p w.1 w.2) := by
  have h₁ := Term.last (v := v)
  have h₂ := Term.last (v := Bind v)
  have hq : Bounded Mem (Bind (Bind (Bind v))) (fun w => p (w.1.1.1, w.2)) := by
    apply hp.subst (f := fun w : ((Γ × Obj β) × Obj β) × Obj β => (w.1.1.1, w.2))
    intro _ ht
    cases ht with
    | last => exact .last
    | prev h => exact (Term.var h).lift.lift.lift
  have hm := (simple_initialPart h₂.simple h₁.lift.simple).ball
    (hq.neg.disj (.eq .last h₁.lift.lift))
  exact (SigmaOne.matrix hp).conj ((segment_native h₁.lift h₂).conj (.matrix hm)).ex

theorem minimal_iff (h : IsSuccLimit β) {p : Γ × Obj β → Prop} {w : Γ} {x : Obj β} :
    Minimal p w x ↔ p (w, x) ∧ ∀ y, p (w, y) → ZFSet.pair x.val y.val ∈ graph β := by
  constructor
  · rintro ⟨hp, r, hr, hm⟩
    refine ⟨hp, fun y hy => ?_⟩
    have ho := graph_ordered β
    rcases ho.total ((mem_domain_iff h).mpr x.property) ((mem_domain_iff h).mpr y.property)
      with hle | hge
    · exact hle
    · have he := (hm y ((segment_spec h hr y).mpr hge)).resolve_left (not_not.mpr hy)
      subst y
      exact hge
  · rintro ⟨hp, hl⟩
    obtain ⟨r, hr⟩ := segment_exists h x
    refine ⟨hp, r, hr, fun y hy => or_iff_not_imp_left.mpr ?_⟩
    intro hpy
    exact Subtype.ext ((graph_ordered β).antisymm ((segment_spec h hr y).mp hy)
      (hl y (not_not.mp hpy)))

theorem minimal_unique (h : IsSuccLimit β) {p : Γ × Obj β → Prop} {w : Γ}
    {x y : Obj β} (hx : Minimal p w x) (hy : Minimal p w y) : x = y := by
  obtain ⟨hx, h₁⟩ := (minimal_iff h).mp hx
  obtain ⟨hy, h₂⟩ := (minimal_iff h).mp hy
  exact Subtype.ext ((graph_ordered β).antisymm (h₁ y hy) (h₂ x hx))

def Paired (p : (Γ × Obj β) × Obj β → Prop) (w : Γ × Obj β) : Prop :=
  ∃ y z, Eval.pair y z = w.2 ∧ p ((w.1, y), z)

private def componentsCode : RudExpr 1 := .union₀ (.var 0)

private noncomputable def components (x : Obj β) : Obj β :=
  componentsCode.evalObj (fun _ => x)

private theorem components_simple (hx : Term v x) :
    Simple v (fun w => components (x w)) :=
  componentsCode.simple (a := fun w _ => x w) (fun _ => hx.simple)

private theorem mem_components (a x : Obj β) :
    Mem a (components x) ↔ a.val ∈ ⋃₀ x.val := by
  simp only [Mem, components, RudExpr.evalObj, componentsCode, RudExpr.eval_union₀]
  rfl

theorem paired_bounded {p : (Γ × Obj β) × Obj β → Prop}
    (hp : Bounded Mem (Bind (Bind v)) p) : Bounded Mem (Bind v) (Paired p) := by
  have t := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have hq := hp.subst (Subst.bind (Subst.bind
    (show Subst v (Bind v) Prod.fst from fun ht => .var (.prev ht))))
  have he := (Eval.simple_pair y.lift.simple Term.last.simple).eq t.lift.lift.simple
  apply ((components_simple t).bex ((components_simple t.lift).bex (he.conj hq))).congr
  intro w
  constructor
  · rintro ⟨a, _, b, _, hab, hp⟩
    exact ⟨a, b, hab, hp⟩
  · rintro ⟨a, b, hab, hp⟩
    refine ⟨a, ?_, b, ?_, hab, hp⟩
    · rw [mem_components, ← hab]
      exact mem_sUnion_of_mem (mem_pair.mpr (.inl rfl)) (mem_pair.mpr (.inr rfl))
    · change Mem b (components w.2)
      rw [mem_components, ← hab]
      exact mem_sUnion_of_mem (mem_pair.mpr (.inr rfl)) (mem_pair.mpr (.inr rfl))

def Selected (p : (Γ × Obj β) × Obj β → Prop) (w : Γ) (y : Obj β) : Prop :=
  ∃ z, Minimal (Paired p) w (Eval.pair y z)

theorem selected_native {p : (Γ × Obj β) × Obj β → Prop}
    (hp : Bounded Mem (Bind (Bind v)) p) :
    SigmaOne Mem (Bind v) (fun w => Selected p w.1 w.2) := by
  refine SigmaOne.ex (p := fun w : (Γ × Obj β) × Obj β =>
    Minimal (Paired p) w.1.1 (Eval.pair w.1.2 w.2)) ?_
  apply (minimal_native (paired_bounded hp)).subst_simple
    (f := fun w : (Γ × Obj β) × Obj β => (w.1.1, Eval.pair w.1.2 w.2))
  intro _ ht
  cases ht with
  | last => exact Eval.simple_pair (Term.last (v := v)).lift.simple Term.last.simple
  | prev h => exact (Term.var h).lift.lift.simple

end OrderCode

open OrderCode

theorem SigmaOne.uniformize {R : Γ → Obj β → Prop} (hβ : IsSuccLimit β)
    (hr : SigmaOne Mem (Bind v) (fun w => R w.1 w.2)) :
    ∃ F : Γ → Obj β → Prop, SigmaOne Mem (Bind v) (fun w => F w.1 w.2) ∧
      (∀ x y, F x y → R x y) ∧
      (∀ x y z, F x y → F x z → y = z) ∧
      ∀ x, (∃ y, R x y) → ∃ y, F x y := by
  obtain ⟨p, hp, he⟩ := SigmaOne.packed hβ hr
  refine ⟨Selected p, selected_native hp, ?_, ?_, ?_⟩
  · rintro w y ⟨z, hz⟩
    obtain ⟨a, b, hab, hp⟩ := hz.1
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp hab
    exact (he (w, _)).mpr ⟨_, hp⟩
  · rintro w y y' ⟨z, hz⟩ ⟨z', hz'⟩
    exact (Eval.pair_eq.mp (minimal_unique hβ hz hz')).1
  · rintro w ⟨y, hy⟩
    obtain ⟨z, hz⟩ := (he (w, y)).mp hy
    obtain ⟨t, ht, hm⟩ := OrderCode.least hβ (fun t => Paired p (w, t))
      ⟨Eval.pair y z, y, z, rfl, hz⟩
    have ht' : Minimal (Paired p) w t := (minimal_iff hβ).mpr ⟨ht, hm⟩
    obtain ⟨a, b, hpair, _⟩ := ht
    change Eval.pair a b = t at hpair
    subst t
    exact ⟨a, b, ht'⟩

theorem Native2.uniformize {R : Obj β → Obj β → Prop} (hβ : IsSuccLimit β)
    (hr : Native2 Mem R) :
    ∃ F, Native2 Mem F ∧
      (∀ x y, F x y → R x y) ∧
      (∀ x y z, F x y → F x z → y = z) ∧
      ∀ x, (∃ y, R x y) → ∃ y, F x y := by
  obtain ⟨F, hF, hsub, hsingle, hdom⟩ := SigmaOne.uniformize (v := coords 1)
    (R := fun w y => R (w 0) y) hβ (hr.apply (Term.coord (0 : Fin 1)).lift .last)
  refine ⟨fun x y => F ![x] y, ?_, fun x => hsub ![x], fun x => hsingle ![x],
    fun x => hdom ![x]⟩
  refine hF.subst (f := fun w : Fin 2 → Obj β => (![w 0], w 1)) ?_
  intro _ ht
  cases ht with
  | last => exact .coord 1
  | prev h =>
    obtain ⟨i, rfl⟩ := h
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact .coord 0

end

end OrdinalRecursion
