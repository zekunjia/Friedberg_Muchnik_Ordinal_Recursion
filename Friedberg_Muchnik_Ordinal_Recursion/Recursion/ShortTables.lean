module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Rules
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.ShortNames

@[expose] public section

namespace OrdinalRecursion
open Order Ordinal ZFSet Decision

universe u
variable {β δ ρ : Ordinal.{u}} {P B D : Obj β → Obj β → Prop}
  {f : Ordinal.{u} → Ordinal.{u}} {d p A C : Obj β}

theorem InternalMap.table (h : IsSuccLimit β) (m : InternalMap β δ ρ f) :
    ∃ G : Obj β, RelationOn (point h m.dom) (point h m.cod) G ∧
      ∀ x y, RowAt G x y ↔ Graph δ f x y := by
  obtain ⟨G, g⟩ := m.graph
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, e⟩ := (g _).1 hz
    exact ⟨point h (hi.trans m.dom), (point_mem h _ _).2 hi,
      point h ((m.maps i hi).trans m.cod), (point_mem h _ _).2 (m.maps i hi), Subtype.ext e⟩
  · intro x y
    unfold RowAt Mem
    rw [Eval.pair_val, g]
    constructor
    · rintro ⟨i, hi, he⟩
      obtain ⟨a, b⟩ := pair_inj.mp he
      exact ⟨i, hi, a.symm, b.symm⟩
    · rintro ⟨i, hi, ha, hb⟩
      exact ⟨i, hi, pair_inj.mpr ⟨ha.symm, hb.symm⟩⟩

namespace TableCheck

def Covered (d p A : Obj β) : Prop :=
  ∀ x, Mem x d → ∃ y, Mem y p ∧ RowAt A x y

def Mismatch (B D : Obj β → Obj β → Prop) (x y k : Obj β) : Prop :=
  B x k ∨ ∃ z, D k z ∧ z ≠ y

def Failure (B D : Obj β → Obj β → Prop) (A C : Obj β) : Prop :=
  ∃ x y k, RowAt A x y ∧ RowAt C x k ∧ Mismatch B D x y k

def Fits (B D : Obj β → Obj β → Prop) (d p A C : Obj β) : Prop :=
  (RelationOn d p A ∧ RelationOn d p C ∧ Covered d p A ∧ Covered d p C) ∧ ¬ Failure B D A C

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {u₁ u₂ u₃ u₄ : Γ → Obj β}

theorem covered_bounded (hd : Term v u₁) (hp : Term v u₂) (ha : Term v u₃) :
    Bounded Mem v (fun w => Covered (u₁ w) (u₂ w) (u₃ w)) :=
  .ball hd (hp.lift.simple.bex (.rowAt ha.lift.lift (Term.last (v := v)).lift .last))

theorem mismatch_native (h : IsSuccLimit β) (c : ValueCertificate P B D) :
    Native3 Mem (Mismatch B D) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 3
  exact (c.bad.apply (t 0) (t 2)).disj (((c.read.apply (t 2).lift .last).conj
    (.matrix (.neg (.eq .last (t 1).lift)))).ex)

theorem failure_native (h : IsSuccLimit β) (c : ValueCertificate P B D)
    (ha : Term v u₃) (hc : Term v u₄) :
    SigmaOne Mem v (fun w => Failure B D (u₃ w) (u₄ w)) := by
  have x := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have a := Bounded.rowAt ha.lift.lift.lift x.lift.lift y.lift
  have b := Bounded.rowAt hc.lift.lift.lift x.lift.lift .last
  exact ((SigmaOne.matrix a).conj ((SigmaOne.matrix b).conj
    ((mismatch_native h c).apply x.lift.lift y.lift .last))).ex.ex.ex

theorem rejection (h : IsSuccLimit β) (c : ValueCertificate P B D)
    (hd : Term v u₁) (hp : Term v u₂) (ha : Term v u₃) (hc : Term v u₄) :
    SigmaOne Mem v (fun w => ¬ Fits B D (u₁ w) (u₂ w) (u₃ w) (u₄ w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have good := (bounded_relationOn hd hp ha).conj ((bounded_relationOn hd hp hc).conj
    ((covered_bounded hd hp ha).conj (covered_bounded hd hp hc)))
  refine ((SigmaOne.matrix good.neg).disj (failure_native h c ha hc)).congr ?_
  intro w
  simp only [Fits, not_and_or, not_not]

theorem Fits.value (c : ValueCertificate P B D) (v : Fits B D d p A C)
    {x y : Obj β} (r : RowAt A x y) : P x y := by
  have hx := (v.1.1.row r).1
  obtain ⟨k, _, s⟩ := v.1.2.2.2 x hx
  have ok : ¬ B x k := fun bad => v.2 ⟨x, y, k, r, s, .inl bad⟩
  obtain ⟨z, dz⟩ := c.decodes x k ok
  have zy : z = y := Classical.byContradiction fun ne => v.2 ⟨x, y, k, r, s, .inr ⟨z, dz, ne⟩⟩
  exact zy ▸ c.sound x k z ok dz

theorem Fits.witness (v : Fits B D d p A C)
    {x k : Obj β} (r : RowAt C x k) : ¬ B x k := by
  have hx := (v.1.2.1.row r).1
  obtain ⟨y, _, s⟩ := v.1.2.2.1 x hx
  exact fun bad => v.2 ⟨x, y, k, s, r, .inl bad⟩

theorem Fits.exact (c : ValueCertificate P B D) (v : Fits B D d p A C)
    (t : FunctionalOn P d) (x y : Obj β) :
    RowAt A x y ↔ Mem x d ∧ P x y := by
  refine ⟨fun r => ⟨(v.1.1.row r).1, v.value c r⟩, ?_⟩
  rintro ⟨hx, py⟩
  obtain ⟨z, _, hz⟩ := v.1.2.2.1 x hx
  exact (t x hx).unique (v.value c hz) py ▸ hz

theorem Fits.unique (c : ValueCertificate P B D) (v : Fits B D d p A C)
    {A' C' : Obj β} (v' : Fits B D d p A' C') (t : FunctionalOn P d) :
    A = A' ∧ C = C' := by
  constructor
  · rw [← v.1.1.cut_eq, ← v'.1.1.cut_eq]
    exact cut_eq fun x _ y => (v.exact c t x y).trans (v'.exact c t x y).symm
  · rw [← v.1.2.1.cut_eq, ← v'.1.2.1.cut_eq]
    apply cut_eq
    intro x hx k
    have u := c.exists_unique x (t x hx).exists
    obtain ⟨a, _, ga⟩ := v.1.2.2.2 _ hx
    obtain ⟨b, _, gb⟩ := v'.1.2.2.2 _ hx
    exact ⟨fun r => u.unique (v'.witness gb) (v.witness r) ▸ gb,
      fun r => u.unique (v.witness ga) (v'.witness r) ▸ ga⟩

theorem exists_tables (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < kappa β)
    (g : StrictMap β (kappa β) (projectum β) f)
    (c : ValueCertificate (Graph (kappa β) f) B D) :
    ∃ A C, Fits B D (point h (hd.trans_le g.dom)) (point h (l.proper h)) A C := by
  have d := hd.trans_le g.dom
  have t : TotalOn δ (@Graph β (kappa β) f) :=
    fun x hx => g.total h x (toZFSet_subset_toZFSet_iff.2 hd.le hx)
  have nf := c.named_native h l hd t
  obtain ⟨q, mq, rq⟩ := graph_of_total h d.le (projectum_le h)
    (fun _ _ (r : ValueCertificate.Named δ B _ _) => r.1)
    (fun _ _ r => c.domain _ _ r.2) (c.named_total t)
  have nm : NativeMap β δ (projectum β) q := ⟨d.le, projectum_le h, mq, rq ▸ nf⟩
  obtain ⟨A, ca, ra⟩ := ((g.restrict h hd.le).internal_short h l hd).table h
  obtain ⟨C, cc, rc⟩ := (nm.internal_short h l hd).table h
  rw [← rq] at rc
  refine ⟨A, C, ⟨ca, cc, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (cut_iff h d.le x).1 hx
    have mi := g.maps _ (hi.trans hd)
    exact ⟨point h (mi.trans_le g.cod), (cut_point h _).2 mi,
      (ra _ _).2 ⟨i, hi, rfl, rfl⟩⟩
  · intro x hx
    obtain ⟨k, s, _⟩ := c.named_total t x hx
    exact ⟨k, c.domain _ _ s.2, (rc _ _).2 s⟩
  · rintro ⟨x, y, k, a, b, bad⟩
    obtain ⟨i, hi, eq, ey⟩ := (ra _ _).1 a
    have py : Graph (kappa β) f x y := ⟨i, hi.trans hd, eq, ey⟩
    have ok := ((rc _ _).1 b).2
    rcases bad with no | ⟨z, dz, ne⟩
    · exact ok no
    · exact ne ((t x (ca.row a).1).unique (c.sound _ _ _ ok dz) py)

end TableCheck
end OrdinalRecursion
