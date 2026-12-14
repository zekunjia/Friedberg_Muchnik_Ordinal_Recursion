module

public import Friedberg_Muchnik_Ordinal_Recursion.CheckingDelay

namespace OrdinalRecursion.Outer

@[expose] public section

open Order Ordinal ZFSet Pairing

universe u

variable {β σ μ τ : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}

structure Supply (β σ μ : Ordinal.{u}) : Prop where
  card : MCardinal β σ
  previous : MCardinal β μ
  infinite : ω ≤ μ
  smaller : μ < σ
  bound : σ ≤ projectum β
  inside : ∀ y < σ, ∃ γ < σ, IsSuccLimit γ ∧ y < γ ∧ μ < γ ∧ InternalTarget γ y μ

theorem supply (h : IsSuccLimit β) (l : CofBelow β) (a : SuccessorData β σ μ) : Supply β σ μ :=
  ⟨a.card, a.previous, a.infinite, a.smaller, a.bound.trans (theta_le h (names h)),
    fun _ => small_inside h l a⟩

theorem Supply.limit (h : IsSuccLimit β) (s : Supply β σ μ) : IsSuccLimit σ :=
  s.card.isSuccLimit h (s.infinite.trans s.smaller.le)

def Listing (D T B : Obj β) : Prop :=
  (∀ x, Mem x T → ∃ i, Mem i D ∧ RowAt B i x) ∧
    ∀ i, Mem i D → ∀ x, Mem x T → ∀ y, Mem y T → RowAt B i x → RowAt B i y → x = y

theorem listing_bounded {D T B : Γ → Obj β} (hd : Term v D) (ht : Term v T) (hb : Term v B) :
    Bounded Mem v (fun w => Listing (D w) (T w) (B w)) := by
  have x := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have hit := ht.simple.ball (hd.lift.simple.bex (Bounded.rowAt hb.lift.lift .last x.lift))
  have r := Bounded.rowAt hb.lift.lift.lift x.lift.lift y.lift
  have s := Bounded.rowAt hb.lift.lift.lift x.lift.lift .last
  exact hit.conj (hd.simple.ball (ht.lift.simple.ball (ht.lift.lift.simple.ball
    (r.implies (s.implies (.eq y.lift .last))))))

theorem listing_exists (h : IsSuccLimit β) (s : Supply β σ μ) (ht : τ < σ)
    (t : IsSuccLimit τ) (hm : μ < τ) (T : Obj β) (et : T.val = S τ) :
    ∃ B : Obj β, B.val ∈ S σ ∧ Listing (point h s.previous.1) T B := by
  obtain ⟨γ, hg, g, tg, mg, f, hf, inj⟩ := s.inside τ ht
  have gb := hg.trans s.card.1
  have cl : ClosedPairs μ := fun _ _ => code_lt_cardinal h s.previous s.infinite
  let codes := pairingCodes g (s.previous.isSuccLimit h s.infinite) mg.le cl
  have u : StageListing.Unary (fun x y : Obj γ => x = y) :=
    ⟨.matrix (.eq (.coord 0) (.coord 1)), fun _ _ _ r q => r.symm.trans q⟩
  obtain ⟨E, e⟩ := StageListing.hull g t codes hf.native inj u
  let D := point h s.previous.1
  let P := fun r : Obj β => ∃ i, Mem i D ∧ ∃ x, Mem x T ∧ r = Eval.pair i x ∧ Raised E i x
  have n : Bounded Mem (coords 1) (fun w => P (w 0)) := by
    have r := @Term.coord (Obj β) 1 0
    have i := Term.last (v := coords (α := Obj β) 1)
    have p := r.lift.lift.simple.eq (Eval.simple_pair i.lift.simple Term.last.simple)
    have q := e.native.bounded_raised h g gb i.lift .last
    exact (Term.param D).simple.bex ((Term.param T).simple.bex (p.conj q))
  obtain ⟨B, hb⟩ := n.separate (p := P) (productObj D T)
  have read (i x : Obj β) (hi : Mem i D) (hx : Mem x T) :
      RowAt B i x ↔ Raised E i x := by
    have eq : orderedObj i x = Eval.pair i x := Subtype.ext (orderedObj_val i x)
    rw [RowAt, eq, hb]
    constructor
    · rintro ⟨_, j, _, z, _, e, r⟩
      obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
      exact r
    · exact fun r => ⟨productObj_iff.mpr ⟨_, _, rfl, hi, hx⟩, i, hi, x, hx, rfl, r⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · apply reflect_subset_of_le_projectum h (uniformization h) s.card s.bound t ht B.property
    intro r hr
    have tr := ((hb (objOfMem (y := B) hr)).mp hr).1
    obtain ⟨i, x, eq, hi, hx⟩ := productObj_iff.mp tr
    have er : r = ZFSet.pair i.val x.val := congrArg Subtype.val eq
    rw [er]
    apply pair_mem_S _ (show x.val ∈ S τ by rw [← et]; exact hx)
    obtain ⟨j, hj, ei⟩ := mem_toZFSet_iff.mp hi
    rw [← ei]
    exact (toZFSet_mem_S t).mpr (hj.trans hm)
  · intro x hx
    have hx' : x.val ∈ S τ := et ▸ (show x.val ∈ T.val from hx)
    let z : Obj γ := ⟨x.val, S_mono tg.le hx'⟩
    obtain ⟨k, ek⟩ := e.contains z hx'
    let i : Obj β := ⟨k.val, S_mono gb.le k.property⟩
    have hi : Mem i D := e.domain _ _ ek
    exact ⟨i, hi, (read i x hi hx).mpr ⟨k, z, rfl, rfl, ek⟩⟩
  · intro i hi x hx y hy r q
    obtain ⟨k, a, ei, ex, p⟩ := (read i x hi hx).mp r
    obtain ⟨j, b, ej, ey, u⟩ := (read i y hi hy).mp q
    have he : k = j := Subtype.ext (ei.trans ej.symm)
    subst j
    exact Subtype.ext (ex.symm.trans ((congrArg Subtype.val (e.single k a b p u)).trans ey))

theorem Supply.delay (h : IsSuccLimit β) (s : Supply β σ μ) {y : Ordinal.{u}} (hy : y < σ) :
    ∃ τ < σ, IsSuccLimit τ ∧ μ < τ ∧ y < τ ∧ ∃ R : Obj β, R.val ∈ S τ ∧
      InjectionTable (point h (hy.trans s.card.1)) (point h s.previous.1) R := by
  obtain ⟨τ, ht, t, yt, mt, p⟩ := s.inside y hy
  obtain ⟨R, hr⟩ := p.table t yt mt
  let R' : Obj β := ⟨R.val, S_mono (ht.trans s.card.1).le R.property⟩
  refine ⟨τ, ht, t, mt, yt, R', R.property, ?_⟩
  exact (injection_change (D := point t yt) (C := point t mt) (T := R)
    (D' := point h (hy.trans s.card.1)) (C' := point h s.previous.1) (T' := R')
    rfl rfl rfl).mp hr

end
end OrdinalRecursion.Outer
