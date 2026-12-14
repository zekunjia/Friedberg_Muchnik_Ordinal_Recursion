module

public import Friedberg_Muchnik_Ordinal_Recursion.Marked.FixedPrediction
public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Selection

namespace OrdinalRecursion.Marked

@[expose] public section

open Order Ordinal ZFSet Pairing Outer.Record

universe u

variable {β σ μ b δ : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {h : IsSuccLimit β} {l : CofBelow β} {F : Obj β}

def PairClosed (Q x : Obj β) : Prop :=
  ∀ i, Mem i x → ∀ j, Mem j x → ∃ k, Mem k x ∧ Mem (Eval.pair k (Eval.pair i j)) Q

theorem pairClosed_bounded (Q : Obj β) {x : Γ → Obj β} (hx : Term v x) :
    Bounded Mem v (fun w => PairClosed Q (x w)) := by
  have i := (Term.last (v := v)).lift.lift
  have j := (Term.last (v := Bind v)).lift
  have t := Eval.simple_pair Term.last.simple (Eval.simple_pair i.simple j.simple)
  exact hx.simple.ball (hx.lift.simple.ball (hx.lift.lift.simple.bex (t.mem (Term.param Q).simple)))

theorem pairClosed_iff (h : IsSuccLimit β) (hs : σ < β) (hb : b < σ) :
    PairClosed ⟨unpairGraph σ, unpairGraph_mem_S h hs⟩ (point h (hb.trans hs)) ↔ ClosedPairs b := by
  have m := hb.trans hs
  constructor
  · intro c i j hi hj
    obtain ⟨k, hk, q⟩ := c (point h (hi.trans m)) ((point_mem h _ _).mpr hi)
      (point h (hj.trans m)) ((point_mem h _ _).mpr hj)
    obtain ⟨r, hr, rfl⟩ := (cut_iff h m.le k).mp hk
    have e : code i j = r := (mem_unpairGraph_pair (τ := σ) (a := i) (b := j) (i := r)).mp q |>.2
    exact e.symm ▸ hr
  · intro c i hi j hj
    obtain ⟨r, hr, rfl⟩ := (cut_iff h m.le i).mp hi
    obtain ⟨s, ht, rfl⟩ := (cut_iff h m.le j).mp hj
    have t := c r s hr ht
    exact ⟨point h (t.trans m), (point_mem h _ _).mpr t,
      mem_unpairGraph_pair.mpr ⟨t.trans hb, rfl⟩⟩

theorem club_set (h : IsSuccLimit β) (l : CofBelow β) (a : SuccessorData β σ μ) (d : δ < σ) :
    ∃ D : Obj β, ClubIn (point h a.card.1) D ∧
      ∀ {b} (hb : b < σ), Mem (point h (hb.trans a.card.1)) D →
        δ < b ∧ IsSuccLimit b ∧ ClosedPairs b := by
  let Q' : Obj β := ⟨unpairGraph σ, unpairGraph_mem_S h a.card.1⟩
  let e := point h (d.trans a.card.1)
  let p := fun x => Mem e x ∧ Outer.Record.NoLast x ∧ PairClosed Q' x
  have x := @Term.coord (Obj β) 1 0
  have t := (Bounded.mem (.param e) x).conj ((no_last_bounded x).conj (pairClosed_bounded Q' x))
  obtain ⟨D, m⟩ := t.separate (p := p) (point h a.card.1)
  have eq {b} (hb : b < σ) : Mem (point h (hb.trans a.card.1)) D ↔
      δ < b ∧ IsSuccLimit b ∧ ClosedPairs b := by
    rw [m, and_iff_right ((point_mem h _ _).mpr hb)]
    unfold p e Q'
    rw [point_mem, pairClosed_iff h a.card.1 hb]
    exact and_congr_right fun lt =>
      and_congr (no_last_iff h (hb.trans a.card.1) (zero_le.trans_lt lt)) .rfl
  refine ⟨D, ⟨fun z hz => ((m z).mp hz).1, ?_, ?_⟩, fun hb => (eq hb).mp⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := (cut_iff h a.card.1.le u).mp hu
    obtain ⟨H, b, r, lt, _⟩ := strict_hull_bound h l a (max_lt hi d) (n := 0)
      (fun j => Fin.elim0 j)
    exact ⟨_, (eq r.lt).mpr ⟨(le_max_right _ _).trans_lt lt, r.limit, r.closed⟩,
      (point_mem h _ _).mpr ((le_max_left _ _).trans_lt lt)⟩
  · rintro u hu ⟨⟨w, hw⟩, cof⟩
    obtain ⟨b, hb, rfl⟩ := (cut_iff h a.card.1.le u).mp hu
    obtain ⟨z, hz, hz', _⟩ := cof w hw
    obtain ⟨k, hk, rfl⟩ := (cut_iff h (hb.trans a.card.1).le z).mp hz'
    have lt := ((eq (hk.trans hb)).mp hz).1.trans hk
    refine (eq hb).mpr ⟨lt, (no_last_iff h (hb.trans a.card.1) (zero_le.trans_lt lt)).mp ?_, ?_⟩
    · intro v hv
      obtain ⟨u, _, m, q⟩ := cof v hv
      exact ⟨u, m, q⟩
    · intro i j hi hj
      have bd := max_lt hi hj
      obtain ⟨u, md, mb, mu⟩ := cof (point h (bd.trans (hb.trans a.card.1)))
        ((point_mem h _ _).mpr bd)
      obtain ⟨r, hr, rfl⟩ := (cut_iff h (hb.trans a.card.1).le u).mp mb
      have lt := (point_mem h _ _).mp mu
      exact (((eq (hr.trans hb)).mp md).2.2 i j ((le_max_left _ _).trans_lt lt)
        ((le_max_right _ _).trans_lt lt)).trans hr

theorem Prediction.unbounded (p : Prediction h l F) (a : SuccessorData β σ μ)
    {i j X : Obj β} (hi : Mem i (Eval.tag h 2)) (hj : Cut σ j)
    (s : ∀ x, Mem x X → Cut σ x) (d : δ < σ) :
    ∃ b, ∃ hb : b < σ, δ < b ∧ IsSuccLimit b ∧ ClosedPairs b ∧
      RowAt F (point h (hb.trans a.card.1))
        (Eval.triple i j (meet X (point h (hb.trans a.card.1)))) := by
  obtain ⟨D, c, spec⟩ := club_set h l a d
  obtain ⟨u, m, r⟩ := p.club_hit a hi hj s c
  obtain ⟨b, hb, rfl⟩ := (cut_iff h a.card.1.le u).mp (c.1 u m)
  obtain ⟨lt, lim, cl⟩ := spec hb m
  exact ⟨b, hb, lt, lim, cl, r⟩

end
end OrdinalRecursion.Marked
