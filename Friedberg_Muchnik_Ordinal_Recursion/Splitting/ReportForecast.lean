module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportQueries

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

open Decision Schedule Splitting.Priority

variable {h : IsSuccLimit β} {L : Ballot h} {ℓ : Obj β → Obj β} {J : HighDisplay h}
  {H P Q R B Y r j k : Obj β}

namespace Run

variable {W : Obj β} (d : Run h W) {n m₀ u v₀ o : StrictCofinalityIndex β} {b : Obj β} {i : Bool}

theorem free : Free (d.H n) r ↔ ∀ u < n, ∀ i, ¬ d.Loss i u r := by
  constructor
  · intro t u l i
    have y := t _ (d.present l)
    cases i
    · exact y.1
    · exact y.2
  · intro t z m
    obtain ⟨u, l, rfl⟩ := d.read m
    exact ⟨t u l false, t u l true⟩

theorem live (a : d.Loss i n r) : Live d.L (d.H n) (pool d.L (d.D n)) r := by
  obtain ⟨_, _, _, p⟩ := d.tables n
  exact ((p.losses_eq ..).mp a).1

theorem earlier_live (v : d.Loss i u r) (m : Mem r (d.D n)) (l : n ≤ u) :
    Live d.L (d.H n) (d.D n) r := by
  obtain ⟨_, x, q, f⟩ := d.live v
  exact ⟨m, x, q, d.free.mpr fun _ s => d.free.mp f _ (s.trans_le l)⟩

theorem damage (v : Live d.L (d.H n) (d.D n) r)
    (m : d.L.off i (obj h n) (fun a => Mem a (d.T n)) r) : d.Loss i n r := by
  obtain ⟨_, _, _, p⟩ := d.tables n
  exact (p.losses_eq ..).mpr ⟨⟨in_pool d.L v.1, v.2⟩, .inl m⟩

theorem other (a : Mem r (d.D n)) (v : d.Loss i u r) (l : n ≤ u)
    (p : ¬ d.L.off i (obj h n) (fun a => Mem a (d.T n)) r)
    (q : d.L.off (!i) (obj h n) (fun a => Mem a (d.T n)) r) : False := by
  rcases l.eq_or_lt with rfl | m
  · obtain ⟨_, _, _, t⟩ := d.tables n
    obtain ⟨rfl, b, _⟩ := ((t.losses_eq ..).mp v).2.resolve_left p
    exact b q
  exact d.free.mp (d.live v).2.2.2 _ m _ (d.damage (d.earlier_live v a m.le) q)

theorem permitted : Permitted d.L d.Vote := by
  intro b j p
  obtain ⟨n, rfl, a⟩ := d.vote.mp p
  obtain ⟨_, _, _, t⟩ := d.tables n
  rw [t.votes_eq, mem_votes] at a
  rcases a.2 with y | y
  · exact ⟨y.2.1, .inl y.1⟩
  · exact ⟨y.2.1, .inr y.1⟩

theorem harm_code (i : Bool) (r j) (y : d.Harm i r j) : d.L.Code r := by
  obtain ⟨_, _, p, z, m, _, g⟩ := y
  obtain ⟨u, rfl⟩ := d.read_any p m
  exact (d.live (i := i) (n := u) g).2.2.1

def Fault (k j : Obj β) :=
  ∃ A P x, d.J.stages j A ∧ RowAt A k P ∧ Mem x (HighDisplay.ran h A) ∧ Mem x P ∧ ¬ diagonal h x

theorem fault_strict : StrictGraph Mem d.Fault := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have k := (@Term.coord (Obj β) 2 0).lift.lift.lift
  have j := (@Term.coord (Obj β) 2 1).lift.lift.lift
  have A := (Term.last (v := coords (α := Obj β) 2)).lift.lift
  have P := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
  have x := Term.last (v := Bind (Bind (coords (α := Obj β) 2)))
  have q := (SigmaOne.matrix (Bounded.rowAt A k P)).strict
  have v := (SigmaOne.matrix (x.simple.mem (HighDisplay.simple_ran h A.simple))).strict
  have m := (SigmaOne.matrix (x.simple.mem P.simple)).strict
  have t := SigmaTwo.rejection ((diagonal_native h).apply x)
  exact ((d.J.whole.apply j A).conj (q.conj (v.conj (m.conj t)))).ex.ex.ex
theorem fault {Q₀ : Bool → Obj β} (p : d.Tables n A B Q₀) :
    d.Fault (d.L.key r) (obj h n) ↔ Error d.L A (d.D n) B r := by
  constructor
  · rintro ⟨F, P, x, g, q, v, m, no⟩
    obtain rfl := (d.J.total _ (obj_cut h n)).unique g p.stage
    rw [← p.display] at v
    exact ⟨P, by rw [p.display]; exact (HighDisplay.mem_ran h).mpr ⟨_, q⟩, q, x, v, m,
      fun e => no ((p.bits.correct v).mp e)⟩
  · rintro ⟨P, _, q, x, v, m, no⟩
    exact ⟨A, P, x, p.stage, q, p.display ▸ v, m, fun e => no ((p.bits.correct v).mpr e)⟩

def Trigger (i : Bool) (n : StrictCofinalityIndex β) (r : Obj β) :=
  Flag d.L d.Vote d.Fault i r (obj h n)

theorem trigger (i : Bool) (n : StrictCofinalityIndex β) (r : Obj β) :
    d.Loss i n r ↔ Live d.L (d.H n) (pool d.L (d.D n)) r ∧ d.Trigger i n r := by
  obtain ⟨_, _, _, p⟩ := d.tables n
  have e : (fun a => d.Vote a (obj h n)) = (fun a => Mem a (d.T n)) :=
    funext fun _ => propext d.voted
  rw [p.losses_eq, Trigger, Flag, e, d.fault p]
  rfl

theorem forecast (i : Bool) (r j : Obj β) (v : d.L.Valid r) (a : d.L.Code r)
    (e : Mem r d.L.extra) (c : Cut (kappa β) j) :
    d.Harm i r j ↔ Forecast d.L d.Vote d.Fault i r j := by
  obtain ⟨n, rfl⟩ := of_cut h c
  have p (t) : Mem r (pool d.L (d.D t)) := ((ops h).union_spec _ _ _).mpr (.inr e)
  rw [harmed]
  constructor
  · rintro ⟨u, l, q⟩
    obtain ⟨m, b⟩ := (d.trigger ..).mp q
    refine ⟨_, obj_cut h u, mt (obj_mem h _ _).mp l.not_gt, b, ?_⟩
    intro t x
    obtain ⟨o, rfl⟩ := of_cut h ((obj_cut h u).of_mem x)
    have t := (obj_mem h _ _).mp x
    have f := d.free.mp m.2.2.2
    have y (s) : ¬ d.Trigger s o r := fun z =>
      f o t _ ((d.trigger ..).mpr ⟨⟨p _, v, a, d.free.mpr fun _ k => f _ (k.trans t)⟩, z⟩)
    exact ⟨y _, y _⟩
  · rintro ⟨t, y, b, z, f⟩
    obtain ⟨u, rfl⟩ := of_cut h y
    refine ⟨u, le_of_not_gt (mt (obj_mem h _ _).mpr b), (d.trigger ..).mpr
      ⟨⟨p _, v, a, d.free.mpr ?_⟩, z⟩⟩
    intro o l s q
    have w := (d.trigger ..).mp q
    have m := f _ ((obj_mem h _ _).mpr l)
    cases s
    · exact m.1 w.2
    · exact m.2 w.2

end Run
end Report
end OrdinalRecursion.Splitting
