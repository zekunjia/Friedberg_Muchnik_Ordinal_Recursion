module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportAnswers
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HighDisplay
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Rows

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

theorem positive_diagonal_of_no_loss (v : d.L.Valid r) (c : d.L.Code r) (j : d.J.J (d.L.key r) P)
    (s : ∀ i u, ¬ d.Loss i u r) : positive (diagonal h) P := by
  intro x m
  by_contra no
  obtain ⟨l, a⟩ := d.listed j
  obtain ⟨k, b⟩ := d.seen x
  obtain ⟨u, y⟩ := d.seen r
  let n := max (max l k) u
  obtain ⟨A, B, _, p⟩ := d.tables n
  have g := a n ((le_max_left ..).trans (le_max_left ..)) A p.stage
  have t := b n ((le_max_right ..).trans (le_max_left ..))
  have e := (HighDisplay.mem_ran h).mpr ⟨_, g⟩
  rw [← p.display] at e
  have w : Live d.L (d.H n) (d.D n) r :=
    ⟨y n (le_max_right ..), v, c, d.free.mpr fun z _ i => s i z⟩
  exact s false n ((p.losses_eq ..).mpr ⟨⟨in_pool d.L w.1, w.2⟩, .inr ⟨rfl, fun f => s true n (d.damage w f),
    P, e, g, x, t, m, fun q => no ((p.bits.correct t).mp q)⟩⟩)

theorem survives (p : positive (diagonal h) P) :
    ∃ r, d.L.Valid r ∧ d.L.Code r ∧ d.J.J (d.L.key r) P ∧ ∀ i u, ¬ d.Loss i u r := by
  obtain ⟨j, t⟩ := d.J.list.onto P
  obtain ⟨r, v, c, e, a⟩ := d.complete.correct_code _ (d.J.list.domain _ _ t) _ d.strict_vote d.permitted
  have g : d.J.J (d.L.key r) P := e.symm ▸ t
  refine ⟨r, v, c, g, ?_⟩
  intro i n l
  obtain ⟨A, B, Q, z⟩ := d.tables n
  have m := d.L.spared (n := obj h n) (V := fun x => Mem x (d.T n)) v
    (fun x b => (a x _ b (obj_cut h n)).trans d.voted)
  obtain ⟨_, _, U, _, w, x, y, u, no⟩ := ((z.losses_eq ..).mp l).2.resolve_left (m i)
  obtain rfl := d.J.list.single _ _ _ g (d.J.sound _ _ _ _ z.stage w)
  exact no ((z.bits.correct y).mpr (p _ u))

theorem joint (P : Obj β) : positive (diagonal h) P ↔
    ∃ m, d.Issue P m ∧ positive (d.oracle false) (tagSupport m W) ∧
      positive (d.oracle true) (tagSupport m W) := by
  constructor
  · intro p
    obtain ⟨r, v, c, j, s⟩ := d.survives p
    obtain ⟨n, y⟩ := d.seen r
    have t := y n le_rfl
    have z (i : Bool) := (d.positive_row (i := i) t).mpr (fun ⟨u, e⟩ => s i u e)
    exact ⟨_, d.issue_iff.mpr ⟨_, _, v, c, j, rfl, t⟩, z false, z true⟩
  · rintro ⟨m, g, p, q⟩
    obtain ⟨r, n, v, c, j, rfl, a⟩ := d.issue_iff.mp g
    apply d.positive_diagonal_of_no_loss v c j
    rintro (_|_) u y
    · exact (d.positive_row a).mp p ⟨u, y⟩
    · exact (d.positive_row a).mp q ⟨u, y⟩

end Run

theorem split (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (hc : sigmaOneCof β < β) (L : Ballot h) (c : Complete L) {D : Obj β → Prop}
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬D x)) (wk : Weak Mem (diagonal h) D) :
    ∃ X, NontrivialDegreeSplitting h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  obtain ⟨J⟩ := high_display h pc
  obtain ⟨ℓ, g⟩ := delay h pc hc
  obtain ⟨d⟩ := run_exists h pc J L c _ g
  exact ⟨_, split_of_cofinality_rows h hc pc n m wk d.native d.issue_strict d.joint
    d.yes_strict d.opposite⟩

end Report
end OrdinalRecursion.Splitting
