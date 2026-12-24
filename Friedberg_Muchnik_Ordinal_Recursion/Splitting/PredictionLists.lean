module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionClub
public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Lists

namespace OrdinalRecursion.Outer

@[expose] public section

open Order Ordinal ZFSet Hull MatrixTest Selection

universe u

variable {β μ σ y : Ordinal.{u}} {h : IsSuccLimit β} {a : SuccessorData β σ μ}
  {n : ℕ} {P : Obj β → Prop}

theorem bounded_delay (h : IsSuccLimit β) (a : SuccessorData β σ μ) (hy : y < σ) :
    ∃ τ R, Delay h a (point h (hy.trans a.card.1)) τ R := by
  obtain ⟨H, b, t, lt, _⟩ := Splitting.Prediction.strict_hull_bound h a hy (n := 0) (fun i => Fin.elim0 i)
  obtain ⟨R, ins, inj⟩ := t.injection_inside lt
  exact ⟨_, R, t.hull.height_limit, t.height_lt, t.previous_lt.trans t.below,
    (cut_point h _).mpr (lt.trans t.below), ins, inj⟩

theorem bounded_inside (h : IsSuccLimit β) (a : SuccessorData β σ μ) (hy : y < σ) :
    ∃ γ < σ, IsSuccLimit γ ∧ y < γ ∧ μ < γ ∧ InternalTarget γ y μ := by
  obtain ⟨γ, R, g, t, m, cy, hr, inj⟩ := bounded_delay h a hy
  have u := (cut_point h _).mp cy
  have i : InjectionTable (point g u) (point g m) (⟨R.val, hr⟩ : Obj γ) :=
    (injection_change (D' := point g u) (C' := point g m) (T' := ⟨R.val, hr⟩)
      (D := point h (hy.trans a.card.1)) (C := point h a.previous.1) (T := R)
      rfl rfl rfl).mp inj
  exact ⟨_, t, g, u, m, i.target g u m⟩

theorem bounded_supply (h : IsSuccLimit β) (a : SuccessorData β σ μ) : Supply β σ μ :=
  ⟨a.card, a.previous, a.infinite, a.smaller, a.bound.trans (theta_le h (names h)),
    fun _ => bounded_inside h a⟩

namespace System

variable (s : Outer.System h a)

theorem predictable_trace (p : StrictPredicate Mem P) :
    ∃ i < σ, ∀ y, s.Good y → i < y → ∀ τ, IsSuccLimit τ →
      height (s.atCut y) < τ →
      ∃ Z : ZFSet.{u}, Z ∈ S τ ∧ ∀ x : Obj β, x.val ∈ Z ↔ Cut y x ∧ P x := by
  obtain ⟨R, nR, eq⟩ := p.rejection h
  obtain ⟨m, e, r, rfl⟩ := represent h nR
  have he : P = Succeeds e r := funext fun x => propext (eq x)
  obtain ⟨i, hi, tr⟩ := s.eventually_many r
  refine ⟨i, hi, ?_⟩
  intro y gy iy τ g gt
  rw [he]
  exact (s.hull_at_good gy).trace_above g gt e (fun j => ⟨_, tr y gy.2.1 iy j⟩)

theorem predictable_tail (p : StrictPredicate Mem P)
    {W : Obj β → Obj β → Obj β → Obj β → Prop} (v : Selection h (bounded_supply h a) W) :
    ∃ i < σ, ∀ y (gy : s.Good y), i < y →
      ∀ T R B, W (point h (gy.2.1.trans a.card.1)) T R B →
      ∃ k z, Cut μ k ∧ Mem z T ∧ RowAt B k z ∧ ∀ x : Obj β, Mem x z ↔ Cut y x ∧ P x := by
  obtain ⟨i, hi, tr⟩ := s.predictable_trace p
  refine ⟨i, hi, ?_⟩
  intro y gy iy T R B w
  obtain ⟨τ, _, g, _, _, et, hr, inj, u⟩ := v.spec gy.2.1 w
  have t := s.hull_at_good gy
  have gt : height (s.atCut y) < τ := lt_of_not_ge fun le =>
    t.no_injection inj (S_mono le hr)
  obtain ⟨Z, hz, eq⟩ := tr y gy iy τ g gt
  have m : Z ∈ T.val := et.symm ▸ hz
  let z := objOfMem (y := T) m
  obtain ⟨k, hk, e⟩ := u.1 z m
  exact ⟨k, z, hk, m, e, eq⟩

theorem prediction_families :
    ∃ L I : Obj β, Families σ μ L I ∧ ∀ P, StrictPredicate Mem P → s.Predicts L P := by
  let t := bounded_supply h a
  obtain ⟨W, w⟩ := selection_exists h t
  let D := point h t.card.1
  let U := point h t.previous.1
  let M := Record.carrier h t
  obtain ⟨L, list, ls⟩ := internal_table D U M (Entry t h W) w.entry_bounded
  let J := fun y x i => Mem x y ∧ Search t h W y (fun _ R _ => RowAt R x i)
  have jb : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {y x i : Γ → Obj β},
      Term v y → Term v x → Term v i → Bounded Mem v (fun u => J (y u) (x u) (i u)) := by
    intro Γ v y x i hy hx hi
    exact (Bounded.mem hx hy).conj (w.search_bounded hy
      (P := fun u _ R _ => RowAt R (x u) (i u))
      (.rowAt (Term.last (v := Bind v)).lift hx.lift.lift.lift hi.lift.lift.lift))
  obtain ⟨I, inj, ins⟩ := internal_table D D U J jb
  refine ⟨L, I, ⟨ls, ?_, ?_, ins, ?_, ?_, ?_⟩, ?_⟩
  · intro y k Z r
    obtain ⟨hy, hk, _, e⟩ := (list _ _ _).mp r
    exact ⟨hy, hk, fun _ m => ((e (objOfMem (y := Z) m)).mp m).1⟩
  · intro y k hy hk
    obtain ⟨j, hj, rfl⟩ := (cut_iff h t.card.1.le y).mp hy
    obtain ⟨Z, hz, e⟩ := w.entry_exists hj k
    refine ⟨Z, (list _ _ _).mpr ⟨hy, hk, hz, e⟩, ?_⟩
    intro Z' r
    obtain ⟨_, _, _, e'⟩ := (list _ _ _).mp r
    exact obj_ext (fun x => (e' x).trans (e x).symm)
  · intro y x i g
    obtain ⟨hy, _, hi, hx, _⟩ := (inj _ _ _).mp g
    exact ⟨hy, hx, hi⟩
  · intro y x hy hx
    have xd : Mem x D := (isOrdinal_toZFSet σ).isTransitive.mem_trans hx hy
    obtain ⟨j, hj, rfl⟩ := (cut_iff h t.card.1.le y).mp hy
    obtain ⟨T, R, B, z⟩ := w.total hj
    obtain ⟨_, _, _, _, _, _, _, p, _⟩ := w.spec hj z
    obtain ⟨i, hi, r⟩ := p.1 x hx
    exact ⟨i, (inj _ _ _).mpr ⟨hy, xd, hi, hx, (w.search_iff z _).mpr r⟩⟩
  · intro y x i u j r q
    obtain ⟨hy, _, hi, hx, g⟩ := (inj _ _ _).mp r
    obtain ⟨_, _, hj, hu, f⟩ := (inj _ _ _).mp q
    obtain ⟨k, hk, rfl⟩ := (cut_iff h t.card.1.le y).mp hy
    obtain ⟨T, R, B, z⟩ := w.total hk
    obtain ⟨_, _, _, _, _, _, _, p, _⟩ := w.spec hk z
    exact p.2 x hx u hu i hi j hj ((w.search_iff z _).mp g) ((w.search_iff z _).mp f)
  · intro P p
    obtain ⟨i, hi, tr⟩ := s.predictable_tail p w
    refine ⟨i, hi, ?_⟩
    intro y g iy
    obtain ⟨T, R, B, z⟩ := w.total g.2.1
    obtain ⟨k, Z, hk, hz, r, e⟩ := tr y g iy T R B z
    have m : Mem Z M := (S_transitive σ).mem_trans hz (w.within z).1
    exact ⟨k, Z, (list _ _ _).mpr ⟨(cut_point h _).mpr g.2.1, hk, m,
      w.exact_entry g.2.1 z hk hz r (fun x u => ((e x).mp u).1)⟩, e⟩

theorem closed_under (P : Fin n → Obj β → Obj β → Prop)
    (p : ∀ i, StrictGraph Mem (P i)) (single : ∀ i x y z, P i x y → P i x z → y = z) :
    ∃ j < σ, ∀ y, s.Good y → j < y →
      ∀ i x z, x.val ∈ S y → Cut σ z → P i x z → Cut y z := by
  induction n with
  | zero => exact ⟨0, (a.limit h).pos, fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨i, hi, g⟩ := s.eventually_closed (p 0) (single 0)
    obtain ⟨j, hj, u⟩ := ih (fun k => P k.succ) (fun k => p _) (fun k => single _)
    refine ⟨_, max_lt hi hj, ?_⟩
    intro y t lt k
    refine Fin.cases ?_ (u y t ((le_max_right _ _).trans_lt lt)) k
    intro x z hx hz e
    have m := (s.hull y).contains_of_ordinals h (s.hull_at_good t).limit
      (t.2.1.trans a.card.1).le (s.load t.2.1.le) x hx
    exact t.2.2 z (g y t.2.1 ((le_max_left _ _).trans_lt lt) _ _ m e) hz

end System

end
end OrdinalRecursion.Outer
