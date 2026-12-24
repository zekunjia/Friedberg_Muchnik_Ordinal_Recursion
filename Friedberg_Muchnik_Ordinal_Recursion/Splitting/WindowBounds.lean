module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.WindowMinimum

@[expose] public section

namespace OrdinalRecursion.Splitting

open Order Ordinal Approximation Transfinite

universe u
variable {β : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}
  {F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}

namespace Window

theorem strict_cell (h : IsSuccLimit β) (m : StrictMap β (kappa β) (theta β) f)
    (a : Approximation.Approx β (tau β) F g) :
    Strict3 (@Mem β) (Cell (tau β) (fun i n => minimum f (F i n) n)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have p := prefix_strict h m.strict (m.total h)
  have u := prefix_total h m.strict (m.total h) (.inr (by
    rintro i y _ ⟨j, hj, _, e⟩
    exact mem_toZFSet_iff.2 ⟨_, (m.maps _ hj).trans_le (theta_le h (names h)), e⟩))
  have t := @Term.coord (Obj β) 3
  have x := (Term.last (v := coords (α := Obj β) 3)).lift
  have s := select_bounded h .last x (t 2).lift.lift
  have y := (p.apply (t 1).lift.lift .last).conj (SigmaOne.matrix s).strict
  refine ((a.strict.apply (t 0).lift.lift (t 1).lift.lift x).conj y).ex.ex.congr ?_
  intro w
  constructor
  · rintro ⟨z, G, ⟨i, hi, n, hn, e, b, q⟩, v, r⟩
    have eq : w 1 = point h (hn.trans_le m.dom) := Subtype.ext b.symm
    dsimp only at v
    rw [eq] at v
    exact ⟨i, hi, n, hn, e, b, (select_iff h m hn v q).1 r⟩
  · rintro ⟨i, hi, n, hn, e, b, q⟩
    have eq : w 1 = point h (hn.trans_le m.dom) := Subtype.ext b.symm
    let z := point h ((a.maps i hi n hn).trans_le m.dom)
    obtain ⟨G, v, _⟩ := u _ ((cut_point h (hn.trans_le m.dom)).2 hn)
    refine ⟨z, G, ⟨i, hi, n, hn, e, b, rfl⟩, ?_, ?_⟩
    · dsimp only
      rwa [eq]
    · exact (select_iff h m hn v (x := z) (i := F i n) (y := w 2) rfl).2 q

end Window

theorem general_window_bounds (h : IsSuccLimit β) (t : theta β ≤ kappa β) :
    ∃ (F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) (g : Ordinal.{u} → Ordinal.{u}),
      (∀ u < tau β, ∀ n < kappa β, F u n < theta β) ∧
      Strict3 (@Mem β) (Cell (tau β) F) ∧
      (∀ u < tau β, ∃ b < kappa β, ∀ n < kappa β, b ≤ n → F u n = g u) ∧
      ∀ j < theta β, ∃ u < tau β, j < g u := by
  obtain ⟨f, m, v⟩ := Window.indices h t
  obtain ⟨F, g, a, l⟩ := Approximation.spec h
  refine ⟨fun u n => Window.minimum f (F u n) n, fun u => Window.minimum f (g u) (kappa β),
    fun _ _ _ p => Window.minimum_lt h m p.le, Window.strict_cell h m a, ?_, ?_⟩
  · intro u hu
    obtain ⟨n, hn, q⟩ := a.stable _ hu
    obtain ⟨j, hj, p⟩ := Window.stable h f (a.image _ hu)
    refine ⟨max n j, max_lt hn hj, fun k hk b => ?_⟩
    dsimp only
    rw [q k hk ((le_max_left _ _).trans b)]
    exact p k hk ((le_max_right _ _).trans b)
  · intro j hj
    obtain ⟨b, hb, p⟩ := v _ hj
    obtain ⟨u, hu, s⟩ := l b hb
    obtain ⟨x, a, c, r⟩ := Window.attained h f (a.image _ hu)
    exact ⟨u, hu, (p x c (s.trans a.le)).trans_eq r⟩

end OrdinalRecursion.Splitting
