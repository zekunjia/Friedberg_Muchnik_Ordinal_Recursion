module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ThresholdCardinals
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictEnumerationCells
public import Friedberg_Muchnik_Ordinal_Recursion.Display.TotalStrict

@[expose] public section

namespace OrdinalRecursion.Splitting.StrictEnumeration

open Ordinal Order Pairing

universe u
variable {β μ : Ordinal.{u}} {E : Obj β → Obj β → Prop} {U : ObjRel3 β}
    {f : Ordinal.{u} → Ordinal.{u}}

theorem lower (h : IsSuccLimit β) (u : TotalStrictList β μ) :
    max (kappa β) (theta β) ≤ μ := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨b, E, g, s, t⟩ := u
  refine max_le ?_ (theta_min ⟨b, E, g, s⟩)
  rcases le_total (projectum β) μ with p | p
  · exact (kappa_spec h).1.trans p
  let zero := point h h.pos
  let Q (i y : Obj β) := ∃ x, E i x ∧ ((Cut (projectum β) x ∧ y = x) ∨
    (¬ Cut (projectum β) x ∧ y = zero))
  have n : StrictGraph Mem Q := by
    have c := @Term.coord (Obj β) 2
    have d := Bounded.cut h (projectum_le h) (Term.last (v := coords (α := Obj β) 2))
    exact ((g.apply (c 0).lift .last).conj (SigmaOne.matrix
      ((d.conj (.eq (c 1).lift .last)).disj
        (d.neg.conj (.eq (c 1).lift (.param zero))))).strict).ex
  have dom (i y) (a : Q i y) : Cut μ i := by
    obtain ⟨x, e, _⟩ := a
    exact s.domain i x e
  have cod (i y) (a : Q i y) : Cut (projectum β) y := by
    rcases a with ⟨_, _, (⟨c, rfl⟩ | ⟨_, rfl⟩)⟩
    · exact c
    · exact (cut_point h _).2 (projectum_limit h).pos
  have tot : TotalOn μ Q := by
    intro i ci
    obtain ⟨x, e, m⟩ := t i ci
    by_cases c : Cut (projectum β) x
    · refine ⟨x, ⟨x, e, .inl ⟨c, rfl⟩⟩, ?_⟩
      rintro y ⟨v, r, a⟩
      obtain rfl := m v r
      exact (a.resolve_right (fun z => z.1 c)).2
    refine ⟨zero, ⟨x, e, .inr ⟨c, rfl⟩⟩, ?_⟩
    rintro y ⟨v, r, a⟩
    obtain rfl := m v r
    exact (a.resolve_left (fun z => c z.1)).2
  obtain ⟨f, m, e⟩ := graph_of_total h b (projectum_le h) dom cod tot
  refine kappa_min ⟨p, f, m, ?_, e ▸ n⟩
  intro j hj
  let y := point h (hj.trans_le (projectum_le h))
  obtain ⟨i, g⟩ := s.onto y
  have r : Q i y := ⟨y, g, .inl ⟨(cut_point h _).2 hj, rfl⟩⟩
  rw [e] at r
  obtain ⟨k, hk, _, eq⟩ := r
  exact ⟨k, hk, (toZFSet_injective eq).ge⟩

theorem length_le (h : IsSuccLimit β) : max (kappa β) (theta β) ≤ projectum β :=
  max_le (kappa_spec h).1 (theta_le h (names h))

theorem cardinal (h : IsSuccLimit β) (b : max (kappa β) (theta β) < β) :
    MCardinal β (max (kappa β) (theta β)) := by
  rcases le_total (kappa β) (theta β) with u|u
  · rw [max_eq_right u] at b ⊢
    exact theta_card h b
  rw [max_eq_left u] at b ⊢
  exact kappa_card h b

theorem length_properties (h : IsSuccLimit β) :
    IsSuccLimit (max (kappa β) (theta β)) ∧ ClosedPairs (max (kappa β) (theta β)) := by
  have w := (omega_le_theta h).trans (le_max_right (kappa β) _)
  rcases (length_le h).eq_or_lt with u|u
  · rw [u]
    exact ⟨projectum_limit h, fun _ _ => code_lt_projectum h⟩
  have a := cardinal h (u.trans_le (projectum_le h))
  exact ⟨a.isSuccLimit h w, fun _ _ => code_lt_cardinal h a w⟩

def Entry (h : IsSuccLimit β) (U : ObjRel3 β) (f : Ordinal.{u} → Ordinal.{u})
    (i a x : Obj β) :=
  (¬ OrdinalRecursion.Display.Good i a ∧ x = (ops h).empty) ∨
    (OrdinalRecursion.Display.Good i a ∧ ∃ b, Graph (kappa β) f i b ∧ U a b x)

theorem entry_strict (h : IsSuccLimit β) (d : Display E U)
    (g : StrictMap β (kappa β) (projectum β) f) :
    Strict3 Mem (Entry h U f) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have c := @Term.coord (Obj β) 3
  have good := (Bounded.cut h g.dom (c 0)).conj (Bounded.cut h (theta_spec h (names h)).1 (c 1))
  have no := good.neg.conj (.eq (c 2) (.param (ops h).empty))
  exact (SigmaOne.matrix no).strict.disj ((SigmaOne.matrix good).strict.conj
    ((g.strict.apply (c 0).lift .last).conj
      (d.strict.apply (c 1).lift .last (c 2).lift)).ex)

theorem entry_total (h : IsSuccLimit β) (d : Display E U)
    (g : StrictMap β (kappa β) (projectum β) f) (i a : Obj β) :
    ∃! x, Entry h U f i a x := by
  by_cases p : OrdinalRecursion.Display.Good i a
  · obtain ⟨b, hb, ub⟩ := g.total h i p.1
    have cb : Cut (projectum β) b := by
      obtain ⟨k, hk, _, eq⟩ := hb
      exact mem_toZFSet_iff.mpr ⟨_, g.maps k hk, eq⟩
    obtain ⟨x, q, u⟩ := d.total a b cb
    refine ⟨x, .inr ⟨p, b, hb, q⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨_, b', hb', r⟩)
    · exact (no p).elim
    · exact u y (ub b' hb' ▸ r)
  · refine ⟨_, .inl ⟨p, rfl⟩, ?_⟩
    rintro x (⟨_, e⟩ | ⟨a, _⟩)
    · exact e
    · exact (p a).elim

theorem list_at_length (h : IsSuccLimit β) (b : μ ≤ projectum β)
    (lb : max (kappa β) (theta β) ≤ μ) (cl : ClosedPairs μ) :
    TotalStrictList β μ := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨tb, E, n, s⟩ := theta_spec h (names h)
  obtain ⟨U, d⟩ := display h n s.single
  obtain ⟨f, g, cof⟩ := strict_cofinal_map h
  have mb := b.trans g.cod
  let T (k x : Obj β) := Cut μ k ∧ ∃ i a, Decode k i a ∧ Entry h U f i a x
  have u : StrictGraph Mem T := by
    have c := @Term.coord (Obj β) 2
    have i := (Term.last (v := coords (α := Obj β) 2)).lift
    have p := ((native_decode h).apply (c 0).lift.lift i .last).strict
    exact (SigmaOne.matrix (Bounded.cut h mb (c 0))).strict.conj
      (p.conj ((entry_strict h d g).apply i .last (c 1).lift.lift)).ex.ex
  have one : ∀ k x y, T k x → T k y → x = y := by
    rintro k x y ⟨_, i, a, r, p⟩ ⟨_, j, z, m, q⟩
    obtain ⟨rfl, rfl⟩ := Names.split_unique r m
    exact (entry_total h d g i a).unique p q
  refine ⟨mb, T, u, ⟨fun _ _ e => e.1, one, ?_⟩, ?_⟩
  · intro x
    obtain ⟨a, ax⟩ := s.onto x
    obtain ⟨k, ck, e⟩ := d.stable _ _ ax
    obtain ⟨t, ht, rfl⟩ := (cut_iff h g.cod k).1 ck
    obtain ⟨i, hi, ge⟩ := cof _ ((projectum_limit h).succ_lt ht)
    have fsmall := g.maps i hi
    have m := e (point h (fsmall.trans_le g.cod)) ((cut_point h _).2 fsmall)
      ((point_mem h _ _).2 (succ_le_iff.1 ge))
    obtain ⟨j, hj, rfl⟩ := (cut_iff h tb a).1 (s.domain _ _ ax)
    have y := cl i j (hi.trans_le ((le_max_left _ _).trans lb))
      (hj.trans_le ((le_max_right _ _).trans lb))
    exact ⟨point h (y.trans_le mb), (cut_point h _).2 y, point h (hi.trans_le g.dom),
      point h (hj.trans_le tb), (decode_point h _ _ _).2 rfl,
      .inr ⟨⟨(cut_point h _).2 hi, (cut_point h _).2 hj⟩, _, ⟨i, hi, rfl, rfl⟩, m⟩⟩
  intro k hk
  obtain ⟨i, a, _, _, r⟩ := Names.split h (show Cut (projectum β) k from
    toZFSet_subset_toZFSet_iff.2 b hk)
  obtain ⟨x, v, _⟩ := entry_total h d g i a
  have m : T k x := ⟨hk, i, a, r, v⟩
  exact ⟨x, m, fun y q => one _ _ _ q m⟩

theorem extend (h : IsSuccLimit β) {ν : Ordinal.{u}} (b : ν ≤ β)
    (s : TotalStrictList β μ) (le : μ ≤ ν) : TotalStrictList β ν := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨a, E, n, e, t⟩ := s
  let T (k x : Obj β) :=
    E k x ∨ (Cut ν k ∧ ¬ Cut μ k ∧ x = (ops h).empty)
  have u : StrictGraph Mem T := by
    have c := @Term.coord (Obj β) 2
    exact SigmaTwo.disj n (SigmaOne.matrix ((Bounded.cut h b (c 0)).conj
      ((Bounded.cut h a (c 0)).neg.conj (.eq (c 1) (.param (ops h).empty))))).strict
  have one : ∀ k x y, T k x → T k y → x = y := by
    rintro k x y (p|⟨_, v, rfl⟩) (q|⟨_, w, rfl⟩)
    · exact e.single _ _ _ p q
    · exact (w (e.domain _ _ p)).elim
    · exact (v (e.domain _ _ q)).elim
    · rfl
  refine ⟨b, T, u, ⟨?_, one, ?_⟩, ?_⟩
  · rintro k x (p|q)
    · exact toZFSet_subset_toZFSet_iff.2 le (e.domain _ _ p)
    · exact q.1
  · intro x
    obtain ⟨k, g⟩ := e.onto x
    exact ⟨k, .inl g⟩
  · intro k m
    have val : ∃ y, T k y := by
      by_cases p : Cut μ k
      · obtain ⟨x, e, _⟩ := t k p
        exact ⟨x, .inl e⟩
      · exact ⟨_, .inr ⟨m, p, rfl⟩⟩
    obtain ⟨y, e⟩ := val
    exact ⟨y, e, fun _ p => one _ _ _ p e⟩

/-- The least length of a total strict Σ₂ listing of Sβ is max(κ, θ). -/
theorem least (h : IsSuccLimit β) :
    IsLeast {δ | TotalStrictList β δ} (max (kappa β) (theta β)) :=
  ⟨list_at_length h (length_le h) le_rfl (length_properties h).2,
    fun _ t => lower h t⟩

theorem total_iff (h : IsSuccLimit β) :
    TotalStrictList β μ ↔ μ ≤ β ∧ max (kappa β) (theta β) ≤ μ :=
  ⟨fun t => ⟨t.1, lower h t⟩, fun ⟨b, l⟩ => extend h b (least h).1 l⟩

end OrdinalRecursion.Splitting.StrictEnumeration
