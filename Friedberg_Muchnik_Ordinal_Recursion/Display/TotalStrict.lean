module

public import Friedberg_Muchnik_Ordinal_Recursion.Display.EnumerationStages

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal ZFSet Pairing

universe u
variable {β μ : Ordinal.{u}} {E B D : Obj β → Obj β → Prop}
  {f : Ordinal.{u} → Ordinal.{u}}

def TotalStrictList (β μ : Ordinal.{u}) : Prop :=
  μ ≤ β ∧ ∃ E : Obj β → Obj β → Prop,
    StrictGraph Mem E ∧ ListsLevel μ E ∧ TotalOn μ E

theorem TotalStrictList.lower (h : IsSuccLimit β) (l : CofBelow β) (u : TotalStrictList β μ) :
    max (kappa β) (theta β) ≤ μ := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨b, E, g, s, t⟩ := u
  refine max_le ?_ (theta_min ⟨b, E, g, s⟩)
  by_contra! lt
  obtain ⟨P, p⟩ := presentation h l.1.le
  obtain ⟨q, m, r⟩ := g.internal_names h l lt t p
  obtain ⟨j, hj, bound⟩ := m.native.toStrict.bounded h lt
  let y := point h (hj.trans m.cod)
  obtain ⟨x, hx, _⟩ := p.total y ((cut_point h _).2 hj)
  obtain ⟨k, ek⟩ := s.onto x
  obtain ⟨i, hi, _, eq⟩ := (r k y).2 ⟨s.domain _ _ ek, x, ek, hx⟩
  have e : q i = j := toZFSet_injective eq
  exact (bound i hi).ne e

namespace Display

def Good (s a : Obj β) : Prop := Cut (kappa β) s ∧ Cut (theta β) a

def Entry (h : IsSuccLimit β) (B D : Obj β → Obj β → Prop)
    (f : Ordinal.{u} → Ordinal.{u}) (s a x : Obj β) : Prop :=
  (¬ Good s a ∧ x = (ops h).empty) ∨
    (Good s a ∧ ∃ b, Graph (kappa β) f s b ∧ Cut (projectum β) b ∧ Cell h B D a b x)

def AllCells (h : IsSuccLimit β) (B D : Obj β → Obj β → Prop)
    (f : Ordinal.{u} → Ordinal.{u}) (μ : Ordinal.{u}) (k x : Obj β) : Prop :=
  Cut μ k ∧ ∃ s a, Decode k s a ∧ Entry h B D f s a x

variable (h : IsSuccLimit β) (l : CofBelow β) (c : ValueCertificate E B D)
  (g : StrictMap β (kappa β) (projectum β) f) (lst : ListsLevel (theta β) E)

include h l c g in
theorem entry_strict :
    SigmaTwo Mem (coords 3) (fun w => Entry h B D f (w 0) (w 1) (w 2)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have v := @Term.coord (Obj β) 3
  have good := (Bounded.cut h g.dom (v 0)).conj (Bounded.cut h (theta_spec h (names h)).1 (v 1))
  have bad := good.neg.conj (.eq (v 2) (.param (ops h).empty))
  have shown := cell_apply h l c (v 1).lift .last (v 2).lift
  exact (SigmaOne.strict (.matrix bad)).disj ((SigmaOne.strict (.matrix good)).conj
    ((g.strict.apply (v 0).lift .last).conj shown).ex)

include h l c g in
theorem cells_strict (b : μ ≤ β) : StrictGraph Mem (AllCells h B D f μ) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have v := @Term.coord (Obj β) 2
  have s := Term.last (v := coords (α := Obj β) 2)
  have d := (native_decode h).apply (v 0).lift.lift s.lift .last
  have q : SigmaTwo Mem (Bind (Bind (coords 2)))
      (fun w => Entry h B D f w.1.2 w.2 (w.1.1 1)) := by
    refine (entry_strict h l c g).subst
      (f := fun w : ((Fin 2 → Obj β) × Obj β) × Obj β => ![w.1.2, w.2, w.1.1 1]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases s.lift (fun j => ?_) i
    refine Fin.cases Term.last (fun k => ?_) j
    exact Fin.cases (v 1).lift.lift (fun r => Fin.elim0 r) k
  exact (SigmaOne.strict (.matrix (Bounded.cut h b (v 0)))).conj (d.strict.conj q).ex.ex

include h c g lst in
theorem entry_total (s a : Obj β) : ∃! x, Entry h B D f s a x := by
  by_cases ga : Good s a
  · obtain ⟨b, hb, u⟩ := g.total h s ga.1
    have cb : Cut (projectum β) b := by
      obtain ⟨i, hi, _, eq⟩ := hb
      exact mem_toZFSet_iff.mpr ⟨_, g.maps i hi, eq⟩
    obtain ⟨x, v, w⟩ := cell_total h c lst.single a b
    refine ⟨x, .inr ⟨ga, b, hb, cb, v⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨_, b', gb, _, r⟩)
    · exact (no ga).elim
    · exact w y (u b' gb ▸ r)
  · refine ⟨_, .inl ⟨ga, rfl⟩, ?_⟩
    rintro x (⟨_, eq⟩ | ⟨yes, _⟩)
    · exact eq
    · exact (ga yes).elim

include h l c g lst in
theorem total_list (cof : ∀ j < projectum β, ∃ i < kappa β, j ≤ f i)
    (lim : max (kappa β) (theta β) ≤ μ) (b : μ ≤ projectum β) (cl : ClosedPairs μ) :
    TotalStrictList β μ := by
  have mb := b.trans g.cod
  have one : ∀ k x y, AllCells h B D f μ k x → AllCells h B D f μ k y → x = y := by
    rintro k x y ⟨_, s, a, d, r⟩ ⟨_, t, z, d', r'⟩
    obtain ⟨rfl, rfl⟩ := Names.split_unique d d'
    exact (entry_total h c g lst s a).unique r r'
  refine ⟨mb, _, cells_strict h l c g mb, ⟨fun _ _ e => e.1, one, ?_⟩, ?_⟩
  · intro x
    obtain ⟨a, ax⟩ := lst.onto x
    obtain ⟨i, hi, k, sh⟩ := eventually h c g cof ax
    obtain ⟨j, hj, rfl⟩ := (cut_iff h (theta_spec h (names h)).1 a).mp (lst.domain _ _ ax)
    obtain ⟨z, dz⟩ := c.decodes _ _ sh.2
    obtain rfl := lst.single _ x z ax (c.sound _ _ _ sh.2 dz)
    have small := cl i j (hi.trans_le (le_max_left _ _ |>.trans lim))
      (hj.trans_le (le_max_right _ _ |>.trans lim))
    have mi := g.maps _ hi
    refine ⟨point h (small.trans_le mb), (cut_point h _).2 small, point h (hi.trans_le g.dom),
      point h (hj.trans_le (theta_spec h (names h)).1), (decode_point h _ _ _).2 rfl, .inr ?_⟩
    exact ⟨⟨(cut_point h _).2 hi, (cut_point h _).2 hj⟩, point h (mi.trans_le g.cod),
      ⟨i, hi, rfl, rfl⟩, (cut_point h _).2 mi, .inr ⟨k, sh, dz⟩⟩
  · intro k hk
    obtain ⟨s, a, _, _, d⟩ := Names.split h (show Cut (projectum β) k from
      toZFSet_subset_toZFSet_iff.2 b hk)
    obtain ⟨x, r, _⟩ := entry_total h c g lst s a
    exact ⟨x, ⟨hk, s, a, d, r⟩, fun _ t => one _ _ _ t ⟨hk, s, a, d, r⟩⟩

end Display

theorem total_strict_list (h : IsSuccLimit β) (l : CofBelow β) :
    TotalStrictList β (max (kappa β) (theta β)) := by
  obtain ⟨_, E, n, lst⟩ := theta_spec h (names h)
  obtain ⟨B, D, c⟩ := n.value_certificate h l
  obtain ⟨f, g, cof⟩ := strict_cofinal_map h
  have cl : ClosedPairs (max (kappa β) (theta β)) := by
    rcases le_total (kappa β) (theta β) with lt | ge
    · rw [max_eq_right lt]
      exact fun _ _ => code_lt_cardinal h (theta_mCardinal h l) (omega_le_theta h)
    · rw [max_eq_left ge]
      exact fun _ _ => code_lt_cardinal h (kappa_mCardinal h l)
        (omega0_le_of_isSuccLimit (kappa_limit h))
  exact Display.total_list h l c g lst cof le_rfl
    (max_le (kappa_spec h).1 (theta_le h (names h))) cl

theorem least_total_length (h : IsSuccLimit β) (l : CofBelow β) :
    IsLeast {δ | TotalStrictList β δ} (max (kappa β) (theta β)) :=
  ⟨total_strict_list h l, fun _ a => TotalStrictList.lower h l a⟩

end OrdinalRecursion
