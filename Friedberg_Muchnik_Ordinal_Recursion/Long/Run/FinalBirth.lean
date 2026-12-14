module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalRead

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Run

theorem Visit.earliest (v : R.Visit y b n) : ∃ r, R.Earliest y b n r := by
  let F := {r : StrictCofinalityIndex β | r ≤ n ∧ R.Visit y b r ∧ R.Survives y b r n}
  have ne : F.Nonempty := ⟨n, le_rfl, v, fun _ lt gt => (lt_asymm lt gt).elim⟩
  obtain ⟨r, ⟨rn, u, w⟩, p⟩ := wellFounded_lt.has_min F ne
  exact ⟨r, rn, u, w, fun s sr g a => p s ⟨sr.le.trans rn, g, a⟩ sr⟩

theorem Earliest.extend (a : R.Earliest y b n r) (nm : n ≤ m) (v : R.Survives y b r m) :
    R.Earliest y b m r :=
  ⟨a.1.trans nm, a.2.1, v, fun s sr u f => a.2.2.2 s sr u
    (fun i si it => f i si (it.trans_le nm))⟩

theorem Candidate.earliest (v : R.Candidate c) (k : R.Dynamics) (j : ¬t.AboveKappa) :
    R.Earliest c.block c.label c.start c.birth :=
  (((k.birth _ _ _ _ v.visit).mp v.birth).resolve_left (fun p => j p.1)).2

theorem Candidate.marked (v : R.Candidate c) (k : R.Dynamics) (j : t.AboveKappa) :
    c.birth = start h :=
  (((k.birth _ _ _ _ v.visit).mp v.birth).resolve_right (fun p => p.1 j)).2

theorem Chosen.not_higher (v : R.Chosen y b n q) (u : R.Metadata) (j : ¬t.AboveKappa) :
    ¬R.Injury y b n := by
  rintro ⟨a, ab, _, g, v', _⟩
  have allowed := ((t.chosen_iff (u.bound n)).mp v).2.2.2.1
  have no := (allowed.resolve_left fun z => j z.1).2
  have mq := ((t.chosen_iff (u.bound n)).mp v').2.2.2.2.1
  exact no _ ((t.labelObj_mem _ _).mpr ab) _ mq (t.chosen_eligible (u.bound n) v')

section

variable (u : R.Metadata) (k : R.Dynamics)
include u k

theorem Visit.no_injury (v : R.Visit y b n) : ¬ R.Injury y b n := by
  rintro ⟨_, _, f⟩
  exact disjoint_slots (k.primary _ _ _ v) (f.reserve u k)

theorem Earliest.at_birth (a : R.Earliest y b n r) : R.Earliest y b r r := by
  refine ⟨le_rfl, a.2.1, fun _ x y => (lt_asymm x y).elim, ?_⟩
  intro i ir v w
  apply a.2.2.2 i ir v
  intro s is' sn
  rcases lt_trichotomy s r with lt | eq | gt
  · exact w s is' lt
  · exact eq.symm ▸ a.2.1.no_injury u k
  · exact a.2.2.1 s gt sn

theorem inspection (j : ¬t.AboveKappa) (v : t.Valid y b) (g : R.OpenAt y n)
    (p : Slots h l (t.source y b) n m) :
    ∃ r, r ≤ n ∧ R.Born y b r ∧ R.Survives y b r n := by
  have lt : b.val < d.u n.val := by
    rcases t.full with a | e
    · exact (b.property.trans a.smaller).trans_eq (d.bounds.full a _ n.property).symm
    · exact (j (t.long.trans_eq e.symm)).elim
  obtain ⟨r, z⟩ := (k.visit _ _ _ _ v g.2.1 p lt).earliest
  exact ⟨r, z.1, .inr ⟨j, z.2.1, (k.birth _ _ _ _ z.2.1).mpr (.inr ⟨j, z.at_birth u k⟩)⟩, z.2.2.1⟩

theorem erase (j : ¬t.AboveKappa) (nm : n < m) (f : R.Bit y b n) (g : R.Bit y b m) :
    ∃ a i, a < b ∧ n < i ∧ i < m ∧ R.Bit y a i := by
  obtain ⟨r, p⟩ := f
  obtain ⟨s, v⟩ := g
  obtain ⟨i, q, U, V, w⟩ := p.commit u k
  obtain ⟨i', q', U', V', w'⟩ := v.commit u k
  have lt : n < i' := by
    have le : n ≤ i' := le_of_not_gt fun z =>
      nm.not_ge (w'.1.slot.next_eq.symm.le.trans ((next_le h _ _).mpr z))
    exact le.lt_of_ne fun eq => disjoint_slots (k.primary _ _ _ w'.1.visit)
      (eq ▸ (Bit.reserve (y := y) (b := b) (m := n) ⟨r, p⟩ u k))
  have old : R.Earliest y b i r := w.1.earliest k j
  have now : R.Earliest y b i' s := w'.1.earliest k j
  by_contra no
  have survives : R.Survives y b r i' := by
    intro x rx xi
    rcases lt_trichotomy x n with xn | rfl | nx
    · have le : x ≤ i := le_of_not_gt fun z =>
        xn.not_ge (w.1.slot.next_eq.symm.le.trans ((next_le h _ _).mpr z))
      rcases le.eq_or_lt with eq | lt
      · exact eq.symm ▸ Visit.no_injury u k w.1.visit
      · exact old.2.2.1 x rx lt
    · exact w.2.not_higher u j
    · rintro ⟨a, ab, f⟩
      exact no ⟨a, x, ab, nx, xi.trans w'.1.slot.lt, f⟩
  have eq := (old.extend (w.1.slot.lt.trans lt).le survives).unique now
  exact w'.1.unfinished n lt (eq ▸ p)

theorem erased_birth (j : ¬t.AboveKappa) (f : R.Bit y b n) (ba : b < a) (nm : n < m)
    (g : R.Finish y a r m) : n < r := by
  obtain ⟨i, _, _, _, c⟩ := g.commit u k
  have z : R.Earliest y a i r := c.1.earliest k j
  have ni : n < i := by
    have le : n ≤ i := le_of_not_gt fun w =>
      nm.not_ge (c.1.slot.next_eq.symm.le.trans ((next_le h _ _).mpr w))
    exact le.lt_of_ne fun e => disjoint_slots (k.primary _ _ _ c.1.visit) (e ▸ f.reserve u k)
  rcases lt_trichotomy n r with p | eq | p
  · exact p
  · exact (disjoint_slots (k.primary _ _ _ z.2.1) (eq ▸ f.reserve u k)).elim
  · exact (z.2.2.1 n p ni ⟨b, ba, f⟩).elim

end

theorem Born.current (v : R.Born y b r) (k : R.Dynamics) (e : R.Visit y b n)
    (rn : r ≤ n) (z : ¬t.AboveKappa → R.Survives y b r n) : R.Birth y b n r := by
  apply (k.birth _ _ _ _ e).mpr
  rcases v with m | ⟨j, a, w⟩
  · exact .inl m
  have g := (((k.birth _ _ _ _ a).mp w).resolve_left fun p => j p.1).2
  exact .inr ⟨j, g.extend rn (z j)⟩

end Run
end
end OrdinalRecursion.Long
