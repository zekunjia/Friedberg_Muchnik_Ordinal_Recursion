module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalData

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Run

variable (u : R.Metadata) (k : R.Dynamics)
include u k

theorem current_bit (hy : Mem (blockObj h y) (R.step n).bound)
    (g : t.Active (R.step n) (blockObj h y) (t.outerTable (R.step n) (obj h (R.index n)))) :
    (∃ q, Mem q (R.step n).bound ∧ RowAt (t.innerTable (R.step n)
      (obj h (R.index n)) (blockObj h y)) (t.labelObj a) q) ↔ R.Bit y a n := by
  rw [bit_iff u k]
  constructor
  · rintro ⟨q, hq, z⟩
    obtain ⟨x, rfl⟩ := of_block_cut h (u.below n q hq)
    exact ⟨x, hy, g, z⟩
  · rintro ⟨q, _, _, z⟩
    exact ⟨_, ((t.inner_solves (u.bound _) _ _).1.row z).2, z⟩

theorem agrees_iff (v : t.Valid y b) (hy : Mem (blockObj h y) (R.step n).bound)
    (hb : Mem (t.labelObj b) (R.step n).bound)
    (si : (R.step n).src = boolObj h (t.source y b))
    (g : t.Active (R.step n) (blockObj h y) (t.outerTable (R.step n) (obj h (R.index n)))) :
    t.Agrees (R.step n) (blockObj h y) (t.labelObj b)
      (t.innerTable (R.step n) (obj h (R.index n)) (blockObj h y)) ↔ R.data.Agrees y b n := by
  rw [Labels.Agrees, u.time, si, t.reportAt_eq v]
  have old (a : Set.Iio ρ) (ab : a < b) (m : StrictCofinalityIndex β) (mn : m < n) :
      (R.step n).WasBit (obj h m) (blockObj h y) (t.labelObj a) ↔ R.Bit y a m := by
    have ha : Mem (t.labelObj a) (R.step n).bound := by
      obtain ⟨_, _, eq⟩ := (cut_iff h (projectum_le h) _).mp (u.bound n)
      rw [eq] at hb ⊢
      exact (point_mem h _ _).mpr (lt_trans (show a.val < b.val from ab) ((point_mem h _ _).mp hb))
    rw [Input.WasBit, u.bits, and_iff_right mn, and_iff_right hy, and_iff_right ha, bit_iff u k]
  constructor
  · intro f m a mn ab
    obtain ⟨p, q⟩ := f _ ((t.labelObj_mem _ _).mpr ab)
    rcases mn.lt_or_eq with lt | rfl
    · exact (p _ ((obj_mem h _ _).mpr lt)).trans (old a ab m lt)
    · exact q.trans (current_bit u k hy g)
  · intro f x hx
    obtain ⟨i, c, rfl⟩ := (cut_iff h (b.property.trans t.card.1).le _).mp hx
    let a : Set.Iio ρ := ⟨i, c.trans b.property⟩
    refine ⟨?_, (f n a le_rfl c).trans (current_bit u k hy g).symm⟩
    intro x m
    obtain ⟨s, sn, rfl⟩ := (within h).mp m
    exact (f s a sn.le c).trans (old a c s sn).symm

theorem chosen_agrees (j : t.AboveKappa) (p : R.Chosen y b n q) : R.data.Agrees y b n := by
  obtain ⟨_, _, _, _, e⟩ := p.eligible u k
  have a := e.1
  exact (agrees_iff u k a.valid p.1 (a.label_mem u a.slot.lt.le) (a.stop_src u) p.2.1).mp
    (t.chosen_agrees (u.bound _) j p)

theorem hit_agrees (p : R.ToHit c) : R.data.Agrees c.block c.label c.stop :=
  (agrees_iff u k p.1.valid p.2.1 p.2.2.1 (p.1.stop_src u) p.2.2.2.2.1).mp
    p.2.2.2.2.2.2.1

theorem hit_zero (p : R.ToHit c) (s : StrictCofinalityIndex β) (le : s ≤ c.stop) :
    ¬R.Bit c.block c.label s := by
  have j := p.2.2.2.2.2.1
  rintro ⟨r, f⟩
  rcases le.lt_or_eq with lt | rfl
  · obtain ⟨_, _, _, _, e⟩ := f.commit u k
    have fs : r = c.birth := (e.1.marked k j).trans (p.1.marked k j).symm
    have early : s < c.start := by
      have r : s ≤ c.start := le_of_not_gt fun z =>
        lt.not_ge (p.1.slot.next_eq.symm.le.trans ((next_le h _ _).mpr z))
      exact r.lt_of_ne fun eq => disjoint_slots (p.1.slot.stages h l).1
        (eq ▸ (e.1.slot.stages h l).2.2.1)
    exact p.1.unfinished _ early (fs ▸ f)
  · obtain ⟨q, a, _⟩ := f
    exact t.hit_not_chosen (u.bound _) p.2 a

theorem marked_action (j : t.AboveKappa) (p : R.Eligible c) (o : R.OpenAt c.block c.stop)
    (a : R.data.Agrees c.block c.label c.stop) :
    R.Finish c.block c.label c.birth c.stop ∨ R.ToHit c := by
  have y := u.block_mem o.1 c.stop
  have b := p.1.label_mem u p.1.slot.lt.le
  have q := p.1.present u p.1.slot.lt.le
  have z := (agrees_iff u k p.1.valid y b (p.1.stop_src u) o.2).mpr a
  have g := (k.eligible c.stop c.block c.label c.q).mpr
    ⟨o.2.1, c.birth, c.start, c.pos, c.neg, p⟩
  rcases t.marked_decision j y o.2 b z q g with ⟨w, r⟩ | m
  · have hw := ((t.inner_solves (u.bound _) _ _).1.row r.2.2).2
    obtain ⟨i, rfl⟩ := of_block_cut h (u.below _ _ hw)
    exact .inl ⟨i, r, p.1.reserve k⟩
  · exact .inr ⟨p.1, m⟩

theorem changing_action (j : ¬t.AboveKappa) (p : R.Eligible c) (o : R.OpenAt c.block c.stop) :
    R.Finish c.block c.label c.birth c.stop ∨ R.Injury c.block c.label c.stop := by
  have y := u.block_mem o.1 c.stop
  have b := p.1.label_mem u p.1.slot.lt.le
  have q := p.1.present u p.1.slot.lt.le
  have g := (k.eligible c.stop c.block c.label c.q).mpr
    ⟨o.2.1, c.birth, c.start, c.pos, c.neg, p⟩
  obtain ⟨x, w, lt, r⟩ := t.changing_decision (u.bound _) j y o.2 b q g
  obtain ⟨i, rfl⟩ := t.of_label_cut (k.eligible_label _ _ _ _ (t.chosen_eligible (u.bound _) r))
  have hw := ((t.inner_solves (u.bound _) _ _).1.row r.2.2).2
  obtain ⟨z, rfl⟩ := of_block_cut h (u.below _ _ hw)
  rcases lt with lt | eq
  · exact .inr ⟨i, (t.labelObj_mem _ _).mp lt, (bit_iff u k).mpr ⟨z, r⟩⟩
  · obtain rfl := (t.labelObj_eq _ _).mp eq
    exact .inl ⟨z, r, p.1.reserve k⟩

end Run
end
end OrdinalRecursion.Long
