module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.RequestLarge
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.RequestLaws
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.ExecutionAnswer

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}
  {E A : Obj β → Obj β → Prop} {T : Ordinal.{u} → Ordinal.{u}}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β}
  {z : Obj β} {M : ObjRel3 β} {J : ObjRel3 β}
  {raw : StrictCofinalityIndex β → Obj β} {mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop}
  {i : Bool} {m n : StrictCofinalityIndex β} {x y W : Obj β} {c : Offer β ρ} {e : Event β ρ}

variable {k b q a x' : Obj β}

theorem declared_label (u : R.Metadata) (f : R.Dynamics)
    (decl : t.Declared (R.step n) (obj h (R.index n)) k y b q x) : Cut ρ b := by
  rcases decl.2.2.2.2 with ⟨_, s⟩ | ⟨_, ⟨_, _, v⟩ | ⟨_, v⟩ | ⟨_, v⟩ | ⟨_, _, v⟩⟩
  · exact f.candidate_label _ _ _ _ s.1
  · exact f.eligible_label _ _ _ _ (t.chosen_eligible (u.bound _) v)
  · exact f.eligible_label _ _ _ _ v.2.2.2.2.2.2.1
  · exact f.candidate_label _ _ _ _ v.2.1
  · exact f.eligible_label _ _ _ _ (t.chosen_eligible (u.bound _) v)

theorem area_eq (u : R.Metadata) (side : boolObj h e.side =
      t.eventSide (R.step e.time) (Eval.tag h e.kind.val))
    (birth : obj h e.birth = t.eventBirth (R.step e.time) (Eval.tag h e.kind.val) y
      (t.labelObj e.label)) :
    t.eventArea e = t.area (R.step e.time) (Eval.tag h e.kind.val) y
      (t.labelObj e.label) (blockObj h e.block) := by
  rw [Labels.eventArea, Labels.area, u.time, side, birth]

theorem declared_event (u : R.Metadata) (f : R.Dynamics)
    (decl : t.Declared (R.step n) (obj h (R.index n)) k y b q x)
    (side : boolObj h i = t.eventSide (R.step n) k) :
    ∃ e, R.Actual e ∧ e.side = i ∧ e.time = n ∧ t.eventArea e = t.area (R.step n) k y b x := by
  obtain ⟨j, rfl⟩ := t.declared_tag decl
  obtain ⟨Y, rfl⟩ := of_block_cut h (u.below _ _ decl.1)
  obtain ⟨Q, rfl⟩ := of_block_cut h (u.below _ _ decl.2.2.1)
  obtain ⟨X, rfl⟩ := of_block_cut h (u.below _ _ decl.2.2.2.1)
  obtain ⟨B, rfl⟩ := t.of_label_cut (declared_label u f decl)
  obtain ⟨r, birth⟩ := of_cut h (t.eventBirth_cut (R.step n) (Eval.tag h j.val)
    (blockObj h Y) (t.labelObj B))
  let e : Event β ρ := ⟨j, X, B, n, r, R.index n, i⟩
  exact ⟨e, ⟨Y, Q, decl, rfl, side, birth.symm⟩, rfl, rfl, area_eq (e := e) u side birth.symm⟩

namespace Execution

variable (p : Execution R E T L O P z A M J mat raw)
include p

theorem event_ledger (u : R.Metadata) (f : R.Dynamics) (i : Bool)
    (n : StrictCofinalityIndex β) (x : Obj β) :
    R.ledger.response i n x ↔ ∃ e, R.Actual e ∧ e.side = i ∧ e.time = n ∧ R.respond e x := by
  rw [p.response_iff]
  constructor
  · rintro ⟨s, W, Y, m, rq, g, v⟩
    obtain ⟨k, y, b, q, a, r⟩ := t.request_cases d rq
    obtain ⟨e, act, rfl, rfl, eq⟩ := declared_event u f r.1 r.2.2.1
    refine ⟨e, act, rfl, rfl, (p.respond _ _).mpr ⟨s, W, Y, m, rq, ?_, g, v⟩⟩
    rw [eq]
    exact t.request_subset r
  · rintro ⟨e, _, rfl, rfl, y⟩
    obtain ⟨s, W, Y, m, rq, _, g, v⟩ := (p.respond _ _).mp y
    exact ⟨s, W, Y, m, rq, g, v⟩

theorem event_hit (u : R.Metadata) (bnd : R.Connections)
    (r : t.RequestSlot d (R.step e.time) (obj h (R.index e.time)) k y b q a (boolObj h e.side) W)
    (eq : t.eventArea e = t.area (R.step e.time) k y b a)
    (big : Batch.Large h l R.live R.scale R.z (boolObj h e.side)
      (obj h (R.index e.time)) W) : ∃ x, R.respond e x ∧ Mem x W := by
  obtain ⟨s, m, rq⟩ := t.request_exists d (bnd.width _) (u.tag_mem _) r
  obtain ⟨Y, x, g, v, mx⟩ := p.exists_hit m rq big
  refine ⟨x, (p.respond _ _).mpr ⟨s, W, Y, m, rq, ?_, g, v⟩, mx⟩
  rw [eq]
  exact t.request_subset r

theorem pay (u : R.Metadata) (f : R.Dynamics) (bnd : R.Connections)
    (r : t.RequestSlot d (R.step n) (obj h (R.index n)) k y b q a (boolObj h i) W)
    (big : Batch.Large h l R.live R.scale R.z (boolObj h i) (obj h (R.index n)) W)
    (incl : ∀ x, Mem x W → Mem x x') : R.Paid i n x' := by
  obtain ⟨e, act, rfl, rfl, eq⟩ := declared_event u f r.1 r.2.2.1
  obtain ⟨w, m, v⟩ := p.event_hit u bnd r eq big
  exact ⟨e, act, rfl, rfl, w, m, incl w v⟩

end Execution

end

end OrdinalRecursion.Long.Run
