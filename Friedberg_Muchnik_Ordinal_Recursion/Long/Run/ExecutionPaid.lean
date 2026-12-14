module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.ExecutionEvent
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalBirth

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

variable {k b q a : Obj β}

theorem Metadata.truth (u : R.Metadata) (n : StrictCofinalityIndex β) :
    t.BigTable d R.live R.scale R.z (R.step n).display (R.step n).bound (R.step n).big := by
  rw [u.table]
  exact u.big n

theorem Metadata.time_mem (u : R.Metadata) (n : StrictCofinalityIndex β) :
    Mem (R.step n).time (R.step n).bound := by
  rw [u.time]
  exact u.clock _ _ (obj_cut _ _)

theorem Candidate.read_at (v : R.Candidate c) (u : R.Metadata) (le : c.start ≤ n) :
    d.ReadSupport l (R.step n).display (blockObj h c.q) c.pos := by
  rw [u.table]
  exact v.later le

theorem Candidate.block_mem (v : R.Candidate c) (u : R.Metadata) (n : StrictCofinalityIndex β) :
    Mem (blockObj h c.block) (R.step n).bound := u.block_mem (t.block_ok v.valid) _

namespace Execution

variable (p : Execution R E T L O P z A M J mat raw)
include p

theorem archive (u : R.Metadata) (bnd : R.Connections) (v : R.Candidate c) (a : R.Actual e)
    (side : e.side = (!t.source c.block c.label)) (lt : c.start < e.time)
    (big : Batch.Large h l R.live R.scale R.z (boolObj h e.side)
      (obj h e.index) (meet c.pos (t.eventArea e))) :
    ∃ x, R.respond e x ∧ Mem x c.pos := by
  obtain ⟨y, q, decl, idx, si, bi⟩ := a
  have eq := area_eq u si bi
  have r := v.read_at u lt.le
  have mq := v.present u lt.le
  have resident := bnd.archived c v _ lt
  rw [← side] at resident
  rw [idx, eq] at big
  have ok := (t.area_big_iff d (u.truth _) r mq (u.bit_mem _ _) (u.tag_mem _ _)
    decl.2.2.2.1 decl.2.1 (u.time_mem _) (u.clock _ _ (t.eventBirth_cut _ _ _ _))
    (u.clock _ _ (obj_cut h (R.index e.time))) si).mpr big
  obtain ⟨x, m, hx⟩ := p.event_hit u bnd
    ⟨decl, Short.bit_mem _ _, si, .inr ⟨_, _, mq, r, rfl, .inl ⟨resident, ok⟩⟩⟩ eq big
  exact ⟨x, m, (mem_meet.mp hx).1⟩

theorem assigned (u : R.Metadata) (f : R.Dynamics) (bnd : R.Connections)
    (decl : t.Declared (R.step n) (obj h (R.index n)) k y b q a)
    (side : boolObj h i = (R.step n).dst) (nf : ¬t.Finishes k)
    (r : d.ReadSupport l (R.step n).display q W) : R.Paid i n W := by
  have si : boolObj h i = t.eventSide (R.step n) k := by
    simp only [Labels.eventSide, branch, nf, ↓reduceIte, side]
  have big := t.assigned_large d (u.truth n) (u.tag_mem n) (u.time_mem n)
    (u.clock _ _ (obj_cut _ _)) (u.bit_mem _ _) si decl nf r
  exact p.pay u f bnd ⟨decl, Short.bit_mem _ _, si, .inr
    ⟨_, _, decl.2.2.1, r, rfl, .inr ⟨nf, rfl⟩⟩⟩ big (fun _ m => (mem_meet.mp m).1)

theorem primary (u : R.Metadata) (f : R.Dynamics) (bnd : R.Connections)
    (v : R.Candidate c) (asgn : R.Assigned c) :
    R.Paid (!t.source c.block c.label) c.start c.pos := by
  have my := v.block_mem u c.start
  have mb := v.label_mem u le_rfl
  have mq := v.present u le_rfl
  rcases asgn with ⟨x, mx, a⟩ | a
  · exact p.assigned (k := Eval.tag h 0) u f bnd ⟨my, mb, mq, mx, .inl ⟨rfl, a⟩⟩
      (v.start_dst u).symm (by simp [Labels.Finishes, Eval.tag_eq]) (v.read_at u le_rfl)
  · exact p.assigned (k := Eval.tag h 3) u f bnd
      ⟨my, mb, mq, my, .inr ⟨rfl, .inr (.inr (.inl ⟨rfl, a⟩))⟩⟩
      (v.start_dst u).symm (by simp [Labels.Finishes, Eval.tag_eq]) (v.read_at u le_rfl)

theorem hit (u : R.Metadata) (f : R.Dynamics) (bnd : R.Connections)
    (v : R.ToHit c) : R.Paid (!t.source c.block c.label) c.stop c.pos :=
  p.assigned (k := Eval.tag h 2) u f bnd
    ⟨v.2.1, v.2.2.1, v.2.2.2.1, v.2.1, .inr ⟨rfl, .inr (.inl ⟨rfl, v.2⟩)⟩⟩
    (v.1.stop_dst u).symm (by simp [Labels.Finishes, Eval.tag_eq]) (v.1.read_at u v.1.slot.lt.le)

theorem finish (u : R.Metadata) (f : R.Dynamics) (bnd : R.Connections)
    (scale : RegularScale β T)
    (decl : t.Declared (R.step n) (obj h (R.index n)) k y b q a)
    (side : boolObj h i = (R.step n).src) (fin : t.Finishes k) :
    R.Paid i n (t.defaultSet (R.step n) k y b a) := by
  have si : boolObj h i = t.eventSide (R.step n) k := by
    simp only [Labels.eventSide, branch, fin, ↓reduceIte, side]
  have big := t.default_large p.solution.env.live scale (u.bound _) decl fin z (boolObj h i)
  refine p.pay u f bnd ⟨decl, Short.bit_mem _ _, si, .inl rfl⟩ ?_ (fun _ m => m)
  rw [p.live, p.scale, p.descriptor]
  exact big

theorem default_request (u : R.Metadata) (f : R.Dynamics) (bnd : R.Connections)
    (scale : RegularScale β T) (v : R.Commit c) :
    R.Paid (t.source c.block c.label) c.stop (R.input c.block c.label c.birth) := by
  have my := v.1.block_mem u c.stop
  have mb := v.1.label_mem u v.1.slot.lt.le
  have mq := v.1.present u v.1.slot.lt.le
  by_cases m : t.AboveKappa
  · have done := p.finish (k := Eval.tag h 1) u f bnd scale
      ⟨my, mb, mq, my, .inr ⟨rfl, .inl ⟨rfl, m, v.2⟩⟩⟩ (v.1.stop_src u).symm (.inl rfl)
    simpa [input, Labels.defaultSet, Labels.area, t.region_one, branch, Eval.tag_eq, m,
      v.1.marked f m, Schedule.obj, Schedule.start, zeroObj] using done
  · have done := p.finish (k := Eval.tag h 4) u f bnd scale
      ⟨my, mb, mq, my, .inr ⟨rfl, .inr (.inr (.inr ⟨rfl, m, v.2⟩))⟩⟩
      (v.1.stop_src u).symm (.inr rfl)
    simpa only [input, Labels.defaultSet, branch, m, ↓reduceIte, v.1.lookup f,
      bnd.column c v] using done

end Execution

end

end OrdinalRecursion.Long.Run
