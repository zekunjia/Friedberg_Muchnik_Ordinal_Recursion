module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Actual

@[expose] public section

namespace OrdinalRecursion.Short.Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

variable {n m t b : StrictCofinalityIndex β} {u a r W X : Obj β} {i : Bool}

def Sends (t : StrictCofinalityIndex β) (i : Bool) (r W a : Obj β) :=
  Issue h l (obj h t) (D.table t) (D.key t) (boolObj h i) r W a (D.cmd t)

def Tests (t b : StrictCofinalityIndex β) :=
  Ready B D.E (obj h t) (D.hist t) (D.table t) (boolObj h (!Base.src h t))
    (obj h (who t)) (obj h b) (birthMark h l (obj h t) (D.table t) (D.bound t) (obj h b))
    (B.descriptor (who t)) (B.pos t) (B.neg t) (B.cert t)

noncomputable def visitData (t b : StrictCofinalityIndex β) (u : Obj β) (yes : Bool) :=
  packet (D.key t) (boolObj h (!Base.src h t)) (oneObj h) (boolObj h yes)
    (obj h (who t)) (D.bound t) (obj h b) u

noncomputable def reserveData (t n : StrictCofinalityIndex β) :=
  packet (D.key t) (boolObj h (Base.src h n)) (zeroObj h) (oneObj h)
    (obj h (who n)) (D.bound t) (zeroObj h) (zeroObj h)

noncomputable def old (t n : StrictCofinalityIndex β) := oldRow h l (D.table t) (obj h n)

def Chosen (n b : StrictCofinalityIndex β) (u : Obj β) :=
  D.E u (B.pos n) ∧ Born h l (obj h n) (D.table n) (obj h (who n)) (obj h b) ∧
  ((D.Tests n b ∧ D.Sends n (!Base.src h n) (D.bound n) (tailSet h l (B.pos n) (D.bound n))
      (D.visitData n b u true)) ∨
    (¬D.Tests n b ∧ D.cmd n = blank h (D.visitData n b u false)))

def Follows (m n : StrictCofinalityIndex β) :=
  Pending h l (obj h m) (D.table m) (obj h n) ∧
    D.Sends m (Base.src h n) (D.old m n) (testRow h l (D.old m n)) (D.reserveData m n)

theorem primary (on : B.Primary n) : ∃ b u, D.Chosen n b u := by
  have a := (D.actual n).resolve_right fun e => e.1 on
  obtain ⟨_, u, b, g, q, c⟩ := (primary_iff B).1 a
  obtain ⟨j, rfl⟩ := (in_domain h l).1 q.1
  exact ⟨j, u, g, q, c⟩

theorem secondary (off : ¬ B.Primary m) :
    ((¬∃ t, Mem t (obj h m) ∧ Pending h l (obj h m) (D.table m) t) ∧
      D.cmd m = idle h (D.key m) (D.bound m)) ∨ ∃ n, D.Follows m n := by
  have a := (D.actual m).resolve_left fun e => off ((primary_iff B).1 e).1
  rcases a.2 with g | ⟨t, v, p⟩
  · exact .inl g
  obtain ⟨n, _, rfl, _⟩ := (pending_iff h l _ _ _).1 v
  exact .inr ⟨n, v, (reserve_iff h l).1 p⟩

variable {D}

theorem Sends.out (s : D.Sends t i r W a) :
    ∃ J, Listed h l (obj h t) (D.table t) (boolObj h i) r (D.key t) (obj h (width h l t)) J ∧
      D.cmd t = Eval.quintuple a (boolObj h i) W (obj h (width h l t)) J := (issue_iff h l).1 s

theorem Sends.datum (s : D.Sends t i r W a) : D.datum t = a := by
  obtain ⟨_, _, e⟩ := s.out
  rw [Machine.datum, e, Eval.quintuple, fst_pair]

theorem Sends.subset (s : D.Sends t i r W a) {x : Obj β} (p : Mem x (D.responseAt t)) :
    Mem x W := by
  obtain ⟨_, _, e⟩ := s.out
  exact (D.answer e).subset p

theorem datum_blank (e : D.cmd t = blank h a) : D.datum t = a := by
  rw [datum, e, blank, fst_pair]

theorem Follows.next_eq (f : D.Follows m n) : next h n = m :=
  ((successor_at h _ _).1 f.1.1).symm

theorem Follows.before (f : D.Follows m n) : n < m := (obj_mem h _ _).1 f.1.1.1

theorem Chosen.fields (c : D.Chosen n b u) :
    ∃ j, D.datum n = D.visitData n b u j ∧ (j = true ↔ D.Tests n b) := by
  rcases c.2.2 with ⟨p, g⟩ | ⟨p, g⟩
  · exact ⟨true, g.datum, iff_of_true rfl p⟩
  · exact ⟨false, datum_blank g, iff_of_false Bool.false_ne_true p⟩

/-- Simplify projections of the data recorded for visits, reservations and idle stages. -/
macro (name := fmData) "fm_data" : tactic => `(tactic|
  simp only [visitData, reserveData, idle, blank,
    visiting, sending, side, smallKey, label, marker, birth, support,
    packet, Eval.triple, fst_pair, snd_pair])

theorem Chosen.read (c : D.Chosen n b u) :
    visiting (D.info n) = oneObj h ∧ label (D.info n) = obj h (who n) ∧
    side (D.info n) = boolObj h (!Base.src h n) ∧ birth (D.info n) = obj h b ∧
    support (D.info n) = u ∧ (sending (D.info n) = oneObj h ↔ D.Tests n b) := by
  obtain ⟨j, f, g⟩ := c.fields
  rw [D.info_eq n, f]
  fm_data
  exact ⟨trivial, trivial, trivial, trivial, trivial, (bit_eq h j true).trans g⟩

theorem Follows.read (f : D.Follows m n) :
    visiting (D.info m) = zeroObj h ∧ sending (D.info m) = oneObj h ∧
    label (D.info m) = obj h (who n) ∧ side (D.info m) = boolObj h (Base.src h n) := by
  rw [D.info_eq m, f.2.datum]
  fm_data
  exact ⟨trivial, trivial, trivial, trivial⟩

end OrdinalRecursion.Short.Machine
