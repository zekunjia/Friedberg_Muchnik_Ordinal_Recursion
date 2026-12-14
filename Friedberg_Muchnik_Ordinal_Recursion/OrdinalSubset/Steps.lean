module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Eligibility

namespace OrdinalRecursion.OrdinalSubset

@[expose] public section

open Order Ordinal HighOrdinal
open High (field snd snd_pair fst fst_pair simple_fst simple_snd simple_field simple_matrix)
open Eval (pair)

universe u

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d r q H L Y k a x z : Obj β} {i : Bool} {n m t : CofinalityIndex β}

local notation "priorityKey" => High.field 0
local notation "programData" => High.field 1
local notation "ordinalInput" => High.field 3
local notation "positiveSupport" => High.field 4
local notation "negativeSupport" => High.field 5

/-- Check the name of a ticket using the layout of `HighOrdinal.ticket`.
Here slot 3 is itself the ordinal to enter. The side, task and parameter are named
together by the priority number in slot 0. -/
def Record (r : Obj β) : Prop :=
  ProgramCheck (priorityKey r) (Eval.triple (field 2 r) (task r) (programData r)) (High.field 7 r)

def Sparse (a x : Obj β) : Prop :=
  Cut (projectum β) a ∧ Cut (projectum β) x ∧
    ∃ j, Mem j x ∧ ∃ v, Mem v x ∧ Pairing.Reads (projectum β) j a a ∧ Mem j v

def Small (r : Obj β) : Prop :=
  Cut (projectum β) (block r) ∧ Mem (ordinalInput r) (block r) ∧
    ∀ y, Mem y (negativeSupport r) → Cut (projectum β) y → Mem y (block r)

def Tag (r : Obj β) : Prop :=
  Pairing.Reads (projectum β) (address r) (priorityKey r) (splitProof r) ∧
    Sparse (address r) (ordinalInput r)

def At (H r : Obj β) : Prop := ∃ u, Mem u H ∧ Mem r (snd u)

def Entered (H : Obj β) (i : Bool) (x : Obj β) : Prop :=
  ∃ u, Mem u H ∧ ∃ d, Mem d (snd u) ∧ side d = i ∧ ordinalInput d = x

def Clear (H r : Obj β) : Prop := ∀ y, Mem y (negativeSupport r) → ¬Entered H (!side r) y

def Respects (H d r : Obj β) : Prop :=
  address r ≠ address d ∧ (Higher d r → ¬Mem (ordinalInput r) (negativeSupport d)) ∧
    (priorityKey d = priorityKey r → ¬Clear H d)

def Free (H r : Obj β) : Prop :=
  ¬Entered H (side r) (ordinalInput r) ∧ Clear H r ∧
    ∀ u, Mem u H → ∀ d, Mem d (snd u) → Respects H d r

def Cause (p : Predicate β) (H r : Obj β) : Prop :=
  (IsTest r ∧
    p ![programData r, ordinalInput r, positiveSupport r, negativeSupport r, High.field 6 r] ∧
    ∀ x, Mem x (positiveSupport r) → Entered H (!side r) x) ∨
  (¬IsTest r ∧ Mem (ordinalInput r) (programData r) ∧ negativeSupport r = HighOrdinal.zero)

def Admitted (p : Predicate β) (H r : Obj β) : Prop :=
  Record r ∧ Small r ∧ Tag r ∧ Free H r ∧ Cause p H r

def Visible (L k r : Obj β) : Prop :=
  Mem k L ∧ Mem r L ∧ ∃ u, Mem u L ∧ ProgramCheck k r u

def Before (k r a d : Obj β) : Prop :=
  Higher r d ∨ (priorityKey r = priorityKey d ∧ Mem k a)

def Selected (p : Predicate β) (L H r : Obj β) : Prop :=
  Admitted p H r ∧ ∃ k, Mem k L ∧ Visible L k r ∧
    ∀ a, Mem a L → ∀ d, Mem d L → Visible L a d → Admitted p H d → ¬Before a d k r

theorem Record.named (e : Record r) :
    Program (High.field 0 r) (Eval.triple (field 2 r) (task r) (High.field 1 r)) :=
  (program_iff _ _).mpr ⟨_, e⟩

theorem Record.small (e : Record r) : Cut (projectum β) (High.field 0 r) :=
  program_spec.2.domain _ _ e.named

theorem Record.same (e : Record r) (f : Record d) (h : High.field 0 r = High.field 0 d) :
    side r = side d ∧ task r = task d ∧ High.field 1 r = High.field 1 d := by
  have v := e.named
  rw [h] at v
  obtain ⟨s, t⟩ := Eval.pair_eq.mp (program_spec.2.single _ _ _ v f.named)
  exact ⟨by rw [side, side, s], Eval.pair_eq.mp t⟩

theorem Visible.named (v : Visible L k r) : Program k r := by
  obtain ⟨_, _, u, _, m⟩ := v
  exact (program_iff _ _).mpr ⟨u, m⟩

theorem Visible.small (v : Visible L k r) : Cut (projectum β) k :=
  program_spec.2.domain _ _ v.named

theorem eventually_visible (r : Obj β) : ∃ n, ∀ m ≥ n, ∃ k, Visible (level m) k r := by
  obtain ⟨k, w, p⟩ := program_cover r
  obtain ⟨x, v⟩ := level_cover (number k)
  obtain ⟨y, t⟩ := level_cover r
  obtain ⟨z, u⟩ := level_cover w
  refine ⟨max x (max y z), fun m g => ?_⟩
  obtain ⟨e, f⟩ := max_le_iff.mp g
  obtain ⟨j, l⟩ := max_le_iff.mp f
  exact ⟨_, level_mono e v, level_mono j t, _, level_mono l u, p⟩

theorem compare {x y : Obj β} (a : Cut (projectum β) x) (b : Cut (projectum β) y) :
    Mem x y ∨ x = y ∨ Mem y x := by
  obtain ⟨i, _, rfl⟩ := (cut_iff limit (projectum_le limit) _).mp a
  obtain ⟨j, _, rfl⟩ := (cut_iff limit (projectum_le limit) _).mp b
  exact (lt_trichotomy i j).imp (point_mem limit _ _).mpr
    (Or.imp (point_eq limit _ _).mpr (point_mem limit _ _).mpr)

theorem Selected.unique (e : Selected p L H r) (g : Selected p L H d) : r = d := by
  obtain ⟨e, k, hk, v, j⟩ := e
  obtain ⟨g, a, ha, w, l⟩ := g
  have l' := l k hk r v.2.1 v e
  have j' := j a ha d w.2.1 w g
  rcases compare e.1.small g.1.small with lt | eq | lt
  · exact (l' (.inl lt)).elim
  · rcases compare v.small w.small with lt | rfl | lt
    · exact (l' (.inr ⟨eq, lt⟩)).elim
    · exact program_spec.2.single _ _ _ v.named w.named
    · exact (j' (.inr ⟨eq.symm, lt⟩)).elim
  · exact (j' (.inl lt)).elim

theorem select (v : Visible L k r) (e : Admitted p H r) :
    ∃ d, Selected p L H d ∧ ¬Higher r d := by
  let W := {q : Obj β | ∃ k, Visible L k q ∧ Admitted p H q}
  obtain ⟨d, ⟨a, w, g⟩, z⟩ :=
    (InvImage.wf (fun r : Obj β => (High.field 0 r).val) ZFSet.mem_wf).has_min
    W ⟨r, k, v, e⟩
  let T := {b : Obj β | ∃ s, Visible L b s ∧ Admitted p H s ∧ High.field 0 s = High.field 0 d}
  obtain ⟨b, ⟨s, m, u, eq⟩, l⟩ := (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf).has_min
    T ⟨a, d, w, g, rfl⟩
  refine ⟨s, ⟨u, b, m.1, m, ?_⟩, ?_⟩
  · intro i _ q _ f t h
    rw [Before, Higher, eq] at h
    exact h.elim (z q ⟨i, f, t⟩) (fun a => l i ⟨q, f, t, a.1⟩ a.2)
  · rw [Higher, eq]
    exact z r ⟨k, v, e⟩

end
end OrdinalRecursion.OrdinalSubset
