module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal
public import Friedberg_Muchnik_Ordinal_Recursion.HighRegular
public import Friedberg_Muchnik_Ordinal_Recursion.PairNativeRun

namespace OrdinalRecursion.OrdinalSubset

@[expose] public section

open Order Ordinal HighOrdinal
open High (field snd snd_pair fst fst_pair simple_fst simple_snd simple_field simple_matrix)
open Eval (pair)

universe u

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d r q H L Y k a x z : Obj β} {i : Bool} {n m t : Tick β}

noncomputable def pointOf (r : Obj β) := field 3 r

noncomputable def descriptor (i t e : Obj β) := pair i (pair t e)

def Record (r : Obj β) : Prop :=
  programCheck (key r) (descriptor (field 2 r) (task r) (code r)) (nameProof r)

def Sparse (a x : Obj β) : Prop :=
  Cut (projectum β) a ∧ Cut (projectum β) x ∧
    ∃ j, Mem j x ∧ ∃ v, Mem v x ∧ Pairing.Reads (projectum β) j a a ∧ Mem j v

def Small (r : Obj β) : Prop :=
  Cut (projectum β) (block r) ∧ Mem (pointOf r) (block r) ∧
    ∀ y, Mem y (neg r) → Cut (projectum β) y → Mem y (block r)

def Tag (r : Obj β) : Prop :=
  Pairing.Reads (projectum β) (address r) (key r) (splitProof r) ∧
    Sparse (address r) (pointOf r)

def At (H r : Obj β) : Prop := ∃ u, Mem u H ∧ Mem r (snd u)

def Entered (H : Obj β) (i : Bool) (x : Obj β) : Prop :=
  ∃ u, Mem u H ∧ ∃ d, Mem d (snd u) ∧ side d = i ∧ pointOf d = x

def Clear (H r : Obj β) : Prop := ∀ y, Mem y (neg r) → ¬Entered H (!side r) y

def Respects (H d r : Obj β) : Prop :=
  address r ≠ address d ∧ (Higher d r → ¬Mem (pointOf r) (neg d)) ∧
    (key d = key r → ¬Clear H d)

def Free (H r : Obj β) : Prop :=
  ¬Entered H (side r) (pointOf r) ∧ Clear H r ∧
    ∀ u, Mem u H → ∀ d, Mem d (snd u) → Respects H d r

def Cause (p : Predicate β) (H r : Obj β) : Prop :=
  (IsTest r ∧ p ![code r, pointOf r, pos r, neg r, proofOf r] ∧
    ∀ x, Mem x (pos r) → Entered H (!side r) x) ∨
  (¬IsTest r ∧ Mem (pointOf r) (code r) ∧ neg r = HighOrdinal.zero)

def Admitted (p : Predicate β) (H r : Obj β) : Prop :=
  Record r ∧ Small r ∧ Tag r ∧ Free H r ∧ Cause p H r

def Visible (L k r : Obj β) : Prop :=
  Mem k L ∧ Mem r L ∧ ∃ u, Mem u L ∧ programCheck k r u

def Before (k r a d : Obj β) : Prop :=
  Higher r d ∨ (key r = key d ∧ Mem k a)

def Selected (p : Predicate β) (L H r : Obj β) : Prop :=
  Admitted p H r ∧ ∃ k, Mem k L ∧ Visible L k r ∧
    ∀ a, Mem a L → ∀ d, Mem d L → Visible L a d → Admitted p H d → ¬Before a d k r

theorem Record.named (e : Record r) :
    program (key r) (descriptor (field 2 r) (task r) (code r)) :=
  (program_iff _ _).mpr ⟨_, e⟩

theorem Record.small (e : Record r) : Cut (projectum β) (key r) :=
  program_spec.2.domain _ _ e.named

theorem Record.same (e : Record r) (f : Record d) (h : key r = key d) :
    side r = side d ∧ task r = task d ∧ code r = code d := by
  have v := e.named
  rw [h] at v
  obtain ⟨s, t⟩ := Eval.pair_eq.mp (program_spec.2.single _ _ _ v f.named)
  exact ⟨by rw [side, side, s], Eval.pair_eq.mp t⟩

theorem Visible.named (v : Visible L k r) : program k r := by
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
  obtain ⟨d, ⟨a, w, g⟩, z⟩ := (InvImage.wf (fun r : Obj β => (key r).val) ZFSet.mem_wf).has_min
    W ⟨r, k, v, e⟩
  let T := {b : Obj β | ∃ s, Visible L b s ∧ Admitted p H s ∧ key s = key d}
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
