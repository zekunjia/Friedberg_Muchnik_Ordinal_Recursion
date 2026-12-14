module

public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Fill
import Mathlib.Order.OrderIsoNat

namespace OrdinalRecursion.Issue.Engine

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses Greedy NativeRun

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ ≤ projectum β}
  {z t s H V B P R M d e q r x y : Obj β}
  (D : Engine h l hk E U)

noncomputable def clock (h : IsSuccLimit β) (i : CofinalityIndex β) : Obj β :=
  point h (i.property.trans_le (sigmaOneCof_le h))

theorem clock_lt (h : IsSuccLimit β) {a b : CofinalityIndex β} :
    Mem (clock h a) (clock h b) ↔ a < b :=
  point_mem h _ _

theorem to_clock (h : IsSuccLimit β) (ht : Cut (sigmaOneCof β) t) :
    ∃ a : CofinalityIndex β, clock h a = t := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (sigmaOneCof_le h) _).mp ht
  exact ⟨⟨i, hi⟩, rfl⟩

theorem clock_cut (h : IsSuccLimit β) (i : CofinalityIndex β) : Cut (sigmaOneCof β) (clock h i) :=
  (cut_point h _).mpr i.property

def times (z y : Obj β) : Set (CofinalityIndex β) := {i | ∃ q, D.Hit z (clock h i) q y}

theorem times_finite (z y : Obj β) : (D.times z y).Finite := by
  let S := ↥(D.times z y)
  let rank := fun i : S => i.property.choose
  have atRank (i : S) : D.Hit z (clock h i.val) (rank i) y := i.property.choose_spec
  have : WellFoundedGT S := by
    refine (InvImage.wf (fun i : S => (rank i).val) ZFSet.mem_wf).mono ?_
    intro i j lt
    exact D.decreases (atRank i) (atRank j) ((clock_lt h).mpr lt)
  exact Finite.of_wellFoundedLT_of_wellFoundedGT S

theorem seen_rank (v : Value D.Next z t V) (m : Mem d (seen V)) (b : Rank d q)
    (hit : RowAt (High.tripleTail V) q y) :
    ∃ u, D.Assigned z t d u y := by
  obtain ⟨e, a, i, g⟩ := D.hit_rank (q := q) (y := y) ⟨_, v, hit⟩
  obtain rfl := D.family.same (D.seen_event v m) (D.starts_info a).2 b g
  obtain ⟨u, hu, k⟩ := b
  exact ⟨u, a, i, hu, q, k, _, v, hit⟩

theorem survives {u : Obj β} (a : D.Assigned z t d u y) (v : Value D.Next z s V)
    (no : ∀ b, Mem b s → ¬U (snd z) (Eval.triple (token d) y b)) :
    Mem y (High.field 1 V) := by
  have ⟨W, w, _⟩ := D.values z t (D.starts_info a.1).1
  have m := (mem_meet.mp (D.assigned_pool w a).2.1).2
  induction s using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) generalizing V with
  | h s ih =>
    rcases compare_time (h := h) (D.time w) (D.time v) with lt | rfl | lt
    · obtain ⟨H, R, _, g, r, eq, _⟩ := D.unpack v
      rw [eq, mem_nextLive]
      refine ⟨D.domain w m, ?_, .inr ⟨t, lt, ?_⟩⟩
      · intro b hb
        exact ih b hb (D.at_read g hb) (fun c hc =>
          no c (((isOrdinal_toZFSet _).mem g.2.1).isTransitive.mem_trans hc hb))
      · rw [D.read_at g lt w]
        obtain ⟨f, _, hu, q, k, n⟩ := a
        exact ⟨d, D.new_seen f w, q, (D.hit_info n).2.1, ⟨u, hu, k⟩, (D.hit_iff w).mp n,
          fun b hb x => no b hb ((D.notices.exact_union _ _).mpr ⟨_, _, r, x⟩)⟩
    · rwa [v.unique D.single w]
    · exact D.earlier lt w v m

def AlwaysReleased (z y : Obj β) : Prop :=
  ∀ t d u, D.Assigned z t d u y → ∃ b, Cut (sigmaOneCof β) b ∧ U (snd z) (Eval.triple (token d) y b)

theorem cleared_after (all : D.AlwaysReleased z y) (i : D.times z y) :
    ∃ k : CofinalityIndex β, ∀ j : CofinalityIndex β, k < j → ∀ R, D.releases z (clock h j) R →
      ∀ V, Value D.Next z (clock h i.val) V → ¬Kept V R y (clock h j) := by
  obtain ⟨q, p⟩ := i.property
  obtain ⟨d, a, o, r⟩ := D.hit_rank p
  obtain ⟨u, hu, g⟩ := r
  have a' : D.Assigned z (clock h i.val) d u y := ⟨a, o, hu, q, g, p⟩
  obtain ⟨b, hb, yes⟩ := all _ _ _ a'
  obtain ⟨s, S, v, m⟩ := (D.notices.exact_union _ _).mp yes
  obtain ⟨b', rfl⟩ := to_clock h hb
  obtain ⟨s', rfl⟩ := to_clock h (D.notices.domain _ _ _ v)
  refine ⟨max b' s', ?_⟩
  rintro j lt R e V w ⟨f, hf, r, _, m', hit, no⟩
  obtain ⟨u', a''⟩ := D.seen_rank w hf m' hit
  obtain rfl := D.disjoint a' a''
  have ls := (clock_lt h).mpr ((le_max_right _ _).trans_lt lt)
  exact no _ ((clock_lt h).mpr ((le_max_left _ _).trans_lt lt))
    (D.notices.increasing _ _ _ _ _ v e ls m)

theorem removed (all : D.AlwaysReleased z y) (d : Domain h κ y) :
    ∃ s V, Value D.Next z s V ∧ ¬Mem y (High.field 1 V) := by
  obtain ⟨b, hb, p⟩ := d
  obtain ⟨i, rfl⟩ := to_clock h hb
  have : Finite ↥(D.times z y) := D.times_finite z y
  have : Nonempty (CofinalityIndex β) := ⟨i⟩
  let k := fun n : D.times z y => (D.cleared_after all n).choose
  obtain ⟨a, hk⟩ := (Set.finite_range k).bddAbove
  let j : CofinalityIndex β :=
    ⟨succ (max i a).val, (sigmaOneCof_limit h).succ_lt (max i a).property⟩
  have lt : max i a < j := lt_succ (max i a).val
  obtain ⟨V, v, _⟩ := D.values z (clock h j) (clock_cut h j)
  refine ⟨_, _, v, ?_⟩
  obtain ⟨H, R, _, g, r, eq, _⟩ := D.unpack v
  rw [eq, mem_nextLive]
  rintro ⟨_, _, (high | ⟨s, hs, stay⟩)⟩
  · exact high _ ((clock_lt h).mpr ((le_max_left _ _).trans_lt lt)) p
  · have w := D.at_read g hs
    obtain ⟨s', rfl⟩ := to_clock h (D.time w)
    obtain ⟨_, _, q, _, _, hit, _⟩ := id stay
    let n : D.times z y := ⟨s', q, _, w, hit⟩
    have bd : k n ≤ a := hk (Set.mem_range_self n)
    exact (D.cleared_after all n).choose_spec j
      ((bd.trans (le_max_right _ _)).trans_lt lt) R r _ w stay

end

end OrdinalRecursion.Issue.Engine
