module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Hit
public import Friedberg_Muchnik_Ordinal_Recursion.Long.SlotBound
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityCells

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal ZFSet High Eval Schedule LowPriority

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y z : Γ → Obj β}
  {S T q b W k : Obj β} {n m : StrictCofinalityIndex β}

structure Display (h : IsSuccLimit β) extends Long.Displays h where
  long : kappa β < theta β
  test : Strict3 Mem toDisplays.At

noncomputable def span (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (v : Obj β) :=
  Long.branch (Mem (times h l) v) v (times h l)

variable (h l) in
theorem simple_span (a : Simple v x) : Simple v (fun w => span h l (x w)) :=
  Long.simple_branch ((Term.param (times h l)).simple.mem a) a (Term.param _).simple

namespace Display

variable (d : Display h) (l : sigmaOneCof β < projectum β)
noncomputable def bound (n : StrictCofinalityIndex β) := span h l (d.cut n)

theorem bound_iff (n : StrictCofinalityIndex β) :
    Mem b (d.bound l n) ↔ Cut (max (kappa β) (d.u n.val)) b := by
  have e : Mem (times h l) (d.cut n) ↔ kappa β < d.u n.val := cut_point h _
  by_cases a : kappa β < d.u n.val
  · rw [bound, span, Long.branch, ite_eq_left (e.2 a), max_eq_right a.le]
    rfl
  · rw [bound, span, Long.branch, ite_eq_right (mt e.1 a), max_eq_left (le_of_not_gt a)]
    rfl

theorem width (n : StrictCofinalityIndex β) : Cut (Batch.width β) (d.bound l n) := by
  have b : max (kappa β) (d.u n.val) < Batch.width β := by
    unfold Batch.width
    split
    · exact max_lt (d.long.trans_le (theta_le h (names h))) (d.bounds.graph.maps _ n.property)
    · next e =>
      exact max_lt (d.long.trans_le (le_of_not_gt e)) (d.bounds.fixed (le_of_not_gt e) _ n.property)
  rw [bound, span, Long.branch]
  split
  · exact (cut_point h _).2 ((le_max_right _ _).trans_lt b)
  · exact (cut_point h _).2 ((le_max_left _ _).trans_lt b)

theorem small (n : StrictCofinalityIndex β) : Cut (projectum β) (d.bound l n) :=
  Long.slots_small h (d.width l n)

theorem mono_bound (p : n ≤ m) (a : Mem q (d.bound l n)) : Mem q (d.bound l m) :=
  (d.bound_iff l m).2 (toZFSet_subset_toZFSet_iff.2
    (max_le_max le_rfl (d.bounds.mono n.property m.property p)) ((d.bound_iff l n).1 a))

theorem tick (n : StrictCofinalityIndex β) (p : Cut (kappa β) q) : Mem q (d.bound l n) :=
  (d.bound_iff l n).2 (toZFSet_subset_toZFSet_iff.2 (le_max_left _ _) p)

theorem visible (n : StrictCofinalityIndex β) (p : Mem q (d.cut n)) : Mem q (d.bound l n) :=
  (d.bound_iff l n).2 (toZFSet_subset_toZFSet_iff.2 (le_max_right _ _) p)

theorem exposure (p : Cut (theta β) q) :
    ∃ n : StrictCofinalityIndex β, ∀ m ≥ n, Mem q (d.bound l m) := by
  obtain ⟨a,rfl⟩ := Long.of_block_cut h p
  obtain ⟨n,r⟩ := d.eventually_cut a.property
  exact ⟨n,fun m e => d.visible l m ((point_mem h _ _).mpr (r m e))⟩

noncomputable def name (_d : Display h) (T q : Obj β) : Obj β :=
  lookup h (source h l) (fun k => RowAt T q k)

def Read (T q x : Obj β) : Prop :=
  RowAt T q (d.name l T q) ∧ d.read (d.name l T q) x

theorem read_test (t : Simple v x) (u : Simple v y) (r : Simple v z) :
    SigmaOne Mem v (fun w => d.Read l (x w) (y w) (z w)) := by
  have f := Simple.lookup h (p := fun w k => RowAt (x w) (y w) k)
    (Term.param (source h l)).simple (Short.simple_row t.lift u.lift Term.last.simple)
  exact (SigmaOne.matrix (Short.simple_row t u f)).conj (d.cert.read.on_simple f r)

theorem unique {Y : Obj β} (p : d.Read l T q W) (r : d.Read l T q Y) : W = Y :=
  d.single _ _ _ p.2 r.2

theorem row_iff (n : StrictCofinalityIndex β) :
    d.Read l (d.table n) q W ↔ ∃ k, RowAt (d.table n) q k ∧ d.read k W := by
  refine ⟨fun p => ⟨_,p⟩,?_⟩
  rintro ⟨k,p,r⟩
  have e : d.name l (d.table n) q = k :=
    lookup_eq h (d.cert.domain _ _ ((d.row _ _ _).mp p).2.2) p
      (fun _ _ s => d.stable n n q _ _ s p)
  rw [Read,e]
  exact ⟨p,r⟩

theorem input (p : d.Read l (d.table n) q W) : Mem q (d.bound l n) :=
  d.visible l n ((d.row _ _ _).mp p.1).1

theorem sound (p : d.Read l (d.table n) q W) : d.entry q W :=
  d.cert.sound _ _ _ ((d.row _ _ _).mp p.1).2.2 p.2

theorem persists (p : n ≤ m) (e : d.Read l (d.table n) q W) : d.Read l (d.table m) q W :=
  (d.row_iff l m).mpr ⟨_,d.toDisplays.mono p _ _ e.1,e.2⟩

theorem shown (p : d.entry q W) :
    ∃ n : StrictCofinalityIndex β, ∀ m ≥ n, d.Read l (d.table m) q W := by
  obtain ⟨a,rfl⟩ := Long.of_block_cut h (d.listing.domain _ _ p)
  obtain ⟨n,t⟩ := d.permanent p
  exact ⟨n,fun m u => (d.row_iff l m).mpr (t m u)⟩

end Display

end OrdinalRecursion.Splitting.LowLong
