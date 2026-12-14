module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Rules
public import Friedberg_Muchnik_Ordinal_Recursion.Scale.Bounds

namespace OrdinalRecursion.Scale

@[expose] public section

open Ordinal Order ZFSet Decision

universe u
variable {β i j b : Ordinal.{u}} {H x y : Obj β} {f : Ordinal.{u} → Ordinal.{u}}

noncomputable def step (x : Obj β) : Obj β :=
  ⟨insert x.val x.val, (S_rudClosed β).insert x.property x.property⟩

theorem step_eq : SuccessorGraph x y ↔ step x = y := by
  rw [successor_iff, ← Subtype.val_inj]
  rfl

theorem step_point (h : IsSuccLimit β) (hi : i < β) :
    step (point h hi) = point h (h.succ_lt hi) := by
  apply Subtype.ext
  change insert i.toZFSet i.toZFSet = (succ i).toZFSet
  rw [succ_eq_add_one, toZFSet_add_one]

def Initial (f : Ordinal.{u} → Ordinal.{u}) (x H : Obj β) : Prop :=
  Cut (projectumCof β) x ∧ ExactGraph (Graph (projectumCof β) f) (step x) H

theorem exact_row {E : Obj β → Obj β → Prop} {D : Obj β} (e : ExactGraph E D H) :
    RowAt H x y ↔ Mem x D ∧ E x y := by
  rw [RowAt, e]
  constructor
  · rintro ⟨z, hz, w, ew, he⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp he
    exact ⟨hz, ew⟩
  · exact fun t => ⟨x, t.1, y, t.2, rfl⟩

theorem Initial.row (h : IsSuccLimit β) (hi : i < projectumCof β)
    (hj : j < projectumCof β) (hb : b < projectum β)
    (e : Initial f (point h (hi.trans_le ((projectumCof_le h).trans (projectum_le h)))) H) :
    OrdinalEntry H j b ↔ j ≤ i ∧ f j = b := by
  have ht := hj.trans_le ((projectumCof_le h).trans (projectum_le h))
  have eq := e.2
  rw [step_point] at eq
  rw [← entry_point h ht (hb.trans_le (projectum_le h)), exact_row eq, point_mem, lt_succ_iff]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨k, _, ex, ey⟩
    have jk : k = j := toZFSet_injective ex
    subst k
    exact toZFSet_injective ey
  · exact fun t => ⟨j, hj, rfl, congrArg Ordinal.toZFSet t⟩

theorem Initial.unique {G : Obj β} (e : Initial f x H) (g : Initial f x G) : H = G :=
  exactGraph_unique e.2 g.2

theorem short_initial (h : IsSuccLimit β) (le : projectumCof β ≤ sigmaOneCof β)
    (hf : NativeMap β (projectumCof β) (projectum β) f) :
    Native2 (@Mem β) (Initial f) ∧ TotalOn (projectumCof β) (@Initial β f) := by
  have a (x : Obj β) (hx : Cut (projectumCof β) x) : Allowed (projectumCof β) (step x) := by
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hf.dom x).mp hx
    rw [step_point]
    have hs := (projectumCof_limit h).succ_lt hi
    exact ⟨(cut_point h _).mpr (hs.trans_le le),
      fun _ hz => toZFSet_subset_toZFSet_iff.mpr hs.le hz⟩
  constructor
  · have n := restriction_native h hf.dom hf.native (hf.totalOn h)
    have t := @Term.coord (Obj β) 2
    apply ((SigmaOne.matrix (Bounded.cut h hf.dom (t 0))).conj
      (((SigmaOne.matrix (Bounded.successor (t 0).lift .last)).conj
        (n.apply .last (t 1).lift)).ex)).congr
    intro w
    refine and_congr_right (fun hx => ?_)
    constructor
    · rintro ⟨z, ez, _, val⟩
      rwa [step_eq.mp ez]
    · exact fun val => ⟨_, step_eq.mpr rfl, a _ hx, val⟩
  · intro x hx
    obtain ⟨G, g, _⟩ := restriction_total h hf.native (hf.totalOn h) (a x hx)
    exact ⟨G, ⟨hx, g.2⟩, fun _ e => exactGraph_unique e.2 g.2⟩

theorem internal_initial (h : IsSuccLimit β)
    (hf : InternalMap β (projectumCof β) (projectum β) f) :
    Native2 (@Mem β) (Initial f) ∧ TotalOn (projectumCof β) (@Initial β f) := by
  obtain ⟨G, graph⟩ := hf.graph
  have row (x y : Obj β) : RowAt G x y ↔ Graph (projectumCof β) f x y := by
    unfold RowAt Mem
    rw [Eval.pair_val, graph]
    constructor
    · rintro ⟨j, hj, eq⟩
      obtain ⟨a, b⟩ := pair_inj.mp eq
      exact ⟨j, hj, a.symm, b.symm⟩
    · rintro ⟨j, hj, a, b⟩
      exact ⟨j, hj, pair_inj.mpr ⟨a.symm, b.symm⟩⟩
  have graph' (x : Obj β) : ExactGraph (Graph (projectumCof β) f) (step x) (cut (step x) G) := by
    intro z
    rw [mem_cut]
    apply exists_congr
    intro i
    apply and_congr_right
    intro _
    exact exists_congr fun y => and_congr_left' (row i y)
  constructor
  · have t := @Term.coord (Obj β) 2
    have check := (simple_cut (Term.last (v := coords (α := Obj β) 2)).simple
      (Term.param G).simple).eq (t 1).lift.simple
    apply ((SigmaOne.matrix (Bounded.cut h hf.dom.le (t 0))).conj
      ((SigmaOne.matrix ((Bounded.successor (t 0).lift .last).conj check)).ex)).congr
    intro w
    refine and_congr_right (fun _ => ?_)
    constructor
    · rintro ⟨z, ez, eq⟩
      rw [← step_eq.mp ez] at eq
      change cut (step (w 0)) G = w 1 at eq
      exact eq ▸ graph' (w 0)
    · exact fun val => ⟨_, step_eq.mpr rfl, exactGraph_unique (graph' _) val⟩
  · exact fun x hx => ⟨_, ⟨hx, graph' x⟩, fun _ e => exactGraph_unique e.2 (graph' x)⟩

theorem initials (h : IsSuccLimit β) (hf : NativeMap β (projectumCof β) (projectum β) f)
    (alt : projectumCof β ≤ sigmaOneCof β ∨ InternalMap β (projectumCof β) (projectum β) f) :
    Native2 (@Mem β) (Initial f) ∧ TotalOn (projectumCof β) (@Initial β f) :=
  alt.elim (fun le => short_initial h le hf) (fun t => internal_initial h t)

end

end OrdinalRecursion.Scale
