module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictOffers
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Eval

structure IncreasingFamily (V : Obj β → Obj β) : Prop where
  graph : StrictGraph Mem (fun b U => Cut (projectum β) b ∧ V b = U)
  increasing : ∀ b c, Cut (projectum β) c → Mem b c → Included (V b) (V c)

def BoundedBy (V : Obj β → Obj β) (P : Obj β) :=
  ∃ b, Cut (projectum β) b ∧ Included P (V b)

def RestrictedPositive (A : Obj β → Prop) (V : Obj β → Obj β) (P : Obj β) :=
  positive A P ∧ BoundedBy V P

def SeparatedOn (A : Obj β → Prop) (V W : Obj β → Obj β) :=
  ∀ b x, Cut (projectum β) b → A x → Mem x (V b) → ¬ Mem x (W b)

variable {V W : Obj β → Obj β} {A : Obj β → Prop} (h : IsSuccLimit β)

noncomputable def unionFamily (V W : Obj β → Obj β) (b : Obj β) :=
  (ops h).union (V b) (W b)

theorem IncreasingFamily.union (v : IncreasingFamily V) (w : IncreasingFamily W) :
    IncreasingFamily (unionFamily h V W) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  constructor
  · have i := @Term.coord (Obj β) 2
    have x := (Term.last (v := coords (α := Obj β) 2)).lift
    have g := (v.graph.apply (i 0).lift.lift x).conj ((w.graph.apply (i 0).lift.lift .last).conj
      (SigmaOne.matrix (.join (i 1).lift.lift x .last)).strict)
    apply g.ex.ex.congr
    intro t
    change (∃ a b, (Cut (projectum β) (t 0) ∧ V (t 0) = a) ∧
      (Cut (projectum β) (t 0) ∧ W (t 0) = b) ∧ Join Mem (t 1) a b) ↔ _
    constructor
    · rintro ⟨a, b, ⟨c, rfl⟩, ⟨_, rfl⟩, f, k, d⟩
      exact ⟨c, obj_ext fun z => ((ops h).union_spec _ _ _).trans
        ⟨fun y => y.elim (f z) (k z), d z⟩⟩
    · rintro ⟨c, e⟩
      exact ⟨V (t 0), W (t 0), ⟨c, rfl⟩, ⟨c, rfl⟩, by rw [← e]; exact (ops h).join _ _⟩
  · intro b c y l x r
    exact ((ops h).union_spec _ _ _).mpr (((ops h).union_spec _ _ _).mp r |>.imp
      (v.increasing b c y l x) (w.increasing b c y l x))

include h in
theorem IncreasingFamily.bound (v : IncreasingFamily V) : StrictPredicate Mem (BoundedBy V) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have x := (Term.last (v := coords (α := Obj β) 1)).lift
  have r := (v.graph.apply x .last).conj (SigmaOne.matrix
    (bounded_included (Term.coord 0).lift.lift.simple Term.last.simple)).strict
  apply r.ex.ex.congr
  intro t
  change (∃ b y, (Cut (projectum β) b ∧ V b = y) ∧ Included (t 0) y) ↔ _
  exact ⟨fun ⟨b, _, ⟨c, e⟩, i⟩ => ⟨b, c, e.symm ▸ i⟩,
    fun ⟨b, c, i⟩ => ⟨b, _, ⟨c, rfl⟩, i⟩⟩

include h in
theorem IncreasingFamily.upper (v : IncreasingFamily V) (A : Obj β → Prop) :
    Offers (RestrictedPositive A V) (positive A) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  refine ⟨fun P Q => BoundedBy V P ∧ P = Q, ((v.bound h).apply (.coord 0)).conj
    (SigmaOne.matrix (.eq (.coord 0) (.coord 1))).strict, ?_⟩
  exact fun P => ⟨fun ⟨a, b⟩ => ⟨P, ⟨b, rfl⟩, a⟩, fun ⟨_, ⟨b, e⟩, a⟩ => ⟨e.symm ▸ a, b⟩⟩

theorem common_bound (v : IncreasingFamily V) (w : IncreasingFamily W)
    {U T : Obj β} (f : BoundedBy V U) (g : BoundedBy W T) :
    ∃ k, Cut (projectum β) k ∧ Included U (V k) ∧ Included T (W k) := by
  obtain ⟨i, hi, s⟩ := f
  obtain ⟨j, hj, t⟩ := g
  rcases Tame.compare hi hj with lt | rfl | gt
  · exact ⟨j, hj, fun x m => v.increasing i j hj lt x (s x m), t⟩
  · exact ⟨i, hi, s, t⟩
  · exact ⟨i, hi, s, fun x m => w.increasing j i hi gt x (t x m)⟩

theorem family_join_left (A : Obj β → Prop) (v : IncreasingFamily V) (w : IncreasingFamily W) :
    Offers (Together (RestrictedPositive A V) (RestrictedPositive A W))
      (RestrictedPositive A (unionFamily h V W)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  refine ⟨fun P Q => ∃ U T, P = pair U T ∧ Join Mem Q U T ∧ BoundedBy V U ∧ BoundedBy W T, ?_, ?_⟩
  · have i := @Term.coord (Obj β) 2
    have x := (Term.last (v := coords (α := Obj β) 2)).lift
    have a := (i 0).lift.lift.simple.eq (simple_pair x.simple Term.last.simple)
    have b := Bounded.join (R := Mem) (i 1).lift.lift x Term.last
    exact ((SigmaOne.matrix a).strict.conj ((SigmaOne.matrix b).strict.conj
      (((v.bound h).apply x).conj ((w.bound h).apply .last)))).ex.ex
  · intro P
    constructor
    · rintro ⟨U, T, rfl, ⟨a, f⟩, b, g⟩
      refine ⟨_, ⟨U, T, rfl, (ops h).join _ _, f, g⟩, fun z m =>
        (((ops h).union_spec _ _ _).mp m).elim (a z) (b z), ?_⟩
      obtain ⟨k, hk, l, r⟩ := common_bound v w f g
      exact ⟨k, hk, fun z m => ((ops h).union_spec _ _ _).mpr
        ((((ops h).union_spec _ _ _).mp m).imp (l z) (r z))⟩
    · rintro ⟨_, ⟨U, T, rfl, ⟨l, r, _⟩, b, c⟩, a, _⟩
      exact together_pair.mpr ⟨⟨fun x m => a x (l x m), b⟩, fun x m => a x (r x m), c⟩

/-- Pointwise union of two increasing families represents the simultaneous
positive question, with no separation hypothesis. -/
theorem union_family_equivalent (A : Obj β → Prop) (v : IncreasingFamily V)
    (w : IncreasingFamily W) :
    Equivalent (RestrictedPositive A (unionFamily h V W))
      (Together (RestrictedPositive A V) (RestrictedPositive A W)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  refine ⟨⟨fun P Q => ∃ b Z, (Cut (projectum β) b ∧ V b = Z) ∧
    Q = pair (restrictTo P Z) (remove P Z), ?_, ?_⟩, family_join_left h A v w⟩
  · have i := @Term.coord (Obj β) 2
    have x := (Term.last (v := coords (α := Obj β) 2)).lift
    have p := (i 0).lift.lift.simple
    have a := (i 1).lift.lift.simple.eq (simple_pair (simple_restrictTo p Term.last.simple)
      (simple_remove p Term.last.simple))
    exact ((v.graph.apply x .last).conj (SigmaOne.matrix a).strict).ex.ex
  · intro P
    constructor
    · rintro ⟨q, b, c, yes⟩
      refine ⟨_, ⟨b, _, ⟨c, rfl⟩, rfl⟩, together_pair.mpr
        ⟨⟨fun z m => q z (mem_restrictTo.mp m).1, b, c, fun z m => (mem_restrictTo.mp m).2⟩,
          fun z m => q z (mem_remove.mp m).1, b, c, ?_⟩⟩
      intro z m
      obtain ⟨a, no⟩ := mem_remove.mp m
      exact (((ops h).union_spec _ _ _).mp (yes z a)).resolve_left no
    · rintro ⟨_, ⟨b, _, ⟨_, rfl⟩, rfl⟩, q⟩
      obtain ⟨⟨p, f⟩, a, g⟩ := together_pair.mp q
      have both (x) (m : Mem x P) : Mem x (restrictTo P (V b)) ∨ Mem x (remove P (V b)) :=
        (em (Mem x (V b))).imp (fun u => mem_restrictTo.mpr ⟨m, u⟩)
          (fun u => mem_remove.mpr ⟨m, u⟩)
      refine ⟨fun z m => (both z m).elim (p z) (a z), ?_⟩
      obtain ⟨k, hk, l, r⟩ := common_bound v w f g
      exact ⟨k, hk, fun z m => ((ops h).union_spec _ _ _).mpr ((both z m).imp (l z) (r z))⟩

end OrdinalRecursion.Splitting
