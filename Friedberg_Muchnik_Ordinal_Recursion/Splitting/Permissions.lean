module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Partition
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable {A : Obj β → Prop} {O X : Bool → Obj β → Prop} {W P N : Obj β} {i : Bool}

def Permitted (O X : Bool → Obj β → Prop) :=
  ∀ i x, X i x → O i x

def Possible (A : Obj β → Prop) (O : Bool → Obj β → Prop) (i : Bool) (P N : Obj β) :=
  (∀ x, Mem x P → ¬ Mem x N) ∧ (∀ x, Mem x P → A x ∧ O i x) ∧
    ∀ x, Mem x N → A x → O (!i) x

def Forced (A : Obj β → Prop) (O : Bool → Obj β → Prop) (i : Bool) (P N : Obj β) :=
  (∀ x, Mem x P → A x ∧ ¬ O (!i) x) ∧ ∀ x, Mem x N → A x → ¬ O i x

def Covers (A : Obj β → Prop) (O : Bool → Obj β → Prop) (W P S : Obj β) :=
  (∀ x, Mem x P → A x → O false x → O true x → Mem x S) ∧
  (∀ x, Mem x S → A x ∧ Mem x P) ∧ ShortSupport (remove S W)

def SideTest (A : Obj β → Prop) (O : Bool → Obj β → Prop) (W : Obj β) (i : Bool)
    (P N S T : Obj β) :=
  Possible A O i P N ∧ Covers A O W P S ∧ Covers A O W N T

structure Permissions (A : Obj β → Prop) (O : Bool → Obj β → Prop) (W : Obj β) : Prop where
  native : ∀ i, Native1 Mem (O i)
  cover : ∀ x, A x → O false x ∨ O true x
  both : ∀ i x, Mem x W → O i x
  supports : ∀ i P N, Possible A O i P N → ∃ S T, Covers A O W P S ∧ Covers A O W N T

theorem Partition.possible (p : Partition A X) (o : Permitted O X)
    (a : H Mem (X i) P N) : Possible A O i P N :=
  ⟨fun x m n => a.2 x n (a.1 x m), fun x m =>
    ⟨p.subset i (a.1 x m), o i x (a.1 x m)⟩, fun x m ax => o (!i) x (p.other i ax (a.2 x m))⟩

theorem Partition.forced (p : Partition A X) (o : Permitted O X)
    (f : Forced A O i P N) : H Mem (X i) P N := by
  constructor
  · intro x m
    obtain ⟨a, n⟩ := f.1 x m
    exact Classical.byContradiction fun e => n (o (!i) x (p.other i a e))
  · intro x m a
    exact f.2 x m (p.subset i a) (o i x a)

theorem Permissions.assign (h : IsSuccLimit β) (a : Native1 Mem A) (p : Permissions A O W)
    (D : Obj β) : ∃ X, Partition A X ∧ Permitted O X ∧
      ∀ x, Mem x W → (X true x ↔ A x ∧ Mem x D) := by
  let _ : Nonempty (Obj β) := ⟨W⟩
  let R := fun x y => A x ∧ ((y = zeroObj h ∧ O false x ∧ (Mem x W → ¬ Mem x D)) ∨
    (y = oneObj h ∧ O true x ∧ (Mem x W → Mem x D)))
  have n : Native2 Mem R := by
    have x := @Term.coord (Obj β) 2 0
    have y := @Term.coord (Obj β) 2 1
    have w := Bounded.mem (R := Mem) x (.param W)
    have d := Bounded.mem (R := Mem) x (.param D)
    exact (a.apply x).conj (((SigmaOne.matrix (.eq y (.param (zeroObj h)))).conj
      (((p.native false).apply x).conj (.matrix (w.implies d.neg)))).disj
      ((SigmaOne.matrix (.eq y (.param (oneObj h)))).conj
        (((p.native true).apply x).conj (.matrix (w.implies d)))))
  obtain ⟨F, nf, sub, fn, dom⟩ := n.uniformize h
  have exists_row (x) (m : A x) : ∃ y, F x y := by
    apply dom x
    by_cases w : Mem x W
    · by_cases d : Mem x D
      · exact ⟨oneObj h, m, .inr ⟨rfl, p.both true x w, fun _ => d⟩⟩
      · exact ⟨zeroObj h, m, .inl ⟨rfl, p.both false x w, fun _ => d⟩⟩
    · rcases p.cover x m with l | r
      · exact ⟨zeroObj h, m, .inl ⟨rfl, l, fun z => (w z).elim⟩⟩
      · exact ⟨oneObj h, m, .inr ⟨rfl, r, fun z => (w z).elim⟩⟩
  have left (x) (f : F x (zeroObj h)) := ((sub x _ f).2.resolve_right
    (fun z => zero_ne_one h z.1)).2
  have right (x) (f : F x (oneObj h)) := ((sub x _ f).2.resolve_left
    (fun z => zero_ne_one h z.1.symm)).2
  have cover (x) : A x ↔ F x (zeroObj h) ∨ F x (oneObj h) := by
    constructor
    · intro m
      obtain ⟨y, f⟩ := exists_row x m
      rcases (sub x y f).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inl f
      · exact .inr f
    · exact fun t => t.elim (fun f => (sub _ _ f).1) (fun f => (sub _ _ f).1)
  refine ⟨fun i x => F x (boolObj h i), ⟨fun i => nf.apply (.coord 0) (.param _), cover,
    fun x u v => zero_ne_one h (fn x _ _ u v)⟩, ?_, ?_⟩
  · intro i x f
    cases i
    · exact (left x f).1
    · exact (right x f).1
  · intro x w
    exact ⟨fun f => ⟨(sub x _ f).1, (right x f).2 w⟩,
      fun ⟨m, d⟩ => ((cover x).mp m).resolve_left fun f => (left x f).2 w d⟩

end OrdinalRecursion.Splitting
