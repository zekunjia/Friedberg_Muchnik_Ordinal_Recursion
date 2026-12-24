module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Join
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Partition
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Diagonal

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval

universe u

variable {β : Ordinal.{u}} {A B C D : Obj β → Prop}

def TraceOf (C : Obj β → Prop) (P T : Obj β) : Prop :=
  ∀ x, Mem x T ↔ Mem x P ∧ C x

structure NativeTrace (C : Obj β → Prop) : Prop where
  native : Native2 Mem (TraceOf C)
  total : ∀ P, ∃ T, TraceOf C P T

theorem NativeTrace.signs (h : IsSuccLimit β) (c : NativeTrace C) :
    Native1 Mem C ∧ Native1 Mem (fun x => ¬ C x) := by
  have x := (@Term.coord (Obj β) 1 0).lift.lift
  have P := (Term.last (v := coords (α := Obj β) 1)).lift
  have table := (c.native.apply P .last).conj (.matrix (.mem x P))
  have hit := Bounded.mem (R := Mem) x Term.last
  constructor
  · apply (table.conj (.matrix hit)).ex.ex.congr
    intro w
    constructor
    · exact fun ⟨_, _, ⟨t, _⟩, m⟩ => ((t _).mp m).2
    · intro m
      obtain ⟨T, t⟩ := c.total ((ops h).singleton (w 0))
      have j := ((ops h).singleton_spec (w 0) (w 0)).mpr rfl
      exact ⟨_, _, ⟨t, j⟩, (t _).mpr ⟨j, m⟩⟩
  · apply (table.conj (.matrix hit.neg)).ex.ex.congr
    intro w
    constructor
    · exact fun ⟨_, _, ⟨t, j⟩, no⟩ m => no ((t _).mpr ⟨j, m⟩)
    · intro no
      obtain ⟨T, t⟩ := c.total ((ops h).singleton (w 0))
      have j := ((ops h).singleton_spec (w 0) (w 0)).mpr rfl
      exact ⟨_, _, ⟨t, j⟩, fun m => no ((t _).mp m).2⟩

theorem NativeTrace.restrict (c : NativeTrace C) :
    Strong Mem (fun x => A x ∧ C x) A := by
  refine ⟨fun P N U V => U = P ∧ TraceOf C P P ∧ TraceOf C N V, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 4
    exact (SigmaOne.matrix (.eq (t 2) (t 0))).conj
      ((c.native.apply (t 0) (t 0)).conj (c.native.apply (t 1) (t 3)))
  · intro P N
    constructor
    · rintro ⟨p, n⟩
      obtain ⟨V, t⟩ := c.total N
      have a : TraceOf C P P := fun x => ⟨fun m => ⟨m, (p x m).2⟩, And.left⟩
      exact ⟨P, V, ⟨rfl, a, t⟩, fun x m => (p x m).1, fun x m y =>
        n x ((t x).mp m).1 ⟨y, ((t x).mp m).2⟩⟩
    · rintro ⟨_, V, ⟨rfl, a, t⟩, p, n⟩
      exact ⟨fun x m => ⟨p x m, ((a x).mp m).2⟩,
        fun x m y => n x ((t x).mpr ⟨m, y.2⟩) y.1⟩

theorem NativeTrace.separate (h : IsSuccLimit β) (c : NativeTrace C)
    (left : ∀ x, A x → C x) (right : ∀ x, B x → ¬ C x) :
    Strong Mem (fun x => A x ∨ B x) (join h A B) := by
  refine (le_join_iff h).mpr ⟨fun P N U V W Z =>
    TraceOf C P U ∧ TraceOf C N V ∧ W = remove P U ∧ Z = remove N V, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 6
    have eq (i j k : Fin 6) := (t i).simple.eq (simple_remove (t j).simple (t k).simple)
    exact (c.native.apply (t 0) (t 2)).conj ((c.native.apply (t 1) (t 3)).conj
      (.matrix ((eq 4 0 2).conj (eq 5 1 3))))
  · intro P N
    constructor
    · rintro ⟨p, n⟩
      obtain ⟨U, u⟩ := c.total P
      obtain ⟨V, v⟩ := c.total N
      refine ⟨U, V, _, _, ⟨u, v, rfl, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x m
        obtain ⟨a, b⟩ := (u x).mp m
        exact (p x a).resolve_right fun e => right x e b
      · exact fun x m y => n x ((v x).mp m).1 (.inl y)
      · intro x m
        obtain ⟨a, b⟩ := mem_remove.mp m
        exact (p x a).resolve_left fun e => b ((u x).mpr ⟨a, left x e⟩)
      · exact fun x m y => n x (mem_remove.mp m).1 (.inr y)
    · rintro ⟨U, V, _, _, ⟨u, v, rfl, rfl⟩, ⟨p, n⟩, q, r⟩
      constructor
      · intro x m
        by_cases a : Mem x U
        · exact .inl (p x a)
        · exact .inr (q x (mem_remove.mpr ⟨m, a⟩))
      · rintro x m (a | b)
        · exact n x ((v x).mpr ⟨m, left x a⟩) a
        · exact r x (mem_remove.mpr ⟨m, fun e => right x b ((v x).mp e).2⟩) b

theorem NativeTrace.adjoin (h : IsSuccLimit β) (c : NativeTrace C)
    (e : SameDegree (fun x => A x ∧ C x) D) (r : Strong Mem B D)
    (outside : ∀ x, B x → ¬ C x) :
    SameDegree (fun x => (A x ∧ C x) ∨ B x) D := by
  refine ⟨(c.separate h (fun _ m => m.2) outside).trans ((join_le_iff h).mpr ⟨e.1, r⟩),
    e.2.trans ?_⟩
  have eq : (fun x => ((A x ∧ C x) ∨ B x) ∧ C x) = (fun x => A x ∧ C x) := by
    funext x
    exact propext ⟨fun m => m.1.resolve_right (fun b => outside x b m.2),
      fun m => ⟨.inl m, m.2⟩⟩
  exact eq ▸ c.restrict (A := fun x => (A x ∧ C x) ∨ B x)

variable {O Y : Bool → Obj β → Prop} (h : IsSuccLimit β)

include h in
theorem reserved_columns (a : Native1 Mem A) (tr : ∀ i, NativeTrace (O i))
    (dis : ∀ x, O false x → ¬ O true x) (bound : ∀ i, Strong Mem D (Y i))
    (e : ∀ i, SameDegree (fun x => A x ∧ O i x) (Y i))
    (rem : ∃ R, Partition (fun x => A x ∧ ¬ O false x ∧ ¬ O true x) R ∧
      ∀ i, Strong Mem (R i) D) :
    ∃ X, Partition A X ∧ ∀ i, SameDegree (X i) (Y i) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨R, p, r⟩ := rem
  let X := fun i x => (A x ∧ O i x) ∨ R i x
  refine ⟨X, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact SigmaOne.disj (SigmaOne.conj a ((tr i).signs h).1) (p.native i)
  · intro x
    constructor
    · intro m
      by_cases l : O false x
      · exact .inl (.inl ⟨m, l⟩)
      by_cases t : O true x
      · exact .inr (.inl ⟨m, t⟩)
      exact ((p.cover x).mp ⟨m, l, t⟩).imp Or.inr Or.inr
    · exact fun m => m.elim (fun u => u.elim And.left fun v => (p.subset false v).1)
        (fun u => u.elim And.left fun v => (p.subset true v).1)
  · rintro x (⟨_, l⟩ | l) (⟨_, t⟩ | t)
    · exact dis x l t
    · exact (p.subset true t).2.1 l
    · exact (p.subset false l).2.2 t
    · exact p.disjoint x l t
  · intro i
    apply (tr i).adjoin h (e i) ((r i).trans (bound i))
    intro x m
    have off := (p.subset i m).2
    cases i
    · exact off.1
    · exact off.2

def column (k t z : Obj β) : Prop := ∃ x, z = pair k (pair t x)

theorem column_trace (k t : Obj β) : NativeTrace (column k t) := by
  let F := fun P => tagSupport k (tagSupport t (slice t (slice k P)))
  have trace (P : Obj β) : TraceOf (column k t) P (F P) := by
    intro z
    constructor
    · intro m
      obtain ⟨y, a, rfl⟩ := mem_tagSupport.mp m
      obtain ⟨x, b, rfl⟩ := mem_tagSupport.mp a
      exact ⟨mem_slice.mp (mem_slice.mp b), x, rfl⟩
    · rintro ⟨m, x, rfl⟩
      exact mem_tagSupport.mpr ⟨_, mem_tagSupport.mpr ⟨x, mem_slice.mpr (mem_slice.mpr m),
        rfl⟩, rfl⟩
  refine ⟨?_, fun P => ⟨_, trace P⟩⟩
  have p := (@Term.coord (Obj β) 2 0).simple
  have v := simple_tagSupport k (simple_tagSupport t (simple_slice t (simple_slice k p)))
  refine (SigmaOne.matrix ((@Term.coord (Obj β) 2 1).simple.eq v)).congr fun w => ?_
  exact ⟨fun eq => eq.symm ▸ trace (w 0),
    fun s => obj_ext fun x => (s x).trans (trace _ x).symm⟩

include h in
theorem column_equiv (k t : Obj β) (code : ∀ x, B x ↔ A (pair k (pair t x))) :
    SameDegree (fun x => A x ∧ column k t x) B := by
  let F := fun P => slice t (slice k P)
  have eq (P : Obj β) (x : Obj β) : Mem x (F P) ↔ Mem (pair k (pair t x)) P :=
    mem_slice.trans mem_slice
  refine ⟨⟨fun P N U V => TraceOf (column k t) P P ∧ U = F P ∧ V = F N, ?_, ?_⟩, ?_⟩
  · have z := @Term.coord (Obj β) 4
    have e (i j : Fin 4) := (z i).simple.eq (simple_slice t (simple_slice k (z j).simple))
    exact ((column_trace k t).native.apply (z 0) (z 0)).conj (.matrix ((e 2 0).conj (e 3 1)))
  · intro P N
    constructor
    · rintro ⟨p, n⟩
      refine ⟨_, _, ⟨fun x => ⟨fun m => ⟨m, (p x m).2⟩, And.left⟩, rfl, rfl⟩, ?_, ?_⟩
      · exact fun x m => (code _).mpr (p _ ((eq P _).mp m)).1
      · exact fun x m b => n _ ((eq N _).mp m) ⟨(code _).mp b, x, rfl⟩
    · rintro ⟨_, _, ⟨tr, rfl, rfl⟩, p, n⟩
      constructor
      · intro z m
        obtain ⟨x, rfl⟩ := ((tr z).mp m).2
        exact ⟨(code x).mp (p _ ((eq P _).mpr m)), x, rfl⟩
      · rintro z m ⟨a, x, rfl⟩
        exact n x ((eq N _).mpr m) ((code x).mpr a)
  · let Q := fun z => A z ∧ column k t z
    have first : Strong Mem B (fun y => Q (pair k y)) :=
      strong_of_tag h t fun x => (code x).trans
        ⟨fun a => ⟨a, x, rfl⟩, And.left⟩
    exact first.trans (strong_of_tag h k fun _ => Iff.rfl)

theorem diagonal_columns (y : ∀ i, Native1 Mem (Y i)) :
    ∃ O : Bool → Obj β → Prop, (∀ i, NativeTrace (O i)) ∧ (∀ x, O false x → ¬ O true x) ∧
      ∀ i, SameDegree (fun x => diagonal h x ∧ O i x) (Y i) := by
  obtain ⟨k, e⟩ := diagonal_tag h (join_native h (y false) (y true))
  refine ⟨fun i => column k (boolObj h i), fun _ => column_trace k _, ?_, ?_⟩
  · rintro x ⟨u, rfl⟩ ⟨v, eq⟩
    exact zero_ne_one h (pair_eq.mp (pair_eq.mp eq).2).1
  · intro i
    apply column_equiv h
    intro x
    rw [← e]
    cases i
    · exact (join_zero h x).symm
    · exact (join_one h x).symm

end OrdinalRecursion.Splitting
