module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Run
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Groups

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Grouping
variable {μ δ γ : Ordinal.{u}} {h : IsSuccLimit β} {R : ObjRel3 β}
  {A B : Obj β → Prop} {X : Bool → Obj β → Prop} {r : Records β}
  {b : Obj β → Obj β} {y : Bool → Obj β → Obj β} {u s t x : Obj β} {i : Bool}

theorem widen (le : δ ≤ γ) (x : Cut δ t) : Cut γ t :=
  Ordinal.toZFSet_subset_toZFSet_iff.mpr le x

theorem before (x : Cut δ t) (z : Cut β s) (m : ¬ Cut δ s) : Mem t s := by
  obtain ⟨i, a, e⟩ := mem_toZFSet_iff.mp x
  obtain ⟨j, _, f⟩ := mem_toZFSet_iff.mp z
  have l := le_of_not_gt fun g => m (mem_toZFSet_iff.mpr ⟨j, g, f⟩)
  unfold Mem
  rw [← e, ← f]
  exact toZFSet_mem_toZFSet_iff.mpr (a.trans_le l)

theorem Approx.subset (p : Approx A b) (st : Cut β s) (m : Mem x (b s)) : A x :=
  (p.cover x).mpr ⟨s, st, m⟩

theorem Approx.capture (h : IsSuccLimit β) (hc : Collection β) (p : Approx A b)
    (P : Obj β) (z : ∀ x, Mem x P → A x) :
    ∃ d < β, ∀ s, Cut β s → ¬ Cut d s → Included P (b s) := by
  let T := fun x s => Cut β s ∧ Mem x (b s)
  have n : Native2 Mem T := by
    have c := @Term.coord (Obj β) 2
    refine ((p.native.apply (c 1).lift .last).conj (.matrix (.mem (c 0).lift .last))).ex.congr ?_
    intro w
    exact ⟨fun ⟨_, ⟨a, e⟩, m⟩ => ⟨a, e.symm ▸ m⟩, fun ⟨a, m⟩ => ⟨_, ⟨a, rfl⟩, m⟩⟩
  obtain ⟨D, g⟩ := hc T n P (fun x m => (p.cover x).mp (z x m))
  obtain ⟨d, hd, e⟩ := internal_bound h D
  refine ⟨d, hd, fun s st no x m => ?_⟩
  obtain ⟨t, f, l, a⟩ := g x m
  obtain ⟨j, _, rfl⟩ := (cut_iff h le_rfl t).mp l
  exact p.mono _ _ st (before ((cut_point h _).mpr (e j f)) st no) x a

theorem Approx.stable (h : IsSuccLimit β) (hc : Collection β) (p : Approx A b)
    (reg : RegularSet A) (P : Obj β) :
    ∃ d < β, ∀ s, Cut β s → ¬ Cut d s → ∀ x, Mem x P → (A x ↔ Mem x (b s)) := by
  obtain ⟨T, e⟩ := reg P
  obtain ⟨d, hd, k⟩ := p.capture h hc T (fun x m => ((e x).mpr m).2)
  exact ⟨d, hd, fun s st no x m =>
    ⟨fun z => k s st no x ((e x).mp ⟨m, z⟩), p.subset st⟩⟩

def Occurs (r : Records β) (u s : Obj β) := ∃ i, At r i u s

def BoundedTimes (T : Obj β → Prop) := ∃ a < β, ∀ s, T s → Cut a s

def Prior (r : Records β) (i : Bool) (u s : Obj β) :=
  ∃ j v, Earlier j v i u ∧ At r j v s

variable (g : Run h μ R A B X r b y)
include g

theorem Run.at_native (i : Bool) : Native2 Mem (At r i) := by
  have c (j : Fin 2) := (@Term.coord (Obj β) 2 j).lift.lift.lift
  have e := (Term.last (v := coords (α := Obj β) 2)).lift.lift
  have n := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
  exact ((g.native i).apply (c 0) e (c 1) n .last).ex.ex.ex

theorem Run.occurs : Native2 Mem (Occurs r) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  exact (SigmaOne.disj (g.at_native false) (g.at_native true)).congr
    fun _ => by simp only [Occurs, Bool.exists_bool]

theorem Run.missed : Native2 Mem (fun v s => Cut β s ∧ ¬ Occurs r v s) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c := @Term.coord (Obj β) 2
  have d := ((g.occurs.apply .last (c 1).lift).conj (.matrix (.neg (.eq .last (c 0).lift)))).ex
  apply ((g.idle.apply (c 1)).disj d).congr
  intro w
  constructor
  · rintro (⟨a, e⟩ | ⟨v, ⟨i, k, N, V, m⟩, z⟩)
    · exact ⟨a, fun ⟨i, o⟩ => e i _ o⟩
    · refine ⟨(g.action _ _ _ _ _ _ m).1, ?_⟩
      rintro ⟨j, l, P, T, n⟩
      exact z (g.unique _ _ _ _ _ _ _ _ _ _ _ m n).2.1
  · rintro ⟨a, e⟩
    by_cases m : ∃ v, Occurs r v (w 1)
    · obtain ⟨v, z⟩ := m
      exact .inr ⟨v, z, fun eq => e ((show v = w 0 from eq) ▸ z)⟩
    · exact .inl ⟨a, fun i v z => m ⟨v, i, z⟩⟩

theorem Run.prefix (hc : Collection β) :
    ∃ T, Native3 Mem T ∧ (∀ u s, Cut β s → ∃ D, T u s D) ∧
      ∀ u s D, T u s D → ∀ t, Mem t D ↔ Mem t s ∧ Occurs r u t := by
  let T := fun u s D => Cut β s ∧ Included D s ∧ (∀ t, Mem t D → Occurs r u t) ∧
    ∀ t, Mem t s → Mem t D ∨ (Cut β t ∧ ¬ Occurs r u t)
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 3
    exact (SigmaOne.matrix (Bounded.cut h le_rfl (c 1))).conj
      ((SigmaOne.matrix (bounded_included (c 2).simple (c 1).simple)).conj
        ((bounded_forall h hc (c 2) (g.occurs.apply (c 0).lift .last)).conj
          (bounded_forall h hc (c 1) ((SigmaOne.matrix (.mem .last (c 2).lift)).disj
            (g.missed.apply (c 0).lift .last)))))
  · intro u s st
    have o : Native1 Mem (Occurs r u) := g.occurs.apply (.param u) (.coord 0)
    have no : Native1 Mem (fun t => Cut β t ∧ ¬ Occurs r u t) :=
      g.missed.apply (.param u) (.coord 0)
    obtain ⟨D, e⟩ := trace_of_complement h (P := s) (fun E m => hc E m s) o no
      (fun t m => by simp [st.of_mem m])
    exact ⟨D, st, fun x m => ((e x).mpr m).1, fun x m => ((e x).mpr m).2,
      fun x m => or_iff_not_imp_left.mpr fun bad =>
        ⟨st.of_mem m, fun v => bad ((e x).mp ⟨m, v⟩)⟩⟩
  · rintro u s D ⟨_, sub, pos, neg⟩ t
    exact ⟨fun m => ⟨sub t m, pos t m⟩, fun ⟨m, a⟩ =>
      (neg t m).resolve_right fun z => z.2 a⟩

theorem Run.initial (hc : Collection β) (le : μ ≤ β) (ub : UnionBound β μ)
    (m : Cut μ u) (ind : ∀ v, Mem v u → BoundedTimes (Occurs r v)) :
    BoundedTimes (Prior r false u) := by
  obtain ⟨δ, d, rfl⟩ := (cut_iff h le u).mp m
  obtain ⟨T, nt, t, z⟩ := g.prefix hc
  obtain ⟨a, ha, b⟩ := ub δ d (Occurs r) T nt (fun i _ => t i) (fun i _ s _ => z i s) ind
  refine ⟨a, ha, ?_⟩
  rintro s ⟨j, v, w | ⟨_, _, e⟩, f⟩
  · exact b v w s ⟨j, f⟩
  · cases e

end OrdinalRecursion.Splitting.Avoid
