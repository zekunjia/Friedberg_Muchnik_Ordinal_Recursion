module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.InitialGraph
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Families
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Cover
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Partition

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Eval High ExhaustionProof Tame

variable {E : Obj β → Obj β → Prop} {A : Obj β → Prop} {X : Bool → Obj β → Prop}
  (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)

def Excluding (E : Obj β → Obj β → Prop) (A : Obj β → Prop) (b x : Obj β) :=
  ∃ i P, Mem i b ∧ E i P ∧ negative A P ∧ Mem x P

theorem excluding_iff {b J K x : Obj β} (a : InitialGraph E b J)
    (d : InitialGraph (fun i P => E i P ∧ Cover.Hits A P) b K) :
    Mem x (flatten (remove J K)) ↔ Excluding E A b x := by
  constructor
  · intro m
    obtain ⟨u, v, z, y⟩ := mem_flatten.mp m
    let r := objOfMem (y := remove J K) z
    obtain ⟨n, no⟩ := mem_remove.mp (show Mem r (remove J K) from z)
    obtain ⟨i, c, P, e, eq⟩ := (a.2 _).mp n
    have p := ZFSet.pair_inj.mp (congrArg Subtype.val eq)
    refine ⟨i, P, c, e, fun t l f => no ((d.2 _).mpr ⟨i, c, P, ⟨e, t, l, f⟩, eq⟩), ?_⟩
    unfold Mem
    rw [← p.2]
    exact y
  · rintro ⟨i, P, c, e, n, m⟩
    refine mem_flatten.mpr ⟨i.val, P.val, ?_, m⟩
    change Mem (pair i P) (remove J K)
    refine mem_remove.mpr ⟨a.row.mpr ⟨c, e⟩, fun y => ?_⟩
    obtain ⟨t, l, f⟩ := (d.row.mp y).2.2
    exact n t l f

include h pc in
theorem excluding_family (e : ListsLevel (projectum β) E) (n : Native2 Mem E)
    (q : Native1 Mem A) :
    ∃ V, IncreasingFamily V ∧ ∀ b, Cut (projectum β) b → ∀ x, Mem x (V b) ↔ Excluding E A b x := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t : Native2 Mem (fun i P => E i P ∧ Cover.Hits A P) :=
    SigmaOne.conj n ((Cover.hits_native q).apply (.coord 1))
  obtain ⟨f, r⟩ := initial_graph h pc n e.single
  obtain ⟨g, s⟩ := initial_graph h pc t (fun i x y a b => e.single i x y a.1 b.1)
  have total (b) : ∃ Z, Cut (projectum β) b → ∀ x, Mem x Z ↔ Excluding E A b x := by
    by_cases c : Cut (projectum β) b
    · obtain ⟨J, a, _⟩ := r _ c
      obtain ⟨K, d, _⟩ := s _ c
      exact ⟨_, fun _ _ => excluding_iff a d⟩
    · exact ⟨b, fun l => (c l).elim⟩
  choose V eq using total
  have val (b J K) (a : InitialGraph E b J)
      (d : InitialGraph (fun i P => E i P ∧ Cover.Hits A P) b K) :
      V b = flatten (remove J K) :=
    obj_ext fun x => (eq b a.1 x).trans (excluding_iff a d).symm
  refine ⟨V, ⟨?_, ?_⟩, eq⟩
  · have i := @Term.coord (Obj β) 2
    have b := (i 0).lift.lift
    have J := (Term.last (v := coords (α := Obj β) 2)).lift
    have y := unary unionCode (simple_remove J.simple Term.last.simple)
    apply ((f.apply b J).conj ((g.apply b .last).conj
      (SigmaOne.matrix (y.eq (i 1).lift.lift.simple)).strict)).ex.ex.congr
    intro u
    constructor
    · rintro ⟨J, K, a, d, z⟩
      exact ⟨a.1, (val _ _ _ a d).trans z⟩
    · rintro ⟨c, z⟩
      obtain ⟨J, a, _⟩ := r _ c
      obtain ⟨K, d, _⟩ := s _ c
      exact ⟨J, K, a, d, (val _ _ _ a d).symm.trans z⟩
  · intro b c u l x m
    obtain ⟨i, P, d, rest⟩ := (eq b (u.of_mem l) _).mp m
    exact (eq c u _).mpr ⟨i, P, ((ZFSet.isOrdinal_toZFSet _).mem u).isTransitive.mem_trans
      d l, rest⟩

include h pc in
/-- When β∗ ≤ cf_Σ₁(β), every β-r.e. partition has separated increasing
families giving exactly the positive questions of its two pieces. -/
theorem Partition.families (p : Partition A X) :
    ∃ V : Bool → Obj β → Obj β, (∀ i, IncreasingFamily (V i)) ∧
      SeparatedOn A (V false) (V true) ∧ ∀ i, positive (X i) = RestrictedPositive A (V i) := by
  obtain ⟨E, n, e⟩ := names h
  choose V v f using fun i : Bool => excluding_family h pc e n (p.native (!i))
  have mono (i b x) (c : Cut (projectum β) b) (a : A x) (m : Mem x (V i b)) : X i x := by
    obtain ⟨_, P, _, _, y, r⟩ := (f i b c x).mp m
    exact not_not.mp fun no => y x r (p.other i a no)
  refine ⟨V, v, fun b x c a m l => p.disjoint x (mono false _ _ c a m)
    (mono true _ _ c a l), fun i => funext fun P => propext ?_⟩
  constructor
  · intro r
    obtain ⟨j, g⟩ := e.onto P
    obtain ⟨δ, d, rfl⟩ := (cut_iff h (projectum_le h) j).mp (e.domain _ _ g)
    have l := (projectum_limit h).succ_lt d
    let b := point h (l.trans_le (projectum_le h))
    have c : Cut (projectum β) b := (cut_point h _).mpr l
    exact ⟨fun x m => p.subset i (r x m), b, c, fun x m => (f i b c x).mpr
      ⟨_, P, (point_mem h _ _).mpr (lt_succ _), g, fun z y => p.excludes i (r z y), m⟩⟩
  · rintro ⟨a, b, c, d⟩ x m
    exact mono i b x c (a x m) (d x m)

end OrdinalRecursion.Splitting
