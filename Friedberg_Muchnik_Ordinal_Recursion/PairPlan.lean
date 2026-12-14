module

public import Friedberg_Muchnik_Ordinal_Recursion.PairMatching
public import Friedberg_Muchnik_Ordinal_Recursion.AllocationMatching

namespace OrdinalRecursion.Allocation.Plan

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u v w x
variable {β χ : Ordinal.{u}} {T : Type v} {Q : Type w} {P : Type x}
  [LinearOrder T] [LinearOrder P] [WellFoundedLT P] [WellFoundedLT T]
  (a : Plan (Obj β) T Q P) (rank : P → Ordinal.{u}) (key : Obj β → Ordinal.{u})

def Encodes (E : P → Obj β → Prop) (A : Bool → Obj β) : Prop :=
  (∀ i, Greedy.Edges (A i)) ∧
  ∀ i q z, Greedy.edge (A i) q z ↔
    ∃ p y, a.hand p = i ∧ rank p = q ∧ key y = z ∧ E p y

theorem internal_selection (h : IsSuccLimit β) (l : CofBelow β)
    (hs : a.selector = Selector.byRank key) (hk : Set.InjOn key {y | a.D y})
    (hr : StrictMono rank) (t : T) {A : Bool → Obj β}
    (e : a.Encodes rank key (a.edge t) A) :
    ∃ H M : Bool → Obj β, (∀ i, Greedy.Matching h l (A i) (H i) (M i)) ∧
      a.Encodes rank key (a.selected t) M := by
  choose H M v using fun i => Greedy.matching h l (A i)
  let N := fun p y => a.edge t p y ∧ Greedy.edge (M (a.hand p)) (rank p) (key y)
  let π := fun p z => Pairing.code (rank p) z
  have equation : a.Greedy t (fun p y => π p (key y)) N := by
    intro p y
    have step := (v (a.hand p)).select h l (e.1 _) (rank p) (key y)
    constructor
    · rintro ⟨ep, mp⟩
      refine ⟨ep, ?_⟩
      rintro r z lt (rfl | ⟨rfl, side⟩) ⟨_, mr⟩
      · exact (step.mp mp).2 _ _ lt (Or.inl rfl) mr
      · rw [side] at mr
        exact (step.mp mp).2 _ _ lt (Or.inr rfl) mr
    · rintro ⟨ep, no⟩
      refine ⟨ep, step.mpr ⟨(e.2 _ _ _).mpr ⟨p, y, rfl, rfl, rfl, ep⟩, ?_⟩⟩
      intro q k lt conflict mq
      have eq : Greedy.edge (A (a.hand p)) q k := (v _).subset h l mq
      obtain ⟨r, z, side, rfl, rfl, er⟩ := (e.2 _ _ _).mp eq
      have c : a.conflict p y r z := by
        rcases conflict with pos | addr
        · exact Or.inl (hr.injective pos).symm
        · exact Or.inr ⟨hk (a.edge_mem er) (a.edge_mem ep) addr.symm, side⟩
      exact no r z lt c ⟨er, by rwa [side]⟩
  have matchEq := a.greedy_eq_selected hs hk π
    (fun z => (code_strictMono_left z).comp hr) (fun p => code_strictMono_right (rank p)) equation
  refine ⟨H, M, v, fun i => (v i).edges h l (e.1 i), ?_⟩
  rw [← matchEq]
  intro i q z
  constructor
  · intro mq
    have eq : Greedy.edge (A i) q z := (v i).subset h l mq
    obtain ⟨p, y, side, rfl, rfl, ep⟩ := (e.2 _ _ _).mp eq
    exact ⟨p, y, side, rfl, rfl, ep, by rwa [side]⟩
  · rintro ⟨p, y, rfl, rfl, rfl, _, mp⟩
    exact mp

def through (t : T) (s : Bool) (k y : Obj β) : Prop :=
  ∃ r, (rank r).toZFSet = k.val ∧ a.time r ≤ t ∧ a.hand r = s ∧ a.assignment r = some y

theorem through_unique (hr : Function.Injective rank) {t : T} {s : Bool} {k y z : Obj β}
    (hy : a.through rank t s k y) (hz : a.through rank t s k z) : y = z := by
  obtain ⟨r, er, _, _, yr⟩ := hy
  obtain ⟨p, ep, _, _, zp⟩ := hz
  have rp := hr (toZFSet_injective (er.trans ep.symm))
  subst p
  exact Option.some.inj (yr.symm.trans zp)

theorem cover_through {p : P} (hn : ¬ ∃ y, a.assignment p = some y)
    {y : Obj β} (hy : a.pool (a.request p) y) :
    ∃ r ≤ p, a.time r ≤ a.time p ∧ a.hand r = a.hand p ∧ a.assignment r = some y := by
  by_contra no
  apply hn
  unfold assignment
  rw [a.assign_eq]
  apply a.selector.some_of_exists
  refine ⟨y, ⟨rfl, hy, fun r ht hs le e => no ⟨r, le, ht.le, hs, e⟩⟩, ?_⟩
  intro r lt hs e
  have ht : a.time r = a.time p := by
    rw [a.assign_eq] at e
    exact (a.selector.spec e).1.1
  apply no
  refine ⟨r, lt.le, ht.le, hs, ?_⟩
  change (a.run (a.time r)).assign r = some y
  rwa [ht]

theorem matched_internal (h : IsSuccLimit β) (l : CofBelow β) (hr : StrictMono rank)
    {p : P} (hc : MCardinal β χ) (hp : χ < projectum β) (small : succ (rank p) < χ)
    {S J : Obj β} (sectionIn : ∀ y, Mem y S → a.pool (a.request p) y)
    (inj : InjectionTable (point h hc.1) S J)
    (history : Native2 Mem (a.through rank (a.time p) (a.hand p))) :
    ∃ y, a.assignment p = some y := by
  by_contra hn
  let δ := succ (rank p)
  let E := fun k i => Cut δ k ∧ Cut χ i ∧ ∃ y, Mem y S ∧ RowAt J i y ∧
    a.through rank (a.time p) (a.hand p) k y
  have ne : Native2 Mem E := by
    have t := @Term.coord (Obj β) 2
    have r := (Bounded.mem (Term.last (v := coords (α := Obj β) 2)) (.param S)).conj
      (.rowAt (.param J) (t 1).lift .last)
    have w := ((SigmaOne.matrix r).conj (history.apply (t 0).lift .last)).ex
    exact (SigmaOne.matrix (Bounded.cut h (small.trans hc.1).le (t 0))).conj
      ((SigmaOne.matrix (Bounded.cut h hc.1.le (t 1))).conj (w.congr (by
        intro x
        exact exists_congr fun _ => and_assoc)))
  have short : NativeTarget β χ δ := by
    apply NativeTarget.of_listing h (uniformization h) hc.1.le (small.trans hc.1).le ne
      (fun _ _ e => e.1)
    · rintro k i j ⟨_, hi, y, hy, ey, ty⟩ ⟨_, hj, z, hz, ez, tz⟩
      exact (inj.2 i hi j hj y hy z hz ey ez).mpr (a.through_unique rank hr.injective ty tz)
    · intro i hi
      obtain ⟨y, hy, ey⟩ := inj.1 i hi
      obtain ⟨r, le, ht, hs, e⟩ := a.cover_through hn (sectionIn _ hy)
      have lt : rank r < δ := lt_succ_iff.mpr (hr.monotone le)
      exact ⟨point h (lt.trans (small.trans hc.1)), (cut_point h _).mpr lt, hi,
        y, hy, ey, r, rfl, ht, hs, e⟩
  exact hc.2 δ small (short.internal_of_trace h (l.ordinal_trace h) hp (small.trans hp))

end

end OrdinalRecursion.Allocation.Plan
