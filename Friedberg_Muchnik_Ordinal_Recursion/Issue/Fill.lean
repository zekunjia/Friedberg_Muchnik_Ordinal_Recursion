module

public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Hits

namespace OrdinalRecursion.Issue.Engine

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses Greedy NativeRun

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ ≤ projectum β}
  {z t s H V B P R M d e q r x y : Obj β}
  (D : Engine h l hk E U)

theorem hit_native : Native4 Mem D.Hit := by
  have c := @Term.coord (Obj β) 4
  have v := Term.last (v := coords (α := Obj β) 4)
  have atEdge := ((c 2).lift.simple_pair (c 3).lift).mem (simple_snd (simple_snd v.simple))
  exact ((D.value_native.apply (c 0).lift (c 1).lift v).conj (.matrix atEdge)).ex

theorem through (z : Obj β) : Native2 Mem (fun q y => ∃ t, D.Hit z t q y) := by
  have c := @Term.coord (Obj β) 2
  exact (D.hit_native.apply (.param z) .last (c 0).lift (c 1).lift).ex

theorem fills (a : D.Starts z t d) (v : Value D.Next z t V)
    (i : High.field 3 d = fst z) (k : Rank d q)
    (e : Eligible h l (κ := κ) (meet (High.field 4 d) (High.field 1 V)) (High.field 2 d)) :
    ∃ y, D.Hit z t q y := by
  by_contra! none
  have hd := (D.starts_info a).2
  obtain ⟨χ, hχ, card, lim, eq⟩ := D.family.cardinal d hd
  have lt := D.family.positions d hd q k
  rw [eq] at lt e
  have hp := l.proper h
  obtain ⟨b, hb, rfl⟩ := (cut_iff h card.1.le q).mp lt
  have small := lim.succ_lt hb
  let δ := succ b
  obtain ⟨S, J, pool, inj⟩ := pool_injection h l hk hχ
    (fun y m => D.family.valid d hd y (mem_meet.mp m).1) e
  let T := fun r x => Cut δ r ∧ Cut χ x ∧ ∃ y, Mem y S ∧ RowAt J x y ∧ ∃ s, D.Hit z s r y
  have nt : Native2 Mem T := by
    have c := @Term.coord (Obj β) 2
    have r := (Bounded.mem (Term.last (v := coords (α := Obj β) 2)) (.param S)).conj
      (.rowAt (.param J) (c 1).lift .last)
    have w := ((SigmaOne.matrix r).conj ((D.through z).apply (c 0).lift .last)).ex
    exact (SigmaOne.matrix (Bounded.cut h (small.trans card.1).le (c 0))).conj
      ((SigmaOne.matrix (Bounded.cut h card.1.le (c 1))).conj (w.congr (by
        intro x
        exact exists_congr fun _ => and_assoc)))
  have listing : NativeTarget β χ δ := by
    apply NativeTarget.of_listing h (uniformization h) card.1.le (small.trans card.1).le nt
      (fun _ _ r => r.1)
    · rintro r u w ⟨_, hu, y, hy, uy, _, m⟩ ⟨_, hw, x, hx, wx, _, n⟩
      exact (inj.2 u hu w hw y hy x hx uy wx).mpr (D.hit_function m n)
    · intro x hx
      obtain ⟨y, hy, xy⟩ := inj.1 x hx
      have p := (pool _).mp hy
      rw [← eq] at p
      obtain ⟨s, r, _, le, m⟩ := D.unfilled v.choose_spec.1 v a i k p none
      refine ⟨r, ?_, hx, y, hy, xy, s, m⟩
      rcases le with u | rfl
      · exact toZFSet_subset_toZFSet_iff.mpr (lt_succ b).le u
      · exact (cut_point h _).mpr (lt_succ b)
  exact card.2 δ small (listing.internal_of_trace h (l.ordinal_trace h) hχ (small.trans hχ))

def Assigned (z t d u y : Obj β) : Prop :=
  D.Starts z t d ∧ High.field 3 d = fst z ∧ Mem u (High.field 1 d) ∧
    ∃ q, Reads (projectum β) q (High.field 0 d) u ∧ D.Hit z t q y

theorem assigned_native : Native5 Mem D.Assigned := by
  have c := @Term.coord (Obj β) 5
  have z := c 0
  have t := c 1
  have d := c 2
  have u := c 3
  have y := c 4
  have b := (simple_field 3 d.simple).eq (simple_fst z.simple)
  have pos := (simple_field 1 d.simple).mem_term u
  have read := High.simple_matrix (p := Reads (projectum β))
    (bounded_reads h (l.proper h) (.coord 0) (.coord 1) (.coord 2))
    Term.last.simple (simple_field 0 d.lift.simple) u.lift.simple
  exact (D.starts_native.apply z t d).conj ((SigmaOne.matrix b).conj ((SigmaOne.matrix pos).conj
    ((SigmaOne.matrix read).conj (D.hit_native.apply z.lift t.lift .last y.lift)).ex))

theorem assigned_iff {u : Obj β} (a : D.Starts z t d) (v : Value D.Next z t V)
    (i : High.field 3 d = fst z) (m : Mem u (High.field 1 d)) :
    (∃ y, D.Assigned z t d u y) ↔
      Eligible h l (κ := κ) (meet (High.field 4 d) (High.field 1 V)) (High.field 2 d) := by
  constructor
  · rintro ⟨_, _, _, _, _, k, b⟩
    exact (D.hit_in_pool a ⟨u, m, k⟩ v b).1
  · intro eligible
    obtain ⟨q, k⟩ := D.family.position (D.starts_info a).2 u m
    obtain ⟨y, b⟩ := D.fills a v i ⟨u, m, k⟩ eligible
    exact ⟨y, a, i, m, q, k, b⟩

theorem assigned_pool {u : Obj β} (v : Value D.Next z t V) (p : D.Assigned z t d u y) :
    Pool h l hk (meet (High.field 4 d) (High.field 1 V)) (High.field 2 d) y := by
  obtain ⟨a, _, m, _, k, b⟩ := p
  exact D.hit_in_pool a ⟨u, m, k⟩ v b

theorem assigned_inj {u w : Obj β} (a : D.Assigned z t d u y) (b : D.Assigned z t d w x) :
    u = w ↔ y = x := by
  obtain ⟨_, _, _, q, k, m⟩ := a
  obtain ⟨_, _, _, r, j, n⟩ := b
  constructor
  · rintro rfl
    obtain rfl := k.unique j
    exact D.hit_function m n
  · rintro rfl
    obtain rfl := (D.hit_independent m n (.inr rfl)).1
    exact (k.determines j).2

theorem disjoint {u w : Obj β} (a : D.Assigned z t d u y) (b : D.Assigned z t e w y) :
    d = e := by
  obtain ⟨a, _, p, q, k, m⟩ := a
  obtain ⟨b, _, s, r, j, n⟩ := b
  obtain rfl := (D.hit_independent m n (.inr rfl)).1
  exact D.family.same (D.starts_info a).2 (D.starts_info b).2 ⟨u, p, k⟩ ⟨w, s, j⟩

end

end OrdinalRecursion.Issue.Engine
