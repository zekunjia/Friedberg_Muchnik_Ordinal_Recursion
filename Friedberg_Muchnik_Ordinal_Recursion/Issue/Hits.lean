module

public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Starts

namespace OrdinalRecursion.Issue.Engine

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses Greedy NativeRun

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ ≤ projectum β}
  {z t s H V B P R M d e q r x y : Obj β}
  (D : Engine h l hk E U)

def Hit (z t q y : Obj β) : Prop :=
  ∃ V, Value D.Next z t V ∧ RowAt (High.tripleTail V) q y

theorem hit_iff (v : Value D.Next z t V) : D.Hit z t q y ↔ RowAt (High.tripleTail V) q y := by
  constructor
  · rintro ⟨W, w, m⟩
    rwa [v.unique D.single w]
  · exact fun m => ⟨V, v, m⟩

theorem matching_at (g : Valid D.Next z t H) (v : Value D.Next z t V) :
    ∃ B, Matching h l (edges h l hk z t H (seen V) (High.field 1 V)) B (High.tripleTail V) := by
  obtain ⟨_, _, B, a, _, _, m⟩ := D.unpack v
  rw [g.unique D.single a]
  exact ⟨B, m⟩

theorem edge_spec (g : Valid D.Next z t H) (v : Value D.Next z t V) (m : D.Hit z t q y) :
    (Cut (projectum β) q ∧ Cut (projectum β) y) ∧
    Allowed h l hk z t H (seen V) (High.field 1 V) q y := by
  obtain ⟨_, ok⟩ := D.matching_at g v
  exact (row_edges h l hk _ _ _ _ _ _ _).mp (ok.subset h l ((D.hit_iff v).mp m))

theorem hit_info (m : D.Hit z t q y) :
    Cut (sigmaOneCof β) t ∧ Cut (projectum β) q ∧ Cut (projectum β) y := by
  have v := m.choose_spec.1
  exact ⟨D.time v, (D.edge_spec v.choose_spec.1 v m).1⟩

theorem hit_owner (v : Value D.Next z t V) (m : D.Hit z t q y) :
    ∃ d, D.Starts z t d ∧ High.field 3 d = fst z ∧ Rank d q ∧
      Pool h l hk (meet (High.field 4 d) (High.field 1 V)) (High.field 2 d) y := by
  have g := v.choose_spec.1
  obtain ⟨d, _, f, i, a, b⟩ := (D.edge_spec g v m).2.2
  exact ⟨d, (D.starts_iff g v).mpr f, i, a, b⟩

theorem hit_rank (m : D.Hit z t q y) :
    ∃ d, D.Starts z t d ∧ High.field 3 d = fst z ∧ Rank d q := by
  have v := m.choose_spec.1
  obtain ⟨d, a, i, g, _⟩ := D.hit_owner v m
  exact ⟨d, a, i, g⟩

theorem hit_in_pool (a : D.Starts z t d) (k : Rank d q) (v : Value D.Next z t V)
    (m : D.Hit z t q y) :
    Pool h l hk (meet (High.field 4 d) (High.field 1 V)) (High.field 2 d) y := by
  obtain ⟨e, b, _, g, p⟩ := D.hit_owner v m
  obtain rfl := D.family.same (D.starts_info a).2 (D.starts_info b).2 k g
  exact p

theorem hit_same_time (m : D.Hit z t q y) (n : D.Hit z s q x) : t = s := by
  obtain ⟨d, a, _, k⟩ := D.hit_rank m
  obtain ⟨e, b, _, g⟩ := D.hit_rank n
  obtain rfl := D.family.same (D.starts_info a).2 (D.starts_info b).2 k g
  exact D.starts_unique a b

theorem hit_independent (m : D.Hit z t q y) (n : D.Hit z t r x) (eq : q = r ∨ y = x) :
    q = r ∧ y = x := by
  have hp := l.proper h
  obtain ⟨_, iq, iy⟩ := D.hit_info m
  obtain ⟨_, ir, ix⟩ := D.hit_info n
  obtain ⟨a, _, rfl⟩ := (cut_iff h hp.le q).mp iq
  obtain ⟨b, _, rfl⟩ := (cut_iff h hp.le r).mp ir
  obtain ⟨j, _, rfl⟩ := (cut_iff h hp.le y).mp iy
  obtain ⟨k, _, rfl⟩ := (cut_iff h hp.le x).mp ix
  obtain ⟨_, v, _⟩ := D.values z t (D.hit_info m).1
  obtain ⟨_, ok⟩ := D.matching_at v.choose_spec.1 v
  have u := (D.hit_iff v).mp m
  have w := (D.hit_iff v).mp n
  unfold RowAt Mem at u w
  rw [Eval.pair_val] at u w
  rw [point_eq, point_eq] at eq ⊢
  exact ok.independent h l (edges_sub h l hk _ _ _ _ _) u w eq

theorem hit_function (m : D.Hit z t q y) (n : D.Hit z s q x) : y = x := by
  obtain rfl := D.hit_same_time m n
  exact (D.hit_independent m n (.inl rfl)).2

theorem decreases (m : D.Hit z t q y) (n : D.Hit z s r y) (lt : Mem s t) : Mem q r := by
  have v := m.choose_spec.1
  have g := v.choose_spec.1
  have no := (D.edge_spec g v m).2.1
  have hit := (D.hit_iff (D.at_read g lt)).mp n
  have hr := (D.hit_info n).2.1
  rcases OrderType.compare h hr (D.hit_info m).2.1 with a | a | a
  · exact (no ⟨s, lt, r, hr, .inl a, hit⟩).elim
  · exact (no ⟨s, lt, r, hr, .inr a, hit⟩).elim
  · exact a

theorem unfilled (g : Valid D.Next z t H) (v : Value D.Next z t V)
    (a : D.Starts z t d) (i : High.field 3 d = fst z) (k : Rank d q)
    (p : Pool h l hk (meet (High.field 4 d) (High.field 1 V)) (High.field 2 d) y)
    (none : ∀ x, ¬D.Hit z t q x) :
    ∃ s r, (Mem s t ∨ s = t) ∧ (Mem r q ∨ r = q) ∧ D.Hit z s r y := by
  by_cases block : Blocked t H q y
  · obtain ⟨s, lt, r, _, le, b⟩ := block
    exact ⟨s, r, .inl lt, le, _, D.at_read g lt, b⟩
  have hp := l.proper h
  have hy := within h l hk (D.domain v (mem_meet.mp p.2.1).2)
  obtain ⟨u, hu, rfl⟩ := (cut_iff h hp.le q).mp k.lt
  obtain ⟨j, hj, rfl⟩ := (cut_iff h hp.le y).mp hy
  have allowed := (row_edges h l hk z t H (seen V) (High.field 1 V) _ _).mpr
    ⟨⟨k.lt, hy⟩, block, d, D.new_seen a v, (D.starts_iff g v).mp a, i, k, p⟩
  unfold RowAt Mem at allowed
  rw [Eval.pair_val] at allowed
  obtain ⟨_, ok⟩ := D.matching_at g v
  have edgesOk := edges_sub h l hk z t H (seen V) (High.field 1 V)
  have no (b : Ordinal.{u}) (bad : OrdinalEntry (High.tripleTail V) u b) : False := by
    have hb := ((ok.edges h l edgesOk).bound bad).2
    apply none (point h (hb.trans hp))
    exact ⟨_, v, bad⟩
  obtain ⟨b, hb, edge⟩ := ok.unmatched h l edgesOk (y := j) allowed no
  exact ⟨t, point h ((hb.trans hu).trans hp), .inr rfl, .inl ((point_mem h _ _).mpr hb), _, v, edge⟩

end

end OrdinalRecursion.Issue.Engine
