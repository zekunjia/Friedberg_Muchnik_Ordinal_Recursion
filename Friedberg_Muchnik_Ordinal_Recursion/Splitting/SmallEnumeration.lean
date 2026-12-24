module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SmallRecursion
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HighDisplaySize
public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Cardinal

@[expose] public section

namespace OrdinalRecursion.Splitting.SmallOrder

open Ordinal Order ZFSet Decision HighDisplay

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {P R D G x y z i j : Obj β}

def RankRule (h : IsSuccLimit β) (_ G y : Obj β) := y = ran h G

theorem rank_rule (h : IsSuccLimit β) : Matrix3 (RankRule h) :=
  (@Term.coord (Obj β) 3 2).simple.eq (simple_ran h (Term.coord 1).simple)

theorem defined_rank (h : IsSuccLimit β) (P R : Obj β) : Defined h P R (RankRule h) :=
  fun _ _ _ _ => ⟨_, rfl, fun _ e => e⟩

variable (g : History h P R (RankRule h) P G)
include g

theorem rank_mem (r : RowAt G x i) : Mem j i ↔ ∃ y, Earlier P R y x ∧ RowAt G y j := by
  have e : i = ran h (cut (prior h P R x) G) := g.row r
  rw [e, mem_ran]
  refine exists_congr fun y => ?_
  rw [cut_row, mem_prior, Earlier, and_iff_right (g.shape.domain r)]

theorem ordinal (o : Ordered P R) : (ran h G).val.IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · intro y my z mz
    have e : Mem (objOfMem (y := ran h G) my) (ran h G) := my
    obtain ⟨a, r⟩ := (mem_ran h).mp e
    obtain ⟨b, _, q⟩ := (rank_mem g r (j := objOfMem (y := objOfMem (y := ran h G) my) mz)).mp mz
    exact (mem_ran h).mpr ⟨_, q⟩
  · intro y my z mz w mw
    let a := objOfMem (y := ran h G) my
    let b := objOfMem (y := a) mz
    let c := objOfMem (y := b) mw
    obtain ⟨i, r⟩ := (mem_ran h (A := G) (x := a)).mp my
    obtain ⟨j, u, s⟩ := (rank_mem g r (j := b)).mp mz
    obtain ⟨k, v, t⟩ := (rank_mem g s (j := c)).mp mw
    exact (rank_mem g r (j := c)).mpr ⟨k, o.trans k j i v u, t⟩

theorem faithful (o : Ordered P R) (a : RowAt G x i) (b : RowAt G y j) :
    i = j ↔ x = y := by
  constructor
  · rintro rfl
    rcases o.total x y (g.shape.domain a) (g.shape.domain b) with t|t|t
    · exact (mem_irrefl _ ((rank_mem g b).mpr ⟨x, t, a⟩)).elim
    · exact t
    · exact (mem_irrefl _ ((rank_mem g a).mpr ⟨y, t, b⟩)).elim
  · rintro rfl
    exact g.shape.unique a b

def Enumeration (D P R F : Obj β) :=
  RelationOn D P F ∧ InjectionTable D P F ∧ Onto D P F ∧
    ∀ i j x y, RowAt F i x → RowAt F j y → (Mem i j ↔ RowAt R x y)

theorem reverse (o : Ordered P R) : ∃ F, Enumeration (ran h G) P R F := by
  let F := cut (ran h G) (OrderType.reverse G)
  have e (i x) : RowAt F i x ↔ RowAt G x i := by
    unfold F
    rw [cut_row, OrderType.reverse_row]
    exact and_iff_right_of_imp fun r => (mem_ran h).mpr ⟨_, r⟩
  have t (i) (m : Mem i (ran h G)) : ∃ x, Mem x P ∧ RowAt F i x := by
    obtain ⟨x, r⟩ := (mem_ran h).mp m
    exact ⟨x, g.shape.domain r, (e i x).mpr r⟩
  refine ⟨F, ?_, ⟨t, fun i _ j _ x _ y _ a b =>
    faithful g o ((e i x).mp a) ((e j y).mp b)⟩, ⟨t, ?_, ?_⟩, ?_⟩
  · intro z u
    obtain ⟨i, mi, x, r, rfl⟩ := mem_cut.mp u
    exact ⟨i, mi, x, g.shape.domain (OrderType.reverse_row.mp r), rfl⟩
  · intro i _ x _ y _ a b
    exact (faithful g o ((e i x).mp a) ((e i y).mp b)).mp rfl
  · intro x mx
    obtain ⟨i, _, r⟩ := g.1.2.1 x mx
    exact ⟨i, (mem_ran h).mpr ⟨_, r⟩, (e i x).mpr r⟩
  · intro i j x y a b
    have r := (e i x).mp a
    have s := (e j y).mp b
    rw [rank_mem g s]
    constructor
    · rintro ⟨z, u, q⟩
      obtain rfl := (faithful g o r q).mp rfl
      exact u.2.2
    · exact fun p => ⟨x, ⟨g.shape.domain r, g.shape.domain s, p⟩, r⟩

omit g in
theorem length_bound (h : IsSuccLimit β) (s : Small P)
    (d : D.val.IsOrdinal) (f : InjectionTable D P G) : Cut (projectum β) D := by
  obtain ⟨α, a, rfl⟩ := (cut_iff h le_rfl D).mp ((cut_top h D).mpr d)
  apply (cut_point h a).mpr
  by_contra! bad
  have p := bad.trans_lt a
  obtain ⟨q, I, l, i⟩ := s
  obtain ⟨δ, lt, rfl⟩ := (cut_iff h (projectum_le h) q).mp l
  have sub (x) (m : Mem x (point h p)) : Mem x (point h a) :=
    toZFSet_subset_toZFSet_iff.mpr bad m
  have u : InjectionTable (point h p) P G :=
    ⟨fun x m => f.1 x (sub x m), fun x m y n => f.2 x (sub x m) y (sub y n)⟩
  obtain ⟨_, j⟩ := u.compose i
  exact (projectum_mCardinal h p).2 δ lt (j.target h _ _)

omit g in
/-- A well-order in Sβ on a small set has an increasing enumeration in Sβ
of length less than the projectum. -/
theorem enumerate (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (s : Small P) (o : Ordered P R) :
    ∃ D F, Cut (projectum β) D ∧ Enumeration D P R F := by
  obtain ⟨G, g, _⟩ := (recursion o (defined_rank h P R) pc s (rank_rule h)).1
  obtain ⟨F, f⟩ := reverse g o
  exact ⟨_, F, length_bound h s (ordinal g o) f.2.1, f⟩

end OrdinalRecursion.Splitting.SmallOrder
