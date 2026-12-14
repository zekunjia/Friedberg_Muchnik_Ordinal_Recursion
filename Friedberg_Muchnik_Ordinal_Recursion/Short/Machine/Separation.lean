module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Lifetime

@[expose] public section

namespace OrdinalRecursion.Short.Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

variable {i j : Bool} {m n t a b c r : StrictCofinalityIndex β} {x u y : Obj β}

theorem mark_lt (p : t < n) : D.mark t < D.mark n := by
  have e := ((D.bound_ok n).2.1 _ ((obj_mem h _ _).2 p)).1
  rw [D.cell_eq p, (D.tags t).2.1, D.mark_eq, D.mark_eq] at e
  exact (obj_mem h _ _).1 (e (in_dom h l _))

theorem mark_inj (p : D.mark t = D.mark n) : t = n :=
  StrictMono.injective (show StrictMono D.mark from fun _ _ g => D.mark_lt g) p

theorem located (p : Mem x (D.responseAt t)) : Domain h (kappa β) x := by
  rcases D.row_info t with ⟨d, _⟩ | ⟨_, _, a⟩
  · exact (mem_not_zero h x (d ▸ p)).elim
  exact row_dom h (a x p)

theorem action (p : Mem x (D.responseAt t)) (w : Mem x (B.row r)) :
    High.tripleTail (D.info t) = obj h r := by
  rcases D.row_info t with ⟨d, _⟩ | ⟨_, _, a⟩
  · exact (mem_not_zero h x (d ▸ p)).elim
  exact row_unique h l (kappa_lt_projectum h l).le (a x p) ((B.read _ _).1 w)

theorem action_lt (p : t < n) (e : Mem x (D.responseAt t)) (w : Mem x (B.row r)) :
    r < D.mark n := by
  have g := ((D.bound_ok n).2.1 _ ((obj_mem h _ _).2 p)).2
  rw [D.cell_eq p, D.action e w, D.mark_eq] at g
  exact (obj_mem h _ _).1 (g (in_dom h l _))

theorem primary_row (on : B.Primary t) (e : Mem x (D.responseAt t)) :
    ∃ r, Mem x (B.row r) ∧ D.mark t < r := by
  obtain ⟨b, u, c⟩ := D.primary on
  rcases c.2.2 with ⟨_, s⟩ | ⟨_, g⟩
  · obtain ⟨v, d, p, f⟩ := ((tail_eq h l _ _ x).1 (s.subset e)).2
    obtain ⟨r, rfl⟩ := of_cut h d
    rw [D.mark_eq, obj_mem] at f
    exact ⟨r, (B.read _ _).2 p, f⟩
  · exact (mem_not_zero h x (((D.program _).2 _ g) ▸ e)).elim

theorem secondary_row (off : ¬B.Primary m) (p : Mem x (D.responseAt m)) :
    ∃ n b u, D.Follows m n ∧ D.Chosen n b u ∧ D.Tests n b ∧ Mem x (B.row (D.mark b)) := by
  rcases D.secondary off with ⟨_, g⟩ | ⟨n, f⟩
  · exact (mem_not_zero h x (((D.program _).2 _ g) ▸ p)).elim
  obtain ⟨_, _, b, u, c, v⟩ := f.data
  have g := f.2.subset p
  rw [f.old_eq c, testRow_eq h l B] at g
  exact ⟨n, b, u, f, c, v, g⟩

theorem exclusive (lt : m < t) (p : Mem x (D.responseAt m)) (q : Mem y (D.responseAt t))
    (w : Mem x (B.row r)) (v : Mem y (B.row r)) : False := by
  have bad : r < D.mark t := D.action_lt lt p w
  by_cases on : B.Primary t
  · obtain ⟨s, u, z⟩ := D.primary_row on q
    have eq := (obj_eq h _ _).1 ((D.action q v).symm.trans (D.action q u))
    exact bad.not_ge (eq ▸ z.le)
  obtain ⟨n, b, u, f, c, test, a⟩ := D.secondary_row on q
  have eq := (obj_eq h _ _).1 ((D.action q v).symm.trans (D.action q a))
  subst r
  have pm := f.data.1
  have bn := c.born pm
  have bm : b ≤ m := le_of_not_gt fun e => (D.action_lt e p w).false
  by_cases s : B.Primary m
  · obtain ⟨k, u, e⟩ := D.primary_row s p
    have eq := (obj_eq h _ _).1 ((D.action p w).symm.trans (D.action p u))
    rw [← eq] at e
    exact (bm.lt_or_eq.elim (fun z => (D.mark_lt z).not_ge e.le)
      (fun z => (show D.mark m < D.mark m from z ▸ e).false))
  obtain ⟨j, d, U, g, hc, _, z⟩ := D.secondary_row s p
  have eq := D.mark_inj ((obj_eq h _ _).1 ((D.action p w).symm.trans (D.action p z)))
  subst d
  have same := bn.2.1.unique (hc.born g.data.1).2.1
  have mn : m < n := lt_of_le_of_ne (le_of_not_gt fun a =>
    lt.not_ge (f.next_eq ▸ (next_le h _ _).2 a)) (fun e => s (e ▸ pm))
  have lt' : b < m := (hc.born g.data.1).1.trans_lt g.before
  exact c.unfinished test ⟨m, lt', mn, b, _, _, same.symm ▸ g.finish hc⟩

end OrdinalRecursion.Short.Machine
