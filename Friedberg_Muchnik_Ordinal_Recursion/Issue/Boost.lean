module

public import Friedberg_Muchnik_Ordinal_Recursion.Addresses.Wide
public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Successors

namespace OrdinalRecursion.Issue

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β : Ordinal.{u}} {x y a b u q : Obj β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {s t r : Γ → Obj β}

def Boost (x y a : Obj β) : Prop :=
  ∃ z, Cut (projectum β) z ∧ Reads (projectum β) z x y ∧ Graph (projectum β) (cardinalBound β) z a

theorem bounded_boost (h : IsSuccLimit β) (l : CofBelow β) (hs : Term v s) (ht : Term v t)
    (hr : Term v r) : Bounded Mem v (fun w => Boost (s w) (t w) (r w)) :=
  (Term.param (point h (l.proper h))).simple.bex
    ((bounded_reads h (l.proper h) .last hs.lift ht.lift).conj
      ((l.cardinalBound_internal h).bounded .last hr.lift))

theorem Boost.unique (f : Boost x y a) (g : Boost x y b) : a = b := by
  obtain ⟨_, _, u, e⟩ := f
  obtain ⟨_, _, v, t⟩ := g
  obtain rfl := u.unique v
  exact Graph.right_unique e t

theorem Boost.spec (h : IsSuccLimit β) (l : CofBelow β) (f : Boost x y a) :
    ∃ i < projectum β, ∃ j < projectum β, i.toZFSet = x.val ∧ j.toZFSet = y.val ∧
    ∃ μ, ∃ hm : μ < projectum β, MCardinal β μ ∧ IsSuccLimit μ ∧
      Pairing.code i j < μ ∧ a = point h (hm.trans (l.proper h)) := by
  obtain ⟨_, _, ⟨δ, hd, e, u, v⟩, k, _, r, s⟩ := f
  obtain rfl := toZFSet_injective (e.trans r.symm)
  obtain ⟨lt, hp, hw, mc⟩ := l.cardinalBound_spec h hd
  have bound := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt lt)
  have top := Pairing.max_le (unpair δ).1 (unpair δ).2
  rw [code_unpair] at top
  exact ⟨_, (le_max_left _ _).trans_lt (top.trans_lt hd), _,
    (le_max_right _ _).trans_lt (top.trans_lt hd), u, v, _, hp, mc, mc.isSuccLimit h hw,
    by rw [code_unpair]; exact bound, Subtype.ext s.symm⟩

theorem Boost.cardinal (h : IsSuccLimit β) (l : CofBelow β) (f : Boost x y a) :
    ∃ μ, ∃ hm : μ < projectum β, MCardinal β μ ∧ IsSuccLimit μ ∧
      a = point h (hm.trans_le (projectum_le h)) := by
  obtain ⟨_, _, _, _, _, _, μ, hm, mc, lim, _, e⟩ := f.spec h l
  exact ⟨μ, hm, mc, lim, e⟩

theorem Boost.cut (h : IsSuccLimit β) (l : CofBelow β) (f : Boost x y a) :
    Cut (projectum β) a := by
  obtain ⟨_, hm, _, _, rfl⟩ := f.cardinal h l
  exact (cut_point h _).mpr hm

theorem Boost.pos (h : IsSuccLimit β) (l : CofBelow β) (f : Boost x y a) :
    Mem (zeroObj h) a := by
  obtain ⟨_, _, _, lim, rfl⟩ := f.cardinal h l
  exact (point_mem h _ _).mpr lim.pos

theorem Boost.bounds (h : IsSuccLimit β) (l : CofBelow β) (f : Boost x y a)
    (hu : Mem u y) (r : Reads (projectum β) q x u) : Mem q a := by
  obtain ⟨i, hi, j, hj, ex, ey, μ, hm, _, _, lt, rfl⟩ := f.spec h l
  obtain ⟨k, _, eq, ri, rk⟩ := r
  have ix := toZFSet_injective (ri.trans ex.symm)
  have jx : (unpair k).2 < j :=
    toZFSet_mem_toZFSet_iff.mp (by rw [rk, ey]; exact hu)
  have hk : k < μ := by
    exact (code_unpair k).symm.trans_lt (by rw [ix]; exact (code_strictMono_right _ jx).trans lt)
  exact mem_toZFSet_iff.mpr ⟨_, hk, eq⟩

theorem boost_exists (h : IsSuccLimit β) (l : CofBelow β)
    (hx : Cut (projectum β) x) (hy : Cut (projectum β) y) :
    ∃! a, Boost x y a := by
  have hp := l.proper h
  obtain ⟨i, hi, rfl⟩ := (cut_iff h hp.le x).mp hx
  obtain ⟨j, hj, rfl⟩ := (cut_iff h hp.le y).mp hy
  have hd := code_lt_projectum h hi hj
  have hm := (l.cardinalBound_internal h).maps _ hd
  have f : Boost (point h (hi.trans hp)) (point h (hj.trans hp)) (point h (hm.trans hp)) :=
    ⟨point h (hd.trans hp), (cut_point h _).mpr hd, (reads_point h _ _ _).mpr ⟨hd, rfl⟩,
      _, hd, rfl, rfl⟩
  exact ⟨_, f, fun _ g => g.unique f⟩

end

end OrdinalRecursion.Issue
