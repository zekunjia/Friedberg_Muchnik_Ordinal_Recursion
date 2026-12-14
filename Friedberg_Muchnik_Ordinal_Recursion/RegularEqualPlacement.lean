module

public import Friedberg_Muchnik_Ordinal_Recursion.HighObjects
public import Friedberg_Muchnik_Ordinal_Recursion.Presentation
public import Friedberg_Muchnik_Ordinal_Recursion.PairNativeRun

namespace OrdinalRecursion.EqualCase

@[expose] public section

open Ordinal Order ZFSet High

universe u

variable {β : Ordinal.{u}} {F E : Obj β → Obj β → Prop}
  {i j x y r s U V : Obj β} {A : Obj β → Prop}

noncomputable def start (r : Obj β) := fst (fst r)
noncomputable def middle (r : Obj β) := snd (fst r)
noncomputable def record (a b z : Obj β) := Eval.pair (Eval.pair a b) z

theorem start_record (a b z : Obj β) : start (record a b z) = a := by
  simp only [start, record, fst_pair]

theorem middle_record (a b z : Obj β) : middle (record a b z) = b := by
  simp only [middle, record, fst_pair, snd_pair]

theorem snd_record (a b z : Obj β) : snd (record a b z) = z := snd_pair _ _

theorem simple_start {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {t : Γ → Obj β}
    (ht : Simple v t) : Simple v (fun w => start (t w)) := simple_fst (simple_fst ht)

theorem simple_middle {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {t : Γ → Obj β}
    (ht : Simple v t) : Simple v (fun w => middle (t w)) := simple_snd (simple_fst ht)

def Mark (F : Obj β → Obj β → Prop) (x : Obj β) : Prop :=
  ∃ i r, F i r ∧ Mem i x ∧ start r = x

def Unbounded (X : Obj β) : Prop :=
  ∀ i, Cut (projectum β) i → ∃ a, Cut (projectum β) a ∧ Mem i a ∧ Mem a X

structure Placement (F : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem F
  total : TotalOn (projectum β) F
  domain : ∀ i r, F i r → Cut (projectum β) i
  codes : ∀ i r, F i r → Cut (projectum β) (snd r)
  late : ∀ i r, F i r → ¬ Mem (snd r) i
  inside : ∀ x, Mark F x → Cut (projectum β) x
  disjoint : ∀ i r, F i r → ¬ Mark F (snd r)
  injective : ∀ i j r s, F i r → F j s → snd r = snd s → i = j
  split : ∀ X, Unbounded X → ∃ a b, Mem a X ∧ Mark F a ∧ Mem b X ∧
    ¬ Mark F b ∧ ∀ i r, F i r → snd r ≠ b

def Encode (E F : Obj β → Obj β → Prop) (A : Obj β → Prop) (x : Obj β) : Prop :=
  Mark F x ∨ ∃ i r y, F i r ∧ snd r = x ∧ E i y ∧ A y

theorem Placement.native_encode (h : IsSuccLimit β) (p : Placement F) (e : Presentation E) (n : Native1 Mem A) :
    Native1 Mem (Encode E F A) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have x := @Term.coord (Obj β) 1 0
  have i := Term.last (v := coords (α := Obj β) 1)
  have r := Term.last (v := Bind (coords (α := Obj β) 1))
  have m := (p.native.apply i.lift r).conj (.matrix ((Bounded.mem i.lift x.lift.lift).conj
    ((simple_start r.simple).eq x.lift.lift.simple)))
  have c := (p.native.apply i.lift.lift r.lift).conj
    ((SigmaOne.matrix ((simple_snd r.lift.simple).eq x.lift.lift.lift.simple)).conj
      ((e.native.apply i.lift.lift .last).conj (n.apply .last)))
  exact m.ex.ex.disj c.ex.ex.ex

theorem Placement.code_iff (p : Placement F) (e : Presentation E) (g : F i r) (t : E i y) :
    Encode E F A (snd r) ↔ A y := by
  constructor
  · rintro (m | ⟨j, s, z, v, w, u, a⟩)
    · exact (p.disjoint _ _ g m).elim
    obtain rfl := p.injective _ _ _ _ g v w.symm
    rwa [e.list.single _ _ _ t u]
  · exact fun a => .inr ⟨i, r, y, g, rfl, t, a⟩

theorem Placement.cut (p : Placement F) (a : Encode E F A x) : Cut (projectum β) x := by
  rcases a with m | ⟨i, r, _, g, rfl, _⟩
  · exact p.inside _ m
  · exact p.codes i r g

theorem below (c : Cut (projectum β) x) (m : Mem y x) : Cut (projectum β) y :=
  (isOrdinal_toZFSet _).isTransitive.mem_trans m c

theorem trans (c : Cut (projectum β) x) (m : Mem i y) (n : Mem y x) : Mem i x :=
  ((isOrdinal_toZFSet _).mem c).isTransitive.mem_trans m n

theorem compare (h : IsSuccLimit β) (a : Cut (projectum β) x)
    (b : Cut (projectum β) y) : Mem x y ∨ x = y ∨ Mem y x := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) _).mp a
  obtain ⟨j, hj, rfl⟩ := (cut_iff h (projectum_le h) _).mp b
  rw [point_mem, point_eq, point_mem]
  exact lt_trichotomy i j

theorem not_unbounded (h : IsSuccLimit β) (X : Obj β) (n : ¬ Unbounded X) :
    ∃ δ < projectum β, ∀ x, Mem x X → Cut (projectum β) x → Cut δ x := by
  unfold Unbounded at n
  push Not at n
  obtain ⟨i, c, w⟩ := n
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (projectum_le h) i).mp c
  refine ⟨succ a, (projectum_limit h).succ_lt ha, ?_⟩
  intro x mx cx
  obtain ⟨b, hb, rfl⟩ := (cut_iff h (projectum_le h) x).mp cx
  exact (cut_point h _).mpr (lt_succ_iff.mpr (le_of_not_gt fun lt =>
    w _ cx ((point_mem h _ _).mpr lt) mx))

theorem Placement.supports (h : IsSuccLimit β) (p : Placement F)
    (a : H Mem (Encode E F A) U V) :
    ∃ D, Cut (projectum β) D ∧ (∀ x, Mem x U → Mem x D) ∧
      ∀ x, Mem x V → Cut (projectum β) x → Mem x D := by
  have nu : ¬ Unbounded U := by
    intro b
    obtain ⟨_, y, _, _, my, ny, free⟩ := p.split U b
    obtain ⟨i, r, _, g, w, _⟩ := (a.1 y my).resolve_left ny
    exact free i r g w
  have nv : ¬ Unbounded V := by
    intro b
    obtain ⟨x, _, mx, m, _⟩ := p.split V b
    exact a.2 x mx (.inl m)
  obtain ⟨d, hd, u⟩ := not_unbounded h U nu
  obtain ⟨b, hb, v⟩ := not_unbounded h V nv
  have t := max_lt hd hb
  exact ⟨point h (t.trans_le (projectum_le h)), (cut_point h _).mpr t,
    fun x m => toZFSet_subset_toZFSet_iff.mpr (le_max_left d b) (u x m (p.cut (a.1 x m))),
    fun x m c => toZFSet_subset_toZFSet_iff.mpr (le_max_right d b) (v x m c)⟩

end

end OrdinalRecursion.EqualCase
