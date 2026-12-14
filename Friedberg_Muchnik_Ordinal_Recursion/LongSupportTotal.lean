module

public import Friedberg_Muchnik_Ordinal_Recursion.LongSupportCheck

@[expose] public section

namespace OrdinalRecursion.Long.Support
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : Single.LiveMap β} {O : Batch.Omissions β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u+1)} {v : Scope Γ (Obj β)}

variable (d : Displays h) (l : CofBelow β)
  {z H i D q k U V w x a s g P R F Y Z : Obj β}

open ZFSet

include l in
theorem too_many {δ γ : Ordinal.{u}} {y : Obj β} {A : Obj β → Obj β → Prop}
    (mc : MCardinal β γ) (lt : δ < γ) (hp : γ < projectum β)
    (f : Native2 Mem A) (one : ∀ j x y, A j x → A j y → x = y)
    (into : ∀ j x, A j x → Cut δ j)
    (onto : ∀ x, O z H i x ↔ ∃ j, A j x)
    (e : OrderType.Index V y (point h mc.1))
    (all : ∀ k, Cut γ k → ∀ y, OrderType.Index V y k → O z H i y) : False := by
  let C := fun j k => ∃ x, A j x ∧ OrderType.Index V x k
  have nat : Native2 Mem C := by
    exact ((f.apply (Term.coord 0).lift .last).conj
      (.matrix (OrderType.bounded_index h l (.param V) .last (Term.coord 1).lift))).ex
  refine Single.no_short_listing h l lt hp mc nat ?_ ?_
  · rintro j a b ⟨x, p, q⟩ ⟨w, u, v⟩
    obtain rfl := one j x w p u
    exact q.unique h l v
  intro k kg
  obtain ⟨x, _, r⟩ := ((OrderType.index_eq h l).1 e).2.2.2.2.2 k kg
  obtain ⟨j, t⟩ := (onto x).1 (all _ kg x r)
  exact ⟨j, into _ _ t, x, t, r⟩

theorem verified_total (env : Batch.Environment h l L O) (cover : Batch.Cover (O z H i))
    (D : Obj β) (cs : Cut (projectum β) s) :
    ∃ Y, Verified d l O (args D z H i) s Y := by
  obtain ⟨δ, hδ, A, f, into, one, onto⟩ := cover
  obtain ⟨σ, hσ, rfl⟩ := (cut_iff h (projectum_le h) s).1 cs
  obtain ⟨γ, hγ, lt, _, mc⟩ := l.unbounded_cardinals h (max_lt hδ hσ)
  let g := point h mc.1
  have cg : Cut (projectum β) g := (cut_point h _).2 hγ
  have inc : ∀ x, Cut σ x → Mem x g := fun _ m =>
    toZFSet_subset_toZFSet_iff.mpr ((le_max_right _ _).trans lt.le) m
  let a := args D z H i
  obtain ⟨F, u, _⟩ := tabulate_total h l 0 false (conflict_native d l env) a cs
  obtain ⟨P, v, _⟩ := tabulate_total h l 1 true (rank_native d l) a cg
  obtain ⟨R, w, _⟩ := tabulate_total h l 1 true (removed_native d l env) a cg
  refine ⟨_, g, F, P, R, inc, u, v, w, ?_, rfl⟩
  rintro ⟨q, hq, ok, e⟩
  simp only [HasRank, args, High.fst_pair, High.snd_pair] at e
  obtain ⟨X, y, p, r⟩ := e
  exact too_many (l := l) mc ((le_max_left _ _).trans_lt lt) hγ f one into onto r
    (fun k kg _ e => cell_covered d l p v w (inc _ hq) ok kg e)

def Fits (_h : IsSuccLimit β) (O : Batch.Omissions β) (z H i U V : Obj β) :=
  (∀ x, Mem x U → Cut (projectum β) x ∧ ¬O z H i x) ∧
  (∀ x, Mem x V → Cut (projectum β) x → O z H i x)

theorem verified_iff (v : Verified d l O (args D z H i) s Y)
    (p : d.Read l D q x) (qs : Mem q s) :
    Mem q Y ↔ ¬Conflict d l O (args D z H i) q ∧
      ∀ y, Mem y (fst (snd x)) → Cut (projectum β) y → O z H i y := by
  obtain ⟨g, F, P, R, sub, u, a, b, no, rfl⟩ := v
  have qg := sub _ qs
  rw [mem_passed, u.2, and_iff_right qs, and_iff_right (show Mem q (Box 0 s) from qs)]
  change (¬Conflict d l O (args D z H i) q ∧ _) ↔ _
  apply and_congr_right
  intro _
  constructor
  · intro ok y yv cy
    obtain ⟨k, r, _⟩ := OrderType.index_total h l (Batch.clip_below h l (fst (snd x)))
      ((Batch.mem_clip h l).2 ⟨yv, cy⟩)
    apply cell_covered d l p a b qg ok _ r
    rcases OrderType.compare h (r.cuts h l).2.1 a.1 with f | rfl | f
    · exact f
    · exact (no ⟨q, qs, ok, (rank_eq d l p).2 ⟨y, r⟩⟩).elim
    · obtain ⟨u, _, e⟩ := ((OrderType.index_eq h l).1 r).2.2.2.2.2 _ f
      exact (no ⟨q, qs, ok, (rank_eq d l p).2 ⟨u, e⟩⟩).elim
  · intro all k kg m
    obtain ⟨y, e⟩ := (rank_eq d l p).1 ((tab_pair a qg kg).1 m)
    obtain ⟨yv, cy⟩ := (Batch.mem_clip h l).1 (e.cuts h l).2.2
    exact (tab_pair b qg kg).2 ((removed_iff d l p e).2 (all _ yv cy))

theorem Verified.fits (v : Verified d l O (args D z H i) s Y)
    (p : d.ReadTriple l D q U V w) (qs : Mem q s) :
    Mem q Y ↔ Fits h O z H i U V := by
  rw [verified_iff d l v (x := trip U V w) p qs, conflict_iff d l p]
  simp only [trip, High.snd_pair, High.fst_pair, Fits]

theorem no_entry (v : Verified d l O (args D z H i) s Y)
    (p : ¬∃ x, d.Read l D q x) (qs : Mem q s) : Mem q Y := by
  obtain ⟨g, F, P, R, sub, u, a, _, _, rfl⟩ := v
  refine mem_passed.2 ⟨qs, (u.2 q).2 ⟨qs, ?_⟩, ?_⟩
  · change ¬Conflict d l O _ _
    simp only [Conflict, args, High.fst_pair]
    exact fun ⟨x, _, e, _⟩ => p ⟨x, e⟩
  · intro k kg m
    have e := (tab_pair a (sub _ qs) kg).1 m
    simp only [HasRank, args, High.fst_pair] at e
    exact (p ⟨_, e.choose_spec.choose_spec.1⟩).elim

theorem Verified.unique (v : Verified d l O (args D z H i) s Y)
    (u : Verified d l O (args D z H i) s Z) : Y = Z := by
  apply obj_ext
  intro q
  by_cases qs : Mem q s
  · by_cases a : ∃ x, d.Read l D q x
    · obtain ⟨x, p⟩ := a
      rw [verified_iff d l v p qs, verified_iff d l u p qs]
    · exact iff_of_true (no_entry d l v a qs) (no_entry d l u a qs)
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := v
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := u
  exact iff_of_false (fun m => qs (mem_passed.mp m).1) (fun m => qs (mem_passed.mp m).1)

end OrdinalRecursion.Long.Support
