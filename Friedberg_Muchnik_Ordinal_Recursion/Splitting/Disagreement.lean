module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Stabilization

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Grouping
variable {μ δ γ : Ordinal.{u}} {h : IsSuccLimit β} {R : ObjRel3 β}
  {A B : Obj β → Prop} {X : Bool → Obj β → Prop} {r : Records β}
  {b : Obj β → Obj β} {y : Bool → Obj β → Obj β} {u s t x : Obj β} {i : Bool}

theorem length_stable (h : IsSuccLimit β) (hd : δ < β)
    (bd : ∀ t, Occurs r u t → Cut δ t) (i : Bool) (e : Obj β) :
    ∃ l, ∃ a : l < β, ∀ s, Cut β s → ¬ Cut δ s → Length r i u e s (point h a) := by
  let D := {l : Ordinal.{u} | ∀ t N V, r i u e t N V → Cut l t}
  have d : δ ∈ D := fun t N V q => bd t ⟨i, e, N, V, q⟩
  let l := sInf D
  have low (k) (m : k ∈ D) : l ≤ k := csInf_le (s := D) ⟨0, fun _ _ => zero_le⟩ m
  have best : l ∈ D := csInf_mem (s := D) ⟨δ, d⟩
  have a := (low _ d).trans_lt hd
  refine ⟨l, a, fun s st no x => ?_⟩
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := (cut_iff h a.le x).mp hx
    by_contra bad
    refine hk.not_ge (low k (fun t N V q => ?_))
    have ts := before (d t N V q) st no
    rcases Tame.compare ((cut_point h _).mpr (hk.trans a)) (st.of_mem ts) with w | w | w
    · exact (bad ⟨t, ts, .inl w, N, V, q⟩).elim
    · exact (bad ⟨t, ts, .inr w, N, V, q⟩).elim
    · exact w
  · rintro ⟨t, _, z, N, V, q⟩
    have m := best t N V q
    exact z.elim (fun g => m.of_mem g) (fun g => g.symm ▸ m)

theorem Run.request_fixed (g : Run h μ R A B X r b y)
    (hc : Collection β) (br : RegularSet B) (bd : BoundedTimes (Occurs r u))
    (i : Bool) (e : Obj β) :
    ∃ N, negative B N ∧ ∃ d < β, ∀ s, Cut β s → ¬ Cut d s → Request h r b i u e s N := by
  obtain ⟨d, hd, z⟩ := bd
  obtain ⟨l, a, k⟩ := length_stable h hd z i e
  obtain ⟨T, tr⟩ := br (fine h a)
  obtain ⟨j, hj, f⟩ := g.target.stable h hc br (fine h a)
  refine ⟨remove (fine h a) T, ?_, max d j, max_lt hd hj, fun s st no =>
    ⟨l, a, k s st (fun m => no (widen (le_max_left _ _) m)), ?_⟩⟩
  · intro x m t
    obtain ⟨y, n⟩ := mem_remove.mp m
    exact n ((tr x).mp ⟨y, t⟩)
  · apply obj_ext
    intro x
    rw [mem_remove, mem_remove, ← tr]
    apply and_congr_right
    intro m
    exact not_congr ((and_iff_right m).trans
      (f s st (fun z => no (widen (le_max_right _ _) z)) x m))

def Reduction (h : IsSuccLimit β) (B Y : Obj β → Prop) (e : Obj β) :=
  ∀ N, negative B N ↔ ∃ V, SectionOfCode h e (Eval.pair N V) ∧ negative Y V

theorem reduction_code (h : IsSuccLimit β) (hc : Collection β) (a : Native1 Mem A)
    (b : Native1 Mem B) (m : Strong Mem B A) : ∃ e, Reduction h B A e := by
  obtain ⟨T, n, z⟩ := (strong_iff_negative h hc b a).mp m
  obtain ⟨k, eq⟩ := (FixedPoint.universal h (universalTable_spec h) _).mp n.pack_pairs
  refine ⟨k, fun N => (z N).trans (exists_congr fun V => and_congr_left fun _ => ?_)⟩
  rw [SectionOfCode, eq]
  exact ⟨fun t => ⟨N, V, rfl, t⟩, fun ⟨x, y, a, t⟩ => by
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp a
    exact t⟩

variable (g : Run h μ R A B X r b y)
include g

theorem Run.disagrees {f : Obj β → Obj β} (hc : Collection β) (ar : RegularSet A)
    (br : RegularSet B) (z : Grouping.Stable h μ R f) (c : Cut μ u) (bd : BoundedTimes (Occurs r u))
    (prior : BoundedTimes (Prior r i u)) {e : Obj β} (m : Mem e (f u)) :
    ¬ Reduction h B (X i) e := by
  intro code
  obtain ⟨N, nx, d, hd, q⟩ := g.request_fixed hc br bd i e
  obtain ⟨V, t, good⟩ := (code N).mp nx
  obtain ⟨j, hj, g'⟩ := g.progress i u e N V c t
  obtain ⟨a, ha, live⟩ := g.protects hc ar i u prior
  obtain ⟨k, hk, st⟩ := Stable.mem_eventual z c
  obtain ⟨l, hl, bound⟩ := bd.combine prior (W := fun s => At r i u s ∨ Prior r i u s)
    (fun _ v => v.imp (fun o => ⟨i, o⟩) id)
  let s := max (max a k) (max d (max j l))
  have hs : s < β := max_lt (max_lt ha hk) (max_lt hd (max_lt hj hl))
  have cut := (cut_point h hs).mpr hs
  have no (w) (le : w ≤ s) : ¬ Cut w (point h hs) := fun q => le.not_gt ((cut_point h _).mp q)
  have na := no a ((le_max_left _ k).trans (le_max_left _ _))
  have nk := no k ((le_max_right a _).trans (le_max_left _ _))
  have nd := no d ((le_max_left _ _).trans (le_max_right _ _))
  have nj := no j ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have nl := no l ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine nl (bound _ (g' _ cut nj ⟨_, st _ cut nk, m⟩ (q _ cut nd)
    (fun x v r => good x v ((g.side i).subset cut r)) ?_))
  rintro ⟨w, M, W, ws, r', ⟨x, mx, hit⟩, safe⟩
  have gW := live _ cut na _ _ _ _ r' (.inr ws) safe
  exact (code M).mpr ⟨W, (g.action _ _ _ _ _ _ r').2.2.2.2.1, gW⟩ x mx
    (g.target.subset cut hit)

theorem Run.avoids {f : Obj β → Obj β} (hc : Collection β)
    (ar : RegularSet A) (br : RegularSet B) (nb : Native1 Mem B)
    (nr : ¬ Native1 Mem (fun x => ¬ B x)) (le : μ ≤ β) (z : Grouping.Stable h μ R f)
    (cover : ∀ e, ∃ u, Cut μ u ∧ Mem e (f u)) (pb : ∀ u, Cut μ u → PartialBound (f u))
    (ub : UnionBound β μ) (i : Bool) : ¬ Strong Mem B (X i) := by
  intro bad
  obtain ⟨e, code⟩ := reduction_code h hc (g.part.native i) nb bad
  obtain ⟨u, c, m⟩ := cover e
  obtain ⟨bd, prior⟩ := g.bounds hc ar nr le z pb ub u c
  exact g.disagrees hc ar br z c bd (prior i) m code

end OrdinalRecursion.Splitting.Avoid
