module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Fixed
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Generated

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet StageListing GeneratedHull MatrixTest

universe u
variable {β μ : Ordinal.{u}} {H : Set (Obj β)} {n m : ℕ}

namespace Hull

noncomputable def projection (hd : Hull H) (h : IsSuccLimit β) (x : H) : Obj (height H) :=
  ⟨collapse x, (hd.condensation h) ▸ collapse_mem_range x⟩

theorem projection_surjective (hd : Hull H) (h : IsSuccLimit β) :
    Function.Surjective (hd.projection h) := by
  intro x
  have hx : x.val ∈ collapsed H := by rw [hd.condensation h]; exact x.property
  obtain ⟨y, hy⟩ := mem_range.mp hx
  exact ⟨y, Subtype.ext hy⟩

theorem projection_op (hd : Hull H) (h : IsSuccLimit β) (i : Fin 7) (x y : H) :
    hd.projection h ⟨Eval.op i x.val y.val, hd.basis i _ _ x.property y.property⟩ =
      Eval.op i (hd.projection h x) (hd.projection h y) := by
  apply Subtype.ext
  let b : Fin 2 → Obj β := ![x.val, y.val]
  have hb : ∀ j, b j ∈ H := by
    intro j
    refine Fin.cases x.property (fun k => ?_) j
    exact Fin.cases y.property (fun l => Fin.elim0 l) k
  refine (hd.collapse_eval (FamilyBasis.basisExpr i) hb).trans ?_
  apply congrArg (FamilyBasis.basisExpr i).eval
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j

theorem height_ge (h : IsSuccLimit β) (l : IsSuccLimit μ) (hm : μ < β)
    (seed : ∀ x : Obj β, x.val ∈ S μ → x ∈ H) : μ ≤ height H := by
  apply le_of_not_gt
  intro lt
  obtain ⟨m, eq⟩ := fixed_base (H := H) (S_transitive μ) seed
    (point h (lt.trans hm)) ((toZFSet_mem_S l).2 lt)
  have t := collapse_mem_range (H := H) ⟨_, m⟩
  rw [eq] at t
  exact (lt_irrefl _) (ordinal_mem_collapsed.mp t)

end Hull

def SmallListing (μ γ : Ordinal.{u}) : Prop :=
  ∃ E : Obj γ → Obj γ → Prop, Native2 Mem E ∧ (∀ k x, E k x → Cut μ k) ∧
    (∀ k x y, E k x → E k y → x = y) ∧ ∀ x, ∃ k, E k x

theorem GeneratedHull.Generated.reproduce (h : IsSuccLimit β)
    (hm : μ < β) (l : IsSuccLimit μ) (cl : ClosedPairs μ)
    (hd : Hull H) (e : RudExpr (n + 3)) (a : Fin n → H)
    (b : Fin m → H) (p : Unary (Holds e (fun i => (a i).val)))
    (gen : Generated μ (Holds e (fun i => (a i).val)) (fun i => (b i).val) H) :
    SmallListing μ (Hull.height H) := by
  let f := hd.projection h
  have v (x : H) : (f x).val = Hull.collapse x := rfl
  have sur : Function.Surjective f := hd.projection_surjective h
  have tr (x y : H) := collapse_iff hd e a x y f v sur
  have p' : Unary (Holds e (fun i => f (a i))) := by
    refine ⟨native hd.height_limit _ _, ?_⟩
    intro x y z
    obtain ⟨i, rfl⟩ := sur x
    obtain ⟨j, rfl⟩ := sur y
    obtain ⟨k, rfl⟩ := sur z
    exact fun t s => congrArg f (Subtype.ext (p.single _ _ _ ((tr i j).2 t) ((tr i k).2 s)))
  have ge := Hull.height_ge (H := H) h l hm gen.contains
  let codes := pairingCodes hd.height_limit l ge cl
  obtain ⟨E, nE, d, u, g⟩ := generate hd.height_limit l codes
    (NativeMap.identity hd.height_limit ge) (fun _ _ _ _ eq => eq) p' (fun i => f (b i))
  let K : Set (Obj β) := {x | ∃ hx : x ∈ H, ∃ k, E k (f ⟨x, hx⟩)}
  have sub : H ⊆ K := by
    refine gen.least K ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨i, eq⟩ := Hull.fixed_base (H := H) (S_transitive μ) gen.contains x hx
      exact ⟨i, g.contains _ (show (f ⟨x, i⟩).val ∈ S μ by rw [v, eq]; exact hx)⟩
    · exact fun i => ⟨(b i).property, g.constants i⟩
    · rintro i x y ⟨hx, ix⟩ ⟨hy, iy⟩
      refine ⟨hd.basis i _ _ hx hy, ?_⟩
      change ∃ k, E k (hd.projection h ⟨Eval.op i x y, _⟩)
      rw [hd.projection_op h i ⟨x, hx⟩ ⟨y, hy⟩]
      exact g.basis i _ _ ix iy
    · rintro x y ⟨hx, ix⟩ t
      have hy := gen.select x y hx t
      exact ⟨hy, g.select _ _ ix ((tr ⟨x, hx⟩ ⟨y, hy⟩).1 t)⟩
  refine ⟨E, nE, d, u, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := sur x
  obtain ⟨_, hy⟩ := sub y.property
  exact hy

theorem small_hull_parameters (h : IsSuccLimit β) (u : Uniformization β)
    (hm : μ < β) (l : IsSuccLimit μ) (cl : ClosedPairs μ) (c : Fin m → Obj β) :
    ∃ H : Set (Obj β), Hull H ∧ (∀ x : Obj β, x.val ∈ S μ → x ∈ H) ∧
      (∀ i, c i ∈ H) ∧ SmallListing μ (Hull.height H) := by
  obtain ⟨P, p, r⟩ := search_selector h u
  obtain ⟨n, e, a, rfl⟩ := represent h p.native
  let b := Fin.append a c
  obtain ⟨E, _, _, _, gen⟩ := generate h l (pairingCodes h l hm.le cl)
    (NativeMap.identity h hm.le) (fun _ _ _ _ eq => eq) p b
  let H := {x | ∃ k, E k x}
  have ne : H.Nonempty := ⟨(ops h).empty, gen.contains _ (empty_mem_S l)⟩
  have hd : Hull H := by
    apply Hull.of_search h ne gen.basis
    intro x hx q
    obtain ⟨y, py, sy⟩ := r x q
    exact ⟨y, gen.select x y hx py, sy⟩
  have ha (i : Fin n) : a i ∈ H := by
    simpa only [b, Fin.append_left] using gen.constants (Fin.castAdd m i)
  have hc (i : Fin m) : c i ∈ H := by
    simpa only [b, Fin.append_right] using gen.constants (Fin.natAdd n i)
  exact ⟨H, hd, gen.contains, hc, Generated.reproduce h hm l cl hd e
    (fun i => ⟨a i, ha i⟩) (fun i => ⟨b i, gen.constants i⟩) p gen⟩

theorem small_hull (h : IsSuccLimit β) (u : Uniformization β) (hm : μ < β)
    (hl : IsSuccLimit μ) (cl : ClosedPairs μ) (X : Obj β) :
    ∃ H : Set (Obj β), Hull H ∧ (∀ x, Cut μ x → x ∈ H) ∧ X ∈ H ∧
      ∃ E : Obj (Hull.height H) → Obj (Hull.height H) → Prop, Native2 Mem E ∧
        (∀ k x, E k x → Cut μ k) ∧ (∀ k x y, E k x → E k y → x = y) ∧ ∀ x, ∃ k, E k x := by
  obtain ⟨H, hd, seed, c, r⟩ := small_hull_parameters h u hm hl cl ![X]
  refine ⟨H, hd, ?_, c 0, r⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (cut_iff h hm.le x).1 hx
  exact seed _ ((toZFSet_mem_S hl).2 hi)

end OrdinalRecursion
