module

public import Friedberg_Muchnik_Ordinal_Recursion.CheckingHull
public import Friedberg_Muchnik_Ordinal_Recursion.CheckingThreshold

namespace OrdinalRecursion.StrictHull

@[expose] public section

open Ordinal Order ZFSet MatrixTest Hull

universe u

variable {β μ σ : Ordinal.{u}} {H : Set (Obj β)} {n m : ℕ}

def Inside (e : RudExpr (n+3)) (a : Fin n → Obj β) (b x y : Obj β) : Prop :=
  Mem x b ∧ Mem y b ∧ relativized e a b (Eval.pair x y)

theorem inside_native (h : IsSuccLimit β) (e : RudExpr (n+3)) (a : Fin n → Obj β)
    (b : Obj β) : Native2 Mem (Inside e a b) := by
  have t := @Term.coord (Obj β) 2
  refine .matrix ((Bounded.mem (t 0) (.param b)).conj ((Bounded.mem (t 1) (.param b)).conj ?_))
  refine (relativized_bounded h e a b).subst_simple
    (f := fun w : Fin 2 → Obj β => ![Eval.pair (w 0) (w 1)]) ?_
  rintro _ ⟨i, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact Eval.simple_pair (t 0).simple (t 1).simple

theorem inside_iff (h : IsSuccLimit β) (hd : Hull H) (s : OutsideClosed h H)
    (e : RudExpr (n + 3)) (a : Fin n → H) (b : Obj β) (eb : b.val = collapsed H)
    (x y : H) :
    Choice e (fun i => (a i).val) x.val y.val ↔
      Inside e (fun i => hd.imageObj h (a i)) b (hd.imageObj h x) (hd.imageObj h y) := by
  let f := hd.imageObj h
  let u : H := ⟨Eval.pair x.val y.val, hd.basis.pair_mem x.property y.property⟩
  have he : f u = Eval.pair (f x) (f y) := image_pair h hd x y
  have mem (t : H) : Mem (f t) b := by
    rw [Mem, eb]
    exact collapse_mem_range t
  have tr (t : H) := transfer_obj hd e a u t f (fun _ => rfl)
  refine (succeeds_transfer h hd s e a u).trans ?_
  constructor
  · rintro ⟨t, nt⟩
    refine ⟨mem x, mem y, f t, mem t, ?_⟩
    rintro ⟨z, hz, yes⟩
    apply nt
    apply (tr t).mpr
    rw [he]
    exact ⟨z, eb ▸ hz, yes⟩
  · rintro ⟨_, _, v, hv, no⟩
    rw [Mem, eb] at hv
    obtain ⟨t, ht⟩ := mem_range.mp hv
    have ev : f t = v := Subtype.ext ht
    subst v
    refine ⟨t, fun yes => ?_⟩
    obtain ⟨z, hz, p⟩ := (tr t).mp yes
    rw [he] at p
    exact no ⟨z, show z.val ∈ b.val from eb.symm ▸ hz, p⟩

theorem Generated.native_listing (h : IsSuccLimit β) (c : OrdinalCodes β μ)
    (hd : Hull H) (s : OutsideClosed h H) (hh : height H < β)
    (e : RudExpr (n+3)) (a : Fin n → H) (b : Fin m → H)
    (p : Unary (Choice e (fun i => (a i).val)))
    (gen : Generated μ (Choice e (fun i => (a i).val)) (fun i => (b i).val) H) :
    ∃ E, Native2 Mem E ∧ (∀ k x, E k x → Cut μ k) ∧ (∀ k x y, E k x → E k y → x = y) ∧
      ∀ x : H, ∃ k, E k (hd.imageObj h x) := by
  let B : Obj β := ⟨collapsed H, by
    rw [hd.condensation h, ← C_eq_S hd.height_limit]
    exact (C_mem_S h).mpr hh⟩
  let f := hd.imageObj h
  have sur (x : Obj β) (hx : Mem x B) : ∃ y : H, f y = x := by
    obtain ⟨y, hy⟩ := mem_range.mp (show x.val ∈ collapsed H from hx)
    exact ⟨y, Subtype.ext hy⟩
  have tr (x y : H) := inside_iff h hd s e a B rfl x y
  have p' : StageListing.Unary (Inside e (fun i => f (a i)) B) := by
    refine ⟨inside_native h _ _ _, ?_⟩
    intro x y z t u
    obtain ⟨i, rfl⟩ := sur x t.1
    obtain ⟨j, rfl⟩ := sur y t.2.1
    obtain ⟨k, rfl⟩ := sur z u.2.1
    exact congrArg f (Subtype.ext (p.single _ _ _ ((tr i j).mpr t) ((tr i k).mpr u)))
  obtain ⟨E, nE, dom, uq, g⟩ := GeneratedHull.generate h c.limit c
    (NativeMap.identity h c.bound) (fun _ _ _ _ eq => eq) p' (fun i => f (b i))
  let K : Set (Obj β) := {x | ∃ hx : x ∈ H, ∃ k, E k (f ⟨x, hx⟩)}
  have sub : H ⊆ K := by
    refine gen.least K ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨i, he⟩ := fixed_base (isOrdinal_toZFSet μ).isTransitive gen.ordinals x hx
      refine ⟨i, g.contains _ ?_⟩
      change collapse (H := H) ⟨x, i⟩ ∈ S μ
      rw [he]
      obtain ⟨j, hj, e⟩ := mem_toZFSet_iff.mp hx
      rw [← e]
      exact (toZFSet_mem_S c.limit).mpr hj
    · exact fun i => ⟨(b i).property, g.constants i⟩
    · rintro i x y ⟨hx, ix⟩ ⟨hy, iy⟩
      refine ⟨hd.basis i _ _ hx hy, ?_⟩
      change ∃ k, E k (hd.imageObj h ⟨Eval.op i x y, _⟩)
      rw [image_op h hd i ⟨x, hx⟩ ⟨y, hy⟩]
      exact g.basis i _ _ ix iy
    · rintro x y ⟨hx, ix⟩ t
      have hy := gen.select x y hx t
      exact ⟨hy, g.select _ _ ix ((tr ⟨x, hx⟩ ⟨y, hy⟩).mp t)⟩
  exact ⟨E, nE, dom, uq, fun x => (sub x.property).choose_spec⟩

theorem Generated.height_bound (h : IsSuccLimit β) (l : CofBelow β) (c : OrdinalCodes β μ)
    (hd : Hull H) (s : OutsideClosed h H) (hs : σ ≤ theta β) (card : MCardinal β σ)
    (hm : μ < σ)
    (e : RudExpr (n+3)) (a : Fin n → H) (b : Fin m → H)
    (p : Unary (Choice e (fun i => (a i).val)))
    (gen : Generated μ (Choice e (fun i => (a i).val)) (fun i => (b i).val) H) :
    height H < σ := by
  have hh : height H < β := by
    refine (height_le H h).lt_of_ne ?_
    intro eq
    exact (hm.trans_le hs).not_ge (theta_min (gen.reproduce h c hd s eq e a b p))
  obtain ⟨E, nE, dom, uq, all⟩ := gen.native_listing h c hd s hh e a b p
  apply lt_of_not_ge
  intro ge
  have nt : NativeTarget β σ μ := by
    apply NativeTarget.of_listing h (uniformization h) card.1.le c.bound nE dom uq
    intro x hx
    obtain ⟨i, hi, ex⟩ := mem_toZFSet_iff.mp hx
    obtain ⟨y, ey⟩ := mem_range.mp (ordinal_mem_collapsed.mpr (hi.trans_le ge))
    have e : hd.imageObj h y = x := Subtype.ext (ey.trans ex)
    exact e ▸ all y
  rcases (hs.trans (theta_le h (names h))).eq_or_lt with eq | lt
  · subst σ
    exact hm.not_ge (nt.projectum_bound h)
  · exact card.2 μ hm (nt.internal_of_trace h (l.ordinal_trace h) lt (hm.trans lt))

theorem small_at (h : IsSuccLimit β) (l : CofBelow β) (c : OrdinalCodes β μ)
    (hs : σ ≤ theta β) (card : MCardinal β σ) (hm : μ < σ) (b : Fin m → Obj β) :
    ∃ H : Set (Obj β), Hull H ∧ OutsideClosed h H ∧ height H < σ ∧
      (∀ z, Cut μ z → z ∈ H) ∧ ∀ i, b i ∈ H := by
  have n : Native2 Mem (sectionOfCode h) := FixedPoint.native h (universalTable_spec h)
  obtain ⟨P, np, sub, uq, dom⟩ := n.choose_outside h l
  obtain ⟨k, e, a, rfl⟩ := represent_choice h np
  have p : Unary (Choice e a) := ⟨np, uq⟩
  let d := Fin.append a b
  obtain ⟨E, _, _, _, gen⟩ := generate h c p d
  let H := {z | ∃ i, E i z}
  have ne : H.Nonempty := ⟨_, gen.ordinals _ (Language.tag_small h c 0)⟩
  have s : OutsideClosed h H := by
    intro x hx q
    obtain ⟨y, hy⟩ := dom x q
    exact ⟨y, gen.select x y hx hy, sub _ _ hy⟩
  have hd := Hull.of_outside h ne gen.basis s
  have ha (i : Fin k) : a i ∈ H := by
    simpa only [d, Fin.append_left] using gen.constants (Fin.castAdd m i)
  have hb (i : Fin m) : b i ∈ H := by
    simpa only [d, Fin.append_right] using gen.constants (Fin.natAdd k i)
  exact ⟨H, hd, s, gen.height_bound h l c hd s hs card hm e
    (fun i => ⟨_, ha i⟩) (fun i => ⟨_, gen.constants i⟩) p, gen.ordinals, hb⟩

end

end OrdinalRecursion.StrictHull
