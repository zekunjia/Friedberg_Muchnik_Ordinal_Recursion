module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Cut
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartialBoundTrace

namespace OrdinalRecursion.Splitting.Prediction

@[expose] public section

open Ordinal Order ZFSet MatrixTest Hull StrictHull Pairing

universe u

variable {β μ σ δ : Ordinal.{u}} {H : Set (Obj β)} {n m : ℕ}

theorem exists_hull (h : IsSuccLimit β) (c : OrdinalCodes β μ)
    (b : Fin m → Obj β) :
    ∃ (H : Set (Obj β)) (k : ℕ) (e : RudExpr (k + 3)) (a : Fin k → H) (d : Fin (k + m) → H),
      Hull H ∧ OutsideClosed h H ∧ (∀ i, b i ∈ H) ∧
      Unary (Choice e (fun i => (a i).val)) ∧
      Generated μ (Choice e (fun i => (a i).val)) (fun i => (d i).val) H := by
  have n : Native2 Mem (SectionOfCode h) := FixedPoint.native h (universalTable_spec h)
  obtain ⟨P, np, sub, uq, dom⟩ := Splitting.PartialBound.choose_outside h n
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
  exact ⟨H, k, e, (fun i => ⟨_, ha i⟩), (fun i => ⟨_, gen.constants i⟩), hd, s, hb, p, gen⟩

theorem height_bound (h : IsSuccLimit β) (c : OrdinalCodes β μ)
    (hd : Hull H) (s : OutsideClosed h H) (hs : σ ≤ theta β) (card : MCardinal β σ)
    (hm : μ < σ)
    (e : RudExpr (n + 3)) (a : Fin n → H) (b : Fin m → H)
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
  · exact card.2 μ hm (nt.internal_of_trace h (high_ordinal_trace h) lt (hm.trans lt))

theorem small_at (h : IsSuccLimit β) (c : OrdinalCodes β μ)
    (hs : σ ≤ theta β) (card : MCardinal β σ) (hm : μ < σ) (b : Fin m → Obj β) :
    ∃ H : Set (Obj β), Hull H ∧ OutsideClosed h H ∧ height H < σ ∧
      (∀ z, Cut μ z → z ∈ H) ∧ ∀ i, b i ∈ H := by
  obtain ⟨H, k, e, a, d, hd, s, hb, p, gen⟩ := exists_hull h c b
  exact ⟨H, hd, s, height_bound h c hd s hs card hm e a d p gen, gen.ordinals, hb⟩
theorem strict_hull_bound (h : IsSuccLimit β) (a : SuccessorData β σ μ)
    (hd : δ < σ) (p : Fin n → Obj β) :
    ∃ (H : Set (Obj β)) (b : Ordinal.{u}), BoundedHull h a H b ∧ δ < b ∧ ∀ i, p i ∈ H := by
  let x := point h (hd.trans a.card.1)
  let r : Fin 4 → Obj β :=
    ![point h a.previous.1, point h a.card.1, ⟨unpairGraph σ, unpairGraph_mem_S h a.card.1⟩, x]
  let d := Fin.append r p
  have lim := a.previous.isSuccLimit h a.infinite
  have cl : ClosedPairs μ := fun _ _ => code_lt_cardinal h a.previous a.infinite
  obtain ⟨H, hu, s, hh, seed, const⟩ := small_at h
    (pairingCodes h lim a.previous.1.le cl) a.bound a.card a.smaller d
  have hr (i : Fin 4) : r i ∈ H := by
    simpa only [d, Fin.append_left] using const (Fin.castAdd n i)
  have hp (i : Fin n) : p i ∈ H := by
    simpa only [d, Fin.append_right] using const (Fin.natAdd 4 i)
  obtain ⟨b, t⟩ := BoundedHull.mk_of_cut h a hu s hh (hr 0) seed (hr 1) (hr 2)
  exact ⟨H, b, t, (cut_point h _).mp ((t.cut x).mpr ⟨(cut_point h _).mpr hd, hr 3⟩), hp⟩

end
end OrdinalRecursion.Splitting.Prediction
