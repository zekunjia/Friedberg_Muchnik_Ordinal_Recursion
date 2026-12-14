module

public import Friedberg_Muchnik_Ordinal_Recursion.Approximates.Certificate
public import Friedberg_Muchnik_Ordinal_Recursion.Definability.StrictLanguage
public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.Reflection

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet Hull MatrixTest GeneratedHull

universe u

variable {β μ : Ordinal.{u}} {n m : ℕ} {H : Set (Obj β)}
  {P : Obj β → Obj β → Prop}

namespace StrictHull

structure Unary (P : Obj β → Obj β → Prop) : Prop where
  strict : StrictGraph Mem P
  single : ∀ x y z, P x y → P x z → y = z

def instructions (p : Unary P) (a : Fin n → Obj β) : StrictLanguage β (8+n) where
  call := Extra P a
  strict := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [extra_left]
      cases j using Fin.cases with
      | zero => exact p.strict.apply (.coord 0) (.coord 2)
      | succ k =>
        have t := @Term.coord (Obj β) 3
        exact (SigmaOne.matrix ((Eval.simple_binary (FamilyBasis.basisExpr k)
          (t 0).simple (t 1).simple).eq (t 2).simple)).strict
    · rw [extra_right]
      exact (SigmaOne.matrix (.eq (.param (a j)) (.coord 2))).strict
  unique := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [extra_left]
      cases j using Fin.cases with
      | zero => exact fun x _ y z => p.single x y z
      | succ _ => exact fun _ _ _ _ s t => s.symm.trans t
    · rw [extra_right]
      exact fun _ _ _ _ s t => s.symm.trans t

structure Generated (μ : Ordinal.{u}) (P : Obj β → Obj β → Prop)
    (a : Fin n → Obj β) (H : Set (Obj β)) : Prop where
  ordinals : ∀ z, Cut μ z → z ∈ H
  constants : ∀ i, a i ∈ H
  basis : BasisClosed H
  select : ∀ x y, x ∈ H → P x y → y ∈ H
  least : ∀ K : Set (Obj β), (∀ z, Cut μ z → z ∈ K) →
    (∀ i, a i ∈ K) → BasisClosed K → (∀ x y, x ∈ K → P x y → y ∈ K) → H ⊆ K

theorem generate (h : IsSuccLimit β) (c : OrdinalCodes β μ) (p : Unary P) (a : Fin n → Obj β) :
    ∃ E, StrictGraph Mem E ∧ (∀ k x, E k x → Cut μ k) ∧
      (∀ k x y, E k x → E k y → x = y) ∧ Generated μ P a {z | ∃ k, E k z} := by
  obtain ⟨E, e⟩ := (instructions p a).listing h c
  let H := {z | ∃ k, E k z}
  have closed (i : Fin (8+n)) (x y z) (hx : x ∈ H) (hy : y ∈ H)
      (t : Extra P a i x y z) : z ∈ H := e.closed i x y z hx hy t
  refine ⟨E, e.strict, e.domain, e.single, e.leaf, ?_, ?_, ?_, ?_⟩
  · intro i
    have u : Eval.tag h 0 ∈ H := e.leaf _ (Language.tag_small h c 0)
    apply closed (Fin.natAdd 8 i) _ _ _ u u
    rw [extra_right]
  · intro i x y hx hy
    apply closed (Fin.castAdd n i.succ) _ _ _ hx hy
    rw [extra_left]
    rfl
  · intro x y hx t
    apply closed (Fin.castAdd n 0) _ _ _ hx hx
    rw [extra_left]
    exact t
  · rintro K seed const basis step z ⟨k, hk⟩
    refine e.least K seed ?_ k z hk
    intro i
    change ∀ x y z, x ∈ K → y ∈ K → Extra P a i x y z → z ∈ K
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [extra_left]
      intro x y z hx hy t
      cases j using Fin.cases with
      | zero => exact step x z hx t
      | succ j =>
        change Eval.op j x y = z at t
        exact t ▸ basis j x y hx hy
    · rw [extra_right]
      rintro _ _ _ _ _ rfl
      exact const j

def Choice (e : RudExpr (n + 3)) (a : Fin n → Obj β) (x y : Obj β) : Prop :=
  Succeeds e a (Eval.pair x y)

private theorem native_pair (p : Native2 Mem P) :
    SigmaOne Mem (Bind (coords 2)) (fun w => P (Eval.pair (w.1 0) (w.1 1)) w.2) := by
  have t := @Term.coord (Obj β) 2
  refine SigmaOne.subst_simple p
    (f := fun w : (Fin 2 → Obj β) × Obj β => ![Eval.pair (w.1 0) (w.1 1), w.2]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Eval.simple_pair (t 0).lift.simple (t 1).lift.simple
  · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact Term.last.simple

theorem choice_strict (h : IsSuccLimit β) (e : RudExpr (n + 3)) (a : Fin n → Obj β) :
    StrictGraph Mem (Choice e a) := by
  exact (SigmaTwo.rejection (native_pair (MatrixTest.native h e a))).ex

theorem represent_choice (h : IsSuccLimit β) (p : StrictGraph Mem P) :
    ∃ (m : ℕ) (e : RudExpr (m + 3)) (a : Fin m → Obj β), P = Choice e a := by
  obtain ⟨R, nR, eq⟩ := p.rejection h
  let T := fun t z => ∃ x y, t = Eval.pair x y ∧ R x y z
  have nT : Native2 Mem T := by
    have t := @Term.coord (Obj β) 2
    have x := Term.last (v := coords (α := Obj β) 2)
    have b := (t 0).lift.lift.simple.eq (Eval.simple_pair x.lift.simple Term.last.simple)
    exact ((SigmaOne.matrix b).conj (nR.apply x.lift .last (t 1).lift.lift)).ex.ex
  obtain ⟨m, e, a, g⟩ := represent h nT
  refine ⟨m, e, a, ?_⟩
  funext x y
  apply propext
  change P x y ↔ ∃ z, ¬ Holds e a (Eval.pair x y) z
  rw [eq, ← g]
  refine exists_congr (fun z => not_congr ?_)
  constructor
  · exact fun r => ⟨x, y, rfl, r⟩
  · rintro ⟨x', y', he, r⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp he
    exact r

theorem image_op (h : IsSuccLimit β) (hd : Hull H) (i : Fin 7) (x y : H) :
    hd.imageObj h ⟨Eval.op i x.val y.val, hd.basis i _ _ x.property y.property⟩ =
      Eval.op i (hd.imageObj h x) (hd.imageObj h y) := by
  apply Subtype.ext
  have he := congrArg Subtype.val (hd.projection_op h i x y)
  refine he.trans (congrArg (FamilyBasis.basisExpr i).eval ?_)
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j

theorem image_pair (h : IsSuccLimit β) (hd : Hull H) (x y : H) :
    hd.imageObj h ⟨Eval.pair x.val y.val, hd.basis.pair_mem x.property y.property⟩ =
      Eval.pair (hd.imageObj h x) (hd.imageObj h y) := by
  obtain ⟨z, hz, he⟩ := hd.collapse_binary (.orderedPair (.var 0) (.var 1)) x y
  simp only [RudExpr.eval_orderedPair, RudExpr.eval] at hz he
  have eq : (⟨Eval.pair x.val y.val, hd.basis.pair_mem x.property y.property⟩ : H) = z :=
    Subtype.ext (Subtype.ext hz.symm)
  rw [eq]
  exact Subtype.ext he

theorem Generated.reproduce (h : IsSuccLimit β) (c : OrdinalCodes β μ)
    (hd : Hull H) (s : OutsideClosed h H) (eq : height H = β)
    (e : RudExpr (n + 3)) (a : Fin n → H) (b : Fin m → H)
    (p : Unary (Choice e (fun i => (a i).val)))
    (gen : Generated μ (Choice e (fun i => (a i).val)) (fun i => (b i).val) H) :
    StrictList β μ := by
  let f := hd.imageObj h
  have sur : Function.Surjective f := hd.imageObj_surj h eq
  have tr (x y : H) : Choice e (fun i => (a i).val) x.val y.val ↔
      Choice e (fun i => f (a i)) (f x) (f y) := by
    have t := succeeds_iff h hd s e a
      ⟨Eval.pair x.val y.val, hd.basis.pair_mem x.property y.property⟩ f (fun _ => rfl) sur
    unfold f at t
    rw [image_pair h hd x y] at t
    exact t
  have p' : Unary (Choice e (fun i => f (a i))) := by
    refine ⟨choice_strict h _ _, ?_⟩
    intro x y z
    obtain ⟨i, rfl⟩ := sur x
    obtain ⟨j, rfl⟩ := sur y
    obtain ⟨k, rfl⟩ := sur z
    exact fun t u => congrArg f (Subtype.ext (p.single _ _ _ ((tr i j).mpr t) ((tr i k).mpr u)))
  obtain ⟨E, nE, dom, uq, g⟩ := generate h c p' (fun i => f (b i))
  let K : Set (Obj β) := {x | ∃ hx : x ∈ H, ∃ k, E k (f ⟨x, hx⟩)}
  have sub : H ⊆ K := by
    refine gen.least K ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨i, he⟩ := fixed_base (isOrdinal_toZFSet μ).isTransitive gen.ordinals x hx
      have fx : f ⟨x, i⟩ = x := Subtype.ext he
      exact ⟨i, g.ordinals _ (fx.symm ▸ hx)⟩
    · exact fun i => ⟨(b i).property, g.constants i⟩
    · rintro i x y ⟨hx, ix⟩ ⟨hy, iy⟩
      refine ⟨hd.basis i _ _ hx hy, ?_⟩
      change ∃ k, E k (hd.imageObj h ⟨Eval.op i x y, _⟩)
      rw [image_op h hd i ⟨x, hx⟩ ⟨y, hy⟩]
      exact g.basis i _ _ ix iy
    · rintro x y ⟨hx, ix⟩ t
      have hy := gen.select x y hx t
      exact ⟨hy, g.select _ _ ix ((tr ⟨x, hx⟩ ⟨y, hy⟩).mp t)⟩
  refine ⟨c.bound, E, nE, dom, uq, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := sur x
  obtain ⟨_, hy⟩ := sub y.property
  exact hy

/-- Generate a hull from the ordinals below μ, the parameters of the choice function
and the supplied constants. The generating data allow separate bounds on its height. -/
theorem Generated.exists_hull (h : IsSuccLimit β) (l : CofBelow β) (c : OrdinalCodes β μ)
    (b : Fin m → Obj β) :
    ∃ (H : Set (Obj β)) (k : ℕ) (e : RudExpr (k + 3)) (a : Fin k → H) (d : Fin (k + m) → H),
      Hull H ∧ OutsideClosed h H ∧ (∀ i, b i ∈ H) ∧
      Unary (Choice e (fun i => (a i).val)) ∧
      Generated μ (Choice e (fun i => (a i).val)) (fun i => (d i).val) H := by
  have n : Native2 Mem (SectionOfCode h) := FixedPoint.native h (universalTable_spec h)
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
  exact ⟨H, k, e, (fun i => ⟨_, ha i⟩), (fun i => ⟨_, gen.constants i⟩), hd, s, hb, p, gen⟩

theorem small (h : IsSuccLimit β) (l : CofBelow β) (c : OrdinalCodes β μ)
    (hm : μ < theta β) (b : Fin m → Obj β) :
    ∃ H : Set (Obj β), Hull H ∧ OutsideClosed h H ∧ height H < β ∧
      (∀ z, Cut μ z → z ∈ H) ∧ ∀ i, b i ∈ H := by
  obtain ⟨H, k, e, a, d, hd, s, hb, p, gen⟩ := Generated.exists_hull h l c b
  refine ⟨H, hd, s, (height_le H h).lt_of_ne ?_, gen.ordinals, hb⟩
  intro eq
  exact hm.not_ge (theta_min (gen.reproduce h c hd s eq e a d p))

end StrictHull

end

end OrdinalRecursion
