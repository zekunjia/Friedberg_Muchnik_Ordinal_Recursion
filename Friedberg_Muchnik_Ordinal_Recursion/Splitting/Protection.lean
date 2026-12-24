module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ActionTimes
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order ZFSet

universe u

variable {β μ : Ordinal.{u}} {h : IsSuccLimit β} {R : ObjRel3 β}
  {A B : Obj β → Prop} {X : Bool → Obj β → Prop} {r : Records β}
  {b : Obj β → Obj β} {y : Bool → Obj β → Obj β} {u s t x : Obj β} {i : Bool}

theorem approx_exists (h : IsSuccLimit β) (hc : sigmaOneCof β = β) {A : Obj β → Prop}
    (a : Native1 Mem A) : ∃ f, Approx A f := by
  classical
  obtain ⟨F, g⟩ := Tame.stages h a
  have e (s) (m : Cut β s) := g.total s (hc.symm ▸ m)
  let f := fun s => if m : Cut β s then (e s m).choose else zeroObj h
  have t (s) (m : Cut β s) : F s (f s) := by
    rw [show f s = (e s m).choose from dite_eq_left m]
    exact (e s m).choose_spec.1
  have d (s V) (k : F s V) : Cut β s := widen hc.le (g.domain _ _ k)
  have q (s V) : F s V ↔ Cut β s ∧ f s = V :=
    ⟨fun m => ⟨d _ _ m, (e _ (d _ _ m)).unique (t _ (d _ _ m)) m⟩, fun ⟨m, v⟩ => v ▸ t _ m⟩
  refine ⟨f, SigmaOne.congr g.native (fun w => q (w 0) (w 1)), ?_, ?_⟩
  · intro s t' ct m z a
    exact g.increasing _ _ _ _ (t s (ct.of_mem m)) (t t' ct) m a
  · intro x
    rw [g.cover]
    constructor
    · rintro ⟨s, V, k, a⟩
      obtain ⟨cs, rfl⟩ := (q s V).1 k
      exact ⟨s, cs, a⟩
    · exact fun ⟨s, cs, m⟩ => ⟨s, f s, t s cs, m⟩

variable (g : Run h μ R A B X r b y)
include g

theorem Run.prior_supports (hc : Collection β) (prior : BoundedTimes (Prior r i u)) :
    ∃ P, ∀ j v k a M W, Earlier j v i u → r j v k a M W → Included W P := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  obtain ⟨d, hd, bd⟩ := prior
  let L := fun j a W => ∃ v k M, r j v k a M W
  have n (j) : Native2 Mem (L j) := by
    have c (k : Fin 2) := (@Term.coord (Obj β) 2 k).lift.lift.lift
    have v := (Term.last (v := coords (α := Obj β) 2)).lift.lift
    have k := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
    exact ((g.native j).apply v k (c 0) .last (c 1)).ex.ex.ex
  let E := fun a W => (Cut β a ∧ ∀ j v, ¬ At r j v a) ∨ ∃ j, L j a W
  have ne : Native2 Mem E := by
    have c : Native2 Mem (fun a W => ∃ j, L j a W) :=
      (SigmaOne.disj (n false) (n true)).congr fun _ => by simp only [Bool.exists_bool]
    exact (g.idle.apply (.coord 0)).disj c
  have tot (a) (m : Mem a (point h hd)) : ∃ W, E a W := by
    by_cases p : ∃ j v, At r j v a
    · obtain ⟨j, v, k, M, W, f⟩ := p
      exact ⟨W, .inr ⟨j, v, k, M, f⟩⟩
    · exact ⟨zeroObj h, .inl ⟨widen hd.le m, fun j v e => p ⟨j, v, e⟩⟩⟩
  obtain ⟨U, q⟩ := hc _ ne _ tot
  refine ⟨⟨⋃₀ U.val, (S_rudClosed β).sUnion U.property⟩, ?_⟩
  intro j v k a M W e f x hx
  obtain ⟨Z, hz, z⟩ := q a (bd a ⟨j, v, e, k, M, W, f⟩)
  rcases z with ⟨_, idle⟩ | ⟨j', v', k', M', t⟩
  · exact (idle j v ⟨k, M, W, f⟩).elim
  · have eq := (g.unique _ _ _ _ _ _ _ _ _ _ _ f t).2.2.2.2
    exact ZFSet.mem_sUnion.2 ⟨Z.val, hz, show Mem x Z from eq ▸ hx⟩

theorem Run.protects (hc : Collection β) (reg : RegularSet A) (i : Bool) (u : Obj β)
    (prior : BoundedTimes (Prior r i u)) :
    ∃ a < β, ∀ s, Cut β s → ¬ Cut a s → ∀ z e N V, r i u e z N V → (z = s ∨ Mem z s) →
      (∀ x, Mem x V → ¬ Mem x (y i s)) → negative (X i) V := by
  obtain ⟨P, sub⟩ := g.prior_supports hc prior
  obtain ⟨d, hd, m⟩ := (g.side false).stable h hc (g.part.regular h hc reg false) P
  obtain ⟨d', hd', m'⟩ := (g.side true).stable h hc (g.part.regular h hc reg true) P
  refine ⟨max d d', max_lt hd hd', ?_⟩
  intro s cs no z e N V v sz dis x hx xi
  obtain ⟨t, ct, a⟩ := ((g.side i).cover x).1 xi
  rcases Tame.compare ct cs with tlt | rfl | slt
  · exact dis x hx ((g.side i).mono t s cs tlt x a)
  · exact dis x hx a
  obtain ⟨j, w, k, u', M, W, q, early, act, hq, aq, m0, m1⟩ :=
    g.injury _ _ _ _ _ _ v s sz dis t ct slt ⟨x, hx, a⟩
  have qp := sub j w k u' M W early act q hq
  rcases (g.part.cover q).1 aq with l | r'
  · exact m0 ((m s cs (fun c => no (widen (le_max_left _ _) c)) q qp).1 l)
  · exact m1 ((m' s cs (fun c => no (widen (le_max_right _ _) c)) q qp).1 r')

def Cause (r : Records β) (i : Bool) (u e s W Z : Obj β) :=
  ∃ t N V, Mem t s ∧ r i u e t N V ∧ (∃ x, Mem x N ∧ Mem x W) ∧
    ∀ x, Mem x V → ¬ Mem x Z

theorem Run.cause_native (i : Bool) (u : Obj β) : Native4 Mem (Cause r i u) := by
  have c (j : Fin 4) := (@Term.coord (Obj β) 4 j).lift.lift.lift
  have t := (Term.last (v := coords (α := Obj β) 4)).lift.lift
  have a := (Term.last (v := Bind (coords (α := Obj β) 4))).lift
  have z := Term.last (v := Bind (Bind (coords (α := Obj β) 4)))
  have hit := a.simple.bex (Bounded.mem .last (c 2).lift)
  have safe := z.simple.ball (Bounded.mem .last (c 3).lift).neg
  exact ((SigmaOne.matrix (.mem t (c 1))).conj
    (((g.native i).apply (.param u) (c 0) t a z).conj (.matrix (hit.conj safe)))).ex.ex.ex

theorem Run.suspended_native (i : Bool) (u : Obj β) :
    Native2 Mem (fun e s => Cut β s ∧ Suspended r b y i u e s) := by
  have c (j : Fin 2) := (@Term.coord (Obj β) 2 j).lift.lift
  have T := (Term.last (v := coords (α := Obj β) 2)).lift
  have N := Term.last (v := Bind (coords (α := Obj β) 2))
  have b1 := g.target.native.apply (c 1) T
  have b2 := (g.side i).native.apply (c 1) N
  apply (b1.conj (b2.conj ((g.cause_native i u).apply (c 0) (c 1) T N))).ex.ex.congr
  intro w
  change (∃ U V, (Cut β (w 1) ∧ b (w 1) = U) ∧ (Cut β (w 1) ∧ y i (w 1) = V) ∧
    Cause r i u (w 0) (w 1) U V) ↔ _
  constructor
  · rintro ⟨_, _, ⟨a, rfl⟩, ⟨_, rfl⟩, z⟩
    exact ⟨a, z⟩
  · exact fun ⟨a, z⟩ => ⟨_, _, ⟨a, rfl⟩, ⟨a, rfl⟩, z⟩

end OrdinalRecursion.Splitting.Avoid
