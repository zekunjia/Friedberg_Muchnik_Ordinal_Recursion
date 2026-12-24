module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Cover
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Regular
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Box

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order High Cover

universe u

variable {β : Ordinal.{u}} {A : Obj β → Prop}

namespace Regularization

def Seen (q : ObjRel3 β) (D N : Obj β) : Prop := ∃ y, Mem y D ∧ q N N y

structure Code (A : Obj β → Prop) where
  native : Native1 Mem A
  j : Obj β → Obj β
  graph : Native2 Mem (fun x y => j x = y)
  inj : Function.Injective j
  below : ∀ x, Cut (projectum β) (j x)
  q : ObjRel3 β
  bounded : Matrix3 q
  spec : ∀ N, Hits A N ↔ ∃ y, q N N y
  E : Obj β
  missing : ∀ D, ∃ N, Mem N E ∧ Hits A N ∧ ¬ Seen q D N

theorem simple_singleton (h : IsSuccLimit β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β} (a : Simple v x) :
    Simple v (fun w => (ops h).singleton (x w)) := by
  have eq : (fun w => (ops h).singleton (x w)) =
      fun w => (RudExpr.sing (.var 0)).evalObj ![x w] := by
    funext w
    apply Subtype.ext
    simp only [ops, RudExpr.evalObj, RudExpr.eval_sing]
    rfl
  rw [eq]
  exact unary _ a

theorem code_exists (h : IsSuccLimit β) (hc : Collection β)
    (a : Native1 Mem A) (nr : ¬ RegularSet A) : Nonempty (Code A) := by
  obtain ⟨H, bad⟩ := not_forall.mp nr
  obtain ⟨j, nj, ij, bj⟩ := projectum_embedding h
  have n : Native2 Mem (fun N _ => Hits A N) := (hits_native a).apply (.coord 0)
  obtain ⟨q, b, s⟩ := n.matrix3 h
  have f : Native2 Mem (fun x y => (ops h).singleton x = y) :=
    .matrix ((simple_singleton h (Term.coord 0).simple).eq (Term.coord 1).simple)
  obtain ⟨E, e⟩ := directImage_exists h hc f H
  refine ⟨⟨a, j, nj, ij, bj, q, b, fun N => s N N, E, fun D => ?_⟩⟩
  by_contra no
  apply bad
  have t := simple_singleton h (@Term.coord (Obj β) 1 0).simple
  have u := (Term.param D).simple.bex (simple_matrix b t.lift t.lift Term.last.simple)
  obtain ⟨T, k⟩ := Bounded.separate (p := fun x => Seen q D ((ops h).singleton x)) u H
  refine ⟨T, fun x => ?_⟩
  rw [k]
  apply and_congr_right
  intro m
  constructor
  · intro ax
    by_contra ns
    exact no ⟨_, (e _).mpr ⟨x, m, rfl⟩, ⟨x, ((ops h).singleton_spec _ _).mpr rfl, ax⟩, ns⟩
  · rintro ⟨y, _, r⟩
    obtain ⟨w, mw, aw⟩ := (s _ _).mpr ⟨y, r⟩
    exact ((ops h).singleton_spec _ _).mp mw ▸ aw

namespace Code

variable (c : Code A)

def Valid (z : Obj β) : Prop :=
  z = Eval.pair (fst z) (snd z) ∧ Included c.E (fst z) ∧ Cut (projectum β) (snd z)

def Record (z N : Obj β) : Prop :=
  c.Valid z ∧ Mem N (fst z) ∧ Mem (c.j N) (snd z) ∧ ¬ Seen c.q (fst z) N

def representative (z : Obj β) : Prop := ∃ N, c.Record z N ∧ Hits A N

theorem valid_bounded (h : IsSuccLimit β) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {z : Γ → Obj β} (hz : Simple v z) : Bounded Mem v (fun w => c.Valid (z w)) := by
  have a := simple_fst hz
  have b := simple_snd hz
  exact (hz.eq (Eval.simple_pair a b)).conj ((bounded_included (Term.param c.E).simple a).conj
    (Long.simple_cut h (projectum_le h) b))

theorem record_both (h : IsSuccLimit β) :
    Native2 Mem c.Record ∧ Native2 Mem (fun z N => ¬ c.Record z N) := by
  have z := @Term.coord (Obj β) 2 0
  have N := @Term.coord (Obj β) 2 1
  have t := c.graph.apply N.lift .last
  have d := (simple_fst z.simple).lift
  have m := d.bex (simple_matrix c.bounded N.lift.lift.simple N.lift.lift.simple Term.last.simple)
  have r := (c.valid_bounded h z.lift.simple).conj ((d.mem_term N.lift).conj
    (((simple_snd z.simple).lift.mem_term .last).conj m.neg))
  constructor
  · refine (t.conj (.matrix r)).ex.congr ?_
    intro w
    refine ⟨?_, fun g => ⟨_, rfl, g⟩⟩
    rintro ⟨k, e, g⟩
    change c.j (w 1) = k at e
    subst k
    exact g
  · refine (t.conj (.matrix r.neg)).ex.congr ?_
    intro w
    refine ⟨?_, fun g => ⟨_, rfl, g⟩⟩
    rintro ⟨k, e, g⟩
    change c.j (w 1) = k at e
    subst k
    exact g

theorem representative_native (h : IsSuccLimit β) : Native1 Mem c.representative :=
  (((c.record_both h).1.apply (Term.coord 0).lift .last).conj
    ((hits_native c.native).apply .last)).ex

theorem below_trace (h : IsSuccLimit β) {ξ : Obj β} (b : Cut (projectum β) ξ) :
    Internal (fun y => Mem y ξ ∧ ∃ N, Hits A N ∧ c.j N = y) := by
  obtain ⟨δ, d, rfl⟩ := (cut_iff h (projectum_le h) ξ).mp b
  exact high_ordinal_trace h d (((hits_native c.native).apply .last).conj
    (c.graph.apply .last (Term.coord 0).lift)).ex

theorem clean_record (h : IsSuccLimit β) (hc : Collection β)
    (N : Obj β) (n : negative A N) :
    ∃ z, c.Record z N ∧ ¬ c.representative z := by
  obtain ⟨δ, d, eq⟩ := (cut_iff h (projectum_le h) _).mp (c.below N)
  have e := (projectum_limit h).succ_lt d
  let ξ := point h (e.trans_le (projectum_le h))
  have b : Cut (projectum β) ξ := (cut_point h _).mpr e
  obtain ⟨I, i⟩ := c.below_trace h b
  let R := fun k w => ∃ M, c.j M = k ∧ c.q M M w
  have r : Native2 Mem R := by
    have t := @Term.coord (Obj β) 2
    exact ((c.graph.apply .last (t 0).lift).conj
      (.matrix (c.bounded.apply .last .last (t 1).lift))).ex
  obtain ⟨D, t⟩ := hc R r I (fun k m => by
    obtain ⟨_, M, a, f⟩ := (i k).mpr m
    obtain ⟨w, g⟩ := (c.spec M).mp a
    exact ⟨w, M, f, g⟩)
  let Y := (ops h).union D ((ops h).union c.E ((ops h).singleton N))
  refine ⟨Eval.pair Y ξ, ?_, ?_⟩
  · have empty : ¬ Seen c.q Y N := by
      rintro ⟨w, _, g⟩
      obtain ⟨x, m, a⟩ := (c.spec N).mpr ⟨w, g⟩
      exact n x m a
    have small : Mem (c.j N) ξ := by
      rw [eq]
      exact (point_mem h _ _).mpr (lt_succ δ)
    unfold Record Valid
    rw [fst_pair, snd_pair]
    exact ⟨⟨rfl, fun x m => ((ops h).union_spec _ _ _).mpr
      (.inr (((ops h).union_spec _ _ _).mpr (.inl m))), b⟩,
      ((ops h).union_spec _ _ _).mpr (.inr (((ops h).union_spec _ _ _).mpr
        (.inr (((ops h).singleton_spec _ _).mpr rfl)))), small, empty⟩
  · rintro ⟨M, ⟨_, _, k, no⟩, a⟩
    rw [fst_pair] at no
    rw [snd_pair] at k
    obtain ⟨w, m, L, f, g⟩ := t _ ((i _).mp ⟨k, M, a, rfl⟩)
    obtain rfl := c.inj f
    exact no ⟨w, ((ops h).union_spec _ _ _).mpr (.inl m), g⟩

theorem le_representative (h : IsSuccLimit β) (hc : Collection β) :
    Strong Mem A c.representative := by
  refine (strong_iff_negative h hc c.native (c.representative_native h)).mpr
    ⟨fun N V => ∃ z, c.Record z N ∧ Single Mem V z, ?_, fun N => ?_⟩
  · have t := @Term.coord (Obj β) 2
    exact (((c.record_both h).1.apply .last (t 0).lift).conj
      (.matrix (.single (t 1).lift .last))).ex
  · constructor
    · intro n
      obtain ⟨z, r, no⟩ := c.clean_record h hc N n
      have s := (ops h).singleton_spec
      exact ⟨(ops h).singleton z, ⟨z, r, (s _ _).mpr rfl, fun y => (s y z).mp⟩,
        fun y m => ((s y z).mp m).symm ▸ no⟩
    · rintro ⟨V, ⟨z, r, m, _⟩, n⟩ x hx a
      exact n z m ⟨N, r, x, hx, a⟩

def Bounds (P D : Obj β) : Prop := ∀ z, Mem z P → Included (fst z) D

theorem bounds_exists (hc : Collection β) (P : Obj β) : ∃ D, Bounds P D := by
  have n : Native2 (@Mem β) (fun z y => fst z = y) :=
    .matrix ((simple_fst (Term.coord 0).simple).eq (Term.coord 1).simple)
  obtain ⟨T, g⟩ := hc _ n P (fun z _ => ⟨_, rfl⟩)
  refine ⟨⟨T.val.sUnion, (S_rudClosed β).sUnion T.property⟩, fun z m x a => ?_⟩
  obtain ⟨_, u, rfl⟩ := g z m
  exact ZFSet.mem_sUnion.mpr ⟨_, u, a⟩

def Occurs (P x : Obj β) := ∃ z, Mem z P ∧ ∃ N, c.Record z N ∧ Mem x N

theorem occurs_native (h : IsSuccLimit β) : Native2 Mem c.Occurs := by
  have t := @Term.coord (Obj β) 2
  have z := Term.last (v := coords (α := Obj β) 2)
  exact ((SigmaOne.matrix (.mem z (t 0).lift)).conj
    (((c.record_both h).1.apply z.lift .last).conj (.matrix (.mem (t 1).lift.lift .last))).ex).ex

theorem occurs_internal (h : IsSuccLimit β) (hc : Collection β)
    {P D : Obj β} (a : Bounds P D) : Internal (c.Occurs P) := by
  let : Nonempty (Obj β) := ⟨P⟩
  let U : Obj β := ⟨D.val.sUnion, (S_rudClosed β).sUnion D.property⟩
  let F := fun x => ∀ z, Mem z P → ∀ N, Mem N D → ¬ c.Record z N ∨ ¬ Mem x N
  have r : Native1 Mem F := by
    have z := Term.last (v := coords (α := Obj β) 1)
    have x := @Term.coord (Obj β) 1 0
    exact bounded_forall h hc (.param P) (bounded_forall h hc (.param D)
      (((c.record_both h).2.apply z.lift .last).disj (.matrix (.neg (.mem x.lift.lift .last)))))
  have e (x : Obj β) : c.Occurs P x ↔ ¬ F x := by
    constructor
    · rintro ⟨z, m, N, k, t⟩ f
      exact (f z m N (a z m N k.2.1)).elim (fun v => v k) (fun v => v t)
    · intro g
      by_contra no
      exact g fun z m N _ => or_iff_not_imp_left.mpr fun k t =>
        no ⟨z, m, N, not_not.mp k, t⟩
  obtain ⟨V, v⟩ := trace_of_complement h (P := U) (A := c.Occurs P)
    (fun _ n => hc _ n U) ((c.occurs_native h).apply (.param P) (.coord 0)) r (fun x _ => e x)
  refine ⟨V, fun x => ?_⟩
  rw [← v]
  refine ⟨fun k => ⟨?_, k⟩, And.right⟩
  obtain ⟨z, m, N, t, y⟩ := k
  exact ZFSet.mem_sUnion.mpr ⟨N.val, a z m N t.2.1, y⟩

theorem representative_le (h : IsSuccLimit β) (hc : Collection β) :
    Strong Mem c.representative A := by
  let R := fun P V => ∃ D, Bounds P D ∧
    ∀ z, Mem z P → ∀ N, Mem N D → ¬ c.Record z N ∨ Included N V
  refine (strong_iff_negative h hc (c.representative_native h) c.native).mpr ⟨R, ?_, ?_⟩
  · let : Nonempty (Obj β) := ⟨c.E⟩
    have P := (@Term.coord (Obj β) 2 0).lift
    have V := (@Term.coord (Obj β) 2 1).lift.lift.lift
    have D := Term.last (v := coords (α := Obj β) 2)
    have z := Term.last (v := Bind (coords (α := Obj β) 2))
    have b := Bounded.ball P (bounded_included (simple_fst z.simple) D.lift.simple)
    have g := ((c.record_both h).2.apply z.lift .last).disj
      (.matrix (bounded_included Term.last.simple V.simple))
    exact ((SigmaOne.matrix b).conj
      (bounded_forall h hc P (bounded_forall h hc D.lift g))).ex
  · intro P
    constructor
    · intro n
      obtain ⟨D, b⟩ := bounds_exists hc P
      obtain ⟨V, v⟩ := c.occurs_internal h hc b
      refine ⟨V, ⟨D, b, ?_⟩, ?_⟩
      · intro z m N _
        exact or_iff_not_imp_left.mpr fun t x hx => (v x).mp ⟨z, m, N, not_not.mp t, hx⟩
      · intro x m a
        obtain ⟨z, v, N, t, k⟩ := (v x).mpr m
        exact n z v ⟨N, t, x, k, a⟩
    · rintro ⟨V, ⟨D, b, t⟩, n⟩ z m ⟨N, r, x, k, a⟩
      have i := (t z m N (b z m N r.2.1)).resolve_left (not_not.mpr r)
      exact n x (i x k) a

theorem regular (h : IsSuccLimit β) (hc : Collection β) : RegularSet c.representative := by
  intro P
  let : Nonempty (Obj β) := ⟨P⟩
  obtain ⟨D, b⟩ := bounds_exists hc P
  obtain ⟨N, m, hit, no⟩ := c.missing D
  obtain ⟨I, i⟩ := c.below_trace h (c.below N)
  let F := fun z => ¬ c.Valid z ∨ ¬ Mem (c.j N) (snd z) ∧
    ∀ M, Mem M D → ¬ c.Record z M ∨ ∃ y, c.j M = y ∧ ¬ Mem y I
  have f : Native1 Mem F := by
    have z := @Term.coord (Obj β) 1 0
    have M := Term.last (v := coords (α := Obj β) 1)
    have t := ((c.graph.apply M.lift .last).conj (.matrix (.neg (.mem .last (.param I))))).ex
    have u := bounded_forall h hc (.param D) (((c.record_both h).2.apply z.lift .last).disj t)
    have a := ((Term.param (c.j N)).simple.mem (simple_snd z.simple)).neg
    exact (SigmaOne.matrix (c.valid_bounded h z.simple).neg).disj ((SigmaOne.matrix a).conj u)
  refine trace_of_complement h (fun _ n => hc _ n P) (c.representative_native h) f ?_
  intro z hz
  constructor
  · rintro ⟨M, t, a⟩ (u | ⟨l, g⟩)
    · exact u t.1
    · have lt : Mem (c.j M) (c.j N) := by
        obtain ⟨δ, hd, e⟩ := (cut_iff h (projectum_le h) _).mp (c.below N)
        obtain ⟨γ, hg, k⟩ := (cut_iff h (projectum_le h) _).mp t.1.2.2
        have q : Mem (c.j M) (snd z) := t.2.2.1
        rw [e, k, point_mem] at l
        rw [k] at q
        rw [e]
        exact Ordinal.toZFSet_subset_toZFSet_iff.mpr (le_of_not_gt l) q
      obtain ⟨y, eq, ni⟩ := (g M (b z hz M t.2.1)).resolve_left (not_not.mpr t)
      exact ni ((i _).mp ⟨eq ▸ lt, M, a, eq⟩)
  · intro nf
    by_contra out
    apply nf
    by_cases v : c.Valid z
    · refine .inr ⟨?_, ?_⟩
      · intro large
        refine out ⟨N, ⟨v, v.2.1 N m, large, ?_⟩, hit⟩
        rintro ⟨y, hy, q⟩
        exact no ⟨y, b z hz y hy, q⟩
      · intro M _
        by_cases t : c.Record z M
        · refine .inr ⟨_, rfl, ?_⟩
          intro mi
          obtain ⟨_, L, a, eq⟩ := (i _).mpr mi
          exact out ⟨M, t, c.inj eq ▸ a⟩
        · exact .inl t
    · exact .inl v

end Code

end Regularization

/-- Under Σ₁-Collection every β-r.e. set has a regular β-r.e. representative
of its strong degree. -/
theorem regular_representative (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (a : Native1 Mem A) : ∃ B, Native1 Mem B ∧ RegularSet B ∧ SameDegree A B := by
  by_cases reg : RegularSet A
  · exact ⟨A, a, reg, Strong.refl _ _, Strong.refl _ _⟩
  · have k := (collection_iff h).mpr hc
    obtain ⟨c⟩ := Regularization.code_exists h k a reg
    exact ⟨c.representative, c.representative_native h, c.regular h k,
      c.le_representative h k, c.representative_le h k⟩

end OrdinalRecursion.Splitting
