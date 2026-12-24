module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowFree

@[expose] public section

namespace OrdinalRecursion.Splitting.LowCover

open Ordinal Order Eval High Matched Tame

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {A : Obj β → Prop}
  (D : LowCover A) {i : Bool} {s t L W B U z x : Obj β}

def Early (i : Bool) (x : Obj β) : Prop :=
  A x ∧ ∃ s W, D.V i s W ∧ Mem (D.label x) W ∧ Cut (sigmaOneCof β) s ∧
    ∀ t, Mem t s → ∃ L, D.T t L ∧ ¬ Mem (D.label x) L

include h in
theorem early_native (i : Bool) : Native1 Mem (D.Early i) := by
  let v := coords (α := Obj β) 1
  have x := @Term.coord (Obj β) 1 0
  have y := Term.last (v := v)
  have s := (Term.last (v := Bind v)).lift
  have w := Term.last (v := Bind (Bind v))
  have z := simple_pair y.lift.lift.simple x.lift.lift.lift.simple
  have b := ((D.stages.native.apply (Term.last (v := Bind (Bind (Bind v)))).lift .last).conj
    (.matrix (z.lift.lift.mem Term.last.simple).neg)).ex.forall_below_sigmaOneCof h s
  have a := ((D.colors i).native.apply s w).conj ((SigmaOne.matrix (z.mem w.simple)).conj b)
  apply (D.native.conj ((D.graph.apply x.lift y).conj a.ex.ex).ex).congr
  intro u
  apply and_congr_right
  intro _
  exact ⟨fun ⟨k, e, r⟩ => by change D.j (u 0) = k at e; subst k; exact r,
    fun r => ⟨D.j (u 0), rfl, r⟩⟩

theorem permission (e : D.Early i x) : D.O i x := by
  obtain ⟨_, s, W, v, m, _⟩ := e
  obtain ⟨y, a, q⟩ := ((D.colors i).cover _).mpr ⟨s, W, v, m⟩
  exact (pair_eq.mp q).2.symm ▸ a

theorem present (e : D.Early i x) (u : D.T t L) (w : D.V i t W)
    (m : Mem (D.label x) L) : Mem (D.label x) W := by
  obtain ⟨_, s, B, v, a, c, b⟩ := e
  rcases Tame.compare c (D.stages.domain _ _ u) with r | rfl | r
  · exact (D.colors i).increasing _ _ _ _ v w r a
  · exact ((D.colors i).total _ c).unique v w ▸ a
  · obtain ⟨Y, f, no⟩ := b t r
    exact (no ((D.stages.total _ (D.stages.domain _ _ u)).unique u f ▸ m)).elim

theorem not_free (e : D.Early i x) : ¬ D.Free x := by
  rintro ⟨s, B, ⟨L, U, W, f, u, w, rfl⟩, m⟩
  obtain ⟨p, q⟩ := mem_remove.mp m
  obtain ⟨r, a⟩ := mem_remove.mp p
  cases i
  · exact a (D.present e f u r)
  · exact q (D.present e f w r)

include h in
theorem early_of_not_free (a : A x) (no : ¬ D.Free x) : D.Early false x ∨ D.Early true x := by
  by_cases r : D.R x
  · have m : Tagged (fun x => A x ∧ D.R x) D.j (D.label x) := ⟨x, ⟨a, r⟩, rfl⟩
    obtain ⟨s, B, b, k⟩ := D.stages.first h m
    obtain ⟨⟨L, f, p⟩, y⟩ := (D.stages.fresh_iff b).mp k
    have c := D.stages.domain _ _ f
    have prior (t) (v : Mem t s) : ∃ U, D.T t U ∧ ¬ Mem (D.label x) U := by
      obtain ⟨U, u, _⟩ := D.stages.total _ (earlier v c)
      exact ⟨U, u, fun g => y ⟨t, U, v, u, g⟩⟩
    obtain ⟨U, u, _⟩ := (D.colors false).total _ c
    obtain ⟨W, w, _⟩ := (D.colors true).total _ c
    by_cases l : Mem (D.label x) U
    · exact .inl ⟨a, s, U, u, l, c, prior⟩
    by_cases g : Mem (D.label x) W
    · exact .inr ⟨a, s, W, w, g, c, prior⟩
    exact (no ⟨s, _, ⟨L, U, W, f, u, w, rfl⟩, mem_remove.mpr
      ⟨mem_remove.mpr ⟨p, l⟩, g⟩⟩).elim
  · have aux (i) (o : D.O i x) : D.Early i x := by
      obtain ⟨s, W, f, p⟩ := ((D.colors i).cover (D.label x)).mp ⟨x, o, rfl⟩
      have c := (D.colors i).domain _ _ f
      refine ⟨a, s, W, f, p, c, fun t m => ?_⟩
      obtain ⟨U, u, _⟩ := D.stages.total _ (earlier m c)
      refine ⟨U, u, fun e => r ?_⟩
      simpa only [label, snd_pair] using (D.input u e).1.2
    rcases D.covers x a with k | k | k
    · exact .inl (aux false k)
    · exact .inr (aux true k)
    · exact (r k).elim

include h in
theorem early_partition :
    ∃ Y, Partition (fun x => A x ∧ ¬ D.Free x) Y ∧ ∀ i x, Y i x → D.Early i x := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let R := fun x y => (y = zeroObj h ∧ D.Early false x) ∨ (y = oneObj h ∧ D.Early true x)
  have n : Native2 Mem R :=
    ((SigmaOne.matrix (.eq (.coord 1) (.param (zeroObj h)))).conj
      ((D.early_native h false).apply (.coord 0))).disj
    ((SigmaOne.matrix (.eq (.coord 1) (.param (oneObj h)))).conj
      ((D.early_native h true).apply (.coord 0)))
  obtain ⟨F, nf, sub, fn, dom⟩ := n.uniformize h
  have ok (i x) (f : F x (boolObj h i)) : D.Early i x := by
    cases i
    · exact ((sub x _ f).resolve_right (fun p => zero_ne_one h p.1)).2
    · exact ((sub x _ f).resolve_left (fun p => zero_ne_one h p.1.symm)).2
  refine ⟨fun i x => F x (boolObj h i), ⟨fun i => nf.apply (.coord 0) (.param _), ?_,
    fun x u v => zero_ne_one h (fn x _ _ u v)⟩, ok⟩
  intro x
  constructor
  · rintro ⟨a, no⟩
    have e : ∃ y, R x y := (D.early_of_not_free h a no).elim
      (fun p => ⟨_, .inl ⟨rfl, p⟩⟩) (fun p => ⟨_, .inr ⟨rfl, p⟩⟩)
    obtain ⟨y, f⟩ := dom x e
    rcases sub x y f with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact .inl f
    · exact .inr f
  · rintro (f | f)
    · exact ⟨(ok false x f).1, D.not_free (ok false x f)⟩
    · exact ⟨(ok true x f).1, D.not_free (ok true x f)⟩

end OrdinalRecursion.Splitting.LowCover
