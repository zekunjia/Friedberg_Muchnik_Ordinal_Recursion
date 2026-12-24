module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ShortTrace
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HighSelect

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}
open Approximates Eval High
namespace LowSelect

variable {R : Obj β → Obj β → Prop} {F : ObjRel3 β}
theorem reject (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (e : Approximates R F)
    (nr : Native2 Mem R) : Native2 Mem (fun a w => ¬ Accept R F a w) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have a := @Term.coord (Obj β) 1 0
  have n := Term.last (v := coords (α := Obj β) 1)
  let C := point h (l.trans_le (projectum_le h))
  have x := Term.last (v := Bind (Bind (coords (α := Obj β) 1)))
  have u := (n.lift.simple.ball ((Term.param C).simple.bex
    ((simple_pair x.lift.simple Term.last.simple).mem (Term.last (v := Bind (coords 1))).lift.lift.simple)))
  have bad := (SigmaOne.matrix (Bounded.cut h (projectum_le h) n.lift).neg).disj
    ((nr.apply a.lift.lift n.lift).disj
      ((table_reject h l e a.lift.lift n.lift .last).disj
        (.matrix u.neg)))
  have cb := bad.pair_rejection h
  apply (cb.subst (s := coords 2) (f := fun w : Fin 2 → Obj β => (![w 0], w 1)) ?_).congr
  · intro w
    simp only [Accept, not_or, not_not]
    rfl
  · intro _ ht
    cases ht with
    | last => exact .coord 1
    | prev ht =>
      obtain ⟨i, rfl⟩ := ht
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact .coord 0

theorem passed (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (e : Approximates R F)
    {a : Obj β} (hn : ∃ n, Cut (projectum β) n ∧ ¬ R a n) : ∃ w, Accept R F a w := by
  let S := {i : Ordinal.{u} | ∃ hi : i < projectum β,
    ¬ R a (point h (hi.trans_le (projectum_le h)))}
  have ne : S.Nonempty := by
    obtain ⟨n, cn, hn⟩ := hn
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) n).mp cn
    exact ⟨i, hi, hn⟩
  obtain ⟨hi, no⟩ := csInf_mem ne
  have b := hi.trans_le (projectum_le h)
  obtain ⟨G, t⟩ := (InternalTarget.refl h b).table h b b
  have m : Small (point h b) := ⟨_, G, (cut_point h _).mpr hi, t⟩
  obtain ⟨T, ht⟩ := m.table h l e a
  refine ⟨_, _, T, rfl, (cut_point h _).mpr hi, no, ht, (e.covers_iff ht).mpr ?_⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := (cut_iff h (hi.le.trans (projectum_le h)) x).mp hx
  by_contra bad
  exact hj.not_ge (csInf_le (s := S) ⟨0, fun _ _ => zero_le⟩ ⟨hj.trans hi, bad⟩)

end LowSelect

theorem strict_select (h : IsSuccLimit β)
    {T : Obj β → Obj β → Prop} (t : StrictGraph Mem T) :
    ∃ W : Obj β → Obj β → Prop, Native2 Mem (fun x w => ¬ W x w) ∧
      (∀ x w, W x w → T x (fst w)) ∧ (∀ x, (∃ y, T x y) → ∃! w, W x w) := by
  rcases le_or_gt (projectum β) (sigmaOneCof β) with pc|l
  · exact high_select h pc t
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨E, p⟩ := presentation h l.le
  obtain ⟨Q, n, q⟩ := t.rejection h
  let R := fun x i => ∃ z, E i z ∧ Q x (fst z) (snd z)
  have a : Native2 Mem R := by
    have c := @Term.coord (Obj β) 2
    exact ((p.native.apply (c 1).lift .last).conj (n.on_simple (c 0).lift.simple
      (simple_fst Term.last.simple) (simple_snd Term.last.simple))).ex
  obtain ⟨F, e⟩ := native_stages h a
  let pack := fun z w : Obj β => pair (fst z) (pair z w)
  let W := fun x y => y = pack (fst (snd y)) (snd (snd y)) ∧
    E (fst (snd (snd y))) (fst (snd y)) ∧ Accept R F x (snd (snd y))
  refine ⟨W, ?_, ?_, ?_⟩
  · have i := (@Term.coord (Obj β) 2 0).simple
    have y := (@Term.coord (Obj β) 2 1).simple
    have z := simple_fst (simple_snd y)
    have w := simple_snd (simple_snd y)
    have m := (y.eq (simple_pair (simple_fst z) (simple_pair z w))).neg
    exact ((SigmaOne.matrix m).disj ((p.complement.on_simple (simple_fst w) z).disj
      ((LowSelect.reject h l e a).on_simple i w))).congr fun _ => by
        simp only [W, pack, not_and_or]

  · rintro x y ⟨m, d, i, u, r, _, bad, _⟩
    have k := congrArg fst m
    simp only [pack, fst_pair] at k
    rw [k, q]
    refine ⟨snd (fst (snd y)), fun f => bad ⟨_, ?_, f⟩⟩
    rw [← r, fst_pair] at d
    exact d
  intro x m
  have b : ∃ i, Cut (projectum β) i ∧ ¬ R x i := by
    obtain ⟨y, g⟩ := m
    obtain ⟨z, r⟩ := (q x y).mp g
    obtain ⟨i, f⟩ := p.list.onto (pair y z)
    refine ⟨i, p.list.domain _ _ f, ?_⟩
    rintro ⟨w, u, v⟩
    rw [p.list.single _ _ _ u f, fst_pair, snd_pair] at v
    exact r v
  obtain ⟨w, g⟩ := LowSelect.passed h l e b
  have c : Cut (projectum β) (fst w) := by
    obtain ⟨_, _, rfl, d, _⟩ := g
    rwa [fst_pair]
  obtain ⟨z, d, _⟩ := p.total _ c
  refine ⟨pack z w, by simpa only [W, pack, snd_pair, fst_pair, true_and] using And.intro d g,
    fun y ⟨m, b, t⟩ => ?_⟩
  have u := e.accept_unique h t g
  rw [u] at b
  rw [p.list.single _ _ _ b d, u] at m
  exact m

end OrdinalRecursion.Splitting
