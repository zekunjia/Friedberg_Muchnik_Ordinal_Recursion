module

public import Friedberg_Muchnik_Ordinal_Recursion.Approximates.Stages
public import Friedberg_Muchnik_Ordinal_Recursion.Definability.NormalForm
public import Friedberg_Muchnik_Ordinal_Recursion.Names.Total

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal

universe u

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {R E : Obj β → Obj β → Prop} {F : Obj β → Obj β → Obj β → Prop}

namespace Approximates

def Covers (D T : Obj β) : Prop :=
  ∀ x, Mem x D → ∃ i, Cut (sigmaOneCof β) i ∧ Mem (Eval.pair x i) T

theorem covers_bounded (h : IsSuccLimit β) (l : CofBelow β) {D T : Γ → Obj β}
    (hd : Term v D) (ht : Term v T) :
    Bounded Mem v (fun w => Covers (D w) (T w)) := by
  have x := Term.last (v := v)
  let c' := point h (l.1.trans_le (projectum_le h))
  exact hd.simple.ball ((Term.param c').simple.bex
    ((Eval.simple_pair x.lift.simple Term.last.simple).mem ht.lift.lift.simple))

theorem covered_iff (e : Approximates R F) {a D T : Obj β} (t : Table F a D T)
    {x : Obj β} (hx : Mem x D) :
    (∃ i, Cut (sigmaOneCof β) i ∧ Mem (Eval.pair x i) T) ↔ R a x := by
  rw [e.exact_union]
  constructor
  · rintro ⟨i, _, hm⟩
    obtain ⟨y, j, he, _, _, A, ha, hy⟩ := (t _).mp hm
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp he
    exact ⟨_, A, ha, hy⟩
  · rintro ⟨i, A, ha, hm⟩
    have hi := e.domain _ _ _ ha
    exact ⟨i, hi, (t _).mpr ⟨_, _, rfl, hx, hi, A, ha, hm⟩⟩

theorem covers_iff (e : Approximates R F) {a D T : Obj β} (t : Table F a D T) :
    Covers D T ↔ ∀ x, Mem x D → R a x :=
  forall_congr' fun _ => forall_congr' fun hx => e.covered_iff t hx

def Accept (R : Obj β → Obj β → Prop) (F : Obj β → Obj β → Obj β → Prop)
    (a w : Obj β) : Prop :=
  ∃ n T, Eval.pair n T = w ∧ Cut (projectum β) n ∧ ¬ R a n ∧ Table F a n T ∧ Covers n T

theorem native_bad (h : IsSuccLimit β) (l : CofBelow β) (e : Approximates R F)
    (nr : Native2 Mem R) : Native2 Mem (fun a w => ¬ Accept R F a w) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have a := @Term.coord (Obj β) 1 0
  have n := Term.last (v := coords (α := Obj β) 1)
  have bad := (SigmaOne.matrix (Bounded.cut h (projectum_le h) n.lift).neg).disj
    ((nr.apply a.lift.lift n.lift).disj
      ((e.table_rejection h l a.lift.lift n.lift .last).disj
        (.matrix (covers_bounded h l n.lift .last).neg)))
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

theorem accept_unique (h : IsSuccLimit β) (e : Approximates R F) {a w w' : Obj β}
    (s : Accept R F a w) (s' : Accept R F a w') : w = w' := by
  obtain ⟨n, T, rfl, cn, hn, ht, hc⟩ := s
  obtain ⟨m, U, rfl, cm, hm, hu, hd⟩ := s'
  have eq : n = m := by
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) n).mp cn
    obtain ⟨j, hj, rfl⟩ := (cut_iff h (projectum_le h) m).mp cm
    refine (point_eq h _ _).mpr (le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_))
    · intro lt
      exact hm ((e.covers_iff ht).mp hc _ ((point_mem h _ _).mpr lt))
    · intro lt
      exact hn ((e.covers_iff hu).mp hd _ ((point_mem h _ _).mpr lt))
  subst m
  exact congrArg _ (ht.unique hu)

theorem accept_exists (h : IsSuccLimit β) (l : CofBelow β) (e : Approximates R F)
    {a : Obj β} (hn : ∃ n, Cut (projectum β) n ∧ ¬ R a n) : ∃ w, Accept R F a w := by
  let S := {i : Ordinal.{u} | ∃ hi : i < projectum β,
    ¬ R a (point h (hi.trans_le (projectum_le h)))}
  have ne : S.Nonempty := by
    obtain ⟨n, cn, hn⟩ := hn
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) n).mp cn
    exact ⟨i, hi, hn⟩
  obtain ⟨hi, no⟩ := csInf_mem ne
  obtain ⟨T, ht⟩ := e.table_ordinal h l hi a
  refine ⟨_, _, T, rfl, (cut_point h _).mpr hi, no, ht, (e.covers_iff ht).mpr ?_⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := (cut_iff h (hi.le.trans (projectum_le h)) x).mp hx
  by_contra bad
  exact hj.not_ge (csInf_le (s := S) ⟨0, fun _ _ => zero_le⟩ ⟨hj.trans hi, bad⟩)

end Approximates

theorem Native2.certificateWith (h : IsSuccLimit β) (l : CofBelow β) (n : Native2 Mem R)
    (nE : Native2 Mem E) (lst : ListsLevel (projectum β) E) (tot : TotalOn (projectum β) E) :
    ∃ B : Obj β → Obj β → Prop, Native2 Mem B ∧
      (∀ x, (∃ y, ¬ R x y) → ∃! w, ¬ B x w) ∧
      ∀ x w, ¬ B x w → ∃ i t y, w = Eval.pair i t ∧ E i y ∧ ¬ R x y := by
  let Q := fun x i => ∃ y, E i y ∧ R x y
  have nq : Native2 Mem Q := by
    have t := @Term.coord (Obj β) 2
    exact ((nE.apply (t 1).lift .last).conj (n.apply (t 0).lift .last)).ex
  obtain ⟨F, e⟩ := native_stages h nq
  refine ⟨_, e.native_bad h l nq, ?_, ?_⟩
  · rintro x ⟨y, hy⟩
    obtain ⟨i, hi⟩ := lst.onto y
    have no : ¬ Q x i := by
      rintro ⟨z, hz, bad⟩
      exact hy (lst.single i z y hz hi ▸ bad)
    obtain ⟨w, hw⟩ := e.accept_exists h l ⟨i, lst.domain _ _ hi, no⟩
    exact ⟨w, not_not.mpr hw, fun _ u => e.accept_unique h (not_not.mp u) hw⟩
  · intro x w hw
    obtain ⟨i, T, rfl, ci, no, _⟩ := not_not.mp hw
    obtain ⟨y, hy, _⟩ := tot i ci
    exact ⟨i, T, y, rfl, hy, fun r => no ⟨y, hy, r⟩⟩

theorem Native2.certificate (h : IsSuccLimit β) (l : CofBelow β) (n : Native2 Mem R) :
    ∃ B E : Obj β → Obj β → Prop, Native2 Mem B ∧ Native2 Mem E ∧
      ListsLevel (projectum β) E ∧ TotalOn (projectum β) E ∧
      (∀ x, (∃ y, ¬ R x y) → ∃! w, ¬ B x w) ∧
      ∀ x w, ¬ B x w → ∃ i t y, w = Eval.pair i t ∧ E i y ∧ ¬ R x y := by
  obtain ⟨G, nG, lst, tot⟩ := Names.total h l.1.le
  obtain ⟨B, nB, c, d⟩ := n.certificateWith h l nG lst tot
  exact ⟨B, G, nB, nG, lst, tot, c, d⟩

theorem StrictPredicate.certificate (h : IsSuccLimit β) (l : CofBelow β)
    {P : Obj β → Prop} (hp : StrictPredicate Mem P) :
    ∃ B : Obj β → Obj β → Prop, Native2 Mem B ∧
      (∀ x, P x → ∃! w, ¬ B x w) ∧ ∀ x w, ¬ B x w → P x := by
  obtain ⟨R, n, he⟩ := hp.rejection h
  obtain ⟨B, _, nb, _, _, _, c, d⟩ := n.certificate h l
  refine ⟨B, nb, fun x hx => c x ((he x).mp hx), ?_⟩
  intro x w hw
  obtain ⟨_, _, y, _, _, hy⟩ := d x w hw
  exact (he x).mpr ⟨y, hy⟩

theorem Native2.choose_outside (h : IsSuccLimit β) (l : CofBelow β) (n : Native2 Mem R) :
    ∃ F : Obj β → Obj β → Prop, StrictGraph Mem F ∧
      (∀ x y, F x y → ¬ R x y) ∧
      (∀ x y z, F x y → F x z → y = z) ∧
      ∀ x, (∃ y, ¬ R x y) → ∃ y, F x y := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨B, G, nb, ng, lst, _, c, d⟩ := n.certificate h l
  let P := fun x y => ∃ w i t, ¬ B x w ∧ w = Eval.pair i t ∧ G i y
  have sub : ∀ x y, P x y → ¬ R x y := by
    rintro x y ⟨w, i, t, hw, e, hy⟩
    obtain ⟨j, u, z, e', hz, no⟩ := d x w hw
    obtain ⟨rfl, _⟩ := Eval.pair_eq.mp (e.symm.trans e')
    exact lst.single _ _ _ hz hy ▸ no
  refine ⟨P, ?_, sub, ?_, ?_⟩
  · have a := @Term.coord (Obj β) 2
    have w := Term.last (v := coords (α := Obj β) 2)
    have i := Term.last (v := Bind (coords (α := Obj β) 2))
    have b := SigmaTwo.rejection (nb.apply (a 0).lift.lift.lift w.lift.lift)
    have e := w.lift.lift.simple.eq (Eval.simple_pair i.lift.simple Term.last.simple)
    exact (b.conj ((SigmaOne.matrix e).strict.conj
      (ng.apply i.lift (a 1).lift.lift.lift).strict)).ex.ex.ex
  · intro x y z py pz
    have uq := c x ⟨y, sub _ _ py⟩
    obtain ⟨w, i, t, hw, e, hy⟩ := py
    obtain ⟨u, j, s, hu, f, hz⟩ := pz
    obtain ⟨rfl, _⟩ := Eval.pair_eq.mp (e.symm.trans ((uq.unique hw hu).trans f))
    exact lst.single _ _ _ hy hz
  · intro x hx
    obtain ⟨w, hw, _⟩ := c x hx
    obtain ⟨i, t, y, e, hy, _⟩ := d x w hw
    exact ⟨y, w, i, t, hw, e, hy⟩

end

end OrdinalRecursion
