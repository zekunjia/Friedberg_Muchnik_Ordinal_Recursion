module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityCancellation
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityDisagreement

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority.Setup

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {low : sigmaOneCof β < projectum β}
  (d : Setup h low) {a b c l u : StrictCofinalityIndex β}
  {k j y t U P i Y p V w r : Obj β}

def Issue (P m : Obj β) :=
  ∃ r H y, d.R r H ∧ Mem (fst (fst m)) r ∧ Cut (tau β) (fst (fst m)) ∧
    Current h H (fst (fst m)) y ∧ Mem (snd (fst m)) y ∧
    d.B.J (snd (fst m)) (pair (oneObj h) (pair (zeroObj h) P)) ∧
    Quiet h H (fst m) ∧ fst m = pair (fst (fst m)) (snd (fst m)) ∧
    fst (snd m) = r ∧ Mark H (snd (snd m))

theorem issue_strict : StrictGraph Mem d.Issue := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let v := coords (α := Obj β) 2
  have p (i : Fin 2) := (@Term.coord (Obj β) 2 i).lift.lift.lift
  have r := (Term.last (v := v)).lift.lift
  have H := (Term.last (v := Bind v)).lift
  have y := Term.last (v := Bind (Bind v))
  have z := (Term.last (v := Bind (Bind (Bind v)))).simple
  have q := simple_fst (p 1).simple
  have k := simple_fst q
  have j := simple_snd q
  have n := (H.simple.bex ((bounded_real h z).conj ((simple_loc z).eq q.lift))).neg
  have o := simple_pair (Term.param (oneObj h)).simple
    (simple_pair (Term.param (zeroObj h)).simple (p 0).simple)
  have g := simple_snd (p 1).simple
  have e := (q.eq (simple_pair k j)).conj
    (((simple_fst g).eq r.simple).conj (mark_test h H.simple (simple_snd g)))
  have a : StrictGraph Mem d.B.J := by
    have c := @Term.coord (Obj β) 2
    exact (SigmaTwo.rejection (d.B.native.apply (c 0).lift (c 1).lift .last)).ex.congr
      fun _ => (d.B.test _ _).symm
  have t := (a.on_simple j o).conj (SigmaOne.matrix (n.conj e)).strict
  have u : Matrix3 (fun i _ _ : Obj β => Cut (tau β) i) := Bounded.cut h (tau_cap h) (.coord 0)
  have g := (SigmaOne.matrix (bounded_current h H.simple k y.simple)).strict
  exact ((d.strict.apply r H).conj ((SigmaOne.matrix (k.mem r.simple)).strict.conj
    ((SigmaOne.matrix (simple_matrix u k k k)).strict.conj
      (g.conj ((SigmaOne.matrix (j.mem y.simple)).strict.conj t))))).ex.ex.ex

noncomputable def region (h : IsSuccLimit β) (low : sigmaOneCof β < projectum β) (m : Obj β) :=
  cone h low (fst (fst m)) (fst (snd m)) (snd (snd m))

theorem region_native : Native2 Mem (fun x y => region h low x = y) := by
  have x := (@Term.coord (Obj β) 2 0).simple
  exact .matrix ((simple_cone h low (simple_fst (simple_fst x)) (simple_fst (simple_snd x))
    (simple_snd (simple_snd x))).eq (Term.coord 1).simple)

theorem positive_diagonal_iff (P : Obj β) :
    positive (diagonal h) P ↔ ∃ m, d.Issue P m ∧
      positive (d.sides false) (region h low m) ∧ positive (d.sides true) (region h low m) := by
  constructor
  · intro p
    obtain ⟨l,j,e,c,y,m,b,f⟩ := d.assign (pair (oneObj h) (pair (zeroObj h) P))
    obtain ⟨s,bound⟩ := d.bound l ((cut_point h _).mp c)
    obtain ⟨r,_,t⟩ := d.current_stable c f
    let a := max (max s r) (next h l)
    have lt : l < a := (next_gt h _).trans_le (le_max_right _ _)
    have u : ¬d.Killed l a := by
      rintro ⟨t,w,j,n,f⟩
      exact bound j n t (((le_max_left s r).trans (le_max_left _ _)).trans w) f
    obtain ⟨x,z⟩ := (d.past a).mark h
    refine ⟨name (pair (obj h l) j) (obj h a) x,?_⟩
    simp only [Issue,name,region,fst_pair,snd_pair]
    refine ⟨⟨_,_,y,d.valid a,(obj_mem h _ _).mpr lt,c,?_,m,e,d.quiet e p l a,trivial,rfl,z⟩,
      d.untouched z u _,d.untouched z u _⟩
    exact t a ((le_max_right _ _).trans (le_max_left _ _))
  · rintro ⟨o,⟨r,H,y,v,m,c,t,u,e,q,locEq,eq,w⟩,x,z⟩
    obtain ⟨a,rfl⟩ := of_cut h v.1
    obtain rfl := d.at_time a v
    obtain ⟨l,g⟩ := of_cut h ((obj_cut h a).of_mem m)
    rw [g] at c m t locEq
    unfold region at x z
    rw [g,eq] at x z
    have no : ¬d.Killed l a := by
      intro kill
      obtain ⟨i,r⟩ := d.cancelled w kill
      cases i
      · exact r x
      exact r z
    by_contra bad
    obtain ⟨v,w,s⟩ := d.fire_of_false e (d.enabled_of_no_kill c t u no) bad
    have av : a ≤ v := le_of_not_gt fun y => q ⟨_, d.present y, w, s.trans locEq.symm⟩
    exact no ⟨v,av,l,le_rfl,w.1,by rw [key,s,fst_pair]⟩

def Test (P N r : Obj β) := d.Issue P r ∧ negative (diagonal h) N

theorem test_strict : Strict3 Mem d.Test := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  exact (d.issue_strict.apply (.coord 0) (.coord 2)).conj
    ((strict_negative (diagonal_native h)).apply (.coord 1))

theorem joint : JointTest (diagonal h) d.sides d.Test (region h low) := by
  intro P N
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨k,u,v⟩ := (d.positive_diagonal_iff P).mp p
    exact ⟨k,⟨u,q⟩,v⟩
  · rintro ⟨k,⟨u,q⟩,v⟩
    exact ⟨(d.positive_diagonal_iff P).mpr ⟨k,u,v⟩,q⟩

theorem split {D : Obj β → Prop} (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) :
    NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (d.sides i)) ∧
      ∀ i, StrictlyBelow D (join h D (d.sides i)) :=
  split_of_projectum_rows h low n m wk (fun _ => d.solution.native _)
    d.test_strict region_native d.joint d.finished_strict d.answers

end OrdinalRecursion.Splitting.LowPriority.Setup
