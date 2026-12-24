module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityMethod
import Mathlib.Tactic.FinCases
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Approximation

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority

open Ordinal Order ZFSet High Addresses Single OrderType Pairing Schedule

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {x k k' j j' r r' n y X z i : Obj β}

noncomputable abbrev source := point h (Matched.proper h l)
noncomputable abbrev times := point h ((kappa_spec h).1.trans_lt (Matched.proper h l))

def Cell (x k j r : Obj β) :=
  Cut (kappa β) k ∧ Cut (kappa β) j ∧ Cut (kappa β) r ∧
  ∃ t, Cut (sigmaOneCof β) t ∧ ∃ a, Cut (projectum β) a ∧ Packed h t r a x ∧
    ∃ b, Cut (projectum β) b ∧ ∃ z, Cut (projectum β) z ∧
      Pairing.Reads (projectum β) a b z ∧ Pairing.Reads (projectum β) b k j

variable {h} in
theorem Cell.domain (c : Cell h x k j r) : Domain h (kappa β) x := by
  obtain ⟨_, _, m, t, u, a, p, q, _⟩ := c
  exact ⟨t,u,u,r,m,a,p,q⟩

variable {h} in
theorem Cell.row (c : Cell h x k j r) : Row h (kappa β) x r := by
  obtain ⟨_, _, m, t, u, a, p, q, _⟩ := c
  exact ⟨m,t,u,a,p,q⟩

variable {h} in
theorem unpack {a b t u : Obj β} (m : Packed h t r a x) (n : Packed h u r' b x) :
    r = r' ∧ a = b := by
  obtain ⟨i,_,j,_,p,q,s⟩ := m
  obtain ⟨i',_,j',_,p',q',s'⟩ := n
  obtain rfl := (s.determines s').1
  obtain ⟨rfl,e⟩ := q.determines q'
  exact ⟨(p.determines p').2,e⟩

variable {h} in
theorem row_unique (a : Row h (kappa β) x r) (b : Row h (kappa β) x r') : r = r' := by
  obtain ⟨_,_,_,_,_,u⟩ := a
  obtain ⟨_,_,_,_,_,v⟩ := b
  exact (unpack u v).1

variable {h} in
theorem Cell.unique (c : Cell h x k j r) (d : Cell h x k' j' r') : k = k' ∧ j = j' ∧ r = r' := by
  obtain ⟨_,_,_,_,_,a,_,u,b,_,_,_,v,w⟩ := c
  obtain ⟨_,_,_,_,_,a',_,u',b',_,_,_,v',w'⟩ := d
  obtain ⟨e,rfl⟩ := unpack u u'
  obtain rfl := (v.determines v').1
  exact ⟨(w.determines w').1,(w.determines w').2,e⟩

variable {h} in
theorem Cell.ne_one (c : Cell h x k j r) : x ≠ oneObj h := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,a,_,u,_,t⟩,_⟩ := c
  intro e
  have p : a = succ 0 := toZFSet_injective (u.trans (congrArg Subtype.val e))
  have m : (unpair a).2 = 2 := toZFSet_injective t
  have s := right_le (unpair a).1 (unpair a).2
  rw [code_unpair,m,p,succ_eq_add_one,zero_add] at s
  exact (show (1 : Ordinal.{u}) < 2 from one_lt_two).not_ge s

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d : Γ → Obj β}

include l in
theorem cell_test (x : Simple v a) (k : Simple v b) (j : Simple v c) (r : Simple v d) :
    Bounded Mem v (fun w => Cell h (a w) (b w) (c w) (d w)) := by
  have t := @Term.coord (Obj β) 4
  have p := (Term.param (v := Bind (coords 4)) (source h l)).simple
  have u := Term.last (v := coords (α := Obj β) 4)
  have q := Term.last (v := Bind (coords (α := Obj β) 4))
  have s := Term.last (v := Bind (Bind (coords (α := Obj β) 4)))
  have m := RegularMatch.bounded_packed h l u.lift (t 3).lift.lift q (t 0).lift.lift
  have hp := Matched.proper h l
  have i := bounded_reads h hp q.lift.lift s.lift .last
  have o := bounded_reads h hp s.lift (t 1).lift.lift.lift.lift (t 2).lift.lift.lift.lift
  have g := (Term.param (point h (l.trans hp))).simple.bex
    (p.bex (m.conj (p.lift.bex (p.lift.lift.bex (i.conj o)))))
  have e := (Bounded.cut h (Approximation.cap h) (t 1)).conj
    ((Bounded.cut h (Approximation.cap h) (t 2)).conj
      ((Bounded.cut h (Approximation.cap h) (t 3)).conj g))
  refine e.subst_simple (f := fun w => ![a w,b w,c w,d w]) ?_
  rintro _ ⟨n,rfl⟩
  fin_cases n
  · exact x
  · exact k
  · exact j
  · exact r

end

def Later (n x : Obj β) :=
  ∃ k, Cut (kappa β) k ∧ ∃ j, Cut (kappa β) j ∧ ∃ r, Cut (kappa β) r ∧
    Cell h x k j r ∧ Mem n j

def Enters (k n r x : Obj β) :=
  ∃ u, Cut (kappa β) u ∧ ∃ j, Cut (kappa β) j ∧ ∃ y, Cut (kappa β) y ∧
    Cell h x u j y ∧ ¬Mem k u ∧ ¬Mem n j ∧ ¬Mem y r

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d : Γ → Obj β}

include l in
theorem later_test (n : Simple v a) (x : Simple v b) :
    Bounded Mem v (fun w => Later h (a w) (b w)) := by
  have t := (Term.param (v := v) (times h l)).simple
  have k := (Term.last (v := v)).simple.lift.lift
  have j := (Term.last (v := Bind v)).simple.lift
  exact t.bex (t.lift.bex (t.lift.lift.bex
    ((cell_test h l x.lift.lift.lift k j Term.last.simple).conj (n.lift.lift.lift.mem j))))

include l in
theorem enters_test (k : Simple v a) (n : Simple v b) (r : Simple v c) (x : Simple v d) :
    Bounded Mem v (fun w => Enters h (a w) (b w) (c w) (d w)) := by
  have t := (Term.param (v := v) (times h l)).simple
  have u := (Term.last (v := v)).simple.lift.lift
  have j := (Term.last (v := Bind v)).simple.lift
  have y := (Term.last (v := Bind (Bind v))).simple
  exact t.bex (t.lift.bex (t.lift.lift.bex
    ((cell_test h l x.lift.lift.lift u j y).conj ((k.lift.lift.lift.mem u).neg.conj
      ((n.lift.lift.lift.mem j).neg.conj (y.mem r.lift.lift.lift).neg)))))

end

noncomputable def block (k j r : Obj β) : Obj β :=
  Classical.choose (Bounded.separate (p := fun x => Cell h x k j r)
    (cell_test h l (Term.coord 0).simple (Term.param k).simple (Term.param j).simple
      (Term.param r).simple) (source h l))

noncomputable def tail (n : Obj β) : Obj β :=
  Classical.choose (Bounded.separate (p := Later h n)
    (later_test h l (Term.param n).simple (Term.coord 0).simple) (source h l))

noncomputable def cone (k n r : Obj β) : Obj β :=
  Classical.choose (Bounded.separate (p := Enters h k n r)
    (enters_test h l (Term.param k).simple (Term.param n).simple (Term.param r).simple
      (Term.coord 0).simple) (source h l))

theorem mem_block : Mem x (block h l k j r) ↔ Cell h x k j r := by
  refine (Classical.choose_spec (Bounded.separate (p := fun x => Cell h x k j r)
    (cell_test h l (Term.coord 0).simple (Term.param k).simple (Term.param j).simple
      (Term.param r).simple) (source h l)) x).trans ?_
  exact and_iff_right_of_imp fun c => RegularMatch.within c.domain

theorem mem_tail : Mem x (tail h l n) ↔ Later h n x := by
  refine (Classical.choose_spec (Bounded.separate (p := Later h n)
    (later_test h l (Term.param n).simple (Term.coord 0).simple) (source h l)) x).trans ?_
  exact and_iff_right_of_imp fun ⟨_,_,_,_,_,_,c,_⟩ => RegularMatch.within c.domain

theorem mem_cone : Mem x (cone h l k n r) ↔ Enters h k n r x := by
  refine (Classical.choose_spec (Bounded.separate (p := Enters h k n r)
    (enters_test h l (Term.param k).simple (Term.param n).simple (Term.param r).simple
      (Term.coord 0).simple) (source h l)) x).trans ?_
  exact and_iff_right_of_imp fun ⟨_,_,_,_,_,_,c,_⟩ => RegularMatch.within c.domain

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c : Γ → Obj β}

theorem simple_block (k : Simple v a) (j : Simple v b) (r : Simple v c) :
    Simple v (fun w => block h l (a w) (b w) (c w)) :=
  (Term.param (source h l)).simple.of_filter
    (cell_test h l Term.last.simple k.lift j.lift r.lift)
    (fun _ _ => (mem_block h l).trans
      (and_iff_right_of_imp (fun c => RegularMatch.within c.domain)).symm)

theorem simple_tail (n : Simple v a) : Simple v (fun w => tail h l (a w)) :=
  (Term.param (source h l)).simple.of_filter (later_test h l n.lift Term.last.simple)
    (fun _ _ => (mem_tail h l).trans
      (and_iff_right_of_imp fun ⟨_,_,_,_,_,_,c,_⟩ => RegularMatch.within c.domain).symm)

theorem simple_cone (k : Simple v a) (n : Simple v b) (r : Simple v c) :
    Simple v (fun w => cone h l (a w) (b w) (c w)) :=
  (Term.param (source h l)).simple.of_filter
    (enters_test h l k.lift n.lift r.lift Term.last.simple)
    (fun _ _ => (mem_cone h l).trans
      (and_iff_right_of_imp fun ⟨_,_,_,_,_,_,c,_⟩ => RegularMatch.within c.domain).symm)
end

theorem block_large (D : Size β) {L : ObjRel4 β} (a : Live h (kappa β) L)
    (v : L z i y X) (ck : Cut (kappa β) k) (cj : Cut (kappa β) j) (cr : Cut (kappa β) r) :
    D.big (meet (block h l k j r) X) := by
  have hp := Matched.proper h l
  have hk := (kappa_spec h).1
  have cy := a.time _ _ _ _ v
  obtain ⟨u,p,rfl⟩ := (cut_iff h (Approximation.cap h) k).mp ck
  obtain ⟨b,q,rfl⟩ := (cut_iff h (Approximation.cap h) j).mp cj
  obtain ⟨m,t,rfl⟩ := (cut_iff h (Approximation.cap h) r).mp cr
  obtain ⟨g,w,rfl⟩ := (cut_iff h (sigmaOneCof_le h) y).mp cy
  let s := Pairing.code u b
  have ps : s < projectum β := code_lt_projectum h (p.trans_le hk) (q.trans_le hk)
  have pm := code_lt_projectum h (w.trans l) (t.trans_le hk)
  let f := fun j : Set.Iio (projectum β) => (⟨address g m (Pairing.code s j.val),
    code_lt_projectum h (code_lt_projectum h pm (code_lt_projectum h ps j.property))
      (tag_lt h)⟩ : Set.Iio (projectum β))
  have sub : Below (meet (block h l (point h (p.trans_le (Approximation.cap h)))
      (point h (q.trans_le (Approximation.cap h))) (point h (t.trans_le (Approximation.cap h)))) X) := by
    intro y m
    exact RegularMatch.within (a.domain _ _ _ _ v _ (mem_meet.mp
      (show Mem (objOfMem m) _ from m)).2)
  refine D.large _ sub f (fun _ _ e => address_strict _ _ (code_strictMono_right _ e)) ?_ ?_
  · intro j
    exact (right_le _ _).trans ((right_le _ _).trans (left_le _ _))
  intro j
  have px := code_lt_projectum h ps j.property
  have py := code_lt_projectum h pm px
  let x := point h ((f j).property.trans hp)
  let u' := point h (w.trans_le (sigmaOneCof_le h))
  let r' := point h (t.trans_le (Approximation.cap h))
  let z := point h (px.trans hp)
  have e : Packed h u' r' z x :=
    ⟨point h (pm.trans hp),(cut_point h _).mpr pm,point h (py.trans hp),(cut_point h _).mpr py,
     (reads_point h _ _ _).mpr ⟨pm,rfl⟩,(reads_point h _ _ _).mpr ⟨py,rfl⟩,
     (reads_point h _ _ _).mpr ⟨(f j).property,rfl⟩⟩
  exact mem_meet.mpr ⟨(mem_block h l).mpr
    ⟨ck,cj,cr,u',cy,z,(cut_point h _).mpr px,e,point h (ps.trans hp),(cut_point h _).mpr ps,
      point h (j.property.trans hp),(cut_point h _).mpr j.property,
      (reads_point h _ _ _).mpr ⟨px,rfl⟩,(reads_point h _ _ _).mpr ⟨ps,rfl⟩⟩,
    a.layers _ _ _ _ v x u' ⟨cy,r',cr,z,(cut_point h _).mpr px,e⟩ (mem_irrefl _)⟩

end OrdinalRecursion.Splitting.LowPriority
