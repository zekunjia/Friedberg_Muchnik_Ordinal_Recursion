module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityList
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityStep

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  (D : Size β) (B : Windows h) (E : Obj β → Obj β → Prop) (L : ObjRel4 β)

def Bit (i : Obj β) := i = zeroObj h ∨ i = oneObj h

theorem Bit.mem {i : Obj β} (b : Bit h i) : Mem i (two h) :=
  b.elim (fun e => e.symm ▸ zero_mem_two h) (fun e => e.symm ▸ one_mem_two h)

def Request (a n H i j W u C : Obj β) :=
  ∃ F, Entries h a i j n H F ∧ C = quintuple u i W n F

def Cancel (a n H k i u C : Obj β) :=
  ∃ j r, Threshold h H k j ∧ Mark H r ∧ Request h a n H i j (block h l k j r) u C

def Fills (z i W : Obj β) := ¬∃ t X, L z i t X ∧ ¬ D.big (meet W X)

def Decide (a z n H Y p U C : Obj β) :=
  (∃ i b t X, Bit h i ∧ i ≠ fst p ∧ E b U ∧ L z (fst p) t X ∧
    ¬ D.big (meet (meet (tail h l n) U) X) ∧
    Cancel h l a n H (fst (fst Y)) i (event p Y (pair b t)) C) ∨
  (Fills D L z (fst p) (meet (tail h l n) U) ∧
    Request h a n H (fst p) n (meet (tail h l n) U) (ops h).empty C)

def Compatible (G i U : Obj β) :=
  ¬∃ r X y, Prior E G r X ∧ fst (snd (fst (fst X))) = i ∧ Mem y (response X) ∧ Mem y U

def Check (G p Y U w : Obj β) :=
  (fst (snd p) = zeroObj h ∧ U = zeroObj h ∧ Mem w (snd (snd p)) ∧ ¬ diagonal h w) ∨
  (fst (snd p) ≠ zeroObj h ∧ (∀ y, Mem y U → Mem y (source h l) ∧ y ≠ oneObj h) ∧
    ¬ SectionOfCode h (snd (snd p)) (triple (tagSupport Y (source h l)) U w) ∧
    Compatible E G (fst p) U)

def Ready (G H p Y U w : Obj β) :=
  Y = pair (fst Y) (snd Y) ∧ Epoch h H (fst (fst Y)) (snd Y) ∧ ¬ Named h H Y ∧
    Bit h (fst p) ∧ Check h l E G p Y U w

def Act (a z n G H y Y p v U w C : Obj β) :=
  (¬ Current h H (fst (fst Y)) y ∧
    Cancel h l a n H (fst (fst Y)) (zeroObj h) (reset h (fst (fst Y)) y) C) ∨
  (Current h H (fst (fst Y)) y ∧
    ((Permit h B y Y p v ∧ Ready h l E G H p Y U w ∧ Decide h l D E L a z n H Y p U C) ∨
     (¬ (Permit h B y Y p v ∧ Ready h l E G H p Y U w) ∧ C = blank h (ops h).empty)))

def Step (J : Obj β → Obj β → Prop) (a z n G H C : Obj β) :=
  ∃ s, J n s ∧
    ((¬ Cut (tau β) (fst (fst (fst s))) ∧ C = blank h (ops h).empty) ∨
      (Cut (tau β) (fst (fst (fst s))) ∧ ∃ y,
        B.F (fst (fst (fst s))) n y ∧
        Act h l D B E L a z n G H y (fst s) (fst (fst (snd s))) (snd (fst (snd s)))
          (fst (snd (snd s))) (snd (snd (snd s))) C))

def Instruction (J : Obj β → Obj β → Prop) (a z n G C : Obj β) :=
  Cut (kappa β) n ∧ ∃ H, View h l E (Project h) n G H ∧ Step h l D B E L J a z n G H C

variable {E L} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {a z n g t Y p U w C i j : Γ → Obj β}

theorem bit_test (u : Simple v i) : Bounded Mem v (fun x => Bit h (i x)) :=
  (u.eq (Term.param (zeroObj h)).simple).disj (u.eq (Term.param (oneObj h)).simple)

include l in
theorem request_test (e : Simple v a) (m : Term v n) (G : Simple v g)
    (b : Simple v i) (r : Simple v j) (W : Simple v U) (u : Simple v w) (c : Simple v C) :
    SigmaTwo Mem v (fun x => Request h (a x) (n x) (g x) (i x) (j x) (U x) (w x) (C x)) := by
  have q := entries_test h l e.lift b.lift r.lift m.lift G.lift .last
  exact (SigmaOne.matrix (q.conj (c.lift.eq
    (simple_quintuple u.lift b.lift W.lift m.lift.simple Term.last.simple)))).strict.ex

theorem cancel_test (e : Simple v a) (m : Term v n) (G : Simple v g) (k : Simple v t)
    (b : Simple v i) (u : Simple v w) (c : Simple v C) :
    SigmaTwo Mem v (fun x => Cancel h l (a x) (n x) (g x) (t x) (i x) (w x) (C x)) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have j := (Term.last (v := v)).lift.simple
  have r := (Term.last (v := Bind v)).simple
  have q := request_test h l e.lift.lift m.lift.lift G.lift.lift b.lift.lift j
    (simple_block h l k.lift.lift j r) u.lift.lift c.lift.lift
  exact (((SigmaOne.matrix (threshold_test h G.lift.lift k.lift.lift j)).strict).conj
    ((SigmaOne.matrix (mark_test h G.lift.lift r)).strict.conj q)).ex.ex

theorem decide_test (s : Presentation E) (b : Live h (kappa β) L)
    (e : Simple v a) (f : Simple v z) (m : Term v n) (G : Simple v g)
    (y : Simple v Y) (P : Simple v p) (u : Simple v U) (c : Simple v C) :
    SigmaTwo Mem v (fun x => Decide h l D E L (a x) (z x) (n x) (g x) (Y x) (p x) (U x) (C x)) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have W := (simple_tail h l m.simple).meet u
  have i := (Term.last (v := v)).lift.lift.lift.simple
  have j := (Term.last (v := Bind v)).lift.lift.simple
  have t := (Term.last (v := Bind (Bind v))).lift.simple
  have r := simple_fst P
  have act := simple_pair y.lift.lift.lift.lift
    (simple_pair r.lift.lift.lift.lift (simple_pair j t))
  have test := cancel_test h l e.lift.lift.lift.lift m.lift.lift.lift.lift G.lift.lift.lift.lift
    (simple_fst (simple_fst y.lift.lift.lift.lift)) i act c.lift.lift.lift.lift
  have live := b.native.on_simple f.lift.lift.lift.lift r.lift.lift.lift.lift t Term.last.simple
  have sm := (D.bounded (W.lift.lift.lift.lift.meet Term.last.simple)).neg
  have can := (SigmaOne.matrix (bit_test h i)).strict.conj
    ((SigmaOne.matrix (i.eq r.lift.lift.lift.lift).neg).strict.conj
      ((s.native.on_simple j u.lift.lift.lift.lift).strict.conj (live.strict.conj
        ((SigmaOne.matrix sm).strict.conj test))))
  have err := (b.native.on_simple f.lift.lift r.lift.lift (Term.last (v := v)).lift.simple
    Term.last.simple).conj (.matrix (D.bounded (W.lift.lift.meet Term.last.simple)).neg)
  have req := request_test h l e m G r m.simple W (Term.param (ops h).empty).simple c
  exact can.ex.ex.ex.ex.disj ((SigmaTwo.rejection err.ex.ex).conj req)

theorem compatible_error (s : Presentation E) (G : Term v g) (b : Simple v i) (u : Simple v U) :
    SigmaOne Mem v (fun x => ¬Compatible E (g x) (i x) (U x)) := by
  have r := (Term.last (v := v)).lift.lift
  have X := (Term.last (v := Bind v)).lift
  have y := (Term.last (v := Bind (Bind v))).simple
  have j := simple_fst X.simple
  have e := ((simple_fst (simple_snd (simple_fst j))).eq b.lift.lift.lift).conj
    ((y.mem (simple_snd (simple_snd j))).conj (y.mem u.lift.lift.lift))
  exact (((prior_native s).apply G.lift.lift.lift r X).conj
    (.matrix e)).ex.ex.ex.congr fun _ => not_not.symm

theorem ready_error (s : Presentation E) (G : Term v g) (H : Simple v t)
    (P : Simple v p) (y : Simple v Y) (u : Simple v U) (q : Simple v w) :
    SigmaOne Mem v (fun x => ¬Ready h l E (g x) (t x) (p x) (Y x) (U x) (w x)) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have k := simple_fst (simple_fst y)
  have pre := (y.eq (simple_pair (simple_fst y) (simple_snd y))).conj
    ((epoch_test h H k (simple_snd y)).conj
      ((bounded_named h H y).neg.conj (bit_test h (simple_fst P))))
  have b := (simple_fst (simple_snd P)).eq (Term.param (zeroObj h)).simple
  have e := simple_snd (simple_snd P)
  have f := (SigmaOne.matrix (u.eq (Term.param (zeroObj h)).simple).neg).disj
    ((SigmaOne.matrix (q.mem e).neg).disj ((sectionAt_native h).on_simple q q))
  have n := (Term.last (v := v)).simple
  have mask := u.ball ((n.mem (Term.param (source h l)).simple).conj
    (n.eq (Term.param (oneObj h)).simple).neg)
  have t := simple_triple (simple_binary tagCode y (Term.param (source h l)).simple) u q
  have a := (SigmaOne.matrix mask.neg).disj (((FixedPoint.native h
    (universalTable_spec h)).on_simple e t).disj (compatible_error s G (simple_fst P) u))
  have test := ((SigmaOne.matrix b.neg).disj f).conj ((SigmaOne.matrix b.neg.neg).disj a)
  apply ((SigmaOne.matrix pre.neg).disj test).congr
  intro x
  simp only [Ready,Check,diagonal,not_and_or,not_or,not_not,or_assoc]
  rfl

variable {u b r : Γ → Obj β}
theorem act_test (s : Presentation E) (live : Live h (kappa β) L)
    (e : Simple v a) (f : Simple v z) (m : Term v n) (G : Term v g)
    (H : Simple v t) (y : Simple v b) (Y' : Simple v Y) (P : Simple v p)
    (V : Simple v r) (U' : Simple v U) (q : Simple v w) (c : Simple v C) :
    SigmaTwo Mem v (fun x => Act h l D B E L (a x) (z x) (n x) (g x) (t x) (b x)
      (Y x) (p x) (r x) (U x) (w x) (C x)) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have k := simple_fst (simple_fst Y')
  have cur := bounded_current h H k y
  have i := (Term.param (v := v) (zeroObj h)).simple
  have cancel := cancel_test h l e m H k i (simple_reset h k y) c
  have p := bad_permit h B y Y' P V
  have ready := ready_error h l s G H P Y' U' q
  have dec := decide_test h l D s live e f m H Y' P U' c
  have no := (p.disj ready).congr fun _ => not_and_or.symm
  have hit := ((SigmaTwo.rejection p).congr fun _ => not_not).conj
    (((SigmaTwo.rejection ready).congr fun _ => not_not).conj dec)
  have fail := no.strict.conj (SigmaOne.matrix (c.eq (Term.param (blank h (ops h).empty)).simple)).strict
  exact ((SigmaOne.matrix cur.neg).strict.conj cancel).disj
    ((SigmaOne.matrix cur).strict.conj (hit.disj fail))

theorem strict_instruction {J : Obj β → Obj β → Prop} (s : Presentation E)
    (live : Live h (kappa β) L) (e : ListCodes J) (a : Obj β) :
    Strict4 Mem (Instruction h l D B E L J a) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 4
  have H := Term.last (v := coords (α := Obj β) 4)
  have x := Term.last (v := Bind (coords (α := Obj β) 4))
  have y := Term.last (v := Bind (Bind (coords (α := Obj β) 4)))
  have k := simple_fst (simple_fst (simple_fst x.simple))
  have u := simple_snd x.lift.simple
  have v := simple_fst u
  have w := simple_snd u
  have a' := act_test h l D B s live (Term.param a).simple (t 0).lift.lift.lift.simple (t 1).lift.lift.lift
    (t 2).lift.lift.lift H.lift.lift.simple y.simple
    (simple_fst x.lift.simple) (simple_fst v) (simple_snd v) (simple_fst w)
    (simple_snd w) (t 3).lift.lift.lift.simple
  have c := simple_matrix (p := fun i _ _ : Obj β => Cut (tau β) i)
    (Bounded.cut h (tau_cap h) (.coord 0)) k k k
  have o := Bounded.eq (R := Mem) (t 3).lift.lift (.param (blank h (ops h).empty))
  have cases := (SigmaOne.matrix (c.neg.conj o)).strict.disj
    ((SigmaOne.matrix c).strict.conj
      ((B.strict.on_simple k.lift (t 1).lift.lift.lift.simple y.simple).conj a').ex)
  have step := ((e.strict.apply (t 1).lift.lift x).conj cases).ex
  have view := (view_strict h l s (projection h l)).apply (t 1).lift (t 2).lift H
  exact (SigmaOne.matrix (Bounded.cut h (cap h) (t 1))).strict.conj (view.conj step).ex

end OrdinalRecursion.Splitting.LowPriority
