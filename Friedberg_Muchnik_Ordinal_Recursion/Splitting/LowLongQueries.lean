module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongChecks
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongMachine
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongRegion

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y z u w a : Γ → Obj β}

namespace Chart
variable (d : Chart h l)

variable (F : Tests h) (E : Obj β → Obj β → Prop)

noncomputable def saved (X : Obj β) := snd (fst (fst X))
noncomputable def index (X : Obj β) := fst (snd (fst X))
noncomputable def label (Y : Obj β) := d.read (fst Y) (fst (snd Y))
noncomputable def third (Y : Obj β) := snd (snd Y)

theorem simple_saved (r : Simple v x) : Simple v (fun w => saved (x w)) :=
  simple_snd (simple_fst (simple_fst r))
theorem simple_index (r : Simple v x) : Simple v (fun w => index (x w)) :=
  simple_fst (simple_snd (simple_fst r))
theorem simple_label (r : Simple v x) : Simple v (fun w => d.label (x w)) :=
  d.sr (simple_fst r) (simple_fst (simple_snd r))
theorem simple_third (r : Simple v x) : Simple v (fun w => third (x w)) :=
  simple_snd (simple_snd r)

def Invalid (l : sigmaOneCof β < projectum β) (z G i b e Y : Obj β) :=
  (¬ ∀ y, Mem y (fst Y) → Cut (projectum β) y) ∨
  SectionOfCode h e (triple (tagSupport b (source h l)) (fst Y) (snd Y)) ∨
  ∃ y, Mem y (fst Y) ∧ F.O z G i y

def Failed (A X : Obj β) :=
  ∃ e Y, d.D.Read l (shown (third A)) (d.L.key (d.label X)) e ∧
    d.D.Read l (shown (third A)) (third X) Y ∧
    Invalid F l (fst A) (fst (snd A)) (turn h l (now (third A))) (d.label X) e Y

def Clear (T X : Obj β) :=
  ∃ P y, d.D.Read l T (d.L.key (d.label X)) P ∧ d.D.Read l T (third X) y ∧
    (¬ Mem y P ∨ diagonal h y)

def Tiny (A X : Obj β) :=
  ∃ Y, d.D.Read l (shown (snd A)) (fst (third (third X))) Y ∧
    ¬F.Big (fst A) (turn h l (now (snd A))) (snd (third (third (snd X))))
      (meet (d.region (votes (snd A)) (d.label X) (d.label (third X))
        (fst (third (third (snd X))))) (fst Y))

def Cast (G X : Obj β) :=
  ∃ Y, Single.Prior E G (third X) Y ∧ d.Vote (saved Y) (index Y) (d.label X)

def Standing (G X : Obj β) :=
  ∃ t Y b, Single.Prior E G t Y ∧ fst X = turn h l (now (saved Y)) ∧
    d.Keep (saved Y) (index Y) b (snd X)

theorem failed_native : Native2 Mem (d.Failed F) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have u := (@Term.coord (Obj β) 2 0).simple.lift.lift
  have x := (@Term.coord (Obj β) 2 1).simple.lift.lift
  have e := (Term.last (v := coords (α := Obj β) 2)).lift.simple
  have Y := (Term.last (v := Bind (coords (α := Obj β) 2))).simple
  have b := d.simple_label x
  have U := simple_fst Y
  have i := simple_turn h l (sn (simple_third u))
  have c := U.ball (Term.last.simple.mem (Term.param (source h l)).simple)
  have t := simple_triple (simple_binary tagCode b (Term.param (source h l)).simple) U (simple_snd Y)
  have m := (FixedPoint.native h (universalTable_spec h)).on_simple e t
  have o := (SigmaOne.matrix (Term.last.simple.mem U.lift)).conj (F.old.on_simple
    (simple_fst u.lift) (simple_fst (simple_snd u.lift)) i.lift Term.last.simple)
  have r := d.D.read_test l (st (simple_third u)) (d.L.simple_key b) e
  have s := d.D.read_test l (st (simple_third u)) (simple_third x) Y
  exact (r.conj (s.conj ((SigmaOne.matrix c.neg).disj (m.disj o.ex)))).ex.ex

theorem clear_native : Native2 Mem d.Clear := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := (@Term.coord (Obj β) 2 0).simple.lift.lift
  have x := (@Term.coord (Obj β) 2 1).simple.lift.lift
  have k := (Term.last (v := coords (α := Obj β) 2)).lift.simple
  have y := (Term.last (v := Bind (coords (α := Obj β) 2))).simple
  have q := d.D.read_test l t (d.L.simple_key (d.simple_label x)) k
  have r := d.D.read_test l t (simple_third x) y
  exact (q.conj (r.conj ((SigmaOne.matrix (y.mem k).neg).disj
    ((diagonal_native h).apply .last)))).ex.ex

theorem tiny_native : Native2 Mem (d.Tiny F) := by
  have t := (@Term.coord (Obj β) 2 0).simple.lift
  have x := (@Term.coord (Obj β) 2 1).simple.lift
  have b := d.simple_label x
  have c := d.simple_label (simple_third x)
  have f := simple_snd t
  have q := simple_fst (simple_third (simple_third x))
  have p := simple_third (simple_third (simple_snd x))
  have m := d.simple_region (sv f) b c (simple_fst p)
  exact ((d.D.read_test l (st f) q Term.last.simple).conj
    (F.reject.on_simple (simple_fst t) (simple_turn h l (sn f)) (simple_snd p)
      (m.meet (simple_fst Term.last.simple)))).ex

variable {E}

theorem cast_native (s : Presentation E) : Native2 Mem (d.Cast E) := by
  have t := (@Term.coord (Obj β) 2 0).simple.lift
  have x := (@Term.coord (Obj β) 2 1).simple.lift
  have q := d.vote_test (simple_saved Term.last.simple) (simple_index Term.last.simple)
    (d.simple_label x)
  exact (((Single.prior_native s).on_simple t (simple_third x) Term.last.simple).conj (.matrix q)).ex

theorem standing_native (s : Presentation E) : Native2 Mem (d.Standing E) := by
  have t := (@Term.coord (Obj β) 2 0).simple.lift.lift.lift
  have x := (@Term.coord (Obj β) 2 1).simple.lift.lift.lift
  have u := (Term.last (v := coords (α := Obj β) 2)).lift.lift.simple
  have Y := (Term.last (v := Bind (coords (α := Obj β) 2))).lift.simple
  have r := d.keep_test (simple_saved Y) (simple_index Y) Term.last.simple (simple_snd x)
  have b := (simple_fst x).eq (simple_turn h l (sn (simple_saved Y)))
  exact (((Single.prior_native s).on_simple t u Y).conj (.matrix (b.conj r))).ex.ex.ex

end Chart

end OrdinalRecursion.Splitting.LowLong
