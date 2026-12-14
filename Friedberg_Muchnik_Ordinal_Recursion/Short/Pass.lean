module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Clock

@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {E : Obj β → Obj β → Prop}

def MatchRow (G i t x : Obj β) : Prop :=
  side (cell h l G t) = i ∧ ∃ r, Mem r (domain h l) ∧
    High.tripleTail (cell h l G t) = r ∧ Row h (kappa β) x r

def BadPos (E : Obj β → Obj β → Prop) (n H G i U : Obj β) : Prop :=
  ∃ x, Mem x U ∧ (¬Mem x (projectumObj h l) ∨ x = oneObj h ∨
    ∃ t X, Mem t n ∧ side (cell h l G t) = i ∧ Prior E H t X ∧ Mem x (response X))

def BadNeg (E : Obj β → Obj β → Prop) (n H G i V : Obj β) : Prop :=
  ∃ x, Mem x V ∧ Mem x (projectumObj h l) ∧ x ≠ oneObj h ∧
    ((¬∃ t, Mem t n ∧ MatchRow h l G i t x) ∨
      ∃ t X, Mem t n ∧ MatchRow h l G i t x ∧ Prior E H t X ∧ ¬Mem x (response X))

def Error (E : Obj β → Obj β → Prop) (n H G i U V : Obj β) : Prop :=
  BadPos h l E n H G i U ∨ BadNeg h l E n H G i V

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {n H G i t x U V : Γ → Obj β}

theorem side_simple (hg : Term v G) (ht : Term v t) :
    Simple v (fun w => side (cell h l (G w) (t w))) :=
  simple_snd (simple_fst (simple_fst (simple_fst (simple_cell h l hg.simple ht.simple))))

theorem match_test (hg : Term v G) (hi : Term v i) (ht : Term v t) (hx : Term v x) :
    Bounded Mem v (fun w => MatchRow h l (G w) (i w) (t w) (x w)) := by
  have r := simple_snd (simple_snd (simple_cell h l hg.simple ht.simple))
  exact ((side_simple h l hg ht).eq hi.simple).conj
    ((Term.param (domain h l)).simple.bex ((r.lift.eq Term.last.simple).conj
      (bounded_row h l (kappa_lt_projectum h l).le hx.lift .last)))

theorem error_test (e : Presentation E) (hn : Term v n) (hh : Term v H)
    (hg : Term v G) (hi : Term v i) (hu : Term v U) (hv : Term v V) :
    SigmaOne Mem v (fun w => Error h l E (n w) (H w) (G w) (i w) (U w) (V w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have a := Term.last (v := v)
  have b := Term.last (v := Bind v)
  have c := Term.last (v := Bind (Bind v))
  have d := Bounded.mem (R := Mem) a (.param (projectumObj h l))
  have o := Bounded.eq (R := Mem) a (.param (oneObj h))
  have y := a.lift.lift.simple.mem (simple_snd (simple_snd (simple_fst c.simple)))
  have prior := (prior_native e).apply hh.lift.lift.lift b.lift c
  have before := Bounded.mem (R := Mem) b.lift hn.lift.lift.lift
  have s := (side_simple h l hg.lift.lift.lift b.lift).eq hi.lift.lift.lift.simple
  have m := match_test h l hg.lift.lift hi.lift.lift b a.lift
  have f := (hn.lift.simple.bex m).neg
  have g := match_test h l hg.lift.lift.lift hi.lift.lift.lift b.lift a.lift.lift
  have p := (SigmaOne.matrix before).conj ((SigmaOne.matrix s).conj (prior.conj (.matrix y)))
  have q := (SigmaOne.matrix before).conj ((SigmaOne.matrix g).conj (prior.conj (.matrix y.neg)))
  exact ((SigmaOne.matrix (Bounded.mem a hu.lift)).conj
    ((SigmaOne.matrix d.neg).disj ((SigmaOne.matrix o).disj p.ex.ex))).ex.disj
    ((SigmaOne.matrix (Bounded.mem a hv.lift)).conj ((SigmaOne.matrix d).conj
      ((SigmaOne.matrix o.neg).conj ((SigmaOne.matrix f).disj q.ex.ex)))).ex

end

end OrdinalRecursion.Short
