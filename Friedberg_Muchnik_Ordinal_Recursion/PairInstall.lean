module

public import Friedberg_Muchnik_Ordinal_Recursion.PairReply
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ < projectum β}
  {L : LiveMap β} {P : Instruction β} {C : Checked β}
  {z n G X Y W V j i a b t s B ν H F w u : Obj β}

open Decision TableCheck

def Installed (C : Checked β) (z n G X : Obj β) : Prop :=
  ∃ Y w, X = Eval.pair Y w ∧ C z n G Y w

def Reached (h : IsSuccLimit β) (l : CofBelow β) (E : Obj β → Obj β → Prop)
    (C : Checked β) (z n G : Obj β) : Prop :=
  Cut (kappa β) n ∧
    NameRule.Pass (RecordRule.ByName E (Installed C z)) (NameRule.carrier h l) n G

theorem installed_pair : Installed C z n G (Eval.pair X w) ↔ C z n G X w := by
  constructor
  · rintro ⟨Y, u, e, m⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
    exact m
  · exact fun m => ⟨X, w, rfl, m⟩

theorem installed_rejection (h : IsSuccLimit β) (c : Certificate P C) :
    Native4 Mem (fun z n G X => ¬Installed C z n G X) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have v := @Term.coord (Obj β) 4
  have x := (v 3).simple
  have fstX := simple_fst x
  have sndX := simple_snd x
  have eq := x.eq (Eval.simple_pair fstX sndX)
  have bad := Native5_simple c.rejection (v 0).simple (v 1).simple (v 2).simple fstX sndX
  refine ((SigmaOne.matrix eq.neg).disj bad).congr ?_
  intro w
  constructor
  · rintro p ⟨Y, u, e, m⟩
    change w 3 = Eval.pair Y u at e
    simp only [e, fst_pair, snd_pair, not_true_eq_false, false_or] at p
    exact p m
  · intro t
    exact or_iff_not_imp_left.mpr fun e m => t ⟨_, _, not_not.mp e, m⟩

theorem installed_single (c : Certificate P C)
    (g : Installed C z n G X) (u : Installed C z n G Y) : X = Y := by
  obtain ⟨_, _, rfl, a⟩ := g
  obtain ⟨_, _, rfl, b⟩ := u
  obtain ⟨rfl, rfl⟩ := c.unique _ _ _ _ _ _ _ a b
  rfl

theorem installed_rule (h : IsSuccLimit β) (e : Presentation E) (c : Certificate P C) (z : Obj β) :
    NameRule (RecordRule.ByName E (Installed C z)) :=
  RecordRule.rule h e ((installed_rejection h c).apply (.param z) (.coord 0) (.coord 1) (.coord 2))
    (fun _ _ _ _ => installed_single c)

theorem installed_names_bad (h : IsSuccLimit β) (e : Presentation E) (c : Certificate P C) :
    Native4 Mem (fun z n G k => ¬RecordRule.ByName E (Installed C z) n G k) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have v := @Term.coord (Obj β) 4
  have no := (e.native.apply (v 3).lift .last).conj
    ((installed_rejection h c).apply (v 0).lift (v 1).lift (v 2).lift .last)
  have out := Bounded.cut h (projectum_le h) (v 3)
  refine ((SigmaOne.matrix out.neg).disj no.ex).congr ?_
  intro w
  constructor
  · rintro (m | ⟨X, r, b⟩) ⟨Y, g, p⟩
    · exact m (e.list.domain _ _ g)
    · exact b (e.list.single _ _ _ g r ▸ p)
  · intro bad
    by_cases m : Cut (projectum β) (w 3)
    · obtain ⟨y, p, _⟩ := e.total _ m
      exact .inr ⟨_, p, fun r => bad ⟨_, p, r⟩⟩
    · exact .inl m

theorem reached_bad (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E) (c : Certificate P C) :
    Native3 Mem (fun z n G => ¬Reached h l E C z n G) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  let p := NameRule.carrier h l
  have v := @Term.coord (Obj β) 3
  have x := (Term.last (v := coords (α := Obj β) 3)).lift
  have k := Term.last (v := Bind (coords (α := Obj β) 3))
  have small := Bounded.cut h ((kappa_spec h).1.trans (projectum_le h)) (v 1)
  have shape := (bounded_clean (v 1) (.param p) (v 2)).conj
    (covered_bounded (v 1) (.param p) (v 2))
  have row := Bounded.rowAt (v 2).lift.lift x k
  have fail := (installed_names_bad h e c).on_simple (v 0).lift.lift.simple x.simple
    (simple_cut x.simple (v 2).lift.lift.simple) k.simple
  refine ((SigmaOne.matrix small.neg).disj ((SigmaOne.matrix shape.neg).disj
    ((SigmaOne.matrix row).conj fail).ex.ex)).congr ?_
  intro w
  simp only [p, Reached, NameRule.Pass, not_and_or, not_forall, exists_prop]

theorem occurs_iff (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E) :
    RecordRule.Record (NameRule.carrier h l) E (Installed C z) n X ↔
      ∃ G, Reached h l E C z n G ∧ Installed C z n G X := by
  constructor
  · rintro ⟨k, ⟨hn, G, v, Y, a, r⟩, b⟩
    obtain rfl := e.list.single _ _ _ b a
    exact ⟨G, ⟨hn, v⟩, r⟩
  · rintro ⟨G, ⟨hn, v⟩, r⟩
    obtain ⟨k, g, _⟩ := e.inverse X
    exact ⟨k, ⟨hn, G, v, X, g, r⟩, g⟩

end

end OrdinalRecursion.Single
