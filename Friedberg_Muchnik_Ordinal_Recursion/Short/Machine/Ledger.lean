module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Separation

@[expose] public section

namespace OrdinalRecursion.Short.Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

variable {i : Bool} {m n t b r : StrictCofinalityIndex β} {x u U V : Obj β}

theorem sent (p : D.run.ledger.response i t x) :
    ∃ r W a, D.Sends t i r W a ∧ Region h r W := by
  have g : side (D.info t) = boolObj h i := p.1
  by_cases on : B.Primary t
  · obtain ⟨b, u, c⟩ := D.primary on
    obtain rfl := (bit_eq h _ _).1 (c.read.2.2.1.symm.trans g)
    rcases c.2.2 with ⟨_, s⟩ | ⟨_, f⟩
    · exact ⟨_, _, _, s, (tail_eq h l _ _).region h⟩
    · have y : Mem x (D.responseAt t) := p.2
      rw [(D.program _).2 _ f] at y
      exact (mem_not_zero h x y).elim
  obtain ⟨n, b, u, f, _⟩ := D.secondary_row on p.2
  obtain rfl := (bit_eq h _ _).1 (f.read.2.2.2.symm.trans g)
  refine ⟨_, _, _, f.2, fun y hy => ?_⟩
  exact ⟨_, ((mem_slice h l (kappa_lt_projectum h l).le).1 hy).2, .inl rfl⟩

theorem cmd_side {a W ν J : Obj β} (e : D.cmd t = Eval.quintuple a (boolObj h i) W ν J)
    (p : Mem x (D.responseAt t)) : side (D.info t) = boolObj h i := by
  by_cases on : B.Primary t
  · obtain ⟨b, u, c⟩ := D.primary on
    rcases c.2.2 with ⟨_, s⟩ | ⟨_, f⟩
    · obtain ⟨_, _, g⟩ := s.out
      exact c.read.2.2.1.trans (Eval.quintuple_eq.mp (g.symm.trans e)).2.1
    · rw [(D.program _).2 _ f] at p
      exact (mem_not_zero h x p).elim
  obtain ⟨n, b, u, f, _⟩ := D.secondary_row on p
  obtain ⟨_, _, g⟩ := f.2.out
  exact f.read.2.2.2.trans (Eval.quintuple_eq.mp (g.symm.trans e)).2.1

theorem accounts : D.run.ledger.Accounts (fun i => D.A (boolObj h i)) := by
  intro i x
  constructor
  · intro ax
    have cx := D.sol.below _ _ ax
    have no := mt (D.sol.account _ _ cx).mpr (not_not.mpr ax)
    refine ⟨cx, fun e => no (.inl e), ?_⟩
    intro t p
    obtain ⟨_, W, data, s, _⟩ := D.sent p
    obtain ⟨J, _, a⟩ := s.out
    refine no (.inr ⟨obj h t, data, W, obj h (width h l t), J, D.time t,
      D.responseAt t, snd (D.raw t), ?_, p.2⟩)
    rw [← a, ← D.shape]
    exact D.raw_ok t
  · rintro ⟨cx, ne, no⟩
    by_contra neg
    obtain ⟨n, a, W, ν, J, s, Y, w, rec', y⟩ := ((D.sol.account _ _ cx).mp neg).resolve_left ne
    obtain ⟨t, rfl⟩ := of_cut h (D.rec_step rec').1
    have eq := D.rec_unique (D.raw_ok t) rec'
    have f : D.cmd t = Eval.quintuple a (boolObj h i) W ν J := by
      simp only [cmd, eq, Eval.pairTriple, Eval.triple, fst_pair]
    have v : Mem x (D.responseAt t) := by
      simpa only [Machine.responseAt, response, eq, Eval.pairTriple, Eval.triple,
        fst_pair, snd_pair] using y
    exact no t ⟨D.cmd_side f v, v⟩

theorem exclusions (q : Thin h U) (e : B.cat.value n = U) (lt : n ≤ t)
    (p : Mem x U) (a : D.run.ledger.response i t x) : False := by
  have y : D.E (D.key n) U := by
    have f := D.key_ok n
    subst U
    simpa only [selectThin, ite_eq_left q] using f
  obtain ⟨_, _, _, s, _⟩ := D.sent a
  obtain ⟨_, b, g⟩ := s.out
  rcases lt.lt_or_eq with lt | rfl
  · rw [← (D.tags n).1] at y
    exact b.avoids_prior h l (D.answer g) D.present lt (D.info_ok n).1 (D.row_at lt) y x a.2 p
  · exact b.avoids_current h l (D.answer g) D.present y x a.2 p

def Valid (n G : Obj β) : Prop :=
  ∃ H, D.Past n H ∧ View h l D.E (Project h l) n H G

def Flag (h : IsSuccLimit β) (l : CofBelow β) (G j a t : Obj β) : Prop :=
  Hit h (cell h l G t) ∧ left h l (label (cell h l G t)) = j ∧
    right h l (label (cell h l G t)) = a

theorem flag_test : Matrix4 (Flag h l) := by
  have c := @Term.coord (Obj β) 4
  have m := simple_cell h l (c 0).simple (c 3).simple
  have e := simple_snd (simple_fst (simple_fst m))
  have r := simple_fst (simple_fst (simple_snd (simple_fst m)))
  exact (((simple_fst e).eq (Term.param (zeroObj h)).simple).conj
    ((simple_snd e).eq (Term.param (oneObj h)).simple)).conj
    (((simple_left h l r).eq (c 1).simple).conj ((simple_right h l r).eq (c 2).simple))

theorem histories : Nonempty (Histories h D.run.Index) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  refine ⟨⟨D.Valid, ?_, fun n => ⟨_, _, D.hist_ok n, D.table_ok n⟩, Flag h l, flag_test, ?_⟩⟩
  · have c := @Term.coord (Obj β) 2
    exact (((D.sol.rule.pass_strict h (projectumObj h l)).apply (c 0).lift .last).conj
      ((view_strict h l D.present (projection h l)).apply (c 0).lift .last (c 1).lift)).ex
  rintro n G ⟨H, f, g⟩ j a t lt
  obtain rfl := (D.past n).unique f (D.hist_ok n)
  obtain rfl := g.unique h l D.present (projection h l) (D.table_ok n)
  rw [Flag, D.cell_eq lt]
  constructor
  · rintro ⟨p, x, y⟩
    obtain ⟨u, F⟩ := (D.tags t).2.2.2.mp p
    rw [F.read.2.2.1, left_at, obj_eq] at x
    rw [F.read.2.2.1, right_at, obj_eq] at y
    obtain ⟨b, U, V, z⟩ := (D.finish_hit _ _).2 ⟨p, F.read.2.2.1⟩
    exact ⟨_, _, _, _, z, x, y⟩
  · rintro ⟨v, b, U, V, z, rfl, rfl⟩
    obtain ⟨p, x⟩ := (D.finish_hit _ _).1 ⟨b, U, V, z⟩
    rw [x, left_at, right_at]
    exact ⟨p, rfl, rfl⟩

end OrdinalRecursion.Short.Machine
