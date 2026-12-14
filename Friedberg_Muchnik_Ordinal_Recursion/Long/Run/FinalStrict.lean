module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Collect
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalRead

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Run

theorem Metadata.scan (u : R.Metadata) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    (P : Γ → Obj β → Input β → Obj β → Prop)
    (p : Bounded Mem (Bind (Bind v)) fun w =>
      P w.1.1 w.1.2 (Input.unpack (High.fst w.2)) (High.snd w.2)) :
    SigmaTwo Mem v (fun w => ∃ m, P w (obj h m) (R.step m) (obj h (R.index m))) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  apply ((u.strict.apply Term.last.lift .last).conj (SigmaOne.strict (.matrix p))).ex.ex.congr
  intro w
  constructor
  · rintro ⟨_, _, ⟨m, rfl, rfl⟩, q⟩
    rw [High.fst_pair, High.snd_pair, Input.unpack_pack] at q
    exact ⟨m, q⟩
  · rintro ⟨m, q⟩
    refine ⟨obj h m, Eval.pair (R.step m).pack (obj h (R.index m)), ⟨m, rfl, rfl⟩, ?_⟩
    rwa [High.fst_pair, High.snd_pair, Input.unpack_pack]

def BitLine (R : Run t d) (y : Block β) (a x : Obj β) : Prop :=
  ∃ q m, x = obj h m ∧
    t.Chosen (R.step m) (obj h (R.index m)) (blockObj h y) a q

theorem Metadata.strict_bit (u : R.Metadata) (y : Block β) :
    StrictGraph Mem (R.BitLine y) := by
  let v := coords (α := Obj β) 2
  have x := @Term.coord (Obj β) 2
  exact (u.scan (v := Bind v) (fun w m s j =>
    w.1 1 = m ∧ t.Chosen s j (blockObj h y) (w.1 0) w.2)
    ((Bounded.eq (x 1).lift.lift.lift Term.last.lift).conj
      (t.bounded_chosen (Input.simple_unpack (High.simple_fst Term.last.simple))
        (High.simple_snd Term.last.simple) (Term.param _).simple
        (x 0).lift.lift.lift.simple Term.last.lift.lift.simple))).ex

theorem bitLine_iff (u : R.Metadata) (k : R.Dynamics) (y : Block β) (b : Set.Iio ρ)
    (m : StrictCofinalityIndex β) : R.BitLine y (t.labelObj b) (obj h m) ↔ R.Bit y b m := by
  rw [bit_iff u k]
  constructor
  · rintro ⟨q, n, e, z⟩
    obtain rfl := (obj_eq h _ _).mp e
    obtain ⟨i, rfl⟩ := of_block_cut h (u.below _ _ ((t.chosen_iff (u.bound _)).mp z).2.2.2.2.1)
    exact ⟨i, z⟩
  · rintro ⟨q, z⟩
    exact ⟨_, m, rfl, z⟩

theorem collect (u : R.Metadata) (k : R.Dynamics) (p : ¬t.AboveKappa) (y : Block β)
    (b : Set.Iio ρ) (row : ∀ a, a < b → ∃ n, ∀ j, n ≤ j → ¬R.Bit y a j) :
    ∃ n, ∀ a, a < b → ∀ j, n ≤ j → ¬R.Bit y a j :=
  t.collect p (u.strict_bit y) (bitLine_iff u k y) b row

def Route (R : Run t d) (key z : Obj β) : Prop :=
  ∃ y b q m, key = Eval.pair (obj h m) (Eval.triple y b q) ∧
    t.Sent (R.step m) (obj h (R.index m)) y b q z

def Choice (R : Run t d) (key z : Obj β) : Prop :=
  ∃ y b m, key = Eval.triple (obj h m) y b ∧ t.Chosen (R.step m) (obj h (R.index m)) y b z

theorem Metadata.strict_route (u : R.Metadata) : StrictGraph Mem R.Route := by
  let v := coords (α := Obj β) 2
  have x := @Term.coord (Obj β) 2
  have y := (Term.last (v := v)).lift.lift.lift.lift.simple
  have b := (Term.last (v := Bind v)).lift.lift.lift.simple
  have q := (Term.last (v := Bind (Bind v))).lift.lift.simple
  exact (u.scan (v := Bind (Bind (Bind v))) (fun w m s j =>
    w.1.1.1 0 = Eval.pair m (Eval.triple w.1.1.2 w.1.2 w.2) ∧
      t.Sent s j w.1.1.2 w.1.2 w.2 (w.1.1.1 1))
    (((x 0).lift.lift.lift.lift.lift.simple.eq
      (Eval.simple_pair Term.last.lift.simple (Eval.simple_triple y b q))).conj
      (t.bounded_sent (Input.simple_unpack (High.simple_fst Term.last.simple))
        (High.simple_snd Term.last.simple) y b q (x 1).lift.lift.lift.lift.lift.simple))).ex.ex.ex

theorem Metadata.strict_choice (u : R.Metadata) : StrictGraph Mem R.Choice := by
  let v := coords (α := Obj β) 2
  have x := @Term.coord (Obj β) 2
  have y := (Term.last (v := v)).lift.lift.lift.simple
  have b := (Term.last (v := Bind v)).lift.lift.simple
  exact (u.scan (v := Bind (Bind v)) (fun w m s j =>
    w.1.1 0 = Eval.triple m w.1.2 w.2 ∧ t.Chosen s j w.1.2 w.2 (w.1.1 1))
    (((x 0).lift.lift.lift.lift.simple.eq (Eval.simple_triple Term.last.lift.simple y b)).conj
      (t.bounded_chosen (Input.simple_unpack (High.simple_fst Term.last.simple))
        (High.simple_snd Term.last.simple) y b (x 1).lift.lift.lift.lift.simple))).ex.ex

theorem Metadata.route_single (u : R.Metadata) (x y z : Obj β)
    (p : R.Route x y) (v : R.Route x z) : y = z := by
  obtain ⟨_, _, _, _, rfl, w⟩ := p
  obtain ⟨_, _, _, _, e, g⟩ := v
  obtain ⟨a, f⟩ := Eval.pair_eq.mp e
  obtain rfl := (obj_eq h _ _).mp a
  obtain ⟨rfl, rfl, rfl⟩ := Eval.triple_eq.mp f
  exact t.sent_unique (u.bound _) w g

theorem Metadata.choice_single (u : R.Metadata) (x y z : Obj β)
    (p : R.Choice x y) (v : R.Choice x z) : y = z := by
  obtain ⟨_, _, _, rfl, w⟩ := p
  obtain ⟨_, _, _, e, g⟩ := v
  obtain ⟨a, rfl, rfl⟩ := Eval.triple_eq.mp e
  obtain rfl := (obj_eq h _ _).mp a
  exact t.chosen_unique (u.bound _) w g

def Partials (R : Run t d) : Fin 2 → Obj β → Obj β → Prop := ![R.Route, R.Choice]

theorem Metadata.strict_partials (u : R.Metadata) (i : Fin 2) : StrictGraph Mem (R.Partials i) := by
  refine Fin.cases u.strict_route (fun j => ?_) i
  exact Fin.cases u.strict_choice (fun k => Fin.elim0 k) j

theorem Metadata.single_partials (u : R.Metadata) (i : Fin 2) :
    ∀ x y z, R.Partials i x y → R.Partials i x z → y = z := by
  refine Fin.cases u.route_single (fun j => ?_) i
  exact Fin.cases u.choice_single (fun k => Fin.elim0 k) j

end Run
end
end OrdinalRecursion.Long
