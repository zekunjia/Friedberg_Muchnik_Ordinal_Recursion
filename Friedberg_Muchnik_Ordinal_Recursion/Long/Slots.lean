module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Hit
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Clock

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {X : Γ → Obj β}

noncomputable def sideIndex (i : Bool) : StrictCofinalityIndex β :=
  if i then next h (start h) else start h

theorem obj_side (i : Bool) : obj h (sideIndex h i) = boolObj h i := by
  cases i <;> rfl

def Slots (i : Bool) (n m : StrictCofinalityIndex β) : Prop :=
  (stageClock h l).Slots (sideIndex h i) n m

noncomputable def rawSide (x : Obj β) := Short.left h l (Short.left h l x)

noncomputable def source (x : Obj β) :=
  branch (rawSide h l x = oneObj h) (oneObj h) (zeroObj h)

noncomputable def target (x : Obj β) :=
  branch (rawSide h l x = oneObj h) (zeroObj h) (oneObj h)

def Oriented (x : Obj β) : Prop :=
  Short.left h l x ≠ zeroObj h ∧ (rawSide h l x = zeroObj h ∨ rawSide h l x = oneObj h)

def Primary (x : Obj β) : Prop := Oriented h l x ∧ Short.right h l x = zeroObj h

def Reserve (x : Obj β) : Prop := Oriented h l x ∧ Short.right h l x = oneObj h

theorem simple_rawSide (x : Simple v X) : Simple v (fun a => rawSide h l (X a)) :=
  Short.simple_left h l (Short.simple_left h l x)

theorem simple_source (x : Simple v X) : Simple v (fun a => source h l (X a)) :=
  simple_branch ((simple_rawSide h l x).eq (Term.param _).simple)
    (Term.param _).simple (Term.param _).simple

theorem simple_target (x : Simple v X) : Simple v (fun a => target h l (X a)) :=
  simple_branch ((simple_rawSide h l x).eq (Term.param _).simple)
    (Term.param _).simple (Term.param _).simple

theorem oriented_test (x : Simple v X) : Bounded Mem v (fun a => Oriented h l (X a)) :=
  (Short.simple_ne (Short.simple_left h l x) (Term.param _).simple).conj
    (((simple_rawSide h l x).eq (Term.param _).simple).disj
      ((simple_rawSide h l x).eq (Term.param _).simple))

theorem primary_test (x : Simple v X) : Bounded Mem v (fun a => Primary h l (X a)) :=
  (oriented_test h l x).conj ((Short.simple_right h l x).eq (Term.param _).simple)

theorem reserve_test (x : Simple v X) : Bounded Mem v (fun a => Reserve h l (X a)) :=
  (oriented_test h l x).conj ((Short.simple_right h l x).eq (Term.param _).simple)

theorem source_eq {x : Obj β} (p : Oriented h l x) : source h l x = rawSide h l x := by
  rcases p.2 with e | e <;> simp [source, branch, e, zero_ne_one h]

theorem target_eq {x : Obj β} {i : Bool} (e : source h l x = boolObj h i) :
    target h l x = boolObj h (!i) := by
  cases i <;> by_cases p : rawSide h l x = oneObj h <;>
    simp [target, source, branch, boolObj, p, zero_ne_one h, (zero_ne_one h).symm] at e ⊢

variable {i : Bool} {n m : StrictCofinalityIndex β}

theorem Slots.stages (v : Slots h l i n m) :
    Primary h l (obj h n) ∧ source h l (obj h n) = boolObj h i ∧
      Reserve h l (obj h m) ∧ source h l (obj h m) = boolObj h i ∧ next h n = m := by
  have p := Priority.Clock.Slots.consecutive v (clock_laws _ _)
  have nm := le_antisymm ((next_le h _ _).2 p.1) (p.2 _ (next_gt h n))
  obtain ⟨u, t, rfl, rfl⟩ := v
  have d : obj h (sideIndex h i) = zeroObj h ∨ obj h (sideIndex h i) = oneObj h := by
    cases i
    · exact .inl rfl
    · exact .inr rfl
  have orient (w : StrictCofinalityIndex β) : Oriented h l (obj h ((stageClock h l).pair
      ((stageClock h l).pair (sideIndex h i) u) w)) := by
    simp only [Oriented, rawSide, Short.left_at, stageClock, first_pair, ne_eq, eq_zero]
    exact ⟨t.ne', by rw [eq_zero] at d; exact d⟩
  refine ⟨⟨orient _, ?_⟩, (source_eq h l (orient _)).trans ?_,
    ⟨orient _, ?_⟩, (source_eq h l (orient _)).trans ?_, nm⟩
  · simp only [Short.right_at, stageClock, second_pair]
    rfl
  · simp only [rawSide, Short.left_at, stageClock, first_pair, obj_side]
  · simp only [Short.right_at, stageClock, second_pair]
    rfl
  · simp only [rawSide, Short.left_at, stageClock, first_pair, obj_side]

theorem key_eq {n : StrictCofinalityIndex β} (o : Oriented h l (obj h n))
    (s : source h l (obj h n) = boolObj h i) :
    (stageClock h l).pair (sideIndex h i) (second (first n)) = first n ∧
      (stageClock h l).zero < first n := by
  rw [source_eq h l o, ← obj_side h, rawSide, Short.left_at, Short.left_at, obj_eq] at s
  have e := o.1
  rw [Short.left_at, ne_eq, eq_zero] at e
  refine ⟨?_, lt_of_le_of_ne (show (0 : Ordinal.{u}) ≤ (first n).val from zero_le) (Ne.symm e)⟩
  simp only [← s, stageClock, pair_split]

theorem slots_iff : Slots h l i n m ↔
    Primary h l (obj h n) ∧ source h l (obj h n) = boolObj h i ∧ next h n = m := by
  refine ⟨fun e => ⟨e.stages h l |>.1, (e.stages h l).2.1, (e.stages h l).2.2.2.2⟩, ?_⟩
  rintro ⟨p, s, rfl⟩
  obtain ⟨k, a⟩ := key_eq h l p.1 s
  have e := p.2
  rw [Short.right_at, eq_zero] at e
  have z : n = (stageClock h l).pair (first n) (stageClock h l).zero := by
    rw [show (stageClock h l).zero = second n from e.symm, stageClock, pair_split]
  have v := (clock_laws (kappa_limit h) (kappa_closed h l)).next _ a
  rw [← z] at v
  refine ⟨second (first n), ?_⟩
  rw [k]
  exact ⟨a, z, le_antisymm ((next_le h _ _).mpr v.1) (v.2 _ (next_gt h n))⟩

theorem reserve_iff : (∃ n, Slots h l i n m) ↔
    Reserve h l (obj h m) ∧ source h l (obj h m) = boolObj h i := by
  constructor
  · rintro ⟨n, v⟩
    exact ⟨(v.stages h l).2.2.1, (v.stages h l).2.2.2.1⟩
  · rintro ⟨p, s⟩
    obtain ⟨k, a⟩ := key_eq h l p.1 s
    have e : second m = (stageClock h l).one := (obj_eq h _ _).mp
      ((Short.right_at h l m).symm.trans p.2)
    refine ⟨(stageClock h l).pair (first m) (stageClock h l).zero, second (first m), ?_⟩
    rw [k]
    exact ⟨a, rfl, by rw [← e, stageClock, pair_split]⟩

end
end OrdinalRecursion.Long
