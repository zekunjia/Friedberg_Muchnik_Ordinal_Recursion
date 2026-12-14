module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Clock

@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {P : Obj β → Prop} {G x y : Obj β} {n : StrictCofinalityIndex β}

def Minimum (P : Obj β → Prop) (x : Obj β) : Prop :=
  Mem x (domain h l) ∧ P x ∧ ∀ y, Mem y x → ¬ P y

theorem minimum_exists (a : ∃ t, P (obj h t)) : ∃ x, Minimum h l P x := by
  obtain ⟨t, b, r⟩ := wellFounded_lt.has_min {t | P (obj h t)} a
  refine ⟨_, in_dom h l t, b, ?_⟩
  intro y hy p
  obtain ⟨u, lt, rfl⟩ := (within h).1 hy
  exact r u p lt

theorem Minimum.unique (a : Minimum h l P x) (b : Minimum h l P y) : x = y := by
  obtain ⟨t, rfl⟩ := (in_domain h l).1 a.1
  obtain ⟨u, rfl⟩ := (in_domain h l).1 b.1
  rcases lt_trichotomy t u with lt | rfl | lt
  · exact (b.2.2 _ ((obj_mem h _ _).2 lt) a.2.1).elim
  · rfl
  · exact (a.2.2 _ ((obj_mem h _ _).2 lt) b.2.1).elim

def HigherThan (n G r : Obj β) : Prop :=
  ∀ t, Mem t n →
    (Mem (marker (cell h l G t)) (domain h l) → Mem (marker (cell h l G t)) r) ∧
    (Mem (High.tripleTail (cell h l G t)) (domain h l) → Mem (High.tripleTail (cell h l G t)) r)

def Mark (n G r : Obj β) : Prop := Minimum h l (HigherThan h l n G) r

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a g b : Γ → Obj β}

theorem higher_test (ha : Term v a) (hg : Term v g) (hb : Term v b) :
    Bounded Mem v (fun w => HigherThan h l (a w) (g w) (b w)) := by
  have z := simple_cell h l hg.lift.simple Term.last.simple
  have m := simple_snd (simple_fst (simple_snd (simple_fst z)))
  have r := simple_snd (simple_snd z)
  have d := (Term.param (v := Bind v) (domain h l)).simple
  exact .ball ha ((m.mem d).implies (m.mem hb.lift.simple) |>.conj
    ((r.mem d).implies (r.mem hb.lift.simple)))

theorem mark_test (ha : Term v a) (hg : Term v g) (hb : Term v b) :
    Bounded Mem v (fun w => Mark h l (a w) (g w) (b w)) :=
  .conj (.mem hb (.param (domain h l))) <| .conj (higher_test h l ha hg hb)
    (.ball hb (higher_test h l ha.lift hg.lift .last).neg)

end

theorem field_bound {u : Obj β → Obj β}
    (su : Simple (coords 2) (fun w : Fin 2 → Obj β => u (w 0))) (n : StrictCofinalityIndex β) :
    ∃ b, ∀ t, Mem t (obj h n) → Mem (u t) (domain h l) → Mem (u t) (obj h b) := by
  let R := fun t v => Mem t (obj h n) ∧
    ((Mem (u t) (domain h l) ∧ v = u t) ∨ (¬Mem (u t) (domain h l) ∧ v = zeroObj h))
  have c := @Term.coord (Obj β) 2
  have inside := su.mem (Term.param (domain h l)).simple
  have strict : StrictGraph Mem R := SigmaOne.strict (.matrix
    ((Bounded.mem (c 0) (.param (obj h n))).conj
      ((inside.conj ((c 1).simple.eq su)).disj (inside.neg.conj (.eq (c 1) (.param (zeroObj h)))))))
  have full : TotalOn n.val R := by
    intro x hx
    by_cases w : Mem (u x) (domain h l)
    · refine ⟨u x, ⟨hx, .inl ⟨w, rfl⟩⟩, ?_⟩
      rintro z ⟨_, a | a⟩
      · exact a.2
      · exact (a.1 w).elim
    · refine ⟨zeroObj h, ⟨hx, .inr ⟨w, rfl⟩⟩, ?_⟩
      rintro z ⟨_, a | a⟩
      · exact (w a.1).elim
      · exact a.2
  have cod : ∀ x y, R x y → Cut (kappa β) y := by
    rintro x y ⟨_, ⟨i, rfl⟩ | ⟨_, rfl⟩⟩
    · exact i
    · exact obj_cut h (start h)
  have one : ∀ x y z, R x y → R x z → y = z :=
    fun _ _ _ p q => (full _ p.1).unique p q
  have down : ∀ x y, R x y → ∀ z, Mem z x → ∃ w, R z w := by
    intro x y p z zx
    exact (full _ ((ZFSet.isOrdinal_toZFSet n.val).isTransitive.mem_trans zx p.1)).exists
  obtain ⟨b, e⟩ := bounded_initial h l n.property strict (fun _ _ p => p.1) cod one down
  exact ⟨b, fun t ht i => e t _ ⟨ht, .inl ⟨i, rfl⟩⟩⟩

theorem mark_exists (n : StrictCofinalityIndex β) (G : Obj β) : ∃ r, Mark h l (obj h n) G r := by
  have z := simple_cell h l (Term.param G).simple (@Term.coord (Obj β) 2 0).simple
  obtain ⟨b, u⟩ := field_bound h l (u := fun t => marker (cell h l G t))
    (simple_snd (simple_fst (simple_snd (simple_fst z)))) n
  obtain ⟨c, v⟩ := field_bound h l (u := fun t => High.tripleTail (cell h l G t))
    (simple_snd (simple_snd z)) n
  refine minimum_exists h l ⟨max b c, fun t m => ⟨fun i => ?_, fun i => ?_⟩⟩
  · exact Ordinal.toZFSet_subset_toZFSet_iff.2
      (show b.val ≤ (max b c).val from le_max_left b c) (u t m i)
  · exact Ordinal.toZFSet_subset_toZFSet_iff.2
      (show c.val ≤ (max b c).val from le_max_right b c) (v t m i)

end OrdinalRecursion.Short
