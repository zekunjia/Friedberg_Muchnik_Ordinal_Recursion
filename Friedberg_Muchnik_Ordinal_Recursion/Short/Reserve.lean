module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Visit

@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

noncomputable def oldRow (G t : Obj β) :=
  marker (cell h l G (birth (cell h l G t)))

def ReserveAt (n G k r t C : Obj β) : Prop :=
  ∃ i v, Source h l (clockLabel h l t) i ∧ v = oldRow h l G t ∧
    Issue h l n G k i v (testRow h l v)
      (packet k i (zeroObj h) (oneObj h) (clockLabel h l t) r (zeroObj h) (zeroObj h)) C

noncomputable def idle (h : IsSuccLimit β) (k r : Obj β) :=
  blank h (packet k (zeroObj h) (zeroObj h) (zeroObj h)
    (zeroObj h) r (zeroObj h) (zeroObj h))

def Rest (n G k r C : Obj β) : Prop :=
  ((¬∃ t, Mem t n ∧ Pending h l n G t) ∧ C = idle h k r) ∨
    ∃ t, Pending h l n G t ∧ ReserveAt h l n G k r t C

section
variable {Γ : Type (u + 1)} {s : Scope Γ (Obj β)}
  {n G k r t C : Γ → Obj β}

theorem simple_old (hg : Term s G) (ht : Term s t) :
    Simple s (fun z => oldRow h l (G z) (t z)) := by
  unfold oldRow marker birth
  fm_cells

theorem reserve_test (hn : Term s n) (hg : Term s G) (hk : Term s k)
    (hr : Term s r) (ht : Term s t) (hc : Term s C) :
    SigmaOne Mem s (fun z => ReserveAt h l (n z) (G z) (k z) (r z) (t z) (C z)) := by
  have m := (Term.last (v := s)).lift
  have u := ht.lift.lift.simple
  have a := simple_left h l (simple_left h l (simple_left h l u))
  have p := source_test h l a m
  have q := Term.last.simple.eq (simple_old h l hg.lift.lift ht.lift.lift)
  have z := Term.param (v := Bind (Bind s)) (zeroObj h)
  have b := Eval.simple_pair (Eval.simple_pair hk.lift.lift.simple m.simple)
    (Eval.simple_pair z.simple (Term.param (oneObj h)).simple)
  have c := Eval.simple_pair (Eval.simple_pair a hr.lift.lift.simple)
    (Eval.simple_pair z.simple z.simple)
  have g := issue_test h l hn.lift.lift hg.lift.lift hk.lift.lift m .last
    (simple_testRow h l .last) (Eval.simple_pair b c) hc.lift.lift
  exact ((SigmaOne.matrix p).conj ((SigmaOne.matrix q).conj g)).ex.ex

theorem rest_test (hn : Term s n) (hg : Term s G) (hk : Term s k)
    (hr : Term s r) (hc : Term s C) :
    SigmaOne Mem s (fun z => Rest h l (n z) (G z) (k z) (r z) (C z)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have p := pending_test h l hn.lift hg.lift .last
  have z := Term.param (v := s) (zeroObj h)
  have a := packet_simple hk z z z z hr z z
  have b := hc.simple.eq (Eval.simple_pair a z.simple)
  exact (SigmaOne.matrix ((hn.simple.bex p).neg.conj b)).disj
    ((SigmaOne.matrix p).conj (reserve_test h l hn.lift hg.lift hk.lift hr.lift .last hc.lift)).ex

end

variable {m n t : StrictCofinalityIndex β} {G k r C D : Obj β}

theorem reserve_iff : ReserveAt h l (obj h m) G k r (obj h n) C ↔
    Issue h l (obj h m) G k (boolObj h (Base.src h n)) (oldRow h l G (obj h n))
      (testRow h l (oldRow h l G (obj h n)))
      (packet k (boolObj h (Base.src h n)) (zeroObj h) (oneObj h) (obj h (who n)) r
        (zeroObj h) (zeroObj h)) C := by
  simp only [ReserveAt, who_at, source_iff, Base.src]
  constructor
  · rintro ⟨_, _, rfl, rfl, p⟩; exact p
  · exact fun p => ⟨_, _, rfl, rfl, p⟩

theorem next_injective (e : next h n = next h t) : n = t := by
  apply le_antisymm
  · exact le_of_not_gt fun a => (next_gt h n).not_ge (e.le.trans ((next_le h _ _).2 a))
  · exact le_of_not_gt fun a => (next_gt h t).not_ge (e.ge.trans ((next_le h _ _).2 a))

theorem rest_exists (m : StrictCofinalityIndex β) (G k r : Obj β) :
    ∃ C, Rest h l (obj h m) G k r C := by
  by_cases p : ∃ t, Mem t (obj h m) ∧ Pending h l (obj h m) G t
  · obtain ⟨t, _, q⟩ := p
    obtain ⟨n, _, rfl, _⟩ := (pending_iff h l _ _ _).1 q
    suffices ∃ C, ReserveAt h l (obj h m) G k r (obj h n) C by
      obtain ⟨C, a⟩ := this
      exact ⟨_, .inr ⟨_, q, a⟩⟩
    simp only [reserve_iff]
    exact issue_exists h l _ _ _ _ _ _ _
  · exact ⟨_, .inl ⟨p, rfl⟩⟩

theorem Rest.unique (a : Rest h l (obj h m) G k r C) (b : Rest h l (obj h m) G k r D) :
    C = D := by
  rcases a with ⟨no, rfl⟩ | ⟨t, p, g⟩ <;> rcases b with ⟨no', rfl⟩ | ⟨u, q, f⟩
  · rfl
  · exact (no ⟨_, q.1.1, q⟩).elim
  · exact (no' ⟨_, p.1.1, p⟩).elim
  · obtain ⟨n, e, rfl, _⟩ := (pending_iff h l _ _ _).1 p
    obtain ⟨v, e', rfl, _⟩ := (pending_iff h l _ _ _).1 q
    obtain rfl := next_injective h (e.trans e'.symm)
    exact Issue.unique h l ((reserve_iff h l).1 g) ((reserve_iff h l).1 f)

end OrdinalRecursion.Short
