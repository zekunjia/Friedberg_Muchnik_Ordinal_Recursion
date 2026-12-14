module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Archive
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Window

@[expose] public section

namespace OrdinalRecursion.Long.Labels
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : ObjRel4 β} {O : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

variable (t : Labels h l ρ)

def Attend (n cut op y b : Obj β) :=
  Primary h l n ∧ Mem y op ∧ Mem b cut ∧ t.ValidSide y b (Long.source h l n)

noncomputable def attendance (s n cut op : Obj β) :=
  select h (productObj s s) (fun x => t.Attend n cut op (fst x) (snd x))

def Remains (h : IsSuccLimit β) (l : CofBelow β) (s G n y b r : Obj β) : Prop :=
  r = n ∨ Mem r n ∧ (prior h l G r).Visited y b ∧
    ∀ m, Mem m n → Mem r m → ∀ a, Mem a b → ¬OldBit h l G s m y a

def Initial (s G n y b r : Obj β) : Prop :=
  (t.AboveKappa ∧ r = zeroObj h) ∨
    (¬t.AboveKappa ∧ Remains h l s G n y b r ∧ ∀ k, Mem k r → ¬Remains h l s G n y b k)

noncomputable def initialTable (s G n : Obj β) :=
  cube h s (t.Initial s G (untilAt h l n))

section
variable {S G N Y B R C A : Γ → Obj β}

theorem attend_test (hn : Simple v N) (hc : Simple v C) (ha : Simple v A)
    (hy : Simple v Y) (hb : Simple v B) :
    Bounded Mem v (fun w => t.Attend (N w) (C w) (A w) (Y w) (B w)) :=
  (primary_test h l hn).conj ((hy.mem ha).conj ((hb.mem hc).conj
    (t.bounded_validSide hy hb (simple_source h l hn))))

theorem simple_attendance (hs : Simple v S) (hn : Simple v N) (hc : Simple v C)
    (ha : Simple v A) : Simple v (fun w => t.attendance (S w) (N w) (C w) (A w)) :=
  simple_select h (simple_product hs hs)
    (t.attend_test hn.lift hc.lift ha.lift
      (simple_fst Term.last.simple) (simple_snd Term.last.simple))

theorem remains_test (h : IsSuccLimit β) (l : CofBelow β) (hs : Simple v S)
    (hg : Simple v G) (hn : Simple v N) (hy : Simple v Y) (hb : Simple v B) (hr : Simple v R) :
    Bounded Mem v (fun w => Remains h l (S w) (G w) (N w) (Y w) (B w) (R w)) := by
  have seen := (simple_prior h l hg hr).visited hy hb
  have m := (Term.last (v := v)).simple
  have a := (Term.last (v := Bind v)).simple
  have hit := hs.lift.lift.bex ((simple_prior h l hg.lift m).lift.lift.chosen
    hy.lift.lift.lift a.lift Term.last.simple)
  exact (hr.eq hn).disj ((hr.mem hn).conj (seen.conj
    (hn.ball ((hr.lift.mem m).implies (hb.lift.ball hit.neg)))))

theorem initial_test (hs : Simple v S) (hg : Simple v G) (hn : Simple v N)
    (hy : Simple v Y) (hb : Simple v B) (hr : Simple v R) :
    Bounded Mem v (fun w => t.Initial (S w) (G w) (N w) (Y w) (B w) (R w)) := by
  have a := const_bounded (v := v) h t.AboveKappa
  have r := remains_test h l hs hg hn hy hb hr
  have q := remains_test h l hs.lift hg.lift hn.lift hy.lift hb.lift Term.last.simple
  exact (a.conj (hr.eq (Term.param _).simple)).disj (a.neg.conj (r.conj (hr.ball q.neg)))

theorem simple_initial (hs : Simple v S) (hg : Simple v G) (hn : Simple v N) :
    Simple v (fun w => t.initialTable (S w) (G w) (N w)) := by
  have x := (Term.last (v := v)).simple
  exact simple_cube h hs (t.initial_test hs.lift hg.lift (simple_until h l hn.lift)
    (simple_fst (simple_fst x)) (simple_snd (simple_fst x)) (simple_snd x))

end

variable {s n g c op y b r : Obj β}

theorem attendance_iff : Mem (Eval.pair y b) (t.attendance s n c op) ↔
    Mem y s ∧ Mem b s ∧ t.Attend n c op y b := by
  have q := (@Term.coord (Obj β) 1 0).simple
  have e := t.attend_test (Term.param n).simple (Term.param c).simple (Term.param op).simple
    (simple_fst q) (simple_snd q)
  rw [attendance, mem_select h _ (P := fun z => t.Attend n c op (fst z) (snd z)) e,
    pair_prod, fst_pair, snd_pair, and_assoc]

theorem initial_iff : RowAt (t.initialTable s g n) (Eval.pair y b) r ↔
    Mem y s ∧ Mem b s ∧ Mem r s ∧ t.Initial s g (untilAt h l n) y b r := by
  have q := (@Term.coord (Obj β) 1 0).simple
  exact cube_iff h s (P := t.Initial s g (untilAt h l n))
    (t.initial_test (Term.param s).simple (Term.param g).simple (Term.param _).simple
      (simple_fst (simple_fst q)) (simple_snd (simple_fst q)) (simple_snd q))

theorem initial_exists (s g : Obj β) (j : StrictCofinalityIndex β) (y b : Obj β) :
    ∃ i, i ≤ j ∧ t.Initial s g (obj h j) y b (obj h i) := by
  by_cases e : t.AboveKappa
  · exact ⟨start h, show (0 : Ordinal.{u}) ≤ j.val from zero_le, .inl ⟨e, rfl⟩⟩
  let F := {i : StrictCofinalityIndex β | Remains h l s g (obj h j) y b (obj h i)}
  obtain ⟨i, m, p⟩ := wellFounded_lt.has_min F ⟨j, .inl rfl⟩
  have le : i ≤ j := le_of_not_gt (p j (.inl rfl))
  refine ⟨i, le, .inr ⟨e, m, ?_⟩⟩
  intro x hx
  obtain ⟨k, ki, rfl⟩ := (Schedule.within h).1 hx
  exact fun a => p _ a ki

end OrdinalRecursion.Long.Labels
