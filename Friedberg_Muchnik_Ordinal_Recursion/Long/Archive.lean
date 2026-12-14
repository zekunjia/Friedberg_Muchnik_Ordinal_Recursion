module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Select
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Snapshot

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule High

universe u

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  (h : IsSuccLimit β) (l : CofBelow β) {N G S X : Γ → Obj β}
  {n g s i q m y b : Obj β}

def OpenBefore (n G y : Obj β) : Prop :=
  ∀ r, Mem r n → ¬(prior h l G r).Closed y

def OldBit (G s m y b : Obj β) : Prop :=
  ∃ q, Mem q s ∧ (prior h l G m).Chosen y b q

def PastFlag (held : Bool) (n G s i q : Obj β) : Prop :=
  ∃ r, Mem r n ∧ (prior h l G r).dst = i ∧ ∃ y, Mem y s ∧ ∃ b, Mem b s ∧
    if held then (prior h l G r).Chosen y b q else (prior h l G r).Candidate y b q

noncomputable def opens (n G s : Obj β) : Obj β := select h s (OpenBefore h l n G)

noncomputable def oldBits (n G s : Obj β) : Obj β :=
  select h (productObj n (productObj s s)) fun x =>
    OldBit h l G s (fst x) (fst (snd x)) (snd (snd x))

noncomputable def flags (held : Bool) (n G s : Obj β) : Obj β :=
  select h (productObj (Decision.two h) s) fun x => PastFlag h l held n G s (fst x) (snd x)

noncomputable def archive (n G s : Obj β) : Obj β := flags h l false n G s
noncomputable def rest (n G s : Obj β) : Obj β := flags h l true n G s

theorem bounded_openBefore (hn : Simple v N) (g : Simple v G) (x : Simple v X) :
    Bounded Mem v (fun w => OpenBefore h l (N w) (G w) (X w)) :=
  hn.ball ((simple_prior h l g.lift Term.last.simple).closed x.lift).neg

theorem old_test (g : Simple v G) (hs : Simple v S) (x : Simple v X) :
    Bounded Mem v (fun w =>
      OldBit h l (G w) (S w) (fst (X w)) (fst (snd (X w))) (snd (snd (X w)))) :=
  hs.bex ((simple_prior h l g (simple_fst x)).lift.chosen
    (simple_fst (simple_snd x)).lift (simple_snd (simple_snd x)).lift Term.last.simple)

theorem flag_test (held : Bool) (hn : Simple v N) (g : Simple v G)
    (hs : Simple v S) (x : Simple v X) :
    Bounded Mem v (fun w => PastFlag h l held (N w) (G w) (S w) (fst (X w)) (snd (X w))) := by
  have r := simple_prior h l g.lift Term.last.simple
  have y := (Term.last (v := Bind v)).lift.simple
  have q := (simple_snd x).lift.lift.lift
  have i := r.dst.eq (simple_fst x).lift
  cases held
  · exact hn.bex (i.conj (hs.lift.bex (hs.lift.lift.bex
      (r.lift.lift.candidate y Term.last.simple q))))
  · exact hn.bex (i.conj (hs.lift.bex (hs.lift.lift.bex
      (r.lift.lift.chosen y Term.last.simple q))))

theorem simple_opens (hn : Simple v N) (g : Simple v G) (hs : Simple v S) :
    Simple v (fun w => opens h l (N w) (G w) (S w)) :=
  simple_select h (P := fun w => OpenBefore h l (N w) (G w)) hs
    (bounded_openBefore h l hn.lift g.lift Term.last.simple)

theorem simple_oldBits (hn : Simple v N) (g : Simple v G) (hs : Simple v S) :
    Simple v (fun w => oldBits h l (N w) (G w) (S w)) :=
  simple_select h (P := fun w x => OldBit h l (G w) (S w) (fst x) (fst (snd x)) (snd (snd x)))
    (simple_product hn (simple_product hs hs)) (old_test h l g.lift hs.lift Term.last.simple)

theorem simple_flags (held : Bool) (hn : Simple v N) (g : Simple v G) (hs : Simple v S) :
    Simple v (fun w => flags h l held (N w) (G w) (S w)) :=
  simple_select h (P := fun w x => PastFlag h l held (N w) (G w) (S w) (fst x) (snd x))
    (simple_product (Term.param _).simple hs)
    (flag_test h l held hn.lift g.lift hs.lift Term.last.simple)

theorem simple_archive (hn : Simple v N) (g : Simple v G) (hs : Simple v S) :
    Simple v (fun w => archive h l (N w) (G w) (S w)) :=
  simple_flags h l false hn g hs

theorem simple_rest (hn : Simple v N) (g : Simple v G) (hs : Simple v S) :
    Simple v (fun w => rest h l (N w) (G w) (S w)) :=
  simple_flags h l true hn g hs

theorem mem_opens : Mem y (opens h l n g s) ↔
    Mem y s ∧ ∀ r, Mem r n → ¬(prior h l g r).Closed y :=
  mem_select h s (P := OpenBefore h l n g)
    (bounded_openBefore h l (Term.param _).simple (Term.param _).simple (Term.coord 0).simple)

theorem mem_oldBits : Mem (Eval.triple m y b) (oldBits h l n g s) ↔
    Mem m n ∧ Mem y s ∧ Mem b s ∧ ∃ q, Mem q s ∧ (prior h l g m).Chosen y b q := by
  rw [oldBits, mem_select h _ (P := fun x => OldBit h l g s (fst x) (fst (snd x)) (snd (snd x)))
    (old_test h l (Term.param _).simple (Term.param _).simple (Term.coord 0).simple)]
  have e : Mem (Eval.triple m y b) (productObj n (productObj s s)) ↔ Mem m n ∧ Mem y s ∧ Mem b s :=
    ZFSet.pair_mem_prod.trans (and_congr Iff.rfl ZFSet.pair_mem_prod)
  rw [e]
  simp only [Eval.triple, fst_pair, snd_pair, and_assoc, OldBit]

theorem mem_flags (held : Bool) : Mem (Eval.pair i q) (flags h l held n g s) ↔
    Mem i (Decision.two h) ∧ Mem q s ∧ PastFlag h l held n g s i q := by
  rw [flags, mem_select h _ (P := fun x => PastFlag h l held n g s (fst x) (snd x))
    (flag_test h l held (Term.param _).simple (Term.param _).simple (Term.param _).simple
      (Term.coord 0).simple)]
  have e : Mem (Eval.pair i q) (productObj (Decision.two h) s) ↔
      Mem i (Decision.two h) ∧ Mem q s := ZFSet.pair_mem_prod
  rw [e, fst_pair, snd_pair, and_assoc]

theorem mem_archive : Mem (Eval.pair i q) (archive h l n g s) ↔
    Mem i (Decision.two h) ∧ Mem q s ∧
    ∃ r, Mem r n ∧ (prior h l g r).dst = i ∧ ∃ y, Mem y s ∧ ∃ b, Mem b s ∧
      (prior h l g r).Candidate y b q :=
  mem_flags h l false

theorem mem_rest : Mem (Eval.pair i q) (rest h l n g s) ↔
    Mem i (Decision.two h) ∧ Mem q s ∧
    ∃ r, Mem r n ∧ (prior h l g r).dst = i ∧ ∃ y, Mem y s ∧ ∃ b, Mem b s ∧
      (prior h l g r).Chosen y b q :=
  mem_flags h l true

end
end OrdinalRecursion.Long
