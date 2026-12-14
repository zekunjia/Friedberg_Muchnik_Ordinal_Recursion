module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.LifetimeRead

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
    {t : Labels h l ρ} {d : Displays h} {R : Run t d}
    {G S : StrictCofinalityIndex β → Obj β} {e : Evaluator h} {c : Offer β ρ}
    {E A : Obj β → Obj β → Prop} {T : Ordinal.{u} → Ordinal.{u}}
    {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β}
    {z : Obj β} {M : ObjRel3 β} {J : ObjRel3 β} {raw : StrictCofinalityIndex β → Obj β}

structure Proposals (R : Run t d) (G S : StrictCofinalityIndex β → Obj β)
    (e : Evaluator h) : Prop where
  life : R.Lifetimes G
  pass : ∀ n i q U V w, (R.step n).dst = boolObj h i → Mem q (R.step n).bound →
    d.ReadTriple l (d.table n) q U V w → (Mem q (S n) ↔ R.ledger.Pass Mem i n U V)
  tried : ∀ n y b q, (R.step n).Candidate y b q ↔
    Mem y (R.step n).bound ∧ Mem b (R.step n).bound ∧ Mem q (R.step n).bound ∧
    (R.step n).Visited y b ∧ t.Free (R.step n) (G n) y b ∧ Mem q (S n) ∧
    t.Compute d e (R.step n) y b q

namespace Proposals

variable (p : R.Proposals G S e)
include p

theorem bounds (n : StrictCofinalityIndex β) (y b q : Obj β) (v : (R.step n).Candidate y b q) :
    Mem y (R.step n).bound ∧ Mem b (R.step n).bound ∧ Mem q (R.step n).bound := by
  obtain ⟨a, b, c, _⟩ := (p.tried n _ _ _).mp v
  exact ⟨a, b, c⟩

theorem candidate_label (n : StrictCofinalityIndex β) (y b q : Obj β)
    (v : (R.step n).Candidate y b q) :
    Cut ρ b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, s⟩, _⟩ := (p.tried n _ _ _).mp v
  exact s.2.1

variable (a : R.Metadata) (ex : R.Execution E T L O P z A M J e.mat raw)
include a ex

theorem proposal (v : R.Candidate c) :
    (R.step c.start).Candidate (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q) := by
  obtain ⟨y, b, _⟩ := p.life.birth_mem v.birth
  have q := v.present a le_rfl
  have free := (p.life.free_iff a v.visit v.birth).mpr v.unfinished
  have ready := v.1.2.2.2.2.2.2.1
  obtain ⟨w, g, m⟩ := v.1.2.2.2.2.2.2.2
  have read : d.ReadTriple l (d.table c.start) (blockObj h c.q) c.pos c.neg w :=
    (d.read_iff l _ _ _).mpr g
  have pass := (p.pass _ _ _ _ _ _ (v.start_dst a) q read).mpr v.2
  refine (p.tried _ _ _ _).mpr ⟨y, b, q, v.visit, free, pass, _,
    t.code d c.block c.label, c.pos, c.neg, w,
    t.argument_iff.mpr ⟨v.valid, v.start_src a, rfl⟩, ?_, ?_, ?_⟩
  · rw [a.table]
    exact (d.read_iff l _ _ _).mpr ready.2
  · rw [a.table]
    exact read
  · rw [p.life.oracle_eq a ex v.visit v.birth, ← ex.matrix]
    exact m

theorem candidate (n : StrictCofinalityIndex β) (y : Block β) (b : Set.Iio ρ) (q : Block β) :
    (R.step n).Candidate (blockObj h y) (t.labelObj b) (blockObj h q) ↔
    ∃ r m U V, R.Candidate ⟨y, b, r, n, m, q, U, V⟩ := by
  constructor
  · intro v
    obtain ⟨my, mb, mq, visit, free, passed, x, c, U, V, w, arg, read, g, m⟩ :=
      (p.tried _ _ _ _).mp v
    have visit' : R.Visit y b n := visit
    obtain ⟨valid, _, pri, side, lt⟩ := (p.life.visit_iff a).mp visit'
    have slot : Slots h l (t.source y b) n (next h n) := (slots_iff h l).mpr ⟨pri, side, rfl⟩
    obtain ⟨r, le, birth⟩ := p.life.birth_total _ _ _ my mb
    have no := (p.life.free_iff a visit' birth).mp free
    obtain ⟨_, _, rfl⟩ := t.argument_iff.mp arg
    rw [a.table] at read g
    have shown := (d.read_iff l _ _ _).mp read
    obtain rfl := t.shown_code shown
    have dst := (a.dst n).trans (target_eq h l side)
    have pass := (p.pass _ _ _ _ _ _ dst mq g).mp passed
    rw [p.life.oracle_eq a ex visit' birth, ← ex.matrix] at m
    exact ⟨r, next h n, U, V, ⟨valid, visit', birth, le, no, slot, ⟨lt, shown⟩,
      w, (d.read_iff l _ _ _).mp g, m⟩, pass⟩
  · rintro ⟨r, m, U, V, g⟩
    exact p.proposal a ex (c := ⟨y, b, r, n, m, q, U, V⟩) g

end Proposals
end
end OrdinalRecursion.Long.Run
