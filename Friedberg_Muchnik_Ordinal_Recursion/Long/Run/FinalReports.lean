module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.RequestLarge
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalStrict

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Labels

variable (t : Labels h l ρ)

def Log (Y : Option (Block β)) (e : Event β ρ) (a : Obj β) : Prop :=
  match Y with
  | none => a = t.outerCode e
  | some y => a = t.innerCode e ∧ e.block = y

def LogAt (Y : Option (Block β)) (u : Input β) (j n k y b x a : Obj β) : Prop :=
  match Y with
  | none => a = t.outerAt k x b n (t.eventBirth u k y b) j (t.eventSide u k)
  | some z => a = t.innerAt k b n (t.eventBirth u k y b) j (t.eventSide u k) ∧ x = blockObj h z

def Entry (Y : Option (Block β)) (u : Input β) (j n a : Obj β) : Prop :=
  ∃ i : Fin 5, ∃ y, Mem y u.bound ∧ ∃ b, Cut ρ b ∧ ∃ q, Mem q u.bound ∧
    ∃ x, Mem x u.bound ∧ t.Declared u j (Eval.tag h i.val) y b q x ∧
      t.LogAt Y u j n (Eval.tag h i.val) y b x a

section Tests

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {U : Γ → Input β}
  {J N K Y B X W : Γ → Obj β}

theorem bounded_logAt (z : Option (Block β)) (u : Input.SimpleFields v U)
    (j : Simple v J) (n : Simple v N) (k : Simple v K) (y : Simple v Y) (b : Simple v B)
    (x : Simple v X) (a : Simple v W) :
    Bounded Mem v (fun w => t.LogAt z (U w) (J w) (N w) (K w) (Y w) (B w) (X w) (W w)) := by
  have r := t.simple_eventBirth u k y b
  have s := t.simple_eventSide u k
  cases z with
  | none => exact a.eq (t.simple_outerAt k x b n r j s)
  | some z => exact (a.eq (t.simple_innerAt k b n r j s)).conj ((x.eq (Term.param _).simple))

theorem bounded_entry (z : Option (Block β)) (u : Input.SimpleFields v U)
    (j : Simple v J) (n : Simple v N) (a : Simple v W) :
    Bounded Mem v (fun w => t.Entry z (U w) (J w) (N w) (W w)) := by
  unfold Entry
  apply Bounded.finite_or (.param (zeroObj h))
  intro i
  have y := (Term.last (v := v)).lift.lift.lift.simple
  have b := (Term.last (v := Bind v)).lift.lift.simple
  have q := (Term.last (v := Bind (Bind v))).lift.simple
  have k := (Term.param (v := Bind (Bind (Bind (Bind v)))) (Eval.tag h i.val)).simple
  have d := t.bounded_declared u.lift.lift.lift.lift j.lift.lift.lift.lift
    k y b q Term.last.simple
  have e := t.bounded_logAt z u.lift.lift.lift.lift j.lift.lift.lift.lift n.lift.lift.lift.lift
    k y b Term.last.simple a.lift.lift.lift.lift
  exact u.bound.bex ((Term.param (point h t.card.1)).simple.bex
    (u.bound.lift.lift.bex (u.bound.lift.lift.lift.bex (d.conj e))))

end Tests

variable {t}

theorem log_iff {a : Obj β} {z : Option (Block β)} {u : Input β} {y j : Obj β}
    (ij : obj h e.index = j)
    (si : boolObj h e.side = t.eventSide u (Eval.tag h e.kind.val))
    (br : obj h e.birth = t.eventBirth u (Eval.tag h e.kind.val) y (t.labelObj e.label)) :
    t.LogAt z u j (obj h e.time) (Eval.tag h e.kind.val) y (t.labelObj e.label)
      (blockObj h e.block) a ↔ t.Log z e a := by
  cases z <;> simp only [LogAt, Log, outerCode, innerCode, ij, si, br, blockObj_eq]

end Labels

namespace Run

theorem Metadata.event_side (u : R.Metadata) (n : StrictCofinalityIndex β) (k : Obj β) :
    ∃ i, boolObj h i = t.eventSide (R.step n) k := by
  rw [Labels.eventSide, u.src, u.dst]
  unfold source target branch
  split <;> split
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem Metadata.log (u : R.Metadata) (z : Option (Block β)) (a : Obj β) :
    (∃ n, t.Entry z (R.step n) (obj h (R.index n)) (obj h n) a) ↔
    ∃ e, t.Log z e a ∧ R.Actual e := by
  constructor
  · rintro ⟨n, i, y, hy, b, cb, q, hq, x, hx, v, f⟩
    obtain ⟨y, rfl⟩ := of_block_cut h (u.below _ _ hy)
    obtain ⟨q, rfl⟩ := of_block_cut h (u.below _ _ hq)
    obtain ⟨x, rfl⟩ := of_block_cut h (u.below _ _ hx)
    obtain ⟨b, rfl⟩ := t.of_label_cut cb
    obtain ⟨r, e⟩ := of_cut h
      (t.eventBirth_cut (R.step n) (Eval.tag h i.val) (blockObj h y) (t.labelObj b))
    obtain ⟨s, g⟩ := u.event_side n (Eval.tag h i.val)
    let E : Event β ρ := ⟨i, x, b, n, r, R.index n, s⟩
    exact ⟨E, (Labels.log_iff (t := t) (e := E) rfl g e.symm).mp f, y, q, v, rfl, g, e.symm⟩
  · rintro ⟨e, v, y, q, p, m, g, w⟩
    exact ⟨e.time, e.kind, _, p.1, _, t.labelObj_cut e.label, _, p.2.2.1, _, p.2.2.2.1, p,
      (Labels.log_iff (t := t) (e := e) ((obj_eq h _ _).mpr m) g w).mpr v⟩

theorem Metadata.strict_log (u : R.Metadata) (z : Option (Block β)) :
    StrictPredicate Mem (fun a => ∃ e, t.Log z e a ∧ R.Actual e) := by
  have x := @Term.coord (Obj β) 1
  exact (u.scan (v := coords 1) (fun w n s j => t.Entry z s j n (w 0))
    (t.bounded_entry z (Input.simple_unpack (High.simple_fst Term.last.simple))
      (High.simple_snd Term.last.simple) Term.last.lift.simple (x 0).lift.lift.simple)).congr
        (fun w => u.log z (w 0))

theorem Metadata.strict_outer (u : R.Metadata) : StrictPredicate Mem (t.AllOuter R.Actual) :=
  u.strict_log none

theorem strict_bits (u : R.Metadata) (k : R.Dynamics) (y : Block β) :
    StrictPredicate Mem (fun w => ∃ m b, w = t.bitCode m b ∧ R.Bit y b m) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have b := (Term.last (v := coords (α := Obj β) 1)).lift
  have m := Term.last (v := Bind (coords (α := Obj β) 1))
  have x := (Term.coord (α := Obj β) (n := 1) 0).lift.lift.simple
  have a := (b.simple.mem (Term.param (point h t.card.1)).simple).conj
    ((m.simple.mem (Term.param (domain h l)).simple).conj
      (x.eq (t.simple_bitAt m.simple b.simple)))
  apply ((SigmaOne.strict (.matrix a)).conj ((u.strict_bit y).apply b m)).ex.ex.congr
  intro w
  constructor
  · rintro ⟨b, m, ⟨cb, cm, e⟩, f⟩
    obtain ⟨b, rfl⟩ := t.of_label_cut cb
    obtain ⟨m, rfl⟩ := of_cut h cm
    exact ⟨m, b, e, (bitLine_iff u k _ _ _).mp f⟩
  · rintro ⟨m, b, e, f⟩
    exact ⟨_, _, ⟨t.labelObj_cut b, obj_cut h m, e⟩, (bitLine_iff u k _ _ _).mpr f⟩

theorem strict_inner (u : R.Metadata) (k : R.Dynamics) (y : Block β) :
    StrictPredicate Mem (t.AllInner R.Actual R.Bit y) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  apply (SigmaTwo.disj (u.strict_log (some y)) (strict_bits u k y)).congr
  intro w
  exact or_congr (exists_congr fun _ => and_assoc) Iff.rfl

end Run
end
end OrdinalRecursion.Long
