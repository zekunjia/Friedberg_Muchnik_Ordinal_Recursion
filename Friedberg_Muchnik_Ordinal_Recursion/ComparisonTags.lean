module

public import Friedberg_Muchnik_Ordinal_Recursion.Diagonal

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet

universe u

variable {β : Ordinal.{u}} (h : IsSuccLimit β)
  {A B : Obj β → Prop} {e x y P N : Obj β}

def universalSet (y : Obj β) : Prop :=
  ∃ e x, y = Eval.pair e x ∧ sectionOfCode h e x

theorem universalSet_pair (e x : Obj β) :
    universalSet h (Eval.pair e x) ↔ sectionOfCode h e x := by
  constructor
  · rintro ⟨_, _, eq, m⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
    exact m
  · exact fun m => ⟨_, _, rfl, m⟩

theorem universalSet_native : Native1 Mem (universalSet h) := by
  have y := (@Term.coord (Obj β) 1 0).lift.lift
  have e := (Term.last (v := coords (α := Obj β) 1)).lift
  have eq := y.simple.eq (Eval.simple_pair e.simple Term.last.simple)
  have n := (FixedPoint.native h (universalTable_spec h)).apply e .last
  exact ((SigmaOne.matrix eq).conj n).ex.ex

theorem universalSet_section (b : Native1 Mem B) :
    ∃ e, ∀ x, B x ↔ universalSet h (Eval.pair e x) := by
  obtain ⟨e, v⟩ := (FixedPoint.universal h (universalTable_spec h) B).mp b
  exact ⟨e, fun x => (v x).symm.trans (universalSet_pair h e x).symm⟩

def tagSupportExpr : RudExpr 2 :=
  .bUnion (.var 1) (.sing (.orderedPair (.var 1) (.var 0)))

noncomputable def tagSupport (e P : Obj β) : Obj β :=
  tagSupportExpr.evalObj ![e, P]

theorem tagSupport_val (e P : Obj β) :
    (tagSupport e P).val = ZFSet.prod {e.val} P.val := by
  ext z
  simp only [tagSupport, tagSupportExpr, RudExpr.evalObj, RudExpr.mem_eval_bUnion,
    RudExpr.eval_sing, RudExpr.eval_orderedPair, mem_singleton, mem_prod, exists_eq_left]
  rfl

theorem mem_tagSupport :
    Mem y (tagSupport e P) ↔ ∃ x, Mem x P ∧ y = Eval.pair e x := by
  rw [Mem, tagSupport_val, mem_prod]
  constructor
  · rintro ⟨a, ha, x, hx, eq⟩
    obtain rfl := mem_singleton.mp ha
    exact ⟨objOfMem (y := P) hx, hx, Subtype.ext eq⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, mem_singleton.mpr rfl, _, hx, rfl⟩

theorem H.tagSupport_iff (tag : ∀ x, B x ↔ A (Eval.pair e x)) :
    H Mem B P N ↔ H Mem A (tagSupport e P) (tagSupport e N) := by
  constructor
  · rintro ⟨p, n⟩
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_tagSupport.mp hy
      exact (tag x).mp (p x hx)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_tagSupport.mp hy
      exact (tag x).not.mp (n x hx)
  · rintro ⟨p, n⟩
    exact ⟨fun x hx => (tag x).mpr (p _ (mem_tagSupport.mpr ⟨x, hx, rfl⟩)),
      fun x hx => (tag x).not.mpr (n _ (mem_tagSupport.mpr ⟨x, hx, rfl⟩))⟩

theorem strong_universalSet (b : Native1 Mem B) : Strong Mem B (universalSet h) := by
  obtain ⟨e, tag⟩ := universalSet_section h b
  refine ⟨fun P N U V => U = tagSupport e P ∧ V = tagSupport e N, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 4
    have img := fun i => Eval.simple_binary tagSupportExpr (Term.param e).simple (t i).simple
    exact .matrix (((t 2).simple.eq (img 0)).conj ((t 3).simple.eq (img 1)))
  · intro P N
    rw [H.tagSupport_iff tag]
    constructor
    · exact fun v => ⟨_, _, ⟨rfl, rfl⟩, v⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, v⟩
      exact v

theorem universalSet_complete :
    Native1 Mem (universalSet h) ∧ ∀ B, Native1 Mem B → Strong Mem B (universalSet h) :=
  ⟨universalSet_native h, fun _ => strong_universalSet h⟩

theorem Native3.tag_input {E : Obj β → Obj β → Obj β → Prop}
    (n : Native3 Mem E) (e : Obj β) :
    Native3 Mem (fun x U V => E (Eval.pair e x) U V) := by
  have t := @Term.coord (Obj β) 3
  have eq := Term.last.simple.eq (Eval.simple_pair (Term.param e).simple (t 0).lift.simple)
  exact ((SigmaOne.matrix eq).conj (n.apply .last (t 1).lift (t 2).lift)).ex.congr
    (by intro w; simp)

theorem weak_of_universalSet (b : Native1 Mem B) (w : Weak Mem (universalSet h) A) :
    Weak Mem B A := by
  obtain ⟨e, tag⟩ := universalSet_section h b
  obtain ⟨⟨P, v, f⟩, ⟨N, u, g⟩⟩ := w
  exact ⟨⟨_, v.tag_input e, fun x => (tag x).trans (f _)⟩,
    ⟨_, u.tag_input e, fun x => (tag x).not.trans (g _)⟩⟩

end

end OrdinalRecursion
