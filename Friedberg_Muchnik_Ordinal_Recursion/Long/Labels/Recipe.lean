module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Fresh
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Evaluation
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.InitialInput
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Past
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Support.Total

@[expose] public section

namespace OrdinalRecursion.Long.Labels
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : ObjRel4 β} {O : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

variable (t : Labels h l ρ)

variable (d : Displays h) (e : Evaluator h) {E : Obj β → Obj β → Prop}

def Recipe (E : Obj β → Obj β → Prop) (T : Ordinal.{u} → Ordinal.{u})
    (L : ObjRel4 β) (O : ObjRel4 β) (z n H c D s G w B S M : Obj β) :=
  d.At n c D ∧ s = window h l c ∧ Past t E n H s G ∧ Fresh h O z H (Long.source h l n) w ∧
  t.BigTable d L T z D s B ∧ Support.Verified d l O (Support.args D z H (target h l n)) s S ∧
  t.Computed d e (t.initialInput n c D G w B) M

def instruction (E : Obj β → Obj β → Prop) (T : Ordinal.{u} → Ordinal.{u})
    (L : ObjRel4 β) (O : ObjRel4 β) : ObjRel4 β := fun z n H X =>
  Batch.Names h l n H ∧ ∃ c D s G w B S M, t.Recipe d e E T L O z n H c D s G w B S M ∧
    X = prepare h l (t.fill (t.initialInput n c D G w B) G S M)

section
variable {Z N H C D R G W B S M X : Γ → Obj β}

theorem fresh_source (env : Batch.Environment h l L O)
    (hz : Term v Z) (hn : Term v N) (hh : Term v H) (hw : Term v W) :
    SigmaTwo Mem v (fun a => Fresh h O (Z a) (H a) (Long.source h l (N a)) (W a)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have f := Term.last.simple.eq (simple_source h l hn.lift.simple)
  have p := fresh_strict h l env hz.lift hh.lift .last hw.lift
  apply ((SigmaOne.strict (.matrix f)).conj p).ex.congr
  intro a
  simp

theorem recipe_test (p : Presentation E) (scale : RegularScale β T)
    (env : Batch.Environment h l L O) (hz : Term v Z) (hn : Term v N) (hh : Term v H)
    (hc : Term v C) (hd : Term v D) (hs : Term v R) (hg : Term v G) (hw : Term v W)
    (hb : Term v B) (hy : Term v S) (hm : Term v M) :
    SigmaTwo Mem v (fun a => t.Recipe d e E T L O (Z a) (N a) (H a) (C a) (D a) (R a)
      (G a) (W a) (B a) (S a) (M a)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have a := d.at_strict l hn hc hd
  have b := hs.simple.eq (simple_window h l hc.simple)
  have c := past_strict t p hn hh hs hg
  have f := fresh_source env hz hn hh hw
  have g := t.big_strict d env scale hz.simple hd.simple hs.simple hb.simple
  have u := Eval.simple_pair hd.simple
    (Eval.simple_triple hz.simple hh.simple (simple_target h l hn.simple))
  have v' := Support.verified_strict d l env u hs.simple hy.simple
  have w := t.simple_initialInput hn.simple hc.simple hd.simple hg.simple hw.simple hb.simple
  have j := t.computed_test d e w hm.simple
  exact a.conj ((SigmaOne.strict (.matrix b)).conj
    (c.conj (f.conj (g.conj (v'.conj j)))))

theorem instruction_test (p : Presentation E) (scale : RegularScale β T)
    (env : Batch.Environment h l L O) (hz : Term v Z) (hn : Term v N) (hh : Term v H)
    (hx : Term v X) :
    SigmaTwo Mem v (fun a => t.instruction d e E T L O (Z a) (N a) (H a) (X a)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  unfold instruction
  apply (SigmaOne.strict (.matrix (Batch.names_bounded h l hn hh))).conj
  apply Short.strict_ex
  apply Short.strict_ex
  apply Short.strict_ex
  apply Short.strict_ex
  apply Short.strict_ex
  apply Short.strict_ex
  apply Short.strict_ex
  apply Short.strict_ex
  have z₀ := hz.lift.lift.lift.lift.lift.lift.lift.lift
  have n₀ := hn.lift.lift.lift.lift.lift.lift.lift.lift
  have H₀ := hh.lift.lift.lift.lift.lift.lift.lift.lift
  have X₀ := hx.lift.lift.lift.lift.lift.lift.lift.lift
  have c₀ := (Term.last (v := v)).lift.lift.lift.lift.lift.lift.lift
  have D₀ := (Term.last (v := (Bind v))).lift.lift.lift.lift.lift.lift
  have s₀ := (Term.last (v := (Bind (Bind v)))).lift.lift.lift.lift.lift
  have G₀ := (Term.last (v := (Bind (Bind (Bind v))))).lift.lift.lift.lift
  have w₀ := (Term.last (v := (Bind (Bind (Bind (Bind v)))))).lift.lift.lift
  have B₀ := (Term.last (v := (Bind (Bind (Bind (Bind (Bind v))))))).lift.lift
  have S₀ := (Term.last (v := (Bind (Bind (Bind (Bind (Bind (Bind v)))))))).lift
  have M₀ := (Term.last (v := (Bind (Bind (Bind (Bind (Bind (Bind (Bind v)))))))))
  have r := t.recipe_test d e p scale env z₀ n₀ H₀ c₀ D₀ s₀ G₀ w₀ B₀ S₀ M₀
  have a := t.simple_initialInput n₀.simple c₀.simple D₀.simple G₀.simple w₀.simple B₀.simple
  have f := t.simple_fill a G₀.simple S₀.simple M₀.simple
  exact r.conj (SigmaOne.strict (.matrix (X₀.simple.eq (simple_prepare h l f))))
end

variable {z n H X : Obj β}

theorem prepares (p : t.instruction d e E T L O z n H X) : ∃ u, X = prepare h l u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := p
  exact ⟨_, rfl⟩

theorem instruction_total (p : Presentation E) (scale : RegularScale β T)
    (env : Batch.Environment h l L O) (z n H : Obj β) (v : Batch.Names h l n H) :
    ∃ X, t.instruction d e E T L O z n H X ∧ Batch.Prepared X := by
  obtain ⟨j, rfl⟩ := of_cut h v.1
  have cs := d.span_small l t.long j
  obtain ⟨G, g, _⟩ := past_exists t p v cs
  obtain ⟨w, f, _⟩ := fresh_total h l env z (Long.source h l (obj h j)) v
  obtain ⟨B, a, _⟩ := t.big_total d env scale z (d.table j) cs
  obtain ⟨S, b⟩ := Support.verified_total d l env (env.cover z _ _ (target h l (obj h j)) v)
    (d.table j) cs
  let u := t.initialInput (obj h j) (d.cut j) (d.table j) G w B
  obtain ⟨M, m, _⟩ := t.computed_exists d e u cs
  exact ⟨_, ⟨v, d.cut j, d.table j, d.span l j, G, w, B, S, M,
    ⟨(d.at_iff _ _ _).2 ⟨rfl, rfl⟩, rfl, g, f, a, b, m⟩, rfl⟩,
    prepare_ok h l (u := t.fill u G S M) (d.span_width l t.long j)⟩

theorem instruction_strict (p : Presentation E) (scale : RegularScale β T)
    (env : Batch.Environment h l L O) : Single.Strict (t.instruction d e E T L O) := by
  refine ⟨t.instruction_test d e p scale env (.coord 0) (.coord 1) (.coord 2) (.coord 3), ?_⟩
  rintro z n H X Y ⟨v, c, D, s, G, w, B, S, M, r, rfl⟩ ⟨_, c', D', s', G', w', B', S', M', r', rfl⟩
  obtain ⟨j, rfl⟩ := of_cut h v.1
  obtain ⟨a, rfl, g, f, b, u, m⟩ := r
  obtain ⟨a', rfl, g', f', b', u', m'⟩ := r'
  obtain ⟨rfl, rfl⟩ := (d.at_iff _ _ _).1 a
  obtain ⟨rfl, rfl⟩ := (d.at_iff _ _ _).1 a'
  have cs := d.span_small l t.long j
  obtain rfl := Past.unique p g g'
  obtain rfl := (fresh_total h l env _ _ v).unique f f'
  obtain rfl := (t.big_total d env scale _ _ cs).unique b b'
  obtain rfl := Support.Verified.unique d l u u'
  obtain rfl := (t.computed_exists d e _ cs).unique m m'
  rfl

end OrdinalRecursion.Long.Labels
