module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Recipe
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.ExecutionSpec

@[expose] public section

namespace OrdinalRecursion.Long.Run
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : ObjRel4 β} {O : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

variable {t : Labels h l ρ} {d : Displays h} {e : Evaluator h} {R : Run t d}
  {E A : Obj β → Obj β → Prop} {z : Obj β} {M : ObjRel3 β} {J : ObjRel3 β}
  {raw : StrictCofinalityIndex β → Obj β} {n : StrictCofinalityIndex β}
  {u : Input β} {G S w : Obj β}

def Completed (t : Labels h l ρ) (d : Displays h) (e : Evaluator h) (n : StrictCofinalityIndex β)
    (w G S : Obj β) (u : Input β) :=
  ∃ B X, t.Computed d e (t.initialInput (obj h n) (d.cut n) (d.table n) G w B) X ∧
    u = t.fill (t.initialInput (obj h n) (d.cut n) (d.table n) G w B) G S X

theorem Completed.keep (c : Completed t d e n w G S u) (y b q : Obj β) :
    u.Eligible y b q ↔ Mem y u.bound ∧ Mem b u.bound ∧ Mem q u.bound ∧ t.Keep u G S y b q := by
  obtain ⟨_, _, _, rfl⟩ := c
  rw [t.keep_iff]
  rfl

theorem Completed.tried (c : Completed t d e n w G S u) (y b q : Obj β) :
    u.Candidate y b q ↔ Mem y u.bound ∧ Mem b u.bound ∧ Mem q u.bound ∧
      u.Visited y b ∧ t.Free u G y b ∧ Mem q S ∧ t.Compute d e u y b q := by
  obtain ⟨B, X, m, rfl⟩ := c
  rw [t.try_iff]
  apply and_congr_right
  intro hy
  apply and_congr_right
  intro hb
  apply and_congr_right
  intro hq
  rw [Labels.Try, t.computed_iff d e m hy hb hq]
  rfl

structure Assembled (R : Run t d) (e : Evaluator h)
    (n : StrictCofinalityIndex β) (G S : Obj β) : Prop where
  completed : Completed t d e n (R.column n) G S (R.step n)
  history : ∀ m, m < n → prior h l G (obj h m) =
    profile t (d.span l n) (R.step m) (obj h (R.index m))
  big : t.BigTable d R.live R.scale R.z (d.table n) (d.span l n) (R.step n).big
  fresh : ∀ i y b x, source h l (obj h n) = boolObj h i →
    Mem x (Long.column h l y b (obj h n) (R.column n)) → ¬ R.ledger.Prior i n x
  pass : ∀ i q U V w, (R.step n).dst = boolObj h i → Mem q (R.step n).bound →
    d.ReadTriple l (d.table n) q U V w → (Mem q S ↔ R.ledger.Pass Mem i n U V)

abbrev Wired (R : Run t d) (e : Evaluator h) (E : Obj β → Obj β → Prop)
    (T : Ordinal.{u} → Ordinal.{u}) (L : ObjRel4 β) (O : ObjRel4 β)
    (z : Obj β) (A : Obj β → Obj β → Prop) (M : ObjRel3 β) (J : ObjRel3 β)
    (raw : StrictCofinalityIndex β → Obj β) :=
  R.Execution E T L O (t.instruction d e E T L O) z A M J e.mat raw

theorem assemble (a : Wired R e E T L O z A M J raw) (n : StrictCofinalityIndex β) :
    ∃ G S, R.Assembled e n G S := by
  obtain ⟨H, _, _, _, _, _, p, _, pr, om, _⟩ := a.stage n
  obtain ⟨_, c, D, s, G, w, B, S, X, ⟨at', rfl, g, f, b, u, m⟩, eq⟩ := p
  obtain ⟨rfl, rfl⟩ := (d.at_iff n _ _).1 at'
  have same := prepare_inj h l eq
  have col : R.column n = w := by
    rw [a.column, same]
    exact t.col_now (g := G) rfl (obj_cut h n) f.1
  refine ⟨G, S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [col]
    exact ⟨B, X, m, same⟩
  · intro j lt
    obtain ⟨_, χ, K, Y, W, _, _, _, _, _, x, _⟩ := a.stage j
    have q := (pr _ _).2 ⟨j, lt, rfl, rfl⟩
    rw [x] at q
    exact g.read_record (b := R.step j) q
  · rw [a.live, a.scale, a.descriptor, same]
    exact b
  · intro i y r x hi hx
    rw [← om, ← hi]
    rw [col] at hx
    exact f.avoids l hx
  · intro i q U V w' eq' hq read
    rw [same] at eq' hq
    have e' := Support.Verified.fits d l u read hq
    change target h l (obj h n) = boolObj h i at eq'
    rw [eq', Support.Fits, om] at e'
    rw [e', Priority.Ledger.Pass]
    simp only [a.inside]

end OrdinalRecursion.Long.Run
