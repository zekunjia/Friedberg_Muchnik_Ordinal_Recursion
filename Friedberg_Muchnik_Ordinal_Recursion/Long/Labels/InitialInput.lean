module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Columns
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Birth
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.ClearTest

@[expose] public section

namespace OrdinalRecursion.Long.Labels
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : ObjRel4 β} {O : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

variable (t : Labels h l ρ)

noncomputable def initialInput (n c D G w B : Obj β) : Input β :=
  let s := window h l c
  let r := Long.prev h n
  let o := opens h l n G s
  ⟨s, n, r, branch (Primary h l n) (oneObj h) (zeroObj h),
    branch (Reserve h l n) (oneObj h) (zeroObj h), Long.source h l n, target h l n, c, D,
    (prior h l G r).index, o, oldBits h l n G s, t.attendance s n c o,
    t.initialTable s G n, columns h l n G w, zeroObj h, zeroObj h, B, archive h l n G s,
    rest h l n G s⟩

def Free (u : Input β) (G y b : Obj β) : Prop :=
  ∀ m, Mem m u.time → OldBit h l G u.bound m y b →
    ¬(prior h l G m).Birth y b (t.birth u y b)

def Try (u : Input β) (G S M y b q : Obj β) : Prop :=
  u.Visited y b ∧ t.Free u G y b ∧ Mem q S ∧ Mem (Eval.triple y b q) M

def Keep (u : Input β) (G S y b q : Obj β) : Prop :=
  Reserve h l u.time ∧ Mem y u.opens ∧ Cut ρ b ∧
    (prior h l G u.prev).Candidate y b q ∧ ¬(prior h l G u.prev).Assigned y b q ∧
    Mem q S ∧ t.Clear u y b q

noncomputable def chooseTriples (h : IsSuccLimit β) (s : Obj β) (P : ObjRel3 β) : Obj β :=
  select h (Box 2 s) fun x => P (fst x) (fst (snd x)) (snd (snd x))

noncomputable def fill (u : Input β) (G S M : Obj β) : Input β :=
  { u with
    cand := chooseTriples h u.bound (t.Try u G S M)
    elig := chooseTriples h u.bound (t.Keep u G S) }

section
variable {U : Γ → Input β} {N C D G W F S M Y B Q : Γ → Obj β}

theorem simple_initialInput (hn : Simple v N) (hc : Simple v C) (hd : Simple v D)
    (hg : Simple v G) (hw : Simple v W) (hf : Simple v F) :
    Input.SimpleFields v (fun a => t.initialInput (N a) (C a) (D a) (G a) (W a) (F a)) := by
  have s := simple_window h l hc
  have o := simple_opens h l hn hg s
  have r := simple_prev h hn
  have a := (Term.param (v := v) (oneObj h)).simple
  have z := (Term.param (v := v) (zeroObj h)).simple
  exact ⟨s, hn, r, simple_branch (primary_test h l hn) a z, simple_branch (reserve_test h l hn) a z,
    simple_source h l hn, simple_target h l hn, hc, hd, (simple_prior h l hg r).index, o,
    simple_oldBits h l hn hg s, t.simple_attendance s hn hc o, t.simple_initial s hg hn,
    simple_columns h l hn hg hw, z, z, hf, simple_archive h l hn hg s, simple_rest h l hn hg s⟩

theorem free_test (u : Input.SimpleFields v U) (g : Simple v G)
    (y : Simple v Y) (b : Simple v B) :
    Bounded Mem v (fun w => t.Free (U w) (G w) (Y w) (B w)) := by
  have pr := simple_prior h l g.lift Term.last.simple
  have bit := u.bound.lift.bex (pr.lift.chosen y.lift.lift b.lift.lift Term.last.simple)
  exact u.time.ball (bit.implies (pr.birth y.lift b.lift (t.simple_birth u y b).lift).neg)

theorem try_test (u : Input.SimpleFields v U) (g : Simple v G) (s : Simple v S) (m : Simple v M)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) :
    Bounded Mem v (fun w => t.Try (U w) (G w) (S w) (M w) (Y w) (B w) (Q w)) :=
  (u.visited y b).conj ((t.free_test u g y b).conj
    ((q.mem s).conj ((Eval.simple_triple y b q).mem m)))

theorem keep_test (u : Input.SimpleFields v U) (g : Simple v G) (s : Simple v S)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) :
    Bounded Mem v (fun w => t.Keep (U w) (G w) (S w) (Y w) (B w) (Q w)) := by
  have pr := simple_prior h l g u.prev
  exact (reserve_test h l u.time).conj ((y.mem u.opens).conj
    ((simple_cut h t.card.1.le b).conj ((pr.candidate y b q).conj
      ((pr.assigned y b q).neg.conj ((q.mem s).conj (t.simple_clear u y b q))))))

theorem simple_fill (u : Input.SimpleFields v U) (g : Simple v G)
    (s : Simple v S) (m : Simple v M) :
    Input.SimpleFields v (fun w => t.fill (U w) (G w) (S w) (M w)) := by
  have x := (Term.last (v := v)).simple
  have a := simple_fst x
  have b := simple_fst (simple_snd x)
  have q := simple_snd (simple_snd x)
  have f := t.try_test u.lift g.lift s.lift m.lift a b q
  have e := t.keep_test u.lift g.lift s.lift a b q
  refine ⟨u.bound, u.time, u.prev, u.primary, u.reserve, u.src, u.dst, u.cut, u.display, u.level,
    u.opens, u.oldBits, u.visits, u.births, u.columns, ?_, ?_, u.big, u.archive, u.rest⟩
  · exact simple_select h (simple_box 2 u.bound) f
  · exact simple_select h (simple_box 2 u.bound) e

end

variable {s G S M y b q : Obj β} {u : Input β}

theorem chooseTriples_iff (h : IsSuccLimit β) {P : ObjRel3 β}
    (test : Bounded Mem (coords 1)
      (fun w => P (fst (w 0)) (fst (snd (w 0))) (snd (snd (w 0))))) :
    Mem (Eval.triple y b q) (chooseTriples h s P) ↔ Mem y s ∧ Mem b s ∧ Mem q s ∧ P y b q := by
  rw [chooseTriples, mem_select h _ (P := fun x => P (fst x) (fst (snd x)) (snd (snd x))) test]
  simp only [Eval.triple, Box, pair_prod, fst_pair, snd_pair, and_assoc]

theorem try_iff :
    (t.fill u G S M).Candidate y b q ↔
    Mem y u.bound ∧ Mem b u.bound ∧ Mem q u.bound ∧ t.Try u G S M y b q := by
  have x := (@Term.coord (Obj β) 1 0).simple
  exact chooseTriples_iff h (P := t.Try u G S M)
    (t.try_test (Input.simple_const u) (Term.param G).simple (Term.param S).simple
      (Term.param M).simple (simple_fst x) (simple_fst (simple_snd x)) (simple_snd (simple_snd x)))

theorem keep_iff :
    (t.fill u G S M).Eligible y b q ↔
    Mem y u.bound ∧ Mem b u.bound ∧ Mem q u.bound ∧ t.Keep u G S y b q := by
  have x := (@Term.coord (Obj β) 1 0).simple
  exact chooseTriples_iff h (P := t.Keep u G S)
    (t.keep_test (Input.simple_const u) (Term.param G).simple (Term.param S).simple
      (simple_fst x) (simple_fst (simple_snd x)) (simple_snd (simple_snd x)))

end OrdinalRecursion.Long.Labels
