module

public import Friedberg_Muchnik_Ordinal_Recursion.CheckingSupply

namespace OrdinalRecursion.Outer

@[expose] public section

open Order Ordinal ZFSet

universe u

variable {β σ μ : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {y : Ordinal.{u}} {x T R B : Γ → Obj β}

structure Selection (h : IsSuccLimit β) (s : Supply β σ μ)
    (W : Obj β → Obj β → Obj β → Obj β → Prop) : Prop where
  bounded : ∀ {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {x T R B : Γ → Obj β},
    Term v x → Term v T → Term v R → Term v B →
      Bounded Mem v (fun w => W (x w) (T w) (R w) (B w))
  total : ∀ {y} (hy : y < σ), ∃ T R B, W (point h (hy.trans s.card.1)) T R B
  single : ∀ {x T R B T' R' B'}, W x T R B → W x T' R' B' → T = T' ∧ R = R' ∧ B = B'
  within : ∀ {x T R B}, W x T R B → T.val ∈ S σ ∧ R.val ∈ S σ ∧ B.val ∈ S σ
  spec : ∀ {y} (hy : y < σ) {T R B}, W (point h (hy.trans s.card.1)) T R B →
    ∃ τ < σ, IsSuccLimit τ ∧ μ < τ ∧ y < τ ∧ T.val = S τ ∧ R.val ∈ S τ ∧
      InjectionTable (point h (hy.trans s.card.1)) (point h s.previous.1) R ∧
      Listing (point h s.previous.1) T B

namespace Record

def NoLast (i : Obj β) : Prop := ∀ x, Mem x i → ∃ z, Mem z i ∧ Mem x z

theorem no_last_bounded (hx : Term v x) : Bounded Mem v (fun w => NoLast (x w)) :=
  hx.simple.ball (hx.lift.simple.bex (.mem (Term.last (v := v)).lift .last))

theorem no_last_iff (h : IsSuccLimit β) {τ : Ordinal.{u}} (t : τ < β) (pos : 0 < τ) :
    NoLast (point h t) ↔ IsSuccLimit τ := by
  rw [Ordinal.isSuccLimit_iff, isSuccPrelimit_iff_succ_lt, and_iff_right pos.ne']
  constructor
  · intro g i hi
    obtain ⟨z, hz, m⟩ := g (point h (hi.trans t)) ((point_mem h _ _).mpr hi)
    obtain ⟨j, hj, rfl⟩ := (cut_iff h t.le z).mp hz
    exact (succ_le_iff.mpr ((point_mem h _ _).mp m)).trans_lt hj
  · intro g x hx
    obtain ⟨i, hi, rfl⟩ := (cut_iff h t.le x).mp hx
    exact ⟨point h ((g i hi).trans t), (point_mem h _ _).mpr (g i hi),
      (point_mem h _ _).mpr (lt_succ i)⟩

variable (h : IsSuccLimit β) (s : Supply β σ μ)

noncomputable def carrier : Obj β :=
  ⟨S σ, by rw [← C_eq_S (s.limit h)]; exact (C_mem_S h).mpr s.card.1⟩

noncomputable def orderGraph : Obj β :=
  ⟨OrderCode.graph σ, OrderCode.graph_mem_S h s.card.1⟩

noncomputable def history : Obj β :=
  ⟨stageHistory σ, stageHistory_mem_S h s.card.1⟩

def Level (x T : Obj β) : Prop :=
  ∃ i, Mem i (point h s.card.1) ∧ Mem (point h s.previous.1) i ∧ Mem x i ∧ NoLast i ∧
    RowAt (history h s) i T

theorem level_bounded (hx : Term v x) (ht : Term v T) :
    Bounded Mem v (fun w => Level h s (x w) (T w)) := by
  have i := Term.last (v := v)
  exact (Term.param (point h s.card.1)).simple.bex
    ((Bounded.mem (.param (point h s.previous.1)) i).conj ((Bounded.mem hx.lift i).conj
      ((no_last_bounded i).conj (.rowAt (.param (history h s)) i ht.lift))))

theorem level_iff (hy : y < σ) (T : Obj β) :
    Level h s (point h (hy.trans s.card.1)) T ↔
      ∃ τ < σ, IsSuccLimit τ ∧ μ < τ ∧ y < τ ∧ T.val = S τ := by
  have read (τ : Ordinal.{u}) (ht : τ < σ) :
      RowAt (history h s) (point h (ht.trans s.card.1)) T ↔ T.val = C τ := by
    rw [RowAt, Mem, orderedObj_val]
    exact pair_mem_stageHistory.trans (and_iff_right ht)
  constructor
  · rintro ⟨i, hi, m, u, lim, t⟩
    obtain ⟨τ, ht, rfl⟩ := (cut_iff h s.card.1.le i).mp hi
    have mt := (point_mem h _ _).mp m
    have l := (no_last_iff h _ (zero_le.trans_lt mt)).mp lim
    exact ⟨τ, ht, l, mt, (point_mem h _ _).mp u, ((read τ ht).mp t).trans (C_eq_S l)⟩
  · rintro ⟨τ, ht, l, mt, yt, e⟩
    exact ⟨point h (ht.trans s.card.1), (point_mem h _ _).mpr ht, (point_mem h _ _).mpr mt,
      (point_mem h _ _).mpr yt, (no_last_iff h _ l.pos).mpr l,
      (read τ ht).mpr (e.trans (C_eq_S l).symm)⟩

def Valid (x T R B : Obj β) : Prop :=
  Mem T (carrier h s) ∧ Mem R T ∧ Mem B (carrier h s) ∧ Level h s x T ∧
    InjectionTable x (point h s.previous.1) R ∧ Listing (point h s.previous.1) T B

theorem valid_bounded (hx : Term v x) (ht : Term v T) (hr : Term v R) (hb : Term v B) :
    Bounded Mem v (fun w => Valid h s (x w) (T w) (R w) (B w)) := by
  have d := Term.param (v := v) (point h s.previous.1)
  have c := Term.param (v := v) (carrier h s)
  exact (Bounded.mem ht c).conj ((Bounded.mem hr ht).conj ((Bounded.mem hb c).conj
    ((level_bounded h s hx ht).conj ((Bounded.injectionTable hx d hr).conj
      (listing_bounded d ht hb)))))

theorem valid_exists (hy : y < σ) :
    ∃ T R B, Valid h s (point h (hy.trans s.card.1)) T R B := by
  obtain ⟨τ, ht, l, mt, yt, R, r, inj⟩ := s.delay h hy
  have m : S τ ∈ S σ := by
    rw [← C_eq_S l]
    exact (C_mem_S (s.limit h)).mpr ht
  let T : Obj β := ⟨S τ, S_mono s.card.1.le m⟩
  obtain ⟨B, ins, sur⟩ := listing_exists h s ht l mt T rfl
  exact ⟨T, R, B, m, r, ins, (level_iff h s hy T).mpr ⟨τ, ht, l, mt, yt, rfl⟩, inj, sur⟩

noncomputable def triple (T R B : Obj β) : Obj β := Eval.pair T (Eval.pair R B)

theorem simple_triple (ht : Term v T) (hr : Term v R) (hb : Term v B) :
    Simple v (fun w => triple (T w) (R w) (B w)) :=
  Eval.simple_pair ht.simple (Eval.simple_pair hr.simple hb.simple)

def Selected (x T R B : Obj β) : Prop :=
  Valid h s x T R B ∧
  ∀ U, Mem U (carrier h s) → ∀ G, Mem G U → ∀ F, Mem F (carrier h s) →
    Valid h s x U G F → Mem (Eval.pair (triple T R B) (triple U G F)) (orderGraph h s)

theorem bounded (hx : Term v x) (ht : Term v T) (hr : Term v R) (hb : Term v B) :
    Bounded Mem v (fun w => Selected h s (x w) (T w) (R w) (B w)) := by
  have t := (simple_triple ht hr hb).lift.lift.lift
  have u := Term.last (v := v)
  have g := Term.last (v := Bind v)
  have z := simple_triple u.lift.lift g.lift .last
  have m := (Eval.simple_pair t z).mem (Term.param (orderGraph h s)).simple
  have q := valid_bounded h s hx.lift.lift.lift u.lift.lift g.lift .last
  have c := (Term.param (v := v) (carrier h s)).simple
  exact (valid_bounded h s hx ht hr hb).conj
    (c.ball (u.simple.ball (c.lift.lift.ball (q.implies m))))

theorem triple_mem {x T R B : Obj β} (t : Valid h s x T R B) : (triple T R B).val ∈ S σ :=
  pair_mem_S t.1 (pair_mem_S ((S_transitive σ).mem_trans t.2.1 t.1) t.2.2.1)

theorem total (hy : y < σ) : ∃ T R B, Selected h s (point h (hy.trans s.card.1)) T R B := by
  let x := point h (hy.trans s.card.1)
  let p := fun r : Obj σ => ∃ T R B, r.val = (triple T R B).val ∧ Valid h s x T R B
  obtain ⟨T, R, B, v⟩ := valid_exists h s hy
  have ne : ∃ r, p r := ⟨⟨_, triple_mem h s v⟩, T, R, B, rfl, v⟩
  obtain ⟨r, ⟨T', R', B', e, q⟩, least⟩ := OrderCode.least (s.limit h) p ne
  refine ⟨T', R', B', q, fun U _ G _ F _ t => ?_⟩
  have m := least ⟨_, triple_mem h s t⟩ ⟨U, G, F, rfl, t⟩
  rw [e] at m
  exact m

theorem single {x T R B U G F : Obj β}
    (p : Selected h s x T R B) (q : Selected h s x U G F) : T = U ∧ R = G ∧ B = F := by
  have m := p.2 U q.1.1 G q.1.2.1 F q.1.2.2.1 q.1
  have k := q.2 T p.1.1 R p.1.2.1 B p.1.2.2.1 p.1
  have eq : triple T R B = triple U G F :=
    Subtype.ext ((OrderCode.graph_ordered σ).antisymm m k)
  rw [triple, triple, Eval.pair_eq, Eval.pair_eq] at eq
  exact eq

end Record

theorem selection_exists (h : IsSuccLimit β) (s : Supply β σ μ) :
    ∃ W, Selection h s W := by
  refine ⟨Record.Selected h s, ⟨Record.bounded h s, Record.total h s, Record.single h s, ?_, ?_⟩⟩
  · intro x T R B w
    exact ⟨w.1.1, (S_transitive σ).mem_trans w.1.2.1 w.1.1, w.1.2.2.1⟩
  intro y hy T R B w
  obtain ⟨_, hr, _, t, i, b⟩ := w.1
  obtain ⟨τ, ht, lt, mt, yt, e⟩ := (Record.level_iff h s hy T).mp t
  exact ⟨τ, ht, lt, mt, yt, e, e ▸ (show R.val ∈ T.val from hr), i, b⟩

end
end OrdinalRecursion.Outer
