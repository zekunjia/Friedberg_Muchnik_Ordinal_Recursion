module

public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Oracle
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Genuine
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Reply

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ < projectum β}
  {L : ObjRel4 β} {P : ObjRel4 β} {C : ObjRel5 β}
  {z n G X Y W V j i a b t s B ν H F w u : Obj β}

open Issue.Engine
variable {A : ObjRel5 β} {R : ObjRel3 β} {d m data y : Obj β}
  {D : Machine h l hk E U}

structure Program (D : Machine h l hk E U) (P : ObjRel4 β)
    (R : ObjRel3 β) (C A : ObjRel5 β) : Prop where
  names : Presentation E
  filter : Filter h l E R
  propose : Certificate (Prescribe h κ E D.Lives P) C
  finish : Certificate (Full D R C) A

theorem program_exists (D : Machine h l hk E U) (e : Presentation E) (p : Strict P) :
    ∃ R C A, Program D P R C A := by
  obtain ⟨R, f⟩ := filter_exists h l e
  obtain ⟨C, c⟩ := prescription h l hk.le e D.live_map p
  obtain ⟨A, a⟩ := certificate h l e (full_strict D f c)
  exact ⟨R, C, A, e, f, c, a⟩

namespace Program
variable (p : Program D P R C A)

include p

theorem install (v : Full D R C z n G X) : ∃ w, Installed A z n G (Eval.pair X w) := by
  obtain ⟨Y, w, j⟩ := p.finish.total z n G ⟨X, v⟩
  obtain rfl := full_unique D p.names p.filter p.propose v (p.finish.sound _ _ _ _ _ j)
  exact ⟨w, installed_pair.mpr j⟩

theorem value (g : Installed A z n G (Eval.pairTriple X s Y w)) :
    ∃ a u, C z n G (Eval.pair X a) u ∧ Reply D R z (Eval.quintuple n G u X a) X a s Y := by
  obtain ⟨_, _, _, _, _, eq, b, c⟩ := p.finish.sound _ _ _ _ _ (installed_pair.mp g)
  obtain ⟨rfl, rfl, rfl⟩ := Eval.triple_eq.mp eq
  exact ⟨_, _, b, c⟩

theorem shape (g : Installed A z n G X) :
    ∃ T s Y w, X = Eval.pairTriple T s Y w ∧ P z n G T ∧ Legal h κ E D.Lives z T ∧
      ∀ data, T = blank h data → s = zeroObj h ∧ Y = zeroObj h := by
  obtain ⟨O, w, rfl, g⟩ := g
  obtain ⟨T, a, u, s, Y, rfl, b, c⟩ := p.finish.sound _ _ _ _ _ g
  obtain ⟨run, ok⟩ := prescribed p.propose b
  refine ⟨T, s, Y, w, rfl, run, ⟨a, ok⟩, ?_⟩
  rintro data rfl
  rcases c with ⟨_, _, es, ey⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩
  · exact ⟨es, ey⟩
  · exact (blank_ne_request _ _ _ _ _ _ _ eq).elim

theorem step (z n G : Obj β) :
    (∃ X, Installed A z n G X) ↔ ∃ X, P z n G X ∧ Legal h κ E D.Lives z X := by
  constructor
  · rintro ⟨_, g⟩
    obtain ⟨X, _, _, _, _, v, b, _⟩ := p.shape g
    exact ⟨X, v, b⟩
  · rintro ⟨T, v, a, b⟩
    have valid : Prescribe h κ E D.Lives P z n G (Eval.pair T a) := ⟨T, a, rfl, v, b⟩
    obtain ⟨Y, u, c⟩ := p.propose.total z n G ⟨_, valid⟩
    obtain ⟨Z, k, rfl, _, ok⟩ := p.propose.sound _ _ _ _ _ c
    obtain ⟨s, X, r⟩ := reply_total D p.names p.filter z (Eval.quintuple n G u Z k) ok
    have full : Full D R C z n G (Eval.triple Z s X) := ⟨Z, k, u, s, X, rfl, c, r⟩
    obtain ⟨_, m⟩ := p.install full
    exact ⟨_, m⟩

theorem request_info (g : Installed A z n G (Eval.pairTriple (Eval.quintuple data i W ν B) s Y w))
    (reached : Reached h l E A z n G) :
    ∃ m a u d F, Issue.Boost ν a m ∧ RequestOK h κ i W ν B ∧ Limits E D.Lives z i W ν B a ∧
      D.Result (Eval.pair i z) s d F ∧ Issue.token d = job i W m n G u data ν B a ∧
      Genuine h l E C A z (Issue.token d) ∧
      ∀ y, Mem y Y ↔ Mem y (batch h l F) ∧ ¬Stops E B y := by
  obtain ⟨a, u, c, r⟩ := p.value g
  obtain ⟨_, ok⟩ := prescribed p.propose c
  rcases ok with ⟨_, eq, _⟩ | ⟨_, _, _, _, _, eq, v, _, lim⟩
  · exact (blank_ne_request _ _ _ _ _ _ _ eq.symm).elim
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Eval.quintuple_eq.mp eq
  rcases r with ⟨_, eq, _⟩ | ⟨_, _, _, _, _, m, F, eq, size, f, y⟩
  · exact (blank_ne_request _ _ _ _ _ _ _ eq.symm).elim
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Eval.quintuple_eq.mp eq
  have pick := (filter_exact D p.filter f B).2 Y |>.mp y
  obtain ⟨d, e, r⟩ := f
  refine ⟨m, a, u, d, F, size, v, lim, r, e, ?_, pick⟩
  change Issue.token d = job i W m n G u data ν B a at e
  rw [e, genuine_job]
  exact ⟨size, reached, c⟩

theorem from_genuine (r : D.Result (Eval.pair i z) s d F)
    (g : Genuine h l E C A z (Issue.token d))
    (v : Mem y (batch h l F)) (free : ¬Stops E (listField (Issue.token d)) y) :
    ∃ n data W ν B Y w, RecordRule.Record (projectumObj h l) E (Installed A z) n
      (Eval.pairTriple (Eval.quintuple data i W ν B) s Y w) ∧ Mem y Y := by
  obtain ⟨j, W, m, n, G, u, data, ν, B, a, eq, size, reached, c⟩ := unpack_job g
  rw [eq, list_job] at free
  have side : High.field 3 d = i := r.2.1.trans (fst_pair i z)
  have e : j = i := by
    obtain ⟨k, C', j', X, b, D', rfl, _⟩ := (D.starts_info r.1).2
    rw [Issue.side_item] at side
    rw [Issue.token_item, job] at eq
    exact (Eval.quadruple_eq.mp eq).1.symm.trans side
  subst j
  have f : Fetch D z i (job i W m n G u data ν B a) s F := ⟨d, eq, r⟩
  obtain ⟨Y, t, _⟩ := (filter_exact D p.filter f B).1
  have full : Full D R C z n G (Eval.triple (Eval.quintuple data i W ν B) s Y) :=
    ⟨_, a, u, s, Y, rfl, c, .inr ⟨data, i, W, ν, B, m, F, rfl, size, f, t⟩⟩
  obtain ⟨w, ok⟩ := p.install full
  exact ⟨n, data, W, ν, B, Y, w, (occurs_iff h l p.names).mpr ⟨G, reached, ok⟩,
    ((filter_exact D p.filter f B).2 Y |>.mp t y).mpr ⟨v, free⟩⟩

theorem account (fix : Fixed h l E U C A z) (i : Obj β) (hy : Cut (projectum β) y) :
    ¬D.A z i y ↔ y = oneObj h ∨ ∃ n data W ν B s Y w,
      RecordRule.Record (projectumObj h l) E (Installed A z) n
        (Eval.pairTriple (Eval.quintuple data i W ν B) s Y w) ∧ Mem y Y := by
  rw [D.A_account z i hy]
  apply or_congr_right
  constructor
  · rintro ⟨s, d, F, r, v, no⟩
    have g : Genuine h l E C A z (Issue.token d) := by
      by_contra bad
      have h0 : Cut (sigmaOneCof β) (zeroObj h) := (cut_point h h.pos).mpr (sigmaOneCof_limit h).pos
      exact no _ h0 ((fix.at_notice h0).mpr (.inl ⟨rfl, bad⟩))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, eq, _, _, c⟩ := unpack_job g
    have ok := (Legal.requestOK (show Legal h κ E D.Lives z _ from
      ⟨_, (prescribed p.propose c).2⟩)).2.2
    have list := (congrArg listField eq).trans list_job
    have free := ((fix.never ok list).mp no).2
    rw [← list] at free
    obtain ⟨n, data, W, ν, B, Y, w, m⟩ := p.from_genuine r g v free
    exact ⟨n, data, W, ν, B, s, Y, w, m⟩
  · rintro ⟨_, _, _, _, _, _, _, _, atStep, m⟩
    obtain ⟨_, reached, g⟩ := (occurs_iff h l p.names).mp atStep
    obtain ⟨_, _, _, d, F, _, ok, _, r, eq, gen, pick⟩ := p.request_info g reached
    obtain ⟨v, free⟩ := (pick _).mp m
    exact ⟨_, d, F, r, v,
      (fix.never ok.2.2 ((congrArg listField eq).trans list_job)).mpr ⟨gen, free⟩⟩

end Program

end

end OrdinalRecursion.Single
