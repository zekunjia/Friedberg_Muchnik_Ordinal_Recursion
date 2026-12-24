module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.InitialGraph
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ShortTrace
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Approximation

@[expose] public section

namespace OrdinalRecursion.Splitting.StrictEnumeration

open Order Ordinal High Eval Tame

universe u
variable {β : Ordinal.{u}} {N R E : Obj β → Obj β → Prop} {a b x : Obj β}

def Blank (N R : Obj β → Obj β → Prop) (a b : Obj β) : Prop :=
  ∀ i, Mem i b → ∀ z, N i z → fst z = a → R (fst z) (snd z)

def Filtered (N R : Obj β → Obj β → Prop) (i z : Obj β) :=
  N i z ∧ R (fst z) (snd z)

theorem blank_iff {J K : Obj β} (u : InitialGraph N b J)
    (v : InitialGraph (Filtered N R) b K) :
    Blank N R a b ↔ ∀ r, Mem r J → fst (snd r) = a → Mem r K := by
  constructor
  · intro e r m
    obtain ⟨i, hi, z, q, rfl⟩ := (u.2 _).1 m
    rw [snd_pair]
    exact fun p => v.row.2 ⟨hi, q, e i hi z q p⟩
  · intro e i hi z q p
    have r := e _ (u.row.2 ⟨hi, q⟩)
    rw [snd_pair] at r
    exact (v.row.1 (r p)).2.2

theorem blank_high (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (n : Native2 Mem N) (one : ∀ i x y, N i x → N i y → x = y) (r : Native2 Mem R) :
    StrictGraph Mem (fun a b => Cut (projectum β) b ∧ Blank N R a b) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have z := (@Term.coord (Obj β) 2 1).simple
  have nf : Native2 Mem (Filtered N R) := SigmaOne.conj n
    (r.on_simple (simple_fst z) (simple_snd z))
  obtain ⟨u, t⟩ := initial_graph h pc n one
  obtain ⟨v, s⟩ := initial_graph h pc nf (fun i x y a b => one i x y a.1 b.1)
  have c := @Term.coord (Obj β) 2
  have J := (Term.last (v := coords (α := Obj β) 2)).lift
  have K := Term.last (v := Bind (coords (α := Obj β) 2))
  have e := (simple_fst (simple_snd Term.last.simple)).eq (c 0).lift.lift.lift.simple
  have f := Bounded.ball J (e.implies (.mem .last K.lift))
  refine ((u.apply (c 1).lift.lift J).conj
    ((v.apply (c 1).lift.lift K).conj (SigmaOne.matrix f).strict)).ex.ex.congr ?_
  intro w
  constructor
  · rintro ⟨J, K, a, d, y⟩
    exact ⟨a.1, (blank_iff a d).2 y⟩
  · rintro ⟨b, y⟩
    obtain ⟨J, a, _⟩ := t _ b
    obtain ⟨K, d, _⟩ := s _ b
    exact ⟨J, K, a, d, (blank_iff a d).1 y⟩

theorem blank_low (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (n : Native2 Mem N) (t : TotalOn (projectum β) N) (r : Native2 Mem R) :
    StrictGraph Mem (fun a b => Cut (projectum β) b ∧ Blank N R a b) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let Q (a i : Obj β) := ∃ z, N i z ∧ (fst z ≠ a ∨ R (fst z) (snd z))
  have c := @Term.coord (Obj β) 2
  have z := (Term.last (v := coords (α := Obj β) 2)).simple
  have q : Native2 Mem Q := ((n.apply (c 1).lift .last).conj
    ((SigmaOne.matrix ((simple_fst z).eq (c 0).lift.simple).neg).disj
      (r.on_simple (simple_fst z) (simple_snd z)))).ex
  refine ((SigmaOne.matrix (Bounded.cut h (projectum_le h) (c 1))).strict.conj
    (strict_small_rows h l q)).congr ?_
  intro w
  apply and_congr_right
  intro d
  constructor
  · rintro ⟨_, f⟩ i m z p eq
    obtain ⟨y, a, b⟩ := f i m
    obtain rfl := (t i (earlier m d)).unique p a
    exact b.resolve_left (not_not.mpr eq)
  · intro f
    have sm : Small (w 1) := by
      obtain ⟨δ, lt, e⟩ := (cut_iff h (projectum_le h) _).1 d
      have v := lt.trans_le (projectum_le h)
      obtain ⟨I, j⟩ := (InternalTarget.refl h v).table h v v
      exact ⟨_, I, d, by rw [e]; exact j⟩
    refine ⟨sm, fun i m => ?_⟩
    obtain ⟨z, p, _⟩ := t i (earlier m d)
    exact ⟨z, p, or_iff_not_imp_left.2 fun e => f i m z p (not_not.mp e)⟩

theorem listing (h : IsSuccLimit β) (r : Native2 Mem R) :
    ∃ N : Obj β → Obj β → Prop, Native2 Mem N ∧ ListsLevel (projectum β) N ∧
      StrictGraph Mem (fun a b => Cut (projectum β) b ∧ Blank N R a b) := by
  rcases lt_or_ge (sigmaOneCof β) (projectum β) with l|pc
  · obtain ⟨N, n, s, t⟩ := Names.total h l.le
    exact ⟨N, n, s, blank_low h l n t r⟩
  obtain ⟨N, n, s⟩ := names h
  exact ⟨N, n, s, blank_high h pc n s.single r⟩

def Shown (N R : Obj β → Obj β → Prop) (a b x : Obj β) :=
  ∃ i z, Mem i b ∧ N i z ∧ fst z = a ∧ ¬ R (fst z) (snd z) ∧ fst (snd z) = x

def Cell (h : IsSuccLimit β) (N R : Obj β → Obj β → Prop) (a b x : Obj β) :=
  Cut (projectum β) b ∧ ((Blank N R a b ∧ x = (ops h).empty) ∨ Shown N R a b x)

theorem cell_strict (h : IsSuccLimit β) (n : Native2 Mem N) (r : Native2 Mem R)
    (g : StrictGraph Mem (fun a b => Cut (projectum β) b ∧ Blank N R a b)) :
    Strict3 Mem (Cell h N R) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have c := @Term.coord (Obj β) 3
  have i := (Term.last (v := coords (α := Obj β) 3)).lift
  have z := (Term.last (v := Bind (coords (α := Obj β) 3))).simple
  have d := (SigmaOne.matrix (Bounded.cut h (projectum_le h) (c 1))).strict
  have p := (SigmaOne.matrix ((simple_fst z).eq (c 0).lift.lift.simple)).strict
  have v := (SigmaOne.matrix ((simple_fst (simple_snd z)).eq (c 2).lift.lift.simple)).strict
  have q := SigmaTwo.rejection (r.on_simple (simple_fst z) (simple_snd z))
  have y := ((SigmaOne.matrix (Bounded.mem i (c 1).lift.lift)).strict.conj
    ((n.apply i .last).strict.conj (p.conj (q.conj v)))).ex.ex
  have f := (g.apply (c 0) (c 1)).conj
    (SigmaOne.matrix (.eq (c 2) (.param (ops h).empty))).strict
  refine (d.conj (f.disj y)).congr ?_
  intro w
  exact and_congr_right fun hb => or_congr (and_congr_left fun _ => and_iff_right hb) Iff.rfl

theorem shown_sound
    (read : ∀ a z, ¬ R a z → ∃ y u, z = pair y u ∧ E a y)
    (t : Shown N R a b x) : E a x := by
  obtain ⟨i, z, _, _, rfl, f, rfl⟩ := t
  obtain ⟨y, u, e, p⟩ := read _ _ f
  rwa [e, fst_pair]

theorem cell_total (h : IsSuccLimit β)
    (read : ∀ a z, ¬ R a z → ∃ y u, z = pair y u ∧ E a y)
    (one : ∀ a x y, E a x → E a y → x = y) (a b : Obj β) (c : Cut (projectum β) b) :
    ∃! x, Cell h N R a b x := by
  by_cases p : Blank N R a b
  · refine ⟨_, ⟨c, .inl ⟨p, rfl⟩⟩, ?_⟩
    rintro y ⟨_, (⟨_, m⟩|⟨i, z, d, e, t, f, _⟩)⟩
    · exact m
    · exact (f (p _ d z e t)).elim
  · obtain ⟨i, r⟩ := not_forall.mp p
    obtain ⟨d, q⟩ := not_imp.mp r
    obtain ⟨z, v⟩ := not_forall.mp q
    obtain ⟨m, u⟩ := not_imp.mp v
    obtain ⟨k, f⟩ := not_imp.mp u
    have s : Shown N R a b (fst (snd z)) := ⟨i, z, d, m, k, f, rfl⟩
    refine ⟨_, ⟨c, .inr s⟩, ?_⟩
    rintro y ⟨_, t⟩
    exact one _ _ _ (shown_sound read (t.resolve_left (fun a => p a.1))) (shown_sound read s)

structure Display (E : Obj β → Obj β → Prop) (U : ObjRel3 β) : Prop where
  strict : Strict3 Mem U
  total : ∀ a b, Cut (projectum β) b → ∃! x, U a b x
  stable : ∀ a x, E a x → ∃ k, Cut (projectum β) k ∧
    ∀ b, Cut (projectum β) b → Mem k b → U a b x

theorem display (h : IsSuccLimit β) (e : StrictGraph Mem E)
    (one : ∀ a x y, E a x → E a y → x = y) :
    ∃ U, Display E U := by
  obtain ⟨R, r, dom, read⟩ := e.leading h
  obtain ⟨N, n, s, g⟩ := listing h r
  refine ⟨Cell h N R, cell_strict h n r g, cell_total h read one, ?_⟩
  intro a x hx
  obtain ⟨z, f⟩ := dom a ⟨x, hx⟩
  obtain ⟨k, p⟩ := s.onto (pair a z)
  obtain ⟨y, u, eq, q⟩ := read a z f
  obtain rfl := one _ _ _ hx q
  refine ⟨k, s.domain _ _ p, fun b c m => ⟨c, .inr ⟨_, _, m, p, fst_pair _ _, ?_, ?_⟩⟩⟩
  · rwa [fst_pair, snd_pair]
  · rw [snd_pair, eq, fst_pair]

end OrdinalRecursion.Splitting.StrictEnumeration
