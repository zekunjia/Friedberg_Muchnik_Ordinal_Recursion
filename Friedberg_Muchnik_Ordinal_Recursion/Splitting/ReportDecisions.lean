module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportHistory
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Ballot
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Retirement

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

open Decision Schedule Splitting.Priority

variable {h : IsSuccLimit β} {L : Ballot h} {ℓ : Obj β → Obj β}
  {H P Q R B D Y r j i n k s : Obj β}

variable (L : Ballot h) (W : Obj β) {g k' p : Γ → Obj β}

def Free (H r : Obj β) :=
  ∀ z, Mem z H → ¬ Mem r (result false (data z)) ∧ ¬ Mem r (result true (data z))

theorem bounded_free (p : Simple v a) (r : Simple v b) :
    Bounded Mem v (fun w => Free (a w) (b w)) :=
  p.ball (((r.lift.mem (simple_result false (simple_data Term.last.simple))).neg).conj
    (r.lift.mem (simple_result true (simple_data Term.last.simple))).neg)

def Live (H D r : Obj β) :=
  Mem r D ∧ L.Valid r ∧ L.Code r ∧ Free H r

theorem bounded_live (p : Simple v a) (d : Simple v b) (r : Simple v c) :
    Bounded Mem v (fun w => Live L (a w) (b w) (c w)) :=
  (r.mem d).conj ((L.valid_bounded r).conj
    ((L.code_bounded r).conj (bounded_free p r)))

def Safe (i : Bool) (n H D b U m : Obj β) :=
  Live L H D (fst m) → Known H m → ¬ Light W m U →
    (Mem (fst m) (L.pred b) → ¬ L.Harm b (fst m) n) ∧ (Mem b (L.pred (fst m)) → L.avoid i n b (fst m))

theorem bounded_safe (i : Bool) (n : Simple v a) (y : Simple v b) (d : Simple v c)
    (j : Simple v e) (u : Simple v f) (m : Simple v g) :
    Bounded Mem v (fun w => Safe L W i (a w) (b w) (c w) (e w) (f w) (g w)) :=
  let r := simple_fst m
  (bounded_live L y d r).implies ((bounded_known y m).implies
    ((light (Term.param W).simple m u).neg.implies
      (((r.mem (L.simple_pred j)).implies (L.harm_bounded j r n).neg).conj
        ((j.mem (L.simple_pred r)).implies (L.bounded_avoid i n j r)))))

def Accept (i : Bool) (n H A D Q b : Obj β) :=
  L.Side i b ∧ L.Turn b n ∧ ∃ z, Mem z D ∧ fst z = b ∧ RowAt A (L.key b) (fst (snd z)) ∧
    Mem (mask z) D ∧ Mask W (mask z) ∧ ¬ Mem z Q ∧
    ∀ x, Mem x (mask z) → Safe L W i n H D b (mask z) (fst x)

theorem bounded_accept (i : Bool) (n : Simple v a) (y : Simple v b) (r : Simple v c)
    (d : Simple v e) (q : Simple v f) (j : Simple v g) :
    Bounded Mem v (fun w => Accept L W i (a w) (b w) (c w) (e w) (f w) (g w)) := by
  have z := (Term.last (v := v)).simple
  have u := simple_fst (simple_snd (simple_snd z))
  have t := (simple_pair (L.simple_key j.lift) (simple_fst (simple_snd z))).mem r.lift
  have l := u.ball (bounded_safe L W i n.lift.lift y.lift.lift d.lift.lift
    j.lift.lift u.lift (simple_fst Term.last.simple))
  exact (L.side_bounded i j).conj ((L.bounded_turn j n).conj (d.bex (((simple_fst z).eq j.lift).conj (t.conj
    ((u.mem d.lift).conj ((bounded_mask W u).conj ((z.mem q.lift).neg.conj l)))))))

noncomputable def votes (n H A D P Q : Obj β) :=
  Long.select h D fun b => Accept L W false n H A D P b ∨ Accept L W true n H A D Q b

theorem simple_votes (n : Simple v a) (y : Simple v b) (r : Simple v c)
    (d : Simple v e) (p : Simple v f) (q : Simple v g) :
    Simple v (fun w => votes L W (a w) (b w) (c w) (e w) (f w) (g w)) :=
  Long.simple_select h (P := fun w t =>
    Accept L W false (a w) (b w) (c w) (e w) (f w) t ∨
    Accept L W true (a w) (b w) (c w) (e w) (g w) t) d
    ((bounded_accept L W false n.lift y.lift r.lift d.lift p.lift Term.last.simple).disj
      (bounded_accept L W true n.lift y.lift r.lift d.lift q.lift Term.last.simple))

theorem mem_votes :
    Mem x (votes L W n H A D P Q) ↔ Mem x D ∧
      (Accept L W false n H A D P x ∨ Accept L W true n H A D Q x) :=
  Long.mem_select h _ ((bounded_accept L W false (Term.param n).simple (Term.param H).simple
    (Term.param A).simple (Term.param D).simple (Term.param P).simple (Term.coord 0).simple).disj
    (bounded_accept L W true (Term.param n).simple (Term.param H).simple (Term.param A).simple
      (Term.param D).simple (Term.param Q).simple (Term.coord 0).simple))

def Error (A D B r : Obj β) :=
  ∃ P, Mem P D ∧ RowAt A (L.key r) P ∧ ∃ x, Mem x D ∧ Mem x P ∧ ¬ Mem x B

noncomputable def pool (D : Obj β) := (ops h).union D L.extra

theorem simple_pool (y : Simple v a) : Simple v (fun g => pool L (a g)) := by
  intro Δ s g t F f
  have b := (y.subst t).ball f
  have u := (Term.param L.extra).simple.ball f
  apply (b.conj u).congr
  intro w
  simp only [pool, (ops h).union_spec, or_imp, forall_and]

theorem in_pool (p : Mem r D) : Mem r (pool L D) :=
  ((ops h).union_spec _ _ _).mpr (.inl p)

def Lose (i : Bool) (n H A D B T r : Obj β) :=
  Live L H (pool L D) r ∧ (L.off i n (fun a => Mem a T) r ∨
    (i = false ∧ ¬ L.off true n (fun a => Mem a T) r ∧ Error L A D B r))

theorem bounded_error (m : Simple v a) (d : Simple v b) (u : Simple v c) (r : Simple v e) :
    Bounded Mem v (fun w => Error L (a w) (b w) (c w) (e w)) :=
  let t := (Term.last (v := v)).simple
  let x := (Term.last (v := Bind v)).simple
  d.bex (((simple_pair (L.simple_key r.lift) t).mem m.lift).conj
    (d.lift.bex ((x.mem t.lift).conj (x.mem u.lift.lift).neg)))

theorem bounded_lose (i : Bool) (n : Simple v a) (y : Simple v b) (m : Simple v c)
    (d : Simple v e) (u : Simple v f) (t : Simple v g) (r : Simple v p) :
    Bounded Mem v (fun w => Lose L i (a w) (b w) (c w) (e w) (f w) (g w) (p w)) := by
  have z : Bounded Mem v (fun _ => i = false) := by
    cases i
    · exact (n.eq n).congr fun _ => iff_of_true rfl rfl
    · exact (n.eq n).neg.congr fun _ => iff_of_false (not_not.mpr rfl) (by decide)
  exact (bounded_live L y (simple_pool L d) r).conj ((L.bounded_off i n t r).disj
    (z.conj ((L.bounded_off true n t r).neg.conj (bounded_error L m d u r))))

noncomputable def losses (i : Bool) (n H A D B T : Obj β) :=
  Long.select h (pool L D) (Lose L i n H A D B T)

theorem simple_losses (i : Bool) (n : Simple v a) (y : Simple v b) (m : Simple v c)
    (d : Simple v e) (u : Simple v f) (t : Simple v g) :
    Simple v (fun w => losses L i (a w) (b w) (c w) (e w) (f w) (g w)) :=
  Long.simple_select h (P := fun w => Lose L i (a w) (b w) (c w) (e w) (f w) (g w))
    (simple_pool L d) (bounded_lose L i n.lift y.lift m.lift d.lift u.lift t.lift Term.last.simple)

theorem mem_losses {T : Obj β} (i : Bool) :
    Mem r (losses L i n H A D B T) ↔ Lose L i n H A D B T r :=
  (Long.mem_select h _ (bounded_lose L i (Term.param n).simple (Term.param H).simple
    (Term.param A).simple (Term.param D).simple (Term.param B).simple (Term.param T).simple
    (Term.coord 0).simple)).trans (and_iff_right_of_imp (fun u => u.1.1))

end Report
end OrdinalRecursion.Splitting
