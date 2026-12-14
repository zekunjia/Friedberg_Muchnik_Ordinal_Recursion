module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.History
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Trace

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {g : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p q f : Γ → Obj β}

def Failure (h : IsSuccLimit β) (L : ObjRel4 β) (Rq Rs : ObjRel5 β)
    (z B a j k : Obj β) : Prop :=
  ∃ i W U t X, Rq B j (zeroObj h) i W ∧ Rs B k (zeroObj h) i U ∧ L z i t X ∧
    ¬ OrderType.LongEnough (meet (meet W U) X) a

theorem failure_test (h : IsSuccLimit β) (l : CofBelow β)
    (pg : Programs h Rq Rs V) (live : Single.Live h (projectum β) L)
    {m n : Γ → Obj β} (hz : Simple v p) (hb : Simple v q) (ha : Simple v f)
    (hj : Term v m) (hk : Term v n) :
    SigmaOne Mem v (fun w => Failure h L Rq Rs (p w) (q w) (f w) (m w) (n w)) := by
  have i := (Term.last (v := v)).lift.lift.lift.lift
  have W := (Term.last (v := (Bind v))).lift.lift.lift
  have U := (Term.last (v := (Bind (Bind v)))).lift.lift
  have t := (Term.last (v := (Bind (Bind (Bind v))))).lift
  have X := (Term.last (v := (Bind (Bind (Bind (Bind v))))))
  have B := hb.lift.lift.lift.lift.lift
  have j := hj.lift.lift.lift.lift.lift
  have k := hk.lift.lift.lift.lift.lift
  have rq := Single.native5_simple pg.request B j.simple (Term.param (zeroObj h)).simple
    i.simple W.simple
  have rs := Single.native5_simple pg.restraint B k.simple (Term.param (zeroObj h)).simple
    i.simple U.simple
  have stage := live.native.on_simple hz.lift.lift.lift.lift.lift i.simple t.simple X.simple
  have cut := Simple.longEnough h l ((W.simple.meet U.simple).meet X.simple)
    ha.lift.lift.lift.lift.lift
  exact (rq.conj (rs.conj (stage.conj (.matrix cut.neg)))).ex.ex.ex.ex.ex

def TestArgs (h : IsSuccLimit β) (L : ObjRel4 β) (Rq Rs : ObjRel5 β)
    (x j k : Obj β) := Failure h L Rq Rs (fst x) (fst (snd x)) (snd (snd x)) j k

theorem testArgs_native (h : IsSuccLimit β) (l : CofBelow β)
    (pg : Programs h Rq Rs V) (live : Single.Live h (projectum β) L) :
    Native3 Mem (TestArgs h L Rq Rs) := by
  have x := (@Term.coord (Obj β) 3 0).simple
  exact failure_test h l pg live (simple_fst x) (simple_fst (simple_snd x))
    (simple_snd (simple_snd x)) (.coord 1) (.coord 2)

theorem Failure.mono (m : Failure h L Rq Rs z B b j k) (sub : b.val ⊆ a.val) :
    Failure h L Rq Rs z B a j k := by
  obtain ⟨i, W, U, t, X, p, q, r, no⟩ := m
  exact ⟨i, W, U, t, X, p, q, r, fun u => no (fun _ b => u _ (sub b))⟩

theorem failure_small (h : IsSuccLimit β) (l : CofBelow β)
    (m : Failure h L Rq Rs z B (point h (l.proper h)) j k) :
    ∃ a, Cut (projectum β) a ∧ Failure h L Rq Rs z B a j k := by
  obtain ⟨i, W, U, t, X, p, q, r, no⟩ := m
  have lt := (projectum_limit h).succ_lt
    (lt_of_not_ge ((OrderType.longEnough_iff h l _).not.mp no))
  exact ⟨point h (lt.trans (l.proper h)), (cut_point h _).mpr lt,
    i, W, U, t, X, p, q, r, (OrderType.longEnough_iff h l _).not.mpr (not_le.mpr (lt_succ _))⟩

def Sufficient (h : IsSuccLimit β) (l : CofBelow β) (L : ObjRel4 β) (Rq Rs : ObjRel5 β)
    (z B a : Obj β) : Prop :=
  Cut (projectum β) (fst B) ∧
  (theta β ≤ projectumCof β → ∀ j, Mem j (fst B) → ∀ k, Mem k (fst B) →
    Failure h L Rq Rs z B (point h (l.proper h)) j k → Failure h L Rq Rs z B a j k)

theorem sufficient_strict (h : IsSuccLimit β) (l : CofBelow β)
    (pg : Programs h Rq Rs V) (live : Single.Live h (projectum β) L)
    (hz : Term v p) (hb : Term v q) (ha : Term v f) :
    SigmaTwo Mem v (fun w => Sufficient h l L Rq Rs (p w) (q w) (f w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  by_cases le : theta β ≤ projectumCof β
  · let top := point h (l.proper h)
    have n := testArgs_native h l pg live
    have b := (simple_fst hb.simple).lift.lift
    have Y := (Term.last (v := v)).lift
    have Z := Term.last (v := Bind v)
    have x := Eval.simple_pair hz.lift.lift.simple
      (Eval.simple_pair hb.lift.lift.simple (Term.param top).simple)
    have y := Eval.simple_pair hz.lift.lift.simple
      (Eval.simple_pair hb.lift.lift.simple ha.lift.lift.simple)
    have includeAll := Bounded.ball Y (Bounded.mem (R := Mem) .last Z.lift)
    have atTop := grid_strict h l true n x b b Y.simple
    have atA := grid_strict h l true n y b b Z.simple
    refine (atTop.conj (atA.conj (SigmaOne.matrix includeAll).strict)).ex.ex.congr ?_
    intro w
    constructor
    · rintro ⟨F, G, u, t, sub⟩
      refine ⟨u.1, ?_⟩
      intro _ j hj k hk fail
      have f := (u.row (i := j) (j := k)).mpr ⟨hj, hk, by
        simp only [SignedProp, TestArgs, fst_pair, snd_pair, ↓reduceIte]; exact fail⟩
      have g := (t.row (i := j) (j := k)).mp (sub _ f)
      simpa only [SignedProp, TestArgs, fst_pair, snd_pair, ↓reduceIte] using g.2.2
    · rintro ⟨cut, inc⟩
      obtain ⟨F, u, _⟩ := grid_total h l true n cut cut
        (Eval.pair (p w) (Eval.pair (q w) top))
      obtain ⟨G, t, _⟩ := grid_total h l true n cut cut
        (Eval.pair (p w) (Eval.pair (q w) (f w)))
      refine ⟨F, G, u, t, ?_⟩
      intro r m
      obtain ⟨pr, a⟩ := (u.2.2 r).mp m
      refine (t.2.2 r).mpr ⟨pr, ?_⟩
      obtain ⟨j, k, rfl, hj, hk⟩ := productObj_iff.mp pr
      simp only [SignedProp, TestArgs, fst_pair, snd_pair, ↓reduceIte] at a ⊢
      exact inc le j hj k hk a
  · simp only [Sufficient, le, IsEmpty.forall_iff, and_true]
    exact (SigmaOne.matrix (cut_simple h (l.proper h) (simple_fst hb.simple))).strict

theorem sufficient_exists (h : IsSuccLimit β) (l : CofBelow β)
    (pg : Programs h Rq Rs V) (live : Single.Live h (projectum β) L)
    (z : Obj β) (ok : Prepared B) : ∃ a, Cut (projectum β) a ∧ Sufficient h l L Rq Rs z B a := by
  have c := ok.cut h
  by_cases le : theta β ≤ projectumCof β
  · have d' := ok.2
    rw [width, ite_eq_right (not_lt.mpr le)] at d'
    obtain ⟨η, hη, eq⟩ := (cut_iff h ((projectumCof_le h).trans (projectum_le h)) _).mp d'
    have card := projectumCof_mCardinal h (l.2.trans (l.proper h))
    have lt := code_lt_cardinal h card (omega0_le_of_isSuccLimit (projectumCof_limit h)) hη hη
    have n : Native3 Mem (fun j k a => Failure h L Rq Rs z B a j k) :=
      failure_test h l pg live (Term.param z).simple (Term.param B).simple
        (Term.coord 2).simple (.coord 0) (.coord 1)
    obtain ⟨a, hp, f⟩ := bound_rectangle h l (hη.trans l.2) (hη.trans l.2) le_rfl
      (projectum_limit h).pos (bounded_projectumCof h lt) n
    refine ⟨a, hp, c, ?_⟩
    intro _ j hj k hk bad
    rw [eq] at hj hk
    obtain ⟨b, m, f⟩ := f j hj k hk (failure_small h l bad)
    exact f.mono (((isOrdinal_toZFSet _).mem hp).subset_of_mem m)
  · exact ⟨_, (cut_point h h.pos).mpr (projectum_limit h).pos, c, fun t => (le t).elim⟩

theorem common_bound (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    (s : RegularScale β T) (pg : Programs h Rq Rs V) (live : Single.Live h (projectum β) L)
    (z : Obj β) (ok : Prepared B) (v : Names h l n G) :
    ∃ a, Bounds E T n G a ∧ Sufficient h l L Rq Rs z B a := by
  obtain ⟨a, p⟩ := bounds_exists h e s v
  obtain ⟨b, q, t⟩ := sufficient_exists h l pg live z ok
  rcases OrderType.compare h p.1 q with lt | rfl | lt
  · have sub := ((isOrdinal_toZFSet _).mem q).subset_of_mem lt
    refine ⟨b, ⟨q, sub p.2.1, ?_⟩, t⟩
    intro j X g
    obtain ⟨x, y⟩ := p.2.2 j X g
    exact ⟨fun m => sub (x m), fun _ m => sub (y _ m)⟩
  · exact ⟨_, p, t⟩
  · have sub := ((isOrdinal_toZFSet _).mem p.1).subset_of_mem lt
    exact ⟨a, p, t.1, fun le j hj k hk g => (t.2 le j hj k hk g).mono sub⟩

end

end OrdinalRecursion.Batch
