module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.MatchedPoints
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TamePartition

@[expose] public section

namespace OrdinalRecursion.Splitting.Matched

open Ordinal Order Eval High NativeRun Greedy Tame

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {X : Obj β → Prop} {E F G : Obj β → Obj β → Prop} {j : Obj β → Obj β}
  {L J s t H q M A R z k x y P : Obj β} {i : Bool}

def Hit (J M z : Obj β) : Prop :=
  ∃ q, Mem q J ∧ Mem (pair (fst q) (fst z)) M ∧ snd (snd q) = oneObj h

def Paint (i : Bool) (J M z : Obj β) := SignedProp i (Hit h J M z)

theorem bounded_paint {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c : Γ → Obj β}
    (i : Bool) (u : Term v a) (w : Term v b) (t : Term v c) :
    Bounded Mem v (fun r => Paint h i (a r) (b r) (c r)) := by
  have q := Term.last (v := v)
  have e := (simple_pair (simple_fst q.simple) (simple_fst t.lift.simple)).mem w.lift.simple
  have b := (simple_snd (simple_snd q.simple)).eq (Term.param (oneObj h)).simple
  have g := u.simple.bex (e.conj b)
  cases i
  · exact g.neg
  · exact g

def Part (F G : Obj β → Obj β → Prop) (i : Bool) (x : Obj β) :=
  ∃ s L J M z, Fresh F s L ∧ G s J ∧ Chosen h l F G s M ∧
    Mem z L ∧ x = snd z ∧ Paint h i J M z

theorem Data.agree (d : Data X j E F G) (f : Fresh F s L) (g : G s J)
    (a : Chosen h l F G s M) (m : Mem z L) (p : Part h l F G i (snd z)) :
    Paint h i J M z := by
  obtain ⟨t, K, I, N, y, b, c, e, n, eq, w⟩ := p
  have u := d.fresh f m
  have v := d.fresh b n
  have zy : z = y := u.2.2.trans (by rw [u.2.1, eq, ← v.2.1, ← v.2.2])
  subst y
  obtain rfl := d.input.unique_time f b m n
  obtain rfl := (d.requests.total _ (d.requests.domain _ _ g)).unique g c
  obtain rfl := Value.unique (d.single h l) a e
  exact w

theorem Data.partition (d : Data X j E F G) : Partition X (Part h l F G) := by
  have sub (i x) (p : Part h l F G i x) : X x := by
    obtain ⟨_, _, _, _, _, f, _, _, m, rfl, _⟩ := p
    exact (d.fresh f m).1
  constructor
  · intro i
    let v := coords (α := Obj β) 1
    have s := (Term.last (v := v)).lift.lift.lift.lift
    have L := (Term.last (v := Bind v)).lift.lift.lift
    have J := (Term.last (v := Bind (Bind v))).lift.lift
    have M := (Term.last (v := Bind (Bind (Bind v)))).lift
    have z := Term.last (v := Bind (Bind (Bind (Bind v))))
    have x := (@Term.coord (Obj β) 1 0).lift.lift.lift.lift.lift
    have b := (Bounded.mem z L).conj ((x.simple.eq (simple_snd z.simple)).conj
      (bounded_paint h i J M z))
    exact (((d.input.fresh_native h).apply s L).conj ((d.requests.native.apply s J).conj
      (((d.chosen_native h l).apply s M).conj (.matrix b)))).ex.ex.ex.ex.ex
  · intro x
    constructor
    · intro u
      obtain ⟨s, L, f, n⟩ := d.input.first h (show Tagged X j (pair (j x) x) from ⟨_, u, rfl⟩)
      have c := f.choose_spec.choose_spec.2.1.1.1
      obtain ⟨J, g, _⟩ := d.requests.total _ c
      obtain ⟨M, m, _⟩ := d.chosen_total h l _ c
      by_cases a : Hit h J M (pair (j x) x)
      · exact .inr ⟨s, L, J, M, _, f, g, m, n, (snd_pair _ _).symm, a⟩
      · exact .inl ⟨s, L, J, M, _, f, g, m, n, (snd_pair _ _).symm, a⟩
    · exact fun p => p.elim (sub false x) (sub true x)
  · rintro _ ⟨s, L, J, M, z, f, g, a, m, rfl, no⟩ yes
    exact no (d.agree h l f g a m yes)

theorem Data.missed (d : Data X j E F G)
    (p : positive (Part h l F G i) P)
    (u : G s J) (m : Mem q J) (b : Color h (!i) q) (e : fst (snd q) = P) :
    ∀ y, ¬ Win h l F G (fst q) y := by
  rintro y ⟨t, N, out, w⟩
  have a := out
  obtain ⟨H, _, L, K, A, R, f, g, c, n⟩ := a
  obtain ⟨_, r, mr, eq, z, mz, x, rfl⟩ := edge_of_match h l c n w
  obtain rfl := d.request_eq u m g mr eq
  rw [e] at x
  have paint := d.agree h l f g out mz (p _ x)
  cases i
  · exact paint ⟨_, mr, w, b⟩
  · obtain ⟨r, y, t, yes⟩ := paint
    obtain rfl := d.request_eq g mr g y (independent h l (c.edges h l) n w t (.inr rfl)).1
    exact b yes

def Tail (P A T : Obj β) :=
  ∀ x, Mem x T ↔ Mem x P ∧ ¬ ∃ z, Mem z A ∧ x = snd z

theorem tail_exists (P A : Obj β) : ∃ T, Tail P A T := by
  have n := (Term.param A).simple.bex
    ((@Term.coord (Obj β) 1 0).lift.simple.eq (simple_snd Term.last.simple))
  exact Bounded.separate (p := fun x => ¬ ∃ z, Mem z A ∧ x = snd z) n.neg P

theorem bounded_tail {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c : Γ → Obj β}
    (u : Term v a) (w : Term v b) (t : Term v c) :
    Bounded Mem v (fun r => Tail (a r) (b r) (c r)) := by
  have e := (w.lift.simple.bex ((Term.last (v := v)).lift.simple.eq
    (simple_snd Term.last.simple))).neg
  have p := t.simple.ball ((Bounded.mem .last u.lift).conj e)
  have g := u.simple.ball (e.implies (.mem .last t.lift))
  exact (p.conj g).congr fun _ => ⟨fun ⟨u, v⟩ x => ⟨u x, fun ⟨m, f⟩ => v x m f⟩,
    fun u => ⟨fun x => (u x).mp, fun x m f => (u x).mpr ⟨m, f⟩⟩⟩

theorem Data.tail (d : Data X j E F G)
    (p : positive (Part h l F G i) P) :
    ∃ s A T k, F s A ∧ Tail P A T ∧ Cut (projectum β) k ∧
      ∀ x, Mem x T → ∃ r, Mem r k ∧ Win h l F G r (j x) := by
  obtain ⟨k, code⟩ := d.codes.onto (pair P (boolObj h (!i)))
  let q := pair k (pair P (boolObj h (!i)))
  have side : Color h (!i) q := by
    unfold Color q
    rw [snd_pair, snd_pair]
    cases i
    · exact rfl
    · exact zero_ne_one h
  have e : fst (snd q) = P := by unfold q; rw [snd_pair, fst_pair]
  obtain ⟨s, J, g, m⟩ := (d.requests.cover q).mp ⟨k, _, rfl, code⟩
  have hs := d.requests.domain _ _ g
  obtain ⟨A, u, _⟩ := d.input.total _ hs
  obtain ⟨T, b⟩ := tail_exists P A
  refine ⟨_, _, _, fst q, u, b, (d.bound g m).1, fun x y => ?_⟩
  obtain ⟨mx, v⟩ := (b x).mp y
  obtain ⟨t, L, I, M, z, f, a, _, n, rfl, _⟩ := p x mx
  obtain ⟨B, r, c⟩ := ((d.input.fresh_iff f).mp n).1
  have lt : Mem s t := by
    rcases compare hs (d.requests.domain _ _ a) with lt | rfl | gt
    · exact lt
    · exact (v ⟨_, (d.input.total _ hs).unique r u ▸ c, rfl⟩).elim
    · exact (v ⟨_, d.input.increasing _ _ _ _ r u gt c, rfl⟩).elim
  have mq : Mem q I := d.requests.increasing _ _ _ _ g a lt m
  rw [← (d.fresh f n).2.1]
  exact d.loses h l a f mq n (e.symm ▸ mx) (d.missed h l p g m side e)

end OrdinalRecursion.Splitting.Matched
