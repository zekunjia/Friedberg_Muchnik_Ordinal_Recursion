module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanSequences
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Regular

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β : Ordinal.{u}}
  {A : Obj height.{u} → Prop} {V : Obj height.{u} → Obj height → Prop}

def Slices (A : Obj height.{u} → Prop) (V : Obj height → Obj height → Prop)
    (i T : Obj height.{u}) : Prop :=
  ∃ P, V i P ∧ ∀ x, Mem x T ↔ Mem x P ∧ A x

theorem raised_slices (h : IsSuccLimit β) (b : height < β)
    (n : Native1 Mem A) (v : Native2 Mem V)
    {Γ : Type (u + 1)} {s : Scope Γ (Obj β)} {i t : Γ → Obj β}
    (hi : Term s i) (ht : Term s t) :
    Bounded Mem s (fun w => Raised (Slices A V) (i w) (t w)) := by
  let U : Obj β := ⟨S height, by rw [← C_eq_S limit]; exact (C_mem_S h).mpr b⟩
  let up := fun x : Obj height => (⟨x.val, S_mono b.le x.property⟩ : Obj β)
  have sing : Native2 Mem (fun x _ => A x) := n.apply (.coord 0)
  have check := sing.bounded_raised (v := Bind (Bind s)) h limit b .last .last
  have test := Pairing.bounded_equiv (Bounded.mem .last ht.lift.lift)
    ((Bounded.mem .last (Term.last (v := s)).lift).conj check)
  have p := v.bounded_raised h limit b hi.lift .last
  apply ((Bounded.mem ht (.param U)).conj ((Term.param U).simple.bex
    (p.conj (.ball (.param U) test)))).congr
  intro w
  constructor
  · rintro ⟨mt, _, _, ⟨j, P, ej, ep, a⟩, ok⟩
    refine ⟨j, ⟨(t w).val, mt⟩, ej, rfl, P, a, fun x => ?_⟩
    have q := ok (up x) x.property
    constructor
    · intro mx
      obtain ⟨m, y, _, ey, _, yes⟩ := q.mp mx
      refine ⟨?_, (show y = x from Subtype.ext ey) ▸ yes⟩
      rw [Mem, ep]
      exact m
    · rintro ⟨m, yes⟩
      rw [Mem, ep] at m
      exact q.mpr ⟨m, x, x, rfl, rfl, yes⟩
  · rintro ⟨j, T, ej, et, P, a, ok⟩
    refine ⟨show (t w).val ∈ S height by rw [← et]; exact T.property,
      up P, P.property, ⟨j, P, ej, rfl, a⟩, ?_⟩
    intro z mz
    let x : Obj height := ⟨z.val, mz⟩
    change z.val ∈ (t w).val ↔ z.val ∈ P.val ∧ Raised (fun x _ => A x) z z
    rw [← et]
    refine (ok x).trans (and_congr_right fun _ => ?_)
    constructor
    · exact fun yes => ⟨x, x, rfl, rfl, yes⟩
    · rintro ⟨y, _, ey, _, yes⟩
      exact (show y = x from Subtype.ext ey) ▸ yes

theorem slices_native (n : Native1 Mem A) (r : RegularSet A) (v : Exhaustion limit V) :
    Native2 Mem (Slices A V) := by
  have t : TotalOn (sigmaOneCof height) (Slices A V) := by
    intro i ci
    obtain ⟨P, p, u⟩ := v.total i ci
    obtain ⟨T, m⟩ := r P
    refine ⟨T, ⟨P, p, fun x => (m x).symm⟩, ?_⟩
    rintro T' ⟨P', p', spec⟩
    obtain rfl := u P' p'
    exact obj_ext fun x => (spec x).trans (m x)
  have h := isSuccLimit_add height.{u} isSuccLimit_omega0
  have b : height.{u} < height + ω := lt_add_of_pos_right _ omega0_pos
  have d : sigmaOneCof height.{u} < omegaOne := sigmaOneCof_eq.trans_lt omega_lt_one
  refine (short_sequence h b d t (raised_slices h b n v.native)).congr ?_
  intro w
  exact and_iff_right_of_imp fun ⟨P, p, _⟩ => v.domain _ _ p

theorem regular_zero (n : Native1 Mem A) (r : RegularSet A) :
    Strong Mem A (fun _ => False) := by
  obtain ⟨V, v⟩ := native_exhaustion limit.{u}
  have s := slices_native n r v
  have read {i T P} (t : Slices A V i T) (p : V i P) (x) :
      Mem x T ↔ Mem x P ∧ A x := by
    obtain ⟨P', p', u⟩ := t
    obtain rfl := (v.total i (v.domain _ _ p)).unique p p'
    exact u x
  have q : Native1 Mem (positive A) := by
    have X := @Term.coord (Obj height.{u}) 1 0
    have i := Term.last (v := coords (α := Obj height.{u}) 1)
    have T := Term.last (v := Bind (coords (α := Obj height.{u}) 1))
    have test := Bounded.ball (R := Mem) X.lift.lift (.mem .last T.lift)
    apply ((s.apply i.lift T).conj (.matrix test)).ex.ex.congr
    intro w
    constructor
    · rintro ⟨_, _, ⟨_, _, e⟩, a⟩
      exact fun x m => ((e x).mp (a x m)).2
    · intro a
      obtain ⟨j, P, p, m⟩ := v.covers (w 0)
      obtain ⟨T', t⟩ := r P
      exact ⟨j, T', ⟨P, p, fun x => (t x).symm⟩,
        fun x mx => (t x).mp ⟨(v.transitive j P p).mem_trans mx m, a x mx⟩⟩
  have z : Native1 Mem (negative A) := by
    have X := @Term.coord (Obj height.{u}) 1 0
    have i := Term.last (v := coords (α := Obj height.{u}) 1)
    have P := Term.last (v := Bind (coords (α := Obj height.{u}) 1))
    have T := Term.last (v := Bind (Bind (coords (α := Obj height.{u}) 1)))
    have test := Bounded.ball (R := Mem) X.lift.lift.lift
      ((Bounded.mem .last P.lift.lift).conj (.neg (.mem .last T.lift)))
    apply ((v.native.apply i.lift.lift P.lift).conj
      ((s.apply i.lift.lift T).conj (.matrix test))).ex.ex.ex.congr
    intro w
    constructor
    · rintro ⟨_, _, _, p, t, a⟩
      exact fun x m y => (a x m).2 ((read t p x).mpr ⟨(a x m).1, y⟩)
    · intro a
      obtain ⟨j, P', p, m⟩ := v.covers (w 0)
      obtain ⟨T', t⟩ := r P'
      exact ⟨j, P', T', p, ⟨P', p, fun x => (t x).symm⟩, fun x mx =>
        ⟨(v.transitive j P' p).mem_trans mx m, fun y => a x mx ((t x).mpr y).2⟩⟩
  exact (strong_empty_iff limit).mpr ((q.apply (.coord 0)).conj (z.apply (.coord 1)))

theorem nonzero_trace (n : Native1 Mem A) (p : ¬ Strong Mem A (fun _ => False)) :
    ∃ P : Obj height.{u}, ¬ Internal (fun x => Mem x P ∧ A x) :=
  not_forall.mp fun r => p (regular_zero n r)

end
end OrdinalRecursion.Splitting.Friedman
