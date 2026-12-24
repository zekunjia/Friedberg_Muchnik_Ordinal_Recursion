module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongChart
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Select

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal ZFSet High Eval Schedule LowPriority

universe u

open Addresses

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {A B x y z : Γ → Obj β}
  {F Y a b r n t w : Obj β}

theorem domain_not_one (g : Domain h (projectum β) w) : w ≠ oneObj h := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,a,_,u,_,q⟩⟩ := g
  intro e
  have p : a = succ 0 := toZFSet_injective (u.trans (congrArg Subtype.val e))
  have m : (Pairing.unpair a).2 = 2 := toZFSet_injective q
  have s := Pairing.right_le (Pairing.unpair a).1 (Pairing.unpair a).2
  rw [Pairing.code_unpair,m,p,succ_eq_add_one,zero_add] at s
  exact (show (1 : Ordinal.{u}) < 2 from one_lt_two).not_ge s

theorem domain_of_row (g : Row h (projectum β) w r) : Domain h (projectum β) w := by
  obtain ⟨u,t,p,q⟩ := g
  exact ⟨t,p,p,r,u,q⟩

theorem row_uniq (g : Row h (projectum β) w a) (f : Row h (projectum β) w b) : a = b := by
  obtain ⟨_,_,_,_,_,u⟩ := g
  obtain ⟨_,_,_,_,_,q⟩ := f
  exact (unpack u q).1

namespace Chart
variable (d : Chart h l)

def History (F Y b t a : Obj β) :=
  Y = b ∧ Mem (triple (d.left a) (d.right a) t) F ∨ Y ≠ b ∧ d.L.Vote Y a t

def Admits (F Y b n r : Obj β) :=
  Mem b (d.L.pred r) ∧ d.L.Vote r b n ∧
  ∀ a, Mem a (d.L.pred b) →
    (∀ t, Mem t n → d.History F Y b t a → d.L.Vote r a t) ∧
    (¬ Mem b (d.L.pred a) → d.L.Vote b a n → d.L.Vote r a n)

def Inside (F Y b n r : Obj β) :=
  d.L.Valid r ∧ d.L.Code r ∧
    (d.L.Code b ∧ r = b ∨ ¬ d.L.Code b ∧ d.Admits F Y b n r)

def Contains (F Y b n w : Obj β) :=
  ∃ u, Cut (projectum β) u ∧ ∃ z, Cut (projectum β) z ∧
    d.Inside F Y b n (d.read u z) ∧ Row h (projectum β) w (d.number (d.read u z))

theorem inside_test (k₀ : Simple v A) (k₁ : Simple v B) (m : Simple v x) (u : Simple v y) (s : Simple v z) :
    Bounded Mem v (fun v => d.Inside (A v) (B v) (x v) (y v) (z v)) := by
  have a := (Term.last (v := v)).lift.simple
  have t := (Term.last (v := Bind v)).simple
  have j := k₁.lift.lift.eq m.lift.lift
  have p := (j.conj ((simple_triple (d.sx a) (d.sy a) t).mem k₀.lift.lift)).disj
    (j.neg.conj (d.L.vote_bounded k₁.lift.lift a t))
  have k := u.lift.ball (p.implies (d.L.vote_bounded s.lift.lift a t))
  have b := (Term.last (v := v)).simple
  have p := (d.L.simple_pred m).ball (k.conj
    ((m.lift.mem (d.L.simple_pred b)).neg.implies
      ((d.L.vote_bounded m.lift b u.lift).implies (d.L.vote_bounded s.lift b u.lift))))
  have q := (m.mem (d.L.simple_pred s)).conj ((d.L.vote_bounded s m u).conj p)
  have k := d.L.code_bounded m
  exact (d.L.valid_bounded s).conj ((d.L.code_bounded s).conj
    ((k.conj (s.eq m)).disj (k.neg.conj q)))

theorem contains_test (k₀ : Simple v A) (k₁ : Simple v B) (m : Simple v x) (u : Simple v y) (s : Simple v z) :
    Bounded Mem v (fun v => d.Contains (A v) (B v) (x v) (y v) (z v)) := by
  have r := d.sr (Term.last (v := v)).lift.simple Term.last.simple
  have k := d.simple_number r
  have f := RegularMatch.bounded_row h l le_rfl (@Term.coord (Obj β) 2 0) (.coord 1)
  have b : Bounded Mem (Bind (Bind v)) (fun j =>
      Row h (projectum β) (z j.1.1) (d.number (d.read j.1.2 j.2))) := by
    refine f.subst_simple (f := fun j : (Γ × Obj β) × Obj β => ![z j.1.1,d.number (d.read j.1.2 j.2)]) ?_
    rintro _ ⟨i,rfl⟩
    exact Fin.cases s.lift.lift (fun a => Fin.cases k (fun c => Fin.elim0 c) a) i
  exact (Term.param (source h l)).simple.bex ((Term.param (source h l)).simple.bex
    ((d.inside_test k₀.lift.lift k₁.lift.lift m.lift.lift u.lift.lift r).conj b))

noncomputable def region (F Y b n : Obj β) := Long.select h (source h l) (d.Contains F Y b n)

theorem simple_region (k₀ : Simple v A) (k₁ : Simple v B) (m : Simple v x) (u : Simple v y) :
    Simple v (fun w => d.region (A w) (B w) (x w) (y w)) :=
  Long.simple_select h (P := fun w => d.Contains (A w) (B w) (x w) (y w)) (Term.param _).simple
    (d.contains_test k₀.lift k₁.lift m.lift u.lift Term.last.simple)

theorem mem_region : Mem w (d.region F Y b n) ↔
    ∃ r, d.Inside F Y b n r ∧ Row h (projectum β) w (d.number r) := by
  rw [region,Long.mem_select h _ (d.contains_test (Term.param F).simple (Term.param Y).simple (Term.param b).simple (Term.param n).simple
    (Term.coord 0).simple)]
  constructor
  · rintro ⟨_,u,_,z,_,p,q⟩
    exact ⟨_,p,q⟩
  rintro ⟨r,p,q⟩
  have k := toZFSet_subset_toZFSet_iff.mpr (theta_le h (names h))
  exact ⟨RegularMatch.within (domain_of_row q),d.left r,k (d.below _ p.1).1,
    d.right r,k (d.below _ p.1).2,by rwa [d.recover _ p.1],by rwa [d.recover _ p.1]⟩

theorem domain (g : Mem w (d.region F Y b n)) : Domain h (projectum β) w := by
  obtain ⟨_,_,q⟩ := d.mem_region.mp g
  exact domain_of_row q

theorem mem_row (u : d.L.Valid r) (m : d.L.Code r) :
    Mem w (d.region F Y r n) ↔ Row h (projectum β) w (d.number r) := by
  rw [d.mem_region]
  constructor
  · rintro ⟨_,⟨_,_,⟨_,rfl⟩|⟨p,_⟩⟩,q⟩
    · exact q
    · exact (p m).elim
  exact fun q => ⟨_,⟨u,m,.inl ⟨m,rfl⟩⟩,q⟩

theorem overlaps (u : d.L.Valid r) (f : Mem w (d.region F Y b n))
    (q : Row h (projectum β) w (d.number r)) : d.Inside F Y b n r := by
  obtain ⟨a,m,p⟩ := d.mem_region.mp f
  exact d.unique m.1 u (row_uniq p q) ▸ m

end Chart

end OrdinalRecursion.Splitting.LowLong
