module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanMatrix
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanEvents
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanPressing

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β : Ordinal.{u}} {F A B : Obj height.{u} → Prop}
  {R V : Obj height.{u} → Obj height → Prop}

def AboveTop (h : IsSuccLimit β) (b : height < β) (F : Obj height.{u} → Prop)
    (D P : Obj β) :=
  ∀ x, Mem x (base h b) → (Mem x P ↔
    Mem x (productObj D (up b time)) ∧ ¬ Raised (fun x _ => F x) x x)

def AbovePositive (h : IsSuccLimit β) (b : height < β) (A : Obj height.{u} → Prop)
    (U : Obj β) :=
  ∀ x, Mem x (base h b) → Mem x U → Raised (fun x _ => A x) x x

def AboveOffer (h : IsSuccLimit β) (b : height < β) (F A B : Obj height.{u} → Prop)
    (R V : Obj height → Obj height → Prop) (a D : Obj β) :=
  ∃ T, Mem T (base h b) ∧ ∃ P, Mem P (base h b) ∧ ∃ X, Mem X (base h b) ∧
    ∃ Y, Mem Y (base h b) ∧ Raised V a T ∧ AboveTop h b F D P ∧
      Raised R P (Eval.pair X Y) ∧ Mem X T ∧ Mem Y T ∧
        AbovePositive h b A X ∧ AbovePositive h b B Y

theorem above_offer (h : IsSuccLimit β) (b : height < β) (a D : Obj height.{u}) :
    AboveOffer h b F A B R V (up b a) (up b D) ↔
      ∃ T P X Y, V a T ∧ Exact (fun z => ¬ F z) (block D) P ∧
        R P (Eval.pair X Y) ∧ Mem X T ∧ Mem Y T ∧ positive A X ∧ positive B Y := by
  have e (X Y : Obj height) : Eval.pair (up b X) (up b Y) = up b (Eval.pair X Y) := rfl
  unfold AboveOffer AboveTop AbovePositive
  simp only [base_exists, base_all, e, raised_up]
  rfl

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x y d a : Γ → Obj β}

theorem bounded_top (h : IsSuccLimit β) (b : height < β) (f : Matrix F)
    (hd : Term v d) (hp : Term v x) :
    Bounded Mem v (fun w => AboveTop h b F (d w) (x w)) := by
  have s : StrictGraph Mem (fun x _ => F x) := f.entries.apply (.coord 0)
  have k := s.bounded_raised (v := Bind v) h limit b .last .last
  have t := Long.simple_product hd.lift.simple (Term.param (up b time)).simple
  exact .ball (.param (base h b)) (bounded_equiv (.mem .last hp.lift)
    ((t.mem_term .last).conj k.neg))

theorem bounded_pos (h : IsSuccLimit β) (b : height < β) (n : Native1 Mem A)
    (hx : Term v x) : Bounded Mem v (fun w => AbovePositive h b A (x w)) := by
  have s : Native2 Mem (fun x _ => A x) := n.apply (.coord 0)
  exact .ball (.param (base h b)) ((Bounded.mem .last hx.lift).implies
    (s.bounded_raised h limit b .last .last))

theorem bounded_offer (h : IsSuccLimit β) (b : height < β) (f : Matrix F)
    (n : Native1 Mem A) (m : Native1 Mem B) (r : StrictGraph Mem R) (q : Native2 Mem V)
    (ha : Term v a) (hd : Term v d) :
    Bounded Mem v (fun w => AboveOffer h b F A B R V (a w) (d w)) := by
  let Z := base h b
  have T := (Term.last (v := v)).lift.lift.lift
  have P := (Term.last (v := Bind v)).lift.lift
  have X := (Term.last (v := Bind (Bind v))).lift
  have i := q.bounded_raised h limit b ha.lift.lift.lift.lift T
  have t := bounded_top h b f hd.lift.lift.lift.lift P
  have j := (r.bounded_raised h limit b P.lift .last).subst_last (X.simple_pair .last)
  have p := (bounded_pos h b n X).conj (bounded_pos h b m .last)
  have w := (Bounded.mem X T).conj ((Bounded.mem .last T).conj p)
  exact (Term.param Z).simple.bex ((Term.param Z).simple.bex ((Term.param Z).simple.bex
    ((Term.param Z).simple.bex (i.conj (t.conj (j.conj w))))))

theorem joint_bound (f : Matrix F) (n : Native1 Mem A) (m : Native1 Mem B)
    (r : StrictGraph Mem R)
    (t : ∀ P, Success F P ↔ ∃ Z, R P Z ∧ Together (positive A) (positive B) Z) :
    ∃ T : Obj height, T.val.IsTransitive ∧ ∀ P, Success F P →
      ∃ P' X Y, Included P P' ∧ R P' (Eval.pair X Y) ∧
        Mem X T ∧ Mem Y T ∧ positive A X ∧ positive B Y := by
  have h := isSuccLimit_add height.{u} isSuccLimit_omega0
  have b : height.{u} < height + ω := lt_add_of_pos_right _ omega0_pos
  have p := proper.trans b
  obtain ⟨V, v⟩ := native_exhaustion limit.{u}
  let L := fun a D (_ : Obj (height + ω)) => AboveOffer h b F A B R V a D
  let E := fun a => EntryAt (L a)
  have s {Δ : Type (u + 1)} {w : Scope Δ (Obj (height.{u} + ω))}
      {a j k : Δ → Obj (height.{u} + ω)} (ha : Term w a) (hj : Term w j) (hk : Term w k) :
      Bounded Mem w (fun z => E (a z) (j z) (k z)) :=
    bounded_entryAt h p (R := fun z => L (a z)) hj hk
      (bounded_offer h b f n m r v.native ha.lift .last)
  have all (i) (hi : i < omegaOne) : ∃ a k, Cut ω a ∧ Cut (alephL i) k ∧
      E a (point h (hi.trans (one_lt_alpha.trans p))) k := by
    have d := (cut_point limit ((alephL_lt.mpr hi).trans proper)).mpr (alephL_lt.mpr hi)
    obtain ⟨P, e⟩ := f.maximum d
    obtain ⟨_, g, X, Y, rfl, x, y⟩ := (t P).mp (success_of_exact d e)
    obtain ⟨a, T, u, z⟩ := v.covers (Eval.pair X Y)
    have cp : ({X.val, Y.val} : ZFSet) ∈ T.val :=
      (v.transitive _ _ u).mem_trans (mem_pair.mpr (.inr rfl)) z
    have ca : Cut ω a := sigmaOneCof_eq ▸ v.domain _ _ u
    refine ⟨up b a, zeroObj h, ca, (cut_point h _).mpr (omega0_pos.trans_le (alephL_mem _).1),
      up b (segment hi), ⟨i, hi, rfl, rfl⟩, (above_offer h b a (segment hi)).mpr ?_⟩
    exact ⟨T, P, X, Y, u, e, g, (v.transitive _ _ u).mem_trans (mem_pair.mpr (.inl rfl)) cp,
      (v.transitive _ _ u).mem_trans (mem_pair.mpr (.inr rfl)) cp, x, y⟩
  obtain ⟨a, ca, ρ, _, tails⟩ := pressing h p (R := E) s all
  have w := omega_lt_alpha.trans proper
  obtain ⟨d, hd, rfl⟩ := (cut_iff h (w.trans b).le _).mp ca
  let i := point limit (hd.trans w)
  have ci : Cut (sigmaOneCof height) i := by
    rw [sigmaOneCof_eq]
    exact (cut_point limit _).mpr hd
  obtain ⟨T, u, only⟩ := v.total _ ci
  refine ⟨T, v.transitive _ _ u, ?_⟩
  rintro P ⟨⟨U, c, j⟩, good⟩
  obtain ⟨μ, lm, rfl⟩ := (cut_iff limit proper.le _).mp c
  obtain ⟨s, hs, a⟩ := cofinal lm
  obtain ⟨k, hk, le, _, _, D, e, q⟩ := tails s hs
  obtain rfl : D = up b (segment hk) := e.right_unique ⟨k, hk, rfl, rfl⟩
  obtain ⟨T', P', X, Y, u', l, g, o⟩ := (above_offer h b i (segment hk)).mp q
  obtain rfl := only T' u'
  refine ⟨P', X, Y, fun x mx => (l x).mpr ⟨?_, good _ mx⟩, g, o⟩
  obtain ⟨r, t, rfl, mr, mt⟩ := productObj_iff.mp (j _ mx)
  exact productObj_iff.mpr ⟨_, _, rfl, toZFSet_subset_toZFSet_iff.mpr
    (a.le.trans (alephL_mono.monotone le)) mr, mt⟩

end
end OrdinalRecursion.Splitting.Friedman
