module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ThresholdCardinals
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongBoxes
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Hit

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal ZFSet High Eval Schedule LowPriority

universe u

variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y z : Γ → Obj β}
  {a b r s n t w : Obj β}

theorem bit_short (i : Bool) : Cut (kappa β) (boolObj h i) :=
  Long.bit_cut h (omega0_le_of_isSuccLimit (kappa_limit h)) i

include h in
theorem short (q : Cut (kappa β) a) : Cut (projectum β) a :=
  toZFSet_subset_toZFSet_iff.mpr (kappa_spec h).1 q

theorem pack_tick (p : Cut (kappa β) a) (q : Cut (kappa β) b) : Cut (kappa β) (packOrd h l a b) :=
  packOrd_cut h l (fun _ _ => Pairing.code_lt_cardinal h (kappa_card h ((kappa_spec h).1.trans_lt (Matched.proper h l)))
    (omega0_le_of_isSuccLimit (kappa_limit h))) (kappa_spec h).1 p q

noncomputable def stamp (t r i : Obj β) := packOrd h l t (packOrd h l r i)

theorem simple_stamp (p : Simple v x) (q : Simple v y) (s : Simple v z) :
    Simple v (fun w => stamp h l (x w) (y w) (z w)) :=
  simple_packOrd h l p (simple_packOrd h l q s)

theorem stamp_short (ct : Cut (kappa β) t) (cr : Cut (kappa β) r) (ci : Cut (kappa β) a) :
    Cut (kappa β) (stamp h l t r a) := pack_tick h l ct (pack_tick h l cr ci)

theorem stamp_eq (ct : Cut (kappa β) t) (cr : Cut (kappa β) r) (ci : Cut (kappa β) a)
    (cn : Cut (kappa β) n) (cs : Cut (kappa β) s) (cj : Cut (kappa β) b)
    (e : stamp h l t r a = stamp h l n s b) : t = n ∧ r = s ∧ a = b := by
  obtain ⟨u,m⟩ := packOrd_inj (short h ct) (short h (pack_tick h l cr ci))
    (short h cn) (short h (pack_tick h l cs cj)) e
  exact ⟨u,packOrd_inj (short h cr) (short h ci) (short h cs) (short h cj) m⟩

def RightTurn (n : Obj β) := ∃ a, Cut (kappa β) a ∧ packOrd h l a (oneObj h) = n
noncomputable def turn (n : Obj β) :=
  Long.branch (RightTurn h l n) (oneObj h) (zeroObj h)

theorem simple_turn (p : Simple v x) : Simple v (fun w => turn h l (x w)) :=
  Long.simple_branch ((Term.param (times h l)).simple.bex
    ((simple_packOrd h l Term.last.simple (Term.param (oneObj h)).simple).eq p.lift))
    (Term.param _).simple (Term.param _).simple

theorem has_turn (n : Obj β) : ∃ i, turn h l n = boolObj h i := by
  unfold turn Long.branch
  split
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

theorem turn_tick (n : Obj β) : Cut (kappa β) (turn h l n) := by
  obtain ⟨i,e⟩ := has_turn h l n
  exact e.symm ▸ bit_short h i

theorem turn_after (i : Bool) (n : StrictCofinalityIndex β) :
    ∃ m ≥ n, turn h l (obj h m) = boolObj h i := by
  obtain ⟨m,e⟩ := of_cut h (pack_tick h l (obj_cut h n) (bit_short h i))
  refine ⟨m,?_,?_⟩
  · obtain ⟨j,p,v⟩ := (cut_iff h (Approximation.cap h) _).mp (bit_short h i)
    rw [v,obj,packOrd_val h l (n.property.trans_le (kappa_spec h).1)
      (p.trans_le (kappa_spec h).1)] at e
    exact (Pairing.left_le _ _).trans_eq ((point_eq h _ _).mp e)
  cases i
  · have no : ¬ RightTurn h l (obj h m) := by
      rintro ⟨a,t,u⟩
      have z := packOrd_inj (short h t) (short h (bit_short h true))
        (short h (obj_cut h n)) (short h (bit_short h false)) (u.trans e.symm)
      exact zero_ne_one h z.2.symm
    simp only [turn,Long.branch,no,↓reduceIte]
    rfl
  · have yes : RightTurn h l (obj h m) := ⟨_,obj_cut h n,e⟩
    simp only [turn,Long.branch,yes,↓reduceIte]
    rfl

theorem bool_inj {i j : Bool} (e : boolObj h i = boolObj h j) : i = j := by
  cases i <;> cases j
  · rfl
  · exact (zero_ne_one h e).elim
  · exact (zero_ne_one h e.symm).elim
  · rfl

end OrdinalRecursion.Splitting.LowLong
