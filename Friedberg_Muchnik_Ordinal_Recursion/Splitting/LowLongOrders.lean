module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongChart
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Labels
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.OrderedLabelSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SuccessorLabelsData

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace LowLong

open High Eval Schedule

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}

variable (d : Report.OrderedLabels h)

theorem asymmetric (a b) (v : d.Valid b) (m : Mem a (d.pred b)) : ¬ Mem b (d.pred a) := by
  intro n
  have z := d.trans _ _ _ v n m
  obtain ⟨x, _, q, w⟩ := d.least _ v (fun r => r = b) ⟨b, z, rfl⟩
  subst x
  exact w b z rfl

noncomputable def ordinary (l : sigmaOneCof β < projectum β) : Rules h l where
  Valid := d.Valid
  pred := d.pred
  Code := d.Code
  Side := d.Side
  key := d.key
  Vote := d.Vote
  Harm := d.Harm
  valid_bounded := d.valid_bounded
  simple_pred := d.simple_pred
  code_bounded := d.code_bounded
  side_bounded := d.side_bounded
  simple_key := d.simple_key
  vote_bounded := d.vote_bounded
  harm_bounded := d.harm_bounded
  compare := d.compare
  earlier := d.earlier
  trans := d.trans
  exclusive := d.exclusive
  extra := (ops h).empty
  Turn := fun _ _ => True
  bounded_turn := fun a _ => (a.eq a).congr fun _ => iff_true_intro rfl
  code_before := fun a b v _ => asymmetric d a b v
  turn_unique := fun a b _ _ v _ _ m n => (asymmetric d a b v m n).elim
  cofinal := by
    intro b _ i n
    obtain ⟨m, t, e⟩ := turn_after h l i n
    exact ⟨m, t, trivial, e⟩

theorem ordinary_complete (l : sigmaOneCof β < projectum β) : Complete (ordinary d l) where
  correct_code := fun j q V v _ => d.correct_code j q V v
  correct_diag := by
    intro s j c V R _ _ v r _ _ _ _
    obtain ⟨b, y, a, t, p⟩ := d.correct_diag s j c V R v r
    exact ⟨b, y, a, t, fun _ _ m q => p _ _ m.1 q⟩

def PreparedChart (c : Chart h l) := Complete c.L ∧
  ∀ r, c.L.Valid r → c.L.Code r → Mem r c.L.extra → ∀ n, c.Active (c.D.bound l n) r

theorem limit_chart (l : sigmaOneCof β < projectum β) (D : Display h)
    (t : LimitOfCardinals β (theta β)) : ∃ c : Chart h l, PreparedChart c := by
  obtain ⟨u⟩ := Report.labels h (l.trans_le (projectum_le h)) D.long t
  refine ⟨⟨D, ordinary u.ordered l, id, id, fun x _ => x, fun q => q, fun q => q, fun q _ => q,
    fun _ _ => rfl, fun _ p => ⟨p,p⟩, ?_⟩, ordinary_complete _ _,
    fun _ _ _ m => ((ops h).empty_spec _ m).elim⟩
  intro a b n _ e p _
  have m : Mem a (D.bound l n) :=
    ((ZFSet.isOrdinal_toZFSet _).mem (D.small l n)).isTransitive.mem_trans e p
  exact ⟨m,m⟩

theorem block_chart (l : sigmaOneCof β < projectum β) (D : Display h) {μ : Ordinal.{u}}
    (b : Report.Blocks h μ) (L : Rules h l) (v : ∀ x, L.Valid x → b.Valid x)
    (c : Complete L) : ∃ t : Chart h l, PreparedChart t := by
  have m (x) (q : L.Valid x) : Cut (theta β) (fst x) ∧ Cut (theta β) (snd x) := by
    obtain ⟨i, j, rfl, v, _, w⟩ := b.of_valid (v x q)
    rw [fst_pair, snd_pair]
    exact ⟨v, toZFSet_subset_toZFSet_iff.mpr b.a.smaller.le w⟩
  have a (x) (q : L.Valid x) (n) :
      Mem (fst x) (D.bound l n) ∧ Mem (snd x) (D.bound l n) := by
    rw [D.bound_iff, D.bound_iff, D.bounds.full b.a _ n.property, max_eq_right D.long.le]
    exact m x q
  refine ⟨⟨D, L, fst, snd, pair, simple_fst, simple_snd, simple_pair, ?_, m,
    fun _ _ n q r _ _ => a _ (L.earlier _ _ q r) n⟩, c, fun _ q _ _ n => ⟨q, a _ q n⟩⟩
  intro x q
  obtain ⟨i, j, rfl, _⟩ := b.of_valid (v x q)
  rw [fst_pair, snd_pair]

end LowLong
end OrdinalRecursion.Splitting
