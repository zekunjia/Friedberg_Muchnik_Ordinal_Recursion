module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LabelsInner
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LabelSpec

namespace OrdinalRecursion.Splitting.Report

@[expose] public section

open Ordinal Order

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β}

theorem inner_exists (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (kt : kappa β < ρ) (c : MCardinal β ρ) (b : ρ ≤ theta β)
    (m : ρ < theta β ∨ LimitOfCardinals β ρ) : Nonempty (Inner h ρ) := by
  let l : Prediction.ScopeData β := ⟨proper_projectum h hc, kt.trans_le b⟩
  obtain ⟨F, p⟩ := Prediction.table_exists h l
  exact ⟨⟨⟨c, (omega0_le_of_isSuccLimit (kappa_limit h)).trans kt.le⟩, kt, b, m, l, F, p⟩⟩

noncomputable def Inner.labels (u : Inner h (theta β)) : Labels h where
  Code := u.Kind true
  Side := u.Side
  key := u.key
  Vote := u.Predicts false
  Harm := u.Predicts true
  code_bounded := u.bounded_kind true
  side_bounded := fun s => u.bounded_side s
  simple_key := u.simple_key
  vote_bounded := u.bounded_predicts false
  harm_bounded := u.bounded_predicts true
  exclusive := u.exclusive
  correct_code := by
    intro j c V v
    obtain ⟨b, cb, cd, _, e, q⟩ := u.hit true false j c (fun _ => V) (fun _ => v)
    exact ⟨b, cb, cd, e, fun a n h k => q a n h k false⟩
  correct_diag := by
    intro s j c V R v r
    let p : Bool → Obj β → Obj β → Prop := fun i => if i then R else V
    have z : ∀ i, StrictGraph Mem (p i) := by
      rintro (_|_)
      · exact v
      · exact r
    obtain ⟨b, cb, cd, d, e, q⟩ := u.hit false s j c p z
    exact ⟨b, cb, ⟨cd, d⟩, e, fun a n h k => ⟨q a n h k false, q a n h k true⟩⟩

theorem labels (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (kt : kappa β < theta β) (lt : LimitOfCardinals β (theta β)) : Nonempty (Labels h) := by
  obtain ⟨u⟩ := inner_exists h hc kt (theta_card h ((theta_le h (names h)).trans_lt (proper_projectum h hc)))
    le_rfl (.inr lt)
  exact ⟨u.labels⟩

end
end OrdinalRecursion.Splitting.Report
