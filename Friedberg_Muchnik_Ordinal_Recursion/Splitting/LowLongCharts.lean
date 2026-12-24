module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowEdgeExact
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongOrders
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SuccessorLabels

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace LowLong

open High Eval Schedule

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}

theorem charts (l : sigmaOneCof β < projectum β) (d : Display h) :
    ∃ d : Chart h l, Complete d.L ∧ ∀ r, d.L.Valid r → d.L.Code r → Mem r d.L.extra →
      ∀ n, d.Active (d.D.bound l n) r := by
  have card := theta_card h ((theta_le h (names h)).trans_lt (Matched.proper h l))
  have w := omega0_le_of_isSuccLimit (kappa_limit h)
  rcases successor_or_limit h card (w.trans_lt d.long) le_rfl with ⟨μ, u⟩ | t
  · have k := u.greatest _ d.long w (kappa_card h ((kappa_spec h).1.trans_lt (Matched.proper h l)))
    obtain ⟨b⟩ := Report.Blocks.exists_blocks h u k
    rcases k.eq_or_lt with rfl|s
    · exact block_chart l d b (Report.LowEdge.rules b l) (fun _ => id)
        (Report.LowEdge.complete b l)
    let a : Prediction.ScopeData β := ⟨Matched.proper h l, d.long⟩
    obtain ⟨F, t⟩ := Prediction.table_exists h a
    let p : Report.Inner h μ := ⟨b.inner, s, u.smaller.le, .inl u.smaller, a, F, t⟩
    exact block_chart l d b (ordinary (b.ordered p) l) (fun _ => id)
      (ordinary_complete _ _)
  · exact limit_chart l d t

end LowLong
end OrdinalRecursion.Splitting
