module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongRun
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongCharts
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongPrograms
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchDisplays

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace LowLong

open High Eval Schedule

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}

theorem display (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (s : kappa β < theta β) :
    Nonempty (Display h) := by
  rcases (projectumCof_le h).eq_or_lt with hd|hd
  · obtain ⟨d⟩ := RegularBatch.regular_displays h l hd s
    exact ⟨d,s,RegularBatch.regular_at_strict d l (.coord 0) (.coord 1) (.coord 2)⟩
  · obtain ⟨d⟩ := Long.displays h ⟨l,hd⟩ s
    exact ⟨d,s,d.at_strict ⟨l,hd⟩ (.coord 0) (.coord 1) (.coord 2)⟩

theorem machine (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (s : kappa β < theta β) : Nonempty (Run h l) := by
  obtain ⟨D⟩ := display h l s
  obtain ⟨d,c,p⟩ := charts l D
  obtain ⟨_,_,g⟩ := d.programs
  exact run_exists d c p g

end LowLong
end OrdinalRecursion.Splitting
