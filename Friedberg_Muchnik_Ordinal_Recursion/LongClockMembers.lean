module

public import Friedberg_Muchnik_Ordinal_Recursion.LongFinalRead

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}

theorem Metadata.tag_mem (u : R.Metadata) (n : Tick β) (j : ℕ) :
    Mem (Eval.tag h j) (R.step n).bound :=
  u.clock n _ (tag_cut h (omega0_le_of_isSuccLimit (kappa_limit h)) j)

theorem Metadata.bit_mem (u : R.Metadata) (n : Tick β) (i : Bool) :
    Mem (Short.bit h i) (R.step n).bound :=
  u.clock n _ (bit_cut h (omega0_le_of_isSuccLimit (kappa_limit h)) i)

end

end OrdinalRecursion.Long.Run
