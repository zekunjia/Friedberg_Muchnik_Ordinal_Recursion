module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Archive
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Columns
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Big
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Dynamics
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Window

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
    {t : Labels h l ρ} {d : Displays h}

structure Layout (R : Run t d) (G : StrictCofinalityIndex β → Obj β) : Prop where
  bound : ∀ n, (R.step n).bound = d.span l n
  time : ∀ n, (R.step n).time = obj h n
  prev : ∀ n, (R.step n).prev = Long.prev h (obj h n)
  src : ∀ n, (R.step n).src = source h l (obj h n)
  dst : ∀ n, (R.step n).dst = target h l (obj h n)
  level : ∀ n, (R.step n).level = (prior h l (G n) (Long.prev h (obj h n))).index
  display : ∀ n, (R.step n).display = d.table n
  cut : ∀ n, (R.step n).cut = d.cut n
  opens : ∀ n, (R.step n).opens = Long.opens h l (obj h n) (G n) (d.span l n)
  oldBits : ∀ n, (R.step n).oldBits = Long.oldBits h l (obj h n) (G n) (d.span l n)
  archive : ∀ n, (R.step n).archive = Long.archive h l (obj h n) (G n) (d.span l n)
  rest : ∀ n, (R.step n).rest = Long.rest h l (obj h n) (G n) (d.span l n)
  columns : ∀ n, (R.step n).columns = Long.columns h l (obj h n) (G n) (R.column n)
  big : ∀ n, t.BigTable d R.live R.scale R.z (d.table n) (d.span l n) (R.step n).big
  history : ∀ n m, m < n → prior h l (G n) (obj h m) =
    profile t (d.span l n) (R.step m) (obj h (R.index m))

end
end OrdinalRecursion.Long.Run
