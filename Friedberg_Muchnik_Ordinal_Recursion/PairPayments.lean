module

public import Friedberg_Muchnik_Ordinal_Recursion.PairExecutionPaid

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}
  {E A : Obj β → Obj β → Prop} {T : Ordinal.{u} → Ordinal.{u}}
  {L : Single.LiveMap β} {O : Batch.Omissions β} {P : Single.Instruction β}
  {z : Obj β} {M : Single.Step β} {J : Batch.Responses β}
  {raw : Tick β → Obj β} {mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop}
  {i : Bool} {m n : Tick β} {x y W : Obj β} {c : Offer β ρ} {e : Event β ρ}

theorem Execution.payments (p : Execution R E T L O P z A M J mat raw)
    (scale : RegularScale β T) (u : R.Metadata) (f : R.Dynamics) (b : R.Connections) :
    R.Payments (fun i => A (Short.bit h i)) where
  native i := p.solution.native (Short.bit h i)
  accounts := p.accounts
  inside := p.inside
  one := p.one
  display := p.display u b
  index_mono := p.index_mono
  live := p.live.symm ▸ p.solution.env.live
  scale := p.scale.symm ▸ scale
  event_ledger := p.event_ledger u f
  in_region e _ x := p.in_region e x
  restraint _ cc _ ac side le small _ := p.restraint scale u b cc ac side le small
  default_request _ := p.default_request u f b scale
  archive_request _ v _ := p.archive u b v
  primary_request _ := p.primary u f b
  hit_request _ := p.hit u f b

end

end OrdinalRecursion.Long.Run
