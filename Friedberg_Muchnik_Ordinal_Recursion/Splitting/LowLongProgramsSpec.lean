module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongChoices
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongRegion

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y z u w a : Γ → Obj β}

namespace Chart
variable (d : Chart h l)

noncomputable def area (f b : Obj β) := d.region (votes f) b b (now f)
noncomputable def launch (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (f : Obj β) :=
  pair (boxBound h l 3 (size f)) f

structure Programs (rq rs : ObjRel5 β) : Prop where
  ok : Batch.Programs h rq rs (fun _ _ _ => False)
  basic : ∀ f r b, Cut (Batch.width β) (size f) → (∀ i, Mem (boolObj h i) (size f)) →
    d.Action f r b →
    ∃ j, Mem j (boxBound h l 3 (size f)) ∧ rq (launch h l f) j r
      (d.side b (now f)) (d.area f b)
  all : ∀ f r b q Y, Cut (Batch.width β) (size f) → (∀ i, Mem (boolObj h i) (size f)) →
    d.Action f r b → Mem q (size f) → d.D.Read l (shown f) q Y →
    ∃ j, Mem j (boxBound h l 3 (size f)) ∧ rq (launch h l f) j r
      (d.side b (now f)) (meet (d.area f b) (fst Y))
  bound : ∀ f r j i W, rq (launch h l f) j r i W → ∃ b, d.Action f r b ∧
    i = d.side b (now f) ∧ ∀ y, Mem y W → Mem y (d.area f b)
  save : ∀ f r i q Y, Cut (Batch.width β) (size f) → (∀ i, Mem (boolObj h i) (size f)) →
    d.Protect f r (boolObj h i) q → Mem q (size f) → d.D.Read l (shown f) q Y →
    ∃ j, Mem j (boxBound h l 3 (size f)) ∧ rs (launch h l f) j r (boolObj h i) (fst Y)

end Chart

end OrdinalRecursion.Splitting.LowLong
