module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongDisplay
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongRules

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal ZFSet High Eval Schedule LowPriority

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}
  {S T a b : Obj β} {n m : StrictCofinalityIndex β}

structure Chart (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) where
  D : Display h
  L : Rules h l
  left : Obj β → Obj β
  right : Obj β → Obj β
  read : Obj β → Obj β → Obj β
  sx : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β}, Simple v x →
    Simple v (fun w => left (x w))
  sy : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β}, Simple v x →
    Simple v (fun w => right (x w))
  sr : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}, Simple v x → Simple v y →
    Simple v (fun w => read (x w) (y w))
  recover : ∀ b, L.Valid b → read (left b) (right b) = b
  below : ∀ b, L.Valid b → Cut (theta β) (left b) ∧ Cut (theta β) (right b)
  prev : ∀ a b n, L.Valid b → Mem a (L.pred b) →
    Mem (left b) (D.bound l n) → Mem (right b) (D.bound l n) →
    Mem (left a) (D.bound l n) ∧ Mem (right a) (D.bound l n)

namespace Chart
variable (d : Chart h l)

def Active (S b : Obj β) := d.L.Valid b ∧ Mem (d.left b) S ∧ Mem (d.right b) S

theorem active_test (s : Simple v x) (b : Simple v y) :
    Bounded Mem v (fun w => d.Active (x w) (y w)) :=
  (d.L.valid_bounded b).conj (((d.sx b).mem s).conj ((d.sy b).mem s))

theorem active_before (p : d.Active (d.D.bound l n) b) (r : Mem a (d.L.pred b)) :
    d.Active (d.D.bound l n) a :=
  ⟨d.L.earlier a b p.1 r,d.prev a b n p.1 r p.2.1 p.2.2⟩

theorem active_mono (p : d.Active (d.D.bound l n) b) (r : n ≤ m) :
    d.Active (d.D.bound l m) b :=
  ⟨p.1,d.D.mono_bound l r p.2.1,d.D.mono_bound l r p.2.2⟩

theorem eventually_active (p : d.L.Valid b) :
    ∃ n : StrictCofinalityIndex β, ∀ m ≥ n, d.Active (d.D.bound l m) b := by
  obtain ⟨i,t⟩ := d.D.exposure l (d.below b p).1
  obtain ⟨j,u⟩ := d.D.exposure l (d.below b p).2
  exact ⟨max i j,fun m e => ⟨p,t m ((le_max_left _ _).trans e),u m ((le_max_right _ _).trans e)⟩⟩

noncomputable def number (b : Obj β) := packOrd h l (d.left b) (d.right b)

theorem simple_number (s : Simple v x) : Simple v (fun w => d.number (x w)) :=
  simple_packOrd h l (d.sx s) (d.sy s)

theorem numbered (p : d.L.Valid b) : Cut (projectum β) (d.number b) :=
  let q := toZFSet_subset_toZFSet_iff.mpr (theta_le h (names h))
  packOrd_small h l (q (d.below b p).1) (q (d.below b p).2)

theorem unique (p : d.L.Valid a) (q : d.L.Valid b) (e : d.number a = d.number b) : a = b := by
  have u := toZFSet_subset_toZFSet_iff.mpr (theta_le h (names h))
  obtain ⟨x,y⟩ := packOrd_inj (u (d.below a p).1) (u (d.below a p).2)
    (u (d.below b q).1) (u (d.below b q).2) e
  exact (d.recover a p).symm.trans ((congrArg₂ d.read x y).trans (d.recover b q))

end Chart

end OrdinalRecursion.Splitting.LowLong
