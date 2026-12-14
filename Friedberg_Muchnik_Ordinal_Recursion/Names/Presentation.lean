module

public import Friedberg_Muchnik_Ordinal_Recursion.Names.Shift

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal ZFSet Pairing

universe u
variable {β : Ordinal.{u}} {R : Obj β → Obj β → Prop}

namespace Names

def Assign (h : IsSuccLimit β) (R : Obj β → Obj β → Prop) (k x : Obj β) : Prop :=
  Cut (projectum β) k ∧ ∃ a s, Decode k a s ∧
    ((s = (ops h).empty ∧ R a x) ∨
      (Cut (projectum β) x ∧ ∃ t, Decode x a t ∧ Move R a t s))

theorem Extras.assign_native (h : IsSuccLimit β) (r : Extras R) :
    Native2 Mem (Assign h R) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have k := @Term.coord (Obj β) 2 0
  have x := @Term.coord (Obj β) 2 1
  have a := Term.last (v := coords (α := Obj β) 2)
  have s := Term.last (v := Bind (coords (α := Obj β) 2))
  have read := (native_decode h).apply k.lift.lift a.lift s
  have base := (SigmaOne.matrix (Bounded.eq (R := Mem) s (.param (ops h).empty))).conj
    (r.native.apply a.lift x.lift.lift)
  have pos := ((native_decode h).apply x.lift.lift.lift a.lift.lift .last).conj
    ((r.move_native h).apply a.lift.lift .last s.lift)
  have step := (SigmaOne.matrix (Bounded.cut h (projectum_le h) x.lift.lift)).conj pos.ex
  exact (SigmaOne.matrix (Bounded.cut h (projectum_le h) k)).conj
    (read.conj (base.disj step)).ex.ex

theorem Extras.assign_single (h : IsSuccLimit β) (r : Extras R) :
    ∀ k x y, Assign h R k x → Assign h R k y → x = y := by
  rintro k x y ⟨_, a, s, d, px⟩ ⟨_, b, z, g, py⟩
  obtain ⟨rfl, rfl⟩ := split_unique d g
  rcases px with ⟨e, rx⟩ | ⟨_, t, dx, mx⟩ <;> rcases py with ⟨q, ry⟩ | ⟨_, u, dy, my⟩
  · exact r.single a x y rx ry
  · subst s
    exact (my.avoids h ⟨x, rx⟩).elim
  · subst s
    exact (mx.avoids h ⟨y, ry⟩).elim
  · obtain rfl := mx.injective h my
    exact join_unique dx dy

theorem Extras.assign_injective (h : IsSuccLimit β) (r : Extras R) :
    ∀ k m x, Assign h R k x → Assign h R m x → k = m := by
  rintro k m x ⟨_, a, s, d, px⟩ ⟨_, b, z, g, py⟩
  rcases px with ⟨e, rx⟩ | ⟨hx, t, dx, mx⟩ <;> rcases py with ⟨q, ry⟩ | ⟨hy, u, dy, my⟩
  · obtain rfl := (r.inverse x (r.outside _ _ rx)).unique rx ry
    subst s z
    exact join_unique d g
  · exact (r.outside _ _ rx hy).elim
  · exact (r.outside _ _ ry hx).elim
  · obtain ⟨rfl, rfl⟩ := split_unique dx dy
    obtain rfl := mx.single my
    exact join_unique d g

theorem Extras.assign_total (h : IsSuccLimit β) (r : Extras R) :
    TotalOn (projectum β) (Assign h R) := by
  intro k hk
  obtain ⟨a, s, ha, hs, d⟩ := split h hk
  suffices ∃ x, Assign h R k x by
    obtain ⟨x, h₁⟩ := this
    exact ⟨x, h₁, fun _ h₂ => r.assign_single h _ _ _ h₂ h₁⟩
  rcases move_onto h R a hs with ⟨q, x, rx⟩ | ⟨t, ht, v⟩
  · exact ⟨x, hk, a, s, d, .inl ⟨q, rx⟩⟩
  · obtain ⟨x, hx, b⟩ := join h ha ht
    exact ⟨x, hk, a, s, d, .inr ⟨hx, t, b, v⟩⟩

theorem Extras.assign_inverse (h : IsSuccLimit β) (r : Extras R) :
    ∀ x, ∃! k, Assign h R k x := by
  intro x
  suffices ∃ k, Assign h R k x by
    obtain ⟨k, h₁⟩ := this
    exact ⟨k, h₁, fun _ h₂ => r.assign_injective h _ _ _ h₂ h₁⟩
  by_cases hx : Cut (projectum β) x
  · obtain ⟨a, t, ha, ht, d⟩ := split h hx
    obtain ⟨s, hs, v⟩ := move_total h R a ht
    obtain ⟨k, hk, g⟩ := join h ha hs
    exact ⟨k, hk, a, s, g, .inr ⟨hx, t, d, v⟩⟩
  · obtain ⟨a, rx, _⟩ := r.inverse x hx
    have he : Cut (projectum β) (ops h).empty := by
      change (∅ : ZFSet.{u}) ∈ (projectum β).toZFSet
      rw [← toZFSet_zero]
      exact toZFSet_mem_toZFSet_iff.2 (projectum_limit h).pos
    obtain ⟨k, hk, g⟩ := join h (r.domain _ _ rx) he
    exact ⟨k, hk, a, _, g, .inl ⟨rfl, rx⟩⟩

end Names

structure Presentation (E : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem E
  list : ListsLevel (projectum β) E
  total : TotalOn (projectum β) E
  inverse : ∀ x, ∃! k, E k x

theorem presentation (h : IsSuccLimit β) (hc : sigmaOneCof β ≤ projectum β) :
    ∃ E : Obj β → Obj β → Prop, Presentation E := by
  obtain ⟨R, r⟩ := Names.extras h hc
  exact ⟨_, r.assign_native h, ⟨fun _ _ g => g.1, r.assign_single h,
    fun x => (r.assign_inverse h x).exists⟩, r.assign_total h, r.assign_inverse h⟩

namespace Presentation

variable {E : Obj β → Obj β → Prop}

theorem inverse_native (e : Presentation E) : Native2 Mem (fun x k => E k x) :=
  e.native.apply (.coord 1) (.coord 0)

theorem inverse_complement (e : Presentation E) : Native2 Mem (fun x k => ¬ E k x) := by
  have t := @Term.coord (Obj β) 2
  refine ((e.native.apply .last (t 0).lift).conj
    (.matrix (.neg (.eq .last (t 1).lift)))).ex.congr ?_
  intro w
  constructor
  · rintro ⟨k, ek, ne⟩ g
    exact ne ((e.inverse _).unique ek g)
  · intro no
    obtain ⟨k, ek, _⟩ := e.inverse (w 0)
    exact ⟨k, ek, fun (eq : k = w 1) => no (eq ▸ ek)⟩

theorem complement (e : Presentation E) : Native2 Mem (fun k x => ¬ E k x) :=
  e.inverse_complement.apply (.coord 1) (.coord 0)

end Presentation
end OrdinalRecursion
