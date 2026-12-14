module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Choice
public import Friedberg_Muchnik_Ordinal_Recursion.Names.Total

@[expose] public section

namespace OrdinalRecursion.Names

open Order Ordinal ZFSet Pairing

universe u
variable {β : Ordinal.{u}} {R : Obj β → Obj β → Prop} {a t s z : Obj β}

def Active (R : Obj β → Obj β → Prop) (a : Obj β) : Prop := ∃ x, R a x

structure Extras (R : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem R
  inactive : Native1 Mem (fun a => ¬ Active R a)
  domain : ∀ a x, R a x → Cut (projectum β) a
  outside : ∀ a x, R a x → ¬ Cut (projectum β) x
  single : ∀ a x y, R a x → R a y → x = y
  inverse : ∀ x, ¬ Cut (projectum β) x → ∃! a, R a x

theorem extras (h : IsSuccLimit β) (hc : sigmaOneCof β ≤ projectum β) :
    ∃ R : Obj β → Obj β → Prop, Extras R := by
  obtain ⟨G, g, l, tot⟩ := total h hc
  have rev : Native2 Mem (fun x a => G a x) := g.apply (.coord 1) (.coord 0)
  obtain ⟨I, n, sub, u, dom⟩ := rev.uniformize h
  let R := fun a x => I x a ∧ ¬ Cut (projectum β) x
  have b := projectum_le h
  have t := @Term.coord (Obj β) 2
  have rn : Native2 Mem R :=
    (n.apply (t 1) (t 0)).conj (.matrix (Bounded.cut h b (t 1)).neg)
  refine ⟨R, rn, ?_, fun a x r => l.domain _ _ (sub x a r.1),
    fun _ _ r => r.2, fun i x y r s => l.single i x y (sub _ _ r.1) (sub _ _ s.1), ?_⟩
  · let : Nonempty (Obj β) := ⟨(ops h).empty⟩
    have a := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    have bit := (Bounded.eq (R := Mem) a.lift.lift .last).neg.disj (Bounded.cut h b x.lift)
    have miss := ((g.apply a.lift.lift x.lift).conj
      ((n.apply x.lift .last).conj (.matrix bit))).ex.ex
    refine ((SigmaOne.matrix (Bounded.cut h b a).neg).disj miss).congr ?_
    intro w
    constructor
    · rintro (no | ⟨y, i, gy, iy, o⟩) ⟨z, iz, nz⟩
      · exact no (l.domain _ _ (sub _ _ iz))
      · have yz := l.single _ _ _ gy (sub _ _ iz)
        subst z
        exact (o.resolve_right nz) (u _ _ _ iz iy)
    · intro no
      by_cases ha : Cut (projectum β) (w 0)
      · obtain ⟨y, gy, _⟩ := tot _ ha
        obtain ⟨i, iy⟩ := dom y (l.onto y)
        refine .inr ⟨y, i, gy, iy, or_iff_not_imp_left.2 ?_⟩
        intro ne
        have ai : w 0 = i := not_not.1 ne
        exact Classical.byContradiction fun ny => no ⟨y, ai.symm ▸ iy, ny⟩
      · exact .inl ha
  · intro x hx
    obtain ⟨a, ha⟩ := dom x (l.onto x)
    exact ⟨a, ⟨ha, hx⟩, fun _ r => u _ _ _ r.1 ha⟩

theorem Extras.active (r : Extras R) : Native1 Mem (Active R) :=
  (r.native.apply (Term.coord (0 : Fin 1)).lift .last).ex

def Move (R : Obj β → Obj β → Prop) (a t s : Obj β) : Prop :=
  (Active R a ∧ Cut ω t ∧ SuccessorGraph t s) ∨
    ((¬ Active R a ∨ ¬ Cut ω t) ∧ t = s)

theorem Extras.move_native (h : IsSuccLimit β) (r : Extras R) :
    Native3 Mem (Move R) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have u := @Term.coord (Obj β) 3
  have b := Bounded.cut h (omega0_le_of_isSuccLimit h) (u 1)
  exact ((r.active.apply (u 0)).conj (.matrix (b.conj (.successor (u 1) (u 2))))).disj
    (((r.inactive.apply (u 0)).disj (.matrix b.neg)).conj (.matrix (.eq (u 1) (u 2))))

theorem Move.single (v : Move R a t s) (w : Move R a t z) : s = z := by
  rcases v with ⟨y, sm, su⟩ | ⟨no, rfl⟩ <;> rcases w with ⟨q, le, ss⟩ | ⟨bad, rfl⟩
  · exact Subtype.ext (((successor_iff _ _).1 su).symm.trans ((successor_iff _ _).1 ss))
  · exact ((bad.resolve_left (not_not.2 y)) sm).elim
  · exact ((no.resolve_left (not_not.2 q)) le).elim
  · rfl

theorem succ_small (h : IsSuccLimit β) (ht : Cut ω t) (g : SuccessorGraph t s) :
    Cut ω s := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (omega0_le_of_isSuccLimit h) t).1 ht
  have eq := (successor_iff _ _).1 g
  change insert i.toZFSet i.toZFSet = s.val at eq
  rw [← toZFSet_add_one, ← succ_eq_add_one] at eq
  exact mem_toZFSet_iff.2 ⟨_, isSuccLimit_omega0.succ_lt hi, eq⟩

theorem Move.injective (h : IsSuccLimit β) (v : Move R a t s) (w : Move R a z s) :
    t = z := by
  rcases v with ⟨y, sm, su⟩ | ⟨no, rfl⟩ <;> rcases w with ⟨q, le, ss⟩ | ⟨bad, rfl⟩
  · have eq := ((successor_iff _ _).1 su).trans ((successor_iff _ _).1 ss).symm
    obtain ⟨i, hi, ei⟩ := mem_toZFSet_iff.1 sm
    obtain ⟨j, hj, ej⟩ := mem_toZFSet_iff.1 le
    rw [← ei, ← ej, ← toZFSet_add_one, ← toZFSet_add_one] at eq
    have ij := (succ_injective (toZFSet_injective eq : succ i = succ j))
    exact Subtype.ext (ei.symm.trans ((congrArg Ordinal.toZFSet ij).trans ej))
  · exact ((bad.resolve_left (not_not.2 y)) (succ_small h sm su)).elim
  · exact ((no.resolve_left (not_not.2 q)) (succ_small h le ss)).elim
  · rfl

theorem Move.avoids (h : IsSuccLimit β) (v : Move R a t (ops h).empty) :
    ¬ Active R a := by
  rintro y
  rcases v with ⟨_, _, g⟩ | ⟨no, eq⟩
  · exact (ops h).empty_spec _ g.1
  · subst t
    apply no.resolve_left (not_not.2 y)
    change (∅ : ZFSet.{u}) ∈ (ω : Ordinal.{u}).toZFSet
    rw [← toZFSet_zero]
    exact toZFSet_mem_toZFSet_iff.2 omega0_pos

theorem move_total (h : IsSuccLimit β) (R : Obj β → Obj β → Prop) (a : Obj β)
    (ht : Cut (projectum β) t) : ∃ s, Cut (projectum β) s ∧ Move R a t s := by
  by_cases b : Active R a ∧ Cut ω t
  · obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) t).1 ht
    have si := (projectum_limit h).succ_lt hi
    refine ⟨point h (si.trans_le (projectum_le h)), (cut_point h _).2 si,
      .inl ⟨b.1, b.2, (successor_iff _ _).2 ?_⟩⟩
    change insert i.toZFSet i.toZFSet = (succ i).toZFSet
    rw [succ_eq_add_one, toZFSet_add_one]
  · exact ⟨t, ht, .inr ⟨not_and_or.mp b, rfl⟩⟩

theorem move_onto (h : IsSuccLimit β) (R : Obj β → Obj β → Prop) (a : Obj β)
    (hs : Cut (projectum β) s) :
    (s = (ops h).empty ∧ Active R a) ∨
      ∃ t, Cut (projectum β) t ∧ Move R a t s := by
  by_cases b : Active R a ∧ Cut ω s
  · have w := omega0_le_of_isSuccLimit (projectum_limit h)
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (w.trans (projectum_le h)) s).1 b.2
    obtain ⟨k, rfl⟩ := lt_omega0.mp hi
    cases k with
    | zero =>
      refine .inl ⟨Subtype.ext ?_, b.1⟩
      change ((↑(0 : ℕ) : Ordinal.{u})).toZFSet = ∅
      rw [Nat.cast_zero, toZFSet_zero]
    | succ k =>
      have ht := (natCast_lt_omega0 k).trans_le w
      refine .inr ⟨point h (ht.trans_le (projectum_le h)), (cut_point h _).2 ht,
        .inl ⟨b.1, (cut_point h _).2 (natCast_lt_omega0 k), (successor_iff _ _).2 ?_⟩⟩
      change insert (k : Ordinal.{u}).toZFSet (k : Ordinal.{u}).toZFSet =
        (↑(k + 1) : Ordinal.{u}).toZFSet
      rw [Nat.cast_succ, toZFSet_add_one]
  · exact .inr ⟨s, hs, .inr ⟨not_and_or.mp b, rfl⟩⟩

end OrdinalRecursion.Names
