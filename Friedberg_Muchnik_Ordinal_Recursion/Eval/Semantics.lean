module

public import Friedberg_Muchnik_Ordinal_Recursion.Eval.Certificates

@[expose] public section

namespace OrdinalRecursion.Eval

universe u
open Ordinal Order

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {w : Input β}
  {a b s t W D W' D' r : Obj β}

def Extends (U V : Obj β) : Prop := ∀ x, Mem x U → Mem x V

theorem Extends.trans (f : Extends W D) (g : Extends D W') : Extends W W' :=
  fun x t => g x (f x t)

theorem Extends.self (x : Obj β) : Extends x x := fun _ => id

noncomputable def add (x y : Obj β) : Obj β :=
  ⟨insert x.val y.val, (S_rudClosed _).insert x.property y.property⟩

theorem mem_add {x y z : Obj β} : Mem z (add x y) ↔ z = x ∨ Mem z y := by
  change z.val ∈ insert x.val y.val ↔ _
  rw [ZFSet.mem_insert_iff, Subtype.val_inj]
  rfl

theorem extends_add (x y : Obj β) : Extends y (add x y) :=
  fun _ hy => mem_add.2 (.inr hy)

theorem Rule.weaken (u : Rule h w W D r) (m : Extends W W') (n : Extends D D') :
    Rule h w W' D' r := by
  rcases u with x | ⟨y, hy, eq⟩ | ⟨j, k, hk, l, hl, v, hv, z, hz, p, q, eq⟩
  · exact .inl x
  · exact .inr (.inl ⟨y, m _ hy, eq⟩)
  · exact .inr (.inr ⟨j, k, m _ hk, l, m _ hl, v, m _ hv, z, m _ hz, n _ p, n _ q, eq⟩)

theorem Check.add_row (u : Check h w W D) (v : Rule h w W D (pair a s)) :
    Evaluates h w a s := by
  refine ⟨W, add (pair a s) D, ?_, mem_add.2 (.inl rfl)⟩
  intro r hr
  apply Rule.weaken (W := W) (D := D) _ (.self _) (extends_add _ _)
  rcases mem_add.1 hr with rfl | hr
  · exact v
  · exact u _ hr

theorem Check.merge (u : Check h w W D) (v : Check h w W' D') :
    Check h w ((ops h).union W W') ((ops h).union D D') := by
  intro z hz
  rcases ((ops h).union_spec _ _ _).1 hz with hd | hd
  · exact (u z hd).weaken (fun _ e => ((ops h).union_spec _ _ _).2 (.inl e))
      (fun _ e => ((ops h).union_spec _ _ _).2 (.inl e))
  · exact (v z hd).weaken (fun _ e => ((ops h).union_spec _ _ _).2 (.inr e))
      (fun _ e => ((ops h).union_spec _ _ _).2 (.inr e))

theorem Evaluates.node_intro (j : Fin 7) (p : Evaluates h w a s) (q : Evaluates h w b t) :
    Evaluates h w (node h j a b) (op j s t) := by
  obtain ⟨U, X, hx, px⟩ := p
  obtain ⟨V, Y, hy, py⟩ := q
  let R := (ops h).union U V
  let W := add a (add b (add s (add t R)))
  have m : Extends R W := (((extends_add t R).trans (extends_add _ _)).trans
    (extends_add _ _)).trans (extends_add _ _)
  have l : Check h w W ((ops h).union X Y) :=
    fun z e => ((hx.merge hy) z e).weaken m (.self _)
  refine l.add_row (.inr (.inr ⟨j, a, ?_, b, ?_, s, ?_, t, ?_,
    ((ops h).union_spec _ _ _).2 (.inl px), ((ops h).union_spec _ _ _).2 (.inr py), rfl⟩))
  all_goals simp only [W, mem_add, true_or, or_true]

variable (h w)

theorem evaluates_var (i : Fin 5) (y : Obj β) :
    Evaluates h w (var h i) y ↔ w i = y := by
  constructor
  · rintro ⟨U, X, check, e⟩
    rcases check _ e with ⟨j, a⟩ | ⟨_, _, a⟩ | ⟨j, _, _, _, _, _, _, _, _, _, _, a⟩
    · have eq := pair_eq.1 a
      have ij := (tag_eq h).1 (pair_eq.1 eq.1).1
      have : i = j := Fin.ext ij
      subst j
      exact eq.2.symm
    · have := (tag_eq h).1 (pair_eq.1 (pair_eq.1 a).1).1
      omega
    · have := (tag_eq h).1 (pair_eq.1 (pair_eq.1 a).1).1
      omega
  · rintro rfl
    have e : Check h w (ops h).empty (ops h).empty :=
      fun _ g => ((ops h).empty_spec _ g).elim
    exact e.add_row (.inl ⟨i, rfl⟩)

theorem evaluates_literal (x y : Obj β) :
    Evaluates h w (literal h x) y ↔ x = y := by
  constructor
  · rintro ⟨U, X, check, e⟩
    rcases check _ e with ⟨j, a⟩ | ⟨_, _, a⟩ | ⟨j, _, _, _, _, _, _, _, _, _, _, a⟩
    · have := (tag_eq h).1 (pair_eq.1 (pair_eq.1 a).1).1
      omega
    · exact (pair_eq.1 (pair_eq.1 a).1).2.trans (pair_eq.1 a).2.symm
    · have := (tag_eq h).1 (pair_eq.1 (pair_eq.1 a).1).1
      omega
  · rintro rfl
    have e : Check h w ((ops h).singleton x) (ops h).empty :=
      fun _ g => ((ops h).empty_spec _ g).elim
    exact e.add_row (.inr (.inl ⟨x, ((ops h).singleton_spec _ _).2 rfl, rfl⟩))

theorem evaluates_node (j : Fin 7) (x y z : Obj β) :
    Evaluates h w (node h j x y) z ↔
      ∃ s t, Evaluates h w x s ∧ Evaluates h w y t ∧ op j s t = z := by
  constructor
  · rintro ⟨U, X, check, e⟩
    rcases check _ e with ⟨i, a⟩ | ⟨_, _, a⟩ | ⟨i, k, _, l, _, s, _, t, _, g, f, a⟩
    · have := (tag_eq h).1 (pair_eq.1 (pair_eq.1 a).1).1
      omega
    · have := (tag_eq h).1 (pair_eq.1 (pair_eq.1 a).1).1
      omega
    · have eq := pair_eq.1 (pair_eq.1 a).1
      have ij := (tag_eq h).1 eq.1
      have ji : j = i := Fin.ext (Nat.add_left_cancel ij)
      obtain ⟨rfl, rfl⟩ := pair_eq.1 eq.2
      subst i
      exact ⟨s, t, ⟨U, X, check, g⟩, ⟨U, X, check, f⟩, (pair_eq.1 a).2.symm⟩
  · rintro ⟨s, t, p, q, rfl⟩
    exact Evaluates.node_intro j p q

end OrdinalRecursion.Eval
