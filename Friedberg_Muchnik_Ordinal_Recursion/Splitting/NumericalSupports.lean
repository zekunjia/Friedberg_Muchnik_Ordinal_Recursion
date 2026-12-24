module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalOracle
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Tables
public import Mathlib.Data.PFun

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {Y : Obj β → Prop}
  {f g : ℕ →. ℕ} {F G : Four β} {P Q : Question β}

structure SupportFamily (β : Ordinal.{u}) where
  allows : Obj β → Prop
  empty : ∀ h : IsSuccLimit β, allows (ops h).empty
  union : ∀ {S U V}, Join Mem S U V → allows U → allows V → allows S

def unrestricted : SupportFamily β :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ _ => trivial⟩

variable {I : SupportFamily β}

def Eventually (I : SupportFamily β) (Y : Obj β → Prop) (P : Question β) :=
  ∃ U V, I.allows U ∧ I.allows V ∧ H Mem Y U V ∧ ∀ D C, Included U D → Included V C → P D C

theorem Eventually.get (p : Eventually I Y P) : ∃ U V, H Mem Y U V ∧ P U V := by
  obtain ⟨U, V, a₁, b₁, m, r⟩ := p
  exact ⟨U, V, m, r U V (fun _ => id) (fun _ => id)⟩

theorem Eventually.imp (p : Eventually I Y P) (k : ∀ U V, P U V → Q U V) :
    Eventually I Y Q := by
  obtain ⟨U, V, a₁, b₁, m, r⟩ := p
  exact ⟨U, V, a₁, b₁, m, fun D C u v => k _ _ (r D C u v)⟩

include h in
theorem Eventually.pure (k : ∀ U V, P U V) : Eventually I Y P :=
  ⟨(ops h).empty, (ops h).empty, I.empty h, I.empty h, ⟨fun x m => ((ops h).empty_spec x m).elim,
     fun x m => ((ops h).empty_spec x m).elim⟩, fun D C _ _ => k D C⟩

include h in
theorem Eventually.conj (p : Eventually I Y P) (q : Eventually I Y Q) :
    Eventually I Y (fun U V => P U V ∧ Q U V) := by
  obtain ⟨U, V, a₁, b₁, m, r⟩ := p
  obtain ⟨D, C, a₂, b₂, k, g⟩ := q
  have a := (ops h).join U D
  have b := (ops h).join V C
  exact ⟨_, _, I.union a a₁ a₂, I.union b b₁ b₂, (H.join_iff a b).mpr ⟨m, k⟩, fun u v z t =>
    ⟨r u v (fun i w => z i (a.1 i w)) (fun i w => t i (b.1 i w)),
      g u v (fun i w => z i (a.2.1 i w)) (fun i w => t i (b.2.1 i w))⟩⟩

include h in
theorem Eventually.all {n : ℕ} {T : ℕ → Question β}
    (p : ∀ i < n, Eventually I Y (T i)) :
    Eventually I Y (fun U V => ∀ i < n, T i U V) := by
  induction n with
  | zero => exact Eventually.pure h fun _ _ _ b => (Nat.not_lt_zero _ b).elim
  | succ n ih =>
    refine ((ih (fun i b => p i (Nat.lt_succ_of_lt b))).conj h
      (p n (Nat.lt_succ_self n))).imp ?_
    intro U V e i b
    exact (Nat.lt_succ_iff.mp b).eq_or_lt.elim (fun a => a.symm ▸ e.2) (e.1 i)

def Simulates (I : SupportFamily β) (Y : Obj β → Prop) (f : ℕ →. ℕ) : Prop :=
  ∃ F : Four β, Native4 Mem F ∧
    (∀ i o U V, H Mem Y U V → F (tag h i) (tag h o) U V → o ∈ f i) ∧
    ∀ i o, o ∈ f i → Eventually I Y (F (tag h i) (tag h o))

theorem Simulates.base {R : Obj β → Obj β → Prop} (r : Native2 Mem R)
    (p : ∀ i o, o ∈ f i ↔ R (tag h i) (tag h o)) : Simulates h I Y f :=
  ⟨fun x y _ _ => R x y, r.apply (.coord 0) (.coord 1), fun i o _ _ _ => (p i o).mpr,
    fun i o a => Eventually.pure h fun _ _ => (p i o).mp a⟩

theorem successor_tag {n : ℕ} {y : Obj β} :
    SuccessorGraph (tag h n) y ↔ y = tag h (n + 1) := by
  rw [successor_iff, ← Subtype.val_inj]
  change insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet = y.val ↔
    y.val = ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
  rw [Nat.cast_succ, toZFSet_add_one, eq_comm]

theorem Simulates.zero : Simulates h I Y (fun _ => 0) := by
  apply Simulates.base h (R := fun _ y => tag h 0 = y) (.matrix (.eq (.param _) (.coord 1)))
  intro i o
  simp only [tag_eq]
  exact Part.mem_some_iff.trans eq_comm

theorem Simulates.succ : Simulates h I Y Nat.succ := by
  apply Simulates.base h (R := SuccessorGraph) (.matrix (.successor (.coord 0) (.coord 1)))
  intro i o
  rw [successor_tag, tag_eq]
  exact Part.mem_some_iff

theorem Simulates.left : Simulates h I Y (fun i => (Nat.unpair i).1) := by
  apply Simulates.base h (R := fun i y => ∃ z, Decode i y z)
    (((native_decode h).apply (Term.coord 0).lift (Term.coord 1).lift .last).ex)
  intro i o
  simp only [decode_nat, tag_eq, exists_and_left, exists_eq, and_true]
  exact Part.mem_some_iff

theorem Simulates.right : Simulates h I Y (fun i => (Nat.unpair i).2) := by
  apply Simulates.base h (R := fun i y => ∃ z, Decode i z y)
    (((native_decode h).apply (Term.coord 0).lift .last (Term.coord 1).lift).ex)
  intro i o
  simp only [decode_nat, tag_eq, exists_eq_left]
  exact Part.mem_some_iff

theorem Simulates.comp (a : Simulates h I Y f) (b : Simulates h I Y g) :
    Simulates h I Y (fun i => g i >>= f) := by
  obtain ⟨F, u, s, f⟩ := a
  obtain ⟨G, v, t, g⟩ := b
  refine ⟨fun x y U V => ∃ z, Cut ω z ∧ G x z U V ∧ F z y U V, ?_, ?_, ?_⟩
  · have c (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift
    exact ((SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) .last)).conj
      ((v.apply (c 0) .last (c 2) (c 3)).conj (u.apply .last (c 1) (c 2) (c 3)))).ex
  · rintro i o U V m ⟨z, c, a, b⟩
    obtain ⟨k, rfl⟩ := (number_iff h).mp c
    exact Part.mem_bind_iff.mpr ⟨k, t i k U V m a, s k o U V m b⟩
  · intro i o m
    obtain ⟨k, a, b⟩ := Part.mem_bind_iff.mp m
    exact ((g _ _ a).conj h (f _ _ b)).imp fun U V x => ⟨_, cut_tag h _, x⟩

theorem Simulates.pair (a : Simulates h I Y f) (b : Simulates h I Y g) :
    Simulates h I Y (fun i => Nat.pair <$> f i <*> g i) := by
  obtain ⟨F, u, s, a⟩ := a
  obtain ⟨G, v, t, b⟩ := b
  refine ⟨fun x y U V => ∃ w z, Decode y w z ∧ F x w U V ∧ G x z U V, ?_, ?_, ?_⟩
  · have c (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift.lift
    have w := (Term.last (v := coords (α := Obj β) 4)).lift
    exact (((native_decode h).apply (c 1) w .last).conj
      ((u.apply (c 0) w (c 2) (c 3)).conj (v.apply (c 0) .last (c 2) (c 3)))).ex.ex
  · rintro i o U V m ⟨w, z, d, e, r⟩
    obtain ⟨rfl, rfl⟩ := (decode_nat h).mp d
    exact Part.mem_bind_iff.mpr ⟨_, (Part.mem_map_iff _).mpr ⟨_, s _ _ U V m e, rfl⟩,
      (Part.mem_map_iff _).mpr ⟨_, t _ _ U V m r, Nat.pair_unpair _⟩⟩
  · intro i o m
    obtain ⟨_, u, v⟩ := Part.mem_bind_iff.mp m
    obtain ⟨x, e, rfl⟩ := (Part.mem_map_iff _).mp u
    obtain ⟨y, r, rfl⟩ := (Part.mem_map_iff _).mp v
    exact ((a _ _ e).conj h (b _ _ r)).imp fun _ _ q => ⟨_, _, (pair_nat h).mpr rfl, q⟩

end OrdinalRecursion.Splitting.Numerical
