module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalSearch
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.OmegaRun
public import Mathlib.Computability.RecursiveIn

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing NativeRun

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {Y : Obj β → Prop} {I : SupportFamily β}
  {f g : ℕ →. ℕ} {F G : Four β}

def seq (f g : ℕ →. ℕ) (a n : ℕ) : Part ℕ :=
  n.rec (f a) fun i r => r >>= fun y => g (Nat.pair a (Nat.pair i y))

def Step (G : Four β) (a S i U V : Obj β) :=
  ∃ y z j p, RowAt S i y ∧ Cut ω y ∧ SuccessorGraph i j ∧ RowAt S j z ∧ Cut ω z ∧
    Decode p i y ∧ RunPair G a p z U V

include h in
theorem step_native (g : Native4 Mem G) : Native5 Mem (Step G) := by
  let v := coords (α := Obj β) 5
  have c (i : Fin 5) := (@Term.coord (Obj β) 5 i).lift.lift.lift.lift
  have y := (Term.last (v := v)).lift.lift.lift
  have z := (Term.last (v := Bind v)).lift.lift
  have j := (Term.last (v := Bind (Bind v))).lift
  have p := Term.last (v := Bind (Bind (Bind v)))
  have a := ((native_decode h).apply p (c 2) y).conj
    ((native_runPair h g).apply (c 0) p z (c 3) (c 4))
  have b := (SigmaOne.matrix (Bounded.rowAt (c 1) j z)).conj
    ((SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) z)).conj a)
  exact ((SigmaOne.matrix (Bounded.rowAt (c 1) (c 2) y)).conj
    ((SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) y)).conj
      ((SigmaOne.matrix (Bounded.successor (c 2) j)).conj b))).ex.ex.ex.ex

def Chain (F G : Four β) (x y U V : Obj β) :=
  ∃ a n d S z, Decode x a n ∧ SuccessorGraph n d ∧ Shape d S ∧
    RowAt S n y ∧ RowAt S (tag h 0) z ∧ Cut ω z ∧ F a z U V ∧ Cut (sigmaOneCof β) n ∧
    ∀ i, Mem i n → Step G a S i U V

theorem chain_native (f : Native4 Mem F) (g : Native4 Mem G) : Native4 Mem (Chain h F G) := by
  let v := coords (α := Obj β) 4
  have c (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift.lift.lift.lift.lift
  have a := (Term.last (v := v)).lift.lift.lift.lift
  have n := (Term.last (v := Bind v)).lift.lift.lift
  have d := (Term.last (v := Bind (Bind v))).lift.lift
  have S := (Term.last (v := Bind (Bind (Bind v)))).lift
  have z := Term.last (v := Bind (Bind (Bind (Bind v))))
  have s := ((step_native h g).apply a.lift S.lift .last (c 2).lift (c 3).lift)
    |>.forall_below_sigmaOneCof h n
  have e := (SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) z)).conj
    ((f.apply a z (c 2) (c 3)).conj s)
  have t := (SigmaOne.matrix (Bounded.rowAt S n (c 1))).conj
    ((SigmaOne.matrix (Bounded.rowAt S (.param (tag h 0)) z)).conj e)
  exact (((native_decode h).apply (c 0) a n).conj
    ((SigmaOne.matrix (Bounded.successor n d)).conj
      ((shape_native d S).conj t))).ex.ex.ex.ex.ex

theorem chain_sound (f₀ : ∀ i o U V, H Mem Y U V → F (tag h i) (tag h o) U V → o ∈ f i)
    (g₀ : ∀ i o U V, H Mem Y U V → G (tag h i) (tag h o) U V → o ∈ g i)
    {x o : ℕ} {U V} (b : H Mem Y U V) (v : Chain h F G (tag h x) (tag h o) U V) :
    o ∈ seq f g (Nat.unpair x).1 (Nat.unpair x).2 := by
  obtain ⟨a, n, d, S, z, q, _, u, r, row, c, l, _, steps⟩ := v
  obtain ⟨rfl, rfl⟩ := (decode_nat h).mp q
  obtain ⟨k, rfl⟩ := (number_iff h).mp c
  suffices ∀ i ≤ (Nat.unpair x).2, ∀ j, RowAt S (tag h i) (tag h j) →
      j ∈ seq f g (Nat.unpair x).1 i from this _ le_rfl o r
  intro i
  induction i with
  | zero =>
    intro _ j e
    obtain rfl := (tag_eq h).mp (u.unique e row)
    exact f₀ _ _ U V b l
  | succ i ih =>
    intro m j e
    obtain ⟨y, z, t, p, w, cy, s, r, cz, v, k⟩ := steps _ ((tag_mem h _ _).mpr m)
    obtain rfl := (successor_tag h).mp s
    obtain rfl := u.unique e r
    obtain ⟨l, rfl⟩ := (number_iff h).mp cy
    obtain rfl := (pair_nat h).mp v
    exact Part.mem_bind_iff.mpr ⟨l, ih (Nat.le_of_succ_le m) _ w,
      g₀ _ _ U V b ((runPair_iff h).mp k)⟩

theorem seq_prefix {a n o : ℕ} (m : o ∈ seq f g a n) :
    ∀ i ≤ n, ∃ k, k ∈ seq f g a i := by
  induction n generalizing o with
  | zero =>
    intro i r
    obtain rfl := Nat.eq_zero_of_le_zero r
    exact ⟨o, m⟩
  | succ n ih =>
    intro i r
    rcases r.eq_or_lt with rfl | lt
    · exact ⟨o, m⟩
    · obtain ⟨k, b, _⟩ := Part.mem_bind_iff.mp m
      exact ih b i (Nat.le_of_lt_succ lt)

theorem Simulates.prec (u : Simulates h I Y f) (v : Simulates h I Y g) :
    Simulates h I Y (fun x => seq f g (Nat.unpair x).1 (Nat.unpair x).2) := by
  obtain ⟨F, b, s, r⟩ := u
  obtain ⟨G, c, t, e⟩ := v
  refine ⟨Chain h F G, chain_native h b c, fun _ _ _ _ => chain_sound h s t, ?_⟩
  intro x o m
  let a := (Nat.unpair x).1
  let n := (Nat.unpair x).2
  have pair : Decode (tag h x) (tag h a) (tag h n) := (decode_nat h).mpr ⟨rfl, rfl⟩
  let R (i y : Obj β) := ∃ l k, i = tag h l ∧ y = tag h k ∧ k ∈ seq f g a l
  have total (i) (d : Mem i (tag h (n+1))) : ∃ y, R i y := by
    obtain ⟨l, lt, rfl⟩ := (below_tag h).mp d
    obtain ⟨k, b⟩ := seq_prefix m _ (Nat.le_of_lt_succ lt)
    exact ⟨_, l, k, rfl, rfl, b⟩
  obtain ⟨S, shape, p⟩ := OmegaRun.finite_graph h (cut_tag h _) total
  have row (i) (hi : i ≤ n) (j) (m : j ∈ seq f g a i) : RowAt S (tag h i) (tag h j) := by
    obtain ⟨_, f, l, k, q, rfl, z⟩ := p _ ((tag_mem h i _).mpr (Nat.lt_succ_of_le hi))
    obtain rfl := (tag_eq h).mp q
    obtain rfl := Part.mem_unique z m
    exact f
  obtain ⟨k, hk⟩ := seq_prefix m 0 (Nat.zero_le _)
  have steps (i) (hi : i < n) : Eventually I Y (Step G (tag h a) S (tag h i)) := by
    obtain ⟨j, z⟩ := seq_prefix m (i+1) hi
    obtain ⟨l, w, q⟩ := Part.mem_bind_iff.mp z
    exact (e _ _ q).imp fun U V p => ⟨_, _, _, _, row _ hi.le l w, cut_tag h _,
      (successor_tag h).mpr rfl, row _ hi j z, cut_tag h _, (pair_nat h).mpr rfl,
      (runPair_iff h).mpr p⟩
  refine ((r a k hk).conj h (Eventually.all h steps)).imp fun U V d =>
    ⟨_, _, _, _, _, pair, (successor_tag h).mpr rfl, shape, row _ le_rfl o m,
      row _ (Nat.zero_le _) k hk, cut_tag h _, d.1, finite_cut h _, fun i b => ?_⟩
  obtain ⟨l, lt, rfl⟩ := (below_tag h).mp b
  exact d.2 l lt

theorem Simulates.recursiveIn {O : Set (ℕ →. ℕ)}
    (a : ∀ f ∈ O, Simulates h I Y f) (p : Nat.RecursiveIn O f) : Simulates h I Y f := by
  induction p with
  | zero => exact Simulates.zero h
  | succ => exact Simulates.succ h
  | left => exact Simulates.left h
  | right => exact Simulates.right h
  | oracle _ m => exact a _ m
  | comp _ _ g q => exact g.comp h q
  | pair _ _ g q => exact g.pair h q
  | prec _ _ g q => exact g.prec h q
  | rfind _ g => exact g.rfind h

end OrdinalRecursion.Splitting.Numerical
