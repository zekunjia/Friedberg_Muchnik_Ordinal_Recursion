module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephHeight.Addition
public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects
public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Variants
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.AlephHeight.Multiples

@[expose] public section

open Order Ordinal ZFSet High Addition

universe u

variable {β α : Ordinal.{u}} {A D p q x y : Obj β}

def Link (A q p : Obj β) : Prop :=
  SuccessorGraph (fst q) (fst p) ∧ Certificate (High.field 1 q) A (High.field 1 p) (snd (snd p))

def Trace (h : IsSuccLimit β) (A D : Obj β) : Prop :=
  ∀ p, Mem p D → ((fst p = zeroObj h ∧ High.field 1 p = zeroObj h) ∨
    ∃ q, Mem q D ∧ Link A q p)

def Product (h : IsSuccLimit β) (A i x : Obj β) : Prop :=
  Cut ω i ∧ ∃ D, Trace h A D ∧ ∃ p, Mem p D ∧ fst p = i ∧ High.field 1 p = x

theorem trace_value (h : IsSuccLimit β) (a : A.val = α.toZFSet) (t : Trace h A D)
    {ν : Ordinal.{u}} (m : Mem p D) (i : (fst p).val = ν.toZFSet) :
    (High.field 1 p).val = (α * ν).toZFSet := by
  induction ν using WellFoundedLT.induction generalizing p with
  | ind ν ih =>
    rcases t p m with ⟨z, v⟩ | ⟨q, mq, j, g⟩
    · have eq : ν = 0 := toZFSet_injective (i.symm.trans (congrArg Subtype.val z))
      rw [eq, mul_zero, v]
      rfl
    · obtain ⟨r, hr, e⟩ := mem_toZFSet_iff.mp (i ▸ j.1 : (fst q).val ∈ ν.toZFSet)
      have s := (successor_iff _ _).mp j
      rw [i, ← e, ← toZFSet_add_one, toZFSet_injective.eq_iff] at s
      have u := ((cert_iff (ih r hr mq e.symm) a).mp g).2
      rw [← s, mul_add_one]
      exact u

theorem trace_start (h : IsSuccLimit β) (A : Obj β) :
    ∃ D, Trace h A D ∧ ∃ p, Mem p D ∧ fst p = zeroObj h ∧ High.field 1 p = zeroObj h := by
  let t := Eval.triple (zeroObj h) (zeroObj h) (zeroObj h)
  have v : fst t = zeroObj h ∧ High.field 1 t = zeroObj h := by
    simp only [t, Eval.triple, High.field, fst_pair, snd_pair, and_self]
  refine ⟨(ops h).singleton t, ?_, t, ((ops h).singleton_spec _ _).mpr rfl, v⟩
  intro p m
  obtain rfl := ((ops h).singleton_spec _ _).mp m
  exact .inl v

theorem trace_extend (h : IsSuccLimit β) (t : Trace h A D) (m : Mem q D)
    (g : Link A q p) :
    ∃ D', Trace h A D' ∧ Mem p D' := by
  let U := (ops h).union D ((ops h).singleton p)
  have mem (x : Obj β) : Mem x U ↔ Mem x D ∨ x = p := by
    unfold U
    rw [(ops h).union_spec, (ops h).singleton_spec]
  refine ⟨U, ?_, (mem p).mpr (.inr rfl)⟩
  intro x hx
  rcases (mem _).mp hx with mx | rfl
  · rcases t _ mx with a | ⟨r, b, c⟩
    · exact .inl a
    · exact .inr ⟨r, (mem _).mpr (.inl b), c⟩
  · exact .inr ⟨q, (mem _).mpr (.inl m), g⟩

theorem finite_trace (h : IsSuccLimit β) (a : A.val = α.toZFSet) (n : ℕ) (lt : α * n < β) :
    ∃ D, Trace h A D ∧ ∃ p, Mem p D ∧
      (fst p).val = (n : Ordinal.{u}).toZFSet ∧ (High.field 1 p).val = (α * n).toZFSet := by
  induction n with
  | zero =>
    obtain ⟨D, t, p, m, i, v⟩ := trace_start h A
    rw [Nat.cast_zero, mul_zero]
    exact ⟨D, t, p, m, congrArg Subtype.val i, congrArg Subtype.val v⟩
  | succ n ih =>
    rw [Nat.cast_succ, mul_add_one] at lt ⊢
    obtain ⟨D, t, q, mq, i, v⟩ := ih (le_self_add.trans_lt lt)
    have s := (natCast_lt_omega0 (n + 1)).trans_le (omega0_le_of_isSuccLimit h)
    rw [Nat.cast_succ] at s
    let g : Obj β := ⟨_, history_mem_S h lt⟩
    let p := Eval.triple (point h s) (point h lt) g
    have link : Link A q p := by
      simp only [Link, p, Eval.triple, High.field, fst_pair, snd_pair]
      constructor
      · rw [successor_iff, i, ← toZFSet_add_one]
        rfl
      · exact (cert_iff v a).mpr ⟨rfl, rfl⟩
    obtain ⟨F, r, m⟩ := trace_extend h t mq link
    refine ⟨F, r, p, m, ?_⟩
    simp only [p, Eval.triple, High.field, fst_pair, snd_pair]
    exact ⟨rfl, rfl⟩

theorem product_iff (h : IsSuccLimit β) (a : A.val = α.toZFSet) :
    Product h A x y ↔ Graph ω (α * ·) x y := by
  constructor
  · rintro ⟨cx, D, t, p, m, rfl, rfl⟩
    obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.mp cx
    exact ⟨i, hi, e, (trace_value h a t m e.symm).symm⟩
  · rintro ⟨i, hi, g, e⟩
    obtain ⟨n, rfl⟩ := lt_omega0.mp hi
    have lt := (toZFSet_mem_S h).mp (e.symm ▸ y.property : (α * n).toZFSet ∈ S β)
    obtain ⟨D, t, p, m, q, v⟩ := finite_trace h a n lt
    exact ⟨mem_toZFSet_iff.mpr ⟨_, hi, g⟩, D, t, p, m, Subtype.ext (q.trans g),
      Subtype.ext (v.trans e)⟩

section

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {F G Q P : Γ → Obj β}

theorem bounded_link (a : Simple v F) (q : Simple v Q) (p : Simple v P) :
    Bounded Mem v (fun w => Link (F w) (Q w) (P w)) := by
  have x := @Term.coord (Obj β) 3
  have c := (Bounded.successor (x 1) (x 2))
  have f := @Term.coord (Obj β) 4
  refine Bounded.conj ?_ ?_
  · refine c.subst_simple (f := fun w => ![F w, fst (Q w), fst (P w)]) ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact a
    · exact simple_fst q
    · exact simple_fst p
  · refine (bounded_cert (f 0) (f 1) (f 2) (f 3)).subst_simple
      (f := fun w => ![High.field 1 (Q w), F w, High.field 1 (P w), snd (snd (P w))]) ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact simple_fst (simple_snd q)
    · exact a
    · exact simple_fst (simple_snd p)
    · exact simple_snd (simple_snd p)

theorem bounded_trace (h : IsSuccLimit β) (a : Simple v F) (d : Simple v G) :
    Bounded Mem v (fun w => Trace h (F w) (G w)) := by
  have p := (Term.last (v := v)).simple
  have z := (Term.param (v := Bind v) (zeroObj h)).simple
  have b := ((simple_fst p).eq z).conj ((simple_fst (simple_snd p)).eq z)
  exact d.ball (b.disj (d.lift.bex (bounded_link a.lift.lift Term.last.simple p.lift)))

theorem native (h : IsSuccLimit β) (a : A.val = α.toZFSet) :
    Native2 Mem (Graph ω (α * ·) : Obj β → Obj β → Prop) := by
  have c := @Term.coord (Obj β) 2
  have d := (Term.last (v := coords (α := Obj β) 2)).simple
  have p := (Term.last (v := Bind (coords (α := Obj β) 2))).simple
  have b := ((simple_fst p).eq (c 0).lift.lift.simple).conj
    ((simple_fst (simple_snd p)).eq (c 1).lift.lift.simple)
  have t := (bounded_trace h (Term.param A).simple d).conj (d.bex b)
  exact ((SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) (c 0))).conj
    (SigmaOne.matrix t).ex).congr fun _ => product_iff h a

end
end
end OrdinalRecursion.AlephHeight.Multiples
