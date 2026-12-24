module

public import Friedberg_Muchnik_Ordinal_Recursion.Single.Certified
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalEncoding

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval High Pairing

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {n : ℕ}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β}
  {f : ℕ → Obj β} {R : ℕ → Prop}

/-- A numerical tuple is coded by iterated pairing, with 0 for the empty tuple. -/
def tupleCode : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, a => Nat.pair (a 0) (tupleCode (fun i => a i.succ))

theorem tupleCode_injective : Function.Injective (@tupleCode n) := by
  induction n with
  | zero => exact fun _ _ _ => funext (fun i => Fin.elim0 i)
  | succ n ih =>
    intro a b e
    rw [tupleCode,tupleCode,Nat.pair_eq_pair] at e
    exact funext (Fin.cases e.1 (congrFun (ih e.2)))

def TupleCE (R : ℕ → Prop) (P : (Fin n → ℕ) → Prop) :=
  CE R (fun k => ∃ a, k = tupleCode a ∧ P a)

private noncomputable def unpack : (n : ℕ) → Obj β → Fin n → Obj β
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cons (fst x) (unpack n (snd x))

private theorem simple_unpack (p : Simple v x) (i : Fin n) :
    Simple v (fun w => unpack n (x w) i) := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [unpack,Fin.cons_zero] using simple_fst p
    simpa only [unpack,Fin.cons_succ] using ih (simple_snd p) j

private theorem unpack_onto (h : IsSuccLimit β) :
    Function.Surjective (@unpack β n) := by
  induction n with
  | zero => exact fun _ => ⟨zeroObj h, funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    intro a
    obtain ⟨y,m⟩ := ih (Fin.tail a)
    exact ⟨pair (a 0) y,by rw [unpack,fst_pair,snd_pair,m,Fin.cons_self_tail]⟩

private def TupleAt (h : IsSuccLimit β) (f : ℕ → Obj β) (k : Obj β) (a : Fin n → Obj β) :=
  ∃ b : Fin n → ℕ, k = tag h (tupleCode b) ∧ ∀ i, f (b i) = a i

private theorem tuple_test
    (g : Native2 Mem (fun k y => ∃ t, k = tag h t ∧ f t = y))
    {a : Γ → Fin n → Obj β} (p : Simple v x) (q : ∀ i, Simple v (fun w => a w i)) :
    SigmaOne Mem v (fun w => TupleAt h f (x w) (a w)) := by
  induction n generalizing Γ with
  | zero =>
    apply (SigmaOne.matrix (p.eq (Term.param (tag h 0)).simple)).congr
    exact fun _ => ⟨fun m => ⟨Fin.elim0,m,fun i => Fin.elim0 i⟩,fun ⟨_,m,_⟩ => m⟩
  | succ n ih =>
    have j := (Term.last (v := v)).lift.simple
    have z := (Term.last (v := Bind v)).simple
    have t := ih (a := fun w i => a w.1.1 i.succ) z (fun i => (q i.succ).lift.lift)
    have r := (native_decode h).on_simple p.lift.lift j z
    have s := g.on_simple j (q 0).lift.lift
    apply (r.conj (s.conj t)).ex.ex.congr
    intro w
    constructor
    · rintro ⟨_,_,d,⟨i,rfl,b⟩,c,rfl,y⟩
      refine ⟨Fin.cons i c,?_,?_⟩
      · simpa only [tupleCode,Fin.cons_zero,Fin.cons_succ] using (pair_nat h).mp d
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
      exact ⟨b,y⟩
    rintro ⟨b,m,y⟩
    rw [tupleCode] at m
    exact ⟨_,_,(pair_nat h).mpr m,⟨_,rfl,y 0⟩,_,rfl,fun i => y i.succ⟩

private theorem tuple_image (r : Oracle h R)
    (g : Native2 Mem (fun k y => ∃ t, k = tag h t ∧ f t = y))
    (j : Function.Injective f) (P : (Fin n → ℕ) → Prop) :
    Native Mem (fun a => ∃ b, f ∘ b = a ∧ P b) ↔ TupleCE R P := by
  rw [TupleCE,← r.native_iff h]
  constructor
  · intro m
    have k := (@Term.coord (Obj β) 1 0).lift.simple
    have t := tuple_test g (a := fun w => unpack n w.2) k
      (fun i => simple_unpack Term.last.simple i)
    have s := SigmaOne.subst_simple m
      (s := Bind (coords (α := Obj β) 1)) (f := fun w => unpack n w.2) (by
        rintro _ ⟨i,rfl⟩
        exact simple_unpack Term.last.simple i)
    apply (t.conj s).ex.congr
    intro w
    constructor
    · rintro ⟨x,⟨a,e,u⟩,b,y,p⟩
      have eq : a = b := funext fun i => j ((u i).trans (congrFun y i).symm)
      exact ⟨_,e,a,rfl,eq.symm ▸ p⟩
    rintro ⟨_,e,b,rfl,p⟩
    obtain ⟨x,y⟩ := unpack_onto h (f ∘ b)
    exact ⟨x,⟨b,e,congrFun y.symm⟩,b,y.symm,p⟩
  intro m
  have k := (Term.last (v := coords (α := Obj β) n)).simple
  have t := tuple_test g (a := fun w => w.1) k (fun i => (Term.coord i).lift.simple)
  apply (t.conj (m.apply .last)).ex.congr
  intro a
  constructor
  · rintro ⟨_,⟨b,e,u⟩,_,w,c,rfl,p⟩
    have eq := tupleCode_injective ((tag_eq h).mp (e.symm.trans w))
    exact ⟨b,funext u,eq.symm ▸ p⟩
  rintro ⟨b,rfl,p⟩
  exact ⟨_,⟨b,rfl,fun _ => rfl⟩,_,rfl,b,rfl,p⟩

/-- A relation of fixed finite arity on the level is Σ₁ precisely when its relation
on indices of the presentation is computably enumerable relative to R. -/
theorem Oracle.indices_tuple_iff (r : Oracle h R) (e : Enumeration h)
    (P : (Fin n → Obj β) → Prop) :
    Native Mem P ↔ TupleCE R (fun b => P (e.E ∘ b)) := by
  have eq : (fun a => ∃ b, e.E ∘ b = a ∧ P (e.E ∘ b)) = P := by
    funext a
    apply propext
    constructor
    · exact fun ⟨_,m,p⟩ => m ▸ p
    intro p
    have k : e.E ∘ (e.E.symm ∘ a) = a := funext fun i => e.E.apply_symm_apply (a i)
    exact ⟨_,k,k.symm ▸ p⟩
  simpa only [eq] using tuple_image r e.graph e.E.injective (fun b => P (e.E ∘ b))

/-- The corresponding equivalence for relations on the actual finite ordinals,
with ordinary natural numbers as the numerical inputs. -/
theorem Oracle.numbers_tuple_iff (r : Oracle h R) (P : (Fin n → ℕ) → Prop) :
    Native Mem (fun a => ∃ b, tag h ∘ b = a ∧ P b) ↔ TupleCE R P := by
  apply tuple_image r _ (fun _ _ => (tag_eq h).mp)
  apply (SigmaOne.matrix ((Bounded.cut h (omega0_le_of_isSuccLimit h) (Term.coord 0)).conj
    (Bounded.eq (Term.coord 0) (Term.coord 1)))).congr
  intro w
  rw [number_iff h]
  constructor
  · rintro ⟨⟨i,e⟩,v⟩
    exact ⟨i,e,e.symm.trans v⟩
  rintro ⟨i,e,v⟩
  exact ⟨⟨i,e⟩,e.trans v⟩

end OrdinalRecursion.Splitting.Numerical
