module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Strict
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Minima
public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Reductions

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order

universe u
variable {α : Type u} {R : α → α → Prop} {X Y : α → Prop}
  {z o : α} {β γ : Ordinal.{u}}

def Signed (R : α → α → Prop) (z o : α) (X Y : α → Prop) : Prop :=
  ∃ D, Native4 R D ∧ (∀ x, X x ↔ ∃ U V, D z x U V ∧ H R Y U V) ∧
    (∀ x, ¬ X x ↔ ∃ U V, D o x U V ∧ H R Y U V)

theorem signed_iff_weak (hne : z ≠ o) : Signed R z o X Y ↔ Weak R X Y := by
  constructor
  · rintro ⟨D, g, p, n⟩
    have t := @Term.coord α 3
    exact ⟨⟨D z, g.apply (.param z) (t 0) (t 1) (t 2), p⟩,
      ⟨D o, g.apply (.param o) (t 0) (t 1) (t 2), n⟩⟩
  · rintro ⟨⟨P, a, p⟩, ⟨N, b, n⟩⟩
    let : Nonempty α := ⟨z⟩
    refine ⟨fun s x U V => s = z ∧ P x U V ∨ s = o ∧ N x U V, ?_, ?_, ?_⟩
    · have t := @Term.coord α 4
      exact ((SigmaOne.matrix (.eq (t 0) (.param z))).conj (a.apply (t 1) (t 2) (t 3))).disj
        ((SigmaOne.matrix (.eq (t 0) (.param o))).conj (b.apply (t 1) (t 2) (t 3)))
    · simpa only [hne, true_and, false_and, or_false] using p
    · simpa only [Ne.symm hne, true_and, false_and, false_or] using n

abbrev Answer (α : Type u) := α × α × α

def Compatible (R : α → α → Prop) (Y : α → Prop) (D : α → α → α → α → Prop)
    (x : α) (a : Answer α) : Prop := D a.1 a.2.1 x a.2.2 ∧ H R Y a.1 a.2.1

def CorrectBit (z o : α) (X : α → Prop) (x b : α) : Prop :=
  X x ∧ b = o ∨ ¬ X x ∧ b = z

def LeastProgram (R : α → α → Prop) (z o : α) (X Y : α → Prop)
    (r : Answer α → Answer α → Prop) : Prop :=
  ∃ D, Native4 R D ∧ ∀ x, (∃ a, Compatible R Y D x a) ∧
    ∀ a, Compatible R Y D x a → (∀ b, Compatible R Y D x b → ¬ r b a) → CorrectBit z o X x a.2.2

theorem LeastProgram.total {r : Answer α → Answer α → Prop}
    (h : LeastProgram R z o X Y r) (wf : WellFounded r) :
    ∃ D, Native4 R D ∧ ∀ x, ∃ a, Compatible R Y D x a ∧
      (∀ b, Compatible R Y D x b → ¬ r b a) ∧ CorrectBit z o X x a.2.2 := by
  obtain ⟨D, n, g⟩ := h
  refine ⟨D, n, fun x => ?_⟩
  obtain ⟨a, ha, least⟩ := wf.has_min {a | Compatible R Y D x a} (g x).1
  exact ⟨a, ha, least, (g x).2 a ha least⟩

theorem Weak.program (h : Weak R X Y) (z o : α) (r : Answer α → Answer α → Prop) :
    LeastProgram R z o X Y r := by
  obtain ⟨⟨P, a, p⟩, ⟨N, b, n⟩⟩ := h
  let : Nonempty α := ⟨z⟩
  refine ⟨fun U V x s => s = o ∧ P x U V ∨ s = z ∧ N x U V, ?_, fun x => ⟨?_, ?_⟩⟩
  · have t := @Term.coord α 4
    exact ((SigmaOne.matrix (.eq (t 3) (.param o))).conj (a.apply (t 2) (t 0) (t 1))).disj
      ((SigmaOne.matrix (.eq (t 3) (.param z))).conj (b.apply (t 2) (t 0) (t 1)))
  · by_cases hx : X x
    · obtain ⟨U, V, e, y⟩ := (p x).1 hx
      exact ⟨(U, V, o), .inl ⟨rfl, e⟩, y⟩
    · obtain ⟨U, V, e, y⟩ := (n x).1 hx
      exact ⟨(U, V, z), .inr ⟨rfl, e⟩, y⟩
  · rintro ⟨U, V, s⟩ ⟨⟨e, f⟩ | ⟨e, f⟩, y⟩ _
    · exact .inl ⟨(p x).2 ⟨U, V, f, y⟩, e⟩
    · exact .inr ⟨(n x).2 ⟨U, V, f, y⟩, e⟩

theorem NativeMap.full_complement {f : Ordinal.{u} → Ordinal.{u}}
    (h : IsSuccLimit β) (g : NativeMap β γ (projectum β) f) :
    Native2 (@Mem β) (fun x y => ¬ Graph γ f x y) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have a := (Bounded.cut h g.dom (@Term.coord (Obj β) 2 0)).neg
  refine ((SigmaOne.matrix a).disj (g.complement h)).congr ?_
  intro w
  constructor
  · rintro (no | ⟨_, no⟩)
    · rintro ⟨i, hi, e, _⟩
      exact no (mem_toZFSet_iff.2 ⟨i, hi, e⟩)
    · exact no
  · intro neg
    by_cases b : Cut γ (w 0)
    · exact .inr ⟨b, neg⟩
    · exact .inl b

def RecRegular (β : Ordinal.{u}) : Prop :=
  ∀ γ < projectum β, ∀ f, NativeMap β γ (projectum β) f →
    Native2 (@Mem β) (fun x y => ¬ Graph γ f x y) → ∃ j < projectum β, ∀ i < γ, f i < j

theorem recRegular_iff (h : IsSuccLimit β) : RecRegular β ↔ projectumCof β = projectum β := by
  constructor
  · intro reg
    refine (projectumCof_le h).eq_or_lt.resolve_right ?_
    intro lt
    obtain ⟨_, f, g, cof⟩ := recCof_spec h (projectum_le h)
    obtain ⟨j, hj, bd⟩ := reg _ lt f g (g.full_complement h)
    obtain ⟨i, hi, ge⟩ := cof j hj
    exact (not_lt_of_ge ge) (bd i hi)
  · intro eq γ lt f g _
    by_contra bad
    have le : projectumCof β ≤ γ := by
      refine recCof_min ⟨lt.le, f, g, ?_⟩
      intro j hj
      by_contra none
      exact bad ⟨j, hj, fun i hi => lt_of_not_ge fun ge => none ⟨i, hi, ge⟩⟩
    exact (not_le_of_gt lt) (eq ▸ le)

noncomputable def zeroObj (h : IsSuccLimit β) := point h h.pos

noncomputable def oneObj (h : IsSuccLimit β) := point h (h.succ_lt h.pos)

noncomputable def boolObj (h : IsSuccLimit β) (i : Bool) : Obj β :=
  if i then oneObj h else zeroObj h

theorem mem_not_zero (h : IsSuccLimit β) (x : Obj β) : ¬Mem x (zeroObj h) := by
  change ¬ x.val ∈ (0 : Ordinal.{u}).toZFSet
  rw [toZFSet_zero]
  exact ZFSet.notMem_empty _

theorem zero_ne_one (h : IsSuccLimit β) : zeroObj h ≠ oneObj h :=
  fun eq => (lt_succ (0 : Ordinal.{u})).ne ((point_eq h _ _).1 eq)

structure WeakReductionCriteria (h : IsSuccLimit β) : Prop where
  high : projectum β ≤ sigmaOneCof β →
    ∃ (r : Answer (Obj β) → Answer (Obj β) → Prop), WellFounded r ∧
      ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
        ∀ i, ¬ LeastProgram Mem (zeroObj h) (oneObj h) (A i) (A (!i)) r
  regular : RecRegular β →
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Signed Mem (zeroObj h) (oneObj h) (A i) (A (!i))

theorem WeakReductionCriteria.incomparable {h : IsSuccLimit β} (cases : WeakReductionCriteria h)
    (a : projectum β ≤ sigmaOneCof β ∨ projectumCof β = projectum β) : IncomparableAt β := by
  rcases a with le | eq
  · obtain ⟨r, _, A, n, k⟩ := cases.high le
    exact ⟨A, n, fun i t => k i ((t.weak (ops h)).program _ _ r)⟩
  · obtain ⟨A, n, k⟩ := cases.regular ((recRegular_iff h).2 eq)
    exact ⟨A, n, fun i t => k i ((signed_iff_weak (zero_ne_one h)).2 (t.weak (ops h)))⟩

theorem omega_minima :
    projectum (ω : Ordinal.{u}) = ω ∧ sigmaOneCof (ω : Ordinal.{u}) = ω ∧
    projectumCof (ω : Ordinal.{u}) = ω := by
  have h := Ordinal.isSuccLimit_omega0.{u}
  have a := le_antisymm (projectum_le h) (omega0_le_of_isSuccLimit (projectum_limit h))
  exact ⟨a, le_antisymm (sigmaOneCof_le h) (omega0_le_of_isSuccLimit (sigmaOneCof_limit h)),
    le_antisymm ((projectumCof_le h).trans_eq a) (omega0_le_of_isSuccLimit (projectumCof_limit h))⟩

end OrdinalRecursion
