module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanWords

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {D E x y z k s t b : Obj height.{u}} {A B C : Obj height.{u} → Prop}

def Earlier (y x : Obj height.{u}) :=
  Mem (snd y) (snd x) ∨ snd y = snd x ∧ Mem (fst y) (fst x)

def Agree (D : Obj height.{u}) (A B : Obj height → Prop) :=
  ∀ z, Mem z D → (A z ↔ B z)

def First (D : Obj height.{u}) (A B : Obj height → Prop) (x : Obj height) :=
  Mem x D ∧ ¬ A x ∧ B x ∧ ∀ z, Mem z D → Earlier z x → (A z ↔ B z)

/-- Lexicographic order on binary words, comparing time first and row second. -/
def Lex (D : Obj height.{u}) (A B : Obj height → Prop) :=
  Agree D A B ∨ ∃ x, First D A B x

theorem Earlier.compare (d : Included D (block rows)) (m : Mem x D) (n : Mem y D) :
    Earlier x y ∨ x = y ∨ Earlier y x := by
  obtain ⟨i, t, rfl, a, b⟩ := productObj_iff.1 (d _ m)
  obtain ⟨j, s, rfl, c, e⟩ := productObj_iff.1 (d _ n)
  simp only [Earlier, fst_pair, snd_pair, pair_eq]
  rcases Tame.compare (δ := omegaOne) b e with l|rfl|l
  · exact .inl (.inl l)
  · rcases Tame.compare (δ := alpha) a c with l|rfl|l
    · exact .inl (.inr ⟨rfl, l⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inr ⟨rfl, l⟩))
  · exact .inr (.inr (.inl l))

theorem Earlier.trans (m : Mem z (block rows)) (a : Earlier x y) (c : Earlier y z) :
    Earlier x z := by
  obtain ⟨i, s, rfl, r, t⟩ := productObj_iff.1 m
  have rt := ((ZFSet.isOrdinal_toZFSet alpha).mem r).isTransitive
  have tt := ((ZFSet.isOrdinal_toZFSet omegaOne).mem t).isTransitive
  simp only [Earlier, snd_pair, fst_pair] at c ⊢
  rcases a with a|⟨a, b⟩ <;> rcases c with c|⟨c, d⟩
  · exact .inl (tt.mem_trans a c)
  · exact .inl (c ▸ a)
  · exact .inl (a.symm ▸ c)
  · exact .inr ⟨a.trans c, rt.mem_trans b d⟩

theorem Lex.left (e : Agree D A B) (p : Lex D B C) : Lex D A C := by
  rcases p with p|⟨x, m, u, v, w⟩
  · exact .inl fun z r => (e z r).trans (p z r)
  · exact .inr ⟨x, m, mt (e _ m).1 u, v, fun z r a => (e z r).trans (w z r a)⟩

theorem Lex.right (p : Lex D A B) (e : Agree D B C) : Lex D A C := by
  rcases p with p|⟨x, m, u, v, w⟩
  · exact .inl fun z r => (p z r).trans (e z r)
  · exact .inr ⟨x, m, u, (e _ m).1 v, fun z r a => (w z r a).trans (e z r)⟩

theorem Lex.trans (d : Included D (block rows)) (l : Lex D A B) (r : Lex D B C) :
    Lex D A C := by
  rcases l with l|⟨x, m, a, b, p⟩
  · exact r.left l
  rcases r with r|⟨y, n, c, e, q⟩
  · exact Lex.right (.inr ⟨x, m, a, b, p⟩) r
  right
  rcases Earlier.compare d m n with t|rfl|t
  · exact ⟨x, m, a, (q _ m t).1 b, fun z g u =>
      (p _ g u).trans (q _ g (Earlier.trans (d _ n) u t))⟩
  · exact (c b).elim
  · exact ⟨y, n, mt (p _ n t).1 c, e, fun z g u =>
      (p _ g (Earlier.trans (d _ m) u t)).trans (q _ g u)⟩

def Initial (D E : Obj height.{u}) :=
  Included D E ∧ ∀ x, Mem x D → ∀ y, Mem y E → Earlier y x → Mem y D

theorem Lex.truncate (d : Included E (block rows)) (v : Initial D E) (l : Lex E A B) :
    Lex D A B := by
  rcases l with l|⟨x, m, a, b, p⟩
  · exact .inl fun z g => l _ (v.1 z g)
  by_cases q : Mem x D
  · exact .inr ⟨x, q, a, b, fun z g => p z (v.1 z g)⟩
  left
  intro z g
  rcases Earlier.compare d (v.1 _ g) m with t|rfl|t
  · exact p _ (v.1 _ g) t
  · exact (q g).elim
  · exact (q (v.2 _ g _ m t)).elim

theorem Lex.extend (v : Initial D E) (l : Lex D A B) (a : ¬ Agree D A B) : Lex E A B := by
  obtain ⟨x, m, b, c, p⟩ := l.resolve_left a
  exact .inr ⟨x, v.1 _ m, b, c, fun z r t => p z (v.2 _ m _ r t) t⟩

theorem included_trans (a : Included x y) (b : Included y z) : Included x z :=
  fun w m => b w (a w m)

theorem included_compare (a : Mem x rows) (b : Mem y rows) : Included x y ∨ Included y x := by
  rcases Tame.compare (δ := alpha) a b with e|rfl|e
  · exact .inl fun _ m => ((ZFSet.isOrdinal_toZFSet alpha).mem b).isTransitive.mem_trans m e
  · exact .inl fun _ m => m
  · exact .inr fun _ m => ((ZFSet.isOrdinal_toZFSet alpha).mem a).isTransitive.mem_trans m e

theorem rectangle (k' : Mem k rows) (s' : Mem s time) : Included (productObj k s) (block rows) := by
  intro z m
  obtain ⟨x, y, rfl, a, b⟩ := productObj_iff.1 m
  exact productObj_iff.2 ⟨_, _, rfl, Cut.of_mem (δ := alpha) k' a, Cut.of_mem (δ := omegaOne) s' b⟩

theorem incl_prod {a c : Obj height.{u}} (u : Included k a) (v : Included s c) :
    Included (productObj k s) (productObj a c) := by
  intro z m
  obtain ⟨x, y, rfl, p, q⟩ := productObj_iff.1 m
  exact productObj_iff.2 ⟨_, _, rfl, u _ p, v _ q⟩

theorem initial_product (s' : Mem s time) (u : Included s t) :
    Initial (productObj k s) (productObj k t) := by
  refine ⟨incl_prod (fun _ m => m) u, ?_⟩
  intro x m y n a
  obtain ⟨i, j, rfl, _, b⟩ := productObj_iff.1 m
  obtain ⟨v, w, rfl, c, _⟩ := productObj_iff.1 n
  simp only [Earlier, snd_pair, fst_pair] at a
  refine productObj_iff.2 ⟨_, _, rfl, c, ?_⟩
  rcases a with a|⟨rfl, _⟩
  · exact ((ZFSet.isOrdinal_toZFSet omegaOne).mem s').isTransitive.mem_trans a b
  · exact b

end OrdinalRecursion.Splitting.Friedman.Levels
