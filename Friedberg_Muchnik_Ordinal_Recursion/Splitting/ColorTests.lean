module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Permissions
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Comparison
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ShortGraphs

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable {A : Obj β → Prop} {O X : Bool → Obj β → Prop} {W P N S T : Obj β} {i : Bool}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p s : Γ → Obj β}

def Checked (A : Obj β → Prop) (W S : Obj β) : Prop :=
  ShortSupport (remove S W) ∧ ∀ x, Mem x S → A x

theorem checked_native (h : IsSuccLimit β) (sw : Small W) (a : Native1 Mem A) (t : Term v s) :
    SigmaOne Mem v (fun w => Checked A W (s w)) := by
  have b := short_positive h a
  have br : SigmaOne Mem v (fun w =>
      ShortSupport (remove (s w) W) ∧ ∀ x, Mem x (remove (s w) W) → A x) := by
    refine SigmaOne.subst_simple b (f := fun w => ![remove (s w) W]) ?_
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact simple_remove t.simple (Term.param W).simple
  obtain ⟨I, eq⟩ := sw.trace h a
  apply (br.conj (.matrix (bounded_included
    (simple_restrictTo t.simple (Term.param W).simple) (Term.param I).simple))).congr
  intro w
  constructor
  · rintro ⟨⟨sm, y⟩, z⟩
    refine ⟨sm, fun x hx => ?_⟩
    by_cases m : Mem x W
    · exact ((eq x).mpr (z x (mem_restrictTo.mpr ⟨hx, m⟩))).2
    · exact y x (mem_remove.mpr ⟨hx, m⟩)
  · rintro ⟨sm, g⟩
    refine ⟨⟨sm, fun x hx => g x (mem_remove.mp hx).1⟩, fun x hx => ?_⟩
    obtain ⟨u, m⟩ := mem_restrictTo.mp hx
    exact (eq x).mp ⟨m, g x u⟩

theorem Covers.mem (c : Covers A O W P S) {x : Obj β} (px : Mem x P) (ax : A x)
    (l : O i x) (r : O (!i) x) : Mem x S := by
  cases i
  · exact c.1 x px ax l r
  · exact c.1 x px ax r l

theorem Permissions.upper (h : IsSuccLimit β) (sw : Small W) (q : Permissions A O W)
    (part : Partition A X) (o : Permitted O X) (i : Bool) :
    Via (H Mem (X i)) (SideTest A O W i) := by
  refine ⟨fun P N U V S T => (P = U ∧ N = V) ∧ Checked (X i) W S ∧ Checked (X (!i)) W T,
    ?_, ?_⟩
  · have c := @Term.coord (Obj β) 6
    exact (SigmaOne.matrix ((Bounded.eq (R := Mem) (c 0) (c 2)).conj (.eq (c 1) (c 3)))).conj
      ((checked_native h sw (part.native i) (c 4)).conj
        (checked_native h sw (part.native (!i)) (c 5)))
  · intro P N
    constructor
    · intro a
      have m := part.possible o a
      obtain ⟨S, T, u, v⟩ := q.supports i P N m
      exact ⟨P, N, S, T, ⟨⟨rfl, rfl⟩, ⟨u.2.2, fun x hx => a.1 x (u.2.1 x hx).2⟩,
        ⟨v.2.2, fun x hx => part.other i (v.2.1 x hx).1 (a.2 x (v.2.1 x hx).2)⟩⟩, m, u, v⟩
    · rintro ⟨_, _, S, T, ⟨⟨rfl, rfl⟩, s', t'⟩, m, sc, tc⟩
      constructor
      · intro x px
        obtain ⟨ax, ix⟩ := m.2.1 x px
        by_contra bad
        exact bad (s'.2 x (sc.mem px ax ix (o (!i) x (part.other i ax bad))))
      · intro x nx ix
        have ax := part.subset i ix
        exact part.excludes i ix (t'.2 x (tc.mem nx ax (o i x ix) (m.2.2 x nx ax)))

def allowBoth (X : Bool → Obj β → Prop) (W : Obj β) (i : Bool) (x : Obj β) :=
  X i x ∨ Mem x W

theorem Partition.ambiguous (part : Partition A X) {x : Obj β}
    (f : allowBoth X W false x) (t : allowBoth X W true x) : Mem x W :=
  f.elim (fun l => t.resolve_left (part.disjoint x l)) id

theorem Partition.permissions (h : IsSuccLimit β) (part : Partition A X)
    (w : ∀ x, Mem x W → A x) : Permissions A (allowBoth X W) W := by
  let _ : Nonempty (Obj β) := ⟨W⟩
  have c (P : Obj β) : Covers A (allowBoth X W) W P (restrictTo P W) := by
    refine ⟨fun _ m _ f t => mem_restrictTo.mpr ⟨m, part.ambiguous f t⟩,
      fun x m => ⟨w x (mem_restrictTo.mp m).2, (mem_restrictTo.mp m).1⟩,
      short_empty h (fun x m => ?_)⟩
    obtain ⟨s, n⟩ := mem_remove.mp m
    exact n (mem_restrictTo.mp s).2
  exact ⟨fun i => SigmaOne.disj (part.native i) (.matrix (.mem (.coord 0) (.param W))),
    fun x a => ((part.cover x).mp a).imp Or.inl Or.inl, fun _ _ m => .inr m,
    fun _ P N _ => ⟨_, _, c P, c N⟩⟩

theorem Partition.possible_iff (part : Partition A X) (w : ∀ x, Mem x W → A x) :
    Possible A (allowBoth X W) i P N ↔ (∀ x, Mem x P → ¬ Mem x N) ∧
      H Mem (X i) (remove P W) (remove N W) := by
  constructor
  · rintro ⟨d, a, b⟩
    refine ⟨d, fun x m => ?_, fun x m ix => ?_⟩
    · obtain ⟨px, n⟩ := mem_remove.mp m
      exact (a x px).2.resolve_right n
    · obtain ⟨nx, n⟩ := mem_remove.mp m
      exact part.excludes i ix ((b x nx (part.subset i ix)).resolve_right n)
  · rintro ⟨d, a, b⟩
    refine ⟨d, fun x m => ?_, fun x m ax => ?_⟩
    · by_cases z : Mem x W
      · exact ⟨w x z, .inr z⟩
      · have ix := a x (mem_remove.mpr ⟨m, z⟩)
        exact ⟨part.subset i ix, .inl ix⟩
    · by_cases z : Mem x W
      · exact .inr z
      · exact .inl (part.other i ax (b x (mem_remove.mpr ⟨m, z⟩)))

theorem Partition.covers_native (h : IsSuccLimit β) (sw : Small W)
    (a : Native1 Mem A) (w : ∀ x, Mem x W → A x) (part : Partition A X)
    (tp : Term v p) (ts : Term v s) :
    SigmaOne Mem v (fun z => Covers A (allowBoth X W) W (p z) (s z)) := by
  have b := bounded_included (simple_restrictTo tp.simple (Term.param W).simple) ts.simple
  apply ((SigmaOne.matrix (b.conj (bounded_included ts.simple tp.simple))).conj
    (checked_native h sw a ts)).congr
  intro z
  constructor
  · rintro ⟨⟨lo, hi⟩, sh, ax⟩
    exact ⟨fun x m _ f t => lo x (mem_restrictTo.mpr ⟨m, part.ambiguous f t⟩),
      fun x m => ⟨ax x m, hi x m⟩, sh⟩
  · rintro ⟨lo, hi, sh⟩
    refine ⟨⟨fun x m => ?_, fun x m => (hi x m).2⟩, sh, fun x m => (hi x m).1⟩
    obtain ⟨px, wx⟩ := mem_restrictTo.mp m
    exact lo x px (w x wx) (.inr wx) (.inr wx)

theorem Partition.test_le (h : IsSuccLimit β) (sw : Small W)
    (a : Native1 Mem A) (w : ∀ x, Mem x W → A x) (part : Partition A X) (i : Bool) :
    ToOracle (SideTest A (allowBoth X W) W i) (X i) := by
  refine ⟨fun P N S T U V => Covers A (allowBoth X W) W P S ∧ Covers A (allowBoth X W) W N T ∧
    (∀ x, Mem x P → ¬ Mem x N) ∧ U = remove P W ∧ V = remove N W, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 6
    have eq (i j : Fin 6) := (c i).simple.eq (simple_remove (c j).simple (Term.param W).simple)
    exact (part.covers_native h sw a w (c 0) (c 2)).conj
      ((part.covers_native h sw a w (c 1) (c 3)).conj
        (.matrix (.conj (.ball (c 0) (.neg (.mem .last (c 1).lift))) ((eq 4 0).conj (eq 5 1)))))
  · intro P N S T
    rw [SideTest, part.possible_iff w]
    constructor
    · rintro ⟨⟨d, k⟩, s, t⟩
      exact ⟨_, _, ⟨s, t, d, rfl, rfl⟩, k⟩
    · rintro ⟨_, _, ⟨s, t, d, rfl, rfl⟩, k⟩
      exact ⟨⟨d, k⟩, s, t⟩

end OrdinalRecursion.Splitting
