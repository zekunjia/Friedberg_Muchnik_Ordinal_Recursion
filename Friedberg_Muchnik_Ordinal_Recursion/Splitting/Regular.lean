module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Collection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Positive
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Zero

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u

variable {β : Ordinal.{u}} {A B : Obj β → Prop} {X : Bool → Obj β → Prop}

def RegularSet (A : Obj β → Prop) : Prop :=
  ∀ P : Obj β, Internal (fun x => Mem x P ∧ A x)

theorem trace_of_complement (h : IsSuccLimit β) {P : Obj β} (c : LocalCollection.Collects P)
    (ha : Native1 Mem A) (hb : Native1 Mem B) (e : ∀ x, Mem x P → (A x ↔ ¬ B x)) :
    Internal (fun x => Mem x P ∧ A x) := by
  let : Nonempty (Obj β) := ⟨P⟩
  let F := fun x y => y = zeroObj h ∧ A x ∨ y = oneObj h ∧ B x
  have n : Native2 Mem F := by
    have t := @Term.coord (Obj β) 2
    exact ((SigmaOne.matrix (.eq (t 1) (.param _))).conj (ha.apply (t 0))).disj
      ((SigmaOne.matrix (.eq (t 1) (.param _))).conj (hb.apply (t 0)))
  obtain ⟨q, b, r⟩ := n.matrix3 h
  obtain ⟨D, d⟩ := c.rows b (fun x m => by
    by_cases a : A x
    · exact ⟨_, (r x _).mp (.inl ⟨rfl, a⟩)⟩
    · exact ⟨_, (r x _).mp (.inr ⟨rfl, not_not.mp (mt (e x m).mpr a)⟩)⟩)
  let G := fun x => ∃ w, Mem w D ∧ q x (zeroObj h) w
  have g : Bounded Mem (coords 1) (fun z => G (z 0)) :=
    (Term.param D).simple.bex (b.apply (Term.coord 0).lift (.param _) .last)
  obtain ⟨T, t⟩ := Bounded.separate (p := G) g P
  refine ⟨T, fun x => ?_⟩
  rw [t]
  apply and_congr_right
  intro m
  constructor
  · intro a
    obtain ⟨y, _, w, mw, qx⟩ := d x m
    rcases (r x y).mpr ⟨w, qx⟩ with ⟨rfl, _⟩ | ⟨_, bx⟩
    · exact ⟨w, mw, qx⟩
    · exact ((e x m).mp a bx).elim
  · rintro ⟨w, _, qx⟩
    exact ((r x _).mpr ⟨w, qx⟩).elim And.right fun bx => (zero_ne_one h bx.1).elim

theorem regular_of_recursive (h : IsSuccLimit β) (hc : Collection β)
    (ha : Native1 Mem A) (hb : Native1 Mem (fun x => ¬ A x)) : RegularSet A :=
  fun P => trace_of_complement h (fun _ n => hc _ n P) ha hb fun _ _ => not_not.symm

theorem native_of_test_empty (h : IsSuccLimit β) (t : Test Mem A (fun _ => False)) :
    Native1 Mem A := by
  obtain ⟨R, r, ok⟩ := t
  have x := @Term.coord (Obj β) 1 0
  refine (r.apply x.lift (.param (ops h).empty) .last).ex.congr ?_
  intro w
  rw [ok]
  constructor
  · exact fun ⟨V, g⟩ => ⟨_, V, g, (empty_supports h _ _).mpr rfl⟩
  · rintro ⟨U, V, g, m⟩
    obtain rfl := (empty_supports h U V).mp m
    exact ⟨V, g⟩

theorem degree_zero_iff_recursive (h : IsSuccLimit β) (hc : Collection β) :
    SameDegree A (fun _ => False) ↔ Native1 Mem A ∧ Native1 Mem (fun x => ¬ A x) := by
  constructor
  · intro z
    obtain ⟨p, n⟩ := z.1.weak (ops h)
    exact ⟨native_of_test_empty h p, native_of_test_empty h n⟩
  · rintro ⟨a, b⟩
    exact (degree_zero_iff h).mpr (((native_positive h hc a).apply (.coord 0)).conj
      ((native_positive h hc b).apply (.coord 1)))

theorem strong_iff_negative (h : IsSuccLimit β) (hc : Collection β)
    (ha : Native1 Mem A) (hb : Native1 Mem B) :
    Strong Mem A B ↔ ∃ R, Native2 Mem R ∧
      ∀ N, negative A N ↔ ∃ V, R N V ∧ negative B V := by
  constructor
  · intro m
    obtain ⟨T, t, ok⟩ := (m.separate (ops h)).2
    refine ⟨fun N V => ∃ U, T N U V ∧ positive B U, ?_, fun N => ?_⟩
    · have w := @Term.coord (Obj β) 2
      exact ((t.apply (w 0).lift .last (w 1).lift).conj ((native_positive h hc hb).apply .last)).ex
    · refine (ok N).trans ?_
      exact ⟨fun ⟨U, V, g, p, n⟩ => ⟨V, ⟨U, g, p⟩, n⟩,
        fun ⟨V, ⟨U, g, p⟩, n⟩ => ⟨U, V, g, p, n⟩⟩
  · rintro ⟨R, r, ok⟩
    refine ⟨fun P N _ V => positive A P ∧ R N V, ?_, fun P N => ?_⟩
    · exact ((native_positive h hc ha).apply (.coord 0)).conj (r.apply (.coord 1) (.coord 3))
    · constructor
      · rintro ⟨p, n⟩
        obtain ⟨V, g, t⟩ := (ok N).mp n
        exact ⟨(ops h).empty, V, ⟨p, g⟩, (H.empty_left (ops h).empty_spec B V).mpr t⟩
      · rintro ⟨_, V, ⟨p, g⟩, _, t⟩
        exact ⟨p, (ok N).mpr ⟨V, g, t⟩⟩

theorem Partition.source_native (h : IsSuccLimit β) (part : Partition A X) : Native1 Mem A := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  exact (SigmaOne.disj (part.native false) (part.native true)).congr fun w =>
    (part.cover (w 0)).symm

theorem Partition.regular (h : IsSuccLimit β) (hc : Collection β)
    (part : Partition A X) (reg : RegularSet A) (i : Bool) : RegularSet (X i) := by
  intro P
  obtain ⟨D, d⟩ := reg P
  obtain ⟨Q, q⟩ := trace_of_complement h (P := D) (fun _ n => hc _ n D) (part.native i)
    (part.native (!i)) (fun x hx =>
      ⟨part.excludes i, fun t => by
        have a := ((d x).mpr hx).2
        simpa using part.other (!i) a t⟩)
  refine ⟨Q, fun x => ?_⟩
  simp only [← q, ← d]
  exact ⟨fun ⟨m, a⟩ => ⟨⟨m, part.subset i a⟩, a⟩, fun ⟨⟨m, _⟩, a⟩ => ⟨m, a⟩⟩

theorem Partition.le_source (h : IsSuccLimit β) (hc : Collection β)
    (part : Partition A X) (reg : RegularSet A) (i : Bool) : Strong Mem (X i) A := by
  refine (strong_iff_negative h hc (part.native i) (part.source_native h)).mpr
    ⟨fun N V => ∃ S, positive (X (!i)) S ∧ V = remove N S, ?_, fun N => ?_⟩
  · have t := @Term.coord (Obj β) 2
    have e := (t 1).lift.simple.eq (simple_remove (t 0).lift.simple Term.last.simple)
    exact (((native_positive h hc (part.native (!i))).apply .last).conj (.matrix e)).ex
  · constructor
    · intro n
      obtain ⟨S, s⟩ := reg N
      refine ⟨_, ⟨S, ?_, rfl⟩, ?_⟩
      · intro x hx
        obtain ⟨m, a⟩ := (s x).mpr hx
        exact part.other i a (n x m)
      · intro x hx a
        obtain ⟨m, e⟩ := mem_remove.mp hx
        exact e ((s x).mp ⟨m, a⟩)
    · rintro ⟨_, ⟨S, p, rfl⟩, n⟩ x m b
      exact n x (mem_remove.mpr ⟨m, fun s => part.excludes i b (p x s)⟩) (part.subset i b)

theorem Partition.source_le_join (h : IsSuccLimit β) (hc : Collection β)
    (part : Partition A X) : Strong Mem A (join h (X false) (X true)) := by
  refine (le_join_iff h).mpr ⟨fun P N _ V _ Z => positive A P ∧ V = N ∧ Z = N, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 6
    exact ((native_positive h hc (part.source_native h)).apply (t 0)).conj
      (.matrix (.conj (.eq (t 3) (t 1)) (.eq (t 5) (t 1))))
  · intro P N
    constructor
    · rintro ⟨p, n⟩
      have m (i : Bool) : H Mem (X i) (ops h).empty N :=
        (H.empty_left (ops h).empty_spec _ _).mpr fun x hx a => n x hx (part.subset i a)
      exact ⟨_, _, _, _, ⟨p, rfl, rfl⟩, m false, m true⟩
    · rintro ⟨_, _, _, _, ⟨p, rfl, rfl⟩, a, b⟩
      exact ⟨p, fun x hx z => ((part.cover x).mp z).elim (a.2 x hx) (b.2 x hx)⟩

/-- Under Σ₁-Collection, a partition of a regular source into two β-r.e. sets has
regular pieces whose tagged join has the same strong degree as the source. -/
theorem regular_partition (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (part : Partition A X) (reg : RegularSet A) :
    (∀ i, RegularSet (X i) ∧ Strong Mem (X i) A) ∧
      SameDegree (join h (X false) (X true)) A := by
  have c := (collection_iff h).mpr hc
  exact ⟨fun i => ⟨part.regular h c reg i, part.le_source h c reg i⟩,
    (join_le_iff h).mpr ⟨part.le_source h c reg false, part.le_source h c reg true⟩,
    part.source_le_join h c⟩

end OrdinalRecursion.Splitting
