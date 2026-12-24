module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReservedColors
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FamilyFromPartition

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Reservations

open Eval High NativeRun Tame

variable {X : Obj β → Prop} {E F G : Obj β → Obj β → Prop} {L J s H q r B C x k : Obj β}
  {D : Bool → Obj β → Obj β → Prop} {V : Bool → Obj β → Obj β} (h : IsSuccLimit β)

variable {i : Bool} {P : Obj β} (d : Data X V E F G D) (pc : projectum β ≤ sigmaOneCof β)

include d h

theorem Data.late (a : X x) (u : F s L) (m : ¬ Mem x L) :
    ∃ t M, Cut (sigmaOneCof β) t ∧ Mem s t ∧ Fresh F t M ∧ Mem x M := by
  obtain ⟨t, M, f, z⟩ := d.input.first h a
  obtain ⟨Y, g, n⟩ := ((d.input.fresh_iff f).mp z).1
  have c := d.input.domain _ _ g
  rcases compare (d.input.domain _ _ u) c with b | rfl | b
  · exact ⟨t, M, c, b, f, z⟩
  · exact (m ((d.input.total _ c).unique g u ▸ n)).elim
  · exact (m (d.input.increasing _ _ _ _ g u b n)).elim

include pc

theorem Data.eventual_cover (a : RestrictedPositive X (V i) P) :
    ∃ s A, F s A ∧ positive (Part h F G D i) (remove P A) := by
  obtain ⟨p, b, c, sub⟩ := a
  obtain ⟨r, z, yes⟩ := (d.records i).covers b c
  obtain ⟨k, u, l⟩ := extend h (projectum_limit h) (projectum_le h) z
  obtain ⟨s, cs, events⟩ := yes.and ((d.eventual_color h pc u).and (safe_one (d.records i) u))
  obtain ⟨A, f, _⟩ := d.input.total s cs
  refine ⟨s, A, f, fun x m => ?_⟩
  obtain ⟨y, no⟩ := mem_remove.mp m
  have ax := p x y
  obtain ⟨t, M, ct, lt, g, v⟩ := d.late h ax f no
  obtain ⟨a, e, sound⟩ := events t ct lt
  obtain ⟨B, m, _⟩ := (d.records false).total t ct
  obtain ⟨C, n, _⟩ := (d.records true).total t ct
  obtain ⟨q, w, _⟩ := d.output_total h t ct
  have cover (J) (j : D i t J) : Protects k J x := by
    refine ⟨pair r (V i b), a J j, ?_⟩
    rw [Covers, fst_pair, snd_pair]
    exact ⟨⟨z, rfl, sub x y⟩, l⟩
  have both : (Protects k B x ∨ Protects k C x) ∧ Mem x (V i k) := by
    cases i
    · exact ⟨.inl (cover B m), sound B m x (cover B m)⟩
    · exact ⟨.inr (cover C n), sound C n x (cover C n)⟩
  by_contra bad
  have opp := (d.partition h).other i ax bad
  have conflict := e M B C q g m n w x v both.1 (!i) opp
  cases i
  · exact d.apart k x u ax both.2 conflict
  · exact d.apart k x u ax conflict both.2

omit pc in
theorem Data.unused (a : positive (Part h F G D i) P)
    (u : Output h F G D s (pair k (pair P (boolObj h (!i))))) : False := by
  let q := pair k (pair P (boolObj h (!i)))
  have ne : q ≠ (ops h).empty := by
    intro b
    have m : Mem ((ops h).singleton k) q := ZFSet.mem_pair.mpr (.inl rfl)
    exact (ops h).empty_spec _ (b ▸ m)
  have y := u
  obtain ⟨H, _, L, J, B, C, f, _, b, c, e⟩ := u
  obtain ⟨_, ⟨_, x, m, p, fr⟩, _⟩ := e.resolve_right fun v => ne v.1
  rw [snd_pair, fst_pair] at p
  have z : Color h (!i) q := by
    unfold Color q
    rw [snd_pair, snd_pair]
    cases i
    · exact rfl
    · exact zero_ne_one h
  exact (d.partition h).excludes i (a x p)
    ⟨s, L, B, C, q, f, m, b, c, y, (paint_free h _ ne fr).mpr z⟩

theorem Data.eventual_bound (a : positive (Part h F G D i) P) :
    ∃ s A, F s A ∧ RestrictedPositive X (V i) (remove P A) := by
  obtain ⟨j, m⟩ := d.codes.onto (pair P (boolObj h (!i)))
  let q := pair j (pair P (boolObj h (!i)))
  obtain ⟨t, J, g, r⟩ := (d.requests.cover q).mp ⟨j, _, rfl, m⟩
  have present : Eventually fun s => ∀ K, G s K → Mem q K :=
    ⟨t, d.requests.domain _ _ g, fun _ _ b _ v => d.requests.increasing _ _ _ _ g v b r⟩
  have cj := d.codes.domain _ _ m
  obtain ⟨k, u, l⟩ := extend h (projectum_limit h) (projectum_le h) cj
  obtain ⟨s, cs, events⟩ := present.and ((d.quiet h pc cj).and (d.eventual_color h pc u))
  obtain ⟨A, f, _⟩ := d.input.total s cs
  have ax (x) (m : Mem x (remove P A)) := (d.partition h).subset i (a x (mem_remove.mp m).1)
  refine ⟨s, A, f, ax, k, u, fun x b => ?_⟩
  obtain ⟨y, no⟩ := mem_remove.mp b
  obtain ⟨t, M, ct, lt, z, v⟩ := d.late h (ax _ b) f no
  obtain ⟨avail, quiet, color⟩ := events t ct lt
  obtain ⟨B, h₀, _⟩ := (d.records false).total t ct
  obtain ⟨C, h₁, _⟩ := (d.records true).total t ct
  obtain ⟨w, out, _⟩ := d.output_total h t ct
  refine color M B C w z h₀ h₁ out x v ?_ i (a x y)
  obtain ⟨K, p, _⟩ := d.requests.total t ct
  have eq : fst q = j := fst_pair _ _
  by_contra dis
  have fr : Free B C x (fst q) := by
    rw [eq]
    exact ⟨fun b => dis (.inl (guard_below b l u)), fun b => dis (.inr (guard_below b l u))⟩
  have e : fst (snd q) = P := by unfold q; rw [snd_pair, fst_pair]
  obtain ⟨ne, less⟩ := d.selected h p z h₀ h₁ (avail _ p) out ⟨x, v, e.symm ▸ y, fr⟩
    (fun _ => d.unused h a)
  exact quiet w out ne (eq ▸ less)

theorem Data.equivalent (v : IncreasingFamily (V i)) :
    Equivalent (positive (Part h F G D i)) (RestrictedPositive X (V i)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let R := fun P U => ∃ s A, F s A ∧ U = remove P A
  have nr : Native2 Mem R := by
    have c := @Term.coord (Obj β) 2
    have s := (Term.last (v := coords (α := Obj β) 2)).lift
    have b := (c 1).lift.lift.simple.eq (simple_remove (c 0).lift.lift.simple Term.last.simple)
    exact ((d.input.native.apply s .last).conj (.matrix b)).ex.ex
  have add {P U} (r : R P U) (p : positive X U) : positive X P := by
    obtain ⟨s, A, a, rfl⟩ := r
    intro x m
    by_cases y : Mem x A
    · exact (d.input.cover x).mpr ⟨s, A, a, y⟩
    · exact p x (mem_remove.mpr ⟨m, y⟩)
  have y := d.partition h
  let Y := Part h F G D
  constructor
  · refine ⟨fun P U => R P U ∧ negative (Y (!i)) P, SigmaTwo.conj nr.strict
      ((strict_negative (y.native (!i))).apply (.coord 0)), fun P => ?_⟩
    constructor
    · intro p
      obtain ⟨s, A, a, z⟩ := d.eventual_bound h pc p
      exact ⟨_, ⟨⟨s, A, a, rfl⟩, fun x m => y.excludes i (p x m)⟩, z⟩
    · rintro ⟨U, ⟨r, n⟩, t, _⟩ x m
      exact not_not.mp fun no => n x m (y.other i (add r t x m) no)
  · refine ⟨fun P U => R P U ∧ BoundedBy (V i) P,
      SigmaTwo.conj nr.strict ((v.bound h).apply (.coord 0)), fun P => ?_⟩
    constructor
    · intro p
      obtain ⟨s, A, a, z⟩ := d.eventual_cover h pc p
      exact ⟨_, ⟨⟨s, A, a, rfl⟩, p.2⟩, z⟩
    · rintro ⟨U, ⟨r, b⟩, u⟩
      exact ⟨add r (fun x m => y.subset i (u x m)), b⟩

end Reservations

/-- For β∗ ≤ cf_Σ₁(β) the two positive support tests of a β-r.e. partition
are characterized up to strict Σ₂ offers by separated increasing families. -/
theorem partition_families_iff (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    {A : Obj β → Prop} (n : Native1 Mem A) (T : Bool → Obj β → Prop) :
    (∃ X, Partition A X ∧ ∀ i, Equivalent (positive (X i)) (T i)) ↔
    ∃ V : Bool → Obj β → Obj β, (∀ i, IncreasingFamily (V i)) ∧
      SeparatedOn A (V false) (V true) ∧ ∀ i, Equivalent (RestrictedPositive A (V i)) (T i) := by
  constructor
  · rintro ⟨X, p, e⟩
    obtain ⟨V, v, s, t⟩ := p.families h pc
    exact ⟨V, v, s, fun i => (t i) ▸ e i⟩
  · rintro ⟨V, v, s, t⟩
    obtain ⟨E, a, b⟩ := names h
    obtain ⟨F, f⟩ := Tame.stages h n
    obtain ⟨G, g⟩ := Tame.stages h a.pack_pairs
    choose D d using fun i => Reservations.display h pc (v i)
    have y : Reservations.Data A V E F G D := ⟨⟨b, f, g⟩, d, s⟩
    exact ⟨_, y.partition h, fun i => (y.equivalent h pc (v i)).trans h (t i)⟩

end OrdinalRecursion.Splitting
