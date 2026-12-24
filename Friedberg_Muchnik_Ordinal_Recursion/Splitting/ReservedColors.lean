module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ProtectedSelection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TamePartition

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Reservations

open Eval High NativeRun Tame

variable {X : Obj β → Prop} {E F G : Obj β → Obj β → Prop} {L J s H q r B C x k : Obj β}
  {D : Bool → Obj β → Obj β → Prop} {V : Bool → Obj β → Obj β} (h : IsSuccLimit β)

def Winner (B C x : Obj β) :=
  ∃ y, Mem y C ∧ Covers x y ∧ ¬ Guard B x (fst y)

def Assigned (B C q x : Obj β) : Prop :=
  (q ≠ (ops h).empty ∧ Free B C x (fst q) ∧ Color h true q) ∨
  (¬ (q ≠ (ops h).empty ∧ Free B C x (fst q)) ∧ Winner B C x)

def Paint (i : Bool) (B C q x : Obj β) := SignedProp i (Assigned h B C q x)

theorem bounded_paint {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b u z : Γ → Obj β}
    (i : Bool) (t : Term v a) (w : Term v b) (p : Term v u) (m : Term v z) :
    Bounded Mem v (fun g => Paint h i (a g) (b g) (u g) (z g)) := by
  have win := w.simple.bex ((bounded_covers h m.lift .last).conj
    (bounded_guard h t.lift m.lift (simple_fst Term.last.simple)).neg)
  have f := (bounded_guard h t m (simple_fst p.simple)).neg.conj
    (bounded_guard h w m (simple_fst p.simple)).neg
  have n := (Bounded.eq (R := Mem) p (.param (ops h).empty)).neg
  have d := (n.conj (f.conj (color_bounded h true p))).disj ((n.conj f).neg.conj win)
  cases i
  · exact d.neg
  · exact d

theorem paint_free (i : Bool) (p : q ≠ (ops h).empty) (a : Free B C x (fst q)) :
    Paint h i B C q x ↔ Color h i q := by
  have e : Assigned h B C q x ↔ Color h true q := by
    unfold Assigned
    simp [p, a]
  cases i
  · exact not_congr e
  · exact e

def Part (F G : Obj β → Obj β → Prop) (D : Bool → Obj β → Obj β → Prop)
    (i : Bool) (x : Obj β) :=
  ∃ s L B C q, Fresh F s L ∧ Mem x L ∧ D false s B ∧ D true s C ∧
    Output h F G D s q ∧ Paint h i B C q x

def Protects (k B x : Obj β) :=
  ∃ y, Mem y B ∧ Covers x y ∧ Mem (fst y) k

theorem protection {r : Obj β} (a : Protects k B x)
    (c : Cut (projectum β) k) (u : ¬ Mem r k) : Guard B x r := by
  obtain ⟨y, m, t, z⟩ := a
  exact ⟨y, m, t, fun v => u
    (((ZFSet.isOrdinal_toZFSet _).mem c).isTransitive.mem_trans v z)⟩

theorem guard_below {r : Obj β} (u : Guard B x r)
    (a : Mem r k) (c : Cut (projectum β) k) : Protects k B x := by
  obtain ⟨y, m, t, z⟩ := u
  refine ⟨y, m, t, ?_⟩
  rcases compare t.1 (c.of_mem a) with lt | eq | gt
  · exact ((ZFSet.isOrdinal_toZFSet _).mem c).isTransitive.mem_trans lt a
  · exact eq.symm ▸ a
  · exact (z gt).elim

def Safe (W : Bool → Obj β → Obj β) (k B C x : Obj β) :=
  (Protects k B x → Mem x (W false k)) ∧ (Protects k C x → Mem x (W true k))

theorem protected_color (c : Cut (projectum β) k)
    (a : Protects k B x ∨ Protects k C x) (z : Safe V k B C x)
    (quiet : q ≠ (ops h).empty → ¬ Mem (fst q) k) (i : Bool)
    (p : Paint h i B C q x) : Mem x (V i k) := by
  have off : ¬ (q ≠ (ops h).empty ∧ Free B C x (fst q)) :=
    fun ⟨n, f, g⟩ => a.elim (fun m => f (protection m c (quiet n)))
      (fun m => g (protection m c (quiet n)))
  have e : Assigned h B C q x ↔ Winner B C x := by
    refine ⟨fun v => (v.resolve_left fun ⟨n, f, _⟩ => off ⟨n, f⟩).2,
      fun y => .inr ⟨off, y⟩⟩
  cases i
  · apply z.1
    by_contra no
    obtain ⟨y, m, t, r⟩ := a.resolve_left no
    exact p (e.mpr ⟨y, m, t, fun b => no (guard_below b r c)⟩)
  · apply z.2
    by_contra no
    obtain ⟨y, m, t, g⟩ := e.mp p
    exact g (protection (a.resolve_right no) c (fun r => no ⟨y, m, t, r⟩))

theorem Data.agree (d : Data X V E F G D) {i : Bool}
    (f : Fresh F s L) (m : Mem x L) (b : D false s B) (c : D true s C)
    (r : Output h F G D s q) (p : Part h F G D i x) : Paint h i B C q x := by
  obtain ⟨t, M, U, T, z, g, n, a, l, y, u⟩ := p
  obtain rfl := d.input.unique_time f g m n
  have cut := f.choose_spec.choose_spec.2.1.1.1
  obtain rfl := ((d.records false).total _ cut).unique b a
  obtain rfl := ((d.records true).total _ cut).unique c l
  obtain rfl := Value.unique (d.step_single h) r y
  exact u

theorem Data.partition (d : Data X V E F G D) : Partition X (Part h F G D) := by
  have sub (i x) (p : Part h F G D i x) : X x := by
    obtain ⟨s, _, _, _, _, f, m, _⟩ := p
    exact (d.input.cover x).mpr ⟨s, ((d.input.fresh_iff f).mp m).1⟩
  constructor
  · intro i
    let v := coords (α := Obj β) 1
    have s := (Term.last (v := v)).lift.lift.lift.lift
    have L := (Term.last (v := Bind v)).lift.lift.lift
    have B := (Term.last (v := Bind (Bind v))).lift.lift
    have C := (Term.last (v := Bind (Bind (Bind v)))).lift
    have x := (@Term.coord (Obj β) 1 0).lift.lift.lift.lift.lift
    have q := ((d.output_native h).apply s .last).conj (.matrix (bounded_paint h i B C .last x))
    have r := ((d.records false).native.apply s B).conj (((d.records true).native.apply s C).conj q)
    exact (((d.input.fresh_native h).apply s L).conj
      ((SigmaOne.matrix (.mem x L)).conj r)).ex.ex.ex.ex.ex
  · intro x
    constructor
    · intro m
      obtain ⟨s, L, f, n⟩ := d.input.first h m
      have cut := f.choose_spec.choose_spec.2.1.1.1
      obtain ⟨q, v, _⟩ := d.output_total h _ cut
      obtain ⟨B, b, _⟩ := (d.records false).total _ cut
      obtain ⟨C, c, _⟩ := (d.records true).total _ cut
      by_cases a : Assigned h B C q x
      · exact .inr ⟨s, L, B, C, q, f, n, b, c, v, a⟩
      · exact .inl ⟨s, L, B, C, q, f, n, b, c, v, a⟩
    · exact fun p => p.elim (sub false x) (sub true x)
  · rintro x ⟨_, _, _, _, _, f, m, b, c, r, a⟩ y
    exact a (d.agree h f m b c r y)

theorem safe_one {W : Obj β → Obj β} {U : Obj β → Obj β → Prop}
    (a : Display W U) (c : Cut (projectum β) k) :
    Eventually fun t => ∀ B, U t B → ∀ x, Protects k B x → Mem x (W k) := by
  apply (a.sound k c).mono
  rintro t _ u B b x ⟨y, m, ⟨_, e, r⟩, l⟩
  exact u B b (fst y) (snd y) l (show RowAt B (fst y) (snd y) by rw [RowAt, ← e]; exact m) x r

theorem Data.eventual_color (d : Data X V E F G D)
    (pc : projectum β ≤ sigmaOneCof β) (c : Cut (projectum β) k) :
    Eventually fun t => ∀ L B C q, Fresh F t L → D false t B → D true t C →
      Output h F G D t q → ∀ x, Mem x L → Protects k B x ∨ Protects k C x →
        ∀ i, Part h F G D i x → Mem x (V i k) := by
  apply ((d.quiet h pc c).and ((safe_one (d.records false) c).and
    (safe_one (d.records true) c))).mono
  rintro t _ ⟨a, b, g⟩ L B C q f u v y x m p i z
  exact protected_color h c p ⟨b B u x, g C v x⟩ (a q y) i (d.agree h f m u v y z)

end Reservations
end OrdinalRecursion.Splitting
