module

public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Selection

namespace OrdinalRecursion.Outer

@[expose] public section

open Order Ordinal ZFSet

universe u

variable {β σ μ : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {h : IsSuccLimit β} {s : Supply β σ μ} {x i u : Γ → Obj β}
  {W : Obj β → Obj β → Obj β → Obj β → Prop}

def Value (L x i u : Obj β) : Prop := Mem (Eval.pair (Eval.pair x i) u) L

theorem value_bounded (L : Obj β) (hx : Term v x) (hi : Term v i) (hu : Term v u) :
    Bounded Mem v (fun w => Value L (x w) (i w) (u w)) :=
  (Eval.simple_pair (Eval.simple_pair hx.simple hi.simple) hu.simple).mem (Term.param L).simple

theorem internal_table (D C T : Obj β) (P : Obj β → Obj β → Obj β → Prop)
    (p : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x i u : Γ → Obj β},
      Term v x → Term v i → Term v u → Bounded Mem v (fun w => P (x w) (i w) (u w))) :
    ∃ L, (∀ x i u, Value L x i u ↔ Mem x D ∧ Mem i C ∧ Mem u T ∧ P x i u) ∧
      ∀ r, Mem r L → ∃ x i u, r = Eval.pair (Eval.pair x i) u := by
  let B := productObj (productObj D C) T
  let q := fun r => ∃ x, Mem x D ∧ ∃ i, Mem i C ∧ ∃ u, Mem u T ∧
    r = Eval.pair (Eval.pair x i) u ∧ P x i u
  have b : Bounded Mem (coords 1) (fun w => q (w 0)) := by
    have r := @Term.coord (Obj β) 1 0
    have x := (Term.last (v := coords (α := Obj β) 1)).lift.lift
    have i := (Term.last (v := Bind (coords (α := Obj β) 1))).lift
    have e := r.lift.lift.lift.simple.eq
      (Eval.simple_pair (Eval.simple_pair x.simple i.simple) Term.last.simple)
    exact (Term.param D).simple.bex ((Term.param C).simple.bex ((Term.param T).simple.bex
      (e.conj (p x i .last))))
  obtain ⟨L, hl⟩ := b.separate (p := q) B
  refine ⟨L, ?_, ?_⟩
  · intro x i u
    rw [Value, hl]
    constructor
    · rintro ⟨_, y, hy, j, hj, z, hz, eq, hp⟩
      obtain ⟨e, rfl⟩ := Eval.pair_eq.mp eq
      obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
      exact ⟨hy, hj, hz, hp⟩
    · rintro ⟨hx, hi, hu, hp⟩
      exact ⟨productObj_iff.mpr ⟨_, _, rfl, productObj_iff.mpr ⟨_, _, rfl, hx, hi⟩, hu⟩,
        x, hx, i, hi, u, hu, rfl, hp⟩
  · intro r hr
    obtain ⟨_, x, _, i, _, u, _, eq, _⟩ := (hl r).mp hr
    exact ⟨_, _, _, eq⟩

namespace Selection

variable (w : Selection h s W)

def Search (s : Supply β σ μ) (h : IsSuccLimit β)
    (W : Obj β → Obj β → Obj β → Obj β → Prop)
    (x : Obj β) (P : Obj β → Obj β → Obj β → Prop) : Prop :=
  ∃ T, Mem T (Record.carrier h s) ∧ ∃ R, Mem R (Record.carrier h s) ∧
    ∃ B, Mem B (Record.carrier h s) ∧ W x T R B ∧ P T R B

include w in
theorem search_bounded (hx : Term v x) {P : Γ → Obj β → Obj β → Obj β → Prop}
    (p : Bounded Mem (Bind (Bind (Bind v))) (fun a => P a.1.1.1 a.1.1.2 a.1.2 a.2)) :
    Bounded Mem v (fun a => Search s h W (x a) (P a)) := by
  have m := (Term.param (v := v) (Record.carrier h s)).simple
  have t := (Term.last (v := v)).lift.lift
  have r := (Term.last (v := Bind v)).lift
  have g := w.bounded hx.lift.lift.lift t r .last
  exact m.bex (m.lift.bex (m.lift.lift.bex (g.conj p)))

include w in
theorem search_iff {x T R B : Obj β} (v : W x T R B) (P : Obj β → Obj β → Obj β → Prop) :
    Search s h W x P ↔ P T R B := by
  constructor
  · rintro ⟨U, _, G, _, F, _, t, p⟩
    obtain ⟨rfl, rfl, rfl⟩ := w.single v t
    exact p
  · obtain ⟨ht, hr, hb⟩ := w.within v
    exact fun p => ⟨T, ht, R, hr, B, hb, v, p⟩

def Bit (s : Supply β σ μ) (h : IsSuccLimit β)
    (W : Obj β → Obj β → Obj β → Obj β → Prop) (x i u : Obj β) : Prop :=
  Search s h W x (fun T _ B => ∃ z, Mem z T ∧ RowAt B i z ∧ Mem u z)

def Entry (s : Supply β σ μ) (h : IsSuccLimit β)
    (W : Obj β → Obj β → Obj β → Obj β → Prop) (x i Z : Obj β) : Prop :=
  ∀ u, Mem u Z ↔ Mem u x ∧ Bit s h W x i u

include w in
theorem bit_bounded (hx : Term v x) (hi : Term v i) (hu : Term v u) :
    Bounded Mem v (fun a => Bit s h W (x a) (i a) (u a)) := by
  have t := (Term.last (v := v)).lift.lift
  have b := Term.last (v := Bind (Bind v))
  exact w.search_bounded hx (P := fun a T _ B => ∃ z, Mem z T ∧ RowAt B (i a) z ∧ Mem (u a) z)
    (t.simple.bex ((Bounded.rowAt b.lift hi.lift.lift.lift.lift .last).conj
      (.mem hu.lift.lift.lift.lift .last)))

include w in
theorem entry_bounded (hx : Term v x) (hi : Term v i) (hz : Term v u) :
    Bounded Mem v (fun a => Entry s h W (x a) (i a) (u a)) := by
  have b := w.bit_bounded hx.lift hi.lift .last
  apply ((hz.simple.ball ((Bounded.mem .last hx.lift).conj b)).conj
    (hx.simple.ball (b.implies (.mem .last hz.lift)))).congr
  intro a
  exact ⟨fun ⟨p, q⟩ z => ⟨p z, fun ⟨m, t⟩ => q z m t⟩,
    fun g => ⟨fun z => (g z).mp, fun z m t => (g z).mpr ⟨m, t⟩⟩⟩

include w in
theorem entry_exists {y : Ordinal.{u}} (hy : y < σ) (k : Obj β) :
    ∃ Z : Obj β, Z.val ∈ S σ ∧ Entry s h W (point h (hy.trans s.card.1)) k Z := by
  let x := point h (hy.trans s.card.1)
  obtain ⟨T, R, B, v⟩ := w.total hy
  obtain ⟨τ, ht, g, _, yt, _⟩ := w.spec hy v
  have b := w.bit_bounded (.param x) (.param k) (@Term.coord (Obj β) 1 0)
  obtain ⟨Z, hz⟩ := b.separate (p := Bit s h W x k) x
  refine ⟨Z, ?_, hz⟩
  apply reflect_subset_of_le_projectum h (uniformization h) s.card s.bound g ht Z.property
  intro u hu
  have q : u ∈ y.toZFSet := ((hz (objOfMem (y := Z) hu)).mp hu).1
  obtain ⟨j, hj, rfl⟩ := mem_toZFSet_iff.mp q
  exact (toZFSet_mem_S g).mpr (hj.trans yt)

include w in
theorem exact_entry {y : Ordinal.{u}} (hy : y < σ) {T R B k z : Obj β}
    (v : W (point h (hy.trans s.card.1)) T R B)
    (hk : Cut μ k) (hz : Mem z T) (row : RowAt B k z)
    (sub : ∀ u, Mem u z → Cut y u) : Entry s h W (point h (hy.trans s.card.1)) k z := by
  obtain ⟨_, _, _, _, _, _, _, _, q⟩ := w.spec hy v
  intro u
  unfold Bit
  rw [w.search_iff v]
  constructor
  · exact fun m => ⟨sub _ m, z, hz, row, m⟩
  · rintro ⟨_, a, ha, e, t⟩
    exact q.2 k hk a ha z hz e row ▸ t

end Selection
end
end OrdinalRecursion.Outer
