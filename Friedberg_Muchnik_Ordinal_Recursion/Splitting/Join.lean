module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Tag
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Tables
public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Variants
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Certified

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order ZFSet

universe u

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {p : Γ → Obj β} {A B C : Obj β → Prop}

def join (h : IsSuccLimit β) (A B : Obj β → Prop) (z : Obj β) : Prop :=
  (∃ x, z = Eval.pair (zeroObj h) x ∧ A x) ∨ (∃ x, z = Eval.pair (oneObj h) x ∧ B x)

theorem join_native (h : IsSuccLimit β) (ha : Native1 Mem A) (hb : Native1 Mem B) :
    Native1 Mem (join h A B) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 1 0
  have e (k : Obj β) := t.lift.simple.eq (Eval.simple_pair (Term.param k).simple Term.last.simple)
  exact ((SigmaOne.matrix (e (zeroObj h))).conj (ha.apply .last)).ex.disj
    ((SigmaOne.matrix (e (oneObj h))).conj (hb.apply .last)).ex

theorem join_zero (h : IsSuccLimit β) (x : Obj β) :
    join h A B (Eval.pair (zeroObj h) x) ↔ A x := by
  simp [join, Eval.pair_eq, zero_ne_one h]

theorem join_one (h : IsSuccLimit β) (x : Obj β) :
    join h A B (Eval.pair (oneObj h) x) ↔ B x := by
  simp [join, Eval.pair_eq, (zero_ne_one h).symm]

theorem le_join_left (h : IsSuccLimit β) : Strong Mem A (join h A B) :=
  strong_of_tag h (zeroObj h) fun x => (join_zero h x).symm

theorem le_join_right (h : IsSuccLimit β) : Strong Mem B (join h A B) :=
  strong_of_tag h (oneObj h) fun x => (join_one h x).symm

def sliceCode : RudExpr 2 :=
  .overPairs (.var 0) (.ifEq (.var 1) (.var 3) (.sing (.var 0)))

noncomputable def slice (k P : Obj β) : Obj β := sliceCode.evalObj ![P, k]

theorem simple_slice (k : Obj β) (hp : Simple v p) :
    Simple v (fun w => slice k (p w)) :=
  Eval.simple_binary sliceCode hp (Term.param k).simple

theorem mem_slice {k P x : Obj β} :
    Mem x (slice k P) ↔ Mem (Eval.pair k x) P := by
  unfold Mem slice
  simp only [sliceCode, RudExpr.evalObj, RudExpr.mem_overPairs, RudExpr.mem_ifEq,
    RudExpr.eval_sing, mem_singleton]
  change (∃ a b, ZFSet.pair a b ∈ P.val ∧ a = k.val ∧ x.val = b) ↔ _
  constructor
  · rintro ⟨_, _, t, rfl, rfl⟩
    exact t
  · exact fun t => ⟨k.val, x.val, t, rfl, rfl⟩

def ValidTags (h : IsSuccLimit β) (P : Obj β) : Prop :=
  ∀ z, Mem z P → Mem z (tagSupport (zeroObj h) (slice (zeroObj h) P)) ∨
    Mem z (tagSupport (oneObj h) (slice (oneObj h) P))

theorem bounded_validTags (h : IsSuccLimit β) (hp : Simple v p) :
    Bounded Mem v (fun w => ValidTags h (p w)) := by
  have m (k : Obj β) := (simple_tagSupport k (simple_slice k hp)).lift.mem_term .last
  exact hp.ball ((m (zeroObj h)).disj (m (oneObj h)))

theorem join_supports (h : IsSuccLimit β) (P N : Obj β) :
    H Mem (join h A B) P N ↔ ValidTags h P ∧
      H Mem A (slice (zeroObj h) P) (slice (zeroObj h) N) ∧
      H Mem B (slice (oneObj h) P) (slice (oneObj h) N) := by
  constructor
  · rintro ⟨p, n⟩
    refine ⟨?_, ⟨fun x hx => (join_zero h x).mp (p _ (mem_slice.mp hx)),
      fun x hx a => n _ (mem_slice.mp hx) ((join_zero h x).mpr a)⟩,
      ⟨fun x hx => (join_one h x).mp (p _ (mem_slice.mp hx)),
      fun x hx b => n _ (mem_slice.mp hx) ((join_one h x).mpr b)⟩⟩
    intro z m
    rcases p z m with ⟨x, rfl, _⟩ | ⟨x, rfl, _⟩
    · exact .inl (mem_tagSupport.mpr ⟨_, mem_slice.mpr m, rfl⟩)
    · exact .inr (mem_tagSupport.mpr ⟨_, mem_slice.mpr m, rfl⟩)
  · rintro ⟨v, a, b⟩
    constructor
    · intro z m
      rcases v z m with l | r
      · obtain ⟨x, hx, rfl⟩ := mem_tagSupport.mp l
        exact .inl ⟨x, rfl, a.1 _ hx⟩
      · obtain ⟨x, hx, rfl⟩ := mem_tagSupport.mp r
        exact .inr ⟨x, rfl, b.1 _ hx⟩
    · rintro z m (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩)
      · exact a.2 _ (mem_slice.mpr m) hx
      · exact b.2 _ (mem_slice.mpr m) hx

theorem join_le_iff (h : IsSuccLimit β) :
    Strong Mem (join h A B) C ↔ Strong Mem A C ∧ Strong Mem B C := by
  constructor
  · exact fun e => ⟨(le_join_left h).trans e, (le_join_right h).trans e⟩
  · rintro ⟨⟨F, hf, f⟩, ⟨G, hg, g⟩⟩
    refine ⟨fun P N U V => ValidTags h P ∧ ∃ a b c d,
      F (slice (zeroObj h) P) (slice (zeroObj h) N) a b ∧
      G (slice (oneObj h) P) (slice (oneObj h) N) c d ∧
      Join Mem U a c ∧ Join Mem V b d, ?_, ?_⟩
    · let v₀ : Scope (Fin 4 → Obj β) (Obj β) := coords 4
      have t := @Term.coord (Obj β) 4
      have a := (Term.last (v := v₀)).lift.lift.lift
      have b := (Term.last (v := Bind v₀)).lift.lift
      have c := (Term.last (v := Bind (Bind v₀))).lift
      have d := Term.last (v := Bind (Bind (Bind v₀)))
      have u (i : Fin 4) := (t i).lift.lift.lift.lift
      have s (k : Obj β) (i : Fin 4) := simple_slice k (u i).simple
      have e := hf.on_simple (s (zeroObj h) 0) (s (zeroObj h) 1) a.simple b.simple
      have l := hg.on_simple (s (oneObj h) 0) (s (oneObj h) 1) c.simple d.simple
      exact (SigmaOne.matrix (bounded_validTags h (t 0).simple)).conj
        (e.conj (l.conj (.matrix (.conj (.join (u 2) a c) (.join (u 3) b d))))).ex.ex.ex.ex
    · intro P N
      rw [join_supports h, f, g]
      constructor
      · rintro ⟨v, ⟨a, b, e, i⟩, ⟨c, d, l, j⟩⟩
        have u := (ops h).join a c
        have w := (ops h).join b d
        exact ⟨_, _, ⟨v, a, b, c, d, e, l, u, w⟩, (H.join_iff u w).mpr ⟨i, j⟩⟩
      · rintro ⟨_, _, ⟨v, a, b, c, d, e, l, u, w⟩, t⟩
        obtain ⟨i, j⟩ := (H.join_iff u w).mp t
        exact ⟨v, ⟨a, b, e, i⟩, ⟨c, d, l, j⟩⟩

theorem le_join_iff (h : IsSuccLimit β) :
    Strong Mem A (join h B C) ↔
      ∃ R, Native6 R ∧ ∀ P N, H Mem A P N ↔
        ∃ U V W Z, R P N U V W Z ∧ H Mem B U V ∧ H Mem C W Z := by
  constructor
  · rintro ⟨T, t, ok⟩
    refine ⟨fun P N U V W Z => ∃ a b, T P N a b ∧ ValidTags h a ∧
      (U = slice (zeroObj h) a ∧ V = slice (zeroObj h) b) ∧
      W = slice (oneObj h) a ∧ Z = slice (oneObj h) b, ?_, ?_⟩
    · have c (i : Fin 6) := (@Term.coord (Obj β) 6 i).lift.lift
      have a := (Term.last (v := coords (α := Obj β) 6)).lift
      have b := Term.last (v := Bind (coords (α := Obj β) 6))
      have eq (k : Obj β) (i j : Fin 6) := ((c i).simple.eq (simple_slice k a.simple)).conj
        ((c j).simple.eq (simple_slice k b.simple))
      exact ((t.apply (c 0) (c 1) a b).conj (.matrix ((bounded_validTags h a.simple).conj
        ((eq (zeroObj h) 2 3).conj (eq (oneObj h) 4 5))))).ex.ex
    · intro P N
      rw [ok]
      constructor
      · rintro ⟨a, b, r, g⟩
        obtain ⟨v, i, j⟩ := (join_supports h a b).mp g
        exact ⟨_, _, _, _, ⟨a, b, r, v, ⟨rfl, rfl⟩, rfl, rfl⟩, i, j⟩
      · rintro ⟨_, _, _, _, ⟨a, b, r, v, ⟨rfl, rfl⟩, rfl, rfl⟩, i, j⟩
        exact ⟨a, b, r, (join_supports h a b).mpr ⟨v, i, j⟩⟩
  · rintro ⟨R, r, ok⟩
    refine ⟨fun P N a b => ∃ U V W Z, R P N U V W Z ∧
      Join Mem a (tagSupport (zeroObj h) U) (tagSupport (oneObj h) W) ∧
      Join Mem b (tagSupport (zeroObj h) V) (tagSupport (oneObj h) Z), ?_, ?_⟩
    · let v₀ : Scope (Fin 4 → Obj β) (Obj β) := coords 4
      have t (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift.lift.lift.lift
      have U := (Term.last (v := v₀)).lift.lift.lift
      have V := (Term.last (v := Bind v₀)).lift.lift
      have W := (Term.last (v := Bind (Bind v₀))).lift
      have Z := Term.last (v := Bind (Bind (Bind v₀)))
      have j {Δ : Type (u + 1)} {s : Scope Δ (Obj β)} {a b c : Δ → Obj β}
          (x : Term s a) (y : Term s b) (z : Term s c) :
          Bounded Mem s (fun w => Join Mem (a w) (tagSupport (zeroObj h) (b w))
            (tagSupport (oneObj h) (c w))) := by
        have i := simple_tagSupport (zeroObj h) y.simple
        have l := simple_tagSupport (oneObj h) z.simple
        exact (i.ball (.mem .last x.lift)).conj ((l.ball (.mem .last x.lift)).conj
          (.ball x ((i.lift.mem_term .last).disj (l.lift.mem_term .last))))
      exact ((r.apply (t 0) (t 1) U V W Z).conj (.matrix
        ((j (t 2) U W).conj (j (t 3) V Z)))).ex.ex.ex.ex
    · intro P N
      rw [ok]
      have e (U V : Obj β) := tagSupport_iff (A := B) (B := join h B C) (zeroObj h)
        (fun x => (join_zero h x).symm) U V
      have f (W Z : Obj β) := tagSupport_iff (A := C) (B := join h B C) (oneObj h)
        (fun x => (join_one h x).symm) W Z
      constructor
      · rintro ⟨U, V, W, Z, g, i, j⟩
        have a := (ops h).join (tagSupport (zeroObj h) U) (tagSupport (oneObj h) W)
        have b := (ops h).join (tagSupport (zeroObj h) V) (tagSupport (oneObj h) Z)
        exact ⟨_, _, ⟨U, V, W, Z, g, a, b⟩,
          (H.join_iff a b).mpr ⟨(e U V).mp i, (f W Z).mp j⟩⟩
      · rintro ⟨_, _, ⟨U, V, W, Z, g, a, b⟩, t⟩
        obtain ⟨i, j⟩ := (H.join_iff a b).mp t
        exact ⟨U, V, W, Z, g, (e U V).mpr i, (f W Z).mpr j⟩

end OrdinalRecursion.Splitting
