module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.MatchingStages

@[expose] public section

namespace OrdinalRecursion.Splitting.LowCover

open Ordinal Order Eval High Matched Tame

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {A : Obj β → Prop} {j : Obj β → Obj β}
  {G : Obj β → Obj β → Obj β → Prop} {E P Q : Obj β → Obj β → Prop}

def Witnesses (A : Obj β → Prop) (P : Obj β → Obj β → Prop) :=
  Matrix P ∧ ∀ x, A x ↔ ∃ y, P x y

include h in
theorem witnesses (n : Native1 Mem A) : ∃ P, Witnesses A P := by
  obtain ⟨p, b, e⟩ := Native2.matrix3 h (E := fun x _ => A x) (n.apply (.coord 0))
  exact ⟨fun x y => p x (ops h).empty y, b.apply (.coord 0) (.param _) (.coord 1),
    fun x => e x _⟩

def Entry (G : Obj β → Obj β → Obj β → Prop) (P Q : Obj β → Obj β → Prop)
    (K V z : Obj β) : Prop :=
  ∃ x, Mem x V ∧ ∃ y, Mem y K ∧ z = pair y x ∧
    (∃ u, Mem u V ∧ G x y u) ∧ (∃ v, Mem v V ∧ P x v) ∧ ∃ w, Mem w V ∧ Q x w

/-- At stage s, the input, the witness for its label, and the two membership
witnesses must all lie in the same set of the exhaustion. -/
def Window (K : Obj β) (E : Obj β → Obj β → Prop)
    (G : Obj β → Obj β → Obj β → Prop) (P Q : Obj β → Obj β → Prop) (s L : Obj β) :=
  ∃ V, E s V ∧ ∀ z, Mem z L ↔ Entry G P Q K V z

def Synchronized (A : Obj β → Prop) (O : Bool → Obj β → Prop) (R : Obj β → Prop)
    (j : Obj β → Obj β) (T : Obj β → Obj β → Prop) (V : Bool → Obj β → Obj β → Prop) :=
  ∃ (h : IsSuccLimit β) (pp : projectum β < β), ∃ E G a r, ∃ o : Bool → Obj β → Obj β → Prop,
    Exhaustion h E ∧ Matrix3 G ∧ (∀ x y, j x = y ↔ ∃ u, G x y u) ∧
    Witnesses A a ∧ Witnesses R r ∧ (∀ i, Witnesses (O i) (o i)) ∧
    T = Window (point h pp) E G a r ∧ ∀ i, V i = Window (point h pp) E G (o i) (o i)

theorem bounded_entry (g : Matrix3 G) (p : Matrix P) (q : Matrix Q)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c : Γ → Obj β}
    (k : Term v a) (d : Term v b) (z : Term v c) :
    Bounded Mem v (fun w => Entry G P Q (a w) (b w) (c w)) := by
  have x := (Term.last (v := v)).lift
  have y := Term.last (v := Bind v)
  have t := z.lift.lift.simple.eq (simple_pair y.simple x.simple)
  have m := d.lift.lift.simple.bex (g.apply x.lift y.lift .last)
  have i := d.lift.lift.simple.bex (p.apply x.lift.simple Term.last.simple)
  have j := d.lift.lift.simple.bex (q.apply x.lift.simple Term.last.simple)
  exact d.simple.bex (k.lift.simple.bex (t.conj (m.conj (i.conj j))))

theorem window_exists (g : Matrix3 G) (p : Matrix P) (q : Matrix Q) (K V : Obj β) :
    ∃! L, ∀ z, Mem z L ↔ Entry G P Q K V z := by
  have b := bounded_entry g p q (.param K) (.param V) (@Term.coord (Obj β) 1 0)
  obtain ⟨L, f⟩ := b.separate (p := Entry G P Q K V) (productObj K V)
  have eq (z) : Mem z L ↔ Entry G P Q K V z := by
    rw [f]
    apply and_iff_right_of_imp
    rintro ⟨x, m, y, n, rfl, _⟩
    exact productObj_iff.mpr ⟨y, x, rfl, n, m⟩
  exact ⟨L, eq, fun _ e => obj_ext fun z => (e z).trans (eq z).symm⟩

theorem window_native (e : Native2 Mem E) (g : Matrix3 G) (p : Matrix P) (q : Matrix Q)
    (K : Obj β) : Native2 Mem (Window K E G P Q) := by
  have i := @Term.coord (Obj β) 2
  have V := Term.last (v := coords (α := Obj β) 2)
  have L := (i 1).lift
  have a := L.simple.ball (bounded_entry g p q (.param K) V.lift .last)
  have x := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
  have y := Term.last (v := Bind (Bind (coords (α := Obj β) 2)))
  have m := V.lift.lift.simple.bex (g.apply x.lift y.lift .last)
  have u := V.lift.lift.simple.bex (p.apply x.lift.simple Term.last.simple)
  have r := V.lift.lift.simple.bex (q.apply x.lift.simple Term.last.simple)
  have t := (simple_pair y.simple x.simple).mem L.lift.lift.simple
  have b := V.simple.ball ((Term.param K).simple.ball (m.implies (u.implies (r.implies t))))
  apply ((e.apply (i 0).lift V).conj (.matrix (a.conj b))).ex.congr
  intro w
  apply exists_congr
  intro Z
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨sub, tot⟩ z
    refine ⟨sub z, ?_⟩
    rintro ⟨x, mx, y, my, rfl, k, b, c⟩
    exact tot x mx y my k b c
  · intro eq
    exact ⟨fun z => (eq z).mp, fun x a y b u r t =>
      (eq _).mpr ⟨x, a, y, b, rfl, u, r, t⟩⟩

theorem window_stages (pp : projectum β < β) (e : Exhaustion h E) (g : Matrix3 G)
    (p : Matrix P) (q : Matrix Q) (jc : ∀ x, Cut (projectum β) (j x))
    (jG : ∀ x y, j x = y ↔ ∃ u, G x y u)
    (a : ∀ x, A x ↔ (∃ v, P x v) ∧ ∃ w, Q x w) :
    Stages (Tagged A j) (Window (point h pp) E G P Q) := by
  refine ⟨window_native e.native g p q _, fun _ _ ⟨_, r, _⟩ => e.domain _ _ r, ?_, ?_, ?_⟩
  · intro s cs
    obtain ⟨V, f, d⟩ := e.total _ cs
    obtain ⟨L, b, u⟩ := window_exists g p q (point h pp) V
    refine ⟨L, ⟨V, f, b⟩, ?_⟩
    rintro M ⟨U, v, c⟩
    exact u M (d U v ▸ c)
  · rintro s t L W ⟨V, f, b⟩ ⟨U, v, c⟩ m z hz
    have sub := e.increasing _ _ _ _ f v m
    let k := objOfMem (y := L) hz
    obtain ⟨x, mx, y, my, r, ⟨u, hu, i⟩, ⟨d, hd, l⟩, w, hw, t⟩ := (b k).mp hz
    exact (c k).mpr ⟨x, sub mx, y, my, r, ⟨u, sub hu, i⟩, ⟨d, sub hd, l⟩, w, sub hw, t⟩
  · intro z
    constructor
    · rintro ⟨x, m, rfl⟩
      obtain ⟨⟨v, hv⟩, w, hw⟩ := (a x).mp m
      obtain ⟨u, hu⟩ := (jG x (j x)).mp rfl
      obtain ⟨s, V, f, n⟩ := e.covers (pair (pair x u) (pair v w))
      have tr := e.transitive _ _ f
      obtain ⟨left, right⟩ := trans_pair tr n
      obtain ⟨mx, mu⟩ := trans_pair tr left
      obtain ⟨mv, mw⟩ := trans_pair tr right
      obtain ⟨L, b, _⟩ := window_exists g p q (point h pp) V
      exact ⟨s, L, ⟨V, f, b⟩, (b _).mpr
        ⟨x, mx, j x, jc x, rfl, ⟨u, mu, hu⟩, ⟨v, mv, hv⟩, w, mw, hw⟩⟩
    · rintro ⟨s, L, ⟨V, _, b⟩, m⟩
      obtain ⟨x, _, y, _, rfl, ⟨u, _, hu⟩, ⟨v, _, hv⟩, w, _, hw⟩ := (b _).mp m
      exact ⟨x, (a x).mpr ⟨⟨v, hv⟩, w, hw⟩, by rw [(jG x y).mpr ⟨u, hu⟩]⟩

end OrdinalRecursion.Splitting.LowCover
