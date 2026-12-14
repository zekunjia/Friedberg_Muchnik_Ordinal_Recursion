module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Lookup
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Display
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Syntax
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Certified

namespace OrdinalRecursion.Long.Displays

@[expose] public section

open Order Ordinal ZFSet High

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {T Q X U V W : Γ → Obj β}

variable (d : Displays h) (l : CofBelow β)

noncomputable def key (_ : Displays h) (l : CofBelow β) (T q : Obj β) : Obj β :=
  lookup h (point h (l.proper h)) (fun k => RowAt T q k)

def Read (T q x : Obj β) : Prop :=
  RowAt T q (d.key l T q) ∧ d.read (d.key l T q) x

def ReadTriple (T q U V w : Obj β) : Prop := d.Read l T q (Eval.triple U V w)

def ReadSupport (T q U : Obj β) : Prop := ∃ x, d.Read l T q x ∧ U = fst x

theorem simple_key (t : Simple v T) (q : Simple v Q) :
    Simple v (fun w => d.key l (T w) (Q w)) :=
  Simple.lookup h (p := fun w k => RowAt (T w) (Q w) k)
    (Term.param (point h (l.proper h))).simple (Short.simple_row t.lift q.lift Term.last.simple)

theorem simple_read (t : Simple v T) (q : Simple v Q) (x : Simple v X) :
    SigmaOne Mem v (fun w => d.Read l (T w) (Q w) (X w)) :=
  (SigmaOne.matrix (Short.simple_row t q (d.simple_key l t q))).conj
    (d.cert.read.on_simple (d.simple_key l t q) x)

theorem simple_readTriple (t : Simple v T) (q : Simple v Q) (u : Simple v U)
    (v' : Simple v V) (r : Simple v W) :
    SigmaOne Mem v (fun w => d.ReadTriple l (T w) (Q w) (U w) (V w) (W w)) :=
  d.simple_read l t q (Eval.simple_triple u v' r)

theorem simple_readSupport (t : Simple v T) (q : Simple v Q) (u : Simple v U) :
    SigmaOne Mem v (fun w => d.ReadSupport l (T w) (Q w) (U w)) :=
  ((d.simple_read l t.lift q.lift Term.last.simple).conj
    (.matrix (u.lift.eq (simple_fst Term.last.simple)))).ex

variable {t q x y k a b c a' b' c' : Obj β}

theorem read_unique (p : d.Read l t q x) (r : d.Read l t q y) : x = y :=
  d.single _ _ _ p.2 r.2

theorem readTriple_unique (p : d.ReadTriple l t q a b c) (r : d.ReadTriple l t q a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := Eval.triple_eq.mp (d.read_unique l p r)

theorem readSupport_unique (p : d.ReadSupport l t q x) (r : d.ReadSupport l t q y) : x = y := by
  obtain ⟨a, u, rfl⟩ := p
  obtain ⟨b, w, rfl⟩ := r
  exact congrArg fst (d.read_unique l u w)

theorem triple_support (e : d.ReadTriple l t q a b c) : d.ReadSupport l t q a :=
  ⟨Eval.triple a b c, e, (fst_pair _ _).symm⟩

theorem key_eq (n : StrictCofinalityIndex β) (p : RowAt (d.table n) q k) :
    d.key l (d.table n) q = k :=
  lookup_eq h (d.cert.domain _ _ ((d.row _ _ _).mp p).2.2) p
    (fun _ _ s => d.stable n n q _ _ s p)

theorem read_iff (n : StrictCofinalityIndex β) (a : Block β) (x : Obj β) :
    d.Read l (d.table n) (blockObj h a) x ↔ d.Shown n a x := by
  refine ⟨fun p => ⟨_, p⟩, ?_⟩
  rintro ⟨k, m, r⟩
  rw [Read, d.key_eq l _ m]
  exact ⟨m, r⟩

theorem read_mono {n m : StrictCofinalityIndex β} (le : n ≤ m) (p : d.Read l (d.table n) q x) :
    d.Read l (d.table m) q x := by
  have r := d.mono le _ _ p.1
  rw [Read, d.key_eq l _ r]
  exact ⟨r, p.2⟩

theorem read_at {n : StrictCofinalityIndex β} (p : d.Read l (d.table n) q x) :
    Mem q (d.cut n) ∧ d.entry q x :=
  ⟨((d.row _ _ _).mp p.1).1, d.cert.sound _ _ _ ((d.row _ _ _).mp p.1).2.2 p.2⟩

theorem read_later {n m : StrictCofinalityIndex β} (p : d.Read l (d.table n) q x)
    (r : d.Read l (d.table m) q y) : x = y :=
  d.listing.single _ _ _ (d.read_at l p).2 (d.read_at l r).2

end
end OrdinalRecursion.Long.Displays
