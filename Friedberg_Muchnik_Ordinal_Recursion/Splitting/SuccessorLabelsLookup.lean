module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SuccessorLabelsChoice

namespace OrdinalRecursion.Splitting.Report.Blocks

@[expose] public section

open Ordinal Order Pairing High Outer

universe u

variable {β μ : Ordinal.{u}} {h : IsSuccLimit β} (d : Blocks h μ)
  {x y z b m j n r : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X Y Z : Γ → Obj β} {V : Bool → Obj β → Obj β → Prop}

noncomputable def index (k : Obj β) : Obj β :=
  lookup h d.width (fun m => ∃ q, Mem q d.width ∧ Reads μ k q m)

noncomputable def argument (y k : Obj β) : Obj β :=
  lookup h y fun j => ∃ q, Mem q d.width ∧ Outer.Value d.I y j q ∧ Reads μ k q (d.index k)

def Says (i : Bool) (y k a n : Obj β) : Prop :=
  ∃ w, Mem w d.L ∧ fst w = Eval.pair y (d.index k) ∧ Mem (d.item i a n) (snd w)

theorem simple_index (k : Simple v X) : Simple v (fun w => d.index (X w)) :=
  Simple.lookup h (p := fun w m => ∃ q, Mem q d.width ∧ Reads μ (X w) q m)
    (Term.param _).simple ((Term.param _).simple.bex
      (d.inner.reads k.lift.lift Term.last.simple (Term.last (v := v)).lift.simple))

theorem simple_argument (y : Simple v Y) (k : Simple v X) :
    Simple v (fun w => d.argument (Y w) (X w)) :=
  Simple.lookup h (p := fun w j => ∃ q, Mem q d.width ∧
      Outer.Value d.I (Y w) j q ∧ Reads μ (X w) q (d.index (X w))) y
    ((Term.param _).simple.bex
      (((Eval.simple_pair (Eval.simple_pair y.lift.lift (Term.last (v := v)).lift.simple)
        Term.last.simple).mem (Term.param _).simple).conj
        (d.inner.reads k.lift.lift Term.last.simple (d.simple_index k).lift.lift)))

theorem says_bounded {A : Γ → Obj β} (i : Bool) (y : Simple v Y)
    (k : Simple v X) (a : Simple v A) (n : Simple v Z) :
    Bounded Mem v (fun w => d.Says i (Y w) (X w) (A w) (Z w)) :=
  (Term.param d.L).simple.bex
    (((simple_fst Term.last.simple).eq (Eval.simple_pair y.lift (d.simple_index k).lift)).conj
      ((d.item_simple i a.lift n.lift).mem (simple_snd Term.last.simple)))

theorem index_eq (q : Cut μ r) (c : Cut μ m) : d.index (d.inner.encode r m) = m := by
  refine lookup_eq h (D := d.width) (y := m) c ?_ ?_
  · exact ⟨r, q, d.inner.read q c⟩
  rintro z _ ⟨_, _, t⟩
  exact (t.determines (d.inner.read q c)).2

theorem argument_eq (q : Cut μ r) (c : Cut μ m) (p : Outer.Value d.I y j r) :
    d.argument y (d.inner.encode r m) = j := by
  unfold argument
  rw [d.index_eq q c]
  refine lookup_eq h (D := y) (y := j) (d.fam.inj_domain _ _ _ p).2.1 ?_ ?_
  · exact ⟨r, q, p, d.inner.read q c⟩
  rintro z _ ⟨u, _, v, t⟩
  exact (d.fam.inj_iff _ _ _ _ _ v p).mpr (t.determines (d.inner.read q c)).1

theorem says_iff (q : Cut μ r) (c : Cut μ m) (p : Outer.Value d.L y m z)
    (i : Bool) (a n : Obj β) : d.Says i y (d.inner.encode r m) a n ↔ Mem (d.item i a n) z := by
  unfold Says
  rw [d.index_eq q c]
  constructor
  · rintro ⟨w, u, e, a'⟩
    obtain ⟨Y, M, Z, rfl⟩ := d.fam.list_shape _ u
    rw [fst_pair] at e
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
    obtain rfl := (d.fam.list_total _ _ (d.fam.list_domain _ _ _ p).1 c).unique
      (show Outer.Value _ _ _ Z from u) p
    rwa [snd_pair] at a'
  · exact fun u => ⟨Eval.pair (Eval.pair y m) z, p, fst_pair _ _, by rwa [snd_pair]⟩

end
end OrdinalRecursion.Splitting.Report.Blocks
