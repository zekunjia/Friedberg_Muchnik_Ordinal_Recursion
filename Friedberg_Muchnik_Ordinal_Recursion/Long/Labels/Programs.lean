module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Requests

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} {u : Input β}
    {B s j q i W i' W' : Obj β}

namespace Displays

variable (d : Displays h) (l : CofBelow β)

def Display (B q V : Obj β) : Prop := d.Read l (unpackPrep B).display q V

theorem display_native : Native3 Mem (d.Display l) :=
  d.simple_read l (Input.simple_unpack (simple_snd (Term.coord 0).simple)).display
    (Term.coord 1).simple (Term.coord 2).simple

theorem display_exists (cs : Cut (Batch.width β) u.bound) (mq : Mem q u.bound)
    (p : d.Read l u.display q W) :
    Mem q (fst (prepare h l u)) ∧ d.Display l (prepare h l u) q W := by
  rw [Display, unpack_prepare]
  refine ⟨?_, p⟩
  rw [prepare, fst_pair]
  exact boxBound_extends h l 6 (slots_small h cs) mq

end Displays

namespace Labels

variable (t : Labels h l ρ) (d : Displays h)

def Restrain (B s j i U : Obj β) : Prop :=
  Cut (projectum β) (unpackPrep B).bound ∧ Mem i (unpackPrep B).bound ∧
  Mem i (Decision.two h) ∧ ∃ q, Mem q (unpackPrep B).bound ∧ s = packOrd h l i q ∧
    ((unpackPrep B).Held i q ∨ i = (unpackPrep B).dst ∧ ∃ y b, t.Chosen (unpackPrep B) j y b q) ∧
    d.ReadSupport l (unpackPrep B).display q U

theorem restrain_native : Native5 Mem (t.Restrain d) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c := @Term.coord (Obj β) 5
  have u := Input.simple_unpack (simple_snd (c 0).simple)
  have i := (c 3).simple
  have q := (Term.last (v := coords 5) (α := Obj β)).simple
  have y := (Term.last (v := Bind (coords 5)) (α := Obj β)).simple
  have a := t.bounded_chosen u.lift.lift.lift (c 2).lift.lift.lift.simple y.lift
    Term.last.simple q.lift.lift
  have b := (SigmaOne.matrix (u.lift.held i.lift q)).disj
    ((SigmaOne.matrix (i.lift.eq u.dst.lift)).conj (SigmaOne.matrix a).ex.ex)
  have g := d.simple_readSupport l u.display.lift q (c 4).lift.simple
  have e := (c 1).lift.simple.eq (simple_packOrd h l i.lift q)
  exact (SigmaOne.matrix (simple_cut h (projectum_le h) u.bound)).conj
    ((SigmaOne.matrix (i.mem u.bound)).conj ((SigmaOne.matrix (i.mem (Term.param _).simple)).conj
      ((SigmaOne.matrix (q.mem u.bound.lift)).conj ((SigmaOne.matrix e).conj (b.conj g))).ex))

theorem restrain_unique (p : t.Restrain d B s j i W) (p' : t.Restrain d B s j i' W') :
    i = i' ∧ W = W' := by
  obtain ⟨c, mi, _, a, ma, e, _, r⟩ := p
  obtain ⟨_, mi', _, b, mb, e', _, r'⟩ := p'
  obtain ⟨rfl, rfl⟩ := packOrd_inj (Cut.of_mem c mi) (Cut.of_mem c ma)
    (Cut.of_mem c mi') (Cut.of_mem c mb) (e.symm.trans e')
  exact ⟨rfl, d.readSupport_unique l r r'⟩

theorem restrain_exists (cs : Cut (Batch.width β) u.bound)
    (mi : Mem i u.bound) (mq : Mem q u.bound) (hi : Mem i (Decision.two h))
    (p : u.Held i q ∨ i = u.dst ∧ ∃ y b, t.Chosen u j y b q)
    (r : d.ReadSupport l u.display q W) :
    ∃ s, Mem s (fst (prepare h l u)) ∧ t.Restrain d (prepare h l u) s j i W := by
  have c := slots_small h cs
  refine ⟨packOrd h l i q, ?_, ?_⟩
  · rw [prepare, fst_pair, slotBound, boxBound]
    exact packOrd_mem h l c (boxBound_small h l 5 c) mi (boxBound_extends h l 5 c mq)
  · rw [Restrain, unpack_prepare]
    exact ⟨c, mi, hi, q, mq, rfl, p, r⟩

theorem programs : Batch.Programs h (t.Request d) (t.Restrain d) (d.Display l) where
  request := t.request_native d
  restraint := t.restrain_native d
  display := d.display_native l
  request_unique _ _ _ _ _ _ _ _ _ _ := t.request_unique d
  restraint_unique _ _ _ _ _ _ _ _ _ _ := t.restrain_unique d
  display_unique _ _ _ _ _ _ := d.read_unique l
  requests _ _ _ _ _ _ _ _ := t.request_domain d
  restraints _ _ _ _ _ _ _ _ p := p.2.2.1

end Labels
end
end OrdinalRecursion.Long
