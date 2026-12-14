module

public import Friedberg_Muchnik_Ordinal_Recursion.EqualCase.Lookup

namespace OrdinalRecursion.EqualCase

@[expose] public section

open Ordinal Order ZFSet High

universe u
variable {β : Ordinal.{u}} {E F : Obj β → Obj β → Prop}
  {D G L U V W Z : Obj β} {A : Obj β → Prop}

def Pass (D L G U V W Z : Obj β) : Prop :=
  (∀ x, Mem x U → Mem x D ∧ (Hit L x ∨ ∃ y, Mem y W ∧ Link L G y x)) ∧
  ∀ x, Mem x V → Cut (projectum β) x → Mem x D ∧ ¬ Hit L x ∧
    ∀ q, Mem q G → Link L G (snd q) x → Mem (snd q) Z

def Pull (E F : Obj β → Obj β → Prop) (U V W Z : Obj β) : Prop :=
  ∃ D L G, Restricted (projectum β) F D L ∧ Restricted (projectum β) E D G ∧
    Pass D L G U V W Z

theorem bounded_pass (h : IsSuccLimit β) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {d l g a b r s : Γ → Obj β} (hd : Term v d) (hl : Term v l) (hg : Term v g)
    (ha : Term v a) (hb : Term v b) (hr : Term v r) (hs : Term v s) :
    Bounded Mem v (fun w => Pass (d w) (l w) (g w) (a w) (b w) (r w) (s w)) := by
  have x := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have m := Bounded.mem (R := Mem) x hd.lift
  have hit := bounded_hit hl.lift x
  have link := bounded_link hl.lift.lift hg.lift.lift y.simple x.lift
  have z := simple_snd y.simple
  have linked := bounded_link hl.lift.lift hg.lift.lift z x.lift
  have no := Bounded.ball hg.lift (linked.implies (z.mem hs.lift.lift.simple))
  exact .conj (.ball ha (m.conj (hit.disj (hr.lift.simple.bex link))))
    (.ball hb ((Bounded.cut h (projectum_le h) x).implies (m.conj (hit.neg.conj no))))

theorem pull_native (h : IsSuccLimit β) (p : Placement F) (e : Presentation E) :
    Native4 Mem (Pull E F) := by
  have f := restriction_native h (projectum_le h) p.native p.total
  have g := restriction_native h (projectum_le h) e.native e.total
  have t := @Term.coord (Obj β) 4
  have D := (Term.last (v := coords (α := Obj β) 4)).lift.lift
  have L := (Term.last (v := Bind (coords (α := Obj β) 4))).lift
  have pass := bounded_pass h D L .last (t 0).lift.lift.lift (t 1).lift.lift.lift
    (t 2).lift.lift.lift (t 3).lift.lift.lift
  exact ((f.apply D L).conj ((g.apply D .last).conj (.matrix pass))).ex.ex.ex

theorem Pull.sound (h : IsSuccLimit β) (eq : sigmaOneCof β = projectum β)
    (p : Placement F) (e : Presentation E) (a : Pull E F U V W Z)
    (b : H Mem A W Z) : H Mem (Encode E F A) U V := by
  obtain ⟨D, L, G, ⟨d, f⟩, ⟨_, g⟩, pos, neg⟩ := a
  have cd : Cut (projectum β) D := eq ▸ d.1
  constructor
  · intro x m
    obtain ⟨dx, mark | ⟨y, my, l⟩⟩ := pos x m
    · exact .inl ((hit_iff cd f dx).mp mark)
    · exact (l.test p e f g).mpr (b.1 y my)
  · intro x m yes
    obtain ⟨dx, off, n⟩ := neg x m (p.cut yes)
    obtain ⟨i, r, y, t, rfl, k, ay⟩ := yes.resolve_left ((hit_iff cd f dx).not.mp off)
    have l := link_of_row h p cd f g t k dx
    obtain ⟨q, mq, rfl⟩ := value_in_graph l
    exact b.2 _ (n q mq l) ay

theorem pull_exists (h : IsSuccLimit β) (eq : sigmaOneCof β = projectum β)
    (p : Placement F) (e : Presentation E) (a : H Mem (Encode E F A) U V) :
    ∃ W Z, Pull E F U V W Z ∧ H Mem A W Z := by
  obtain ⟨D, cd, u, v⟩ := p.supports h a
  have ok : Allowed (projectum β) D := ⟨eq.symm ▸ cd, fun _ m => Cut.of_mem cd m⟩
  obtain ⟨L, f, _⟩ := restriction_total h p.native p.total ok
  obtain ⟨G, g, _⟩ := restriction_total h e.native e.total ok
  obtain ⟨W, w⟩ := support_exists L G U
  obtain ⟨Z, z⟩ := support_exists L G V
  refine ⟨W, Z, ⟨D, L, G, f, g, ?_, ?_⟩, ?_, ?_⟩
  · intro x m
    have dx := u x m
    refine ⟨dx, ?_⟩
    rcases a.1 x m with mark | ⟨i, r, y, t, rfl, k, _⟩
    · exact .inl ((hit_iff cd f.2 dx).mpr mark)
    · have l := link_of_row h p cd f.2 g.2 t k dx
      exact .inr ⟨y, (w y).mpr ⟨_, m, l⟩, l⟩
  · intro x m cx
    have dx := v x m cx
    exact ⟨dx, fun hit => a.2 x m (.inl ((hit_iff cd f.2 dx).mp hit)),
      fun q _ l => (z _).mpr ⟨x, m, l⟩⟩
  · intro y my
    obtain ⟨x, m, l⟩ := (w y).mp my
    exact (l.test p e f.2 g.2).mp (a.1 x m)
  · intro y my
    obtain ⟨x, m, l⟩ := (z y).mp my
    exact (l.test p e f.2 g.2).not.mp (a.2 x m)

end

end OrdinalRecursion.EqualCase
