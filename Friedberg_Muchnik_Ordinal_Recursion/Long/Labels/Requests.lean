module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Events
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Read
public import Friedberg_Muchnik_Ordinal_Recursion.Long.SlotBound

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}

noncomputable def lastSupport (x : Obj β) :=
  snd (snd (snd (snd (snd (snd x)))))

noncomputable def requestKey (k y b q x m a : Obj β) :=
  Eval.pair k (Eval.pair y (Eval.pair b (Eval.pair q (Eval.triple x m a))))

noncomputable def unpackPrep (B : Obj β) : Input β := Input.unpack (snd B)

theorem unpack_prepare (u : Input β) : unpackPrep (prepare h l u) = u := by
  simp only [unpackPrep, prepare, snd_pair, Input.unpack_pack]

namespace Labels

variable (t : Labels h l ρ) (d : Displays h)

def Enabled (u : Input β) (j k y b q x i a : Obj β) : Prop :=
  (u.Archived i a ∧ u.Big a i k x b u.time (t.eventBirth u k y b) j) ∨
    (¬t.Finishes k ∧ a = q)

def OrderFor (u : Input β) (j k y b q x m a i W : Obj β) : Prop :=
  t.Declared u j k y b q x ∧ Mem i (Decision.two h) ∧ i = t.eventSide u k ∧
    ((m = Eval.tag h 0 ∧ W = t.defaultSet u k y b x) ∨
      (m = Eval.tag h 1 ∧ ∃ U, d.ReadSupport l u.display a U ∧
        W = meet U (t.area u k y b x) ∧ t.Enabled u j k y b q x i a))

def Request (B s j i W : Obj β) : Prop :=
  Cut (projectum β) (unpackPrep B).bound ∧
    ∃ e, Mem e (Box 6 (unpackPrep B).bound) ∧ packBox h l 6 e = s ∧
      t.OrderFor d (unpackPrep B) j (field 0 e) (field 1 e) (field 2 e) (field 3 e)
        (field 4 e) (field 5 e) (lastSupport e) i W

def RequestSlot (u : Input β) (j k y b q x i W : Obj β) : Prop :=
  t.Declared u j k y b q x ∧ Mem i (Decision.two h) ∧ i = t.eventSide u k ∧
    (W = t.defaultSet u k y b x ∨ ∃ a U, Mem a u.bound ∧ d.ReadSupport l u.display a U ∧
      W = meet U (t.area u k y b x) ∧ t.Enabled u j k y b q x i a)

section Syntax

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {U : Γ → Input β}
    {J K Y B Q X M A I W : Γ → Obj β}

theorem bounded_enabled (u : Input.SimpleFields v U) (j : Simple v J) (k : Simple v K)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) (x : Simple v X)
    (i : Simple v I) (a : Simple v A) :
    Bounded Mem v (fun w =>
      t.Enabled (U w) (J w) (K w) (Y w) (B w) (Q w) (X w) (I w) (A w)) :=
  ((u.archived i a).conj
    (bounded_bigAt u.big a i k x b u.time (t.simple_eventBirth u k y b) j)).disj
    ((t.bounded_finishes k).neg.conj (a.eq q))

theorem simple_orderFor (u : Input.SimpleFields v U) (j : Simple v J) (k : Simple v K)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) (x : Simple v X)
    (m : Simple v M) (a : Simple v A) (i : Simple v I) (w : Simple v W) :
    SigmaOne Mem v (fun z =>
      t.OrderFor d (U z) (J z) (K z) (Y z) (B z) (Q z) (X z) (M z) (A z) (I z) (W z)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have e := t.bounded_enabled u j k y b q x i a
  have r := t.simple_area u k y b x
  have f := (d.simple_readSupport l u.display.lift a.lift Term.last.simple).conj
    ((SigmaOne.matrix (w.lift.eq (Term.last.simple.meet r.lift))).conj (SigmaOne.matrix e).lift)
  have g := (m.eq (Term.param (Eval.tag h 0)).simple).conj (w.eq (t.simple_defaultSet u k y b x))
  exact (SigmaOne.matrix (t.bounded_declared u j k y b q x)).conj
    ((SigmaOne.matrix (i.mem (Term.param _).simple)).conj
      ((SigmaOne.matrix (i.eq (t.simple_eventSide u k))).conj
        ((SigmaOne.matrix g).disj ((SigmaOne.matrix (m.eq (Term.param _).simple)).conj f.ex))))

theorem request_native : Native5 Mem (t.Request d) := by
  have c := @Term.coord (Obj β) 5
  have u := Input.simple_unpack (simple_snd (c 0).simple)
  have e := (Term.last (v := coords 5) (α := Obj β)).simple
  have a := simple_snd (simple_snd (simple_snd (simple_snd (simple_snd (simple_snd e)))))
  have g := t.simple_orderFor d u.lift (c 2).lift.simple (simple_field 0 e) (simple_field 1 e)
    (simple_field 2 e) (simple_field 3 e) (simple_field 4 e) (simple_field 5 e) a
    (c 3).lift.simple (c 4).lift.simple
  exact (SigmaOne.matrix (simple_cut h (projectum_le h) u.bound)).conj
    (((SigmaOne.matrix (e.mem (simple_box 6 u.bound.lift))).conj
      ((SigmaOne.matrix ((simple_packBox h l 6 e).eq (c 1).lift.simple)).conj g)).ex)

end Syntax

variable {u : Input β} {j k y b q x m a i W i' W' B s : Obj β}

theorem order_unique (p : t.OrderFor d u j k y b q x m a i W)
    (p' : t.OrderFor d u j k y b q x m a i' W') : i = i' ∧ W = W' := by
  refine ⟨p.2.2.1.trans p'.2.2.1.symm, ?_⟩
  rcases p.2.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, V, v, rfl, _⟩ <;>
    rcases p'.2.2.2 with ⟨e, rfl⟩ | ⟨e, U, w, rfl, _⟩
  · rfl
  · simp only [Eval.tag_eq] at e
    contradiction
  · simp only [Eval.tag_eq] at e
    contradiction
  · rw [d.readSupport_unique l v w]

theorem request_unique (p : t.Request d B s j i W) (p' : t.Request d B s j i' W') :
    i = i' ∧ W = W' := by
  obtain ⟨c, e, me, rfl, a⟩ := p
  obtain ⟨_, f, mf, q, b⟩ := p'
  obtain rfl := packBox_inj h l 6 c mf me q
  exact t.order_unique d a b

theorem request_domain (p : t.Request d B s j i W) :
    Mem i (Decision.two h) ∧ ∀ z, Mem z W → Addresses.Domain h (projectum β) z := by
  obtain ⟨_, e, _, _, _, mi, _, g⟩ := p
  refine ⟨mi, ?_⟩
  rcases g with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩
  · exact fun _ => t.default_domain
  · exact fun _ r => t.region_domain (mem_meet.mp r).2

end Labels
end
end OrdinalRecursion.Long
