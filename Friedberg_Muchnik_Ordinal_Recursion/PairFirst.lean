module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBoost

namespace OrdinalRecursion.Issue

@[expose] public section

open Ordinal Order ZFSet Pairing Addresses High

universe u
variable {β κ : Ordinal.{u}} {h : IsSuccLimit β}
  {i W m B k C d e : Obj β} {E : Obj β → Obj β → Prop}
  {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {a b c g x y : Γ → Obj β}

noncomputable def ticket (i W m B : Obj β) : Obj β :=
  Eval.pair i (Eval.pair W (Eval.pair m B))

theorem ticket_inj {j X n A : Obj β} :
    ticket i W m B = ticket j X n A ↔ i = j ∧ W = X ∧ m = n ∧ B = A := by
  simp only [ticket, Eval.pair_eq]

theorem simple_ticket (hi : Simple v a) (hw : Simple v b) (hm : Simple v c) (hb : Simple v g) :
    Simple v (fun w => ticket (a w) (b w) (c w) (g w)) :=
  Eval.simple_pair hi (Eval.simple_pair hw (Eval.simple_pair hm hb))

noncomputable def item (k C i W m B : Obj β) : Obj β := packet k m C i W (ticket i W m B)

theorem simple_item (hk : Simple v x) (hc : Simple v y)
    (hi : Simple v a) (hw : Simple v b) (hm : Simple v c) (hb : Simple v g) :
    Simple v (fun w => item (x w) (y w) (a w) (b w) (c w) (g w)) :=
  Eval.simple_pair hk (Eval.simple_pair hm (Eval.simple_pair hc (Eval.simple_pair hi
    (Eval.simple_pair hw (simple_ticket hi hw hm hb)))))

theorem key_item (k C i W m B : Obj β) : key (item k C i W m B) = k :=
  (fields _ _ _ _ _ _).1
theorem count_item (k C i W m B : Obj β) : count (item k C i W m B) = m :=
  (fields _ _ _ _ _ _).2.1
theorem bound_item (k C i W m B : Obj β) : bound (item k C i W m B) = C :=
  (fields _ _ _ _ _ _).2.2.1
theorem side_item (k C i W m B : Obj β) : side (item k C i W m B) = i :=
  (fields _ _ _ _ _ _).2.2.2.1
theorem request_item (k C i W m B : Obj β) : request (item k C i W m B) = W :=
  (fields _ _ _ _ _ _).2.2.2.2.1
theorem token_item (k C i W m B : Obj β) : token (item k C i W m B) = ticket i W m B :=
  (fields _ _ _ _ _ _).2.2.2.2.2

def Permitted (h : IsSuccLimit β) (κ : Ordinal.{u}) (i W m : Obj β) : Prop :=
  Mem i (Decision.two h) ∧ (∀ y, Mem y W → Domain h κ y) ∧
    Cut (projectum β) m ∧ Mem (zeroObj h) m

def Event (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop) (d : Obj β) : Prop :=
  ∃ k C i W m B, d = item k C i W m B ∧ Permitted h κ i W m ∧
    E k (ticket i W m B) ∧ Boost k m C

theorem bounded_permitted (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (hi : Term v a) (hw : Term v b) (hm : Term v c) :
    Bounded Mem v (fun w => Permitted h κ (a w) (b w) (c w)) :=
  (Bounded.mem hi (.param (Decision.two h))).conj
    ((Bounded.ball hw (bounded_domain h l hk .last)).conj
      ((Bounded.cut h (projectum_le h) hm).conj (.mem (.param (zeroObj h)) hm)))

theorem native_ticket (n : Native2 Mem E) (hk : Term v x)
    (hi : Term v a) (hw : Term v b) (hm : Term v c) (hb : Term v g) :
    SigmaOne Mem v (fun w => E (x w) (ticket (a w) (b w) (c w) (g w))) := by
  have eq := Term.last.simple.eq
    (simple_ticket hi.lift.simple hw.lift.simple hm.lift.simple hb.lift.simple)
  exact ((SigmaOne.matrix eq).conj (n.apply hk.lift .last)).ex.congr (by intro w; simp)

theorem event_native (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β) (p : Presentation E) :
    Native1 Mem (Event h κ E) := by
  have d := @Term.coord (Obj β) 1 0
  have k := (Term.last (v := coords (α := Obj β) 1)).lift.lift.lift.lift.lift
  have C := (Term.last (v := Bind (coords (α := Obj β) 1))).lift.lift.lift.lift
  have i := (Term.last (v := Bind (Bind (coords (α := Obj β) 1)))).lift.lift.lift
  have W := (Term.last (v := Bind (Bind (Bind (coords (α := Obj β) 1))))).lift.lift
  have m := (Term.last (v := Bind (Bind (Bind (Bind (coords (α := Obj β) 1)))))).lift
  have f := simple_item k.simple C.simple i.simple W.simple m.simple Term.last.simple
  have g := d.lift.lift.lift.lift.lift.lift.simple.eq f
  have ok := bounded_permitted h l hk i W m
  have name := native_ticket p.native k i W m .last
  exact ((SigmaOne.matrix g).conj ((SigmaOne.matrix ok).conj
    (name.conj (SigmaOne.matrix (bounded_boost h l k m C))))).ex.ex.ex.ex.ex.ex

theorem event_family (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β) (p : Presentation E) :
    Family h κ (Event h κ E) := by
  refine ⟨event_native h l hk p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨k, C, i, W, m, B, rfl, _, u, f⟩ ⟨a, D, j, X, n, A, rfl, _, v, g⟩ eq
    rw [key_item, key_item] at eq
    subst a
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ticket_inj.mp (p.list.single _ _ _ u v)
    rw [f.unique g]
  · rintro _ ⟨k, C, i, W, m, B, rfl, _, u, _⟩
    rw [key_item]
    exact p.list.domain _ _ u
  · rintro _ ⟨k, C, i, W, m, B, rfl, ok, _⟩
    rw [count_item]
    exact ok.2.2.1
  · rintro _ ⟨k, C, i, W, m, B, rfl, ok, _⟩
    rw [count_item]
    exact ok.2.2.2
  · rintro _ ⟨k, C, i, W, m, B, rfl, ok, _⟩
    rw [request_item]
    exact ok.2.1
  · rintro _ ⟨k, C, i, W, m, B, rfl, _, _, f⟩
    rw [bound_item]
    exact f.cardinal h l
  · rintro _ ⟨k, C, i, W, m, B, rfl, _, _, f⟩ q ⟨u, hu, r⟩
    rw [count_item] at hu
    rw [key_item] at r
    rw [bound_item]
    exact f.bounds h l hu r

theorem event_exists (h : IsSuccLimit β) (l : CofBelow β) (p : Presentation E)
    (ok : Permitted h κ i W m) (B : Obj β) :
    ∃ k C, Event h κ E (item k C i W m B) ∧ E k (ticket i W m B) ∧ Boost k m C := by
  obtain ⟨k, n, _⟩ := p.inverse (ticket i W m B)
  obtain ⟨C, b, _⟩ := boost_exists h l (p.list.domain _ _ n) ok.2.2.1
  exact ⟨k, C, ⟨k, C, i, W, m, B, rfl, ok, n, b⟩, n, b⟩

theorem event_token (p : Presentation E) (s : Event h κ E d) (t : Event h κ E e)
    (eq : token d = token e) : d = e := by
  obtain ⟨k, C, i, W, m, B, rfl, _, u, f⟩ := s
  obtain ⟨a, D, j, X, n, A, rfl, _, v, g⟩ := t
  rw [token_item, token_item] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ticket_inj.mp eq
  obtain rfl := (p.inverse _).unique u v
  rw [f.unique g]

end

end OrdinalRecursion.Issue
