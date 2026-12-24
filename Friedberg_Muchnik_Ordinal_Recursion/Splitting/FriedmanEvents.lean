module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanDecoder
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanHull

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β : Ordinal.{u}} {X Y : Obj height.{u} → Prop}
  {Q : Obj height.{u} → Obj height → Prop} {F : ObjRel4 height.{u}}

def Low (X : Obj height.{u} → Prop) (Q : Obj height → Obj height → Prop)
    (a D k : Obj height.{u}) : Prop :=
  ∃ G y, Q a G ∧ RowAt G k y ∧ Agrees X D y

def High (X Y : Obj height.{u} → Prop) (F : ObjRel4 height.{u}) (D k : Obj height.{u}) : Prop :=
  ∃ W T, Exact X D W ∧ Exact Y D T ∧ F D W k T

def EntryAt (P : Obj β → Obj β → Prop) (j k : Obj β) : Prop :=
  ∃ D, Graph omegaOne alephL j D ∧ P D k

def up (b : height < β) (x : Obj height.{u}) : Obj β := ⟨x.val, S_mono b.le x.property⟩

noncomputable def base (h : IsSuccLimit β) (b : height < β) : Obj β :=
  ⟨S height, by rw [← C_eq_S limit]; exact (C_mem_S h).mpr b⟩

theorem base_exists (h : IsSuccLimit β) (b : height < β) (p : Obj β → Prop) :
    (∃ x, Mem x (base h b) ∧ p x) ↔ ∃ x, p (up b x) :=
  ⟨fun ⟨x, hx, q⟩ => ⟨⟨x.val, hx⟩, q⟩, fun ⟨x, q⟩ => ⟨up b x, x.property, q⟩⟩

theorem base_all (h : IsSuccLimit β) (b : height < β) (p : Obj β → Prop) :
    (∀ x, Mem x (base h b) → p x) ↔ ∀ x, p (up b x) :=
  ⟨fun q x => q (up b x) x.property, fun q x hx => q ⟨x.val, hx⟩⟩

theorem raised_up (b : height < β) (x y : Obj height.{u}) :
    Raised Q (up b x) (up b y) ↔ Q x y := by
  constructor
  · rintro ⟨x', y', e, f, q⟩
    obtain rfl : x' = x := Subtype.ext e
    obtain rfl : y' = y := Subtype.ext f
    exact q
  · exact fun q => ⟨_, _, rfl, rfl, q⟩

def packed (F : ObjRel4 height.{u}) (z y : Obj height.{u}) : Prop :=
  ∃ D W k T, z = Eval.pair D W ∧ y = Eval.pair k T ∧ F D W k T

theorem packed_native (f : Native4 Mem F) : Native2 Mem (packed F) := by
  let q := coords (α := Obj height.{u}) 2
  have D := (Term.last (v := q)).lift.lift.lift
  have W := (Term.last (v := Bind q)).lift.lift
  have k := (Term.last (v := Bind (Bind q))).lift
  have z := (Term.coord (0 : Fin 2)).lift.lift.lift.lift.simple.eq (D.simple_pair W)
  have y := (Term.coord (1 : Fin 2)).lift.lift.lift.lift.simple.eq (k.simple_pair .last)
  exact ((SigmaOne.matrix z).conj ((SigmaOne.matrix y).conj
    (f.apply D W k .last))).ex.ex.ex.ex

theorem packed_iff (b : height < β) (D W k T : Obj height.{u}) :
    Raised (packed F) (Eval.pair (up b D) (up b W)) (Eval.pair (up b k) (up b T)) ↔
      F D W k T := by
  refine (raised_up b (Eval.pair D W) (Eval.pair k T)).trans ?_
  constructor
  · rintro ⟨_, _, _, _, e, r, f⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp r
    exact f
  · exact fun f => ⟨_, _, _, _, rfl, rfl, f⟩

def AboveLow (h : IsSuccLimit β) (b : height < β) (X : Obj height.{u} → Prop)
    (Q : Obj height → Obj height → Prop) (a D k : Obj β) : Prop :=
  ∃ G, Mem G (base h b) ∧ ∃ y, Mem y (base h b) ∧ Raised Q a G ∧ RowAt G k y ∧
    ∀ x, Mem x (base h b) → Mem x D → (Mem x y ↔ Raised (fun x _ => X x) x x)

def AboveExact (h : IsSuccLimit β) (b : height < β) (X : Obj height.{u} → Prop)
    (D T : Obj β) : Prop :=
  ∀ x, Mem x (base h b) → (Mem x T ↔ Mem x D ∧ Raised (fun x _ => X x) x x)

def AboveHigh (h : IsSuccLimit β) (b : height < β) (X Y : Obj height.{u} → Prop)
    (F : ObjRel4 height.{u}) (D k : Obj β) : Prop :=
  ∃ W, Mem W (base h b) ∧ ∃ T, Mem T (base h b) ∧
    AboveExact h b X D W ∧ AboveExact h b Y D T ∧
      Raised (packed F) (Eval.pair D W) (Eval.pair k T)

theorem above_low (h : IsSuccLimit β) (b : height < β) (a D k : Obj height.{u}) :
    AboveLow h b X Q (up b a) (up b D) (up b k) ↔ Low X Q a D k := by
  unfold AboveLow Low Agrees
  simp only [base_exists, base_all, raised_up]
  rfl

theorem above_high (h : IsSuccLimit β) (b : height < β) (D k : Obj height.{u}) :
    AboveHigh h b X Y F (up b D) (up b k) ↔ High X Y F D k := by
  unfold AboveHigh AboveExact High Exact
  simp only [base_exists, base_all, raised_up, packed_iff]
  rfl

theorem above_entry (b : height < β) {A : Obj β → Obj β → Prop}
    (e : ∀ D k, A (up b D) (up b k) ↔ Q D k) (j k : Obj height.{u}) :
    EntryAt A (up b j) (up b k) ↔ EntryAt Q j k := by
  constructor
  · rintro ⟨D, ⟨i, hi, r, t⟩, a⟩
    have eq : D = up b (segment hi) := Subtype.ext t.symm
    exact ⟨segment hi, ⟨i, hi, r, rfl⟩, (e _ _).mp (eq ▸ a)⟩
  · rintro ⟨D, g, q⟩
    exact ⟨up b D, g, (e _ _).mpr q⟩

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a j D k T : Γ → Obj β}

theorem bounded_low (h : IsSuccLimit β) (b : height < β) (n : Native1 Mem X)
    (q : Native2 Mem Q) (ha : Term v a) (hd : Term v D) (hk : Term v k) :
    Bounded Mem v (fun w => AboveLow h b X Q (a w) (D w) (k w)) := by
  let U := base h b
  have sing : Native2 Mem (fun x _ => X x) := n.apply (.coord 0)
  have check := sing.bounded_raised (v := Bind (Bind (Bind v))) h limit b .last .last
  have y := Term.last (v := Bind v)
  have G := (Term.last (v := v)).lift
  have test := (Bounded.mem .last hd.lift.lift.lift).implies
    (bounded_equiv (Bounded.mem .last y.lift) check)
  have p := q.bounded_raised h limit b ha.lift.lift G
  exact (Term.param U).simple.bex ((Term.param U).simple.bex
    (p.conj ((Bounded.rowAt G hk.lift.lift y).conj (.ball (.param U) test))))

theorem bounded_exact (h : IsSuccLimit β) (b : height < β) (n : Native1 Mem X)
    (hd : Term v D) (ht : Term v T) :
    Bounded Mem v (fun w => AboveExact h b X (D w) (T w)) := by
  have sing : Native2 Mem (fun x _ => X x) := n.apply (.coord 0)
  have check := sing.bounded_raised (v := Bind v) h limit b .last .last
  exact .ball (.param (base h b)) (bounded_equiv (.mem .last ht.lift)
    ((Bounded.mem .last hd.lift).conj check))

theorem bounded_high (h : IsSuccLimit β) (b : height < β) (n : Native1 Mem X)
    (m : Native1 Mem Y) (f : Native4 Mem F) (hd : Term v D) (hk : Term v k) :
    Bounded Mem v (fun w => AboveHigh h b X Y F (D w) (k w)) := by
  let U := base h b
  have W := (Term.last (v := v)).lift
  have test := (packed_native f).bounded_raised h limit b
    (Term.last (v := Bind (Bind v))).lift .last
  have row := (test.subst_last (hk.lift.lift.simple_pair .last).lift).subst_last
    (hd.lift.lift.simple_pair W)
  exact (Term.param U).simple.bex ((Term.param U).simple.bex
    ((bounded_exact h b n hd.lift.lift W).conj ((bounded_exact h b m hd.lift.lift .last).conj row)))

theorem bounded_entryAt (h : IsSuccLimit β) (b : alpha < β) {R : Γ → Obj β → Obj β → Prop}
    (hj : Term v j) (_hk : Term v k)
    (p : Bounded Mem (Bind v) (fun w => R w.1 w.2 (k w.1))) :
    Bounded Mem v (fun w => EntryAt (R w) (j w) (k w)) := by
  apply ((Term.param (point h b)).simple.bex (((enumeration h b).bounded hj.lift .last).conj p)).congr
  intro w
  constructor
  · exact fun ⟨D, _, g, r⟩ => ⟨D, g, r⟩
  · rintro ⟨D, g, r⟩
    obtain ⟨i, hi, _, e⟩ := g
    exact ⟨D, show D.val ∈ alpha.toZFSet by
      rw [← e]
      exact toZFSet_mem_toZFSet_iff.mpr (alephL_lt.mpr hi), ⟨i, hi, by assumption, e⟩, r⟩

end
end OrdinalRecursion.Splitting.Friedman
