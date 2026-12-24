module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Products

@[expose] public section

namespace OrdinalRecursion.Splitting.BlockCover

open Ordinal Order ZFSet RudExpr

universe u
variable {γ β : Ordinal.{u}} {a b : ZFSet.{u}} {n : ℕ} {P Q : ZFSet.{u} → Prop}

def first : RudExpr 2 := .overPairs (.sing (.var 1)) (.var 1)
def second : RudExpr 2 := .overPairs (.sing (.var 1)) (.var 0)

theorem first_eq (x y T : ZFSet.{u}) : first.eval ![T, ZFSet.pair x y] = x := by
  ext
  simp [first, mem_overPairs, eval, eval_sing, pair_inj]

theorem second_eq (x y T : ZFSet.{u}) : second.eval ![T, ZFSet.pair x y] = y := by
  ext
  simp [second, mem_overPairs, eval, eval_sing, pair_inj]

def sub (e f : RudExpr 2) : RudExpr 2 := .comp e ![.var 0, f]

theorem sub_eq (e f : RudExpr 2) (x T : ZFSet.{u}) :
    (sub e f).eval ![T, x] = e.eval ![T, f.eval ![T, x]] := by
  rw [sub, eval]
  congr 1
  funext i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> rfl

def Covered (γ : Ordinal.{u}) (P : ZFSet.{u} → Prop) :=
  ∃ e : RudExpr 2, ∀ x, P x → ∃ y ∈ S γ, e.eval ![S γ, y] = x

theorem Covered.weaken (e : Covered γ P) (h : ∀ x, Q x → P x) : Covered γ Q := by
  obtain ⟨e, p⟩ := e
  exact ⟨e, fun x hx => p x (h x hx)⟩

theorem Covered.disj (l : IsSuccLimit γ) (p : Covered γ P) (q : Covered γ Q) :
    Covered γ (fun x => P x ∨ Q x) := by
  obtain ⟨e, pe⟩ := p
  obtain ⟨d, pd⟩ := q
  let tag : RudExpr 2 := .diff (.var 1) (.var 1)
  let t := RudExpr.join (ifEq first tag (sub e second)) (ifEq first tag.sing (sub d second))
  have zero (x : ZFSet.{u}) : tag.eval ![S γ, x] = ∅ := by
    ext
    simp [tag, eval]
  have o := empty_mem_S l
  have ne : (∅ : ZFSet.{u}) ≠ {∅} := by intro e; have a : (∅ : ZFSet.{u}) ∈ {∅} := mem_singleton.mpr rfl; rw [← e] at a; exact notMem_empty _ a
  refine ⟨t, fun x hx => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := pe x hx
    refine ⟨_, pair_mem_S o hy, ?_⟩
    ext
    simp [t, mem_ifEq, first_eq, zero, sub_eq, second_eq, ne]
  · obtain ⟨y, hy, rfl⟩ := pd x hx
    refine ⟨_, pair_mem_S ((S_rudClosed γ).singleton o) hy, ?_⟩
    ext
    simp [t, mem_ifEq, first_eq, zero, sub_eq, second_eq, Ne.symm ne]

theorem tuple (l : IsSuccLimit γ) (p : Fin n → ZFSet.{u} → Prop)
    (v : ∀ i, Covered γ (p i)) :
    ∃ d : Fin n → RudExpr 2, ∀ x : Fin n → ZFSet.{u}, (∀ i, p i (x i)) →
      ∃ u ∈ S γ, ∀ i, (d i).eval ![S γ, u] = x i := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun _ _ => ⟨_, empty_mem_S l, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := v 0
    obtain ⟨d, hd⟩ := ih (fun i => p i.succ) (fun i => v i.succ)
    refine ⟨Fin.cons (sub a first) (fun i => sub (d i) second), fun x hx => ?_⟩
    obtain ⟨z, hz, ez⟩ := ha _ (hx 0)
    obtain ⟨u, hu, eu⟩ := hd (fun i => x i.succ) (fun i => hx i.succ)
    refine ⟨_, pair_mem_S hz hu, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp [sub_eq, first_eq, ez]
    | succ i => simp [sub_eq, second_eq, eu]

def Range (e : RudExpr n) (p : Fin n → ZFSet.{u} → Prop) (x : ZFSet.{u}) :=
  ∃ v, (∀ i, p i (v i)) ∧ e.eval v = x

theorem image (l : IsSuccLimit γ) (p : Fin n → ZFSet.{u} → Prop)
    (v : ∀ i, Covered γ (p i)) (e : RudExpr n) : Covered γ (Range e p) := by
  obtain ⟨d, hd⟩ := tuple l p v
  refine ⟨.comp e d, fun x ⟨w, hw, eq⟩ => ?_⟩
  obtain ⟨u, hu, eu⟩ := hd w hw
  exact ⟨u, hu, (congrArg e.eval (funext eu)).trans eq⟩

def Down (P : ZFSet.{u} → Prop) (x : ZFSet.{u}) := ∃ y, P y ∧ x ∈ y

def CoveredTo (γ : Ordinal.{u}) (P : ZFSet.{u} → Prop) : ℕ → Prop
  | 0 => Covered γ P
  | n+1 => CoveredTo γ (Down P) n

def All (γ : Ordinal.{u}) (P : ZFSet.{u} → Prop) := ∀ n, CoveredTo γ P n

theorem All.weaken (p : All γ P) (h : ∀ x, Q x → P x) : All γ Q := by
  intro n
  specialize p n
  induction n generalizing P Q with
  | zero => exact Covered.weaken p h
  | succ n ih =>
    exact ih (P := Down P) (Q := Down Q) (fun _ ⟨a, ha, m⟩ => ⟨a, h a ha, m⟩) p

theorem All.disj (l : IsSuccLimit γ) (p : All γ P) (q : All γ Q) :
    All γ (fun x => P x ∨ Q x) := by
  intro n
  have m := p n
  have r := q n
  clear p q
  induction n generalizing P Q with
  | zero => exact Covered.disj l m r
  | succ n ih =>
    have a : Down (fun x => P x ∨ Q x) = fun x => Down P x ∨ Down Q x := by
      funext x
      apply propext
      constructor
      · rintro ⟨y, py|qy, e⟩
        · exact .inl ⟨y, py, e⟩
        · exact .inr ⟨y, qy, e⟩
      · rintro (⟨y, py, e⟩ | ⟨y, qy, e⟩)
        · exact ⟨y, .inl py, e⟩
        · exact ⟨y, .inr qy, e⟩
    rw [CoveredTo, a]
    exact ih (P := Down P) (Q := Down Q) m r

theorem All.down (p : All γ P) : All γ (Down P) := fun n => p (n+1)

theorem all_image (l : IsSuccLimit γ) (p : Fin n → ZFSet.{u} → Prop)
    (v : ∀ i, All γ (p i)) (e : RudExpr n) : All γ (Range e p) := by
  induction e with
  | var i =>
    apply (v i).weaken
    rintro x ⟨w, hw, rfl⟩
    exact hw i
  | upair a b ha hb =>
    intro n
    cases n with
    | zero => exact image l p (fun i => v i 0) _
    | succ n =>
      refine (((ha p v).disj l (hb p v)).weaken (Q := Down (Range (.upair a b) p)) ?_) n
      rintro x ⟨_, ⟨w, hw, rfl⟩, m⟩
      rw [eval, mem_pair] at m
      exact m.imp (fun e => ⟨w, hw, e.symm⟩) (fun e => ⟨w, hw, e.symm⟩)
  | diff a b ha _ =>
    intro n
    cases n with
    | zero => exact image l p (fun i => v i 0) _
    | succ n =>
      refine ((ha p v).down.weaken (Q := Down (Range (.diff a b) p)) ?_) n
      rintro x ⟨_, ⟨w, hw, rfl⟩, m⟩
      rw [eval, mem_sdiff] at m
      exact ⟨_, ⟨w, hw, rfl⟩, m.1⟩
  | comp e args he h =>
    refine (he (fun i => Range (args i) p) (fun i => h i p v)).weaken ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, fun i => ⟨w, hw, rfl⟩, rfl⟩
  | bUnion a g ha hg =>
    intro n
    cases n with
    | zero => exact image l p (fun i => v i 0) _
    | succ n =>
      let q := Fin.cons (α := fun _ => ZFSet.{u} → Prop) (Down (Range a p)) p
      have vq : ∀ i, All γ (q i) := by
        intro i
        cases i using Fin.cases with
        | zero => exact (ha p v).down
        | succ i => exact v i
      refine ((hg q vq).down.weaken (Q := Down (Range (.bUnion a g) p)) ?_) n
      rintro x ⟨_, ⟨w, hw, rfl⟩, m⟩
      obtain ⟨z, hz, e⟩ := mem_eval_bUnion.1 m
      refine ⟨_, ⟨Fin.cons z w, ?_, rfl⟩, e⟩
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨_, ⟨w, hw, rfl⟩, hz⟩
      | succ i => exact hw i

theorem coded (l : IsSuccLimit γ) (m : a ∈ rudClosure (S γ ∪ {S γ})) :
    Covered γ (fun x => x ∈ a) := by
  let p := fun y => All γ (fun x => x = y)
  have all : All γ (fun x => x ∈ S γ) := by
    intro n
    induction n with
    | zero => exact ⟨.var 1, fun x hx => ⟨_, hx, rfl⟩⟩
    | succ n ih =>
      have aux (P Q : ZFSet.{u} → Prop) (e : ∀ z, Q z → P z) (k : ℕ) :
          CoveredTo γ P k → CoveredTo γ Q k := by
        induction k generalizing P Q with
        | zero => exact fun h => Covered.weaken h e
        | succ k ih =>
          exact ih (Down P) (Down Q) (fun _ ⟨a, ha, b⟩ => ⟨a, e a ha, b⟩)
      exact aux _ (Down (fun x => x ∈ S γ))
        (fun _ ⟨_, hy, h⟩ => (S_transitive γ).mem_trans h hy) n ih
  have pa : p a := by
    apply rudClosure_induction (P := p) m
    · intro y hy
      rcases mem_union.mp hy with b|b
      · exact all.weaken (fun _ e => e ▸ b)
      rw [mem_singleton.mp b]
      intro n
      cases n with
      | zero => exact ⟨.var 0, fun _ e => ⟨_, empty_mem_S l, e.symm⟩⟩
      | succ n =>
        exact (all.weaken (Q := Down (fun x => x = S γ)) (fun x ⟨_, e, b⟩ => e ▸ b)) n
    · intro n e v _ ih
      exact (all_image l (fun i x => x = v i) ih e).weaken (fun x ex => ⟨v, fun _ => rfl, ex.symm⟩)
  exact Covered.weaken (pa 1 : Covered γ (Down (fun x => x = a))) (fun _ h => ⟨a, rfl, h⟩)

noncomputable def level (h : IsSuccLimit β) (l : IsSuccLimit γ) (b : γ < β) : Obj β :=
  ⟨S γ, by rw [← C_eq_S l]; exact (C_mem_S h).2 b⟩

noncomputable def order (h : IsSuccLimit β) (b : γ < β) : Obj β :=
  ⟨OrderCode.graph γ, OrderCode.graph_mem_S h b⟩

theorem least (h : IsSuccLimit β) (l : IsSuccLimit γ) (b : γ < β)
    (p : Obj β → Prop) (ne : ∃ x, Mem x (level h l b) ∧ p x) :
    ∃ x, Mem x (level h l b) ∧ p x ∧
      ∀ y, Mem y (level h l b) → p y → RowAt (order h b) x y := by
  let q (z : ZFSet.{u}) := ∃ x, z = x.val ∧ p x
  obtain ⟨z, m, hz⟩ := ne
  obtain ⟨_, v, ⟨x, rfl, a⟩, e⟩ := (OrderCode.graph_ordered γ).least q
    ⟨z.val, (OrderCode.mem_domain_iff l).mpr m, z, rfl, hz⟩
  exact ⟨_, (OrderCode.mem_domain_iff l).mp v, a, fun y hy py =>
    e _ ((OrderCode.mem_domain_iff l).mpr hy) ⟨y, rfl, py⟩⟩

theorem inject (h : IsSuccLimit β) (l : IsSuccLimit γ) (b : γ < β) (eq : γ + ω = β)
    (P : Obj β) : ∃ I, InjectionTable P (level h l b) I := by
  have mem : P.val ∈ rudClosure (S γ ∪ {S γ}) := by
    rw [← OrderCode.domain_eq_S l, ← OrderCode.domain_add_omega0, eq, OrderCode.domain_eq_S h]
    exact P.property
  obtain ⟨d, v⟩ := coded l mem
  let T := level h l b
  let R := order h b
  let f := fun x : Obj β => d.evalObj ![T, x]
  have read (x : Obj β) : (f x).val = d.eval ![S γ, x.val] := by
    apply congrArg d.eval
    funext i
    have u : i = 0 ∨ i = 1 := by omega
    rcases u with rfl|rfl <;> rfl
  have simple {Γ : Type (u+1)} {s : Scope Γ (Obj β)} {x : Γ → Obj β} (t : Term s x) :
      Simple s (fun w => f (x w)) := by
    apply d.simple (a := fun w => ![T, x w])
    intro i
    have u : i = 0 ∨ i = 1 := by omega
    rcases u with rfl|rfl
    · exact (Term.param T).simple
    · exact t.simple
  let pick (x y : Obj β) := f y = x ∧ ∀ z, Mem z T → f z = x → RowAt R y z
  let q (r : Obj β) := ∃ x, Mem x P ∧ ∃ y, Mem y T ∧ r = Eval.pair x y ∧ pick x y
  have a : Bounded Mem (coords 1) (fun w => q (w 0)) := by
    have r := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    have y := Term.last (v := Bind (coords (α := Obj β) 1))
    exact (Term.param P).simple.bex ((Term.param T).simple.bex
      ((r.lift.lift.simple.eq (x.lift.simple_pair y)).conj
        (((simple y).eq x.lift.simple).conj
        (.ball (.param T) (((simple .last).eq x.lift.lift.simple).implies
          (.rowAt (.param R) y.lift .last))))))
  obtain ⟨I, e⟩ := a.separate (p := q) (productObj P T)
  have row (x y) (hx : Mem x P) (hy : Mem y T) : RowAt I x y ↔ pick x y := by
    rw [RowAt, e]
    constructor
    · rintro ⟨_, x', _, y', _, eq, z⟩
      obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
      exact z
    · exact fun r => ⟨productObj_iff.mpr ⟨x, y, rfl, hx, hy⟩, x, hx, y, hy, rfl, r⟩
  refine ⟨I, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, ez⟩ := v x.val hx
    let y := objOfMem (y := T) hz
    obtain ⟨a, ha, eq, r⟩ := least h l b (fun k => f k = x)
      ⟨y, hz, Subtype.ext ((read y).trans ez)⟩
    exact ⟨a, ha, (row x a hx ha).2 ⟨eq, r⟩⟩
  · intro x hx y hy u hu w hw r t
    obtain ⟨m, s⟩ := (row _ _ hx hu).1 r
    obtain ⟨n, k⟩ := (row _ _ hy hw).1 t
    constructor
    · rintro rfl
      exact Subtype.ext ((OrderCode.graph_ordered γ).antisymm (s _ hw n) (k _ hu m))
    · rintro rfl
      exact m.symm.trans n

end OrdinalRecursion.Splitting.BlockCover
