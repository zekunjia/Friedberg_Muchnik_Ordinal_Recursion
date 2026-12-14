module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Large
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Ready

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {D : Machine h l E T Rq U} {g : Obj β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : Γ → Obj β}

def Overlap (D : Machine h l E T Rq U) (Rs : ObjRel5 β)
    (z B r i W χ k t y : Obj β) :=
  ∃ X Y, Rs B k r i X ∧ D.Lives z i t Y ∧
    ¬OrderType.LongEnough (meet (meet W X) Y) χ ∧ Mem y X

def Displayed (h : IsSuccLimit β) (l : CofBelow β) (V : ObjRel3 β) (B g y : Obj β) :=
  ∃ k X, Mem k (fst B) ∧ V B k X ∧ InitialPoint h l X g y

def Block (D : Machine h l E T Rq U) (Rs : ObjRel5 β) (V : ObjRel3 β)
    (z H r i W χ t y : Obj β) :=
  (t = zeroObj h ∧ Displayed h l V (prep H) (protect H) y) ∨
    ∃ k, Mem k (fst (prep H)) ∧ Overlap D Rs z (prep H) r i W χ k t y

def Cause (D : Machine h l E T Rq U) (Rs : ObjRel5 β) (V : ObjRel3 β)
    (z H j y t : Obj β) :=
  ∃ r χ i W, Sized h E T H r χ ∧ Rq (prep H) j r i W ∧ Block D Rs V z H r i W χ t y

theorem overlap_test (D : Machine h l E T Rq U) (pg : Programs h Rq Rs V)
    (z : Term v f₁) (B : Simple v f₂) (r : Term v f₃) (i : Term v f₄)
    (W : Term v f₅) (χ : Term v f₆) (k : Term v f₇) (t : Term v f₈) (y : Term v f₉) :
    SigmaOne Mem v (fun w => Overlap D Rs (f₁ w) (f₂ w) (f₃ w) (f₄ w) (f₅ w)
      (f₆ w) (f₇ w) (f₈ w) (f₉ w)) := by
  have X := (Term.last (v := v)).lift
  have Y := Term.last (v := Bind v)
  have rs := Single.native5_simple pg.restraint B.lift.lift k.lift.lift.simple
    r.lift.lift.simple i.lift.lift.simple X.simple
  have live := D.live_map.native.apply z.lift.lift i.lift.lift t.lift.lift Y
  have small := (Simple.longEnough h l
    ((W.lift.lift.simple.meet X.simple).meet Y.simple) χ.lift.lift.simple).neg
  exact (rs.conj (live.conj ((SigmaOne.matrix small).conj (.matrix (.mem y.lift.lift X))))).ex.ex

theorem displayed_test (h : IsSuccLimit β) (l : CofBelow β) (pg : Programs h Rq Rs V)
    (B : Simple v f₁) (g : Simple v f₂) (y : Term v f₃) :
    SigmaOne Mem v (fun w => Displayed h l V (f₁ w) (f₂ w) (f₃ w)) := by
  have k := (Term.last (v := v)).lift
  have X := Term.last (v := Bind v)
  have ix := (simple_fst B.lift.lift).mem_term k
  have showX := pg.display.on_simple B.lift.lift k.simple X.simple
  have p := bounded_initialPoint h l X.simple g.lift.lift y.lift.lift
  exact ((SigmaOne.matrix ix).conj (showX.conj (.matrix p))).ex.ex

theorem block_test (D : Machine h l E T Rq U) (pg : Programs h Rq Rs V)
    (z : Term v f₁) (H : Term v f₂) (r : Term v f₃) (i : Term v f₄)
    (W : Term v f₅) (χ : Term v f₆) (t : Term v f₇) (y : Term v f₈) :
    SigmaOne Mem v (fun w => Block D Rs V (f₁ w) (f₂ w) (f₃ w) (f₄ w) (f₅ w)
      (f₆ w) (f₇ w) (f₈ w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have B := simple_prep H.simple
  have showY := displayed_test h l pg B (simple_protect H.simple) y
  have ij := (simple_fst B.lift).mem_term Term.last
  have restraint := overlap_test D pg z.lift B.lift r.lift i.lift W.lift χ.lift
    .last t.lift y.lift
  exact ((SigmaOne.matrix (Bounded.eq t (.param (zeroObj h)))).conj showY).disj
    ((SigmaOne.matrix ij).conj restraint).ex

theorem cause_native (D : Machine h l E T Rq U) (e : Presentation E)
    (s : RegularScale β T) (pg : Programs h Rq Rs V) :
    Native5 Mem (Cause D Rs V) := by
  have args := @Term.coord (Obj β) 5
  have z := (args 0).lift.lift.lift.lift
  have H := (args 1).lift.lift.lift.lift
  have j := (args 2).lift.lift.lift.lift
  have y := (args 3).lift.lift.lift.lift
  have t := (args 4).lift.lift.lift.lift
  have r := (Term.last (v := (coords (α := Obj β) 5))).lift.lift.lift
  have χ := (Term.last (v := (Bind (coords (α := Obj β) 5)))).lift.lift
  have i := (Term.last (v := (Bind (Bind (coords (α := Obj β) 5))))).lift
  have W := (Term.last (v := (Bind (Bind (Bind (coords (α := Obj β) 5))))))
  have sz := (sized_native h l e s).apply H r χ
  have rq := Single.native5_simple pg.request (simple_prep H.simple)
    j.simple r.simple i.simple W.simple
  exact (sz.conj (rq.conj (block_test D pg z H r i W χ t y))).ex.ex.ex.ex

theorem cause_iff (D : Machine h l E T Rq U) (e : Presentation E)
    (s : RegularScale β T) (pg : Programs h Rq Rs V) (sz : Sized h E T H r χ)
    (hj : Mem j (fst (prep H))) (rq : Rq (prep H) j r i W) :
    Cause D Rs V z H j y t ↔ Block D Rs V z H r i W χ t y := by
  constructor
  · rintro ⟨_, _, _, _, a, p, f⟩
    obtain ⟨rfl, rfl⟩ := sz.unique e s a
    obtain ⟨rfl, rfl⟩ := pg.request_unique _ _ _ _ _ _ _ sz.choose_spec.2.1 hj
      (sz.facts s).1 rq p
    exact f
  · exact fun m => ⟨r, χ, i, W, sz, rq, m⟩

theorem size_at (s : RegularScale β T) (sz : Sized h E T H r χ) :
    Size h l T r (if projectumCof β < theta β then χ else point h (l.proper h)) := by
  by_cases lt : projectumCof β < theta β
  · simp only [Size, lt, ↓reduceIte]
    exact (sz.facts s).2.2.1 lt
  · simp only [Size, lt, ↓reduceIte]

theorem above_cut (s : RegularScale β T) (sz : Sized h E T H r χ) :
    Cut (projectum β) χ := by
  obtain ⟨i, hi, rfl⟩ := (sz.facts s).2.2.2.2.2
  exact (cut_point h _).mpr (s.native.maps _ hi)

theorem large_here (s : RegularScale β T) (sz : Sized h E T H r χ)
    (large : Large h l L T z i r W) (u : L z i t X) :
    OrderType.LongEnough (meet W X) χ := by
  have m := large _ _ _ (size_at s sz) u
  by_cases lt : projectumCof β < theta β
  · simpa only [lt, ↓reduceIte] using m
  · simp only [lt, ↓reduceIte] at m
    exact fun y hy => m y ((isOrdinal_toZFSet _).isTransitive.mem_trans hy (above_cut s sz))

theorem active (p : Setup D Rs V P C)
    (v : C z n G (Eval.quadruple B a b g) w)
    (sz : Sized h E T (Eval.quadruple n G (Eval.quadruple B a b g) w) r χ)
    (hj : Mem j (fst B)) (rq : Rq B j r i W) (hk : Mem k (fst B)) (rs : Rs B k r i X)
    (bad : ¬ Large h l D.Lives T z i r (meet W X)) (m : Mem y X) :
    ∃ t, Cut (sigmaOneCof β) t ∧ Overlap D Rs z B r i W χ k t y := by
  obtain ⟨_, _, pb, _, suf, u, q⟩ := p.valid v
  obtain ⟨hr, stat, _, _, gg, _⟩ := sz.facts p.scale
  rw [protect_key] at gg
  have test : ¬∀ t Y, D.Lives z i t Y →
      OrderType.LongEnough (meet (meet W X) Y)
        (if projectumCof β < theta β then χ else point h (l.proper h)) := by
    intro all
    exact bad fun b t Y size live => by
      rw [(size_exists h l p.scale hr).unique size (size_at p.scale sz)]
      exact all _ _ live
  simp only [not_forall, exists_prop] at test
  obtain ⟨t, Y, live, fail⟩ := test
  by_cases lt : projectumCof β < theta β
  · rw [ite_eq_left lt] at fail
    exact ⟨t, D.live_map.time _ _ _ _ live, X, Y, rs, live, fail, m⟩
  · have le := le_of_not_gt lt
    obtain rfl := stat le
    rw [ite_eq_right lt] at fail
    obtain ⟨i', W', X', t', Y', rq', rs', val, small⟩ :=
      suf.2 le j hj k hk ⟨i, W, X, t, Y, rq, rs, live, fail⟩
    obtain ⟨rfl, rfl⟩ := p.programs.request_unique _ _ _ _ _ _ _ pb hj hr rq rq'
    obtain ⟨_, rfl⟩ := p.programs.restraint_unique _ _ _ _ _ _ _ pb hk hr rs rs'
    obtain ⟨o, ho, eq⟩ := mem_toZFSet_iff.mp (above_cut p.scale sz)
    have ord : χ.val.IsTransitive := by rw [← eq]; exact (isOrdinal_toZFSet o).isTransitive
    have ac := ord.mem_trans (u.mem h l) (ord.mem_trans (q.mem h l) gg)
    exact ⟨t', D.live_map.time _ _ _ _ val, X, Y', rs, val,
      fun yes => small fun x hx => yes x (ord.mem_trans hx ac), m⟩

end

end OrdinalRecursion.Batch
