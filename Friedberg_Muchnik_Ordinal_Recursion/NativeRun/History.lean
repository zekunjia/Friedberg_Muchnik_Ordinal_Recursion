module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Binary
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Restriction

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet Decision

universe u
variable {β : Ordinal.{u}}

theorem SigmaOne.forall_below_sigmaOneCof (h : IsSuccLimit β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p : Γ × Obj β → Prop} {d : Γ → Obj β}
    (n : SigmaOne Mem (Bind v) p) (hd : Term v d) :
    SigmaOne Mem v (fun w => Cut (sigmaOneCof β) (d w) ∧ ∀ x, Mem x (d w) → p (w, x)) := by
  obtain ⟨q, b, e⟩ := SigmaOne.packed h n
  have b' : Bounded Mem (Bind (Bind (Bind v)))
      (fun w => q ((w.1.1.1, w.1.2), w.2)) :=
    b.subst (Subst.bind (Subst.bind (s := Bind v) (f := Prod.fst) (fun ht => .var (.prev ht))))
  have test := Bounded.ball hd.lift ((Term.last (v := v)).lift.simple.bex b')
  apply ((SigmaOne.matrix (Bounded.cut h (sigmaOneCof_le h) hd)).conj
    (SigmaOne.matrix test).ex).congr
  intro w
  refine and_congr_right fun hw => ?_
  constructor
  · rintro ⟨B, ok⟩ x hx
    obtain ⟨z, _, hz⟩ := ok x hx
    exact (e (w, x)).mpr ⟨z, hz⟩
  · intro all
    obtain ⟨δ, ht, eq⟩ := mem_toZFSet_iff.mp hw
    have rel : Native2 Mem (fun x z : Obj β => q ((w, x), z)) := by
      refine SigmaOne.matrix (b.subst (f := fun g : Fin 2 → Obj β => ((w, g 0), g 1)) ?_)
      intro t h
      cases h with
      | last => exact .coord 1
      | prev h =>
        cases h with
        | last => exact .coord 0
        | @prev a _ => exact .param (a w)
    have iff (x : Obj β) : Mem x (d w) ↔ Cut δ x := by unfold Mem Cut; rw [eq]
    obtain ⟨B, ok⟩ := proper_native_collection h ht rel
      (fun x hx => (e (w, x)).mp (all x ((iff x).mpr hx)))
    exact ⟨B, fun x hx => ok x ((iff x).mp hx)⟩

namespace NativeRun

variable {A : ObjRel4 β} {D H F x y z : Obj β}

def Shape (D H : Obj β) : Prop :=
  ∃ B, RelationOn D B H ∧ ∀ x, Mem x D → ∀ y, Mem y B → ∀ z, Mem z B →
    RowAt H x y → RowAt H x z → y = z

def Valid (A : ObjRel4 β) (z D H : Obj β) : Prop :=
  Shape D H ∧ Cut (sigmaOneCof β) D ∧ ∀ x, Mem x D → ∃ y, RowAt H x y ∧ A z x (cut x H) y

def Value (A : ObjRel4 β) (z x y : Obj β) : Prop := ∃ H, Valid A z x H ∧ A z x H y

def Single (A : ObjRel4 β) : Prop :=
  ∀ z x H, Valid A z x H → ∀ y a, A z x H y → A z x H a → y = a

def Total (A : ObjRel4 β) : Prop := ∀ z x H, Valid A z x H → ∃ y, A z x H y

theorem Shape.unique (s : Shape D H) {t : Obj β} (r : RowAt H x y) (r' : RowAt H x t) :
    y = t := by
  obtain ⟨B, c, one⟩ := s
  exact one _ (c.row r).1 _ (c.row r).2 _ (c.row r').2 r r'

theorem Shape.domain (s : Shape D H) (r : RowAt H x y) : Mem x D :=
  let ⟨_, c, _⟩ := s
  (c.row r).1

theorem Shape.ext (s : Shape D H) (t : Shape D F)
    (e : ∀ x y, RowAt H x y ↔ RowAt F x y) : H = F := by
  obtain ⟨_, c, _⟩ := s
  obtain ⟨_, d, _⟩ := t
  rw [← c.cut_eq, ← d.cut_eq]
  exact Decision.cut_eq fun x _ => e x

theorem shape_native {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {t g : Γ → Obj β}
    (ht : Term v t) (hg : Term v g) : SigmaOne Mem v (fun w => Shape (t w) (g w)) := by
  have B := Term.last (v := v)
  have x := Term.last (v := Bind v)
  have y := Term.last (v := Bind (Bind v))
  have z := Term.last (v := Bind (Bind (Bind v)))
  have a := Bounded.rowAt hg.lift.lift.lift.lift x.lift.lift y.lift
  have b := Bounded.rowAt hg.lift.lift.lift.lift x.lift.lift z
  exact (SigmaOne.matrix ((bounded_relationOn ht.lift B hg.lift).conj
    (.ball ht.lift (.ball B.lift (.ball B.lift.lift (a.implies (b.implies (.eq y.lift z)))))))).ex

theorem valid_native (h : IsSuccLimit β) (n : Native4 Mem A) : Native3 Mem (Valid A) := by
  have t := @Term.coord (Obj β) 3
  have x := Term.last (v := coords (α := Obj β) 3)
  have y := Term.last (v := Bind (coords (α := Obj β) 3))
  have a : SigmaOne Mem (Bind (Bind (coords 3)))
      (fun w => A (w.1.1 0) w.1.2 (cut w.1.2 (w.1.1 2)) w.2) := by
    refine SigmaOne.subst_simple n
      (f := fun w : ((Fin 3 → Obj β) × Obj β) × Obj β =>
        ![w.1.1 0, w.1.2, cut w.1.2 (w.1.1 2), w.2]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases (t 0).lift.lift.simple (fun j => ?_) i
    refine Fin.cases x.lift.simple (fun k => ?_) j
    refine Fin.cases (simple_cut x.lift.simple (t 2).lift.lift.simple) (fun m => ?_) k
    exact Fin.cases y.simple (fun o => Fin.elim0 o) m
  have localStep := ((SigmaOne.matrix (Bounded.rowAt (t 2).lift.lift x.lift y)).conj a).ex
  exact (shape_native (t 1) (t 2)).conj (localStep.forall_below_sigmaOneCof h (t 1))

theorem value_native (h : IsSuccLimit β) (n : Native4 Mem A) : Native3 Mem (Value A) := by
  have t := @Term.coord (Obj β) 3
  exact (((valid_native h n).apply (t 0).lift (t 1).lift .last).conj
    (n.apply (t 0).lift (t 1).lift .last (t 2).lift)).ex

theorem Valid.restrict (v : Valid A z D H) (hx : Mem x D) :
    Valid A z x (cut x H) := by
  have lt : Cut (sigmaOneCof β) x := (isOrdinal_toZFSet _).isTransitive.mem_trans hx v.2.1
  have ord := (isOrdinal_toZFSet _).mem v.2.1
  have tr := (isOrdinal_toZFSet _).mem lt
  obtain ⟨B, c, _⟩ := v.1
  refine ⟨⟨B, c.cut x, ?_⟩, lt, ?_⟩
  · intro i _ y _ t _ e f
    exact v.1.unique (cut_row.mp e).2 (cut_row.mp f).2
  · intro i hi
    obtain ⟨y, r, e⟩ := v.2.2 i (ord.isTransitive.mem_trans hi hx)
    have eq : cut i (cut x H) = cut i H :=
      Decision.cut_eq fun _ hj _ => cut_row.trans (and_iff_right (tr.isTransitive.mem_trans hj hi))
    exact ⟨y, cut_row.mpr ⟨hi, r⟩, by rwa [eq]⟩

theorem Valid.at (v : Valid A z D H) (r : RowAt H x y) : Value A z x y := by
  have hx := v.1.domain r
  obtain ⟨t, e, a⟩ := v.2.2 x hx
  exact ⟨_, v.restrict hx, v.1.unique e r ▸ a⟩

end NativeRun

end

end OrdinalRecursion
