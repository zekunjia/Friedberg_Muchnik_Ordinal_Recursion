module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CertifiedHistory
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowSelect

@[expose] public section

namespace OrdinalRecursion.Splitting.OmegaRun

open Ordinal Order Decision NativeRun High Eval

universe u
variable {β : Ordinal.{u}} {A : ObjRel3 β} {R : Obj β → Obj β → Prop}
  {D H F x y z : Obj β}

structure Certificates (A : ObjRel3 β) (R : Obj β → Obj β → Prop) : Prop where
  rejection : Native2 Mem (fun i H => ¬ R i H)
  total : TotalOn ω R
  shape : ∀ i H, R i H → Shape i H
  domain : ∀ i H, R i H → Cut ω i
  restrict : ∀ i H j, R i H → Mem j i → R j (cut j H)
  rows : ∀ i H j, R i H → Mem j i → ∃ w, RowAt H j w
  step : ∀ i H j w, R i H → Mem j i → RowAt H j w → A j (cut j H) (fst w)

theorem Certificates.strict (c : Certificates A R) : StrictGraph Mem R :=
  (SigmaTwo.rejection c.rejection).congr fun _ => not_not

theorem Certificates.unique (c : Certificates A R) (u : R D H) (v : R D F) : H = F :=
  (c.total D (c.domain _ _ u)).unique u v

theorem Certificates.coherent (c : Certificates A R) (u : R D H) (v : R x F) (m : Mem x D) :
    cut x H = F :=
  c.unique (c.restrict _ _ _ u m) v

theorem Certificates.agree (c : Certificates A R) (u : R D H) (v : R x F)
    (m : Mem x D) (a : Mem y x) : RowAt H y z ↔ RowAt F y z := by
  rw [← c.coherent u v m, cut_row, and_iff_right a]

theorem Certificates.consistent (c : Certificates A R) (u : R D H) (v : R x F)
    (p : RowAt H y z) {w : Obj β} (q : RowAt F y w) : z = w := by
  have a := c.shape _ _ u
  have b := c.shape _ _ v
  rcases Tame.compare (c.domain _ _ u) (c.domain _ _ v) with m|rfl|m
  · exact b.unique ((c.agree v u m (a.domain p)).2 p) q
  · exact a.unique p (c.unique v u ▸ q)
  · exact a.unique p ((c.agree u v m (b.domain q)).2 q)

theorem certified_run (h : IsSuccLimit β)
    (n : Strict3 Mem A) (t : ∀ i H, Cut ω i → ∃ y, A i H y) :
    ∃ R, Certificates A R := by
  let T := fun x y : Obj β => A (fst x) (snd x) y
  have a : StrictGraph Mem T := by
    have c := @Term.coord (Obj β) 2
    refine SigmaTwo.subst_simple n (f := fun w : Fin 2 → Obj β => ![fst (w 0), snd (w 0), w 1]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases (simple_fst (c 0).simple) (fun j => ?_) i
    refine Fin.cases (simple_snd (c 0).simple) (fun k => ?_) j
    exact Fin.cases (c 1).simple (fun o => Fin.elim0 o) k
  obtain ⟨W, r, d, s⟩ := strict_select h a
  let B := fun i H w => W (pair i H) w
  have e : Native3 Mem (fun i H w => ¬ B i H w) := by
    have c := @Term.coord (Obj β) 3
    refine SigmaOne.subst_simple r (f := fun w : Fin 3 → Obj β => ![pair (w 0) (w 1), w 2]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases (simple_pair (c 0).simple (c 1).simple) (fun j => ?_) i
    exact Fin.cases (c 2).simple (fun k => Fin.elim0 k) j
  have g (i H) (v : History B i H) : ∃! w, B i H w := by
    apply s
    simpa only [T, fst_pair, snd_pair] using t i H v.2.1
  refine ⟨History B, history_rejection h e, histories g h,
    fun _ _ u => u.1, fun _ _ u => u.2.1, fun _ _ _ u m => u.restrict m, ?_, ?_⟩
  · intro i H j u m
    obtain ⟨w, q, _⟩ := u.2.2 j m
    exact ⟨w, q⟩
  · intro i H j w u m p
    have k := d _ _ (u.row m p)
    simpa only [T, fst_pair, snd_pair] using k

theorem certified (h : IsSuccLimit β)
    (n : Strict3 Mem A) (t : ∀ i H, Cut ω i → ∃! y, A i H y) :
    ∃ R : Obj β → Obj β → Prop, Native2 Mem (fun i H => ¬ R i H) ∧ TotalOn ω R ∧
      (∀ i H, R i H → Shape i H ∧ Cut ω i) ∧
      ∀ i H j w, R i H → Mem j i → RowAt H j w →
        R j (cut j H) ∧ A j (cut j H) (fst w) := by
  obtain ⟨R, s⟩ := certified_run h n (fun i H c => (t i H c).exists)
  exact ⟨R, s.rejection, s.total, fun i H v => ⟨s.shape i H v, s.domain i H v⟩,
    fun i H j w v m r => ⟨s.restrict i H j v m, s.step i H j w v m r⟩⟩

end OrdinalRecursion.Splitting.OmegaRun
