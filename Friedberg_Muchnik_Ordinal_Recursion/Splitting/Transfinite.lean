module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TransfiniteHistory

@[expose] public section

namespace OrdinalRecursion.Splitting.Transfinite

open Ordinal Order Decision NativeRun High Eval

universe u
variable {β : Ordinal.{u}} {A : ObjRel3 β} {E R : Obj β → Obj β → Prop}
  {D H F x y z : Obj β}

/-- A row stores its certificate directly when κ ≤ cfΣ₁(β).
Alternatively it stores a name for the certificate below the projectum. -/
def Storage (E : Obj β → Obj β → Prop) : Prop :=
  (kappa β ≤ sigmaOneCof β ∧ E = Eq) ∨ Presentation E

namespace Storage

theorem native (e : Storage E) : Native2 Mem E := by
  rcases e with ⟨_, rfl⟩|p
  · exact .matrix (.eq (.coord 0) (.coord 1))
  · exact p.native

theorem outside (e : Storage E) (h : IsSuccLimit β) :
    Native1 Mem (fun k => ¬ ∃ w, E k w) := by
  rcases e with ⟨_, rfl⟩|p
  · refine .matrix ((Bounded.eq (@Term.coord (Obj β) 1 0) (.coord 0)).neg.congr ?_)
    intro w
    simp
  · refine .matrix ((Bounded.cut h (projectum_le h) (@Term.coord (Obj β) 1 0)).neg.congr ?_)
    intro w
    exact not_congr ⟨fun c => (p.total _ c).exists, fun ⟨z, v⟩ => p.list.domain _ _ v⟩

theorem inverse (e : Storage E) (w : Obj β) : ∃! k, E k w := by
  rcases e with ⟨_, rfl⟩|p
  · exact ⟨_, rfl, fun _ v => v⟩
  · exact p.inverse w

theorem single (e : Storage E) (u : E x y) (v : E x z) : y = z := by
  rcases e with ⟨_, rfl⟩|p
  · exact u.symm.trans v
  · exact p.list.single _ _ _ u v

theorem available (h : IsSuccLimit β) : ∃ E : Obj β → Obj β → Prop, Storage E := by
  rcases le_or_gt (kappa β) (sigmaOneCof β) with l|l
  · exact ⟨Eq, .inl ⟨l, rfl⟩⟩
  · obtain ⟨E, p⟩ := presentation h (l.le.trans (kappa_spec h).1)
    exact ⟨E, .inr p⟩

end Storage

structure Certificates (A : ObjRel3 β) (R : Obj β → Obj β → Prop)
    (E : Obj β → Obj β → Prop := Eq) : Prop where
  storage : Storage E
  rejection : Native2 Mem (fun i H => ¬ R i H)
  total : TotalOn (kappa β) R
  shape : ∀ i H, R i H → Shape i H
  domain : ∀ i H, R i H → Cut (kappa β) i
  restrict : ∀ i H j, R i H → Mem j i → R j (cut j H)
  rows : ∀ i H j, R i H → Mem j i → ∃ w, RowAt H j w
  read : ∀ i H j k, R i H → Mem j i → RowAt H j k →
    ∃ w, E k w ∧ A j (cut j H) (fst w)

theorem Certificates.step (c : Certificates A R) (u : R D H) (m : Mem x D)
    (p : RowAt H x y) : A x (cut x H) (fst y) := by
  obtain ⟨_, rfl, s⟩ := c.read _ _ _ _ u m p
  exact s

theorem Certificates.decoded (c : Certificates A R E) (u : R D H) (m : Mem x D)
    (p : RowAt H x y) (e : E y z) : A x (cut x H) (fst z) := by
  obtain ⟨w, g, s⟩ := c.read _ _ _ _ u m p
  exact c.storage.single g e ▸ s

theorem Certificates.strict (c : Certificates A R E) : StrictGraph Mem R :=
  (SigmaTwo.rejection c.rejection).congr fun _ => not_not

theorem Certificates.unique (c : Certificates A R E) (u : R D H) (v : R D F) : H = F :=
  (c.total D (c.domain _ _ u)).unique u v

theorem Certificates.coherent (c : Certificates A R E) (u : R D H) (v : R x F) (m : Mem x D) :
    cut x H = F :=
  c.unique (c.restrict _ _ _ u m) v

theorem Certificates.agree (c : Certificates A R E) (u : R D H) (v : R x F)
    (m : Mem x D) (a : Mem y x) : RowAt H y z ↔ RowAt F y z := by
  rw [← c.coherent u v m, cut_row, and_iff_right a]

theorem Certificates.consistent (c : Certificates A R E) (u : R D H) (v : R x F)
    (p : RowAt H y z) {w : Obj β} (q : RowAt F y w) : z = w := by
  have a := c.shape _ _ u
  have b := c.shape _ _ v
  rcases Tame.compare (c.domain _ _ u) (c.domain _ _ v) with m|rfl|m
  · exact b.unique ((c.agree v u m (a.domain p)).2 p) q
  · exact a.unique p (c.unique v u ▸ q)
  · exact a.unique p ((c.agree u v m (b.domain q)).2 q)

theorem certified_with (h : IsSuccLimit β) (v : Storage E)
    (n : Strict3 Mem A) (t : ∀ i H, Cut (kappa β) i → ∃ y, A i H y) :
    ∃ R, Certificates A R E := by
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
  let C i H k := ∃ w, E k w ∧ B i H w
  have f : Native3 Mem (fun i H k => ¬ C i H k) := by
    let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
    have c := @Term.coord (Obj β) 3
    have bad := ((v.native.apply (c 2).lift .last).conj (e.apply (c 0).lift (c 1).lift .last)).ex
    apply (((v.outside h).apply (c 2)).disj bad).congr
    intro w
    constructor
    · rintro (no|⟨y, u, q⟩) ⟨z, g, m⟩
      · exact no ⟨z, g⟩
      · have yz := v.single u g
        subst z
        exact q m
    · intro no
      by_cases p : ∃ w', E (w 2) w'
      · obtain ⟨w', u⟩ := p
        exact .inr ⟨w', u, fun m => no ⟨_, u, m⟩⟩
      · exact .inl p
  have g (i H) (u : History C i H) : ∃! k, C i H k := by
    have d : ∃! w, B i H w := by
      apply s
      simpa only [T, fst_pair, snd_pair] using t i H u.2.1
    obtain ⟨w, b, m⟩ := d
    obtain ⟨k, y, z⟩ := v.inverse w
    refine ⟨k, ⟨w, y, b⟩, ?_⟩
    rintro l ⟨p, q, r⟩
    exact z l (m p r ▸ q)
  have p : kappa β ≤ sigmaOneCof β ∨
      ∀ i H k, History C i H → C i H k → Cut (projectum β) k := by
    rcases v with v|v
    · exact .inl v.1
    · right
      rintro i H k _ ⟨w, y, _⟩
      exact v.list.domain k w y
  refine ⟨History C, v, history_rejection h f, histories g f p h,
    fun _ _ u => u.1, fun _ _ u => u.2.1, fun _ _ _ u m => u.restrict m, ?_, ?_⟩
  · intro i H j u m
    obtain ⟨w, q, _⟩ := u.2.2 j m
    exact ⟨w, q⟩
  · intro i H j k u m r
    obtain ⟨y, q, a⟩ := u.2.2 j m
    obtain rfl := u.1.unique r q
    obtain ⟨w, x, z⟩ := a
    exact ⟨w, x, by simpa only [T, fst_pair, snd_pair] using d _ _ z⟩

theorem certified_direct (h : IsSuccLimit β) (l : kappa β ≤ sigmaOneCof β)
    (n : Strict3 Mem A) (t : ∀ i H, Cut (kappa β) i → ∃ y, A i H y) :
    ∃ R, Certificates A R :=
  certified_with h (.inl ⟨l, rfl⟩) n t

theorem certified_named (h : IsSuccLimit β) (e : Presentation E)
    (n : Strict3 Mem A) (t : ∀ i H, Cut (kappa β) i → ∃ y, A i H y) :
    ∃ R, Certificates A R E :=
  certified_with h (.inr e) n t

theorem certified_run (h : IsSuccLimit β)
    (n : Strict3 Mem A) (t : ∀ i H, Cut (kappa β) i → ∃ y, A i H y) :
    ∃ E R, Certificates A R E := by
  obtain ⟨E, v⟩ := Storage.available h
  exact ⟨E, certified_with h v n t⟩

def Entry (R : Obj β → Obj β → Prop) (i k : Obj β) :=
  ∃ j H, R j H ∧ RowAt H i k

def Output (E R : Obj β → Obj β → Prop) (i y : Obj β) :=
  ∃ k w, Entry R i k ∧ E k w ∧ fst w = y

namespace Certificates

theorem entry_strict (c : Certificates A R E) (h : IsSuccLimit β) :
    StrictGraph Mem (Entry R) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have a := @Term.coord (Obj β) 2
  have j := (Term.last (v := coords (α := Obj β) 2)).lift
  have p := (SigmaOne.matrix (Bounded.rowAt .last (a 0).lift.lift (a 1).lift.lift)).strict
  exact ((c.strict.apply j .last).conj p).ex.ex

theorem entry_total (c : Certificates A R E) (h : IsSuccLimit β) : TotalOn (kappa β) (Entry R) := by
  intro i d
  have b := (kappa_spec h).1.trans (projectum_le h)
  obtain ⟨δ, a, rfl⟩ := (cut_iff h b i).1 d
  have s := (kappa_limit h).succ_lt a
  let j := point h (s.trans_le b)
  obtain ⟨H, u, _⟩ := c.total j ((cut_point h _).2 s)
  obtain ⟨k, r⟩ := c.rows _ _ _ u ((point_mem h _ _).2 (lt_succ δ))
  refine ⟨k, ⟨j, H, u, r⟩, ?_⟩
  rintro z ⟨m, F, v, q⟩
  exact c.consistent v u q r

theorem output_strict (c : Certificates A R E) (h : IsSuccLimit β) :
    StrictGraph Mem (Output E R) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have a := @Term.coord (Obj β) 2
  have k := (Term.last (v := coords (α := Obj β) 2)).lift
  have e := (simple_fst Term.last.simple).eq (a 1).lift.lift.simple
  exact (((c.entry_strict h).apply (a 0).lift.lift k).conj
    ((c.storage.native.apply k .last).strict.conj (SigmaOne.matrix e).strict)).ex.ex

theorem output_total (c : Certificates A R E) (h : IsSuccLimit β) :
    TotalOn (kappa β) (Output E R) := by
  intro i d
  obtain ⟨k, p, m⟩ := c.entry_total h i d
  obtain ⟨j, H, v, r⟩ := p
  obtain ⟨w, e, _⟩ := c.read _ _ _ _ v ((c.shape _ _ v).domain r) r
  refine ⟨fst w, ⟨k, w, ⟨j, H, v, r⟩, e, rfl⟩, ?_⟩
  rintro y ⟨l, z, q, u, rfl⟩
  obtain rfl := m l q
  exact congrArg fst (c.storage.single u e)

theorem output_step (c : Certificates A R E) (p : R x H) (q : Output E R x y) : A x H y := by
  obtain ⟨k, w, ⟨j, F, u, r⟩, a, rfl⟩ := q
  have m := (c.shape _ _ u).domain r
  rw [← c.coherent u p m]
  exact c.decoded u m r a

end Certificates
end OrdinalRecursion.Splitting.Transfinite
