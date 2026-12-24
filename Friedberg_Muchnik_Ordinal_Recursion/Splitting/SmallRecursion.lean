module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Select
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SmallTests
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CertifiedHistory

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Decision NativeRun OmegaRun

universe u
variable {β : Ordinal.{u}} {P R D G F x y z : Obj β} {A : ObjRel3 β}
  {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {d g : Γ → Obj β}

theorem LocalCollection.Collects.graph (h : IsSuccLimit β) (c : LocalCollection.Collects D)
    {E : Obj β → Obj β → Prop} (n : Native2 Mem E) (t : FunctionalOn E D) :
    ∃ G, Shape D G ∧ ∀ x, Mem x D → ∃ y, RowAt G x y ∧ E x y := by
  obtain ⟨p, b, spec⟩ := n.matrix3 h
  obtain ⟨B, a⟩ := c.rows b (fun x m => by
    obtain ⟨y, r, _⟩ := t x m
    exact ⟨_, (spec x y).mp r⟩)
  obtain ⟨G, e⟩ := Bounded.separate (p := Restriction.Bit p B D)
    (Restriction.bit_bounded b (.param B) (.param D) (.coord 0)) (productObj D B)
  have val {i j} (r : RowAt G i j) : E i j := by
    obtain ⟨_, u, _, v, _, w, _, l, eq⟩ := (e _).mp r
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
    exact (spec i j).mpr ⟨w, l⟩
  refine ⟨G, ⟨B, ?_, fun i m _ _ _ _ r s => (t i m).unique (val r) (val s)⟩, ?_⟩
  · intro z mz
    obtain ⟨_, i, mi, j, mj, _, _, _, eq⟩ := (e z).mp mz
    exact ⟨i, mi, j, mj, eq⟩
  · intro i mi
    obtain ⟨j, mj, w, mw, l⟩ := a i mi
    exact ⟨j, (e _).mpr ⟨ZFSet.pair_mem_prod.mpr ⟨mi, mj⟩, i, mi, j, mj, w, mw, l, rfl⟩,
      (spec i j).mpr ⟨w, l⟩⟩

namespace SmallOrder

def Earlier (P R x y : Obj β) := Mem x P ∧ Mem y P ∧ RowAt R x y

structure Ordered (P R : Obj β) : Prop where
  wf : WellFounded (Earlier P R)
  trans : ∀ x y z, Earlier P R x y → Earlier P R y z → Earlier P R x z
  total : ∀ x y, Mem x P → Mem y P → Earlier P R x y ∨ x = y ∨ Earlier P R y x

noncomputable def prior (h : IsSuccLimit β) (P R x : Obj β) :=
  Long.select h P (fun i => RowAt R i x)

theorem mem_prior {h : IsSuccLimit β} : Mem y (prior h P R x) ↔ Mem y P ∧ RowAt R y x :=
  Long.mem_select h P (.rowAt (.param R) (.coord 0) (.param x))

theorem simple_prior (h : IsSuccLimit β) (P R : Obj β) (m : Term v d) :
    Simple v (fun w => prior h P R (d w)) :=
  Long.simple_select h (P := fun w i => RowAt R i (d w)) (Term.param P).simple
    (.rowAt (.param R) .last m.lift)

def History (h : IsSuccLimit β) (P R : Obj β) (A : ObjRel3 β) (D G : Obj β) : Prop :=
  Table D G (bound G) ∧ ∀ i, Mem i D → ∀ y, Mem y (bound G) → RowAt G i y →
    A i (cut (prior h P R i) G) y

def Value (h : IsSuccLimit β) (P R : Obj β) (A : ObjRel3 β) (x y : Obj β) : Prop :=
  ∃ H, History h P R A (prior h P R x) H ∧ A x H y

theorem history_bounded (h : IsSuccLimit β) (P R : Obj β) (b : Matrix3 A)
    (a : Simple v d) (e : Term v g) :
    Bounded Mem v (fun w => History h P R A (d w) (g w)) := by
  have s := High.unary boundCode e.simple
  have f : Bounded Mem v (fun w => Table (d w) (g w) (bound (g w))) := by
    have c := @Term.coord (Obj β) 3
    refine (table_bounded (c 0) (c 1) (c 2)).subst_simple
      (f := fun w => ![d w, g w, bound (g w)]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases a (fun j => ?_) i
    refine Fin.cases e.simple (fun k => ?_) j
    exact Fin.cases s (fun o => Fin.elim0 o) k
  have x := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have u := simple_cut (simple_prior h P R x.lift) e.lift.lift.simple
  have test : Bounded Mem (Bind (Bind v))
      (fun w => A w.1.2 (cut (prior h P R w.1.2) (g w.1.1)) w.2) := by
    refine Bounded.subst_simple b (f := fun w : (Γ × Obj β) × Obj β =>
      ![w.1.2, cut (prior h P R w.1.2) (g w.1.1), w.2]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases x.lift.simple (fun j => ?_) i
    refine Fin.cases u (fun k => ?_) j
    exact Fin.cases y.simple (fun o => Fin.elim0 o) k
  exact f.conj (a.ball (s.lift.ball ((Bounded.rowAt e.lift.lift x.lift y).implies test)))

theorem value_native (h : IsSuccLimit β) (P R : Obj β) (b : Matrix3 A) :
    Native2 Mem (Value h P R A) := by
  have c := @Term.coord (Obj β) 2
  have p := simple_prior h P R (c 0).lift
  exact (SigmaOne.matrix ((history_bounded h P R b p .last).conj
    (b.apply (c 0).lift .last (c 1).lift))).ex

variable {h : IsSuccLimit β}

theorem History.shape (u : History h P R A D G) : Shape D G := ⟨_, u.1.1, u.1.2.2⟩

theorem History.row (u : History h P R A D G) (r : RowAt G x y) :
    A x (cut (prior h P R x) G) y :=
  u.2 x (u.shape.domain r) y (bound_contains r) r

def Initial (D P R : Obj β) :=
  Included D P ∧ ∀ x, Mem x D → ∀ y, Earlier P R y x → Mem y D

theorem prior_initial (o : Ordered P R) (m : Mem x P) : Initial (prior h P R x) P R := by
  refine ⟨fun _ r => (mem_prior.mp r).1, fun i r j e => ?_⟩
  obtain ⟨a, b⟩ := mem_prior.mp r
  exact mem_prior.mpr ⟨e.1, (o.trans j i x e ⟨a, m, b⟩).2.2⟩

theorem Initial.prev (v : Initial D P R) (m : Mem x D) : Included (prior h P R x) D :=
  fun i r => v.2 x m i ⟨(mem_prior.mp r).1, v.1 x m, (mem_prior.mp r).2⟩

theorem History.restrict (o : Ordered P R) (v : Initial D P R) (u : History h P R A D G)
    (m : Mem x D) :
    History h P R A (prior h P R x) (cut (prior h P R x) G) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro z r
    obtain ⟨i, mi, y, q, rfl⟩ := mem_cut.mp r
    exact ⟨i, mi, y, bound_contains (cut_row.mpr ⟨mi, q⟩), rfl⟩
  · intro i mi
    obtain ⟨y, _, e⟩ := u.1.2.1 i (v.prev m i mi)
    have q := cut_row.mpr ⟨mi, e⟩
    exact ⟨y, bound_contains q, q⟩
  · intro _ _ _ _ _ _ e f
    exact u.shape.unique (cut_row.mp e).2 (cut_row.mp f).2
  · intro i mi y _ r
    have eq : cut (prior h P R i) (cut (prior h P R x) G) = cut (prior h P R i) G :=
      Decision.cut_eq fun j mj _ => cut_row.trans
        (and_iff_right ((prior_initial o (v.1 x m)).prev mi j mj))
    rw [eq]
    exact u.row (cut_row.mp r).2

def Defined (h : IsSuccLimit β) (P R : Obj β) (A : ObjRel3 β) :=
  ∀ i, Mem i P → ∀ H, History h P R A (prior h P R i) H → ∃! y, A i H y

variable (o : Ordered P R) (t : Defined h P R A)
include o t

theorem unique (v : Initial D P R) (f : History h P R A D F) (g : History h P R A D G) :
    F = G := by
  have eq (i) (m : Mem i D) : ∀ y, RowAt F i y ↔ RowAt G i y := by
    induction i using o.wf.induction with
    | h i ih =>
      have e : cut (prior h P R i) F = cut (prior h P R i) G :=
        Decision.cut_eq fun j q => ih j ⟨(mem_prior.mp q).1, v.1 i m, (mem_prior.mp q).2⟩
          (v.prev m j q)
      obtain ⟨y, _, r⟩ := f.1.2.1 i m
      obtain ⟨z, _, s⟩ := g.1.2.1 i m
      have g' := g.row s
      rw [← e] at g'
      obtain rfl := (t i (v.1 i m) _ (f.restrict o v m)).unique (f.row r) g'
      exact fun _ => ⟨fun q => f.shape.unique r q ▸ s, fun q => g.shape.unique s q ▸ r⟩
  apply f.shape.ext g.shape
  intro i y
  by_cases m : Mem i D
  · exact eq i m y
  exact iff_of_false (fun r => m (f.shape.domain r)) (fun s => m (g.shape.domain s))

theorem single (m : Mem x P) (a : Value h P R A x y) (b : Value h P R A x z) : y = z := by
  obtain ⟨G, g, u⟩ := a
  obtain ⟨F, f, v⟩ := b
  obtain rfl := unique o t (prior_initial o m) g f
  exact (t x m G g).unique u v

theorem assemble (c : LocalCollection.Collects P) (b : Matrix3 A)
    (v : Initial D P R) (m : ∀ x, Mem x D → ∃ y, Value h P R A x y) :
    ∃ G, History h P R A D G := by
  have tot : FunctionalOn (Value h P R A) D := by
    intro x d
    obtain ⟨y, a⟩ := m x d
    exact ⟨y, a, fun _ e => single o t (v.1 x d) e a⟩
  obtain ⟨G, sh, rows⟩ := (c.subset v.1).graph h (value_native h P R b) tot
  refine ⟨G, ⟨?_, ?_, fun _ _ _ _ _ _ => sh.unique⟩, ?_⟩
  · obtain ⟨B, l, _⟩ := sh
    intro z r
    obtain ⟨i, mi, y, _, rfl⟩ := l z r
    exact ⟨i, mi, y, bound_contains r, rfl⟩
  · intro i mi
    obtain ⟨y, r, _⟩ := rows i mi
    exact ⟨y, bound_contains r, r⟩
  · intro i mi y _ r
    obtain ⟨z, q, F, f, a⟩ := rows i mi
    obtain rfl := sh.unique r q
    have e : cut (prior h P R i) G = F := by
      rw [← f.1.1.cut_eq]
      apply Decision.cut_eq
      intro j mj w
      obtain ⟨u, l, p⟩ := rows j (v.prev mi j mj)
      obtain ⟨z, _, s⟩ := f.1.2.1 j mj
      have z' : Value h P R A j z :=
        ⟨_, f.restrict o (prior_initial o (v.1 i mi)) mj, f.row s⟩
      obtain rfl := single o t (mem_prior.mp mj).1 p z'
      exact ⟨fun g => sh.unique l g ▸ s, fun g => f.shape.unique s g ▸ l⟩
    rw [e]
    exact a

/-- Bounded recursion on a small well-ordered set gives a unique graph in
Sβ. Only instructions on histories that are reached need to be defined. -/
theorem recursion (pc : projectum β ≤ sigmaOneCof β) (s : Small P) (b : Matrix3 A) :
    (∃! G, History h P R A P G) ∧ Native2 Mem (History h P R A) := by
  have c := Report.collect h pc s
  have total (x) (m : Mem x P) : ∃ y, Value h P R A x y := by
    induction x using o.wf.induction with
    | h x ih =>
      obtain ⟨G, g⟩ := assemble o t c b (prior_initial o m) (fun j r =>
        ih j ⟨(mem_prior.mp r).1, m, (mem_prior.mp r).2⟩ (mem_prior.mp r).1)
      obtain ⟨y, r, _⟩ := t x m G g
      exact ⟨y, G, g, r⟩
  have v : Initial P P R := ⟨fun _ m => m, fun _ _ _ e => e.1⟩
  obtain ⟨G, g⟩ := assemble o t c b v total
  exact ⟨⟨G, g, fun _ f => unique o t v f g⟩,
    .matrix (history_bounded h P R b (Term.coord 0).simple (.coord 1))⟩

end SmallOrder
end OrdinalRecursion.Splitting
