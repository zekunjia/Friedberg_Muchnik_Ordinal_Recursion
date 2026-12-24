module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanProhibition

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {J : Obj height.{u} → Obj height → Prop} {D P W B A U b r t z : Obj height.{u}}

def Misses (W B : Obj height.{u}) := ∀ z, Mem z W → ¬ Mem z B

def Clear (J : Obj height.{u} → Obj height → Prop) (W : Obj height) :=
  ∀ i B, J i B → Misses W B

/-- By stage b, the prohibitions with time coordinate below b have stabilized. -/
structure DecisionStages (J : Obj height.{u} → Obj height → Prop) : Prop where
  strict : StrictGraph Mem J
  total : TotalOn omegaOne J
  domain : ∀ i B, J i B → Included B (block rows)
  stable : ∀ i B, J i B → ∀ j A, J j A → ∀ r t, Mem t i → RowAt A r t → RowAt B r t

def Forbidden (D : Obj height.{u}) (J : Obj height → Obj height → Prop) (z : Obj height) :=
  Mem z (block rows) ∧ ¬ ∃ W, Mem z W ∧ Closed D W ∧ Clear J W

theorem Closed.clip (w : Closed D W) (cu : Cut alpha U) (cb : Cut omegaOne b) :
    Closed D (restrictTo (productObj U b) W) := by
  intro r hr t ht row v mv s ms e le
  obtain ⟨q,m⟩ := mem_restrictTo.mp row
  obtain ⟨_, _, eq, a, c⟩ := productObj_iff.mp q
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
  obtain ⟨μ, hu, rfl⟩ := (cut_iff limit proper.le U).mp cu
  obtain ⟨δ, hb, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le b).mp cb
  have sub : Mem s (point limit (hb.trans (one_lt_alpha.trans proper))) := by
    obtain ⟨j, hj, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le s).mp ms
    obtain ⟨i, hi, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le t).mp ht
    exact (point_mem limit _ _).mpr ((le_of_not_gt ((point_mem limit _ _).not.mp le)).trans_lt
      ((point_mem limit _ _).mp c))
  exact mem_restrictTo.mpr ⟨productObj_iff.mpr
    ⟨_, _, rfl, (isOrdinal_toZFSet μ).isTransitive.mem_trans mv a, sub⟩,
    w r hr t ht m v mv s ms e le⟩

theorem rectangle_small (cu : Cut alpha U) (cb : Cut omegaOne b) :
    (productObj U b).val ∈ S alpha := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit proper.le U).mp cu
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le b).mp cb
  exact (S_rudClosed _).prod ((toZFSet_mem_S alpha_limit).mpr hi)
    ((toZFSet_mem_S alpha_limit).mpr (hj.trans one_lt_alpha))

theorem inside (cu : Cut alpha U) (cb : Cut omegaOne b)
    (m : Mem z (productObj U b)) : Mem z (block rows) := by
  obtain ⟨r, t, e, mr, mt⟩ := productObj_iff.mp m
  exact productObj_iff.mpr ⟨r, t, e, cu.of_mem mr, cb.of_mem mt⟩

def LocalSafe (D B P z : Obj height.{u}) :=
  ∃ W, Mem W (words P) ∧ Mem z W ∧ Closed D W ∧ Misses W B

theorem local_iff (s : DecisionStages J) (cu : Cut alpha U) (cb : Cut omegaOne b) (stage : J b B)
    (m : Mem z (productObj U b)) :
    LocalSafe D B (productObj U b) z ↔ ¬ Forbidden D J z := by
  have small := rectangle_small cu cb
  constructor
  · rintro ⟨W, w, mz, c, d⟩ ⟨_, no⟩
    refine no ⟨W, mz, c, fun i A j x h y => ?_⟩
    obtain ⟨r, t, rfl, _, mt⟩ := productObj_iff.mp ((mem_words_iff small).mp w x h)
    exact d _ h (s.stable _ _ stage _ _ j r t mt y)
  · intro no
    obtain ⟨W, mz, c, a⟩ := Classical.byContradiction fun bad => no ⟨inside cu cb m, bad⟩
    exact ⟨_, (mem_words_iff small).mpr (fun _ h => (mem_restrictTo.mp h).1),
      mem_restrictTo.mpr ⟨m, mz⟩, c.clip cu cb, fun x h =>
        a _ _ stage x (mem_restrictTo.mp h).2⟩

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {p x q : Γ → Obj height}

theorem bounded_localSafe (hp : Simple v p) (hx : Term v x) (hq : Term v q) :
    Bounded Mem v (fun w => LocalSafe D (q w) (p w) (x w)) :=
  (simple_words hp).bex ((Bounded.mem hx.lift .last).conj
    ((bounded_closed .last).conj (.ball .last (.neg (.mem .last hq.lift.lift)))))

noncomputable def decisions (D B P : Obj height.{u}) :=
  Long.select limit P (fun z => ¬ LocalSafe D B P z)

theorem simple_decisions (hp : Simple v p) (hq : Term v q) :
    Simple v (fun w => decisions D (q w) (p w)) :=
  Long.simple_select limit (P := fun w z => ¬ LocalSafe D (q w) (p w) z) hp
    (bounded_localSafe hp.lift .last hq.lift).neg

theorem decisions_exact (s : DecisionStages J) (cu : Cut alpha U) (cb : Cut omegaOne b) (stage : J b B) :
    Exact (Forbidden D J) (productObj U b) (decisions D B (productObj U b)) := by
  intro z
  rw [decisions, Long.mem_select limit _
    (bounded_localSafe (Term.param (productObj U b)).simple (.coord 0) (.param B)).neg]
  exact and_congr_right fun m =>
    (local_iff s cu cb stage m).not.trans not_not

theorem propagated_matrix (D : Obj height.{u}) (s : DecisionStages J) : Matrix (Forbidden D J) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro U b cu cb
    obtain ⟨B, h, _⟩ := s.total b cb
    exact ⟨_, cu, cb, decisions_exact s cu cb h⟩
  · intro Δ w u b X hu hb hX
    have p := Long.simple_product hu.lift.simple hb.lift.simple
    have z := hX.lift.simple.eq (simple_decisions (D := D) p .last)
    have k := ((s.strict.apply hb.lift .last).conj (SigmaOne.matrix z).strict).ex
    apply ((SigmaOne.matrix (Bounded.cut limit proper.le hu)).strict.conj
      ((SigmaOne.matrix (Bounded.cut limit (one_lt_alpha.trans proper).le hb)).strict.conj k)).congr
    intro c
    constructor
    · rintro ⟨a, d, B, h, e⟩
      change X c = decisions D B (productObj (u c) (b c)) at e
      exact ⟨a, d, e.symm ▸ decisions_exact s a d h⟩
    · rintro ⟨a, d, f⟩
      obtain ⟨B, h, _⟩ := s.total _ d
      exact ⟨a, d, B, h, f.unique (decisions_exact s a d h)⟩

theorem propagated_prohibition (D : Obj height.{u}) (s : DecisionStages J) :
    Prohibition (Forbidden D J) D J := by
  refine ⟨?_, s.strict, s.total, ?_⟩
  · intro U cu W w r cr t ct m v mv a ma e le
    obtain ⟨x,y⟩ := (w _).mp m
    obtain ⟨_, _, q, mr, _⟩ := productObj_iff.mp x
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp q
    have mt : Mem (Eval.pair r t) (block rows) := productObj_iff.mpr ⟨_, _, rfl, cr, ct⟩
    obtain ⟨Z, mz, z, h⟩ := Classical.byContradiction fun bad => y ⟨mt, bad⟩
    obtain ⟨μ, lt, rfl⟩ := (cut_iff limit proper.le U).mp cu
    exact (w _).mpr ⟨productObj_iff.mpr ⟨_, _, rfl,
      (isOrdinal_toZFSet μ).isTransitive.mem_trans mv mr, ma⟩,
      fun no => no.2 ⟨Z, z _ cr _ ct mz v mv a ma e le, z, h⟩⟩
  · exact fun i B b z m => ⟨s.domain i B b z m, fun ⟨_, mx, _, c⟩ => c i B b z mx m⟩

def Correct (F : Obj height.{u} → Prop) (D r : Obj height.{u}) :=
  ∀ v, Mem v r → ∀ t, Mem t time → (RowAt D r (Eval.pair v t) ↔ ¬ F (Eval.pair v t))

theorem Correct.accurate {F : Obj height.{u} → Prop} (c : Correct F D r) : Accurate F D r :=
  fun _ m _ t => (c _ m _ t).mpr

/-- On a row with correct dependencies, propagation adds no new
failure to the whole-row test. -/
theorem row_clear_iff (s : DecisionStages J) (cr : Cut alpha r)
    (c : Correct (Forbidden D J) D r) :
    Success (Forbidden D J) (wholeRow r) ↔ Clear J (wholeRow r) := by
  have p := propagated_prohibition D s
  refine ⟨fun h i B b z m t => h.2 _ m (p.sound _ _ b _ t), ?_⟩
  intro clear
  obtain ⟨W, w⟩ := (propagated_matrix D s).maximum cr
  let Z := (ops limit).union W (wholeRow r)
  have e (x) : Mem x Z ↔ Mem x W ∨ Mem x (wholeRow r) := (ops limit).union_spec _ _ _
  have a : Clear J Z := by
    intro i B b z m n
    rcases (e _).mp m with u | v
    · exact ((w _).mp u).2 (p.sound _ _ b _ n)
    · exact clear _ _ b _ v n
  have closed : Closed D Z := by
    intro u hu t ht m v mv i mi g l
    apply (e _).mpr
    left
    rcases (e _).mp m with u' | u'
    · exact p.closed _ cr W w _ hu _ ht u' v mv i mi g l
    · obtain ⟨t', _, q⟩ := mem_tagSupport.mp u'
      obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp q
      exact (w _).mpr ⟨productObj_iff.mpr ⟨_, _, rfl, mv, mi⟩, (c v mv i mi).mp g⟩
  exact ⟨valid_row cr, fun z m no => no.2 ⟨Z, (e _).mpr (.inr m), closed, a⟩⟩

/-- The closed-word definition satisfies the recursion on the row index.
A failure is either direct or inherited from an earlier row at a time
no later than the time being queried. -/
theorem propagation_iff (s : DecisionStages J) (cr : Cut alpha r) (ct : Cut omegaOne t) :
    Forbidden D J (Eval.pair r t) ↔
      (∃ i B, J i B ∧ RowAt B r t) ∨
      ∃ v u, Mem v r ∧ Mem u time ∧ ¬ Mem t u ∧
        RowAt D r (Eval.pair v u) ∧ Forbidden D J (Eval.pair v u) := by
  have p := propagated_prohibition D s
  constructor
  · intro f
    by_contra bad
    obtain ⟨W, w⟩ := (propagated_matrix D s).maximum cr
    let e := Eval.pair r t
    let Z := (ops limit).union W ((ops limit).singleton e)
    have g (x) : Mem x Z ↔ Mem x W ∨ x = e :=
      ((ops limit).union_spec _ _ _).trans (or_congr_right ((ops limit).singleton_spec _ _))
    have a : Clear J Z := by
      intro i B b z m n
      rcases (g _).mp m with l | l
      · exact ((w _).mp l).2 (p.sound _ _ b _ n)
      · exact bad (.inl ⟨i, B, b, (show Mem e B from l ▸ n)⟩)
    refine f.2 ⟨Z, (g _).mpr (.inr rfl), ?_, a⟩
    intro x hx y hy m v mv u mu d l
    apply (g _).mpr
    left
    rcases (g _).mp m with z | z
    · exact p.closed _ cr W w _ hx _ hy z v mv u mu d l
    · obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp z
      exact (w _).mpr ⟨productObj_iff.mpr ⟨_, _, rfl, mv, mu⟩,
        fun q => bad (.inr ⟨v, u, mv, mu, l, d, q⟩)⟩
  · rintro (⟨i, B, b, h⟩ | ⟨v, u, mv, mu, l, d, f⟩)
    · exact p.sound i B b _ h
    · exact ⟨productObj_iff.mpr ⟨_, _, rfl, cr, ct⟩,
        fun ⟨W, m, c, a⟩ => f.2 ⟨W, c r cr t ct m v mv u mu d l, c, a⟩⟩

end
end OrdinalRecursion.Splitting.Friedman
