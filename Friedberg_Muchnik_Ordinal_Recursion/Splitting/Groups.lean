module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Regular
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Cover
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Bounds

@[expose] public section

namespace OrdinalRecursion.Splitting.Grouping

open Ordinal Order

universe u

variable {β μ δ : Ordinal.{u}}

structure Stable (h : IsSuccLimit β) (μ : Ordinal.{u}) (R : ObjRel3 β)
    (f : Obj β → Obj β) : Prop where
  native : Native3 Mem R
  total : ∀ i, Cut μ i → ∀ s, Cut β s → ∃! y, R i s y
  eventual : ∀ i, Cut μ i → ∃ t < β, ∀ s (hs : s < β), t < s → R i (point h hs) (f i)

def PartialBound (Q : Obj β) : Prop :=
  ∀ F, Native2 Mem F → (∀ x, Mem x Q → ∀ y z, F x y → F x z → y = z) →
    ∃ b < β, ∀ x, Mem x Q → ∀ y, F x y → Cut β y → Cut b y

def UnionBound (β μ : Ordinal.{u}) : Prop :=
  ∀ δ < μ, ∀ (E : Obj β → Obj β → Prop) (R : ObjRel3 β), Native3 Mem R →
    (∀ i, Cut δ i → ∀ s, Cut β s → ∃ D, R i s D) →
    (∀ i, Cut δ i → ∀ s, Cut β s → ∀ D, R i s D → ∀ x, Mem x D ↔ Mem x s ∧ E i x) →
    (∀ i, Cut δ i → ∃ b < β, ∀ x, E i x → Cut b x) →
    ∃ b < β, ∀ i, Cut δ i → ∀ x, E i x → Cut b x

def CofinalDomain (h : IsSuccLimit β) (μ : Ordinal.{u}) :=
  μ ≤ projectum β ∧ ∃ R f, Stable h μ R f ∧
    (∀ i, Cut μ i → ∀ s, Cut β s → ∀ y, R i s y → Cut (projectum β) y) ∧
    ∀ y, Cut (projectum β) y → ∃ i, Cut μ i ∧ Mem y (f i)

noncomputable def length (h : IsSuccLimit β) := sInf {μ | CofinalDomain h μ}

theorem spec (h : IsSuccLimit β) : CofinalDomain h (length h) := by
  apply csInf_mem (s := {μ | CofinalDomain h μ})
  refine ⟨projectum β, le_rfl, fun i _ y => y = i, id, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact .matrix (.eq (.coord 2) (.coord 0))
  · exact fun i _ _ _ => ⟨i, rfl, fun _ t => t⟩
  · exact fun _ _ => ⟨0, h.pos, fun _ _ _ => rfl⟩
  · exact fun _ m _ _ _ e => e.symm ▸ m
  · intro y hy
    obtain ⟨i, j, a, _⟩ := Regular.above h hy hy
    exact ⟨i, j, a⟩

theorem minimum (h : IsSuccLimit β) (s : CofinalDomain h μ) : length h ≤ μ :=
  csInf_le (s := {μ | CofinalDomain h μ}) ⟨0, fun _ _ => zero_le⟩ s

theorem final_cut (h : IsSuccLimit β) {R : ObjRel3 β} {f : Obj β → Obj β}
    (r : Stable h μ R f)
    (c : ∀ i, Cut μ i → ∀ s, Cut β s → ∀ y, R i s y → Cut (projectum β) y)
    {i} (mi : Cut μ i) : Cut (projectum β) (f i) := by
  obtain ⟨t, b, e⟩ := r.eventual i mi
  exact c i mi _ ((cut_point h _).mpr (h.succ_lt b)) _ (e _ (h.succ_lt b) (lt_succ t))

theorem limit (h : IsSuccLimit β) : IsSuccLimit (length h) := by
  obtain ⟨le, R, f, r, c, g⟩ := spec h
  obtain ⟨i, hi, _⟩ := g (zeroObj h) ((cut_point h h.pos).mpr (projectum_limit h).pos)
  obtain ⟨_, lt, _⟩ := (cut_iff h (le.trans (projectum_le h)) i).mp hi
  refine Ordinal.isSuccLimit_iff.mpr ⟨ne_of_gt (zero_le.trans_lt lt),
    isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro a ha
  refine (succ_le_iff.mpr ha).lt_of_ne ?_
  intro e
  have b := le.trans (projectum_le h)
  let k := point h (ha.trans_le b)
  have m : Cut (length h) k := (cut_point h _).mpr ha
  have sub {x : Obj β} (hx : Cut a x) : Cut (length h) x :=
    Ordinal.toZFSet_subset_toZFSet_iff.mpr ha.le hx
  apply (not_le_of_gt ha)
  refine minimum h ⟨ha.le.trans le, R, f, ⟨r.native, fun x u => r.total x (sub u),
    fun x u => r.eventual x (sub u)⟩, fun x u => c x (sub u), ?_⟩
  intro y hy
  obtain ⟨z, hz, ym, km⟩ := Regular.above h hy (final_cut h r c m)
  obtain ⟨x, hx, zm⟩ := g z hz
  obtain ⟨j, hj, rfl⟩ := (cut_iff h b _).mp hx
  have jm : j < a := by
    refine (lt_succ_iff.mp (hj.trans_eq e.symm)).lt_of_ne ?_
    rintro rfl
    exact High.irreflexive _ (Regular.cut_trans hz zm km)
  exact ⟨_, (cut_point h _).mpr jm, Regular.cut_trans (final_cut h r c hx) ym zm⟩

structure Embedding (β : Ordinal.{u}) where
  j : Obj β → Obj β
  native : Native2 Mem (fun x y => j x = y)
  inj : Function.Injective j
  cut : ∀ x, Cut (projectum β) (j x)

namespace Embedding

variable (e : Embedding β)

theorem range_bound (h : IsSuccLimit β) (hc : Collection β)
    {y : Obj β} (cy : Cut (projectum β) y)
    {F : Obj β → Obj β → Prop} (n : Native2 Mem F)
    (u : ∀ x, Mem (e.j x) y → ∀ z w, F x z → F x w → z = w) :
    ∃ B : Obj β, ∀ x, Mem (e.j x) y → ∀ z, F x z → Mem z B := by
  obtain ⟨δ, d, rfl⟩ := (cut_iff h (projectum_le h) _).mp cy
  let R := fun k z => ∃ x, e.j x = k ∧ F x z
  have r : Native2 Mem R := by
    have t := @Term.coord (Obj β) 2
    exact ((e.native.apply .last (t 0).lift).conj (n.apply .last (t 1).lift)).ex
  obtain ⟨I, i⟩ := high_ordinal_trace h d
    (P := fun k => ∃ z, R k z) (r.apply (Term.coord 0).lift .last).ex
  obtain ⟨B, b⟩ := hc R r I (fun k m => ((i k).mpr m).2)
  refine ⟨B, fun x m z f => ?_⟩
  obtain ⟨w, mw, a, eq, t⟩ := b (e.j x) ((i _).mp ⟨m, z, x, rfl, f⟩)
  obtain rfl := e.inj eq
  exact u _ m _ _ t f ▸ mw

theorem source_bound (h : IsSuccLimit β) (hc : Collection β)
    {y : Obj β} (cy : Cut (projectum β) y) :
    ∃ B, ∀ x, Mem (e.j x) y → Mem x B := by
  obtain ⟨B, t⟩ := e.range_bound h hc cy (F := Eq)
    (.matrix (.eq (.coord 0) (.coord 1))) (fun _ _ _ _ a b => a.symm.trans b)
  exact ⟨B, fun x m => t x m x rfl⟩

theorem predicates :
    Native2 Mem (fun x y => Mem (e.j x) y) ∧ Native2 Mem (fun x y => ¬ Mem (e.j x) y) := by
  have t := @Term.coord (Obj β) 2
  have m := Bounded.mem (R := Mem) Term.last (t 1).lift
  have g := e.native.apply (t 0).lift .last
  exact ⟨(g.conj (.matrix m)).ex.congr (fun _ => by simp),
    (g.conj (.matrix m.neg)).ex.congr (fun _ => by simp)⟩

def Section (y D Q : Obj β) := ∀ x, Mem x Q ↔ Mem x D ∧ Mem (e.j x) y

theorem section_native (h : IsSuccLimit β) (hc : Collection β) : Native3 Mem e.Section := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 3
  have a := bounded_forall h hc (t 2) ((SigmaOne.matrix (.mem .last (t 1).lift)).conj
    (e.predicates.1.apply .last (t 0).lift))
  have b := bounded_forall h hc (t 1) ((e.predicates.2.apply .last (t 0).lift).disj
    (.matrix (.mem .last (t 2).lift)))
  refine (a.conj b).congr ?_
  intro w
  constructor
  · rintro ⟨s, r⟩
    exact fun x => ⟨s x, fun ⟨m, p⟩ => (r x m).resolve_left (not_not.mpr p)⟩
  · intro q
    exact ⟨fun x => (q x).mp, fun x m => or_iff_not_imp_left.mpr fun p =>
      (q x).mpr ⟨m, not_not.mp p⟩⟩

theorem section_total (h : IsSuccLimit β) (hc : Collection β) (y D : Obj β) :
    ∃! Q, e.Section y D Q := by
  obtain ⟨Q, q⟩ := trace_of_complement h (P := D)
    (A := fun x => Mem (e.j x) y) (B := fun x => ¬ Mem (e.j x) y) (fun _ n => hc _ n D)
    (e.predicates.1.apply (.coord 0) (.param y)) (e.predicates.2.apply (.coord 0) (.param y))
    fun _ _ => not_not.symm
  exact ⟨Q, fun x => (q x).symm, fun _ s => obj_ext fun x => (s x).trans (q x)⟩

theorem final_exists (h : IsSuccLimit β) (hc : Collection β)
    {y : Obj β} (cy : Cut (projectum β) y) : ∃ Q, ∀ x, Mem x Q ↔ Mem (e.j x) y := by
  obtain ⟨D, b⟩ := e.source_bound h hc cy
  obtain ⟨Q, q, _⟩ := e.section_total h hc y D
  exact ⟨Q, fun x => (q x).trans ⟨And.right, fun m => ⟨b x m, m⟩⟩⟩

theorem partial_bound (h : IsSuccLimit β) (hc : Collection β)
    {y Q : Obj β} (cy : Cut (projectum β) y)
    (q : ∀ x, Mem x Q ↔ Mem (e.j x) y) : PartialBound Q := by
  intro F n u
  obtain ⟨B, b⟩ := e.range_bound h hc cy n fun x m => u x ((q x).mpr m)
  obtain ⟨δ, hd, r⟩ := internal_bound h B
  refine ⟨δ, hd, fun x hx z f c => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (cut_iff h le_rfl z).mp c
  exact (cut_point h _).mpr (r i (b x ((q x).mp hx) _ f))

def At (R : ObjRel3 β) (i s Q : Obj β) : Prop :=
  ∃ y D, R i s y ∧ Stage s D ∧ e.Section y D Q

theorem stable (h : IsSuccLimit β) (hc : Collection β)
    {R : ObjRel3 β} {f g : Obj β → Obj β}
    (r : Stable h μ R f) (a : ∀ i, Cut μ i → ∀ x, Mem x (g i) ↔ Mem (e.j x) (f i)) :
    Stable h μ (e.At R) g := by
  constructor
  · have t := @Term.coord (Obj β) 3
    have y := (Term.last (v := coords (α := Obj β) 3)).lift
    exact ((r.native.apply (t 0).lift.lift (t 1).lift.lift y).conj
      ((SigmaOne.stage (t 1).lift.lift .last).conj
        ((e.section_native h hc).apply y .last (t 2).lift.lift))).ex.ex
  · intro i m s hs
    obtain ⟨t, ht, rfl⟩ := (cut_iff h le_rfl s).mp hs
    obtain ⟨y, yv, yu⟩ := r.total _ m _ hs
    obtain ⟨Q, q, u⟩ := e.section_total h hc y (fine h ht)
    refine ⟨Q, ⟨y, _, yv, (stage_iff h).mpr ⟨t, ht, rfl, rfl⟩, q⟩, ?_⟩
    rintro W ⟨z, D, zv, d, w⟩
    obtain rfl := yu z zv
    obtain ⟨j, _, eq, f⟩ := (stage_iff h).mp d
    obtain rfl := Ordinal.toZFSet_injective eq
    have : D = fine h ht := Subtype.ext f
    subst D
    exact u W w
  · intro i m
    obtain ⟨t, ht, s⟩ := r.eventual _ m
    obtain ⟨b, hb, d⟩ := mem_fine h (g i)
    refine ⟨max t b, max_lt ht hb, fun k hk v =>
      ⟨f i, fine h hk, s k hk ((le_max_left _ _).trans_lt v),
        (stage_iff h).mpr ⟨k, hk, rfl, rfl⟩, fun x => ?_⟩⟩
    have u : Mem (g i) (fine h hk) := C_mono ((le_max_right _ _).trans v.le) d
    exact ⟨fun l => ⟨(C_transitive k).mem_trans l u, (a i m x).mp l⟩,
      fun l => (a i m x).mpr l.2⟩

def Select (h : IsSuccLimit β) (s D y : Obj β) : Prop :=
  ((∃ x, Mem x s ∧ Included D x ∧ e.j x = y) ∧
    ∀ x, Mem x s → ¬ Included D x ∨ ¬ Mem (e.j x) y) ∨
  y = zeroObj h ∧ ∀ x, Mem x s → ¬ Included D x

theorem select_native (h : IsSuccLimit β) (hc : Collection β) :
    Native3 Mem (e.Select h) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 3
  have a := bounded_included (t 1).lift.simple Term.last.simple
  have b := (SigmaOne.matrix a).conj (e.native.apply .last (t 2).lift)
  have c := bounded_forall h hc (t 0) ((SigmaOne.matrix a.neg).disj
    (e.predicates.2.apply .last (t 2).lift))
  exact ((((SigmaOne.matrix (.mem .last (t 0).lift)).conj b).ex).conj c).disj
    (.matrix ((Bounded.eq (t 2) (.param _)).conj (.ball (t 0) a.neg)))

theorem least {P : Obj β → Prop} (p : ∃ x, P x) :
    ∃ x, P x ∧ ∀ z, P z → ¬ Mem (e.j z) (e.j x) :=
  (InvImage.wf (fun x => (e.j x).val) ZFSet.mem_wf).has_min {x | P x} p

theorem select_total (h : IsSuccLimit β) (s D : Obj β) : ∃! y, e.Select h s D y := by
  by_cases a : ∃ x, Mem x s ∧ Included D x
  · obtain ⟨x, ⟨m, i⟩, t⟩ := e.least a
    refine ⟨e.j x, .inl ⟨⟨x, m, i, rfl⟩, fun z k => or_iff_not_imp_left.mpr
      fun p => t z ⟨k, not_not.mp p⟩⟩, ?_⟩
    rintro _ (⟨⟨z, mz, iz, rfl⟩, f⟩ | ⟨_, n⟩)
    · rcases Regular.compare h (e.cut z) (e.cut x) with l | eq | r
      · exact (t z ⟨mz, iz⟩ l).elim
      · exact eq
      · exact ((f x m).elim (fun g => g i) (fun g => g r)).elim
    · exact (n x m i).elim
  · refine ⟨zeroObj h, .inr ⟨rfl, fun z m i => a ⟨z, m, i⟩⟩, ?_⟩
    rintro _ (⟨⟨z, m, i, _⟩, _⟩ | ⟨rfl, _⟩)
    · exact (a ⟨z, m, i⟩).elim
    · rfl

theorem select_cut (h : IsSuccLimit β) {s D y : Obj β} (a : e.Select h s D y) :
    Cut (projectum β) y := by
  rcases a with ⟨⟨x, _, _, rfl⟩, _⟩ | ⟨rfl, _⟩
  · exact e.cut x
  · exact (cut_point h h.pos).mpr (projectum_limit h).pos

theorem select_eventually (h : IsSuccLimit β) {E : Obj β → Prop}
    (b : ∃ d < β, ∀ x, E x → Cut d x) :
    ∃ a, Cut β a ∧ (∀ x, E x → Mem x a) ∧ ∃ t < β, ∀ s (hs : s < β), t < s →
      ∀ D, (∀ x, Mem x D ↔ Mem x (point h hs) ∧ E x) → e.Select h (point h hs) D (e.j a) := by
  obtain ⟨d, hd, b⟩ := b
  let P := fun a => Cut β a ∧ ∀ x, E x → Mem x a
  have p : ∃ x, P x := ⟨point h hd, (cut_point h hd).mpr hd, b⟩
  obtain ⟨a, ⟨c, u⟩, m⟩ := e.least p
  obtain ⟨k, hk, rfl⟩ := (cut_iff h le_rfl _).mp c
  refine ⟨_, c, u, max d k, max_lt hd hk, fun s hs g D q => .inl
    ⟨⟨_, (point_mem h _ _).mpr ((le_max_right d k).trans_lt g),
      fun x l => u x ((q x).mp l).2, rfl⟩, ?_⟩⟩
  intro z l
  refine or_iff_not_imp_left.mpr fun t => m z ⟨?_, ?_⟩
  · exact (Cut.of_mem ((cut_point h hs).mpr hs) l)
  · intro x hx
    exact not_not.mp t x ((q x).mpr ⟨Ordinal.toZFSet_subset_toZFSet_iff.mpr
      ((le_max_left d k).trans g.le) (b x hx), hx⟩)

include e in
theorem union_bound (h : IsSuccLimit β) (hc : Collection β) : UnionBound β (length h) := by
  intro δ lt E R n t r b
  classical
  have a (i) (m : Cut δ i) := e.select_eventually h (E := E i) (b _ m)
  let x := fun i => if m : Cut δ i then (a i m).choose else zeroObj h
  have ok (i) (m : Cut δ i) :
      Cut β (x i) ∧ (∀ z, E i z → Mem z (x i)) ∧
      ∃ u < β, ∀ s (hs : s < β), u < s →
        ∀ D, (∀ z, Mem z D ↔ Mem z (point h hs) ∧ E i z) →
          e.Select h (point h hs) D (e.j (x i)) := by
    simp only [x, dite_eq_left m]
    exact (a i m).choose_spec
  by_contra unbounded
  apply not_le_of_gt lt
  let T := fun i s y => ∃ D, R i s D ∧ e.Select h s D y
  refine minimum h ⟨lt.le.trans (spec h).1, T, fun i => e.j (x i), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have k := @Term.coord (Obj β) 3
    exact ((n.apply (k 0).lift (k 1).lift .last).conj
      ((e.select_native h hc).apply (k 1).lift .last (k 2).lift)).ex
  · intro i m s hs
    obtain ⟨D, d⟩ := t _ m _ hs
    obtain ⟨y, g, u⟩ := e.select_total h s D
    refine ⟨y, ⟨D, d, g⟩, ?_⟩
    rintro z ⟨B, p, q⟩
    have eq : B = D := obj_ext fun k => (r i m s hs B p k).trans (r i m s hs D d k).symm
    exact u z (eq ▸ q)
  · intro i m
    obtain ⟨u, hu, settle⟩ := (ok _ m).2.2
    refine ⟨u, hu, fun s hs l => ?_⟩
    obtain ⟨D, d⟩ := t i m (point h hs) ((cut_point h hs).mpr hs)
    exact ⟨D, d, settle s hs l D (r _ m _ ((cut_point h hs).mpr hs) _ d)⟩
  · exact fun _ _ _ _ _ ⟨_, _, g⟩ => e.select_cut h g
  · intro y cy
    by_contra no
    obtain ⟨w, cw, b, _⟩ := Regular.above h cy cy
    obtain ⟨B, bound⟩ := e.source_bound h hc cw
    obtain ⟨k, hk, s⟩ := internal_bound h B
    apply unbounded
    refine ⟨k, hk, fun i m z g => ?_⟩
    have l : Mem (e.j (x i)) w := by
      rcases Regular.compare h (e.cut (x i)) cy with l | eq | l
      · exact Regular.cut_trans cw l b
      · exact eq.symm ▸ b
      · exact (no ⟨i, m, l⟩).elim
    have d := bound (x i) l
    have u := (ok i m).2.1 z g
    obtain ⟨j, hj, eq⟩ := (cut_iff h le_rfl _).mp (ok i m).1
    rw [eq] at d u
    exact Ordinal.toZFSet_subset_toZFSet_iff.mpr (s j d).le u

end Embedding

/-- Uniformly enumerable groups with eventually constant whole sets of indices.
Every group bounds partial native ordinal functions, and any shorter uniformly
approximated family of bounded sets of stages has bounded union. -/
theorem groups (h : IsSuccLimit β) (hc : sigmaOneCof β = β) :
    ∃ μ, IsSuccLimit μ ∧ μ ≤ projectum β ∧
      ∃ R f, Stable h μ R f ∧ (∀ x, ∃ i, Cut μ i ∧ Mem x (f i)) ∧
        (∀ i, Cut μ i → PartialBound (f i)) ∧ UnionBound β μ := by
  classical
  have k := (collection_iff h).mpr hc
  obtain ⟨j, n, u, c⟩ := projectum_embedding h
  let e : Embedding β := ⟨j, n, u, c⟩
  obtain ⟨l, R, f, r, b, g⟩ := spec h
  have a (i) (m : Cut (length h) i) := e.final_exists h k (final_cut h r b m)
  let F := fun i => if m : Cut (length h) i then (a i m).choose else zeroObj h
  have eq (i) (m : Cut (length h) i) (x) : Mem x (F i) ↔ Mem (e.j x) (f i) := by
    simp only [F, dite_eq_left m]
    exact (a i m).choose_spec x
  refine ⟨length h, limit h, l, e.At R, F, e.stable h k r eq, ?_, ?_, e.union_bound h k⟩
  · intro x
    obtain ⟨i, m, t⟩ := g _ (e.cut x)
    exact ⟨i, m, (eq i m x).mpr t⟩
  · exact fun i m => e.partial_bound h k (final_cut h r b m) (eq i m)

end OrdinalRecursion.Splitting.Grouping
