module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HighDisplayTables
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartialBound

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval High

universe u
variable {β δ : Ordinal.{u}} {j : Obj β → Obj β} {W J : Obj β → Obj β → Prop}
  {A B x i n m : Obj β} {f : Ordinal.{u} → Ordinal.{u}}

namespace HighDisplay

theorem bound_codes (h : IsSuccLimit β) (a : δ < kappa β) (d : δ < theta β)
    (e : Native2 Mem (fun z k => j z = k)) (c : ∀ z, Cut (projectum β) (j z))
    (n : Native2 Mem (fun i w => ¬ W i w))
    (one : ∀ i w v, W i w → W i v → w = v) :
    ∃ η < projectum β, ∀ i w, Cut δ i → W i w → Cut η (j (pair i w)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let K i k := ∃ w, W i w ∧ j (pair i w) = k
  have t := @Term.coord (Obj β) 2
  have s : StrictGraph Mem W := (SigmaTwo.rejection n).congr fun _ => not_not
  have p : StrictGraph Mem K := ((s.apply (t 0).lift .last).conj
    (code_native e (t 0).lift .last (t 1).lift).strict).ex
  have fn : ∀ i x y, Cut δ i → K i x → K i y → x = y := by
    rintro i _ _ _ ⟨w, r, rfl⟩ ⟨v, q, rfl⟩
    rw [one _ _ _ r q]
  obtain ⟨D, m, g, u⟩ := PartialBound.fill h d p fn (zeroObj h)
  obtain ⟨η, l, b⟩ := Transfinite.bounded_of_total h a g u (by
    rintro i _ _ (⟨_, w, _, rfl⟩ | ⟨_, rfl⟩)
    · exact c _
    · exact (cut_point h _).mpr (projectum_limit h).pos)
  exact ⟨η, l, fun i w v q =>
    b i _ v (.inl ⟨(m i).mpr ⟨v, _, w, q, rfl⟩, w, q, rfl⟩)⟩

def Stage (f : Ordinal.{u} → Ordinal.{u}) (j : Obj β → Obj β)
    (W : Obj β → Obj β → Prop) (n A : Obj β) :=
  ∃ b, Graph (kappa β) f n b ∧ Displayed j W b A

theorem Stage.index (a : Stage f j W n A) : Cut (kappa β) n := by
  obtain ⟨_, ⟨k, l, e, _⟩, _⟩ := a
  exact mem_toZFSet_iff.mpr ⟨k, l, e⟩

theorem Stage.rows (a : Stage f j W n A) (z : Obj β) (m : Mem z A) :
    ∃ i x, z = pair i x := by
  obtain ⟨_, _, g⟩ := a
  obtain ⟨i, w, _, _, _, r⟩ := (g.2 _).mp m
  exact ⟨i, fst w, r⟩

theorem Stage.increasing (p : MonotoneOn f (Set.Iio (kappa β))) (a : Stage f j W n A)
    (d : Stage f j W m B) (v : Mem n m) : Included A B := by
  obtain ⟨b, ⟨k, l, e, r⟩, g⟩ := a
  obtain ⟨c, ⟨q, t, u, s⟩, z⟩ := d
  have le : k < q := toZFSet_mem_toZFSet_iff.mp (by rw [e, u]; exact v)
  have sub : b.val ⊆ c.val := by
    rw [← r, ← s]
    exact toZFSet_subset_toZFSet_iff.mpr (p l t le.le)
  intro y hy
  obtain ⟨i, w, m, o, p, rfl⟩ := (g.2 _).mp hy
  exact (z.2 _).mpr ⟨i, w, sub m, sub o, p, rfl⟩

theorem Stage.at_bound (p : MonotoneOn f (Set.Iio (kappa β))) (a : Stage f j W n A)
    {k : Ordinal.{u}} (l : k < kappa β) (r : ¬ Cut k n)
    (ci : Cut (f k) i) (w) (cw : Cut (f k) (j (pair i w))) (q : W i w) :
    RowAt A i (fst w) := by
  obtain ⟨b, ⟨t, u, e, s⟩, g⟩ := a
  have le : k ≤ t := le_of_not_gt fun z => r (mem_toZFSet_iff.mpr ⟨t, z, e⟩)
  have sub : (f k).toZFSet ⊆ b.val := by
    rw [← s]
    exact toZFSet_subset_toZFSet_iff.mpr (p l u le)
  exact g.row.mpr ⟨sub ci, w, sub cw, q, rfl⟩

theorem for_listing (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (r : StrictGraph Mem J) (l : ListsLevel (theta β) J) :
    ∃ D : HighDisplay h, D.J = J := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨f, g, p, co⟩ := PartialBound.increasing_cofinal h
  obtain ⟨j, e, inj, c⟩ := projectum_embedding h
  obtain ⟨W, nr, ok, ex⟩ := strict_select h r
  have one (i w v) (a : W i w) (b : W i v) := (ex i ⟨_, ok i w a⟩).unique a b
  obtain ⟨graph, u⟩ := displayed h pc e inj nr
  have total : TotalOn (kappa β) (Stage f j W) := by
    intro n m
    obtain ⟨b, a, _⟩ := g.total h n m
    have d : Cut (projectum β) b := by
      obtain ⟨k, y, _, s⟩ := a
      exact mem_toZFSet_iff.mpr ⟨_, g.maps _ y, s⟩
    obtain ⟨A, q, unique⟩ := u b d
    refine ⟨A, ⟨b, a, q⟩, ?_⟩
    rintro B ⟨t, b', z⟩
    exact unique B ((b'.right_unique a) ▸ z)
  have sound (n A i x) (a : Stage f j W n A) (v : RowAt A i x) : J i x := by
    obtain ⟨_, _, m⟩ := a
    obtain ⟨_, w, _, q, rfl⟩ := m.row.mp v
    exact ok _ _ q
  have size (n A) (a : Stage f j W n A) :
      Small A ∧ Small (dom h A) ∧ Small (ran h A) := by
    obtain ⟨b, _, d⟩ := id a
    exact small_of_rows h d.1 a.rows (fun _ _ v => (d.row.mp v).1)
      (fun i x y q t => l.single _ _ _ (sound _ _ _ _ a q) (sound _ _ _ _ a t))
  refine ⟨⟨f, g, p, co, J, r, l, Stage f j W, ?_, total,
    fun _ _ a => a.index, fun _ _ _ a => a.rows _, sound, ?_,
    fun _ _ _ _ => Stage.increasing p, ?_,
    fun n A a => (size n A a).1, fun n A a => (size n A a).2.1,
    fun n A a => (size n A a).2.2, ?_⟩, rfl⟩
  · have t := @Term.coord (Obj β) 2
    exact ((g.strict.apply (t 0).lift .last).conj (graph.apply .last (t 1).lift)).ex
  · rintro n b A i x y ⟨v, a, d⟩ m
    obtain rfl := a.right_unique y
    exact (d.row.mp m).1
  · intro i x w
    obtain ⟨u, q, _⟩ := ex _ ⟨x, w⟩
    obtain rfl := l.single _ _ _ w (ok _ _ q)
    obtain ⟨i', d, ei⟩ := mem_toZFSet_iff.mp (l.domain _ _ w)
    obtain ⟨j', v, ej⟩ := mem_toZFSet_iff.mp (c (pair i u))
    obtain ⟨k, a, t⟩ := co (succ (max i' j')) ((projectum_limit h).succ_lt
      (max_lt (d.trans_le (theta_le h (names h))) v))
    have lt := lt_of_lt_of_le (lt_succ _) t
    obtain ⟨A, s, _⟩ := total _ ((cut_point h (a.trans_le g.dom)).mpr a)
    exact ⟨_, A, s, s.at_bound p a (fun o => (lt_irrefl k) ((cut_point h _).mp o))
      (mem_toZFSet_iff.mpr ⟨_, (le_max_left _ _).trans_lt lt, ei⟩) u
      (mem_toZFSet_iff.mpr ⟨_, (le_max_right _ _).trans_lt lt, ej⟩) q⟩
  · intro δ a d
    obtain ⟨η, b, m⟩ := bound_codes h a d e c nr one
    obtain ⟨k, t, y⟩ := co (max δ η) (max_lt (a.trans_le (kappa_spec h).1) b)
    refine ⟨k, t, fun n A s no i x v w => ?_⟩
    obtain ⟨u, q, _⟩ := ex _ ⟨x, w⟩
    obtain rfl := l.single _ _ _ w (ok _ _ q)
    exact s.at_bound p t no (toZFSet_subset_toZFSet_iff.mpr ((le_max_left _ _).trans y) v)
      u (toZFSet_subset_toZFSet_iff.mpr ((le_max_right _ _).trans y) (m i u v q)) q

end HighDisplay

theorem high_display (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β) :
    Nonempty (HighDisplay h) := by
  obtain ⟨_, J, r, l⟩ := theta_spec h (names h)
  obtain ⟨D, _⟩ := HighDisplay.for_listing h pc r l
  exact ⟨D⟩

end OrdinalRecursion.Splitting
