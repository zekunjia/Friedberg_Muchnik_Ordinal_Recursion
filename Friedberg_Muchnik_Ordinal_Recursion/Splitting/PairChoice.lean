module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Matching
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Greedy
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump

@[expose] public section

namespace OrdinalRecursion.Splitting.Matched

open Ordinal Order Eval High NativeRun Greedy Pairing

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {A H R M k x y r : Obj β}

include h l in
theorem proper : projectum β < β := proper_projectum h (l.trans_le (projectum_le h))

noncomputable def carrier := point h (proper h l)

noncomputable def priority : Obj β :=
  ⟨inverseGraph (projectum β), inverseGraph_mem_S h (proper h l)⟩

def Choice (A R M : Obj β) : Prop :=
  Run h (Shares (carrier h l)) A (carrier h l) (priority h l) R M

theorem choice (A : Obj β) : ∃ R M, Choice h l A R M :=
  Regular.selection h l (proper h l) (local_shares (carrier h l)) A (priority h l)

theorem bounded_choice {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a r m : Γ → Obj β}
    (ha : Term v a) (hr : Term v r) (hm : Term v m) :
    Bounded Mem v (fun w => Choice h l (a w) (r w) (m w)) :=
  (local_shares (carrier h l)).bounded_run h ha (.param _) (.param _) hr hm

theorem Choice.subset (m : Choice h l A R M) : M.val ⊆ A.val :=
  fun _ hz => (m.2.1 (objOfMem (y := M) hz) hz).1

theorem Choice.unique {R' M' : Obj β} (m : Choice h l A R M) (n : Choice h l A R' M') :
    R = R' ∧ M = M' := by
  have e := m.1.unique h _ n.1
  subst R'
  exact ⟨rfl, obj_ext (fun _ => (Run.mem_iff h m).trans (Run.mem_iff h n).symm)⟩

theorem priority_at {i j p : Ordinal.{u}} (hi : i < projectum β)
    (hj : j < projectum β) (hp : p < projectum β) :
    RowAt (priority h l) (pair (point h (hi.trans (proper h l)))
      (point h (hj.trans (proper h l)))) (point h (hp.trans (proper h l))) ↔ code i j = p := by
  unfold RowAt Mem
  rw [pair_val, pair_val]
  exact inverseGraph_iff.trans (mem_unpairGraph_pair.trans (and_iff_right hp))

theorem ranks (a : Edges A) : InjectionTable A (carrier h l) (priority h l) := by
  constructor
  · intro e he
    obtain ⟨i, hi, j, hj, b⟩ := a.coordinates he
    have eq : e = pair (point h (hi.trans (proper h l))) (point h (hj.trans (proper h l))) :=
      Subtype.ext b
    subst e
    have c := code_lt_projectum h hi hj
    exact ⟨_, (point_mem h _ _).mpr c, (priority_at h l hi hj c).mpr rfl⟩
  · intro e he d hd i hi j hj ei dj
    obtain ⟨q, hq, y, hy, eq⟩ := a.coordinates he
    obtain ⟨r, hr, z, hz, er⟩ := a.coordinates hd
    obtain ⟨u, hu, rfl⟩ := (cut_iff h (proper h l).le i).mp hi
    obtain ⟨v, hv, rfl⟩ := (cut_iff h (proper h l).le j).mp hj
    have u : e = pair (point h (hq.trans (proper h l))) (point h (hy.trans (proper h l))) :=
      Subtype.ext eq
    have v : d = pair (point h (hr.trans (proper h l))) (point h (hz.trans (proper h l))) :=
      Subtype.ext er
    subst e d
    rw [pair_eq, point_eq, point_eq, point_eq, ← (priority_at h l hq hy hu).mp ei,
      ← (priority_at h l hr hz hv).mp dj, code_inj]

theorem limits {B : Obj β} (a : Edges B) (m : Mem (pair k x) B) :
    Cut (projectum β) k ∧ Cut (projectum β) x :=
  ZFSet.pair_mem_prod.mp (a m)

theorem independent (a : Edges A) (m : Choice h l A R M)
    (u : Mem (pair k x) M) (v : Mem (pair r y) M) (e : k = r ∨ x = y) : k = r ∧ x = y := by
  obtain ⟨hk, hx⟩ := limits a (k := k) (x := x) (m.subset h l u)
  obtain ⟨hr, hy⟩ := limits a (k := r) (x := y) (m.subset h l v)
  exact pair_eq.mp (Run.independent h (proper h l) m (ranks h l a)
    (shares_symm _) u v ⟨k, hk, x, hx, r, hr, y, hy, rfl, rfl, e⟩)

theorem unmatched (a : Edges A) (m : Choice h l A R M)
    (e : Mem (pair k x) A) (bad : ∀ y, ¬ Mem (pair k y) M) :
    ∃ r, Mem r k ∧ Mem (pair r x) M := by
  obtain ⟨hk, hx⟩ := limits a e
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (proper h l).le k).mp hk
  obtain ⟨b, hb, rfl⟩ := (cut_iff h (proper h l).le x).mp hx
  have c := code_lt_projectum h hi hb
  obtain ⟨d, md, j, hj, dj, k, _, x, _, r, _, y, _, eq, rfl, split⟩ :=
    Run.excluded h m (ZFSet.isOrdinal_toZFSet _) (ranks h l a) e
      ((point_mem h _ _).mpr c) ((priority_at h l hi hb c).mpr rfl) (bad _)
  obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
  rcases split with rfl | rfl
  · exact (bad _ md).elim
  have cr := (limits a (k := r) (x := point h (hb.trans (proper h l))) (m.subset h l md)).1
  obtain ⟨s, hs, rfl⟩ := (cut_iff h (proper h l).le r).mp cr
  obtain ⟨u, hu, rfl⟩ := (cut_iff h (c.trans (proper h l)).le j).mp hj
  have lt := ((priority_at h l hs hb (hu.trans c)).mp dj).trans_lt hu
  exact ⟨_, (point_mem h _ _).mpr ((code_strictMono_left _).lt_iff_lt.mp lt), md⟩

end OrdinalRecursion.Splitting.Matched
