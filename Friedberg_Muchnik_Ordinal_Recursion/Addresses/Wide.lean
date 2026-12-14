module

public import Friedberg_Muchnik_Ordinal_Recursion.Addresses.Sections
public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Cardinal

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet Pairing OrderType

universe u
variable {β κ χ ρ : Ordinal.{u}} {X y z a b r s x t : Obj β}

theorem Pairing.Reads.determines (e : Reads ρ x a b) (f : Reads ρ x r s) :
    a = r ∧ b = s := by
  obtain ⟨i, _, eq, u, v⟩ := e
  obtain ⟨j, _, et, w, g⟩ := f
  obtain rfl := toZFSet_injective (eq.trans et.symm)
  exact ⟨Subtype.ext (u.symm.trans w), Subtype.ext (v.symm.trans g)⟩

theorem Pairing.Reads.unique (e : Reads ρ x a b) (f : Reads ρ y a b) : x = y := by
  obtain ⟨i, _, eq, u, v⟩ := e
  obtain ⟨j, _, et, w, g⟩ := f
  have ij : i = j := by
    exact (code_unpair i).symm.trans ((congrArg₂ Pairing.code
      (toZFSet_injective (u.trans w.symm))
      (toZFSet_injective (v.trans g.symm))).trans (code_unpair j))
  exact Subtype.ext (eq.symm.trans ((congrArg toZFSet ij).trans et))

theorem Pairing.reads_point (h : IsSuccLimit β) {i j k : Ordinal.{u}}
    (hi : i < β) (hj : j < β) (hk : k < β) :
    Reads ρ (point h hi) (point h hj) (point h hk) ↔ i < ρ ∧ Pairing.code j k = i := by
  constructor
  · rintro ⟨n, hn, eq, u, v⟩
    obtain rfl := toZFSet_injective eq
    exact ⟨hn, (congrArg₂ Pairing.code (toZFSet_injective u).symm
      (toZFSet_injective v).symm).trans (code_unpair n)⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨_, hn, rfl, by rw [unpair_code]; rfl, by rw [unpair_code]; rfl⟩

namespace Addresses

variable (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)

theorem domain_row (d : Domain h κ y) : ∃ r, Row h κ y r := by
  obtain ⟨t, ht, _, r, hr, e⟩ := d
  exact ⟨r, hr, t, ht, e⟩

theorem slice_below (sub : Below X) : Below (slice h l hk X r) := by
  intro z hz
  let y : Obj β := ⟨z, (S_transitive β).mem_trans hz (slice h l hk X r).property⟩
  exact sub ((mem_slice h l hk (U := y)).mp hz).1

def Cell (χ : Ordinal.{u}) (X y z : Obj β) : Prop :=
  ∃ r, Cut κ r ∧ ∃ a, Cut χ a ∧ Index (slice h l hk X r) y a ∧ Reads (projectum β) z r a

theorem cell_inj (e : Cell h l hk χ X y a) (f : Cell h l hk χ X z b) :
    y = z ↔ a = b := by
  obtain ⟨r, _, u, _, j, d⟩ := e
  obtain ⟨s, _, v, _, k, e⟩ := f
  constructor
  · rintro rfl
    have eq := row_unique h l hk ((mem_slice h l hk).mp (j.cuts h l).2.2).2
      ((mem_slice h l hk).mp (k.cuts h l).2.2).2
    subst s
    obtain rfl := j.unique h l k
    exact d.unique e
  · rintro rfl
    obtain ⟨rfl, rfl⟩ := d.determines e
    exact j.injective h l k

theorem bounded_cell (hc : χ < β) (X : Obj β) :
    Bounded Mem (coords 2) (fun w => Cell h l hk χ X (w 0) (w 1)) := by
  have d := @Term.coord (Obj β) 2
  have u := Term.last (v := coords (α := Obj β) 2)
  exact (Term.param (point h (hk.trans_lt (l.proper h)))).simple.bex
    ((Term.param (point h hc)).simple.bex
      ((Simple.index h l (simple_slice h l hk (Term.param X).simple u.lift)
        (d 0).lift.lift.simple Term.last.simple).conj
          (bounded_reads h (l.proper h) (d 1).lift.lift u.lift .last)))

theorem long_row (lt : κ < projectum β) (hc : χ < projectum β)
    (sub : ∀ y, Mem y X → Domain h κ y) (wide : LongEnough X (point h (l.proper h))) :
    ∃ r, Cut κ r ∧ LongEnough (slice h l hk X r) (point h (hc.trans (l.proper h))) := by
  have hp := l.proper h
  have cb := hc.trans hp
  have small := code_lt_projectum h lt hc
  have db := small.trans hp
  by_contra! short
  have below : Below X := by
    intro z hz
    let y : Obj β := ⟨z, (S_transitive β).mem_trans hz X.property⟩
    exact within h l hk (sub y hz)
  let E := fun y z => Mem y X ∧ Cut (Pairing.code κ χ) z ∧ Cell h l hk χ X y z
  have be : Bounded Mem (coords 2) (fun w => E (w 0) (w 1)) :=
    (Bounded.mem (.coord 0) (.param X)).conj ((Bounded.cut h db.le (.coord 1)).conj
      (bounded_cell h l hk cb X))
  obtain ⟨H, _, he⟩ := internal_relation (X := X) (Y := point h db) (E := E) be
    (fun _ _ m => ⟨m.1, m.2.1⟩)
  have inj : InjectionTable X (point h db) H := by
    constructor
    · intro y hy
      obtain ⟨r, er⟩ := domain_row h (sub y hy)
      obtain ⟨i, hi, rfl⟩ := (cut_iff h (lt.trans hp).le r).mp er.1
      obtain ⟨a, ja, _⟩ := index_total h l (slice_below h l hk below)
        ((mem_slice h l hk).mpr ⟨hy, er⟩)
      have ha := (index_range h l).mp ⟨_, ja⟩
      have ord := lt_of_not_ge ((longEnough_iff h l cb).not.mp (short _ er.1))
      obtain ⟨j, hj, rfl⟩ := (cut_iff h cb.le a).mp (toZFSet_subset_toZFSet_iff.mpr ord.le ha)
      have q := code_lt_rectangle hi hj
      exact ⟨point h (q.trans db), (cut_point h _).mpr q,
        (he _ _).mpr ⟨hy, (cut_point h _).mpr q, _, er.1, _, (cut_point h _).mpr hj, ja,
          (reads_point h _ _ _).mpr ⟨q.trans small, rfl⟩⟩⟩
    · intro y _ z _ a _ b _ m n
      exact cell_inj h l hk ((he _ _).mp m).2.2 ((he _ _).mp n).2.2
  obtain ⟨_, j⟩ := inj_into h l hp wide
  obtain ⟨_, u⟩ := j.compose inj
  exact (projectum_mCardinal h hp).2 _ small (u.target h _ _)

end Addresses

namespace Addresses

variable (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)

def Eligible (X C : Obj β) : Prop :=
  LongEnough X (if κ < projectum β then point h (l.proper h) else C)

def First (X C r : Obj β) : Prop :=
  Cut κ r ∧ LongEnough (slice h l hk X r) C ∧ ∀ s, Mem s r → ¬LongEnough (slice h l hk X s) C

def Pool (X C y : Obj β) : Prop :=
  Eligible h l (κ := κ) X C ∧ Mem y X ∧
    (κ < projectum β → ∃ r, Cut κ r ∧ First h l hk X C r ∧ Row h κ y r)

theorem first_unique {r s C : Obj β} (u : First h l hk X C r) (v : First h l hk X C s) :
    r = s := by
  rcases OrderType.compare h (toZFSet_subset_toZFSet_iff.mpr hk u.1)
    (toZFSet_subset_toZFSet_iff.mpr hk v.1) with m | eq | m
  · exact (v.2.2 r m u.2.1).elim
  · exact eq
  · exact (u.2.2 s m v.2.1).elim

theorem first_exists (lt : κ < projectum β) (hc : χ < projectum β)
    (sub : ∀ y, Mem y X → Domain h κ y)
    (e : Eligible h l (κ := κ) X (point h (hc.trans (l.proper h)))) :
    ∃ r, First h l hk X (point h (hc.trans (l.proper h))) r := by
  let C := point h (hc.trans (l.proper h))
  let P := fun r => Cut κ r ∧ LongEnough (slice h l hk X r) C
  rw [Eligible, ite_eq_left lt] at e
  obtain ⟨r, hr, mn⟩ := (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf).has_min
    {r | P r} (long_row h l hk lt hc sub e)
  refine ⟨r, hr.1, hr.2, ?_⟩
  intro s hs t
  exact mn s ⟨(isOrdinal_toZFSet κ).isTransitive.mem_trans hs hr.1, t⟩ hs

theorem pool_injection (hc : χ < projectum β) (sub : ∀ y, Mem y X → Domain h κ y)
    (e : Eligible h l (κ := κ) X (point h (hc.trans (l.proper h)))) :
    ∃ S J, (∀ y, Mem y S ↔ Pool h l hk X (point h (hc.trans (l.proper h))) y) ∧
      InjectionTable (point h (hc.trans (l.proper h))) S J := by
  by_cases lt : κ < projectum β
  · obtain ⟨r, fr⟩ := first_exists h l hk lt hc sub e
    obtain ⟨J, g⟩ := inj_into h l _ fr.2.1
    refine ⟨_, J, ?_, g⟩
    intro y
    rw [mem_slice]
    constructor
    · exact fun m => ⟨e, m.1, fun _ => ⟨r, fr.1, fr, m.2⟩⟩
    · rintro ⟨_, m, a⟩
      obtain ⟨s, _, fs, t⟩ := a lt
      obtain rfl := first_unique h l hk fr fs
      exact ⟨m, t⟩
  · have ex := e
    rw [Eligible, ite_eq_right lt] at ex
    obtain ⟨J, g⟩ := inj_into h l _ ex
    exact ⟨_, J, fun y => ⟨fun m => ⟨e, m, fun t => (lt t).elim⟩, fun m => m.2.1⟩, g⟩

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c : Γ → Obj β}

theorem bounded_first (ha : Simple v a) (hb : Simple v b) (hc : Term v c) :
    Bounded Mem v (fun w => First h l hk (a w) (b w) (c w)) :=
  (Bounded.cut h (hk.trans (projectum_le h)) hc).conj
    ((Simple.longEnough h l (simple_slice h l hk ha hc) hb).conj
      (.ball hc (Simple.longEnough h l (simple_slice h l hk ha.lift .last) hb.lift).neg))

theorem bounded_pool (ha : Simple v a) (hb : Simple v b) (hc : Term v c) :
    Bounded Mem v (fun w => Pool h l hk (a w) (b w) (c w)) := by
  have row := (Term.param (point h (hk.trans_lt (l.proper h)))).simple.bex
    ((bounded_first h l hk ha.lift hb.lift .last).conj
      (bounded_row h l hk hc.lift .last))
  by_cases lt : κ < projectum β
  · simp only [Pool, Eligible, lt, forall_const]
    exact (Simple.longEnough h l ha (Term.param (point h (l.proper h))).simple).conj
      ((ha.mem_term hc).conj row)
  · simp only [Pool, Eligible, lt, IsEmpty.forall_iff, and_true]
    exact (Simple.longEnough h l ha hb).conj (ha.mem_term hc)

end Addresses

end

end OrdinalRecursion
