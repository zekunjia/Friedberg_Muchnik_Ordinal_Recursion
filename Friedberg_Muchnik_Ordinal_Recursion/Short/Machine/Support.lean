module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Separation

@[expose] public section

namespace OrdinalRecursion.Short.Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

variable {i : Bool} {m n t b r : StrictCofinalityIndex β} {x u U V : Obj β}

theorem does_match (lt : t < n) (p : D.run.ledger.response i t x) :
    MatchRow h l (D.table n) (boolObj h i) (obj h t) x := by
  rw [MatchRow, D.cell_eq lt]
  rcases D.row_info t with ⟨a, _⟩ | ⟨_, v, e⟩
  · have b : Mem x (D.responseAt t) := p.2
    rw [a] at b
    exact (mem_not_zero h x b).elim
  · exact ⟨p.1, _, v, rfl, e _ p.2⟩

theorem match_eq (lt : t < n) (z : MatchRow h l (D.table n) (boolObj h i) (obj h t) x)
    (p : D.run.ledger.response i m x) : m = t := by
  rw [MatchRow, D.cell_eq lt] at z
  obtain ⟨_, v, d, f, w⟩ := z
  obtain ⟨r, rfl⟩ := (in_domain h l).1 d
  have g : Mem x (B.row r) := (B.read _ _).2 w
  rcases D.row_info t with ⟨_, a⟩ | ⟨e, _, q⟩
  · rw [← f, a] at d
    exact (ZFSet.mem_irrefl _ d).elim
  obtain ⟨y, hy⟩ := member_of_ne h e
  have z := q _ hy
  rw [f] at z
  have s := (B.read _ _).2 z
  rcases lt_trichotomy m t with mn | eq | nm
  · exact (D.exclusive mn p.2 hy g s).elim
  · exact eq
  · exact (D.exclusive nm hy p.2 s g).elim

theorem pass_iff (i : Bool) (n : StrictCofinalityIndex β) (U V : Obj β) :
    ¬Error h l D.E (obj h n) (D.hist n) (D.table n) (boolObj h i) U V ↔
    D.run.ledger.Pass Mem i n U V := by
  constructor
  · intro no
    constructor
    · intro x xu
      constructor
      · exact Classical.byContradiction fun a => no (.inl ⟨x, xu, .inl a⟩)
      · rintro (e | ⟨t, lt, p⟩)
        · exact no (.inl ⟨x, xu, .inr (.inl e)⟩)
        · refine no (.inl ⟨x, xu, .inr (.inr ⟨obj h t, D.raw t, (obj_mem h _ _).2 lt,
            ?_, D.prior_eq.2 ⟨lt, rfl⟩, p.2⟩)⟩)
          rw [D.cell_eq lt]
          exact p.1
    · intro x xv cx
      by_cases e : x = oneObj h
      · exact .inl e
      have q : ∃ t, Mem t (obj h n) ∧ MatchRow h l (D.table n) (boolObj h i) t x :=
        Classical.byContradiction fun a => no (.inr ⟨x, xv, cx, e, .inl a⟩)
      obtain ⟨y, hy, z⟩ := q
      obtain ⟨t, lt, rfl⟩ := (Schedule.within h).1 hy
      refine .inr ⟨t, lt, ?_, ?_⟩
      · rw [MatchRow, D.cell_eq lt] at z
        exact z.1
      · exact Classical.byContradiction fun a =>
          no (.inr ⟨x, xv, cx, e, .inr ⟨_, _, hy, z, D.prior_eq.2 ⟨lt, rfl⟩, a⟩⟩)
  · rintro ⟨pos, neg⟩ (⟨x, xu, a⟩ | ⟨x, xv, cx, ne, b⟩)
    · obtain ⟨cx, no⟩ := pos _ xu
      rcases a with out | eq | ⟨t, X, p, d, k, v⟩
      · exact out cx
      · exact no (.inl eq)
      obtain ⟨m, lt, rfl⟩ := (Schedule.within h).1 p
      obtain ⟨_, rfl⟩ := D.prior_eq.mp k
      rw [D.cell_eq lt] at d
      exact no (.inr ⟨m, lt, d, v⟩)
    · obtain ⟨m, lt, p⟩ := (neg _ xv cx).resolve_left ne
      rcases b with no | ⟨t, X, d, z, q, v⟩
      · exact no ⟨_, (obj_mem h _ _).2 lt, D.does_match lt p⟩
      obtain ⟨u, f, rfl⟩ := (Schedule.within h).1 d
      obtain rfl := D.match_eq f z p
      obtain ⟨_, rfl⟩ := D.prior_eq.mp q
      exact v p.2

variable {D}

theorem Chosen.test_iff (p : D.Chosen n b u) (on : B.Primary n) :
    D.Tests n b ↔ D.run.Unfinished (who n) b n ∧
      D.run.Test B (who n) b (query n) n (B.pos n) (B.neg n) := by
  rw [Tests, Ready, D.open_iff, p.marked on, testRow_eq h l B, D.pass_iff]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · exact fun a => ⟨B.cert n, ⟨rfl, rfl, rfl⟩, a⟩
  · rintro ⟨_, ⟨_, _, rfl⟩, a⟩
    exact a

end OrdinalRecursion.Short.Machine
