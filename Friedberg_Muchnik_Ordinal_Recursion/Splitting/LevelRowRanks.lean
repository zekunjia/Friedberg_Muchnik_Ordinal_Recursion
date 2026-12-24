module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelLists

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels.SingleLevel

open Ordinal Order High Eval

universe u

variable {L G K V R D S T U W X Y Z P Q e : Obj height.{u}}
  {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})} {r k w x b z : Γ → Obj height}
  {F : Obj height.{u} → Prop}

noncomputable def ordering : Obj height.{u} :=
  ⟨OrderCode.graph alpha, OrderCode.graph_mem_S limit proper⟩

def HasRange (K D : Obj height.{u}) :=
  ∃ G, Mem G (space limit proper) ∧ InjectionTable (words (block K)) D G

def Chosen (K D G : Obj height.{u}) :=
  Mem D rows ∧ Mem G (space limit proper) ∧ InjectionTable (words (block K)) D G ∧
  (∀ X, Mem X D → ¬ HasRange K X) ∧
    ∀ Y, Mem Y (space limit proper) → InjectionTable (words (block K)) D Y → RowAt ordering G Y

theorem has_range (k : Mem K rows) : ∃ D, Mem D rows ∧ HasRange K D := by
  obtain ⟨δ, d, T, t⟩ := words_injection k
  let D := point limit (d.trans proper)
  let E := words (block K)
  let G := meet (productObj E D) T
  have g : (productObj E D).val ∈ S alpha :=
    (S_rudClosed _).prod (words_small (block_small k)) ((toZFSet_mem_S alpha_limit).mpr d)
  have q : G.val ∈ S alpha := subset_small g G.property
    (fun _ a => (mem_meet.mp (show Mem (objOfMem (y := G) a) G from a)).1)
  refine ⟨D, (cut_point limit _).mpr d, G, q, ?_, ?_⟩
  · intro x a
    obtain ⟨y, b, p⟩ := t.1 x a
    exact ⟨y, b, mem_meet.mpr ⟨productObj_iff.mpr ⟨_, _, rfl, a, b⟩, p⟩⟩
  · intro x a z b y c w e p q
    exact t.2 x a z b y c w e (mem_meet.mp p).2 (mem_meet.mp q).2

theorem chosen_exists (k : Mem K rows) : ∃ D G, Chosen K D G := by
  have wf := InvImage.wf (fun x : Obj height.{u} => x.val) ZFSet.mem_wf
  obtain ⟨D, ⟨d, G, g, a⟩, m⟩ := wf.has_min {D | Mem D rows ∧ HasRange K D} (has_range k)
  let p := fun t : Obj alpha => ∃ Y, t.val = Y.val ∧ InjectionTable (words (block K)) D Y
  have ne : ∃ t, p t := ⟨⟨_, g⟩, G, rfl, a⟩
  obtain ⟨t, ⟨Y, e, r⟩, h⟩ := OrderCode.least alpha_limit p ne
  have v : Y.val ∈ S alpha := e ▸ t.property
  refine ⟨D, Y, d, v, r, fun X x b => m X ⟨row_inclusion d _ x, b⟩ x, ?_⟩
  intro Z z b
  have q := h ⟨_, z⟩ ⟨Z, rfl, b⟩
  rw [e] at q
  exact q

theorem Chosen.unique (p : Chosen K D G) (q : Chosen K T R) : D = T ∧ G = R := by
  rcases Tame.compare (δ := alpha) p.1 q.1 with m|rfl|m
  · exact (q.2.2.2.1 _ m ⟨_, p.2.1, p.2.2.1⟩).elim
  · exact ⟨rfl, Subtype.ext ((OrderCode.graph_ordered alpha).antisymm
      (p.2.2.2.2 _ q.2.1 q.2.2.1) (q.2.2.2.2 _ p.2.1 p.2.2.1))⟩
  · exact (p.2.2.2.1 _ m ⟨_, q.2.1, q.2.2.1⟩).elim

theorem Chosen.mono (p : Chosen K D G) (q : Chosen U T R) (a : Included K U) :
    Included D T := by
  have sub : Included (words (block K)) (words (block U)) := by
    intro x m
    obtain ⟨w, d⟩ := mem_words.mp m
    exact mem_words.mpr ⟨w, included_trans d (incl_prod a (fun _ e => e))⟩
  have t : HasRange K T := ⟨R, q.2.1, fun x m => q.2.2.1.1 x (sub x m),
    fun x m y n => q.2.2.1.2 x (sub x m) y (sub y n)⟩
  rcases Tame.compare (δ := alpha) p.1 q.1 with m|rfl|m
  · exact fun _ e => ((ZFSet.isOrdinal_toZFSet alpha).mem q.1).isTransitive.mem_trans e m
  · exact fun _ e => e
  · exact (p.2.2.2.1 _ m t).elim

theorem bounded_chosen (a : Simple v k) (d : Simple v x) (g : Simple v z) :
    Bounded Mem v (fun w => Chosen (k w) (x w) (z w)) := by
  have p := (Term.param (v := v) (space limit proper)).simple
  have t := simple_words (simple_block a)
  have y := Term.last (v := v)
  have inj : Matrix3 (@InjectionTable height.{u}) :=
    Bounded.injectionTable (.coord 0) (.coord 1) (.coord 2)
  have m := p.lift.bex (High.simple_matrix inj t.lift.lift y.lift.simple Term.last.simple)
  have r := High.simple_matrix inj t.lift d.lift y.simple
  have f := (simple_pair g.lift y.simple).mem (Term.param ordering).simple
  exact (d.mem (Term.param rows).simple).conj ((g.mem p).conj
    ((High.simple_matrix inj t d g).conj ((d.ball m.neg).conj (p.ball (r.implies f)))))

def RowCode (R K V : Obj height.{u}) :=
  Mem K rows ∧ Mem V (words (block K)) ∧
    ∃ D, Mem D rows ∧ ∃ G, Mem G (space limit proper) ∧ Chosen K D G ∧
      ∃ x, Mem x D ∧ RowAt G V x ∧ Pairing.Reads alpha R K x

theorem bounded_row_code (a : Simple v r) (t : Simple v k) (u : Simple v w) :
    Bounded Mem v (fun p => RowCode (r p) (k p) (w p)) := by
  have m := (Term.param (v := v) rows).simple
  have d := Term.last (v := v)
  have g := Term.last (v := Bind v)
  have x := Term.last (v := Bind (Bind v))
  have c := bounded_chosen t.lift.lift d.lift.simple g.simple
  have y := (simple_pair u.lift.lift.lift x.simple).mem g.lift.simple
  have j := High.simple_matrix (p := Pairing.Reads alpha)
    (Pairing.bounded_reads limit proper (.coord 0) (.coord 1) (.coord 2))
    a.lift.lift.lift t.lift.lift.lift x.simple
  exact (t.mem m).conj ((u.mem (simple_words (simple_block t))).conj
    (m.bex ((Term.param (space limit proper)).simple.bex
      (c.conj (d.lift.simple.bex (y.conj j))))))

theorem RowCode.below (a : RowCode R K V) : Mem R rows := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, i, b, e, _⟩ := a
  exact mem_toZFSet_iff.mpr ⟨i, b, e⟩

theorem RowCode.width (a : RowCode R K V) : Included K R := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, i, _, m, n, _⟩ := a
  have d : K.val ⊆ R.val := by
    rw [← m, ← n]
    exact toZFSet_subset_toZFSet_iff.mpr (Pairing.fst_le i)
  exact fun _ e => d e

theorem RowCode.unique (a : RowCode R K V) (b : RowCode R U W) : K = U ∧ V = W := by
  obtain ⟨_, v, D, _, G, _, p, x, s, e, g⟩ := a
  obtain ⟨_, w, T, _, H, _, q, y, t, f, i⟩ := b
  obtain ⟨rfl, rfl⟩ := g.determines i
  obtain ⟨rfl, rfl⟩ := p.unique q
  exact ⟨rfl, (p.2.2.1.2 _ v _ w _ s _ t e f).mpr rfl⟩

theorem RowCode.single (a : RowCode R K V) (b : RowCode S K V) : R = S := by
  obtain ⟨_, v, D, _, G, _, p, x, s, e, g⟩ := a
  obtain ⟨_, w, T, _, H, _, q, y, t, f, i⟩ := b
  obtain ⟨rfl, rfl⟩ := p.unique q
  obtain rfl := (p.2.2.1.2 _ v _ w _ s _ t e f).mp rfl
  exact g.unique i

theorem row_code_exists (k : Mem K rows) (v : Included V (block K)) : ∃! R, RowCode R K V := by
  have w := (mem_words_iff (block_small k)).mpr v
  obtain ⟨D, G, p⟩ := chosen_exists k
  obtain ⟨x, m, e⟩ := p.2.2.1.1 _ w
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit proper.le _).mp k
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit proper.le _).mp (row_inclusion p.1 _ m)
  have b := Pairing.code_lt_cardinal limit (alpha_card _ limit proper) omega_lt_alpha.le hi hj
  have c : RowCode (point limit (b.trans proper)) _ _ :=
    ⟨k, w, D, p.1, G, p.2.1, p, _, m, e,
      (Pairing.reads_point limit _ _ _).mpr ⟨b, rfl⟩⟩
  exact ⟨_, c, fun _ a => a.single c⟩

theorem row_code_bound (u : Mem U rows) :
    ∃ T, Mem T rows ∧ ∀ K V R, Included K U → RowCode R K V → Mem R T := by
  obtain ⟨D, G, p⟩ := chosen_exists u
  obtain ⟨i, hi, a⟩ := (cut_iff limit proper.le _).mp u
  obtain ⟨j, hj, b⟩ := (cut_iff limit proper.le _).mp p.1
  have t := Pairing.code_lt_cardinal limit (alpha_card _ limit proper) omega_lt_alpha.le
    (alpha_limit.succ_lt hi) hj
  refine ⟨_, (cut_point limit (t.trans proper)).mpr t, ?_⟩
  rintro K V R sub ⟨k, _, E, _, F, _, q, x, m, _, r⟩
  have mx := q.mono p sub x m
  rw [b] at mx
  obtain ⟨s, hs, rfl⟩ := (cut_iff limit proper.le _).mp k
  obtain ⟨w, hw, rfl⟩ := (cut_iff limit (hj.trans proper).le _).mp mx
  have d := Pairing.code_lt_cardinal limit (alpha_card _ limit proper) omega_lt_alpha.le
    hs (hw.trans hj)
  have le : s ≤ i := by
    apply toZFSet_subset_toZFSet_iff.mp
    rw [a] at sub
    exact fun _ m => sub (objOfMem (y := point limit (hs.trans proper)) m) m
  have e := (Pairing.reads_point limit (ρ := alpha) (d.trans proper) (hs.trans proper)
    (hw.trans (hj.trans proper))).mpr ⟨d, rfl⟩
  rw [r.unique e]
  exact (point_mem limit _ _).mpr (Pairing.code_lt_rectangle (lt_succ_of_le le) hw)

end OrdinalRecursion.Splitting.Friedman.Levels.SingleLevel
