module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelLists

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L K M P Q R T U V X Y : Obj height.{u}} {F : Obj height.{u} → Prop}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {p q : Γ → Obj height}

theorem domain_mono (a : Included L K) (b : ListDomain L P) : ListDomain K P := by
  obtain ⟨U, m, d⟩ := b
  refine ⟨U, m, fun e y => ?_⟩
  obtain ⟨i, h, t⟩ := d _ y
  exact ⟨i, a _ h, t⟩

theorem lists_mono (a : Included L K) (F : Obj height.{u} → Prop) :
    Offers (Lists L F) (Lists K F) := by
  refine ⟨fun P Q => ListDomain L P ∧ P = Q,
    (SigmaOne.matrix ((bounded_domain L (Term.coord 0).simple).conj
      (.eq (.coord 0) (.coord 1)))).strict, fun P => ?_⟩
  exact ⟨fun g => ⟨P, ⟨g.1, rfl⟩, domain_mono a g.1, g.2⟩,
    fun ⟨_, ⟨m, e⟩, t⟩ => ⟨m, (show Lists K F P from e.symm ▸ t).2⟩⟩

theorem bounded_lists (a : Included L U) (u : Mem U rows) (f : Matrix F) :
    StrictPredicate Mem (Lists L F) := by
  obtain ⟨X, x⟩ := f.maximum u
  have p := (@Term.coord (Obj height.{u}) 1 0).simple
  have e := (Term.last (v := coords (α := Obj height.{u}) 1)).simple
  have b := bounded_lex true (simple_block (simple_fst e)) (simple_snd e) (Term.param X).simple
  refine (SigmaOne.matrix ((bounded_domain L p).conj (p.ball b))).strict.congr ?_
  intro w
  refine and_congr_right fun d => forall_congr' fun z => imp_congr_right fun m => ?_
  obtain ⟨K, _, o⟩ := d
  have h := a _ (o _ m).2.1
  have s : Included (fst z) U := fun _ g =>
    ((ZFSet.isOrdinal_toZFSet alpha).mem u).isTransitive.mem_trans g h
  have y := maximum_agree x (incl_prod s (fun _ g => g))
  exact ⟨fun l => l.right y, fun l => l.right y.flip⟩

theorem domain_union (a : Join Mem K L M) (b : Join Mem P Q R)
    (u : ListDomain L Q) (v : ListDomain M R) : ListDomain K P := by
  obtain ⟨X, m, x⟩ := domain_mono (show Included L K from a.1) u
  obtain ⟨Y, n, y⟩ := domain_mono (show Included M K from a.2.1) v
  obtain ⟨T, t, i, j⟩ : ∃ T, Mem T rows ∧ Included X T ∧ Included Y T := by
    rcases included_compare m n with e|e
    · exact ⟨_, n, e, fun _ d => d⟩
    exact ⟨_, m, fun _ d => d, e⟩
  refine ⟨T, t, fun z g => ?_⟩
  rcases b.2.2 _ g with l|l
  · obtain ⟨r, s, h, w⟩ := x _ l
    exact ⟨r, s, included_trans h i, w⟩
  · obtain ⟨r, s, h, w⟩ := y _ l
    exact ⟨r, s, included_trans h j, w⟩

def Merges (L M P Z : Obj height.{u}) :=
  ∃ Q R, Z = pair Q R ∧ Join Mem P Q R ∧ ListDomain L Q ∧ ListDomain M R

theorem merges_strict (L M : Obj height.{u}) (a : Term v p) (b : Term v q) :
    SigmaTwo Mem v (fun w => Merges L M (p w) (q w)) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have Q := (Term.last (v := v)).lift
  have g := b.lift.lift.simple.eq (Q.simple_pair .last)
  have h := (Bounded.join (R := Mem) a.lift.lift Q Term.last).conj
    ((bounded_domain L Q.simple).conj (bounded_domain M Term.last.simple))
  exact (SigmaOne.matrix (g.conj h)).ex.ex.strict

theorem restrict_list (L : Obj height.{u}) (u : ListDomain K P) :
    ∃ Q, ListDomain L Q ∧ ∀ e, Mem e Q ↔ Mem e P ∧ Mem (fst e) L := by
  have b := (simple_fst (@Term.coord (Obj height.{u}) 1 0).simple).mem (Term.param L).simple
  obtain ⟨Q, q⟩ := b.separate (p := fun e => Mem (fst e) L) P
  obtain ⟨U, m, t⟩ := u
  refine ⟨Q, ⟨U, m, fun e w => ?_⟩, q⟩
  obtain ⟨p, a⟩ := (q _).1 w
  exact ⟨(t _ p).1, a, (t _ p).2.2⟩

theorem lists_union (a : Join Mem K L M) (F : Obj height.{u} → Prop) :
    Equivalent (Lists K F) (Together (Lists L F) (Lists M F)) := by
  have e {P Z} (m : Merges L M P Z) :
      Lists K F P ↔ Together (Lists L F) (Lists M F) Z := by
    obtain ⟨Q, R, rfl, b, u, v⟩ := m
    rw [together_pair]
    constructor
    · intro g
      exact ⟨⟨u, fun x y => g.2 _ (b.1 _ y)⟩, v, fun x y => g.2 _ (b.2.1 _ y)⟩
    · rintro ⟨g, h⟩
      exact ⟨domain_union a b u v, fun z w =>
        (b.2.2 _ w).elim (g.2 z) (h.2 z)⟩
  constructor
  · refine ⟨_, merges_strict L M (.coord 0) (.coord 1), fun P => ?_⟩
    constructor
    · intro g
      obtain ⟨Q, u, q⟩ := restrict_list L g.1
      obtain ⟨R, v, r⟩ := restrict_list M g.1
      have b : Join Mem P Q R := by
        refine ⟨fun z m => ((q _).1 m).1, fun z m => ((r _).1 m).1, fun z m => ?_⟩
        obtain ⟨_, _, d⟩ := g.1
        exact (a.2.2 _ (d _ m).2.1).imp
          (fun h => (q _).2 ⟨m, h⟩) (fun h => (r _).2 ⟨m, h⟩)
      have m : Merges L M P (pair Q R) := ⟨Q, R, rfl, b, u, v⟩
      exact ⟨_, m, (e m).1 g⟩
    · exact fun ⟨_, h, g⟩ => (e h).2 g
  · refine ⟨fun Z P => Merges L M P Z, merges_strict L M (.coord 1) (.coord 0), fun Z => ?_⟩
    constructor
    · intro g
      obtain ⟨Q, R, rfl, u, v⟩ := g
      have m : Merges L M ((ops limit).union Q R) (pair Q R) :=
        ⟨Q, R, rfl, (ops limit).join _ _, u.1, v.1⟩
      exact ⟨_, m, (e m).2 (together_pair.mpr ⟨u, v⟩)⟩
    · exact fun ⟨_, h, g⟩ => (e h).1 g

end OrdinalRecursion.Splitting.Friedman.Levels
