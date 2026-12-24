module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelTail

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {Γ Δ : Type (u+1)} {φ : Γ → Δ} {v : Scope Δ (Obj extra.{u})}
  {x y : Γ → Obj height.{u}} {L U K P Q : Obj height.{u}}
  {E : Obj height.{u} → Obj height → Prop} {F S : Obj height.{u} → Prop}

def LowerThan (P X : Obj height.{u}) :=
  ∀ e, Mem e P → Lex (block (fst e)) (bit true (snd e)) (bit true X)

theorem lower_strict : StrictGraph Mem (@LowerThan.{u}) := by
  have x := (@Term.coord (Obj height.{u}) 2 1).lift.simple
  have e := (Term.last (v := coords (α := Obj height.{u}) 2)).simple
  exact (SigmaOne.matrix ((Term.coord 0).simple.ball
    (bounded_lex true (simple_block (simple_fst e)) (simple_snd e) x))).strict

def Fits (L U P : Obj height.{u}) := ∀ e, Mem e P → EntryAtMost L U e

theorem fits_strict (L : Obj height.{u}) : StrictGraph Mem (Fits L) :=
  (SigmaOne.matrix ((Term.coord 1).simple.ball
    (bounded_entry_at_most L (Term.coord 0).lift.simple Term.last.simple))).strict

theorem late_strict : StrictGraph Mem (@Late.{u}) :=
  (SigmaOne.matrix ((Term.coord 1).simple.ball
    ((Term.coord 0).lift.simple.mem (simple_fst Term.last.simple)))).strict

theorem before_strict : StrictGraph (@Mem height.{u})
    (fun U P => ∀ e, Mem e P → Mem (fst e) U) :=
  (SigmaOne.matrix ((Term.coord 1).simple.ball
    ((simple_fst Term.last.simple).mem (Term.coord 0).lift.simple))).strict

theorem lists_iff_top (f : Matrix F) :
    Lists L F P ↔ ∃ U X, Mem U rows ∧ Fits L U P ∧ Exact (fun z => ¬ F z) (block U) X ∧
      LowerThan P X := by
  constructor
  · rintro ⟨⟨U, m, a⟩, s⟩
    obtain ⟨X, x⟩ := f.maximum m
    exact ⟨U, X, m, a, x, fun e g =>
      (s _ g).right (maximum_agree x (block_incl (a _ g).2.2.1)).flip⟩
  · rintro ⟨U, X, m, a, x, s⟩
    exact ⟨⟨U, m, a⟩, fun e g => (s _ g).right (maximum_agree x (block_incl (a _ g).2.2.1))⟩

theorem external_lists (L : Obj height.{u}) (f : Matrix F) (a : Argument φ v x) :
    External φ v (fun w => Lists L F (x w)) := by
  have U := Argument.last (φ := φ) (v := v)
  have X := Argument.last (φ := extend φ) (v := Bind v)
  have t := (Argument.top f U.lift X).conj (Argument.graph lower_strict a.lift.lift X)
  have m := ((U.lift.mem (.const rows)).conj
    ((Argument.graph (fits_strict L) U.lift a.lift.lift).conj t)).ex.ex
  obtain ⟨P, p, e⟩ := m
  exact ⟨P, p, fun w => (e w).trans (lists_iff_top (L := L) (P := x w) f).symm⟩

theorem external_supply (L : Obj height.{u}) (s : Matrix S) (f : Matrix F) (n : Native2 Mem E) :
    Expanded (Supply L S F E) := by
  intro Γ Δ φ v k u a b
  have P := Argument.last (φ := φ) (v := v)
  have Q := Argument.last (φ := extend φ) (v := Bind v)
  have z := Argument.last (φ := extend (extend φ)) (v := Bind (Bind v))
  have t := (Argument.graph late_strict a.lift.lift.lift Q.lift).conj
    (Argument.graph before_strict b.lift.lift.lift Q.lift)
  have d := (Argument.graph n.strict (P.lift.lift.pair Q.lift) z).neg.conj
    ((external_lists L f Q.lift).conj t)
  exact ((Argument.top s a.lift.lift.lift P.lift.lift).conj
    ((z.mem b.lift.lift.lift).conj d)).ex.ex.ex

theorem supply_mono (a : Supply L S F E K U) (s : Included U P) : Supply L S F E K P := by
  obtain ⟨X, Q, z, e, m, p, q, h, v⟩ := a
  exact ⟨X, Q, z, e, s z m, p, q, h, fun _ w => s _ (v _ w)⟩

theorem supply_exists (l : Included L rows) (s : Matrix S) (e : Frequent L S F E) (k : Cut alpha K) :
    ∃ j, ∃ hj : j < omegaOne, Supply L S F E K (segment hj) := by
  obtain ⟨X, x⟩ := s.maximum k
  obtain ⟨Q, z, c, a, g, d⟩ := e X (success_of_exact k x) K k
  obtain ⟨U, u, p⟩ := g.1
  obtain ⟨i, hi, h⟩ := cut_bound c
  obtain ⟨j, hj, b⟩ := cut_bound u
  have m := max_lt hi hj
  refine ⟨_, m, X, Q, z, x, segment_incl hi m (le_max_left _ _) _ h, a, g, d, fun r t => ?_⟩
  have v := (p _ t).2.2.1
  have w := (p _ t).2.1
  have r' := l _ w
  apply segment_incl hj m (le_max_right _ _)
  rcases Tame.compare (δ := alpha) r' u with y|eq|y
  · exact ((ZFSet.isOrdinal_toZFSet alpha).mem (segment_cut hj)).isTransitive.mem_trans y b
  · exact eq.symm ▸ b
  exact (ZFSet.mem_irrefl _ (v _ y)).elim

end OrdinalRecursion.Splitting.Friedman.Levels
