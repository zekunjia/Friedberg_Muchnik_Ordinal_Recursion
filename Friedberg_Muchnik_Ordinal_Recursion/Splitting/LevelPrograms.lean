module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelSupply

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {Γ Δ : Type (u+1)} {φ : Γ → Δ} {v : Scope Δ (Obj extra.{u})}
  {x y : Γ → Obj height.{u}} {L M U K P Q : Obj height.{u}}
  {R : Obj height.{u} → Obj height → Prop} {F S : Obj height.{u} → Prop}

structure Catalog (R : Obj height.{u} → Obj height → Prop) : Prop where
  strict : StrictGraph Mem R
  onto : ∀ T, StrictGraph Mem T → ∃ k, Cut alpha k ∧ ∀ P Q, R (pair k P) Q ↔ T P Q

theorem catalog_exists : ∃ R, Catalog.{u} R := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  obtain ⟨N, n⟩ := presentation limit.{u} cof_below.1.le
  let R := fun z Q => ∃ e, N (fst z) e ∧ ∃ w, ¬ SectionOfCode limit e (triple (snd z) Q w)
  refine ⟨R, ?_, ?_⟩
  · have z := (@Term.coord (Obj height.{u}) 2 0).lift
    have q := (@Term.coord (Obj height.{u}) 2 1).lift.lift
    have e := (Term.last (v := coords (α := Obj height.{u}) 2)).lift
    have b := simple_pair (simple_snd z.lift.simple) (q.simple_pair .last)
    have a := (FixedPoint.native limit (universalTable_spec limit)).on_simple e.simple b
    exact ((n.native.on_simple (simple_fst z.simple) Term.last.simple).strict.conj
      (SigmaTwo.rejection a).ex).ex
  · intro T s
    obtain ⟨e, t⟩ := (strictGraph_iff_code limit).1 s
    obtain ⟨k, a⟩ := n.list.onto e
    refine ⟨k, projectum_eq ▸ n.list.domain _ _ a, fun P Q => ?_⟩
    simp only [R, fst_pair, snd_pair, t]
    exact ⟨fun ⟨j, d, v⟩ => n.list.single _ _ _ d a ▸ v, fun v => ⟨e, a, v⟩⟩

def Reliable (L : Obj height.{u}) (S F : Obj height → Prop)
    (R : Obj height → Obj height → Prop) (k : Obj height) :=
  ∀ P Q, R (pair k P) Q → Lists L F Q → Success S P

theorem external_success (s : Matrix S) (a : Argument φ v x) :
    External φ v (fun w => Success S (x w)) := by
  have U := Argument.last (φ := φ) (v := v)
  have X := Argument.last (φ := extend φ) (v := Bind v)
  have m := ((U.lift.mem (.const rows)).conj
    ((Argument.top s U.lift X).conj (a.lift.lift.sub X))).ex.ex
  obtain ⟨P, p, e⟩ := m
  refine ⟨P, p, fun w => (e w).trans ?_⟩
  constructor
  · rintro ⟨_, _, c, d, h⟩
    exact (success_of_exact c d).subset h
  · rintro ⟨⟨U, c, u⟩, d⟩
    obtain ⟨Y, y⟩ := s.maximum c
    exact ⟨U, Y, c, y, fun _ r => (y _).2 ⟨u _ r, d _ r⟩⟩

theorem external_reliable (L : Obj height.{u}) (s : Matrix S) (f : Matrix F)
    (r : Catalog R) (a : Argument φ v x) :
    External φ v (fun w => Reliable L S F R (x w)) := by
  have P := Argument.last (φ := φ) (v := v)
  have Q := Argument.last (φ := extend φ) (v := Bind v)
  have d := Argument.graph r.strict (a.lift.lift.pair P.lift) Q
  exact (d.implies ((external_lists L f Q).implies (external_success s P.lift))).all.all

theorem sound_indices (L : Obj height.{u}) (s : Matrix S) (f : Matrix F)
    (r : Catalog R) (m : Cut alpha M) :
    ∃ T : Obj height.{u}, ∀ k, RowAt T k k ↔ Mem k M ∧ Reliable L S F R k := by
  have g : Expanded (fun x _ => Reliable L S F R x) :=
    fun a _ => external_reliable L s f r a
  obtain ⟨T, t⟩ := Expanded.record (R := fun x _ => Reliable L S F R x) g (cut_small m) (cut_small m)
  exact ⟨T, fun k => (t k k).trans (and_iff_right_of_imp fun u => u.1)⟩

def Avoids (K U Q : Obj height.{u}) :=
  ∀ e, Mem e Q → ¬ Mem (fst e) K → ¬ Mem (fst e) U

def Gap (L : Obj height.{u}) (S F : Obj height → Prop) (R : Obj height → Obj height → Prop)
    (K U : Obj height) :=
  ∃ P, Success S P ∧ ∀ k, Mem k K → Reliable L S F R k →
    ∀ Q, R (pair k P) Q → Lists L F Q → ¬ Avoids K U Q

theorem external_avoids (a : Argument φ v x) (d : Argument φ v y)
    {z : Γ → Obj height.{u}} (t : Argument φ v z) :
    External φ v (fun w => Avoids (x w) (y w) (z w)) := by
  have e := Argument.last (φ := φ) (v := v)
  have h : StrictGraph (@Mem height.{u}) (fun j k => Mem (fst j) k) :=
    (SigmaOne.matrix ((simple_fst (Term.coord 0).simple).mem (Term.coord 1).simple)).strict
  exact ((e.mem t.lift).implies ((Argument.graph h e a.lift).neg.implies
    (Argument.graph h e d.lift).neg)).all

theorem gap_expanded (L : Obj height.{u}) (s : Matrix S) (f : Matrix F)
    (r : Catalog R) : Expanded (Gap L S F R) := by
  intro Γ Δ φ v k u a d
  have P := Argument.last (φ := φ) (v := v)
  have i := Argument.last (φ := extend φ) (v := Bind v)
  have Q := Argument.last (φ := extend (extend φ)) (v := Bind (Bind v))
  have h := Argument.graph r.strict (i.lift.pair P.lift.lift) Q
  have p := (h.implies ((external_lists L f Q).implies
    (external_avoids a.lift.lift.lift d.lift.lift.lift Q).neg)).all
  have z := ((i.mem a.lift.lift).implies ((external_reliable L s f r i).implies p)).all
  exact ((external_success s P).conj z).ex

end OrdinalRecursion.Splitting.Friedman.Levels
