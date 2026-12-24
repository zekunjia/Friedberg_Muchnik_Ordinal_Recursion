module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongSteps

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace LowLong

open High Eval Schedule

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}

open Chart Decision LowPriority
namespace Run

variable (d : Run h l) {a b t i : Obj β} {n : StrictCofinalityIndex β}

def V (a t : Obj β) := ∃ X, d.record t X ∧ d.C.Vote (saved X) (Chart.index X) a

def I (t i : Obj β) := ∃ X, d.record t X ∧ i = Chart.index X

def Err (j t : Obj β) := ∃ X, d.record t X ∧
  ∃ b, d.C.Active (size (saved X)) b ∧ d.C.L.key b = j ∧ d.C.Error (saved X) b

def R (a w : Obj β) := ∃ t X, d.record t X ∧ d.C.Action (saved X) (Chart.index X) a ∧
  w = stamp h l t (Chart.index X) (d.C.side a t)

theorem v_strict : StrictGraph Mem d.V := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have a := @Term.coord (Obj β) 2 0
  have t := @Term.coord (Obj β) 2 1
  exact ((d.strict.apply t.lift .last).conj (SigmaOne.matrix
    (d.C.vote_test (simple_saved Term.last.simple)
      (simple_index Term.last.simple) a.lift.simple)).strict).ex

theorem i_strict : StrictGraph Mem d.I := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 2 0
  have i := @Term.coord (Obj β) 2 1
  exact ((d.strict.apply t.lift .last).conj (SigmaOne.matrix
    (i.lift.simple.eq (simple_index Term.last.simple))).strict).ex

theorem r_strict : StrictGraph Mem d.R := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  let v := coords (α := Obj β) 2
  have a := (@Term.coord (Obj β) 2 0).lift.lift.simple
  have w := (@Term.coord (Obj β) 2 1).lift.lift.simple
  have t := (Term.last (v := v)).lift
  have x := (Term.last (v := Bind v)).simple
  have p := d.C.action_test (simple_saved x) (simple_index x) a
  have q := w.eq (simple_stamp h l t.simple (simple_index x) (d.C.simple_side a t.simple))
  exact ((d.strict.apply t .last).conj (SigmaOne.matrix (p.conj q)).strict).ex.ex

theorem err_strict : StrictGraph Mem d.Err := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  let v := coords (α := Obj β) 2
  have j := (@Term.coord (Obj β) 2 0).lift.lift.simple
  have t := @Term.coord (Obj β) 2 1
  have p := simple_saved (Term.last (v := v)).lift.simple
  have b := (Term.last (v := Bind v)).simple
  have k := (d.C.seen_test p (d.C.L.simple_key b)).conj ((ss p).bex
    ((d.C.seen_test p.lift Term.last.simple).conj
      ((simple_triple (d.C.sx b.lift) (d.C.sy b.lift) Term.last.simple).mem (sq p.lift)).neg))
  have m := (d.C.active_test (ss p) b).conj (((d.C.L.simple_key b).eq j).conj k)
  exact ((d.strict.apply t.lift .last).conj (SigmaOne.matrix m).strict.ex).ex

theorem v_iff : d.V a (obj h n) ↔ d.Vote n a := by
  constructor
  · rintro ⟨X,r,w⟩
    obtain rfl := d.single r (d.installed n)
    rwa [saved_entry,index_entry] at w
  exact fun y => ⟨_,d.installed n,by rw [saved_entry,index_entry]; exact y⟩

theorem i_iff : d.I (obj h n) i ↔ i = d.r n := by
  constructor
  · rintro ⟨X,r,w⟩
    obtain rfl := d.single r (d.installed n)
    rwa [index_entry] at w
  exact fun y => ⟨_,d.installed n,by rw [index_entry]; exact y⟩

theorem side_short (a t : Obj β) : Cut (kappa β) (d.C.side a t) := by
  unfold Chart.side Long.branch
  split
  · split
    · exact bit_short h true
    · exact bit_short h false
  exact turn_tick h l t

theorem r_iff (ct : Cut (kappa β) t) (ci : Cut (kappa β) i) :
    d.R a (stamp h l (obj h n) t i) ↔
      d.Action n a ∧ t = d.r n ∧ i = d.C.side a (obj h n) := by
  constructor
  · rintro ⟨u,X,r,w,e⟩
    obtain ⟨m,rfl,rfl⟩ := d.read r
    rw [saved_entry,index_entry] at w
    rw [index_entry] at e
    obtain ⟨p,v,g⟩ := stamp_eq h l (obj_cut h n) ct ci (obj_cut h m)
      (d.index_short m) (d.side_short a _) e
    obtain rfl := (obj_eq h _ _).mp p
    exact ⟨w,v,g⟩
  rintro ⟨w,rfl,rfl⟩
  exact ⟨_,_,d.installed n,by rw [saved_entry,index_entry]; exact w,by rw [index_entry]⟩

theorem permitted : Permitted d.C.L d.V := by
  rintro a t ⟨X,r,q,w,⟨_,s,_,_,_,_,m,_⟩,_⟩
  obtain ⟨n,rfl,rfl⟩ := d.read r
  rw [saved_entry,d.time] at m s
  exact ⟨m,s.imp And.right And.right⟩

end Run
end LowLong
end OrdinalRecursion.Splitting
