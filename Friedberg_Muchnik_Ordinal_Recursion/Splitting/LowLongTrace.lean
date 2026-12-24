module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Box
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Ready
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ShortTrace

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal ZFSet High Eval Schedule

universe u

open Approximates

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {A X Y : Γ → Obj β}
  {E : Obj β → Obj β → Prop} {D : Obj β}

def Trace (E : Obj β → Obj β → Prop) (a D T : Obj β) :=
  Small D ∧ ∀ x, Mem x T ↔ Mem x D ∧ E a x

variable (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)

include h in
theorem trace_total (n : Native2 Mem E) (a : Obj β) (s : Small D) : ∃ T, Trace E a D T := by
  obtain ⟨I,t⟩ := s.trace h (n.apply (.param a) (.coord 0))
  exact ⟨I,s,fun x => (t x).symm⟩

include h l in
theorem trace_strict (n : Native2 Mem E) (a : Simple v A) (d : Simple v X) (y : Simple v Y) :
    SigmaTwo Mem v (fun w => Trace E (A w) (X w) (Y w)) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c := @Term.coord (Obj β) 3
  suffices Strict3 Mem (Trace E) from this.on_simple a d y
  obtain ⟨F, e⟩ := native_stages h n
  have p := (SigmaTwo.rejection (table_reject h l e (c 0).lift (c 1).lift .last)).congr
    (fun _ => not_not)
  let H := point h (l.trans_le (projectum_le h))
  have x := Term.last (v := Bind (coords (α := Obj β) 3))
  have z := Term.last (v := coords (α := Obj β) 3)
  have u := (Term.param H).simple.bex ((simple_pair x.lift.simple Term.last.simple).mem
    z.lift.lift.simple)
  have b := (c 2).lift.simple.ball ((Bounded.mem .last (c 1).lift.lift).conj u)
  have r := (c 1).lift.simple.ball (u.implies (.mem .last (c 2).lift.lift))
  refine (((small_native h).apply (c 1)).strict.conj
    (p.conj (SigmaOne.matrix (b.conj r)).strict).ex).congr ?_
  intro w
  apply and_congr_right
  intro s
  constructor
  · rintro ⟨T,t,q,k⟩
    exact (e.projection_iff t true (w 2)).mp (fun x =>
      ⟨fun m => q x m, fun ⟨m,f⟩ => k x m f⟩)
  intro m
  obtain ⟨T,t⟩ := s.table h l e (w 0)
  have k := (e.projection_iff t true (w 2)).mpr m
  exact ⟨T,t,fun x => (k x).mp, fun x m f => (k x).mpr ⟨m,f⟩⟩

include h in
theorem short_box {n : ℕ} {s : Obj β} (c : Cut (projectum β) s) :
    Small (Long.Box n s) := by
  obtain ⟨δ,t,F,g⟩ := Long.box_small h n c
  exact ⟨_,F,(cut_point h _).mpr t,g⟩

end OrdinalRecursion.Splitting.LowLong
