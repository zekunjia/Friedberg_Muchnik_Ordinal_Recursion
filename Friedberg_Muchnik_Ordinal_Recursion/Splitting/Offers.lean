module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ColorTests
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Join

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable {A B : Obj β → Prop} {O X : Bool → Obj β → Prop} {W P N U V : Obj β} {i : Bool}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p n u' v' : Γ → Obj β}

def Robust (B A : Obj β → Prop) (O : Bool → Obj β → Prop) (i : Bool) :=
  ∃ R, Native4 Mem R ∧
    (∀ P N, H Mem B P N → ∃ U V, R P N U V ∧ Forced A O i U V) ∧
    ∀ P N U V, R P N U V → Possible A O i U V → H Mem B P N

def RobustPair (B A : Obj β → Prop) (O : Bool → Obj β → Prop) :=
  ∃ R, Native6 R ∧
    (∀ P N, H Mem B P N → ∃ U V S T, R P N U V S T ∧
      Forced A O false U V ∧ Forced A O true S T) ∧
    ∀ P N U V S T, R P N U V S T → Possible A O false U V →
      Possible A O true S T → H Mem B P N

theorem Robust.reduce (q : Robust B A O i) (part : Partition A X) (o : Permitted O X) :
    Strong Mem B (X i) := by
  obtain ⟨R, nr, f, g⟩ := q
  refine ⟨R, nr, fun P N => ⟨fun m => ?_, ?_⟩⟩
  · obtain ⟨U, V, r, forced⟩ := f P N m
    exact ⟨U, V, r, part.forced o forced⟩
  · rintro ⟨U, V, r, hv⟩
    exact g P N U V r (part.possible o hv)

theorem RobustPair.reduce (h : IsSuccLimit β) (q : RobustPair B A O)
    (part : Partition A X) (o : Permitted O X) :
    Strong Mem B (join h (X false) (X true)) := by
  obtain ⟨R, nr, f, g⟩ := q
  refine (le_join_iff h).mpr ⟨R, nr, fun P N => ⟨fun m => ?_, ?_⟩⟩
  · obtain ⟨U, V, S, T, r, s, t⟩ := f P N m
    exact ⟨U, V, S, T, r, part.forced o s, part.forced o t⟩
  · rintro ⟨U, V, S, T, r, s, t⟩
    exact g P N U V S T r (part.possible o s) (part.possible o t)

def Delete (X : Obj β → Prop) (W P N U V : Obj β) :=
  H Mem X (restrictTo P W) (restrictTo N W) ∧ U = remove P W ∧ V = remove N W

theorem bounded_delete (h : IsSuccLimit β) (sw : Small W) (a : Native1 Mem A)
    (tp : Term v p) (tn : Term v n) (tu : Term v u') (tv : Term v v') :
    Bounded Mem v (fun z => Delete A W (p z) (n z) (u' z) (v' z)) := by
  obtain ⟨I, eq⟩ := sw.trace h a
  have tw := (Term.param (v := v) W).simple
  have ip := simple_restrictTo tp.simple tw
  have ineg := simple_restrictTo tn.simple tw
  have b := (ip.ball (.mem .last (.param I))).conj (ineg.ball (.neg (.mem .last (.param I))))
  refine .conj (b.congr ?_) ((tu.simple.eq (simple_remove tp.simple tw)).conj
    (tv.simple.eq (simple_remove tn.simple tw)))
  intro z
  simp only [H, ← eq, mem_restrictTo]
  exact ⟨fun ⟨l, r⟩ => ⟨fun x m => (l x m).2, fun x m a => r x m ⟨m.2, a⟩⟩,
    fun ⟨l, r⟩ => ⟨fun x m => ⟨m.2, l x m⟩, fun x m a => r x m a.2⟩⟩

theorem Partition.deletes (part : Partition A X) (W : Obj β) (a : H Mem (X i) P N) :
    ∃ U V, Delete (X i) W P N U V ∧ Forced A (allowBoth X W) i U V := by
  have d : H Mem (X i) (restrictTo P W) (restrictTo N W) :=
    ⟨fun x m => a.1 x (mem_restrictTo.mp m).1, fun x m => a.2 x (mem_restrictTo.mp m).1⟩
  refine ⟨_, _, ⟨d, rfl, rfl⟩, fun x m => ?_, fun x m _ => ?_⟩
  · obtain ⟨px, z⟩ := mem_remove.mp m
    have ix := a.1 x px
    exact ⟨part.subset i ix, fun t => part.excludes i ix (t.resolve_right z)⟩
  · obtain ⟨nx, z⟩ := mem_remove.mp m
    exact fun t => a.2 x nx (t.resolve_right z)

theorem Partition.restore (part : Partition A X) (d : Delete (X i) W P N U V)
    (a : Possible A (allowBoth X W) i U V) : H Mem (X i) P N := by
  obtain ⟨q, rfl, rfl⟩ := d
  constructor
  · intro x m
    by_cases z : Mem x W
    · exact q.1 x (mem_restrictTo.mpr ⟨m, z⟩)
    · exact (a.2.1 x (mem_remove.mpr ⟨m, z⟩)).2.resolve_right z
  · intro x m
    by_cases z : Mem x W
    · exact q.2 x (mem_restrictTo.mpr ⟨m, z⟩)
    · intro ix
      have ox := a.2.2 x (mem_remove.mpr ⟨m, z⟩) (part.subset i ix)
      exact part.excludes i ix (ox.resolve_right z)

theorem Partition.robust (h : IsSuccLimit β) (sw : Small W) (part : Partition A X)
    (b : Strong Mem B (X i)) : Robust B A (allowBoth X W) i := by
  obtain ⟨R, nr, r⟩ := b
  refine ⟨fun P N S T => ∃ U V, R P N U V ∧ Delete (X i) W U V S T, ?_, ?_, ?_⟩
  · have c (k : Fin 4) := (@Term.coord (Obj β) 4 k).lift.lift
    have u := (Term.last (v := coords (α := Obj β) 4)).lift
    exact ((nr.apply (c 0) (c 1) u .last).conj
      (.matrix (bounded_delete h sw (part.native i) u .last (c 2) (c 3)))).ex.ex
  · intro P N a
    obtain ⟨U, V, t, m⟩ := (r P N).mp a
    obtain ⟨S, T, d, f⟩ := part.deletes W m
    exact ⟨S, T, ⟨U, V, t, d⟩, f⟩
  · rintro P N S T ⟨U, V, t, d⟩ q
    exact (r P N).mpr ⟨U, V, t, part.restore d q⟩

theorem Partition.robustPair (h : IsSuccLimit β) (sw : Small W) (part : Partition A X)
    (b : Strong Mem B (join h (X false) (X true))) : RobustPair B A (allowBoth X W) := by
  obtain ⟨R, nr, r⟩ := (le_join_iff h).mp b
  refine ⟨fun P N U V S T => ∃ a b c d, R P N a b c d ∧ Delete (X false) W a b U V ∧
    Delete (X true) W c d S T, ?_, ?_, ?_⟩
  · let v := coords (α := Obj β) 6
    have k (j : Fin 6) := (@Term.coord (Obj β) 6 j).lift.lift.lift.lift
    have a := (Term.last (v := v)).lift.lift.lift
    have b := (Term.last (v := Bind v)).lift.lift
    have c := (Term.last (v := Bind (Bind v))).lift
    have d := Term.last (v := Bind (Bind (Bind v)))
    exact ((nr.apply (k 0) (k 1) a b c d).conj (.matrix
      ((bounded_delete h sw (part.native false) a b (k 2) (k 3)).conj
        (bounded_delete h sw (part.native true) c d (k 4) (k 5))))).ex.ex.ex.ex
  · intro P N m
    obtain ⟨a, b, c, d, t, l, g⟩ := (r P N).mp m
    obtain ⟨U, V, f, u⟩ := part.deletes W l
    obtain ⟨S, T, e, s⟩ := part.deletes W g
    exact ⟨U, V, S, T, ⟨a, b, c, d, t, f, e⟩, u, s⟩
  · rintro P N U V S T ⟨a, b, c, d, t, f, e⟩ u s
    exact (r P N).mpr ⟨a, b, c, d, t, part.restore f u, part.restore e s⟩

end OrdinalRecursion.Splitting
