module

public import Friedberg_Muchnik_Ordinal_Recursion.Approximates.Table
public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Products

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Pairing

universe u

variable {β δ η : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {P : Obj β → Obj β → Prop} {U R T : Γ → Obj β}

theorem simple_product (x : Simple v U) (y : Simple v R) :
    Simple v (fun w => productObj (U w) (R w)) := by
  let e : RudExpr 2 :=
    .bUnion (.var 0) (.bUnion (.var 2) (.sing (.orderedPair (.var 1) (.var 0))))
  have eq : (fun w => productObj (U w) (R w)) = fun w => e.evalObj ![U w, R w] := by
    funext w
    apply Subtype.ext
    ext z
    simp only [productObj, RudExpr.evalObj, e, RudExpr.mem_eval_bUnion, RudExpr.eval_sing,
      RudExpr.eval_orderedPair, mem_singleton, mem_prod]
    rfl
  rw [eq]
  exact Eval.simple_binary e x y

theorem rectangle_table (h : IsSuccLimit β) (hd : δ < projectum β) (he : η < projectum β) :
    ∃ H, InjectionTable (productObj (point h (hd.trans_le (projectum_le h)))
      (point h (he.trans_le (projectum_le h))))
      (point h ((code_lt_projectum h hd he).trans_le (projectum_le h))) H := by
  have d := hd.trans_le (projectum_le h)
  have e := he.trans_le (projectum_le h)
  have r := (code_lt_projectum h hd he).trans_le (projectum_le h)
  let H : Obj β := ⟨inverseGraph (code δ η), inverseGraph_mem_S h r⟩
  have t {i j k} (hi : i < β) (hj : j < β) (hk : k < β) :
      RowAt H (Eval.pair (point h hi) (point h hj)) (point h hk) ↔
        k < code δ η ∧ code i j = k := by
    unfold RowAt Mem
    rw [Eval.pair_val]
    exact inverseGraph_iff.trans mem_unpairGraph_pair
  refine ⟨H, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, b, rfl, ha, hb⟩ := productObj_iff.mp hx
    obtain ⟨i, hi, rfl⟩ := (cut_iff h d.le a).mp ha
    obtain ⟨j, hj, rfl⟩ := (cut_iff h e.le b).mp hb
    have q := code_lt_rectangle hi hj
    exact ⟨point h (q.trans r), (point_mem h _ _).mpr q, (t _ _ _).mpr ⟨q, rfl⟩⟩
  · intro x hx y hy z hz w hw p q
    obtain ⟨a, b, rfl, ha, hb⟩ := productObj_iff.mp hx
    obtain ⟨u, v, rfl, hu, hv⟩ := productObj_iff.mp hy
    obtain ⟨i, hi, rfl⟩ := (cut_iff h d.le a).mp ha
    obtain ⟨j, hj, rfl⟩ := (cut_iff h e.le b).mp hb
    obtain ⟨m, hm, rfl⟩ := (cut_iff h d.le u).mp hu
    obtain ⟨n, hn, rfl⟩ := (cut_iff h e.le v).mp hv
    obtain ⟨k, hk, rfl⟩ := (cut_iff h r.le z).mp hz
    obtain ⟨l, hl, rfl⟩ := (cut_iff h r.le w).mp hw
    rw [Eval.pair_eq, point_eq, point_eq, point_eq, ← ((t _ _ _).mp p).2,
      ← ((t _ _ _).mp q).2, code_inj]

def Packed (P : Obj β → Obj β → Prop) (_ z : Obj β) : Prop :=
  ∃ a k, z = Eval.pair a k ∧ P a k

theorem packed_native (n : Native2 Mem P) : Native2 Mem (Packed P) := by
  have z := @Term.coord (Obj β) 2 1
  have a := (Term.last (v := coords (α := Obj β) 2)).lift
  exact ((SigmaOne.matrix
    (z.lift.lift.simple.eq (Eval.simple_pair a.simple Term.last.simple))).conj
    (n.apply a .last)).ex.ex

def Table (positive : Bool) (P : Obj β → Obj β → Prop) (U R T : Obj β) : Prop :=
  ∀ z, Mem z T ↔ ∃ a k, z = Eval.pair a k ∧ Mem a U ∧ Mem k R ∧ SignedProp positive (P a k)

theorem table_iff (h : IsSuccLimit β) (p : Bool) (P : Obj β → Obj β → Prop) (U R T : Obj β) :
    Table p P U R T ↔ ∀ z, Mem z T ↔ Mem z (productObj U R) ∧
      SignedProp p (Packed P (ops h).empty z) := by
  apply forall_congr'
  intro z
  apply iff_congr .rfl
  rw [productObj_iff]
  have eq (a k) : Packed P (ops h).empty (Eval.pair a k) ↔ P a k := by
    refine ⟨?_, fun t => ⟨a, k, rfl, t⟩⟩
    rintro ⟨x, y, e, t⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
    exact t
  constructor
  · rintro ⟨a, k, rfl, m, n, t⟩
    exact ⟨⟨a, k, rfl, m, n⟩, by rw [eq]; exact t⟩
  · rintro ⟨⟨a, k, rfl, m, n⟩, t⟩
    rw [eq] at t
    exact ⟨a, k, rfl, m, n, t⟩

theorem table_total (h : IsSuccLimit β) (l : CofBelow β) (p : Bool) (n : Native2 Mem P)
    {X Y : Obj β} (x : Cut (projectum β) X) (y : Cut (projectum β) Y) :
    ∃! T, Table p P X Y T := by
  obtain ⟨δ, hd, rfl⟩ := (cut_iff h (projectum_le h) X).mp x
  obtain ⟨η, he, rfl⟩ := (cut_iff h (projectum_le h) Y).mp y
  obtain ⟨H, inj⟩ := rectangle_table h hd he
  obtain ⟨V, _, e⟩ := (packed_native n).strict_trace_test h l p
  obtain ⟨⟨T, m, s⟩, eq⟩ := e (code_lt_projectum h hd he) inj (ops h).empty
  exact ⟨T, (table_iff h _ _ _ _ _).mpr ((eq T).mp m),
    fun W q => s W ((eq W).mpr ((table_iff h _ _ _ _ _).mp q))⟩

theorem table_strict (h : IsSuccLimit β) (l : CofBelow β) (p : Bool) (n : Native2 Mem P)
    (hu : Term v U) (hr : Term v R) (ht : Term v T) :
    SigmaTwo Mem v (fun w => Cut (projectum β) (U w) ∧ Cut (projectum β) (R w) ∧
      Table p P (U w) (R w) (T w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨V, b, e⟩ := (packed_native n).strict_trace_test h l p
  have q := b (.param (ops h).empty) (Term.last (v := v)) ht.lift
  have r := (simple_product hu.lift.simple hr.lift.simple).eq Term.last.simple
  have u := Bounded.cut h (projectum_le h) hu
  have s := Bounded.cut h (projectum_le h) hr
  refine ((SigmaOne.strict (.matrix u)).conj ((SigmaOne.strict (.matrix s)).conj
    ((SigmaOne.strict (.matrix r)).conj q).ex)).congr ?_
  intro w
  apply and_congr_right
  intro x
  apply and_congr_right
  intro y
  obtain ⟨δ, hd, a⟩ := (cut_iff h (projectum_le h) _).mp x
  obtain ⟨η, he, c⟩ := (cut_iff h (projectum_le h) _).mp y
  obtain ⟨H, inj⟩ := rectangle_table h hd he
  rw [← a, ← c] at inj
  rw [table_iff h]
  have eq := (e (code_lt_projectum h hd he) inj (ops h).empty).2 (T w)
  constructor
  · rintro ⟨W, m, t⟩
    change productObj (U w) (R w) = W at m
    subst W
    exact eq.mp t
  · exact fun t => ⟨_, rfl, eq.mpr t⟩

end
end OrdinalRecursion.Long
