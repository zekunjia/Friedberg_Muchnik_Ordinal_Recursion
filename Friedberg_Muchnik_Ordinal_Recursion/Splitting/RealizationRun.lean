module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationPrograms
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Realize
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.ExecutionStage

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

structure Machine (F : Obj height.{u} → Prop) where
  matrix : Matrix F
  E : Obj height → Obj height → Prop
  names : Presentation E
  T : Ordinal.{u} → Ordinal.{u}
  scale : RegularScale height T
  L : ObjRel4 height
  O : ObjRel4 height
  z : Obj height
  A : Obj height → Obj height → Prop
  M : ObjRel3 height
  J : ObjRel3 height
  solution : Batch.Solution limit cof_below E T (Request E) (Restrain E) Blank
    L O (Prepare F E O) z A M J

variable {F : Obj height.{u} → Prop}

theorem machine (f : Matrix F) : Nonempty (Machine F) := by
  obtain ⟨E, p⟩ := presentation limit.{u} cof_below.1.le
  obtain ⟨T, s⟩ := cof_below.{u}.scale limit
  obtain ⟨L, O, e, g⟩ := Batch.realize limit cof_below p s (programs p)
  obtain ⟨z, A, M, J, a⟩ := g _ (strict_prepare f p e)
  exact ⟨⟨f, E, p, T, s, L, O, z, A, M, J, a⟩⟩

namespace Machine

variable (d : Machine F) {m n : Stage.{u}} {x X H : Obj height.{u}}

def Pass := NameRule.Pass (RecordRule.ByName d.E d.M) (projectumObj limit cof_below)

theorem pass_total (n : Stage.{u}) : ∃! H, d.Pass (stamp n) H := by
  have eq := d.solution.rule.never_stops limit cof_below (by
    intro x hx H g
    have v := Long.Run.pass_names d.solution.rule hx g
    obtain ⟨X, q⟩ := (d.solution.step _ _ v).mpr
      (prepare_total d.matrix d.names d.solution.env d.z _ _ v)
    obtain ⟨k, e, _⟩ := d.names.inverse X
    exact ⟨k, X, e, q⟩)
  exact (d.solution.rule.maximal limit cof_below n.property).mpr (eq.symm ▸ n.property.le)

structure Step (n : Stage.{u}) where
  H : Obj height
  w : Obj height
  G : Obj height
  V : Obj height
  j : Stage
  χ : Obj height
  K : Obj height
  S : Obj height
  b : Obj height
  pass : d.Pass (stamp n) H
  plan : Plan F d.E d.O d.z (stamp n) H w G V
  installed : d.M (stamp n) H (Batch.record (pack (stamp n) w G V) (stamp j) χ K S b)

theorem has_step (n : Stage.{u}) : Nonempty (d.Step n) := by
  obtain ⟨H, g, _⟩ := d.pass_total n
  have v := Long.Run.pass_names d.solution.rule (obj_cut limit n) g
  obtain ⟨X, q⟩ := (d.solution.step _ _ v).mpr
    (prepare_total d.matrix d.names d.solution.env d.z _ _ v)
  obtain ⟨B, r, χ, K, S, b, rfl, ⟨w,G,V,a,rfl⟩, _, hr, _⟩ := d.solution.shape _ _ _ q
  rw [projectumCof_eq] at hr
  obtain ⟨j, rfl⟩ := of_time hr
  exact ⟨H,w,G,V,j,χ,K,S,b,g,a,q⟩

noncomputable def step (n : Stage.{u}) := Classical.choice (d.has_step n)
noncomputable def B (n : Stage.{u}) := pack (stamp n) (d.step n).w (d.step n).G (d.step n).V
noncomputable def rank (n : Stage.{u}) := (d.step n).j
noncomputable def value (n : Stage.{u}) :=
  Batch.record (d.B n) (stamp (d.rank n)) (d.step n).χ (d.step n).K (d.step n).S (d.step n).b

def Record := RecordRule.Record (projectumObj limit cof_below) d.E d.M

theorem record (n : Stage.{u}) : d.Record (stamp n) (d.value n) := by
  obtain ⟨k, e, _⟩ := d.names.inverse (d.value n)
  exact ⟨k, ⟨obj_cut limit n, _, (d.step n).pass, _, e, (d.step n).installed⟩, e⟩

theorem record_iff : d.Record x X ↔ ∃ n, x = stamp n ∧ X = d.value n := by
  constructor
  · intro p
    obtain ⟨n, rfl⟩ := of_cut limit p.choose_spec.1.1
    exact ⟨n, rfl, RecordRule.unique limit d.names _ d.solution.rule _ _ _ p (d.record n)⟩
  · rintro ⟨n,rfl,rfl⟩
    exact d.record n

theorem prior :
    Single.Prior d.E (d.step n).H x X ↔ ∃ m, m < n ∧ x = stamp m ∧ X = d.value m := by
  rw [Single.prior_iff limit cof_below d.solution.rule n.property (d.step n).pass]
  change Cut n.val x ∧ d.Record x X ↔ _
  rw [record_iff]
  constructor
  · rintro ⟨hx,m,rfl,rfl⟩
    exact ⟨m,(obj_mem limit _ _).mp hx,rfl,rfl⟩
  · rintro ⟨m,l,rfl,rfl⟩
    exact ⟨(obj_mem limit _ _).mpr l,m,rfl,rfl⟩

theorem rank_mono : Monotone d.rank := by
  intro m n le
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  have prev := (d.prior (n := n) (x := stamp m) (X := d.value m)).mpr ⟨m, lt, rfl, rfl⟩
  have cut : Cut (projectumCof height.{u}) (stamp (d.rank m)) := by
    rw [projectumCof_eq]; exact stamp_time _
  have ge : theta height.{u} ≤ projectumCof height → stamp (d.rank m) = zeroObj limit := by
    rw [theta_eq, projectumCof_eq]
    exact fun a => (one_lt_alpha.not_ge a).elim
  rcases d.solution.increasing _ _ _ _ _ _ _ _ (d.step n).installed _ _ _ _ _ _ _
    prev cut ge with mem | eq
  · exact ((obj_mem limit _ _).mp mem).le
  · exact ((obj_eq limit _ _).mp eq).le

theorem columnAt_stamp (l : m ≤ n) : columnAt (d.B n) (stamp m) = (d.step m).w := by
  unfold columnAt B
  rw [date_pack, current_pack, past_pack]
  rcases l.eq_or_lt with rfl | lt
  · simp [Long.branch]
  have ne := mt (obj_eq limit _ _).mp lt.ne
  simp only [Long.branch, ite_eq_right ne]
  have a := (d.prior (n := n) (x := stamp m) (X := d.value m)).mpr ⟨m, lt, rfl, rfl⟩
  have c := (d.step m).plan.1.1
  have g (r) := View.row (r := r) limit cof_below projection (d.step n).plan.2.1 a ((obj_mem limit _ _).mpr lt)
  have p : field (d.value m) = (d.step m).w := field_pack c
  rw [projectum_eq] at c
  refine lookup_eq limit c ((g (d.step m).w).mpr p.symm) ?_
  intro x _ u
  exact Eq.trans ((g x).mp u) p

end Machine

end
end OrdinalRecursion.Splitting.Friedman.Coding
