module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationIndex
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Fresh
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Image
public import Friedberg_Muchnik_Ordinal_Recursion.Long.SlotBound
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanMatrix

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

variable {F : Obj height.{u} → Prop} {E : Obj height.{u} → Obj height → Prop}
  {L O : ObjRel4 height.{u}} {n H G w V z : Obj height.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {N W T A : Γ → Obj height}

noncomputable def pack (n w G V : Obj height.{u}) :=
  Eval.pair (Long.boxBound limit cof_below 3 (bound n))
    (Eval.pair n (Eval.triple w G V))

theorem prepared (n : Stage.{u}) (w G V : Obj height) :
    Batch.Prepared (pack (stamp n) w G V) := by
  simp only [Batch.Prepared, pack, fst_pair, snd_pair, true_and]
  apply Long.boxBound_ok
  rw [Batch.width, projectumCof_eq, theta_eq, ite_eq_left one_lt_alpha]
  exact row_cut (bound_row n)

theorem simple_pack (n : Simple v N) (w : Simple v W) (g : Simple v T) (a : Simple v A) :
    Simple v (fun x => pack (N x) (W x) (T x) (A x)) :=
  Eval.simple_pair (Long.simple_boxBound limit cof_below 3 (simple_bound n))
    (Eval.simple_pair n (Eval.simple_triple w g a))

noncomputable def field (X : Obj height.{u}) :=
  Long.keep limit cof_below (fst (snd (snd (fst (fst X)))))

theorem field_pack {j a b c e : Obj height.{u}} (cw : Cut (projectum height) w) :
    field (Batch.record (pack n w G V) j a b c e) = w := by
  simp only [field, Batch.record, Eval.quintuple, pack, Eval.triple, fst_pair, snd_pair]
  exact Long.keep_eq limit cof_below cw

def Projects (X w : Obj height.{u}) := w = field X

theorem projection : Projection Projects.{u} :=
  ⟨(Term.coord 1).simple.eq (Long.simple_keep limit cof_below
    (simple_fst (simple_snd (simple_snd (simple_fst (simple_fst (Term.coord 0).simple)))))),
    fun _ _ _ a b => Eq.trans a (Eq.symm b)⟩

theorem history (p : Presentation E) (m : Batch.Names limit cof_below n H) :
    ∃ G, View limit cof_below E Projects n H G := by
  obtain ⟨i, rfl⟩ := of_cut limit m.1
  apply view_exists limit cof_below p projection (n := i) ⟨m.2.1, m.2.2.1⟩
  · rintro k x y ⟨a, t, e⟩ ⟨b, s, q⟩
    obtain rfl := m.2.2.2 k _ _ t s
    exact p.list.single _ _ _ e q
  · exact fun _ x _ => ⟨field x, Long.keep_small limit cof_below _, rfl⟩

def Plan (F : Obj height.{u} → Prop) (E : Obj height → Obj height → Prop)
    (O : ObjRel4 height) (z n H w G V : Obj height) :=
  Long.Fresh limit O z H (zeroObj limit) w ∧ View limit cof_below E Projects n H G ∧
    ∃ D b, D = bound n ∧ SuccessorGraph n b ∧ Rectangle F D b V

def Prepare (F : Obj height.{u} → Prop) (E : Obj height → Obj height → Prop)
    (O : ObjRel4 height) (z n H B : Obj height) :=
  ∃ w G V, Plan F E O z n H w G V ∧ B = pack n w G V

theorem Plan.single (p : Presentation E) {a b c : Obj height}
    (e : Plan F E O z n H w G V) (f : Plan F E O z n H a b c) :
    w = a ∧ G = b ∧ V = c := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit (projectum_le limit) _).mp e.1.1
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit (projectum_le limit) _).mp f.1.1
  refine ⟨(point_eq limit _ _).mpr (le_antisymm
    (le_of_not_gt fun l => f.1.2.1 (e.1.2.2 _ ((point_mem limit _ _).mpr l)))
    (le_of_not_gt fun l => e.1.2.1 (f.1.2.2 _ ((point_mem limit _ _).mpr l)))),
    View.unique limit cof_below p projection e.2.1 f.2.1, ?_⟩
  obtain ⟨_, x, rfl, u, m⟩ := e.2.2
  obtain ⟨_, y, rfl, t, q⟩ := f.2.2
  obtain rfl : x = y := Subtype.ext (((successor_iff _ _).mp u).symm.trans
    ((successor_iff _ _).mp t))
  exact obj_ext fun a => (m.2.2 a).trans (q.2.2 a).symm

theorem prepare_total (f : Matrix F) (p : Presentation E)
    (e : Batch.Environment limit cof_below L O) (z n H : Obj height)
    (m : Batch.Names limit cof_below n H) :
    ∃ B, Prepare F E O z n H B ∧ Batch.Prepared B := by
  obtain ⟨i, rfl⟩ := of_cut limit m.1
  obtain ⟨w, t, _⟩ := Long.fresh_total limit cof_below e z (zeroObj limit) m
  obtain ⟨G, a⟩ := history p m
  obtain ⟨V, v⟩ := f.exists_table _ _ (show Cut alpha _ from bound_row i)
    (show Cut omegaOne _ from stamp_time (next limit i))
  exact ⟨_, ⟨w, G, V, ⟨t, a, _, _, rfl, (successor_at limit _ _).mpr rfl, v⟩, rfl⟩,
    prepared _ _ _ _⟩

theorem strict_prepare (f : Matrix F) (p : Presentation E)
    (e : Batch.Environment limit cof_below L O) : Single.Strict (Prepare F E O) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  constructor
  · let v := coords (α := Obj height.{u}) 4
    have z := (@Term.coord (Obj height.{u}) 4 0).lift.lift.lift
    have n := (@Term.coord (Obj height.{u}) 4 1).lift.lift.lift
    have H := (@Term.coord (Obj height.{u}) 4 2).lift.lift.lift
    have B := (@Term.coord (Obj height.{u}) 4 3).lift.lift.lift
    have w := (Term.last (v := v)).lift.lift
    have G := (Term.last (v := Bind v)).lift
    have V := Term.last (v := Bind (Bind v))
    have D := (Term.last (v := Bind (Bind (Bind v)))).lift
    have m := (Long.fresh_strict limit cof_below e z H (.param (zeroObj limit)) w).conj
      (((view_strict limit cof_below p projection).apply n H G).conj
        ((SigmaOne.matrix (D.simple.eq (simple_bound n.lift.lift.simple))).strict.conj
          ((SigmaOne.matrix (Bounded.successor n.lift.lift .last)).strict.conj
            (f.strict D .last V.lift.lift))).ex.ex)
    exact (m.conj (SigmaOne.matrix
      (B.simple.eq (simple_pack n.simple w.simple G.simple V.simple))).strict).ex.ex.ex
  · rintro z n H B C ⟨w,G,V,u,rfl⟩ ⟨a,b,c,t,rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := u.single p t
    rfl

end
end OrdinalRecursion.Splitting.Friedman.Coding
